/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PhaseBlocks

/-!
# Uniform relaxation bounds for graph phase models

Combine local activation at the worst pinned phase with a block
decomposition of the full entropy. At any chosen width, the excess
in the exponent depends only on the potential near the identity.
The number of coordinates and the global action oscillation are absent.

For an even convex lift vanishing to first order at the identity, the
excess can be made arbitrarily small before choosing the volume, graph,
background, or coupling. The comparison allows a polynomial dependence
on the degree and on the multiplicative perturbation of each local weight.
-/

noncomputable section

open Finset Real MeasureTheory Filter Topology

namespace LGT.Lattice

open AngleModel HeatBath HeatBath.Landscape

variable (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  {f : ℝ → ℝ} {ε s b β C : ℝ} {k d : ℕ}

private theorem ratio_identity (ν : Measure Circle) (k : ℕ) (b : ℝ) :
    blockRatio ν b k = b ^ (2 * k) * blockRatio ν 1 k := by
  simp [blockRatio, div_eq_mul_inv]

private theorem cost_estimate (hk : 0 < k) (hb : 1 ≤ b) (hC : 0 ≤ C) (d : ℕ) (D : ℝ) :
    Weight.Blocks.cost (2 * k * d) (blockRatio ν b k * exp (β * s)) *
      (b ^ (4 * k + 6 * (4 * k + 1)) * C * exp (β * D)) * (↑(3 * (2 * k * d + 4) : ℕ) : ℝ) ≤
      (Weight.Blocks.cost (2 * k) (blockRatio ν 1 k) * C * (↑(3 * (2 * k + 4) : ℕ) : ℝ)) *
        (d + 1 : ℝ) ^ 2 * b ^ (46 * k + 6) * exp (β * (D + 9 * s)) := by
  have hp := zero_lt_one.trans_le hb
  have h₁ : 1 + (↑(2 * (2 * k * d) + 1 : ℕ) : ℝ) * 34 ≤
      (1 + (↑(2 * (2 * k) + 1 : ℕ) : ℝ) * 34) * (d + 1) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) d, mul_nonneg
      (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) d), Nat.cast_nonneg (α := ℝ) k]
  have h₂ : (↑(3 * (2 * k * d + 4) : ℕ) : ℝ) ≤
      (↑(3 * (2 * k + 4) : ℕ) : ℝ) * (d + 1) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) k]
  have hr := one_le_blockRatio ν le_rfl hk
  rw [ratio_identity ν k b]
  unfold Weight.Blocks.cost
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by norm_num)) (by positivity))
      (by positivity)) h₂ (by positivity) (by positivity)) ?_
  rw [show 46 * k + 6 = 2 * k * 9 + (4 * k + 6 * (4 * k + 1)) by omega,
    pow_add, pow_mul, show β * (D + 9 * s) = β * D + 9 * (β * s) by ring, exp_add,
    show exp (9 * (β * s)) = exp (β * s) ^ 9 from by
      simpa using exp_natCast_mul 9 (β * s)]
  simp only [mul_pow]
  exact le_of_eq (by ring)

variable {a : C(Circle, ℝ)} {J D : ℝ}

/-- Quantitative comparison at any chosen block width. The two costs
use the same prefactor, independent of volume. At width `k` the price
of coarse updates is at most `9s` in the exponent, provided the cost
of each angle up to `2π/k` is at most `s/(2k)`. -/
theorem PhaseHeights.relaxation
    (hD : PhaseHeights a k (4 * k + 6 * (4 * k + 1)) J D) (hk₀ : 0 < k) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
        {Λ : Lattice V E} {r : V} {d : ℕ}, (∀ v, Λ.Path v r) →
      (∀ v, Λ.linkDegree univ v ≤ d) → k ≤ Fintype.card V →
      ∀ {s : ℝ}, 0 ≤ s → (∀ t, |t| ≤ 2 * π / k → 2 * k * a (Circle.exp t) ≤ s) →
      ∀ (Q : V → Circle) {w : Circle → ℝ} {β b : ℝ} (hw : PhaseBounds a w β b),
      let W := hw.density Λ Q
      let R := C * (d + 1 : ℝ) ^ 2 * b ^ (46 * k + 6)
      W.Tensorizes (fun _ ↦ ν) univ (R * exp (β * (J + ε + 9 * s))) ∧
      W.AngularLSI ν univ (R * exp (β * (D + ε + 9 * s))) := by
  obtain ⟨C, hC, h⟩ := PhaseHeights.uniform_patch ν hD hk₀ (3 * (4 * k + 1)) he
  have hr := Weight.Blocks.one_le_cost (δ := 2 * k) (one_le_blockRatio ν le_rfl hk₀)
  refine ⟨Weight.Blocks.cost (2 * k) (blockRatio ν 1 k) * C * (↑(3 * (2 * k + 4) : ℕ) : ℝ),
    by positivity, ?_⟩
  intro V E _ _ _ _ Λ r d p hd hn s hs ha Q w β b hw
  obtain ⟨I, U, hB, hU, hP⟩ := phase_block_entropy ν p hd hk₀ hn hs ha Q hw
  have hlo := zero_le_one.trans (Weight.Blocks.one_le_cost (δ := 2 * k * d)
    (one_le_mul_of_one_le_of_one_le (one_le_blockRatio ν hw.one_le hk₀)
      (one_le_exp_iff.mpr (mul_nonneg hw.coupling hs))))
  have hl (i) (hi : i ∈ I) := h (hP i hi).choose_spec.1
    (hP i hi).choose_spec.2.1 (hP i hi).choose_spec.2.2.1
    (hP i hi).choose_spec.2.2.2 Q hw
  have hb := hw.one_le
  exact ⟨(hB.tensorizes hlo (by positivity) hU (fun i hi ↦ (hl i hi).1)).mono
    (cost_estimate ν hk₀ hb hC.le d _),
    (hB.angularLSI hlo (by positivity) hU (fun i hi ↦ (hl i hi).2)).mono
      (cost_estimate ν hk₀ hb hC.le d _)⟩

/-- Convex case with the exact pair of height bounds at the vertex cap. -/
theorem phase_relaxation (hf : ConvexPhase f) (hk : 4 ≤ k) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
        {Λ : Lattice V E} {r : V} {d : ℕ}, (∀ v, Λ.Path v r) →
      (∀ v, Λ.linkDegree univ v ≤ d) → k ≤ Fintype.card V →
      ∀ {s : ℝ}, 0 ≤ s → (∀ t, |t| ≤ 2 * π / k → 2 * k * hf.action (Circle.exp t) ≤ s) →
      ∀ (Q : V → Circle) {w : Circle → ℝ} {β b : ℝ} (hw : PhaseBounds hf.action w β b),
      let W := hw.density Λ Q
      let R := C * (d + 1 : ℝ) ^ 2 * b ^ (46 * k + 6)
      let N : ℝ := ↑(4 * k + 6 * (4 * k + 1) : ℕ)
      W.Tensorizes (fun _ ↦ ν) univ (R * exp (β * (slipDepth f N 2 π + ε + 9 * s))) ∧
      W.AngularLSI ν univ (R * exp (β * (slipDepth f N 1 π + ε + 9 * s))) :=
  PhaseHeights.relaxation ν
    (PhaseHeights.mono (phaseHeights_convex hf _) hk le_rfl le_rfl) (by omega) he

/-- An asymptotic *geometric* criterion. The estimates are required only
on an interval of finite sizes for each sufficiently large width. -/
def PhaseBarriers (a : C(Circle, ℝ)) (J D : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ k : ℕ in atTop, PhaseHeights a k (4 * k + 6 * (4 * k + 1)) (J + ε) (D + ε)

/-- **Uniform entropy estimates on growing graphs.** For any positive
slack the width and prefactor can be chosen before the graph, background,
coupling and perturbation of each local weight. -/
theorem PhaseBarriers.uniform_relaxation (hD : PhaseBarriers a J D) (h₀ : a 1 = 0)
    (hd : HasDerivAt (fun t ↦ a (Circle.exp t)) 0 0) (he : 0 < ε) :
    ∃ k : ℕ, 4 ≤ k ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
        {Λ : Lattice V E} {r : V} {d : ℕ}, (∀ v, Λ.Path v r) →
      (∀ v, Λ.linkDegree univ v ≤ d) → k ≤ Fintype.card V →
      ∀ (Q : V → Circle) {w : Circle → ℝ} {β b : ℝ} (hw : PhaseBounds a w β b),
      let W := hw.density Λ Q
      let R := C * (d + 1 : ℝ) ^ 2 * b ^ (46 * k + 6)
      W.Tensorizes (fun _ ↦ ν) univ (R * exp (β * (J + ε))) ∧
      W.AngularLSI ν univ (R * exp (β * (D + ε))) := by
  have hε : 0 < ε / 11 := by positivity
  obtain ⟨k, hk, ha, hk'⟩ := ((eventually_ge_atTop 4).and
    ((small_phase_costs h₀ hd (by positivity : 0 < 2 * π)
      (by positivity : 0 < ε / 22)).and (hD _ hε))).exists
  obtain ⟨C, hC, h⟩ := PhaseHeights.relaxation ν hk' (by omega) hε
  refine ⟨k, hk, C, hC, ?_⟩
  intro V E _ _ _ _ Λ r d p hdeg hn Q w β b hw
  obtain ⟨ha', hg⟩ := h p hdeg hn (by positivity : 0 ≤ ε / 11)
    (fun t ht ↦ by linarith only [ha t ht]) Q hw
  rw [show J + ε / 11 + ε / 11 + 9 * (ε / 11) = J + ε by ring] at ha'
  rw [show D + ε / 11 + ε / 11 + 9 * (ε / 11) = D + ε by ring] at hg
  exact ⟨ha', hg⟩

theorem phaseBarriers_convex (hf : ConvexPhase f) (h₀ : f 0 = 0)
    (hd : HasDerivAt f 0 0) : PhaseBarriers hf.action (2 * f (π / 2)) (f π) := by
  intro ε he
  filter_upwards [eventually_ge_atTop 4] with k hk
  let N : ℝ := ↑(4 * k + 6 * (4 * k + 1) : ℕ)
  have hN : 4 ≤ N := by
    unfold N
    exact_mod_cast (by omega : 4 ≤ 4 * k + 6 * (4 * k + 1))
  have hm (m : ℝ) (hm : 0 < m) (hm' : 2 * m ≤ N) :
      slipDepth f N m π ≤ m * f (π / m) + ε := by
    have hu := (hf.slipDepth_bounds hm hm' (by rw [abs_of_pos pi_pos] : |π| ≤ π)).2
    rw [limitingDepth, h₀, hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)] at hu
    linarith only [hu, he]
  refine PhaseHeights.mono (phaseHeights_convex hf _) hk (hm 2 two_pos (by linarith)) ?_
  simpa only [div_one, one_mul] using hm 1 one_pos (by linarith)

/-- Uniform comparison for convex lifts vanishing to first order. -/
theorem uniform_phase_relaxation (hf : ConvexPhase f) (h₀ : f 0 = 0)
    (hd : HasDerivAt f 0 0) (he : 0 < ε) :
    ∃ k : ℕ, 4 ≤ k ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
        {Λ : Lattice V E} {r : V} {d : ℕ}, (∀ v, Λ.Path v r) →
      (∀ v, Λ.linkDegree univ v ≤ d) → k ≤ Fintype.card V →
      ∀ (Q : V → Circle) {w : Circle → ℝ} {β b : ℝ} (hw : PhaseBounds hf.action w β b),
      let W := hw.density Λ Q
      let R := C * (d + 1 : ℝ) ^ 2 * b ^ (46 * k + 6)
      W.Tensorizes (fun _ ↦ ν) univ (R * exp (β * (2 * f (π / 2) + ε))) ∧
      W.AngularLSI ν univ (R * exp (β * (f π + ε))) :=
  PhaseBarriers.uniform_relaxation ν (phaseBarriers_convex hf h₀ hd)
    (hf.action_one.trans h₀) (hf.action_deriv hd) he

/-- On any nontrivial phase quotient the inverse inequalities give lower
bounds on all the rates, including angular rates on restricted classes. -/
theorem rates_of_phase_relaxation
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {Λ : Lattice V E} {r : V} (p : ∀ v, Λ.Path v r) (hn : 2 ≤ Fintype.card V)
    {Q : V → Circle} {S : Set C(E → Circle, ℝ)} (hS : fiberTests (Λ.phaseField Q) ⊆ S)
    (hs : ∀ g ∈ S, ∀ c, ContinuousMap.const _ c + g ∈ S)
    {W : Weight E Circle} {K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (ht : W.Tensorizes (fun _ ↦ ν) univ K) (ha : W.AngularLSI ν univ L) :
    K⁻¹ ≤ W.gapL2 (fun _ ↦ ν) ∧
    (∀ θ : ℝ, 0 ≤ θ → K⁻¹ ≤ W.entropyRate (fun _ ↦ ν) univ θ) ∧
    L⁻¹ ≤ W.gradientGap ν S ∧ L⁻¹ ≤ W.gradientEntropyRate ν S := by
  obtain ⟨e, he⟩ := exists_phase_edge p hn
  have : Nonempty E := ⟨e⟩
  have h₁ : (1 : Circle) ≠ -1 := by
    intro h
    have h' := congrArg (fun z : Circle ↦ (z : ℂ).re) h
    norm_num at h'
  have : Nontrivial Circle := ⟨1, -1, h₁⟩
  let z : E → Circle := 1
  let x : E → Circle := Pi.mulSingle e (-1 : Circle)
  have hne : Λ.phaseField Q z ≠ Λ.phaseField Q x := by
    intro h
    apply h₁
    apply mul_left_cancel (a := Q (Λ.src e))
    simpa [x, z, phaseField, circleDivergence_mulSingle, he, he.symm] using
      congrFun h (Λ.src e)
  obtain ⟨g, hg, ⟨J, hJ⟩, hgz, hpos⟩ := (phaseEnergy_quotient p Q 0).separates z
  have hG := W.gradientGap_spec ν (hS hg) hJ
    (W.energy_pos_of_ne _ (by simp) (hgz.trans_lt (hpos _ hne)).ne)
  obtain ⟨hm, hg'⟩ := Weight.gradientEntropyRate_spec hs hG
  have hh := hm.2 (show L⁻¹ ∈ W.gradientEntropyRates ν S from
    fun g _ ↦ (Weight.angularLSI_iff hL).mp ha g (Set.mem_univ _))
  exact ⟨(ht.poincare hK.le).gapL2_spec_of_fullSupport.2.2.1,
    fun θ hθ ↦ (ht.entropyRate_spec hK hθ).2.1, by linarith [inv_pos.mpr hL], hh⟩

end LGT.Lattice

namespace LGT

/-- The degree counts incidences with multiplicity, including two
incidences for a loop when a side of the torus has length one. -/
theorem dualTorus_linkDegree {M N : ℕ} [NeZero M] [NeZero N] (v : ZMod M × ZMod N) :
    (dualTorus M N).linkDegree univ v = 4 := by
  have hs : {e ∈ (univ : Finset ((ZMod M × ZMod N) × Bool)) | (dualTorus M N).src e = v} =
      ({((v.1, v.2 + 1), false), (v, true)} : Finset _) := by
    ext ⟨⟨x, y⟩, s⟩
    cases s <;> simp [dualTorus, Prod.ext_iff, sub_eq_iff_eq_add]
  have ht : {e ∈ (univ : Finset ((ZMod M × ZMod N) × Bool)) | (dualTorus M N).dst e = v} =
      ({((v.1 + 1, v.2), true), (v, false)} : Finset _) := by
    ext ⟨⟨x, y⟩, s⟩
    cases s <;> simp [dualTorus, Prod.ext_iff, sub_eq_iff_eq_add]
  rw [Lattice.linkDegree, hs, ht, card_pair (by simp), card_pair (by simp)]

end LGT
