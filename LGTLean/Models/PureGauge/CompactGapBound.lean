/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.CompactTwoField
import LGTLean.Net.SignChange

/-!
# A bound from above for the gap of an infinite compact group

The theory in two fields of an infinite compact group `G` on `L²(G^E)`
(`LGTLean/Models/PureGauge/CompactTwoField.lean`), with the projections `P_e` on the functions that
do not depend on `U_e`, `R_v` on those without charge at `v`, and `P'_e` on those with `U_e ∈ B`.

* `LGT.CompactGroup.exists_orthogonal_le`: **for every `f` and every link `e` with the ends `v`, `w`
  there is `f'` orthogonal to `f` with the same norm and with at most the energy of `f` plus
  `a ‖P_e f‖² + J (‖R_v f‖² + ‖R_w f‖²)`.**
* `LGT.CompactGroup.exists_link_le`: if the mean of `1 - P'_e` over the links is at most `ε` in the
  unit vector `f`, this sum is at most `(a + 2 J) (√μ(B) + √ε)²` for some link.
* `LGT.CompactGroup.exists_low_plane`: **let `E₀` be the infimum of the energy, and let there be
  vectors with energies as near to `E₀` as one wants for which the mean of `1 - P'_e` is at most
  `ε`. Then for every `δ > 0` there is a space of dimension two in which all energies are at most
  `E₀ + (a + 2 J) (√μ(B) + √ε)² + δ`.** So below this energy `E₀` is not the only point of the
  spectrum, or it is not a simple eigenvalue.

In the Higgs regime `ε` is small if `μ(B)` is. So there the gap is not bounded from below uniformly
for small `μ(B)`. For a finite group and `B = {1}` the value one of a link has a large probability
in this regime, and the argument does not apply; there is a uniform gap
(`LGTLean/Examples/CubePhaseDiagram.lean`).

*Proof.* The law of `U_e` in the state `f` has no atoms. So there is a function `φ = ± 1` of `U_e`
such that `φ f` is orthogonal to `f`. The multiplication by `φ` commutes with all terms of the
energy but `P_e` and the two `R_v`.

**What is not proved.** A bound from below for the gap. The smallness of `ε` is a hypothesis. It is
not claimed that `E₀` is an eigenvalue.
-/

open Finset MeasureTheory
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LGT.CompactGroup

open GroupElement (gaugeAct)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {V E P : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] {Λ : Lattice V E}
  {plaq : P → Σ x : V, Λ.Path x x} {B : Set G} {a b J h : ℝ}

local notation "𝓛²" => Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)

variable (μ Λ plaq B a b J h) in
/-- The operator of the energy. -/
def twoFieldOp : 𝓛² →L[ℂ] 𝓛² :=
  (a : ℂ) • excitedOp (fluxFree μ) + (b : ℂ) • excitedOp (nearlyFlat μ Λ plaq B) +
    ((J : ℂ) • excitedOp (chargeFree μ Λ) + (h : ℂ) • excitedOp (nearlyAligned μ B))

omit [SecondCountableTopology G] in
theorem re_inner_twoFieldOp (f : 𝓛²) :
    (⟪f, twoFieldOp μ Λ plaq B a b J h f⟫_ℂ).re = twoFieldForm μ Λ plaq B a b J h f := by
  simp only [twoFieldOp, _root_.add_apply, _root_.smul_apply, inner_add_right,
    inner_smul_right, Complex.add_re, Complex.re_ofReal_mul, re_inner_excitedOp, twoFieldForm]

variable (μ Λ a J) in
/-- The terms that see the link `e`. -/
def linkTerms (e : E) (f : 𝓛²) : ℝ :=
  a * ‖(fluxFree μ e).starProjection f‖ ^ 2 +
    J * (‖(chargeFree μ Λ (Λ.src e)).starProjection f‖ ^ 2 +
      ‖(chargeFree μ Λ (Λ.dst e)).starProjection f‖ ^ 2)

/-- **The energy after a change of sign that depends on one link.** -/
theorem twoFieldForm_reflection_le (hB : MeasurableSet B) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hJ : 0 ≤ J) (hh : 0 ≤ h) (e : E) {S : Set G} (hS : MeasurableSet S) (f : 𝓛²) :
    twoFieldForm μ Λ plaq B a b J h
      ((supportedL2 (Measure.pi fun _ : E ↦ μ) {U | U e ∈ S}).reflection f) ≤
        twoFieldForm μ Λ plaq B a b J h f + linkTerms μ Λ a J e f := by
  have hSe : MeasurableSet {U : E → G | U e ∈ S} := measurable_pi_apply e hS
  have h1 := excitedForm_reflection_le (K := fluxFree (E := E) μ)
    (M := supportedL2 (Measure.pi fun _ : E ↦ μ) {U | U e ∈ S}) (T := {e})
    (fun e' he' x hx ↦ starProjection_mem_invariantL2 _ hSe (fun (k : G) (U : E → G) ↦ by
      have h2 : ((Pi.mulSingle e' k : E → G) * U) e = U e := by
        rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne fun h3 ↦ he' (mem_singleton.2 h3.symm), one_mul]
      change ((Pi.mulSingle e' k : E → G) * U) e ∈ S ↔ _
      rw [h2]
      exact Iff.rfl) hx) f
  have h2 := excitedForm_reflection_le (K := nearlyFlat μ Λ plaq B)
    (M := supportedL2 (Measure.pi fun _ : E ↦ μ) {U | U e ∈ S}) (T := ∅)
    (fun p _ x hx ↦ starProjection_mem_supportedL2 hSe (measurable_holonomy _ hB) hx) f
  have h3 := excitedForm_reflection_le (K := nearlyAligned (E := E) μ B)
    (M := supportedL2 (Measure.pi fun _ : E ↦ μ) {U | U e ∈ S}) (T := ∅)
    (fun e' _ x hx ↦ starProjection_mem_supportedL2 hSe (measurable_pi_apply e' hB) hx) f
  have h4 := excitedForm_reflection_le (K := chargeFree μ Λ)
    (M := supportedL2 (Measure.pi fun _ : E ↦ μ) {U | U e ∈ S}) (T := {Λ.src e, Λ.dst e})
    (fun v hv x hx ↦ starProjection_mem_invariantL2 _ hSe (fun (k : G) (U : E → G) ↦ by
      rw [mem_insert, mem_singleton, not_or] at hv
      have h5 : gaugeAct (Λ := Λ) (Pi.mulSingle v k) U e = U e := by
        rw [gaugeAct, Pi.mulSingle_eq_of_ne (Ne.symm hv.1), Pi.mulSingle_eq_of_ne (Ne.symm hv.2),
          one_mul, inv_one, mul_one]
      change gaugeAct (Λ := Λ) (Pi.mulSingle v k) U e ∈ S ↔ _
      rw [h5]
      exact Iff.rfl) hx) f
  rw [sum_singleton] at h1
  rw [sum_empty, add_zero] at h2 h3
  have h5 : ∑ v ∈ {Λ.src e, Λ.dst e}, ‖(chargeFree μ Λ v).starProjection f‖ ^ 2 ≤
      ‖(chargeFree μ Λ (Λ.src e)).starProjection f‖ ^ 2 +
        ‖(chargeFree μ Λ (Λ.dst e)).starProjection f‖ ^ 2 := by
    by_cases h6 : Λ.src e = Λ.dst e
    · rw [h6, insert_eq_of_mem (mem_singleton_self _), sum_singleton]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [sum_pair h6]
  have e1 := mul_le_mul_of_nonneg_left h1 ha
  have e2 := mul_le_mul_of_nonneg_left h2 hb
  have e3 := mul_le_mul_of_nonneg_left h3 hh
  have e4 := mul_le_mul_of_nonneg_left (h4.trans (add_le_add_right h5 _)) hJ
  unfold twoFieldForm linkTerms
  linarith

/-- **An orthogonal vector with a low energy**, for an infinite compact group. -/
theorem exists_orthogonal_le [T2Space G] [Infinite G] (hB : MeasurableSet B) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) (e : E) (f : 𝓛²) :
    ∃ f' : 𝓛², ‖f'‖ = ‖f‖ ∧ ⟪f, f'⟫_ℂ = 0 ∧ twoFieldForm μ Λ plaq B a b J h f' ≤
      twoFieldForm μ Λ plaq B a b J h f + linkTerms μ Λ a J e f := by
  let := TopologicalSpace.metrizableSpaceMetric G
  have : PolishSpace G := inferInstance
  obtain ⟨S, hS, h1⟩ := exists_half_weight (measurePreserving_eval (fun _ : E ↦ μ) e)
    measure_singleton_eq_zero f
  exact ⟨_, LinearIsometryEquiv.norm_map _ _, inner_reflection_eq_zero h1,
    twoFieldForm_reflection_le hB ha hb hJ hh e hS f⟩

omit [DecidableEq E] [Fintype V] in
/-- No charge at the end of a link and a value in `B` are nearly exclusive. -/
theorem chargeFree_dst_nearlyAligned (hB : MeasurableSet B) {e : E} (he : Λ.src e ≠ Λ.dst e)
    {f g : 𝓛²} (hf : f ∈ chargeFree μ Λ (Λ.dst e)) (hg : g ∈ nearlyAligned μ B e) :
    ‖⟪f, g⟫_ℂ‖ ^ 2 ≤ μ.real B * ‖f‖ ^ 2 * ‖g‖ ^ 2 := by
  refine sq_norm_inner_le (ν := μ) _ (measurable_vertexAct _) (measurable_pi_apply e hB)
    measureReal_nonneg (fun U ↦ ?_) hf hg
  rw [ofReal_measureReal]
  have h := measure_mul_inv_mul_mem (μ := μ) hB (U e) 1
  simp only [mul_one] at h
  simpa [gaugeAct, Pi.mulSingle_eq_of_ne he] using h.le

omit [Fintype V] in
/-- **The terms of a link are small** if nearly all links have values in `B`. -/
theorem exists_link_le [Nonempty E] (hB : MeasurableSet B) (hΛ : ∀ e, Λ.src e ≠ Λ.dst e)
    (ha : 0 ≤ a) (hJ : 0 ≤ J) {f : 𝓛²} (hf : ‖f‖ = 1) {ε : ℝ}
    (hε : excitedMean (nearlyAligned (E := E) μ B) f ≤ ε) :
    ∃ e, linkTerms μ Λ a J e f ≤ (a + 2 * J) * (√(μ.real B) + √ε) ^ 2 := by
  have h1 : ∑ e, ‖f - (nearlyAligned (E := E) μ B e).starProjection f‖ ^ 2 ≤ ∑ _e : E, ε := by
    change excitedForm _ f ≤ _
    rw [excitedForm_eq_mul, hf, sum_const, card_univ, nsmul_eq_mul, one_pow, mul_one]
    exact mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg _)
  obtain ⟨e, -, h2⟩ := exists_le_of_sum_le univ_nonempty h1
  have h3 : ‖f - (nearlyAligned (E := E) μ B e).starProjection f‖ ≤ √ε :=
    Real.le_sqrt_of_sq_le h2
  have key : ∀ (K : Submodule ℂ 𝓛²) [K.HasOrthogonalProjection],
      (∀ x ∈ K, ∀ y ∈ nearlyAligned (E := E) μ B e,
        ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ μ.real B * ‖x‖ ^ 2 * ‖y‖ ^ 2) →
          ‖K.starProjection f‖ ^ 2 ≤ (√(μ.real B) + √ε) ^ 2 := fun K _ hK ↦ by
    have h4 := sq_norm_projection_le measureReal_nonneg hK f
    rw [hf, one_pow, mul_one] at h4
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖K.starProjection f‖ = ‖K.starProjection ((nearlyAligned μ B e).starProjection f) +
          K.starProjection (f - (nearlyAligned μ B e).starProjection f)‖ := by
          rw [← map_add, add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add (Real.le_sqrt_of_sq_le h4)
          ((K.norm_starProjection_apply_le _).trans h3)
  refine ⟨e, ?_⟩
  have k1 := mul_le_mul_of_nonneg_left (key _ fun x hx y hy ↦ fluxFree_nearlyAligned hB hx hy) ha
  have k2 := mul_le_mul_of_nonneg_left (add_le_add
    (key _ fun x hx y hy ↦ chargeFree_nearlyAligned hB (hΛ e) hx hy)
    (key _ fun x hx y hy ↦ chargeFree_dst_nearlyAligned hB (hΛ e) hx hy)) hJ
  unfold linkTerms
  linarith

/-- **The bound from above for the gap.** See the module docstring. -/
theorem exists_low_plane [T2Space G] [Infinite G] [Nonempty E] (hB : MeasurableSet B)
    (hΛ : ∀ e, Λ.src e ≠ Λ.dst e) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {ε : ℝ}
    (H : ∀ η > 0, ∃ f : 𝓛², ‖f‖ = 1 ∧ twoFieldForm μ Λ plaq B a b J h f ≤
      lowestEnergy μ Λ plaq B ⊤ a b J h + η ∧
        excitedMean (nearlyAligned (E := E) μ B) f ≤ ε) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : Submodule ℂ 𝓛², Module.finrank ℂ W = 2 ∧ ∀ f ∈ W, twoFieldForm μ Λ plaq B a b J h f ≤
      (lowestEnergy μ Λ plaq B ⊤ a b J h + (a + 2 * J) * (√(μ.real B) + √ε) ^ 2 + δ) *
        ‖f‖ ^ 2 := by
  have h0 : ∀ f : 𝓛², (⟪f, (twoFieldOp μ Λ plaq B a b J h).toLinearMap f⟫_ℂ).re =
      twoFieldForm μ Λ plaq B a b J h f := re_inner_twoFieldOp
  obtain ⟨η, hη, h1⟩ := exists_plane_of_orthogonal
    (T := (twoFieldOp μ Λ plaq B a b J h).toLinearMap)
    (E := lowestEnergy μ Λ plaq B ⊤ a b J h) (B := (a + 2 * J) * (√(μ.real B) + √ε) ^ 2)
    (fun f ↦ by
      rw [h0]
      exact lowestValue_mul_le (twoFieldForm_nonneg ha hb hJ hh) trivial) (by positivity) hδ
  obtain ⟨f, hf, h2, h3⟩ := H η hη
  obtain ⟨e, h4⟩ := exists_link_le hB hΛ ha hJ hf h3
  obtain ⟨f', h5, h6, h7⟩ := exists_orthogonal_le (Λ := Λ) (plaq := plaq) hB ha hb hJ hh e f
  simp only [h0] at h1
  exact h1 f f' hf (h5.trans hf) h6 h2 (by linarith)

end LGT.CompactGroup

end
