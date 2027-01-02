/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.HiggsPhases
import LGTLean.Net.FirstGap

/-!
# No path with a uniform gap out of the deconfined phase

The toric code in two fields `H_L(κ, h)`, with fixed `b, J`, on the `L × L` torus, and the `ℤ₂`
gauge theory with dynamical charges to which it is unitarily equivalent on the gauge-invariant
states. `LGT.HasFirstGap` is the distance of the two lowest energies, with multiplicity.

Let `S` be a connected set of parameters `(κ, h)` with a point of topological order and a point `q`
in the strong fields, `√(q₁² + q₂²) > 96 e (b + J)`.

* `LGT.Z2.exists_firstGap_eq` — **for every `0 < δ < √(q₁² + q₂²)` and all large `L` there is a
  point of `S` at which the two lowest energies have exactly the distance `δ`.**
* `LGT.Z2.exists_not_uniform` — **if `S` is compact, there is a point `r` of `S` such that no
  neighbourhood of `r` in `S` has a uniform gap structure**: for all constants `C`, `c > 0`,
  `g > 0`, `L₀` there are points of `S` arbitrarily near to `r` and sizes `L ≥ L₀` at which there
  are neither four levels within `C e^{-cL}` with the gap `g` above them, nor one ground state with
  the gap `g`.
* `LGT.Z2.exists_higgs_firstGap_eq` — the first statement for the gauge theory with dynamical
  charges, on the gauge-invariant states.

*Proof.* For a fixed `L` the two lowest energies are continuous functions of `(κ, h)`. Their
distance is at most `2 C e^{-cL}` at the point with topological order and at least `√(q₁² + q₂²)` at
`q`, so it takes every value between them on `S`. If all points of a compact `S` had neighbourhoods
with uniform constants, finitely many of these would suffice, and for a small `δ` and a large `L` no
point of `S` could have the distance `δ`.

**What is not proved here.** The point in the first statement may depend on `L`. The second
statement excludes these two uniform structures near `r`; it does not say that the gap closes at `r`
in the limit `L → ∞`, nor that the energy of the ground state is singular there.

## Main definitions

* `LGT.Z2.pointMatrix`, `LGT.Z2.HasOneLevel`.
-/

open Set Filter Topology

set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement

/-! ### The first gap as a continuous function -/

section Matrix

variable (L : ℕ) [NeZero L] (b J : ℝ)

local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ

/-- The matrix of the Hamiltonian at the point `p` of the parameters. -/
def pointMatrix (p : ℝ × ℝ) : Matrix 𝒞 𝒞 ℂ :=
  ((p.1 * Fintype.card ((ZMod L × ZMod L) × Bool)) • (1 : Matrix 𝒞 𝒞 ℝ) +
    QubitField.fieldMatrix (plaquetteSet L) (starSet L) p.1 p.2 b J).map ((↑) : ℝ → ℂ)

theorem isHermitian_pointMatrix (p : ℝ × ℝ) : (pointMatrix L b J p).IsHermitian := by
  rw [pointMatrix, ← twoFieldMatrix_eq]
  have h1 : (-(chargedMatrix (L := L) p.1 b J + p.2 • ∑ e, linkZMatrix e)).IsHermitian :=
    ((isHermitian_chargedMatrix _ _ _).add
      (isHermitian_sum_linkZMatrix.smul (IsSelfAdjoint.all p.2))).neg
  refine Matrix.IsHermitian.ext fun i j ↦ ?_
  have h2 := h1.apply i j
  rw [star_trivial] at h2
  rw [Matrix.map_apply, Matrix.map_apply, h2, Complex.star_def, Complex.conj_ofReal]

theorem continuous_pointMatrix : Continuous (pointMatrix L b J) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [pointMatrix, QubitField.fieldMatrix, Matrix.map_apply, Matrix.add_apply,
    Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem linkEquiv_twoField_pointMatrix (p : ℝ × ℝ)
    (φ : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) :
    linkEquiv L (twoFieldHamiltonian L p.1 b J p.2 φ) =
      (pointMatrix L b J p).mulVec (linkEquiv L φ) := by
  have h1 : pointMatrix L b J p = ((p.1 * Fintype.card ((ZMod L × ZMod L) × Bool) : ℝ) : ℂ) •
      (1 : Matrix 𝒞 𝒞 ℂ) + (QubitField.fieldMatrix (plaquetteSet L) (starSet L)
        p.1 p.2 b J).map ((↑) : ℝ → ℂ) := by
    ext g g'
    simp only [pointMatrix, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply]
    push_cast
    split_ifs <;> simp
  rw [linkEquiv_twoFieldHamiltonian, h1, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- **The distance of the two lowest energies is a continuous function of the two fields.** -/
theorem exists_continuous_firstGap : ∃ f : ℝ × ℝ → ℝ, Continuous f ∧ ∀ p : ℝ × ℝ,
    HasFirstGap ⊤ (twoFieldHamiltonian L p.1 b J p.2) (f p) := by
  have hF : 2 ≤ Module.finrank ℂ (EuclideanSpace ℂ 𝒞) := by
    rw [finrank_euclideanSpace, Fintype.card_pi]
    simp only [Finset.prod_const, Finset.card_univ]
    exact Nat.le_self_pow (Fintype.card_ne_zero (α := (ZMod L × ZMod L) × Bool)) 2
  let A : ℝ × ℝ → EuclideanSpace ℂ 𝒞 →L[ℂ] EuclideanSpace ℂ 𝒞 := fun p ↦
    Matrix.toEuclideanCLM (n := 𝒞) (𝕜 := ℂ) (pointMatrix L b J p)
  have hA : Continuous A := by
    have h1 : Continuous (Matrix.toEuclideanCLM (n := 𝒞) (𝕜 := ℂ)).toLinearEquiv.toLinearMap :=
      LinearMap.continuous_of_finiteDimensional _
    exact h1.comp (continuous_pointMatrix L b J)
  refine ⟨_, continuous_level_sub hA hF, fun p ↦ ?_⟩
  have hsymm : (A p : EuclideanSpace ℂ 𝒞 →ₗ[ℂ] EuclideanSpace ℂ 𝒞).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.2 (isHermitian_pointMatrix L b J p)
  refine (hasFirstGap_level hsymm hF).map
    ((WithLp.linearEquiv 2 ℂ (𝒞 → ℂ)).trans (linkEquiv L).symm).toLinearMap
    (LinearEquiv.injective _) ?_ fun x ↦ (linkEquiv L).injective ?_
  · rw [Submodule.map_top]
    exact LinearEquiv.range _
  · rw [linkEquiv_twoField_pointMatrix]
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl

end Matrix

/-! ### The two uniform structures -/

/-- One ground state with a gap of at least `g` on the `L × L` torus. -/
def HasOneLevel (L : ℕ) [NeZero L] (κ b J h g : ℝ) : Prop :=
  ∃ (E₀ : ℝ) (Ω : StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)), Ω ≠ 0 ∧
    twoFieldHamiltonian L κ b J h Ω = (E₀ : ℂ) • Ω ∧
    ∀ φ, φ ≠ 0 → ∀ μ : ℂ, twoFieldHamiltonian L κ b J h φ = μ • φ →
      ∃ x : ℝ, μ = x ∧ (φ ∈ Submodule.span ℂ {Ω} ∨ E₀ + g ≤ x)

/-- If there is one ground state with a gap `g > 0`, the distance of the two lowest energies is at
least `g`. -/
theorem HasOneLevel.le_firstGap {L : ℕ} [NeZero L] {κ b J h g δ : ℝ}
    (H : HasOneLevel L κ b J h g) (hg : 0 < g)
    (hδ : HasFirstGap ⊤ (twoFieldHamiltonian L κ b J h) δ) : g ≤ δ := by
  obtain ⟨E₀, Ω, hΩ, hE, hgap⟩ := H
  exact hδ.ge_of_unique hg trivial hΩ hE fun φ _ ↦ hgap φ

/-- Four levels within `ε` below a gap larger than `ε`: the first gap is at most `2 ε`. -/
theorem HasFourLevels.firstGap_le {L : ℕ} [NeZero L] {κ b J h C c g δ : ℝ}
    (H : HasFourLevels L κ b J h C c g) (hg : C * Real.exp (-(c * L)) < g)
    (hδ : HasFirstGap ⊤ (twoFieldHamiltonian L κ b J h) δ) :
    δ ≤ 2 * (C * Real.exp (-(c * L))) := by
  obtain ⟨E₀, E, ψ, hli, hψ, hgap⟩ := H
  set ε := C * Real.exp (-(c * L)) with hε
  have hε0 : 0 ≤ ε := (abs_nonneg _).trans (hψ 0).2
  refine hδ.le_of_levels (E := E₀) (ψ₀ := ψ 0) (ψ₁ := ψ 1) trivial trivial (hli.ne_zero 0)
    (fun h1 ↦ ?_) (hψ 0).1 (hψ 1).1 (by linarith [(abs_le.1 (hψ 0).2).2])
    (by linarith [(abs_le.1 (hψ 1).2).2]) fun φ _ hφ x hx ↦ ?_
  · refine hli.notMem_span_image (s := {0}) (x := 1) (by simp) ?_
    rwa [image_singleton]
  · obtain ⟨y, hy, h1⟩ := hgap φ hφ _ hx
    have hy' : x = y := by exact_mod_cast hy
    rcases h1 with h1 | h1
    · -- the energy is one of the four
      obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h1
      have h2 : ∑ i, (z i * ((E i : ℂ) - x)) • ψ i = 0 := by
        have h3 : twoFieldHamiltonian L κ b J h (∑ i, z i • ψ i) = (x : ℂ) • ∑ i, z i • ψ i := by
          rw [hz, hx]
        rw [map_sum, Finset.smul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at h3
        rw [← h3]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, (hψ i).1, smul_smul, smul_smul, ← sub_smul]
        congr 1
        ring
      have h3 := Fintype.linearIndependent_iff.1 hli _ h2
      obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hφ (by rw [← hz]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hcon i, zero_smul])
      have h4 : (E i : ℂ) = x := sub_eq_zero.1 ((mul_eq_zero.1 (h3 i)).resolve_left hi)
      have h5 : E i = x := by exact_mod_cast h4
      linarith [(abs_le.1 (hψ i).2).1]
    · linarith

theorem tendsto_exp_size (C : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun L : ℕ ↦ C * Real.exp (-(c * L))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℕ ↦ c * (L : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul C

/-! ### The paths out of the region -/

/-- **Every small distance of the two lowest energies occurs on every path from the topological
order to the strong fields**, for every large `L`. -/
theorem exists_firstGap_eq {b J : ℝ} (hb : 0 ≤ b) (hJ : 0 ≤ J) {S : Set (ℝ × ℝ)}
    (hS : IsPreconnected S) {p q : ℝ × ℝ} (hp : p ∈ S) (hq : q ∈ S)
    (hord : HasTwoFieldOrder p.1 b J p.2)
    (hstrong : 96 * Real.exp 1 * (b + J) < √(q.1 ^ 2 + q.2 ^ 2)) {δ : ℝ} (hδ : 0 < δ)
    (hδq : δ ≤ √(q.1 ^ 2 + q.2 ^ 2)) : ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ r ∈ S, HasFirstGap ⊤ (twoFieldHamiltonian L r.1 b J r.2) δ := by
  obtain ⟨C, c, g, hc, hg, L₀, hord⟩ := hord
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 ((tendsto_exp_size C hc).eventually
    (gt_mem_nhds (lt_min hg (half_pos hδ))))
  refine ⟨max L₀ L₁, fun L _ hL ↦ ?_⟩
  have h1 := hL₁ L ((le_max_right _ _).trans hL)
  obtain ⟨f, hf, hgap⟩ := exists_continuous_firstGap L b J
  have h2 : f p ≤ δ := by
    have h3 := (hord L ((le_max_left _ _).trans hL)).firstGap_le (h1.trans_le (min_le_left _ _))
      (hgap p)
    linarith [h1.trans_le (min_le_right g (δ / 2))]
  have h3 : δ ≤ f q := hδq.trans (HasOneLevel.le_firstGap
    (hasUniqueGap_of_lt (by rwa [abs_of_nonneg hb, abs_of_nonneg hJ]) L)
      (lt_of_le_of_lt (by positivity) hstrong) (hgap q))
  obtain ⟨r, hr, hrδ⟩ := hS.intermediate_value hp hq hf.continuousOn ⟨h2, h3⟩
  exact ⟨r, hr, hrδ ▸ hgap r⟩

/-- Let `S` be a compact connected set of parameters with a point with topological order and a
point with `√(q₁² + q₂²) > 96 e (b + J)`. There is a point `r ∈ S` such that for all `C`,
`c, g > 0` and `L₀` there are points of `S` arbitrarily near to `r` and sizes `L ≥ L₀` at which
there are neither four levels within `C e^{-cL}` with a gap `g` above them nor one ground state
with a gap `g`. -/
theorem exists_not_uniform {b J : ℝ} (hb : 0 ≤ b) (hJ : 0 ≤ J) {S : Set (ℝ × ℝ)}
    (hS : IsPreconnected S) (hScomp : IsCompact S) {p q : ℝ × ℝ} (hp : p ∈ S) (hq : q ∈ S)
    (hord : HasTwoFieldOrder p.1 b J p.2)
    (hstrong : 96 * Real.exp 1 * (b + J) < √(q.1 ^ 2 + q.2 ^ 2)) :
    ∃ r ∈ S, ∀ (C c g : ℝ) (L₀ : ℕ), 0 < c → 0 < g → ∃ᶠ r' in 𝓝[S] r,
      ∃ (L : ℕ) (_ : NeZero L), L₀ ≤ L ∧ ¬ HasFourLevels L r'.1 b J r'.2 C c g ∧
        ¬ HasOneLevel L r'.1 b J r'.2 g := by
  by_contra hcon
  push Not at hcon
  choose! C c g L₀ hc hg hloc using hcon
  -- finitely many neighbourhoods
  obtain ⟨t, ht, hcover⟩ := hScomp.elim_nhdsWithin_subcover
    (fun r ↦ {r' | ∀ (L : ℕ) (_ : NeZero L), L₀ r ≤ L →
      ¬ HasFourLevels L r'.1 b J r'.2 (C r) (c r) (g r) → HasOneLevel L r'.1 b J r'.2 (g r)})
    fun r hr ↦ hloc r hr
  have hq0 : 0 < √(q.1 ^ 2 + q.2 ^ 2) := lt_of_le_of_lt (by positivity) hstrong
  obtain ⟨δ, hδ1, hδ0, hδq⟩ : ∃ δ : ℝ, (∀ r ∈ t, δ < g r) ∧ 0 < δ ∧ δ ≤ √(q.1 ^ 2 + q.2 ^ 2) := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ r ∈ t, δ < g r := (eventually_all_finset t).2 fun r hr ↦
      nhdsWithin_le_nhds (gt_mem_nhds (hg r (ht r hr)))
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
    have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ √(q.1 ^ 2 + q.2 ^ 2) :=
      nhdsWithin_le_nhds (ge_mem_nhds hq0)
    exact (h1.and (h2.and h3)).exists
  obtain ⟨L₁, hL₁⟩ := exists_firstGap_eq hb hJ hS hp hq hord hstrong hδ0 hδq
  have h2 : ∀ᶠ L : ℕ in atTop, ∀ r ∈ t, L₀ r ≤ L ∧
      C r * Real.exp (-(c r * L)) < min (g r) (δ / 2) := (eventually_all_finset t).2 fun r hr ↦
    (eventually_ge_atTop _).and ((tendsto_exp_size (C r) (hc r (ht r hr))).eventually
      (gt_mem_nhds (lt_min (hg r (ht r hr)) (half_pos hδ0))))
  obtain ⟨L, h2, hL, hL1⟩ := (h2.and ((eventually_ge_atTop L₁).and (eventually_ge_atTop 1))).exists
  have hL0 : NeZero L := ⟨by omega⟩
  obtain ⟨r', hr', hgap⟩ := hL₁ L hL
  obtain ⟨r, hr, h3⟩ := mem_iUnion₂.1 (hcover hr')
  obtain ⟨h4, h5⟩ := h2 r hr
  by_cases h6 : HasFourLevels L r'.1 b J r'.2 (C r) (c r) (g r)
  · have h7 := h6.firstGap_le (h5.trans_le (min_le_left _ _)) hgap
    linarith [h5.trans_le (min_le_right (g r) (δ / 2))]
  · have h7 := (h3 L hL0 h4 h6).le_firstGap (hg r (ht r hr)) hgap
    linarith [hδ1 r hr]

/-- **The same for the `ℤ₂` gauge theory with dynamical charges**, on the gauge-invariant states:
on every connected set of couplings from the deconfined phase to the strong couplings the two lowest
energies have every small distance `δ > 0`, for all large `L`. -/
theorem exists_higgs_firstGap_eq {b J : ℝ} (hb : 0 ≤ b) (hJ : 0 ≤ J) {S : Set (ℝ × ℝ)}
    (hS : IsPreconnected S) {p q : ℝ × ℝ} (hp : p ∈ S) (hq : q ∈ S)
    (hord : HasHiggsOrder p.1 b J p.2)
    (hstrong : 96 * Real.exp 1 * (b + J) < √(q.1 ^ 2 + q.2 ^ 2)) {δ : ℝ} (hδ : 0 < δ)
    (hδq : δ ≤ √(q.1 ^ 2 + q.2 ^ 2)) : ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ r ∈ S, HasFirstGap (higgsPhysical L) (higgsHamiltonian L r.1 b J r.2) δ := by
  obtain ⟨L₀, H⟩ := exists_firstGap_eq hb hJ hS hp hq (hasHiggsOrder_iff.1 hord) hstrong hδ hδq
  refine ⟨L₀, fun L _ hL ↦ ?_⟩
  obtain ⟨r, hr, h1⟩ := H L hL
  refine ⟨r, hr, h1.map (unitaryGauge (squareTorus L)) (unitaryGauge_injective _) ?_
    (higgsHamiltonian_unitaryGauge L r.1 b J r.2)⟩
  rw [Submodule.map_top]
  exact range_unitaryGauge _

end LGT.Z2

end
