/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Locality

/-!
# Restricting a generator of spectral flow to regions

`g : Geometry V D m` is a pseudodistance `g.dist` with natural values on the finite set `V` of
sites, such that every closed ball of radius `r` has at most `D (1 + r) ^ m` points.
`HasTerms 𝔄 g M H` means `H = ∑ x, T x`, where each `T x` is self-adjoint, lies in the algebra of
the ball of radius one about `x`, and has norm at most `M`, for a net `𝔄` of local algebras in a
finite-dimensional C*-algebra. If `H` and `F` are of this form, `s > 0` and `p ≥ 1`, the generator
`G = generator p s H F` of the spectral flow is a sum of self-adjoint terms on balls of all radii
(`shell`). For a region `R` let `Y R` be the sum of the terms whose ball is contained in `R`. Then
`Y R` is self-adjoint, lies in the algebra of `R`, and `Y univ = G`.

`HasTail 𝔄 ω C O` means `‖[X, O]‖ ≤ C ‖X‖ ∑ x ∈ Z, ω x` for every finite region `Z` and every `X` in
the algebra of `Z`. For a weight `ω` such that the terms have strength at most `J` (`IsShellWeight`)
we prove, with constants independent of `R` and `K`:

* evolution by `Y R` for the time `u` multiplies the constant of every tail by at most
  `exp (2 J |u|)`;
* if `O` has the tail `C ω`, then `‖[Y (R ∩ K) - Y R, O]‖ ≤ C J ∑ x ∉ K, ω x` (`ControlsOmission`).

The family `Y` does not depend on the weight. Two kinds of weights are admissible for a distance
coordinate `ρ`: with `κ = rateBase s D m M`, the weight `exp (-(κ / p) ρ ^ (p / (p + 1)))`, with the
strength `generatorStrength s D m M`, and the weight `exp (-(κ / 2) ρ ^ (1 / 2))`, which does not
depend on the filter index `p`, with the strength `coarseStrength s D m M`.

## Main definitions

* `ManyBody.SpectralFlow.ControlsOmission`: the commutator bound for omitted terms.
* `ManyBody.SpectralFlow.IsShellWeight`: the admissible weights.
* `ManyBody.SpectralFlow.IsCutGenerator`: a family `Y` with the properties above.

## Main results

* `ManyBody.SpectralFlow.Geometry.IsDistance.isShellWeight`,
  `ManyBody.SpectralFlow.Geometry.IsDistance.isShellWeight_coarse`: the two weights.
* `ManyBody.SpectralFlow.HasTerms.exists_cutGenerator`: existence of the family `Y`.
-/

open Finset ProductFormula SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

section

variable {A ι V : Type*} [CStarAlgebra A] [DecidableEq V] {𝔄 : LocalNet ℂ V A}
  {ω : V → ℝ} {C J : ℝ} {O : A}

/-- For every observable `O` with the tail `C ω`, `C ≥ 0`, the commutator with `Y - X` satisfies
`‖[Y - X, O]‖ ≤ C J ∑ x ∉ K, ω x`. In the applications `Y` is obtained from `X` by omitting the
terms that are not contained in the region `K`. -/
def ControlsOmission (𝔄 : LocalNet ℂ V A) (ω : V → ℝ) (J : ℝ) (K : Finset V)
    (Y X : A) [Fintype V] : Prop :=
  ∀ {C : ℝ} {O : A}, 0 ≤ C → HasTail 𝔄 ω C O → ‖⁅Y - X, O⁆‖ ≤ C * (J * ∑ x ∈ Kᶜ, ω x)

variable [Fintype V] [Fintype ι] {S : ι → Finset V} {T : ι → A}

/-- Let the terms `T i`, localized in `S i`, have strength at most `J` for the weight `ω ≥ 0`.
Omitting the terms whose regions are not contained in `K` changes the commutator with an observable
of tail `C ω` by at most `C J ∑ x ∉ K, ω x`. -/
theorem HasStrength.controlsOmission (h : HasStrength ω J S T)
    (hω : ∀ x, 0 ≤ ω x) (hS : ∀ i, T i ∈ 𝔄.region (S i)) (K : Finset V) :
    ControlsOmission 𝔄 ω J K (∑ i with Disjoint (S i) Kᶜ, T i) (∑ i, T i) := by
  intro C O hC hO
  have he : (∑ i with Disjoint (S i) Kᶜ, T i) - ∑ i, T i =
      -(∑ i with ¬Disjoint (S i) Kᶜ, T i) := by
    rw [← sum_filter_add_sum_filter_not univ (fun i ↦ Disjoint (S i) Kᶜ) T]
    abel
  rw [he, Ring.lie_def, neg_mul, mul_neg, neg_sub_neg, norm_sub_rev]
  simp only [sum_mul, mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  refine le_trans (sum_le_sum (fun i _ ↦ hO _ _ (hS i))) ?_
  have h1 := mul_le_mul_of_nonneg_left (h.region hω Kᶜ) hC
  simpa only [mul_sum, mul_assoc] using h1

variable {p m : ℕ} {s D M : ℝ} {g : Geometry V D m} {H F : A}

theorem generatorStrength_nonneg (hs : 0 < s) (hD : 0 ≤ D) (m : ℕ) (hM : 0 ≤ M) :
    0 ≤ generatorStrength s D m M := by
  have := prefactor_nonneg hs hD m hM
  unfold generatorStrength totalStrength
  exact mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)

end

variable {A V : Type*} [CStarAlgebra A] [Fintype V] [DecidableEq V]
  {𝔄 : LocalNet ℂ V A} {p m : ℕ} {D s M : ℝ} {g : Geometry V D m} {ω : V → ℝ} {J : ℝ}

/-- The weight `ω ≥ 0` is admissible with the strength `J ≥ 0`: every family of terms on balls whose
norms obey the bound for the terms of the generator of the spectral flow (`IsLocal.norm_shell_le`)
has strength at most `J` for `ω`. -/
structure IsShellWeight (A : Type*) [CStarAlgebra A] (g : Geometry V D m)
    (p : ℕ) (s M : ℝ) (ω : V → ℝ) (J : ℝ) : Prop where
  /-- The weight is nonnegative. -/
  nonneg : ∀ x, 0 ≤ ω x
  /-- The strength is nonnegative. -/
  strength_nonneg : 0 ≤ J
  /-- Terms `T r x` on the balls of radius `r + 1`, `r < N`, bounded as the terms of the generator,
  have strength at most `J`, for every `N`. -/
  bound : ∀ N (T : ℕ → V → A), (∀ r x, ‖T r x‖ ≤ prefactor s D m M *
      shellBound (rate p s D m M) (kernelExponent p) (rateBase s D m M) (kernelExponent 1) r) →
    HasStrength ω J (fun i : Fin N × V ↦ g.ball i.2 (i.1.val + 1)) (fun i ↦ T i.1.val i.2)

/-- For a distance coordinate `ρ`, the weight `exp (-(κ / p) ρ ^ (p / (p + 1)))`,
`κ = rateBase s D m M`, is admissible with the strength `generatorStrength s D m M`. -/
theorem Geometry.IsDistance.isShellWeight (A : Type*) [CStarAlgebra A]
    (hp : 1 ≤ p) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M)
    {ρ : V → ℕ} (hρ : g.IsDistance ρ) :
    IsShellWeight A g p s M (weight ρ (rate p s D m M) (kernelExponent p))
      (generatorStrength s D m M) :=
  ⟨weight_nonneg _ _ _, generatorStrength_nonneg hs hD m hM, fun N _ hT ↦
    hρ.hasStrength_shells hD (prefactor_nonneg hs hD m hM)
      (rate_pos hp hs D m hM) (kernelExponent_pos hp) (kernelExponent_le_one p)
      (rate_le_rateBase hp hs D m hM) (kernelExponent_pos le_rfl) N hT⟩

/-- The strength of the generator for the weight `exp (-(κ / 2) ρ ^ (1 / 2))`,
`κ = rateBase s D m M`. It does not depend on the filter index `p`. -/
def coarseStrength (s D : ℝ) (m : ℕ) (M : ℝ) : ℝ :=
  totalStrength D m (prefactor s D m M) (rateBase s D m M / 2) (kernelExponent 1)

theorem coarseStrength_nonneg (hs : 0 < s) (hD : 0 ≤ D) (m : ℕ) (hM : 0 ≤ M) :
    0 ≤ coarseStrength s D m M := by
  have := prefactor_nonneg hs hD m hM
  unfold coarseStrength totalStrength
  exact mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)

/-- **A weight independent of the filter index.** For a distance coordinate `ρ`, the weight
`exp (-(κ / 2) ρ ^ (1 / 2))`, `κ = rateBase s D m M`, is admissible with the strength
`coarseStrength s D m M`, for every `p ≥ 1`. -/
theorem Geometry.IsDistance.isShellWeight_coarse (A : Type*) [CStarAlgebra A]
    (hp : 1 ≤ p) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M)
    {ρ : V → ℕ} (hρ : g.IsDistance ρ) :
    IsShellWeight A g p s M (weight ρ (rateBase s D m M / 2) (kernelExponent 1))
      (coarseStrength s D m M) := by
  have hP := prefactor_nonneg hs hD m hM
  have ha := rate_pos hp hs D m hM
  have hb := rateBase_pos hs D m hM
  refine ⟨weight_nonneg _ _ _, coarseStrength_nonneg hs hD m hM, fun N T hT ↦
    hρ.hasStrength_shells hD hP (half_pos hb) (kernelExponent_pos le_rfl) (kernelExponent_le_one 1)
      le_rfl (kernelExponent_pos le_rfl) N (T := T) fun r x ↦ (hT r x).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hP
  rw [shellBound, shellBound, Real.exp_le_exp]
  linarith [show 0 ≤ 2 * rate p s D m M * (r : ℝ) ^ kernelExponent p by positivity]

private theorem HasStrength.cut {ι : Type*} [Fintype ι] {S : ι → Finset V} {T : ι → A}
    (h : HasStrength ω J S T) (hω : ∀ x, 0 ≤ ω x) (R : Finset V) :
    HasStrength ω J S (fun i ↦ if Disjoint (S i) Rᶜ then T i else 0) := by
  intro x
  refine le_trans (sum_le_sum fun i _ ↦ ?_) (h x)
  dsimp only
  split
  · exact le_rfl
  rw [norm_zero, zero_mul]
  exact mul_nonneg (norm_nonneg _) (sum_nonneg fun y _ ↦ hω y)

/-- The family `Y R`, indexed by the regions `R`, consists of restrictions of the generator `G`:
`Y R` is a self-adjoint element of the algebra of `R`, `Y univ = G`, and for every admissible weight
the bounds for propagation and for a further restriction hold with the strength of the weight. -/
structure IsCutGenerator (𝔄 : LocalNet ℂ V A) (g : Geometry V D m)
    (p : ℕ) (s M : ℝ) (G : A) (Y : Finset V → A) : Prop where
  /-- The restriction to the whole system is the generator itself. -/
  full : Y univ = G
  /-- The restriction to `R` lies in the algebra of `R`. -/
  mem : ∀ R, Y R ∈ 𝔄.region R
  /-- Every restriction is self-adjoint. -/
  selfAdjoint : ∀ R, IsSelfAdjoint (Y R)
  /-- Evolution by `Y R` for the time `u` multiplies the constant of a tail by at most
  `exp (2 J |u|)`. -/
  propagate : ∀ {ω J}, IsShellWeight A g p s M ω J → ∀ (R : Finset V) {C : ℝ} {O : A},
    0 ≤ C → HasTail 𝔄 ω C O → ∀ u,
      HasTail 𝔄 ω (Real.exp (2 * J * |u|) * C) (LGT.PeriodicAverage.flow (Y R) u O)
  /-- Passing from `Y R` to `Y (R ∩ K)` changes the commutator with an observable of tail `C ω` by
  at most `C J ∑ x ∉ K, ω x`. -/
  compare : ∀ {ω J}, IsShellWeight A g p s M ω J → ∀ R K,
    ControlsOmission 𝔄 ω J K (Y (R ∩ K)) (Y R)

/-- **Existence of compatible restrictions.** Let `H` and `F` be sums of terms of range one and norm
at most `M` in a finite-dimensional algebra, `p ≥ 1` and `s > 0`. There is a family `Y` of
restrictions of the generator `generator p s H F` to all regions in the sense of `IsCutGenerator`.
It is chosen before the weight, the observable and the second region. -/
theorem HasTerms.exists_cutGenerator [FiniteDimensional ℂ A] {H F : A}
    (h : HasTerms 𝔄 g M H) (hF : HasTerms 𝔄 g M F)
    (hp : 1 ≤ p) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M) :
    ∃ Y, IsCutGenerator 𝔄 g p s M (generator p s H F) Y := by
  classical
  obtain ⟨T, hT, rfl⟩ := h
  obtain ⟨B, hB, rfl⟩ := hF
  obtain ⟨N, hN⟩ := g.exists_radius
  let S := fun i : Fin (N + 1) × V ↦ g.ball i.2 (i.1.val + 1)
  let L := fun i : Fin (N + 1) × V ↦ shell p s g T B i.1.val i.2
  let Z := fun (R : Finset V) i ↦ if Disjoint (S i) Rᶜ then L i else 0
  have hZ (R i) : Z R i ∈ 𝔄.region (S i) := by
    unfold Z
    split
    · exact hT.shell_mem hB hp hs ..
    · exact zero_mem _
  have hz (R i) : IsSelfAdjoint (Z R i) := by
    unfold Z
    split
    · exact hT.shell_selfAdjoint hB ..
    · exact IsSelfAdjoint.zero _
  have hJ {ω J} (hw : IsShellWeight A g p s M ω J) (R : Finset V) :
      HasStrength ω J S (Z R) :=
    (hw.bound (N + 1) _ (hT.norm_shell_le hB hp hs hD hM)).cut hw.nonneg R
  refine ⟨fun R ↦ ∑ i, Z R i, ?_, ?_, fun R ↦ isSelfAdjoint_sum _ (fun i _ ↦ hz R i),
    fun hw R _ _ hC hO ↦ hO.flow hC hw.nonneg (hJ hw R) (hz R) (hZ R), ?_⟩
  · rw [hT.generator_eq hp hs B hN]
    simp [Z, L]
  · intro R
    refine sum_mem fun i _ ↦ ?_
    by_cases hi : Disjoint (S i) Rᶜ
    · refine 𝔄.mem_region_of_subset ?_ (hZ R i)
      exact fun x hx ↦ not_not.1 fun hne ↦ disjoint_left.1 hi hx (mem_compl.2 hne)
    · simp [Z, hi]
  · intro ω J hw R K
    have he : ∑ i, Z (R ∩ K) i = ∑ i with Disjoint (S i) Kᶜ, Z R i := by
      rw [sum_filter]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [Z, compl_inter, disjoint_union_right]
      split_ifs <;> grind
    rw [he]
    intro C O hC hO
    exact (hJ hw R).controlsOmission hw.nonneg (hZ R) K hC hO

/-- Under the same hypotheses there is, for a given region `K`, a self-adjoint `Y` in the algebra of
`K` such that for every distance coordinate `ρ` and every `O` with the tail `C ω`,
`ω = exp (-(κ / p) ρ ^ (p / (p + 1)))`, the commutators of `O` with `Y` and with the generator
differ by at most `C · generatorStrength s D m M · ∑ x ∉ K, ω x`. -/
theorem HasTerms.exists_restriction [FiniteDimensional ℂ A] {H F : A}
    (h : HasTerms 𝔄 g M H) (hF : HasTerms 𝔄 g M F)
    (hp : 1 ≤ p) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M) (K : Finset V) :
    ∃ Y ∈ 𝔄.region K, IsSelfAdjoint Y ∧ ∀ ρ, g.IsDistance ρ →
      ControlsOmission 𝔄 (weight ρ (rate p s D m M) (kernelExponent p))
        (generatorStrength s D m M) K Y (generator p s H F) := by
  obtain ⟨Y, hY⟩ := h.exists_cutGenerator hF hp hs hD hM
  refine ⟨Y K, hY.mem K, hY.selfAdjoint K, fun ρ hρ ↦ ?_⟩
  have he : univ ∩ K = K := univ_inter _
  intro C O hC hO
  have hf := hY.compare (hρ.isShellWeight A hp hs hD hM) univ K hC hO
  rwa [he, hY.full] at hf

end ManyBody.SpectralFlow

end
