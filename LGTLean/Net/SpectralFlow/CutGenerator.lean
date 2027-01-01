/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Locality

/-!
# Compatible restrictions of one generator to all regions

Keep a term precisely when its support is contained in the new region. Cutting twice
agrees with cutting to the intersection. Both propagation and the cost of further cuts
then have the same bounds in every subsystem. The choice is independent of the weight,
so a near and a far estimate can be used on successive cuts of the same operator.

This belongs with spectral flow in QICLean once the local net interface settles.
-/

open Finset ProductFormula SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

section

variable {A ι V : Type*} [CStarAlgebra A] [DecidableEq V] {𝔄 : LocalNet ℂ V A}
  {ω : V → ℝ} {C J : ℝ} {O : A}

/-- A commutator estimate on the difference between a restricted generator and the full
one, for every input with the specified tail. -/
def ControlsOmission (𝔄 : LocalNet ℂ V A) (ω : V → ℝ) (J : ℝ) (K : Finset V)
    (Y X : A) [Fintype V] : Prop :=
  ∀ {C : ℝ} {O : A}, 0 ≤ C → HasTail 𝔄 ω C O → ‖⁅Y - X, O⁆‖ ≤ C * (J * ∑ x ∈ Kᶜ, ω x)

variable [Fintype V] [Fintype ι] {S : ι → Finset V} {T : ι → A}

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

/-- Any weight for which the shell estimates suffice for weighted propagation. -/
structure IsShellWeight (A : Type*) [CStarAlgebra A] (g : Geometry V D m)
    (p : ℕ) (s M : ℝ) (ω : V → ℝ) (J : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ω x
  strength_nonneg : 0 ≤ J
  bound : ∀ N (T : ℕ → V → A), (∀ r x, ‖T r x‖ ≤ prefactor s D m M *
      shellBound (rate p s D m M) (kernelExponent p) (rateBase s D m M) (kernelExponent 1) r) →
    HasStrength ω J (fun i : Fin N × V ↦ g.ball i.2 (i.1.val + 1)) (fun i ↦ T i.1.val i.2)

theorem Geometry.IsDistance.isShellWeight (A : Type*) [CStarAlgebra A]
    (hp : 1 ≤ p) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M)
    {ρ : V → ℕ} (hρ : g.IsDistance ρ) :
    IsShellWeight A g p s M (weight ρ (rate p s D m M) (kernelExponent p))
      (generatorStrength s D m M) :=
  ⟨weight_nonneg _ _ _, generatorStrength_nonneg hs hD m hM, fun N _ hT ↦
    hρ.hasStrength_shells hD (prefactor_nonneg hs hD m hM)
      (rate_pos hp hs D m hM) (kernelExponent_pos hp) (kernelExponent_le_one p)
      (rate_le_rateBase hp hs D m hM) (kernelExponent_pos le_rfl) N hT⟩

/-- A strength for square-root decay uniform even as the filter index grows. -/
def coarseStrength (s D : ℝ) (m : ℕ) (M : ℝ) : ℝ :=
  totalStrength D m (prefactor s D m M) (rateBase s D m M / 2) (kernelExponent 1)

theorem coarseStrength_nonneg (hs : 0 < s) (hD : 0 ≤ D) (m : ℕ) (hM : 0 ≤ M) :
    0 ≤ coarseStrength s D m M := by
  have := prefactor_nonneg hs hD m hM
  unfold coarseStrength totalStrength
  exact mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)

/-- **Second propagation estimate for exactly the same cuts.** Half of the fixed
square-root exponent pays for growth of the weight and half for summing the shells. -/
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

/-- A set-indexed family of generators with uniform propagation and cut comparisons. -/
structure IsCutGenerator (𝔄 : LocalNet ℂ V A) (g : Geometry V D m)
    (p : ℕ) (s M : ℝ) (G : A) (Y : Finset V → A) : Prop where
  full : Y univ = G
  mem : ∀ R, Y R ∈ 𝔄.region R
  selfAdjoint : ∀ R, IsSelfAdjoint (Y R)
  propagate : ∀ {ω J}, IsShellWeight A g p s M ω J → ∀ (R : Finset V) {C : ℝ} {O : A},
    0 ≤ C → HasTail 𝔄 ω C O → ∀ u,
      HasTail 𝔄 ω (Real.exp (2 * J * |u|) * C) (LGT.PeriodicAverage.flow (Y R) u O)
  compare : ∀ {ω J}, IsShellWeight A g p s M ω J → ∀ R K,
    ControlsOmission 𝔄 ω J K (Y (R ∩ K)) (Y R)

/-- **Simultaneous choice on all regions.** Neither the propagation weight nor the
tests nor the second cut need to be chosen before restricting the generator. -/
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

/-- **A single restricted generator for all tests.** No factor depending on the number of
retained shells or on the underlying dimension appears. -/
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
