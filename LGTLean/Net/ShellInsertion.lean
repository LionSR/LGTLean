/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GroupClusters

/-!
# Insertions in random clusters of a finite abelian group

Configurations `σ : V → B` with values in a finite abelian group, and for every element `e` a
homomorphism `r e` to `B`; an open element asks for `r e σ = 0`. An *insertion* changes the
conditions to `r e σ = φ e` and multiplies with a character `χ` of the configurations.

* `LGT.GroupClusters.ins`: the insertion as a function of the open elements, the sum of `χ` over the
  solutions of the changed conditions divided by the number of the solutions of the old ones.
* `LGT.GroupClusters.sum_ins_eq`: **the partition function with an insertion is the mean of this
  function in the same law.** Its modulus is at most one (`LGT.GroupClusters.norm_ins_le`).
* `LGT.GroupClusters.HasCutoff`: every configuration that satisfies the open conditions in a shell
  `K' \ K` can be continued from `K` to the outside such that it vanishes outside of `K'`.
* `LGT.GroupClusters.ins_mul`: **then the product of an insertion in `K` and one outside of `K'` is
  the product of the two functions**, and `LGT.GroupClusters.ins_inter`: the first one depends on
  the elements of `K'` only.
* `LGT.GroupClusters.norm_mean_ins_sub_le`: **so the mean of the product is the product of the
  means, up to the probability that a shell does not cut off, and the influence of the outside of a
  larger set `B` on the elements of `K'`.**

No monotonicity is used. This file belongs in QICLean.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.GroupClusters

open SpinClusters FactorClusters

variable {V E B : Type*} [AddCommGroup B] [Finite B] [Fintype V] [DecidableEq V] [Fintype B]
  [Fintype E] [DecidableEq E] {r : E → (V → B) →+ B} {φ φ₁ φ₂ : E → B}
  {χ χ₁ χ₂ : AddChar (V → B) ℂ} {O : Finset E}

variable (r) in
/-- The subgroups of the conditions. -/
def kernels (e : E) : AddSubgroup (V → B) := (r e).ker

theorem mem_solutions_kernels {σ : V → B} :
    σ ∈ solutions (kernels r) O ↔ ∀ e ∈ O, r e σ = 0 := mem_solutions

open scoped Classical in
variable (r φ χ) in
/-- **The insertion as a function of the open elements.** -/
def ins (O : Finset E) : ℂ :=
  (∑ σ : V → B, if ∀ e ∈ O, r e σ = φ e then χ σ else 0) / (countFactor (kernels r) O : ℝ)

theorem countFactor_ne_zero : ((countFactor (kernels r) O : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 ((countFactor (kernels r)).pos O).ne'

theorem ins_eq_zero (h : ¬∃ σ, ∀ e ∈ O, r e σ = φ e) : ins r φ χ O = 0 := by
  classical
  rw [ins, sum_eq_zero fun σ _ ↦ ite_eq_right fun h' ↦ h ⟨σ, h'⟩, zero_div]

open scoped Classical in
/-- **The value of an insertion**, from one solution. -/
theorem ins_eq {σ₀ : V → B} (h : ∀ e ∈ O, r e σ₀ = φ e) : ins r φ χ O =
    if ∀ δ, (∀ e ∈ O, r e δ = 0) → χ δ = 1 then χ σ₀ else 0 := by
  let H := solutions (kernels r) O
  let ψ : AddChar H ℂ := χ.compAddMonoidHom H.subtype
  have h1 : ∑ σ : V → B, (if ∀ e ∈ O, r e σ = φ e then χ σ else 0) = χ σ₀ * ∑ δ : H, ψ δ := by
    rw [← Equiv.sum_comp (Equiv.addLeft σ₀)]
    have h2 : ∀ δ : V → B, (∀ e ∈ O, r e (Equiv.addLeft σ₀ δ) = φ e) ↔ δ ∈ H := fun δ ↦ by
      rw [mem_solutions_kernels]
      refine forall₂_congr fun e he ↦ ?_
      rw [Equiv.coe_addLeft, map_add, h e he, add_eq_left]
    simp only [h2]
    rw [← sum_filter, mul_sum, sum_subtype (p := (· ∈ H)) _ fun δ ↦ by
      rw [mem_filter]; exact and_iff_right (mem_univ δ)]
    exact sum_congr rfl fun δ _ ↦ χ.map_add_eq_mul _ _
  have h3 : (countFactor (kernels r) O : ℝ) = Fintype.card H := by
    change (Nat.card H : ℝ) = _
    rw [Nat.card_eq_fintype_card]
  have h4 : ψ = 0 ↔ ∀ δ, (∀ e ∈ O, r e δ = 0) → χ δ = 1 := by
    constructor
    · intro h5 δ hδ
      have h6 := DFunLike.congr_fun h5 (⟨δ, mem_solutions_kernels.2 hδ⟩ : H)
      exact h6
    · intro h5
      ext δ
      exact h5 δ (mem_solutions_kernels.1 δ.property)
  have hc : ((Fintype.card H : ℝ) : ℂ) ≠ 0 := by
    rw [← h3]
    exact countFactor_ne_zero
  rw [ins, h1, h3, AddChar.sum_eq_ite]
  simp only [h4]
  split_ifs
  · push_cast at hc ⊢
    exact mul_div_cancel_right₀ _ hc
  · rw [mul_zero, zero_div]

theorem norm_ins_le : ‖ins r φ χ O‖ ≤ 1 := by
  classical
  by_cases h : ∃ σ, ∀ e ∈ O, r e σ = φ e
  · obtain ⟨σ, h⟩ := h
    rw [ins_eq h]
    split_ifs
    · exact (χ.norm_apply σ).le
    · simp
  · rw [ins_eq_zero h]
    simp

open scoped Classical in
/-- **The partition function with an insertion.** -/
theorem sum_ins_eq (p : E → ℝ) : ∑ σ : V → B, χ σ *
    ∏ e, (((if r e σ = φ e then p e else 0) + (1 - p e) : ℝ) : ℂ) =
      ∑ O, ins r φ χ O * (FactorClusters.weight (countFactor (kernels r)) p O : ℂ) := by
  have h1 : ∀ O : Finset E, ins r φ χ O *
      (FactorClusters.weight (countFactor (kernels r)) p O : ℂ) =
        ∑ σ : V → B, χ σ * (if ∀ e ∈ O, r e σ = φ e then (bernoulli p O : ℂ) else 0) := fun O ↦ by
    rw [ins, FactorClusters.weight, Complex.ofReal_mul, mul_comm (bernoulli p O : ℂ), ← mul_assoc,
      div_mul_cancel₀ _ countFactor_ne_zero, sum_mul]
    exact sum_congr rfl fun σ _ ↦ by split_ifs <;> simp
  rw [sum_congr rfl fun O _ ↦ h1 O, sum_comm]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [← mul_sum, ← Complex.ofReal_prod, prod_add, powerset_univ, Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl fun O _ ↦ ?_
  have h2 : bernoulli p O = (∏ e ∈ O, p e) * ∏ e ∈ univ \ O, (1 - p e) := by
    rw [bernoulli, prod_ite, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff]
  split_ifs with h
  · rw [h2]
    congr 2
    exact prod_congr rfl fun e he ↦ ite_eq_left (h e he)
  · have h3 : ∃ e ∈ O, r e σ ≠ φ e := by
      by_contra! h4
      exact h h4
    obtain ⟨e, he, h4⟩ := h3
    rw [prod_eq_zero he (ite_eq_right h4), zero_mul, Complex.ofReal_zero]

/-! ### Shells -/

variable (r) in
/-- **The shell `K' \ K` cuts off**: a configuration that satisfies the open conditions in the shell
can be changed outside of `K`, whose links are in `Λ`, such that it still satisfies them, and all
conditions outside of `K'`, and vanishes outside of `Λ'`. -/
def HasCutoff (K K' : Finset E) (Λ Λ' : Set V) (O : Finset E) : Prop :=
  ∀ τ : V → B, (∀ e ∈ O, e ∈ K' → e ∉ K → r e τ = 0) → ∃ σ : V → B, (∀ v ∈ Λ, σ v = τ v) ∧
    (∀ e ∈ O, e ∈ K' → e ∉ K → r e σ = 0) ∧ (∀ e, e ∉ K' → r e σ = 0) ∧ ∀ v ∉ Λ', σ v = 0

variable {K K' : Finset E} {Λ Λ' : Set V}

/-- The continuation of a solution with the changes `φ₁` in `K`. -/
theorem HasCutoff.exists_solution (h : HasCutoff r K K' Λ Λ' O)
    (hK : ∀ e ∈ K, ∀ σ σ' : V → B, (∀ v ∈ Λ, σ v = σ' v) → r e σ = r e σ')
    (hφ₁ : ∀ e ∉ K, φ₁ e = 0) {τ : V → B} (hτ : ∀ e ∈ O, e ∈ K' → r e τ = φ₁ e)
    (hKK : K ⊆ K') : ∃ σ : V → B, (∀ v ∈ Λ, σ v = τ v) ∧ (∀ e ∈ O, r e σ = φ₁ e) ∧
      ∀ v ∉ Λ', σ v = 0 := by
  obtain ⟨σ, h1, h2, h3, h4⟩ := h τ fun e he he' heK ↦ (hτ e he he').trans (hφ₁ e heK)
  refine ⟨σ, h1, fun e he ↦ ?_, h4⟩
  by_cases heK : e ∈ K
  · rw [hK e heK σ τ h1, hτ e he (hKK heK)]
  · rw [hφ₁ e heK]
    by_cases he' : e ∈ K'
    exacts [h2 e he he' heK, h3 e he']

/-- **The insertion in `K` depends on the elements of `K'` only.** -/
theorem ins_inter (h : HasCutoff r K K' Λ Λ' O)
    (hK : ∀ e ∈ K, ∀ σ σ' : V → B, (∀ v ∈ Λ, σ v = σ' v) → r e σ = r e σ')
    (hφ₁ : ∀ e ∉ K, φ₁ e = 0) (hχ₁ : ∀ σ σ' : V → B, (∀ v ∈ Λ, σ v = σ' v) → χ₁ σ = χ₁ σ')
    (hKK : K ⊆ K') : ins r φ₁ χ₁ (O ∩ K') = ins r φ₁ χ₁ O := by
  classical
  by_cases h0 : ∃ τ, ∀ e ∈ O ∩ K', r e τ = φ₁ e
  · obtain ⟨τ, hτ⟩ := h0
    obtain ⟨σ, h1, h2, -⟩ := h.exists_solution hK hφ₁
      (fun e he he' ↦ hτ e (mem_inter.2 ⟨he, he'⟩)) hKK
    rw [ins_eq hτ, ins_eq h2, hχ₁ σ τ h1]
    refine if_congr ⟨fun h3 δ hδ ↦ h3 δ fun e he ↦ hδ e (mem_inter.1 he).1, fun h3 δ hδ ↦ ?_⟩
      rfl rfl
    obtain ⟨δ', h4, h5, -⟩ := h.exists_solution (φ₁ := 0) hK (fun _ _ ↦ rfl)
      (fun e he he' ↦ hδ e (mem_inter.2 ⟨he, he'⟩)) hKK
    rw [← hχ₁ δ' δ h4]
    exact h3 δ' h5
  · rw [ins_eq_zero h0, ins_eq_zero fun ⟨σ, hσ⟩ ↦
      h0 ⟨σ, fun e he ↦ hσ e (mem_inter.1 he).1⟩]

/-- **An insertion in `K` and one outside of `K'` factorize.** -/
theorem ins_mul (h : HasCutoff r K K' Λ Λ' O)
    (hK : ∀ e ∈ K, ∀ σ σ' : V → B, (∀ v ∈ Λ, σ v = σ' v) → r e σ = r e σ')
    (hφ₁ : ∀ e ∉ K, φ₁ e = 0) (hχ₁ : ∀ σ σ' : V → B, (∀ v ∈ Λ, σ v = σ' v) → χ₁ σ = χ₁ σ')
    (hφ₂ : ∀ e ∈ K', φ₂ e = 0) (hχ₂ : ∀ σ : V → B, (∀ v ∉ Λ', σ v = 0) → χ₂ σ = 1)
    (hKK : K ⊆ K') : ins r (φ₁ + φ₂) (χ₁ * χ₂) O = ins r φ₁ χ₁ O * ins r φ₂ χ₂ O := by
  classical
  have hmul : ∀ σ, (χ₁ * χ₂) σ = χ₁ σ * χ₂ σ := fun σ ↦ mul_apply _ _ _
  by_cases h0 : ∃ σ, ∀ e ∈ O, r e σ = (φ₁ + φ₂) e
  · obtain ⟨σ₀, hσ₀⟩ := h0
    -- the solution as a sum
    obtain ⟨σ₁, h1, h2, h3⟩ := h.exists_solution (τ := σ₀) hK hφ₁ (fun e he he' ↦ by
      rw [hσ₀ e he, Pi.add_apply, hφ₂ e he', add_zero]) hKK
    have h4 : ∀ e ∈ O, r e (σ₀ - σ₁) = φ₂ e := fun e he ↦ by
      rw [map_sub, hσ₀ e he, h2 e he, Pi.add_apply, add_sub_cancel_left]
    have h5 : (χ₁ * χ₂) σ₀ = χ₁ σ₁ * χ₂ (σ₀ - σ₁) := by
      have h6 := χ₂.map_add_eq_mul (σ₀ - σ₁) σ₁
      rw [sub_add_cancel, hχ₂ σ₁ h3, mul_one] at h6
      rw [hmul, h6, hχ₁ σ₀ σ₁ fun v hv ↦ (h1 v hv).symm]
    -- the two characters are trivial separately
    have h7 : (∀ δ, (∀ e ∈ O, r e δ = 0) → (χ₁ * χ₂) δ = 1) ↔
        (∀ δ, (∀ e ∈ O, r e δ = 0) → χ₁ δ = 1) ∧ ∀ δ, (∀ e ∈ O, r e δ = 0) → χ₂ δ = 1 := by
      constructor
      · intro h8
        have h9 : ∀ δ, (∀ e ∈ O, r e δ = 0) → χ₁ δ = 1 := fun δ hδ ↦ by
          obtain ⟨δ', h10, h11, h12⟩ := h.exists_solution (φ₁ := 0) hK (fun _ _ ↦ rfl)
            (fun e he _ ↦ hδ e he) hKK
          have h13 := h8 δ' h11
          rw [hmul, hχ₂ δ' h12, mul_one] at h13
          rw [← h13]
          exact hχ₁ δ δ' fun v hv ↦ (h10 v hv).symm
        refine ⟨h9, fun δ hδ ↦ ?_⟩
        have h13 := h8 δ hδ
        rwa [hmul, h9 δ hδ, one_mul] at h13
      · rintro ⟨h8, h9⟩ δ hδ
        rw [hmul, h8 δ hδ, h9 δ hδ, one_mul]
    rw [ins_eq hσ₀, ins_eq h2, ins_eq h4, h5]
    simp only [h7]
    split_ifs with h8 h9 h10 <;> simp_all
  · rw [ins_eq_zero h0]
    by_cases h1 : ∃ σ, ∀ e ∈ O, r e σ = φ₁ e
    · by_cases h2 : ∃ σ, ∀ e ∈ O, r e σ = φ₂ e
      · obtain ⟨σ₁, h1⟩ := h1
        obtain ⟨σ₂, h2⟩ := h2
        exact (h0 ⟨σ₁ + σ₂, fun e he ↦ by rw [map_add, h1 e he, h2 e he, Pi.add_apply]⟩).elim
      · rw [ins_eq_zero h2, mul_zero]
    · rw [ins_eq_zero h1, zero_mul]

/-! ### Complex means -/

omit [AddCommGroup B] [Finite B] [Fintype V] [DecidableEq V] [Fintype B] in
theorem mean_outerValues_eq_of_agree' {f : ClusterFactor E} {p : E → ℝ} {K η : Finset E}
    {F G : Finset E → ℝ} (h : ∀ A ⊆ K, F (A ∪ η \ K) = G (A ∪ η \ K)) :
    FactorClusters.mean f (outerValues K p η) F = FactorClusters.mean f (outerValues K p η) G := by
  rw [FactorClusters.mean, FactorClusters.mean, sum_outerValues, sum_outerValues]
  congr 1
  exact sum_congr rfl fun A hA ↦ by rw [h A (mem_powerset.1 hA)]

section Mean

variable {f : ClusterFactor E} {p : E → ℝ}

variable (f p) in
/-- The mean of a function with complex values. -/
def cmean (F : Finset E → ℂ) : ℂ :=
  (∑ O, F O * (FactorClusters.weight f p O : ℂ)) / ((∑ O, FactorClusters.weight f p O : ℝ) : ℂ)

theorem cmean_eq (F : Finset E → ℂ) : cmean f p F =
    (FactorClusters.mean f p fun O ↦ (F O).re : ℂ) +
      (FactorClusters.mean f p fun O ↦ (F O).im : ℂ) * Complex.I := by
  rw [cmean, FactorClusters.mean, FactorClusters.mean, Complex.ofReal_div, Complex.ofReal_div,
    div_mul_eq_mul_div, ← add_div]
  congr 1
  push_cast
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun O _ ↦ ?_
  conv_lhs => rw [← Complex.re_add_im (F O)]
  ring

theorem cmean_sub (F G : Finset E → ℂ) :
    cmean f p (fun O ↦ F O - G O) = cmean f p F - cmean f p G := by
  simp only [cmean, sub_mul, sum_sub_distrib, sub_div]

theorem cmean_mul_const (F : Finset E → ℂ) (c : ℂ) :
    cmean f p (fun O ↦ F O * c) = cmean f p F * c := by
  rw [cmean, cmean, div_mul_eq_mul_div, sum_mul]
  congr 1
  exact sum_congr rfl fun O _ ↦ by ring

variable (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1)

include hp hp1

theorem norm_cmean_le {F : Finset E → ℂ} {g : Finset E → ℝ} (h : ∀ O, ‖F O‖ ≤ g O) :
    ‖cmean f p F‖ ≤ FactorClusters.mean f p g := by
  have hZ := FactorClusters.sum_weight_pos_of_mem (f := f) hp hp1
  rw [cmean, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le, FactorClusters.mean]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (sum_le_sum fun O _ ↦ ?_)) hZ.le
  have hw := FactorClusters.weight_nonneg (f := f) hp hp1 O
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
  exact mul_le_mul_of_nonneg_right (h O) hw

theorem norm_cmean_le_one {F : Finset E → ℂ} (h : ∀ O, ‖F O‖ ≤ 1) : ‖cmean f p F‖ ≤ 1 :=
  (norm_cmean_le hp hp1 h).trans (FactorClusters.mean_const hp hp1 1).le

omit hp hp1 in
open scoped Classical in
/-- **The influence of the outside of `B`** on a function of the elements of `K' ⊆ B`. -/
theorem norm_cmean_outer_sub_le (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) {B' K' : Finset E}
    {F : Finset E → ℂ} (hF : ∀ O, F (O ∩ K') = F O) (hF1 : ∀ O, ‖F O‖ ≤ 1) (η : Finset E) :
    ‖cmean f (outerValues B' p η) F - cmean f (outerValues B' p ∅) F‖ ≤
      4 * ∑ e ∈ K', (FactorClusters.openProb f (outerValues B' p η) e -
        FactorClusters.openProb f (outerValues B' p ∅) e) := by
  have h0 := outerValues_nonneg B' hp ∅
  have h1 := outerValues_le_one B' hp1 η
  have h01 := fun e ↦ outerValues_mono (p := p) B' (empty_subset η) e
  set S := ∑ e ∈ K', (FactorClusters.openProb f (outerValues B' p η) e -
    FactorClusters.openProb f (outerValues B' p ∅) e) with hS
  have key : ∀ G : Finset E → ℝ, (∀ O, G (O ∩ K') = G O) → (∀ O, |G O| ≤ 1) →
      |FactorClusters.mean f (outerValues B' p η) G -
        FactorClusters.mean f (outerValues B' p ∅) G| ≤ 2 * S := fun G hG hG1 ↦ by
    have h2 : ∀ s : ℝ, |s| = 1 → s * (FactorClusters.mean f (outerValues B' p η) G -
        FactorClusters.mean f (outerValues B' p ∅) G) ≤ 2 * S := fun s hs ↦ by
      have h3 : ∀ O, |s * G O| ≤ 1 := fun O ↦ by rw [abs_mul, hs, one_mul]; exact hG1 O
      have h4 := FactorClusters.sum_shell_le (f := f) (Q := K')
        (H := fun O ↦ 1 / 2 + s / 2 * G O) h0 h1 h01
        (fun O ↦ by have := (abs_le.1 (h3 O)).1; linarith)
        (fun O ↦ by have := (abs_le.1 (h3 O)).2; linarith)
        (fun O O' h ↦ by rw [← hG O, ← hG O', h])
      rw [FactorClusters.mean_add, FactorClusters.mean_add, FactorClusters.mean_const_mul,
        FactorClusters.mean_const_mul,
        FactorClusters.mean_const (outerValues_nonneg B' hp _) (outerValues_le_one B' hp1 _),
        FactorClusters.mean_const (outerValues_nonneg B' hp _) (outerValues_le_one B' hp1 _)] at h4
      linarith
    rw [abs_le]
    have h5 := h2 1 (by norm_num)
    have h6 := h2 (-1) (by norm_num)
    constructor <;> linarith
  have h7 := key (fun O ↦ (F O).re) (fun O ↦ by rw [hF]) fun O ↦
    (Complex.abs_re_le_norm _).trans (hF1 O)
  have h8 := key (fun O ↦ (F O).im) (fun O ↦ by rw [hF]) fun O ↦
    (Complex.abs_im_le_norm _).trans (hF1 O)
  rw [cmean_eq, cmean_eq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
    mul_one, sub_zero, add_zero, zero_add]
  linarith

/-- **Decoupling of a function in `B` from one of the elements outside of `B`.** -/
theorem norm_cmean_mul_sub_le {B' : Finset E} {F G : Finset E → ℂ} (hG : ∀ O, G (O \ B') = G O)
    (hG1 : ∀ O, ‖G O‖ ≤ 1) {M : ℂ} {δ : ℝ}
    (h : ∀ η, ‖cmean f (outerValues B' p η) F - M‖ ≤ δ) :
    ‖cmean f p (fun O ↦ F O * G O) - M * cmean f p G‖ ≤ δ := by
  classical
  have hZ := FactorClusters.sum_weight_pos_of_mem (f := f) hp hp1
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (h ∅)
  -- the conditional mean
  have tower : ∑ O, F O * G O * (FactorClusters.weight f p O : ℂ) =
      ∑ O, cmean f (outerValues B' p (O \ B')) F * G O * (FactorClusters.weight f p O : ℂ) := by
    have hre : ∀ g : Finset E → ℝ, ∑ O, g O * FactorClusters.weight f p O =
        ∑ O, FactorClusters.mean f (outerValues B' p (O \ B')) g * FactorClusters.weight f p O :=
      fun g ↦ FactorClusters.sum_mul_weight_eq_outer B' hp hp1 g
    have hcx : ∀ g : Finset E → ℂ, ∑ O, g O * (FactorClusters.weight f p O : ℂ) =
        ∑ O, cmean f (outerValues B' p (O \ B')) g * (FactorClusters.weight f p O : ℂ) := fun g ↦ by
      have h1 := congrArg (fun x : ℝ ↦ (x : ℂ)) (hre fun O ↦ (g O).re)
      have h2 := congrArg (fun x : ℝ ↦ (x : ℂ)) (hre fun O ↦ (g O).im)
      push_cast at h1 h2
      simp only [cmean_eq, add_mul, sum_add_distrib]
      rw [← h1]
      have h3 : ∀ O, (FactorClusters.mean f (outerValues B' p (O \ B')) (fun O ↦ (g O).im) : ℂ) *
          Complex.I * (FactorClusters.weight f p O : ℂ) = (FactorClusters.mean f
            (outerValues B' p (O \ B')) (fun O ↦ (g O).im) : ℂ) *
              (FactorClusters.weight f p O : ℂ) * Complex.I := fun O ↦ by ring
      rw [sum_congr rfl fun O _ ↦ h3 O, ← sum_mul, ← h2, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun O _ ↦ ?_
      conv_lhs => rw [← Complex.re_add_im (g O)]
      ring
    rw [hcx]
    refine sum_congr rfl fun O _ ↦ ?_
    congr 1
    rw [← cmean_mul_const]
    -- the second function is constant under the conditional law
    have h4 : ∀ A ⊆ B', G (A ∪ (O \ B') \ B') = G O := fun A hA ↦ by
      rw [← hG (A ∪ (O \ B') \ B'), ← hG O]
      congr 1
      ext e
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h5 | h5, h6⟩
        exacts [(h6 (hA h5)).elim, ⟨h5.1.1, h6⟩]
      · rintro ⟨h5, h6⟩
        exact ⟨.inr ⟨⟨h5, h6⟩, h6⟩, h6⟩
    have h5 := mean_outerValues_eq_of_agree' (f := f) (p := p) (K := B') (η := O \ B')
      (F := fun O' ↦ (F O' * G O).re) (G := fun O' ↦ (F O' * G O').re) fun A hA ↦ by
        rw [h4 A hA]
    have h6 := mean_outerValues_eq_of_agree' (f := f) (p := p) (K := B') (η := O \ B')
      (F := fun O' ↦ (F O' * G O).im) (G := fun O' ↦ (F O' * G O').im) fun A hA ↦ by
        rw [h4 A hA]
    rw [cmean_eq, cmean_eq, h5, h6]
  have h5 : cmean f p (fun O ↦ F O * G O) - M * cmean f p G = cmean f p fun O ↦
      (cmean f (outerValues B' p (O \ B')) F - M) * G O := by
    rw [cmean, tower, ← cmean, mul_comm M, ← cmean_mul_const, ← cmean_sub]
    congr 1
    funext O
    ring
  rw [h5]
  refine (norm_cmean_le hp hp1 (g := fun _ ↦ δ) fun O ↦ ?_).trans
    (FactorClusters.mean_const hp hp1 δ).le
  rw [norm_mul]
  calc _ ≤ δ * 1 := mul_le_mul (h _) (hG1 O) (norm_nonneg _) hδ
    _ = δ := mul_one δ

end Mean

/-! ### Two insertions -/

open scoped Classical in
/-- **Two distant insertions decouple.** `K i ⊆ K' i` are the shells around the insertions; `β` is
a bound for the probability that a shell does not cut off, and `ι` one for the influence of the
outside of `B' ⊇ K' 1` on the elements of `K' 1`. The set `K' 2` is outside of `B'`. -/
theorem norm_mean_ins_sub_le {p : E → ℝ} (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1)
    {K₁ K₁' K₂ K₂' B' : Finset E} {Λ₁ Λ₁' Λ₂ Λ₂' : Set V} {β ι : ℝ}
    (hKK₁ : K₁ ⊆ K₁') (hKK₂ : K₂ ⊆ K₂') (hdisj : Disjoint K₂' B') (hdisj' : Disjoint K₂ K₁')
    (hK₁ : ∀ e ∈ K₁, ∀ σ σ' : V → B, (∀ v ∈ Λ₁, σ v = σ' v) → r e σ = r e σ')
    (hK₂ : ∀ e ∈ K₂, ∀ σ σ' : V → B, (∀ v ∈ Λ₂, σ v = σ' v) → r e σ = r e σ')
    (hφ₁ : ∀ e ∉ K₁, φ₁ e = 0) (hφ₂ : ∀ e ∉ K₂, φ₂ e = 0)
    (hχ₁ : ∀ σ σ' : V → B, (∀ v ∈ Λ₁, σ v = σ' v) → χ₁ σ = χ₁ σ')
    (hχ₂ : ∀ σ σ' : V → B, (∀ v ∈ Λ₂, σ v = σ' v) → χ₂ σ = χ₂ σ') (hΛ : Disjoint Λ₂ Λ₁')
    (hbad₁ : FactorClusters.mean (countFactor (kernels r)) p
      (fun O ↦ if HasCutoff r K₁ K₁' Λ₁ Λ₁' O then 0 else 1) ≤ β)
    (hbad₂ : FactorClusters.mean (countFactor (kernels r)) p
      (fun O ↦ if HasCutoff r K₂ K₂' Λ₂ Λ₂' O then 0 else 1) ≤ β)
    (hι : ∀ η, ∑ e ∈ K₁',
      (FactorClusters.openProb (countFactor (kernels r)) (outerValues B' p η) e -
        FactorClusters.openProb (countFactor (kernels r)) (outerValues B' p ∅) e) ≤ ι) :
    ‖cmean (countFactor (kernels r)) p (ins r (φ₁ + φ₂) (χ₁ * χ₂)) -
      cmean (countFactor (kernels r)) p (ins r φ₁ χ₁) *
        cmean (countFactor (kernels r)) p (ins r φ₂ χ₂)‖ ≤ 8 * β + 8 * ι := by
  set f := countFactor (kernels r) with hf
  set I₁ : Finset E → ℂ := fun O ↦ ins r φ₁ χ₁ (O ∩ K₁') with hI₁
  set I₂ : Finset E → ℂ := fun O ↦ ins r φ₂ χ₂ (O ∩ K₂') with hI₂
  set b₁ : Finset E → ℝ := fun O ↦ if HasCutoff r K₁ K₁' Λ₁ Λ₁' O then 0 else 1 with hb₁
  set b₂ : Finset E → ℝ := fun O ↦ if HasCutoff r K₂ K₂' Λ₂ Λ₂' O then 0 else 1 with hb₂
  have hb₁0 : ∀ O, 0 ≤ b₁ O := fun O ↦ by simp only [hb₁]; split_ifs <;> norm_num
  have hb₂0 : ∀ O, 0 ≤ b₂ O := fun O ↦ by simp only [hb₂]; split_ifs <;> norm_num
  have hn₁ : ∀ O, ‖I₁ O‖ ≤ 1 := fun O ↦ norm_ins_le
  have hn₂ : ∀ O, ‖I₂ O‖ ≤ 1 := fun O ↦ norm_ins_le
  -- the insertions and the local functions
  have h1 : ‖cmean f p (ins r φ₁ χ₁) - cmean f p I₁‖ ≤ 2 * β := by
    rw [← cmean_sub]
    refine (norm_cmean_le hp hp1 (g := fun O ↦ 2 * b₁ O) fun O ↦ ?_).trans ?_
    · by_cases h : HasCutoff r K₁ K₁' Λ₁ Λ₁' O
      · rw [show I₁ O = ins r φ₁ χ₁ O from ins_inter h hK₁ hφ₁ hχ₁ hKK₁, sub_self, norm_zero]
        exact mul_nonneg zero_le_two (hb₁0 O)
      · have : b₁ O = 1 := ite_eq_right h
        rw [this]
        have := norm_sub_le (ins r φ₁ χ₁ O) (I₁ O)
        have := hn₁ O
        have := norm_ins_le (r := r) (φ := φ₁) (χ := χ₁) (O := O)
        linarith
    · rw [FactorClusters.mean_const_mul]
      linarith
  have h2 : ‖cmean f p (ins r φ₂ χ₂) - cmean f p I₂‖ ≤ 2 * β := by
    rw [← cmean_sub]
    refine (norm_cmean_le hp hp1 (g := fun O ↦ 2 * b₂ O) fun O ↦ ?_).trans ?_
    · by_cases h : HasCutoff r K₂ K₂' Λ₂ Λ₂' O
      · rw [show I₂ O = ins r φ₂ χ₂ O from ins_inter h hK₂ hφ₂ hχ₂ hKK₂, sub_self, norm_zero]
        exact mul_nonneg zero_le_two (hb₂0 O)
      · have : b₂ O = 1 := ite_eq_right h
        rw [this]
        have := norm_sub_le (ins r φ₂ χ₂ O) (I₂ O)
        have := hn₂ O
        have := norm_ins_le (r := r) (φ := φ₂) (χ := χ₂) (O := O)
        linarith
    · rw [FactorClusters.mean_const_mul]
      linarith
  have h3 : ‖cmean f p (ins r (φ₁ + φ₂) (χ₁ * χ₂)) - cmean f p fun O ↦ I₁ O * I₂ O‖ ≤ 4 * β := by
    rw [← cmean_sub]
    refine (norm_cmean_le hp hp1 (g := fun O ↦ 2 * b₁ O + 2 * b₂ O) fun O ↦ ?_).trans ?_
    · by_cases h : HasCutoff r K₁ K₁' Λ₁ Λ₁' O ∧ HasCutoff r K₂ K₂' Λ₂ Λ₂' O
      · have h4 : ins r (φ₁ + φ₂) (χ₁ * χ₂) O = I₁ O * I₂ O := by
          rw [ins_mul h.1 hK₁ hφ₁ hχ₁ (fun e he ↦ hφ₂ e fun h' ↦ disjoint_left.1 hdisj' h' he)
            (fun σ hσ ↦ by
              rw [hχ₂ σ 0 fun v hv ↦ hσ v (Set.disjoint_left.1 hΛ hv), AddChar.map_zero_eq_one])
            hKK₁]
          exact congrArg₂ (· * ·) (ins_inter h.1 hK₁ hφ₁ hχ₁ hKK₁).symm
            (ins_inter h.2 hK₂ hφ₂ hχ₂ hKK₂).symm
        rw [h4, sub_self, norm_zero]
        have := hb₁0 O
        have := hb₂0 O
        positivity
      · have h5 : 1 ≤ b₁ O + b₂ O := by
          rcases not_and_or.1 h with h' | h'
          · have : b₁ O = 1 := ite_eq_right h'
            have := hb₂0 O
            linarith
          · have : b₂ O = 1 := ite_eq_right h'
            have := hb₁0 O
            linarith
        have h6 := norm_sub_le (ins r (φ₁ + φ₂) (χ₁ * χ₂) O) (I₁ O * I₂ O)
        have h7 : ‖I₁ O * I₂ O‖ ≤ 1 := by
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (hn₂ O)).trans (hn₁ O)
        have := norm_ins_le (r := r) (φ := φ₁ + φ₂) (χ := χ₁ * χ₂) (O := O)
        linarith
    · rw [FactorClusters.mean_add, FactorClusters.mean_const_mul, FactorClusters.mean_const_mul]
      linarith
  -- the local functions
  set M := cmean f (outerValues B' p ∅) I₁ with hM
  have h4 : ∀ η, ‖cmean f (outerValues B' p η) I₁ - M‖ ≤ 4 * ι := fun η ↦
    (norm_cmean_outer_sub_le hp hp1 (K' := K₁') (fun O ↦ by
      simp only [hI₁, inter_assoc, inter_self]) hn₁ η).trans
        (mul_le_mul_of_nonneg_left (hι η) (by norm_num))
  have h5 : ‖cmean f p (fun O ↦ I₁ O * I₂ O) - M * cmean f p I₂‖ ≤ 4 * ι :=
    norm_cmean_mul_sub_le hp hp1 (fun O ↦ by
      simp only [hI₂]
      congr 1
      ext e
      simp only [mem_inter, mem_sdiff]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, disjoint_left.1 hdisj h.2⟩, h.2⟩⟩) hn₂ h4
  have h6 : ‖cmean f p I₁ - M‖ ≤ 4 * ι := by
    have h7 := norm_cmean_mul_sub_le (G := fun _ ↦ 1) hp hp1 (fun _ ↦ rfl) (fun _ ↦ by simp) h4
    have h8 : cmean f p (fun _ ↦ 1) = 1 := by
      rw [cmean]
      simp only [one_mul]
      rw [← Complex.ofReal_sum, div_self]
      exact Complex.ofReal_ne_zero.2 (FactorClusters.sum_weight_pos_of_mem hp hp1).ne'
    simpa only [mul_one, h8] using h7
  have hm₁ : ‖cmean f p I₁‖ ≤ 1 := norm_cmean_le_one hp hp1 hn₁
  have hm₂ : ‖cmean f p I₂‖ ≤ 1 := norm_cmean_le_one hp hp1 hn₂
  have hm₂' : ‖cmean f p (ins r φ₂ χ₂)‖ ≤ 1 := norm_cmean_le_one hp hp1 fun O ↦ norm_ins_le
  have e : cmean f p (ins r (φ₁ + φ₂) (χ₁ * χ₂)) -
      cmean f p (ins r φ₁ χ₁) * cmean f p (ins r φ₂ χ₂) =
        (cmean f p (ins r (φ₁ + φ₂) (χ₁ * χ₂)) - cmean f p fun O ↦ I₁ O * I₂ O) +
        (cmean f p (fun O ↦ I₁ O * I₂ O) - M * cmean f p I₂) -
        (cmean f p I₁ - M) * cmean f p I₂ -
        (cmean f p (ins r φ₁ χ₁) - cmean f p I₁) * cmean f p (ins r φ₂ χ₂) -
        cmean f p I₁ * (cmean f p (ins r φ₂ χ₂) - cmean f p I₂) := by ring
  have g1 : ‖(cmean f p I₁ - M) * cmean f p I₂‖ ≤ 4 * ι := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hm₂).trans h6
  have g2 : ‖(cmean f p (ins r φ₁ χ₁) - cmean f p I₁) * cmean f p (ins r φ₂ χ₂)‖ ≤ 2 * β := by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hm₂').trans h1
  have g3 : ‖cmean f p I₁ * (cmean f p (ins r φ₂ χ₂) - cmean f p I₂)‖ ≤ 2 * β := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hm₁).trans h2
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _) _).trans ?_
  linarith

end LGT.GroupClusters

end
