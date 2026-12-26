/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IsingSimonLieb
import LGTLean.Net.RandomCluster

/-!
# Placeholder
-/

open Finset LGT.RandomCluster

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-! ### The random-cluster weights of the Ising model -/

section Expansion

variable (src dst : E → V)

/-- The configurations with equal spins at the two ends of a link. -/
def equalEnds (e : E) : Subgroup (V → ℤˣ) where
  carrier := {σ | σ (src e) = σ (dst e)}
  one_mem' := rfl
  mul_mem' {σ τ} h h' := by
    change σ (src e) * τ (src e) = σ (dst e) * τ (dst e)
    rw [show σ (src e) = σ (dst e) from h, show τ (src e) = τ (dst e) from h']
  inv_mem' {σ} h := by
    change (σ (src e))⁻¹ = (σ (dst e))⁻¹
    rw [show σ (src e) = σ (dst e) from h]

theorem mem_equalEnds {e : E} {σ : V → ℤˣ} :
    σ ∈ equalEnds src dst e ↔ σ (src e) = σ (dst e) := Iff.rfl

/-- The configurations with the spin `+1` on `B`. -/
def plus (B : Finset V) : Subgroup (V → ℤˣ) where
  carrier := {σ | ∀ b ∈ B, σ b = 1}
  one_mem' _ _ := rfl
  mul_mem' {σ τ} h h' b hb := by
    change σ b * τ b = 1
    rw [h b hb, h' b hb, one_mul]
  inv_mem' {σ} h b hb := by
    change (σ b)⁻¹ = 1
    rw [h b hb, inv_one]

theorem mem_plus {B : Finset V} {σ : V → ℤˣ} : σ ∈ plus B ↔ ∀ b ∈ B, σ b = 1 := Iff.rfl

theorem plus_empty : plus (∅ : Finset V) = ⊤ := by
  ext σ
  simp [mem_plus]

variable {src dst}

open scoped Classical in
/-- The indicator function of a character that is trivial on a subgroup. -/
def trivOn (χ : (V → ℤˣ) →* ℤˣ) (H : Subgroup (V → ℤˣ)) : ℝ := if ∀ σ ∈ H, χ σ = 1 then 1 else 0

theorem trivOn_nonneg (χ : (V → ℤˣ) →* ℤˣ) (H : Subgroup (V → ℤˣ)) : 0 ≤ trivOn χ H := by
  unfold trivOn
  split_ifs <;> norm_num

theorem trivOn_le_one (χ : (V → ℤˣ) →* ℤˣ) (H : Subgroup (V → ℤˣ)) : trivOn χ H ≤ 1 := by
  unfold trivOn
  split_ifs <;> norm_num

theorem trivOn_anti (χ : (V → ℤˣ) →* ℤˣ) {H H' : Subgroup (V → ℤˣ)} (h : H ≤ H') :
    trivOn χ H' ≤ trivOn χ H := by
  unfold trivOn
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 fun σ hσ ↦ h1 σ (h hσ)).elim
  · norm_num
  · exact le_rfl

open scoped Classical in
/-- The sum of a character over a subgroup. -/
theorem sum_character (χ : (V → ℤˣ) →* ℤˣ) (H : Subgroup (V → ℤˣ)) :
    ∑ σ with σ ∈ H, ((χ σ : ℤ) : ℝ) = trivOn χ H * Nat.card H := by
  have hcard : (Nat.card H : ℝ) = #{σ | σ ∈ H} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold trivOn
  split_ifs with h
  · rw [one_mul, hcard, sum_congr rfl fun σ hσ ↦ by rw [h σ (mem_filter.1 hσ).2]]
    simp
  · push Not at h
    obtain ⟨τ, hτ, hχ⟩ := h
    have h1 : χ τ = -1 := (Int.units_eq_one_or _).resolve_left hχ
    have h2 : ∑ σ with σ ∈ H, ((χ σ : ℤ) : ℝ) = ∑ σ with σ ∈ H, ((χ (σ * τ) : ℤ) : ℝ) := by
      refine (sum_equiv (Equiv.mulRight τ) (fun σ ↦ ?_) fun σ _ ↦ rfl).symm
      simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulRight]
      exact (H.mul_mem_cancel_right hτ).symm
    simp only [map_mul, h1, Units.val_mul, Units.val_neg, Units.val_one, mul_neg, mul_one,
      Int.cast_neg, sum_neg_distrib] at h2
    rw [zero_mul]
    linarith

variable (src dst) in
open scoped Classical in
/-- **The expansion in sets of open links.** -/
theorem sum_character_mul_prod (a : E → ℝ) (χ : (V → ℤˣ) →* ℤˣ) (D : Subgroup (V → ℤˣ)) :
    ∑ σ with σ ∈ D, ((χ σ : ℤ) : ℝ) * ∏ e, (1 + a e * if σ ∈ equalEnds src dst e then 1 else 0) =
      ∑ ω, trivOn χ (comp (equalEnds src dst) D ω) *
        RandomCluster.weight (equalEnds src dst) a D ω := by
  have h1 : ∀ σ : V → ℤˣ, ∏ e, (1 + a e * if σ ∈ equalEnds src dst e then (1 : ℝ) else 0) =
      ∑ ω : Finset E, (∏ e ∈ ω, a e) * if ∀ e ∈ ω, σ ∈ equalEnds src dst e then 1 else 0 :=
    fun σ ↦ by
      rw [prod_one_add, powerset_univ]
      refine sum_congr rfl fun ω _ ↦ ?_
      rw [prod_mul_distrib]
      congr 1
      split_ifs with h
      · exact prod_eq_one fun e he ↦ ite_eq_left (h e he)
      · push Not at h
        obtain ⟨e, he, h⟩ := h
        exact prod_eq_zero he (ite_eq_right h)
  simp only [h1, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ ↦ ?_
  have h2 := sum_character χ (comp (equalEnds src dst) D ω)
  have h3 : ∑ σ with σ ∈ D, ((χ σ : ℤ) : ℝ) * ((∏ e ∈ ω, a e) *
      if ∀ e ∈ ω, σ ∈ equalEnds src dst e then 1 else 0) =
        (∏ e ∈ ω, a e) * ∑ σ with σ ∈ comp (equalEnds src dst) D ω, ((χ σ : ℤ) : ℝ) := by
    simp only [mem_comp]
    rw [← filter_filter, sum_filter (p := fun σ ↦ ∀ e ∈ ω, σ ∈ equalEnds src dst e), mul_sum]
    refine sum_congr rfl fun σ _ ↦ ?_
    split_ifs <;> ring
  rw [h3, h2, RandomCluster.weight]
  ring

/-- The evaluation at a vertex. -/
def at' (x : V) : (V → ℤˣ) →* ℤˣ := Pi.evalMonoidHom _ x

/-- The mean of a character with the couplings `a_e = e^{2K_e} - 1` and the spins in `D`. -/
def clusterMean (src dst : E → V) (a : E → ℝ) (D : Subgroup (V → ℤˣ)) (χ : (V → ℤˣ) →* ℤˣ) : ℝ :=
  (∑ ω, trivOn χ (comp (equalEnds src dst) D ω) *
    RandomCluster.weight (equalEnds src dst) a D ω) /
      ∑ ω, RandomCluster.weight (equalEnds src dst) a D ω

/-- **The correlation of two spins is a probability of the random-cluster model**, for
`1 + a_e = (1 + t_e)/(1 - t_e)`. -/
theorem mean_pair_eq_clusterMean {t a : E → ℝ} (ht : ∀ e, t e < 1)
    (ha : ∀ e, a e * (1 - t e) = 2 * t e) (x y : V) :
    mean src dst t (fun σ ↦ spin {x} σ * spin {y} σ) =
      clusterMean src dst a ⊤ (at' x * at' y) := by
  classical
  have hw : ∀ σ : V → ℤˣ, Ising.weight src dst t σ = (∏ e, (1 - t e)) *
      ∏ e, (1 + a e * if σ ∈ equalEnds src dst e then 1 else 0) := fun σ ↦ by
    rw [Ising.weight, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ ↦ ?_
    have h1 := ha e
    have hb : bond src dst e σ = if σ ∈ equalEnds src dst e then 1 else -1 := by
      rw [bond, mem_equalEnds]
      split_ifs with h
      · rw [h, unit_sq]
      · rcases Int.units_eq_one_or (σ (src e)) with h2 | h2 <;>
          rcases Int.units_eq_one_or (σ (dst e)) with h3 | h3 <;> simp [h2, h3] at h ⊢
    rw [hb]
    split_ifs
    · linarith
    · ring
  have hP : (∏ e, (1 - t e)) ≠ 0 := (prod_pos fun e _ ↦ sub_pos.2 (ht e)).ne'
  have h1 := sum_character_mul_prod src dst a (at' x * at' y) ⊤
  have h2 := sum_character_mul_prod src dst a 1 ⊤
  have h3 : ∀ H, trivOn (1 : (V → ℤˣ) →* ℤˣ) H = 1 := fun H ↦ ite_eq_left fun _ _ ↦ rfl
  simp only [h3, one_mul, MonoidHom.one_apply, Units.val_one, Int.cast_one, Subgroup.mem_top,
    filter_true] at h1 h2
  rw [mean, clusterMean, ← h1, ← h2]
  simp only [hw]
  have h4 : ∀ σ : V → ℤˣ, spin {x} σ * spin {y} σ = ((((at' x * at' y) σ : ℤˣ) : ℤ) : ℝ) :=
    fun σ ↦ by
      simp only [spin, prod_singleton, MonoidHom.mul_apply, Units.val_mul, Int.cast_mul]
      rfl
  simp only [h4, mul_left_comm _ (∏ e, (1 - t e)), ← mul_sum]
  exact mul_div_mul_left _ _ hP

end Expansion

end LGT.Ising

end
