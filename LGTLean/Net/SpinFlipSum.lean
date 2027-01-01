/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The sum of the spin flips, with configurations constant on a cell excluded

A wave function of finitely many spins `1/2` at the sites `A` is a function `ψ : Finset A → ℂ` of
the set `σ` of the spins that point up. The operator `ManyBody.flipSum`, `X = Σ_a σˣ_a`, is twice
the component of the total spin along the first axis, and `ManyBody.flipAll`, `C = Π_a σˣ_a`,
reverses all spins.

* On the eigenspace of `X` with the eigenvalue `n - 2k`, where `n` is the number of sites, `C` is
  the scalar `(-1)^k` (`ManyBody.flipAll_eq_of_flipSum_eq`), and there are no other eigenvalues
  (`ManyBody.exists_eq_of_flipSum_eq`).
* Let `ψ` vanish on every configuration that is constant on a cell `c`, a set of sites
  (`ManyBody.VanishesOnConstant`). If `ψ` is an eigenvector of `X`, then for every number `k` and
  every configuration of the other sites, the sum of `ψ` over the configurations with `k` spins up
  in `c` vanishes (`ManyBody.cellSum_eq_zero`). This says that the spins of the cell have no
  component of maximal total spin: such a `ψ` is a zero-energy state of the model of Klein type
  whose terms project the spins of a cell on their maximal total spin.
* For `n = 2h` the functions supported on `h - 1`, `h` and `h + 1` spins up with `X ψ = ±2 ψ`
  correspond to the functions supported on `h - 1` and `h + 1` spins up with `X φ = 0`, by reversing
  the sign at `h - 1` and dropping the part at `h` (`ManyBody.flipSum_triangle`,
  `ManyBody.flipSum_triangleInv`).

Nothing here mentions a gauge theory: the file belongs in QICLean and is kept here while its only
use is the quantum link model, in `LGTLean/Models/QuantumLink/`.

## Main definitions

* `ManyBody.flipSum`, `ManyBody.flipAll`, `ManyBody.VanishesOnConstant`, `ManyBody.cellSum`.
* `ManyBody.triangle`, `ManyBody.triangleInv`.
-/

open Finset

noncomputable section

namespace ManyBody

variable {A : Type*} [DecidableEq A]

/-! ### Flipping one spin -/

theorem symmDiff_singleton_of_mem {σ : Finset A} {a : A} (h : a ∈ σ) :
    symmDiff σ {a} = σ.erase a := by
  ext b
  by_cases hb : b = a
  · subst hb
    simp [mem_symmDiff, h]
  · simp [mem_symmDiff, hb]

theorem symmDiff_singleton_of_notMem {σ : Finset A} {a : A} (h : a ∉ σ) :
    symmDiff σ {a} = insert a σ := by
  ext b
  by_cases hb : b = a
  · subst hb
    simp [mem_symmDiff, h]
  · simp [mem_symmDiff, hb]

variable [Fintype A]

/-- **The sum of the spin flips**, `X = Σ_a σˣ_a`. -/
def flipSum : (Finset A → ℂ) →ₗ[ℂ] (Finset A → ℂ) where
  toFun ψ σ := ∑ a, ψ (symmDiff σ {a})
  map_add' ψ φ := by
    funext σ
    simp [sum_add_distrib]
  map_smul' z ψ := by
    funext σ
    simp [mul_sum]

theorem flipSum_apply (ψ : Finset A → ℂ) (σ : Finset A) :
    flipSum ψ σ = ∑ a, ψ (symmDiff σ {a}) :=
  rfl

/-- The sum of the spin flips lowers the spins that point up and raises the others. -/
theorem flipSum_apply_eq (ψ : Finset A → ℂ) (σ : Finset A) :
    flipSum ψ σ = ∑ a ∈ σ, ψ (σ.erase a) + ∑ a ∈ σᶜ, ψ (insert a σ) := by
  rw [flipSum_apply, ← sum_add_sum_compl σ]
  congr 1
  · exact sum_congr rfl fun a ha ↦ by rw [symmDiff_singleton_of_mem ha]
  · exact sum_congr rfl fun a ha ↦ by rw [symmDiff_singleton_of_notMem (mem_compl.mp ha)]

/-- **The reversal of all spins**, `C = Π_a σˣ_a`. -/
def flipAll : (Finset A → ℂ) →ₗ[ℂ] (Finset A → ℂ) where
  toFun ψ σ := ψ σᶜ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem flipAll_apply (ψ : Finset A → ℂ) (σ : Finset A) : flipAll ψ σ = ψ σᶜ :=
  rfl

/-! ### The eigenvalues of the sum and of the product of the flips -/

/-- The sign `(-1)^{|S ∩ σ|}`, a joint eigenfunction of the spin flips. -/
private def walsh (S σ : Finset A) : ℂ :=
  (-1) ^ #(S ∩ σ)

omit [Fintype A] in
private theorem walsh_symmDiff (S σ : Finset A) (a : A) :
    walsh S (symmDiff σ {a}) = (if a ∈ S then -1 else 1) * walsh S σ := by
  by_cases haS : a ∈ S
  · by_cases h : a ∈ σ
    · have h1 : S ∩ σ = insert a (S ∩ σ.erase a) := by
        ext b
        by_cases hb : b = a
        · subst hb
          simp [haS, h]
        · simp [hb]
      rw [symmDiff_singleton_of_mem h, walsh, walsh, h1, card_insert_of_notMem (by simp)]
      simp [haS, pow_succ]
    · rw [symmDiff_singleton_of_notMem h, walsh, walsh, inter_insert_of_mem haS,
        card_insert_of_notMem (by simp [h])]
      simp [haS, pow_succ]
  · have h1 : S ∩ symmDiff σ {a} = S ∩ σ := by
      ext b
      by_cases hb : b = a
      · subst hb
        simp [haS]
      · simp [mem_symmDiff, hb]
    rw [walsh, walsh, h1]
    simp [haS]

private def symmDiffEquiv (a : A) : Finset A ≃ Finset A where
  toFun σ := symmDiff σ {a}
  invFun σ := symmDiff σ {a}
  left_inv σ := by simp
  right_inv σ := by simp

private theorem sum_walsh_flipSum (ψ : Finset A → ℂ) (S : Finset A) :
    ∑ σ, walsh S σ * flipSum ψ σ =
      ((Fintype.card A : ℂ) - 2 * #S) * ∑ σ, walsh S σ * ψ σ := by
  have h (a : A) : ∑ σ, walsh S σ * ψ (symmDiff σ {a}) =
      (if a ∈ S then -1 else 1) * ∑ σ, walsh S σ * ψ σ := by
    rw [← Equiv.sum_comp (symmDiffEquiv a), mul_sum]
    refine sum_congr rfl fun σ _ ↦ ?_
    change walsh S (symmDiff σ {a}) * ψ (symmDiff (symmDiff σ {a}) {a}) = _
    rw [walsh_symmDiff, symmDiff_symmDiff_cancel_right]
    ring
  simp only [flipSum_apply, mul_sum]
  rw [sum_comm]
  simp only [h, ← mul_sum]
  rw [← sum_mul]
  congr 1
  rw [sum_ite, sum_const, sum_const, filter_mem_eq_inter, univ_inter]
  have h2 : (#(univ.filter fun a ↦ a ∉ S) : ℂ) = Fintype.card A - #S := by
    rw [filter_not, filter_mem_eq_inter, univ_inter, ← compl_eq_univ_sdiff, card_compl,
      Nat.cast_sub (card_le_univ S)]
  simp only [nsmul_eq_mul, h2]
  ring

private theorem sum_walsh_flipAll (ψ : Finset A → ℂ) (S : Finset A) :
    ∑ σ, walsh S σ * flipAll ψ σ = (-1) ^ #S * ∑ σ, walsh S σ * ψ σ := by
  rw [← compl_bijective.sum_comp fun σ ↦ walsh S σ * flipAll ψ σ, mul_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  have h : #(S ∩ σᶜ) + #(S ∩ σ) = #S := by
    rw [← sdiff_eq_inter_compl, card_sdiff_add_card_inter]
  have h2 : ((-1 : ℂ) ^ #(S ∩ σ)) * (-1) ^ #(S ∩ σ) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  rw [flipAll_apply, compl_compl, walsh, walsh, ← h, pow_add]
  linear_combination (-(-1) ^ #(S ∩ σᶜ) * ψ σ) * h2

private theorem eq_zero_of_sum_walsh {ψ : Finset A → ℂ}
    (h : ∀ S, ∑ σ, walsh S σ * ψ σ = 0) : ψ = 0 := by
  funext τ
  have h1 (σ : Finset A) (hσ : σ ≠ τ) : ∑ S : Finset A, walsh S τ * walsh S σ = 0 := by
    obtain ⟨a, ha⟩ : ∃ a, ¬(a ∈ σ ↔ a ∈ τ) := by
      by_contra hc
      exact hσ (Finset.ext fun a ↦ not_not.mp fun h ↦ hc ⟨a, h⟩)
    have h2 (S ρ : Finset A) : walsh (symmDiff S {a}) ρ =
        (if a ∈ ρ then -1 else 1) * walsh S ρ := by
      have h3 (S ρ : Finset A) : walsh S ρ = walsh ρ S := by rw [walsh, walsh, inter_comm]
      rw [h3, walsh_symmDiff, h3]
    have h3 : ∑ S : Finset A, walsh S τ * walsh S σ = -∑ S : Finset A, walsh S τ * walsh S σ := by
      conv_lhs => rw [← Equiv.sum_comp (symmDiffEquiv a)]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun S _ ↦ ?_
      change walsh (symmDiff S {a}) τ * walsh (symmDiff S {a}) σ = _
      rw [h2, h2]
      by_cases h4 : a ∈ σ <;> by_cases h5 : a ∈ τ <;> simp_all
    exact self_eq_neg.mp h3
  have h2 : ∑ S : Finset A, walsh S τ * ∑ σ, walsh S σ * ψ σ = 0 := by simp [h]
  simp only [mul_sum, ← mul_assoc] at h2
  rw [sum_comm] at h2
  simp only [← sum_mul] at h2
  rw [sum_eq_single τ (fun σ _ hσ ↦ by rw [h1 σ hσ, zero_mul]) (by simp)] at h2
  refine (mul_eq_zero.mp h2).resolve_left ?_
  have h3 (S : Finset A) : walsh S τ * walsh S τ = 1 := by
    rw [walsh, ← pow_add, ← two_mul, pow_mul]
    simp
  simp [h3]

/-- **The eigenvalues of the sum of `n` spin flips are the numbers `n - 2k`** with `k ≤ n`. -/
theorem exists_eq_of_flipSum_eq {ψ : Finset A → ℂ} {z : ℂ} (h : flipSum ψ = z • ψ) (h0 : ψ ≠ 0) :
    ∃ k ≤ Fintype.card A, z = Fintype.card A - 2 * k := by
  by_contra hc
  push Not at hc
  refine h0 (eq_zero_of_sum_walsh fun S ↦ ?_)
  have h1 := sum_walsh_flipSum ψ S
  rw [h] at h1
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ z, ← mul_sum] at h1
  have h2 : (z - (Fintype.card A - 2 * #S)) * ∑ σ, walsh S σ * ψ σ = 0 := by
    linear_combination h1
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (hc _ (card_le_univ S)))

/-- **The reversal of all spins is the scalar `(-1)^k` on the eigenspace of the sum of the spin
flips with the eigenvalue `n - 2k`.** -/
theorem flipAll_eq_of_flipSum_eq {ψ : Finset A → ℂ} {k : ℕ}
    (h : flipSum ψ = ((Fintype.card A : ℂ) - 2 * k) • ψ) : flipAll ψ = (-1 : ℂ) ^ k • ψ := by
  rw [← sub_eq_zero]
  refine eq_zero_of_sum_walsh fun S ↦ ?_
  have h1 := sum_walsh_flipSum ψ S
  rw [h] at h1
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ ((Fintype.card A : ℂ) - 2 * k),
    ← mul_sum] at h1
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, sum_sub_distrib,
    mul_left_comm _ ((-1 : ℂ) ^ k), ← mul_sum, sum_walsh_flipAll]
  by_cases hk : #S = k
  · rw [hk, sub_self]
  · have h2 : ((#S : ℂ) - k) * ∑ σ, walsh S σ * ψ σ = 0 := by linear_combination h1 / 2
    rw [(mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hk))]
    simp

/-! ### Cells on which no configuration is constant -/

/-- **The function vanishes on the configurations that are constant on a cell** of a family: all
spins of the cell down, or all up. -/
def VanishesOnConstant {ι : Type*} (cell : ι → Finset A) (ψ : Finset A → ℂ) : Prop :=
  ∀ b σ, Disjoint (cell b) σ ∨ cell b ⊆ σ → ψ σ = 0

omit [Fintype A] in
/-- **The sum of a function over the configurations with `k` spins up in the cell `c`**, for a
given set `ρ` of spins up outside of it. -/
def cellSum (c ρ : Finset A) (k : ℕ) (ψ : Finset A → ℂ) : ℂ :=
  ∑ τ ∈ c.powersetCard k, ψ (ρ ∪ τ)

omit [Fintype A] in
@[simp]
theorem cellSum_zero_right (c ρ : Finset A) (ψ : Finset A → ℂ) : cellSum c ρ 0 ψ = ψ ρ := by
  simp [cellSum]

omit [Fintype A] in
/-- Double counting of the pairs of a set with `k + 1` elements and one of its elements. -/
theorem sum_powersetCard_succ_sum_mem {M : Type*} [AddCommMonoid M] (c : Finset A) (k : ℕ)
    (g : Finset A → Finset A → M) :
    ∑ τ ∈ c.powersetCard (k + 1), ∑ a ∈ τ, g τ (τ.erase a) =
      ∑ τ ∈ c.powersetCard k, ∑ a ∈ c \ τ, g (insert a τ) τ := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x ↦ ⟨x.1.erase x.2, x.2⟩) (fun x ↦ ⟨insert x.2 x.1, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨τ, a⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
    exact ⟨⟨(erase_subset _ _).trans h.1.1, by rw [card_erase_of_mem h.2, h.1.2]; rfl⟩, h.1.1 h.2,
      notMem_erase _ _⟩
  · rintro ⟨τ, a⟩ h
    simp only [mem_sigma, mem_powersetCard, mem_sdiff] at h ⊢
    exact ⟨⟨insert_subset h.2.1 h.1.1, by rw [card_insert_of_notMem h.2.2, h.1.2]⟩,
      mem_insert_self _ _⟩
  · rintro ⟨τ, a⟩ h
    simp only [mem_sigma] at h
    simp [insert_erase h.2]
  · rintro ⟨τ, a⟩ h
    simp only [mem_sigma, mem_sdiff] at h
    simp [erase_insert h.2.2]
  · rintro ⟨τ, a⟩ h
    simp only [mem_sigma] at h
    simp [insert_erase h.2]

/-- **The sum of the spin flips on the sums over a cell.** -/
theorem cellSum_flipSum {c ρ : Finset A} (hρ : Disjoint c ρ) (k : ℕ) (ψ : Finset A → ℂ) :
    cellSum c ρ (k + 1) (flipSum ψ) =
      (#c - k : ℂ) * cellSum c ρ k ψ + (k + 2 : ℂ) * cellSum c ρ (k + 2) ψ +
        ∑ a ∈ cᶜ, cellSum c (symmDiff ρ {a}) (k + 1) ψ := by
  have hsplit (τ : Finset A) (hτ : τ ⊆ c) : flipSum ψ (ρ ∪ τ) =
      ∑ a ∈ τ, ψ (ρ ∪ τ.erase a) + ∑ a ∈ c \ τ, ψ (ρ ∪ insert a τ) +
        ∑ a ∈ cᶜ, ψ (symmDiff ρ {a} ∪ τ) := by
    rw [flipSum_apply, ← sum_add_sum_compl c, ← sum_sdiff hτ, add_comm (∑ a ∈ c \ τ, _)]
    refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
    · refine sum_congr rfl fun a ha ↦ ?_
      have h1 : a ∉ ρ := disjoint_left.mp hρ (hτ ha)
      rw [symmDiff_singleton_of_mem (mem_union_right _ ha), erase_union_distrib,
        erase_eq_of_notMem h1]
    · refine sum_congr rfl fun a ha ↦ ?_
      rw [mem_sdiff] at ha
      have h1 : a ∉ ρ := disjoint_left.mp hρ ha.1
      rw [symmDiff_singleton_of_notMem (by simp [h1, ha.2]), union_insert]
    · refine sum_congr rfl fun a ha ↦ ?_
      have h1 : a ∉ τ := fun h ↦ mem_compl.mp ha (hτ h)
      by_cases h2 : a ∈ ρ
      · rw [symmDiff_singleton_of_mem (mem_union_left _ h2), symmDiff_singleton_of_mem h2,
          erase_union_distrib, erase_eq_of_notMem h1]
      · rw [symmDiff_singleton_of_notMem (by simp [h1, h2]), symmDiff_singleton_of_notMem h2,
          insert_union]
  rw [cellSum, sum_congr rfl fun τ hτ ↦ hsplit τ (mem_powersetCard.mp hτ).1, sum_add_distrib,
    sum_add_distrib, sum_comm (t := cᶜ)]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) rfl
  · rw [sum_powersetCard_succ_sum_mem c k fun _ τ ↦ ψ (ρ ∪ τ), cellSum, mul_sum]
    refine sum_congr rfl fun τ hτ ↦ ?_
    rw [mem_powersetCard] at hτ
    rw [sum_const, card_sdiff_of_subset hτ.1, nsmul_eq_mul, Nat.cast_sub (card_le_card hτ.1), hτ.2]
  · rw [← sum_powersetCard_succ_sum_mem c (k + 1) fun τ _ ↦ ψ (ρ ∪ τ), cellSum, mul_sum]
    refine sum_congr rfl fun τ hτ ↦ ?_
    rw [mem_powersetCard] at hτ
    rw [sum_const, nsmul_eq_mul, hτ.2]
    push_cast
    ring

/-- **The spins of a cell have no component of maximal total spin** in an eigenvector of the sum
of the spin flips that vanishes on the configurations constant on the cell: the sums over the
configurations with `k` spins up in the cell vanish, for all `k`. Only the configurations with all
spins of the cell down are used. -/
theorem cellSum_eq_zero {c : Finset A} {ψ : Finset A → ℂ} {z : ℂ} (h : flipSum ψ = z • ψ)
    (h0 : ∀ σ, Disjoint c σ → ψ σ = 0) (k : ℕ) {ρ : Finset A} (hρ : Disjoint c ρ) :
    cellSum c ρ k ψ = 0 := by
  have hflip {ρ : Finset A} (hρ : Disjoint c ρ) {a : A} (ha : a ∈ cᶜ) :
      Disjoint c (symmDiff ρ {a}) := by
    rw [disjoint_left] at hρ ⊢
    intro b hb h
    rcases mem_symmDiff.mp h with h | h
    · exact hρ hb h.1
    · exact mem_compl.mp ha (mem_singleton.mp h.1 ▸ hb)
  induction k using Nat.strong_induction_on generalizing ρ with
  | _ k ih =>
    match k, ih with
    | 0, _ => rw [cellSum_zero_right, h0 ρ hρ]
    | 1, _ =>
      have h1 : flipSum ψ ρ = 0 := by rw [h, Pi.smul_apply, h0 ρ hρ, smul_zero]
      rw [flipSum_apply, ← sum_add_sum_compl c, sum_eq_zero (s := cᶜ)
        (fun a ha ↦ h0 _ (hflip hρ ha)), add_zero] at h1
      rw [cellSum, powersetCard_one, sum_map, ← h1]
      refine sum_congr rfl fun a ha ↦ ?_
      rw [symmDiff_singleton_of_notMem (disjoint_left.mp hρ ha), insert_eq, union_comm]
      rfl
    | k + 2, ih =>
      have h1 := cellSum_flipSum hρ k ψ
      have h2 : cellSum c ρ (k + 1) (flipSum ψ) = z * cellSum c ρ (k + 1) ψ := by
        simp [h, cellSum, mul_sum]
      rw [h2, ih (k + 1) (by omega) hρ, ih k (by omega) hρ, sum_eq_zero fun a ha ↦
        ih (k + 1) (by omega) (hflip hρ ha)] at h1
      have h3 : ((k : ℂ) + 2) * cellSum c ρ (k + 2) ψ = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp h3).resolve_left (by exact_mod_cast (Nat.succ_ne_zero (k + 1)))

/-! ### The eigenvalues `±2` and `0` -/

/-- **The triangle map**: a function of `2h` spins restricted to the configurations with `h + 1`
spins up, minus its restriction to those with `h - 1` spins up. -/
def triangle (h : ℕ) : (Finset A → ℂ) →ₗ[ℂ] (Finset A → ℂ) where
  toFun ψ σ := if #σ = h + 1 then ψ σ else if #σ + 1 = h then -ψ σ else 0
  map_add' ψ φ := by
    funext σ
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' z ψ := by
    funext σ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

omit [DecidableEq A] [Fintype A] in
theorem triangle_apply (h : ℕ) (ψ : Finset A → ℂ) (σ : Finset A) :
    triangle h ψ σ = if #σ = h + 1 then ψ σ else if #σ + 1 = h then -ψ σ else 0 :=
  rfl

/-- **The inverse of the triangle map**, for the eigenvalue `2ε`: at `h` spins up it is `ε` times
the sum over the spins that can be raised. -/
def triangleInv (h : ℕ) (ε : ℂ) (φ : Finset A → ℂ) (σ : Finset A) : ℂ :=
  if #σ = h then ε * ∑ a ∈ σᶜ, φ (insert a σ) else triangle h φ σ

/-- The commutator of the raising and the lowering part of the sum of the spin flips. -/
theorem sum_erase_sum_insert_sub (ψ : Finset A → ℂ) (σ : Finset A) :
    ∑ a ∈ σ, ∑ b ∈ (σ.erase a)ᶜ, ψ (insert b (σ.erase a)) -
      ∑ b ∈ σᶜ, ∑ a ∈ insert b σ, ψ ((insert b σ).erase a) =
        ((#σ : ℂ) - #σᶜ) * ψ σ := by
  have h1 (a : A) (ha : a ∈ σ) : ∑ b ∈ (σ.erase a)ᶜ, ψ (insert b (σ.erase a)) =
      ψ σ + ∑ b ∈ σᶜ, ψ (insert b (σ.erase a)) := by
    rw [compl_erase, sum_insert (by simp [ha]), insert_erase ha]
  have h2 (b : A) (hb : b ∈ σᶜ) : ∑ a ∈ insert b σ, ψ ((insert b σ).erase a) =
      ψ σ + ∑ a ∈ σ, ψ (insert b (σ.erase a)) := by
    rw [mem_compl] at hb
    rw [sum_insert hb, erase_insert hb]
    congr 1
    refine sum_congr rfl fun a ha ↦ ?_
    rw [erase_insert_of_ne (by rintro rfl; exact hb ha)]
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_add_distrib, sum_add_distrib, sum_const, sum_const,
    sum_comm (s := σ), nsmul_eq_mul, nsmul_eq_mul]
  ring

section Triangle

variable {h : ℕ} (hA : Fintype.card A = 2 * h)
include hA

private theorem card_compl_eq (σ : Finset A) : #σᶜ + #σ = 2 * h := by
  rw [← hA, card_compl_add_card]

/-- **From the eigenvalue `±2` to the eigenvalue `0`.** If `ψ` is supported on the configurations
of `2h` spins with `h - 1`, `h` or `h + 1` spins up and `X ψ = 2 ε ψ`, `ε = ±1`, then
`X (triangle ψ) = 0`. -/
theorem flipSum_triangle {ε : ℂ} (hε : ε ^ 2 = 1) {ψ : Finset A → ℂ}
    (hψ : flipSum ψ = (2 * ε) • ψ) (hs : ∀ σ, ψ σ ≠ 0 → #σ + 1 = h ∨ #σ = h ∨ #σ = h + 1) :
    flipSum (triangle h ψ) = 0 := by
  have hz (σ : Finset A) (hσ : #σ + 1 ≠ h) (h1 : #σ ≠ h) (h2 : #σ ≠ h + 1) : ψ σ = 0 := by
    by_contra h0
    rcases hs σ h0 with h3 | h3 | h3 <;> contradiction
  have hE (σ : Finset A) : ∑ a ∈ σ, ψ (σ.erase a) + ∑ a ∈ σᶜ, ψ (insert a σ) = 2 * ε * ψ σ := by
    rw [← flipSum_apply_eq, hψ]
    rfl
  have hup (σ : Finset A) (hσ : #σ = h + 1) : ∑ a ∈ σ, ψ (σ.erase a) = 2 * ε * ψ σ := by
    rw [← hE σ, sum_eq_zero (s := σᶜ) fun a ha ↦ ?_, add_zero]
    have := card_insert_of_notMem (mem_compl.mp ha)
    exact hz _ (by omega) (by omega) (by omega)
  have hdown (σ : Finset A) (hσ : #σ + 1 = h) : ∑ a ∈ σᶜ, ψ (insert a σ) = 2 * ε * ψ σ := by
    rw [← hE σ, sum_eq_zero (s := σ) fun a ha ↦ ?_, zero_add]
    have := card_erase_add_one ha
    exact hz _ (by omega) (by omega) (by omega)
  funext σ
  rw [flipSum_apply_eq, Pi.zero_apply]
  by_cases hσ : #σ = h
  · have hc := card_compl_eq hA σ
    have h1 : ∑ a ∈ σ, triangle h ψ (σ.erase a) = -∑ a ∈ σ, ψ (σ.erase a) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun a ha ↦ ?_
      have := card_erase_add_one ha
      rw [triangle_apply, ite_eq_right (by omega), ite_eq_left (by omega)]
    have h2 : ∑ a ∈ σᶜ, triangle h ψ (insert a σ) = ∑ a ∈ σᶜ, ψ (insert a σ) := by
      refine sum_congr rfl fun a ha ↦ ?_
      have := card_insert_of_notMem (mem_compl.mp ha)
      rw [triangle_apply, ite_eq_left (by omega)]
    have h3 := sum_erase_sum_insert_sub ψ σ
    rw [show (#σ : ℂ) - #σᶜ = 0 by rw [sub_eq_zero]; exact_mod_cast (by omega : #σ = #σᶜ),
      zero_mul, sum_congr rfl fun a ha ↦ hdown (σ.erase a)
        (by have := card_erase_add_one ha; omega),
      sum_congr rfl fun a ha ↦ hup (insert a σ)
        (by have := card_insert_of_notMem (mem_compl.mp ha); omega), ← mul_sum, ← mul_sum] at h3
    rw [h1, h2]
    linear_combination (-ε / 2) * h3 +
      (∑ a ∈ σ, ψ (σ.erase a) - ∑ a ∈ σᶜ, ψ (insert a σ)) * hε
  · have h1 : ∑ a ∈ σ, triangle h ψ (σ.erase a) = 0 := by
      by_cases h2 : #σ = h + 2
      · have h3 := hE σ
        rw [hz σ (by omega) (by omega) (by omega), mul_zero, sum_eq_zero (s := σᶜ) fun b hb ↦ ?_,
          add_zero] at h3
        · rw [← h3]
          refine sum_congr rfl fun a ha ↦ ?_
          have := card_erase_add_one ha
          rw [triangle_apply, ite_eq_left (by omega)]
        · have := card_insert_of_notMem (mem_compl.mp hb)
          exact hz _ (by omega) (by omega) (by omega)
      · refine sum_eq_zero fun a ha ↦ ?_
        have := card_erase_add_one ha
        rw [triangle_apply, ite_eq_right (by omega), ite_eq_right (by omega)]
    have h2 : ∑ a ∈ σᶜ, triangle h ψ (insert a σ) = 0 := by
      by_cases h2 : #σ + 2 = h
      · have h3 := hE σ
        rw [hz σ (by omega) (by omega) (by omega), mul_zero, sum_eq_zero (s := σ) fun b hb ↦ ?_,
          zero_add] at h3
        · rw [← neg_zero, ← h3, ← sum_neg_distrib]
          refine sum_congr rfl fun a ha ↦ ?_
          have := card_insert_of_notMem (mem_compl.mp ha)
          rw [triangle_apply, ite_eq_right (by omega), ite_eq_left (by omega)]
        · have := card_erase_add_one hb
          exact hz _ (by omega) (by omega) (by omega)
      · refine sum_eq_zero fun a ha ↦ ?_
        have := card_insert_of_notMem (mem_compl.mp ha)
        rw [triangle_apply, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [h1, h2, add_zero]

/-- **From the eigenvalue `0` to the eigenvalue `±2`.** If `φ` is supported on the configurations
of `2h` spins with `h - 1` or `h + 1` spins up and `X φ = 0`, then `X ψ = 2 ε ψ` for
`ψ = triangleInv h ε φ`, `ε = ±1`. -/
theorem flipSum_triangleInv {ε : ℂ} (hε : ε ^ 2 = 1) {φ : Finset A → ℂ} (hφ : flipSum φ = 0)
    (hs : ∀ σ, φ σ ≠ 0 → #σ + 1 = h ∨ #σ = h + 1) :
    flipSum (triangleInv h ε φ) = (2 * ε) • triangleInv h ε φ := by
  have hz (σ : Finset A) (hσ : #σ + 1 ≠ h) (h2 : #σ ≠ h + 1) : φ σ = 0 := by
    by_contra h0
    rcases hs σ h0 with h3 | h3 <;> contradiction
  have hE (σ : Finset A) : ∑ a ∈ σ, φ (σ.erase a) + ∑ a ∈ σᶜ, φ (insert a σ) = 0 := by
    rw [← flipSum_apply_eq, hφ]
    rfl
  have hU (σ : Finset A) (hσ : #σ ≠ h) : ∑ a ∈ σ, φ (σ.erase a) = 0 := by
    by_cases h2 : #σ = h + 2
    · rw [← hE σ, left_eq_add]
      refine sum_eq_zero fun a ha ↦ ?_
      have := card_insert_of_notMem (mem_compl.mp ha)
      exact hz _ (by omega) (by omega)
    · refine sum_eq_zero fun a ha ↦ ?_
      have := card_erase_add_one ha
      exact hz _ (by omega) (by omega)
  have hL (σ : Finset A) (hσ : #σ ≠ h) : ∑ a ∈ σᶜ, φ (insert a σ) = 0 := by
    have h1 := hE σ
    rwa [hU σ hσ, zero_add] at h1
  have hv (σ : Finset A) (hσ : #σ = h) :
      triangleInv h ε φ σ = ε * ∑ a ∈ σᶜ, φ (insert a σ) := ite_eq_left hσ
  have hp (σ : Finset A) (hσ : #σ = h + 1) : triangleInv h ε φ σ = φ σ := by
    rw [triangleInv, ite_eq_right (by omega), triangle_apply, ite_eq_left hσ]
  have hm (σ : Finset A) (hσ : #σ + 1 = h) : triangleInv h ε φ σ = -φ σ := by
    rw [triangleInv, ite_eq_right (by omega), triangle_apply, ite_eq_right (by omega),
      ite_eq_left hσ]
  have h0 (σ : Finset A) (h1 : #σ ≠ h) (h2 : #σ ≠ h + 1) (h3 : #σ + 1 ≠ h) :
      triangleInv h ε φ σ = 0 := by
    rw [triangleInv, ite_eq_right h1, triangle_apply, ite_eq_right h2, ite_eq_right h3]
  funext σ
  have hc := card_compl_eq hA σ
  have hcomm := sum_erase_sum_insert_sub φ σ
  rw [flipSum_apply_eq, Pi.smul_apply, smul_eq_mul]
  rcases lt_trichotomy (#σ) h with hσ | hσ | hσ
  · rw [sum_eq_zero (s := σ) fun a ha ↦ h0 _ (by have := card_erase_add_one ha; omega)
      (by have := card_erase_add_one ha; omega) (by have := card_erase_add_one ha; omega),
      zero_add]
    by_cases h1 : #σ + 1 = h
    · rw [sum_congr rfl fun b hb ↦ hv (insert b σ)
        (by have := card_insert_of_notMem (mem_compl.mp hb); omega), ← mul_sum, hm σ h1]
      rw [sum_eq_zero (s := σ) fun a ha ↦ hL (σ.erase a)
        (by have := card_erase_add_one ha; omega), sum_congr rfl fun b _ ↦
          eq_neg_of_add_eq_zero_left (hE (insert b σ)), sum_neg_distrib] at hcomm
      have h3 : (#σ : ℂ) - #σᶜ = -2 := by
        have : #σᶜ = #σ + 2 := by omega
        rw [this]
        push_cast
        ring
      rw [h3] at hcomm
      linear_combination ε * hcomm
    · rw [h0 σ (by omega) (by omega) h1, mul_zero]
      by_cases h2 : #σ + 2 = h
      · rw [sum_congr rfl fun b hb ↦ hm (insert b σ)
          (by have := card_insert_of_notMem (mem_compl.mp hb); omega), sum_neg_distrib,
          hL σ (by omega), neg_zero]
      · exact sum_eq_zero fun b hb ↦ h0 _
          (by have := card_insert_of_notMem (mem_compl.mp hb); omega)
          (by have := card_insert_of_notMem (mem_compl.mp hb); omega)
          (by have := card_insert_of_notMem (mem_compl.mp hb); omega)
  · rw [sum_congr rfl fun a ha ↦ hm (σ.erase a) (by have := card_erase_add_one ha; omega),
      sum_congr rfl fun b hb ↦ hp (insert b σ)
        (by have := card_insert_of_notMem (mem_compl.mp hb); omega), sum_neg_distrib, hv σ hσ]
    linear_combination -(hE σ) - 2 * (∑ a ∈ σᶜ, φ (insert a σ)) * hε
  · rw [sum_eq_zero (s := σᶜ) fun a ha ↦ h0 _
      (by have := card_insert_of_notMem (mem_compl.mp ha); omega)
      (by have := card_insert_of_notMem (mem_compl.mp ha); omega)
      (by have := card_insert_of_notMem (mem_compl.mp ha); omega), add_zero]
    by_cases h1 : #σ = h + 1
    · rw [sum_congr rfl fun a ha ↦ hv (σ.erase a) (by have := card_erase_add_one ha; omega),
        ← mul_sum, hp σ h1]
      rw [sum_eq_zero (s := σᶜ) fun b hb ↦ hU (insert b σ)
        (by have := card_insert_of_notMem (mem_compl.mp hb); omega), sub_zero] at hcomm
      have h3 : (#σ : ℂ) - #σᶜ = 2 := by
        have : #σ = #σᶜ + 2 := by omega
        rw [this]
        push_cast
        ring
      rw [h3] at hcomm
      linear_combination ε * hcomm
    · rw [h0 σ (by omega) h1 (by omega), mul_zero]
      by_cases h2 : #σ = h + 2
      · rw [sum_congr rfl fun a ha ↦ hp (σ.erase a) (by have := card_erase_add_one ha; omega),
          hU σ (by omega)]
      · exact sum_eq_zero fun a ha ↦ h0 _ (by have := card_erase_add_one ha; omega)
          (by have := card_erase_add_one ha; omega) (by have := card_erase_add_one ha; omega)

end Triangle

omit [DecidableEq A] [Fintype A] in
/-- The triangle map preserves the vanishing on the constant configurations. -/
theorem VanishesOnConstant.triangle {ι : Type*} {cell : ι → Finset A}
    {ψ : Finset A → ℂ} (hψ : VanishesOnConstant cell ψ) (h : ℕ) :
    VanishesOnConstant cell (triangle h ψ) := fun b σ hb ↦ by
  rw [triangle_apply, hψ b σ hb]
  simp

/-- The inverse of the triangle map preserves the vanishing on the constant configurations. -/
theorem VanishesOnConstant.triangleInv {ι : Type*} {cell : ι → Finset A} {φ : Finset A → ℂ}
    (hφ : VanishesOnConstant cell φ) (h0 : flipSum φ = 0) (h : ℕ) (ε : ℂ) :
    VanishesOnConstant cell (triangleInv h ε φ) := fun b σ hb ↦ by
  rw [ManyBody.triangleInv]
  split_ifs
  · refine mul_eq_zero_of_right _ ?_
    rcases hb with hb | hb
    · have h1 : cellSum (cell b) σ 1 φ = 0 :=
        cellSum_eq_zero (z := 0) (by rw [h0, zero_smul]) (fun σ hσ ↦ hφ b σ (.inl hσ)) 1 hb
      rw [cellSum, powersetCard_one, sum_map] at h1
      rw [← sum_subset (s₁ := cell b)
        (fun a ha ↦ mem_compl.mpr (disjoint_left.mp hb ha)) fun a _ ha ↦ ?_, ← h1]
      · refine sum_congr rfl fun a _ ↦ ?_
        rw [insert_eq, union_comm]
        rfl
      · exact hφ b _ (.inl (disjoint_insert_right.mpr ⟨ha, hb⟩))
    · exact sum_eq_zero fun a _ ↦ hφ b _ (.inr (hb.trans (subset_insert _ _)))
  · exact hφ.triangle h b σ hb

/-- The triangle map inverts `ManyBody.triangleInv` on the functions supported on `h - 1` and
`h + 1` spins up. -/
theorem triangle_triangleInv {h : ℕ} (ε : ℂ) {φ : Finset A → ℂ}
    (hs : ∀ σ, φ σ ≠ 0 → #σ + 1 = h ∨ #σ = h + 1) : triangle h (triangleInv h ε φ) = φ := by
  funext σ
  rw [triangle_apply, triangleInv, triangle_apply]
  split_ifs <;> try first | omega | rfl | simp
  by_contra h0
  rcases hs σ (Ne.symm h0) with h3 | h3 <;> contradiction

/-- **An eigenvector for `±2` is determined by its image under the triangle map.** -/
theorem triangle_injective {h : ℕ} {ε : ℂ} (hε : ε ^ 2 = 1) {ψ : Finset A → ℂ}
    (hψ : flipSum ψ = (2 * ε) • ψ) (hs : ∀ σ, ψ σ ≠ 0 → #σ + 1 = h ∨ #σ = h ∨ #σ = h + 1)
    (h0 : triangle h ψ = 0) : ψ = 0 := by
  have h1 (σ : Finset A) (hσ : #σ ≠ h) : ψ σ = 0 := by
    by_contra h2
    have h3 := congrFun h0 σ
    rw [triangle_apply] at h3
    rcases hs σ h2 with h4 | h4 | h4
    · rw [ite_eq_right (by omega), ite_eq_left h4] at h3
      exact h2 (neg_eq_zero.mp h3)
    · exact hσ h4
    · rw [ite_eq_left h4] at h3
      exact h2 h3
  funext σ
  by_cases hσ : #σ = h
  · have h2 := congrFun hψ σ
    rw [flipSum_apply_eq, sum_eq_zero fun a ha ↦ h1 _
      (by have := card_erase_add_one ha; omega), sum_eq_zero fun a ha ↦ h1 _
      (by have := card_insert_of_notMem (mem_compl.mp ha); omega), add_zero] at h2
    have h3 : 2 * ε ≠ 0 := by
      rintro h4
      have : ε = 0 := by linear_combination h4 / 2
      simp [this] at hε
    exact (mul_eq_zero.mp h2.symm).resolve_left h3
  · exact h1 σ hσ

end ManyBody

end
