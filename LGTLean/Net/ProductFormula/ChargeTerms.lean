/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.DigitalSimulation
import LGTLean.Net.ProductFormula.ChargeSteps

/-!
# Trotter errors without a cutoff for functions of integer charges

Let `H = ∑_i F_i(q_i) + ∑_a T_a` as in `ManyBody.ChargeTerms`: the `q_i` are integer charges of the
configurations, and the symmetric terms `T_a` of norm at most `c_a` change the charges `q_i` with
`a ∈ r_i` by at most one and the others not at all. No cutoff of the charges is made. Let `h_i` be
the central difference `(F_i(n + 1) - F_i(n - 1)) / 2` at the charge `q_i`, let `σ_i` bound half the
second difference of `F_i`, and `∑_{a ∈ r_i} c_a ≤ χ_i`. For every state `x` in the domain of the
diagonal energy the product formula over `∑_i F_i(q_i)` and `∑_a T_a` with `N` steps has an error of
at most

* `(1/2) ∑_i χ_i (‖h_i x‖ + σ_i (1 + 2 χ_i |t|) ‖x‖) t² / N` in first order
  (`ManyBody.ChargeTerms.norm_lieStep_iterate_sub_le`),
* `ManyBody.ChargeSteps.strangConstant` times `|t|³ / N²` for the symmetric formula
  (`ManyBody.ChargeTerms.norm_strangStep_iterate_sub_le`).

The only assumption on the energies is that each `F_i` is bounded from below, or the charge `q_i` is
bounded. The derivatives are then bounded relative to the energy, by the discrete form of the
inequality `(F')² ≤ 2 sup F'' (F - inf F)` of Landau (`ManyBody.sq_centralDiff_le`).

This file mentions no gauge theory and belongs in QICLean.
-/

open LGT ManyBody.UnitaryFlow
open scoped lp

noncomputable section

namespace ManyBody

/-! ### The derivative of a function bounded from below -/

/-- A function on `ℤ` whose second difference is at most `2 σ` lies below a parabola. -/
theorem apply_add_le_of_halfSecondDiff {F : ℤ → ℝ} {σ : ℝ} (hσ : ∀ n, |halfSecondDiff F n| ≤ σ)
    (n : ℤ) (k : ℕ) : F (n + k) ≤ F n + k * centralDiff F n + σ * k ^ 2 := by
  have h1 : ∀ k : ℕ, F (n + k + 1) - F (n + k) ≤ centralDiff F n + σ + 2 * σ * k ∧
      F (n + k) ≤ F n + k * centralDiff F n + σ * k ^ 2 := fun k ↦ by
    induction k with
    | zero =>
      have := (abs_le.1 (hσ n)).2
      rw [halfSecondDiff] at this
      simp only [Nat.cast_zero, add_zero, centralDiff]
      constructor <;> linarith
    | succ k ih =>
      have := (abs_le.1 (hσ (n + k + 1))).2
      rw [halfSecondDiff, add_sub_cancel_right] at this
      push_cast
      rw [← add_assoc]
      exact ⟨by linarith [ih.1], by nlinarith [ih.1, ih.2]⟩
  exact (h1 k).2

/-- **Landau's inequality on `ℤ`**: if `F ≥ -C` and half the second difference of `F` is at most
`σ`, `σ > 0`, then the square of the central difference is at most `8 σ (F + C) + 4 σ²`. -/
theorem sq_centralDiff_le {F : ℤ → ℝ} {σ C : ℝ} (hσ : ∀ n, |halfSecondDiff F n| ≤ σ) (h0 : 0 < σ)
    (hC : ∀ n, -C ≤ F n) (n : ℤ) : centralDiff F n ^ 2 ≤ 8 * σ * (F n + C) + 4 * σ ^ 2 := by
  have key : ∀ k : ℕ, k * |centralDiff F n| ≤ F n + C + σ * k ^ 2 := fun k ↦ by
    rcases le_total 0 (centralDiff F n) with h | h
    · -- the reflected function
      have h1 := apply_add_le_of_halfSecondDiff (F := fun j ↦ F (-j)) (σ := σ) (fun j ↦ by
        have := hσ (-j)
        rw [halfSecondDiff] at this ⊢
        rw [show -(j + 1) = -j - 1 by ring, show -(j - 1) = -j + 1 by ring]
        rwa [show F (-j - 1) - 2 * F (-j) + F (-j + 1) = F (-j + 1) - 2 * F (-j) + F (-j - 1) by
          ring]) (-n) k
      have h2 : centralDiff (fun j ↦ F (-j)) (-n) = -centralDiff F n := by
        rw [centralDiff, centralDiff, show -(-n + 1) = n - 1 by ring,
          show -(-n - 1) = n + 1 by ring]
        ring
      rw [h2] at h1
      simp only [neg_neg] at h1
      rw [abs_of_nonneg h]
      linarith [hC (-(-n + k))]
    · rw [abs_of_nonpos h]
      linarith [hC (n + k), apply_add_le_of_halfSecondDiff hσ n k]
  set y := |centralDiff F n| with hy
  have hy0 : 0 ≤ y := abs_nonneg _
  have h1 := key ⌊y / (2 * σ)⌋₊
  have h2 : (⌊y / (2 * σ)⌋₊ : ℝ) * (2 * σ) ≤ y := by
    have := Nat.floor_le (show 0 ≤ y / (2 * σ) by positivity)
    rwa [le_div_iff₀ (by positivity)] at this
  have h3 : y < (⌊y / (2 * σ)⌋₊ + 1) * (2 * σ) := by
    have := Nat.lt_floor_add_one (y / (2 * σ))
    rwa [div_lt_iff₀ (by positivity)] at this
  have hk : (0 : ℝ) ≤ ⌊y / (2 * σ)⌋₊ := Nat.cast_nonneg _
  generalize (⌊y / (2 * σ)⌋₊ : ℝ) = k at h1 h2 h3 hk
  rw [← sq_abs, ← hy]
  -- `k y / 2 ≤ F + C` and `y ≤ 2 σ (k + 1)`
  have h4 : k * y ≤ 2 * (F n + C) := by nlinarith
  nlinarith [mul_nonneg hk hy0, mul_nonneg h0.le hy0, sq_nonneg (y - 2 * σ)]

/-! ### The product formulas -/

section Formulas

variable {κ M τ I ι : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {D : I → Module.End ℂ M} {T : τ → Module.End ℂ M} {c : τ → ℝ} {ω : I → κ → ℝ}
  {q : I → κ → ℤ} {F : I → ℤ → ℝ} {r : I → Finset τ} {f : ι → κ → ℕ} {s : ι → Finset τ}
  {rel : τ → τ → Prop}

namespace IntegerCharges

variable (hq : IntegerCharges b T ω q F r) {σ : I → ℝ}
  (hσ : ∀ i n, |halfSecondDiff (F i) n| ≤ σ i)
include hq hσ

/-- **The terms change the energy of a charge with the central difference as derivative.** -/
theorem chargeSteps : ChargeSteps b T ω (fun i k ↦ centralDiff (F i) (q i k)) σ r := by
  have h1 : ω = fun i k ↦ F i (q i k) := funext fun i ↦ funext fun k ↦ hq.eq_charge i k
  rw [h1]
  exact chargeSteps_int (fun i a _ ↦ hq.charge_le i a) hq.charge_eq hσ

omit hq in
private theorem exists_sq_centralDiff_le [Finite I]
    (hF : ∀ i, BddBelow (Set.range (F i)) ∨ ∃ B : ℤ, ∀ k, |q i k| ≤ B) :
    ∃ α C : ℝ, 0 ≤ α ∧ 0 ≤ C ∧ ∀ i k, -C ≤ F i (q i k) ∧
      centralDiff (F i) (q i k) ^ 2 ≤ α * (F i (q i k) + C) + C := by
  have := Fintype.ofFinite I
  have h1 : ∀ i, ∃ α C : ℝ, 0 ≤ α ∧ 0 ≤ C ∧ ∀ k, -C ≤ F i (q i k) ∧
      centralDiff (F i) (q i k) ^ 2 ≤ α * (F i (q i k) + C) + C := fun i ↦ by
    have hσi := (abs_nonneg _).trans (hσ i 0)
    rcases hF i with ⟨C, hC⟩ | ⟨B, hB⟩
    · refine ⟨8 * (σ i + 1), |C| + 4 * (σ i + 1) ^ 2, by positivity, by positivity, fun k ↦ ?_⟩
      have h2 : ∀ n, -|C| ≤ F i n := fun n ↦ (neg_abs_le C).trans (hC ⟨n, rfl⟩)
      have h3 := sq_centralDiff_le (fun n ↦ (hσ i n).trans (le_add_of_nonneg_right zero_le_one))
        (by positivity) h2 (q i k)
      have h4 : 0 ≤ (σ i + 1) * (σ i + 1) ^ 2 := by positivity
      have h5 := sq_nonneg (σ i + 1)
      exact ⟨by linarith [h2 (q i k)], by nlinarith [abs_nonneg C]⟩
    · have h2 : ∀ n, 0 ≤ |F i n| + centralDiff (F i) n ^ 2 := fun n ↦ by positivity
      have h3 : ∀ k, |F i (q i k)| + centralDiff (F i) (q i k) ^ 2 ≤
          ∑ n ∈ Finset.Icc (-B) B, (|F i n| + centralDiff (F i) n ^ 2) := fun k ↦
        Finset.single_le_sum (f := fun n ↦ |F i n| + centralDiff (F i) n ^ 2) (fun n _ ↦ h2 n)
          (Finset.mem_Icc.2 (abs_le.1 (hB k)))
      refine ⟨0, ∑ n ∈ Finset.Icc (-B) B, (|F i n| + centralDiff (F i) n ^ 2), le_rfl,
        Finset.sum_nonneg fun n _ ↦ h2 n, fun k ↦ ⟨?_, ?_⟩⟩
      · linarith [h3 k, neg_abs_le (F i (q i k)), sq_nonneg (centralDiff (F i) (q i k))]
      · rw [zero_mul, zero_add]
        exact (le_add_of_nonneg_left (abs_nonneg _)).trans (h3 k)
  choose α C hα hC h2 using h1
  refine ⟨∑ i, α i, ∑ i, C i, Finset.sum_nonneg fun i _ ↦ hα i, Finset.sum_nonneg fun i _ ↦ hC i,
    fun i k ↦ ?_⟩
  have h3 := Finset.single_le_sum (fun i _ ↦ hα i) (Finset.mem_univ i)
  have h4 := Finset.single_le_sum (fun i _ ↦ hC i) (Finset.mem_univ i)
  obtain ⟨h5, h6⟩ := h2 i k
  refine ⟨by linarith, h6.trans (add_le_add ?_ h4)⟩
  exact mul_le_mul h3 (by linarith) (by linarith) ((hα i).trans h3)

variable [Fintype I] (hF : ∀ i, BddBelow (Set.range (F i)) ∨ ∃ B : ℤ, ∀ k, |q i k| ≤ B)
include hF

/-- The derivatives of the energies are bounded relative to the total energy. -/
theorem exists_relative_bound : ∃ α A : ℝ, 0 ≤ α ∧ 0 ≤ A ∧
    ∀ i k, centralDiff (F i) (q i k) ^ 2 ≤ α * |∑ i, ω i k| + A := by
  obtain ⟨α, C, hα, hC, h1⟩ := exists_sq_centralDiff_le hσ hF
  refine ⟨α, α * (Fintype.card I * C) + C, hα, by positivity, fun i k ↦
    ((h1 i k).2.trans ?_).trans_eq (by ring :
      α * (|∑ i, ω i k| + Fintype.card I * C) + C = _)⟩
  have h2 : F i (q i k) + C ≤ ∑ i, (F i (q i k) + C) :=
    Finset.single_le_sum (f := fun i ↦ F i (q i k) + C)
      (fun j _ ↦ by linarith [(h1 j k).1]) (Finset.mem_univ i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  have h3 : ∑ i, ω i k = ∑ i, F i (q i k) := Finset.sum_congr rfl fun i _ ↦ hq.eq_charge i k
  rw [← h3] at h2
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ hα) _
  linarith [le_abs_self (∑ i, ω i k)]

end IntegerCharges

namespace ChargeTerms

variable (h : ChargeTerms b D T c ω r f s rel) (hq : IntegerCharges b T ω q F r) {σ : I → ℝ}
  (hσ : ∀ i n, |halfSecondDiff (F i) n| ≤ σ i) [Fintype I]
  (hF : ∀ i, BddBelow (Set.range (F i)) ∨ ∃ B : ℤ, ∀ k, |q i k| ≤ B)
  [Fintype τ] {U W : UnitaryFlow ℓ²(κ, ℂ)} (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a))
  (hW : IsGeneratedBy b W (∑ a, T a)) {χ : I → ℝ} (hχ : ∀ i, ∑ a ∈ r i, c a ≤ χ i)
include h hq hσ hF hU hW hχ

/-- **The first-order product formula for functions of integer charges, without a cutoff.** Let
`H = ∑_i F_i(q_i) + ∑_a T_a`, where the terms `a ∈ r_i` change the charge `q_i` by at most one and
the others do not change it. Let `h_i` be the central difference of `F_i` at `q_i`, let `σ_i` bound
half the second difference, let `∑_{a ∈ r_i} c_a ≤ χ_i`, and let every `F_i` be bounded from below
or `q_i` be bounded. For every state `x` in the domain of the diagonal energy the error of `N` steps
is at most `(1/2) ∑_i χ_i (‖h_i x‖ + σ_i (1 + 2 χ_i |t|) ‖x‖) t² / N`. -/
theorem norm_lieStep_iterate_sub_le (x : (diagonalFlow fun k ↦ ∑ i, ω i k).generatorGraph)
    (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖(fun y ↦ diagonalFlow (fun k ↦ ∑ i, ω i k) (t / N) (W (t / N) y))^[N] x.val.1 -
        U t x.val.1‖ ≤
      ChargeSteps.lieConstant b _ (fun i k ↦ centralDiff (F i) (q i k)) σ χ x t *
        (|t| ^ 2 / N) := by
  obtain ⟨α, A, hα, hA, hrel⟩ := hq.exists_relative_bound hσ hF
  rw [h.isDiagonalAddTerms.eq_boundedFlow hW]
  exact (hq.chargeSteps hσ).norm_lieStep_iterate_sub_le h.isDiagonalAddTerms (fun _ ↦ rfl) hα hA
    hrel hU hχ x t hN

open scoped Classical in
/-- **The symmetric second-order product formula for functions of integer charges, without a
cutoff.** In the notation of `ManyBody.ChargeTerms.norm_lieStep_iterate_sub_le`, let a term change
at most `L` charges, with the sum of their `σ_i` at most `S`, and let the terms related to a given
one have total norm at most `g`. For every state `x` in the domain of the diagonal energy the error
of `N` steps is at most `ManyBody.ChargeSteps.strangConstant` times `|t|³ / N²`. -/
theorem norm_strangStep_iterate_sub_le {L : ℕ} {S : ℝ}
    (hL : ∀ a, (Finset.univ.filter fun i ↦ a ∈ r i).card ≤ L)
    (hS : ∀ a, ∑ i with a ∈ r i, σ i ≤ S) (hS0 : 0 ≤ S) {g : ℝ}
    (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hg0 : 0 ≤ g)
    (x : (diagonalFlow fun k ↦ ∑ i, ω i k).generatorGraph) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖(fun y ↦ diagonalFlow (fun k ↦ ∑ i, ω i k) (t / N / 2)
        (W (t / N) (diagonalFlow (fun k ↦ ∑ i, ω i k) (t / N / 2) y)))^[N] x.val.1 -
          U t x.val.1‖ ≤
      ChargeSteps.strangConstant b _ (fun i k ↦ centralDiff (F i) (q i k)) σ χ L S g x t *
        (|t| ^ 3 / N ^ 2) := by
  obtain ⟨α, A, hα, hA, hrel⟩ := hq.exists_relative_bound hσ hF
  rw [h.isDiagonalAddTerms.eq_boundedFlow hW]
  refine (hq.chargeSteps hσ).norm_strangStep_iterate_sub_le h.isDiagonalAddTerms (fun _ ↦ rfl) hα
    hA hrel hU hχ hL hS hS0 (rel := fun a ↦ Finset.univ.filter (rel a)) (fun a a' ha ↦ ?_) hg hg0
    x t hN
  have h1 : ¬rel a a' := by simpa using ha
  exact ⟨(h.commute a a' h1).symm, h.notMem_energy a a' h1⟩

end ChargeTerms

end Formulas

end ManyBody

end
