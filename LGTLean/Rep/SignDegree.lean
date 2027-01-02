/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Rep.LoopPolynomial

/-!
# The degree of a polynomial in a holonomy that transforms as a vector

Setting: a group `G` with a representation `D` by complex `N × N` matrices. Consider functions
`f = (f_i)` of one group element `h`, the holonomy of a loop, that transform as a vector,
`f(g h g⁻¹) = D(g) f(h)`, and whose components are polynomials of degree at most `r` in the
entries of `D(h)`. `HasLoopVector D r` says that there is such an `f ≠ 0`.

Suppose that for all signs `s ∈ {±1}^N` the group contains an element represented by the diagonal
matrix with the entries `(∏_j s_j) s_i`. For odd `N` these matrices belong to `SO(N)`. The file
proves that then `N ≤ 2 r + 1`.

*Idea of the proof.* Conjugation by such a diagonal matrix multiplies the entry `D(h)_{ij}` by
`s_i s_j`, so a monomial of degree `r` is multiplied by a product of at most `2 r` signs. The
component `f_i` has to be multiplied by `(∏_j s_j) s_i`, the product of the `N - 1` other signs.
Averaging over `s` shows that `f = 0` if `2 r < N - 1`.

This gives the lower bound on the number of copies of a matrix needed for the odd orthogonal
groups in the screening question of arXiv:1701.06941, §4.2.

## Main results

* `LGT.LoopSign.card_le_of_hasLoopVector`
-/

open Matrix Finset

noncomputable section

namespace LGT.LoopSign

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ}

/-- The sign of a bit: `-1` for `true` and `1` for `false`. -/
def bit (b : Bool) : ℂ := if b then -1 else 1

@[simp] theorem bit_sq (b : Bool) : bit b * bit b = 1 := by cases b <;> simp [bit]

/-- The diagonal entry `(∏_j s_j) s_i` of a sign matrix multiplied by the product of all signs,
with `s_j = bit (w j)`. -/
def entry (w : n → Bool) (i : n) : ℂ := (∏ j, bit (w j)) * bit (w i)

omit [DecidableEq n] in
/-- The product of two diagonal entries is `s_i s_j`: the common factor cancels. -/
theorem entry_mul (w : n → Bool) (i j : n) :
    entry w i * entry w j = bit (w i) * bit (w j) := by
  rw [entry, entry, mul_mul_mul_comm, ← prod_mul_distrib]
  simp

omit [DecidableEq n] in
@[simp] theorem entry_sq (w : n → Bool) (i : n) : entry w i * entry w i = 1 := by
  rw [entry_mul, bit_sq]

private theorem entry_toggle (w : n → Bool) {i j : n} (h : i ≠ j) :
    entry (Function.update w j (!w j)) i = -entry w i := by
  unfold entry
  rw [Function.update_of_ne h,
    ← mul_prod_erase _ (fun k ↦ bit (Function.update w j (!w j) k)) (mem_univ j),
    ← mul_prod_erase _ (fun k ↦ bit (w k)) (mem_univ j), Function.update_self]
  have hb : bit (!w j) = -bit (w j) := by cases w j <;> simp [bit]
  rw [hb, neg_mul, neg_mul]
  congr 3
  exact prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (ne_of_mem_erase hk)]

variable (z : (n → Bool) → G) (hz : ∀ w, D (z w) = diagonal (entry w))

include hz in
private theorem conjugate (w : n → Bool) (g : G) (i j : n) :
    D (z w * g * (z w)⁻¹) i j = bit (w i) * bit (w j) * D g i j := by
  have he : D (z w)⁻¹ = diagonal (entry w) := by
    have hl := congrArg (fun A ↦ A * diagonal (entry w)) (show D (z w)⁻¹ * D (z w) = 1 by
      rw [← map_mul, inv_mul_cancel, map_one])
    simpa [hz, mul_assoc, diagonal_mul_diagonal] using hl
  rw [map_mul, map_mul, hz, he, mul_diagonal, diagonal_mul, ← entry_mul]
  ring

include hz in
private theorem sum_word_eq_zero {k : ℕ} (a b : Fin k → n) (i : n) (g : G)
    (hk : k + k + 1 < Fintype.card n) :
    ∑ w : n → Bool, entry w i *
       ∏ l, D (z w * g * (z w)⁻¹) (a l) (b l) = 0 := by
  have hcard : (insert i (univ.image a ∪ univ.image b)).card < (univ : Finset n).card := by
    refine (card_insert_le _ _).trans_lt ?_
    have h := (card_union_le (univ.image a) (univ.image b)).trans
      (Nat.add_le_add card_image_le card_image_le)
    simp only [card_univ, Fintype.card_fin] at h ⊢
    omega
  obtain ⟨j, -, hj⟩ := exists_mem_notMem_of_card_lt_card hcard
  have hi : i ≠ j := by rintro rfl; exact hj (mem_insert_self ..)
  have ha (l) : a l ≠ j := fun h ↦ hj (mem_insert_of_mem
    (mem_union_left _ (mem_image.mpr ⟨l, mem_univ _, h⟩)))
  have hb (l) : b l ≠ j := fun h ↦ hj (mem_insert_of_mem
    (mem_union_right _ (mem_image.mpr ⟨l, mem_univ _, h⟩)))
  refine sum_involution (fun w _ ↦ Function.update w j (!w j)) (fun w _ ↦ ?_)
    (fun w _ _ h ↦ ?_) (fun _ _ ↦ mem_univ _) (fun w _ ↦ ?_)
  · simp only [conjugate z hz, entry_toggle _ hi, Function.update_of_ne (ha _),
      Function.update_of_ne (hb _), neg_mul, add_neg_cancel]
  · have h' := congrFun h j
    rw [Function.update_self] at h'
    cases hw : w j <;> simp [hw] at h'
  · simp

include hz in
/-- **A lower bound on the degree.** Let `G` contain, for every choice of signs `s`, an element
represented by the diagonal matrix with the entries `(∏_j s_j) s_i`. If a nonzero vector-valued
polynomial of degree at most `r` in the entries of `D(h)` transforms under conjugation of `h` by
the representation `D`, then `N ≤ 2 r + 1`. -/
theorem card_le_of_hasLoopVector {r : ℕ} (hf : HasLoopVector D r) :
    Fintype.card n ≤ r + r + 1 := by
  by_contra! h
  obtain ⟨f, hdeg, ⟨g, i, hi⟩, hc⟩ := hf
  have h0 : ∀ F ∈ loopPolynomials D r,
      ∑ w : n → Bool, entry w i * F (z w * g * (z w)⁻¹) = 0 := by
    intro F hF
    induction hF using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, a, b, rfl⟩ := hx
      exact sum_word_eq_zero z hz a b i g (by omega)
    | zero => simp
    | add x y _ _ hx hy => simp only [Pi.add_apply, mul_add, sum_add_distrib, hx, hy, zero_add]
    | smul a x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (entry _ _) a, ← mul_sum, hx, mul_zero]
  have h' (w : n → Bool) : entry w i * f i (z w * g * (z w)⁻¹) = f i g := by
    have ht := congrFun (hc (z w) g) i
    rw [hz, mulVec_diagonal] at ht
    rw [ht, ← mul_assoc, entry_sq, one_mul]
  have h₁ := h0 _ (hdeg i)
  simp only [h', sum_const, card_univ, nsmul_eq_mul] at h₁
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') hi) h₁

end LGT.LoopSign
