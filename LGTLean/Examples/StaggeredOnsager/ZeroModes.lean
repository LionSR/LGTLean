/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StaggeredOnsager.Taste
import LGTLean.Net.Elementary
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# The zero modes of the staggered kinetic term

On the periodic lattice `(ℤ/L)ᵈ`, `L` even, each Majorana component of the massless staggered
fermion of arXiv:2612.10180, eq. (staggered-fermion-Hamiltonian-d+1D), has the kinetic operator

`(K f)(r) = ∑ᵢ ηᵢ(r) (f(r + eᵢ) - f(r - eᵢ))`.

* The shifts commute with `K` (`hop_latticeShift`).
* The zero modes of `K` are the functions of the parities of the coordinates
  (`hop_eq_zero_iff`), so there are `2ᵈ` of them.
* A shift by `s` acts on them by the matrix `taste` of the parity of `s`
  (`latticeShift_comp_parity`).
* On the product of a function `φ` and a zero mode `g`, `K` is the difference operator on `φ` in
  the direction `i` times the matrix `velocity eᵢ` on `g`, summed over `i` (`hop_mul_comp_parity`).

This justifies reading the continuum limit off the matrices `taste` and `velocity`.
-/

open Finset Matrix

namespace LGT.StaggeredOnsager

variable {d L : ℕ}

section

variable (hL : 2 ∣ L)

/-- The parities of the coordinates. -/
def parity : TorusSite d L →+ Parity d where
  toFun r i := ZMod.castHom hL (ZMod 2) (r i)
  map_zero' := funext fun _ ↦ map_zero (ZMod.castHom hL (ZMod 2))
  map_add' _ _ := funext fun _ ↦ map_add (ZMod.castHom hL (ZMod 2)) _ _

lemma parity_single (i : Fin d) : parity hL (Pi.single i 1 : TorusSite d L) = Pi.single i 1 := by
  ext j
  change ZMod.castHom hL (ZMod 2) _ = _
  by_cases h : j = i
  · subst h; rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

lemma neg_parity (S : Parity d) : -S = S := by
  rw [neg_eq_iff_add_eq_zero, parity_add_self]

lemma parity_add_single (r : TorusSite d L) (i : Fin d) :
    parity hL (r + Pi.single i 1) = parity hL r + Pi.single i 1 := by
  rw [map_add, parity_single]

lemma parity_sub_single (r : TorusSite d L) (i : Fin d) :
    parity hL (r - Pi.single i 1) = parity hL r + Pi.single i 1 := by
  rw [map_sub, parity_single, sub_eq_add_neg, neg_parity]

/-- The shift by `s`, with its staggering sign. For `s = eᵢ` this is `Sᵢ`,
eq. (lattice-shift-action); a product of shifts is a shift up to the sign. -/
def latticeShift (s : TorusSite d L) (f : TorusSite d L → ℝ) (r : TorusSite d L) : ℝ :=
  sgn ℝ (twist (parity hL s) (parity hL r)) * f (r + s)

/-- The part of the kinetic operator in the direction `i`. -/
def hopDir (i : Fin d) (f : TorusSite d L → ℝ) (r : TorusSite d L) : ℝ :=
  sgn ℝ (twist (parity hL r) (Pi.single i 1)) *
    (f (r + Pi.single i 1) - f (r - Pi.single i 1))

/-- The kinetic operator of one Majorana component. -/
def hop (f : TorusSite d L → ℝ) (r : TorusSite d L) : ℝ := ∑ i, hopDir hL i f r

/-- **Shifts are symmetries of the kinetic term.** -/
theorem hop_latticeShift (s : TorusSite d L) (f : TorusSite d L → ℝ) :
    hop hL (latticeShift hL s f) = latticeShift hL s (hop hL f) := by
  ext r
  simp only [hop, hopDir, latticeShift, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have e1 : r + Pi.single i 1 + s = r + s + Pi.single i 1 := by abel
  have e2 : r - Pi.single i 1 + s = r + s - Pi.single i 1 := by abel
  rw [parity_add_single, parity_sub_single, map_add, twist_add_right, twist_add_left, sgn_add,
    sgn_add, e1, e2]
  ring

/-- The action of a shift on a function of the parities. -/
theorem latticeShift_comp_parity (s : TorusSite d L) (g : Parity d → ℝ) :
    latticeShift hL s (g ∘ parity hL) = (taste ℝ (parity hL s) *ᵥ g) ∘ parity hL := by
  ext r
  simp [latticeShift, taste, mulVec, dotProduct]

/-- The kinetic operator on the product of a function and a zero mode. -/
theorem hop_mul_comp_parity (φ : TorusSite d L → ℝ) (g : Parity d → ℝ) (r : TorusSite d L) :
    hop hL (fun q ↦ φ q * g (parity hL q)) r =
      ∑ i, (φ (r + Pi.single i 1) - φ (r - Pi.single i 1)) *
        (velocity ℝ (Pi.single i 1) *ᵥ g) (parity hL r) := by
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [hopDir, parity_add_single, parity_sub_single, velocity, mulVec,
    dotProduct, of_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  ring

lemma twist_single_single (i j : Fin d) :
    twist (Pi.single i 1 : Parity d) (Pi.single j 1) = if i < j then 1 else 0 := by
  unfold twist
  rw [sum_eq_single i, sum_eq_single j]
  · simp
  · intro l _ hl; simp [hl]
  · simp
  · intro k _ hk; simp [hk]
  · simp

lemma hopDir_anticomm {i j : Fin d} (hij : i ≠ j) (f : TorusSite d L → ℝ) :
    hopDir hL i (hopDir hL j f) = -hopDir hL j (hopDir hL i f) := by
  ext r
  have e1 : r + Pi.single i 1 + Pi.single j 1 = r + Pi.single j 1 + Pi.single i 1 := by abel
  have e2 : r + Pi.single i 1 - Pi.single j 1 = r - Pi.single j 1 + Pi.single i 1 := by abel
  have e3 : r - Pi.single i 1 + Pi.single j 1 = r + Pi.single j 1 - Pi.single i 1 := by abel
  have e4 : r - Pi.single i 1 - Pi.single j 1 = r - Pi.single j 1 - Pi.single i 1 := by abel
  simp only [hopDir, Pi.neg_apply, parity_add_single, parity_sub_single, twist_add_left,
    sgn_add, twist_single_single, e1, e2, e3, e4]
  rcases lt_or_gt_of_ne hij with h | h <;> simp [h, h.not_gt] <;> ring

variable [NeZero L]

lemma sum_mul_hopDir (i : Fin d) (f g : TorusSite d L → ℝ) :
    ∑ r, f r * hopDir hL i g r = -∑ r, hopDir hL i f r * g r := by
  have hs : twist (Pi.single i 1 : Parity d) (Pi.single i 1) = 0 := by
    simp [twist_single_single]
  have h1 : ∑ r, f r * sgn ℝ (twist (parity hL r) (Pi.single i 1)) * g (r + Pi.single i 1) =
      ∑ r, sgn ℝ (twist (parity hL r) (Pi.single i 1)) * f (r - Pi.single i 1) * g r := by
    refine Fintype.sum_equiv (Equiv.addRight (Pi.single i 1)) _ _ fun r ↦ ?_
    simp [parity_add_single, twist_add_left, hs, mul_comm]
  have h2 : ∑ r, f r * sgn ℝ (twist (parity hL r) (Pi.single i 1)) * g (r - Pi.single i 1) =
      ∑ r, sgn ℝ (twist (parity hL r) (Pi.single i 1)) * f (r + Pi.single i 1) * g r := by
    refine Fintype.sum_equiv (Equiv.subRight (Pi.single i 1)) _ _ fun r ↦ ?_
    simp [parity_sub_single, twist_add_left, hs, mul_comm]
  have h3 : ∑ r, f r * hopDir hL i g r =
      ∑ r, f r * sgn ℝ (twist (parity hL r) (Pi.single i 1)) * g (r + Pi.single i 1) -
      ∑ r, f r * sgn ℝ (twist (parity hL r) (Pi.single i 1)) * g (r - Pi.single i 1) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun r _ ↦ by rw [hopDir]; ring
  rw [h3, h1, h2, ← sum_sub_distrib, ← sum_neg_distrib]
  exact sum_congr rfl fun r _ ↦ by rw [hopDir]; ring

/-- The kinetic operator squares to a sum over the directions. -/
lemma sum_hop_sq (f : TorusSite d L → ℝ) :
    ∑ r, hop hL f r * hop hL f r =
      ∑ i : Fin d, ∑ r : TorusSite d L, (f (r + Pi.single i 1) - f (r - Pi.single i 1)) ^ 2 := by
  have hcross (i j : Fin d) (hij : i ≠ j) :
      ∑ r, hopDir hL i f r * hopDir hL j f r = 0 := by
    have h1 := sum_mul_hopDir hL i f (hopDir hL j f)
    have h2 := sum_mul_hopDir hL j f (hopDir hL i f)
    have h3 : ∑ r, f r * hopDir hL i (hopDir hL j f) r =
        -∑ r, f r * hopDir hL j (hopDir hL i f) r := by
      rw [hopDir_anticomm hL hij, ← sum_neg_distrib]
      exact sum_congr rfl fun r _ ↦ by simp
    have h4 : ∑ r, hopDir hL j f r * hopDir hL i f r = ∑ r, hopDir hL i f r * hopDir hL j f r :=
      sum_congr rfl fun r _ ↦ mul_comm _ _
    linarith
  simp only [hop, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm, sum_eq_single i (fun j _ hj ↦ hcross i j hj.symm) (by simp)]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [hopDir, mul_mul_mul_comm, sgn_mul_self, one_mul, sq]

lemma exists_eq_two_mul {a : ZMod L} (h : ZMod.castHom hL (ZMod 2) a = 0) : ∃ m : ℕ, a = 2 * m := by
  have h1 : ((a.val : ℕ) : ZMod 2) = 0 := by
    rw [← h]; conv_rhs => rw [← ZMod.natCast_zmod_val a]
    simp
  obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h1
  exact ⟨m, by rw [← ZMod.natCast_zmod_val a, hm]; push_cast; rfl⟩

/-- **The zero modes** of the staggered kinetic term are the functions of the parities. -/
theorem hop_eq_zero_iff (f : TorusSite d L → ℝ) :
    hop hL f = 0 ↔ ∃ g : Parity d → ℝ, f = g ∘ parity hL := by
  constructor
  · intro h
    have h1 := sum_hop_sq hL f
    simp only [h, Pi.zero_apply, mul_zero, sum_const_zero] at h1
    have h2 (i : Fin d) (r : TorusSite d L) : f (r + Pi.single i 1) = f (r - Pi.single i 1) := by
      have h3 := (sum_eq_zero_iff_of_nonneg fun i _ ↦ sum_nonneg fun r _ ↦ sq_nonneg _).1
        h1.symm i (mem_univ i)
      have h4 := (sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg _).1 h3 r (mem_univ r)
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)
    have h5 (i : Fin d) (r : TorusSite d L) (m : ℕ) : f (r + Pi.single i (2 * (m : ZMod L)))
        = f r := by
      induction m with
      | zero => simp
      | succ m ih =>
        have := h2 i (r + Pi.single i (2 * (m : ZMod L)) + Pi.single i 1)
        rw [add_sub_cancel_right, ih, add_assoc, add_assoc, ← Pi.single_add, ← Pi.single_add]
          at this
        rw [← this]; congr 3; push_cast; ring
    have h6 (r q : TorusSite d L) (hq : parity hL q = 0) : f (r + q) = f r := by
      rw [← Finset.univ_sum_single q]
      refine Finset.induction_on (univ : Finset (Fin d)) (by simp) fun i s hi ih ↦ ?_
      obtain ⟨m, hm⟩ := exists_eq_two_mul hL (congrFun hq i)
      rw [sum_insert hi, add_comm (Pi.single i _), ← add_assoc, hm, h5, ih]
    refine ⟨fun p ↦ f fun i ↦ ((p i).val : ZMod L), funext fun r ↦ ?_⟩
    change f r = f fun i ↦ ((parity hL r i).val : ZMod L)
    set q : TorusSite d L := fun i ↦ ((parity hL r i).val : ZMod L) with hq
    rw [← h6 q (r - q) ?_, add_sub_cancel]
    rw [map_sub, sub_eq_zero]
    ext i
    exact ((map_natCast (ZMod.castHom hL (ZMod 2)) _).trans (ZMod.natCast_zmod_val _)).symm
  · rintro ⟨g, rfl⟩
    ext r
    refine sum_eq_zero fun i _ ↦ ?_
    simp [hopDir, parity_add_single, parity_sub_single]

end

end LGT.StaggeredOnsager
