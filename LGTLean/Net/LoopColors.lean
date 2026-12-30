/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LoopPolynomial

/-!
# Replacing two matchings by equal and unequal colors

At each switch between two matchings on `T`, release one color equality on
a second set `U`. Suppose switching any subset of the matchings and multiplying
by `N` per switch gives exactly the change in the number of `N²`-colorings.
Multilinearity then replaces the traceless channel `N B − A` by an inequality
of two colors. It counts ordinary assignments, with no subtraction.
-/

open Finset
open scoped ComplexOrder

noncomputable section

namespace LGT.LoopPolynomial

variable {T U ι : Type} [DecidableEq T] [DecidableEq U] {N : ℕ}

def selfEdge (e : Edge U) : Edge U := (e.1, e.1)

/-- Compare the numbers of color loops for every choice of smoothings. A
self-equality when a constraint is released keeps the edge list length fixed. -/
def checkColors (k z : ℕ) :
    List (Choices T × Edge U) → ℕ → List (Edge T) → List (Edge U) → Bool
  | [], r, a, b => r + nullity a + 2 * z == k + 2 * nullity b
  | (x, e) :: l, r, a, b =>
    checkColors k z l r (x.first.1 :: x.first.2 :: a) (e :: b) &&
    match x.other with
    | none => true
    | some p => checkColors k z l (r + 1) (p.1 :: p.2 :: a) (selfEdge e :: b)

variable [Fintype T] [Fintype U]

private theorem color_base (hN : 2 ≤ N) {k r : ℕ} (a : List (Edge T)) (b z : List (Edge U))
    (ha : a.length = Fintype.card T) (hb : b.length = z.length)
    (hc : r + nullity a + 2 * nullity z = k + 2 * nullity b) :
    (N : ℂ) ^ r * (∑ c : T → Fin N, constraints c a) *
        (∑ c : U → Fin (N ^ 2), constraints c z) =
      (N : ℂ) ^ k * ∑ c : U → Fin (N ^ 2), constraints c b := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have he : (∑ c : T → Fin N, constraints c a) = (N : ℂ) ^ nullity a := by
    apply mul_left_cancel₀ (pow_ne_zero a.length hn)
    rw [sum_constraints, ha, pow_add]
  rw [he, ← pow_add]
  apply mul_left_cancel₀ (pow_ne_zero z.length (pow_ne_zero 2 hn))
  rw [mul_left_comm, mul_left_comm _ ((N : ℂ) ^ k), ← Nat.cast_pow N 2, sum_constraints,
    ← hb, sum_constraints]
  push_cast
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  omega

/-- The switched channel asks the two colors to differ. -/
def testEdge (q : Choices T) (e : Edge U) (s : Bool) (c : U → Fin N) :=
  if s && q.other.isSome then 1 - delta c e else delta c e

private theorem color_step (hN : 2 ≤ N) (q : ι → Choices T) (e : ι → Edge U) (s : ι → Bool)
    (l : List ι) {k r : ℕ} (a : List (Edge T)) (b z : List (Edge U))
    (ha : 2 * l.length + a.length = Fintype.card T) (hb : l.length + b.length = z.length)
    (hc : checkColors k (nullity z) (l.map fun i ↦ (q i, e i)) r a b) :
    (N : ℂ) ^ r * (∑ c : T → Fin N,
        (l.map fun i ↦ value c ((q i).choose (s i))).prod * constraints c a) *
        (∑ c : U → Fin (N ^ 2), constraints c z) =
      (N : ℂ) ^ k * ∑ c : U → Fin (N ^ 2),
        (l.map fun i ↦ testEdge (q i) (e i) (s i) c).prod * constraints c b := by
  induction l generalizing r a b with
  | nil =>
    simp only [List.length_nil, mul_zero, zero_add] at ha hb
    simp only [checkColors, List.map_nil, beq_iff_eq] at hc
    simpa only [List.map_nil, List.prod_nil, one_mul] using color_base hN a b z ha hb hc
  | cons i l ih =>
    simp only [List.map_cons, checkColors, Bool.and_eq_true] at hc
    simp only [List.length_cons] at ha hb
    have hi := ih ((q i).first.1 :: (q i).first.2 :: a) (e i :: b)
      (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega) hc.1
    have u (c : T → Fin N) (p : Matching T) (w : ℂ) :
        w * constraints c (p.1 :: p.2 :: a) =
          matchingValue c p * (w * constraints c a) := by
      simp only [constraints, List.map_cons, List.prod_cons, matchingValue]
      ring
    have v (c : U → Fin (N ^ 2)) (p : Edge U) (w : ℂ) :
        w * constraints c (p :: b) = delta c p * (w * constraints c b) := by
      simp only [constraints, List.map_cons, List.prod_cons]
      ring
    simp only [u, v] at hi
    cases ho : (q i).other with
    | none =>
      simpa only [List.map_cons, List.prod_cons, value, Choices.choose, testEdge, ho,
        Option.isSome_none, Bool.and_false, Bool.false_eq_true, ite_false, mul_assoc] using hi
    | some p =>
      cases hs : s i
      · simpa only [List.map_cons, List.prod_cons, value, Choices.choose, testEdge, ho, hs,
          Bool.false_and, Bool.false_eq_true, ite_false, mul_assoc] using hi
      have hj := ih (r := r + 1) (p.1 :: p.2 :: a) (selfEdge (e i) :: b)
        (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
        (by simpa only [ho] using hc.2)
      have hself (c : U → Fin (N ^ 2)) : delta c (selfEdge (e i)) = 1 := by simp [delta, selfEdge]
      simp only [u, v, hself, one_mul, pow_succ, mul_assoc] at hj
      simp only [List.map_cons, List.prod_cons, value, Choices.choose, testEdge, ho, hs,
        Option.isSome_some, Bool.true_and, ite_true, sub_mul, one_mul, mul_assoc,
        sum_sub_distrib, ← mul_sum, mul_sub]
      simp only [mul_assoc] at hi
      simpa only [mul_assoc, testEdge, Choices.choose, value] using congrArg₂ (· - ·) hj hi

private theorem indicator_prod {α : Type} (l : List α) (P : α → Bool) (f : α → ℂ)
    (h : ∀ i, f i = if P i then 1 else 0) :
    (l.map f).prod = if l.all P then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, h a, ih, List.all_cons]
    by_cases ha : P a = true <;> simp [ha]

/-- Assign one color to each site of `U`. Respect all the fixed equalities `b`.
Across the remaining pairs the colors must coincide exactly when the arm
does not carry the second channel. -/
def colorCount (Q : ℕ) (q : ι → Choices T) (e : ι → Edge U) (s : ι → Bool)
    (l : List ι) (b : List (Edge U)) : ℕ :=
  #{c : U → Fin Q | (l.all fun i ↦
    (c (e i).1 == c (e i).2) != (s i && (q i).other.isSome)) &&
      b.all fun x ↦ c x.1 == c x.2}

omit [DecidableEq T] [Fintype T] in
private theorem sum_tests (Q : ℕ) (q : ι → Choices T) (e : ι → Edge U) (s : ι → Bool)
    (l : List ι) (b : List (Edge U)) :
    (∑ c : U → Fin Q, (l.map fun i ↦ testEdge (q i) (e i) (s i) c).prod * constraints c b) =
      (colorCount Q q e s l b : ℂ) := by
  rw [colorCount, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  have h1 (i) : testEdge (q i) (e i) (s i) c =
      if ((c (e i).1 == c (e i).2) != (s i && (q i).other.isSome)) then 1 else 0 := by
    unfold testEdge delta
    cases s i <;> cases (q i).other <;>
      by_cases h : c (e i).1 = c (e i).2 <;> simp [h]
  have h2 (x : Edge U) : delta c x = if c x.1 == c x.2 then 1 else 0 := by simp [delta]
  rw [indicator_prod l _ _ h1, constraints, indicator_prod b _ _ h2]
  simp only [Bool.and_eq_true, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
  split_ifs <;> norm_num <;> tauto

/-- **Positive coloring representation.** If the loop exponents pass the
switching test, each tensor entry is proportional to a count of colorings. -/
theorem sum_eq_colorCount (hN : 2 ≤ N) (q : ι → Choices T) (e : ι → Edge U) (s : ι → Bool)
    (l : List ι) (b : List (Edge U)) (k : ℕ) (hlen : 2 * l.length = Fintype.card T)
    (hc : checkColors k (nullity (l.map e ++ b)) (l.map fun i ↦ (q i, e i)) 0 [] b) :
    (∑ c : T → Fin N, (l.map fun i ↦ value c ((q i).choose (s i))).prod) *
        (colorCount (N ^ 2) q e (fun _ ↦ false) l b : ℂ) =
      (N : ℂ) ^ k * colorCount (N ^ 2) q e s l b := by
  have h := color_step hN q e s l [] b (l.map e ++ b) (by simpa using hlen) (by simp) hc
  rw [← sum_tests, ← sum_tests]
  simpa only [pow_zero, one_mul, constraints, List.map_nil, List.prod_nil, mul_one,
    List.map_append, List.prod_append, List.map_map, Function.comp_apply, Function.comp_def,
    testEdge, Bool.false_and, Bool.false_eq_true, ite_false] using h

omit [DecidableEq T] [Fintype T] in
theorem colorCount_first_pos {Q : ℕ} (hQ : 0 < Q) (q : ι → Choices T) (e : ι → Edge U)
    (l : List ι) (b : List (Edge U)) :
    0 < colorCount Q q e (fun _ ↦ false) l b := by
  refine card_pos.mpr ⟨fun _ ↦ ⟨0, hQ⟩, ?_⟩
  simp

end LGT.LoopPolynomial
