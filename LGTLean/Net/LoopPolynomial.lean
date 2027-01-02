/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Contractions of Kronecker deltas as polynomials in the number of colours

Let `T` be a finite set of indices with values in `{1, …, N}`, `N ≥ 2`. A list `es` of pairs of
indices stands for the product of the Kronecker deltas `δ_{c i, c j}`. Its sum over all values
`c : T → Fin N` is `N` to the number of connected components of the graph with the edges `es`. This
number is computed by eliminating one index after the other. If there are as many edges as vertices,
it is the number `LGT.LoopPolynomial.nullity es` of redundant equalities.

The tensors with four indices that are contracted are products `A` of two deltas
(`LGT.LoopPolynomial.Matching`), and the combinations `N B - A` of two of them
(`LGT.LoopPolynomial.Channel`). If the tensors contain as many pairs as there are indices, the
contraction is a polynomial in `N` with integer coefficients. `LGT.LoopPolynomial.contract` computes
its coefficients in powers of `N - 2` from the lists of pairs. If they are all nonnegative, the
contraction is nonnegative for every integer `N ≥ 2`; no values of `N` have to be tested.

## Main definitions

* `LGT.LoopPolynomial.eval N p`: the value `∑ k, p k (N - 2) ^ k` of a list `p` of integers.
* `LGT.LoopPolynomial.Choices`: a first product of deltas `A` and possibly a second one `B`; the bit
  `false` selects `A` and the bit `true` selects `N B - A`.
* `LGT.LoopPolynomial.allPolys`: the polynomials for all selections, stored in a binary tree.
* `LGT.LoopPolynomial.check`: the test that all coefficients of all these polynomials are
  nonnegative.

## Main results

* `LGT.LoopPolynomial.sum_constraints`: the sum of a product of deltas.
* `LGT.LoopPolynomial.eval_contract`: `contract` computes the contraction.
* `LGT.LoopPolynomial.sum_nonneg_of_check`: **if `check` succeeds, every contraction of the tensors
  is nonnegative, for every `N ≥ 2`.**
-/

namespace LGT.LoopPolynomial

open Finset

section Equalities

variable {T : Type} [DecidableEq T] {N : ℕ}

/-- One equality between color indices. -/
abbrev Edge (T : Type) := T × T

/-- The Kronecker delta of the values of the two indices of a pair: `1` if they are equal and `0` if
not. -/
noncomputable def delta (c : T → Fin N) (e : Edge T) : ℂ := if c e.1 = c e.2 then 1 else 0

/-- The product of the Kronecker deltas of a list of pairs of indices. -/
noncomputable def constraints (c : T → Fin N) (es : List (Edge T)) : ℂ := (es.map (delta c)).prod

private def identify (i j : T) (es : List (Edge T)) : List (Edge T) :=
  es.map (Prod.map (Function.update id i j) (Function.update id i j))

/-- The number of redundant equalities in a list of pairs: the pairs are processed in order, each
one identifies its two indices, and a pair of two indices that are already identified is counted.
This is the number of independent cycles of the graph with these edges. -/
def nullity : List (Edge T) → ℕ
  | [] => 0
  | (i, j) :: es => if i = j then nullity es + 1 else nullity (identify i j es)
termination_by es => es.length
decreasing_by all_goals simp [identify]

variable [Fintype T]

private theorem sum_identify (i j : T) (h : i ≠ j) (es : List (Edge T)) :
    (N : ℂ) * ∑ c : T → Fin N, constraints c ((i, j) :: es) =
      ∑ c : T → Fin N, constraints c (identify i j es) := by
  let E := (Equiv.piSplitAt i (fun _ ↦ Fin N)).symm
  rw [← E.sum_comp, ← E.sum_comp (fun c ↦ constraints c (identify i j es)),
    Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  let z := y ⟨j, h.symm⟩
  have hE (u : Fin N) : E (u, y) ∘ Function.update id i j = E (z, y) := by
    funext k
    by_cases hk : k = i
    · subst k; simp [E, Equiv.piSplitAt_symm_apply, h.symm, z]
    · simp [E, Equiv.piSplitAt_symm_apply, hk]
  have h₁ (u : Fin N) : constraints (E (u, y)) ((i, j) :: es) =
      if u = z then constraints (E (u, y)) es else 0 := by
    simp [constraints, delta, E, Equiv.piSplitAt_symm_apply, h.symm, z]
  have h₂ (u : Fin N) : constraints (E (u, y)) (identify i j es) =
      constraints (E (z, y)) es := by
    simp only [constraints, identify, List.map_map]
    exact congrArg List.prod (congrArg (fun f ↦ es.map (delta f)) (hE u))
  simp [h₁, h₂]

/-- `N ^ |es| · ∑_c ∏_{(i, j) ∈ es} δ_{c i, c j} = N ^ (|T| + nullity es)`. So for `N ≥
1` the sum is `N` to the number `|T| + nullity es - |es|` of connected components. -/
theorem sum_constraints (N : ℕ) (es : List (Edge T)) :
    (N : ℂ) ^ es.length * ∑ c : T → Fin N, constraints c es =
      (N : ℂ) ^ (Fintype.card T + nullity es) := by
  induction es using nullity.induct with
  | case1 => simp [constraints, nullity]
  | case2 i es ih =>
    simp only [constraints, List.map_cons, List.prod_cons, delta, ite_true, one_mul] at ih ⊢
    rw [nullity, ite_eq_left rfl, List.length_cons, pow_succ, mul_right_comm, ih,
      ← Nat.add_assoc, pow_succ]
  | case3 i j es h ih =>
    rw [nullity, ite_eq_right h, List.length_cons, pow_succ, mul_assoc, sum_identify i j h]
    simpa only [identify, List.length_map] using ih

end Equalities
open scoped ComplexOrder

/-! Polynomials stored in increasing powers of `N - 2`. -/

/-- The difference of two polynomials, as lists of coefficients of possibly different lengths. -/
def diff : List ℤ → List ℤ → List ℤ
  | [], q => q.map (-·)
  | p, [] => p
  | x :: p, y :: q => (x - y) :: diff p q

/-- The coefficients, in powers of `N - 2`, of `N` times a polynomial: `N = (N - 2) + 2`. -/
def timesN (p : List ℤ) := diff (0 :: p) (p.map fun z ↦ -2 * z)

/-- The coefficients of `N ^ k` in powers of `N - 2`. -/
def monomial : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => timesN (monomial k)

/-- The value `∑ k, p k (N - 2) ^ k` of the polynomial with the coefficients `p`. -/
noncomputable def eval (N : ℕ) : List ℤ → ℂ
  | [] => 0
  | x :: p => x + ((N : ℂ) - 2) * eval N p

theorem eval_scale (N : ℕ) (k : ℤ) (p : List ℤ) :
    eval N (p.map fun z ↦ k * z) = k * eval N p := by
  induction p with
  | nil => simp [eval]
  | cons x p ih => simp only [List.map_cons, eval, ih, Int.cast_mul]; ring

theorem eval_diff (N : ℕ) (p q : List ℤ) :
    eval N (diff p q) = eval N p - eval N q := by
  induction p generalizing q with
  | nil =>
    rw [diff, eval, zero_sub]
    simpa using eval_scale N (-1) q
  | cons x p ih =>
    cases q with
    | nil => simp [diff, eval]
    | cons y q => simp only [diff, eval, ih, Int.cast_sub]; ring

theorem eval_timesN (N : ℕ) (p : List ℤ) :
    eval N (timesN p) = N * eval N p := by
  rw [timesN, eval_diff, eval, eval_scale]
  push_cast
  ring

theorem eval_monomial (N k : ℕ) : eval N (monomial k) = (N : ℂ) ^ k := by
  induction k with
  | zero => simp [monomial, eval]
  | succ k ih => rw [monomial, eval_timesN, ih, pow_succ']

/-- All coefficients of the list are nonnegative. -/
def positiveCoeffs (p : List ℤ) := p.all (fun z ↦ decide (0 ≤ z))

/-- A polynomial with nonnegative coefficients in powers of `N - 2` is nonnegative for every
`N ≥ 2`. -/
theorem eval_nonneg {N : ℕ} (hN : 2 ≤ N) {p : List ℤ} (hp : positiveCoeffs p) :
    0 ≤ eval N p := by
  induction p with
  | nil => exact le_rfl
  | cons x p ih =>
    simp only [positiveCoeffs, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    rw [eval]
    exact add_nonneg (by exact_mod_cast hp.1)
      (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hN)) (ih hp.2))

/-- A pairing of four indices, written as the two pairs. It stands for the product of two deltas. A
tensor with two indices can be written with a second pair `(i, i)`, whose delta is `1`. -/
abbrev Matching (T : Type) := Edge T × Edge T

/-- One of the two kinds of tensors with four indices: the product `A` of two deltas, or `N B - A`
for two such products. -/
inductive Channel (T : Type)
  /-- The product of two deltas. -/
  | fixed (a : Matching T)
  /-- The combination `N B - A` of two products of deltas. -/
  | traceless (a b : Matching T)

variable {T : Type} {N : ℕ}

/-- The product of the two deltas of a pairing, at the values `c` of the indices. -/
noncomputable def matchingValue (c : T → Fin N) (a : Matching T) : ℂ :=
  delta c a.1 * delta c a.2

/-- The value of a tensor at the values `c` of the indices: `A` for `fixed a` and `N B - A` for
`traceless a b`. -/
noncomputable def value (c : T → Fin N) : Channel T → ℂ
  | .fixed a => matchingValue c a
  | .traceless a b => N * matchingValue c b - matchingValue c a

variable [DecidableEq T]

/-- The coefficients, in powers of `N - 2`, of the contraction of a list of tensors and a list of
deltas. A product of two deltas is added to the list of deltas, and `N B - A` is expanded. -/
def contract : List (Channel T) → List (Edge T) → List ℤ
  | [], es => monomial (nullity es)
  | .fixed a :: l, es => contract l (a.1 :: a.2 :: es)
  | .traceless a b :: l, es =>
    diff (timesN (contract l (b.1 :: b.2 :: es))) (contract l (a.1 :: a.2 :: es))

variable [Fintype T]

/-- Let the tensors in `l` and the pairs in `es` have together as many pairs as there are indices.
For `N ≥ 2` the polynomial `contract l es` has the value
`∑_c (∏_{x ∈ l} value c x) ∏_{(i, j) ∈ es} δ_{c i, c j}` at `N`. -/
theorem eval_contract (hN : 2 ≤ N) (l : List (Channel T)) (es : List (Edge T))
    (hlen : 2 * l.length + es.length = Fintype.card T) :
    eval N (contract l es) =
      ∑ c : T → Fin N, (l.map (value c)).prod * constraints c es := by
  induction l generalizing es with
  | nil =>
    have h : es.length = Fintype.card T := by simpa using hlen
    simp only [contract, eval_monomial, List.map_nil, List.prod_nil, one_mul]
    have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    refine mul_left_cancel₀ (pow_ne_zero es.length hn) ?_
    rw [sum_constraints, h, pow_add]
  | cons a l ih =>
    have h (p : Matching T) : eval N (contract l (p.1 :: p.2 :: es)) =
        ∑ c : T → Fin N, matchingValue c p * (l.map (value c)).prod * constraints c es := by
      rw [ih _ (by simp only [List.length_cons] at hlen ⊢; omega)]
      refine sum_congr rfl fun c _ ↦ ?_
      simp only [matchingValue, constraints, List.map_cons, List.prod_cons]
      ring
    cases a with
    | fixed p => simpa only [contract, List.map_cons, List.prod_cons, value] using h p
    | traceless a b =>
      simp only [contract, eval_diff, eval_timesN, h, mul_sum, ← sum_sub_distrib,
        List.map_cons, List.prod_cons, value]
      exact sum_congr rfl fun c _ ↦ by ring

/-- A product `A` of two deltas and, possibly, a second one `B`. -/
structure Choices (T : Type) where
  /-- The first product `A`. -/
  first : Matching T
  /-- The second product `B`, if there is one. -/
  other : Option (Matching T) := none

/-- The tensor selected by a bit: `A` for `false`, and `N B - A` for `true`. Without a second
product `B` it is `A` for both bits. -/
def Choices.choose (x : Choices T) (s : Bool) : Channel T :=
  match x.other, s with
  | some b, true => .traceless x.first b
  | _, _ => .fixed x.first

/-- The list of all pairs of the first products `A`. -/
def firstEdges (l : List (Choices T)) : List (Edge T) :=
  l.flatMap fun x ↦ [x.first.1, x.first.2]

/-- If the products of deltas contain as many pairs as there are indices, the contraction of all the
first products `A` is `N ^ nullity (firstEdges l)`. -/
theorem sum_first (hN : 2 ≤ N) (l : List (Choices T)) (hlen : 2 * l.length = Fintype.card T) :
    (∑ c : T → Fin N, (l.map fun x ↦ value c (x.choose false)).prod) =
      (N : ℂ) ^ nullity (firstEdges l) := by
  have hl (L : List (Choices T)) : (firstEdges L).length = 2 * L.length := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      simp only [firstEdges, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at ih ⊢
      omega
  have hv (c : T → Fin N) (L : List (Choices T)) :
      (L.map fun x ↦ value c (x.choose false)).prod = constraints c (firstEdges L) := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      have h : x.choose false = .fixed x.first := by unfold Choices.choose; cases x.other <;> rfl
      rw [List.map_cons, List.prod_cons, h, ih]
      simp [constraints, firstEdges, value, matchingValue, mul_assoc]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  refine mul_left_cancel₀ (pow_ne_zero (firstEdges l).length hn) ?_
  simp_rw [hv]
  rw [sum_constraints, hl l, hlen, pow_add]

/-- A binary tree with a list of coefficients at every leaf. A branching belongs to a position with
two products of deltas. -/
inductive PolyTree
  /-- A single polynomial. -/
  | leaf (p : List ℤ)
  /-- The trees for the bit `false` and for the bit `true`. -/
  | branch (first traceless : PolyTree)

/-- Combine two trees of the same shape leafwise. -/
def PolyTree.zipWith (f : List ℤ → List ℤ → List ℤ) : PolyTree → PolyTree → PolyTree
  | .leaf p, .leaf q => .leaf (f p q)
  | .branch l₁ r₁, .branch l₂ r₂ => .branch (zipWith f l₁ l₂) (zipWith f r₁ r₂)
  | t, _ => t

/-- Check a predicate on every leaf of a tree. -/
def PolyTree.all (P : List ℤ → Bool) : PolyTree → Bool
  | .leaf p => P p
  | .branch l r => all P l && all P r

/-- The polynomial at the leaf that is reached by the bits `bs` along the list `l`. A bit at a
position without a second product is ignored. -/
def PolyTree.get {T : Type} : List (Choices T) → List Bool → PolyTree → List ℤ
  | [], _, .leaf p => p
  | x :: l, b :: bs, t =>
    match x.other, t with
    | some _, .branch t₁ t₂ => if b then t₂.get l bs else t₁.get l bs
    | _, t => t.get l bs
  | _, _, .leaf p => p
  | _, _, .branch _ _ => []

/-- The tree branches exactly at the positions of `l` that have a second product. -/
inductive PolyTree.HasShape {T : Type} : List (Choices T) → PolyTree → Prop
  | nil (p : List ℤ) : HasShape [] (.leaf p)
  | single {x : Choices T} {l : List (Choices T)} {t : PolyTree}
      (hx : x.other = none) (ht : HasShape l t) : HasShape (x :: l) t
  | split {x : Choices T} {b : Matching T} {l : List (Choices T)} {t₁ t₂ : PolyTree}
      (hx : x.other = some b) (h₁ : HasShape l t₁) (h₂ : HasShape l t₂) :
      HasShape (x :: l) (.branch t₁ t₂)

theorem PolyTree.zipWith_hasShape {T : Type} {f : List ℤ → List ℤ → List ℤ}
    {l : List (Choices T)} {t₁ t₂ : PolyTree}
    (h₁ : t₁.HasShape l) (h₂ : t₂.HasShape l) : (t₁.zipWith f t₂).HasShape l := by
  induction h₁ generalizing t₂ with
  | nil p =>
    cases h₂ with
    | nil q => exact .nil _
  | single hx _ ih =>
    cases h₂ with
    | single _ h₂' => exact .single hx (ih h₂')
    | split hx' => simp [hx] at hx'
  | split hx _ _ ih₁ ih₂ =>
    cases h₂ with
    | single hx' => simp [hx] at hx'
    | split _ h₂₁ h₂₂ => exact .split hx (ih₁ h₂₁) (ih₂ h₂₂)

/-- The polynomial of `zipWith f t₁ t₂` at a leaf is `f` of the two polynomials at this leaf. -/
theorem PolyTree.get_zipWith {T : Type} {f : List ℤ → List ℤ → List ℤ}
    {l : List (Choices T)} {t₁ t₂ : PolyTree}
    (h₁ : t₁.HasShape l) (h₂ : t₂.HasShape l) {bs : List Bool} (hbs : bs.length = l.length) :
    (t₁.zipWith f t₂).get l bs = f (t₁.get l bs) (t₂.get l bs) := by
  induction h₁ generalizing t₂ bs with
  | nil p =>
    cases h₂ with
    | nil q =>
      cases bs <;> rfl
  | single hx _ ih =>
    cases bs with
    | nil => simp at hbs
    | cons b bs =>
      cases h₂ with
      | single _ h₂' =>
        simp only [PolyTree.get, hx]
        exact ih h₂' (by simpa using hbs)
      | split hx' => simp [hx] at hx'
  | split hx _ _ ih₁ ih₂ =>
    cases bs with
    | nil => simp at hbs
    | cons b bs =>
      cases h₂ with
      | single hx' => simp [hx] at hx'
      | split _ h₂₁ h₂₂ =>
        cases b <;> simp only [PolyTree.zipWith, PolyTree.get, hx, Bool.false_eq_true, ↓reduceIte]
        · exact ih₁ h₂₁ (by simpa using hbs)
        · exact ih₂ h₂₂ (by simpa using hbs)

/-- If a predicate holds at all leaves of a tree, it holds for the polynomial selected by any
bits. -/
theorem PolyTree.all_get {T : Type} {P : List ℤ → Bool} {l : List (Choices T)} {t : PolyTree}
    (ht : t.HasShape l) {bs : List Bool} (hbs : bs.length = l.length) (ha : t.all P = true) :
    P (t.get l bs) = true := by
  induction ht generalizing bs with
  | nil p => simpa [PolyTree.all, PolyTree.get] using ha
  | single hx _ ih =>
    cases bs with
    | nil => simp at hbs
    | cons b bs =>
      simp only [PolyTree.get, hx]
      exact ih (by simpa using hbs) ha
  | split hx _ _ ih₁ ih₂ =>
    cases bs with
    | nil => simp at hbs
    | cons b bs =>
      simp only [PolyTree.all, Bool.and_eq_true] at ha
      cases b <;> simp only [PolyTree.get, hx, Bool.false_eq_true, ↓reduceIte]
      · exact ih₁ (by simpa using hbs) ha.1
      · exact ih₂ (by simpa using hbs) ha.2

/-- The tree of the polynomials `contract l es` for all selections of `A` or `N B - A` along the
list. The polynomials for `N B - A` are obtained from those for `A` and `B`, so that `nullity` is
computed at most `2 ^ k` times for `k` positions with two products. -/
def allPolys : List (Choices T) → List (Edge T) → PolyTree
  | [], es => .leaf (monomial (nullity es))
  | x :: l, es =>
    let t₁ := allPolys l (x.first.1 :: x.first.2 :: es)
    match x.other with
    | none => t₁
    | some b =>
      let t₂ := allPolys l (b.1 :: b.2 :: es)
      .branch t₁ (PolyTree.zipWith (fun p₁ p₂ ↦ diff (timesN p₂) p₁) t₁ t₂)

omit [Fintype T] in
theorem allPolys_hasShape (l : List (Choices T)) (es : List (Edge T)) :
    (allPolys l es).HasShape l := by
  induction l generalizing es with
  | nil => exact .nil _
  | cons x l ih =>
    unfold allPolys
    cases hx : x.other with
    | none => exact .single hx (ih _)
    | some b => exact .split hx (ih _) (PolyTree.zipWith_hasShape (ih _) (ih _))

/-- The polynomial in `allPolys l es` selected by the bits `bs` has the value of the corresponding
contraction at every `N ≥ 2`, if there are as many pairs as indices. -/
theorem eval_get_allPolys (hN : 2 ≤ N) (l : List (Choices T)) (bs : List Bool)
    (hbs : bs.length = l.length) (es : List (Edge T))
    (hlen : 2 * l.length + es.length = Fintype.card T) :
    eval N ((allPolys l es).get l bs) =
      ∑ c : T → Fin N, (List.zipWith (fun x b ↦ value c (x.choose b)) l bs).prod *
        constraints c es := by
  induction l generalizing bs es with
  | nil =>
    cases bs with
    | nil =>
      have h : es.length = Fintype.card T := by simpa using hlen
      simp only [allPolys, PolyTree.get, eval_monomial, List.zipWith_nil_left, List.prod_nil,
        one_mul]
      have hn : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      refine mul_left_cancel₀ (pow_ne_zero es.length hn) ?_
      rw [sum_constraints, h, pow_add]
    | cons _ _ => simp at hbs
  | cons x l ih =>
    cases bs with
    | nil => simp at hbs
    | cons b bs =>
      have hbs' : bs.length = l.length := by simpa using hbs
      have hlen' : 2 * l.length + (es.length + 2) = Fintype.card T := by
        simp only [List.length_cons] at hlen; omega
      have hstep (m : Matching T) :
          eval N ((allPolys l (m.1 :: m.2 :: es)).get l bs) =
            ∑ c : T → Fin N, matchingValue c m *
              (List.zipWith (fun x b ↦ value c (x.choose b)) l bs).prod * constraints c es := by
        rw [ih bs hbs' (m.1 :: m.2 :: es) (by simp only [List.length_cons] at hlen ⊢; omega)]
        refine sum_congr rfl fun c _ ↦ ?_
        simp only [matchingValue, constraints, List.map_cons, List.prod_cons]
        ring
      unfold allPolys
      cases hx : x.other with
      | none =>
        have hch : x.choose b = .fixed x.first := by simp [Choices.choose, hx]
        have hv (c : T → Fin N) : value c (.fixed x.first) = matchingValue c x.first := rfl
        simp only [PolyTree.get, hx, List.zipWith_cons_cons, List.prod_cons, hch, hv]
        exact hstep x.first
      | some m =>
        cases b with
        | false =>
          have hch : x.choose false = .fixed x.first := by simp [Choices.choose, hx]
          have hv (c : T → Fin N) : value c (.fixed x.first) = matchingValue c x.first := rfl
          simp only [PolyTree.get, hx, Bool.false_eq_true, ↓reduceIte, List.zipWith_cons_cons,
            List.prod_cons, hch, hv]
          exact hstep x.first
        | true =>
          have hch : x.choose true = .traceless x.first m := by simp [Choices.choose, hx]
          have hv (c : T → Fin N) :
              value c (.traceless x.first m) = N * matchingValue c m - matchingValue c x.first :=
            rfl
          simp only [PolyTree.get, hx, ↓reduceIte, List.zipWith_cons_cons, List.prod_cons, hch, hv]
          rw [PolyTree.get_zipWith (allPolys_hasShape l _) (allPolys_hasShape l _) hbs',
            eval_diff, eval_timesN, hstep x.first, hstep m, mul_sum, ← sum_sub_distrib]
          refine sum_congr rfl fun c _ ↦ ?_
          ring

/-- All polynomials in `allPolys l []` have nonnegative coefficients in powers of `N - 2`. The
second argument is not used. -/
def check (l : List (Choices T)) (_acc : List (Channel T) := []) : Bool :=
  (allPolys l []).all positiveCoeffs

/-- **Nonnegative contractions.** Let the products of deltas `f i`, `i ∈ l`, have as many pairs as
there are indices, and let `check` succeed. Then for every `N ≥ 2` and every selection `s` of the
tensors, the contraction `∑_c ∏_{i ∈ l} value c ((f i).choose (s i))` is nonnegative. -/
theorem sum_nonneg_of_check (hN : 2 ≤ N) {ι : Type} (f : ι → Choices T) (s : ι → Bool)
    (l : List ι) (hlen : 2 * l.length = Fintype.card T) (hc : check (l.map f) []) :
    0 ≤ ∑ c : T → Fin N, (l.map (fun i ↦ value c ((f i).choose (s i)))).prod := by
  have h := eval_nonneg hN (PolyTree.all_get (allPolys_hasShape (l.map f) [])
    (bs := l.map s) (by simp) hc)
  rw [eval_get_allPolys hN (l.map f) (l.map s) (by simp) [] (by simpa using hlen)] at h
  have hzip (c : T → Fin N) :
      List.zipWith (fun x b ↦ value c (x.choose b)) (l.map f) (l.map s) =
        l.map (fun i ↦ value c ((f i).choose (s i))) := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [ih]
  simpa only [hzip, constraints, List.map_nil, List.prod_nil, mul_one] using h

end LGT.LoopPolynomial
