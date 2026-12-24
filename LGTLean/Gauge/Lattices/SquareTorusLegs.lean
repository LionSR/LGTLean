/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorus
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic

/-!
# Closed paths of four corners on the square torus

Every vertex of the square torus has four legs: right, up, left and down. A *hopping matrix* `M`
acts on functions of a vertex, a leg `P` and a colour. It passes along the leg `P` of `x` to the
neighbour `x + P` and continues there with the leg `Q`, with a matrix `H x P Q` of the colours. If
every step turns by a right angle, `H x P Q = 0` for `Q` parallel to `P`, and `L ≥ 3`, then

* `tr M = tr M² = tr M³ = 0`;
* `tr M⁴` is four times the sum over the plaquettes of the traces of the two oriented products
  around the plaquette (`LGT.SquareTorus.trace_hopMatrix_pow_four`).

The factor four counts the corner at which a closed path starts. For `L = 2` there are other closed
paths of four corners.

## Main definitions

* `LGT.SquareTorus.TorusLeg`, `LGT.SquareTorus.nbr` — the legs of a vertex and its neighbours.
* `LGT.SquareTorus.hopMatrix` — the hopping matrix.

## Main results

* `LGT.SquareTorus.trace_hopMatrix_pow_four`.
* `LGT.SquareTorus.exists_alternatingSign_squareTorus` — a torus of even size is bipartite.
-/

open Matrix

noncomputable section

namespace LGT

namespace SquareTorus

/-- The legs of a vertex: the direction, horizontal (`false`) or vertical (`true`), and whether the
link leaves the vertex. The legs `r, u, l, d` are `(false, true)`, `(true, true)`,
`(false, false)`, `(true, false)`. -/
abbrev TorusLeg : Type :=
  Bool × Bool

/-- The opposite leg. -/
def TorusLeg.opp (P : TorusLeg) : TorusLeg :=
  (P.1, !P.2)

variable {L : ℕ}

/-- The unit vector of a direction. -/
def unitVec (a : Bool) : ZMod L × ZMod L :=
  if a then (0, 1) else (1, 0)

/-- The neighbour of a vertex along a leg. -/
def nbr (x : ZMod L × ZMod L) (P : TorusLeg) : ZMod L × ZMod L :=
  if P.2 then x + unitVec P.1 else x - unitVec P.1

theorem squareTorus_dst (e : (ZMod L × ZMod L) × Bool) :
    (squareTorus L).dst e = e.1 + unitVec e.2 := by
  obtain ⟨x, _ | _⟩ := e <;> ext <;> simp [unitVec]

/-- **A torus of even size is bipartite**. -/
theorem exists_bipartite_squareTorus (hL : Even L) : ∃ even : ZMod L × ZMod L → Prop,
    ∀ e, even ((squareTorus L).dst e) ↔ ¬even ((squareTorus L).src e) := by
  let f := ZMod.castHom hL.two_dvd (ZMod 2)
  refine ⟨fun v ↦ f (v.1 + v.2) = 0, fun ⟨v, a⟩ ↦ ?_⟩
  have h : ∀ y : ZMod 2, y + 1 = 0 ↔ ¬y = 0 := by decide
  have h1 : f (v.1 + v.2 + 1) = 0 ↔ ¬f (v.1 + v.2) = 0 := by rw [map_add, map_one, h]
  rw [squareTorus_dst, ← h1]
  cases a <;> simp [unitVec, add_right_comm, add_assoc]

/-- On a torus of even size there are signs that alternate on the links. -/
theorem exists_alternatingSign_squareTorus (hL : Even L) : ∃ s : ZMod L × ZMod L → ℤˣ,
    ∀ e, s ((squareTorus L).dst e) = -s ((squareTorus L).src e) := by
  classical
  obtain ⟨even, h⟩ := exists_bipartite_squareTorus hL
  refine ⟨fun v ↦ if even v then 1 else -1, fun e ↦ ?_⟩
  by_cases he : even ((squareTorus L).src e) <;> simp only [h e, he] <;> simp

theorem nbr_nbr_opp (x : ZMod L × ZMod L) (P : TorusLeg) : nbr (nbr x P) P.opp = x := by
  obtain ⟨a, _ | _⟩ := P <;> simp [nbr, TorusLeg.opp]

theorem nbr_comm (x : ZMod L × ZMod L) (P Q : TorusLeg) : nbr (nbr x P) Q = nbr (nbr x Q) P := by
  obtain ⟨a, _ | _⟩ := P <;> obtain ⟨b, _ | _⟩ := Q <;> simp only [nbr] <;> simp <;> abel

/-- The translation along a leg. -/
def nbrEquiv (P : TorusLeg) : ZMod L × ZMod L ≃ ZMod L × ZMod L where
  toFun x := nbr x P
  invFun x := nbr x P.opp
  left_inv x := nbr_nbr_opp x P
  right_inv x := (nbr_comm _ _ _).trans (nbr_nbr_opp x P)

/-- The four corners of a path that turns at every step close exactly when the third and the
fourth step are opposite to the first and the second. -/
private theorem closed_iff (hL : 3 ≤ L) (x : ZMod L × ZMod L) (a o p q r : Bool) :
    x = nbr (nbr (nbr (nbr x (a, o)) (!a, p)) (a, q)) (!a, r) ↔ q = !o ∧ r = !p := by
  have h2 : (1 + 1 : ZMod L) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod L) = 0 := by
      push_cast
      rw [← h]
      norm_num
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 L).mp h')
    lia
  have h2' : (-1 + -1 : ZMod L) ≠ 0 := fun h ↦ h2 (by linear_combination -h)
  obtain ⟨x, y⟩ := x
  cases a <;> cases o <;> cases p <;> cases q <;> cases r <;>
    simp [nbr, unitVec, sub_eq_add_neg, add_assoc, h2, h2']

private theorem ne_nbr (hL : 3 ≤ L) (x : ZMod L × ZMod L) (P : TorusLeg) : x ≠ nbr x P := by
  have : Fact (1 < L) := ⟨by lia⟩
  obtain ⟨x, y⟩ := x
  obtain ⟨_ | _, _ | _⟩ := P <;> simp [nbr, unitVec, sub_eq_add_neg]

private theorem ne_nbr_nbr (hL : 3 ≤ L) (x : ZMod L × ZMod L) (a o p : Bool) :
    x ≠ nbr (nbr x (a, o)) (!a, p) := by
  have : Fact (1 < L) := ⟨by lia⟩
  obtain ⟨x, y⟩ := x
  cases a <;> cases o <;> cases p <;> simp [nbr, unitVec, sub_eq_add_neg]

variable {c : Type*}

/-- **The hopping matrix**: from the leg `P` of `x` to the leg `Q` of the neighbour of `x` along
`P`, with the matrix `H x P Q` of the colours. -/
def hopMatrix (H : ZMod L × ZMod L → TorusLeg → TorusLeg → Matrix c c ℂ) :
    Matrix (((ZMod L × ZMod L) × TorusLeg) × c) (((ZMod L × ZMod L) × TorusLeg) × c) ℂ :=
  of fun i j ↦ if j.1.1 = nbr i.1.1 i.1.2 then H i.1.1 i.1.2 j.1.2 i.2 j.2 else 0

variable [NeZero L] [Fintype c]

/-- The block of a matrix between two legs. -/
private def block
    (N : Matrix (((ZMod L × ZMod L) × TorusLeg) × c) (((ZMod L × ZMod L) × TorusLeg) × c) ℂ)
    (i j : (ZMod L × ZMod L) × TorusLeg) : Matrix c c ℂ :=
  of fun a b ↦ N (i, a) (j, b)

omit [NeZero L] [Fintype c] in
private theorem block_hopMatrix (H : ZMod L × ZMod L → TorusLeg → TorusLeg → Matrix c c ℂ)
    (i j : (ZMod L × ZMod L) × TorusLeg) :
    block (hopMatrix H) i j = if j.1 = nbr i.1 i.2 then H i.1 i.2 j.2 else 0 := by
  ext a b
  by_cases h : j.1 = nbr i.1 i.2 <;> simp [block, hopMatrix, h]

private theorem block_hopMatrix_mul (H : ZMod L × ZMod L → TorusLeg → TorusLeg → Matrix c c ℂ)
    (N : Matrix (((ZMod L × ZMod L) × TorusLeg) × c) (((ZMod L × ZMod L) × TorusLeg) × c) ℂ)
    (x : ZMod L × ZMod L) (P : TorusLeg) (j : (ZMod L × ZMod L) × TorusLeg) :
    block (hopMatrix H * N) (x, P) j = ∑ Q, H x P Q * block N (nbr x P, Q) j := by
  ext a b
  rw [block, of_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_eq_single (nbr x P), Matrix.sum_apply]
  · refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [hopMatrix, block]
  · intro y _ hy
    exact Finset.sum_eq_zero fun Q _ ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hopMatrix, hy]
  · simp

private theorem trace_eq_sum_block
    (N : Matrix (((ZMod L × ZMod L) × TorusLeg) × c) (((ZMod L × ZMod L) × TorusLeg) × c) ℂ) :
    N.trace = ∑ x, ∑ a, ∑ o, (block N (x, (a, o)) (x, (a, o))).trace := by
  simp only [Matrix.trace, Fintype.sum_prod_type, Matrix.diag_apply, block, of_apply]

variable {H : ZMod L × ZMod L → TorusLeg → TorusLeg → Matrix c c ℂ}

omit [NeZero L] in
private theorem sum_corner (hH : ∀ x P Q, Q.1 = P.1 → H x P Q = 0) (x : ZMod L × ZMod L)
    (a o : Bool) (f : TorusLeg → Matrix c c ℂ) :
    ∑ Q, H x (a, o) Q * f Q = ∑ p, H x (a, o) (!a, p) * f (!a, p) := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single (!a)]
  intro b hb
  have hb' : b = a := by cases a <;> cases b <;> simp_all
  exact Finset.sum_eq_zero fun p _ ↦ by rw [hH _ _ _ hb', Matrix.zero_mul]

/-- No closed path of one corner. -/
theorem trace_hopMatrix (hL : 3 ≤ L) : (hopMatrix H).trace = 0 := by
  rw [trace_eq_sum_block]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun o _ ↦ ?_
  rw [block_hopMatrix, ite_eq_right (ne_nbr hL _ _), trace_zero]

/-- No closed path of two corners. -/
theorem trace_hopMatrix_pow_two [DecidableEq c] (hL : 3 ≤ L)
    (hH : ∀ x P Q, Q.1 = P.1 → H x P Q = 0) : (hopMatrix H ^ 2).trace = 0 := by
  rw [pow_two, trace_eq_sum_block]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun o _ ↦ ?_
  rw [block_hopMatrix_mul, sum_corner hH, Finset.sum_eq_zero, trace_zero]
  intro p _
  rw [block_hopMatrix, ite_eq_right (ne_nbr_nbr hL _ _ _ _), Matrix.mul_zero]

/-- No closed path of three corners. -/
theorem trace_hopMatrix_pow_three [DecidableEq c]
    (hH : ∀ x P Q, Q.1 = P.1 → H x P Q = 0) : (hopMatrix H ^ 3).trace = 0 := by
  rw [show hopMatrix H ^ 3 = hopMatrix H * (hopMatrix H * hopMatrix H) by
    rw [← pow_two, ← pow_succ'], trace_eq_sum_block]
  refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun o _ ↦ ?_
  rw [block_hopMatrix_mul, sum_corner hH, Finset.sum_eq_zero, trace_zero]
  intro p _
  rw [block_hopMatrix_mul, sum_corner hH, Finset.sum_eq_zero, Matrix.mul_zero]
  intro q _
  rw [block_hopMatrix]
  split_ifs
  · rw [hH _ (!!a, q) (a, o) (by simp), Matrix.mul_zero]
  · rw [Matrix.mul_zero]

/-- The trace of the product of the four corners of the plaquette with corner `x` and sides
along `(a, o)` and `(!a, p)`. -/
private def corners (H : ZMod L × ZMod L → TorusLeg → TorusLeg → Matrix c c ℂ) (a o p : Bool)
    (x : ZMod L × ZMod L) : ℂ :=
  (H x (a, o) (!a, p) * H (nbr x (a, o)) (!a, p) (a, !o) *
    H (nbr (nbr x (a, o)) (!a, p)) (a, !o) (!a, !p) * H (nbr x (!a, p)) (!a, !p) (a, o)).trace

private theorem sum_corners (a o p : Bool) :
    ∑ x, corners H a o p x = ∑ x, corners H (!a) p (!o) x := by
  rw [← (nbrEquiv (L := L) (a, o)).sum_comp (corners H (!a) p (!o))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h1 : nbr (nbr (nbr x (a, o)) (!a, p)) (a, !o) = nbr x (!a, p) := by
    rw [nbr_comm x]
    exact nbr_nbr_opp _ (a, o)
  have h2 : nbr (nbr x (a, o)) (a, !o) = x := nbr_nbr_opp x (a, o)
  simp only [corners, nbrEquiv, Equiv.coe_fn_mk, Bool.not_not, h1, h2]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- **Closed paths of four corners are plaquettes**: `tr M⁴` is four times the sum over the
plaquettes, with lower left corner `x`, of the traces of the products of the matrices of the four
corners in the two orientations, `r u l d` and `u r d l`. -/
theorem trace_hopMatrix_pow_four [DecidableEq c] (hL : 3 ≤ L)
    (hH : ∀ x P Q, Q.1 = P.1 → H x P Q = 0) :
    (hopMatrix H ^ 4).trace = 4 * ∑ x,
      ((H x (false, true) (true, true) * H (x + unitVec false) (true, true) (false, false) *
          H (x + unitVec false + unitVec true) (false, false) (true, false) *
          H (x + unitVec true) (true, false) (false, true)).trace +
        (H x (true, true) (false, true) * H (x + unitVec true) (false, true) (true, false) *
          H (x + unitVec true + unitVec false) (true, false) (false, false) *
          H (x + unitVec false) (false, false) (true, true)).trace) := by
  have h4 : (hopMatrix H ^ 4).trace = ∑ x, ∑ a, ∑ o, ∑ p, corners H a o p x := by
    rw [show hopMatrix H ^ 4 = hopMatrix H * (hopMatrix H * (hopMatrix H * hopMatrix H)) by
      rw [← pow_two, ← pow_succ', ← pow_succ'], trace_eq_sum_block]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun o _ ↦ ?_
    rw [block_hopMatrix_mul, sum_corner hH, trace_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [block_hopMatrix_mul, sum_corner hH, Bool.not_not, Fintype.sum_eq_single (!o)]
    · rw [block_hopMatrix_mul, sum_corner hH, Fintype.sum_eq_single (!p)]
      · rw [block_hopMatrix, ite_eq_left ((closed_iff hL x a o p _ _).mpr ⟨rfl, rfl⟩), corners]
        have h1 : nbr (nbr (nbr x (a, o)) (!a, p)) (a, !o) = nbr x (!a, p) := by
          rw [nbr_comm x]
          exact nbr_nbr_opp _ (a, o)
        rw [h1]
        simp only [Matrix.mul_assoc]
      · intro r hr
        rw [block_hopMatrix, ite_eq_right fun h ↦ hr ((closed_iff hL x a o p _ _).mp h).2,
          Matrix.mul_zero]
    · intro q hq
      rw [block_hopMatrix_mul, sum_corner hH, Finset.sum_eq_zero, Matrix.mul_zero]
      intro r _
      rw [block_hopMatrix, ite_eq_right fun h ↦ hq ((closed_iff hL x a o p _ _).mp h).1,
        Matrix.mul_zero]
  have e1 := sum_corners (H := H) false true true
  have e2 := sum_corners (H := H) true true false
  have e3 := sum_corners (H := H) false false false
  have e4 := sum_corners (H := H) true true true
  have e5 := sum_corners (H := H) false true false
  have e6 := sum_corners (H := H) true false false
  simp only [Bool.not_false, Bool.not_true] at e1 e2 e3 e4 e5 e6
  have h5 : ∑ x, ((H x (false, true) (true, true) *
      H (x + unitVec false) (true, true) (false, false) *
      H (x + unitVec false + unitVec true) (false, false) (true, false) *
      H (x + unitVec true) (true, false) (false, true)).trace +
        (H x (true, true) (false, true) * H (x + unitVec true) (false, true) (true, false) *
          H (x + unitVec true + unitVec false) (true, false) (false, false) *
          H (x + unitVec false) (false, false) (true, true)).trace) =
      ∑ x, (corners H false true true x + corners H true true true x) :=
    Finset.sum_congr rfl fun x _ ↦ by simp [corners, nbr]
  rw [h4, h5]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib]
  linear_combination (-3) * e1 - 2 * e2 - e3 - 3 * e4 - 2 * e5 - e6

end SquareTorus

end LGT

end
