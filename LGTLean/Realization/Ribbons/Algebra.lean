/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The observables of two directions of winding on a torus

Let `G` be a finite abelian group and `β : G → Ĝ` a map to its characters, written `β_a(x)`. For
`n : ℕ` and `a : G` let `W_n(a) = winding β n a` be the matrix on `ℂ^G` with

    W_n(a) e_x = β_a(x) e_(x + n a).

For a lattice gauge theory on a torus with a finite abelian gauge group `K` one takes
`G = K × AddChar K ℂ` with its evaluation pairing, and `W_n(a)` are the holonomy and translation
operators of a strip of slope `n`. The operators for the slopes `n` and `n + d` agree when
`d a = 0`. The observables of this pair of strips are specified here by commutation with the
common operators: `Seen β n d M` says that `M` commutes with `W_n(a)` for all `a` with `d a = 0`.

For `n = 0` the common operators are diagonal, with joint eigenvalue `label β d x = (β_a(x))_a`
over `d a = 0`; then `M` is an observable if and only if it has no entry between elements of
different labels. The labels of the elements `n b`, `d b = 0`, form the set `readings β n d`, with
`count β n d` elements. These are the labels reached from that of `0` under the common operators
of the slopes `n` and `n + d`.

No nondegeneracy of `β` is assumed. That these algebras arise from strips on a lattice is not
proved here.

## Main definitions

* `LGT.Ribbons.Torsion`, `LGT.Ribbons.label`, `LGT.Ribbons.readings`, `LGT.Ribbons.count`,
  `LGT.Ribbons.winding`, `LGT.Ribbons.Seen`.

## Main results

* `LGT.Ribbons.seen_zero_iff`, `LGT.Ribbons.seen_iff_shift`: the condition on matrix entries.
* `LGT.Ribbons.seen_readings`: a diagonal observable.
-/

open Matrix
open scoped ComplexConjugate
noncomputable section

namespace LGT.Ribbons

variable {G : Type*} [AddCommGroup G]

/-- The elements `a` of `G` with `d a = 0`. -/
abbrev Torsion (G : Type*) [AddCommGroup G] (d : ℕ) := {a : G // d • a = 0}

/-- The joint eigenvalue `a ↦ β_a(x)`, over the `a` with `d a = 0`, of the diagonal operators
`W_0(a)` at the basis vector `x`. -/
def label (β : G → AddChar G ℂ) (d : ℕ) (x : G) : Torsion G d → ℂ :=
  fun a => β a.val x

/-- The set of labels of the elements `n b`, where `d b = 0`. -/
def readings (β : G → AddChar G ℂ) (n d : ℕ) : Set (Torsion G d → ℂ) :=
  Set.range fun b : Torsion G d => label β d (n • b.val)

/-- The number of different labels of the elements `n b`, where `d b = 0`. -/
def count (β : G → AddChar G ℂ) (n d : ℕ) : ℕ :=
  Nat.card (readings β n d)

variable {β : G → AddChar G ℂ} {n d : ℕ} {x y z : G}

private lemma char_ne_zero (χ : AddChar G ℂ) (z : G) : χ z ≠ 0 := by
  intro h
  have hh := χ.map_add_eq_mul z (-z)
  simp [h] at hh

/-- Translation by `z` preserves equality and inequality of labels. -/
lemma label_add_iff : label β d (z + x) = label β d (z + y) ↔
    label β d x = label β d y := by
  simp only [funext_iff, label, AddChar.map_add_eq_mul]
  apply forall_congr'
  intro a
  exact mul_right_inj' (char_ne_zero _ _)

lemma label_sub_iff : label β d (x - z) = label β d (y - z) ↔
    label β d x = label β d y := by
  simpa only [sub_eq_neg_add] using
    (label_add_iff (β := β) (d := d) (x := x) (y := y) (z := -z))

/-- If the label of `x` is in `readings β n d` and `d a = 0`, so is the label of `x + n a`. -/
lemma readings_add (a : Torsion G d) (h : label β d x ∈ readings β n d) :
    label β d (x + n • a.val) ∈ readings β n d := by
  obtain ⟨b, hb⟩ := h
  refine ⟨⟨a.val + b.val, by rw [smul_add, a.property, b.property, add_zero]⟩, ?_⟩
  change label β d (n • (a.val + b.val)) = _
  rw [smul_add, add_comm x, label_add_iff]
  exact hb

variable [Fintype G] [DecidableEq G]

/-- The matrix `W_n(a)` with `W_n(a) e_x = β_a(x) e_(x + n a)`. -/
def winding (β : G → AddChar G ℂ) (n : ℕ) (a : G) : Matrix G G ℂ :=
  Matrix.of fun i j => if i = j + n • a then β a j else 0

/-- The matrix `M` commutes with `W_n(a)` for every `a` with `d a = 0`. -/
def Seen (β : G → AddChar G ℂ) (n d : ℕ) (M : Matrix G G ℂ) : Prop :=
  ∀ a : Torsion G d, Commute M (winding β n a.val)

omit [Fintype G] in
lemma winding_zero (a : G) : winding β 0 a = diagonal (β a) := by
  ext i j
  by_cases h : i = j <;> simp [h, winding]

/-- `M` commutes with the diagonal operators `W_0(a)`, `d a = 0`, if and only if `M i j ≠ 0`
implies that `i` and `j` have the same label. -/
lemma seen_zero_iff {M : Matrix G G ℂ} :
    Seen β 0 d M ↔ ∀ i j, M i j ≠ 0 → label β d i = label β d j := by
  constructor
  · intro h i j hij
    ext a
    have hh := (h a).eq
    rw [winding_zero] at hh
    have hc := congrArg (fun N => N i j) hh
    simp only [mul_diagonal, diagonal_mul, mul_comm (M i j)] at hc
    exact (mul_left_inj' hij).mp hc.symm
  · intro h a
    rw [winding_zero]
    change M * diagonal _ = diagonal _ * M
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases hij : M i j = 0
    · simp [hij]
    rw [mul_comm (M i j)]
    exact congrArg (· * M i j) (congrFun (h i j hij).symm a)

/-- `Seen β n d M` holds if and only if `M(x + n a, y + n a) β_a(y) = β_a(x) M(x, y)` for all `x`,
`y` and all `a` with `d a = 0`. -/
theorem seen_iff_shift {M : Matrix G G ℂ} : Seen β n d M ↔
    ∀ (a : Torsion G d) (x y : G),
      M (x + n • a.val) (y + n • a.val) * β a.val y = β a.val x * M x y := by
  have he (a : G) (x y : G) :
      (M * winding β n a) (x + n • a) y = (winding β n a * M) (x + n • a) y ↔
      M (x + n • a) (y + n • a) * β a y = β a x * M x y := by
    simp only [Matrix.mul_apply, winding, of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, add_left_inj, ite_mul, zero_mul, Finset.sum_ite_eq]
  constructor
  · intro h a x y
    exact (he _ _ _).mp (congrArg (fun N => N (x + n • a.val) y) (h a).eq)
  · intro h a
    change M * winding β n a.val = winding β n a.val * M
    ext x y
    simpa using (he _ _ _).mpr (h a (x - n • a.val) y)

/-- The diagonal entries of a matrix with `Seen β n d M` are invariant under translation by `n a`,
`d a = 0`. -/
lemma Seen.const_diagonal {M : Matrix G G ℂ} (h : Seen β n d M) (a : Torsion G d) (x : G) :
    M (x + n • a.val) (x + n • a.val) = M x x := by
  have hc := seen_iff_shift.mp h a x x
  rw [mul_comm (β a.val x)] at hc
  exact (mul_left_inj' (char_ne_zero _ _)).mp hc

/-- The diagonal matrix of a function invariant under translation by `n a`, `d a = 0`, satisfies
`Seen β n d`. -/
lemma seen_diagonal (f : G → ℂ) (hf : ∀ (a : Torsion G d) (x : G), f (x + n • a.val) = f x) :
    Seen β n d (diagonal f) := by
  intro a
  change diagonal f * winding β n a.val = winding β n a.val * diagonal f
  ext i j
  rw [diagonal_mul, mul_diagonal]
  by_cases h : i = j + n • a.val
  · subst i
    rw [hf a, mul_comm]
  · simp [winding, h]

/-- The projection onto the basis vectors `x` for which the label of `x - z` lies in
`readings β n d` satisfies `Seen β n d`. -/
lemma seen_readings (z : G) [DecidablePred
    (fun x : G => label β d (x - z) ∈ readings β n d)] :
    Seen β n d (diagonal fun x => if label β d (x - z) ∈ readings β n d then 1 else 0) := by
  apply seen_diagonal
  intro a x
  have he : label β d (x + n • a.val - z) ∈ readings β n d ↔
      label β d (x - z) ∈ readings β n d := by
    rw [add_sub_right_comm]
    refine ⟨fun h => ?_, readings_add a⟩
    have hi := readings_add (β := β) (n := n) (d := d)
      ⟨-a.val, by rw [smul_neg, a.property, neg_zero]⟩ h
    simpa using hi
  simp only [he]

end LGT.Ribbons
