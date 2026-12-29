/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Common winding observations on the torus

In the basis diagonalizing the horizontal strip, the holonomy and translation
operators for a strip of slope `n` are monomial matrices. For the two slopes
`n` and `n + d` the observer retains full matrix blocks indexed by the
common characters. Here the algebra is specified by commutation with
the common operators, indexed by the labels annihilated by `d`.
The torus of a finite abelian gauge group `K` uses the label group
`K × AddChar K ℂ` with its canonical pairing.

The algebraic obstruction also works for degenerate pairings.
-/

open Matrix
open scoped ComplexConjugate
noncomputable section

namespace LGT.Ribbons

variable {G : Type*} [AddCommGroup G]

/-- Labels killed by the intersection number. -/
abbrev Torsion (G : Type*) [AddCommGroup G] (d : ℕ) := {a : G // d • a = 0}

/-- Joint eigenvalue of the common horizontal measurements. -/
def label (β : G → AddChar G ℂ) (d : ℕ) (x : G) : Torsion G d → ℂ :=
  fun a => β a.val x

/-- Different horizontal readouts attained by translation in the second centre. -/
def readings (β : G → AddChar G ℂ) (n d : ℕ) : Set (Torsion G d → ℂ) :=
  Set.range fun b : Torsion G d => label β d (n • b.val)

/-- Number of such readouts. -/
def count (β : G → AddChar G ℂ) (n d : ℕ) : ℕ :=
  Nat.card (readings β n d)

variable {β : G → AddChar G ℂ} {n d : ℕ} {x y z : G}

private lemma char_ne_zero (χ : AddChar G ℂ) (z : G) : χ z ≠ 0 := by
  intro h
  have hh := χ.map_add_eq_mul z (-z)
  simp [h] at hh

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

lemma readings_add (a : Torsion G d) (h : label β d x ∈ readings β n d) :
    label β d (x + n • a.val) ∈ readings β n d := by
  obtain ⟨b, hb⟩ := h
  refine ⟨⟨a.val + b.val, by rw [smul_add, a.property, b.property, add_zero]⟩, ?_⟩
  change label β d (n • (a.val + b.val)) = _
  rw [smul_add, add_comm x, label_add_iff]
  exact hb

variable [Fintype G] [DecidableEq G]

/-- Monomial matrix of a winding measurement of slope `n`. -/
def winding (β : G → AddChar G ℂ) (n : ℕ) (a : G) : Matrix G G ℂ :=
  Matrix.of fun i j => if i = j + n • a then β a j else 0

/-- The measured algebra for the pair of strips of slopes `n` and `n+d`. -/
def Seen (β : G → AddChar G ℂ) (n d : ℕ) (M : Matrix G G ℂ) : Prop :=
  ∀ a : Torsion G d, Commute M (winding β n a.val)

omit [Fintype G] in
lemma winding_zero (a : G) : winding β 0 a = diagonal (β a) := by
  ext i j
  by_cases h : i = j <;> simp [h, winding]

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

/-- The commutation test on individual matrix entries. -/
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

lemma Seen.const_diagonal {M : Matrix G G ℂ} (h : Seen β n d M) (a : Torsion G d) (x : G) :
    M (x + n • a.val) (x + n • a.val) = M x x := by
  have hc := seen_iff_shift.mp h a x x
  rw [mul_comm (β a.val x)] at hc
  exact (mul_left_inj' (char_ne_zero _ _)).mp hc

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
