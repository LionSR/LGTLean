/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Conj
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.GroupTheory.NoncommCoprod

/-!
# The algebra of a gauge link

A link of a lattice gauge theory with gauge group `G` carries an algebra `A` of operators with
three pieces of structure: left and right translations by group elements, which are units of
`A` and commute with each other, and the link variable, a matrix `U` of operators which is
invertible as a matrix and transforms under the translations by the representation `D` in which
it is taken.

The structure is stated in an arbitrary algebra. For a finite group it is realized on the group
algebra, for `U(1)` on finitely supported functions of an integer flux, for `SU(2)` in the
representation basis. No adjoint is assumed: `Urev` is the inverse matrix, which in a
`*`-realization is the matrix of adjoints.

Source: Zohar and Burrello, arXiv:1409.3085v2, Section II, lines 105–110, where the
transformations are defined by `Θᴸ_g U Θᴸ_g† = D(g⁻¹) U` and `Θᴿ_g U Θᴿ_g† = U D(g)`.
Invertibility of the matrix `U` is the unitarity of the untruncated link variable, which the
source uses implicitly (line 570); it fails for a truncated link space, whose link variable keeps
its transformation laws (lines 569–573). The structure therefore requires the transformation laws
of the reverse link variable `Urev` and not its invertibility, which is the separate property
`LGT.GaugeLink.IsInvertible`.

## Main definitions

* `LGT.GaugeLink` — the structure of a gauge link on an algebra.
* `LGT.GaugeLink.leftRight` — the action of `G × G` by a left and a right translation.
* `LGT.GaugeLink.invariants` — the operators commuting with all translations; an electric term
  is an element of this subalgebra.

## Main results

* `LGT.GaugeLink.ofInverse` — an untruncated link: the transformation laws of the reverse link
  variable follow when it is the inverse of the link variable.
* `LGT.GaugeLink.leftRight_U`, `LGT.GaugeLink.leftRight_Urev` — the transformation under a left
  translation by `g` and a right translation by `h`: `U ↦ D(g⁻¹) U D(h)` (arXiv:1409.3085v2,
  line 362).
-/

open Matrix

namespace LGT

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]

/-- The structure of a gauge link on an algebra `A`, for the gauge group `G` and the link
variable taken in the representation `D`: commuting left and right translations, a matrix `U` of
operators transforming as `U ↦ D(g⁻¹) U` under the left translation by `g` and as `U ↦ U D(g)`
under the right translation by `g`, and the reverse link variable `Urev`, the variable of the link
followed backwards, transforming as `Urev ↦ Urev D(g)` and `Urev ↦ D(g⁻¹) Urev`.

For an untruncated link `Urev` is the inverse of `U` (`LGT.GaugeLink.IsInvertible`), and its
transformation laws follow from those of `U` (`LGT.GaugeLink.ofInverse`). For a truncated link it
is the matrix of adjoints of the truncated `U`, which is not invertible but has the same
transformation laws: arXiv:1409.3085v2, lines 569–573.
Source: arXiv:1409.3085v2, lines 105–110. -/
structure GaugeLink (D : G →* Matrix n n 𝕜) (A : Type*) [Ring A] [Algebra 𝕜 A] where
  /-- The left translations `Θᴸ_g`. -/
  left : G →* Aˣ
  /-- The right translations `Θᴿ_g`. -/
  right : G →* Aˣ
  /-- Left and right translations commute. -/
  left_right_commute : ∀ g h, Commute (left g) (right h)
  /-- The link variable, a matrix of operators. -/
  U : Matrix n n A
  /-- The reverse link variable: the inverse of `U` for an untruncated link, the matrix of
  adjoints in a `*`-realization. -/
  Urev : Matrix n n A
  /-- `Θᴸ_g U Θᴸ_g⁻¹ = D(g⁻¹) U`. -/
  left_U : ∀ g, (conjAlgEquiv 𝕜 (left g)).mapMatrix U = liftMatrix A (D g⁻¹) * U
  /-- `Θᴿ_g U Θᴿ_g⁻¹ = U D(g)`. -/
  right_U : ∀ g, (conjAlgEquiv 𝕜 (right g)).mapMatrix U = U * liftMatrix A (D g)
  /-- `Θᴸ_g Urev Θᴸ_g⁻¹ = Urev D(g)`. -/
  left_Urev : ∀ g, (conjAlgEquiv 𝕜 (left g)).mapMatrix Urev = Urev * liftMatrix A (D g)
  /-- `Θᴿ_g Urev Θᴿ_g⁻¹ = D(g⁻¹) Urev`. -/
  right_Urev : ∀ g, (conjAlgEquiv 𝕜 (right g)).mapMatrix Urev = liftMatrix A (D g⁻¹) * Urev

namespace GaugeLink

variable {D : G →* Matrix n n 𝕜} {A : Type*} [Ring A] [Algebra 𝕜 A] (ℓ : GaugeLink D A)

/-- A gauge link is invertible, or untruncated, when the reverse link variable is the inverse of
the link variable. -/
def IsInvertible : Prop :=
  ℓ.U * ℓ.Urev = 1 ∧ ℓ.Urev * ℓ.U = 1

theorem liftMatrix_mul_liftMatrix_inv (g : G) :
    liftMatrix A (D g) * liftMatrix A (D g⁻¹) = 1 := by
  rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]

theorem liftMatrix_inv_mul_liftMatrix (g : G) :
    liftMatrix A (D g⁻¹) * liftMatrix A (D g) = 1 := by
  rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]

section OfInverse

variable {left right : G →* Aˣ} {U Urev : Matrix n n A}

theorem eq_rev_of_mul_eq_one (hUU' : Urev * U = 1) {X : Matrix n n A}
    (h : U * X = 1) : X = Urev := by
  rw [← Matrix.one_mul X, ← hUU', Matrix.mul_assoc, h, Matrix.mul_one]

theorem left_rev_of_inverse (hUU : U * Urev = 1) (hUU' : Urev * U = 1)
    (left_U : ∀ g, (conjAlgEquiv 𝕜 (left g)).mapMatrix U = liftMatrix A (D g⁻¹) * U) (g : G) :
    (conjAlgEquiv 𝕜 (left g)).mapMatrix Urev = Urev * liftMatrix A (D g) := by
  have h : liftMatrix A (D g⁻¹) * U * (conjAlgEquiv 𝕜 (left g)).mapMatrix Urev = 1 := by
    rw [← left_U, ← map_mul, hUU, map_one]
  have h' : U * (conjAlgEquiv 𝕜 (left g)).mapMatrix Urev = liftMatrix A (D g) := by
    rw [← Matrix.one_mul (U * _), ← liftMatrix_mul_liftMatrix_inv (A := A) (D := D) g,
      Matrix.mul_assoc, ← Matrix.mul_assoc _ U, h, Matrix.mul_one]
  rw [← Matrix.one_mul ((conjAlgEquiv 𝕜 (left g)).mapMatrix Urev), ← hUU',
    Matrix.mul_assoc, h']

theorem right_rev_of_inverse (hUU : U * Urev = 1) (hUU' : Urev * U = 1)
    (right_U : ∀ g, (conjAlgEquiv 𝕜 (right g)).mapMatrix U = U * liftMatrix A (D g)) (g : G) :
    (conjAlgEquiv 𝕜 (right g)).mapMatrix Urev = liftMatrix A (D g⁻¹) * Urev := by
  have h : U * (liftMatrix A (D g) * (conjAlgEquiv 𝕜 (right g)).mapMatrix Urev) = 1 := by
    rw [← Matrix.mul_assoc, ← right_U, ← map_mul, hUU, map_one]
  calc (conjAlgEquiv 𝕜 (right g)).mapMatrix Urev
      = liftMatrix A (D g⁻¹) *
          (liftMatrix A (D g) * (conjAlgEquiv 𝕜 (right g)).mapMatrix Urev) := by
        rw [← Matrix.mul_assoc, liftMatrix_inv_mul_liftMatrix, Matrix.one_mul]
    _ = liftMatrix A (D g⁻¹) * Urev := by rw [eq_rev_of_mul_eq_one hUU' h]

end OfInverse

/-- An untruncated gauge link, from an invertible link variable: the transformation laws of the
inverse follow from those of the link variable. -/
def ofInverse (left right : G →* Aˣ) (left_right_commute : ∀ g h, Commute (left g) (right h))
    (U Urev : Matrix n n A) (hUU : U * Urev = 1) (hUU' : Urev * U = 1)
    (left_U : ∀ g, (conjAlgEquiv 𝕜 (left g)).mapMatrix U = liftMatrix A (D g⁻¹) * U)
    (right_U : ∀ g, (conjAlgEquiv 𝕜 (right g)).mapMatrix U = U * liftMatrix A (D g)) :
    GaugeLink D A where
  left := left
  right := right
  left_right_commute := left_right_commute
  U := U
  Urev := Urev
  left_U := left_U
  right_U := right_U
  left_Urev := left_rev_of_inverse hUU hUU' left_U
  right_Urev := right_rev_of_inverse hUU hUU' right_U

theorem isInvertible_ofInverse (left right : G →* Aˣ)
    (left_right_commute : ∀ g h, Commute (left g) (right h)) (U Urev : Matrix n n A)
    (hUU : U * Urev = 1) (hUU' : Urev * U = 1)
    (left_U : ∀ g, (conjAlgEquiv 𝕜 (left g)).mapMatrix U = liftMatrix A (D g⁻¹) * U)
    (right_U : ∀ g, (conjAlgEquiv 𝕜 (right g)).mapMatrix U = U * liftMatrix A (D g)) :
    (ofInverse (D := D) left right left_right_commute U Urev hUU hUU' left_U
      right_U).IsInvertible :=
  ⟨hUU, hUU'⟩

/-- The action of `G × G` on a link: the left translation by the first component and the right
translation by the second. On an oriented link the first component is the gauge transformation
at the source and the second the one at the target. -/
def leftRight : G × G →* Aˣ :=
  ℓ.left.noncommCoprod ℓ.right ℓ.left_right_commute

@[simp]
theorem leftRight_apply (g h : G) : ℓ.leftRight (g, h) = ℓ.left g * ℓ.right h :=
  rfl

/-- Under a left translation by `g` and a right translation by `h`, `U ↦ D(g⁻¹) U D(h)`.
Source: arXiv:1409.3085v2, line 362. -/
theorem leftRight_U (g h : G) :
    (conjAlgEquiv 𝕜 (ℓ.leftRight (g, h))).mapMatrix ℓ.U =
      liftMatrix A (D g⁻¹) * ℓ.U * liftMatrix A (D h) := by
  have : (conjAlgEquiv 𝕜 (ℓ.leftRight (g, h))).mapMatrix ℓ.U =
      (conjAlgEquiv 𝕜 (ℓ.left g)).mapMatrix ((conjAlgEquiv 𝕜 (ℓ.right h)).mapMatrix ℓ.U) := by
    ext i j
    simp [mul_assoc]
  rw [this, ℓ.right_U, map_mul, ℓ.left_U, mapMatrix_equiv_liftMatrix]

/-- Under a left translation by `g` and a right translation by `h`, `U⁻¹ ↦ D(h⁻¹) U⁻¹ D(g)`. -/
theorem leftRight_Urev (g h : G) :
    (conjAlgEquiv 𝕜 (ℓ.leftRight (g, h))).mapMatrix ℓ.Urev =
      liftMatrix A (D h⁻¹) * ℓ.Urev * liftMatrix A (D g) := by
  have : (conjAlgEquiv 𝕜 (ℓ.leftRight (g, h))).mapMatrix ℓ.Urev =
      (conjAlgEquiv 𝕜 (ℓ.left g)).mapMatrix ((conjAlgEquiv 𝕜 (ℓ.right h)).mapMatrix ℓ.Urev) := by
    ext i j
    simp [mul_assoc]
  rw [this, ℓ.right_Urev, map_mul, ℓ.left_Urev, mapMatrix_equiv_liftMatrix, Matrix.mul_assoc]

/-- The operators of a link that commute with all left and right translations. An electric term
of a Kogut–Susskind Hamiltonian is an element of this subalgebra (arXiv:1409.3085v2, `electricp`,
lines 403–407). -/
def invariants : Subalgebra 𝕜 A :=
  Subalgebra.centralizer 𝕜 (Set.range (fun g ↦ (ℓ.left g : A)) ∪ Set.range fun g ↦ (ℓ.right g : A))

theorem mem_invariants_iff {a : A} :
    a ∈ ℓ.invariants ↔ (∀ g, Commute (ℓ.left g : A) a) ∧ ∀ g, Commute (ℓ.right g : A) a := by
  simp only [invariants, Subalgebra.mem_centralizer_iff, Set.mem_union, Set.mem_range]
  constructor
  · exact fun h ↦ ⟨fun g ↦ h _ (Or.inl ⟨g, rfl⟩), fun g ↦ h _ (Or.inr ⟨g, rfl⟩)⟩
  · rintro ⟨hl, hr⟩ _ (⟨g, rfl⟩ | ⟨g, rfl⟩)
    exacts [hl g, hr g]

/-- An invariant operator commutes with every simultaneous left and right translation. -/
theorem commute_leftRight_of_mem_invariants {a : A} (ha : a ∈ ℓ.invariants) (x : G × G) :
    Commute (ℓ.leftRight x : A) a := by
  obtain ⟨hl, hr⟩ := ℓ.mem_invariants_iff.mp ha
  rw [show x = (x.1, x.2) from rfl, leftRight_apply, Units.val_mul]
  exact (hl x.1).mul_left (hr x.2)

end GaugeLink

end LGT
