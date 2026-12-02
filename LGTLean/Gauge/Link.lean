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
representation basis. No adjoint is assumed: `Uinv` is the inverse matrix, which in a
`*`-realization is the matrix of adjoints.

Source: Zohar and Burrello, arXiv:1409.3085v2, Section II, lines 105–110, where the
transformations are defined by `Θᴸ_g U Θᴸ_g† = D(g⁻¹) U` and `Θᴿ_g U Θᴿ_g† = U D(g)`.
Invertibility of the matrix `U` is the unitarity of the untruncated link variable, which the
source uses implicitly (line 570); it fails for a truncated link space.

## Main definitions

* `LGT.GaugeLink` — the structure of a gauge link on an algebra.
* `LGT.GaugeLink.leftRight` — the action of `G × G` by a left and a right translation.
* `LGT.GaugeLink.invariants` — the operators commuting with all translations; an electric term
  is an element of this subalgebra.

## Main results

* `LGT.GaugeLink.left_Uinv`, `LGT.GaugeLink.right_Uinv` — the transformation of the inverse
  link variable.
* `LGT.GaugeLink.leftRight_U`, `LGT.GaugeLink.leftRight_Uinv` — the transformation under a left
  translation by `g` and a right translation by `h`: `U ↦ D(g⁻¹) U D(h)` (arXiv:1409.3085v2,
  line 362).
-/

open Matrix

namespace LGT

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]

/-- The structure of a gauge link on an algebra `A`, for the gauge group `G` and the link
variable taken in the representation `D`: commuting left and right translations, and an
invertible matrix `U` of operators transforming as `U ↦ D(g⁻¹) U` under the left translation by
`g` and as `U ↦ U D(g)` under the right translation by `g`.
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
  /-- The inverse of the link variable; the matrix of adjoints in a `*`-realization. -/
  Uinv : Matrix n n A
  U_mul_Uinv : U * Uinv = 1
  Uinv_mul_U : Uinv * U = 1
  /-- `Θᴸ_g U Θᴸ_g⁻¹ = D(g⁻¹) U`. -/
  left_U : ∀ g, (conjAlgEquiv 𝕜 (left g)).mapMatrix U = liftMatrix A (D g⁻¹) * U
  /-- `Θᴿ_g U Θᴿ_g⁻¹ = U D(g)`. -/
  right_U : ∀ g, (conjAlgEquiv 𝕜 (right g)).mapMatrix U = U * liftMatrix A (D g)

namespace GaugeLink

variable {D : G →* Matrix n n 𝕜} {A : Type*} [Ring A] [Algebra 𝕜 A] (ℓ : GaugeLink D A)

attribute [simp] U_mul_Uinv Uinv_mul_U

theorem liftMatrix_mul_liftMatrix_inv (g : G) :
    liftMatrix A (D g) * liftMatrix A (D g⁻¹) = 1 := by
  rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]

theorem liftMatrix_inv_mul_liftMatrix (g : G) :
    liftMatrix A (D g⁻¹) * liftMatrix A (D g) = 1 := by
  rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]

/-- A two-sided inverse of the link variable is `Uinv`. -/
theorem eq_Uinv_of_mul_eq_one {X : Matrix n n A} (h : ℓ.U * X = 1) : X = ℓ.Uinv := by
  rw [← Matrix.one_mul X, ← ℓ.Uinv_mul_U, Matrix.mul_assoc, h, Matrix.mul_one]

/-- `Θᴸ_g U⁻¹ Θᴸ_g⁻¹ = U⁻¹ D(g)`. -/
theorem left_Uinv (g : G) :
    (conjAlgEquiv 𝕜 (ℓ.left g)).mapMatrix ℓ.Uinv = ℓ.Uinv * liftMatrix A (D g) := by
  have h : liftMatrix A (D g⁻¹) * ℓ.U * (conjAlgEquiv 𝕜 (ℓ.left g)).mapMatrix ℓ.Uinv = 1 := by
    rw [← ℓ.left_U, ← map_mul, ℓ.U_mul_Uinv, map_one]
  have h' : ℓ.U * (conjAlgEquiv 𝕜 (ℓ.left g)).mapMatrix ℓ.Uinv = liftMatrix A (D g) := by
    rw [← Matrix.one_mul (ℓ.U * _), ← liftMatrix_mul_liftMatrix_inv (A := A) (D := D) g,
      Matrix.mul_assoc, ← Matrix.mul_assoc _ ℓ.U, h, Matrix.mul_one]
  rw [← Matrix.one_mul ((conjAlgEquiv 𝕜 (ℓ.left g)).mapMatrix ℓ.Uinv), ← ℓ.Uinv_mul_U,
    Matrix.mul_assoc, h']

/-- `Θᴿ_g U⁻¹ Θᴿ_g⁻¹ = D(g⁻¹) U⁻¹`. -/
theorem right_Uinv (g : G) :
    (conjAlgEquiv 𝕜 (ℓ.right g)).mapMatrix ℓ.Uinv = liftMatrix A (D g⁻¹) * ℓ.Uinv := by
  have h : ℓ.U * (liftMatrix A (D g) * (conjAlgEquiv 𝕜 (ℓ.right g)).mapMatrix ℓ.Uinv) = 1 := by
    rw [← Matrix.mul_assoc, ← ℓ.right_U, ← map_mul, ℓ.U_mul_Uinv, map_one]
  calc (conjAlgEquiv 𝕜 (ℓ.right g)).mapMatrix ℓ.Uinv
      = liftMatrix A (D g⁻¹) *
          (liftMatrix A (D g) * (conjAlgEquiv 𝕜 (ℓ.right g)).mapMatrix ℓ.Uinv) := by
        rw [← Matrix.mul_assoc, liftMatrix_inv_mul_liftMatrix, Matrix.one_mul]
    _ = liftMatrix A (D g⁻¹) * ℓ.Uinv := by rw [ℓ.eq_Uinv_of_mul_eq_one h]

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
theorem leftRight_Uinv (g h : G) :
    (conjAlgEquiv 𝕜 (ℓ.leftRight (g, h))).mapMatrix ℓ.Uinv =
      liftMatrix A (D h⁻¹) * ℓ.Uinv * liftMatrix A (D g) := by
  have : (conjAlgEquiv 𝕜 (ℓ.leftRight (g, h))).mapMatrix ℓ.Uinv =
      (conjAlgEquiv 𝕜 (ℓ.left g)).mapMatrix ((conjAlgEquiv 𝕜 (ℓ.right h)).mapMatrix ℓ.Uinv) := by
    ext i j
    simp [mul_assoc]
  rw [this, ℓ.right_Uinv, map_mul, ℓ.left_Uinv, mapMatrix_equiv_liftMatrix, Matrix.mul_assoc]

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
