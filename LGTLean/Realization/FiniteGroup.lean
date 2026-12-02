/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Link
import Mathlib.Data.Matrix.Diagonal

/-!
# The gauge link of a finite group

For a finite gauge group `G` the link space has the group elements as a basis, and the link
algebra is the algebra of matrices indexed by `G`. The left and right translations are the
permutation matrices `|h⟩ ↦ |g h⟩` and `|h⟩ ↦ |h g⁻¹⟩`, and the link variable in a
representation `D` is diagonal: `U_{mn} |h⟩ = D(h)_{mn} |h⟩`.

Source: Zohar and Burrello, arXiv:1409.3085v2, `gUh`, lines 452–454:
`⟨g| U^j_{mn} |h⟩ = D^j_{mn}(g) δ_{gh}`. The action of the translations on group-element states
is not printed there; it follows from `gUh` and the transformation laws of lines 105–110, which
this file verifies.

## Main definitions

* `LGT.FiniteGroup.leftMatrix`, `LGT.FiniteGroup.rightMatrix` — the translations.
* `LGT.FiniteGroup.linkVariable` — the diagonal link variable of a representation.
* `LGT.FiniteGroup.gaugeLink` — the gauge link of a finite group in a representation.
* `LGT.FiniteGroup.electric` — the electric operator `Σ_g c(g) Θᴸ_g` of a function on the group.

## Main results

* `LGT.FiniteGroup.leftMatrix_mul_diagonal_mul`, `LGT.FiniteGroup.rightMatrix_mul_diagonal_mul` —
  translations act on diagonal operators by translating the function.
* `LGT.FiniteGroup.electric_mem_invariants` — the electric operator of a class function commutes
  with all translations.
-/

open Matrix

namespace LGT

namespace FiniteGroup

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] [DecidableEq G]
  {n : Type*} [Fintype n] [DecidableEq n]

variable (𝕜) in
/-- The left translation by `g` on the group-element basis: `|h⟩ ↦ |g h⟩`. -/
def leftMatrix (g : G) : Matrix G G 𝕜 :=
  Matrix.of fun k h ↦ if k = g * h then 1 else 0

variable (𝕜) in
/-- The right translation by `g` on the group-element basis: `|h⟩ ↦ |h g⁻¹⟩`. -/
def rightMatrix (g : G) : Matrix G G 𝕜 :=
  Matrix.of fun k h ↦ if k = h * g⁻¹ then 1 else 0

@[simp]
theorem leftMatrix_apply (g k h : G) : leftMatrix 𝕜 g k h = if k = g * h then 1 else 0 :=
  rfl

@[simp]
theorem rightMatrix_apply (g k h : G) : rightMatrix 𝕜 g k h = if k = h * g⁻¹ then 1 else 0 :=
  rfl

theorem leftMatrix_one : leftMatrix 𝕜 (1 : G) = 1 := by
  ext k h
  simp [Matrix.one_apply]

theorem rightMatrix_one : rightMatrix 𝕜 (1 : G) = 1 := by
  ext k h
  simp [Matrix.one_apply]

variable [Fintype G]

theorem leftMatrix_mul (g g' : G) :
    leftMatrix 𝕜 (g * g') = leftMatrix 𝕜 g * leftMatrix 𝕜 g' := by
  ext k h
  simp [Matrix.mul_apply, mul_assoc]

theorem rightMatrix_mul (g g' : G) :
    rightMatrix 𝕜 (g * g') = rightMatrix 𝕜 g * rightMatrix 𝕜 g' := by
  ext k h
  simp [Matrix.mul_apply, mul_assoc]

theorem leftMatrix_mul_rightMatrix (g g' : G) :
    leftMatrix 𝕜 g * rightMatrix 𝕜 g' = rightMatrix 𝕜 g' * leftMatrix 𝕜 g := by
  ext k h
  simp [Matrix.mul_apply, mul_assoc]

variable (𝕜) in
/-- The left translations as a homomorphism into the link algebra. -/
def leftHom : G →* Matrix G G 𝕜 where
  toFun := leftMatrix 𝕜
  map_one' := leftMatrix_one
  map_mul' := leftMatrix_mul

variable (𝕜) in
/-- The right translations as a homomorphism into the link algebra. -/
def rightHom : G →* Matrix G G 𝕜 where
  toFun := rightMatrix 𝕜
  map_one' := rightMatrix_one
  map_mul' := rightMatrix_mul

variable (𝕜) in
/-- The left translations as units of the link algebra. -/
def leftUnits : G →* (Matrix G G 𝕜)ˣ :=
  (leftHom 𝕜).toHomUnits

variable (𝕜) in
/-- The right translations as units of the link algebra. -/
def rightUnits : G →* (Matrix G G 𝕜)ˣ :=
  (rightHom 𝕜).toHomUnits

@[simp]
theorem coe_leftUnits (g : G) : (leftUnits 𝕜 g : Matrix G G 𝕜) = leftMatrix 𝕜 g :=
  rfl

@[simp]
theorem coe_rightUnits (g : G) : (rightUnits 𝕜 g : Matrix G G 𝕜) = rightMatrix 𝕜 g :=
  rfl

theorem commute_leftUnits_rightUnits (g h : G) : Commute (leftUnits 𝕜 g) (rightUnits 𝕜 h) :=
  Commute.units_of_val (leftMatrix_mul_rightMatrix g h)

theorem leftMatrix_mul_diagonal (g : G) (f : G → 𝕜) :
    leftMatrix 𝕜 g * Matrix.diagonal f =
      (Matrix.diagonal fun h ↦ f (g⁻¹ * h)) * leftMatrix 𝕜 g := by
  ext k h
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, leftMatrix_apply]
  split_ifs with hk
  · subst hk
    simp
  · simp

theorem rightMatrix_mul_diagonal (g : G) (f : G → 𝕜) :
    rightMatrix 𝕜 g * Matrix.diagonal f =
      (Matrix.diagonal fun h ↦ f (h * g)) * rightMatrix 𝕜 g := by
  ext k h
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, rightMatrix_apply]
  split_ifs with hk
  · subst hk
    simp
  · simp

/-- A left translation conjugates a diagonal operator to the diagonal operator of the
translated function: `Θᴸ_g f Θᴸ_g⁻¹ = f(g⁻¹ ·)`. -/
theorem leftMatrix_mul_diagonal_mul (g : G) (f : G → 𝕜) :
    leftMatrix 𝕜 g * Matrix.diagonal f * leftMatrix 𝕜 g⁻¹ =
      Matrix.diagonal fun h ↦ f (g⁻¹ * h) := by
  rw [leftMatrix_mul_diagonal, Matrix.mul_assoc, ← leftMatrix_mul, mul_inv_cancel, leftMatrix_one,
    Matrix.mul_one]

/-- A right translation conjugates a diagonal operator to the diagonal operator of the
translated function: `Θᴿ_g f Θᴿ_g⁻¹ = f(· g)`. -/
theorem rightMatrix_mul_diagonal_mul (g : G) (f : G → 𝕜) :
    rightMatrix 𝕜 g * Matrix.diagonal f * rightMatrix 𝕜 g⁻¹ =
      Matrix.diagonal fun h ↦ f (h * g) := by
  rw [rightMatrix_mul_diagonal, Matrix.mul_assoc, ← rightMatrix_mul, mul_inv_cancel,
    rightMatrix_one, Matrix.mul_one]

variable (D : G →* Matrix n n 𝕜)

/-- The link variable of a finite group in the representation `D`: the matrix of diagonal
operators `U_{mn} |h⟩ = D(h)_{mn} |h⟩`. Source: arXiv:1409.3085v2, `gUh`, lines 452–454. -/
def linkVariable : Matrix n n (Matrix G G 𝕜) :=
  Matrix.of fun m m' ↦ Matrix.diagonal fun h ↦ D h m m'

/-- The inverse link variable: `(U⁻¹)_{mn} |h⟩ = D(h⁻¹)_{mn} |h⟩`. -/
def linkVariableInv : Matrix n n (Matrix G G 𝕜) :=
  Matrix.of fun m m' ↦ Matrix.diagonal fun h ↦ D h⁻¹ m m'

omit [Group G] [DecidableEq n] in
theorem linkVariable_mul_apply (f f' : G → Matrix n n 𝕜) (m m' : n) :
    ((Matrix.of fun a b ↦ Matrix.diagonal fun h ↦ f h a b : Matrix n n (Matrix G G 𝕜)) *
        Matrix.of fun a b ↦ Matrix.diagonal fun h ↦ f' h a b) m m' =
      Matrix.diagonal fun h ↦ (f h * f' h) m m' := by
  ext k h
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.diagonal_apply]
  by_cases hkh : k = h
  · subst hkh
    simp
  · simp [hkh]

theorem linkVariable_mul_linkVariableInv : linkVariable D * linkVariableInv D = 1 := by
  refine Matrix.ext fun m m' ↦ ?_
  rw [linkVariable, linkVariableInv, linkVariable_mul_apply, Matrix.one_apply]
  simp only [← map_mul, mul_inv_cancel, map_one, Matrix.one_apply]
  split_ifs <;> simp

theorem linkVariableInv_mul_linkVariable : linkVariableInv D * linkVariable D = 1 := by
  refine Matrix.ext fun m m' ↦ ?_
  rw [linkVariable, linkVariableInv, linkVariable_mul_apply, Matrix.one_apply]
  simp only [← map_mul, inv_mul_cancel, map_one, Matrix.one_apply]
  split_ifs <;> simp

theorem liftMatrix_mul_linkVariable_apply (M : Matrix n n 𝕜) (m m' : n) :
    (liftMatrix (Matrix G G 𝕜) M * linkVariable D) m m' =
      Matrix.diagonal fun h ↦ (M * D h) m m' := by
  ext k h
  simp only [Matrix.mul_apply, liftMatrix_apply, linkVariable, Matrix.of_apply, Matrix.sum_apply,
    Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Pi.algebraMap_apply,
    Algebra.algebraMap_self_apply]
  by_cases hkh : k = h
  · subst hkh
    simp
  · simp [hkh]

theorem linkVariable_mul_liftMatrix_apply (M : Matrix n n 𝕜) (m m' : n) :
    (linkVariable D * liftMatrix (Matrix G G 𝕜) M) m m' =
      Matrix.diagonal fun h ↦ (D h * M) m m' := by
  ext k h
  simp only [Matrix.mul_apply, liftMatrix_apply, linkVariable, Matrix.of_apply, Matrix.sum_apply,
    Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Pi.algebraMap_apply,
    Algebra.algebraMap_self_apply]
  by_cases hkh : k = h
  · subst hkh
    simp
  · simp [hkh]

/-- **The gauge link of a finite group** in the representation `D`, on the algebra of matrices
indexed by the group: the translations are `|h⟩ ↦ |g h⟩` and `|h⟩ ↦ |h g⁻¹⟩`, and the link
variable is diagonal with entries `D(h)`. Source: arXiv:1409.3085v2, lines 105–110 and `gUh`. -/
def gaugeLink : GaugeLink D (Matrix G G 𝕜) where
  left := leftUnits 𝕜
  right := rightUnits 𝕜
  left_right_commute := commute_leftUnits_rightUnits
  U := linkVariable D
  Uinv := linkVariableInv D
  U_mul_Uinv := linkVariable_mul_linkVariableInv D
  Uinv_mul_U := linkVariableInv_mul_linkVariable D
  left_U g := by
    refine Matrix.ext fun m m' ↦ ?_
    rw [liftMatrix_mul_linkVariable_apply]
    change leftMatrix 𝕜 g * linkVariable D m m' * leftMatrix 𝕜 g⁻¹ = _
    rw [linkVariable, Matrix.of_apply, leftMatrix_mul_diagonal_mul]
    simp only [map_mul]
  right_U g := by
    refine Matrix.ext fun m m' ↦ ?_
    rw [linkVariable_mul_liftMatrix_apply]
    change rightMatrix 𝕜 g * linkVariable D m m' * rightMatrix 𝕜 g⁻¹ = _
    rw [linkVariable, Matrix.of_apply, rightMatrix_mul_diagonal_mul]
    simp only [map_mul]

variable (𝕜) in
/-- The electric operator of a function `c` on the group: `Σ_g c(g) Θᴸ_g`. For a class function
it is a combination of the projections onto the isotypic components of the link space, the form
of the electric term in arXiv:1409.3085v2, `electricp`, lines 403–406. -/
def electric (c : G → 𝕜) : Matrix G G 𝕜 :=
  ∑ g, c g • leftMatrix 𝕜 g

/-- The electric operator of a class function commutes with all translations. -/
theorem electric_mem_invariants (c : G → 𝕜) (hc : ∀ g k, c (k * g * k⁻¹) = c g) :
    electric 𝕜 c ∈ (gaugeLink D).invariants := by
  refine (GaugeLink.mem_invariants_iff _).mpr ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · change leftMatrix 𝕜 k * electric 𝕜 c = electric 𝕜 c * leftMatrix 𝕜 k
    simp only [electric, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← leftMatrix_mul]
    refine Fintype.sum_equiv (MulAut.conj k).toEquiv _ _ fun g ↦ ?_
    simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, hc,
      inv_mul_cancel_right]
  · change rightMatrix 𝕜 k * electric 𝕜 c = electric 𝕜 c * rightMatrix 𝕜 k
    simp only [electric, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      leftMatrix_mul_rightMatrix]

end FiniteGroup

end LGT
