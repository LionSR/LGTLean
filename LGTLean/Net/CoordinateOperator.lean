/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Ampliation
import LGTLean.Net.PeriodicFlow
import LGTLean.Net.SchriefferWolff.UnboundedLevel

/-!
# The operators of one coordinate of a configuration

Let `Z` be a set of configurations with a coordinate in `X`: a map `get : Z → X` with a map
`set : Z → X → Z` that changes the coordinate and nothing else (`ManyBody.Coordinate`), such as the
state of one link or of one vertex in a configuration of links and vertices, whose sets of states
may all be different and infinite. A bounded operator `K` of `ℓ²(X)` acts on the coordinate as an
operator of `ℓ²(Z)` (`ManyBody.Coordinate.op`), with the matrix elements
```
⟨z|K|z'⟩ = ⟨get z|K|get z'⟩ if z and z' agree in all other coordinates, and 0 otherwise.
```
This is a homomorphism of star algebras, and the operators of two independent coordinates commute.
The multiplication by the phases `e^{i t ω(z)}` moves an operator of the coordinate to an operator
of the coordinate if `ω` is the sum of a function of the coordinate and of a function of the
others.

The statements mention no gauge theory and belong in QICLean.

## Main definitions

* `ManyBody.Coordinate` — a coordinate of a configuration.
* `ManyBody.Coordinate.op` — the operators of a coordinate.
* `ManyBody.finiteRep` — the linear maps of the functions on a finite set as bounded operators.

## Main results

* `ManyBody.Coordinate.op_ketL2_apply` — the matrix elements.
* `ManyBody.Coordinate.commute_op` — **operators of independent coordinates commute**.
* `ManyBody.Coordinate.conj_diagonalFlow_op` — the evolution with a sum of functions of the
  coordinates.
-/

open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

variable {Z X X' : Type*}

/-- **A coordinate of a configuration**: a map `get` that reads the coordinate and a map `set` that
changes it and nothing else. -/
structure Coordinate (Z X : Type*) where
  /-- The value of the coordinate. -/
  get : Z → X
  /-- The configuration with the coordinate changed. -/
  set : Z → X → Z
  get_set : ∀ z x, get (set z x) = x
  set_get : ∀ z, set z (get z) = z
  set_set : ∀ z x y, set (set z x) y = set z y

namespace Coordinate

attribute [simp] get_set set_get set_set

/-- The coordinate `i` of a family. -/
@[simps]
def pi {I : Type*} [DecidableEq I] (Y : I → Type*) (i : I) : Coordinate (∀ i, Y i) (Y i) where
  get f := f i
  set := fun f x ↦ Function.update f i x
  get_set _ _ := Function.update_self ..
  set_get _ := Function.update_eq_self ..
  set_set _ _ _ := Function.update_idem ..

/-- A coordinate of the first member of a pair. -/
@[simps]
def fst (c : Coordinate Z X) (W : Type*) : Coordinate (Z × W) X where
  get z := c.get z.1
  set z x := (c.set z.1 x, z.2)
  get_set _ _ := c.get_set _ _
  set_get _ := Prod.ext (c.set_get _) rfl
  set_set _ _ _ := Prod.ext (c.set_set _ _ _) rfl

/-- A coordinate of the second member of a pair. -/
@[simps]
def snd (c : Coordinate Z X) (W : Type*) : Coordinate (W × Z) X where
  get z := c.get z.2
  set z x := (z.1, c.set z.2 x)
  get_set _ _ := c.get_set _ _
  set_get _ := Prod.ext rfl (c.set_get _)
  set_set _ _ _ := Prod.ext rfl (c.set_set _ _ _)

/-- **Two coordinates are independent** if the changes of the one and of the other commute. -/
def Independent (c : Coordinate Z X) (d : Coordinate Z X') : Prop :=
  ∀ z x y, d.set (c.set z x) y = c.set (d.set z y) x

theorem Independent.symm {c : Coordinate Z X} {d : Coordinate Z X'} (h : c.Independent d) :
    d.Independent c := fun z x y ↦ (h z y x).symm

theorem Independent.get_set {c : Coordinate Z X} {d : Coordinate Z X'} (h : c.Independent d)
    (z : Z) (y : X') : c.get (d.set z y) = c.get z := by
  have h1 := h z (c.get z) y
  rw [c.set_get] at h1
  rw [h1, c.get_set]

theorem independent_pi {I : Type*} [DecidableEq I] (Y : I → Type*) {i j : I} (h : i ≠ j) :
    (pi Y i).Independent (pi Y j) := fun z x y ↦ Function.update_comm h x y z

theorem Independent.fst {c : Coordinate Z X} {d : Coordinate Z X'} (h : c.Independent d)
    (W : Type*) : (c.fst W).Independent (d.fst W) := fun _ _ _ ↦ Prod.ext (h _ _ _) rfl

theorem Independent.snd {c : Coordinate Z X} {d : Coordinate Z X'} (h : c.Independent d)
    (W : Type*) : (c.snd W).Independent (d.snd W) := fun _ _ _ ↦ Prod.ext rfl (h _ _ _)

theorem independent_fst_snd {Z' : Type*} (c : Coordinate Z X) (d : Coordinate Z' X') :
    (c.fst Z').Independent (d.snd Z) := fun _ _ _ ↦ rfl

variable (c : Coordinate Z X)

/-- A configuration as a pair of its other coordinates, given by the family of the configurations
that differ from it in the coordinate only, and the coordinate. -/
def split : Z ≃ Set.range c.set × X where
  toFun z := (⟨c.set z, z, rfl⟩, c.get z)
  invFun p := p.1.val p.2
  left_inv z := c.set_get z
  right_inv := by
    rintro ⟨⟨_, z, rfl⟩, x⟩
    exact Prod.ext (Subtype.ext (funext fun y ↦ c.set_set z x y)) (c.get_set z x)

/-- **The operator `K` of a coordinate**, as an operator on the square-summable functions of the
configuration. -/
def op : (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) →⋆ₐ[ℂ] (ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) :=
  ampliation c.split

open scoped Classical in
/-- **The matrix elements of an operator of a coordinate.** -/
theorem op_ketL2_apply (K : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (z z' : Z) :
    c.op K (ketL2 z') z = if c.set z' (c.get z) = z then K (ketL2 (c.get z')) (c.get z) else 0 := by
  have h1 := ampliation_apply c.split K (ketL2 z') (c.get z) ⟨c.set z, z, rfl⟩
  have h2 : c.split.symm (⟨c.set z, z, rfl⟩, c.get z) = z := c.set_get z
  have h3 : c.split.symm (⟨c.set z', z', rfl⟩, c.get z') = z' := c.set_get z'
  rw [h2] at h1
  refine h1.trans ?_
  split_ifs with h
  · have h4 : (⟨c.set z, z, rfl⟩ : Set.range c.set) = ⟨c.set z', z', rfl⟩ :=
      Subtype.ext (funext fun y ↦ by
        change c.set z y = c.set z' y
        rw [← h, c.set_set])
    have h5 : sliceL2 c.split ⟨c.set z', z', rfl⟩ (ketL2 z') = ketL2 (c.get z') := by
      have h6 := sliceL2_ketL2_self c.split ⟨c.set z', z', rfl⟩ (c.get z')
      rwa [h3] at h6
    exact congrArg (fun ψ ↦ K ψ (c.get z))
      ((congrArg (fun r ↦ sliceL2 c.split r (ketL2 z')) h4).trans h5)
  · rw [← h3, sliceL2_ketL2_of_ne, map_zero]
    · rfl
    · intro h4
      refine h ?_
      have h5 : c.set z = c.set z' := congrArg Subtype.val h4
      rw [← h5, c.set_get]

/-- A matrix element of an operator of a coordinate that does not vanish. -/
theorem of_op_ketL2_apply_ne_zero {K : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {z z' : Z}
    (h : c.op K (ketL2 z') z ≠ 0) :
    c.set z' (c.get z) = z ∧ K (ketL2 (c.get z')) (c.get z) ≠ 0 := by
  classical
  rw [op_ketL2_apply] at h
  exact ite_ne_right_iff.mp h

/-- An operator on a function that vanishes off one point. -/
private theorem apply_eq_of_forall_ne {K : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {ψ : ℓ²(X, ℂ)} {x₀ : X}
    (h : ∀ x ≠ x₀, ψ x = 0) : K ψ = ψ x₀ • K (ketL2 x₀) := by
  rw [← map_smul]
  congr 1
  ext x
  rw [lp.coeFn_smul, Pi.smul_apply, ketL2_apply]
  split_ifs with hx
  · rw [hx, smul_eq_mul, mul_one]
  · rw [h x hx, smul_zero]

open scoped Classical in
/-- The matrix elements of a product of operators of independent coordinates. -/
private theorem op_mul_op_ketL2_apply {d : Coordinate Z X'} (h : c.Independent d)
    (K : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (L : ℓ²(X', ℂ) →L[ℂ] ℓ²(X', ℂ)) (z z' : Z) :
    (c.op K * d.op L) (ketL2 z') z = if d.set (c.set z' (c.get z)) (d.get z) = z then
      K (ketL2 (c.get z')) (c.get z) * L (ketL2 (d.get z')) (d.get z) else 0 := by
  set w := c.set z (c.get z') with hw
  have h0 : c.get w = c.get z' := c.get_set _ _
  have h1 : (c.op K) (d.op L (ketL2 z')) z = (d.op L (ketL2 z')) w * K (ketL2 (c.get z')) (c.get z)
      := by
    have h2 := ampliation_apply c.split K (d.op L (ketL2 z')) (c.get z) ⟨c.set z, z, rfl⟩
    have h3 : c.split.symm (⟨c.set z, z, rfl⟩, c.get z) = z := c.set_get z
    rw [h3] at h2
    refine h2.trans ?_
    have h4 (x : X) : sliceL2 c.split ⟨c.set z, z, rfl⟩ (d.op L (ketL2 z')) x =
        d.op L (ketL2 z') (c.set z x) := rfl
    rw [apply_eq_of_forall_ne (x₀ := c.get z') fun x hx ↦ ?_, h4]
    · rfl
    · rw [h4, op_ketL2_apply, ite_eq_right]
      intro h5
      refine hx ?_
      rw [← c.get_set z x, ← h5, h.get_set]
  refine h1.trans ?_
  rw [op_ketL2_apply, h.symm.get_set]
  have h6 : d.set z' (d.get z) = w ↔ d.set (c.set z' (c.get z)) (d.get z) = z := by
    rw [h z' (c.get z) (d.get z)]
    constructor
    · intro h7
      rw [h7, hw, c.set_set, c.set_get]
    · intro h7
      have h8 : c.get z' = c.get (d.set z' (d.get z)) := (h.get_set _ _).symm
      rw [hw, h8, ← c.set_get (d.set z' (d.get z)), ← h7, c.set_set, h7, c.get_set]
  simp only [h6]
  split_ifs
  · exact mul_comm _ _
  · rw [zero_mul]

/-- **Operators of independent coordinates commute.** -/
theorem commute_op {d : Coordinate Z X'} (h : c.Independent d) (K : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))
    (L : ℓ²(X', ℂ) →L[ℂ] ℓ²(X', ℂ)) : Commute (c.op K) (d.op L) := by
  classical
  refine ext_ketL2 fun z' ↦ ?_
  ext z
  rw [c.op_mul_op_ketL2_apply h, d.op_mul_op_ketL2_apply h.symm, h, mul_comm]

/-- The matrix elements of an operator moved by the phases `e^{i t ω}`. -/
theorem conj_diagonalFlow_ketL2_apply (ω : Z → ℝ) (t : ℝ) (K : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) (z z' : Z) :
    (diagonalFlow ω).conj t K (ketL2 z') z =
      Complex.exp ((t * (ω z - ω z') : ℝ) * Complex.I) * K (ketL2 z') z := by
  have h1 : diagonalFlow ω t (ketL2 z') =
      Complex.exp ((-(t * ω z') : ℝ) * Complex.I) • ketL2 z' := by
    classical
    ext x
    rw [diagonalFlow_apply, lp.coeFn_smul, Pi.smul_apply, ketL2_apply, smul_eq_mul]
    split_ifs with hx
    · rw [hx]
    · rw [mul_zero, mul_zero]
  change diagonalFlow ω (-t) (K (diagonalFlow ω t (ketL2 z'))) z = _
  rw [h1, map_smul, diagonalFlow_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **The evolution with a sum of functions of the coordinates**: if `ω` is the sum of a function
`φ` of the coordinate and of a function of the others, the phases `e^{i t ω}` move the operator `K`
of the coordinate to the operator `K` moved by the phases `e^{i t φ}`. -/
theorem conj_diagonalFlow_op {ω : Z → ℝ} {φ : X → ℝ}
    (h : ∀ z x, ω (c.set z x) = ω z - φ (c.get z) + φ x) (t : ℝ) (K : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    (diagonalFlow ω).conj t (c.op K) = c.op ((diagonalFlow φ).conj t K) := by
  classical
  refine ext_ketL2 fun z' ↦ ?_
  ext z
  rw [conj_diagonalFlow_ketL2_apply, op_ketL2_apply, op_ketL2_apply, conj_diagonalFlow_ketL2_apply]
  split_ifs with h1
  · have h2 := h z' (c.get z)
    rw [h1] at h2
    rw [h2, show t * (ω z' - φ (c.get z') + φ (c.get z) - ω z') = t * (φ (c.get z) - φ (c.get z'))
      by ring]
  · rw [mul_zero]

/-- If `ω` does not depend on the coordinate, the phases `e^{i t ω}` fix its operators. -/
theorem conj_diagonalFlow_op_of_forall {ω : Z → ℝ} (h : ∀ z x, ω (c.set z x) = ω z) (t : ℝ)
    (K : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : (diagonalFlow ω).conj t (c.op K) = c.op K := by
  classical
  refine ext_ketL2 fun z' ↦ ?_
  ext z
  rw [conj_diagonalFlow_ketL2_apply, op_ketL2_apply]
  split_ifs with h1
  · have h2 := h z' (c.get z)
    rw [h1] at h2
    rw [h2, sub_self, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  · rw [mul_zero]

/-- A configuration is an eigenvector if the value of the coordinate is one. -/
theorem op_ketL2_eq_smul {K : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {z : Z} {a : ℂ}
    (h : K (ketL2 (c.get z)) = a • ketL2 (c.get z)) : c.op K (ketL2 z) = a • ketL2 z := by
  classical
  ext z'
  rw [op_ketL2_apply, h, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, ketL2_apply,
    ketL2_apply]
  by_cases hz : z' = z
  · subst hz
    simp
  · rw [ite_eq_right hz, smul_zero]
    split_ifs with h1 h2
    · exact absurd (by rw [← h1, h2, c.set_get]) hz
    · exact smul_zero a
    · rfl

/-- An operator that fixes the value of the coordinate fixes the configuration. -/
theorem op_ketL2_eq_self {K : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {z : Z}
    (h : K (ketL2 (c.get z)) = ketL2 (c.get z)) : c.op K (ketL2 z) = ketL2 z :=
  (c.op_ketL2_eq_smul (a := 1) (by rwa [one_smul])).trans (one_smul _ _)

end Coordinate

/-! ### Finitely many values of a coordinate -/

section Finite

variable (X) [Fintype X]

/-- The functions on a finite set as square-summable functions. -/
def finiteL2Equiv : (X →₀ ℂ) ≃ₗ[ℂ] ℓ²(X, ℂ) :=
  (Finsupp.linearEquivFunOnFinite ℂ ℂ X).trans <|
    (WithLp.linearEquiv 2 ℂ (X → ℂ)).symm.trans
      (lpPiLpₗᵢ (fun _ : X ↦ ℂ) ℂ (p := 2)).symm.toLinearEquiv

theorem finiteL2Equiv_apply (f : X →₀ ℂ) (x : X) : finiteL2Equiv X f x = f x := rfl

theorem finiteL2Equiv_single (x : X) : finiteL2Equiv X (Finsupp.single x 1) = ketL2 x := by
  classical
  ext y
  rw [finiteL2Equiv_apply, ketL2_apply, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

omit [Fintype X] in
instance finiteDimensional_l2 [Finite X] : FiniteDimensional ℂ ℓ²(X, ℂ) :=
  have := Fintype.ofFinite X
  Module.Finite.equiv (finiteL2Equiv X)

/-- **The linear maps of the functions on a finite set as bounded operators** on the
square-summable functions. -/
def finiteRep : Module.End ℂ (X →₀ ℂ) →ₐ[ℂ] (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :=
  (Module.End.toContinuousLinearMap ℓ²(X, ℂ)).toAlgHom.comp
    ((finiteL2Equiv X).conjAlgEquiv ℂ).toAlgHom

variable {X}

theorem finiteRep_ketL2_apply (K : Module.End ℂ (X →₀ ℂ)) (x y : X) :
    finiteRep X K (ketL2 y) x = K (Finsupp.single y 1) x := by
  rw [← finiteL2Equiv_single]
  change finiteL2Equiv X (K ((finiteL2Equiv X).symm (finiteL2Equiv X (Finsupp.single y 1)))) x = _
  rw [LinearEquiv.symm_apply_apply, finiteL2Equiv_apply]

theorem finiteRep_ketL2_eq_smul {K : Module.End ℂ (X →₀ ℂ)} {x : X} {a : ℂ}
    (h : K (Finsupp.single x 1) = a • Finsupp.single x 1) :
    finiteRep X K (ketL2 x) = a • ketL2 x := by
  ext y
  rw [finiteRep_ketL2_apply, h, ← finiteL2Equiv_single]
  rfl

/-- The operator of the adjoint matrix is the adjoint. -/
theorem star_finiteRep {K K' : Module.End ℂ (X →₀ ℂ)}
    (h : ∀ x y, K' (Finsupp.single y 1) x = star (K (Finsupp.single x 1) y)) :
    star (finiteRep X K) = finiteRep X K' := by
  refine ext_ketL2 fun y ↦ ?_
  ext x
  rw [LGT.ProductVacuum.star_ketL2_apply, finiteRep_ketL2_apply, finiteRep_ketL2_apply, h]

end Finite

end ManyBody
