/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.TensorSystem
import LGTLean.Realization.FinsuppOperator
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.GroupTheory.Perm.Basic

/-!
# Controlled permutations of the product basis

On the tensor product of matter spaces `XM v →₀ 𝕜` at the vertices and link spaces `XL e →₀ 𝕜`
on the links, the product basis states `|m⟩ ⊗ |l⟩` are labelled by configurations `(m, l)`. A
permutation of the configurations moves the product basis states and is a linear equivalence
that preserves the `ℓ²` pairing in which the product basis is orthonormal: a unitary. Conjugating
an operator that is diagonal in the product basis by it permutes its diagonal.

Two kinds of such permutations remove degrees of freedom from a gauge theory, by solving the
Gauss law for them; both are controlled operations, one kind of degree of freedom being moved by
an amount that the other one determines.

* **Removal of the matter** (Zohar and Cirac, arXiv:1905.00652v2, lines 198–258). Unitaries
  `u(x)` acting on the matter of the vertex `x` by a permutation `τ_x` of its basis are raised
  to a power `k_x(l)` fixed by the links, typically the divergence `D(x)` of the electric field:
  `𝒰 = Π_x 𝒰(x)`, `𝒰(x) = u(x)^{D(x)}` (`Uxdef`, `Udef`). The factors `𝒰(x)` commute (the
  hypothesis `ucomm` holds since `u(x)` acts on the vertex `x` alone). If
  `u(x)^{q} |q⟩ = |0⟩` (`udef0`), then on a configuration satisfying the Gauss law
  `k_x(l) = q_x(m)` the matter goes to a fixed configuration `|0⟩` (`Utrans`). Operators that
  are functions of the links are unchanged, and if `u(x)` lowers the charge by one (`udef`), the
  charge `Q(x)` goes to `Q(x) + k_x` (`Qtrans`).
* **Removal of the gauge field** in one space dimension (arXiv:1905.00652v2, lines 184–190): with
  flux in an additive group `F`, every link flux `l_e` is shifted by an amount `q_e(m)` fixed by
  the matter. A configuration with `l = q(m)` goes to the configuration with zero flux, a function
  `f(l_e)` of the flux goes to `f(l_e + q_e(m))`, and functions of the matter are unchanged.

**Local fix (the transformed Gauss law, line 257):** the source concludes from `Qtrans` and
`𝒰 D 𝒰† = D` that `𝒰 (D - Q) 𝒰† = 0`, a trivial Gauss law. The two identities give
`𝒰 (D - Q) 𝒰† = -Q` (`LGT.conj_controlledMatter_charge`): the transformed states satisfy
`Q |ψ̃⟩ = 0`, which is the statement that the matter is removed, and the gauge field is left with
no constraint. See `docs/paper-gaps/zc19_gauge_removal_direction.tex`.

## Main definitions

* `LGT.tensorPerm` — the linear equivalence moving the product basis along a permutation.
* `LGT.tensorDiag` — the operator diagonal in the product basis with a given diagonal.
* `LGT.tensorPairing` — the `ℓ²` pairing in which the product basis is orthonormal.
* `LGT.controlledMatterPerm` — the permutation `(m, l) ↦ ((τ_x ^ k_x(l)) (m_x), l)`.
* `LGT.controlledLinkPerm` — the permutation `(m, l) ↦ (m, l - q(m))`.

## Main results

* `LGT.tensorPairing_tensorPerm`, `LGT.tensorPairing_tensorPerm_left` — `tensorPerm σ` is
  unitary, with adjoint `tensorPerm σ⁻¹`.
* `LGT.conj_tensorPerm_tensorDiag` — conjugation of a diagonal operator.
* `LGT.controlledMatterPerm_add` — `𝒰` is the product of the commuting factors `𝒰(x)`.
* `LGT.controlledMatterPerm_apply_of_gaussLaw` — `Utrans`.
* `LGT.conj_controlledMatter_linkDiag`, `LGT.conj_controlledMatter_charge` — operators of the
  links are unchanged; `Qtrans`.
* `LGT.controlledLinkPerm_apply_self`, `LGT.conj_controlledLink_linkDiag` — the removal of the
  gauge field and the transformation of the electric field.
-/

open scoped TensorProduct

noncomputable section

namespace LGT

variable {𝕜 : Type*} [CommRing 𝕜] {V E : Type*} [Finite V] [Finite E] {XM : V → Type*}
  {XL : E → Type*}

/-! ### Permutations of the product basis -/

variable (𝕜 XM XL) in
/-- The state space: the tensor product of the matter spaces and the link spaces. -/
abbrev TensorState : Type _ :=
  (⨂[𝕜] v, (XM v →₀ 𝕜)) ⊗[𝕜] (⨂[𝕜] e, (XL e →₀ 𝕜))

variable (XM XL) in
/-- The configurations labelling the product basis states. -/
abbrev TensorConfig : Type _ :=
  (∀ v, XM v) × (∀ e, XL e)

variable (𝕜) in
/-- **The permutation of the product basis** along a permutation `σ` of the configurations:
`|m⟩ ⊗ |l⟩ ↦ |σ(m, l)⟩`. -/
def tensorPerm (σ : Equiv.Perm (TensorConfig XM XL)) :
    TensorState 𝕜 XM XL ≃ₗ[𝕜] TensorState 𝕜 XM XL :=
  ((tensorBasisBasis 𝕜 XM XL).repr ≪≫ₗ Finsupp.domLCongr σ) ≪≫ₗ
    (tensorBasisBasis 𝕜 XM XL).repr.symm

theorem tensorBasisBasis_repr_tensorPerm (σ : Equiv.Perm (TensorConfig XM XL))
    (ψ : TensorState 𝕜 XM XL) :
    (tensorBasisBasis 𝕜 XM XL).repr (tensorPerm 𝕜 σ ψ) =
      Finsupp.equivMapDomain σ ((tensorBasisBasis 𝕜 XM XL).repr ψ) := by
  simp only [tensorPerm, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    Finsupp.domLCongr_apply]
  rfl

@[simp]
theorem tensorPerm_tensorBasis (σ : Equiv.Perm (TensorConfig XM XL)) (m : ∀ v, XM v)
    (l : ∀ e, XL e) :
    tensorPerm 𝕜 σ (tensorBasis 𝕜 m l) = tensorBasis 𝕜 (σ (m, l)).1 (σ (m, l)).2 := by
  rw [← tensorBasisBasis_apply (m, l), ← tensorBasisBasis_apply]
  simp only [tensorPerm, LinearEquiv.trans_apply, Module.Basis.repr_self,
    Finsupp.domLCongr_single, Module.Basis.repr_symm_single_one]

/-- The inverse of a permutation of the product basis is the inverse permutation. -/
theorem tensorPerm_symm (σ : Equiv.Perm (TensorConfig XM XL)) :
    (tensorPerm 𝕜 σ).symm = tensorPerm 𝕜 σ⁻¹ :=
  (tensorBasisBasis 𝕜 XM XL).ext' fun p ↦ by
    rw [LinearEquiv.symm_apply_eq, tensorBasisBasis_apply, tensorPerm_tensorBasis,
      tensorPerm_tensorBasis, Prod.mk.eta, Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- The permutation of the product basis is multiplicative. -/
theorem tensorPerm_mul (σ τ : Equiv.Perm (TensorConfig XM XL)) :
    tensorPerm 𝕜 (σ * τ) = (tensorPerm 𝕜 τ).trans (tensorPerm 𝕜 σ) :=
  (tensorBasisBasis 𝕜 XM XL).ext' fun p ↦ by
    simp only [tensorBasisBasis_apply, tensorPerm_tensorBasis, LinearEquiv.trans_apply,
      Equiv.Perm.mul_apply, Prod.mk.eta]

@[simp]
theorem tensorPerm_one :
    tensorPerm 𝕜 (1 : Equiv.Perm (TensorConfig XM XL)) = LinearEquiv.refl _ _ :=
  (tensorBasisBasis 𝕜 XM XL).ext' fun p ↦ by
    simp only [tensorBasisBasis_apply, tensorPerm_tensorBasis, Equiv.Perm.one_apply,
      LinearEquiv.refl_apply]

section Pairing

variable [StarRing 𝕜]

variable (𝕜) in
/-- **The `ℓ²` pairing** `⟨φ, ψ⟩ = Σ_{(m, l)} star φ(m, l) ψ(m, l)` of the coordinates in the
product basis: the product basis is orthonormal for it. -/
def tensorPairing (φ ψ : TensorState 𝕜 XM XL) : 𝕜 :=
  ((tensorBasisBasis 𝕜 XM XL).repr ψ).sum fun p c ↦
    star ((tensorBasisBasis 𝕜 XM XL).repr φ p) * c

/-- **A permutation of the product basis is unitary**: it preserves the `ℓ²` pairing. -/
theorem tensorPairing_tensorPerm (σ : Equiv.Perm (TensorConfig XM XL))
    (φ ψ : TensorState 𝕜 XM XL) :
    tensorPairing 𝕜 (tensorPerm 𝕜 σ φ) (tensorPerm 𝕜 σ ψ) = tensorPairing 𝕜 φ ψ := by
  simp only [tensorPairing, tensorBasisBasis_repr_tensorPerm]
  rw [Finsupp.sum_equivMapDomain]
  simp [Finsupp.equivMapDomain_apply]

/-- **The adjoint of a permutation of the product basis is its inverse**:
`⟨σ φ, ψ⟩ = ⟨φ, σ⁻¹ ψ⟩`. -/
theorem tensorPairing_tensorPerm_left (σ : Equiv.Perm (TensorConfig XM XL))
    (φ ψ : TensorState 𝕜 XM XL) :
    tensorPairing 𝕜 (tensorPerm 𝕜 σ φ) ψ = tensorPairing 𝕜 φ (tensorPerm 𝕜 σ⁻¹ ψ) := by
  conv_lhs => rw [← tensorPairing_tensorPerm σ⁻¹]
  rw [← LinearEquiv.trans_apply, ← tensorPerm_mul, inv_mul_cancel, tensorPerm_one,
    LinearEquiv.refl_apply]

end Pairing

/-! ### Diagonal operators -/

variable (𝕜) in
/-- **The operator diagonal in the product basis** with diagonal `f`:
`|m⟩ ⊗ |l⟩ ↦ f(m, l) |m⟩ ⊗ |l⟩`. -/
def tensorDiag (f : TensorConfig XM XL → 𝕜) : Module.End 𝕜 (TensorState 𝕜 XM XL) :=
  (tensorBasisBasis 𝕜 XM XL).repr.symm.conj (diagEnd f)

@[simp]
theorem tensorDiag_tensorBasis (f : TensorConfig XM XL → 𝕜) (m : ∀ v, XM v) (l : ∀ e, XL e) :
    tensorDiag 𝕜 f (tensorBasis 𝕜 m l) = f (m, l) • tensorBasis 𝕜 m l := by
  rw [← tensorBasisBasis_apply (m, l)]
  simp only [tensorDiag, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_symm, Module.Basis.repr_self, diagEnd_single, mul_one,
    Module.Basis.repr_symm_single]

/-- An operator that multiplies every product basis state by a scalar is diagonal. -/
theorem eq_tensorDiag_of_tensorBasis (O : Module.End 𝕜 (TensorState 𝕜 XM XL))
    (f : TensorConfig XM XL → 𝕜)
    (h : ∀ m l, O (tensorBasis 𝕜 m l) = f (m, l) • tensorBasis 𝕜 m l) : O = tensorDiag 𝕜 f :=
  (tensorBasisBasis 𝕜 XM XL).ext fun p ↦ by
    rw [tensorBasisBasis_apply, h, tensorDiag_tensorBasis]

/-- **Conjugation of a diagonal operator by a permutation of the product basis**:
`σ f σ⁻¹ = f ∘ σ⁻¹`. -/
theorem conj_tensorPerm_tensorDiag (σ : Equiv.Perm (TensorConfig XM XL))
    (f : TensorConfig XM XL → 𝕜) :
    (tensorPerm 𝕜 σ).conj (tensorDiag 𝕜 f) = tensorDiag 𝕜 (f ∘ σ.symm) :=
  eq_tensorDiag_of_tensorBasis _ _ fun m l ↦ by
    have h : σ (σ.symm (m, l)) = (m, l) := σ.apply_symm_apply _
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,
      tensorPerm_symm, LinearEquiv.coe_toLinearMap, tensorPerm_tensorBasis, Equiv.Perm.inv_def,
      tensorDiag_tensorBasis, map_smul, tensorPerm_tensorBasis, Prod.mk.eta, h,
      Function.comp_apply]

/-! ### Removal of the matter -/

variable (XL) in
/-- **The removal of the matter** as a permutation of the configurations: at every vertex `x`
the matter configuration is moved by the `k_x(l)`-th power of the permutation `τ_x`, with `k_x`
a function of the links. On the product basis this is `𝒰 = Π_x u(x)^{k_x}`, with `u(x)` the
operator moving the basis of the matter at `x` along `τ_x`. Source: arXiv:1905.00652v2, `Uxdef`
and `Udef`, lines 235–243. -/
def controlledMatterPerm (τ : ∀ v, Equiv.Perm (XM v)) (k : V → (∀ e, XL e) → ℤ) :
    Equiv.Perm (TensorConfig XM XL) where
  toFun p := (fun v ↦ (τ v ^ k v p.2) (p.1 v), p.2)
  invFun p := (fun v ↦ (τ v ^ (-k v p.2)) (p.1 v), p.2)
  left_inv p := by
    ext v
    · simp only [zpow_neg, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    · rfl
  right_inv p := by
    ext v
    · simp only [zpow_neg, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    · rfl

omit [Finite V] [Finite E] in
@[simp]
theorem controlledMatterPerm_apply (τ : ∀ v, Equiv.Perm (XM v)) (k : V → (∀ e, XL e) → ℤ)
    (p : TensorConfig XM XL) :
    controlledMatterPerm XL τ k p = (fun v ↦ (τ v ^ k v p.2) (p.1 v), p.2) :=
  rfl

omit [Finite V] [Finite E] in
@[simp]
theorem controlledMatterPerm_symm_apply (τ : ∀ v, Equiv.Perm (XM v)) (k : V → (∀ e, XL e) → ℤ)
    (p : TensorConfig XM XL) :
    (controlledMatterPerm XL τ k).symm p = (fun v ↦ (τ v ^ (-k v p.2)) (p.1 v), p.2) :=
  rfl

omit [Finite V] [Finite E] in
/-- **The factors `𝒰(x)` commute and multiply**: the removal for the controls `k + k'` is the
product of the removals for `k` and for `k'`. In particular `𝒰` is the product of the factors
`𝒰(x) = u(x)^{k_x}` of the controls `Pi.single x (k x)`, in any order (`ucomm`). -/
theorem controlledMatterPerm_add (τ : ∀ v, Equiv.Perm (XM v)) (k k' : V → (∀ e, XL e) → ℤ) :
    controlledMatterPerm XL τ (k + k') =
      controlledMatterPerm XL τ k * controlledMatterPerm XL τ k' := by
  ext p
  · simp [zpow_add]
  · rfl

omit [Finite V] [Finite E] in
/-- The factors of the removal of the matter commute (`ucomm`). -/
theorem commute_controlledMatterPerm (τ : ∀ v, Equiv.Perm (XM v))
    (k k' : V → (∀ e, XL e) → ℤ) :
    Commute (controlledMatterPerm XL τ k) (controlledMatterPerm XL τ k') := by
  rw [Commute, SemiconjBy, ← controlledMatterPerm_add, ← controlledMatterPerm_add, add_comm]

omit [Finite V] [Finite E] in
/-- **The removal of the matter on the Gauss-law configurations** (`Utrans`): if
`u(x)^{q} |q⟩ = |0⟩` for every matter state of the vertex `x` with charge `q = n_x`
(`udef0`), a configuration satisfying the Gauss law `k_x(l) = n_x(m_x)` at every vertex goes to
the configuration with the matter in the state `0` and the same links.
Source: arXiv:1905.00652v2, `udef0`, `Utrans`, lines 200–244. -/
theorem controlledMatterPerm_apply_of_gaussLaw (τ : ∀ v, Equiv.Perm (XM v))
    (k : V → (∀ e, XL e) → ℤ) (n : ∀ v, XM v → ℤ) (m₀ : ∀ v, XM v)
    (hu : ∀ v x, (τ v ^ n v x) x = m₀ v) (m : ∀ v, XM v) (l : ∀ e, XL e)
    (hG : ∀ v, k v l = n v (m v)) :
    controlledMatterPerm XL τ k (m, l) = (m₀, l) := by
  ext v
  · simp [hG, hu]
  · rfl

/-- **Functions of the links are unchanged** by the removal of the matter; in particular the
divergence `D(x)` of the electric field, `𝒰 D(x) 𝒰† = D(x)`.
Source: arXiv:1905.00652v2, lines 251–257. -/
theorem conj_controlledMatter_linkDiag (τ : ∀ v, Equiv.Perm (XM v))
    (k : V → (∀ e, XL e) → ℤ) (f : (∀ e, XL e) → 𝕜) :
    (tensorPerm 𝕜 (controlledMatterPerm XL τ k)).conj (tensorDiag 𝕜 fun p ↦ f p.2) =
      tensorDiag 𝕜 fun p ↦ f p.2 := by
  rw [conj_tensorPerm_tensorDiag]
  rfl

/-- A lowering permutation lowers the charge by the power: `Q(τ^j x) = Q(x) - j`. -/
theorem charge_zpow_apply {X : Type*} (τ : Equiv.Perm X) (Q : X → ℤ)
    (hQ : ∀ x, Q (τ x) = Q x - 1) (j : ℤ) (x : X) : Q ((τ ^ j) x) = Q x - j := by
  induction j using Int.induction_on generalizing x with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hQ]
    ring
  | pred i ih =>
    have h := hQ ((τ ^ (-(i : ℤ) - 1)) x)
    rw [← Equiv.Perm.mul_apply, ← zpow_one_add, show 1 + (-(i : ℤ) - 1) = -i by ring, ih] at h
    omega

/-- **The transformation of the charge** (`Qtrans`): if `u(x)` lowers the charge `Q(x)` by one
(`udef`), the removal of the matter sends `Q(x)` to `Q(x) + k_x`. With `k_x = D(x)` the Gauss
law `D(x) - Q(x)` goes to `-Q(x)`, so that the transformed states have no charge.
Source: arXiv:1905.00652v2, `udef`, `Qtrans`, lines 247–257. -/
theorem conj_controlledMatter_charge (τ : ∀ v, Equiv.Perm (XM v)) (k : V → (∀ e, XL e) → ℤ)
    (Q : ∀ v, XM v → ℤ) (hQ : ∀ v x, Q v (τ v x) = Q v x - 1) (x : V) :
    (tensorPerm 𝕜 (controlledMatterPerm XL τ k)).conj
        (tensorDiag 𝕜 fun p ↦ (Q x (p.1 x) : 𝕜)) =
      tensorDiag 𝕜 fun p ↦ ((Q x (p.1 x) + k x p.2 : ℤ) : 𝕜) := by
  rw [conj_tensorPerm_tensorDiag]
  congr 1
  funext p
  simp only [Function.comp_apply, controlledMatterPerm_symm_apply,
    charge_zpow_apply (τ x) (Q x) (hQ x), sub_neg_eq_add]

/-- The power of an involution is the involution or the identity, by the parity of the
exponent. -/
theorem zpow_apply_of_involutive {X : Type*} (τ : Equiv.Perm X) (hτ : ∀ x, τ (τ x) = x)
    (j : ℤ) (x : X) : (τ ^ j) x = if Even j then x else τ x := by
  have h2 : τ ^ (2 : ℤ) = 1 := by
    ext y
    rw [zpow_two, Equiv.Perm.mul_apply, hτ, Equiv.Perm.one_apply]
  rcases Int.even_or_odd' j with ⟨i, rfl | rfl⟩
  · simp [zpow_mul, h2]
  · rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one,
      ite_eq_right_of_eq_false _ _ (eq_false (Int.not_even_iff_odd.mpr (odd_two_mul_add_one i)))]

/-! ### Removal of the gauge field -/

variable {F : Type*} [AddCommGroup F]

variable (XM) in
/-- **The removal of the gauge field** as a permutation of the configurations: the flux of
every link `e`, in an additive group `F`, is lowered by an amount `q_e(m)` fixed by the matter.
Source: arXiv:1905.00652v2, lines 184–190, with the sign of the exponent such that the Gauss-law
configurations go to zero flux (`Wtrans`). -/
def controlledLinkPerm (q : E → (∀ v, XM v) → F) :
    Equiv.Perm (TensorConfig XM fun _ : E ↦ F) where
  toFun p := (p.1, fun e ↦ p.2 e - q e p.1)
  invFun p := (p.1, fun e ↦ p.2 e + q e p.1)
  left_inv p := by
    ext e
    · rfl
    · simp
  right_inv p := by
    ext e
    · rfl
    · simp

omit [Finite V] [Finite E] in
@[simp]
theorem controlledLinkPerm_apply (q : E → (∀ v, XM v) → F) (p : TensorConfig XM fun _ : E ↦ F) :
    controlledLinkPerm XM q p = (p.1, fun e ↦ p.2 e - q e p.1) :=
  rfl

omit [Finite V] [Finite E] in
@[simp]
theorem controlledLinkPerm_symm_apply (q : E → (∀ v, XM v) → F)
    (p : TensorConfig XM fun _ : E ↦ F) :
    (controlledLinkPerm XM q).symm p = (p.1, fun e ↦ p.2 e + q e p.1) :=
  rfl

omit [Finite V] [Finite E] in
/-- **The removal of the gauge field on the Gauss-law configurations** (`Wtrans`): the
configuration in which every flux is the one `q(m)` fixed by the matter goes to zero flux. -/
theorem controlledLinkPerm_apply_self (q : E → (∀ v, XM v) → F) (m : ∀ v, XM v) :
    controlledLinkPerm XM q (m, fun e ↦ q e m) = (m, 0) := by
  ext e
  · rfl
  · simp

/-- **The transformation of the electric field**: a function `f(l)` of the fluxes goes to
`f(l + q(m))`. Source: arXiv:1905.00652v2, lines 187–190. -/
theorem conj_controlledLink_linkDiag (q : E → (∀ v, XM v) → F) (f : (E → F) → 𝕜) :
    (tensorPerm 𝕜 (controlledLinkPerm XM q)).conj (tensorDiag 𝕜 fun p ↦ f p.2) =
      tensorDiag 𝕜 fun p ↦ f fun e ↦ p.2 e + q e p.1 := by
  rw [conj_tensorPerm_tensorDiag]
  rfl

/-- The inverse transformation of the electric field: `f(l)` goes to `f(l - q(m))`. -/
theorem conj_symm_controlledLink_linkDiag (q : E → (∀ v, XM v) → F) (f : (E → F) → 𝕜) :
    (tensorPerm 𝕜 (controlledLinkPerm XM q)).symm.conj (tensorDiag 𝕜 fun p ↦ f p.2) =
      tensorDiag 𝕜 fun p ↦ f fun e ↦ p.2 e - q e p.1 := by
  rw [tensorPerm_symm, conj_tensorPerm_tensorDiag]
  rfl

/-- **Functions of the matter are unchanged** by the removal of the gauge field. -/
theorem conj_controlledLink_matterDiag (q : E → (∀ v, XM v) → F) (f : (∀ v, XM v) → 𝕜) :
    (tensorPerm 𝕜 (controlledLinkPerm XM q)).conj (tensorDiag 𝕜 fun p ↦ f p.1) =
      tensorDiag 𝕜 fun p ↦ f p.1 := by
  rw [conj_tensorPerm_tensorDiag]
  rfl

end LGT
