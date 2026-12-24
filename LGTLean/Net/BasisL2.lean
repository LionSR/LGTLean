/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BasisAdjoint
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Square-summable states and operators given on states of finite support

Let `b` be a basis, indexed by `X`, of a complex vector space `M`. The states of a lattice gauge
theory with untruncated links are the square-summable combinations of the basis vectors; the
library defines the operators on the finite combinations `M`, where they are algebra. This file is
the passage between the two.

* `M` is a dense subspace of `ℓ²(X)` (`ManyBody.toL2`, `ManyBody.denseRange_toL2`), with the inner
  product `ManyBody.basisInner b` (`ManyBody.inner_toL2`).
* An operator `H` on `M`, unbounded in general, acts on `ψ ∈ ℓ²(X)` by
  `(H ψ)(x) = ⟨H b_x, ψ⟩` (`ManyBody.actL2`), a finite sum for every `x`. The result is a function
  on `X`; when it is square-summable, `ψ` is in the domain of the adjoint of `H` and this is the
  value of the adjoint. For a symmetric `H` and an eigenvector of its closure it is the eigenvector
  equation.
* An operator bounded on `M` extends to `ℓ²(X)` (`ManyBody.extend`), and the extension of the
  adjoint is the adjoint of the extension (`ManyBody.adjoint_extend`).

This file mentions no gauge theory and belongs in QICLean. It moves there with
`ManyBody.basisInner` (`LGTLean/Net/BasisInner.lean`).

## Main definitions

* `ManyBody.toL2`, `ManyBody.actL2`, `ManyBody.IsBoundedBy`, `ManyBody.extend`.

## Main results

* `ManyBody.inner_toL2`, `ManyBody.denseRange_toL2`.
* `ManyBody.isBoundedBy_one_of_sum`, `ManyBody.isBoundedBy_one_of_add` — if `Σ_i A_i† A_i = 1`,
  every `A_i` is a contraction.
* `ManyBody.extend_toL2`, `ManyBody.norm_extend_le`, `ManyBody.adjoint_extend`.
-/

open scoped ENNReal lp ComplexConjugate

noncomputable section

namespace ManyBody

variable {X M : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis X ℂ M)

/-- **The states of finite support as square-summable functions**: the coordinates in the
basis `b`. -/
def toL2 : M →ₗ[ℂ] ℓ²(X, ℂ) where
  toFun y := ⟨fun x ↦ b.repr y x, (memℓp_gen_iff (by norm_num)).2
    (summable_of_ne_finset_zero (s := (b.repr y).support) fun x hx ↦ by
      simp [Finsupp.notMem_support_iff.1 hx])⟩
  map_add' y z := lp.ext <| funext fun x ↦ by
    rw [lp.coeFn_add, Pi.add_apply]
    simp only [map_add, Finsupp.add_apply]
  map_smul' c y := lp.ext <| funext fun x ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply]
    simp only [map_smul, Finsupp.smul_apply, RingHom.id_apply]

@[simp]
theorem toL2_apply (y : M) (x : X) : toL2 b y x = b.repr y x :=
  rfl

/-- **The inner product of two states of finite support.** -/
theorem inner_toL2 (u v : M) : inner ℂ (toL2 b u) (toL2 b v) = basisInner b u v := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := (b.repr u).support), basisInner_eq_sum b subset_rfl]
  · exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  · intro x hx
    simp [Finsupp.notMem_support_iff.1 hx]

theorem norm_sq_toL2 (y : M) : ‖toL2 b y‖ ^ 2 = (basisInner b y y).re := by
  rw [← inner_toL2, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem toL2_basis [DecidableEq X] (x : X) : toL2 b (b x) = lp.single 2 x (1 : ℂ) := by
  refine lp.ext <| funext fun x' ↦ ?_
  rw [toL2_apply, b.repr_self, lp.single_apply, Finsupp.single_apply, Pi.single_apply]
  simp [eq_comm]

/-- The states of finite support are dense. -/
theorem denseRange_toL2 : DenseRange (toL2 b) := by
  classical
  intro ψ
  refine mem_closure_of_tendsto (lp.hasSum_single (by norm_num) ψ)
    (Filter.Eventually.of_forall fun S ↦ ⟨∑ x ∈ S, ψ x • b x, ?_⟩)
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, toL2_basis, ← lp.single_smul, smul_eq_mul, mul_one]

/-- The coordinate of a square-summable function is its inner product with the basis vector. -/
theorem inner_toL2_basis (x : X) (ψ : ℓ²(X, ℂ)) : inner ℂ (toL2 b (b x)) ψ = ψ x := by
  classical
  rw [toL2_basis, lp.inner_single_left]
  simp

/-! ### Unbounded operators -/

/-- **The action of an operator on square-summable functions**: `(H ψ)(x) = ⟨H b_x, ψ⟩`. For a
symmetric operator `H`, defined on the states of finite support, this is the action of its
adjoint; the value is a function on `X`, not square-summable in general. -/
def actL2 (H : Module.End ℂ M) (ψ : ℓ²(X, ℂ)) (x : X) : ℂ :=
  inner ℂ (toL2 b (H (b x))) ψ

theorem actL2_sum (H : Module.End ℂ M) {ι : Type*} [Fintype ι] (c : ι → ℂ) (ψ : ι → ℓ²(X, ℂ))
    (x : X) : actL2 b H (∑ i, c i • ψ i) x = ∑ i, c i * actL2 b H (ψ i) x := by
  simp only [actL2, inner_sum, inner_smul_right]

variable {b}

/-- On a state of finite support a symmetric operator acts as given. -/
theorem actL2_toL2 {H : Module.End ℂ M} (hH : IsAdjoint b H H) (y : M) (x : X) :
    actL2 b H (toL2 b y) x = b.repr (H y) x := by
  rw [actL2, inner_toL2, hH, basisInner_basis_left]

/-! ### Bounded operators -/

variable (b) in
/-- The operator `A` on the states of finite support is bounded by `c`. -/
def IsBoundedBy (A : Module.End ℂ M) (c : ℝ) : Prop :=
  ∀ y, ‖toL2 b (A y)‖ ≤ c * ‖toL2 b y‖

namespace IsBoundedBy

variable {A A' B : Module.End ℂ M} {c c' : ℝ}

theorem one : IsBoundedBy b (1 : Module.End ℂ M) 1 := fun y ↦ by simp

theorem mul (hc : 0 ≤ c) (hA : IsBoundedBy b A c) (hB : IsBoundedBy b B c') :
    IsBoundedBy b (A * B) (c * c') := fun y ↦ by
  rw [mul_assoc]
  exact (hA (B y)).trans (mul_le_mul_of_nonneg_left (hB y) hc)

theorem smul (z : ℂ) (hA : IsBoundedBy b A c) : IsBoundedBy b (z • A) (‖z‖ * c) := fun y ↦ by
  rw [LinearMap.smul_apply, map_smul, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA y) (norm_nonneg z)

theorem add (hA : IsBoundedBy b A c) (hB : IsBoundedBy b B c') : IsBoundedBy b (A + B) (c + c') :=
  fun y ↦ by
    rw [LinearMap.add_apply, map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hA y) (hB y))

theorem sum {ι : Type*} (s : Finset ι) {A : ι → Module.End ℂ M} {c : ι → ℝ}
    (h : ∀ i ∈ s, IsBoundedBy b (A i) (c i)) : IsBoundedBy b (∑ i ∈ s, A i) (∑ i ∈ s, c i) :=
  fun y ↦ by
    rw [LinearMap.sum_apply, map_sum, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ h i hi y)

/-- The adjoint of a bounded operator is bounded by the same constant. -/
theorem adjoint (hc : 0 ≤ c) (hA : IsBoundedBy b A c) (h : IsAdjoint b A A') :
    IsBoundedBy b A' c := fun y ↦ by
  rcases (norm_nonneg (toL2 b (A' y))).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  have h1 : ‖toL2 b (A' y)‖ ^ 2 ≤ ‖toL2 b (A' y)‖ * (c * ‖toL2 b y‖) := by
    rw [norm_sq_toL2, ← h, ← inner_toL2]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    calc ‖toL2 b (A (A' y))‖ * ‖toL2 b y‖ ≤ c * ‖toL2 b (A' y)‖ * ‖toL2 b y‖ :=
          mul_le_mul_of_nonneg_right (hA _) (norm_nonneg _)
      _ = _ := by ring
  rw [sq] at h1
  exact le_of_mul_le_mul_left h1 h0

end IsBoundedBy

/-- **Contractions from a sum**: if `Σ_i A_i† A_i = 1`, then `Σ_i ‖A_i y‖² = ‖y‖²`, so that every
`A_i` is a contraction. The columns of a unitary matrix of operators are of this form. -/
theorem isBoundedBy_one_of_sum {ι : Type*} [Fintype ι] {A A' : ι → Module.End ℂ M}
    (h : ∀ i, IsAdjoint b (A i) (A' i)) (h1 : ∑ i, A' i * A i = 1) (i : ι) :
    IsBoundedBy b (A i) 1 := fun y ↦ by
  rw [one_mul]
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  have hs : ∑ i, ‖toL2 b (A i y)‖ ^ 2 = ‖toL2 b y‖ ^ 2 := by
    have := congrArg (fun T : Module.End ℂ M ↦ (basisInner b y (T y)).re) h1
    simp only [LinearMap.sum_apply, map_sum, Complex.re_sum, Module.End.mul_apply,
      Module.End.one_apply] at this
    rw [norm_sq_toL2, ← this]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [norm_sq_toL2, h]
  rw [← hs]
  exact Finset.single_le_sum (f := fun i ↦ ‖toL2 b (A i y)‖ ^ 2) (fun i _ ↦ by positivity)
    (Finset.mem_univ i)

/-- **Contractions from a pair**: if `A† A + B† B = 1`, then `A` is a contraction. The two operators
of a fermionic mode are of this form. -/
theorem isBoundedBy_one_of_add {A A' B B' : Module.End ℂ M} (hA : IsAdjoint b A A')
    (hB : IsAdjoint b B B') (h1 : A' * A + B' * B = 1) : IsBoundedBy b A 1 :=
  isBoundedBy_one_of_sum (A := ![A, B]) (A' := ![A', B'])
    (fun i ↦ by fin_cases i <;> [exact hA; exact hB]) (by simpa [Fin.sum_univ_two] using h1) 0

variable (b) in
/-- **The extension of a bounded operator to the square-summable functions.** -/
def extend (A : Module.End ℂ M) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  ((toL2 b).comp A).extendOfNorm (toL2 b)

theorem extend_toL2 {A : Module.End ℂ M} {c : ℝ} (h : IsBoundedBy b A c) (y : M) :
    extend b A (toL2 b y) = toL2 b (A y) :=
  LinearMap.extendOfNorm_eq (f := (toL2 b).comp A) (denseRange_toL2 b) ⟨c, h⟩ y

theorem norm_extend_le {A : Module.End ℂ M} {c : ℝ} (hc : 0 ≤ c) (h : IsBoundedBy b A c) :
    ‖extend b A‖ ≤ c :=
  LinearMap.opNorm_extendOfNorm_le (denseRange_toL2 b) hc h

/-- **The extension of the adjoint is the adjoint of the extension.** -/
theorem adjoint_extend {A A' : Module.End ℂ M} {c : ℝ} (hc : 0 ≤ c) (hA : IsBoundedBy b A c)
    (h : IsAdjoint b A A') : ContinuousLinearMap.adjoint (extend b A) = extend b A' := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ψ χ ↦ ?_
  refine (denseRange_toL2 b).induction_on₂
    (p := fun ψ χ ↦ inner ℂ (extend b A' ψ) χ = inner ℂ ψ (extend b A χ))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun u v ↦ ?_) ψ χ
  rw [extend_toL2 (hA.adjoint hc h), extend_toL2 hA, inner_toL2, inner_toL2, h.symm]

end ManyBody
