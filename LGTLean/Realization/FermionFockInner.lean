/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BasisInner
import LGTLean.Realization.FermionFockBasis

/-!
# The inner product of the Fock space

The Fock space `Λ(ℂⁿ)` of `LGT.FermionFock` has the inner product `ManyBody.basisInner` in which
its occupation basis is orthonormal. In this inner product `c†_a` is the adjoint of `c_a`, and the
vacuum `1` is a unit vector annihilated by every `c_a`, so inner products of states created from the
vacuum follow from the canonical anticommutation relations, which are stated here for operators
applied to a vector.

Unlike `LGT.FermionFock.hilbertCAR`, which transports the modes to `ℓ²(2ⁿ × κ)`, the statements
here are about the exterior algebra itself. This file mentions no gauge theory; it belongs in
QICLean, together with `LGT.FermionFock`.

Source: the occupation basis of fermions with colours, arXiv:1607.08121, lines 180–205.

## Main results

* `ManyBody.star_basisInner` — the inner product is Hermitian.
* `LGT.FermionFock.inner_cdag`, `LGT.FermionFock.inner_c` — `c†_a` and `c_a` are adjoint.
* `LGT.FermionFock.inner_one_one`, `LGT.FermionFock.c_one` — the vacuum.
* `LGT.FermionFock.c_cdag_apply`, `LGT.FermionFock.cdag_cdag_apply`,
  `LGT.FermionFock.c_c_apply`, `LGT.FermionFock.secondQ_diagonal_cdag` — the relations on a vector.
* `LGT.FermionFock.two_smul_cdag_mul_c` — `2 c†_a c_b = δ_{ab} - [c_b, c†_a]`.
-/

open ManyBody

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M]

/-- `⟨b_i, v⟩` is the coefficient of `v` at `i`. -/
theorem basisInner_basis_left (b : Module.Basis κ ℂ M) (i : κ) (v : M) :
    basisInner b (b i) v = b.repr v i := by
  rw [basisInner_apply, b.repr_self, Finsupp.sum_single_index (by simp), star_one, one_mul]

/-- The inner product is Hermitian: `⟨u, v⟩* = ⟨v, u⟩`. -/
theorem star_basisInner (b : Module.Basis κ ℂ M) (u v : M) :
    star (basisInner b u v) = basisInner b v u := by
  classical
  rw [basisInner_eq_sum b (s := (b.repr u).support ∪ (b.repr v).support) Finset.subset_union_left,
    basisInner_eq_sum b (s := (b.repr u).support ∪ (b.repr v).support) Finset.subset_union_right,
    star_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [star_mul', star_star, mul_comm]

/-- `⟨u, b_i⟩` is the conjugate of the coefficient of `u` at `i`. -/
theorem basisInner_basis_right (b : Module.Basis κ ℂ M) (u : M) (i : κ) :
    basisInner b u (b i) = star (b.repr u i) := by
  rw [← star_basisInner, basisInner_basis_left]

end ManyBody

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- **`c†_a` is the adjoint of `c_a`**: `⟨c†_a u, v⟩ = ⟨u, c_a v⟩`. -/
theorem inner_cdag (a : n) (u v : Fock n) :
    basisInner (basis n) (cdag a u) v = basisInner (basis n) u (c a v) := by
  have h : (basisInner (basis n)).comp (cdag a) =
      LinearMap.compl₂ (basisInner (basis n)) (c a) := by
    refine (basis n).ext fun s ↦ (basis n).ext fun t ↦ ?_
    have h := basisConj_cdag_single_apply a t s
    rw [basisConj_single, basisConj_single, one_smul, one_smul] at h
    change basisInner (basis n) (cdag a (basis n s)) (basis n t) =
      basisInner (basis n) (basis n s) (c a (basis n t))
    rw [basisInner_basis_right, basisInner_basis_left, h, star_star]
  exact LinearMap.congr_fun (LinearMap.congr_fun h u) v

/-- `⟨c_a u, v⟩ = ⟨u, c†_a v⟩`. -/
theorem inner_c (a : n) (u v : Fock n) :
    basisInner (basis n) (c a u) v = basisInner (basis n) u (cdag a v) := by
  rw [← star_basisInner, ← inner_cdag, star_basisInner]

omit [Fintype n] [LinearOrder n] in
/-- The annihilation operators annihilate the vacuum. -/
@[simp]
theorem c_one (a : n) : c a (1 : Fock n) = 0 :=
  CliffordAlgebra.contractLeft_one (Q := (0 : QuadraticForm ℂ (n → ℂ))) _

/-- The vacuum is the basis state without fermions. -/
theorem basis_empty : basis n ∅ = 1 := by
  rw [basis_eq]
  simp

/-- The vacuum is a unit vector. -/
@[simp]
theorem inner_one_one : basisInner (basis n) (1 : Fock n) 1 = 1 := by
  rw [← basis_empty, basisInner_basis_left, Module.Basis.repr_self, Finsupp.single_eq_same]

omit [Fintype n] in
/-- `2 c†_a c_b = δ_{ab} - [c_b, c†_a]`. -/
theorem two_smul_cdag_mul_c (a b : n) :
    (2 : ℂ) • (cdag a * c b) =
      (if a = b then 1 else 0) - (c b * cdag a - cdag a * c b) := by
  have h := c_cdag b a
  rw [show (if a = b then (1 : Module.End ℂ (Fock n)) else 0) = if b = a then 1 else 0 by
    simp only [eq_comm], ← h, two_smul]
  abel

/-- The vacuum is orthogonal to the states with a fermion created last. -/
@[simp]
theorem inner_one_cdag (a : n) (x : Fock n) : basisInner (basis n) 1 (cdag a x) = 0 := by
  rw [← inner_c, c_one, map_zero, LinearMap.zero_apply]

/-! ### The relations on a vector -/

section Apply

variable {m : Type*} [DecidableEq m]

/-- `c_a c†_b x = δ_{ab} x - c†_b c_a x`. -/
theorem c_cdag_apply (a b : m) (x : Fock m) :
    c a (cdag b x) = (if a = b then x else 0) - cdag b (c a x) := by
  have h := LinearMap.congr_fun (c_cdag a b) x
  rw [eq_sub_iff_add_eq]
  refine Eq.trans h ?_
  split_ifs <;> rfl

/-- `c†_a c†_b x = -c†_b c†_a x`. -/
theorem cdag_cdag_apply (a b : m) (x : Fock m) : cdag a (cdag b x) = -cdag b (cdag a x) :=
  LinearMap.congr_fun (eq_neg_of_add_eq_zero_left (cdag_cdag a b)) x

theorem cdag_cdag_self_apply (a : m) (x : Fock m) : cdag a (cdag a x) = 0 :=
  LinearMap.congr_fun (cdag_mul_self a) x

omit [DecidableEq m] in
/-- `c_a c_b x = -c_b c_a x`. -/
theorem c_c_apply (a b : m) (x : Fock m) : c a (c b x) = -c b (c a x) :=
  LinearMap.congr_fun (eq_neg_of_add_eq_zero_left (c_c a b)) x

omit [DecidableEq m] in
theorem c_c_self_apply (a : m) (x : Fock m) : c a (c a x) = 0 :=
  LinearMap.congr_fun (c_mul_self a) x

variable [Fintype m]

/-- A second quantization fixes the vacuum. -/
@[simp]
theorem secondQ_apply_one (M : Matrix m m ℂ) : secondQ M (1 : Fock m) = 1 := by
  simp [secondQ_apply]

/-- `Λ(diag d) c†_a x = d_a c†_a Λ(diag d) x`. -/
theorem secondQ_diagonal_cdag (d : m → ℂ) (a : m) (x : Fock m) :
    secondQ (Matrix.diagonal d) (cdag a x) = d a • cdag a (secondQ (Matrix.diagonal d) x) := by
  refine (LinearMap.congr_fun (secondQ_mul_cdag (Matrix.diagonal d) a) x).trans ?_
  rw [Finset.sum_eq_single a (fun b _ hb ↦ by rw [Matrix.diagonal_apply_ne _ hb, zero_smul])
    (by simp), Matrix.diagonal_apply_eq]
  rfl

/-- `d_a Λ(diag d) c_a x = c_a Λ(diag d) x`. -/
theorem secondQ_diagonal_c (d : m → ℂ) (a : m) (x : Fock m) :
    d a • secondQ (Matrix.diagonal d) (c a x) = c a (secondQ (Matrix.diagonal d) x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    have h : (algebraMap ℂ (CliffordAlgebra 0) r : Fock m) = r • (1 : Fock m) :=
      Algebra.algebraMap_eq_smul_one r
    rw [h]
    simp
  | add x y hx hy => rw [map_add, map_add, smul_add, hx, hy, map_add, map_add]
  | ι_mul v x hv =>
    have h : ∀ y : Fock m, secondQ (Matrix.diagonal d) (ExteriorAlgebra.ι ℂ x * y) =
        ExteriorAlgebra.ι ℂ (Matrix.toLin' (Matrix.diagonal d) x) *
          secondQ (Matrix.diagonal d) y := fun y ↦ by
      rw [secondQ_apply, map_mul, ExteriorAlgebra.map_apply_ι]
      rfl
    change d a • secondQ (Matrix.diagonal d) (c a (ExteriorAlgebra.ι ℂ x * v)) =
      c a (secondQ (Matrix.diagonal d) (ExteriorAlgebra.ι ℂ x * v))
    rw [h, c_ι_mul, c_ι_mul, map_sub, map_smul, h, smul_sub, ← hv, mul_smul_comm, smul_smul,
      Matrix.toLin'_apply, Matrix.mulVec_diagonal]

end Apply

section Order

variable {m : Type*} [LinearOrder m]

/-- A product of two creation operators in increasing order. Used from left to right, together with
`cdag_cdag_self_apply`, this brings products of creation operators to normal form. -/
theorem cdag_cdag_of_lt {a b : m} (_ : b < a) (x : Fock m) :
    cdag a (cdag b x) = -cdag b (cdag a x) :=
  cdag_cdag_apply a b x

/-- A product of two annihilation operators in increasing order. -/
theorem c_c_of_lt {a b : m} (_ : b < a) (x : Fock m) : c a (c b x) = -c b (c a x) :=
  c_c_apply a b x

end Order

end FermionFock

end LGT

end
