/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Adjoint
import LGTLean.Realization.FermionFockModes

/-!
# The inner product of the fermionic Fock space

The Fock space `Λ(ℂⁿ)` of fermions with modes `n` carries the inner product in which the
occupation basis `|s⟩ = c†_{a₁} ⋯ c†_{a_k} |Ω⟩`, `a₁ < ⋯ < a_k`, is orthonormal. For it the
creation operator `c†_a` is the adjoint of the annihilation operator `c_a`, and the second
quantization `Λ(M†)` the adjoint of `Λ(M)`.

The occupation basis depends on a linear order of the modes, but the inner product does not: a
sesquilinear form with `⟨Ω, Ω⟩ = 1` for which `c†_a` and `c_a` are adjoint to one another is
unique (`LGT.FermionFock.eq_fockInner`), because the Fock space is generated from the vacuum by the
creation operators. The inner product is therefore defined for any finite set of modes, such as
the disjoint union `m ⊕ k` of two sets, and agrees with `ManyBody.basisInner` of the occupation
basis of every linear order (`LGT.FermionFock.fockInner_eq_basisInner`).

The inner product is conjugate-linear in the first argument. The corresponding
`InnerProductSpace` instance is scoped, in `LGTLean/Realization/FermionFockHilbert.lean`.

Sources: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, lines 410–418 (`ψ†_m` is the adjoint
of `ψ_m`); the expectation values in the covariance matrices of Zohar, Burrello, Wahl and Cirac,
arXiv:1507.08837, `U1PEPS.tex`, lines 1884–1898, and Zohar and Cirac, arXiv:1710.11013, `MC.tex`,
lines 428–432, are those of this inner product.

## Main definitions

* `LGT.FermionFock.fockInner` — the inner product of `Λ(ℂⁿ)`.

## Main results

* `LGT.FermionFock.fockInner_cdag_left`, `LGT.FermionFock.fockInner_c_left` — `c†_a` and `c_a` are
  adjoint to one another.
* `LGT.FermionFock.eq_fockInner` — the inner product is determined by this and `⟨Ω, Ω⟩ = 1`.
* `LGT.FermionFock.fockInner_eq_basisInner` — the occupation basis is orthonormal.
* `LGT.FermionFock.fockInner_self_nonneg`, `LGT.FermionFock.fockInner_self_eq_zero_iff` — positive
  definiteness.
* `LGT.FermionFock.inner_cdag`, `LGT.FermionFock.inner_c` — the adjoints in the form
  `ManyBody.basisInner` of the occupation basis.
* `LGT.FermionFock.cdag_cdag_apply`, `LGT.FermionFock.c_c_apply`,
  `LGT.FermionFock.secondQ_diagonal_cdag` — the relations on a vector.
* `LGT.FermionFock.fockInner_secondQ_left` — `Λ(M)† = Λ(M†)`.
* `LGT.FermionFock.fockInner_secondQ_secondQ` — `Λ(U)` is unitary for unitary `U`.
-/

open CliffordAlgebra Matrix
open scoped ComplexOrder

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n]

/-! ### Definition -/

variable (n) in
/-- A linear order on a finite set of modes, used only in the definition of the inner product. -/
@[instance_reducible]
def modeOrder : LinearOrder n :=
  LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective

variable (n) in
/-- **The inner product of the Fock space** `Λ(ℂⁿ)`, in which the occupation basis is
orthonormal. It does not depend on the linear order of the modes by which the occupation basis is
defined; see `LGT.FermionFock.fockInner_eq_basisInner`. -/
def fockInner : Fock n →ₗ⋆[ℂ] Fock n →ₗ[ℂ] ℂ :=
  letI := modeOrder n
  ManyBody.basisInner (basis n)

section Order

variable [LinearOrder n]

/-- The matrix element of an operator in the occupation basis. -/
private theorem basisInner_apply_basis (K : Module.End ℂ (Fock n)) (s t : Finset n) :
    ManyBody.basisInner (basis n) (basis n s) (K (basis n t)) =
      basisConj n K (Finsupp.single t 1) s := by
  rw [ManyBody.basisInner_apply, Module.Basis.repr_self, Finsupp.sum_single_index (by simp),
    basisConj_single, one_smul, star_one, one_mul]

private theorem basisInner_cdag (a : n) (u v : Fock n) :
    ManyBody.basisInner (basis n) (cdag a u) v = ManyBody.basisInner (basis n) u (c a v) := by
  have h : (ManyBody.basisInner (basis n)).comp (cdag a) =
      (ManyBody.basisInner (basis n)).compl₂ (c a) := by
    refine (basis n).ext fun s ↦ (basis n).ext fun t ↦ ?_
    change ManyBody.basisInner (basis n) (cdag a (basis n s)) (basis n t) =
      ManyBody.basisInner (basis n) (basis n s) (c a (basis n t))
    rw [← ManyBody.star_basisInner, basisInner_apply_basis, basisInner_apply_basis,
      basisConj_cdag_single_apply, star_star]
  exact LinearMap.congr_fun (LinearMap.congr_fun h u) v

end Order

/-- The occupation basis vector of the empty set is the vacuum. -/
theorem basis_empty [LinearOrder n] : basis n ∅ = 1 := by
  rw [basis_eq]
  rfl

/-! ### Hermitian symmetry, positivity and the adjoints of the modes -/

theorem star_fockInner (u v : Fock n) : star (fockInner n u v) = fockInner n v u :=
  letI := modeOrder n
  ManyBody.star_basisInner u v

theorem fockInner_self_nonneg (u : Fock n) : 0 ≤ fockInner n u u :=
  letI := modeOrder n
  ManyBody.basisInner_self_nonneg _ u

/-- **The inner product is positive definite.** -/
theorem fockInner_self_eq_zero_iff {u : Fock n} : fockInner n u u = 0 ↔ u = 0 :=
  letI := modeOrder n
  ManyBody.basisInner_self_eq_zero_iff _

theorem fockInner_self_ne_zero {u : Fock n} (hu : u ≠ 0) : fockInner n u u ≠ 0 :=
  fun h ↦ hu (fockInner_self_eq_zero_iff.mp h)

/-- `⟨Ω, Ω⟩ = 1`. -/
@[simp]
theorem fockInner_one_one : fockInner n 1 1 = 1 := by
  let := modeOrder n
  have h := ManyBody.basisInner_basis (basis n) ∅ ∅
  rwa [basis_empty, ite_eq_left rfl] at h

/-- A vector orthogonal to every vector is zero. -/
theorem eq_zero_of_forall_fockInner {v : Fock n} (h : ∀ u, fockInner n u v = 0) : v = 0 :=
  fockInner_self_eq_zero_iff.mp (h v)

/-- Vectors with the same inner products are equal. -/
theorem ext_fockInner {v w : Fock n} (h : ∀ u, fockInner n u v = fockInner n u w) : v = w :=
  sub_eq_zero.mp (eq_zero_of_forall_fockInner fun u ↦ by rw [map_sub, h, sub_self])

section Adjoint

variable [DecidableEq n]

/-- **The creation operator is the adjoint of the annihilation operator**:
`⟨c†_a u, v⟩ = ⟨u, c_a v⟩`. -/
theorem fockInner_cdag_left (a : n) (u v : Fock n) :
    fockInner n (cdag a u) v = fockInner n u (c a v) := by
  let := modeOrder n
  have h := basisInner_cdag a u v
  convert h <;> rfl

/-- `⟨c_a u, v⟩ = ⟨u, c†_a v⟩`. -/
theorem fockInner_c_left (a : n) (u v : Fock n) :
    fockInner n (c a u) v = fockInner n u (cdag a v) := by
  rw [← star_fockInner v, ← star_fockInner (cdag a v), fockInner_cdag_left]

omit [Fintype n] [DecidableEq n] in
/-- `c_a |Ω⟩ = 0`. -/
@[simp]
theorem c_one (a : n) : c a (1 : Fock n) = 0 :=
  contractLeft_one (Q := 0) _

omit [Fintype n] in
/-- **Induction from the vacuum by creation operators.** -/
theorem cdag_induction [Finite n] {P : Fock n → Prop} (h1 : P 1)
    (hadd : ∀ x y, P x → P y → P (x + y)) (hsmul : ∀ (r : ℂ) x, P x → P (r • x))
    (hcdag : ∀ a x, P x → P (cdag a x)) (x : Fock n) :
    P x := by
  have := Fintype.ofFinite n
  have h0 : P 0 := by simpa using hsmul 0 1 h1
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact hsmul r 1 h1
  | add x y hx hy => exact hadd x y hx hy
  | ι_mul x m hx =>
    change P (ExteriorAlgebra.ι ℂ m * x)
    rw [ι_mul_eq_sum_cdag]
    exact Finset.sum_induction _ P hadd h0 fun a _ ↦ hsmul _ _ (hcdag a x hx)

/-- **Uniqueness of the inner product**: a sesquilinear form with `⟨Ω, Ω⟩ = 1` for which `c†_a`
and `c_a` are adjoint to one another is the inner product of the Fock space. -/
theorem eq_fockInner {B : Fock n →ₗ⋆[ℂ] Fock n →ₗ[ℂ] ℂ} (h1 : B 1 1 = 1)
    (hcdag : ∀ a u v, B (cdag a u) v = B u (c a v))
    (hc : ∀ a u v, B (c a u) v = B u (cdag a v)) : B = fockInner n := by
  refine LinearMap.ext fun u ↦ ?_
  induction u using cdag_induction with
  | h1 =>
    refine LinearMap.ext fun v ↦ ?_
    induction v using cdag_induction with
    | h1 => rw [h1, fockInner_one_one]
    | hadd x y hx hy => rw [map_add, map_add, hx, hy]
    | hsmul r x hx => rw [map_smul, map_smul, hx]
    | hcdag a x _ => rw [← hc, ← fockInner_c_left, c_one, map_zero, map_zero, LinearMap.zero_apply]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smulₛₗ, map_smulₛₗ, hx]
  | hcdag a x hx =>
    refine LinearMap.ext fun v ↦ ?_
    rw [hcdag, fockInner_cdag_left, hx]

end Adjoint

/-- **The occupation basis is orthonormal** for every linear order of the modes: the inner
product is `ManyBody.basisInner` of the occupation basis. -/
theorem fockInner_eq_basisInner [LinearOrder n] :
    fockInner n = ManyBody.basisInner (basis n) := by
  refine (eq_fockInner ?_ basisInner_cdag fun a u v ↦ ?_).symm
  · rw [← basis_empty, ManyBody.basisInner_basis, ite_eq_left rfl]
  · rw [← ManyBody.star_basisInner, ← basisInner_cdag, ManyBody.star_basisInner]

/-- The occupation basis is orthonormal. -/
theorem fockInner_basis_basis [LinearOrder n] (s t : Finset n) :
    fockInner n (basis n s) (basis n t) = if s = t then 1 else 0 := by
  rw [fockInner_eq_basisInner, ManyBody.basisInner_basis]

/-- `⟨c†_a u, v⟩ = ⟨u, c_a v⟩` for the inner product of the occupation basis. -/
theorem inner_cdag [LinearOrder n] (a : n) (u v : Fock n) :
    ManyBody.basisInner (basis n) (cdag a u) v = ManyBody.basisInner (basis n) u (c a v) :=
  basisInner_cdag a u v

/-- `⟨c_a u, v⟩ = ⟨u, c†_a v⟩` for the inner product of the occupation basis. -/
theorem inner_c [LinearOrder n] (a : n) (u v : Fock n) :
    ManyBody.basisInner (basis n) (c a u) v = ManyBody.basisInner (basis n) u (cdag a v) := by
  rw [← ManyBody.star_basisInner, ← inner_cdag, ManyBody.star_basisInner]

variable [DecidableEq n]

/-- `⟨Ω, c†_a v⟩ = 0`. -/
theorem fockInner_one_cdag (a : n) (v : Fock n) : fockInner n 1 (cdag a v) = 0 := by
  rw [← fockInner_c_left, c_one, map_zero, LinearMap.zero_apply]

/-- The Majorana operator `c_a + c†_a` is self-adjoint. -/
theorem fockInner_majorana_left (a : n) (u v : Fock n) :
    fockInner n (majorana a u) v = fockInner n u (majorana a v) := by
  simp only [majorana, LinearMap.add_apply, map_add, fockInner_cdag_left, fockInner_c_left]
  exact add_comm _ _

omit [Fintype n] [DecidableEq n] in
/-- `c_a (-1)^F v = -(-1)^F c_a v`. -/
theorem c_parity (a : n) (v : Fock n) : c a (parity v) = -parity (c a v) := by
  have h := LinearMap.congr_fun (parity_anticomm_c a) v
  simp only [mul_apply_eq_comp, LinearMap.neg_apply] at h
  rw [h, neg_neg]

omit [Fintype n] in
/-- `c†_a (-1)^F v = -(-1)^F c†_a v`. -/
theorem cdag_parity (a : n) (v : Fock n) : cdag a (parity v) = -parity (cdag a v) := by
  have h := LinearMap.congr_fun (parity_anticomm_cdag a) v
  simp only [mul_apply_eq_comp, LinearMap.neg_apply] at h
  rw [h, neg_neg]

omit [Fintype n] [DecidableEq n] in
/-- The vacuum is even. -/
@[simp]
theorem parity_one : parity (1 : Fock n) = 1 := by
  rw [parity_apply, map_one]

omit [DecidableEq n] in
/-- **The parity is self-adjoint.** -/
theorem fockInner_parity_left (u v : Fock n) :
    fockInner n (parity u) v = fockInner n u (parity v) := by
  classical
  induction u using cdag_induction generalizing v with
  | h1 =>
    rw [parity_one]
    induction v using cdag_induction with
    | h1 => rw [parity_one]
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsmul r x hx => simp only [map_smul, hx]
    | hcdag a x _ =>
      rw [← neg_neg (parity (cdag a x)), ← cdag_parity, map_neg, fockInner_one_cdag,
        fockInner_one_cdag, neg_zero]
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smulₛₗ, map_smulₛₗ, LinearMap.smul_apply, hx,
      LinearMap.smul_apply]
  | hcdag a x hx =>
    rw [← neg_neg (parity (cdag a x)), ← cdag_parity, map_neg, LinearMap.neg_apply,
      fockInner_cdag_left, hx, fockInner_cdag_left, c_parity, map_neg]

/-! ### The adjoint of a second quantization -/

omit [Fintype n] in
/-- `c_a c†_b y = δ_{ab} y - c†_b c_a y`. -/
theorem c_cdag_apply (a b : n) (y : Fock n) :
    c a (cdag b y) = (if a = b then y else 0) - cdag b (c a y) := by
  have h := LinearMap.congr_fun (c_cdag a b) y
  simp only [LinearMap.add_apply, mul_apply_eq_comp] at h
  rw [eq_sub_iff_add_eq, h]
  split_ifs <;> rfl

omit [Fintype n] in
/-- `c†_a c†_b x = -c†_b c†_a x`. -/
theorem cdag_cdag_apply (a b : n) (x : Fock n) : cdag a (cdag b x) = -cdag b (cdag a x) :=
  LinearMap.congr_fun (eq_neg_of_add_eq_zero_left (cdag_cdag a b)) x

omit [Fintype n] in
theorem cdag_cdag_self_apply (a : n) (x : Fock n) : cdag a (cdag a x) = 0 :=
  LinearMap.congr_fun (cdag_mul_self a) x

omit [Fintype n] [DecidableEq n] in
/-- `c_a c_b x = -c_b c_a x`. -/
theorem c_c_apply (a b : n) (x : Fock n) : c a (c b x) = -c b (c a x) :=
  LinearMap.congr_fun (eq_neg_of_add_eq_zero_left (c_c a b)) x

omit [Fintype n] [DecidableEq n] in
theorem c_c_self_apply (a : n) (x : Fock n) : c a (c a x) = 0 :=
  LinearMap.congr_fun (c_mul_self a) x

omit [Fintype n] in
/-- `2 c†_a c_b = δ_{ab} - [c_b, c†_a]`. -/
theorem two_smul_cdag_mul_c (a b : n) :
    (2 : ℂ) • (cdag a * c b) =
      (if a = b then 1 else 0) - (c b * cdag a - cdag a * c b) := by
  have h := c_cdag b a
  rw [show (if a = b then (1 : Module.End ℂ (Fock n)) else 0) = if b = a then 1 else 0 by
    simp only [eq_comm], ← h, two_smul]
  abel

/-- `Λ(M) c†_a y = Σ_b M_{ba} c†_b Λ(M) y`. -/
theorem secondQ_cdag_apply (M : Matrix n n ℂ) (a : n) (y : Fock n) :
    secondQ M (cdag a y) = ∑ b, M b a • cdag b (secondQ M y) := by
  have h := LinearMap.congr_fun (secondQ_mul_cdag M a) y
  simpa only [mul_apply_eq_comp, LinearMap.sum_apply, LinearMap.smul_apply] using h

/-- `c_a Λ(M) y = Λ(M) Σ_b M_{ab} c_b y`, for every matrix `M`. For invertible `M` this is
`LGT.FermionFock.secondQ_mul_c`. -/
theorem c_secondQ_apply (M : Matrix n n ℂ) (a : n) (y : Fock n) :
    c a (secondQ M y) = ∑ b, M a b • secondQ M (c b y) := by
  rw [← mul_apply_eq_comp, c_mul_secondQ]
  simp

/-- `Λ(diag d) c†_a x = d_a c†_a Λ(diag d) x`. -/
theorem secondQ_diagonal_cdag (d : n → ℂ) (a : n) (x : Fock n) :
    secondQ (diagonal d) (cdag a x) = d a • cdag a (secondQ (diagonal d) x) := by
  rw [secondQ_cdag_apply, Finset.sum_eq_single a
    (fun b _ hb ↦ by rw [diagonal_apply_ne _ hb, zero_smul]) (by simp), diagonal_apply_eq]

/-- `d_a Λ(diag d) c_a x = c_a Λ(diag d) x`. -/
theorem secondQ_diagonal_c (d : n → ℂ) (a : n) (x : Fock n) :
    d a • secondQ (diagonal d) (c a x) = c a (secondQ (diagonal d) x) := by
  rw [c_secondQ_apply, Finset.sum_eq_single a
    (fun b _ hb ↦ by rw [diagonal_apply_ne' _ hb, zero_smul]) (by simp), diagonal_apply_eq]

/-- **The adjoint of a second quantization**: `⟨Λ(M) u, v⟩ = ⟨u, Λ(M†) v⟩`. -/
theorem fockInner_secondQ_left (M : Matrix n n ℂ) (u v : Fock n) :
    fockInner n (secondQ M u) v = fockInner n u (secondQ Mᴴ v) := by
  induction u using cdag_induction generalizing v with
  | h1 =>
    rw [secondQ_apply_one]
    induction v using cdag_induction with
    | h1 => rw [secondQ_apply_one]
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hsmul r x hx => simp only [map_smul, hx]
    | hcdag a x _ =>
      simp only [secondQ_cdag_apply, map_sum, map_smul, fockInner_one_cdag, smul_zero,
        Finset.sum_const_zero]
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smulₛₗ, map_smulₛₗ, LinearMap.smul_apply, hx,
      LinearMap.smul_apply]
  | hcdag a x hx =>
    rw [secondQ_cdag_apply, fockInner_cdag_left, c_secondQ_apply]
    simp only [map_sum, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply,
      fockInner_cdag_left, hx, conjTranspose_apply, starRingEnd_apply, RingHom.id_apply]

/-- **The second quantization of a unitary matrix preserves the inner product**:
`⟨Λ(U) u, Λ(U) v⟩ = ⟨u, v⟩`. -/
theorem fockInner_secondQ_secondQ {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (u v : Fock n) :
    fockInner n (secondQ U u) (secondQ U v) = fockInner n u v := by
  rw [fockInner_secondQ_left, ← mul_apply_eq_comp, ← secondQ_mul, hU, secondQ_one,
    one_apply_eq_self]

end FermionFock

namespace FermionFock

variable {n : Type*} [LinearOrder n]

/-- A product of two creation operators in increasing order. Used from left to right, together with
`cdag_cdag_self_apply`, this brings products of creation operators to normal form. -/
theorem cdag_cdag_of_lt {a b : n} (_ : b < a) (x : Fock n) :
    cdag a (cdag b x) = -cdag b (cdag a x) :=
  cdag_cdag_apply a b x

/-- A product of two annihilation operators in increasing order. -/
theorem c_c_of_lt {a b : n} (_ : b < a) (x : Fock n) : c a (c b x) = -c b (c a x) :=
  c_c_apply a b x

variable [Fintype n]

/-- The vacuum is a unit vector for the inner product of the occupation basis. -/
@[simp]
theorem inner_one_one : ManyBody.basisInner (basis n) (1 : Fock n) 1 = 1 := by
  rw [← fockInner_eq_basisInner, fockInner_one_one]

/-- The vacuum is orthogonal to the states with a fermion created last. -/
@[simp]
theorem inner_one_cdag (a : n) (x : Fock n) :
    ManyBody.basisInner (basis n) 1 (cdag a x) = 0 := by
  rw [← inner_c, c_one, map_zero, LinearMap.zero_apply]

/-- `Λ(diag d) |t⟩ = ∏_{a ∈ t} d_a |t⟩`. -/
theorem secondQ_diagonal_basis (d : n → ℂ) (t : Finset n) :
    secondQ (diagonal d) (basis n t) = (∏ a ∈ t, d a) • basis n t := by
  induction t using Finset.induction_on with
  | empty => rw [basis_empty, secondQ_apply_one, Finset.prod_empty, one_smul]
  | insert a t ha ih =>
    have h : basis n (insert a t) = insertSign a t • cdag a (basis n t) := by
      rw [cdag_basis_of_notMem ha, smul_smul, insertSign_mul_self ha, one_smul]
    rw [h, map_smul, secondQ_diagonal_cdag, ih, map_smul, Finset.prod_insert ha, smul_smul (d a),
      smul_comm]

end FermionFock

end LGT
