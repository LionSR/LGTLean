/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockInner

/-!
# The product of vectors of two sets of fermion modes

For two sets of modes `m` and `k`, the product `x ⊠ y ∈ Λ(ℂ^{m ⊕ k})` of `x ∈ Λ(ℂᵐ)` and
`y ∈ Λ(ℂᵏ)` is their exterior product after the inclusions of the one-particle spaces
(`LGT.FermionFock.prodVec`). The modes of `m` act on the first factor, and those of `k` on the
second factor after the parity of the first:

`c_a (x ⊠ y) = (c_a x) ⊠ y`, `c_b (x ⊠ y) = ((-1)^F x) ⊠ (c_b y)`, and the same for `c†`.

The inner product is multiplicative, `⟨x ⊠ y, x' ⊠ y'⟩ = ⟨x, x'⟩ ⟨y, y'⟩`.

Source: the product of vertex states of Zohar and Cirac, arXiv:1710.11013, `MC.tex`,
lines 435–443, and the ordering of physical and virtual modes in lines 456–465.

## Main definitions

* `LGT.FermionFock.prodVec` — the product `x ⊠ y`.

## Main results

* `LGT.FermionFock.cdag_inl_prodVec`, `LGT.FermionFock.cdag_inr_prodVec`,
  `LGT.FermionFock.c_inl_prodVec`, `LGT.FermionFock.c_inr_prodVec`.
* `LGT.FermionFock.fockInner_prodVec` — the inner product is multiplicative.
-/

open CliffordAlgebra Matrix

noncomputable section

namespace LGT

namespace FermionFock

variable {m k : Type*}

variable (m k) in
/-- The inclusion of the one-particle space of the first set of modes. -/
def inlLin : (m → ℂ) →ₗ[ℂ] (m ⊕ k → ℂ) where
  toFun f := Sum.elim f 0
  map_add' f g := by ext (a | a) <;> simp
  map_smul' z f := by ext (a | a) <;> simp

variable (m k) in
/-- The inclusion of the one-particle space of the second set of modes. -/
def inrLin : (k → ℂ) →ₗ[ℂ] (m ⊕ k → ℂ) where
  toFun f := Sum.elim 0 f
  map_add' f g := by ext (a | a) <;> simp
  map_smul' z f := by ext (a | a) <;> simp

/-- **The product `x ⊠ y`** of vectors of the Fock spaces of two sets of modes. -/
def prodVec : Fock m →ₗ[ℂ] Fock k →ₗ[ℂ] Fock (m ⊕ k) :=
  (LinearMap.mul ℂ (Fock (m ⊕ k))).compl₁₂ (ExteriorAlgebra.map (inlLin m k)).toLinearMap
    (ExteriorAlgebra.map (inrLin m k)).toLinearMap

theorem prodVec_apply (x : Fock m) (y : Fock k) :
    prodVec x y = ExteriorAlgebra.map (inlLin m k) x * ExteriorAlgebra.map (inrLin m k) y :=
  rfl

@[simp]
theorem prodVec_one_one : prodVec (1 : Fock m) (1 : Fock k) = 1 := by
  rw [prodVec_apply, map_one, map_one, one_mul]

section CreationOperators

variable [DecidableEq m] [DecidableEq k]

/-- `c†_a (x ⊠ y) = (c†_a x) ⊠ y`. -/
theorem cdag_inl_prodVec (a : m) (x : Fock m) (y : Fock k) :
    cdag (Sum.inl a) (prodVec x y) = prodVec (cdag a x) y := by
  have h : inlLin m k (Pi.single a 1) = Pi.single (Sum.inl a) 1 := by
    ext (b | b) <;> simp [inlLin, Pi.single_apply]
  rw [prodVec_apply, prodVec_apply, cdag_apply, cdag_apply, map_mul, ExteriorAlgebra.map_apply_ι,
    h, mul_assoc]

/-- `c†_b (x ⊠ y) = ((-1)^F x) ⊠ (c†_b y)`. -/
theorem cdag_inr_prodVec [Finite m] (b : k) (x : Fock m) (y : Fock k) :
    cdag (Sum.inr b) (prodVec x y) = prodVec (parity x) (cdag b y) := by
  have h : inrLin m k (Pi.single b 1) = Pi.single (Sum.inr b) 1 := by
    ext (b | b) <;> simp [inrLin, Pi.single_apply]
  induction x using cdag_induction with
  | h1 =>
    rw [parity_one, prodVec_apply, prodVec_apply, map_one, one_mul, one_mul, cdag_apply,
      cdag_apply, map_mul, ExteriorAlgebra.map_apply_ι, h]
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | hcdag a x hx =>
    have h1 := LinearMap.congr_fun (cdag_cdag (Sum.inr b : m ⊕ k) (Sum.inl a)) (prodVec x y)
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.zero_apply] at h1
    rw [← cdag_inl_prodVec, eq_neg_of_add_eq_zero_left h1, hx, cdag_inl_prodVec, cdag_parity,
      map_neg, LinearMap.neg_apply, neg_neg]

end CreationOperators

/-- `c_a (x ⊠ y) = (c_a x) ⊠ y`. -/
theorem c_inl_prodVec [Finite m] [Finite k] (a : m) (x : Fock m) (y : Fock k) :
    c (Sum.inl a) (prodVec x y) = prodVec (c a x) y := by
  classical
  induction x using cdag_induction with
  | h1 =>
    rw [c_one, map_zero, LinearMap.zero_apply]
    induction y using cdag_induction with
    | h1 => rw [prodVec_one_one, c_one]
    | hadd y y' hy hy' => rw [map_add, map_add, hy, hy', add_zero]
    | hsmul r y hy => rw [map_smul, map_smul, hy, smul_zero]
    | hcdag b y hy =>
      have h := cdag_inr_prodVec b (1 : Fock m) y
      rw [parity_one] at h
      rw [← h, c_cdag_apply, hy, map_zero, sub_zero, ite_eq_right (by simp)]
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | hcdag d x hx =>
    rw [← cdag_inl_prodVec, c_cdag_apply, hx, cdag_inl_prodVec, c_cdag_apply, map_sub,
      LinearMap.sub_apply]
    simp only [Sum.inl.injEq]
    split_ifs <;> simp

/-- `c_b (x ⊠ y) = ((-1)^F x) ⊠ (c_b y)`. -/
theorem c_inr_prodVec [Finite m] [Finite k] (b : k) (x : Fock m) (y : Fock k) :
    c (Sum.inr b) (prodVec x y) = prodVec (parity x) (c b y) := by
  classical
  induction x using cdag_induction with
  | h1 =>
    rw [parity_one]
    induction y using cdag_induction with
    | h1 => rw [prodVec_one_one, c_one, c_one, map_zero]
    | hadd y y' hy hy' => simp only [map_add, hy, hy']
    | hsmul r y hy => simp only [map_smul, hy]
    | hcdag d y hy =>
      have h : ∀ y, prodVec (1 : Fock m) (cdag d y) = cdag (Sum.inr d) (prodVec 1 y) := fun y ↦ by
        rw [cdag_inr_prodVec, parity_one]
      rw [h, c_cdag_apply, hy, ← h, c_cdag_apply, map_sub]
      simp only [Sum.inr.injEq]
      split_ifs <;> simp
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | hcdag a x hx =>
    rw [← cdag_inl_prodVec, c_cdag_apply, hx, cdag_inl_prodVec, cdag_parity,
      ite_eq_right (by simp), zero_sub, map_neg, LinearMap.neg_apply, neg_neg]

/-- **The inner product of products**: `⟨x ⊠ y, x' ⊠ y'⟩ = ⟨x, x'⟩ ⟨y, y'⟩`. -/
theorem fockInner_prodVec [Fintype m] [Fintype k] (x x' : Fock m) (y y' : Fock k) :
    fockInner (m ⊕ k) (prodVec x y) (prodVec x' y') = fockInner m x x' * fockInner k y y' := by
  classical
  induction x using cdag_induction generalizing x' with
  | h1 =>
    induction x' using cdag_induction with
    | h1 =>
      rw [fockInner_one_one, one_mul]
      have hr : ∀ b (y : Fock k), prodVec (1 : Fock m) (cdag b y) =
          cdag (Sum.inr b) (prodVec 1 y) := fun b y ↦ by rw [cdag_inr_prodVec, parity_one]
      have hc : ∀ b (y : Fock k), c (Sum.inr b) (prodVec (1 : Fock m) y) = prodVec 1 (c b y) :=
        fun b y ↦ by rw [c_inr_prodVec, parity_one]
      induction y using cdag_induction generalizing y' with
      | h1 =>
        induction y' using cdag_induction with
        | h1 => rw [prodVec_one_one, fockInner_one_one, fockInner_one_one]
        | hadd y y' hy hy' => simp only [map_add, hy, hy']
        | hsmul r y hy => simp only [map_smul, hy]
        | hcdag b y _ => rw [hr, prodVec_one_one, fockInner_one_cdag, fockInner_one_cdag]
      | hadd y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
      | hsmul r y hy => simp only [map_smul, map_smulₛₗ (fockInner _), LinearMap.smul_apply, hy]
      | hcdag b y hy => rw [hr, fockInner_cdag_left, hc, hy, fockInner_cdag_left]
    | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', add_mul]
    | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hx, mul_assoc]
    | hcdag a x _ =>
      rw [← cdag_inl_prodVec, ← fockInner_c_left, c_inl_prodVec, c_one, map_zero,
        LinearMap.zero_apply, map_zero, LinearMap.zero_apply, fockInner_one_cdag, zero_mul]
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', add_mul]
  | hsmul r x hx => simp only [map_smul, map_smulₛₗ (fockInner _), LinearMap.smul_apply, hx,
      smul_eq_mul, mul_assoc]
  | hcdag a x hx =>
    rw [← cdag_inl_prodVec, fockInner_cdag_left, c_inl_prodVec, hx, fockInner_cdag_left]

end FermionFock

end LGT
