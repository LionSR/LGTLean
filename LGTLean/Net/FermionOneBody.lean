/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.KernelFourthOrder
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Fermion bilinears with coefficients in a commutative algebra

Let `ψ†_x`, `ψ_x` be fermionic modes in an algebra, and let `φ : 𝒞 → 𝒜` be a homomorphism from a
commutative algebra whose image commutes with the modes, for example the algebra of the link
variables of a lattice gauge theory. A matrix `M` over `𝒞` gives the bilinear
```
E(M) = Σ_{x, y} ψ†_x φ(M_{x y}) ψ_y,    [E(M), E(M')] = E([M, M']).
```
Let `s` be a set of modes and `P` a projection onto states in which the modes of `s` are occupied
and the others empty. Then `P E(M) P = φ(Σ_{x ∈ s} M_{x x}) P`, so that nested commutators of
bilinears are evaluated on `P` by the trace of a product of matrices.

**The fourth order.** Let `p` be the diagonal projection onto `s` and `K` a matrix with `p K p = 0`:
no hop connects two modes of `s`. For the bilinear `E(K)`, perturbed around the number
`N = Σ_{x ∉ s} ψ†_x ψ_x` of fermions outside `s`, the operator `ManyBody.ladderFourth` of the orders
two to four is the function
```
φ(Tr(- λ⁻¹ p K² p + λ⁻² p K³ p + λ⁻³ (2 p K² p K² p - p K⁴ p)))
```
of the commuting variables between the states of `P`
(`ManyBody.IsFermionModes.proj_mul_ladderFourth_mul_proj`): a sum over the closed walks of at most
four hops that start in `s`. The Pauli principle for hops that share a mode is contained in it.

This file mentions no gauge theory and belongs in QICLean. The statements are ours; no source is
used.

## Main definitions

* `ManyBody.hopFourth lam p K` — the matrix displayed above.
* `ManyBody.IsFermionModes φ cd c` — fermionic modes that commute with the image of `φ`.
* `ManyBody.oneBody φ cd c M` — the bilinear `E(M)`.
* `ManyBody.IsFilled cd c s P` — `P` is a projection onto states with exactly `s` occupied.

## Main results

* `ManyBody.IsFermionModes.lie_oneBody` — `[E(M), E(M')] = E([M, M'])`.
* `ManyBody.IsFermionModes.proj_mul_oneBody_mul_proj` — `P E(M) P = φ(Σ_{x ∈ s} M_{x x}) P`.
* `ManyBody.IsFermionModes.proj_mul_ladderFourth_mul_proj` — the fourth order.
-/

open Finset

namespace ManyBody

/-! ### The matrix of the fourth order -/

section Ring

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- **The orders two to four for a hop `K` around a projection `p`** with `p K p = 0`:
`- λ⁻¹ p K² p + λ⁻² p K³ p + λ⁻³ (2 p K² p K² p - p K⁴ p)`. -/
noncomputable def hopFourth (lam : ℝ) (p K : R) : R :=
  -((lam : ℂ)⁻¹ • (p * K * K * p)) + ((lam : ℂ)⁻¹ ^ 2) • (p * K * K * K * p) +
    ((lam : ℂ)⁻¹ ^ 3) • ((2 : ℂ) • (p * K * K * p * K * K * p) - p * K * K * K * K * p)

/-- For `p K p = 0` the parts of `K` with respect to `p` are `a = K p`, `b = p K` and
`D = K - p K - K p`, and `ManyBody.ladderFourth` between the states of `p` is `hopFourth`. -/
theorem mul_ladderFourth_mul (lam : ℝ) {p K : R} (hp : IsIdempotentElem p) (h0 : p * K * p = 0) :
    p * ladderFourth lam (K - p * K - K * p) (K * p) (p * K) * p = hopFourth lam p K := by
  have hp1 : p * p = p := hp
  have hp2 : ∀ X : R, X * p * p = X * p := fun X ↦ by rw [mul_assoc, hp1]
  have h1 : ∀ X : R, X * p * K * p = 0 := fun X ↦ by rw [mul_assoc, mul_assoc, ← mul_assoc p, h0,
    mul_zero]
  simp only [ladderFourth, hopFourth, Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, mul_neg,
    neg_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc, hp1, hp2, h0, h1, zero_mul,
    mul_zero]
  module

/-- **The parts of a hop as charges** for the generator `1 - p`, for `p K p = 0`: `K p` creates one
excitation, `p K` removes one, and `K - p K - K p` commutes. -/
theorem hasCharge_parts {p K : R} (hp : IsIdempotentElem p) (h0 : p * K * p = 0) :
    HasCharge (1 - p) 0 (K - p * K - K * p) ∧ HasCharge (1 - p) 1 (K * p) ∧
      HasCharge (1 - p) (-1) (p * K) := by
  have hp1 : p * p = p := hp
  have hNp : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp1, sub_self]
  have hpN : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp1, sub_self]
  refine ⟨.of_commute ((Commute.one_left _).sub_left ?_), ?_, ?_⟩
  · rw [Commute, SemiconjBy, mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, hp1, sub_self, h0,
      sub_zero, sub_mul, sub_mul, h0, sub_zero, mul_assoc K, hp1, sub_self]
  · rw [HasCharge, Ring.lie_def, sub_mul, ← mul_assoc p, h0, mul_assoc, hpN, mul_zero, one_mul,
      sub_zero, sub_zero, one_smul]
  · rw [HasCharge, Ring.lie_def, ← mul_assoc, hNp, zero_mul, mul_sub, h0, mul_one, sub_zero,
      zero_sub, neg_one_smul]

end Ring

/-! ### Fermionic modes -/

variable {𝒞 𝒜 X : Type*} [CommRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [Algebra ℂ 𝒜] [DecidableEq X]

/-- **Fermionic modes** `ψ†_x = cd x`, `ψ_x = c x` with the canonical anticommutation relations,
which commute with the image of `φ`. -/
structure IsFermionModes (φ : 𝒞 →ₐ[ℂ] 𝒜) (cd c : X → 𝒜) : Prop where
  commute_cd : ∀ z x, Commute (φ z) (cd x)
  commute_c : ∀ z x, Commute (φ z) (c x)
  c_cd : ∀ x y, c x * cd y + cd y * c x = if x = y then 1 else 0
  cd_cd : ∀ x y, cd x * cd y + cd y * cd x = 0
  c_c : ∀ x y, c x * c y + c y * c x = 0

/-- **`P` is a projection onto states in which exactly the modes of `s` are occupied.** -/
structure IsFilled (cd c : X → 𝒜) (s : Finset X) (P : 𝒜) : Prop where
  isIdempotentElem : IsIdempotentElem P
  cd_mul : ∀ x ∈ s, cd x * P = 0
  mul_c : ∀ x ∈ s, P * c x = 0
  c_mul : ∀ x ∉ s, c x * P = 0
  mul_cd : ∀ x ∉ s, P * cd x = 0

variable [Fintype X]

omit [DecidableEq X] in
/-- **The bilinear `E(M) = Σ_{x, y} ψ†_x φ(M_{x y}) ψ_y`.** -/
def oneBody (φ : 𝒞 →ₐ[ℂ] 𝒜) (cd c : X → 𝒜) (M : Matrix X X 𝒞) : 𝒜 :=
  ∑ x, ∑ y, cd x * φ (M x y) * c y

section Linear

variable (φ : 𝒞 →ₐ[ℂ] 𝒜) (cd c : X → 𝒜) (M M' : Matrix X X 𝒞)

omit [DecidableEq X]

theorem oneBody_add : oneBody φ cd c (M + M') = oneBody φ cd c M + oneBody φ cd c M' := by
  simp only [oneBody, Matrix.add_apply, map_add, mul_add, add_mul, sum_add_distrib]

theorem oneBody_sub : oneBody φ cd c (M - M') = oneBody φ cd c M - oneBody φ cd c M' := by
  simp only [oneBody, Matrix.sub_apply, map_sub, mul_sub, sub_mul, sum_sub_distrib]

theorem oneBody_smul (z : ℂ) : oneBody φ cd c (z • M) = z • oneBody φ cd c M := by
  simp only [oneBody, Matrix.smul_apply, map_smul, mul_smul_comm, smul_mul_assoc, smul_sum]

theorem oneBody_sum {ι : Type*} (t : Finset ι) (F : ι → Matrix X X 𝒞) :
    oneBody φ cd c (∑ i ∈ t, F i) = ∑ i ∈ t, oneBody φ cd c (F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [oneBody]
  | insert i t hi ih => rw [sum_insert hi, sum_insert hi, oneBody_add, ih]

end Linear

/-- The diagonal matrix with the entries `1` on `s` and `0` elsewhere. -/
def setProj (𝒞 : Type*) [CommRing 𝒞] (s : Finset X) : Matrix X X 𝒞 :=
  Matrix.diagonal fun x ↦ if x ∈ s then 1 else 0

omit [Algebra ℂ 𝒞] in
theorem isIdempotentElem_setProj (s : Finset X) : IsIdempotentElem (setProj 𝒞 s) := by
  rw [IsIdempotentElem, setProj, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  split_ifs <;> simp

omit [Algebra ℂ 𝒞] in
theorem setProj_mul_apply (s : Finset X) (M : Matrix X X 𝒞) (x y : X) :
    (setProj 𝒞 s * M) x y = if x ∈ s then M x y else 0 := by
  rw [setProj, Matrix.diagonal_mul]
  split_ifs <;> simp

omit [Algebra ℂ 𝒞] in
theorem mul_setProj_apply (s : Finset X) (M : Matrix X X 𝒞) (x y : X) :
    (M * setProj 𝒞 s) x y = if y ∈ s then M x y else 0 := by
  rw [setProj, Matrix.mul_diagonal]
  split_ifs <;> simp

omit [Algebra ℂ 𝒞] in
theorem trace_setProj_mul_mul (s : Finset X) (M : Matrix X X 𝒞) :
    (setProj 𝒞 s * M * setProj 𝒞 s).trace = ∑ x ∈ s, M x x := by
  simp only [Matrix.trace, Matrix.diag, mul_setProj_apply, setProj_mul_apply]
  rw [sum_ite_mem, univ_inter]
  exact sum_congr rfl fun x hx ↦ ite_eq_left hx

namespace IsFermionModes

variable {φ : 𝒞 →ₐ[ℂ] 𝒜} {cd c : X → 𝒜} (h : IsFermionModes φ cd c)
include h

omit [Fintype X] in
private theorem four (x y z w : X) : cd x * c y * (cd z * c w) - cd z * c w * (cd x * c y) =
    (if y = z then cd x * c w else 0) - if w = x then cd z * c y else 0 := by
  have h1 : c y * cd z = (if y = z then 1 else 0) - cd z * c y := eq_sub_of_add_eq (h.c_cd y z)
  have h2 : c w * cd x = (if w = x then 1 else 0) - cd x * c w := eq_sub_of_add_eq (h.c_cd w x)
  have h3 : cd z * cd x = -(cd x * cd z) := eq_neg_of_add_eq_zero_left (h.cd_cd z x)
  have h4 : c w * c y = -(c y * c w) := eq_neg_of_add_eq_zero_left (h.c_c w y)
  have h5 : cd x * cd z * (c y * c w) = cd z * cd x * (c w * c y) := by
    rw [h3, h4, neg_mul_neg]
  calc cd x * c y * (cd z * c w) - cd z * c w * (cd x * c y) =
        cd x * (c y * cd z) * c w - cd z * (c w * cd x) * c y := by simp only [mul_assoc]
    _ = cd x * (if y = z then 1 else 0) * c w - cd z * (if w = x then 1 else 0) * c y -
        (cd x * cd z * (c y * c w) - cd z * cd x * (c w * c y)) := by
        rw [h1, h2]
        noncomm_ring
    _ = _ := by
        rw [h5, sub_self, sub_zero]
        split_ifs <;> simp

omit [Fintype X] in
private theorem four_smul (m m' : 𝒞) (x y z w : X) :
    cd x * φ m * c y * (cd z * φ m' * c w) - cd z * φ m' * c w * (cd x * φ m * c y) =
      (if y = z then cd x * φ (m * m') * c w else 0) -
        if w = x then cd z * φ (m' * m) * c y else 0 := by
  have e : ∀ (m m' : 𝒞) (x y z w : X), cd x * φ m * c y * (cd z * φ m' * c w) =
      φ (m * m') * (cd x * c y * (cd z * c w)) := fun m m' x y z w ↦ by
    calc _ = φ m * (cd x * c y) * (φ m' * (cd z * c w)) := by
          rw [← (h.commute_cd m x).eq, ← (h.commute_cd m' z).eq]
          simp only [mul_assoc]
      _ = φ m * φ m' * (cd x * c y * (cd z * c w)) := by
          rw [mul_assoc (φ m), ← mul_assoc _ (φ m'), ← ((h.commute_cd m' x).mul_right
            (h.commute_c m' y)).eq]
          simp only [mul_assoc]
      _ = _ := by rw [map_mul]
  rw [e, e, mul_comm m' m, ← mul_sub, h.four, mul_sub]
  congr 1 <;> split_ifs
  · rw [← (h.commute_cd _ _).eq, mul_assoc]
  · rw [mul_zero]
  · rw [← (h.commute_cd _ _).eq, mul_assoc]
  · rw [mul_zero]

/-- **The commutator of two bilinears** is the bilinear of the commutator:
`[E(M), E(M')] = E([M, M'])`. -/
theorem lie_oneBody (M M' : Matrix X X 𝒞) :
    ⁅oneBody φ cd c M, oneBody φ cd c M'⁆ = oneBody φ cd c ⁅M, M'⁆ := by
  have e1 : ⁅oneBody φ cd c M, oneBody φ cd c M'⁆ = ∑ i : X × X, ∑ j : X × X,
      ((if i.2 = j.1 then cd i.1 * φ (M i.1 i.2 * M' j.1 j.2) * c j.2 else 0) -
        if j.2 = i.1 then cd j.1 * φ (M' j.1 j.2 * M i.1 i.2) * c i.2 else 0) := by
    have e0 : ∀ M : Matrix X X 𝒞, oneBody φ cd c M =
        ∑ i : X × X, cd i.1 * φ (M i.1 i.2) * c i.2 := fun M ↦
      (Fintype.sum_prod_type' fun x y ↦ cd x * φ (M x y) * c y).symm
    rw [Ring.lie_def, e0, e0, sum_mul_sum, sum_mul_sum]
    refine (congrArg _ sum_comm).trans ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ h.four_smul (M i.1 i.2) (M' j.1 j.2) i.1 i.2 j.1 j.2
  have e2 : ∀ M M' : Matrix X X 𝒞, ∑ i : X × X, ∑ j : X × X,
      (if i.2 = j.1 then cd i.1 * φ (M i.1 i.2 * M' j.1 j.2) * c j.2 else (0 : 𝒜)) =
      oneBody φ cd c (M * M') := fun M M' ↦ by
    simp only [Fintype.sum_prod_type, oneBody, Matrix.mul_apply, map_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun x _ ↦ ?_
    symm
    rw [sum_comm]
    exact sum_congr rfl fun y _ ↦ by simp
  simp only [e1, sum_sub_distrib]
  rw [e2, sum_comm, e2, Ring.lie_def, oneBody_sub]

theorem hasCharge_oneBody {k : ℂ} {N M : Matrix X X 𝒞} (hM : HasCharge N k M) :
    HasCharge (oneBody φ cd c N) k (oneBody φ cd c M) := by
  rw [HasCharge, h.lie_oneBody, hM, oneBody_smul]

/-! ### States in which exactly the modes of `s` are occupied -/

variable {s : Finset X} {P : 𝒜} (hP : IsFilled cd c s P)
include hP

omit h in
/-- `E(M) P = 0` if `M p = 0`. -/
theorem _root_.ManyBody.IsFilled.oneBody_mul_eq_zero {M : Matrix X X 𝒞}
    (hM : M * setProj 𝒞 s = 0) : oneBody φ cd c M * P = 0 := by
  rw [oneBody, sum_mul]
  refine sum_eq_zero fun x _ ↦ ?_
  rw [sum_mul]
  refine sum_eq_zero fun y _ ↦ ?_
  by_cases hy : y ∈ s
  · have h1 := congrFun (congrFun hM x) y
    rw [mul_setProj_apply, ite_eq_left hy, Matrix.zero_apply] at h1
    rw [h1, map_zero, mul_zero, zero_mul, zero_mul]
  · rw [mul_assoc, hP.c_mul y hy, mul_zero]

omit h in
/-- `P E(M) = 0` if `p M = 0`. -/
theorem _root_.ManyBody.IsFilled.mul_oneBody_eq_zero {M : Matrix X X 𝒞}
    (hM : setProj 𝒞 s * M = 0) : P * oneBody φ cd c M = 0 := by
  rw [oneBody, mul_sum]
  refine sum_eq_zero fun x _ ↦ ?_
  rw [mul_sum]
  refine sum_eq_zero fun y _ ↦ ?_
  by_cases hx : x ∈ s
  · have h1 := congrFun (congrFun hM x) y
    rw [setProj_mul_apply, ite_eq_left hx, Matrix.zero_apply] at h1
    rw [h1, map_zero, mul_zero, zero_mul, mul_zero]
  · rw [← mul_assoc, ← mul_assoc, hP.mul_cd x hx, zero_mul, zero_mul]

variable (hφ : ∀ z, Commute (φ z) P)
include hφ

/-- **The value of a bilinear on the filled states**: `P E(M) P = φ(Σ_{x ∈ s} M_{x x}) P`. -/
theorem proj_mul_oneBody_mul_proj (M : Matrix X X 𝒞) :
    P * oneBody φ cd c M * P = φ (∑ x ∈ s, M x x) * P := by
  have h1 : ∀ x y, P * (cd x * φ (M x y) * c y) * P =
      if x = y then (if x ∈ s then φ (M x x) * P else 0) else 0 := fun x y ↦ by
    by_cases hx : x ∈ s
    · have h2 : cd x * c y * P = if x = y then P else 0 := by
        have h3 := eq_sub_of_add_eq' (h.c_cd y x)
        rw [h3, sub_mul, mul_assoc, hP.cd_mul x hx, mul_zero, sub_zero]
        by_cases hxy : x = y
        · rw [ite_eq_left hxy, ite_eq_left hxy.symm, one_mul]
        · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy), zero_mul]
      calc P * (cd x * φ (M x y) * c y) * P = φ (M x y) * (P * (cd x * c y * P)) := by
            rw [← (h.commute_cd _ x).eq, mul_assoc (φ _), ← mul_assoc P, ← (hφ _).eq]
            simp only [mul_assoc]
        _ = _ := by
            rw [h2, ite_eq_left hx]
            by_cases hxy : x = y
            · subst hxy
              rw [ite_eq_left rfl, ite_eq_left rfl, hP.isIdempotentElem.eq]
            · rw [ite_eq_right hxy, ite_eq_right hxy, mul_zero, mul_zero]
    · rw [← mul_assoc, ← mul_assoc, hP.mul_cd x hx, zero_mul, zero_mul, zero_mul, ite_eq_right hx,
        ite_self]
  simp only [oneBody, mul_sum, sum_mul, h1, sum_ite_eq, mem_univ, ite_true]
  rw [sum_ite_mem, univ_inter, map_sum, sum_mul]

/-- **The fourth order of a hopping term on the filled states**: if `p K p = 0`, the operator
`ladderFourth` of the parts of `E(K)` is the function `φ(Tr(hopFourth lam p K))` between the states
of `P`. -/
theorem proj_mul_ladderFourth_mul_proj (lam : ℝ) {K : Matrix X X 𝒞}
    (h0 : setProj 𝒞 s * K * setProj 𝒞 s = 0) :
    P * ladderFourth lam (oneBody φ cd c (K - setProj 𝒞 s * K - K * setProj 𝒞 s))
        (oneBody φ cd c (K * setProj 𝒞 s)) (oneBody φ cd c (setProj 𝒞 s * K)) * P =
      φ (hopFourth lam (setProj 𝒞 s) K).trace * P := by
  set p := setProj 𝒞 s with hpdef
  have hp : p * p = p := isIdempotentElem_setProj s
  -- The relations of the matrices.
  have hap : p * (K * p) = 0 := by rw [← mul_assoc, h0]
  have hbp : p * K * p = 0 := h0
  have hpD : p * (K - p * K - K * p) = 0 := by
    rw [mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, hp, sub_self, h0, sub_zero]
  have hDp : (K - p * K - K * p) * p = 0 := by
    rw [sub_mul, sub_mul, h0, sub_zero, mul_assoc K, hp, sub_self]
  have hNp : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have hpN : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp, sub_self]
  obtain ⟨hD0, ha, hb⟩ := hasCharge_parts hp h0
  set D := K - p * K - K * p with hD
  -- The relations of the bilinears.
  have hEP : P * oneBody φ cd c D = 0 := hP.mul_oneBody_eq_zero hpD
  have hEP' : oneBody φ cd c D * P = 0 := hP.oneBody_mul_eq_zero hDp
  set E := oneBody φ cd c with hEdef
  have e1 := proj_mul_ladder_mul_proj (N := E (1 - p)) (P := P) (q := 0)
    (by rw [hEdef, hP.oneBody_mul_eq_zero hNp, zero_smul])
    (by rw [hEdef, hP.mul_oneBody_eq_zero hpN, zero_smul])
    (h.hasCharge_oneBody hD0).commute (by rw [Commute, SemiconjBy, hEP, hEP'])
    (h.hasCharge_oneBody ha) (h.hasCharge_oneBody hb)
    (hP.oneBody_mul_eq_zero hbp) (hP.mul_oneBody_eq_zero hap) lam rfl
  have e2 := proj_mul_ladder_mul_proj (N := 1 - p) (P := p) (q := 0) (by rw [hNp, zero_smul])
    (by rw [hpN, zero_smul]) hD0.commute (by rw [Commute, SemiconjBy, hpD, hDp]) ha hb hbp
    hap lam rfl
  rw [mul_ladderFourth_mul lam hp h0] at e2
  rw [← e1, ← e2, trace_setProj_mul_mul, ← h.proj_mul_oneBody_mul_proj hP hφ]
  simp only [h.lie_oneBody, ← oneBody_smul, ← oneBody_add, ← oneBody_sub]

end IsFermionModes

end ManyBody
