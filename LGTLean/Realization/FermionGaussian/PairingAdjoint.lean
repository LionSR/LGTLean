/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockInner
import LGTLean.Realization.FermionFockModes
import LGTLean.Realization.FermionPairing

/-!
# Pairing operators on some of the modes, their adjoints and the bond projectors

Let `a : ι → n` and `b : κ → n` pick out some of the modes `n`, and let
`V = exp(Σ_{ij} T_{ij} c†_{a(i)} c†_{b(j)})`. This file computes

* which changes of modes commute with `V`: if `M` acts on the modes `a` by `N` and on the modes
  `b` by `N'`, then `Λ(M)` commutes with `V` if and only if `N T N'ᵀ = T`, for disjoint sets of
  modes (`LGT.FermionFock.commute_secondQ_exp_pairingOf_iff`), and if and only if
  `N (T - Tᵀ) Nᵀ = T - Tᵀ` for `a = b`
  (`LGT.FermionFock.commute_secondQ_exp_pairingOf_self_iff`);
* the adjoint `V† = exp(Σ_{ij} T̄_{ij} c_{b(j)} c_{a(i)})` for the inner product of the Fock space
  (`LGT.FermionFock.fockInner_exp_pairingOf_left`);
* which changes of modes the bond projector `ω = V Ω V†` absorbs, with `Ω` the projector onto the
  states whose modes in a set `S` are empty: `ω Λ(M) = ω` if and only if `N† T N̄' = T`
  (`LGT.FermionFock.bond_mul_secondQ_iff`), and `Λ(M) ω = ω Λ(M)` if and only if `N T N'ᵀ = T` and
  `N† T N̄' = T` (`LGT.FermionFock.commute_secondQ_bond_iff`). For unitary `N`, `N'` the two
  conditions are the same.

Sources: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, `transver` and `translink`, lines 118–140;
Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 156–166.

## Main definitions

* `LGT.FermionFock.pairingOfAdj` — the adjoint of `Σ_{ij} T_{ij} c†_{a(i)} c†_{b(j)}`.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [DecidableEq n] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Changes of modes commuting with a pairing operator -/

section Commute

variable {a : ι → n} {b : κ → n}

/-- **A change of modes on a pairing operator of some of the modes.** -/
theorem secondQ_mul_exp_pairingOf {M : Matrix n n ℂ} {N : Matrix ι ι ℂ} {N' : Matrix κ κ ℂ}
    (hN : M * (1 : Matrix n n ℂ).submatrix id a = (1 : Matrix n n ℂ).submatrix id a * N)
    (hN' : M * (1 : Matrix n n ℂ).submatrix id b = (1 : Matrix n n ℂ).submatrix id b * N')
    (T : Matrix ι κ ℂ) :
    secondQ M * IsNilpotent.exp (pairingOf a b T) =
      IsNilpotent.exp (pairingOf a b (N * T * N'ᵀ)) * secondQ M := by
  rw [exp_pairingOf, exp_pairingOf, secondQ_mul_gaussianOp]
  congr 2
  calc M * ((1 : Matrix n n ℂ).submatrix id a * T * ((1 : Matrix n n ℂ).submatrix id b)ᵀ) * Mᵀ
      = (M * (1 : Matrix n n ℂ).submatrix id a) * T *
          (M * (1 : Matrix n n ℂ).submatrix id b)ᵀ := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hN, hN', transpose_mul]; simp only [Matrix.mul_assoc]

/-- The transformation of the state created by a pairing operator. -/
theorem secondQ_exp_pairingOf_one {M : Matrix n n ℂ} {N : Matrix ι ι ℂ} {N' : Matrix κ κ ℂ}
    (hN : M * (1 : Matrix n n ℂ).submatrix id a = (1 : Matrix n n ℂ).submatrix id a * N)
    (hN' : M * (1 : Matrix n n ℂ).submatrix id b = (1 : Matrix n n ℂ).submatrix id b * N')
    (T : Matrix ι κ ℂ) :
    secondQ M (IsNilpotent.exp (pairingOf a b T) 1) =
      IsNilpotent.exp (pairingOf a b (N * T * N'ᵀ)) 1 := by
  rw [← mul_apply_eq_comp, secondQ_mul_exp_pairingOf hN hN', mul_apply_eq_comp, secondQ_vacuum]

/-- **The changes of modes fixing the pairing state of two disjoint sets of modes.** -/
theorem secondQ_exp_pairingOf_one_eq_iff (hab : Function.Injective (Sum.elim a b))
    {M : Matrix n n ℂ} {N : Matrix ι ι ℂ} {N' : Matrix κ κ ℂ}
    (hN : M * (1 : Matrix n n ℂ).submatrix id a = (1 : Matrix n n ℂ).submatrix id a * N)
    (hN' : M * (1 : Matrix n n ℂ).submatrix id b = (1 : Matrix n n ℂ).submatrix id b * N')
    (T : Matrix ι κ ℂ) :
    secondQ M (IsNilpotent.exp (pairingOf a b T) 1) = IsNilpotent.exp (pairingOf a b T) 1 ↔
      N * T * N'ᵀ = T := by
  rw [secondQ_exp_pairingOf_one hN hN']
  exact (exp_pairingOf_one_injective hab).eq_iff

/-- **The changes of modes commuting with a pairing operator of two disjoint sets of modes.**
Source: arXiv:1710.11013, lines 131–140. -/
theorem commute_secondQ_exp_pairingOf_iff (hab : Function.Injective (Sum.elim a b))
    {M : Matrix n n ℂ} {N : Matrix ι ι ℂ} {N' : Matrix κ κ ℂ}
    (hN : M * (1 : Matrix n n ℂ).submatrix id a = (1 : Matrix n n ℂ).submatrix id a * N)
    (hN' : M * (1 : Matrix n n ℂ).submatrix id b = (1 : Matrix n n ℂ).submatrix id b * N')
    (T : Matrix ι κ ℂ) :
    Commute (secondQ M) (IsNilpotent.exp (pairingOf a b T)) ↔ N * T * N'ᵀ = T := by
  refine ⟨fun h ↦ (secondQ_exp_pairingOf_one_eq_iff hab hN hN' T).mp ?_, fun h ↦ ?_⟩
  · rw [← mul_apply_eq_comp, h.eq, mul_apply_eq_comp, secondQ_vacuum]
  · rw [Commute, SemiconjBy, secondQ_mul_exp_pairingOf hN hN', h]

/-- **The changes of modes commuting with a pairing operator of one set of modes**: the condition
constrains the antisymmetric part of the matrix only. Source: arXiv:1710.11013, `transver`,
lines 122–128. -/
theorem commute_secondQ_exp_pairingOf_self_iff (ha : Function.Injective a)
    {M : Matrix n n ℂ} {N : Matrix ι ι ℂ}
    (hN : M * (1 : Matrix n n ℂ).submatrix id a = (1 : Matrix n n ℂ).submatrix id a * N)
    (T : Matrix ι ι ℂ) :
    Commute (secondQ M) (IsNilpotent.exp (pairingOf a a T)) ↔ N * (T - Tᵀ) * Nᵀ = T - Tᵀ := by
  classical
  set P := (1 : Matrix n n ℂ).submatrix id a with hP
  have hPP : Pᵀ * P = 1 := by
    ext i j
    simp [P, Matrix.mul_apply, Matrix.one_apply, ha.eq_iff]
  have hA : P * T * Pᵀ - (P * T * Pᵀ)ᵀ = P * (T - Tᵀ) * Pᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
  have hM : M * (P * (T - Tᵀ) * Pᵀ) * Mᵀ = P * (N * (T - Tᵀ) * Nᵀ) * Pᵀ := by
    calc M * (P * (T - Tᵀ) * Pᵀ) * Mᵀ = (M * P) * (T - Tᵀ) * (M * P)ᵀ := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hN, transpose_mul]; simp only [Matrix.mul_assoc]
  rw [exp_pairingOf, commute_secondQ_gaussianOp_iff, secondQ_gaussianState_eq_iff, ← hP, hA, hM]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h' := congrArg (fun X ↦ Pᵀ * X * P) h
  have key : ∀ X : Matrix ι ι ℂ, Pᵀ * (P * X * Pᵀ) * P = X := fun X ↦ by
    calc Pᵀ * (P * X * Pᵀ) * P = (Pᵀ * P) * X * (Pᵀ * P) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hPP, Matrix.one_mul, Matrix.mul_one]
  simpa only [key] using h'

end Commute

omit [Fintype n] in
/-- A pairing operator of modes of `S` is an even operator of the modes of `S`. -/
theorem pairingOf_mem_evenModeAlgebra {S : Set n} {a : ι → n} {b : κ → n} (ha : ∀ i, a i ∈ S)
    (hb : ∀ j, b j ∈ S) (T : Matrix ι κ ℂ) : pairingOf a b T ∈ evenModeAlgebra S := by
  rw [pairingOf_apply]
  exact Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.sum_mem _ fun j _ ↦ Subalgebra.smul_mem _
    (mul_mem_evenModeAlgebra (cdag_mem_modeAlgebra (ha i)) (cdag_mem_modeAlgebra (hb j))
      (parity_anticomm_cdag _) (parity_anticomm_cdag _)) _

/-- A pairing operator that creates fermions of `S` leaves no component with `S` empty. -/
theorem emptyProj_mul_pairingOf {S : Set n} {a : ι → n} (ha : ∀ i, a i ∈ S) (b : κ → n)
    (T : Matrix ι κ ℂ) : emptyProj S * pairingOf a b T = 0 := by
  rw [pairingOf_apply, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [mul_smul_comm, ← mul_assoc, emptyProj_mul_cdag (ha i), zero_mul, smul_zero]

/-! ### Adjoints -/

/-- **The adjoint of a pairing operator**, `Σ_{ij} T̄_{ij} c_{b(j)} c_{a(i)}`. -/
def pairingOfAdj (a : ι → n) (b : κ → n) (T : Matrix ι κ ℂ) : Module.End ℂ (Fock n) :=
  ∑ i, ∑ j, star (T i j) • (c (b j) * c (a i))

theorem fockInner_pairingOf_left (a : ι → n) (b : κ → n) (T : Matrix ι κ ℂ) (u v : Fock n) :
    fockInner n (pairingOf a b T u) v = fockInner n u (pairingOfAdj a b T v) := by
  simp only [pairingOf_apply, pairingOfAdj, LinearMap.sum_apply, map_sum, LinearMap.smul_apply,
    LinearMap.map_smulₛₗ, mul_apply_eq_comp, fockInner_cdag_left]
  rfl

omit [DecidableEq n] in
/-- **The exponential of an adjoint.** -/
theorem fockInner_exp_left {q q' : Module.End ℂ (Fock n)}
    (h : ∀ u v, fockInner n (q u) v = fockInner n u (q' v)) (hq : IsNilpotent q) :
    IsNilpotent q' ∧ ∀ u v,
      fockInner n (IsNilpotent.exp q u) v = fockInner n u (IsNilpotent.exp q' v) := by
  have hpow : ∀ (k : ℕ) (u v), fockInner n ((q ^ k) u) v = fockInner n u ((q' ^ k) v) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro u v
      rw [pow_succ, pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, h]
  obtain ⟨k, hk⟩ := hq
  have hk' : q' ^ k = 0 := by
    refine LinearMap.ext fun v ↦ ext_fockInner fun u ↦ ?_
    rw [← hpow, hk]
    simp
  refine ⟨⟨k, hk'⟩, fun u v ↦ ?_⟩
  rw [IsNilpotent.exp_eq_sum hk, IsNilpotent.exp_eq_sum hk']
  simp only [LinearMap.sum_apply, map_sum, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Rat.cast_smul_eq_qsmul ℂ, ← Rat.cast_smul_eq_qsmul ℂ, LinearMap.map_smulₛₗ, map_smul,
    LinearMap.smul_apply, hpow]
  simp

omit [Fintype n] [DecidableEq n] in
theorem isNilpotent_pairingOfAdj [Finite n] (a : ι → n) (b : κ → n) (T : Matrix ι κ ℂ) :
    IsNilpotent (pairingOfAdj a b T) := by
  classical
  have := Fintype.ofFinite n
  exact (fockInner_exp_left (fockInner_pairingOf_left a b T) (isNilpotent_pairingOf a b T)).1

/-- **The adjoint of `V = exp(Σ T_{ij} c†_{a(i)} c†_{b(j)})`** for the inner product of the Fock
space is `V† = exp(Σ T̄_{ij} c_{b(j)} c_{a(i)})`. Source: arXiv:1710.11013, lines 131–134. -/
theorem fockInner_exp_pairingOf_left (a : ι → n) (b : κ → n) (T : Matrix ι κ ℂ) (u v : Fock n) :
    fockInner n (IsNilpotent.exp (pairingOf a b T) u) v =
      fockInner n u (IsNilpotent.exp (pairingOfAdj a b T) v) :=
  (fockInner_exp_left (fockInner_pairingOf_left a b T) (isNilpotent_pairingOf a b T)).2 u v

theorem fockInner_exp_pairingOfAdj_left (a : ι → n) (b : κ → n) (T : Matrix ι κ ℂ)
    (u v : Fock n) :
    fockInner n (IsNilpotent.exp (pairingOfAdj a b T) u) v =
      fockInner n u (IsNilpotent.exp (pairingOf a b T) v) := by
  rw [← star_fockInner, ← fockInner_exp_pairingOf_left, star_fockInner]

omit [Fintype n] in
theorem pairingOfAdj_mem_evenModeAlgebra {S : Set n} {a : ι → n} {b : κ → n}
    (ha : ∀ i, a i ∈ S) (hb : ∀ j, b j ∈ S) (T : Matrix ι κ ℂ) :
    pairingOfAdj a b T ∈ evenModeAlgebra S :=
  Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.sum_mem _ fun j _ ↦ Subalgebra.smul_mem _
    (mul_mem_evenModeAlgebra (c_mem_modeAlgebra (hb j)) (c_mem_modeAlgebra (ha i))
      (parity_anticomm_c _) (parity_anticomm_c _)) _

omit [Fintype n] [DecidableEq n] in
/-- The adjoint `V†` fixes the vacuum. -/
theorem exp_pairingOfAdj_one [Finite n] (a : ι → n) (b : κ → n) (T : Matrix ι κ ℂ) :
    IsNilpotent.exp (pairingOfAdj a b T) (1 : Fock n) = 1 := by
  obtain ⟨k, hk⟩ := isNilpotent_pairingOfAdj a b T
  have h1 : pairingOfAdj a b T (1 : Fock n) = 0 := by
    simp [pairingOfAdj, LinearMap.sum_apply, c_one]
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (Nat.le_succ k) hk), Finset.sum_range_succ',
    LinearMap.add_apply, LinearMap.sum_apply, Finset.sum_eq_zero, zero_add]
  · simp
  · intro i _
    rw [LinearMap.smul_apply, pow_succ, mul_apply_eq_comp, h1, map_zero, smul_zero]

/-- **The projector onto the states with empty modes is self-adjoint.** -/
theorem fockInner_emptyProj_left (S : Set n) (u v : Fock n) :
    fockInner n (emptyProj S u) v = fockInner n u (emptyProj S v) := by
  classical
  rw [emptyProj, fockInner_secondQ_left]
  congr 2
  rw [offDiag, diagonal_conjTranspose]
  congr 2
  funext i
  by_cases h : i ∈ S <;> simp [h]

/-! ### The bond projector `V Ω V†` -/

section Bond

variable {S : Set n} {a : ι → n} {b : κ → n}

/-- **The bond projector `ω = V Ω V†` is self-adjoint.** -/
theorem fockInner_bond_left (S : Set n) (a : ι → n) (b : κ → n) (B : Matrix ι κ ℂ)
    (u v : Fock n) :
    fockInner n ((IsNilpotent.exp (pairingOf a b B) * emptyProj S *
        IsNilpotent.exp (pairingOfAdj a b B)) u) v =
      fockInner n u ((IsNilpotent.exp (pairingOf a b B) * emptyProj S *
        IsNilpotent.exp (pairingOfAdj a b B)) v) := by
  simp only [mul_apply_eq_comp, fockInner_exp_pairingOf_left, fockInner_emptyProj_left,
    fockInner_exp_pairingOfAdj_left]

/-- The bond projector sends the vacuum to the bond state `V |Ω⟩`. -/
theorem bond_one (S : Set n) (a : ι → n) (b : κ → n) (B : Matrix ι κ ℂ) :
    (IsNilpotent.exp (pairingOf a b B) * emptyProj S *
        IsNilpotent.exp (pairingOfAdj a b B)) (1 : Fock n) =
      IsNilpotent.exp (pairingOf a b B) 1 := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, exp_pairingOfAdj_one, emptyProj_vacuum]

variable (hab : Function.Injective (Sum.elim a b)) {M : Matrix n n ℂ} {N : Matrix ι ι ℂ}
  {N' : Matrix κ κ ℂ}

include hab

/-- **`Λ(M) ω = ω` if and only if `N B N'ᵀ = B`**, for a matrix `M` that acts on the modes `a` by
`N`, on the modes `b` by `N'` and trivially off `S`. -/
theorem secondQ_mul_bond_iff (hM : IsOneOn M Sᶜ)
    (hN : M * (1 : Matrix n n ℂ).submatrix id a = (1 : Matrix n n ℂ).submatrix id a * N)
    (hN' : M * (1 : Matrix n n ℂ).submatrix id b = (1 : Matrix n n ℂ).submatrix id b * N')
    (B : Matrix ι κ ℂ) :
    secondQ M * (IsNilpotent.exp (pairingOf a b B) * emptyProj S *
        IsNilpotent.exp (pairingOfAdj a b B)) =
      IsNilpotent.exp (pairingOf a b B) * emptyProj S * IsNilpotent.exp (pairingOfAdj a b B) ↔
      N * B * N'ᵀ = B := by
  refine ⟨fun h ↦ (secondQ_exp_pairingOf_one_eq_iff hab hN hN' B).mp ?_, fun h ↦ ?_⟩
  · have h1 := LinearMap.congr_fun h 1
    rwa [mul_apply_eq_comp, bond_one] at h1
  · have h1 := ((commute_secondQ_exp_pairingOf_iff hab hN hN' B).mpr h).eq
    rw [← mul_assoc, ← mul_assoc, h1, mul_assoc _ (secondQ M), secondQ_mul_emptyProj hM]

/-- **`ω Λ(M) = ω` if and only if `N† B N̄' = B`.** This is the condition on the bond matrix under
which the bond projector absorbs a transformation of its modes. Source: arXiv:1710.11013,
`translink`, lines 134–140. -/
theorem bond_mul_secondQ_iff (hM : IsOneOn M Sᶜ)
    (hN : Mᴴ * (1 : Matrix n n ℂ).submatrix id a = (1 : Matrix n n ℂ).submatrix id a * Nᴴ)
    (hN' : Mᴴ * (1 : Matrix n n ℂ).submatrix id b = (1 : Matrix n n ℂ).submatrix id b * N'ᴴ)
    (B : Matrix ι κ ℂ) :
    IsNilpotent.exp (pairingOf a b B) * emptyProj S * IsNilpotent.exp (pairingOfAdj a b B) *
        secondQ M =
      IsNilpotent.exp (pairingOf a b B) * emptyProj S * IsNilpotent.exp (pairingOfAdj a b B) ↔
      Nᴴ * B * N'.map star = B := by
  have hM' : IsOneOn Mᴴ Sᶜ := fun i hi j ↦ by
    have := hM i hi j
    constructor
    · rw [conjTranspose_apply, this.2, Matrix.one_apply, Matrix.one_apply]
      simp [apply_ite star, eq_comm]
    · rw [conjTranspose_apply, this.1, Matrix.one_apply, Matrix.one_apply]
      simp [apply_ite star, eq_comm]
  rw [show N'.map star = N'ᴴᵀ from rfl, ← secondQ_mul_bond_iff hab hM' hN hN' B]
  set ω := IsNilpotent.exp (pairingOf a b B) * emptyProj S *
    IsNilpotent.exp (pairingOfAdj a b B) with hω
  have hadj : ∀ u v, fockInner n (ω u) v = fockInner n u (ω v) := fockInner_bond_left S a b B
  constructor
  · intro h
    refine LinearMap.ext fun v ↦ ext_fockInner fun u ↦ ?_
    rw [mul_apply_eq_comp, ← fockInner_secondQ_left, ← hadj, ← mul_apply_eq_comp, h, hadj]
  · intro h
    refine LinearMap.ext fun v ↦ ext_fockInner fun u ↦ ?_
    rw [mul_apply_eq_comp, ← hadj, ← conjTranspose_conjTranspose M, ← fockInner_secondQ_left,
      ← mul_apply_eq_comp, h, hadj]

/-- **The bond projector commutes with a transformation of its modes if and only if it is fixed by
it from the left and from the right**: `Λ(M) ω = ω Λ(M)` if and only if `N B N'ᵀ = B` and
`N† B N̄' = B`. For unitary `N`, `N'` the second condition is that for `N⁻¹`, `N'⁻¹` and follows
from the first. Source: arXiv:1710.11013, `translink`, lines 134–140. -/
theorem commute_secondQ_bond_iff (hM : IsOneOn M Sᶜ)
    (h₁ : M * (1 : Matrix n n ℂ).submatrix id a = (1 : Matrix n n ℂ).submatrix id a * N)
    (h₂ : M * (1 : Matrix n n ℂ).submatrix id b = (1 : Matrix n n ℂ).submatrix id b * N')
    (h₃ : Mᴴ * (1 : Matrix n n ℂ).submatrix id a = (1 : Matrix n n ℂ).submatrix id a * Nᴴ)
    (h₄ : Mᴴ * (1 : Matrix n n ℂ).submatrix id b = (1 : Matrix n n ℂ).submatrix id b * N'ᴴ)
    (B : Matrix ι κ ℂ) :
    Commute (secondQ M) (IsNilpotent.exp (pairingOf a b B) * emptyProj S *
        IsNilpotent.exp (pairingOfAdj a b B)) ↔
      N * B * N'ᵀ = B ∧ Nᴴ * B * N'.map star = B := by
  constructor
  · intro h
    have h1 := LinearMap.congr_fun h.eq 1
    rw [mul_apply_eq_comp, bond_one, mul_apply_eq_comp, secondQ_vacuum, bond_one] at h1
    have h2 := (secondQ_exp_pairingOf_one_eq_iff hab h₁ h₂ B).mp h1
    refine ⟨h2, (bond_mul_secondQ_iff hab hM h₃ h₄ B).mp ?_⟩
    rw [← h.eq, (secondQ_mul_bond_iff hab hM h₁ h₂ B).mpr h2]
  · rintro ⟨h1, h2⟩
    rw [Commute, SemiconjBy, (secondQ_mul_bond_iff hab hM h₁ h₂ B).mpr h1,
      (bond_mul_secondQ_iff hab hM h₃ h₄ B).mpr h2]

end Bond

end FermionFock

end LGT

end
