/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockInner
import LGTLean.Realization.FermionFockModes
import LGTLean.Realization.FermionPairing

/-!
# Pairing operators of some of the modes, their adjoints and the bond projectors

Let `a : ι → n` pick out some of the modes `n`, let `T` be a matrix of these modes, and let
`V = exp(Σ_{ij} T_{ij} c†_{a(i)} c†_{a(j)})`. Let `M` be a change of the modes `a`, that is, a
matrix that is the identity off these modes, with block `N`. This file computes

* `Λ(M)` commutes with `V` if and only if `N (T - Tᵀ) Nᵀ = T - Tᵀ`
  (`LGT.FermionFock.commute_secondQ_exp_pairingOf_iff`);
* the adjoint `V† = exp(Σ_{ij} T̄_{ij} c_{a(j)} c_{a(i)})` for the inner product of the Fock space
  (`LGT.FermionFock.fockInner_exp_pairingOf_left`);
* the projector `ω = V Ω V†` onto the state `V |Ω⟩` of the modes `a`, with `Ω` the projector onto
  the states with these modes empty: `ω Λ(M) = ω` if and only if `N† (T - Tᵀ) N̄ = T - Tᵀ`
  (`LGT.FermionFock.bond_mul_secondQ_iff`), and `Λ(M) ω = ω Λ(M)` if and only if in addition
  `N (T - Tᵀ) Nᵀ = T - Tᵀ` (`LGT.FermionFock.commute_secondQ_bond_iff`). For unitary `N` either
  condition for all matrices of a group implies the other;
* the product of such projectors for disjoint sets of modes is the projector of the union
  (`LGT.FermionFock.noncommProd_bond`).

The changes of modes are arbitrary matrices, not assumed unitary or invertible. This file mentions
no gauge theory; it belongs in QICLean with the Fock space.

Sources: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, `transver` and `translink`, lines 118–140;
Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 122–178.

## Main definitions

* `LGT.FermionFock.pairingOfAdj` — the adjoint of `Σ_{ij} T_{ij} c†_{a(i)} c†_{b(j)}`.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [DecidableEq n] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Changes of modes commuting with a pairing operator -/

omit [Fintype n] in
theorem IsOneOn.conjTranspose {M : Matrix n n ℂ} {S : Set n} (hM : IsOneOn M S) :
    IsOneOn Mᴴ S := fun i hi j ↦ by
  have := hM i hi j
  constructor
  · rw [conjTranspose_apply, this.2, Matrix.one_apply, Matrix.one_apply]
    simp [apply_ite star, eq_comm]
  · rw [conjTranspose_apply, this.1, Matrix.one_apply, Matrix.one_apply]
    simp [apply_ite star, eq_comm]

/-- A matrix that is the identity off the modes `a` maps them among themselves by its block. -/
theorem mul_submatrix_one_of_isOneOn {a : ι → n} (ha : Function.Injective a) {M : Matrix n n ℂ}
    (hM : IsOneOn M (Set.range a)ᶜ) :
    M * (1 : Matrix n n ℂ).submatrix id a =
      (1 : Matrix n n ℂ).submatrix id a * M.submatrix a a := by
  classical
  ext i p
  have h1 : (M * (1 : Matrix n n ℂ).submatrix id a) i p = M i (a p) := by
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [h1, Matrix.mul_apply]
  by_cases hi : i ∈ Set.range a
  · obtain ⟨q, rfl⟩ := hi
    rw [Finset.sum_eq_single q]
    · change _ = (1 : Matrix n n ℂ) (a q) (a q) * _
      rw [Matrix.one_apply_eq, one_mul, submatrix_apply]
    · intro q' _ hq
      simp [ha.eq_iff, Ne.symm hq]
    · simp
  · rw [(hM i hi (a p)).1, Matrix.one_apply_ne fun h ↦ hi ⟨p, h.symm⟩, Finset.sum_eq_zero]
    intro q _
    simp [show i ≠ a q from fun h ↦ hi ⟨q, h.symm⟩]

/-- **The changes of modes fixing the pairing state of some of the modes**: the condition
constrains the antisymmetric part of the matrix only. -/
theorem secondQ_exp_pairingOf_one_eq_iff {a : ι → n} (ha : Function.Injective a)
    {M : Matrix n n ℂ} (hM : IsOneOn M (Set.range a)ᶜ) (T : Matrix ι ι ℂ) :
    secondQ M (IsNilpotent.exp (pairingOf a a T) 1) = IsNilpotent.exp (pairingOf a a T) 1 ↔
      M.submatrix a a * (T - Tᵀ) * (M.submatrix a a)ᵀ = T - Tᵀ := by
  classical
  set P := (1 : Matrix n n ℂ).submatrix id a with hP
  set N := M.submatrix a a
  have hPP : Pᵀ * P = 1 := by
    ext i j
    simp [P, Matrix.mul_apply, Matrix.one_apply, ha.eq_iff]
  have hA : P * T * Pᵀ - (P * T * Pᵀ)ᵀ = P * (T - Tᵀ) * Pᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc]
  have hM' : M * (P * (T - Tᵀ) * Pᵀ) * Mᵀ = P * (N * (T - Tᵀ) * Nᵀ) * Pᵀ := by
    calc M * (P * (T - Tᵀ) * Pᵀ) * Mᵀ = (M * P) * (T - Tᵀ) * (M * P)ᵀ := by
          rw [transpose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hP, mul_submatrix_one_of_isOneOn ha hM, transpose_mul]
          simp only [N, Matrix.mul_assoc]
  rw [exp_pairingOf, ← hP]
  refine (secondQ_gaussianState_eq_iff M _).trans ?_
  rw [hA, hM']
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h' := congrArg (fun X ↦ Pᵀ * X * P) h
  have key : ∀ X : Matrix ι ι ℂ, Pᵀ * (P * X * Pᵀ) * P = X := fun X ↦ by
    calc Pᵀ * (P * X * Pᵀ) * P = (Pᵀ * P) * X * (Pᵀ * P) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [hPP, Matrix.one_mul, Matrix.mul_one]
  simpa only [key] using h'

/-- A change of modes commutes with a pairing operator if and only if it fixes the pairing
state. -/
theorem commute_secondQ_exp_pairingOf_iff_apply_one (a : ι → n) (b : κ → n) (M : Matrix n n ℂ)
    (T : Matrix ι κ ℂ) :
    Commute (secondQ M) (IsNilpotent.exp (pairingOf a b T)) ↔
      secondQ M (IsNilpotent.exp (pairingOf a b T) 1) = IsNilpotent.exp (pairingOf a b T) 1 := by
  rw [exp_pairingOf]
  exact commute_secondQ_gaussianOp_iff M _

/-- **The changes of modes commuting with a pairing operator of some of the modes.** Source:
arXiv:1710.11013, `transver`, lines 122–128. -/
theorem commute_secondQ_exp_pairingOf_iff {a : ι → n} (ha : Function.Injective a)
    {M : Matrix n n ℂ} (hM : IsOneOn M (Set.range a)ᶜ) (T : Matrix ι ι ℂ) :
    Commute (secondQ M) (IsNilpotent.exp (pairingOf a a T)) ↔
      M.submatrix a a * (T - Tᵀ) * (M.submatrix a a)ᵀ = T - Tᵀ :=
  (commute_secondQ_exp_pairingOf_iff_apply_one a a M T).trans
    (secondQ_exp_pairingOf_one_eq_iff ha hM T)

omit [Fintype n] in
/-- A pairing operator of modes of `S` is an even operator of the modes of `S`. -/
theorem pairingOf_mem_evenModeAlgebra {S : Set n} {a : ι → n} {b : κ → n} (ha : ∀ i, a i ∈ S)
    (hb : ∀ j, b j ∈ S) (T : Matrix ι κ ℂ) : pairingOf a b T ∈ evenModeAlgebra S := by
  rw [pairingOf_apply]
  exact Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.sum_mem _ fun j _ ↦ Subalgebra.smul_mem _
    (mul_mem_evenModeAlgebra (cdag_mem_modeAlgebra (ha i)) (cdag_mem_modeAlgebra (hb j))
      (parity_anticomm_cdag _) (parity_anticomm_cdag _)) _

omit [Fintype n] in
/-- The exponential of an even operator of `S` is an even operator of `S`. -/
theorem exp_mem_evenModeAlgebra {S : Set n} {q : Module.End ℂ (Fock n)}
    (hq : q ∈ evenModeAlgebra S) : IsNilpotent.exp q ∈ evenModeAlgebra S := by
  rw [IsNilpotent.exp]
  refine Subalgebra.sum_mem _ fun i _ ↦ ?_
  rw [← Rat.cast_smul_eq_qsmul ℂ]
  exact Subalgebra.smul_mem _ (pow_mem hq i) _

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

/-- **`Λ(M) ω = ω` if and only if `Λ(M)` fixes the bond state.** -/
theorem secondQ_mul_bond_iff_apply_one {M : Matrix n n ℂ} (hM : IsOneOn M Sᶜ) (a : ι → n)
    (b : κ → n) (B : Matrix ι κ ℂ) :
    secondQ M * (IsNilpotent.exp (pairingOf a b B) * emptyProj S *
        IsNilpotent.exp (pairingOfAdj a b B)) =
      IsNilpotent.exp (pairingOf a b B) * emptyProj S * IsNilpotent.exp (pairingOfAdj a b B) ↔
      secondQ M (IsNilpotent.exp (pairingOf a b B) 1) = IsNilpotent.exp (pairingOf a b B) 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := LinearMap.congr_fun h 1
    rwa [mul_apply_eq_comp, bond_one] at h1
  · have h1 := ((commute_secondQ_exp_pairingOf_iff_apply_one a b M B).mpr h).eq
    rw [← mul_assoc, ← mul_assoc, h1, mul_assoc _ (secondQ M), secondQ_mul_emptyProj hM]

/-- **`ω Λ(M) = ω` if and only if `Λ(M†)` fixes the bond state.** -/
theorem bond_mul_secondQ_iff_apply_one {M : Matrix n n ℂ} (hM : IsOneOn M Sᶜ) (a : ι → n)
    (b : κ → n) (B : Matrix ι κ ℂ) :
    IsNilpotent.exp (pairingOf a b B) * emptyProj S * IsNilpotent.exp (pairingOfAdj a b B) *
        secondQ M =
      IsNilpotent.exp (pairingOf a b B) * emptyProj S * IsNilpotent.exp (pairingOfAdj a b B) ↔
      secondQ Mᴴ (IsNilpotent.exp (pairingOf a b B) 1) = IsNilpotent.exp (pairingOf a b B) 1 := by
  rw [← secondQ_mul_bond_iff_apply_one hM.conjTranspose a b B]
  have hadj := fockInner_bond_left S a b B
  set ω := IsNilpotent.exp (pairingOf a b B) * emptyProj S *
    IsNilpotent.exp (pairingOfAdj a b B)
  constructor
  · intro h
    refine LinearMap.ext fun v ↦ ext_fockInner fun u ↦ ?_
    rw [mul_apply_eq_comp, ← fockInner_secondQ_left, ← hadj, ← mul_apply_eq_comp, h, hadj]
  · intro h
    refine LinearMap.ext fun v ↦ ext_fockInner fun u ↦ ?_
    rw [mul_apply_eq_comp, ← hadj, ← conjTranspose_conjTranspose M, ← fockInner_secondQ_left,
      ← mul_apply_eq_comp, h, hadj]

/-- **`ω Λ(M) = ω` if and only if `N† (B - Bᵀ) N̄ = B - Bᵀ`**, with `N` the block of `M` of the
modes of the bond. This is the condition under which the bond projector absorbs a transformation
of its modes. Source: arXiv:1710.11013, `translink`, lines 134–140. -/
theorem bond_mul_secondQ_iff (ha : Function.Injective a) {M : Matrix n n ℂ}
    (hM : IsOneOn M (Set.range a)ᶜ) (B : Matrix ι ι ℂ) :
    IsNilpotent.exp (pairingOf a a B) * emptyProj (Set.range a) *
        IsNilpotent.exp (pairingOfAdj a a B) * secondQ M =
      IsNilpotent.exp (pairingOf a a B) * emptyProj (Set.range a) *
        IsNilpotent.exp (pairingOfAdj a a B) ↔
      (M.submatrix a a)ᴴ * (B - Bᵀ) * (M.submatrix a a).map star = B - Bᵀ :=
  (bond_mul_secondQ_iff_apply_one hM a a B).trans
    (secondQ_exp_pairingOf_one_eq_iff ha hM.conjTranspose B)

/-- **The bond projector commutes with a transformation of its modes if and only if the
transformation and its adjoint fix the bond state**: `Λ(M) ω = ω Λ(M)` if and only if
`N (B - Bᵀ) Nᵀ = B - Bᵀ` and `N† (B - Bᵀ) N̄ = B - Bᵀ`. For unitary `N` the second condition is
that for `N⁻¹` and follows from the first. Source: arXiv:1710.11013, `translink`,
lines 134–140. -/
theorem commute_secondQ_bond_iff (ha : Function.Injective a) {M : Matrix n n ℂ}
    (hM : IsOneOn M (Set.range a)ᶜ) (B : Matrix ι ι ℂ) :
    Commute (secondQ M) (IsNilpotent.exp (pairingOf a a B) * emptyProj (Set.range a) *
        IsNilpotent.exp (pairingOfAdj a a B)) ↔
      M.submatrix a a * (B - Bᵀ) * (M.submatrix a a)ᵀ = B - Bᵀ ∧
        (M.submatrix a a)ᴴ * (B - Bᵀ) * (M.submatrix a a).map star = B - Bᵀ := by
  rw [← bond_mul_secondQ_iff ha hM, ← secondQ_exp_pairingOf_one_eq_iff ha hM]
  constructor
  · intro h
    have h1 := LinearMap.congr_fun h.eq 1
    rw [mul_apply_eq_comp, bond_one, mul_apply_eq_comp, secondQ_apply_one, bond_one] at h1
    refine ⟨h1, ?_⟩
    rw [← h.eq, (secondQ_mul_bond_iff_apply_one hM a a B).mpr h1]
  · rintro ⟨h1, h2⟩
    rw [Commute, SemiconjBy, (secondQ_mul_bond_iff_apply_one hM a a B).mpr h1, h2]

end Bond

/-! ### Products over disjoint sets of modes -/

/-- **The product of pairing operators** is the pairing operator of the sum of the matrices. -/
theorem noncommProd_gaussianOp {β : Type*} (t : Finset β) (T : β → Matrix n n ℂ)
    (comm : (t : Set β).Pairwise fun x y ↦ Commute (gaussianOp (T x)) (gaussianOp (T y))) :
    t.noncommProd (fun x ↦ gaussianOp (T x)) comm = gaussianOp (∑ x ∈ t, T x) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty, Finset.sum_empty, gaussianOp_zero]
  | insert x t hx ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hx, Finset.sum_insert hx, gaussianOp_add, ih]

/-- **The product of the bond projectors of disjoint sets of modes** `S e` is the bond projector
of their union: `∏_e e^{q_e} Ω_{S_e} e^{q'_e} = e^{Σ q_e} Ω_{⋃ S_e} e^{Σ q'_e}` for even nilpotent
operators `q_e`, `q'_e` of the modes of `S e`. -/
theorem noncommProd_bond {β : Type*} (t : Finset β) {S : β → Set n}
    (hS : Pairwise fun e e' ↦ Disjoint (S e) (S e')) {q q' : β → Module.End ℂ (Fock n)}
    (hq : ∀ e, q e ∈ evenModeAlgebra (S e)) (hq' : ∀ e, q' e ∈ evenModeAlgebra (S e))
    (hn : ∀ e, IsNilpotent (q e)) (hn' : ∀ e, IsNilpotent (q' e))
    (comm : (t : Set β).Pairwise fun e e' ↦
      Commute (IsNilpotent.exp (q e) * emptyProj (S e) * IsNilpotent.exp (q' e))
        (IsNilpotent.exp (q e') * emptyProj (S e') * IsNilpotent.exp (q' e'))) :
    IsNilpotent (∑ e ∈ t, q e) ∧ IsNilpotent (∑ e ∈ t, q' e) ∧
    t.noncommProd (fun e ↦ IsNilpotent.exp (q e) * emptyProj (S e) * IsNilpotent.exp (q' e))
        comm =
      IsNilpotent.exp (∑ e ∈ t, q e) * emptyProj (⋃ e ∈ t, S e) *
        IsNilpotent.exp (∑ e ∈ t, q' e) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h : emptyProj (∅ : Set n) = 1 := by
      rw [emptyProj, offDiag, Set.compl_empty, Set.indicator_univ, diagonal_one', secondQ_one]
    simp [h]
  | insert x t hx ih =>
    obtain ⟨h1, h2, h3⟩ := ih (comm.mono (by simp))
    have hU : Disjoint (S x) (⋃ e ∈ t, S e) := by
      simp only [Set.disjoint_iUnion_right]
      exact fun e he ↦ hS fun h ↦ hx (h ▸ he)
    have hsub : ∀ {p : β → Module.End ℂ (Fock n)}, (∀ e, p e ∈ evenModeAlgebra (S e)) →
        ∑ e ∈ t, p e ∈ evenModeAlgebra (⋃ e ∈ t, S e) := fun hp ↦
      Subalgebra.sum_mem _ fun e he ↦
        evenModeAlgebra_mono (Set.subset_biUnion_of_mem (u := S) he) (hp e)
    have hc : ∀ {y z : Module.End ℂ (Fock n)}, y ∈ evenModeAlgebra (S x) →
        z ∈ evenModeAlgebra (⋃ e ∈ t, S e) → Commute y z := fun hy hz ↦
      commute_of_mem_evenModeAlgebra hU hy (mem_evenModeAlgebra_iff.mp hz).1
    have c1 := hc (hq x) (hsub hq)
    have c2 := hc (hq' x) (hsub hq')
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.sum_insert hx]
      exact c1.isNilpotent_add (hn x) h1
    · rw [Finset.sum_insert hx]
      exact c2.isNilpotent_add (hn' x) h2
    · rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hx, h3, Finset.sum_insert hx,
        Finset.sum_insert hx, IsNilpotent.exp_add_of_commute c1 (hn x) h1,
        IsNilpotent.exp_add_of_commute c2 (hn' x) h2, Finset.set_biUnion_insert,
        ← emptyProj_mul_emptyProj]
      have e1 := hc (hq' x) (exp_mem_evenModeAlgebra (hsub hq))
      have e1' := hc (exp_mem_evenModeAlgebra (hq' x)) (exp_mem_evenModeAlgebra (hsub hq))
      have e2 := hc (exp_mem_evenModeAlgebra (hq' x)) (emptyProj_mem_evenModeAlgebra _)
      have e3 := hc (emptyProj_mem_evenModeAlgebra _) (exp_mem_evenModeAlgebra (hsub hq))
      simp only [mul_assoc]
      rw [e1'.left_comm, e2.left_comm, e3.left_comm]

end FermionFock

end LGT

end
