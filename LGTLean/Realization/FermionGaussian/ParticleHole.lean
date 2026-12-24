/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.BondContraction
import LGTLean.Realization.FermionGaussian.DirectSum
import LGTLean.Realization.FermionGaussian.GaussianNorm

/-!
# The exchange of particles and holes on a set of modes

Let `s` be a set of modes. The product `X` of the Majorana operators `c_a + c†_a`, `a ∈ s`, is an
isometry of the Fock space that exchanges `c_a` with `c†_a` for `a ∈ s` and preserves the other
modes, up to signs (`LGT.FermionFock.particleHole_mul_c`). It maps a pairing state to a pairing
state. Let `W = T - Tᵀ` be the antisymmetric matrix of `ψ_T = exp(Σ_{ij} T_{ij} c†_i c†_j) |Ω⟩`, let
`E` be the projection on the modes of `s` and `F = 1 - E`. If `F + W E` is invertible, then

`X ψ_T = z ψ_{T'}` with `T' - T'ᵀ = (F + W E)⁻¹ (W F + E)`, `z ≠ 0`

(`LGT.FermionFock.exists_particleHole_gaussianState`), and `‖z‖⁴ = |det (F + W E)|²`. In the block
form with respect to the modes outside and inside `s`,

`W = [[P, Q], [-Qᵀ, D]]`, `W' = [[P + Q D⁻¹ Qᵀ, -Q D⁻¹], [-D⁻¹ Qᵀ, D⁻¹]]`;

if `s` consists of all modes, then `W' = W⁻¹` (`LGT.FermionFock.holeMatrix_univ`).

Consequently the contraction of a pairing state with a pairing state of the virtual modes may be
computed with the transformed matrices
(`LGT.FermionFock.exists_contract_gaussianState_eq_smul`):

`⟨ψ_{L B Lᵀ}|ψ_T⟩ = z \overline{det L} ⟨ψ_{L^{-ᵀ} B' L⁻¹}|ψ_{T'}⟩` with `B' - B'ᵀ = (B - Bᵀ)⁻¹`,

where `z ≠ 0` does not depend on `L`. A gauge field on the bonds enters through `L`, so that for
gauge transformations of determinant one the two families of states are proportional.

Nothing in this file refers to gauge theory; it belongs in QICLean.

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, lines 1103–1183, for the
virtual modes of an `SU(2)` state without matter and a real matrix `T`, by a singular value
decomposition. The proof here characterizes the states by their annihilators.

## Main definitions

* `LGT.FermionFock.particleHole` — the product of the Majorana operators of a list of modes.
* `LGT.FermionFock.holeMatrix` — the matrix `(F + W E)⁻¹ (W F + E)`.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [DecidableEq n]

/-! ### The operator -/

/-- **The exchange of particles and holes** on the modes of a list: the product of their Majorana
operators `c_a + c†_a`. -/
def particleHole (L : List n) : Module.End ℂ (Fock n) :=
  (L.map majorana).prod

@[simp]
theorem particleHole_nil : particleHole ([] : List n) = 1 := rfl

theorem particleHole_cons (a : n) (L : List n) :
    particleHole (a :: L) = majorana a * particleHole L :=
  List.prod_cons

theorem particleHole_append (L L' : List n) :
    particleHole (L ++ L') = particleHole L * particleHole L' := by
  rw [particleHole, List.map_append, List.prod_append]
  rfl

private theorem majorana_mul_c_self (a : n) : majorana a * c a = cdag a * majorana a := by
  rw [majorana, add_mul, mul_add, c_mul_self, cdag_mul_self, zero_add, add_zero]

private theorem majorana_mul_cdag_self (a : n) : majorana a * cdag a = c a * majorana a := by
  rw [majorana, add_mul, mul_add, c_mul_self, cdag_mul_self, zero_add, add_zero]

/-- The exchange of particles and holes maps `c_a` to `∓ c†_a` for the modes of the list and to
`± c_a` for the others. -/
theorem particleHole_mul_c {L : List n} (hL : L.Nodup) (a : n) :
    particleHole L * c a =
      (-1 : ℂ) ^ L.length • ((if a ∈ L then -cdag a else c a) * particleHole L) := by
  induction L with
  | nil => simp
  | cons b L ih =>
    obtain ⟨hb, hL⟩ := List.nodup_cons.mp hL
    rw [particleHole_cons, mul_assoc, ih hL, mul_smul_comm, ← mul_assoc, List.length_cons, pow_succ]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_right hb, ite_eq_left List.mem_cons_self, majorana_mul_c_self]
      simp [mul_assoc]
    · by_cases ha : a ∈ L
      · rw [ite_eq_left ha, ite_eq_left (List.mem_cons_of_mem b ha), mul_neg,
          majorana_anticomm_cdag (Ne.symm hab)]
        simp [mul_assoc]
      · rw [ite_eq_right ha, ite_eq_right (by simp [hab, ha]), majorana_anticomm_c (Ne.symm hab)]
        simp [mul_assoc]

/-- The exchange of particles and holes maps `c†_a` to `∓ c_a` for the modes of the list and to
`± c†_a` for the others. -/
theorem particleHole_mul_cdag {L : List n} (hL : L.Nodup) (a : n) :
    particleHole L * cdag a =
      (-1 : ℂ) ^ L.length • ((if a ∈ L then -c a else cdag a) * particleHole L) := by
  induction L with
  | nil => simp
  | cons b L ih =>
    obtain ⟨hb, hL⟩ := List.nodup_cons.mp hL
    rw [particleHole_cons, mul_assoc, ih hL, mul_smul_comm, ← mul_assoc, List.length_cons, pow_succ]
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_right hb, ite_eq_left List.mem_cons_self, majorana_mul_cdag_self]
      simp [mul_assoc]
    · by_cases ha : a ∈ L
      · rw [ite_eq_left ha, ite_eq_left (List.mem_cons_of_mem b ha), mul_neg,
          majorana_anticomm_c (Ne.symm hab)]
        simp [mul_assoc]
      · rw [ite_eq_right ha, ite_eq_right (by simp [hab, ha]), majorana_anticomm_cdag (Ne.symm hab)]
        simp [mul_assoc]

theorem parity_particleHole (L : List n) (v : Fock n) :
    parity (particleHole L v) = (-1 : ℂ) ^ L.length • particleHole L (parity v) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h : ∀ u : Fock n, parity (majorana a u) = -majorana a (parity u) := fun u ↦ by
      have h1 := LinearMap.congr_fun (parity_anticomm_c a) u
      have h2 := LinearMap.congr_fun (parity_anticomm_cdag a) u
      simp only [mul_apply_eq_comp, LinearMap.neg_apply] at h1 h2
      rw [majorana, LinearMap.add_apply, map_add, h1, h2, LinearMap.add_apply, neg_add]
    rw [particleHole_cons, mul_apply_eq_comp, h, ih, map_smul, mul_apply_eq_comp, List.length_cons,
      pow_succ, mul_neg_one, neg_smul]

section Fintype

variable [Fintype n]

theorem fockInner_particleHole_left (L : List n) (u v : Fock n) :
    fockInner n (particleHole L u) v = fockInner n u (particleHole L.reverse v) := by
  induction L generalizing v with
  | nil => rfl
  | cons a L ih =>
    rw [particleHole_cons, mul_apply_eq_comp, fockInner_majorana_left, ih, List.reverse_cons,
      particleHole_append, mul_apply_eq_comp, particleHole_cons, particleHole_nil, mul_one]

omit [Fintype n] in
theorem particleHole_reverse_mul_self (L : List n) :
    particleHole L.reverse * particleHole L = 1 := by
  induction L with
  | nil => exact one_mul 1
  | cons a L ih =>
    rw [List.reverse_cons, particleHole_append, particleHole_cons, particleHole_cons,
      particleHole_nil, mul_one, mul_assoc, ← mul_assoc (majorana a), majorana_mul_self, one_mul,
      ih]

/-- **The exchange of particles and holes is an isometry.** -/
theorem fockInner_particleHole (L : List n) (u v : Fock n) :
    fockInner n (particleHole L u) (particleHole L v) = fockInner n u v := by
  rw [fockInner_particleHole_left, ← mul_apply_eq_comp, particleHole_reverse_mul_self,
    one_apply_eq_self]

omit [Fintype n] in
theorem particleHole_ne_zero (L : List n) {v : Fock n} (hv : v ≠ 0) : particleHole L v ≠ 0 :=
  fun h ↦ hv (by
    have h1 := LinearMap.congr_fun (particleHole_reverse_mul_self L) v
    rwa [mul_apply_eq_comp, h, map_zero, one_apply_eq_self, eq_comm] at h1)

/-! ### The matrices -/

/-- The projection on the modes of `s`. -/
def modeProj (s : Finset n) : Matrix n n ℂ :=
  diagonal fun a ↦ if a ∈ s then 1 else 0

/-- The matrix `F + W E`, with `E` the projection on the modes of `s` and `F = 1 - E`. -/
def holeDenom (s : Finset n) (W : Matrix n n ℂ) : Matrix n n ℂ :=
  1 - modeProj s + W * modeProj s

/-- The matrix `W F + E`, with `E` the projection on the modes of `s` and `F = 1 - E`. -/
def holeNumer (s : Finset n) (W : Matrix n n ℂ) : Matrix n n ℂ :=
  W * (1 - modeProj s) + modeProj s

/-- **The antisymmetric matrix of a pairing state after the exchange of particles and holes** on the
modes of `s`, `(F + W E)⁻¹ (W F + E)`. -/
def holeMatrix (s : Finset n) (W : Matrix n n ℂ) : Matrix n n ℂ :=
  (holeDenom s W)⁻¹ * holeNumer s W

theorem modeProj_mul_self (s : Finset n) : modeProj s * modeProj s = modeProj s := by
  rw [modeProj, diagonal_mul_diagonal]
  congr 1
  funext a
  split_ifs <;> simp

omit [Fintype n] in
theorem modeProj_transpose (s : Finset n) : (modeProj s)ᵀ = modeProj s :=
  diagonal_transpose _

omit [Fintype n] in
theorem modeProj_conjTranspose (s : Finset n) : (modeProj s)ᴴ = modeProj s := by
  rw [modeProj, diagonal_conjTranspose]
  congr 1
  funext a
  rw [Pi.star_apply]
  split_ifs <;> simp

@[simp]
theorem modeProj_univ : modeProj (Finset.univ : Finset n) = 1 := by
  simp [modeProj]

variable {s : Finset n} {W W' : Matrix n n ℂ}

theorem holeDenom_mul_holeMatrix (h : IsUnit (holeDenom s W).det) :
    holeDenom s W * holeMatrix s W = holeNumer s W := by
  rw [holeMatrix, ← Matrix.mul_assoc, mul_nonsing_inv _ h, Matrix.one_mul]

theorem eq_holeMatrix (h : IsUnit (holeDenom s W).det)
    (h' : holeDenom s W * W' = holeNumer s W) : W' = holeMatrix s W := by
  rw [holeMatrix, ← h', ← Matrix.mul_assoc, nonsing_inv_mul _ h, Matrix.one_mul]

/-- If the equation of the transformed matrix has a solution, then `F + W E` is invertible. -/
theorem isUnit_det_holeDenom_of_mul (h : holeDenom s W * W' = holeNumer s W) :
    IsUnit (holeDenom s W).det := by
  have h1 : (1 - modeProj s) * modeProj s = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, modeProj_mul_self, sub_self]
  have h2 : holeDenom s W * (W' * modeProj s + (1 - modeProj s)) = 1 := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, h, holeNumer, holeDenom, Matrix.add_mul,
      Matrix.mul_assoc, h1, Matrix.mul_zero, zero_add, modeProj_mul_self, Matrix.add_mul,
      Matrix.mul_assoc W, Matrix.mul_sub (modeProj s), Matrix.mul_one, modeProj_mul_self, sub_self,
      Matrix.mul_zero, add_zero, Matrix.mul_sub, Matrix.mul_one, h1, sub_zero, add_sub_cancel]
  have h3 := congrArg det h2
  rw [det_mul, det_one] at h3
  exact IsUnit.of_mul_eq_one _ h3

@[simp]
theorem holeDenom_univ (W : Matrix n n ℂ) : holeDenom Finset.univ W = W := by
  simp [holeDenom]

/-- **If all modes are exchanged, the matrix is replaced by its inverse.** -/
@[simp]
theorem holeMatrix_univ (W : Matrix n n ℂ) : holeMatrix Finset.univ W = W⁻¹ := by
  simp [holeMatrix, holeNumer]

private theorem one_sub_modeProj_mul (s : Finset n) : (1 - modeProj s) * modeProj s = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, modeProj_mul_self, sub_self]

private theorem modeProj_mul_one_sub (s : Finset n) : modeProj s * (1 - modeProj s) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, modeProj_mul_self, sub_self]

private theorem one_sub_modeProj_mul_self (s : Finset n) :
    (1 - modeProj s) * (1 - modeProj s) = 1 - modeProj s := by
  rw [Matrix.mul_sub, Matrix.mul_one, one_sub_modeProj_mul, sub_zero]

/-- The transformed matrix is antisymmetric. -/
theorem holeMatrix_transpose (h : IsUnit (holeDenom s W).det) (hW : Wᵀ = -W) :
    (holeMatrix s W)ᵀ = -holeMatrix s W := by
  have hD : (holeDenom s W)ᵀ = 1 - modeProj s - modeProj s * W := by
    rw [holeDenom, transpose_add, transpose_sub, transpose_one, transpose_mul, modeProj_transpose,
      hW, Matrix.mul_neg, ← sub_eq_add_neg]
  have h1 : holeNumer s W * (holeDenom s W)ᵀ = W - W * modeProj s - modeProj s * W := by
    have h2 : W * (1 - modeProj s) * (1 - modeProj s) = W * (1 - modeProj s) := by
      rw [Matrix.mul_assoc, one_sub_modeProj_mul_self]
    have h3 : W * (1 - modeProj s) * (modeProj s * W) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ W, one_sub_modeProj_mul, Matrix.zero_mul,
        Matrix.mul_zero]
    rw [hD, holeNumer, Matrix.add_mul, Matrix.mul_sub (W * _), h2, h3, Matrix.mul_sub (modeProj s),
      modeProj_mul_one_sub, ← Matrix.mul_assoc, modeProj_mul_self, Matrix.mul_sub, Matrix.mul_one]
    abel
  have h2 : holeDenom s W * (holeMatrix s W + (holeMatrix s W)ᵀ) * (holeDenom s W)ᵀ = 0 := by
    have h3 : holeDenom s W * (holeMatrix s W)ᵀ * (holeDenom s W)ᵀ =
        (holeNumer s W * (holeDenom s W)ᵀ)ᵀ := by
      rw [transpose_mul, transpose_transpose, ← holeDenom_mul_holeMatrix h, transpose_mul,
        Matrix.mul_assoc]
    rw [Matrix.mul_add, Matrix.add_mul, h3, holeDenom_mul_holeMatrix h, h1]
    simp only [transpose_sub, transpose_mul, modeProj_transpose, hW, Matrix.neg_mul, Matrix.mul_neg]
    abel
  have hT : IsUnit (holeDenom s W)ᵀ.det := by rwa [det_transpose]
  have h3 : holeMatrix s W + (holeMatrix s W)ᵀ = 0 := by
    have h4 := congrArg (fun M ↦ (holeDenom s W)⁻¹ * (M * ((holeDenom s W)ᵀ)⁻¹)) h2
    simp only [Matrix.zero_mul, Matrix.mul_zero] at h4
    rwa [Matrix.mul_assoc _ _ ((holeDenom s W)ᵀ)⁻¹, mul_nonsing_inv _ hT, Matrix.mul_one,
      ← Matrix.mul_assoc, nonsing_inv_mul _ h, Matrix.one_mul] at h4
  exact eq_neg_of_add_eq_zero_right h3

/-- **Covariance of the transformed matrix**: if `R` leaves `W` invariant, then the matrix `R'` that
agrees with `R` outside `s` and with the contragredient `R^{-ᵀ}` in `s` leaves `W'` invariant. -/
theorem mul_holeMatrix_mul_transpose (h : IsUnit (holeDenom s W).det) {R R' : Matrix n n ℂ}
    (hR : R * W * Rᵀ = W) (hc : R * modeProj s = modeProj s * R)
    (hc' : R' * modeProj s = modeProj s * R')
    (hF : R' * (1 - modeProj s) = R * (1 - modeProj s)) (h3 : R * modeProj s * R'ᵀ = modeProj s)
    (hE : Rᵀ * modeProj s * R' = modeProj s) :
    R' * holeMatrix s W * R'ᵀ = holeMatrix s W := by
  have h1 : R * (1 - modeProj s) = (1 - modeProj s) * R' := by
    rw [← hF, Matrix.mul_sub, Matrix.sub_mul, hc', Matrix.mul_one, Matrix.one_mul]
  have h4 : (1 - modeProj s) * R'ᵀ = Rᵀ * (1 - modeProj s) := by
    have h5 := congrArg transpose hF
    have h6 := congrArg transpose hc
    simp only [transpose_mul, transpose_sub, transpose_one, modeProj_transpose] at h5 h6
    rw [h5, Matrix.mul_sub, Matrix.sub_mul, h6, Matrix.mul_one, Matrix.one_mul]
  have hWR : R * W * (modeProj s) = W * modeProj s * R' := by
    have h8 : R * W * Rᵀ * (modeProj s * R') = W * (modeProj s * R') := by rw [hR]
    rw [Matrix.mul_assoc (R * W), ← Matrix.mul_assoc Rᵀ, hE] at h8
    rw [h8, Matrix.mul_assoc]
  have hD : R * holeDenom s W = holeDenom s W * R' := by
    rw [holeDenom, Matrix.mul_add, Matrix.add_mul, h1, ← Matrix.mul_assoc, hWR]
  have hN : R * holeNumer s W * R'ᵀ = holeNumer s W := by
    rw [holeNumer, Matrix.mul_add, Matrix.add_mul, h3, ← Matrix.mul_assoc, Matrix.mul_assoc (R * W),
      h4, ← Matrix.mul_assoc, hR]
  refine eq_holeMatrix h ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hD, Matrix.mul_assoc R,
    holeDenom_mul_holeMatrix h, hN]

/-- `(F + W E) (F + W E)† + (W F + E) (W F + E)† = 1 + W W†`. -/
private theorem holeDenom_mul_conjTranspose_add (s : Finset n) (W : Matrix n n ℂ) :
    holeDenom s W * (holeDenom s W)ᴴ + holeNumer s W * (holeNumer s W)ᴴ = 1 + W * Wᴴ := by
  have h1 : (holeDenom s W)ᴴ = 1 - modeProj s + modeProj s * Wᴴ := by
    rw [holeDenom, conjTranspose_add, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      modeProj_conjTranspose]
  have h2 : (holeNumer s W)ᴴ = (1 - modeProj s) * Wᴴ + modeProj s := by
    rw [holeNumer, conjTranspose_add, conjTranspose_mul, conjTranspose_sub, conjTranspose_one,
      modeProj_conjTranspose]
  have h3 : ∀ A B C D : Matrix n n ℂ, A * B = 0 → C * A * (B * D) = 0 := fun A B C D h ↦ by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, h, Matrix.zero_mul, Matrix.mul_zero]
  have h4 : ∀ A : Matrix n n ℂ, A * A = A → W * A * (A * Wᴴ) = W * A * Wᴴ := fun A h ↦ by
    rw [Matrix.mul_assoc W, ← Matrix.mul_assoc A, h, Matrix.mul_assoc]
  rw [h1, h2, holeDenom, holeNumer, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.mul_add, Matrix.mul_add, one_sub_modeProj_mul_self, modeProj_mul_self,
    h4 _ (modeProj_mul_self s), h4 _ (one_sub_modeProj_mul_self s), ← Matrix.mul_assoc _ _ Wᴴ,
    one_sub_modeProj_mul, ← Matrix.mul_assoc _ _ Wᴴ, modeProj_mul_one_sub, Matrix.mul_assoc W,
    modeProj_mul_one_sub, Matrix.mul_assoc W (1 - modeProj s) (modeProj s), one_sub_modeProj_mul,
    Matrix.mul_sub, Matrix.sub_mul]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one]
  abel

/-- `det (1 + W† W) = |det (F + W E)|² det (1 + W'† W')`. -/
theorem det_one_add_conjTranspose_mul_self (h : IsUnit (holeDenom s W).det) :
    (1 + Wᴴ * W).det = (holeDenom s W).det * star (holeDenom s W).det *
      (1 + (holeMatrix s W)ᴴ * holeMatrix s W).det := by
  rw [det_one_add_mul_comm, det_one_add_mul_comm (holeMatrix s W)ᴴ,
    ← holeDenom_mul_conjTranspose_add s,
    ← holeDenom_mul_holeMatrix h, conjTranspose_mul,
    show holeDenom s W * (holeDenom s W)ᴴ + holeDenom s W * holeMatrix s W *
        ((holeMatrix s W)ᴴ * (holeDenom s W)ᴴ) =
      holeDenom s W * (1 + holeMatrix s W * (holeMatrix s W)ᴴ) * (holeDenom s W)ᴴ by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc],
    det_mul, det_mul, det_conjTranspose]
  ring

/-- The inverse of the antisymmetric part of a matrix is antisymmetric. -/
theorem inv_sub_transpose_transpose (A : Matrix n n ℂ) : ((A - Aᵀ)⁻¹)ᵀ = -(A - Aᵀ)⁻¹ := by
  rw [transpose_nonsing_inv, transpose_sub, transpose_transpose, ← neg_sub]
  by_cases h : IsUnit (A - Aᵀ).det
  · refine inv_eq_right_inv ?_
    rw [neg_mul_neg, mul_nonsing_inv _ h]
  · have h' : ¬IsUnit (-(A - Aᵀ)).det := by
      rw [← isUnit_iff_isUnit_det, IsUnit.neg_iff, isUnit_iff_isUnit_det]
      exact h
    rw [nonsing_inv_apply_not_isUnit _ h, nonsing_inv_apply_not_isUnit _ h', neg_zero]

/-! ### Relabelling and direct sums -/

section Blocks

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype n] [Fintype ι] in
private theorem modeProj_submatrix (e : ι ≃ n) {t : Finset ι} (hs : ∀ i, i ∈ t ↔ e i ∈ s) :
    modeProj s = (modeProj t).submatrix e.symm e.symm := by
  rw [modeProj, modeProj, submatrix_diagonal_equiv]
  congr 1
  funext a
  simp [hs]

theorem holeDenom_submatrix (e : ι ≃ n) {t : Finset ι} (hs : ∀ i, i ∈ t ↔ e i ∈ s)
    (W : Matrix ι ι ℂ) :
    holeDenom s (W.submatrix e.symm e.symm) = (holeDenom t W).submatrix e.symm e.symm := by
  rw [holeDenom, holeDenom, modeProj_submatrix e hs, submatrix_mul_equiv,
    ← submatrix_one_equiv e.symm]
  rfl

theorem holeNumer_submatrix (e : ι ≃ n) {t : Finset ι} (hs : ∀ i, i ∈ t ↔ e i ∈ s)
    (W : Matrix ι ι ℂ) :
    holeNumer s (W.submatrix e.symm e.symm) = (holeNumer t W).submatrix e.symm e.symm := by
  have h : (1 : Matrix n n ℂ) - (modeProj t).submatrix e.symm e.symm =
      (1 - modeProj t).submatrix e.symm e.symm := by
    rw [← submatrix_one_equiv e.symm]
    rfl
  rw [holeNumer, holeNumer, modeProj_submatrix e hs, h, submatrix_mul_equiv]
  rfl

theorem holeMatrix_submatrix (e : ι ≃ n) {t : Finset ι} (hs : ∀ i, i ∈ t ↔ e i ∈ s)
    (W : Matrix ι ι ℂ) :
    holeMatrix s (W.submatrix e.symm e.symm) = (holeMatrix t W).submatrix e.symm e.symm := by
  rw [holeMatrix, holeDenom_submatrix e hs, holeNumer_submatrix e hs, inv_submatrix_equiv,
    submatrix_mul_equiv, holeMatrix]

variable {o : Type*} [Fintype o] [DecidableEq o] {p : o → Type*} [∀ x, Fintype (p x)]
  [∀ x, DecidableEq (p x)] {t : ∀ x, Finset (p x)} {t' : Finset (Σ x, p x)}

omit [Fintype o] [∀ x, Fintype (p x)] in
private theorem modeProj_blockDiagonal' (ht : ∀ x i, ⟨x, i⟩ ∈ t' ↔ i ∈ t x) :
    modeProj t' = blockDiagonal' fun x ↦ modeProj (t x) := by
  simp only [modeProj]
  rw [blockDiagonal'_diagonal]
  congr 1
  funext ⟨x, i⟩
  exact if_congr (ht x i) rfl rfl

theorem holeDenom_blockDiagonal' (ht : ∀ x i, ⟨x, i⟩ ∈ t' ↔ i ∈ t x)
    (W : ∀ x, Matrix (p x) (p x) ℂ) :
    holeDenom t' (blockDiagonal' W) = blockDiagonal' fun x ↦ holeDenom (t x) (W x) := by
  rw [holeDenom, modeProj_blockDiagonal' ht, ← blockDiagonal'_mul, ← blockDiagonal'_one,
    ← blockDiagonal'_sub, ← blockDiagonal'_add]
  rfl

theorem holeNumer_blockDiagonal' (ht : ∀ x i, ⟨x, i⟩ ∈ t' ↔ i ∈ t x)
    (W : ∀ x, Matrix (p x) (p x) ℂ) :
    holeNumer t' (blockDiagonal' W) = blockDiagonal' fun x ↦ holeNumer (t x) (W x) := by
  rw [holeNumer, modeProj_blockDiagonal' ht, ← blockDiagonal'_one, ← blockDiagonal'_sub,
    ← blockDiagonal'_mul, ← blockDiagonal'_add]
  rfl

theorem isUnit_det_holeDenom_blockDiagonal' (ht : ∀ x i, ⟨x, i⟩ ∈ t' ↔ i ∈ t x)
    {W : ∀ x, Matrix (p x) (p x) ℂ} (h : ∀ x, IsUnit (holeDenom (t x) (W x)).det) :
    IsUnit (holeDenom t' (blockDiagonal' W)).det := by
  rw [holeDenom_blockDiagonal' ht, det_blockDiagonal'_eq_prod, IsUnit.prod_univ_iff]
  exact h

/-- **The exchange of particles and holes acts summand by summand on a direct sum.** -/
theorem holeMatrix_blockDiagonal' (ht : ∀ x i, ⟨x, i⟩ ∈ t' ↔ i ∈ t x)
    {W : ∀ x, Matrix (p x) (p x) ℂ} (h : ∀ x, IsUnit (holeDenom (t x) (W x)).det) :
    holeMatrix t' (blockDiagonal' W) = blockDiagonal' fun x ↦ holeMatrix (t x) (W x) := by
  refine (eq_holeMatrix (isUnit_det_holeDenom_blockDiagonal' ht h) ?_).symm
  rw [holeDenom_blockDiagonal' ht, holeNumer_blockDiagonal' ht, ← blockDiagonal'_mul]
  exact congrArg blockDiagonal' (funext fun x ↦ holeDenom_mul_holeMatrix (h x))

end Blocks

/-! ### Pairing states -/

/-- The state `X ψ_T` satisfies the equations of the annihilators of `ψ_{T'}`. -/
private theorem c_particleHole_gaussianState {L : List n} (hL : L.Nodup) {T : Matrix n n ℂ}
    (h : IsUnit (holeDenom L.toFinset (T - Tᵀ)).det) (k : n) :
    c k (particleHole L (gaussianState T)) =
      ∑ j, holeMatrix L.toFinset (T - Tᵀ) k j • cdag j (particleHole L (gaussianState T)) := by
  set u := particleHole L (gaussianState T) with hu
  set W := T - Tᵀ
  have hε : ((-1 : ℂ) ^ L.length) ≠ 0 := pow_ne_zero _ (by norm_num)
  -- the equations of `ψ_T` after the exchange
  have h1 : ∀ a, (if a ∈ L then -cdag a u else c a u) =
      ∑ j, W a j • if j ∈ L then -c j u else cdag j u := fun a ↦ by
    have h2 := congrArg (particleHole L) (c_gaussianState T a)
    rw [← mul_apply_eq_comp, particleHole_mul_c hL, map_sum] at h2
    have h3 : ∀ j, particleHole L (W a j • cdag j (gaussianState T)) =
        (-1 : ℂ) ^ L.length • (W a j • if j ∈ L then -c j u else cdag j u) := fun j ↦ by
      rw [map_smul, ← mul_apply_eq_comp, particleHole_mul_cdag hL, LinearMap.smul_apply,
        mul_apply_eq_comp, smul_comm]
      congr 2
      split_ifs <;> rfl
    rw [Finset.sum_congr rfl fun j _ ↦ h3 j, ← Finset.smul_sum, LinearMap.smul_apply,
      mul_apply_eq_comp] at h2
    refine Eq.trans ?_ (smul_right_injective _ hε h2)
    split_ifs <;> rfl
  -- in matrix form
  have h4 : ∀ a, ∑ j, holeDenom L.toFinset W a j • c j u =
      ∑ j, holeNumer L.toFinset W a j • cdag j u := fun a ↦ by
    have h5 := h1 a
    have h6 : ∀ j, holeDenom L.toFinset W a j • c j u - holeNumer L.toFinset W a j • cdag j u =
        (if a = j then (if a ∈ L then -cdag a u else c a u) else 0) -
          W a j • if j ∈ L then -c j u else cdag j u := fun j ↦ by
      rw [holeDenom, holeNumer, Matrix.mul_sub, Matrix.mul_one, modeProj, Matrix.add_apply,
        Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, mul_diagonal, Matrix.one_apply,
        diagonal_apply]
      simp only [List.mem_toFinset]
      by_cases haj : a = j
      · subst haj
        by_cases ha : a ∈ L
        · simp only [ha, ite_true, sub_self, mul_one, zero_add]
          module
        · simp [ha]
      · by_cases hj : j ∈ L <;> simp [haj, hj]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ ↦ h6 j,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ a), h5, sub_self]
  -- multiply by the inverse
  have h7 : ∀ (M N : Matrix n n ℂ) (f : n → Fock n),
      ∑ a, M k a • ∑ j, N a j • f j = ∑ j, (M * N) k j • f j := fun M N f ↦ by
    simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm
  have h8 := h7 (holeDenom L.toFinset W)⁻¹ (holeDenom L.toFinset W) fun j ↦ c j u
  rw [nonsing_inv_mul _ h, Finset.sum_congr rfl fun a _ ↦ by rw [h4 a], h7] at h8
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true] at h8
  exact h8.symm

/-- **The exchange of particles and holes maps pairing states to pairing states**:
`X ψ_T = z ψ_{T'}` with `z ≠ 0` and `T' - T'ᵀ = (F + W E)⁻¹ (W F + E)`, `W = T - Tᵀ`; moreover
`‖z‖² = |det (F + W E)|`. Source: arXiv:1607.08115, lines 1125–1183, for all virtual modes of a
state without matter. -/
theorem exists_particleHole_gaussianState {L : List n} (hL : L.Nodup) {T T' : Matrix n n ℂ}
    (h : IsUnit (holeDenom L.toFinset (T - Tᵀ)).det)
    (hT' : T' - T'ᵀ = holeMatrix L.toFinset (T - Tᵀ)) :
    ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ ^ 2 = ‖(holeDenom L.toFinset (T - Tᵀ)).det‖ ∧
      particleHole L (gaussianState T) = z • gaussianState T' := by
  obtain ⟨z, hz⟩ := exists_eq_smul_of_c_eq (gaussianState_ne_zero T') (c_gaussianState T')
    fun k ↦ by
      rw [hT']
      exact c_particleHole_gaussianState hL h k
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact particleHole_ne_zero L (gaussianState_ne_zero T) (by rw [hz, zero_smul])
  refine ⟨z, hz0, ?_, hz⟩
  have h1 := congrArg (· ^ 2) (fockInner_particleHole L (gaussianState T) (gaussianState T))
  simp only [hz, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, mul_pow,
    fockInner_gaussianState_sq, RingHom.id_apply] at h1
  rw [hT', det_one_add_conjTranspose_mul_self h] at h1
  have h2 : (1 + (holeMatrix L.toFinset (T - Tᵀ))ᴴ * holeMatrix L.toFinset (T - Tᵀ)).det ≠ 0 := by
    rw [← hT', ← fockInner_gaussianState_sq]
    exact pow_ne_zero 2 (fockInner_self_ne_zero (gaussianState_ne_zero T'))
  rw [← mul_assoc] at h1
  have h3 := congrArg norm (mul_right_cancel₀ h2 h1)
  rw [← mul_pow, norm_pow, norm_mul, norm_mul, RCLike.norm_conj, norm_star] at h3
  have h4 : (‖z‖ ^ 2) ^ 2 = ‖(holeDenom L.toFinset (T - Tᵀ)).det‖ ^ 2 := by
    rw [sq ‖(holeDenom L.toFinset (T - Tᵀ)).det‖, ← h3, sq ‖z‖]
  exact (pow_left_inj₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h4

/-- If all modes are exchanged, the vacuum amplitude after the exchange, which is the amplitude of
the filled state up to a sign, is multiplied by `det M` under a linear change `M` of the modes. -/
theorem fockInner_one_particleHole_secondQ {L : List n} (hL : L.Nodup)
    (hL' : L.toFinset = Finset.univ) (M : Matrix n n ℂ) (v : Fock n) :
    fockInner n 1 (particleHole L (secondQ M v)) = M.det * fockInner n 1 (particleHole L v) := by
  have hrev : L.reverse.Nodup := List.nodup_reverse.mpr hL
  have hmem : ∀ a, a ∈ L := fun a ↦ List.mem_toFinset.mp (hL' ▸ Finset.mem_univ a)
  have hε : ∀ N : ℕ, ((-1 : ℂ) ^ N) ≠ 0 := fun N ↦ pow_ne_zero _ (by norm_num)
  -- a vector annihilated by all `c†_a` is mapped to a multiple of the vacuum
  have hvac : ∀ w : Fock n, (∀ a, cdag a w = 0) → ∃ z : ℂ, particleHole L w = z • 1 := fun w hw ↦
    ⟨_, eq_smul_one_of_forall_c fun a ↦ by
      have h1 := LinearMap.congr_fun (particleHole_mul_cdag hL a) w
      rw [mul_apply_eq_comp, hw, map_zero, LinearMap.smul_apply, mul_apply_eq_comp,
        ite_eq_left (hmem a), LinearMap.neg_apply] at h1
      exact neg_eq_zero.mp ((smul_eq_zero.mp h1.symm).resolve_left (hε _))⟩
  obtain ⟨w, hw1, hw, -, hdet, -⟩ := exists_filled (Finset.univ : Finset n)
  obtain ⟨z, hz⟩ := hvac w fun a ↦ hw a (Finset.mem_univ a)
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw1
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact particleHole_ne_zero L hw0 (by rw [hz, zero_smul])
  have h1 : particleHole L.reverse 1 = z⁻¹ • w := by
    have h2 := LinearMap.congr_fun (particleHole_reverse_mul_self L) w
    rw [mul_apply_eq_comp, hz, map_smul, one_apply_eq_self] at h2
    rw [← h2, smul_smul, inv_mul_cancel₀ hz0, one_smul]
  have h2 : ∀ u, fockInner n 1 (particleHole L u) = star z⁻¹ * fockInner n w u := fun u ↦ by
    have h3 := fockInner_particleHole_left L.reverse 1 u
    rw [List.reverse_reverse] at h3
    rw [← h3, h1, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
    rfl
  have h3 : fockInner n w (secondQ M v) = M.det * fockInner n w v := by
    have h4 := fockInner_secondQ_left Mᴴ w v
    rw [conjTranspose_conjTranspose, hdet _ fun b hb ↦ absurd (Finset.mem_univ b) hb,
      map_smulₛₗ, LinearMap.smul_apply, det_conjTranspose, starRingEnd_apply, star_star] at h4
    exact h4.symm
  rw [h2, h2, h3]
  ring

end Fintype

/-! ### Contractions -/

section Contract

variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

omit [Fintype m] [Fintype k] in
private theorem particleHole_inr_prodVec [Finite m] [Finite k] (L : List k) (x : Fock m)
    (y : Fock k) : particleHole (L.map (Sum.inr : k → m ⊕ k)) (prodVec x y) =
      prodVec ((parity ^ L.length) x) (particleHole L y) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [List.map_cons, particleHole_cons, mul_apply_eq_comp, ih, List.length_cons, pow_succ',
      mul_apply_eq_comp, particleHole_cons, mul_apply_eq_comp]
    exact majoranaMode_inr_prodVec (Sum.inl b) _ _

variable (m k) in
/-- The virtual modes, the second summand of `m ⊕ k`. -/
def virtualFinset : Finset (m ⊕ k) :=
  Finset.univ.map Function.Embedding.inr

omit [Fintype m] [DecidableEq m] [DecidableEq k] in
@[simp]
theorem mem_virtualFinset (i : m ⊕ k) : i ∈ virtualFinset m k ↔ i.isRight := by
  rcases i with i | i <;> simp [virtualFinset]

/-- **The contraction of pairing states after the exchange of particles and holes of the virtual
modes**: for `W' = (F + W E)⁻¹ (W F + E)`, `W = T - Tᵀ`, and `B' - B'ᵀ = (B - Bᵀ)⁻¹`,

`⟨Λ(M) ψ_B|ψ_T⟩ = z \overline{det M} ⟨Λ(M^{-ᵀ}) ψ_{B'}|ψ_{T'}⟩`

for all invertible `M`, with one constant `z ≠ 0`, `‖z‖² = |det (B - Bᵀ)| |det (F + W E)|`. Source:
arXiv:1607.08115, lines 1103–1183, for the virtual modes of a state without matter. -/
theorem exists_contract_gaussianState_eq_smul {T T' : Matrix (m ⊕ k) (m ⊕ k) ℂ}
    {B B' : Matrix k k ℂ} (hT : IsUnit (holeDenom (virtualFinset m k) (T - Tᵀ)).det)
    (hT' : T' - T'ᵀ = holeMatrix (virtualFinset m k) (T - Tᵀ)) (hB : IsUnit (B - Bᵀ).det)
    (hB' : B' - B'ᵀ = (B - Bᵀ)⁻¹) :
    ∃ z : ℂ, z ≠ 0 ∧
      ‖z‖ ^ 2 = ‖(B - Bᵀ).det‖ * ‖(holeDenom (virtualFinset m k) (T - Tᵀ)).det‖ ∧
      ∀ M M' : Matrix k k ℂ, M * M'ᵀ = 1 →
        contract (secondQ M (gaussianState B)) (gaussianState T) =
          (z * star M.det) • contract (secondQ M' (gaussianState B')) (gaussianState T') := by
  set L : List k := Finset.univ.toList with hLdef
  have hL : L.Nodup := Finset.nodup_toList _
  have hLu : L.toFinset = Finset.univ := Finset.toList_toFinset _
  have hL2 : (L.map (Sum.inr : k → m ⊕ k)).Nodup := hL.map Sum.inr_injective
  have hL2u : (L.map (Sum.inr : k → m ⊕ k)).toFinset = virtualFinset m k := by
    ext i
    rcases i with i | i <;> simp [hLdef]
  obtain ⟨z, hz0, hz, hzT⟩ := exists_particleHole_gaussianState hL2 (T := T) (T' := T')
    (by rwa [hL2u]) (by rwa [hL2u])
  rw [hL2u] at hz
  obtain ⟨y, hy0, hy, hyB⟩ := exists_particleHole_gaussianState hL (T := B) (T' := B')
    (by rwa [hLu, holeDenom_univ]) (by rwa [hLu, holeMatrix_univ])
  rw [hLu, holeDenom_univ] at hy
  -- the number of virtual modes is even
  have heven : (-1 : ℂ) ^ L.length = 1 := by
    have h1 := parity_particleHole L (gaussianState B)
    rw [parity_gaussianState, hyB, map_smul, parity_gaussianState, ← sub_eq_zero, ← one_smul ℂ
      (y • gaussianState B'), smul_smul _ (1 : ℂ), mul_one, ← sub_smul] at h1
    exact (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right
      (smul_ne_zero hy0 (gaussianState_ne_zero B')))).symm
  have hparity : (parity : Module.End ℂ (Fock m)) ^ L.length = 1 := by
    have h1 : Even L.length := (neg_one_pow_eq_one_iff_even (by norm_num)).mp heven
    obtain ⟨r, hr⟩ := h1
    rw [hr, ← two_mul, pow_mul, sq, parity_mul_self, one_pow]
  refine ⟨star y * z, mul_ne_zero (star_ne_zero.mpr hy0) hz0, ?_, fun M M' hM ↦ ?_⟩
  · rw [norm_mul, norm_star, mul_pow, hy, hz]
  have hMdet : IsUnit M.det := by
    have h1 := congrArg det hM
    rw [det_mul, det_one] at h1
    exact IsUnit.of_mul_eq_one _ h1
  have hM' : M' = M⁻¹ᵀ := by
    rw [inv_eq_right_inv hM, transpose_transpose]
  have hW : ∀ (A C : Matrix k k ℂ), A * C * Aᵀ - (A * C * Aᵀ)ᵀ = A * (C - Cᵀ) * Aᵀ := fun A C ↦ by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  have hinv : M' * B' * M'ᵀ - (M' * B' * M'ᵀ)ᵀ = (M * B * Mᵀ - (M * B * Mᵀ)ᵀ)⁻¹ := by
    rw [hW, hW, hB', hM', transpose_transpose, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      transpose_nonsing_inv, Matrix.mul_assoc]
  obtain ⟨y', -, -, hyM⟩ := exists_particleHole_gaussianState hL (T := M * B * Mᵀ)
    (T' := M' * B' * M'ᵀ) (by
      rw [hLu, holeDenom_univ, hW, det_mul, det_mul, det_transpose]
      exact (hMdet.mul hB).mul hMdet) (by rwa [hLu, holeMatrix_univ])
  rw [← secondQ_gaussianState, ← secondQ_gaussianState] at hyM
  have hy' : y' = M.det * y := by
    have h1 := fockInner_one_particleHole_secondQ hL hLu M (gaussianState B)
    rwa [hyM, hyB, map_smul, map_smul, secondQ_gaussianState, fockInner_one_gaussianState,
      fockInner_one_gaussianState, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
  refine ext_fockInner fun x ↦ ?_
  rw [fockInner_contract, ← fockInner_particleHole (L.map Sum.inr), particleHole_inr_prodVec,
    hparity,
    hzT, hyM, one_apply_eq_self, map_smul, map_smul, map_smulₛₗ, LinearMap.smul_apply, map_smul,
    fockInner_contract, smul_eq_mul, smul_eq_mul, smul_eq_mul, hy', starRingEnd_apply, star_mul']
  ring

end Contract

end FermionFock

end LGT

end
