/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.MirrorFermion.VectorSpin
import LGTLean.Models.ReducedStaggered.Operator

/-!
# Reduced staggered fermions in the `(2, 2)` of `SU(2) × SU(2)`: one gauged group

For the fermions of N. Butt, S. Catterall and G. C. Toga, arXiv:2111.01001v1, with only the first
group gauged, `V = 1`, the Pfaffian has one sign: for every lattice, every link field `U` in
`SU(2)` and every scalar field `φ` with values in the Lie algebra of the same group, it is a
nonnegative multiple of a constant that does not depend on `U` and `φ`
(`LGT.ReducedStaggered.exists_pfaffian_oneGroup_eq`). With both groups gauged this fails
(`LGT.ReducedStaggered.pfaffian_flipped_eq_neg`).

The scalar field takes values in the Lie algebra of the gauged group, as in the source. This is
needed: with a scalar field in the adjoint representation of the other group the Pfaffian takes both
signs (numerically).

The scalar field is antihermitian here, `φ = i ∑ φ_a σ_a` with real `φ_a`. The source is not
explicit: the pairing of eigenvalues in lines 262–266 requires an antihermitian `φ`, for which the
fermion matrix is real, while the weight `Tr φ² / (2λ²)` of line 178 is Gaussian for a Hermitian
one, for which the Yukawa term is imaginary. The theorem is about the first case.

## Proof

With `ψ = ∑_A σ_A χ_A` the action is `Tr (ψ† D ψ)` for an operator `D` on doublets that is
antihermitian and commutes with the antilinear map `σ₂ ∘ conj` of square `-1`. In the components
`ψ_{αa}` the matrix of the action is `(σ₂ D) ⊗ σ₂`, with `σ₂ D` symmetric, so its Pfaffian is a
constant times `det D ≥ 0`.
-/

open Matrix ComplexConjugate
open scoped Kronecker

noncomputable section

namespace LGT

namespace ReducedStaggered

variable {d L : ℕ} [NeZero L]

/-- The operator `D` on doublets: the covariant difference operator plus `φ`. -/
def doubletOperator (τ : Fin d → ℤ) (U : TorusSite d L → Fin d → Matrix (Fin 2) (Fin 2) ℂ)
    (φ : TorusSite d L → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (TorusSite d L × Fin 2) (TorusSite d L × Fin 2) ℂ :=
  of fun p q ↦ (∑ μ, ((1 / 2 : ℂ) * phase μ p.1) •
      ((if q.1 = shift p.1 μ then (boundarySign τ p.1 μ : ℂ) • U p.1 μ else 0) -
        if p.1 = shift q.1 μ then (boundarySign τ q.1 μ : ℂ) • (U q.1 μ)ᴴ else 0) +
    if p.1 = q.1 then φ p.1 else 0) p.2 q.2

/-- `σ₂` at every site. -/
def siteTwo (S : Type*) [DecidableEq S] : Matrix (S × Fin 2) (S × Fin 2) ℂ :=
  (1 : Matrix S S ℂ) ⊗ₖ (SpinCover.pauli 1)

theorem siteTwo_mul_self (S : Type*) [Fintype S] [DecidableEq S] :
    siteTwo S * siteTwo S = 1 := by
  rw [siteTwo, ← mul_kronecker_mul, Matrix.one_mul, pauli_one_mul_self, one_kronecker_one]

theorem siteTwo_map (S : Type*) [DecidableEq S] : (siteTwo S).map conj = -siteTwo S := by
  ext ⟨x, a⟩ ⟨y, b⟩
  by_cases h : x = y <;> fin_cases a <;> fin_cases b <;>
    simp [siteTwo, kroneckerMap_apply, SpinCover.pauli_one, h]

theorem siteTwo_transpose (S : Type*) [DecidableEq S] : (siteTwo S)ᵀ = -siteTwo S := by
  ext ⟨x, a⟩ ⟨y, b⟩
  by_cases h : x = y <;> fin_cases a <;> fin_cases b <;>
    simp [siteTwo, kroneckerMap_apply, SpinCover.pauli_one, h, eq_comm]

/-- `σ₂ X σ₂` in blocks. -/
theorem siteTwo_conj_apply {S : Type*} [Fintype S] [DecidableEq S]
    (X : Matrix (S × Fin 2) (S × Fin 2) ℂ) (x y : S) (a b : Fin 2) :
    (siteTwo S * X * siteTwo S) (x, a) (y, b) =
      (SpinCover.pauli 1 * (of fun a b ↦ X (x, a) (y, b)) * SpinCover.pauli 1) a b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single y (fun z _ hz ↦ by
    simp [siteTwo, kroneckerMap_apply, hz]) (by simp), Matrix.mul_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x (fun z _ hz ↦ by
    simp [siteTwo, kroneckerMap_apply, hz.symm]) (by simp), Matrix.mul_apply]
  simp [siteTwo, kroneckerMap_apply]

variable (τ : Fin d → ℤ) {U : TorusSite d L → Fin d → Matrix (Fin 2) (Fin 2) ℂ}
  {φ : TorusSite d L → Matrix (Fin 2) (Fin 2) ℂ}

theorem isQuaternion_zero : IsQuaternion 0 := by
  simp [IsQuaternion]

theorem IsQuaternion.add {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsQuaternion X)
    (hY : IsQuaternion Y) : IsQuaternion (X + Y) := by
  rw [IsQuaternion, Matrix.map_add _ (map_add _), hX, hY, Matrix.mul_add, Matrix.add_mul]

theorem IsQuaternion.smul {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsQuaternion X) {c : ℂ}
    (hc : conj c = c) : IsQuaternion (c • X) := by
  have h : (c • X).map conj = c • X.map conj := by
    ext a b
    simp [hc]
  rw [IsQuaternion, h, hX, Matrix.mul_smul, Matrix.smul_mul]

theorem IsQuaternion.sub {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : IsQuaternion X)
    (hY : IsQuaternion Y) : IsQuaternion (X - Y) := by
  rw [IsQuaternion, Matrix.map_sub _ (map_sub _), hX, hY, Matrix.mul_sub, Matrix.sub_mul]

theorem isQuaternion_sum {ι : Type*} (s : Finset ι) {X : ι → Matrix (Fin 2) (Fin 2) ℂ}
    (hX : ∀ i ∈ s, IsQuaternion (X i)) : IsQuaternion (∑ i ∈ s, X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isQuaternion_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hX i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hX j (Finset.mem_insert_of_mem hj))

private theorem conj_half : conj (1 / 2 : ℂ) = 1 / 2 := by
  rw [map_div₀, map_one, Complex.conj_ofNat]

omit [NeZero L] in
/-- `D` commutes with `σ₂ ∘ conj`. -/
theorem doubletOperator_map (hU : ∀ x μ, IsQuaternion (U x μ)) (hφ : ∀ x, IsQuaternion (φ x))
    [NeZero L] : (doubletOperator τ U φ).map conj =
      siteTwo (TorusSite d L) * doubletOperator τ U φ * siteTwo (TorusSite d L) := by
  ext ⟨x, a⟩ ⟨y, b⟩
  rw [siteTwo_conj_apply]
  have h : IsQuaternion ((∑ μ, ((1 / 2 : ℂ) * phase μ x) •
      ((if y = shift x μ then (boundarySign τ x μ : ℂ) • U x μ else 0) -
        if x = shift y μ then (boundarySign τ y μ : ℂ) • (U y μ)ᴴ else 0) +
    if x = y then φ x else 0)) := by
    refine (isQuaternion_sum _ fun μ _ ↦ ?_).add ?_
    · refine IsQuaternion.smul (IsQuaternion.sub ?_ ?_) (by
        rw [map_mul, conj_half, map_intCast])
      · split_ifs
        · exact (hU x μ).smul (map_intCast _ _)
        · exact isQuaternion_zero
      · split_ifs
        · exact (hU y μ).conjTranspose.smul (map_intCast _ _)
        · exact isQuaternion_zero
    · split_ifs
      · exact hφ x
      · exact isQuaternion_zero
  exact congrFun (congrFun h a) b

omit [NeZero L] in
/-- `D` is antihermitian. -/
theorem doubletOperator_conjTranspose (hφ : ∀ x, (φ x)ᴴ = -φ x) :
    (doubletOperator τ U φ)ᴴ = -doubletOperator τ U φ := by
  ext ⟨x, a⟩ ⟨y, b⟩
  have h : (∑ μ, ((1 / 2 : ℂ) * phase μ y) •
      ((if x = shift y μ then (boundarySign τ y μ : ℂ) • U y μ else 0) -
        if y = shift x μ then (boundarySign τ x μ : ℂ) • (U x μ)ᴴ else 0) +
      if y = x then φ y else 0)ᴴ =
      -(∑ μ, ((1 / 2 : ℂ) * phase μ x) •
      ((if y = shift x μ then (boundarySign τ x μ : ℂ) • U x μ else 0) -
        if x = shift y μ then (boundarySign τ y μ : ℂ) • (U y μ)ᴴ else 0) +
      if x = y then φ x else 0) := by
    rw [conjTranspose_add, conjTranspose_sum, neg_add, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun μ _ ↦ ?_
      have hs : star ((1 / 2 : ℂ) * phase μ y) = (1 / 2 : ℂ) * phase μ y := by
        rw [RCLike.star_def, map_mul, conj_half, map_intCast]
      have ht : ∀ z : TorusSite d L, star (boundarySign τ z μ : ℂ) = boundarySign τ z μ :=
        fun z ↦ by
        rw [RCLike.star_def, map_intCast]
      rw [conjTranspose_smul, conjTranspose_sub, hs]
      by_cases h3 : x = shift y μ <;> by_cases h4 : y = shift x μ
      · have e : phase μ y = phase μ x := by
          conv_rhs => rw [h3, phase_shift]
        rw [ite_eq_left h3, ite_eq_left h4, ite_eq_left h4, ite_eq_left h3,
          conjTranspose_smul, conjTranspose_smul,
          conjTranspose_conjTranspose, ht, ht, e]
        module
      · have e : phase μ y = phase μ x := by
          conv_rhs => rw [h3, phase_shift]
        rw [ite_eq_left h3, ite_eq_right h4, ite_eq_right h4, ite_eq_left h3,
          conjTranspose_smul, conjTranspose_zero, ht, e]
        module
      · have e : phase μ y = phase μ x := by
          conv_lhs => rw [h4, phase_shift]
        rw [ite_eq_right h3, ite_eq_left h4, ite_eq_left h4, ite_eq_right h3,
          conjTranspose_smul, conjTranspose_zero,
          conjTranspose_conjTranspose, ht, e]
        module
      · rw [ite_eq_right h3, ite_eq_right h4, ite_eq_right h4, ite_eq_right h3, conjTranspose_zero]
        simp
    · by_cases h5 : x = y
      · rw [ite_eq_left h5, ite_eq_left h5.symm, hφ, h5]
      · rw [ite_eq_right h5, ite_eq_right (Ne.symm h5), conjTranspose_zero, neg_zero]
  exact congrFun (congrFun h a) b

/-- **The determinant of `D` is nonnegative.** -/
theorem exists_det_doubletOperator_eq_ofReal (hU : ∀ x μ, IsQuaternion (U x μ))
    (hφ : ∀ x, IsQuaternion (φ x)) :
    ∃ r : ℝ, 0 ≤ r ∧ (doubletOperator τ U φ).det = r := by
  refine MirrorFermion.exists_det_eq_ofReal_of_conj (R := siteTwo (TorusSite d L)) ?_ ?_
  · rw [siteTwo_map, Matrix.mul_neg, siteTwo_mul_self]
  · rw [doubletOperator_map τ hU hφ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, siteTwo_mul_self,
      Matrix.one_mul]

/-! ### The change of variables -/

/-- The components `A` of `χ` as pairs of indices `(α, a)` of `ψ`. -/
def pairEquiv : Fin 4 ≃ Fin 2 × Fin 2 :=
  (finProdFinEquiv (m := 2) (n := 2)).symm

/-- The matrix `(σ_A)_{αa}` of the change of variables from `χ_A` to `ψ_{αa}`. -/
def quatMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  of fun A B ↦ quatBasis A (pairEquiv B).1 (pairEquiv B).2

theorem det_quatMatrix_ne_zero : quatMatrix.det ≠ 0 := by
  have h : quatMatrix * quatMatrixᴴ = (2 : ℂ) • 1 := by
    ext A B
    rw [Matrix.mul_apply, ← Equiv.sum_comp pairEquiv.symm, Fintype.sum_prod_type]
    simp only [quatMatrix, of_apply, conjTranspose_apply, Equiv.apply_symm_apply]
    fin_cases A <;> fin_cases B <;>
      simp [quatBasis, Fin.sum_univ_two] <;> norm_num
  intro h0
  have h1 := congrArg det h
  rw [det_mul, h0, zero_mul, det_smul, Matrix.det_one, mul_one] at h1
  exact pow_ne_zero _ two_ne_zero h1.symm

/-- The labels `(x, A)`, by the second index `a` of `ψ_{αa}`. -/
def colourEquiv (S : Type*) : S × Fin 4 ≃ S × Fin 2 ⊕ S × Fin 2 where
  toFun p := if (pairEquiv p.2).2 = 0 then .inl (p.1, (pairEquiv p.2).1)
    else .inr (p.1, (pairEquiv p.2).1)
  invFun := Sum.elim (fun p ↦ (p.1, pairEquiv.symm (p.2, 0))) fun p ↦
    (p.1, pairEquiv.symm (p.2, 1))
  left_inv p := by
    obtain ⟨x, A⟩ := p
    obtain ⟨⟨a, b⟩, rfl⟩ := pairEquiv.symm.surjective A
    fin_cases b <;> simp
  right_inv p := by
    rcases p with ⟨x, a⟩ | ⟨x, a⟩ <;> simp

/-- The identity `Tr (σ_A† X σ_B) = ∑ (σ_A)_{αa} (σ₂ X)_{αγ} (σ₂)_{ba} (σ_B)_{γb}`. -/
private theorem trace_eq_sum (X : Matrix (Fin 2) (Fin 2) ℂ) (A B : Fin 4) :
    ((quatBasis A)ᴴ * X * quatBasis B).trace =
      ∑ α, ∑ γ, Complex.I * (SpinCover.pauli 1 * X) α γ *
        (quatBasis A α 0 * quatBasis B γ 1 - quatBasis A α 1 * quatBasis B γ 0) := by
  have h : ∀ α γ, (SpinCover.pauli 1 * X) α γ =
      (!![-Complex.I * X 1 0, -Complex.I * X 1 1; Complex.I * X 0 0, Complex.I * X 0 1] :
        Matrix (Fin 2) (Fin 2) ℂ) α γ := fun α γ ↦ by
    fin_cases α <;> fin_cases γ <;> simp [SpinCover.pauli_one, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [h, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  fin_cases A <;> fin_cases B <;> simp [quatBasis] <;> ring_nf <;>
    simp only [Complex.I_sq, Complex.I_pow_three] <;> ring

omit [NeZero L] in
/-- The entries of the fermion matrix in terms of the blocks of `D`. -/
theorem fermionMatrix_oneGroup_apply (x y : TorusSite d L) (A B : Fin 4) :
    fermionMatrix τ U (fun _ _ ↦ 1) φ (x, A) (y, B) =
      ((quatBasis A)ᴴ * (of fun a b ↦ doubletOperator τ U φ (x, a) (y, b)) *
        quatBasis B).trace := by
  have h : (of fun a b ↦ doubletOperator τ U φ (x, a) (y, b)) =
      (∑ μ, ((1 / 2 : ℂ) * phase μ x) •
      ((if y = shift x μ then (boundarySign τ x μ : ℂ) • U x μ else 0) -
        if x = shift y μ then (boundarySign τ y μ : ℂ) • (U y μ)ᴴ else 0) +
      if x = y then φ x else 0) := rfl
  rw [h, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.trace_sum]
  simp only [fermionMatrix, of_apply]
  congr 1
  · refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.trace_sub, smul_eq_mul]
    congr 2
    · split_ifs <;> simp
    · split_ifs <;> simp
  · split_ifs <;> simp

/-- `σ₂ D` is symmetric. -/
theorem siteTwo_mul_doubletOperator_transpose (hU : ∀ x μ, IsQuaternion (U x μ))
    (hφ : ∀ x, IsQuaternion (φ x)) (hφ' : ∀ x, (φ x)ᴴ = -φ x) :
    (siteTwo (TorusSite d L) * doubletOperator τ U φ)ᵀ = siteTwo (TorusSite d L) * doubletOperator τ
        U φ := by
  have h1 : (doubletOperator τ U φ)ᵀ = -(doubletOperator τ U φ).map conj := by
    have h2 := congrArg (fun M ↦ M.map conj) (doubletOperator_conjTranspose τ (U := U) hφ')
    ext i j
    have h3 := congrFun (congrFun h2 i) j
    simp only [Matrix.map_apply, conjTranspose_apply, RCLike.star_def, Complex.conj_conj,
      Matrix.neg_apply, map_neg] at h3
    simpa using h3
  rw [transpose_mul, h1, siteTwo_transpose, doubletOperator_map τ hU hφ, neg_mul_neg,
    Matrix.mul_assoc _ (siteTwo _) (siteTwo _), siteTwo_mul_self, Matrix.mul_one]

/-- The matrix of the action in the components `ψ_{αa}`. -/
theorem fermionMatrix_oneGroup_eq (hU : ∀ x μ, IsQuaternion (U x μ))
    (hφ : ∀ x, IsQuaternion (φ x)) (hφ' : ∀ x, (φ x)ᴴ = -φ x) :
    fermionMatrix τ U (fun _ _ ↦ 1) φ = ((1 : Matrix (TorusSite d L) (TorusSite d L) ℂ) ⊗ₖ
        quatMatrix) *
      (fromBlocks 0 (Complex.I • (siteTwo (TorusSite d L) * doubletOperator τ U φ))
        (-(Complex.I • (siteTwo (TorusSite d L) * doubletOperator τ U φ))ᵀ) 0).submatrix
          (colourEquiv _) (colourEquiv _) *
        ((1 : Matrix (TorusSite d L) (TorusSite d L) ℂ) ⊗ₖ quatMatrix)ᵀ := by
  rw [transpose_smul, siteTwo_mul_doubletOperator_transpose τ hU hφ hφ']
  have hN : ∀ x y a b, (siteTwo (TorusSite d L) * doubletOperator τ U φ) (x, a) (y, b) =
      (SpinCover.pauli 1 * of fun a b ↦ doubletOperator τ U φ (x, a) (y, b)) a b := fun x y a b ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x (fun z _ hz ↦ by
      simp [siteTwo, kroneckerMap_apply, hz.symm]) (by simp), Matrix.mul_apply]
    simp [siteTwo, kroneckerMap_apply]
  generalize siteTwo (TorusSite d L) * doubletOperator τ U φ = N at hN ⊢
  ext ⟨x, A⟩ ⟨y, B⟩
  rw [fermionMatrix_oneGroup_apply, trace_eq_sum, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single y (fun z _ hz ↦ by simp [kroneckerMap_apply, hz.symm]) (by simp),
    ← Equiv.sum_comp pairEquiv.symm, Fintype.sum_prod_type]
  have h2 : ∀ (γ b : Fin 2), (((1 : Matrix (TorusSite d L) (TorusSite d L) ℂ) ⊗ₖ quatMatrix) *
      (fromBlocks 0 (Complex.I • N) (-(Complex.I • N)) 0).submatrix
        (colourEquiv _) (colourEquiv _)) (x, A) (y, pairEquiv.symm (γ, b)) =
      ∑ α, if b = 0 then -(quatBasis A α 1 * (Complex.I * N (x, α) (y, γ))) else
        quatBasis A α 0 * (Complex.I * N (x, α) (y, γ)) := fun γ b ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single x (fun z _ hz ↦ by simp [kroneckerMap_apply, hz.symm]) (by simp),
      ← Equiv.sum_comp pairEquiv.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    fin_cases b <;> simp [quatMatrix, colourEquiv, kroneckerMap_apply]
  simp only [h2]
  simp only [transpose_apply, kroneckerMap_apply, Matrix.one_apply_eq, one_mul, quatMatrix,
    of_apply, Equiv.apply_symm_apply, Fin.sum_univ_two, hN]
  simp
  ring

/-- **The Pfaffian has one sign when only one group is gauged.** For every lattice `(ℤ/L)^d`, every
boundary condition and every order `l` of the variables there is a constant `c ≠ 0` such that the
Pfaffian is `c · r` with `r ≥ 0` for all link fields `U` in `SU(2)` and all fields `φ` in the Lie
algebra of `SU(2)`. -/
theorem exists_pfaffian_oneGroup_eq {l : List (TorusSite d L × Fin 4)} (hn : l.Nodup)
    (hall : ∀ i, i ∈ l) : ∃ c : ℂ, c ≠ 0 ∧
      ∀ (U : TorusSite d L → Fin d → Matrix (Fin 2) (Fin 2) ℂ) (φ : TorusSite d L
          → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ x μ, U x μ ∈ specialUnitaryGroup (Fin 2) ℂ) → (∀ x, (φ x)ᴴ = -φ x) →
          (∀ x, (φ x).trace = 0) → ∃ r : ℝ, 0 ≤ r ∧
            pfaffianList (fermionMatrix τ U (fun _ _ ↦ 1) φ) l = c * r := by
  obtain ⟨c, hc, h⟩ := exists_pfaffianList_bipartite (R := ℂ) (colourEquiv (TorusSite d L)) hn hall
  have ht : ((1 : Matrix (TorusSite d L) (TorusSite d L) ℂ) ⊗ₖ quatMatrix).det ≠ 0 := by
    rw [det_kronecker, Matrix.det_one, one_pow, one_mul]
    exact pow_ne_zero _ det_quatMatrix_ne_zero
  have hs : (siteTwo (TorusSite d L)).det ≠ 0 := fun h0 ↦ by
    have h1 := congrArg det (siteTwo_mul_self (TorusSite d L))
    rw [det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  refine ⟨((1 : Matrix (TorusSite d L) (TorusSite d L) ℂ) ⊗ₖ quatMatrix).det *
    (c * (Complex.I ^ Fintype.card (TorusSite d L × Fin 2) * (siteTwo (TorusSite d L)).det)),
    mul_ne_zero ht (mul_ne_zero hc (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) hs)),
    fun U φ hU hφ hφ₀ ↦ ?_⟩
  have hU' := fun x μ ↦ isQuaternion_of_mem (hU x μ)
  have hφ' : ∀ x, IsQuaternion (φ x) := fun x ↦ by
    rw [isQuaternion_iff]
    have e1 := congrFun (congrFun (hφ x) 0) 0
    have e2 := congrFun (congrFun (hφ x) 1) 0
    have e3 := hφ₀ x
    rw [Matrix.trace_fin_two] at e3
    simp only [conjTranspose_apply, RCLike.star_def, Matrix.neg_apply] at e1 e2
    exact ⟨by rw [e1]; linear_combination -e3, e2⟩
  obtain ⟨r, hr, hdet⟩ := exists_det_doubletOperator_eq_ofReal τ hU' hφ'
  refine ⟨r, hr, ?_⟩
  rw [fermionMatrix_oneGroup_eq τ hU' hφ' hφ, pfaffianList_congruence ?_ ?_ _ hn hall, h, det_smul,
    det_mul, hdet]
  · ring
  · rw [transpose_submatrix, fromBlocks_transpose]
    ext i j
    simp only [submatrix_apply, Matrix.neg_apply]
    rcases colourEquiv _ i with p | p <;> rcases colourEquiv _ j with q | q <;> simp
  · intro i
    rw [submatrix_apply]
    rcases colourEquiv _ i with p | p <;> simp

end ReducedStaggered

end LGT

end
