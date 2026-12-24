/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.SU2Normalization

/-!
# The reverse `SU(2)` link variable is the adjoint of the link variable

In the representation basis the link space of `SU(2)` is `⊕_J V_J ⊗ V_J^*` with orthonormal
bases `|J M M'⟩`, and the reverse link variable is the adjoint of the link variable,
`U'_{mm'} = (U_{m'm})†`; with the invertibility of `LGT.SU2Irreps.normCoupling_isInvertible`
this is the unitarity `Σ_m U†_{m'm} U_{mm''} = δ_{m'm''}` of the untruncated link. The link
variable is that of arXiv:1409.3085v2, Proposition 3, lines 458–483, and arXiv:1503.02312v2,
lines 2199–2251; the first source uses the unitarity only by contrast with the truncated link
(line 570).

Spin `J/2` is realized on the homogeneous polynomials of degree `J`, whose monomials `x^α` are
orthogonal for the Fischer inner product `⟨x^α, x^β⟩ = α! δ_{αβ}`; the bases `x^α / √α!` are
orthonormal. Two facts give the adjointness.

* Differentiation `∂_i` is the adjoint of multiplication by `x_i`
  (`LGT.SU2Irreps.isFischerAdjoint_pderiv`), so the intertwiners `Φ_m = ∂_m + (εx)_m` and
  `Ψ_m = x_m + (ε∂)_m` of the left and right factors are adjoint to each other
  (`LGT.SU2Irreps.isFischerAdjoint_phiMap`).
* Their `ε`-contractions, the factors of the reverse link, are `±Φ_m` and `±Ψ_m` on every block
  (`LGT.SU2Irreps.mat_epsPsi`, `LGT.SU2Irreps.mat_epsPhi`), with the same sign on both factors.

The weights of `LGT.SU2Irreps.normCoupling` enter through their symmetry `w_{JK} = w_{KJ}`
(`LGT.SU2Irreps.weight_comm`): invertibility fixes only the products `w_{JK} w_{KJ}`, and
adjointness fixes the ratios, which is why the weights are `1 / √((J + 1)(J + 2))`.

The inner product of the link space (`LGT.SU2Irreps.linkInnerHom`) is written in the monomial
bases, with the Gram matrices of the Fischer inner product, `⟨Y, X⟩ = tr(Y† G⁻¹ X G)` on every
block, and is positive definite (`LGT.SU2Irreps.blockInner_self_eq_zero_iff`).

That the Fischer inner product is invariant under `SU(2)`, so that the bases `x^α / √α!` are the
standard bases `|j m⟩` up to phases, is proved in `LGTLean/Realization/SU2FischerInvariance.lean`,
and the entrywise identification of the blocks with the Clebsch–Gordan coefficients in
`LGTLean/Realization/SU2ClebschGordan.lean` (`docs/paper-gaps/su2_monomial_coupling.tex`).

The lemmas on the Fischer inner product mention no gauge theory and belong in QICLean; they move
there together with `LGT.SU2Irreps`.

## Main definitions

* `LGT.SU2Irreps.gram` — the Gram matrix `diag((J - i)! i!)` of the Fischer inner product.
* `LGT.SU2Irreps.blockInner`, `LGT.SU2Irreps.linkInnerHom` — the inner product of the link
  space.

## Main results

* `LGT.SU2Irreps.isFischerAdjoint_phiMap` — `Φ_m^♯ = Ψ_m`.
* `LGT.SU2Irreps.linkInnerHom_Urev` — `⟨U'_{mm'} Ψ, Φ⟩ = ⟨Ψ, U_{m'm} Φ⟩`.
* `LGT.SU2Irreps.blockInner_self_eq_zero_iff` — the inner product is positive definite.
-/

open MvPolynomial
open scoped Matrix

noncomputable section

namespace LGT

namespace SU2Irreps

/-! ### The Fischer inner product -/

/-- The Fischer weight `α! = α₀! α₁!` of an exponent: the squared norm of the monomial `x^α` for
the Fischer inner product `⟨x^α, x^β⟩ = α! δ_{αβ}`. -/
def fischerWeight (α : Fin 2 →₀ ℕ) : ℂ :=
  ((α 0).factorial * (α 1).factorial : ℕ)

theorem fischerWeight_ne_zero (α : Fin 2 →₀ ℕ) : fischerWeight α ≠ 0 := by
  rw [fischerWeight]
  exact_mod_cast Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)

/-- **Differentiation is adjoint to multiplication by the variable** for the Fischer inner
product, on monomials: `β! ⟨x^β, ∂_i x^α⟩ = ⟨x_i x^β, x^α⟩ α!` in coefficients. -/
theorem fischerWeight_mul_coeff_pderiv (i : Fin 2) (α β : Fin 2 →₀ ℕ) :
    fischerWeight β * (pderiv i (monomial α (1 : ℂ))).coeff β =
      (X i * monomial β (1 : ℂ)).coeff α * fischerWeight α := by
  classical
  rw [pderiv_monomial, X, monomial_mul_monomial, one_mul, coeff_monomial, coeff_monomial]
  by_cases h : α = Finsupp.single i 1 + β
  · subst h
    simp only [add_tsub_cancel_left, ite_true]
    fin_cases i <;> simp [fischerWeight, add_comm 1, Nat.factorial_succ] <;> ring
  · simp only [Ne.symm h, ite_false]
    split_ifs with h'
    · have hi : α i = 0 := by
        by_contra hi
        refine h (Finsupp.ext fun j ↦ ?_)
        have := DFunLike.congr_fun h' j
        rcases eq_or_ne j i with rfl | hj
        · simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same] at this
          simp only [Finsupp.add_apply, Finsupp.single_eq_same]
          omega
        · simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_of_ne hj] at this
          simpa [Finsupp.single_eq_of_ne hj] using this
      simp [hi]
    · simp

/-- The Gram matrix of the Fischer inner product on the monomials of degree `k`:
`diag((k - i)! i!)`. -/
def gram (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.diagonal fun i ↦ fischerWeight (expo k i)

theorem gram_transpose (k : ℕ) : (gram k)ᵀ = gram k :=
  Matrix.diagonal_transpose _

/-- `L'` is the adjoint of `L` for the Fischer inner product, written in the monomial bases of
every pair of degrees: `G_l [L]_{lk} = [L']_{kl}ᵀ G_k`. -/
def IsFischerAdjoint (L L' : Poly →ₗ[ℂ] Poly) : Prop :=
  ∀ k l, gram l * mat l k L = (mat k l L')ᵀ * gram k

theorem IsFischerAdjoint.symm {L L' : Poly →ₗ[ℂ] Poly} (h : IsFischerAdjoint L L') :
    IsFischerAdjoint L' L := fun k l ↦ by
  have := congrArg Matrix.transpose (h l k)
  rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, gram_transpose,
    gram_transpose, eq_comm] at this

theorem IsFischerAdjoint.add {L L' M M' : Poly →ₗ[ℂ] Poly} (h : IsFischerAdjoint L L')
    (h' : IsFischerAdjoint M M') : IsFischerAdjoint (L + M) (L' + M') := fun k l ↦ by
  rw [mat_add, mat_add, Matrix.mul_add, h k l, h' k l, Matrix.transpose_add, Matrix.add_mul]

theorem IsFischerAdjoint.smul {L L' : Poly →ₗ[ℂ] Poly} (c : ℂ) (h : IsFischerAdjoint L L') :
    IsFischerAdjoint (c • L) (c • L') := fun k l ↦ by
  rw [mat_smul, mat_smul, Matrix.mul_smul, h k l, Matrix.transpose_smul, Matrix.smul_mul]

theorem IsFischerAdjoint.sum {L L' : Fin 2 → Poly →ₗ[ℂ] Poly}
    (h : ∀ j, IsFischerAdjoint (L j) (L' j)) : IsFischerAdjoint (∑ j, L j) (∑ j, L' j) := by
  simpa [Fin.sum_univ_two] using (h 0).add (h 1)

/-- **`∂_i` and `x_i` are Fischer adjoint.** -/
theorem isFischerAdjoint_pderiv (i : Fin 2) :
    IsFischerAdjoint (pderiv i).toLinearMap (LinearMap.mulLeft ℂ (X i)) :=
  fun k l ↦ by
  ext a b
  rw [gram, gram, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply, mat_apply,
    mat_apply]
  exact fischerWeight_mul_coeff_pderiv i (expo k b) (expo l a)

/-- **`Φ_m` and `Ψ_m` are Fischer adjoint**: `(∂_m + (εx)_m)^♯ = x_m + (ε∂)_m`. -/
theorem isFischerAdjoint_phiMap (m : Fin 2) : IsFischerAdjoint (phiMap m) (psiMap m) := by
  have h : IsFischerAdjoint (LinearMap.mulLeft ℂ (linX eps m)) (epsD m) := by
    have e : LinearMap.mulLeft ℂ (linX eps m) = ∑ j, eps m j • LinearMap.mulLeft ℂ (X j) :=
      LinearMap.ext fun p ↦ by simp [linX, add_mul]
    rw [e, epsD]
    exact IsFischerAdjoint.sum fun j ↦ ((isFischerAdjoint_pderiv j).smul (eps m j)).symm
  rw [phiMap_eq, psiMap_eq]
  exact (isFischerAdjoint_pderiv m).add h

/-! ### The `ε`-contracted maps -/

/-- The `ε`-contraction `Σ_j ε_{mj} Φ_j`, whose blocks are the left factors of the reverse link
variable. -/
def epsPhi (m : Fin 2) : Poly →ₗ[ℂ] Poly :=
  ∑ j, eps m j • phiMap j

/-- The `ε`-contraction `Σ_j ε_{mj} Ψ_j`, whose blocks are the right factors of the reverse link
variable. -/
def epsPsi (m : Fin 2) : Poly →ₗ[ℂ] Poly :=
  ∑ j, eps m j • psiMap j

theorem isFischerAdjoint_epsPhi (m : Fin 2) : IsFischerAdjoint (epsPhi m) (epsPsi m) :=
  IsFischerAdjoint.sum fun j ↦ (isFischerAdjoint_phiMap j).smul (eps m j)

/-- `Σ_j ε_{mj} Φ_j = (ε∂)_m - x_m`, as `ε² = -1`. -/
theorem epsPhi_eq (m : Fin 2) : epsPhi m = epsD m - LinearMap.mulLeft ℂ (X m) :=
  LinearMap.ext fun p ↦ by
    fin_cases m <;>
      simp [epsPhi, epsD, phiMap_apply, linX, eps, Matrix.singletY, Fin.sum_univ_two] <;> ring

/-- `Σ_j ε_{mj} Ψ_j = (εx)_m - ∂_m`, as `ε² = -1`. -/
theorem epsPsi_eq (m : Fin 2) :
    epsPsi m = LinearMap.mulLeft ℂ (linX eps m) - (pderiv m).toLinearMap :=
  LinearMap.ext fun p ↦ by
    fin_cases m <;>
      simp [epsPsi, psiMap_apply, linX, eps, Matrix.singletY, Fin.sum_univ_two] <;> ring

theorem mat_pderiv_of_ne {J K : ℕ} (i : Fin 2) (h : J = K + 1 ∨ (J = 0 ∧ K = 0)) :
    mat J K (pderiv i).toLinearMap = 0 := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · exact mat_eq_zero_of_mapsDeg (mapsDeg_pderiv i K) (by omega)
  · simpa using mat_comp_pderiv_zero (l := 0) LinearMap.id i

theorem mat_epsD_of_ne {J K : ℕ} (i : Fin 2) (h : J = K + 1 ∨ (J = 0 ∧ K = 0)) :
    mat J K (epsD i) = 0 := by
  rw [epsD, mat_sum]
  simp [mat_smul, mat_pderiv_of_ne _ h]

theorem mat_mulLeft_of_ne {J K : ℕ} {q : Poly} (hq : q.IsHomogeneous 1)
    (h : K = J + 1 ∨ (J = 0 ∧ K = 0)) : mat J K (LinearMap.mulLeft ℂ q) = 0 :=
  mat_eq_zero_of_mapsDeg (mapsDeg_mulLeft hq K) (by omega)

/-- The sign `+1` on the blocks from `K` to `J = K + 1` and `-1` on the others. -/
def blockSign (J K : ℕ) : ℂ :=
  if J = K + 1 then 1 else -1

theorem blockSign_mul_self (J K : ℕ) : blockSign J K * blockSign J K = 1 := by
  unfold blockSign; split_ifs <;> norm_num

/-- **The `ε`-contraction of `Ψ` is `±Φ` on every block coupled by the link**:
`[Σ_j ε_{mj} Ψ_j]_{JK} = s_{JK} [Φ_m]_{JK}`. -/
theorem mat_epsPsi {J K : ℕ} (hK : K ∈ ({J - 1, J + 1} : Finset ℕ)) (m : Fin 2) :
    mat J K (epsPsi m) = blockSign J K • mat J K (phiMap m) := by
  rw [epsPsi_eq, phiMap_eq, mat_sub, mat_add]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hK
  by_cases hJ : J = K + 1
  · rw [mat_pderiv_of_ne m (.inl hJ)]
    simp [blockSign, hJ]
  · rw [mat_mulLeft_of_ne (isHomogeneous_linX eps m) (by omega)]
    simp [blockSign, hJ]

/-- **The `ε`-contraction of `Φ` is `±Ψ` on every block coupled by the link**:
`[Σ_j ε_{mj} Φ_j]_{KJ} = s_{JK} [Ψ_m]_{KJ}`. -/
theorem mat_epsPhi {J K : ℕ} (hK : K ∈ ({J - 1, J + 1} : Finset ℕ)) (m : Fin 2) :
    mat K J (epsPhi m) = blockSign J K • mat K J (psiMap m) := by
  rw [epsPhi_eq, psiMap_eq, mat_sub, mat_add]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hK
  by_cases hJ : J = K + 1
  · rw [mat_mulLeft_of_ne (isHomogeneous_X ℂ m) (by omega)]
    simp [blockSign, hJ]
  · rw [mat_epsD_of_ne m (by omega)]
    simp [blockSign, hJ]

/-! ### Real matrix elements -/

/-- A map whose matrix elements between the monomial bases are all real. -/
def IsRealMap (L : Poly →ₗ[ℂ] Poly) : Prop :=
  ∀ l k i j, star (mat l k L i j) = mat l k L i j

theorem IsRealMap.add {L M : Poly →ₗ[ℂ] Poly} (hL : IsRealMap L) (hM : IsRealMap M) :
    IsRealMap (L + M) := fun l k i j ↦ by
  simp [mat_add, hL l k i j, hM l k i j]

theorem IsRealMap.sub {L M : Poly →ₗ[ℂ] Poly} (hL : IsRealMap L) (hM : IsRealMap M) :
    IsRealMap (L - M) := fun l k i j ↦ by
  simp [mat_sub, hL l k i j, hM l k i j]

theorem IsRealMap.smul {L : Poly →ₗ[ℂ] Poly} {c : ℂ} (hc : star c = c) (hL : IsRealMap L) :
    IsRealMap (c • L) := fun l k i j ↦ by
  simp [mat_smul, hc, hL l k i j]

theorem IsRealMap.sum {L : Fin 2 → Poly →ₗ[ℂ] Poly} (hL : ∀ j, IsRealMap (L j)) :
    IsRealMap (∑ j, L j) := by
  simpa [Fin.sum_univ_two] using (hL 0).add (hL 1)

theorem star_eps (a b : Fin 2) : star (eps a b) = eps a b := by
  fin_cases a <;> fin_cases b <;> simp [eps, Matrix.singletY]

theorem isRealMap_pderiv (i : Fin 2) : IsRealMap (pderiv i).toLinearMap := fun l k a b ↦ by
  change star ((pderiv i (mono k b)).coeff (expo l a)) = (pderiv i (mono k b)).coeff (expo l a)
  rw [mono, pderiv_monomial, coeff_monomial]
  split_ifs <;> simp

theorem isRealMap_mulLeft_X (i : Fin 2) : IsRealMap (LinearMap.mulLeft ℂ (X i)) :=
  fun l k a b ↦ by
  change star ((X i * mono k b).coeff (expo l a)) = (X i * mono k b).coeff (expo l a)
  rw [mono, X, monomial_mul_monomial, coeff_monomial]
  split_ifs <;> simp

theorem mulLeft_linX (m : Fin 2) :
    LinearMap.mulLeft ℂ (linX eps m) = ∑ j, eps m j • LinearMap.mulLeft ℂ (X j) :=
  LinearMap.ext fun p ↦ by simp [linX, add_mul]

theorem isRealMap_epsD (m : Fin 2) : IsRealMap (epsD m) :=
  IsRealMap.sum fun j ↦ (isRealMap_pderiv j).smul (star_eps m j)

theorem isRealMap_mulLeft_linX (m : Fin 2) : IsRealMap (LinearMap.mulLeft ℂ (linX eps m)) := by
  rw [mulLeft_linX]
  exact IsRealMap.sum fun j ↦ (isRealMap_mulLeft_X j).smul (star_eps m j)

theorem isRealMap_epsPhi (m : Fin 2) : IsRealMap (epsPhi m) := by
  rw [epsPhi_eq]; exact (isRealMap_epsD m).sub (isRealMap_mulLeft_X m)

theorem isRealMap_epsPsi (m : Fin 2) : IsRealMap (epsPsi m) := by
  rw [epsPsi_eq]; exact (isRealMap_mulLeft_linX m).sub (isRealMap_pderiv m)

theorem conjTranspose_eq_transpose_of_real {a b : Type*} {A : Matrix a b ℂ}
    (h : ∀ i j, star (A i j) = A i j) : Aᴴ = Aᵀ := by
  ext i j; simp [Matrix.conjTranspose_apply, h]

theorem star_weight (J K : ℕ) : star (weight J K) = weight J K := by
  unfold weight; split_ifs <;> simp [pairWeight]

/-! ### The adjoint of a block -/

/-- The inverse of the Gram matrix of the Fischer inner product in degree `k`. -/
def gramInv (k : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.diagonal fun i ↦ (fischerWeight (expo k i))⁻¹

theorem gramInv_mul_gram (k : ℕ) : gramInv k * gram k = 1 := by
  rw [gramInv, gram, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg _ (funext fun i ↦ inv_mul_cancel₀ (fischerWeight_ne_zero _))

theorem gram_mul_gramInv (k : ℕ) : gram k * gramInv k = 1 := by
  rw [gramInv, gram, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg _ (funext fun i ↦ mul_inv_cancel₀ (fischerWeight_ne_zero _))

theorem IsFischerAdjoint.mat_mul_gramInv {L L' : Poly →ₗ[ℂ] Poly} (h : IsFischerAdjoint L L')
    (k l : ℕ) : mat l k L * gramInv k = gramInv l * (mat k l L')ᵀ := by
  calc mat l k L * gramInv k = gramInv l * (gram l * mat l k L) * gramInv k := by
        rw [← Matrix.mul_assoc, gramInv_mul_gram, Matrix.one_mul]
    _ = gramInv l * (mat k l L')ᵀ := by
        rw [h k l, Matrix.mul_assoc, Matrix.mul_assoc, gram_mul_gramInv, Matrix.mul_one]

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ g, (D g).det = 1)

theorem normCoupling_φ'_eq (m : Fin 2) (J K : ℕ) :
    (normCoupling D hD).φ' m J K = weight J K • (mat J K (epsPhi m))ᵀ := by
  rw [normCoupling_φ', epsPhi, mat_sum]
  simp [normCoupling_φ, mat_smul, smul_comm (weight J K)]

theorem normCoupling_ψ'_eq (m : Fin 2) (J K : ℕ) :
    (normCoupling D hD).ψ' m J K = (mat K J (epsPsi m))ᵀ := by
  rw [normCoupling_ψ', epsPsi, mat_sum]
  simp [normCoupling_ψ, mat_smul]

/-- **The left factor of the reverse link is the adjoint of the left factor of the link**, for
the Fischer inner products: `(φ'_{KJ})† G_J⁻¹ = s_{JK} G_K⁻¹ φ_{JK}`. -/
theorem conjTranspose_φ'_mul_gramInv {J K : ℕ} (hK : K ∈ ({J - 1, J + 1} : Finset ℕ))
    (m : Fin 2) :
    ((normCoupling D hD).φ' m K J)ᴴ * gramInv J =
      blockSign J K • (gramInv K * (normCoupling D hD).φ m J K) := by
  rw [normCoupling_φ'_eq, normCoupling_φ, Matrix.conjTranspose_smul, star_weight,
    conjTranspose_eq_transpose_of_real (fun i j ↦ by
      rw [Matrix.transpose_apply]; exact isRealMap_epsPhi m K J j i),
    Matrix.transpose_transpose, Matrix.smul_mul, (isFischerAdjoint_epsPhi m).mat_mul_gramInv,
    mat_epsPsi hK, Matrix.transpose_smul, Matrix.mul_smul, Matrix.mul_smul, weight_comm,
    smul_comm]

/-- **The right factor of the reverse link is the adjoint of the right factor of the link**:
`G_J (ψ'_{KJ})† = s_{JK} ψ_{JK} G_K`. -/
theorem gram_mul_conjTranspose_ψ' {J K : ℕ} (hK : K ∈ ({J - 1, J + 1} : Finset ℕ))
    (m : Fin 2) :
    gram J * ((normCoupling D hD).ψ' m K J)ᴴ =
      blockSign J K • ((normCoupling D hD).ψ m J K * gram K) := by
  rw [normCoupling_ψ'_eq, normCoupling_ψ,
    conjTranspose_eq_transpose_of_real (fun i j ↦ by
      rw [Matrix.transpose_apply]; exact isRealMap_epsPsi m J K j i),
    Matrix.transpose_transpose, (isFischerAdjoint_epsPhi m).symm K J, mat_epsPhi hK,
    Matrix.transpose_smul, Matrix.smul_mul]

/-! ### The inner product of the link space -/

/-- The Fischer–Hilbert–Schmidt inner product of two blocks of spin `J/2`,
`⟨Y, X⟩ = tr(Y† G_J⁻¹ X G_J)`: in the bases `x^α / √α!`, orthonormal for the Fischer inner
product, it is the Hilbert–Schmidt inner product `tr(Ỹ† X̃)` of `Ỹ = S⁻¹ Y S`, `S = G_J^{1/2}`. -/
def blockInner (J : ℕ) (Y X : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) : ℂ :=
  (Yᴴ * gramInv J * X * gram J).trace

/-- `blockInner J Y` as an additive map. -/
def blockInnerHom (J : ℕ) (Y : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) :
    Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ →+ ℂ where
  toFun := blockInner J Y
  map_zero' := by simp [blockInner]
  map_add' X X' := by simp [blockInner, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]

/-- **The inner product of the link space** `⊕_J V_J ⊗ V_J^*` of finitely supported wave
functions: the sum over the blocks of `LGT.SU2Irreps.blockInner`. -/
def linkInnerHom (Ψ : RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :
    (RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) →+ ℂ :=
  DFinsupp.sumAddHom fun J ↦ blockInnerHom J (Ψ J)

theorem linkInnerHom_single (Ψ : RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) (J : ℕ)
    (X : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) :
    linkInnerHom Ψ (DFinsupp.single J X) = blockInner J (Ψ J) X := by
  rw [linkInnerHom, DFinsupp.sumAddHom_single]
  rfl

theorem linkInnerHom_add (Ψ Ψ' Φ : RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :
    linkInnerHom (Ψ + Ψ') Φ = linkInnerHom Ψ Φ + linkInnerHom Ψ' Φ := by
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha J X Φ _ _ ih =>
    simp only [map_add, linkInnerHom_single, ih, DFinsupp.add_apply, blockInner,
      Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]
    ring

theorem linkInnerHom_zero (Φ : RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :
    linkInnerHom 0 Φ = 0 := by
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha J X Φ _ _ ih => simp [map_add, linkInnerHom_single, ih, blockInner]

theorem normCoupling_mem_nbr_comm {J K : ℕ} :
    K ∈ (normCoupling D hD).nbr J ↔ J ∈ (normCoupling D hD).nbr K := by
  simp only [normCoupling_nbr, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- The blockwise form of the adjointness of the reverse link variable. -/
theorem blockInner_φ'_ψ' {J K : ℕ} (hK : K ∈ ({J - 1, J + 1} : Finset ℕ)) (m m' : Fin 2)
    (Y : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ) (X : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) :
    blockInner J ((normCoupling D hD).φ' m' K J * Y * (normCoupling D hD).ψ' m K J) X =
      blockInner K Y ((normCoupling D hD).φ m' J K * X * (normCoupling D hD).ψ m J K) := by
  have h1 : ∀ W : Matrix (Fin (J + 1)) (Fin (K + 1)) ℂ,
      ((normCoupling D hD).φ' m' K J)ᴴ * (gramInv J * W) =
        blockSign J K • (gramInv K * ((normCoupling D hD).φ m' J K * W)) := fun W ↦ by
    rw [← Matrix.mul_assoc, conjTranspose_φ'_mul_gramInv hD hK, Matrix.smul_mul,
      Matrix.mul_assoc]
  unfold blockInner
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm ((normCoupling D hD).ψ' m K J)ᴴ]
  simp only [Matrix.mul_assoc]
  rw [gram_mul_conjTranspose_ψ' hD hK, h1]
  simp only [Matrix.mul_smul, smul_smul, blockSign_mul_self, one_smul]

theorem linkInnerHom_Urev_single (m m' : Fin 2) (K J : ℕ)
    (Y : Matrix (Fin (K + 1)) (Fin (K + 1)) ℂ) (X : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) :
    linkInnerHom ((normCoupling D hD).Urev m m' (DFinsupp.single K Y)) (DFinsupp.single J X) =
      linkInnerHom (DFinsupp.single K Y) ((normCoupling D hD).U m' m (DFinsupp.single J X)) := by
  rw [linkInnerHom_single, RepBasis.Coupling.Urev, RepBasis.blockOp_single_apply,
    RepBasis.Coupling.U, RepBasis.blockOp_single, map_sum]
  by_cases hK : K ∈ (normCoupling D hD).nbr J
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((normCoupling_mem_nbr_comm hD).1 hK) h,
      Finset.sum_eq_single K
      (fun L _ hL ↦ by rw [linkInnerHom_single, DFinsupp.single_eq_of_ne hL]; simp [blockInner])
      (fun h ↦ absurd hK h), linkInnerHom_single, DFinsupp.single_eq_same]
    exact blockInner_φ'_ψ' hD hK m m' Y X
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd ((normCoupling_mem_nbr_comm hD).2 h) hK,
      Finset.sum_eq_zero fun L hL ↦ by
      rw [linkInnerHom_single, DFinsupp.single_eq_of_ne (ne_of_mem_of_not_mem hL hK)]
      simp [blockInner]]
    simp [blockInner]

theorem linkInnerHom_Urev_single_right (m m' : Fin 2)
    (Ψ : RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) (J : ℕ)
    (X : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) :
    linkInnerHom ((normCoupling D hD).Urev m m' Ψ) (DFinsupp.single J X) =
      linkInnerHom Ψ ((normCoupling D hD).U m' m (DFinsupp.single J X)) := by
  induction Ψ using DFinsupp.induction with
  | h0 => simp [linkInnerHom_zero]
  | ha K Y Ψ _ _ ih =>
    rw [map_add, linkInnerHom_add, linkInnerHom_add, ih, linkInnerHom_Urev_single]

/-- **The reverse link variable is the adjoint of the link variable**: for the inner product of
the link space, `⟨U'_{mm'} Ψ, Φ⟩ = ⟨Ψ, U_{m'm} Φ⟩`, that is `U'_{mm'} = (U_{m'm})†`. -/
theorem linkInnerHom_Urev (m m' : Fin 2) (Ψ Φ : RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :
    linkInnerHom ((normCoupling D hD).Urev m m' Ψ) Φ =
      linkInnerHom Ψ ((normCoupling D hD).U m' m Φ) := by
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha J X Φ _ _ ih => simp only [map_add, ih, linkInnerHom_Urev_single_right]

/-- On the diagonal, the inner product of two blocks is `Σ_{ab} (b!/a!) |Y_{ab}|²`, with the
Fischer weights `a!`, `b!` of the row and the column. -/
theorem blockInner_self (J : ℕ) (Y : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) :
    blockInner J Y Y = ∑ a, ∑ b, (fischerWeight (expo J a))⁻¹ * fischerWeight (expo J b) *
      (star (Y a b) * Y a b) := by
  simp only [blockInner, gram, gramInv, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.conjTranspose_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- **The inner product of two blocks is positive definite.** -/
theorem blockInner_self_eq_zero_iff (J : ℕ) (Y : Matrix (Fin (J + 1)) (Fin (J + 1)) ℂ) :
    blockInner J Y Y = 0 ↔ Y = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp [blockInner]⟩
  set w : Fin (J + 1) → ℝ := fun a ↦ ((expo J a 0).factorial * (expo J a 1).factorial : ℕ)
  have hw : ∀ a, 0 < w a := fun a ↦ by
    simp only [w]; exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have key : ∀ a b, (fischerWeight (expo J a))⁻¹ * fischerWeight (expo J b) *
      (star (Y a b) * Y a b) = (((w a)⁻¹ * w b * Complex.normSq (Y a b) : ℝ) : ℂ) := by
    intro a b
    simp only [fischerWeight, w, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.normSq_eq_conj_mul_self, Complex.ofReal_natCast, starRingEnd_apply]
  rw [blockInner_self] at h
  simp only [key, ← Complex.ofReal_sum, Complex.ofReal_eq_zero] at h
  have hnn : ∀ a b, 0 ≤ (w a)⁻¹ * w b * Complex.normSq (Y a b) := fun a b ↦
    mul_nonneg (mul_nonneg (inv_nonneg.2 (hw a).le) (hw b).le) (Complex.normSq_nonneg _)
  ext a b
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ hnn a b).1 h a (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hnn a b).1 h1 b (Finset.mem_univ _)
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 (mul_ne_zero (inv_ne_zero (hw a).ne') (hw b).ne')
  · simpa using Complex.normSq_eq_zero.1 h3

end SU2Irreps

end LGT
