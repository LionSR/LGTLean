/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.Bogoliubov
import LGTLean.Realization.FermionGaussian.GaussianState
import LGTLean.Realization.StaggeredFermion

/-!
# The norm and the overlap of pairing states

For two sets of modes `a_i`, `i ∈ m`, and `b_j`, `j ∈ k`, and a matrix `T`, the pairing state
`ψ_T = exp(Σ_{ij} T_{ij} a†_i b†_j) |Ω⟩` has the overlaps

`⟨ψ_S, ψ_T⟩ = det(1 + S† T)`,

in particular the norm `‖ψ_T‖² = det(1 + T† T) = ∏_k (1 + λ_k²)` for the singular values `λ_k` of
`T`.

The source reads the norm off the singular value decomposition of `T`. The proof here is direct
and gives the overlap as well. The exchange of particles and holes of the modes `a` is an isometry
`B` (`LGT.FermionFock.exists_isometry_of_isCAR`) that maps the vacuum to the state `|A⟩` with the
modes `a` filled, and `ψ_T` to `Λ(L_T) |A⟩` with `L_T = [[1, 0], [-Tᵀ, 1]]`, a product of `|m|`
one-particle states. The matrix element `⟨A| Λ(M) |A⟩` is the determinant of the block of `M` of
the modes `a` (`LGT.FermionFock.exists_filled_inl`), here the block `1 + S̄ Tᵀ` of `L_S† L_T`.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 2089–2127 (the
norm, in the proof of Statement `lemma:A4`).

## Main results

* `LGT.FermionFock.exists_filled` — the state with a set of modes filled.
* `LGT.FermionFock.fockInner_pairingState` — `⟨ψ_S, ψ_T⟩ = det(1 + S† T)`.
* `LGT.FermionFock.fockInner_pairingState_self` — `‖ψ_T‖² = det(1 + T† T)`.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionFock

/-! ### Filled states -/

section Filled

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- If the rows of `M` outside `s` are those of the identity, then `Λ(M)` multiplies the state with
the modes `s` filled by `det M`. -/
private theorem secondQ_basis_eq_det_smul (M : Matrix n n ℂ) (s : Finset n)
    (hM : ∀ b, b ∉ s → ∀ j, M b j = (1 : Matrix n n ℂ) b j) :
    secondQ M (basis n s) = M.det • basis n s := by
  have key : ∀ t : Finset n, (∀ b ∈ t, b ∉ s) →
      secondQ M (basis n (Finset.univ \ t)) = M.det • basis n (Finset.univ \ t) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; rw [Finset.sdiff_empty, secondQ_basis_univ]
    | insert b t hb ih =>
      intro h
      have ih' := ih fun b' hb' ↦ h b' (Finset.mem_insert_of_mem hb')
      have hbs := h b (Finset.mem_insert_self b t)
      have hbt : b ∈ Finset.univ \ t := by simpa using hb
      have he : (Finset.univ \ t).erase b = Finset.univ \ insert b t := by
        ext x
        simp
      have hv : basis n (Finset.univ \ insert b t) =
          insertSign b ((Finset.univ \ t).erase b) • c b (basis n (Finset.univ \ t)) := by
        rw [c_basis_of_mem hbt, smul_smul, insertSign_mul_self (Finset.notMem_erase b _), one_smul,
          he]
      have hc : secondQ M (c b (basis n (Finset.univ \ t))) =
          c b (secondQ M (basis n (Finset.univ \ t))) := by
        rw [c_secondQ_apply]
        simp [hM b hbs, Matrix.one_apply]
      rw [hv, map_smul, hc, ih', map_smul, smul_comm]
  have h := key (Finset.univ \ s) fun b hb ↦ (Finset.mem_sdiff.mp hb).2
  rwa [sdiff_sdiff_right_self, Finset.univ_inter] at h

end Filled

/-- **The state with the modes `s` filled**: a unit vector annihilated by `c†_a` for `a ∈ s` and by
`c_b` for `b ∉ s`, an eigenvector of `Λ(M)` with eigenvalue `det M` when the rows of `M` outside `s`
are those of the identity, and of `Λ(diag d)` with eigenvalue `∏_{a ∈ s} d_a`. -/
theorem exists_filled {n : Type*} [Fintype n] [inst : DecidableEq n] (s : Finset n) :
    ∃ w : Fock n, fockInner n w w = 1 ∧ (∀ a ∈ s, cdag a w = 0) ∧ (∀ b, b ∉ s → c b w = 0) ∧
      (∀ M : Matrix n n ℂ, (∀ b, b ∉ s → ∀ j, M b j = (1 : Matrix n n ℂ) b j) →
        secondQ M w = M.det • w) ∧ ∀ d : n → ℂ, secondQ (diagonal d) w = (∏ a ∈ s, d a) • w := by
  have h : inst = @LinearOrder.toDecidableEq n (modeOrder n) := Subsingleton.elim _ _
  subst h
  let := modeOrder n
  exact ⟨basis n s, by rw [fockInner_basis_basis, ite_eq_left rfl],
    fun a ha ↦ cdag_basis_of_mem ha, fun b hb ↦ c_basis_of_notMem hb,
    fun M hM ↦ secondQ_basis_eq_det_smul M s hM, fun d ↦ secondQ_diagonal_basis d s⟩

variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

variable (m k) in
/-- **The state with the modes `a` filled and the modes `b` empty**: the expectation value of
`Λ(M)` is the determinant of the block of `M` of the modes `a`. -/
theorem exists_filled_inl : ∃ w : Fock (m ⊕ k), (∀ i, cdag (Sum.inl i) w = 0) ∧
    (∀ j, c (Sum.inr j) w = 0) ∧
    ∀ M : Matrix (m ⊕ k) (m ⊕ k) ℂ,
      fockInner (m ⊕ k) w (secondQ M w) = M.toBlocks₁₁.det := by
  obtain ⟨w, hw1, hcdag, hc, hdet, hdiag⟩ := exists_filled
    (Finset.univ.map Function.Embedding.inl : Finset (m ⊕ k))
  have hnot : ∀ j : k, (Sum.inr j : m ⊕ k) ∉ Finset.univ.map Function.Embedding.inl := by simp
  have hrow : ∀ N : Matrix m m ℂ, ∀ b : m ⊕ k, b ∉ Finset.univ.map Function.Embedding.inl →
      ∀ j, (fromBlocks N 0 0 1 : Matrix (m ⊕ k) (m ⊕ k) ℂ) b j =
        (1 : Matrix (m ⊕ k) (m ⊕ k) ℂ) b j := by
    rintro N (b | b) hb j
    · simp at hb
    · rcases j with j | j <;> simp [Matrix.one_apply]
  have hP : secondQ (fromBlocks 1 0 0 0 : Matrix (m ⊕ k) (m ⊕ k) ℂ) w = w := by
    have h := hdiag (Sum.elim 1 0)
    rw [Finset.prod_eq_one (by simp), one_smul, ← fromBlocks_diagonal] at h
    convert h using 3
    simp
  refine ⟨w, fun i ↦ hcdag _ (by simp), fun j ↦ hc _ (hnot j), fun M ↦ ?_⟩
  set P : Matrix (m ⊕ k) (m ⊕ k) ℂ := fromBlocks 1 0 0 0 with hPdef
  have h1 : Pᴴ * (M * P) = fromBlocks M.toBlocks₁₁ 0 0 1 * P := by
    conv_lhs => rw [← fromBlocks_toBlocks M]
    rw [hPdef, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply,
      fromBlocks_multiply]
    simp
  have h2 : fockInner (m ⊕ k) w (secondQ M w) =
      fockInner (m ⊕ k) w (secondQ (Pᴴ * (M * P)) w) := by
    conv_lhs => rw [← hP]
    rw [fockInner_secondQ_left, secondQ_mul, secondQ_mul]
    rfl
  rw [h2, h1, secondQ_mul, mul_apply_eq_comp, hP, hdet _ (hrow _), map_smul, hw1, smul_eq_mul,
    mul_one, det_fromBlocks_zero₂₁, det_one, mul_one]

/-! ### The overlap of two pairing states -/

/-- The operators after exchanging particles and holes of the modes `a`. -/
private def holeMode : m ⊕ k → Module.End ℂ (Fock (m ⊕ k)) :=
  Sum.elim (fun i ↦ cdag (Sum.inl i)) fun j ↦ c (Sum.inr j)

private def holeModeAdj : m ⊕ k → Module.End ℂ (Fock (m ⊕ k)) :=
  Sum.elim (fun i ↦ c (Sum.inl i)) fun j ↦ cdag (Sum.inr j)

/-- **The overlap of two pairing states**: for `ψ_T = exp(Σ_{ij} T_{ij} a†_i b†_j) |Ω⟩`,
`⟨ψ_S, ψ_T⟩ = det(1 + S† T)`. -/
theorem fockInner_pairingState (S T : Matrix m k ℂ) :
    fockInner (m ⊕ k) (pairingState S) (pairingState T) = (1 + Sᴴ * T).det := by
  obtain ⟨w, hwa, hwb, hw⟩ := exists_filled_inl m k
  have hw1 : fockInner (m ⊕ k) w w = 1 := by
    have h := hw 1
    rwa [secondQ_one, one_apply_eq_self, ← fromBlocks_one, toBlocks_fromBlocks₁₁, det_one] at h
  obtain ⟨B, hB1, hBcdag, hBc, hB⟩ := exists_isometry_of_isCAR (φ := holeMode) (φ' := holeModeAdj)
    (by
      rintro (i | j) u v
      · exact fockInner_c_left _ u v
      · exact fockInner_cdag_left _ u v)
    (by
      rintro (i | i) (j | j)
      · simp only [holeMode, holeModeAdj, Sum.elim_inl, Sum.inl.injEq]
        rw [add_comm, c_cdag]
        simp [eq_comm]
      · simpa [holeMode, holeModeAdj] using cdag_cdag _ _
      · simpa [holeMode, holeModeAdj] using c_c _ _
      · simp [holeMode, holeModeAdj, c_cdag])
    (by
      rintro (i | i) (j | j)
      · exact c_c _ _
      · simpa [holeModeAdj] using c_cdag (Sum.inl i : m ⊕ k) (Sum.inr j)
      · simpa [holeModeAdj, add_comm] using c_cdag (Sum.inl j : m ⊕ k) (Sum.inr i)
      · exact cdag_cdag _ _)
    (w := w) (by
      rintro (i | j)
      · exact hwa i
      · exact hwb j) hw1
  have hinj := injective_of_isometry hB
  let L : Matrix m k ℂ → Matrix (m ⊕ k) (m ⊕ k) ℂ := fun T ↦ fromBlocks 1 0 (-Tᵀ) 1
  have key : ∀ T : Matrix m k ℂ, B (pairingState T) = secondQ (L T) w := fun T ↦ by
    obtain ⟨z, hz⟩ := (bijective_of_isometry hB).2 (secondQ (L T) w)
    have hz1 : fockInner (m ⊕ k) 1 z = 1 := by
      rw [← hB, hz, hB1, hw]
      simp [L]
    have hza : ∀ i, c (Sum.inl i) z = ∑ j, T i j • cdag (Sum.inr j) z := fun i ↦ hinj (by
      rw [hBc, map_sum]
      simp only [map_smul, hBcdag, hz, holeMode, holeModeAdj, Sum.elim_inl, Sum.elim_inr]
      have h := secondQ_cdag_apply (L T) (Sum.inl i) w
      rw [hwa, map_zero, Fintype.sum_sum_type] at h
      simp only [L, fromBlocks_apply₁₁, fromBlocks_apply₂₁, Matrix.one_apply, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.neg_apply,
        transpose_apply, neg_smul, Finset.sum_neg_distrib] at h
      exact (add_neg_eq_zero.mp h.symm))
    have hzb : ∀ j, c (Sum.inr j) z = -∑ i, T i j • cdag (Sum.inl i) z := fun j ↦ hinj (by
      rw [hBc, map_neg, map_sum]
      simp only [map_smul, hBcdag, hz, holeMode, holeModeAdj, Sum.elim_inl, Sum.elim_inr]
      have h1 : ∀ i, c (Sum.inl i) (secondQ (L T) w) = secondQ (L T) (c (Sum.inl i) w) := fun i ↦ by
        rw [c_secondQ_apply, Fintype.sum_sum_type]
        simp [L, Matrix.one_apply]
      rw [c_secondQ_apply, Fintype.sum_sum_type]
      simp [L, Matrix.one_apply, h1, hwb])
    rw [← hz]
    congr 1
    rw [pairingState_eq_gaussianState]
    refine (eq_gaussianState hz1 fun i ↦ ?_).symm
    rcases i with i | j
    · rw [hza, Fintype.sum_sum_type]
      simp [fromBlocks_transpose]
    · rw [hzb, Fintype.sum_sum_type]
      simp [fromBlocks_transpose]
  rw [← hB, key, key, fockInner_secondQ_left, ← mul_apply_eq_comp, ← secondQ_mul, hw]
  have h : ((L S)ᴴ * L T).toBlocks₁₁ = (1 + T * Sᴴ)ᵀ := by
    simp only [L, fromBlocks_conjTranspose, fromBlocks_multiply, toBlocks_fromBlocks₁₁]
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm]
  rw [h, det_transpose, det_one_add_mul_comm]

/-- **The norm of a pairing state**: `‖exp(Σ_{ij} T_{ij} a†_i b†_j) |Ω⟩‖² = det(1 + T† T)`. Source:
arXiv:1507.08837, lines 2111–2127 (`𝒩 = ∏_k (1 + λ_k²)` for the singular values `λ_k` of `T`). -/
theorem fockInner_pairingState_self (T : Matrix m k ℂ) :
    fockInner (m ⊕ k) (pairingState T) (pairingState T) = (1 + Tᴴ * T).det :=
  fockInner_pairingState T T

end FermionFock

end LGT
