/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FermionOccupation
import LGTLean.Realization.FermionBilinear
import LGTLean.Realization.FermionEmbedding
import LGTLean.Realization.FermionGaussian.BCS
import LGTLean.Realization.FermionNumber
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Data.Finset.Interval

/-!
# Free fermions: the spectrum and the ground state of `ψ†hψ`

Let `h` be a Hermitian matrix on a finite set of modes, with the eigenvalues `λ_k` repeated
according to their multiplicity, and `ψ†hψ = Σ_{ab} h_{ab} ψ†_a ψ_b` its one-body operator on the
Fock space (`LGT.FermionFock.oneBody`). In the modes of an orthonormal eigenbasis of `h` it is
`Σ_k λ_k ψ†_k ψ_k`, so that `LGTLean.Net.FermionOccupation` applies.

* The multiplicity of the eigenvalue `z` is the number of sets `F` with `Σ_{k ∈ F} λ_k = z`
  (`LGT.FermionFock.finrank_eigenspace_oneBody`).
* The lowest eigenvalue is the sum `Σ_k min(λ_k, 0)` of the negative eigenvalues of `h`
  (`LGT.FermionFock.isLeast_freeEnergy`), the ground space has the dimension `2 ^ dim ker h`
  (`LGT.FermionFock.finrank_groundSpace`), and the ground state is unique exactly when `h` is
  invertible (`LGT.FermionFock.finrank_groundSpace_eq_one_iff`).
* Among the states of `p` fermions the lowest energy is the sum of the `p` lowest eigenvalues
  (`LGT.FermionFock.isLeast_sector`).
* If `h` is invertible, the ground state has the one-body expectation values
  `⟨ψ†qψ⟩ = Tr(q P)`, with `P` the spectral projection of `h` to the negative numbers
  (`LGT.FermionFock.expect_oneBody_of_ground`).

The statements hold for every Hermitian matrix, so for fermions on any lattice in any background
gauge field. They are not taken from a source, mention no gauge theory and belong in QICLean.
-/

open Matrix Module
open scoped ComplexOrder

noncomputable section

namespace LGT

namespace FermionFock

/-! ### Modes -/

section Modes

variable {κ n : Type*} [DecidableEq κ] [Fintype n] [DecidableEq n]

/-- The operators of an orthonormal family of modes are fermionic modes. -/
theorem isFermionModes_mode {U : Matrix κ n ℂ} (hU : U * Uᴴ = 1) :
    ManyBody.IsFermionModes (Algebra.ofId ℂ (End ℂ (Fock n))) (modeCdag U) (modeC U) :=
  .of_complex (fun k l ↦ by rw [modeC_mul_modeCdag hU, sub_add_cancel])
    (fun k l ↦ by rw [modeCdag_mul_modeCdag, neg_add_cancel])
    (fun k l ↦ by rw [modeC_mul_modeC, neg_add_cancel])

omit [DecidableEq κ] in
/-- The one-body operator of `V q V†` in the modes of the columns of `V`. -/
theorem oneBody_eq_sum_mode [Fintype κ] (V : Matrix n κ ℂ) (q : Matrix κ κ ℂ) :
    oneBody (V * q * Vᴴ) = ∑ k, ∑ l, q k l • (modeCdag Vᵀ k * modeC Vᵀ l) := by
  have h1 : ∀ k l, q k l • (modeCdag Vᵀ k * modeC Vᵀ l) =
      ∑ a, ∑ b, (V a k * q k l * star (V b l)) • (cdag a * c b) := fun k l ↦ by
    simp only [modeCdag, modeC, Finset.sum_mul_sum, smul_mul_smul_comm, transpose_apply,
      Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring_nf
  simp only [h1, oneBody_apply, Matrix.mul_apply, conjTranspose_apply, Finset.sum_smul,
    Finset.sum_mul]
  exact ((Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun a _ ↦ (Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm))))).symm

omit [Fintype n] [DecidableEq n] in
private theorem transpose_mul_conjTranspose_eq_one [Fintype n] {V : Matrix n κ ℂ}
    (hV : Vᴴ * V = 1) : Vᵀ * Vᵀᴴ = 1 := by
  change Vᵀ * Vᴴᵀ = 1
  rw [← transpose_mul, hV, transpose_one]

/-- For a complete orthonormal family of modes, the state without fermions is unique. -/
theorem finrank_occupationSpace_empty {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) :
    finrank ℂ (ManyBody.occupationSpace (modeCdag U) (modeC U) ∅) = 1 := by
  have h1 := (isFermionModes_mode hU).finrank_eq
  rw [finrank_fock] at h1
  exact Nat.eq_of_mul_eq_mul_left (by positivity) (h1.symm.trans (mul_one _).symm)

/-- **One-body expectation values of a state with definite occupation numbers**: for the modes of
the columns of a unitary matrix `V`, `⟨ψ†qψ⟩ = Tr(q V 1_F V†)`. -/
theorem expect_oneBody_of_mem [Fintype κ] {V : Matrix n κ ℂ} (hV : V * Vᴴ = 1) (hV' : Vᴴ * V = 1)
    {F : Finset κ} {v : Fock n} (hv : v ≠ 0)
    (h : v ∈ ManyBody.occupationSpace (modeCdag Vᵀ) (modeC Vᵀ) F) (q : Matrix n n ℂ) :
    expect v (oneBody q) =
      (q * (V * diagonal (fun k ↦ if k ∈ F then (1 : ℂ) else 0) * Vᴴ)).trace := by
  have hm := isFermionModes_mode (transpose_mul_conjTranspose_eq_one hV')
  have hn := ManyBody.mem_occupationSpace.mp h
  have h1 : ∀ k l, expect v (modeCdag Vᵀ k * modeC Vᵀ l) =
      if k = l then if l ∈ F then 1 else 0 else 0 := fun k l ↦ by
    have hv' := fockInner_self_eq_zero_iff.not.mpr hv
    rw [expect_apply, mul_apply_eq_comp]
    split_ifs with hkl hl
    · rw [hkl, hn l, ite_eq_left hl, div_self hv']
    · rw [hkl, hn l, ite_eq_right hl, map_zero, zero_div]
    · rw [div_eq_zero_iff]
      left
      have h2 := hn l
      split_ifs at h2 with hl
      · conv_lhs => rw [← h2]
        rw [fockInner_modeCdag_left, hm.c_cd_apply, ite_eq_right (Ne.symm hkl), h2, zero_sub,
          map_neg, hm.c_c_self, map_zero, map_zero, neg_zero]
      · have h3 := hm.c_cd_apply l l (modeC Vᵀ l v)
        rw [h2, map_zero, ite_eq_left rfl, hm.c_c_self, map_zero, sub_zero] at h3
        rw [← h3, map_zero, map_zero]
  have h2 : q = V * (Vᴴ * q * V) * Vᴴ := by
    simp only [← Matrix.mul_assoc, hV, Matrix.one_mul]
    rw [Matrix.mul_assoc, hV, Matrix.mul_one]
  conv_lhs => rw [h2, oneBody_eq_sum_mode]
  simp only [map_sum, map_smul, h1, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [← Matrix.mul_assoc q, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp [Matrix.trace, mul_diagonal]

end Modes

/-! ### Sums of eigenvalues -/

section Sums

variable {n : Type*} (a : n → ℝ)

private theorem sum_eq_sum_ite [Fintype n] [DecidableEq n] (F : Finset n) :
    ∑ k ∈ F, a k = ∑ k, if k ∈ F then a k else 0 := by
  simp

theorem sum_min_le [Fintype n] (F : Finset n) : ∑ k, min (a k) 0 ≤ ∑ k ∈ F, a k := by
  classical
  rw [sum_eq_sum_ite a F]
  exact Finset.sum_le_sum fun k _ ↦ by split_ifs <;> simp

/-- The sets with the smallest sum contain all negative numbers and no positive ones. -/
theorem sum_eq_sum_min_iff [Fintype n] [DecidableEq n] (F : Finset n) :
    ∑ k ∈ F, a k = ∑ k, min (a k) 0 ↔
      F ∈ Finset.Icc (Finset.univ.filter fun k ↦ a k < 0) (Finset.univ.filter fun k ↦ a k ≤ 0) := by
  rw [sum_eq_sum_ite, eq_comm,
    Finset.sum_eq_sum_iff_of_le fun k _ ↦ by split_ifs <;> simp, Finset.mem_Icc]
  simp only [Finset.mem_univ, true_implies, Finset.subset_iff,
    Finset.mem_filter, true_and, ← forall_and]
  refine forall_congr' fun k ↦ ?_
  by_cases hk : k ∈ F
  · simp [hk]
  · simp [hk, not_lt]

theorem card_sum_eq_sum_min [Fintype n] :
    Nat.card {F : Finset n // ∑ k ∈ F, a k = ∑ k, min (a k) 0} =
      2 ^ Fintype.card {k // a k = 0} := by
  classical
  simp only [sum_eq_sum_min_iff]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_Icc_finset]
  · rw [← Finset.card_sdiff_of_subset, Fintype.card_subtype]
    · congr 2
      ext k
      simp [le_antisymm_iff]
    · exact fun k hk ↦ by simpa using (Finset.mem_filter.mp hk).2.le
  · exact fun k hk ↦ by simpa using (Finset.mem_filter.mp hk).2.le

/-- If the numbers in `G` are at most those outside, `G` has the smallest sum among the sets with
as many elements. -/
theorem sum_le_sum_of_card_eq {F G : Finset n} (hG : ∀ i ∈ G, ∀ j ∉ G, a i ≤ a j)
    (h : F.card = G.card) : ∑ k ∈ G, a k ≤ ∑ k ∈ F, a k := by
  classical
  rw [← Finset.sum_sdiff_le_sum_sdiff]
  have h1 : (G \ F).card = (F \ G).card := Finset.card_sdiff_comm h.symm
  let e := Finset.equivOfCardEq h1
  rw [← Finset.sum_coe_sort, ← Finset.sum_coe_sort (F \ G), ← e.sum_comp]
  exact Finset.sum_le_sum fun i _ ↦ hG _ (Finset.mem_sdiff.mp i.property).1 _
    (Finset.mem_sdiff.mp (e i).property).2

end Sums

/-! ### The spectrum and the ground state -/

variable {n : Type*} [Fintype n] [DecidableEq n] {h : Matrix n n ℂ} (hh : h.IsHermitian)

/-- **The energy of the filled negative modes**, `Σ_k min(λ_k, 0)`. -/
def freeEnergy : ℝ :=
  ∑ k, min (hh.eigenvalues k) 0

/-- The modes of an orthonormal eigenbasis. -/
private def eigenModes : Matrix n n ℂ :=
  (hh.eigenvectorUnitary : Matrix n n ℂ)ᵀ

private theorem eigenModes_mul : eigenModes hh * (eigenModes hh)ᴴ = 1 :=
  transpose_mul_conjTranspose_eq_one (Unitary.coe_star_mul_self _)

private theorem oneBody_eq : oneBody h =
    ∑ k, (hh.eigenvalues k : ℂ) • (modeCdag (eigenModes hh) k * modeC (eigenModes hh) k) := by
  conv_lhs => rw [hh.spectral_theorem, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
    oneBody_eq_sum_mode]
  simp [diagonal_apply, eigenModes]

private theorem totalNumber_eq : totalNumber n =
    ∑ k, (1 : ℂ) • (modeCdag (eigenModes hh) k * modeC (eigenModes hh) k) := by
  have h1 : totalNumber n = oneBody 1 := by
    simp [totalNumber, oneBody_apply, Matrix.one_apply, number]
  have h2 : (1 : Matrix n n ℂ) = (hh.eigenvectorUnitary : Matrix n n ℂ) * 1 *
      (hh.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    rw [Matrix.mul_one]
    exact (Unitary.coe_mul_star_self _).symm
  rw [h1, h2, oneBody_eq_sum_mode]
  simp [Matrix.one_apply, eigenModes]

/-- **The multiplicity of an eigenvalue of `ψ†hψ`** is the number of sets of eigenvalues of `h`,
counted with multiplicity, with this sum. -/
theorem finrank_eigenspace_oneBody (z : ℂ) :
    finrank ℂ ((oneBody h).eigenspace z) =
      Nat.card {F : Finset n // ∑ k ∈ F, (hh.eigenvalues k : ℂ) = z} := by
  rw [oneBody_eq hh, (isFermionModes_mode (eigenModes_mul hh)).finrank_eigenspace,
    finrank_occupationSpace_empty (eigenModes_mul hh), mul_one]

/-- **The eigenvalues of `ψ†hψ`** are the sums of eigenvalues of `h`. -/
theorem hasEigenvalue_oneBody_iff (z : ℂ) :
    (oneBody h).HasEigenvalue z ↔ ∃ F : Finset n, z = ∑ k ∈ F, (hh.eigenvalues k : ℂ) := by
  rw [oneBody_eq hh, (isFermionModes_mode (eigenModes_mul hh)).hasEigenvalue_iff]

/-- **The lowest eigenvalue of `ψ†hψ`** is the sum of the negative eigenvalues of `h`. -/
theorem isLeast_freeEnergy :
    IsLeast {E : ℝ | (oneBody h).HasEigenvalue (E : ℂ)} (freeEnergy hh) := by
  constructor
  · refine (hasEigenvalue_oneBody_iff hh _).mpr
      ⟨Finset.univ.filter fun k ↦ hh.eigenvalues k < 0, ?_⟩
    rw [freeEnergy, ← (sum_eq_sum_min_iff _ _).mpr (Finset.left_mem_Icc.mpr fun k hk ↦ ?_)]
    · push_cast; rfl
    · simpa using (Finset.mem_filter.mp hk).2.le
  · intro E hE
    obtain ⟨F, hF⟩ := (hasEigenvalue_oneBody_iff hh _).mp hE
    rw [← Complex.ofReal_sum, Complex.ofReal_inj] at hF
    exact hF ▸ sum_min_le _ F

/-- **The dimension of the ground space** of `ψ†hψ` is `2 ^ dim ker h`. -/
theorem finrank_groundSpace :
    finrank ℂ ((oneBody h).eigenspace (freeEnergy hh : ℂ)) =
      2 ^ finrank ℂ (LinearMap.ker h.mulVecLin) := by
  have h1 : finrank ℂ (LinearMap.ker h.mulVecLin) = Fintype.card {k // hh.eigenvalues k = 0} := by
    have h2 : h.rank + finrank ℂ (LinearMap.ker h.mulVecLin) = finrank ℂ (n → ℂ) :=
      h.finrank_range_mulVecLin ▸ h.mulVecLin.finrank_range_add_finrank_ker
    have h3 := Fintype.card_subtype_compl fun k ↦ hh.eigenvalues k = 0
    have h4 := Fintype.card_subtype_le fun k ↦ hh.eigenvalues k = 0
    rw [hh.rank_eq_card_non_zero_eigs, finrank_fintype_fun_eq_card] at h2
    simp only [ne_eq] at h2
    lia
  rw [h1, finrank_eigenspace_oneBody hh, ← card_sum_eq_sum_min]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun F ↦ by
    rw [freeEnergy, ← Complex.ofReal_sum, Complex.ofReal_inj])

/-- **The ground state is unique** exactly when `h` is invertible. -/
theorem finrank_groundSpace_eq_one_iff :
    finrank ℂ ((oneBody h).eigenspace (freeEnergy hh : ℂ)) = 1 ↔ IsUnit h := by
  rw [finrank_groundSpace, Nat.pow_eq_one, or_iff_right (by norm_num),
    Submodule.finrank_eq_zero, LinearMap.ker_eq_bot, ← Matrix.mulVec_injective_iff_isUnit]
  rfl

/-- **The lowest energy of `p` fermions** is the sum of the `p` lowest eigenvalues of `h`: of the
eigenvalues in a set `G` of `p` labels with `λ_i ≤ λ_j` for `i ∈ G` and `j ∉ G`. -/
theorem isLeast_sector {G : Finset n}
    (hG : ∀ i ∈ G, ∀ j ∉ G, hh.eigenvalues i ≤ hh.eigenvalues j) :
    IsLeast {E : ℝ | ∃ v : Fock n, v ≠ 0 ∧ totalNumber n v = (G.card : ℂ) • v ∧
      oneBody h v = (E : ℂ) • v} (∑ k ∈ G, hh.eigenvalues k) := by
  have hm := isFermionModes_mode (eigenModes_mul hh)
  constructor
  · obtain ⟨e⟩ := hm.nonempty_equiv G
    have h1 : 0 < finrank ℂ (ManyBody.occupationSpace (modeCdag (eigenModes hh))
        (modeC (eigenModes hh)) G) := by
      rw [← e.finrank_eq, finrank_occupationSpace_empty (eigenModes_mul hh)]
      exact one_pos
    have := Module.nontrivial_of_finrank_pos h1
    obtain ⟨v, hv⟩ := exists_ne (0 : ManyBody.occupationSpace (modeCdag (eigenModes hh))
      (modeC (eigenModes hh)) G)
    refine ⟨v, by simpa using hv, ?_, ?_⟩
    · rw [totalNumber_eq hh, ManyBody.IsFermionModes.sum_number_apply v.property]
      simp
    · rw [oneBody_eq hh, ManyBody.IsFermionModes.sum_number_apply v.property]
      push_cast
      rfl
  · rintro E ⟨v, hv, h1, h2⟩
    obtain ⟨F, hF⟩ := hm.exists_forall_eq_sum hv
    rw [totalNumber_eq hh] at h1
    rw [oneBody_eq hh] at h2
    have h3 := hF _ _ h1
    have h4 := hF _ _ h2
    rw [← Complex.ofReal_sum, Complex.ofReal_inj] at h4
    rw [h4]
    refine sum_le_sum_of_card_eq _ hG ?_
    simpa using h3.symm

/-- **The one-body expectation values of the ground state** are those of the spectral projection of
`h` to the negative numbers, if `h` is invertible. -/
theorem expect_oneBody_of_ground (hu : IsUnit h) {v : Fock n} (hv : v ≠ 0)
    (h1 : oneBody h v = (freeEnergy hh : ℂ) • v) (q : Matrix n n ℂ) :
    expect v (oneBody q) = (q * cfc (fun x : ℝ ↦ if x < 0 then (1 : ℝ) else 0) h).trace := by
  have h0 : ∀ k, hh.eigenvalues k ≠ 0 := fun k hk ↦ by
    have h2 := (Matrix.isUnit_iff_isUnit_det _).mp hu
    rw [hh.det_eq_prod_eigenvalues, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff] at h2
    exact h2 k (Finset.mem_univ k) (by simp [hk])
  have h2 : v ∈ ManyBody.occupationSpace (modeCdag (eigenModes hh)) (modeC (eigenModes hh))
      (Finset.univ.filter fun k ↦ hh.eigenvalues k < 0) := by
    rw [oneBody_eq hh] at h1
    refine (isFermionModes_mode (eigenModes_mul hh)).mem_occupationSpace_of_apply_eq
      (fun F hF ↦ ?_) h1
    rw [← Complex.ofReal_sum, Complex.ofReal_inj, eq_comm, freeEnergy, sum_eq_sum_min_iff,
      Finset.mem_Icc] at hF
    refine subset_antisymm (hF.2.trans fun k hk ↦ ?_) hF.1
    simpa using (Finset.mem_filter.mp hk).2.lt_of_ne (h0 k)
  have h3 := expect_oneBody_of_mem (V := (hh.eigenvectorUnitary : Matrix n n ℂ))
    (Unitary.coe_mul_star_self _) (Unitary.coe_star_mul_self _) hv h2 q
  have h4 : (fun k ↦ if k ∈ Finset.univ.filter fun k ↦ hh.eigenvalues k < 0 then (1 : ℂ) else 0) =
      RCLike.ofReal ∘ (fun x : ℝ ↦ if x < 0 then (1 : ℝ) else 0) ∘ hh.eigenvalues := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    split_ifs <;> simp
  rw [h3, h4, hh.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]

end FermionFock

end LGT

end
