/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.Gaussian
import LGTLean.Realization.FermionPairing

/-!
# The exponential Gaussian states are Gaussian vectors

The state `ψ_T = exp(Σ_{ij} T_{ij} c†_i c†_j) |Ω⟩` (`LGT.FermionFock.gaussianState`) satisfies

`c_k ψ_T = Σ_j (T - Tᵀ)_{kj} c†_j ψ_T` for every mode `k`, and `⟨Ω, ψ_T⟩ = 1`,

and it is the only vector that does (`LGT.FermionFock.eq_gaussianState`). It is therefore
annihilated by the `|n|` independent combinations `c_k - Σ_j (T - Tᵀ)_{kj} c†_j` of the modes,
that is, Gaussian in the sense of `LGT.FermionFock.IsGaussian`. Conversely every Gaussian vector
whose annihilators can be solved for the operators `c_k` is a multiple of some `ψ_T`
(`LGT.FermionFock.eq_smul_gaussianState`).

In particular the fiducial state `exp(Σ_{ij} T_{ij} a†_i b†_j) |Ω⟩` of arXiv:1507.08837 is Gaussian.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, `fst` (lines 129–137),
`eqA` (lines 307–317) and lines 318–322.

## Main results

* `LGT.FermionFock.c_gaussianState` — the annihilators of `ψ_T`.
* `LGT.FermionFock.isGaussian_gaussianState`, `LGT.FermionFock.isGaussian_pairingState`.
* `LGT.FermionFock.eq_gaussianState` — the characterization of `ψ_T`.
* `LGT.FermionFock.eq_smul_gaussianState`.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Common annihilators -/

/-- The annihilators of a nonzero vector are spanned by any `|n|` independent ones. -/
theorem annihilators_eq_span {v : Fock n} (hv : v ≠ 0) {κ : Type*} [Fintype κ]
    (hκ : Fintype.card κ = Fintype.card n) {w : κ → n ⊕ n → ℂ} (hw : LinearIndependent ℂ w)
    (h : ∀ i, field (w i) v = 0) : annihilators v = Submodule.span ℂ (Set.range w) := by
  refine (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr h)) ?_).symm
  rw [finrank_span_eq_card hw, hκ,
    (IsGaussian.of_linearIndependent hv hκ hw h).finrank_annihilators]

/-- **Vectors with `|n|` independent common annihilators are proportional.** -/
theorem exists_eq_smul_of_field_eq_zero {v u : Fock n} (hv : v ≠ 0) {κ : Type*} [Fintype κ]
    (hκ : Fintype.card κ = Fintype.card n) {w : κ → n ⊕ n → ℂ} (hw : LinearIndependent ℂ w)
    (h : ∀ i, field (w i) v = 0) (hu : ∀ i, field (w i) u = 0) : ∃ z : ℂ, u = z • v :=
  (IsGaussian.of_linearIndependent hv hκ hw h).exists_eq_smul_of_annihilators_le (by
    rw [annihilators_eq_span hv hκ hw h]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hu))

/-- The coefficients of `c_k - Σ_j A_{kj} c†_j`. -/
def graphAnnihilator (A : Matrix n n ℂ) (k : n) : n ⊕ n → ℂ :=
  Sum.elim (Pi.single k 1) (-A k)

theorem field_graphAnnihilator (A : Matrix n n ℂ) (k : n) (v : Fock n) :
    field (graphAnnihilator A k) v = c k v - ∑ j, A k j • cdag j v := by
  rw [field_apply_apply, Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · rw [Finset.sum_eq_single k]
    · simp [graphAnnihilator]
    · intro b _ hb
      simp [graphAnnihilator, hb]
    · exact fun h ↦ absurd (Finset.mem_univ k) h
  · simp [graphAnnihilator]

omit [Fintype n] in
theorem linearIndependent_graphAnnihilator [Finite n] (A : Matrix n n ℂ) :
    LinearIndependent ℂ (graphAnnihilator A) := by
  refine LinearIndependent.of_comp
    (LinearMap.funLeft ℂ ℂ (Sum.inl : n → n ⊕ n)) ?_
  have h : (LinearMap.funLeft ℂ ℂ (Sum.inl : n → n ⊕ n)) ∘ graphAnnihilator A =
      fun k ↦ (Pi.single k 1 : n → ℂ) := by
    funext k j
    simp [graphAnnihilator, LinearMap.funLeft_apply]
  rw [h]
  exact Pi.linearIndependent_single_one n ℂ

/-- A nonzero vector with `c_k v = Σ_j A_{kj} c†_j v` is Gaussian. -/
theorem isGaussian_of_c_eq {v : Fock n} (hv : v ≠ 0) {A : Matrix n n ℂ}
    (h : ∀ k, c k v = ∑ j, A k j • cdag j v) : IsGaussian v :=
  IsGaussian.of_linearIndependent hv rfl (linearIndependent_graphAnnihilator A) fun k ↦ by
    rw [field_graphAnnihilator, h, sub_self]

/-- Two vectors with `c_k v = Σ_j A_{kj} c†_j v` for the same `A` are proportional. -/
theorem exists_eq_smul_of_c_eq {v u : Fock n} (hv : v ≠ 0) {A : Matrix n n ℂ}
    (h : ∀ k, c k v = ∑ j, A k j • cdag j v) (hu : ∀ k, c k u = ∑ j, A k j • cdag j u) :
    ∃ z : ℂ, u = z • v :=
  exists_eq_smul_of_field_eq_zero hv rfl (linearIndependent_graphAnnihilator A)
    (fun k ↦ by rw [field_graphAnnihilator, h, sub_self])
    fun k ↦ by rw [field_graphAnnihilator, hu, sub_self]

/-- The matrix `A` of a nonzero vector with `c_k v = Σ_j A_{kj} c†_j v` is antisymmetric. -/
theorem transpose_eq_neg_of_c_eq {v : Fock n} (hv : v ≠ 0) {A : Matrix n n ℂ}
    (h : ∀ k, c k v = ∑ j, A k j • cdag j v) : Aᵀ = -A := by
  have hm : ∀ k, graphAnnihilator A k ∈ annihilators v := fun k ↦ by
    rw [mem_annihilators, field_graphAnnihilator, h, sub_self]
  ext k l
  have h1 := sum_mul_swap_eq_zero_of_mem_annihilators hv (hm k) (hm l)
  rw [Fintype.sum_sum_type] at h1
  simp only [graphAnnihilator, Sum.swap_inl, Sum.swap_inr, Sum.elim_inl, Sum.elim_inr,
    Pi.neg_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  rw [transpose_apply, Matrix.neg_apply]
  linear_combination -h1

/-! ### The state `ψ_T` -/

/-- `[c_k, Σ_{ij} T_{ij} c†_i c†_j] = Σ_j (T - Tᵀ)_{kj} c†_j`. -/
theorem c_mul_quadratic (T : Matrix n n ℂ) (k : n) :
    c k * quadratic T = quadratic T * c k + ∑ j, (T - Tᵀ) k j • cdag j := by
  have h : ∀ i j, c k * (cdag i * cdag j) = cdag i * cdag j * c k +
      ((if k = i then cdag j else 0) - if k = j then cdag i else 0) := fun i j ↦ by
    have h1 : ∀ i, c k * cdag i = (if k = i then 1 else 0) - cdag i * c k := fun i ↦
      eq_sub_of_add_eq (c_cdag k i)
    rw [← mul_assoc, h1, sub_mul, mul_assoc, h1, mul_sub, mul_assoc]
    split_ifs <;> simp <;> abel
  simp only [pairingOf_apply, id, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, h, smul_add,
    smul_mul_assoc, Finset.sum_add_distrib, smul_sub, Finset.sum_sub_distrib, smul_ite, smul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Matrix.sub_apply, transpose_apply, sub_smul]
  congr 2
  rw [Finset.sum_comm]
  simp

/-- **The annihilators of `ψ_T`**: `c_k ψ_T = Σ_j (T - Tᵀ)_{kj} c†_j ψ_T`. -/
theorem c_gaussianState (T : Matrix n n ℂ) (k : n) :
    c k (gaussianState T) = ∑ j, (T - Tᵀ) k j • cdag j (gaussianState T) := by
  have hcomm : ∀ j, Commute (quadratic T) (cdag j) := fun j ↦
    (commute_pairingOf id id (fun i i' ↦ (commute_cdag_mul_cdag i i' j).symm) T).symm
  have h := mul_exp_eq_exp_mul_add_of_isNilpotent (isNilpotent_pairingOf id id T)
    (c_mul_quadratic T k) (Commute.sum_right _ _ _ fun j _ ↦ (hcomm j).smul_right _)
  have hexp : ∀ j, gaussianOp T * cdag j = cdag j * gaussianOp T := fun j ↦
    (mul_exp_eq_exp_mul_of_isNilpotent (isNilpotent_pairingOf id id T)
      (isNilpotent_pairingOf id id T) (hcomm j).symm.eq).symm
  have h' := LinearMap.congr_fun h 1
  rw [Module.End.mul_apply, Module.End.mul_apply, LinearMap.add_apply, c_one, zero_add] at h'
  refine h'.trans ?_
  rw [LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.smul_apply, map_smul]
  exact congrArg _ (LinearMap.congr_fun (hexp j) 1)

/-- **The vacuum amplitude of `ψ_T` is one.** -/
@[simp]
theorem fockInner_one_gaussianState (T : Matrix n n ℂ) : fockInner n 1 (gaussianState T) = 1 := by
  obtain ⟨k, hk⟩ := isNilpotent_pairingOf id id T
  have h0 : ∀ y, fockInner n 1 (quadratic T y) = 0 := fun y ↦ by
    simp only [pairingOf_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      Module.End.mul_apply, fockInner_one_cdag, smul_zero, Finset.sum_const_zero]
  have hk' : quadratic T ^ (k + 1) = 0 := pow_eq_zero_of_le k.le_succ hk
  rw [gaussianState, gaussianOp, IsNilpotent.exp_eq_sum hk', Finset.sum_range_succ',
    LinearMap.add_apply, map_add, LinearMap.sum_apply, map_sum, Finset.sum_eq_zero, zero_add]
  · simp
  · intro i _
    rw [LinearMap.smul_apply, pow_succ', Module.End.mul_apply, ← Rat.cast_smul_eq_qsmul ℂ,
      map_smul, h0, smul_zero]

theorem gaussianState_ne_zero (T : Matrix n n ℂ) : gaussianState T ≠ 0 := fun h ↦ by
  have h1 := fockInner_one_gaussianState T
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- **The state `exp(Σ_{ij} T_{ij} c†_i c†_j) |Ω⟩` is Gaussian.** Source: arXiv:1507.08837,
lines 129–137 and 318–322. -/
theorem isGaussian_gaussianState (T : Matrix n n ℂ) : IsGaussian (gaussianState T) :=
  isGaussian_of_c_eq (gaussianState_ne_zero T) (c_gaussianState T)

/-- **The characterization of `ψ_T`**: it is the only vector `v` with vacuum amplitude one and
`c_k v = Σ_j (T - Tᵀ)_{kj} c†_j v` for every `k`. -/
theorem eq_gaussianState {T : Matrix n n ℂ} {v : Fock n} (h1 : fockInner n 1 v = 1)
    (h : ∀ k, c k v = ∑ j, (T - Tᵀ) k j • cdag j v) : v = gaussianState T := by
  obtain ⟨z, hz⟩ := exists_eq_smul_of_c_eq (gaussianState_ne_zero T) (c_gaussianState T) h
  rw [hz, map_smul, fockInner_one_gaussianState, smul_eq_mul, mul_one] at h1
  rw [hz, h1, one_smul]

/-- `ψ_T` depends only on the antisymmetric part of `T`. -/
theorem gaussianState_congr {T S : Matrix n n ℂ} (h : T - Tᵀ = S - Sᵀ) :
    gaussianState T = gaussianState S :=
  eq_gaussianState (fockInner_one_gaussianState T) fun k ↦ by rw [c_gaussianState, h]

omit [Fintype n] [DecidableEq n] in
/-- For an antisymmetric matrix `A` the state `exp((1/2) Σ_{ij} A_{ij} c†_i c†_j) |Ω⟩` satisfies
`c_k ψ = Σ_j A_{kj} c†_j ψ`, because `A/2 - (A/2)ᵀ = A`. -/
theorem half_smul_sub_transpose {A : Matrix n n ℂ} (hA : Aᵀ = -A) :
    (1 / 2 : ℂ) • A - ((1 / 2 : ℂ) • A)ᵀ = A := by
  rw [transpose_smul, hA]
  module

/-- **A nonzero vector with `c_k v = Σ_j A_{kj} c†_j v` is a multiple of an exponential Gaussian
state.** -/
theorem eq_smul_gaussianState {v : Fock n} (hv : v ≠ 0) {A : Matrix n n ℂ}
    (h : ∀ k, c k v = ∑ j, A k j • cdag j v) :
    v = fockInner n 1 v • gaussianState ((1 / 2 : ℂ) • A) := by
  have hA := half_smul_sub_transpose (transpose_eq_neg_of_c_eq hv h)
  obtain ⟨z, hz⟩ := exists_eq_smul_of_c_eq (gaussianState_ne_zero ((1 / 2 : ℂ) • A))
    (c_gaussianState _) (hA.symm ▸ h)
  rw [hz, map_smul, fockInner_one_gaussianState, smul_eq_mul, mul_one]

/-! ### The pairing state of two sets of modes -/

section Bipartite

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **The fiducial state `exp(Σ_{ij} T_{ij} a†_i b†_j) |Ω⟩` is Gaussian.** Source:
arXiv:1507.08837, `eqA`, lines 307–317. -/
theorem isGaussian_pairingState (T : Matrix m n ℂ) : IsGaussian (pairingState T) := by
  rw [pairingState_eq_gaussianState]
  exact isGaussian_gaussianState _

end Bipartite

end FermionFock

end LGT
