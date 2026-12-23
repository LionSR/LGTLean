/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.Gaussian
import LGTLean.Realization.FermionPairing

/-!
# Gauge invariance of a Gaussian state in terms of its covariance matrix

Modes `i` with integer charges `s_i` carry the generator `G = Σ_i s_i n_i`
(`LGT.FermionFock.chargeOp`) and the gauge transformations `e^{iφG}`, which are the second
quantizations of the diagonal matrices `e^{iφ s_i}` (`LGT.FermionFock.phase`,
`LGT.FermionFock.toMatrixAlgEquiv_phase`). This file proves the four statements of
arXiv:1507.08837, appendix `app:covariance`, for `N_n` modes `a_i` of charge `-1` and `N_p` modes
`b_j` of charge `+1`, that is, for the set of modes `m ⊕ k` and
`G = Σ_j b†_j b_j - Σ_i a†_i a_i`, and a Gaussian vector `F`:

* **A1**: the covariance matrix is invariant under `e^{iφG}` for every `φ` if and only if
  `G F = q F` for an integer `q`;
* **A2**: this is equivalent to `R_{ab} = 0`, `R_{ba} = 0`, `Q_{aa} = 0`, `Q_{bb} = 0`;
* **A3**: if `G F = q F` then `Tr R_{bb} - Tr R_{aa} = -iq + (i/2)(N_p - N_n)`;
* **A4**: `G F = q F` if and only if the blocks of A2 vanish and the trace condition of A3 holds.

A1 and the forms of A2 and A3 for arbitrary integer charges are stated as well. Only A1 and the
"if" direction of A4 use that `F` is Gaussian. The proof of A1 is that of the source: a Gaussian
vector is determined up to a scalar by its covariance matrix, so `e^{iφG} F` is a multiple of `F`
for every `φ`, and all occupation numbers in `F` have the same charge.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, appendix
`app:covariance`, lines 1905–2042.

## Main definitions

* `LGT.FermionFock.phase` — the gauge transformation `e^{iφG}`.
* `LGT.FermionFock.gaussCharge` — the charges `-1` of the modes `a` and `+1` of the modes `b`.

## Main results

* `LGT.FermionFock.covR_phase_apply`, `LGT.FermionFock.covQ_phase_apply` — the phases of the
  blocks of the covariance matrix.
* `LGT.FermionFock.IsGaussian.covDirac_phase_eq_iff_exists_charge` — Statement A1.
* `LGT.FermionFock.covDirac_phase_eq_iff_blocks` — Statement A2.
* `LGT.FermionFock.trace_covR_sub_trace_covR` — Statement A3.
* `LGT.FermionFock.IsGaussian.charge_iff` — Statement A4.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The gauge transformations of integer charges -/

/-- **The gauge transformation `e^{iφG}`** of modes with integer charges `s`, the second
quantization of the diagonal matrix `e^{iφ s_i}`. Source: arXiv:1507.08837, lines 1914–1917. -/
def phase (s : n → ℤ) (φ : ℝ) : Module.End ℂ (Fock n) :=
  secondQ (diagonal fun i ↦ Complex.exp (φ * s i * Complex.I))

/-- **`e^{iφG}` is the exponential of `iφG`**, in the matrices of any basis of the Fock space. -/
theorem toMatrixAlgEquiv_phase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : Module.Basis ι ℂ (Fock n)) (s : n → ℤ) (φ : ℝ) :
    LinearMap.toMatrixAlgEquiv v (phase s φ) = NormedSpace.exp
      ((Complex.I * φ) • LinearMap.toMatrixAlgEquiv v (chargeOp fun i ↦ (s i : ℂ))) := by
  have h : (diagonal fun i ↦ Complex.exp (φ * s i * Complex.I)) =
      NormedSpace.exp ((Complex.I * φ) • diagonal fun i ↦ (s i : ℂ)) := by
    rw [← diagonal_smul, Matrix.exp_diagonal]
    congr 1
    funext i
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    ring
  rw [phase, h, toMatrixAlgEquiv_secondQ_exp, map_smul, map_smul, chargeOp_eq_oneBody]

private theorem phase_unitary (s : n → ℤ) (φ : ℝ) :
    (diagonal fun i ↦ Complex.exp (φ * s i * Complex.I)) *
      (diagonal fun i ↦ Complex.exp (φ * s i * Complex.I))ᴴ = 1 := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp

/-- `R_{kl} ↦ e^{iφ(s_k - s_l)} R_{kl}`. Source: arXiv:1507.08837, lines 1918–1927. -/
theorem covR_phase_apply (s : n → ℤ) (φ : ℝ) {v : Fock n} (hv : v ≠ 0) (k l : n) :
    covR (phase s φ v) k l = Complex.exp (φ * (s k - s l) * Complex.I) * covR v k l := by
  rw [phase, covR_secondQ (phase_unitary s φ) hv, diagonal_conjTranspose, mul_diagonal,
    diagonal_mul, Pi.star_apply, Complex.star_def, ← Complex.exp_conj, mul_right_comm,
    ← Complex.exp_add]
  congr 2
  simp
  ring

/-- `Q_{kl} ↦ e^{iφ(s_k + s_l)} Q_{kl}`. Source: arXiv:1507.08837, lines 1918–1927. -/
theorem covQ_phase_apply (s : n → ℤ) (φ : ℝ) {v : Fock n} (hv : v ≠ 0) (k l : n) :
    covQ (phase s φ v) k l = Complex.exp (φ * (s k + s l) * Complex.I) * covQ v k l := by
  rw [phase, covQ_secondQ (phase_unitary s φ) hv, diagonal_transpose, mul_diagonal,
    diagonal_mul, mul_right_comm, ← Complex.exp_add]
  congr 2
  ring

/-- `e^{iφx} = 1` for every `φ` only if `x = 0`. -/
private theorem eq_zero_of_forall_exp {x : ℤ}
    (h : ∀ φ : ℝ, Complex.exp (φ * x * Complex.I) = 1) : x = 0 := by
  by_contra hx
  have hx' : (x : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hx
  have h' := h (Real.pi / x)
  push_cast at h'
  rw [div_mul_cancel₀ _ hx', Complex.exp_pi_mul_I] at h'
  norm_num at h'

/-- **The covariance matrices are equal if and only if their blocks `R` and `Q` are.** -/
theorem covDirac_eq_iff {v w : Fock n} :
    covDirac v = covDirac w ↔ covR v = covR w ∧ covQ v = covQ w := by
  refine ⟨fun h ↦ ⟨congrArg toBlocks₂₂ h, congrArg toBlocks₂₁ h⟩, fun h ↦ ?_⟩
  rw [covDirac, h.1, h.2, covDirac]

/-- **Statement A2 for arbitrary integer charges**: the covariance matrix is invariant under
`e^{iφG}` for every `φ` if and only if `R_{kl} = 0` for modes of different charges and `Q_{kl} = 0`
for modes whose charges are not opposite. -/
theorem covDirac_phase_eq_iff (s : n → ℤ) {v : Fock n} (hv : v ≠ 0) :
    (∀ φ : ℝ, covDirac (phase s φ v) = covDirac v) ↔
      (∀ k l, s k ≠ s l → covR v k l = 0) ∧ ∀ k l, s k + s l ≠ 0 → covQ v k l = 0 := by
  simp only [covDirac_eq_iff, forall_and]
  refine and_congr ⟨fun h k l hkl ↦ ?_, fun h φ ↦ ?_⟩ ⟨fun h k l hkl ↦ ?_, fun h φ ↦ ?_⟩
  · by_contra h0
    refine hkl (sub_eq_zero.mp (eq_zero_of_forall_exp fun φ ↦ ?_))
    have h' := congrFun (congrFun (h φ) k) l
    rw [covR_phase_apply s φ hv] at h'
    push_cast
    exact (mul_eq_right₀ h0).mp h'
  · ext k l
    rw [covR_phase_apply s φ hv]
    by_cases hkl : s k = s l
    · simp [hkl]
    · rw [h k l hkl, mul_zero]
  · by_contra h0
    refine hkl (eq_zero_of_forall_exp fun φ ↦ ?_)
    have h' := congrFun (congrFun (h φ) k) l
    rw [covQ_phase_apply s φ hv] at h'
    push_cast
    exact (mul_eq_right₀ h0).mp h'
  · ext k l
    rw [covQ_phase_apply s φ hv]
    by_cases hkl : s k + s l = 0
    · have : (s k : ℂ) + s l = 0 := by exact_mod_cast hkl
      simp [this]
    · rw [h k l hkl, mul_zero]

/-! ### The charge of the occupation basis -/

section Basis

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- `Λ(diag d) |t⟩ = ∏_{a ∈ t} d_a |t⟩`. -/
theorem secondQ_diagonal_basis (d : n → ℂ) (t : Finset n) :
    secondQ (diagonal d) (basis n t) = (∏ a ∈ t, d a) • basis n t := by
  induction t using Finset.induction_on with
  | empty => rw [basis_empty, secondQ_one_apply, Finset.prod_empty, one_smul]
  | insert a t ha ih =>
    have h : basis n (insert a t) = insertSign a t • cdag a (basis n t) := by
      rw [cdag_basis_of_notMem ha, smul_smul, insertSign_mul_self ha, one_smul]
    have h1 : secondQ (diagonal d) (cdag a (basis n t)) =
        d a • cdag a (secondQ (diagonal d) (basis n t)) := by
      rw [secondQ_cdag_apply, Finset.sum_eq_single a, diagonal_apply_eq]
      · intro b _ hb
        rw [diagonal_apply_ne _ hb, zero_smul]
      · exact fun h ↦ absurd (Finset.mem_univ a) h
    rw [h, map_smul, h1, ih, map_smul, Finset.prod_insert ha, smul_smul (d a), smul_comm]

/-- `G |t⟩ = (Σ_{a ∈ t} w_a) |t⟩`. -/
theorem chargeOp_basis (w : n → ℂ) (t : Finset n) :
    chargeOp w (basis n t) = (∑ a ∈ t, w a) • basis n t := by
  rw [chargeOp, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, number_basis, smul_ite, smul_zero]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_smul]

/-- `e^{iφG} |t⟩ = e^{iφ Σ_{a ∈ t} s_a} |t⟩`. -/
theorem phase_basis (s : n → ℤ) (φ : ℝ) (t : Finset n) :
    phase s φ (basis n t) =
      Complex.exp (φ * (∑ a ∈ t, s a : ℤ) * Complex.I) • basis n t := by
  rw [phase, secondQ_diagonal_basis, ← Complex.exp_sum]
  congr 2
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

/-- The coefficients of `K v` for an operator `K` diagonal in the occupation basis. -/
private theorem repr_of_diagonal {K : Module.End ℂ (Fock n)} {κ : Finset n → ℂ}
    (hK : ∀ t, K (basis n t) = κ t • basis n t) (v : Fock n) (t : Finset n) :
    (basis n).repr (K v) t = κ t * (basis n).repr v t := by
  have h : ((basis n).coord t).comp K = κ t • (basis n).coord t := by
    refine (basis n).ext fun t' ↦ ?_
    rw [LinearMap.comp_apply, hK, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs with h
    · rw [h]
    · simp
  exact LinearMap.congr_fun h v

private theorem exists_repr_ne_zero {v : Fock n} (hv : v ≠ 0) : ∃ t, (basis n).repr v t ≠ 0 := by
  by_contra h0
  push Not at h0
  exact hv ((basis n).ext_elem fun t ↦ by rw [h0, map_zero, Finsupp.zero_apply])

private theorem exists_int_charge_aux (s : n → ℤ) {v : Fock n} (hv : v ≠ 0) {q : ℂ}
    (hq : chargeOp (fun i ↦ (s i : ℂ)) v = q • v) : ∃ z : ℤ, q = z := by
  obtain ⟨t, ht⟩ := exists_repr_ne_zero hv
  have h := repr_of_diagonal (chargeOp_basis fun i ↦ (s i : ℂ)) v t
  rw [hq, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
  exact ⟨∑ a ∈ t, s a, by rw [mul_right_cancel₀ ht h]; push_cast; rfl⟩

private theorem exists_charge_aux (s : n → ℤ) {v : Fock n} (hv : v ≠ 0) :
    (∃ q : ℤ, chargeOp (fun i ↦ (s i : ℂ)) v = (q : ℂ) • v) ↔
      ∀ φ : ℝ, ∃ z : ℂ, phase s φ v = z • v := by
  have hG := repr_of_diagonal (chargeOp_basis fun i ↦ (s i : ℂ)) v
  have hP := fun φ ↦ repr_of_diagonal (phase_basis s φ) v
  constructor
  · rintro ⟨q, hq⟩ φ
    refine ⟨Complex.exp (φ * q * Complex.I), (basis n).ext_elem fun t ↦ ?_⟩
    rw [hP, map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases ht : (basis n).repr v t = 0
    · rw [ht, mul_zero, mul_zero]
    · have h := hG t
      rw [hq, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
      rw [mul_right_cancel₀ ht h]
      push_cast
      rfl
  · intro h
    obtain ⟨t₀, ht₀⟩ := exists_repr_ne_zero hv
    refine ⟨∑ a ∈ t₀, s a, (basis n).ext_elem fun t ↦ ?_⟩
    rw [hG, map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases ht : (basis n).repr v t = 0
    · rw [ht, mul_zero, mul_zero]
    · have hst : ∑ a ∈ t, s a - ∑ a ∈ t₀, s a = 0 := eq_zero_of_forall_exp fun φ ↦ by
        obtain ⟨z, hz⟩ := h φ
        have h1 := hP φ t
        have h2 := hP φ t₀
        rw [hz, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1 h2
        push_cast at h1 h2 ⊢
        rw [mul_sub, sub_mul, Complex.exp_sub, ← mul_right_cancel₀ ht h1,
          ← mul_right_cancel₀ ht₀ h2, div_self]
        rw [mul_right_cancel₀ ht h1]
        exact Complex.exp_ne_zero _
      rw [← sub_eq_zero.mp hst]
      push_cast
      rfl

end Basis

/-- **The charges are integers.** Source: arXiv:1507.08837, line 1968. -/
theorem exists_int_of_charge (s : n → ℤ) {v : Fock n} (hv : v ≠ 0) {q : ℂ}
    (hq : chargeOp (fun i ↦ (s i : ℂ)) v = q • v) : ∃ z : ℤ, q = z := by
  let := modeOrder n
  refine exists_int_charge_aux s hv ?_
  convert hq

/-- **A vector is a charge eigenvector if and only if it is multiplied by a number under every
`e^{iφG}`**; the charge is then an integer. Source: arXiv:1507.08837, lines 1966–1970. -/
theorem exists_charge_iff (s : n → ℤ) {v : Fock n} (hv : v ≠ 0) :
    (∃ q : ℤ, chargeOp (fun i ↦ (s i : ℂ)) v = (q : ℂ) • v) ↔
      ∀ φ : ℝ, ∃ z : ℂ, phase s φ v = z • v := by
  let := modeOrder n
  convert exists_charge_aux s hv

theorem phase_ne_zero (s : n → ℤ) (φ : ℝ) {v : Fock n} (hv : v ≠ 0) : phase s φ v ≠ 0 :=
  secondQ_ne_zero (phase_unitary s φ) hv

/-- The covariance matrix of a charge eigenvector is invariant. -/
theorem covDirac_phase_of_charge (s : n → ℤ) {v : Fock n} (hv : v ≠ 0)
    (h : ∃ q : ℤ, chargeOp (fun i ↦ (s i : ℂ)) v = (q : ℂ) • v) (φ : ℝ) :
    covDirac (phase s φ v) = covDirac v := by
  obtain ⟨z, hz⟩ := (exists_charge_iff s hv).mp h φ
  have hz0 : z ≠ 0 := fun h0 ↦ phase_ne_zero s φ hv (by rw [hz, h0, zero_smul])
  rw [covDirac_eq_corr (phase_ne_zero s φ hv), hz, corr_smul hz0, ← covDirac_eq_corr hv]

/-- **Statement A1**: the covariance matrix of a Gaussian vector `F` is invariant under `e^{iφG}`
for every `φ` if and only if `G F = q F` for an integer `q`. Source: arXiv:1507.08837,
lines 1947–1970. -/
theorem IsGaussian.covDirac_phase_eq_iff_exists_charge (s : n → ℤ) {F : Fock n}
    (hF : IsGaussian F) :
    (∀ φ : ℝ, covDirac (phase s φ F) = covDirac F) ↔
      ∃ q : ℤ, chargeOp (fun i ↦ (s i : ℂ)) F = (q : ℂ) • F := by
  refine ⟨fun h ↦ (exists_charge_iff s hF.ne_zero).mpr fun φ ↦ ?_,
    fun h ↦ covDirac_phase_of_charge s hF.ne_zero h⟩
  obtain ⟨z, _, hz⟩ := hF.exists_eq_smul (phase_ne_zero s φ hF.ne_zero) (h φ).symm
  exact ⟨z, hz⟩

/-! ### The charge from the covariance matrix -/

/-- **The occupation of a mode**: `⟨α†_k α_k⟩ = i R_{kk} + 1/2`. Source: arXiv:1507.08837,
lines 2019–2022. -/
theorem expect_number {v : Fock n} (hv : v ≠ 0) (k : n) :
    expect v (number k) = Complex.I * covR v k k + 1 / 2 := by
  have h : c k * cdag k - cdag k * c k = 1 - (2 : ℂ) • number k := by
    rw [← c_cdag_self k, number, two_smul]
    abel
  rw [covR, of_apply, h, map_sub, map_smul, expect_one hv, smul_eq_mul]
  linear_combination (-1 / 2 + expect v (number k)) * Complex.I_mul_I

/-- `⟨G⟩ = i Σ_k w_k R_{kk} + (1/2) Σ_k w_k`. -/
theorem expect_chargeOp (w : n → ℂ) {v : Fock n} (hv : v ≠ 0) :
    expect v (chargeOp w) = Complex.I * ∑ k, w k * covR v k k + (1 / 2) * ∑ k, w k := by
  rw [chargeOp, map_sum]
  simp only [map_smul, expect_number hv, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by ring

omit [DecidableEq n] in
/-- The expectation value of an operator in an eigenvector. -/
theorem expect_of_eq_smul {v : Fock n} (hv : v ≠ 0) {K : Module.End ℂ (Fock n)} {q : ℂ}
    (h : K v = q • v) : expect v K = q := by
  rw [expect_apply, h, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ (fockInner_self_ne_zero hv)]

/-! ### Negative and positive modes -/

section Bipartite

variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

variable (m k) in
omit [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] in
/-- **The charges of the negative modes `a_i` (`Sum.inl i`, charge `-1`) and of the positive modes
`b_j` (`Sum.inr j`, charge `+1`).** Source: arXiv:1507.08837, `fiducialG`, lines 278–297. -/
def gaussCharge : m ⊕ k → ℤ :=
  Sum.elim (fun _ ↦ -1) fun _ ↦ 1

variable (m k) in
/-- **The local Gauss operator** `G = Σ_j b†_j b_j - Σ_i a†_i a_i`. Source: arXiv:1507.08837,
`fiducialG`, lines 278–297, and lines 2015–2018. -/
def gaussOp : Module.End ℂ (Fock (m ⊕ k)) :=
  chargeOp fun i ↦ (gaussCharge m k i : ℂ)

theorem gaussOp_eq :
    gaussOp m k = ∑ j, number (Sum.inr j) - ∑ i, number (Sum.inl i) := by
  rw [gaussOp, chargeOp, Fintype.sum_sum_type]
  simp only [gaussCharge, Sum.elim_inl, Sum.elim_inr, Int.cast_neg, Int.cast_one, neg_smul,
    one_smul, Finset.sum_neg_distrib]
  abel

/-- **Statement A2**: the covariance matrix of a nonzero vector is invariant under `e^{iφG}` for
every `φ` if and only if `R_{ab} = 0`, `R_{ba} = 0`, `Q_{aa} = 0` and `Q_{bb} = 0`. Source:
arXiv:1507.08837, lines 1975–2003. -/
theorem covDirac_phase_eq_iff_blocks {F : Fock (m ⊕ k)} (hF : F ≠ 0) :
    (∀ φ : ℝ, covDirac (phase (gaussCharge m k) φ F) = covDirac F) ↔
      (covR F).toBlocks₁₂ = 0 ∧ (covR F).toBlocks₂₁ = 0 ∧
        (covQ F).toBlocks₁₁ = 0 ∧ (covQ F).toBlocks₂₂ = 0 := by
  rw [covDirac_phase_eq_iff _ hF]
  constructor
  · rintro ⟨hR, hQ⟩
    exact ⟨by ext i j; exact hR _ _ (by simp [gaussCharge]),
      by ext i j; exact hR _ _ (by simp [gaussCharge]),
      by ext i j; exact hQ _ _ (by simp [gaussCharge]),
      by ext i j; exact hQ _ _ (by simp [gaussCharge])⟩
  · rintro ⟨h1, h2, h3, h4⟩
    constructor
    · rintro (i | i) (j | j) h
      · exact absurd rfl h
      · exact congrFun (congrFun h1 i) j
      · exact congrFun (congrFun h2 i) j
      · exact absurd rfl h
    · rintro (i | i) (j | j) h
      · exact congrFun (congrFun h3 i) j
      · exact absurd (by simp [gaussCharge]) h
      · exact absurd (by simp [gaussCharge]) h
      · exact congrFun (congrFun h4 i) j

/-- `⟨G⟩ = i (Tr R_{bb} - Tr R_{aa}) + (N_p - N_n)/2`. Source: arXiv:1507.08837,
lines 2023–2026. -/
theorem expect_gaussOp {F : Fock (m ⊕ k)} (hF : F ≠ 0) :
    expect F (gaussOp m k) =
      Complex.I * ((covR F).toBlocks₂₂.trace - (covR F).toBlocks₁₁.trace) +
        1 / 2 * ((Fintype.card k : ℂ) - Fintype.card m) := by
  rw [gaussOp, expect_chargeOp _ hF, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [gaussCharge, Sum.elim_inl, Sum.elim_inr, Int.cast_neg, Int.cast_one, trace,
    diag_apply, toBlocks₁₁, toBlocks₂₂, of_apply, neg_mul, one_mul, Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

/-- **Statement A3**: if `G F = q F` then `Tr R_{bb} - Tr R_{aa} = -iq + (i/2)(N_p - N_n)`. Source:
arXiv:1507.08837, label `lemma:A3`, lines 2005–2028. -/
theorem trace_covR_sub_trace_covR {F : Fock (m ⊕ k)} (hF : F ≠ 0) {q : ℂ}
    (h : gaussOp m k F = q • F) :
    (covR F).toBlocks₂₂.trace - (covR F).toBlocks₁₁.trace =
      -Complex.I * q + Complex.I / 2 * ((Fintype.card k : ℂ) - Fintype.card m) := by
  have h1 := expect_gaussOp hF
  rw [expect_of_eq_smul hF h] at h1
  rw [h1]
  linear_combination ((covR F).toBlocks₂₂.trace - (covR F).toBlocks₁₁.trace) * Complex.I_mul_I

/-- **Statement A4**: a Gaussian vector `F` satisfies `G F = q F` if and only if `R_{ab} = 0`,
`R_{ba} = 0`, `Q_{aa} = 0`, `Q_{bb} = 0` and `Tr R_{bb} - Tr R_{aa} = -iq + (i/2)(N_p - N_n)`.
Source: arXiv:1507.08837, lines 2032–2038. -/
theorem IsGaussian.charge_iff {F : Fock (m ⊕ k)} (hF : IsGaussian F) (q : ℂ) :
    gaussOp m k F = q • F ↔
      ((covR F).toBlocks₁₂ = 0 ∧ (covR F).toBlocks₂₁ = 0 ∧
        (covQ F).toBlocks₁₁ = 0 ∧ (covQ F).toBlocks₂₂ = 0) ∧
      (covR F).toBlocks₂₂.trace - (covR F).toBlocks₁₁.trace =
        -Complex.I * q + Complex.I / 2 * ((Fintype.card k : ℂ) - Fintype.card m) := by
  have hq : ∀ {q q' : ℂ}, gaussOp m k F = q' • F →
      (covR F).toBlocks₂₂.trace - (covR F).toBlocks₁₁.trace =
        -Complex.I * q + Complex.I / 2 * ((Fintype.card k : ℂ) - Fintype.card m) → q' = q := by
    intro q q' h1 h2
    rw [trace_covR_sub_trace_covR hF.ne_zero h1, add_left_inj] at h2
    exact mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) h2
  constructor
  · intro h
    obtain ⟨z, rfl⟩ := exists_int_of_charge (gaussCharge m k) hF.ne_zero h
    exact ⟨(covDirac_phase_eq_iff_blocks hF.ne_zero).mp
      (covDirac_phase_of_charge _ hF.ne_zero ⟨z, h⟩), trace_covR_sub_trace_covR hF.ne_zero h⟩
  · rintro ⟨h, htr⟩
    obtain ⟨q', hq'⟩ := (hF.covDirac_phase_eq_iff_exists_charge _).mp
      ((covDirac_phase_eq_iff_blocks hF.ne_zero).mpr h)
    rw [← hq hq' htr]
    exact hq'

end Bipartite

end FermionFock

end LGT
