/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.MomentumBCS
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The parent Hamiltonian of a state of BCS type

Let `ψ_k` be an orthonormal family of modes, `k ↦ k̄` an involution of the labels, `α` an even and
`β` an odd function of the labels. The quasi-particle annihilators

`A_k = α_k ψ_k - β_k ψ†_{k̄}`

(`LGT.FermionFock.quasiC`) annihilate the state `∏_{k ∈ S} (α_k + β_k ψ†_k ψ†_{k̄}) |Ω⟩`
(`LGT.FermionFock.quasiC_bcsState`) and satisfy `{A_k, A_l} = 0` and
`{A_k, A†_l} = δ_{kl} E(k)` with `E(k) = |α(k)|² + |β(k)|²`. The parent Hamiltonian is
`H = Σ_k A†_k A_k` (`LGT.FermionFock.bcsHamiltonian`).

* `H ≥ 0`, and the state of BCS type is a ground state of energy zero, the only one if `E` has no
  zeros and the family of modes is complete
  (`LGT.FermionFock.exists_eq_smul_bcsState_of_bcsHamiltonian`).
* The eigenvalues of `H` are the sums `Σ_{k ∈ F} E(k)` over sets `F` of labels
  (`LGT.FermionFock.hasEigenvalue_bcsHamiltonian_iff`): `E` is the dispersion relation.
* In the physical fermions `2H - Σ_k E(k)` is the Bogoliubov–de Gennes Hamiltonian with the
  coefficients `R₀ = |α|² - |β|²` and `Δ₀ = 2ᾱβ`
  (`LGT.FermionFock.two_smul_bcsHamiltonian_sub`).
* For the momenta of a finite abelian group of translations, `H` is a sum of translates of one
  nonnegative term, each of which annihilates the state. The term acts on the sites in the supports
  of the Fourier coefficients of `α` and `β` (`LGT.FermionFock.bcsHamiltonian_eq_sum_site`), so its
  range does not depend on the size of the group if `α` and `β` are trigonometric polynomials.

**Scope restriction (the determinant of the Gaussian map):** the source introduces the dispersion
relation as `𝒟(k) = det(D - G_in(k))` and finds `𝒟 = E / (256 γ)` with a constant `γ` that it does
not compute (lines 2400–2445). Here `E` is the dispersion relation of the Hamiltonian with the
coefficients `R₀`, `Δ₀` of lines 1047–1050; the determinant does not occur. See
`docs/paper-gaps/zbwc15_parent_hamiltonian.tex`.

Nothing in this file mentions gauge theory. It belongs in QICLean, next to the fermionic Gaussian
states, and is here until its interface is settled.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837 (`Papers/1507.08837/U1PEPS.tex`), lines
709–760, 905–935, 991–996 and 1046–1080.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

/-! ### Linear combinations of commuting idempotents -/

/-- Commuting idempotents `P_k` have a common eigenvector of the form `X v`, where `X` commutes with
everything that commutes with all `P_k`. -/
private theorem exists_mul_apply_ne_zero {κ M : Type*} [DecidableEq κ] [AddCommGroup M] [Module ℂ M]
    {P : κ → Module.End ℂ M} (hP : ∀ k, P k * P k = P k) (hc : ∀ k l, Commute (P k) (P l)) {v : M}
    (hv : v ≠ 0) (s : Finset κ) :
    ∃ F ⊆ s, ∃ X : Module.End ℂ M, X v ≠ 0 ∧ (∀ Y, (∀ k, Commute Y (P k)) → Commute Y X) ∧
      ∀ k ∈ s, P k * X = if k ∈ F then X else 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, 1, hv, fun Y _ ↦ Commute.one_right Y, by simp⟩
  | insert j s hj ih =>
    obtain ⟨F, hF, X, hX, hY, h⟩ := ih
    have hjF : j ∉ F := fun h' ↦ hj (hF h')
    by_cases h0 : (P j * X) v = 0
    · refine ⟨F, hF.trans (Finset.subset_insert _ _), X - P j * X, ?_, fun Y hY' ↦
        (hY Y hY').sub_right ((hY' j).mul_right (hY Y hY')), fun k hk ↦ ?_⟩
      · rwa [LinearMap.sub_apply, h0, sub_zero]
      · rcases Finset.mem_insert.mp hk with rfl | hk
        · rw [ite_eq_right hjF, mul_sub, ← mul_assoc, hP, sub_self]
        · rw [mul_sub, ← mul_assoc, (hc k j).eq, mul_assoc, h k hk]
          split_ifs <;> simp
    · refine ⟨insert j F, Finset.insert_subset_insert _ hF, P j * X, h0, fun Y hY' ↦
        (hY' j).mul_right (hY Y hY'), fun k hk ↦ ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [ite_eq_left (Finset.mem_insert_self _ _), ← mul_assoc, hP]
      · have hkj : k ≠ j := fun h' ↦ hj (h' ▸ hk)
        rw [← mul_assoc, (hc k j).eq, mul_assoc, h k hk]
        simp only [Finset.mem_insert, hkj, false_or]
        split_ifs <;> simp

/-- The eigenvalues of a linear combination of commuting idempotents are sums of its coefficients
over subsets. -/
private theorem exists_eq_sum_of_commute {κ M : Type*} [Fintype κ] [AddCommGroup M]
    [Module ℂ M] {P : κ → Module.End ℂ M} (hP : ∀ k, P k * P k = P k)
    (hc : ∀ k l, Commute (P k) (P l)) (a : κ → ℂ) {v : M} (hv : v ≠ 0) {z : ℂ}
    (h : (∑ k, a k • P k) v = z • v) : ∃ F : Finset κ, z = ∑ k ∈ F, a k := by
  classical
  obtain ⟨F, -, X, hX, hY, hF⟩ := exists_mul_apply_ne_zero hP hc hv Finset.univ
  refine ⟨F, ?_⟩
  have h1 : Commute (∑ k, a k • P k) X :=
    hY _ fun l ↦ Commute.sum_left _ _ _ fun k _ ↦ (hc k l).smul_left _
  have h2 : (∑ k, a k • P k) * X = (∑ k ∈ F, a k) • X := by
    rw [Finset.sum_mul, Finset.sum_smul, ← Finset.sum_subset (Finset.subset_univ F)]
    · exact Finset.sum_congr rfl fun k hk ↦ by
        rw [smul_mul_assoc, hF k (Finset.mem_univ k), ite_eq_left hk]
    · exact fun k _ hk ↦ by
        rw [smul_mul_assoc, hF k (Finset.mem_univ k), ite_eq_right hk, smul_zero]
  have h3 : z • X v = (∑ k ∈ F, a k) • X v := by
    rw [← map_smul, ← h, ← LinearMap.smul_apply, ← h2, h1.eq]
    rfl
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h3
  exact sub_eq_zero.mp (h3.resolve_right hX)

namespace LGT

namespace FermionFock

variable {κ n : Type*} [Fintype n] [DecidableEq n]

/-! ### The quasi-particles -/

/-- **The quasi-particle annihilator** `A_k = α_k ψ_k - β_k ψ†_{k̄}`. -/
def quasiC (U : Matrix κ n ℂ) (ν : κ → κ) (α β : κ → ℂ) (k : κ) : Module.End ℂ (Fock n) :=
  α k • modeC U k - β k • modeCdag U (ν k)

/-- **The quasi-particle creator** `A†_k = ᾱ_k ψ†_k - β̄_k ψ_{k̄}`. -/
def quasiCdag (U : Matrix κ n ℂ) (ν : κ → κ) (α β : κ → ℂ) (k : κ) : Module.End ℂ (Fock n) :=
  star (α k) • modeCdag U k - star (β k) • modeC U (ν k)

/-- **The dispersion relation** `E(k) = |α(k)|² + |β(k)|²`. Source: arXiv:1507.08837, Statement
`th:dispersion`, lines 991–996. -/
def bcsEnergy (α β : κ → ℂ) (k : κ) : ℝ :=
  ‖α k‖ ^ 2 + ‖β k‖ ^ 2

theorem bcsEnergy_nonneg (α β : κ → ℂ) (k : κ) : 0 ≤ bcsEnergy α β k := by
  rw [bcsEnergy]
  positivity

theorem ofReal_bcsEnergy (α β : κ → ℂ) (k : κ) :
    (bcsEnergy α β k : ℂ) = star (α k) * α k + star (β k) * β k := by
  rw [bcsEnergy, Complex.star_def, Complex.conj_mul', Complex.conj_mul']
  push_cast
  rfl

theorem bcsEnergy_eq_zero_iff {α β : κ → ℂ} {k : κ} :
    bcsEnergy α β k = 0 ↔ α k = 0 ∧ β k = 0 := by
  rw [bcsEnergy, add_eq_zero_iff_of_nonneg (by positivity) (by positivity)]
  simp

variable {U : Matrix κ n ℂ} {ν : κ → κ} {α β : κ → ℂ}

theorem fockInner_quasiC_left (k : κ) (u v : Fock n) :
    fockInner n (quasiC U ν α β k u) v = fockInner n u (quasiCdag U ν α β k v) := by
  simp only [quasiC, quasiCdag, LinearMap.sub_apply, LinearMap.smul_apply, map_sub,
    LinearMap.map_smulₛₗ, map_smul, fockInner_modeC_left, fockInner_modeCdag_left]
  rfl

theorem fockInner_quasiCdag_left (k : κ) (u v : Fock n) :
    fockInner n (quasiCdag U ν α β k u) v = fockInner n u (quasiC U ν α β k v) := by
  simp only [quasiC, quasiCdag, LinearMap.sub_apply, LinearMap.smul_apply, map_sub,
    LinearMap.map_smulₛₗ, map_smul, fockInner_modeC_left, fockInner_modeCdag_left]
  simp

/-- `{A_k, A†_l} = δ_{kl} E(k)`. -/
theorem quasiC_mul_quasiCdag [DecidableEq κ] (hU : U * Uᴴ = 1) (hν : Function.Injective ν)
    (k l : κ) :
    quasiC U ν α β k * quasiCdag U ν α β l =
      (if k = l then (bcsEnergy α β k : ℂ) • 1 else 0) -
        quasiCdag U ν α β l * quasiC U ν α β k := by
  have h1 := modeC_mul_modeCdag hU k l
  have h2 := modeC_mul_modeCdag hU (ν l) (ν k)
  have h3 := modeC_mul_modeC U k (ν l)
  have h4 := modeCdag_mul_modeCdag U (ν k) l
  simp only [quasiC, quasiCdag, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h1, h3, h4]
  rw [show modeCdag U (ν k) * modeC U (ν l) = (if ν l = ν k then 1 else 0) -
    modeC U (ν l) * modeCdag U (ν k) by rw [h2]; abel]
  by_cases h : k = l
  · subst h
    simp only [ite_true, ofReal_bcsEnergy, add_smul, smul_sub]
    module
  · rw [ite_eq_right h, ite_eq_right h, ite_eq_right fun h' ↦ h (hν h').symm]
    module

section Relations

variable (hα : ∀ k, α (ν k) = α k) (hβ : ∀ k, β (ν k) = -β k) (hν : Function.Involutive ν)

include hα hβ hν

/-- `{A_k, A_l} = 0`, for `α` even and `β` odd under `k ↦ k̄`. -/
theorem quasiC_mul_quasiC [DecidableEq κ] (hU : U * Uᴴ = 1) (k l : κ) :
    quasiC U ν α β k * quasiC U ν α β l = -(quasiC U ν α β l * quasiC U ν α β k) := by
  have h1 := modeC_mul_modeC U k l
  have h2 := modeCdag_mul_modeCdag U (ν k) (ν l)
  have h3 := modeC_mul_modeCdag hU k (ν l)
  have h4 := modeC_mul_modeCdag hU l (ν k)
  simp only [quasiC, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h1, h2, h3, h4]
  by_cases h : k = ν l
  · subst h
    simp only [hν l, hα, hβ, ite_true, smul_sub]
    module
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (by rw [h', hν k])]
    module

/-- `{A†_k, A†_l} = 0`, for `α` even and `β` odd under `k ↦ k̄`. -/
theorem quasiCdag_mul_quasiCdag [DecidableEq κ] (hU : U * Uᴴ = 1) (k l : κ) :
    quasiCdag U ν α β k * quasiCdag U ν α β l =
      -(quasiCdag U ν α β l * quasiCdag U ν α β k) := by
  have h1 := modeCdag_mul_modeCdag U k l
  have h2 := modeC_mul_modeC U (ν k) (ν l)
  have h3 := modeC_mul_modeCdag hU (ν k) l
  have h4 := modeC_mul_modeCdag hU (ν l) k
  simp only [quasiCdag, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, h1, h2, h3, h4]
  by_cases h : l = ν k
  · subst h
    simp only [hν k, hα, hβ, ite_true, smul_sub, star_neg]
    module
  · rw [ite_eq_right (Ne.symm h), ite_eq_right fun h' ↦ h (by rw [← h', hν l])]
    module

end Relations

/-! ### The parent Hamiltonian -/

/-- **The parent Hamiltonian** `H = Σ_k A†_k A_k` of the state of BCS type. Source:
arXiv:1507.08837, lines 712–760, 905–935 and 1047–1058. -/
def bcsHamiltonian [Fintype κ] (U : Matrix κ n ℂ) (ν : κ → κ) (α β : κ → ℂ) :
    Module.End ℂ (Fock n) :=
  ∑ k, quasiCdag U ν α β k * quasiC U ν α β k

variable [Fintype κ]

/-- **The parent Hamiltonian in the physical fermions**: `2H - Σ_k E(k)` is
`Σ_k (R₀(k) (ψ†_k ψ_k - ψ_{k̄} ψ†_{k̄}) - Δ₀(k) ψ†_k ψ†_{k̄} - \bar{Δ₀(k)} ψ_{k̄} ψ_k)` with
`R₀ = |α|² - |β|²` and `Δ₀ = 2ᾱβ`.

**Local fix (sign of the pairing term):** the source has the opposite sign of the terms with `Δ₀`;
see `docs/paper-gaps/zbwc15_parent_hamiltonian.tex`. Source: arXiv:1507.08837, `ripham`, lines
915–925, with the coefficients of lines 1047–1050. -/
theorem two_smul_bcsHamiltonian_sub [DecidableEq κ] (hU : U * Uᴴ = 1)
    (hα : ∀ k, α (ν k) = α k) (hβ : ∀ k, β (ν k) = -β k) (hν : Function.Involutive ν) :
    (2 : ℂ) • bcsHamiltonian U ν α β - (∑ k, (bcsEnergy α β k : ℂ)) • 1 =
      ∑ k, (((‖α k‖ ^ 2 - ‖β k‖ ^ 2 : ℝ) : ℂ) •
          (modeCdag U k * modeC U k - modeC U (ν k) * modeCdag U (ν k)) -
        (2 * star (α k) * β k) • (modeCdag U k * modeCdag U (ν k)) -
        star (2 * star (α k) * β k) • (modeC U (ν k) * modeC U k)) := by
  have ha : ∀ k, star (α k) * α k = ((‖α k‖ ^ 2 : ℝ) : ℂ) := fun k ↦ by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hb : ∀ k, star (β k) * β k = ((‖β k‖ ^ 2 : ℝ) : ℂ) := fun k ↦ by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have h : ∀ k, quasiCdag U ν α β k * quasiC U ν α β k =
      ((‖α k‖ ^ 2 : ℝ) : ℂ) • (modeCdag U k * modeC U k) +
        ((‖β k‖ ^ 2 : ℝ) : ℂ) • (modeC U (ν k) * modeCdag U (ν k)) -
        (star (α k) * β k) • (modeCdag U k * modeCdag U (ν k)) -
        (star (β k) * α k) • (modeC U (ν k) * modeC U k) := fun k ↦ by
    simp only [quasiC, quasiCdag, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      ← ha, ← hb]
    module
  have h1 : ∀ k, modeCdag U k * modeC U k + modeC U k * modeCdag U k = 1 := fun k ↦ by
    rw [modeC_mul_modeCdag hU, ite_eq_left rfl, add_sub_cancel]
  have hE : ∀ k, bcsEnergy α β (ν k) = bcsEnergy α β k := fun k ↦ by
    rw [bcsEnergy, hα, hβ, norm_neg, bcsEnergy]
  have key : ∑ k, (bcsEnergy α β k : ℂ) • (modeCdag U (ν k) * modeC U (ν k)) =
      ∑ k, (bcsEnergy α β k : ℂ) • (modeCdag U k * modeC U k) := by
    rw [← Equiv.sum_comp (hν.toPerm ν)
      fun k ↦ (bcsEnergy α β k : ℂ) • (modeCdag U k * modeC U k)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hν.coe_toPerm, hE]
  rw [← sub_eq_zero, bcsHamiltonian, Finset.smul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← sub_eq_zero.mpr key.symm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [h, bcsEnergy, modeC_mul_modeCdag hU (ν k), ite_eq_left rfl]
  simp only [star_mul', star_star, star_ofNat, Complex.ofReal_add, Complex.ofReal_sub]
  module

theorem fockInner_bcsHamiltonian (v : Fock n) :
    fockInner n v (bcsHamiltonian U ν α β v) =
      ∑ k, fockInner n (quasiC U ν α β k v) (quasiC U ν α β k v) := by
  simp only [bcsHamiltonian, LinearMap.sum_apply, map_sum, fockInner_quasiC_left]
  rfl

/-- **The parent Hamiltonian is nonnegative.** -/
theorem fockInner_bcsHamiltonian_nonneg (v : Fock n) :
    0 ≤ fockInner n v (bcsHamiltonian U ν α β v) := by
  rw [fockInner_bcsHamiltonian]
  exact Finset.sum_nonneg fun k _ ↦ fockInner_self_nonneg _

/-- The vectors of energy zero are those annihilated by all quasi-particle annihilators. -/
theorem bcsHamiltonian_apply_eq_zero_iff (v : Fock n) :
    bcsHamiltonian U ν α β v = 0 ↔ ∀ k, quasiC U ν α β k v = 0 := by
  constructor
  · intro h k
    have h1 := fockInner_bcsHamiltonian (U := U) (ν := ν) (α := α) (β := β) v
    rw [h, map_zero, eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ fockInner_self_nonneg _]
      at h1
    exact fockInner_self_eq_zero_iff.mp (h1 k (Finset.mem_univ k))
  · intro h
    rw [bcsHamiltonian, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [mul_apply_eq_comp, h, map_zero]

section Spectrum

variable [DecidableEq κ] (hU : U * Uᴴ = 1) (hα : ∀ k, α (ν k) = α k)
  (hβ : ∀ k, β (ν k) = -β k) (hν : Function.Involutive ν)

include hα hβ hν hU

/-- **A quasi-particle has the energy `E(k)`**: `H A†_k = A†_k H + E(k) A†_k`. -/
theorem bcsHamiltonian_mul_quasiCdag (k : κ) :
    bcsHamiltonian U ν α β * quasiCdag U ν α β k =
      quasiCdag U ν α β k * bcsHamiltonian U ν α β +
        (bcsEnergy α β k : ℂ) • quasiCdag U ν α β k := by
  have h1 : ∀ l, quasiCdag U ν α β l * quasiC U ν α β l * quasiCdag U ν α β k =
      quasiCdag U ν α β k * (quasiCdag U ν α β l * quasiC U ν α β l) +
        if k = l then (bcsEnergy α β k : ℂ) • quasiCdag U ν α β k else 0 := fun l ↦ by
    rw [mul_assoc, quasiC_mul_quasiCdag hU hν.injective, mul_sub, ← mul_assoc, ← mul_assoc,
      quasiCdag_mul_quasiCdag hα hβ hν hU l k, neg_mul, sub_neg_eq_add, add_comm]
    by_cases h : k = l
    · subst h
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_smul_comm, mul_one]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]
  rw [bcsHamiltonian, Finset.sum_mul, Finset.mul_sum, Finset.sum_congr rfl fun l _ ↦ h1 l,
    Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ k)]

omit [Fintype κ] in
/-- The occupation number of a quasi-particle, `A†_k A_k / E(k)`, is an idempotent. -/
private theorem quasiNumber_mul_self (k : κ) :
    quasiCdag U ν α β k * quasiC U ν α β k * (quasiCdag U ν α β k * quasiC U ν α β k) =
      (bcsEnergy α β k : ℂ) • (quasiCdag U ν α β k * quasiC U ν α β k) := by
  have h : quasiC U ν α β k * quasiC U ν α β k = 0 := by
    have h1 : (2 : ℂ) • (quasiC U ν α β k * quasiC U ν α β k) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr (quasiC_mul_quasiC hα hβ hν hU k k)
    exact (smul_eq_zero.mp h1).resolve_left two_ne_zero
  rw [mul_assoc, ← mul_assoc (quasiC U ν α β k), quasiC_mul_quasiCdag hU hν.injective,
    ite_eq_left rfl, sub_mul, mul_assoc _ (quasiC U ν α β k) (quasiC U ν α β k), h, mul_zero,
    sub_zero, smul_mul_assoc, one_mul, mul_smul_comm]

omit [Fintype κ] in
private theorem commute_quasiNumber (k l : κ) :
    Commute (quasiCdag U ν α β k * quasiC U ν α β k) (quasiCdag U ν α β l * quasiC U ν α β l) := by
  rcases eq_or_ne k l with rfl | hkl
  · exact Commute.refl _
  have h1 : quasiCdag U ν α β k * quasiC U ν α β k * quasiCdag U ν α β l =
      quasiCdag U ν α β l * (quasiCdag U ν α β k * quasiC U ν α β k) := by
    rw [mul_assoc, quasiC_mul_quasiCdag hU hν.injective, ite_eq_right hkl, zero_sub, mul_neg,
      ← mul_assoc, quasiCdag_mul_quasiCdag hα hβ hν hU, neg_mul, neg_neg, mul_assoc]
  have h2 : quasiCdag U ν α β k * quasiC U ν α β k * quasiC U ν α β l =
      quasiC U ν α β l * (quasiCdag U ν α β k * quasiC U ν α β k) := by
    rw [mul_assoc, quasiC_mul_quasiC hα hβ hν hU k l, mul_neg, ← mul_assoc, ← mul_assoc,
      quasiC_mul_quasiCdag hU hν.injective, ite_eq_right (Ne.symm hkl), zero_sub, neg_mul]
  rw [Commute, SemiconjBy, ← mul_assoc, h1, mul_assoc, h2, ← mul_assoc]

omit [Fintype κ] in
/-- **The state of BCS type is annihilated by all quasi-particle annihilators.** Source:
arXiv:1507.08837, line 725. -/
theorem quasiC_bcsState {S : Finset κ} (hS : ∀ k ∈ S, ν k ∉ S)
    (hS' : ∀ k, ν k ≠ k → k ∈ S ∨ ν k ∈ S) {x₀ : Fock n} (hx : ∀ k, modeC U k x₀ = 0) (k : κ) :
    quasiC U ν α β k (bcsState U ν α β S x₀) = 0 := by
  have hx' : ∀ k, k ∈ S ∨ ν k ∈ S → modeC U k x₀ = 0 := fun k _ ↦ hx k
  rw [quasiC, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, sub_eq_zero]
  by_cases h : ν k = k
  · have h0 : β k = 0 := self_eq_neg.mp (by conv_lhs => rw [← h, hβ])
    have h1 : ∀ j ∈ S, k ≠ j ∧ k ≠ ν j := fun j hj ↦
      ⟨fun h' ↦ hS j hj (by rwa [← h', h, h']),
        fun h' ↦ hS j hj (by rwa [← h', ← h, h', hν j])⟩
    rw [h0, zero_smul, apply_bcsState fun j hj ↦ commute_modeC hU (h1 j hj).1 (h1 j hj).2, hx,
      bcsState, map_zero, smul_zero]
  · rcases hS' k h with hk | hk
    · exact smul_modeC_bcsState hU hν hS hx' hk
    · have h1 := smul_modeC_bcsState' (α := α) (β := β) hU hν hS hx' hk
      rwa [hν k, hα, hβ, neg_smul, neg_neg] at h1

/-- **The state of BCS type is a ground state of its parent Hamiltonian**, of energy zero. Source:
arXiv:1507.08837, line 725. -/
theorem bcsHamiltonian_bcsState {S : Finset κ} (hS : ∀ k ∈ S, ν k ∉ S)
    (hS' : ∀ k, ν k ≠ k → k ∈ S ∨ ν k ∈ S) {x₀ : Fock n} (hx : ∀ k, modeC U k x₀ = 0) :
    bcsHamiltonian U ν α β (bcsState U ν α β S x₀) = 0 :=
  (bcsHamiltonian_apply_eq_zero_iff _).mpr (quasiC_bcsState hU hα hβ hν hS hS' hx)

/-- **The ground state is unique** if `E(k) ≠ 0` for all `k` and the family of modes is complete.
Source: arXiv:1507.08837, lines 1064–1080. -/
theorem exists_eq_smul_bcsState_of_bcsHamiltonian (hκ : Fintype.card κ = Fintype.card n)
    (hE : ∀ k, bcsEnergy α β k ≠ 0) {S : Finset κ} (hS : ∀ k ∈ S, ν k ∉ S)
    (hS' : ∀ k, ν k ≠ k → k ∈ S ∨ ν k ∈ S) {v : Fock n} (hv : v ≠ 0)
    (h : bcsHamiltonian U ν α β v = 0) : ∃ z : ℂ, z ≠ 0 ∧ v = z • bcsState U ν α β S 1 := by
  have h1 : ∀ k, α k • modeC U k v = β k • modeCdag U (ν k) v := fun k ↦ by
    have h1 := (bcsHamiltonian_apply_eq_zero_iff v).mp h k
    rwa [quasiC, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, sub_eq_zero]
      at h1
  have h2 := exists_eq_smul_bcsState (O := ∅) hU hκ hν hS hS' (by simp)
    (fun k _ ↦ ?_) hv (fun k _ ↦ h1 k) (fun k _ ↦ ?_) (by simp) fun k hk _ ↦ ?_
  · rwa [filledState_empty] at h2
  · by_contra h0
    push Not at h0
    exact hE k (bcsEnergy_eq_zero_iff.mpr h0)
  · have h3 := h1 (ν k)
    rwa [hα, hβ, hν k, neg_smul] at h3
  · have h0 : β k = 0 := self_eq_neg.mp (by conv_lhs => rw [← hk, hβ])
    have h3 := h1 k
    rw [h0, zero_smul] at h3
    exact (smul_eq_zero.mp h3).resolve_left fun h4 ↦ hE k (bcsEnergy_eq_zero_iff.mpr ⟨h4, h0⟩)

/-- The quasi-particle states `∏_{k ∈ F} A†_k v` over a vector `v` of energy zero. -/
private theorem exists_quasiparticles {v : Fock n} (hv : v ≠ 0) (h : ∀ k, quasiC U ν α β k v = 0)
    (F : Finset κ) (hF : ∀ k ∈ F, bcsEnergy α β k ≠ 0) :
    ∃ w : Fock n, w ≠ 0 ∧ (∀ k, k ∉ F → quasiC U ν α β k w = 0) ∧
      bcsHamiltonian U ν α β w = (∑ k ∈ F, (bcsEnergy α β k : ℂ)) • w := by
  induction F using Finset.induction_on with
  | empty => exact ⟨v, hv, fun k _ ↦ h k, by
      rw [Finset.sum_empty, zero_smul, bcsHamiltonian_apply_eq_zero_iff]
      exact h⟩
  | insert j F hj ih =>
    obtain ⟨w, hw, h1, h2⟩ := ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)
    have h3 : quasiC U ν α β j (quasiCdag U ν α β j w) = (bcsEnergy α β j : ℂ) • w := by
      rw [← mul_apply_eq_comp, quasiC_mul_quasiCdag hU hν.injective, ite_eq_left rfl,
        LinearMap.sub_apply, mul_apply_eq_comp, h1 j hj, map_zero, sub_zero]
      rfl
    refine ⟨quasiCdag U ν α β j w, fun h0 ↦ ?_, fun k hk ↦ ?_, ?_⟩
    · rw [h0, map_zero, eq_comm, smul_eq_zero, Complex.ofReal_eq_zero] at h3
      exact h3.elim (hF j (Finset.mem_insert_self _ _)) hw
    · rw [Finset.mem_insert, not_or] at hk
      rw [← mul_apply_eq_comp, quasiC_mul_quasiCdag hU hν.injective, ite_eq_right hk.1, zero_sub,
        LinearMap.neg_apply, mul_apply_eq_comp, h1 k hk.2, map_zero, neg_zero]
    · rw [← mul_apply_eq_comp, bcsHamiltonian_mul_quasiCdag hU hα hβ hν, LinearMap.add_apply,
        mul_apply_eq_comp, h2, map_smul, LinearMap.smul_apply, ← add_smul, Finset.sum_insert hj,
        add_comm]

/-- **The spectrum of the parent Hamiltonian**: its eigenvalues are the sums `Σ_{k ∈ F} E(k)` over
sets `F` of labels, so `E(k) = |α(k)|² + |β(k)|²` is the dispersion relation of its quasi-particles.
Nothing is assumed on zeros of `E`, and the modes need not be complete. Source: arXiv:1507.08837,
Statement `th:dispersion`, lines 991–996, and lines 1052–1056. -/
theorem hasEigenvalue_bcsHamiltonian_iff (z : ℂ) :
    Module.End.HasEigenvalue (bcsHamiltonian U ν α β) z ↔
      ∃ F : Finset κ, z = ∑ k ∈ F, (bcsEnergy α β k : ℂ) := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    refine exists_eq_sum_of_commute
      (P := fun k ↦ (bcsEnergy α β k : ℂ)⁻¹ • (quasiCdag U ν α β k * quasiC U ν α β k))
      (fun k ↦ ?_) (fun k l ↦ ((commute_quasiNumber hU hα hβ hν k l).smul_left _).smul_right _)
      (fun k ↦ (bcsEnergy α β k : ℂ)) hv.2 (z := z) ?_
    · rw [smul_mul_assoc, mul_smul_comm, quasiNumber_mul_self hU hα hβ hν, smul_smul, smul_smul]
      congr 1
      by_cases h0 : (bcsEnergy α β k : ℂ) = 0
      · rw [h0, _root_.inv_zero, zero_mul, zero_mul]
      · rw [mul_assoc, inv_mul_cancel₀ h0, mul_one]
    · rw [← hv.apply_eq_smul, bcsHamiltonian]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h0 : bcsEnergy α β k = 0
      · obtain ⟨h1, h2⟩ := bcsEnergy_eq_zero_iff.mp h0
        rw [quasiC, h1, h2, zero_smul, zero_smul, sub_zero, mul_zero, smul_zero, smul_zero]
      · rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h0), one_smul]
  · rintro ⟨F, rfl⟩
    obtain ⟨S, hS, hS'⟩ := exists_representatives hν
    let α' : κ → ℂ := fun k ↦ if bcsEnergy α β k = 0 then 1 else α k
    have hE : ∀ k, bcsEnergy α β (ν k) = bcsEnergy α β k := fun k ↦ by
      rw [bcsEnergy, hα, hβ, norm_neg, bcsEnergy]
    have hα' : ∀ k, α' (ν k) = α' k := fun k ↦ by simp only [α', hE, hα]
    have hne : bcsState U ν α' β S 1 ≠ 0 := by
      refine bcsState_ne_zero hU hν hS (fun k _ ↦ modeC_one U k) (fun k _ ↦ ?_) one_ne_zero
      by_cases h0 : bcsEnergy α β k = 0
      · exact Or.inl (by simp only [α', h0, ite_true]; exact one_ne_zero)
      · simp only [α', h0, ite_false]
        by_contra h1
        push Not at h1
        exact h0 (bcsEnergy_eq_zero_iff.mpr h1)
    have h1 : ∀ k, quasiC U ν α β k (bcsState U ν α' β S 1) = 0 := fun k ↦ by
      by_cases h0 : bcsEnergy α β k = 0
      · obtain ⟨h1, h2⟩ := bcsEnergy_eq_zero_iff.mp h0
        rw [quasiC, h1, h2, zero_smul, zero_smul, sub_zero, LinearMap.zero_apply]
      · have h2 := quasiC_bcsState hU hα' hβ hν hS hS' (modeC_one U) k
        rwa [quasiC, show α' k = α k by simp only [α', h0, ite_false]] at h2
    obtain ⟨w, hw, -, h2⟩ := exists_quasiparticles hU hα hβ hν hne h1
      (F.filter fun k ↦ bcsEnergy α β k ≠ 0) fun k hk ↦ (Finset.mem_filter.mp hk).2
    rw [Finset.sum_filter_of_ne fun k _ h ↦ by simpa using h] at h2
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr h2, hw⟩

/-- **The gap**: a nonzero eigenvalue of the parent Hamiltonian is at least the smallest value of
the dispersion relation. Source: arXiv:1507.08837, lines 1064–1080. -/
theorem exists_bcsEnergy_le_of_hasEigenvalue {z : ℂ} (hz : z ≠ 0)
    (h : Module.End.HasEigenvalue (bcsHamiltonian U ν α β) z) : ∃ k, (bcsEnergy α β k : ℂ) ≤ z := by
  obtain ⟨F, rfl⟩ := (hasEigenvalue_bcsHamiltonian_iff hU hα hβ hν z).mp h
  obtain ⟨k, hk, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  exact ⟨k, Finset.single_le_sum (f := fun k ↦ (bcsEnergy α β k : ℂ))
    (fun l _ ↦ Complex.zero_le_real.mpr (bcsEnergy_nonneg α β l)) hk⟩

end Spectrum

/-! ### The parent Hamiltonian in real space -/

section Local

variable {K p : Type*} [AddCommGroup K] [Fintype K] [Unique p]

/-- **The local annihilator** `Σ_y (a_y c_{x-y} - b_y c†_{x-y})` at the site `x`. -/
def siteC (e : K × p ≃ n) (a b : K → ℂ) (x : K) : Module.End ℂ (Fock n) :=
  ∑ y, (a y • c (e (x - y, default)) - b y • cdag (e (x - y, default)))

/-- The adjoint `Σ_y (ā_y c†_{x-y} - b̄_y c_{x-y})` of `siteC`. -/
def siteCdag (e : K × p ≃ n) (a b : K → ℂ) (x : K) : Module.End ℂ (Fock n) :=
  ∑ y, (star (a y) • cdag (e (x - y, default)) - star (b y) • c (e (x - y, default)))

theorem fockInner_siteC_left (e : K × p ≃ n) (a b : K → ℂ) (x : K) (u v : Fock n) :
    fockInner n (siteC e a b x u) v = fockInner n u (siteCdag e a b x v) := by
  simp only [siteC, siteCdag, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    map_sum, map_sub, LinearMap.map_smulₛₗ, map_smul, fockInner_c_left, fockInner_cdag_left]
  rfl

omit [DecidableEq n] [AddCommGroup K] in
private theorem sum_modes {M : Type*} [AddCommGroup M] [Module ℂ M] (e : K × p ≃ n) (f : n → M) :
    ∑ i, f i = ∑ x, f (e (x, default)) := by
  rw [← e.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [Fintype.sum_unique]

/-- The quasi-particle annihilators are the Fourier transform of the local annihilators. -/
theorem quasiC_momentumModes (e : K × p ≃ n) {α β : AddChar K ℂ → ℂ} {a b : K → ℂ}
    (hα : ∀ χ, α χ = ∑ y, a y * χ y) (hβ : ∀ χ, β χ = ∑ y, b y * χ y) (χ : AddChar K ℂ) :
    quasiC (momentumModes e) (- ·) α β χ =
      (((√(Fintype.card K : ℝ))⁻¹ : ℝ) : ℂ) • ∑ x, χ x • siteC e a b x := by
  have h1 : ∀ x : K, star (χ (-x)) = χ x := fun x ↦ by rw [AddChar.star_apply_eq, neg_neg]
  have h2 : ∀ x : K, ∑ y, χ x • (a y • c (e (x - y, default)) - b y • cdag (e (x - y, default))) =
      ∑ y, ((a y * χ y * χ (x - y)) • c (e (x - y, default)) -
        (b y * χ y * χ (x - y)) • cdag (e (x - y, default))) := fun x ↦
    Finset.sum_congr rfl fun y _ ↦ by
      rw [mul_assoc, mul_assoc, ← AddChar.map_add_eq_mul, add_sub_cancel, smul_sub, smul_smul,
        smul_smul, mul_comm (χ x), mul_comm (χ x)]
  simp only [siteC, Finset.smul_sum (r := χ _), h2]
  rw [Finset.sum_comm]
  have h3 : ∀ y : K, ∑ x, ((a y * χ y * χ (x - y)) • c (e (x - y, default)) -
        (b y * χ y * χ (x - y)) • cdag (e (x - y, default))) =
      ∑ x, ((a y * χ y * χ x) • c (e (x, default)) -
        (b y * χ y * χ x) • cdag (e (x, default))) := fun y ↦
    (Equiv.subRight y).sum_comp fun x ↦ ((a y * χ y * χ x) • c (e (x, default)) -
        (b y * χ y * χ x) • cdag (e (x, default)))
  rw [Finset.sum_congr rfl fun y _ ↦ h3 y, quasiC, modeC, modeCdag, sum_modes e, sum_modes e, hα,
    hβ, Finset.sum_comm]
  simp only [momentumModes, of_apply, Equiv.symm_apply_apply, star_mul', h1, AddChar.neg_apply,
    neg_neg, Finset.smul_sum, Finset.sum_sub_distrib, Complex.star_def,
    Complex.conj_ofReal, smul_sub, smul_smul]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ ?_
  · rw [← Finset.sum_smul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  · rw [← Finset.sum_smul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun y _ ↦ by ring

theorem quasiCdag_momentumModes (e : K × p ≃ n) {α β : AddChar K ℂ → ℂ} {a b : K → ℂ}
    (hα : ∀ χ, α χ = ∑ y, a y * χ y) (hβ : ∀ χ, β χ = ∑ y, b y * χ y) (χ : AddChar K ℂ) :
    quasiCdag (momentumModes e) (- ·) α β χ =
      (((√(Fintype.card K : ℝ))⁻¹ : ℝ) : ℂ) • ∑ x, χ (-x) • siteCdag e a b x := by
  refine LinearMap.ext fun v ↦ sub_eq_zero.mp (fockInner_self_eq_zero_iff.mp ?_)
  have h : ∀ u, fockInner n u (quasiCdag (momentumModes e) (- ·) α β χ v -
      ((((√(Fintype.card K : ℝ))⁻¹ : ℝ) : ℂ) • ∑ x, χ (-x) • siteCdag e a b x) v) = 0 := fun u ↦ by
    rw [map_sub, ← fockInner_quasiC_left, quasiC_momentumModes e hα hβ, sub_eq_zero]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.map_smulₛₗ, map_smul, map_sum,
      fockInner_siteC_left, ← AddChar.star_apply_eq, starRingEnd_apply]
    rw [← starRingEnd_apply, Complex.conj_ofReal]
  exact h _

/-- The Plancherel identity for families of operators. -/
private theorem sum_addChar_mul {R : Type*} [Ring R] [Algebra ℂ R] (A B : K → R) :
    ∑ χ : AddChar K ℂ, (∑ x, χ (-x) • A x) * ∑ y, χ y • B y =
      (Fintype.card K : ℂ) • ∑ x, A x * B x := by
  classical
  have h2 : ∀ x y : K, ∑ χ : AddChar K ℂ, χ (-x) * χ y =
      if x = y then (Fintype.card K : ℂ) else 0 := fun x y ↦ by
    simp only [← AddChar.map_add_eq_mul]
    rw [AddChar.sum_apply_eq_ite]
    simp only [neg_add_eq_zero]
  simp only [Finset.sum_mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h2, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-- **The parent Hamiltonian is a sum of local terms**: if `α` and `β` are the trigonometric
polynomials with the coefficients `a` and `b`, then `H = Σ_x A†_x A_x` with
`A_x = Σ_y (a_y c_{x-y} - b_y c†_{x-y})`. The term at `x` acts on the sites `x - y` for which `a_y`
or `b_y` is nonzero, and it annihilates the state (`siteC_bcsState`). Source: arXiv:1507.08837,
lines 726–748, where the finite range follows from the degrees of the polynomials. -/
theorem bcsHamiltonian_eq_sum_site (e : K × p ≃ n) {α β : AddChar K ℂ → ℂ} {a b : K → ℂ}
    (hα : ∀ χ, α χ = ∑ y, a y * χ y) (hβ : ∀ χ, β χ = ∑ y, b y * χ y) :
    bcsHamiltonian (momentumModes e) (- ·) α β = ∑ x, siteCdag e a b x * siteC e a b x := by
  have hc : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : (((√(Fintype.card K : ℝ))⁻¹ : ℝ) : ℂ) * ((√(Fintype.card K : ℝ))⁻¹ : ℝ) =
      (Fintype.card K : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_inv, Complex.ofReal_natCast]
  simp only [bcsHamiltonian, quasiC_momentumModes e hα hβ, quasiCdag_momentumModes e hα hβ,
    smul_mul_assoc, mul_smul_comm, smul_smul, h1]
  rw [← Finset.smul_sum, sum_addChar_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **The local annihilators annihilate the state of BCS type.** -/
theorem siteC_bcsState (e : K × p ≃ n) {α β : AddChar K ℂ → ℂ} {a b : K → ℂ}
    (hα : ∀ χ, α χ = ∑ y, a y * χ y) (hβ : ∀ χ, β χ = ∑ y, b y * χ y) (hα' : ∀ χ, α (-χ) = α χ)
    (hβ' : ∀ χ, β (-χ) = -β χ) {S : Finset (AddChar K ℂ)} (hS : ∀ χ ∈ S, -χ ∉ S)
    (hS' : ∀ χ, -χ ≠ χ → χ ∈ S ∨ -χ ∈ S) (x : K) :
    siteC e a b x (bcsState (momentumModes e) (- ·) α β S 1) = 0 := by
  classical
  have h := bcsHamiltonian_bcsState (momentumModes_mul_conjTranspose e) hα' hβ' neg_involutive hS
    hS' (modeC_one (momentumModes e))
  set v := bcsState (momentumModes e) (- ·) α β S 1 with hv
  have h1 : ∑ x, fockInner n (siteC e a b x v) (siteC e a b x v) = 0 := by
    simp only [fockInner_siteC_left, ← map_sum]
    rw [bcsHamiltonian_eq_sum_site e hα hβ, LinearMap.sum_apply] at h
    exact (congrArg (fockInner n v) h).trans (map_zero _)
  rw [Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ fockInner_self_nonneg _] at h1
  exact fockInner_self_eq_zero_iff.mp (h1 x (Finset.mem_univ x))

/-- **Diagonal symmetries of the parent Hamiltonian**: a transformation `c_x ↦ d_x c_x` by phases
commutes with `H` if every local annihilator is multiplied by one phase `φ_x`. Source:
arXiv:1507.08837, lines 750–754. -/
theorem commute_bcsHamiltonian_secondQ (e : K × p ≃ n) {α β : AddChar K ℂ → ℂ} {a b : K → ℂ}
    (hα : ∀ χ, α χ = ∑ y, a y * χ y) (hβ : ∀ χ, β χ = ∑ y, b y * χ y) {d φ : K → ℂ}
    (hd : ∀ x, star (d x) * d x = 1) (hφ : ∀ x, star (φ x) * φ x = 1)
    (ha : ∀ x y, a y ≠ 0 → d (x - y) = φ x) (hb : ∀ x y, b y ≠ 0 → star (d (x - y)) = φ x) :
    Commute (bcsHamiltonian (momentumModes e) (- ·) α β)
      (secondQ (diagonal fun i ↦ d (e.symm i).1)) := by
  set D : Matrix n n ℂ := diagonal fun i ↦ d (e.symm i).1 with hD
  have hDu : D * Dᴴ = 1 := by
    rw [hD, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    exact funext fun i ↦ (mul_comm _ _).trans (hd _)
  have h1 : ∀ (x : K) (v : Fock n), c (e (x, default)) (secondQ D v) =
      d x • secondQ D (c (e (x, default)) v) := fun x v ↦ by
    rw [c_secondQ_apply, Fintype.sum_eq_single (e (x, default))]
    · rw [hD, diagonal_apply_eq, Equiv.symm_apply_apply]
    · exact fun j hj ↦ by rw [hD, diagonal_apply_ne _ hj.symm, zero_smul]
  have h2 : ∀ (x : K) (v : Fock n), cdag (e (x, default)) (secondQ D v) =
      star (d x) • secondQ D (cdag (e (x, default)) v) := fun x v ↦ by
    rw [cdag_secondQ_apply hDu, Fintype.sum_eq_single (e (x, default))]
    · rw [hD, diagonal_apply_eq, Equiv.symm_apply_apply]
    · exact fun j hj ↦ by rw [hD, diagonal_apply_ne _ hj.symm, star_zero, zero_smul]
  have h3 : ∀ x v, siteC e a b x (secondQ D v) = φ x • secondQ D (siteC e a b x v) := fun x v ↦ by
    simp only [siteC, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_sum,
      map_sub, map_smul, h1, h2, Finset.smul_sum, smul_sub]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    congr 1
    · by_cases h : a y = 0
      · rw [h, zero_smul, zero_smul, smul_zero]
      · rw [ha x y h, smul_comm]
    · by_cases h : b y = 0
      · rw [h, zero_smul, zero_smul, smul_zero]
      · rw [hb x y h, smul_comm]
  have h4 : ∀ x v, siteCdag e a b x (secondQ D v) =
      star (φ x) • secondQ D (siteCdag e a b x v) := fun x v ↦ by
    simp only [siteCdag, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_sum,
      map_sub, map_smul, h1, h2, Finset.smul_sum, smul_sub]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    congr 1
    · by_cases h : a y = 0
      · rw [h, star_zero, zero_smul, zero_smul, smul_zero]
      · rw [ha x y h, smul_comm]
    · by_cases h : b y = 0
      · rw [h, star_zero, zero_smul, zero_smul, smul_zero]
      · rw [← hb x y h, star_star, smul_comm]
  refine LinearMap.ext fun v ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, bcsHamiltonian_eq_sum_site e hα hβ,
    LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h3, map_smul, h4, smul_smul, mul_comm, hφ, one_smul]

end Local

end FermionFock

end LGT
