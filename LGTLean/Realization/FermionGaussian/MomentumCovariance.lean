/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.MomentumBCS

/-!
# The covariance matrix of a state of BCS type in momentum space

The Majorana operators of definite momentum are `d_{χ,a} = |K|^{-1/2} Σ_x χ(-x) γ_{x,a}`
(`LGT.FermionFock.majoranaMomentum`). For a vector with a translation-invariant covariance matrix
the symbol of this matrix is the source's

`G(χ)_{ab} = (i/2) ⟨[d_{χ,a}, d_{-χ,b}]⟩`, `d_{-χ,b} = d_{χ,b}†`

(`LGT.FermionFock.IsTranslationInvariant.covMomentum_eq_expect`). With one mode at every site and
the state of BCS type with the amplitudes `α`, `β`,

`G(χ) = [[i P, R + i I], [-R + i I, -i P]]`,
`R = (|α|² - |β|²) / (|α|² + |β|²)`, `P - i I = Δ = 2 ᾱ β / (|α|² + |β|²)`

at the momenta `χ ∈ S` of the pairs (`LGT.FermionFock.covMomentum_smul_bcsState`). This is how the
output of the Gaussian map determines the amplitudes, up to a common factor.

Nothing in this file mentions gauge theory. It belongs in QICLean, next to the fermionic Gaussian
states, and is here until its interface is settled.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 664–690
(`FT_Majorana`, `Gamma_k`) and 943–985 (`BCSfuncs0`).

## Main definitions

* `LGT.FermionFock.majoranaMomentum` — the Majorana operators of definite momentum.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionFock

variable {K p n : Type*} [AddCommGroup K] [Fintype K] [Fintype n] [DecidableEq n]

omit [Fintype n] in
/-- **The Majorana operators of definite momentum**, `d_{χ,a} = |K|^{-1/2} Σ_x χ(-x) γ_{x,a}`.
Source: arXiv:1507.08837, `FT_Majorana`, lines 671–675. The source has the factor `1/L` for the
`L × L` lattice. -/
def majoranaMomentum (e : K × p ≃ n) (χ : AddChar K ℂ) (A : p ⊕ p) : Module.End ℂ (Fock n) :=
  ∑ x, (((√(Fintype.card K : ℝ))⁻¹ : ℝ) * χ (-x)) • majoranaMode (siteModes e (x, A))

/-- The adjoint of `d_{χ,a}` is `d_{-χ,a}`. -/
theorem fockInner_majoranaMomentum_left (e : K × p ≃ n) (χ : AddChar K ℂ) (A : p ⊕ p)
    (u v : Fock n) :
    fockInner n (majoranaMomentum e χ A u) v = fockInner n u (majoranaMomentum e (-χ) A v) := by
  rw [majoranaMomentum, majoranaMomentum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum,
    map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smulₛₗ, LinearMap.smul_apply, map_smul,
    fockInner_majoranaMode_left, starRingEnd_apply, star_mul', AddChar.star_apply_eq,
    AddChar.neg_apply, Complex.star_def, Complex.conj_ofReal]

/-- **The covariance matrix at a momentum as an expectation value**:
`G(χ)_{ab} = (i/2) ⟨[d_{χ,a}, d_{-χ,b}]⟩`. Source: arXiv:1507.08837, `Gamma_k`, lines 683–688. -/
theorem IsTranslationInvariant.covMomentum_eq_expect {e : K × p ≃ n} {v : Fock n}
    (h : IsTranslationInvariant e v) (χ : AddChar K ℂ) (A B : p ⊕ p) :
    covMomentum e v χ A B = Complex.I / 2 *
      expect v (majoranaMomentum e χ A * majoranaMomentum e (-χ) B -
        majoranaMomentum e (-χ) B * majoranaMomentum e χ A) := by
  have hN : (((√(Fintype.card K : ℝ))⁻¹ : ℝ) : ℂ) * ((√(Fintype.card K : ℝ))⁻¹ : ℝ) *
      Fintype.card K = 1 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_inv, Complex.ofReal_natCast,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have h1 : majoranaMomentum e χ A * majoranaMomentum e (-χ) B -
      majoranaMomentum e (-χ) B * majoranaMomentum e χ A = ∑ y, ∑ x,
        ((((√(Fintype.card K : ℝ))⁻¹ : ℝ) * ((√(Fintype.card K : ℝ))⁻¹ : ℝ)) *
          (χ y * χ (-x))) •
        (majoranaMode (siteModes e (x, A)) * majoranaMode (siteModes e (y, B)) -
          majoranaMode (siteModes e (y, B)) * majoranaMode (siteModes e (x, A))) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm, majoranaMomentum, majoranaMomentum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [smul_mul_smul_comm, AddChar.neg_apply, neg_neg]
      congr 1
      ring
    · rw [majoranaMomentum, majoranaMomentum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [smul_mul_smul_comm, AddChar.neg_apply, neg_neg]
      congr 1
      ring
  rw [h1]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  have h2 : ∀ x y, Complex.I / 2 *
      ((((√(Fintype.card K : ℝ))⁻¹ : ℝ) * ((√(Fintype.card K : ℝ))⁻¹ : ℝ)) * (χ y * χ (-x)) *
        expect v (majoranaMode (siteModes e (x, A)) * majoranaMode (siteModes e (y, B)) -
          majoranaMode (siteModes e (y, B)) * majoranaMode (siteModes e (x, A)))) =
      (((√(Fintype.card K : ℝ))⁻¹ : ℝ) * ((√(Fintype.card K : ℝ))⁻¹ : ℝ)) * (χ y * (χ (-x) *
        (covMajorana v).submatrix (siteModes e) (siteModes e) (x, A) (y, B))) := fun x y ↦ by
    rw [submatrix_apply, covMajorana, of_apply]
    ring
  simp only [h2, ← Finset.mul_sum]
  have h3 : ∀ y, χ y * ∑ x, χ (-x) *
      (covMajorana v).submatrix (siteModes e) (siteModes e) (x, A) (y, B) =
        covMomentum e v χ A B := fun y ↦ by
    rw [h.sum_apply, ← mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one,
      one_mul]
    rfl
  simp only [h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, hN, one_mul]

section OneMode

variable [Unique p] (e : K × p ≃ n) (χ : AddChar K ℂ)

/-- `d_{χ,1} = ψ_{-χ} + ψ†_χ`. -/
theorem majoranaMomentum_inl (i : p) :
    majoranaMomentum e χ (Sum.inl i) =
      modeC (momentumModes e) (-χ) + modeCdag (momentumModes e) χ := by
  obtain rfl := Subsingleton.elim i default
  rw [majoranaMomentum, modeC, modeCdag, ← e.sum_comp, ← e.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Fintype.sum_unique, momentumModes, of_apply, Equiv.symm_apply_apply, star_mul',
    AddChar.star_apply_eq, AddChar.neg_apply, neg_neg, Complex.star_def, Complex.conj_ofReal,
    ← smul_add]
  rfl

/-- `d_{χ,2} = i (ψ_{-χ} - ψ†_χ)`. -/
theorem majoranaMomentum_inr (i : p) :
    majoranaMomentum e χ (Sum.inr i) =
      Complex.I • (modeC (momentumModes e) (-χ) - modeCdag (momentumModes e) χ) := by
  obtain rfl := Subsingleton.elim i default
  rw [majoranaMomentum, modeC, modeCdag, ← e.sum_comp, ← e.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [Fintype.sum_unique, momentumModes, of_apply, Equiv.symm_apply_apply, star_mul',
    AddChar.star_apply_eq, AddChar.neg_apply, neg_neg, Complex.star_def, Complex.conj_ofReal,
    ← smul_sub]
  rw [smul_comm]
  rfl

variable {e χ}

/-- **The covariance matrix of a state of BCS type at the momentum of a pair**: with
`E = |α|² + |β|²`, `R = (|α|² - |β|²)/E` and `Δ = 2 ᾱ β / E = P - i I`,

`G(χ) = [[i P, R + i I], [-R + i I, -i P]]`.

Source: arXiv:1507.08837, `Gamma_k`, lines 682–690, and `BCSfuncs0`, lines 971–981. -/
theorem covMomentum_smul_bcsState {α β : AddChar K ℂ → ℂ} {S : Finset (AddChar K ℂ)}
    (hS : ∀ χ ∈ S, -χ ∉ S) (hαβ : ∀ χ ∈ S, α χ ≠ 0 ∨ β χ ≠ 0) {v : Fock n} {z : ℂ} (hz : z ≠ 0)
    (hv : v = z • bcsState (momentumModes e) (-·) α β S 1) (h : IsTranslationInvariant e v)
    (hχ : χ ∈ S) (i : p) {R Δ : ℂ}
    (hR : R = (star (α χ) * α χ - star (β χ) * β χ) / (star (α χ) * α χ + star (β χ) * β χ))
    (hΔ : Δ = 2 * star (α χ) * β χ / (star (α χ) * α χ + star (β χ) * β χ)) :
    covMomentum e v χ (Sum.inl i) (Sum.inl i) = Complex.I * Δ.re ∧
      covMomentum e v χ (Sum.inl i) (Sum.inr i) = R - Complex.I * Δ.im ∧
      covMomentum e v χ (Sum.inr i) (Sum.inl i) = -R - Complex.I * Δ.im ∧
      covMomentum e v χ (Sum.inr i) (Sum.inr i) = -(Complex.I * Δ.re) := by
  have hU := momentumModes_mul_conjTranspose e
  have hx : ∀ k, k ∈ S ∨ -k ∈ S → modeC (momentumModes e) k (1 : Fock n) = 0 :=
    fun k _ ↦ modeC_one _ k
  have hv0 : v ≠ 0 := by
    rw [hv]
    exact smul_ne_zero hz (bcsState_ne_zero hU neg_involutive hS hx hαβ one_ne_zero)
  have hne : -χ ≠ χ := fun h ↦ hS χ hχ (h.symm ▸ hχ)
  set E := star (α χ) * α χ + star (β χ) * β χ with hE
  have hE0 : E ≠ 0 := by
    have h2 : E = ((‖α χ‖ ^ 2 + ‖β χ‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [← Complex.conj_mul', ← Complex.conj_mul']
      rfl
    rw [h2, Complex.ofReal_ne_zero]
    rcases hαβ χ hχ with h | h <;> have := norm_pos_iff.mpr h <;> positivity
  have h3 : star (β χ) * β χ / E =
      (1 - (star (α χ) * α χ - star (β χ) * β χ) / E) / 2 := by
    rw [eq_div_iff two_ne_zero, div_mul_eq_mul_div, div_eq_iff hE0, sub_mul,
      div_mul_cancel₀ _ hE0, hE]
    ring
  -- the correlation functions of the pair
  have n1 : expect v (modeCdag (momentumModes e) χ * modeC (momentumModes e) χ) = (1 - R) / 2 := by
    rw [hv, expect_smul hz, expect_number_bcsState hU neg_involutive hS hx hαβ one_ne_zero hχ
      (Or.inl rfl), hR, h3]
  have n2 : expect v (modeCdag (momentumModes e) (-χ) * modeC (momentumModes e) (-χ)) =
      (1 - R) / 2 := by
    rw [hv, expect_smul hz, expect_number_bcsState hU neg_involutive hS hx hαβ one_ne_zero hχ
      (Or.inr rfl), hR, h3]
  have d1 : expect v (modeC (momentumModes e) (-χ) * modeC (momentumModes e) χ) = Δ / 2 := by
    rw [hv, expect_smul hz]
    have := expect_pair_bcsState (ν := (-·)) hU neg_involutive hS hx hαβ one_ne_zero hχ
    rw [this, hΔ]
    ring
  have hst : ∀ a b : Module.End ℂ (Fock n), (∀ u w, fockInner n (a u) w = fockInner n u (b w)) →
      expect v a = star (expect v b) := fun a b hab ↦ by
    rw [expect_apply, expect_apply, star_div₀, star_fockInner_self, ← star_fockInner, hab]
  have d2 : expect v (modeCdag (momentumModes e) χ * modeCdag (momentumModes e) (-χ)) =
      star (Δ / 2) := by
    rw [← d1]
    refine hst _ _ fun u w ↦ ?_
    rw [mul_apply_eq_comp, mul_apply_eq_comp, fockInner_modeCdag_left, fockInner_modeCdag_left]
  have hΔ' : star (Δ / 2) = (Δ.re - Complex.I * Δ.im) / 2 := by
    rw [star_div₀, star_ofNat]
    congr 1
    apply Complex.ext <;> simp
  have hΔ'' : Δ = Δ.re + Complex.I * Δ.im := by
    rw [mul_comm, Complex.re_add_im]
  rw [hΔ'] at d2
  -- the reversed products
  have r1 : modeC (momentumModes e) χ * modeCdag (momentumModes e) χ =
      1 - modeCdag (momentumModes e) χ * modeC (momentumModes e) χ := by
    rw [modeC_mul_modeCdag hU, ite_eq_left rfl]
  have r2 : modeC (momentumModes e) (-χ) * modeCdag (momentumModes e) (-χ) =
      1 - modeCdag (momentumModes e) (-χ) * modeC (momentumModes e) (-χ) := by
    rw [modeC_mul_modeCdag hU, ite_eq_left rfl]
  have r3 : modeC (momentumModes e) χ * modeC (momentumModes e) (-χ) =
      -(modeC (momentumModes e) (-χ) * modeC (momentumModes e) χ) := modeC_mul_modeC _ _ _
  have r4 : modeCdag (momentumModes e) (-χ) * modeCdag (momentumModes e) χ =
      -(modeCdag (momentumModes e) χ * modeCdag (momentumModes e) (-χ)) :=
    modeCdag_mul_modeCdag _ _ _
  have ho := expect_one hv0
  simp only [h.covMomentum_eq_expect, majoranaMomentum_inl, majoranaMomentum_inr, neg_neg]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, r1, r2, r3, r4,
    map_add, map_sub, map_neg, map_smul, ho, n1, n2, d1, d2, smul_eq_mul]
  have hI := Complex.I_mul_I
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (Complex.I / 2) * hΔ''
  · linear_combination (Complex.I ^ 2 / 2) * hΔ'' + (Complex.I * Δ.im - R) * hI
  · linear_combination (Complex.I ^ 2 / 2) * hΔ'' + (Complex.I * Δ.im + R) * hI
  · linear_combination (Complex.I ^ 3 / 2) * hΔ'' + Complex.I * Δ.re * hI

end OneMode

end FermionFock

end LGT
