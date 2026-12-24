/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.BCS
import LGTLean.Realization.FermionGaussian.BondContraction
import LGTLean.Realization.FermionGaussian.Classification
import LGTLean.Realization.FermionGaussian.Momentum
import LGTLean.Realization.FermionGaussian.PairingContraction

/-!
# Translation-invariant Gaussian vectors as states of BCS type

Let `K` be a finite abelian group of translations with one fermionic mode at every site, and let

`ψ†_χ = |K|^{-1/2} Σ_x χ(-x) c†_x`

be the creation operator of the momentum `χ` (`LGT.FermionFock.momentumModes`). Let `S` be a set of
momenta that contains exactly one of `χ`, `-χ` whenever they are different, the source's `k ≥ 0`.

* **Pairing states.** For an antisymmetric translation-invariant matrix `A_{xy} = a(x - y)`,

  `exp(½ Σ_{xy} A_{xy} c†_x c†_y) |Ω⟩ = ∏_{χ ∈ S} (1 + g(χ) ψ†_χ ψ†_{-χ}) |Ω⟩`,
  `g(χ) = Σ_x χ(x) a(x)`

  (`LGT.FermionFock.gaussianState_eq_bcsState`), with the squared norm `∏_{χ ∈ S} (1 + |g(χ)|²)`.
  The momenta with `-χ = χ` are unpaired, since `g` is odd.
* **All Gaussian vectors.** A translation-invariant Gaussian vector that is even in the modes of
  the momenta `±χ`, for every `χ`, is a multiple of
  `∏_{χ ∈ S} (α(χ) + β(χ) ψ†_χ ψ†_{-χ}) |Ω⟩` with `(α(χ), β(χ)) ≠ 0`
  (`LGT.FermionFock.IsGaussian.exists_eq_smul_bcsState_momentum`).
* **The Gaussian map.** This holds for every nonzero contraction of translation-invariant pairing
  states (`LGT.FermionFock.exists_contract_eq_smul_bcsState`), the source's `BCSnnormd`. Its
  vacuum amplitude satisfies `⟨Ω|ψ⟩² = ∏_χ det(1 + σ(χ)† d(χ))`
  (`LGT.FermionFock.fockInner_one_contract_sq_momentum`).
* **The pairing function.** If all these determinants are nonzero, the contraction is
  `⟨Ω|ψ⟩ ∏_{χ ∈ S} (1 + g(χ) ψ†_χ ψ†_{-χ}) |Ω⟩` with
  `g(-χ) = a(χ) + b(χ) (1 + σ(χ)† d(χ))⁻¹ σ(χ)† b(-χ)ᵀ`
  (`LGT.FermionFock.contract_eq_smul_bcsState`).

**Local fix (nonvanishing vacuum amplitude):** the pairing function `g = β/α` and the form
`exp(Σ g ψ†ψ†)|Ω⟩` require `α(χ) ≠ 0` for all momenta, that is, a nonzero vacuum amplitude. This
does not follow from the state being nonzero: `α(χ)` can vanish at the momentum of a pair, which is
then occupied. The product form with `α` and `β` holds without this hypothesis. See
`docs/paper-gaps/zbwc15_bcs_vacuum_amplitude.tex`.

Nothing in this file mentions gauge theory. It belongs in QICLean, next to the fermionic Gaussian
states, and is here until its interface is settled.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 905–1000
(`FTconv`, `BCSnormd`, `BCSnnormd`, `BCSfuncs0`) and 2325–2620, for the square lattice.

## Main definitions

* `LGT.FermionFock.momentumModes` — the modes of definite momentum.
* `LGT.FermionFock.pairingFunction` — the function `g(χ)`.
* `LGT.FermionFock.pairSign` — the change of sign of the modes of momentum `±χ`.
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace LGT

namespace FermionFock

variable {K p q m k n : Type*} [AddCommGroup K] [Fintype K]

/-! ### Multiplication operators in momentum space -/

/-- The multiplication by a function of the momentum, as a block-circulant matrix. -/
def multiplier [DecidableEq p] (s : AddChar K ℂ → ℂ) : Matrix (K × p) (K × p) ℂ :=
  (of fun x y ↦ (Fintype.card K : ℂ)⁻¹ * ∑ χ, s χ * χ (x - y) : Matrix K K ℂ) ⊗ₖ 1

section Multiplier

variable [DecidableEq p]

theorem isBlockCirculant_multiplier (s : AddChar K ℂ → ℂ) :
    (multiplier s : Matrix (K × p) (K × p) ℂ).IsBlockCirculant := fun z x y i j ↦ by
  simp only [multiplier, kronecker_apply, of_apply, add_sub_add_left_eq_sub]

theorem symbol_multiplier (s : AddChar K ℂ → ℂ) (χ : AddChar K ℂ) :
    symbol (multiplier s : Matrix (K × p) (K × p) ℂ) χ = s χ • 1 := by
  ext i j
  have h : ∀ χ' : AddChar K ℂ, ∑ x, χ (-x) * χ' x = if χ' = χ then (Fintype.card K : ℂ) else 0 :=
    fun χ' ↦ by
      have h1 := AddChar.sum_eq_ite (χ' - χ)
      simp only [AddChar.sub_apply, sub_eq_zero] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
  have h2 : ∑ x, χ (-x) * ((Fintype.card K : ℂ)⁻¹ * ∑ χ', s χ' * χ' x) = s χ := by
    calc ∑ x, χ (-x) * ((Fintype.card K : ℂ)⁻¹ * ∑ χ', s χ' * χ' x)
        = (Fintype.card K : ℂ)⁻¹ * ∑ χ', s χ' * ∑ x, χ (-x) * χ' x := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = s χ := by
          simp only [h, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          rw [mul_left_comm, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_one]
  simp only [symbol_apply, multiplier, kronecker_apply, of_apply, sub_zero, ← mul_assoc]
  simp only [← Finset.sum_mul, Matrix.smul_apply, smul_eq_mul]
  rw [← h2]
  simp only [mul_assoc]

end Multiplier

/-! ### The modes of definite momentum -/

section Modes

variable [Fintype n] [DecidableEq n]

/-- **The modes of definite momentum**: `U_{χ,x} = |K|^{-1/2} χ(-x)`, so that
`ψ†_χ = |K|^{-1/2} Σ_x χ(-x) c†_x`. Source: arXiv:1507.08837, `FTconv`, lines 911–915. -/
def momentumModes (e : K × p ≃ n) : Matrix (AddChar K ℂ) n ℂ :=
  of fun χ a ↦ ((√(Fintype.card K : ℝ))⁻¹ : ℝ) * χ (-(e.symm a).1)

omit [Fintype n] [DecidableEq n] [AddCommGroup K] in
private theorem inv_sqrt_mul_self :
    (((√(Fintype.card K : ℝ))⁻¹ : ℝ) : ℂ) * ((√(Fintype.card K : ℝ))⁻¹ : ℝ) =
      (Fintype.card K : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv,
    Complex.ofReal_natCast]

omit [DecidableEq n] in
/-- The modes of definite momentum are orthonormal. -/
theorem momentumModes_mul_conjTranspose [Unique p] (e : K × p ≃ n) :
    momentumModes e * (momentumModes e)ᴴ = 1 := by
  ext χ χ'
  have h1 := AddChar.sum_eq_ite (χ' - χ)
  simp only [AddChar.sub_apply, sub_eq_zero] at h1
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_prod_type]
  simp only [momentumModes, of_apply, conjTranspose_apply, Equiv.symm_apply_apply, star_mul',
    Fintype.sum_unique, AddChar.star_apply_eq, neg_neg, Complex.star_def, Complex.conj_ofReal]
  have h2 : ∀ x : K, (((√(Fintype.card K : ℝ))⁻¹ : ℝ) : ℂ) * χ (-x) *
      (((√(Fintype.card K : ℝ))⁻¹ : ℝ) * χ' x) = (Fintype.card K : ℂ)⁻¹ * (χ' x * χ (-x)) :=
    fun x ↦ by rw [← inv_sqrt_mul_self]; ring
  rw [Finset.sum_congr rfl fun x _ ↦ h2 x, ← Finset.mul_sum, h1, Matrix.one_apply]
  by_cases h : χ = χ'
  · rw [ite_eq_left h, ite_eq_left h.symm,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]

omit [Fintype K] [DecidableEq n] in
/-- There are as many momenta as modes. -/
private theorem card_addChar_eq [Finite K] [Unique p] (e : K × p ≃ n) :
    Fintype.card (AddChar K ℂ) = Fintype.card n := by
  have := Fintype.ofFinite K
  rw [AddChar.card_eq, ← Fintype.card_congr e, Fintype.card_prod, Fintype.card_unique (α := p),
    mul_one]

omit [Fintype n] in
/-- The projection onto a momentum is a multiplication operator. -/
private theorem vecMulVec_momentumModes [Unique p] [DecidableEq p] (e : K × p ≃ n)
    (χ : AddChar K ℂ) :
    1 - (2 : ℂ) • vecMulVec (momentumModes e χ) (star (momentumModes e χ)) =
      (multiplier fun χ' ↦ if χ' = -χ then -1 else 1 : Matrix (K × p) (K × p) ℂ).submatrix e.symm
        e.symm := by
  classical
  ext a b
  obtain ⟨⟨x, i⟩, rfl⟩ := e.surjective a
  obtain ⟨⟨y, j⟩, rfl⟩ := e.surjective b
  obtain rfl := Subsingleton.elim i j
  have h1 : ∑ χ' : AddChar K ℂ, (if χ' = -χ then (-1 : ℂ) else 1) * χ' (x - y) =
      (if x = y then (Fintype.card K : ℂ) else 0) - 2 * χ (y - x) := by
    have h2 := AddChar.sum_apply_eq_ite (x - y)
    simp only [sub_eq_zero] at h2
    have h3 : ∀ χ' : AddChar K ℂ, (if χ' = -χ then (-1 : ℂ) else 1) * χ' (x - y) =
        χ' (x - y) - if χ' = -χ then 2 * χ' (x - y) else 0 := fun χ' ↦ by
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun χ' _ ↦ h3 χ', Finset.sum_sub_distrib, h2, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ _), AddChar.neg_apply, neg_sub]
  have h4 : χ (-x) * χ y = χ (y - x) := by
    rw [← AddChar.map_add_eq_mul, neg_add_eq_sub]
  simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, submatrix_apply,
    Equiv.symm_apply_apply, multiplier, kronecker_apply, of_apply, h1, Matrix.one_apply_eq,
    mul_one, momentumModes, Pi.star_apply, star_mul', AddChar.star_apply_eq, neg_neg,
    Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
  have h5 : (((√(Fintype.card K : ℝ))⁻¹ : ℝ) : ℂ) * χ (-x) *
      (((√(Fintype.card K : ℝ))⁻¹ : ℝ) * χ y) = (Fintype.card K : ℂ)⁻¹ * χ (y - x) := by
    rw [← inv_sqrt_mul_self, ← h4]; ring
  rw [h5, mul_sub, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp only [ite_true, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero :
      (Fintype.card K : ℂ) ≠ 0)]
    ring
  · have h' : e (x, i) ≠ e (y, i) := fun h1 ↦ h (congrArg Prod.fst (e.injective h1))
    rw [ite_eq_right h', ite_eq_right h, mul_zero]
    ring

/-- **The change of sign of the modes of momentum `±χ`.** -/
def pairSign [DecidableEq p] (e : K × p ≃ n) (χ : AddChar K ℂ) : Matrix n n ℂ :=
  (multiplier fun χ' ↦ if χ' = χ ∨ χ' = -χ then -1 else 1 : Matrix (K × p) (K × p) ℂ).submatrix
    e.symm e.symm

/-- The change of sign acts on the vectors as the parity of the modes of momentum `±χ`. -/
theorem secondQ_pairSign [Unique p] [DecidableEq p] (e : K × p ≃ n) (χ : AddChar K ℂ) :
    secondQ (pairSign e χ) = if -χ = χ then
        1 - (2 : ℂ) • (modeCdag (momentumModes e) χ * modeC (momentumModes e) χ)
      else (1 - (2 : ℂ) • (modeCdag (momentumModes e) χ * modeC (momentumModes e) χ)) *
        (1 - (2 : ℂ) • (modeCdag (momentumModes e) (-χ) * modeC (momentumModes e) (-χ))) := by
  classical
  split_ifs with h
  · rw [← secondQ_reflection, vecMulVec_momentumModes, pairSign, h]
    simp only [or_self]
  · rw [← secondQ_reflection, ← secondQ_reflection, ← secondQ_mul, vecMulVec_momentumModes,
      vecMulVec_momentumModes, submatrix_mul_equiv, pairSign]
    congr 2
    refine (isBlockCirculant_multiplier _).ext_symbol
      ((isBlockCirculant_multiplier _).mul (isBlockCirculant_multiplier _)) fun χ' ↦ ?_
    rw [(isBlockCirculant_multiplier _).symbol_mul, symbol_multiplier, symbol_multiplier,
      symbol_multiplier, smul_mul_smul_comm, Matrix.one_mul, neg_neg]
    congr 1
    by_cases h1 : χ' = χ
    · subst h1
      simp [Ne.symm h]
    · by_cases h2 : χ' = -χ <;> simp [h1, h2, h]

/-! ### Annihilators of translation-invariant vectors -/

/-- A plane wave of Majorana operators in terms of the modes of momenta `χ` and `-χ`. -/
theorem majoranaField_planeWave [Unique p] (e : K × p ≃ n) (χ : AddChar K ℂ) (w : p ⊕ p → ℂ)
    (v : Fock n) :
    majoranaField (planeWave χ w ∘ (siteModes e).symm) v = ((√(Fintype.card K : ℝ) : ℝ) : ℂ) •
      ((w (Sum.inl default) + Complex.I * w (Sum.inr default)) • modeC (momentumModes e) χ v +
        (w (Sum.inl default) - Complex.I * w (Sum.inr default)) •
          modeCdag (momentumModes e) (-χ) v) := by
  have hN : ((√(Fintype.card K : ℝ) : ℝ) : ℂ) * ((√(Fintype.card K : ℝ))⁻¹ : ℝ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀, Complex.ofReal_one]
    exact Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hi : ∀ x, (siteModes e).symm (Sum.inl (e (x, default))) = (x, Sum.inl default) :=
    fun x ↦ (Equiv.symm_apply_eq _).mpr rfl
  have hr : ∀ x, (siteModes e).symm (Sum.inr (e (x, default))) = (x, Sum.inr default) :=
    fun x ↦ (Equiv.symm_apply_eq _).mpr rfl
  have hC : ∀ x, ((√(Fintype.card K : ℝ) : ℝ) : ℂ) * star (momentumModes e χ (e (x, default))) =
      χ x := fun x ↦ by
    rw [momentumModes, of_apply, Equiv.symm_apply_apply, star_mul', AddChar.star_apply_eq, neg_neg,
      Complex.star_def, Complex.conj_ofReal, ← mul_assoc, hN, one_mul]
  have hD : ∀ x, ((√(Fintype.card K : ℝ) : ℝ) : ℂ) * momentumModes e (-χ) (e (x, default)) =
      χ x := fun x ↦ by
    rw [momentumModes, of_apply, Equiv.symm_apply_apply, AddChar.neg_apply, neg_neg, ← mul_assoc,
      hN, one_mul]
  have hL : majoranaField (planeWave χ w ∘ (siteModes e).symm) v =
      ∑ x, ((χ x * w (Sum.inl default)) • (c (e (x, default)) v + cdag (e (x, default)) v) +
        (χ x * w (Sum.inr default)) •
          (Complex.I • (c (e (x, default)) v - cdag (e (x, default)) v))) := by
    rw [majoranaField_apply_apply, Fintype.sum_sum_type, ← e.sum_comp, ← e.sum_comp,
      Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_unique, Fintype.sum_unique]
    simp only [Function.comp_apply, hi, hr, planeWave]
    rfl
  have hb : ((√(Fintype.card K : ℝ) : ℝ) : ℂ) • modeC (momentumModes e) χ v =
      ∑ x, χ x • c (e (x, default)) v := by
    rw [modeC, LinearMap.sum_apply, ← e.sum_comp, Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_unique, LinearMap.smul_apply, smul_smul, hC]
  have hd : ((√(Fintype.card K : ℝ) : ℝ) : ℂ) • modeCdag (momentumModes e) (-χ) v =
      ∑ x, χ x • cdag (e (x, default)) v := by
    rw [modeCdag, LinearMap.sum_apply, ← e.sum_comp, Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_unique, LinearMap.smul_apply, smul_smul, hD]
  rw [hL, smul_add, smul_comm _ (_ + _), smul_comm _ (_ - _), hb, hd, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  module

/-- **The annihilators of momentum `χ`** of a translation-invariant vector are given by the kernel
of `1 - i G(χ)`. -/
theorem IsTranslationInvariant.smul_modeC_add [Unique p] {e : K × p ≃ n} {v : Fock n}
    (h : IsTranslationInvariant e v) (hv : v ≠ 0) {χ : AddChar K ℂ} {w : p ⊕ p → ℂ}
    (hw : Complex.I • (covMomentum e v χ *ᵥ w) = w) :
    (w (Sum.inl default) + Complex.I * w (Sum.inr default)) • modeC (momentumModes e) χ v +
      (w (Sum.inl default) - Complex.I * w (Sum.inr default)) •
        modeCdag (momentumModes e) (-χ) v = 0 := by
  have h1 : majoranaField (planeWave χ w ∘ (siteModes e).symm) v = 0 := by
    rw [majoranaField_apply_eq_zero_iff hv, sub_mulVec, one_mulVec, smul_mulVec, sub_eq_zero]
    have h2 := h.mulVec_planeWave χ w
    rw [submatrix_mulVec_equiv] at h2
    funext A
    have h3 := congrFun h2 ((siteModes e).symm A)
    rw [Function.comp_apply, Equiv.apply_symm_apply] at h3
    rw [Pi.smul_apply, h3]
    have h4 := congrFun hw ((siteModes e).symm A).2
    rw [Pi.smul_apply] at h4
    simp only [Function.comp_apply, planeWave]
    rw [← h4]
    simp only [smul_eq_mul]
    exact mul_left_comm _ _ _
  rw [majoranaField_planeWave] at h1
  refine (smul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr ?_)
  exact Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Fintype.card_pos)

/-- **A translation-invariant Gaussian vector is a state of BCS type** in the modes of definite
momentum if it is even in the modes of momenta `±χ` for every `χ`:

`v = z ∏_{χ ∈ S} (α(χ) + β(χ) ψ†_χ ψ†_{-χ}) |Ω⟩`, `(α(χ), β(χ)) ≠ 0`,

for any set `S` that contains exactly one of `χ`, `-χ` whenever they are different. The momenta
with `-χ = χ` are unpaired and empty. The vacuum amplitude may vanish. Source: arXiv:1507.08837,
`BCSnormd` and `BCSnnormd`, lines 943–967, and lines 984–990. -/
theorem IsGaussian.exists_eq_smul_bcsState_momentum [Unique p] [DecidableEq p] {e : K × p ≃ n}
    {v : Fock n} (hv : IsGaussian v) (h : IsTranslationInvariant e v)
    (hs : ∀ χ, FermionFock.secondQ (pairSign e χ) v = v) {S : Finset (AddChar K ℂ)}
    (hS : ∀ χ ∈ S, -χ ∉ S) (hS' : ∀ χ, -χ ≠ χ → χ ∈ S ∨ -χ ∈ S) :
    ∃ α β : AddChar K ℂ → ℂ, (∀ χ ∈ S, α χ ≠ 0 ∨ β χ ≠ 0) ∧ ∃ z : ℂ, z ≠ 0 ∧
      v = z • bcsState (momentumModes e) (- ·) α β S 1 := by
  have hU := momentumModes_mul_conjTranspose e
  have hv0 := hv.ne_zero
  -- a vector killed by `ψ_{-χ}` and `ψ†_χ` is odd in the modes `±χ`
  have key : ∀ χ, -χ ≠ χ → modeC (momentumModes e) (-χ) v = 0 →
      modeCdag (momentumModes e) χ v = 0 → False := fun χ hχ h1 h2 ↦ by
    have h3 := hs χ
    have h4 : modeCdag (momentumModes e) χ (modeC (momentumModes e) χ v) = v := by
      have h5 := modeC_modeCdag_apply hU χ χ v
      rw [h2, map_zero, ite_eq_left rfl] at h5
      exact (sub_eq_zero.mp h5.symm).symm
    have h6 : (1 - (2 : ℂ) • (modeCdag (momentumModes e) (-χ) *
        modeC (momentumModes e) (-χ))) v = v := by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp, h1, map_zero, smul_zero,
        sub_zero, one_apply_eq_self]
    rw [secondQ_pairSign, ite_eq_right hχ, mul_apply_eq_comp, h6, LinearMap.sub_apply,
      LinearMap.smul_apply, mul_apply_eq_comp, h4, one_apply_eq_self] at h3
    refine hv0 ((smul_eq_zero.mp (?_ : (2 : ℂ) • v = 0)).resolve_left two_ne_zero)
    rwa [sub_eq_self] at h3
  -- an annihilator for every momentum
  have hex : ∀ χ, ∃ a d : ℂ, -χ ≠ χ → (a ≠ 0 ∨ d ≠ 0) ∧
      a • modeC (momentumModes e) χ v + d • modeCdag (momentumModes e) (-χ) v = 0 := by
    intro χ
    by_cases hχ : -χ = χ
    · exact ⟨0, 0, fun h ↦ absurd hχ h⟩
    have hG := (h.isGaussian_iff hv0).mp hv χ
    by_cases hG1 : ∀ w, w + Complex.I • (covMomentum e v χ *ᵥ w) = 0
    · -- then `G(-χ) = -i`, and every combination annihilates
      exfalso
      have h1 : covMomentum e v χ = Complex.I • 1 := by
        refine ext_of_mulVec_single fun i ↦ ?_
        have h2 := hG1 (Pi.single i 1)
        rw [smul_mulVec, one_mulVec]
        have h3 := congrArg (Complex.I • ·) (eq_neg_of_add_eq_zero_right h2)
        simp only [smul_smul, Complex.I_mul_I, neg_smul, one_smul, smul_neg] at h3
        exact neg_injective h3
      have h2 : ∀ w, Complex.I • (covMomentum e v (-χ) *ᵥ w) = w := fun w ↦ by
        have h3 : covMomentum e v (-χ) = -(Complex.I • 1) := by
          rw [covMomentum_neg, h1]
          ext A B
          by_cases hAB : A = B <;> simp [hAB]
        rw [h3, neg_mulVec, smul_mulVec, one_mulVec, smul_neg, smul_smul, Complex.I_mul_I,
          neg_smul, one_smul, neg_neg]
      have h3 := h.smul_modeC_add hv0 (h2 (Sum.elim (fun _ ↦ 1) fun _ ↦ -Complex.I))
      have h4 := h.smul_modeC_add hv0 (h2 (Sum.elim (fun _ ↦ 1) fun _ ↦ Complex.I))
      simp only [Sum.elim_inl, Sum.elim_inr, mul_neg, Complex.I_mul_I, neg_neg, sub_neg_eq_add,
        sub_self, add_neg_cancel, zero_smul, add_zero, zero_add, one_add_one_eq_two] at h3 h4
      exact key χ hχ ((smul_eq_zero.mp h3).resolve_left two_ne_zero)
        ((smul_eq_zero.mp h4).resolve_left two_ne_zero)
    · push Not at hG1
      obtain ⟨w, hw⟩ := hG1
      set w' := w + Complex.I • (covMomentum e v χ *ᵥ w) with hw'
      have h1 : Complex.I • (covMomentum e v χ *ᵥ w') = w' := by
        rw [hw', mulVec_add, mulVec_smul, mulVec_mulVec, hG, neg_mulVec, one_mulVec, smul_add,
          smul_smul, Complex.I_mul_I, smul_neg, neg_smul, one_smul, neg_neg, add_comm]
      refine ⟨_, _, fun _ ↦ ⟨?_, h.smul_modeC_add hv0 h1⟩⟩
      by_contra h2
      push Not at h2
      obtain ⟨h2, h3⟩ := h2
      have h4 : w' (Sum.inl default) = 0 := by linear_combination (h2 + h3) / 2
      have h5 : w' (Sum.inr default) = 0 := by
        refine (mul_eq_zero.mp (?_ : Complex.I * w' (Sum.inr default) = 0)).resolve_left
          Complex.I_ne_zero
        linear_combination (h2 - h3) / 2
      refine hw (funext fun A ↦ ?_)
      rcases A with i | i
      · rw [Unique.eq_default i]; exact h4
      · rw [Unique.eq_default i]; exact h5
  choose a d had using hex
  have hne : ∀ χ ∈ S, -χ ≠ χ := fun χ hχ h ↦ hS χ hχ (h.symm ▸ hχ)
  refine ⟨a, fun χ ↦ -d χ, fun χ hχ ↦ ((had χ (hne χ hχ)).1).imp id neg_ne_zero.mpr, ?_⟩
  have h1 : ∀ χ ∈ S, a χ • modeC (momentumModes e) χ v =
      (-d χ) • modeCdag (momentumModes e) (-χ) v := fun χ hχ ↦ by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left (had χ (hne χ hχ)).2
  have hb : ∀ χ ∈ S, a χ • modeC (momentumModes e) (-χ) v =
      -((-d χ) • modeCdag (momentumModes e) χ v) := fun χ hχ ↦ by
    -- the annihilator of momentum `-χ` is determined by the anticommutator
    obtain ⟨h2, h3⟩ := had χ (hne χ hχ)
    have hne' : - -χ ≠ -χ := fun h ↦ hne χ hχ (neg_injective h)
    obtain ⟨h4, h5⟩ := had (-χ) hne'
    rw [neg_neg] at h5
    have h6 := mul_add_mul_eq_zero_of_annihilate hU hv0 h3 h5
    have h7 : a (-χ) • (a χ • modeC (momentumModes e) (-χ) v -
        d χ • modeCdag (momentumModes e) χ v) = 0 := by
      have h8 := congrArg (a χ • ·) h5
      simp only [smul_add, smul_smul, smul_zero] at h8
      rw [← h8, smul_sub, smul_smul, smul_smul, eq_neg_of_add_eq_zero_left h6]
      module
    have h7' : d (-χ) • (a χ • modeC (momentumModes e) (-χ) v -
        d χ • modeCdag (momentumModes e) χ v) = 0 := by
      have h8 := congrArg (d χ • ·) h5
      simp only [smul_add, smul_smul, smul_zero] at h8
      rw [← neg_eq_zero, ← h8, smul_sub, smul_smul, smul_smul, mul_comm (d (-χ)) (a χ),
        eq_neg_of_add_eq_zero_left h6]
      module
    rw [neg_smul, neg_neg, ← sub_eq_zero]
    exact h4.elim (fun h ↦ (smul_eq_zero.mp h7).resolve_left h)
      fun h ↦ (smul_eq_zero.mp h7').resolve_left h
  have hc : ∀ χ, -χ = χ → modeC (momentumModes e) χ v = 0 := fun χ hχ ↦ by
    have h2 := hs χ
    rw [secondQ_pairSign, ite_eq_left hχ, LinearMap.sub_apply, LinearMap.smul_apply,
      mul_apply_eq_comp, one_apply_eq_self, sub_eq_self] at h2
    have h3 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
    refine fockInner_self_eq_zero_iff.mp ?_
    rw [fockInner_modeC_left, h3, map_zero]
  obtain ⟨z, hz, hzv⟩ := exists_eq_smul_bcsState (ν := (- ·)) (O := ∅) hU (card_addChar_eq e)
    neg_involutive hS hS' (by simp) (α := a) (β := fun χ ↦ -d χ)
    (fun χ hχ ↦ ((had χ (hne χ hχ)).1).imp id neg_ne_zero.mpr) hv0 h1 hb (by simp)
    fun χ hχ _ ↦ hc χ hχ
  exact ⟨z, hz, by rwa [filledState_empty] at hzv⟩

/-! ### Pairing states with a translation-invariant matrix -/

section Pairing

variable {e : K × p ≃ n} {T : Matrix n n ℂ}

omit [Fintype K] in
/-- **The pairing state of a translation-invariant matrix is translation-invariant.** -/
theorem isTranslationInvariant_gaussianState
    (hT : ((T - Tᵀ).submatrix e e).IsBlockCirculant) :
    IsTranslationInvariant e (gaussianState T) := by
  refine isTranslationInvariant_of_secondQ e (gaussianState_ne_zero T) fun z ↦ ⟨1, ?_⟩
  rw [one_smul, secondQ_gaussianState_eq_iff, transpose_submatrix, transpose_one]
  set τ := translateModes e z
  have h1 : (T - Tᵀ).submatrix τ τ = T - Tᵀ := by
    ext a b
    obtain ⟨⟨x, i⟩, rfl⟩ := e.surjective a
    obtain ⟨⟨y, j⟩, rfl⟩ := e.surjective b
    have h2 : ∀ x i, τ (e (x, i)) = e (z + x, i) := fun x i ↦ by simp [τ, translateModes]
    rw [submatrix_apply, h2, h2]
    exact hT z x y i j
  have h3 : ∀ M : Matrix n n ℂ, (1 : Matrix n n ℂ).submatrix id τ * M.submatrix τ τ *
      (1 : Matrix n n ℂ).submatrix τ id = M := fun M ↦ by
    rw [submatrix_mul_equiv, submatrix_mul_equiv, Matrix.one_mul, Matrix.mul_one, submatrix_id_id]
  conv_lhs => rw [← h1]
  exact h3 _

omit [Fintype K] [Fintype n] [DecidableEq n] in
/-- The modes at one site are finitely many. -/
private theorem finite_modes [Finite n] (e : K × p ≃ n) : Finite p :=
  Finite.of_injective (fun i ↦ e (0, i)) fun _ _ h ↦ congrArg Prod.snd (e.injective h)

omit [DecidableEq n] in
/-- A translation-invariant matrix is fixed by the change of sign of the modes `±χ`. -/
theorem pairSign_mul_mul_transpose [DecidableEq p]
    (hT : ((T - Tᵀ).submatrix e e).IsBlockCirculant) (χ : AddChar K ℂ) :
    pairSign e χ * (T - Tᵀ) * (pairSign e χ)ᵀ = T - Tᵀ := by
  have := finite_modes e
  have := Fintype.ofFinite p
  set s : AddChar K ℂ → ℂ := fun χ' ↦ if χ' = χ ∨ χ' = -χ then -1 else 1 with hs
  have hM := isBlockCirculant_multiplier (p := p) s
  have hs1 : ∀ χ', s χ' * s (-χ') = 1 := fun χ' ↦ by
    have h1 : (-χ' = χ ∨ -χ' = -χ) ↔ (χ' = χ ∨ χ' = -χ) := by
      rw [neg_inj, neg_eq_iff_eq_neg, or_comm]
    simp only [hs, h1]
    split_ifs <;> norm_num
  have h1 : multiplier s * (T - Tᵀ).submatrix e e * (multiplier s)ᵀ = (T - Tᵀ).submatrix e e := by
    refine ((hM.mul hT).mul hM.transpose).ext_symbol hT fun χ' ↦ ?_
    rw [(hM.mul hT).symbol_mul, hM.symbol_mul, hM.symbol_transpose, symbol_multiplier,
      symbol_multiplier, transpose_smul, transpose_one, smul_mul_assoc, Matrix.one_mul,
      mul_smul_comm, Matrix.mul_one, smul_smul, mul_comm, hs1, one_smul]
  have h2 : T - Tᵀ = ((T - Tᵀ).submatrix e e).submatrix e.symm e.symm := by
    rw [submatrix_submatrix, e.self_comp_symm, submatrix_id_id]
  rw [h2, pairSign, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, h1]

/-- The pairing state of a translation-invariant matrix is even in the modes `±χ`. -/
theorem secondQ_pairSign_gaussianState [DecidableEq p]
    (hT : ((T - Tᵀ).submatrix e e).IsBlockCirculant) (χ : AddChar K ℂ) :
    secondQ (pairSign e χ) (gaussianState T) = gaussianState T :=
  (secondQ_gaussianState_eq_iff _ _).mpr (pairSign_mul_mul_transpose hT χ)

/-- **The pairing function in momentum space**, `g(χ) = Σ_x χ(x) A_{x,0}` for the pairing state
`exp(½ Σ_{xy} A_{xy} c†_x c†_y) |Ω⟩`. Source: arXiv:1507.08837, `BCSfuncs0`, lines 971–976. -/
def pairingFunction [Unique p] (e : K × p ≃ n) (A : Matrix n n ℂ) (χ : AddChar K ℂ) : ℂ :=
  symbol (A.submatrix e e) (-χ) default default

omit [Fintype n] [DecidableEq n] in
theorem pairingFunction_eq_sum [Unique p] (e : K × p ≃ n) (A : Matrix n n ℂ) (χ : AddChar K ℂ) :
    pairingFunction e A χ = ∑ x, χ x * A (e (x, default)) (e (0, default)) := by
  simp only [pairingFunction, symbol_apply, AddChar.neg_apply, neg_neg, submatrix_apply]

omit [Fintype n] [DecidableEq n] in
/-- The pairing function is odd. In particular it vanishes for `-χ = χ`. -/
theorem pairingFunction_neg [Unique p] {A : Matrix n n ℂ} (hA : Aᵀ = -A)
    (h : (A.submatrix e e).IsBlockCirculant) (χ : AddChar K ℂ) :
    pairingFunction e A (-χ) = -pairingFunction e A χ := by
  have h1 := h.symbol_transpose (-χ)
  rw [neg_neg, transpose_submatrix, hA, submatrix_neg, Pi.neg_apply, Pi.neg_apply,
    symbol_neg] at h1
  have h2 := congrFun₂ h1 default default
  rw [Matrix.neg_apply, transpose_apply] at h2
  rw [pairingFunction, pairingFunction, neg_neg, h2]

/-- **The annihilators of a translation-invariant pairing state**: `ψ_χ = g(χ) ψ†_{-χ}` on it. -/
theorem modeC_gaussianState [Unique p] (hT : ((T - Tᵀ).submatrix e e).IsBlockCirculant)
    (χ : AddChar K ℂ) :
    modeC (momentumModes e) χ (gaussianState T) =
      pairingFunction e (T - Tᵀ) χ • modeCdag (momentumModes e) (-χ) (gaussianState T) := by
  have h1 : ∀ y : K, ∑ x, χ x * (T - Tᵀ) (e (x, default)) (e (y, default)) =
      χ y * pairingFunction e (T - Tᵀ) χ := fun y ↦ by
    have h := hT.sum_apply (-χ) y default default
    simp only [AddChar.neg_apply, neg_neg] at h
    exact h
  simp only [modeC, modeCdag, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [← e.sum_comp, ← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, momentumModes, of_apply, Equiv.symm_apply_apply, star_mul',
    AddChar.star_apply_eq, neg_neg, Complex.star_def, Complex.conj_ofReal, AddChar.neg_apply,
    c_gaussianState, ← e.sum_comp, Fintype.sum_prod_type, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [mul_assoc, ← Finset.mul_sum, h1]
  ring

/-- **A translation-invariant pairing state is the state of BCS type with the pairing function
`g`**:

`exp(½ Σ_{xy} A_{xy} c†_x c†_y) |Ω⟩ = ∏_{χ ∈ S} (1 + g(χ) ψ†_χ ψ†_{-χ}) |Ω⟩`, `A = T - Tᵀ`,

for any set `S` that contains exactly one of `χ`, `-χ` whenever they are different. Source:
arXiv:1507.08837, lines 943–990. -/
theorem gaussianState_eq_bcsState [Unique p] (hT : ((T - Tᵀ).submatrix e e).IsBlockCirculant)
    {S : Finset (AddChar K ℂ)} (hS : ∀ χ ∈ S, -χ ∉ S) (hS' : ∀ χ, -χ ≠ χ → χ ∈ S ∨ -χ ∈ S) :
    gaussianState T =
      bcsState (momentumModes e) (- ·) (fun _ ↦ 1) (pairingFunction e (T - Tᵀ)) S 1 := by
  have hA : (T - Tᵀ)ᵀ = -(T - Tᵀ) := by rw [transpose_sub, transpose_transpose, neg_sub]
  obtain ⟨z, -, hz⟩ := exists_eq_smul_bcsState (ν := (- ·)) (O := ∅)
    (momentumModes_mul_conjTranspose e) (card_addChar_eq e) neg_involutive hS hS' (by simp)
    (α := fun _ ↦ 1) (β := pairingFunction e (T - Tᵀ)) (fun _ _ ↦ Or.inl one_ne_zero)
    (gaussianState_ne_zero T) (fun χ _ ↦ by rw [one_smul, modeC_gaussianState hT])
    (fun χ _ ↦ by
      rw [one_smul, modeC_gaussianState hT, pairingFunction_neg hA hT, neg_neg, neg_smul])
    (by simp) fun χ hχ _ ↦ by
      have h1 : pairingFunction e (T - Tᵀ) χ = 0 := by
        have h2 := pairingFunction_neg hA hT χ
        rw [show -χ = χ from hχ] at h2
        exact self_eq_neg.mp h2
      rw [modeC_gaussianState hT, h1, zero_smul]
  have h1 := congrArg (fockInner n 1) hz
  rw [fockInner_one_gaussianState, map_smul, fockInner_one_bcsState, filledState_empty,
    fockInner_one_one, Finset.prod_const_one, one_mul, smul_eq_mul, mul_one] at h1
  rwa [← h1, one_smul, filledState_empty] at hz

/-- **The norm of a translation-invariant pairing state** is `∏_{χ ∈ S} (1 + |g(χ)|²)`. Source:
arXiv:1507.08837, `BCSnormd`, lines 943–955. -/
theorem fockInner_gaussianState_momentum [Unique p]
    (hT : ((T - Tᵀ).submatrix e e).IsBlockCirculant)
    {S : Finset (AddChar K ℂ)} (hS : ∀ χ ∈ S, -χ ∉ S) (hS' : ∀ χ, -χ ≠ χ → χ ∈ S ∨ -χ ∈ S) :
    fockInner n (gaussianState T) (gaussianState T) =
      ∏ χ ∈ S, (1 + star (pairingFunction e (T - Tᵀ) χ) * pairingFunction e (T - Tᵀ) χ) := by
  rw [gaussianState_eq_bcsState hT hS hS', fockInner_bcsState (momentumModes_mul_conjTranspose e)
    neg_involutive hS fun χ _ ↦ modeC_one _ χ, fockInner_one_one, mul_one]
  simp

end Pairing

end Modes

/-! ### The Gaussian map for pairing states -/

section Contraction

/-- The change of sign of physical and virtual modes together. -/
private theorem pairSign_sumModes [DecidableEq p] [DecidableEq q] (e : K × p ≃ m) (f : K × q ≃ k)
    (χ : AddChar K ℂ) :
    pairSign (sumModes e f) χ = fromBlocks (pairSign e χ) 0 0 (pairSign f χ) := by
  have hl : ∀ x i, (sumModes e f).symm (Sum.inl (e (x, i))) = (x, Sum.inl i) :=
    fun x i ↦ (Equiv.symm_apply_eq _).mpr rfl
  have hr : ∀ x i, (sumModes e f).symm (Sum.inr (f (x, i))) = (x, Sum.inr i) :=
    fun x i ↦ (Equiv.symm_apply_eq _).mpr rfl
  ext (a | a) (b | b)
  · obtain ⟨⟨x, i⟩, rfl⟩ := e.surjective a
    obtain ⟨⟨y, j⟩, rfl⟩ := e.surjective b
    simp [pairSign, multiplier, hl, Matrix.one_apply]
  · obtain ⟨⟨x, i⟩, rfl⟩ := e.surjective a
    obtain ⟨⟨y, j⟩, rfl⟩ := f.surjective b
    simp [pairSign, multiplier, hl, hr]
  · obtain ⟨⟨x, i⟩, rfl⟩ := f.surjective a
    obtain ⟨⟨y, j⟩, rfl⟩ := e.surjective b
    simp [pairSign, multiplier, hl, hr]
  · obtain ⟨⟨x, i⟩, rfl⟩ := f.surjective a
    obtain ⟨⟨y, j⟩, rfl⟩ := f.surjective b
    simp [pairSign, multiplier, hr, Matrix.one_apply]

private theorem pairSign_conjTranspose [DecidableEq q] (f : K × q ≃ k) (χ : AddChar K ℂ) :
    (pairSign f χ)ᴴ = pairSign f χ := by
  rw [pairSign, conjTranspose_submatrix]
  congr 1
  refine (isBlockCirculant_multiplier _).conjTranspose.ext_symbol (isBlockCirculant_multiplier _)
    fun χ' ↦ ?_
  rw [(isBlockCirculant_multiplier _).symbol_conjTranspose, symbol_multiplier,
    conjTranspose_smul, conjTranspose_one]
  congr 1
  split_ifs <;> simp

variable [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] {e : K × p ≃ m} {f : K × q ≃ k}
  {S : Matrix k k ℂ} {T : Matrix (m ⊕ k) (m ⊕ k) ℂ}

/-- The contraction of translation-invariant pairing states is even in the modes `±χ`. -/
theorem secondQ_pairSign_contract [DecidableEq p]
    (hT : ((T - Tᵀ).submatrix (sumModes e f) (sumModes e f)).IsBlockCirculant)
    (hS : ((S - Sᵀ).submatrix f f).IsBlockCirculant) (χ : AddChar K ℂ) :
    secondQ (pairSign e χ) (contract (gaussianState S) (gaussianState T)) =
      contract (gaussianState S) (gaussianState T) := by
  classical
  have h := contract_secondQ (pairSign e χ) (pairSign f χ) (gaussianState S) (gaussianState T)
  rw [← pairSign_sumModes, secondQ_pairSign_gaussianState hT, pairSign_conjTranspose,
    secondQ_pairSign_gaussianState hS] at h
  exact h.symm

/-- **The Gaussian map produces states of BCS type.** For translation-invariant pairing states with
one physical mode at every site, a nonzero contraction is

`⟨σ|t⟩ = z ∏_{χ ∈ Q} (α(χ) + β(χ) ψ†_χ ψ†_{-χ}) |Ω⟩`, `(α(χ), β(χ)) ≠ 0`,

and the momenta with `-χ = χ` are empty. The amplitudes `α(χ)` may vanish. Source:
arXiv:1507.08837, `BCSnormd` and `BCSnnormd`, lines 943–967, and lines 984–990. -/
theorem exists_contract_eq_smul_bcsState [Unique p]
    (hT : ((T - Tᵀ).submatrix (sumModes e f) (sumModes e f)).IsBlockCirculant)
    (hS : ((S - Sᵀ).submatrix f f).IsBlockCirculant)
    (h : contract (gaussianState S) (gaussianState T) ≠ 0) {Q : Finset (AddChar K ℂ)}
    (hQ : ∀ χ ∈ Q, -χ ∉ Q) (hQ' : ∀ χ, -χ ≠ χ → χ ∈ Q ∨ -χ ∈ Q) :
    ∃ α β : AddChar K ℂ → ℂ, (∀ χ ∈ Q, α χ ≠ 0 ∨ β χ ≠ 0) ∧ ∃ z : ℂ, z ≠ 0 ∧
      contract (gaussianState S) (gaussianState T) =
        z • bcsState (momentumModes e) (- ·) α β Q 1 := by
  have := finite_modes f
  exact ((isGaussian_gaussianState T).contract (isGaussian_gaussianState S)
    h).exists_eq_smul_bcsState_momentum
    ((isGaussian_gaussianState T).isTranslationInvariant_contract (isGaussian_gaussianState S)
      (isTranslationInvariant_gaussianState hT) (isTranslationInvariant_gaussianState hS) h)
    (secondQ_pairSign_contract hT hS) hQ hQ'

variable [Fintype q] [DecidableEq q]

omit [Fintype m] [DecidableEq m] in
/-- The matrix `1 + σ† d` is block-circulant. -/
private theorem isBlockCirculant_one_add
    (hT : ((T - Tᵀ).submatrix (sumModes e f) (sumModes e f)).IsBlockCirculant)
    (hS : ((S - Sᵀ).submatrix f f).IsBlockCirculant) :
    ((1 + (S - Sᵀ)ᴴ * (T - Tᵀ).toBlocks₂₂).submatrix f f).IsBlockCirculant ∧
      ∀ χ, symbol ((1 + (S - Sᵀ)ᴴ * (T - Tᵀ).toBlocks₂₂).submatrix f f) χ =
        1 + (symbol ((S - Sᵀ).submatrix f f) χ)ᴴ *
          (symbol ((T - Tᵀ).submatrix (sumModes e f) (sumModes e f)) χ).toBlocks₂₂ := by
  classical
  have hD : ((T - Tᵀ).toBlocks₂₂.submatrix f f).IsBlockCirculant := fun z x y i j ↦
    hT z x y (Sum.inr i) (Sum.inr j)
  have h1 : (1 + (S - Sᵀ)ᴴ * (T - Tᵀ).toBlocks₂₂).submatrix f f =
      1 + ((S - Sᵀ).submatrix f f)ᴴ * (T - Tᵀ).toBlocks₂₂.submatrix f f := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_add, Pi.add_apply, Pi.add_apply,
      submatrix_one_equiv]
  refine ⟨?_, fun χ ↦ ?_⟩
  · rw [h1]
    exact IsBlockCirculant.one.add (hS.conjTranspose.mul hD)
  · rw [h1, symbol_add, symbol_one, hS.conjTranspose.symbol_mul, hS.symbol_conjTranspose]
    rfl

/-- **The vacuum amplitude of the contraction as a product over the momenta**:
`⟨Ω|ψ⟩² = ∏_χ det(1 + σ(χ)† d(χ))`. Source: arXiv:1507.08837, appendix, lines 2572–2594, where
`α(k)` is the factor of the pair `±k`. -/
theorem fockInner_one_contract_sq_momentum
    (hT : ((T - Tᵀ).submatrix (sumModes e f) (sumModes e f)).IsBlockCirculant)
    (hS : ((S - Sᵀ).submatrix f f).IsBlockCirculant) :
    fockInner m 1 (contract (gaussianState S) (gaussianState T)) ^ 2 =
      ∏ χ, (1 + (symbol ((S - Sᵀ).submatrix f f) χ)ᴴ *
        (symbol ((T - Tᵀ).submatrix (sumModes e f) (sumModes e f)) χ).toBlocks₂₂).det := by
  classical
  obtain ⟨h1, h2⟩ := isBlockCirculant_one_add hT hS
  rw [fockInner_one_contract_gaussianState_sq, ← det_submatrix_equiv_self f, h1.det_eq_prod]
  exact Finset.prod_congr rfl fun χ _ ↦ by rw [h2]

omit [Fintype m] [DecidableEq m] in
/-- **The pairing matrix of the contraction at a momentum**:
`g(χ) = a(χ) + b(χ) (1 + σ(χ)† d(χ))⁻¹ σ(χ)† b(-χ)ᵀ`, for any number of modes at a site. The
pairing function is its value at `-χ`. Source: arXiv:1507.08837, `th:BCScoeff`,
lines 999–1029, and its proof, lines 2572–2615. -/
theorem symbol_pairingOut
    (hT : ((T - Tᵀ).submatrix (sumModes e f) (sumModes e f)).IsBlockCirculant)
    (hS : ((S - Sᵀ).submatrix f f).IsBlockCirculant)
    (h : IsUnit (1 + (S - Sᵀ)ᴴ * (T - Tᵀ).toBlocks₂₂).det) :
    ((pairingOut (T - Tᵀ) (S - Sᵀ)).submatrix e e).IsBlockCirculant ∧
      ∀ χ, symbol ((pairingOut (T - Tᵀ) (S - Sᵀ)).submatrix e e) χ =
        (symbol ((T - Tᵀ).submatrix (sumModes e f) (sumModes e f)) χ).toBlocks₁₁ +
          (symbol ((T - Tᵀ).submatrix (sumModes e f) (sumModes e f)) χ).toBlocks₁₂ *
            (1 + (symbol ((S - Sᵀ).submatrix f f) χ)ᴴ *
              (symbol ((T - Tᵀ).submatrix (sumModes e f) (sumModes e f)) χ).toBlocks₂₂)⁻¹ *
            (symbol ((S - Sᵀ).submatrix f f) χ)ᴴ *
            (symbol ((T - Tᵀ).submatrix (sumModes e f) (sumModes e f)) (-χ)).toBlocks₁₂ᵀ := by
  classical
  obtain ⟨h1, h2⟩ := isBlockCirculant_one_add hT hS
  have hA : ((T - Tᵀ).toBlocks₁₁.submatrix e e).IsBlockCirculant := fun z x y i j ↦
    hT z x y (Sum.inl i) (Sum.inl j)
  have hB : ((T - Tᵀ).toBlocks₁₂.submatrix e f).IsBlockCirculant := fun z x y i j ↦
    hT z x y (Sum.inl i) (Sum.inr j)
  have hN : IsUnit ((1 + (S - Sᵀ)ᴴ * (T - Tᵀ).toBlocks₂₂).submatrix f f).det := by
    rwa [det_submatrix_equiv_self]
  have h3 : (pairingOut (T - Tᵀ) (S - Sᵀ)).submatrix e e =
      (T - Tᵀ).toBlocks₁₁.submatrix e e + (T - Tᵀ).toBlocks₁₂.submatrix e f *
        ((1 + (S - Sᵀ)ᴴ * (T - Tᵀ).toBlocks₂₂).submatrix f f)⁻¹ *
          ((S - Sᵀ).submatrix f f)ᴴ * ((T - Tᵀ).toBlocks₁₂.submatrix e f)ᵀ := by
    rw [inv_submatrix_equiv, conjTranspose_submatrix, transpose_submatrix, submatrix_mul_equiv,
      submatrix_mul_equiv, submatrix_mul_equiv]
    rfl
  have h4 := (hB.mul h1.inv).mul hS.conjTranspose
  refine ⟨?_, fun χ ↦ ?_⟩
  · rw [h3]
    exact hA.add (h4.mul hB.transpose)
  · rw [h3, symbol_add, h4.symbol_mul, (hB.mul h1.inv).symbol_mul, hB.symbol_mul, h1.symbol_inv hN,
      h2, hS.symbol_conjTranspose, hB.symbol_transpose]
    rfl

/-- **The Gaussian map in terms of the pairing function.** If `1 + σ(χ)† d(χ)` is invertible for
every momentum, that is, if the vacuum amplitude is nonzero, the contraction is

`⟨Ω|ψ⟩ ∏_{χ ∈ Q} (1 + g(χ) ψ†_χ ψ†_{-χ}) |Ω⟩`

with `g(-χ) = a(χ) + b(χ) (1 + σ(χ)† d(χ))⁻¹ σ(χ)† b(-χ)ᵀ`, the source's `β/α`. Source:
arXiv:1507.08837, `BCSfuncs0`, `th:BCScoeff`, lines 971–1040, and lines 2325–2620. -/
theorem contract_eq_smul_bcsState [Unique p]
    (hT : ((T - Tᵀ).submatrix (sumModes e f) (sumModes e f)).IsBlockCirculant)
    (hS : ((S - Sᵀ).submatrix f f).IsBlockCirculant)
    (h : ∀ χ, IsUnit (1 + (symbol ((S - Sᵀ).submatrix f f) χ)ᴴ *
      (symbol ((T - Tᵀ).submatrix (sumModes e f) (sumModes e f)) χ).toBlocks₂₂).det)
    {Q : Finset (AddChar K ℂ)} (hQ : ∀ χ ∈ Q, -χ ∉ Q) (hQ' : ∀ χ, -χ ≠ χ → χ ∈ Q ∨ -χ ∈ Q) :
    contract (gaussianState S) (gaussianState T) =
      fockInner m 1 (contract (gaussianState S) (gaussianState T)) •
        bcsState (momentumModes e) (- ·) (fun _ ↦ 1)
          (pairingFunction e (pairingOut (T - Tᵀ) (S - Sᵀ))) Q 1 := by
  classical
  obtain ⟨h1, h2⟩ := isBlockCirculant_one_add hT hS
  have h3 : IsUnit (1 + (S - Sᵀ)ᴴ * (T - Tᵀ).toBlocks₂₂).det := by
    rw [← det_submatrix_equiv_self f, h1.isUnit_det_iff]
    exact fun χ ↦ by rw [h2]; exact h χ
  have h4 := half_smul_sub_transpose (pairingOut_transpose h3)
  have h5 := gaussianState_eq_bcsState (e := e)
    (T := (1 / 2 : ℂ) • pairingOut (T - Tᵀ) (S - Sᵀ))
    (by rw [h4]; exact (symbol_pairingOut hT hS h3).1) hQ hQ'
  rw [h4] at h5
  conv_lhs => rw [contract_gaussianState h3, h5]

end Contraction

end FermionFock

end LGT
