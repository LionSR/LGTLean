/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionGaussian.ParentHamiltonian

/-!
# Translation-invariant pairing states of several uncoupled species

Let `K` be a finite abelian group of translations with one mode for every site `x` and every
species `i`, and let `ψ†_{χ,i} = |K|^{-1/2} Σ_x χ(-x) c†_{x,i}` be the modes of definite momentum
(`LGT.FermionFock.speciesModes`). If the pairs are formed within each species and their matrix is
`A_{(x,i),(y,j)} = δ_{ij} a_i(x - y)`, then

`exp(½ Σ A c†c†) |Ω⟩ = ∏_{(χ,i) ∈ S} (1 + g_i(χ) ψ†_{χ,i} ψ†_{-χ,i}) |Ω⟩`,
`g_i(χ) = Σ_x χ(x) a_i(x)`

(`LGT.FermionFock.gaussianState_eq_bcsState_species`), one state of BCS type for each species. The
parent Hamiltonian `LGT.FermionFock.bcsHamiltonian` of the modes is a sum over the sites and species
of nonnegative terms, whose range is given by the Fourier coefficients of its two functions
(`LGT.FermionFock.bcsHamiltonian_speciesModes`). For one species these are the statements of
`LGTLean/Realization/FermionGaussian/MomentumBCS.lean` and
`LGTLean/Realization/FermionGaussian/ParentHamiltonian.lean`.

Nothing in this file mentions gauge theory. It belongs in QICLean, next to the fermionic Gaussian
states, and is here until its interface is settled.

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, lines 581–633, where two
species occur, and Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 905–987,
for one species.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionFock

variable {K p n : Type*} [AddCommGroup K] [Fintype K] [DecidableEq p]

/-- **The modes of definite momentum of every species**: `ψ†_{χ,i} = |K|^{-1/2} Σ_x χ(-x) c†_{x,i}`.
Source: arXiv:1507.08837, `FTconv`, lines 910–914, for one species. -/
def speciesModes (e : K × p ≃ n) : Matrix (AddChar K ℂ × p) n ℂ :=
  of fun k a ↦ if (e.symm a).2 = k.2 then
    (((√(Fintype.card K : ℝ))⁻¹ : ℝ) : ℂ) * k.1 (-(e.symm a).1) else 0

/-- The reversal of the momentum within each species. -/
def reverseMomentum (k : AddChar K ℂ × p) : AddChar K ℂ × p :=
  (-k.1, k.2)

omit [Fintype K] [DecidableEq p] in
theorem reverseMomentum_involutive :
    Function.Involutive (reverseMomentum : AddChar K ℂ × p → AddChar K ℂ × p) := fun k ↦
  Prod.ext (neg_neg k.1) rfl

variable [Fintype n]

omit [AddCommGroup K] [DecidableEq p] in
private theorem sum_species [Finite p] {M : Type*} [AddCommMonoid M] (e : K × p ≃ n) (f : n → M)
    (i : p)
    (hf : ∀ x j, j ≠ i → f (e (x, j)) = 0) : ∑ a, f a = ∑ x, f (e (x, i)) := by
  have := Fintype.ofFinite p
  rw [← e.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_eq_single i (fun j _ hj ↦ hf x j hj) (by simp)

omit [AddCommGroup K] in
private theorem inv_sqrt_mul_self [Nonempty K] :
    (((√(Fintype.card K : ℝ))⁻¹ : ℝ) : ℂ) * ((√(Fintype.card K : ℝ))⁻¹ : ℝ) =
      (Fintype.card K : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_inv,
    Complex.ofReal_natCast]

/-- The modes of definite momentum and species are orthonormal. -/
theorem speciesModes_mul_conjTranspose [Finite p] [DecidableEq (AddChar K ℂ)] (e : K × p ≃ n) :
    speciesModes e * (speciesModes e)ᴴ = 1 := by
  ext ⟨χ, i⟩ ⟨χ', j⟩
  have h1 := AddChar.sum_eq_ite (χ' - χ)
  simp only [AddChar.sub_apply, sub_eq_zero] at h1
  rw [Matrix.mul_apply, sum_species e _ i fun x l hl ↦ by simp [speciesModes, hl]]
  simp only [speciesModes, of_apply, conjTranspose_apply, Equiv.symm_apply_apply, ite_true]
  by_cases h : i = j
  · subst h
    simp only [ite_true, star_mul', AddChar.star_apply_eq, neg_neg, Complex.star_def,
      Complex.conj_ofReal]
    have h2 : ∀ x : K, (((√(Fintype.card K : ℝ))⁻¹ : ℝ) : ℂ) * χ (-x) *
        (((√(Fintype.card K : ℝ))⁻¹ : ℝ) * χ' x) = (Fintype.card K : ℂ)⁻¹ * (χ' x * χ (-x)) :=
      fun x ↦ by rw [← inv_sqrt_mul_self]; ring
    simp only [h2, ← Finset.mul_sum, h1]
    by_cases h3 : χ' = χ
    · subst h3
      simp
    · rw [ite_eq_right h3, mul_zero, Matrix.one_apply_ne fun h4 ↦ h3 (congrArg Prod.fst h4).symm]
  · rw [Matrix.one_apply_ne fun h4 ↦ h (congrArg Prod.snd h4)]
    simp [h]

omit [Fintype K] [DecidableEq p] in
/-- The family of modes is complete. -/
theorem card_addChar_prod [Finite K] [Fintype p] (e : K × p ≃ n) :
    Fintype.card (AddChar K ℂ × p) = Fintype.card n := by
  have := Fintype.ofFinite K
  rw [Fintype.card_prod, AddChar.card_eq, ← Fintype.card_prod, Fintype.card_congr e]

variable [DecidableEq n]

section Pairing

variable {e : K × p ≃ n} {T : Matrix n n ℂ} {a : p → K → ℂ}

/-- **The annihilators of a translation-invariant pairing state of uncoupled species**:
`ψ_{χ,i} = g_i(χ) ψ†_{-χ,i}` on it. -/
theorem modeC_gaussianState_species [Finite p]
    (hT : ∀ x y i j, (T - Tᵀ) (e (x, i)) (e (y, j)) = if i = j then a i (x - y) else 0)
    (k : AddChar K ℂ × p) :
    modeC (speciesModes e) k (gaussianState T) =
      (∑ x, k.1 x * a k.2 x) •
        modeCdag (speciesModes e) (reverseMomentum k) (gaussianState T) := by
  obtain ⟨χ, i⟩ := k
  have h1 : ∀ y : K, ∑ x, χ x * a i (x - y) = χ y * ∑ x, χ x * a i x := fun y ↦ by
    rw [← Equiv.sum_comp (Equiv.addRight y), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Equiv.coe_addRight, add_sub_cancel_right, AddChar.map_add_eq_mul]
    ring
  simp only [modeC, modeCdag, LinearMap.sum_apply, LinearMap.smul_apply, reverseMomentum]
  rw [sum_species e _ i fun x l hl ↦ by simp [speciesModes, hl],
    sum_species e _ i fun x l hl ↦ by simp [speciesModes, hl]]
  have h2 : ∀ x, c (e (x, i)) (gaussianState T) =
      ∑ y, a i (x - y) • cdag (e (y, i)) (gaussianState T) := fun x ↦ by
    rw [c_gaussianState, sum_species e _ i fun y l hl ↦ by rw [hT, ite_eq_right hl.symm, zero_smul]]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [hT, ite_eq_left rfl]
  simp only [speciesModes, of_apply, Equiv.symm_apply_apply, ite_true, star_mul',
    AddChar.star_apply_eq, neg_neg, Complex.star_def, Complex.conj_ofReal, AddChar.neg_apply, h2,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [mul_assoc, ← Finset.mul_sum, h1]
  ring

/-- **A translation-invariant pairing state of uncoupled species is a state of BCS type** with the
pairing functions `g_i(χ) = Σ_x χ(x) a_i(x)`:

`exp(½ Σ A c†c†) |Ω⟩ = ∏_{(χ,i) ∈ S} (1 + g_i(χ) ψ†_{χ,i} ψ†_{-χ,i}) |Ω⟩`

with `A_{(x,i),(y,j)} = δ_{ij} a_i(x - y)`, for any set `S` that contains exactly one of `(χ, i)`,
`(-χ, i)` whenever they are different. Source: arXiv:1607.08115, lines 626–633. -/
theorem gaussianState_eq_bcsState_species [Finite p]
    (hT : ∀ x y i j, (T - Tᵀ) (e (x, i)) (e (y, j)) = if i = j then a i (x - y) else 0)
    {S : Finset (AddChar K ℂ × p)} (hS : ∀ k ∈ S, reverseMomentum k ∉ S)
    (hS' : ∀ k, reverseMomentum k ≠ k → k ∈ S ∨ reverseMomentum k ∈ S) :
    gaussianState T = bcsState (speciesModes e) reverseMomentum (fun _ ↦ 1)
      (fun k ↦ ∑ x, k.1 x * a k.2 x) S 1 := by
  classical
  have := Fintype.ofFinite p
  have ha : ∀ i x, a i (-x) = -a i x := fun i x ↦ by
    have h1 := hT 0 x i i
    have h2 := hT x 0 i i
    rw [ite_eq_left rfl, zero_sub] at h1
    rw [ite_eq_left rfl, sub_zero] at h2
    rw [← h1, ← h2, Matrix.sub_apply, Matrix.sub_apply, transpose_apply, transpose_apply, neg_sub]
  have hg : ∀ k : AddChar K ℂ × p, ∑ x, (reverseMomentum k).1 x * a (reverseMomentum k).2 x =
      -∑ x, k.1 x * a k.2 x := fun k ↦ by
    rw [← Equiv.sum_comp (Equiv.neg K), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [reverseMomentum, Equiv.neg_apply, AddChar.neg_apply, neg_neg, ha, mul_neg]
  obtain ⟨z, -, hz⟩ := exists_eq_smul_bcsState (ν := reverseMomentum) (O := ∅)
    (speciesModes_mul_conjTranspose e) (card_addChar_prod e) reverseMomentum_involutive hS hS'
    (by simp) (α := fun _ ↦ 1) (β := fun k ↦ ∑ x, k.1 x * a k.2 x)
    (fun _ _ ↦ Or.inl one_ne_zero) (gaussianState_ne_zero T)
    (fun k _ ↦ by rw [one_smul, modeC_gaussianState_species hT])
    (fun k _ ↦ by
      rw [one_smul, modeC_gaussianState_species hT, hg, reverseMomentum_involutive k, neg_smul])
    (by simp) fun k hk _ ↦ by
      have h1 := hg k
      rw [hk] at h1
      rw [modeC_gaussianState_species hT, self_eq_neg.mp h1, zero_smul]
  have h1 := congrArg (fockInner n 1) hz
  rw [fockInner_one_gaussianState, map_smul, fockInner_one_bcsState, filledState_empty,
    fockInner_one_one, Finset.prod_const_one, one_mul, smul_eq_mul, mul_one] at h1
  rwa [← h1, one_smul, filledState_empty] at hz

end Pairing

/-! ### The parent Hamiltonian in real space -/

/-- **The local annihilator** `Σ_y (a_i(y) c_{x-y,i} - b_i(y) c†_{x-y,i})` of the species `i` at the
site `x`. -/
def speciesSiteC (e : K × p ≃ n) (a b : p → K → ℂ) (i : p) (x : K) : Module.End ℂ (Fock n) :=
  ∑ y, (a i y • c (e (x - y, i)) - b i y • cdag (e (x - y, i)))

/-- The adjoint of `speciesSiteC`. -/
def speciesSiteCdag (e : K × p ≃ n) (a b : p → K → ℂ) (i : p) (x : K) : Module.End ℂ (Fock n) :=
  ∑ y, (star (a i y) • cdag (e (x - y, i)) - star (b i y) • c (e (x - y, i)))

omit [DecidableEq p] in
theorem fockInner_speciesSiteC_left (e : K × p ≃ n) (a b : p → K → ℂ) (i : p) (x : K)
    (u v : Fock n) : fockInner n (speciesSiteC e a b i x u) v =
      fockInner n u (speciesSiteCdag e a b i x v) := by
  simp only [speciesSiteC, speciesSiteCdag, LinearMap.sum_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, map_sum, map_sub, LinearMap.map_smulₛₗ, map_smul, fockInner_c_left,
    fockInner_cdag_left]
  rfl

variable {α β : AddChar K ℂ × p → ℂ} {a b : p → K → ℂ}

/-- The quasi-particle annihilators are the Fourier transforms of the local annihilators. -/
theorem quasiC_speciesModes [Finite p] (e : K × p ≃ n) (hα : ∀ k, α k = ∑ y, a k.2 y * k.1 y)
    (hβ : ∀ k, β k = ∑ y, b k.2 y * k.1 y) (k : AddChar K ℂ × p) :
    quasiC (speciesModes e) reverseMomentum α β k =
      (((√(Fintype.card K : ℝ))⁻¹ : ℝ) : ℂ) • ∑ x, k.1 x • speciesSiteC e a b k.2 x := by
  obtain ⟨χ, i⟩ := k
  have key : ∀ (f : K → ℂ) (X : K → Module.End ℂ (Fock n)),
      ∑ x, χ x • ∑ y, f y • X (x - y) = (∑ y, f y * χ y) • ∑ x, χ x • X x := fun f X ↦ by
    rw [Finset.sum_smul]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Equiv.sum_comp (Equiv.addRight y)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Equiv.coe_addRight, add_sub_cancel_right, AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [speciesSiteC, Finset.sum_sub_distrib, smul_sub]
  rw [key (a i) fun x ↦ c (e (x, i)), key (b i) fun x ↦ cdag (e (x, i)), ← hα (χ, i), ← hβ (χ, i),
    quasiC, modeC, modeCdag, sum_species e _ i fun x l hl ↦ by simp [speciesModes, hl],
    sum_species e _ i fun x l hl ↦ by simp [speciesModes, reverseMomentum, hl]]
  simp only [speciesModes, of_apply, Equiv.symm_apply_apply, ite_true, star_mul',
    AddChar.star_apply_eq, neg_neg, Complex.star_def, Complex.conj_ofReal, reverseMomentum,
    AddChar.neg_apply, Finset.smul_sum, smul_smul]
  congr 1 <;> exact Finset.sum_congr rfl fun x _ ↦ by congr 1; ring

theorem quasiCdag_speciesModes [Finite p] (e : K × p ≃ n) (hα : ∀ k, α k = ∑ y, a k.2 y * k.1 y)
    (hβ : ∀ k, β k = ∑ y, b k.2 y * k.1 y) (k : AddChar K ℂ × p) :
    quasiCdag (speciesModes e) reverseMomentum α β k =
      (((√(Fintype.card K : ℝ))⁻¹ : ℝ) : ℂ) • ∑ x, k.1 (-x) • speciesSiteCdag e a b k.2 x := by
  refine LinearMap.ext fun v ↦ ext_fockInner fun u ↦ ?_
  rw [← fockInner_quasiC_left, quasiC_speciesModes e hα hβ]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.map_smulₛₗ, map_smul, map_sum,
    fockInner_speciesSiteC_left, ← AddChar.star_apply_eq, starRingEnd_apply]
  rw [← starRingEnd_apply, Complex.conj_ofReal]

/-- **The parent Hamiltonian is a sum of local terms** `Σ_{i,x} A†_{x,i} A_{x,i}` with
`A_{x,i} = Σ_y (a_i(y) c_{x-y,i} - b_i(y) c†_{x-y,i})`, if `a_i` and `b_i` are the Fourier
coefficients of `α(·, i)` and `β(·, i)`. Source: arXiv:1507.08837, lines 726–748, for one
species. -/
theorem bcsHamiltonian_speciesModes [Fintype p] (e : K × p ≃ n)
    (hα : ∀ k, α k = ∑ y, a k.2 y * k.1 y) (hβ : ∀ k, β k = ∑ y, b k.2 y * k.1 y) :
    bcsHamiltonian (speciesModes e) reverseMomentum α β =
      ∑ i, ∑ x, speciesSiteCdag e a b i x * speciesSiteC e a b i x := by
  have hc : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [bcsHamiltonian, quasiC_speciesModes e hα hβ, quasiCdag_speciesModes e hα hβ,
    smul_mul_assoc, mul_smul_comm, smul_smul, inv_sqrt_mul_self]
  rw [← Finset.smul_sum, Fintype.sum_prod_type_right]
  simp only [sum_addChar_mul, ← Finset.smul_sum]
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

end FermionFock

end LGT

end
