/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.SourceMesonSU2
import LGTLean.Gauge.Lattices.SquareTorusLegs
import LGTLean.Realization.FermionGaussian.MomentumSpecies

/-!
# The `SU(2)` state at `x = z = 0` without gauge field: two BCS states and their Hamiltonian

Without gauge field the state of Zohar, Wahl, Burrello and Cirac at `x = z = 0` on a torus of even
side length consists of two copies, one for each colour, of the BCS state

`∏_k (1 + g(k) ψ†(k) ψ†(-k)) |Ω⟩`, `g(k) = -2t² (sin k₁ - i sin k₂)`,

with one factor for each pair of momenta `{k, -k}`
(`LGT.FermionicPEPS.SU2.legState_projectedState_one`,
`LGT.FermionicPEPS.SU2.pairingFun_sourceMatrix`). In real space only nearest neighbours are paired.
The state is the unique ground state of a sum of nonnegative terms on a site and its neighbours
(`LGT.FermionicPEPS.SU2.matterHamiltonian`, `LGT.FermionicPEPS.SU2.matterHamiltonian_legState`).
The eigenvalues are the sums of the energies `E(k) = 1 + 4t⁴ (sin² k₁ + sin² k₂)`, so that the gap
is at least one on every torus and for every `t`.

**Local fix (sign of the pairing function):** the modes are `ψ†(k) = L⁻¹ Σ_x e^{-ik·x} ψ†(x)`, as in
lines 2143–2147 of the source. For these the printed function `+2t² (sin k₁ - i sin k₂)` has the
wrong sign, while the pairing term of the printed Hamiltonian `parham` belongs to `g` as above. See
`docs/paper-gaps/zwbc16_bcs_sign.tex`. The energies depend only on `|g(k)|²`.

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, lines 569–664 and
2126–2190.

## Main definitions

* `LGT.FermionicPEPS.SU2.pairingFun` — the pairing function `g(k)`.
* `LGT.FermionicPEPS.SU2.matterHamiltonian` — the parent Hamiltonian in real space.

## Main results

* `LGT.FermionicPEPS.SU2.legState_projectedState_one` — the state is a pair of BCS states.
* `LGT.FermionicPEPS.SU2.bcsEnergy_sourceMatrix` — the dispersion relation.
* `LGT.FermionicPEPS.SU2.matterHamiltonian_legState` — the unique ground state.
* `LGT.FermionicPEPS.SU2.hasEigenvalue_matterHamiltonian_iff`,
  `LGT.FermionicPEPS.SU2.one_le_of_hasEigenvalue_matterHamiltonian` — the spectrum and the gap.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace LGT

namespace FermionicPEPS

namespace SU2

open PlaquetteExpansion FermionFock SU2Half SU2Irreps GaugedSU2 SquareTorus

variable {L : ℕ}

/-- The matter modes of the torus, a site and a colour. -/
def colourModes (L : ℕ) : (ZMod L × ZMod L) × Fin 2 ≃ Σ _ : ZMod L × ZMod L, Fin 2 :=
  (Equiv.sigmaEquivProd _ _).symm

/-- **The pairing in real space** between two sites of the same colour at the distance `y`: `τ_b` at
`y = e_b` and `-τ_b` at `y = -e_b`. Source: arXiv:1607.08115, lines 626–633. -/
def pairingAt (T : Matrix (Fin 5) (Fin 5) ℂ) (y : ZMod L × ZMod L) : ℂ :=
  ∑ b, mesonCoupling T b * ((if y = unitVec b then 1 else 0) - if y = -unitVec b then 1 else 0)

/-- **The pairing function** `g(k) = Σ_b τ_b (e^{i k_b} - e^{-i k_b})`. Source: arXiv:1607.08115,
lines 626–633. -/
def pairingFun (T : Matrix (Fin 5) (Fin 5) ℂ) (χ : AddChar (ZMod L × ZMod L) ℂ) : ℂ :=
  ∑ b, mesonCoupling T b * (χ (unitVec b) - χ (-unitVec b))

theorem pairingFun_neg (T : Matrix (Fin 5) (Fin 5) ℂ) (χ : AddChar (ZMod L × ZMod L) ℂ) :
    pairingFun T (-χ) = -pairingFun T χ := by
  simp only [pairingFun, AddChar.neg_apply, neg_neg, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

variable [NeZero L]

/-- The pairing function is the Fourier transform of the pairing in real space. -/
theorem sum_mul_pairingAt (T : Matrix (Fin 5) (Fin 5) ℂ) (χ : AddChar (ZMod L × ZMod L) ℂ) :
    ∑ y, χ y * pairingAt T y = pairingFun T χ := by
  simp only [pairingAt, pairingFun, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h : ∀ y, χ y * (mesonCoupling T b * ((if y = unitVec b then 1 else 0) -
      if y = -unitVec b then 1 else 0)) = mesonCoupling T b *
        ((if y = unitVec b then χ y else 0) - if y = -unitVec b then χ y else 0) := fun y ↦ by
    split_ifs <;> ring
  simp only [h, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

variable {even : ZMod L × ZMod L → Prop} [DecidablePred even]
  {hbip : ∀ e, even ((squareTorus L).dst e) ↔ ¬even ((squareTorus L).src e)}
  {T : Matrix (Fin 5) (Fin 5) ℂ}

/-- **The state at `x = z = 0` without gauge field is a pair of BCS states**, one for each colour,
with the pairing function `g(k)`. Source: arXiv:1607.08115, lines 581–633. -/
theorem legState_projectedState_one (hT : IsLegForm T) (h0 : IsMatterForm T)
    {S : Finset (AddChar (ZMod L × ZMod L) ℂ × Fin 2)} (hS : ∀ k ∈ S, reverseMomentum k ∉ S)
    (hS' : ∀ k, reverseMomentum k ≠ k → k ∈ S ∨ reverseMomentum k ∈ S) :
    (legState Prod.snd hbip hT).projectedState 1 =
      prodVec (bcsState (speciesModes (colourModes L)) reverseMomentum (fun _ ↦ 1)
        (fun k ↦ pairingFun T k.1) S 1) 1 := by
  rw [legState_projectedState_of_isMatterForm _ hT h0]
  refine congrArg (fun v : Fock (Σ _ : ZMod L × ZMod L, Fin 2) ↦ prodVec v 1)
    ((gaussianState_eq_bcsState_species (e := colourModes L) (a := fun _ ↦ pairingAt T)
      (fun x y i j ↦ ?_) hS hS').trans ?_)
  · have h1 : ∀ (x y : ZMod L × ZMod L) (i j : Fin 2),
        (-∑ e, mesonMatrix (fun e ↦ stagger (¬even ((squareTorus L).src e)) doublet)
          (vertexMatrix fun v ↦ T.submatrix (legIndex (Λ := squareTorus L) Prod.snd v)
            (legIndex Prod.snd v)) (fun _ ↦ ε) e ((1 : (ZMod L × ZMod L) × Bool → SU2) e))
          (colourModes L (x, i)) (colourModes L (y, j)) =
        if i = j then -∑ b, mesonCoupling T b * (if y - x = unitVec b then 1 else 0) else 0 := by
      intro x y i j
      rw [Matrix.neg_apply, Matrix.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
      · have h2 : ∀ b, mesonMatrix (fun e ↦ stagger (¬even ((squareTorus L).src e)) doublet)
            (vertexMatrix fun v ↦ T.submatrix (legIndex (Λ := squareTorus L) Prod.snd v)
              (legIndex Prod.snd v)) (fun _ ↦ ε) (x, b)
                ((1 : (ZMod L × ZMod L) × Bool → SU2) (x, b))
              (colourModes L (x, i)) (colourModes L (y, j)) =
            if i = j then mesonCoupling T b * (if y - x = unitVec b then 1 else 0) else 0 :=
          fun b ↦ by
            refine (mesonMatrix_leg_apply _ hT _ _ _ _).trans ?_
            rw [Pi.one_apply, map_one]
            change (if x = x ∧ y = (squareTorus L).dst (x, b) then
              mesonCoupling T b * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j else 0) = _
            rw [squareTorus_dst, Matrix.one_apply]
            simp only [true_and, sub_eq_iff_eq_add', mul_ite, mul_one, mul_zero]
            split_ifs <;> rfl
        simp only [h2]
        split_ifs
        · rfl
        · rw [Finset.sum_const_zero, neg_zero]
      · intro z _ hz
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [mesonMatrix_leg_apply _ hT]
        exact ite_eq_right fun h ↦ hz h.1.symm
      · simp
    rw [Matrix.sub_apply, transpose_apply, h1, h1]
    rcases eq_or_ne i j with rfl | hij
    · simp only [ite_true, pairingAt, mul_sub, Finset.sum_sub_distrib,
        ← neg_sub x y, neg_eq_iff_eq_neg]
      ring
    · rw [ite_eq_right hij, ite_eq_right hij, ite_eq_right hij.symm, sub_zero]
  · simp only [sum_mul_pairingAt]

/-! ### The dispersion relation -/

omit [NeZero L] in
/-- **The pairing function of the source**: `-2t² (sin k₁ - i sin k₂)` for `η = e^{iπ/4}`. Source:
arXiv:1607.08115, lines 626–633, with the other sign; see the module docstring. -/
theorem pairingFun_sourceMatrix (t : ℂ) {χ : AddChar (ZMod L × ZMod L) ℂ} {k₁ k₂ : ℂ}
    (h₁ : χ (1, 0) = Complex.exp (k₁ * Complex.I)) (h₂ : χ (0, 1) = Complex.exp (k₂ * Complex.I))
    {η : ℂ} (hη : η ^ 2 = Complex.I) :
    pairingFun (sourceMatrix η t 0 0) χ =
      -(2 * t ^ 2 * (Complex.sin k₁ - Complex.I * Complex.sin k₂)) := by
  have h3 : η⁻¹ ^ 2 = -Complex.I := by rw [inv_pow, hη, Complex.inv_I]
  have h4 : η⁻¹ ^ 4 = -1 := by
    rw [show η⁻¹ ^ 4 = (η⁻¹ ^ 2) ^ 2 by ring, h3, neg_sq, Complex.I_sq]
  have h5 : ∀ v : ZMod L × ZMod L, χ (-v) = (χ v)⁻¹ := fun v ↦ AddChar.map_neg_eq_inv χ v
  rw [pairingFun, Fintype.sum_bool, mesonCoupling_sourceMatrix_false,
    mesonCoupling_sourceMatrix_true, h3, h4, h5, h5, show (unitVec true : ZMod L × ZMod L) = (0, 1)
    from rfl, show (unitVec false : ZMod L × ZMod L) = (1, 0) from rfl, h₁, h₂, ← Complex.exp_neg,
    ← Complex.exp_neg, Complex.sin, Complex.sin, neg_mul k₁, neg_mul k₂]
  linear_combination (Complex.exp (k₂ * Complex.I) - Complex.exp (-(k₂ * Complex.I))) * t ^ 2 *
    Complex.I_sq

omit [NeZero L] in
/-- **The dispersion relation** `E(k) = 1 + 4t⁴ (sin² k₁ + sin² k₂)`. Source: arXiv:1607.08115,
`disprel`, lines 659–664. -/
theorem bcsEnergy_sourceMatrix (t : ℂ) {χ : AddChar (ZMod L × ZMod L) ℂ} {k₁ k₂ : ℝ}
    (h₁ : χ (1, 0) = Complex.exp (k₁ * Complex.I)) (h₂ : χ (0, 1) = Complex.exp (k₂ * Complex.I))
    {η : ℂ} (hη : η ^ 2 = Complex.I) (i : Fin 2) :
    bcsEnergy (fun _ ↦ 1) (fun k : AddChar (ZMod L × ZMod L) ℂ × Fin 2 ↦
        pairingFun (sourceMatrix η t 0 0) k.1) (χ, i) =
      1 + 4 * ‖t‖ ^ 4 * (Real.sin k₁ ^ 2 + Real.sin k₂ ^ 2) := by
  have h : ‖Complex.sin k₁ - Complex.I * Complex.sin k₂‖ ^ 2 =
      Real.sin k₁ ^ 2 + Real.sin k₂ ^ 2 := by
    rw [← Complex.ofReal_sin, ← Complex.ofReal_sin, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [bcsEnergy, pairingFun_sourceMatrix t h₁ h₂ hη, norm_neg, norm_mul, norm_mul, norm_pow,
    mul_pow, h, norm_one, Complex.norm_two]
  ring

/-! ### The parent Hamiltonian -/

/-- **The local annihilator** `ψ_m(x) - Σ_b τ_b (ψ†_m(x - e_b) - ψ†_m(x + e_b))`. -/
def localC (T : Matrix (Fin 5) (Fin 5) ℂ) (m : Fin 2) (x : ZMod L × ZMod L) :
    Module.End ℂ (Fock (Σ _ : ZMod L × ZMod L, Fin 2)) :=
  c ⟨x, m⟩ - ∑ b, mesonCoupling T b • (cdag ⟨x - unitVec b, m⟩ - cdag ⟨x + unitVec b, m⟩)

/-- The adjoint `ψ†_m(x) - Σ_b τ̄_b (ψ_m(x - e_b) - ψ_m(x + e_b))` of `localC`. -/
def localCdag (T : Matrix (Fin 5) (Fin 5) ℂ) (m : Fin 2) (x : ZMod L × ZMod L) :
    Module.End ℂ (Fock (Σ _ : ZMod L × ZMod L, Fin 2)) :=
  cdag ⟨x, m⟩ - ∑ b, star (mesonCoupling T b) • (c ⟨x - unitVec b, m⟩ - c ⟨x + unitVec b, m⟩)

variable (L) in
/-- **The parent Hamiltonian** `H = Σ_{m, x} A†_m(x) A_m(x)` with
`A_m(x) = ψ_m(x) - Σ_b τ_b (ψ†_m(x - e_b) - ψ†_m(x + e_b))`, a sum of nonnegative terms on a site
and its neighbours. Source: arXiv:1607.08115, `parham`, lines 650–658, up to a constant and a
factor; see the module docstring for the sign. -/
def matterHamiltonian (T : Matrix (Fin 5) (Fin 5) ℂ) :
    Module.End ℂ (Fock (Σ _ : ZMod L × ZMod L, Fin 2)) :=
  ∑ m, ∑ x, localCdag T m x * localC T m x

private theorem sum_pairingAt_smul (T : Matrix (Fin 5) (Fin 5) ℂ)
    (X : ZMod L × ZMod L → Module.End ℂ (Fock (Σ _ : ZMod L × ZMod L, Fin 2)))
    (x : ZMod L × ZMod L) :
    ∑ y, pairingAt T y • X (x - y) =
      ∑ b, mesonCoupling T b • (X (x - unitVec b) - X (x + unitVec b)) := by
  simp only [pairingAt, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [mul_smul, sub_smul, ite_smul, one_smul, zero_smul, ← Finset.smul_sum,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_neg_eq_add]

/-- **The parent Hamiltonian in momentum space** is `Σ_k A†_k A_k` with
`A_k = ψ_k - g(k) ψ†_{-k}` for each colour. -/
theorem matterHamiltonian_eq (T : Matrix (Fin 5) (Fin 5) ℂ) :
    matterHamiltonian L T = bcsHamiltonian (speciesModes (colourModes L)) reverseMomentum
      (fun _ ↦ 1) fun k ↦ pairingFun T k.1 := by
  rw [bcsHamiltonian_speciesModes (a := fun _ y ↦ if y = 0 then 1 else 0)
    (b := fun _ ↦ pairingAt T) (colourModes L) (fun k ↦ by simp)
    fun k ↦ by simp only [← sum_mul_pairingAt, mul_comm]]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  · have h := sum_pairingAt_smul (T.map star) (fun y ↦ c ⟨y, m⟩) x
    have h1 : ∀ b, mesonCoupling (T.map star) b = star (mesonCoupling T b) := fun b ↦ by
      simp [mesonCoupling]
    have h2 : ∀ y : ZMod L × ZMod L, pairingAt (T.map star) y = star (pairingAt T y) := fun y ↦ by
      simp only [pairingAt, h1, star_sum, star_mul', star_sub, apply_ite star, star_one, star_zero]
    simp only [h1, h2] at h
    rw [localCdag, speciesSiteCdag, Finset.sum_sub_distrib, ← h]
    simp only [apply_ite star, star_one, star_zero, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_zero]
    rfl
  · have h := sum_pairingAt_smul T (fun y ↦ cdag ⟨y, m⟩) x
    rw [localC, speciesSiteC, Finset.sum_sub_distrib, ← h]
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      sub_zero]
    rfl

/-- **The spectrum of the parent Hamiltonian**: the eigenvalues are the sums of the energies `E(k)`
over sets of momenta and colours. Source: arXiv:1607.08115, lines 650–664. -/
theorem hasEigenvalue_matterHamiltonian_iff (T : Matrix (Fin 5) (Fin 5) ℂ) (z : ℂ) :
    (matterHamiltonian L T).HasEigenvalue z ↔
      ∃ F : Finset (AddChar (ZMod L × ZMod L) ℂ × Fin 2),
        z = ∑ k ∈ F, (bcsEnergy (fun _ ↦ 1) (fun k ↦ pairingFun T k.1) k : ℂ) := by
  classical
  rw [matterHamiltonian_eq]
  exact hasEigenvalue_bcsHamiltonian_iff (ν := reverseMomentum) (α := fun _ ↦ 1)
    (β := fun k ↦ pairingFun T k.1) (speciesModes_mul_conjTranspose _) (fun _ ↦ rfl)
    (fun k ↦ pairingFun_neg T k.1) reverseMomentum_involutive z

/-- **The parent Hamiltonian has a gap of at least one** on every torus and for every value of the
parameters, `t` in particular. Source: arXiv:1607.08115, line 664. -/
theorem one_le_of_hasEigenvalue_matterHamiltonian (T : Matrix (Fin 5) (Fin 5) ℂ) {z : ℂ}
    (hz : z ≠ 0) (h : (matterHamiltonian L T).HasEigenvalue z) : 1 ≤ z := by
  classical
  rw [matterHamiltonian_eq] at h
  obtain ⟨k, hk⟩ := exists_bcsEnergy_le_of_hasEigenvalue (ν := reverseMomentum) (α := fun _ ↦ 1)
    (β := fun k ↦ pairingFun T k.1) (speciesModes_mul_conjTranspose _)
    (fun _ ↦ rfl) (fun k ↦ pairingFun_neg T k.1) reverseMomentum_involutive hz h
  refine le_trans ?_ hk
  rw [bcsEnergy, norm_one, one_pow, ← Complex.ofReal_one, Complex.real_le_real]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **The state without gauge field is the unique ground state of the parent Hamiltonian**, of
energy zero, on every torus of even side length. Source: arXiv:1607.08115, lines 650–664. -/
theorem matterHamiltonian_legState (hT : IsLegForm T) (h0 : IsMatterForm T) :
    ∃ w, (legState Prod.snd hbip hT).projectedState 1 = prodVec w 1 ∧ w ≠ 0 ∧
      ∀ v, matterHamiltonian L T v = 0 ↔ ∃ z : ℂ, v = z • w := by
  classical
  obtain ⟨S, hS, hS'⟩ := exists_representatives
    (κ := AddChar (ZMod L × ZMod L) ℂ × Fin 2) reverseMomentum_involutive
  have hU := speciesModes_mul_conjTranspose (colourModes L)
  have hβ : ∀ k : AddChar (ZMod L × ZMod L) ℂ × Fin 2, pairingFun T (reverseMomentum k).1 =
      -pairingFun T k.1 := fun k ↦ pairingFun_neg T k.1
  refine ⟨_, legState_projectedState_one hT h0 hS hS', ?_, fun v ↦ ⟨fun hv ↦ ?_, ?_⟩⟩
  · exact bcsState_ne_zero hU reverseMomentum_involutive hS (fun k _ ↦ modeC_one _ k)
      (fun _ _ ↦ Or.inl one_ne_zero) one_ne_zero
  · by_cases hv0 : v = 0
    · exact ⟨0, by rw [hv0, zero_smul]⟩
    rw [matterHamiltonian_eq] at hv
    obtain ⟨z, -, h⟩ := exists_eq_smul_bcsState_of_bcsHamiltonian (ν := reverseMomentum)
      (α := fun _ ↦ 1) (β := fun k ↦ pairingFun T k.1) hU (fun _ ↦ rfl) hβ
      reverseMomentum_involutive (card_addChar_prod (colourModes L)) (fun k h ↦
        one_ne_zero (bcsEnergy_eq_zero_iff.mp h).1) hS hS' hv0 hv
    exact ⟨z, h⟩
  · rintro ⟨z, rfl⟩
    rw [map_smul, matterHamiltonian_eq, bcsHamiltonian_bcsState (ν := reverseMomentum)
      (α := fun _ ↦ 1) (β := fun k ↦ pairingFun T k.1) hU (fun _ ↦ rfl) hβ
      reverseMomentum_involutive hS hS' (modeC_one _), smul_zero]

/-- **The state of the source at `x = z = 0`** is the unique ground state of its parent Hamiltonian.
Source: arXiv:1607.08115, lines 626–664. -/
theorem matterHamiltonian_sourceState (η t : ℂ) :
    ∃ w, (sourceState Prod.snd hbip η t 0 0).projectedState 1 = prodVec w 1 ∧ w ≠ 0 ∧
      ∀ v, matterHamiltonian L (sourceMatrix η t 0 0) v = 0 ↔ ∃ z : ℂ, v = z • w :=
  matterHamiltonian_legState (isLegForm_sourceMatrix η t 0 0) (isMatterForm_sourceMatrix η t)

/-- **The parent Hamiltonian in the modes of definite momentum**: `2H - Σ_k E(k)` has the
coefficients `R₀ = 1 - |g|²` and `Δ₀ = 2g` of the source. Source: arXiv:1607.08115, lines
645–658. -/
theorem two_smul_matterHamiltonian_sub (T : Matrix (Fin 5) (Fin 5) ℂ) :
    (2 : ℂ) • matterHamiltonian L T -
        (∑ k : AddChar (ZMod L × ZMod L) ℂ × Fin 2,
          (bcsEnergy (fun _ ↦ 1) (fun k ↦ pairingFun T k.1) k : ℂ)) • 1 =
      ∑ k : AddChar (ZMod L × ZMod L) ℂ × Fin 2,
        (((1 - ‖pairingFun T k.1‖ ^ 2 : ℝ) : ℂ) •
            (modeCdag (speciesModes (colourModes L)) k * modeC (speciesModes (colourModes L)) k -
              modeC (speciesModes (colourModes L)) (reverseMomentum k) *
                modeCdag (speciesModes (colourModes L)) (reverseMomentum k)) -
          (2 * pairingFun T k.1) • (modeCdag (speciesModes (colourModes L)) k *
            modeCdag (speciesModes (colourModes L)) (reverseMomentum k)) -
          star (2 * pairingFun T k.1) •
            (modeC (speciesModes (colourModes L)) (reverseMomentum k) *
              modeC (speciesModes (colourModes L)) k)) := by
  classical
  rw [matterHamiltonian_eq, two_smul_bcsHamiltonian_sub (ν := reverseMomentum) (α := fun _ ↦ 1)
    (β := fun k ↦ pairingFun T k.1) (speciesModes_mul_conjTranspose _) (fun _ ↦ rfl)
    (fun k ↦ pairingFun_neg T k.1) reverseMomentum_involutive]
  simp only [norm_one, one_pow, star_one, mul_one]

end SU2

end FermionicPEPS

end LGT

end
