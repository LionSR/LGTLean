/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.GaussianU1BCSFunctions
import LGTLean.Realization.FermionGaussian.ParentHamiltonian
import LGTLean.Realization.FermionGaussian.TrigonometricPolynomial

/-!
# The parent Hamiltonian of the staggered `U(1)` state and its gapless points

The staggered state without gauge field is a state of BCS type with the coefficient functions
`α` and `β` of `GaussianU1Momentum`. Its parent Hamiltonian is
`H = Σ_k A†_k A_k`, `A_k = α(k) ψ_k - β(k) ψ†_{-k}`.

* `LGT.FermionicPEPS.StaggeredU1.parentHamiltonian_state` — the state is a ground state, and the
  only one if `E(k) = |α(k)|² + |β(k)|²` has no zeros on the momenta of the torus.
* `LGT.FermionicPEPS.StaggeredU1.hasEigenvalue_parentHamiltonian_iff` — `E` is the dispersion
  relation.
* `LGT.FermionicPEPS.StaggeredU1.parentHamiltonian_eq_sum` — `H` is a sum over the sites of
  nonnegative terms, which act on the sites at most four steps away, on every torus.
* `LGT.FermionicPEPS.StaggeredU1.commute_parentHamiltonian_charge` — `H` conserves the staggered
  charge.

These hold for every matrix `T`. For the three-parameter family of the source with real `y, z`:

* `LGT.FermionicPEPS.StaggeredU1.min_le_bcsAlphaFun` — `α(k) ≥ min(α₀, α_π)`;
* `LGT.FermionicPEPS.StaggeredU1.exists_bcsEnergyFun_eq_zero_iff` — `E` has a zero if and only if
  `α₀ = 0` or `α_π = 0`;
* `LGT.FermionicPEPS.StaggeredU1.gap_parentHamiltonian` — the gap is at least `min(α₀, α_π)²` on
  every torus.

**Corrected (false-source, gapless points):** the source states the criterion for gapless points
also for complex `y, z`, and says that `E` can vanish only at the unpaired momenta. The first claim
fails for `y = 0`, `z = e^{iπ/4}` (`LGT.FermionicPEPS.StaggeredU1.exists_bcsEnergyFun_eq_zero`), the
second already at the real point `y = 1`, `z = 0`, where `E` vanishes on lines
(`LGT.FermionicPEPS.StaggeredU1.bcs_intersectionPoint`). See
`docs/paper-gaps/zbwc15_parent_hamiltonian.tex`.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837 (`Papers/1507.08837/U1PEPS.tex`), lines
709–760, 991–996 and 1035–1080.
-/

open Matrix
open scoped Pointwise ComplexOrder

noncomputable section

namespace LGT

namespace FermionicPEPS

namespace StaggeredU1

open FermionFock

variable {L : ℕ}

/-! ### Reversal of the momentum -/

theorem virtualMomentum_neg (T : Matrix (Fin 5) (Fin 4) ℂ) (χ : AddChar (ZMod L × ZMod L) ℂ) :
    virtualMomentum T (-χ) = -(virtualMomentum T χ)ᵀ := by
  have h : bondMomentum (-χ) = -(bondMomentum χ)ᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bondMomentum]
  rw [virtualMomentum, virtualMomentum, transpose_sub, transpose_mul, transpose_mul,
    transpose_transpose, h, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  abel

/-- `α(-k) = α(k)`. -/
theorem alpha_neg (T : Matrix (Fin 5) (Fin 4) ℂ) (χ : AddChar (ZMod L × ZMod L) ℂ) :
    alpha T (-χ) = alpha T χ := by
  rw [alpha, virtualMomentum_neg, det_neg, det_transpose, Fintype.card_fin, alpha]
  norm_num

/-- `β(-k) = -β(k)`. -/
theorem beta_neg (T : Matrix (Fin 5) (Fin 4) ℂ) (χ : AddChar (ZMod L × ZMod L) ℂ) :
    beta T (-χ) = -beta T χ := by
  have h : (virtualMomentum T (-χ)).adjugate = -((virtualMomentum T χ).adjugate)ᵀ := by
    rw [virtualMomentum_neg, ← neg_one_smul ℂ, adjugate_smul, adjugate_transpose, Fintype.card_fin]
    norm_num
  have h1 : ∀ v : Fin 4 → ℂ, v ⬝ᵥ (virtualMomentum T χ).adjugateᵀ *ᵥ v =
      v ⬝ᵥ (virtualMomentum T χ).adjugate *ᵥ v := fun v ↦ by
    rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
  rw [beta, beta, neg_neg, h, neg_mulVec, dotProduct_neg, neg_neg, h1]

/-! ### The parent Hamiltonian -/

/-- The four shortest translations of the square lattice. -/
def unitSteps (L : ℕ) : Finset (ZMod L × ZMod L) :=
  {(1, 0), (-1, 0), (0, 1), (0, -1)}

theorem isTrigPoly_virtualMomentum (T : Matrix (Fin 5) (Fin 4) ℂ) (i j : Fin 4) :
    IsTrigPoly (unitSteps L) fun χ ↦ virtualMomentum T χ i j := by
  have h : ∀ i j, IsTrigPoly (unitSteps L) fun χ ↦ bondMomentum χ i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      first
      | exact IsTrigPoly.zero
      | exact IsTrigPoly.apply (by simp [unitSteps])
      | exact (IsTrigPoly.apply (by simp [unitSteps])).neg
  simp only [virtualMomentum, Matrix.sub_apply, Matrix.mul_apply]
  exact (IsTrigPoly.sum _ fun k _ ↦
    (IsTrigPoly.sum _ fun l _ ↦ (h l k).const_mul _).mul_const _).sub (h i j)

/-- `α` is a trigonometric polynomial whose frequencies are sums of four unit steps. -/
theorem isTrigPoly_alpha (T : Matrix (Fin 5) (Fin 4) ℂ) :
    IsTrigPoly (4 • unitSteps L) (alpha T) :=
  IsTrigPoly.det (isTrigPoly_virtualMomentum T)

/-- `β` is a trigonometric polynomial whose frequencies are sums of three unit steps. -/
theorem isTrigPoly_beta (T : Matrix (Fin 5) (Fin 4) ℂ) :
    IsTrigPoly (3 • unitSteps L) (beta T) := by
  have h : ∀ i j, IsTrigPoly (3 • unitSteps L) fun χ ↦ (virtualMomentum T χ).adjugate i j :=
    IsTrigPoly.adjugate (isTrigPoly_virtualMomentum T)
  have h1 : beta T = fun χ : AddChar (ZMod L × ZMod L) ℂ ↦
      -∑ i, T 0 i * ∑ j, (virtualMomentum T χ).adjugate i j * T 0 j := by
    funext χ
    rw [← neg_neg χ, beta_neg, beta, neg_neg]
    rfl
  rw [h1]
  exact (IsTrigPoly.sum _ fun i _ ↦
    (IsTrigPoly.sum _ fun j _ ↦ (h i j).mul_const _).const_mul _).neg

variable [NeZero L]

/-- **The parent Hamiltonian** `H = Σ_k A†_k A_k`, `A_k = α(k) ψ_k - β(k) ψ†_{-k}`, of the staggered
state without gauge field, on the Fock space of the matter modes. Source: arXiv:1507.08837, lines
709–760 and 1046–1058. -/
def parentHamiltonian (L : ℕ) [NeZero L] (T : Matrix (Fin 5) (Fin 4) ℂ) :
    Module.End ℂ (Fock (Σ _ : ZMod L × ZMod L, Unit)) :=
  bcsHamiltonian (momentumModes (matterModes L)) (- ·) (alpha T) (beta T)

/-- **The dispersion relation of the parent Hamiltonian** is `E(k) = |α(k)|² + |β(k)|²`: its
eigenvalues are the sums of `E` over sets of momenta. Source: arXiv:1507.08837, Statement
`th:dispersion`, lines 991–996. -/
theorem hasEigenvalue_parentHamiltonian_iff (T : Matrix (Fin 5) (Fin 4) ℂ) (z : ℂ) :
    (parentHamiltonian L T).HasEigenvalue z ↔
      ∃ F : Finset (AddChar (ZMod L × ZMod L) ℂ),
        z = ∑ χ ∈ F, (bcsEnergy (alpha T) (beta T) χ : ℂ) := by
  classical
  exact hasEigenvalue_bcsHamiltonian_iff (momentumModes_mul_conjTranspose _) (alpha_neg T)
    (beta_neg T) neg_involutive z

variable {s : ZMod L × ZMod L → ℤˣ}

/-- **The staggered state is a ground state of the parent Hamiltonian**, of energy zero, and the
only one if `E(k) ≠ 0` for all momenta of the torus. Source: arXiv:1507.08837, line 725 and lines
1064–1080. -/
theorem parentHamiltonian_state (h₁ : ∀ x, s (x + (1, 0)) = -s x)
    (h₂ : ∀ x, s (x + (0, 1)) = -s x) (T : Matrix (Fin 5) (Fin 4) ℂ) :
    ∃ w, (state s T).projectedState 1 = prodVec w 1 ∧ parentHamiltonian L T w = 0 ∧
      ((∀ χ : AddChar (ZMod L × ZMod L) ℂ, bcsEnergy (alpha T) (beta T) χ ≠ 0) →
        w ≠ 0 ∧ ∀ v, parentHamiltonian L T v = 0 → ∃ z : ℂ, v = z • w) := by
  classical
  obtain ⟨Q, hQ, hQ'⟩ :=
    exists_representatives (κ := AddChar (ZMod L × ZMod L) ℂ) (ν := (- ·)) neg_involutive
  have hU := momentumModes_mul_conjTranspose (matterModes L)
  refine ⟨_, projectedState_eq_bcsState h₁ h₂ T hQ hQ', ?_, fun hE ↦ ?_⟩
  · rw [map_smul, parentHamiltonian, bcsHamiltonian_bcsState hU (alpha_neg T) (beta_neg T)
      neg_involutive hQ hQ' (modeC_one _), smul_zero]
  have hz : ∏ χ : AddChar (ZMod L × ZMod L) ℂ with -χ = χ, alphaUnpaired T χ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun χ hχ h ↦ hE χ (bcsEnergy_eq_zero_iff.mpr ⟨?_, ?_⟩)
    · rw [← alphaUnpaired_sq T (Finset.mem_filter.mp hχ).2, h, zero_pow two_ne_zero]
    · have h3 := beta_neg T χ
      rw [(Finset.mem_filter.mp hχ).2] at h3
      exact self_eq_neg.mp h3
  have hw := bcsState_ne_zero (α := alpha T) (β := beta T) hU neg_involutive hQ
    (fun k _ ↦ modeC_one _ k) (fun χ _ ↦ by
      by_contra h
      push Not at h
      exact hE χ (bcsEnergy_eq_zero_iff.mpr h)) one_ne_zero
  have hc : Fintype.card (AddChar (ZMod L × ZMod L) ℂ) =
      Fintype.card (Σ _ : ZMod L × ZMod L, Unit) :=
    AddChar.card_eq.trans (Fintype.card_congr ((Equiv.prodPUnit _).symm.trans (matterModes L)))
  refine ⟨smul_ne_zero hz hw, fun v hv ↦ ?_⟩
  by_cases hv0 : v = 0
  · exact ⟨0, by rw [hv0, zero_smul]⟩
  obtain ⟨z, -, h⟩ := exists_eq_smul_bcsState_of_bcsHamiltonian hU (alpha_neg T) (beta_neg T)
    neg_involutive hc hE hQ hQ' hv0 hv
  exact ⟨z * (∏ χ : AddChar (ZMod L × ZMod L) ℂ with -χ = χ, alphaUnpaired T χ)⁻¹, by
    rw [smul_smul, inv_mul_cancel_right₀ hz, h]⟩

/-- **The parent Hamiltonian has finite range and conserves the staggered charge.** It is a sum over
the sites `x` of nonnegative terms `A†_x A_x`, where `A_x` is a combination of the operators
`c_{x-y}` for sums `y` of four unit steps and `c†_{x-y}` for sums `y` of three unit steps. The range
does not depend on the size of the torus. In particular `H` commutes with the global transformations
`c_x ↦ g^{s(x)} c_x`. Source: arXiv:1507.08837, lines 726–754. -/
theorem parentHamiltonian_eq_sum (T : Matrix (Fin 5) (Fin 4) ℂ) :
    ∃ a b : ZMod L × ZMod L → ℂ,
      (∀ y, a y ≠ 0 → y ∈ 4 • unitSteps L) ∧ (∀ y, b y ≠ 0 → y ∈ 3 • unitSteps L) ∧
        parentHamiltonian L T =
          ∑ x, siteCdag (matterModes L) a b x * siteC (matterModes L) a b x := by
  obtain ⟨a, ha, ha'⟩ := (isTrigPoly_alpha (L := L) T).exists_coeff
  obtain ⟨b, hb, hb'⟩ := (isTrigPoly_beta (L := L) T).exists_coeff
  exact ⟨a, b, ha, hb, bcsHamiltonian_eq_sum_site _ ha' hb'⟩

omit [NeZero L] in
/-- The staggering sign after `n` unit steps. -/
theorem sign_sub_of_mem_nsmul (h₁ : ∀ x, s (x + (1, 0)) = -s x) (h₂ : ∀ x, s (x + (0, 1)) = -s x)
    (n : ℕ) : ∀ {y}, y ∈ n • unitSteps L → ∀ x, s (x - y) = (-1) ^ n * s x := by
  have h3 : ∀ {v : ZMod L × ZMod L}, (∀ x, s (x + v) = -s x) → ∀ x, s (x - v) = -s x :=
    fun {v} h x ↦ by
      have h4 := h (x - v)
      rw [sub_add_cancel] at h4
      rw [h4, neg_neg]
  have h4 : ∀ y ∈ unitSteps L, ∀ x, s (x - y) = -s x := fun y hy x ↦ by
    simp only [unitSteps, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact h3 h₁ x
    · rw [← h₁ x, sub_eq_add_neg, Prod.neg_mk, neg_neg, neg_zero]
    · exact h3 h₂ x
    · rw [← h₂ x, sub_eq_add_neg, Prod.neg_mk, neg_neg, neg_zero]
  induction n with
  | zero =>
    intro y hy x
    rw [zero_nsmul, Finset.mem_zero] at hy
    rw [hy, sub_zero, pow_zero, one_mul]
  | succ n ih =>
    intro y hy x
    rw [succ_nsmul] at hy
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hy
    rw [← sub_sub, h4 v hv, ih hu, pow_succ, mul_neg_one, neg_mul]

/-- **The parent Hamiltonian conserves the staggered charge** `Σ_x s(x) ψ†_x ψ_x`. Source:
arXiv:1507.08837, lines 750–754. -/
theorem commute_parentHamiltonian_charge (h₁ : ∀ x, s (x + (1, 0)) = -s x)
    (h₂ : ∀ x, s (x + (0, 1)) = -s x) (T : Matrix (Fin 5) (Fin 4) ℂ) (g : Circle) :
    Commute (parentHamiltonian L T)
      (secondQ (diagonal fun i ↦ ((g ^ ((s i.1 : ℤˣ) : ℤ) : Circle) : ℂ))) := by
  obtain ⟨a, ha, ha'⟩ := (isTrigPoly_alpha (L := L) T).exists_coeff
  obtain ⟨b, hb, hb'⟩ := (isTrigPoly_beta (L := L) T).exists_coeff
  have hc : ∀ z : Circle, star (z : ℂ) * z = 1 := fun z ↦ by
    rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe, Complex.ofReal_one, one_pow]
  refine commute_bcsHamiltonian_secondQ (matterModes L) ha' hb'
    (d := fun x ↦ ((g ^ ((s x : ℤˣ) : ℤ) : Circle) : ℂ))
    (φ := fun x ↦ ((g ^ ((s x : ℤˣ) : ℤ) : Circle) : ℂ)) (fun x ↦ hc _) (fun x ↦ hc _)
    (fun x y hy ↦ ?_) fun x y hy ↦ ?_
  · have h := sign_sub_of_mem_nsmul h₁ h₂ 4 (ha y hy) x
    rw [Even.neg_one_pow (by decide), one_mul] at h
    simp only [h]
  · have h := sign_sub_of_mem_nsmul h₁ h₂ 3 (hb y hy) x
    rw [Odd.neg_one_pow (by decide), neg_one_mul] at h
    simp only [h, Units.val_neg, _root_.zpow_neg, Complex.star_def, ← Circle.coe_inv_eq_conj,
      inv_inv]

/-! ### Zeros of the dispersion relation -/

/-- **The dispersion relation `E(k) = |α(k)|² + |β(k)|²`** of the printed functions. Source:
arXiv:1507.08837, Statement `th:dispersion`, lines 991–996. -/
def bcsEnergyFun (t y z kx ky : ℂ) : ℝ :=
  ‖bcsAlphaFun y z kx ky‖ ^ 2 + ‖bcsBetaFun t y z kx ky‖ ^ 2

theorem bcsEnergyFun_eq_zero_iff {t y z kx ky : ℂ} :
    bcsEnergyFun t y z kx ky = 0 ↔ bcsAlphaFun y z kx ky = 0 ∧ bcsBetaFun t y z kx ky = 0 := by
  rw [bcsEnergyFun, add_eq_zero_iff_of_nonneg (by positivity) (by positivity)]
  simp

omit [NeZero L] in
theorem bcsEnergy_translationForm {χ : AddChar (ZMod L × ZMod L) ℂ} {kx ky : ℂ}
    (hx : χ (1, 0) = Complex.exp (kx * Complex.I)) (hy : χ (0, 1) = Complex.exp (ky * Complex.I))
    (t y z : ℂ) :
    bcsEnergy (alpha (U1.translationForm (Complex.exp (Real.pi / 4 * Complex.I)) t y z))
        (beta (U1.translationForm (Complex.exp (Real.pi / 4 * Complex.I)) t y z)) χ =
      bcsEnergyFun t y z kx ky := by
  rw [bcsEnergy, alpha_translationForm hx hy, beta_translationForm hx hy, bcsEnergyFun]

/-- **The values `α₀` and `α_π`** at the unpaired momenta. Source: arXiv:1507.08837, `alphagpls1`,
lines 1039–1045. -/
theorem bcsAlphaFun_unpaired (y z : ℂ) :
    bcsAlphaFun y z 0 0 = (1 - (y + z) ^ 2) ^ 2 * (1 - (y - z) ^ 2) ^ 2 ∧
      bcsAlphaFun y z Real.pi 0 = (1 - y ^ 2 + z ^ 2) ^ 4 := by
  rw [bcsAlphaFun_eq, bcsAlphaFun_eq, Complex.cos_zero, Complex.cos_pi]
  constructor <;> ring

/-- The inequality behind `min_le_bcsAlphaFun`: `α` is a product of two convex combinations of
`p², q², r²`, with the weights of `p²` and `q²` exchanged. -/
private theorem min_le_mul (p q r a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    min ((p * q) ^ 2) (r ^ 4) ≤
      ((1 + a) * (1 + b) / 4 * p ^ 2 + (1 - a) * (1 - b) / 4 * q ^ 2 + (1 - a * b) / 2 * r ^ 2) *
        ((1 - a) * (1 - b) / 4 * p ^ 2 + (1 + a) * (1 + b) / 4 * q ^ 2 +
          (1 - a * b) / 2 * r ^ 2) := by
  obtain ⟨ha1, ha2⟩ := abs_le.mp ha
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  have h1 : 0 ≤ (1 + a) * (1 + b) / 4 :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have h2 : 0 ≤ (1 - a) * (1 - b) / 4 :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have h3 : 0 ≤ (1 - a * b) / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha2) (by linarith : (0 : ℝ) ≤ 1 + b),
      mul_nonneg (sub_nonneg.mpr hb2) (by linarith : (0 : ℝ) ≤ 1 + a)]
  have h4 : (1 - a * b) / 2 = 1 - (1 + a) * (1 + b) / 4 - (1 - a) * (1 - b) / 4 := by ring
  generalize (1 + a) * (1 + b) / 4 = u at *
  generalize (1 - a) * (1 - b) / 4 = v at *
  generalize (1 - a * b) / 2 = c at *
  set m := min |p * q| (r ^ 2) with hm
  have hm0 : 0 ≤ m := le_min (abs_nonneg _) (sq_nonneg _)
  have h5 : min ((p * q) ^ 2) (r ^ 4) ≤ m ^ 2 := by
    rcases min_choice |p * q| (r ^ 2) with h | h
    · rw [hm, h, sq_abs]
      exact min_le_left _ _
    · rw [hm, h]
      exact (min_le_right _ _).trans_eq (by ring)
  have h6 : m ≤ (u + v) * |p * q| + c * r ^ 2 := by
    have h7 := mul_le_mul_of_nonneg_left (min_le_left |p * q| (r ^ 2)) (add_nonneg h1 h2)
    have h8 := mul_le_mul_of_nonneg_left (min_le_right |p * q| (r ^ 2)) h3
    rw [← hm] at h7 h8
    have h9 : m = (u + v) * m + c * m := by rw [h4]; ring
    linarith
  have h7 := pow_le_pow_left₀ hm0 h6 2
  refine h5.trans (h7.trans ?_)
  rw [abs_mul, ← sub_nonneg, ← sq_abs p, ← sq_abs q]
  have h8 : 0 ≤ u * v * (|p| ^ 2 - |q| ^ 2) ^ 2 + c * r ^ 2 * (u + v) * (|p| - |q|) ^ 2 := by
    positivity
  exact h8.trans_eq (by ring)

/-- **For real `y, z` the function `α` is real, nonnegative, and has its minimum at one of the
unpaired momenta**: `α(k) ≥ min(α₀, α_π)`. Source: arXiv:1507.08837, lines 1037–1046. -/
theorem min_le_bcsAlphaFun (y z kx ky : ℝ) :
    ∃ r : ℝ, bcsAlphaFun y z kx ky = r ∧
      min ((1 - (y + z) ^ 2) ^ 2 * (1 - (y - z) ^ 2) ^ 2) ((1 - y ^ 2 + z ^ 2) ^ 4) ≤ r := by
  refine ⟨_, ?_, (Eq.le ?_).trans (min_le_mul ((1 + y) ^ 2 - z ^ 2) ((1 - y) ^ 2 - z ^ 2)
    (1 - y ^ 2 + z ^ 2) (Real.cos kx) (Real.cos ky) (Real.abs_cos_le_one _)
      (Real.abs_cos_le_one _))⟩
  · rw [bcsAlphaFun_eq, ← Complex.ofReal_cos, ← Complex.ofReal_cos]
    push_cast
    ring
  · congr 1
    ring

/-- **The gapless points for real parameters**: `E(k) = 0` for some momentum if and only if
`α₀ = 0` or `α_π = 0`, that is, on the four lines `z = ±1 ± y` and on the hyperbola `y² - z² = 1`.
Source: arXiv:1507.08837, lines 1064–1074. For complex `y, z` this is false
(`exists_bcsEnergyFun_eq_zero`). -/
theorem exists_bcsEnergyFun_eq_zero_iff (t : ℂ) (y z : ℝ) :
    (∃ kx ky : ℝ, bcsEnergyFun t y z kx ky = 0) ↔
      (1 - (y + z) ^ 2) * (1 - (y - z) ^ 2) = 0 ∨ y ^ 2 - z ^ 2 = 1 := by
  constructor
  · rintro ⟨kx, ky, h⟩
    obtain ⟨r, h1, h2⟩ := min_le_bcsAlphaFun y z kx ky
    rw [(bcsEnergyFun_eq_zero_iff.mp h).1, eq_comm, Complex.ofReal_eq_zero] at h1
    rw [h1, ← mul_pow] at h2
    rcases min_le_iff.mp h2 with h3 | h3
    · exact Or.inl (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h3 (sq_nonneg _)))
    · have h4 := pow_eq_zero_iff four_ne_zero |>.mp
        (le_antisymm h3 (Even.pow_nonneg (by decide) _))
      exact Or.inr (by linarith)
  · rintro (h | h)
    · refine ⟨0, 0, bcsEnergyFun_eq_zero_iff.mpr ⟨?_, ?_⟩⟩
      · rw [Complex.ofReal_zero, (bcsAlphaFun_unpaired _ _).1, ← mul_pow]
        have h1 : (((1 - (y + z) ^ 2) * (1 - (y - z) ^ 2) : ℝ) : ℂ) = 0 := by
          rw [h, Complex.ofReal_zero]
        push_cast at h1
        rw [h1, zero_pow two_ne_zero]
      · rw [bcsBetaFun_eq, Complex.ofReal_zero, Complex.sin_zero]
        ring
    · refine ⟨Real.pi, 0, bcsEnergyFun_eq_zero_iff.mpr ⟨?_, ?_⟩⟩
      · rw [Complex.ofReal_zero, (bcsAlphaFun_unpaired _ _).2]
        have h1 : ((1 - y ^ 2 + z ^ 2 : ℝ) : ℂ) = 0 := by
          rw [Complex.ofReal_eq_zero]
          linarith
        push_cast at h1
        rw [h1, zero_pow four_ne_zero]
      · rw [bcsBetaFun_eq, Complex.ofReal_zero, Complex.sin_zero, Complex.sin_pi]
        ring

/-- **The gap for real parameters, uniformly in the size of the torus**: every nonzero eigenvalue of
the parent Hamiltonian is at least `min(α₀, α_π)²`. Source: arXiv:1507.08837, lines 1064–1090. -/
theorem gap_parentHamiltonian (t : ℂ) (y z : ℝ) {E : ℂ} (hE : E ≠ 0)
    (h : (parentHamiltonian L
      (U1.translationForm (Complex.exp (Real.pi / 4 * Complex.I)) t y z)).HasEigenvalue E) :
    ((min ((1 - (y + z) ^ 2) ^ 2 * (1 - (y - z) ^ 2) ^ 2) ((1 - y ^ 2 + z ^ 2) ^ 4) ^ 2 : ℝ) : ℂ) ≤
      E := by
  classical
  obtain ⟨χ, hχ⟩ := exists_bcsEnergy_le_of_hasEigenvalue (momentumModes_mul_conjTranspose _)
    (alpha_neg _) (beta_neg _) neg_involutive hE h
  obtain ⟨kx, ky, hx, hy⟩ := exists_momentum χ
  refine le_trans ?_ hχ
  rw [bcsEnergy_translationForm hx hy]
  obtain ⟨r, h1, h2⟩ := min_le_bcsAlphaFun y z kx ky
  have h0 : 0 ≤ min ((1 - (y + z) ^ 2) ^ 2 * (1 - (y - z) ^ 2) ^ 2) ((1 - y ^ 2 + z ^ 2) ^ 4) :=
    le_min (by positivity) (Even.pow_nonneg (by decide) _)
  refine Complex.real_le_real.mpr ((pow_le_pow_left₀ h0 h2 2).trans ?_)
  rw [bcsEnergyFun, h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact le_add_of_nonneg_right (by positivity)

/-- **The intersection point `y = 1`, `z = 0`**: `α = 16 sin²k_x sin²k_y` and
`β = 16t² sin k_x sin k_y (sin k_y - i sin k_x)`, so `E` vanishes on the lines `sin k_x = 0` and
`sin k_y = 0`, and not only at the unpaired momenta. Source: arXiv:1507.08837, lines 1251–1259. -/
theorem bcs_intersectionPoint (t kx ky : ℂ) :
    bcsAlphaFun 1 0 kx ky = 16 * Complex.sin kx ^ 2 * Complex.sin ky ^ 2 ∧
      bcsBetaFun t 1 0 kx ky = 16 * t ^ 2 * Complex.sin kx * Complex.sin ky *
        (Complex.sin ky - Complex.I * Complex.sin kx) := by
  constructor
  · rw [bcsAlphaFun_eq, Complex.sin_sq, Complex.sin_sq]
    ring
  · rw [bcsBetaFun_eq, betaFactor, betaFactor, coeffB₁]
    have h1 := Complex.sin_sq kx
    have h2 := Complex.sin_sq ky
    linear_combination (-16 * t ^ 2 * Complex.sin kx) * h2 +
      (16 * t ^ 2 * Complex.I * Complex.sin ky) * h1

/-- **For complex parameters the gap can close at a paired momentum only**: for `y = 0` and
`z = e^{iπ/4}` the values `α₀` and `α_π` are not zero, and `E(π/2, π/2) = 0`. This refutes the claim
of arXiv:1507.08837, lines 1068–1074, for complex `y, z`. -/
theorem exists_bcsEnergyFun_eq_zero (t : ℂ) :
    bcsAlphaFun 0 (Complex.exp (Real.pi / 4 * Complex.I)) 0 0 ≠ 0 ∧
      bcsAlphaFun 0 (Complex.exp (Real.pi / 4 * Complex.I)) Real.pi 0 ≠ 0 ∧
        bcsEnergyFun t 0 (Complex.exp (Real.pi / 4 * Complex.I)) (Real.pi / 2) (Real.pi / 2) =
          0 := by
  set z := Complex.exp (Real.pi / 4 * Complex.I) with hz
  have h : z ^ 4 = -1 := exp_quarter_pow_four
  have h1 : 1 - z ^ 2 ≠ 0 := fun h0 ↦ by
    have h2 : (1 : ℂ) = -1 := by linear_combination h + (1 + z ^ 2) * h0
    norm_num at h2
  have h1' : 1 + z ^ 2 ≠ 0 := fun h0 ↦ by
    have h2 : (1 : ℂ) = -1 := by linear_combination h + (1 - z ^ 2) * h0
    norm_num at h2
  refine ⟨?_, ?_, bcsEnergyFun_eq_zero_iff.mpr ⟨?_, ?_⟩⟩
  · rw [(bcsAlphaFun_unpaired _ _).1, zero_add, zero_sub, neg_sq]
    exact mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h1)
  · rw [(bcsAlphaFun_unpaired _ _).2, zero_pow two_ne_zero, sub_zero]
    exact pow_ne_zero _ h1'
  · rw [bcsAlphaFun_eq, Complex.cos_pi_div_two]
    linear_combination (z ^ 4 + 1) * h
  · rw [bcsBetaFun_eq, betaFactor, coeffB₁, Complex.cos_pi_div_two]
    linear_combination (2 * t ^ 2 * (Complex.sin (Real.pi / 2) -
      Complex.I * Complex.sin (Real.pi / 2)) * (1 + z ^ 2)) * h

end StaggeredU1

end FermionicPEPS

end LGT
