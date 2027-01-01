/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDStateEnergy

/-!
# The equations of motion of the periodic Gaussian states

The time-dependent variational principle for the periodic Gaussian states of compact QED on the
`L × L` torus. Let `𝒦` contain one momentum of each class `{k, -k}`, `k ≠ 0`. The derivative of the
state along a curve of parameters is `Σ_{k ∈ 𝒦} (γ̇_k^R + iγ̇_k^I) ∂Φ/∂γ_k^R`
(`LGT.CompactQED.hasDerivAt_gaussianState`), and it is the projection of `-iHΦ` on the tangent
space, modulo the state, if and only if

`i(γ̇_k^R + iγ̇_k^I) = ½ Σ_{k' ∈ 𝒦} (G⁻¹)_{kk'} (∂E/∂γ_{k'}^R + i ∂E/∂γ_{k'}^I)`,

the equations of motion of the source (`LGT.CompactQED.isRealTimeVelocity_iff_equationsOfMotion`),
with the Gram matrix `G` of `LGT.CompactQED.gram_eq` and the gradients of
`LGTLean/Examples/CompactQEDGradient.lean`. The variational energy is constant along the solutions
(`LGT.CompactQED.varEnergy_eq_of_equationsOfMotion`). Existence and uniqueness of solutions are in
`LGTLean/Examples/CompactQEDFlow.lean`.

Source: Bender, Emonts, Zohar and Cirac, arXiv:2006.10038v2, lines 486–500.
-/

open Finset Complex LGT.SquareTorus LGT.ConstrainedTheta ManyBody ManyBody.ExpFamily Matrix
open scoped Real ComplexConjugate InnerProductSpace lp

noncomputable section

namespace LGT

namespace CompactQED

variable {L : ℕ} [NeZero L] {ι : Type*} [Fintype ι]

/-- A sum of an even function over the momenta is a sum over the representatives. -/
theorem IsHalfSystem.sum_eq {M : Type*} [AddCommGroup M] [Module ℂ M] {ρ : ι → Momentum L}
    (hρ : IsHalfSystem ρ) {F : Momentum L → M} (hF : ∀ k, F k.neg = F k) :
    ∑ k, F k = ∑ i, (mult (ρ i : ZMod L × ZMod L) : ℂ) • F (ρ i) := by
  classical
  have h1 : ∀ k, F k = ∑ i, if k = ρ i ∨ k = (ρ i).neg then F k else 0 := fun k ↦ by
    obtain ⟨i, hi, hu⟩ := hρ k
    rw [sum_eq_single i, ite_eq_left hi]
    · exact fun j _ hj ↦ ite_eq_right fun h ↦ hj (hu j h)
    · exact fun h ↦ absurd (mem_univ i) h
  rw [sum_congr rfl fun k _ ↦ h1 k, sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  have h2 := sum_bump (F := fun _ ↦ (1 : ℂ)) (ρ i).property rfl
  rw [← sum_modes] at h2
  simp only [mul_one] at h2
  rw [← h2, sum_smul]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [bump]
  by_cases h : k = ρ i ∨ k = (ρ i).neg
  · have h3 : (k : ZMod L × ZMod L) = ρ i ∨ (k : ZMod L × ZMod L) = -ρ i :=
      h.imp (congrArg Subtype.val) (congrArg Subtype.val)
    rw [ite_eq_left h, ite_eq_left h3, ofReal_one, one_smul]
    rcases h with h | h
    · rw [h]
    · rw [h, hF]
  · have h3 : ¬((k : ZMod L × ZMod L) = ρ i ∨ (k : ZMod L × ZMod L) = -ρ i) := fun e ↦
      h (e.imp Subtype.ext Subtype.ext)
    rw [ite_eq_right h, ite_eq_right h3, ofReal_zero, zero_smul]

section Curve

variable {g h : ℝ → ZMod L × ZMod L → ℝ} {g' h' : ZMod L × ZMod L → ℝ} {t : ℝ}

/-- **The derivative of the state along a curve of parameters** is the combination
`Σ_{k ∈ 𝒦} (γ̇_k^R + iγ̇_k^I) ∂Φ/∂γ_k^R` of the tangent vectors. -/
theorem hasDerivAt_gaussianState (hg : ∀ k, g t (-k) = g t k) (hh : ∀ k, h t (-k) = h t k)
    (h0 : ∀ k ≠ 0, 0 < g t k) (hg' : ∀ k ≠ 0, g' (-k) = g' k)
    (hh' : ∀ k ≠ 0, h' (-k) = h' k)
    (hdg : ∀ k ≠ 0, HasDerivAt (fun s ↦ g s k) (g' k) t)
    (hdh : ∀ k ≠ 0, HasDerivAt (fun s ↦ h s k) (h' k) t) (ε : ZMod L × ZMod L → ℝ)
    {ρ : ι → Momentum L} (hρ : IsHalfSystem ρ) :
    HasDerivAt (fun s ↦ gaussianState (g s) (h s) ε)
      (∑ i, (g' (ρ i) + I * h' (ρ i) : ℂ) • tangentVec (g t) (h t) ε (ρ i)) t := by
  refine (hasDerivAt_stateVec h0 hdg hdh ε (heightPoly_one ε)).congr_deriv ?_
  rw [hρ.sum_eq fun k ↦ ?_]
  · refine sum_congr rfl fun i _ ↦ ?_
    simp only [one_mul]
    rw [tangentVec, smul_smul, smul_smul]
    congr 1
    ring
  · have h1 : ((k.neg : Momentum L) : ZMod L × ZMod L) = -k := rfl
    have h2 : (fun q ↦ (1 : ℂ) * heightWeight ε k.neg q) = fun q ↦ (1 : ℂ) * heightWeight ε k q :=
      funext fun q ↦ by rw [heightWeight_neg]
    rw [h2, h1]
    simp only [zParam, hg, hh, hg' k k.property, hh' k k.property]

/-- The image of the state under the Hamiltonian is continuous along a differentiable curve. -/
theorem continuousAt_hamiltonianL2 (h0 : ∀ s, ∀ k ≠ 0, 0 < g s k)
    (hdg : ∀ k ≠ 0, HasDerivAt (fun s ↦ g s k) (g' k) t)
    (hdh : ∀ k ≠ 0, HasDerivAt (fun s ↦ h s k) (h' k) t) (e EC : ℝ) (ε : ZMod L × ZMod L → ℝ) :
    ContinuousAt (fun s ↦ hamiltonianL2 e EC ε (gaussianElt e EC (g s) (h s) ε (h0 s))) t := by
  simp only [hamiltonianL2_gaussianElt]
  exact (hasDerivAt_stateVec (h0 t) hdg hdh ε (heightPoly_electricEnergy e EC ε)).continuousAt.add
    ((extendL2 (heightBasis L) (∑ p, magneticTerm e p)).continuous.continuousAt.comp
      (hasDerivAt_stateVec (h0 t) hdg hdh ε (heightPoly_one ε)).continuousAt)

end Curve

variable {g h : ZMod L × ZMod L → ℝ}

/-- The printed derivative of the variational energy in `γ_k^R`. -/
def gradRe (e : ℝ) (g h ε : ZMod L × ZMod L → ℝ) (k : ZMod L × ZMod L) : ℂ :=
  electricGradRe e g h ε k + magneticGradRe e g h ε k

/-- The printed derivative of the variational energy in `γ_k^I`. -/
def gradIm (e : ℝ) (g h ε : ZMod L × ZMod L → ℝ) (k : ZMod L × ZMod L) : ℂ :=
  electricGradIm e g h ε k + magneticGradIm e g h ε k

omit [NeZero L] in
theorem bump_neg (k l : ZMod L × ZMod L) : bump k (-l) = bump k l := by
  have h1 : (-l = k ∨ -l = -k) ↔ (l = k ∨ l = -k) := by
    rw [neg_inj, neg_eq_iff_eq_neg, or_comm]
  rw [bump, bump]
  simp only [h1]

omit [Fintype ι] in
theorem IsHalfSystem.bump_eq [DecidableEq ι] {ρ : ι → Momentum L} (hρ : IsHalfSystem ρ) (i j : ι) :
    bump (ρ i : ZMod L × ZMod L) (ρ j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · rw [ite_eq_left h, bump, ite_eq_left (.inl (by rw [h]))]
  · rw [ite_eq_right h, bump, ite_eq_right]
    exact fun e ↦ h ((hρ (ρ j)).unique (e.imp Subtype.ext Subtype.ext) (.inl rfl))

omit [Fintype ι] in
/-- The derivative of the energy along a curve in the direction of one representative, computed in
two ways. -/
theorem re_energyGradient [Finite ι] {G H : ℝ → ZMod L × ZMod L → ℝ} (hG : ∀ s k, G s (-k) = G s k)
    (hH : ∀ s k, H s (-k) = H s k) (hG0 : ∀ s, ∀ k ≠ 0, 0 < G s k) (eg : G 0 = g) (eh : H 0 = h)
    (h0 : ∀ k ≠ 0, 0 < g k) {ρ : ι → Momentum L} (hρ : IsHalfSystem ρ) (i : ι) (α β : ℝ)
    (hdG : ∀ k ≠ 0, HasDerivAt (fun s ↦ G s k) (α * bump (ρ i) k) 0)
    (hdH : ∀ k ≠ 0, HasDerivAt (fun s ↦ H s k) (β * bump (ρ i) k) 0) (e EC : ℝ)
    (ε : ZMod L × ZMod L → ℝ) :
    ((2 * (conj (α + I * β : ℂ) * energyGradient (hamiltonianL2 e EC ε) (gaussianElt e EC g h ε h0)
        (fun i ↦ tangentVec g h ε (ρ i)) i).re : ℝ) : ℂ) =
      α * gradRe e g h ε (ρ i) + β * gradIm e g h ε (ρ i) := by
  classical
  have := Fintype.ofFinite ι
  subst eg eh
  have hs := hasDerivAt_gaussianState (hG 0) (hH 0) h0 (fun k _ ↦ by rw [bump_neg])
    (fun k _ ↦ by rw [bump_neg]) hdG hdH ε hρ
  have h1 : ∑ j, ((α * bump (ρ i).val (ρ j).val : ℝ) + I * (β * bump (ρ i).val (ρ j).val : ℝ) : ℂ) •
      tangentVec (G 0) (H 0) ε (ρ j) = (α + I * β : ℂ) • tangentVec (G 0) (H 0) ε (ρ i) := by
    rw [sum_eq_single i]
    · rw [hρ.bump_eq, ite_eq_left rfl, mul_one, mul_one]
    · intro j _ hj
      rw [hρ.bump_eq, ite_eq_right (Ne.symm hj), mul_zero, mul_zero, ofReal_zero, mul_zero,
        add_zero, zero_smul]
    · exact fun h ↦ absurd (mem_univ i) h
  rw [h1] at hs
  have h2 := (hasDerivAt_energy_add_smul (isFormalAdjoint_hamiltonianL2 e EC ε)
    (ψ := fun s ↦ gaussianElt e EC (G s) (H s) ε (hG0 s))
    (v := fun i ↦ tangentVec (G 0) (H 0) ε (ρ i)) (k := i) hs
    (continuousAt_hamiltonianL2 hG0 hdG hdH e EC ε)
    (gaussianState_ne_zero (hG 0) (hH 0) h0 ε)).ofReal_comp
  simp only [energy_gaussianElt (hG _) (hH _) (hG0 _)] at h2
  have h3 := hasDerivAt_varEnergy (hG 0) (hH 0) h0 hdG hdH e EC ε
  refine (h2.unique h3).trans ?_
  have h4 := sum_bump_mul_div (ρ i).property (F := fun l ↦
    (α * gradRe e (G 0) (H 0) ε l + β * gradIm e (G 0) (H 0) ε l : ℂ)) (by
      simp only [gradRe, gradIm, electricGradRe_neg (hG 0) (hH 0), electricGradIm_neg (hG 0) (hH 0),
        magneticGradRe_neg (hG 0) (hH 0), magneticGradIm_neg (hG 0) (hH 0)])
  refine Eq.trans (sum_congr rfl fun l _ ↦ ?_) h4
  rw [gradRe, gradIm]
  push_cast
  ring

section Gradient

variable (hg : ∀ k, g (-k) = g k) (hh : ∀ k, h (-k) = h k) (h0 : ∀ k ≠ 0, 0 < g k)
include hg hh

omit [Fintype ι] in
/-- **The gradient of the energy functional** `⟨ℙ ∂Φ/∂γ_k^R, HΦ⟩/⟨Φ, Φ⟩` is one half of
`∂E/∂γ_k^R + i ∂E/∂γ_k^I`, with the printed partial derivatives. -/
theorem energyGradient_eq [Finite ι] (e EC : ℝ) (ε : ZMod L × ZMod L → ℝ) {ρ : ι → Momentum L}
    (hρ : IsHalfSystem ρ) :
    energyGradient (hamiltonianL2 e EC ε) (gaussianElt e EC g h ε h0)
        (fun i ↦ tangentVec g h ε (ρ i)) =
      fun i ↦ 1 / 2 * (gradRe e g h ε (ρ i) + I * gradIm e g h ε (ρ i)) := by
  funext i
  have h1 := re_energyGradient (g := g) (h := h)
    (G := fun s l ↦ g l * Real.exp (s * (bump (ρ i) l / g l)))
    (H := fun _ ↦ h) (fun s k ↦ by simp only [hg, bump_neg]) (fun _ ↦ hh)
    (fun s k hk ↦ mul_pos (h0 k hk) (Real.exp_pos _)) (by simp) rfl h0 hρ i 1 0
    (fun k hk ↦ by
      have h2 := (((hasDerivAt_id (0 : ℝ)).mul_const (bump (ρ i) k / g k)).exp).const_mul (g k)
      refine h2.congr_deriv ?_
      have := (h0 k hk).ne'
      simp only [id_eq, zero_mul, Real.exp_zero, one_mul]
      field_simp)
    (fun k _ ↦ by simpa using hasDerivAt_const (0 : ℝ) (h k)) e EC ε
  have h2 := re_energyGradient (g := g) (h := h) (G := fun _ ↦ g)
    (H := fun s ↦ h + s • bump (ρ i)) (fun _ ↦ hg)
    (fun s k ↦ by simp only [Pi.add_apply, Pi.smul_apply, hh, bump_neg]) (fun _ ↦ h0) rfl
    (by simp only [zero_smul, add_zero]) h0 hρ i 0 1
    (fun k _ ↦ by simpa using hasDerivAt_const (0 : ℝ) (g k))
    (fun k _ ↦ by
      rw [one_mul]
      exact hasDerivAt_add_mul_bump h (ρ i) k) e EC ε
  generalize energyGradient (hamiltonianL2 e EC ε) (gaussianElt e EC g h ε h0)
    (fun i ↦ tangentVec g h ε (ρ i)) i = z at h1 h2 ⊢
  simp only [ofReal_one, ofReal_zero, mul_zero, add_zero, map_one, one_mul, zero_mul, mul_one,
    zero_add, conj_I] at h1 h2
  rw [← h1, ← h2]
  apply Complex.ext <;> simp

end Gradient

/-! ### The equations of motion -/

/-- **The equations of motion of the source**,
`i(γ̇_k^R + iγ̇_k^I) = ½ Σ_{k' ∈ 𝒦} (G⁻¹)_{kk'} (∂E/∂γ_{k'}^R + i ∂E/∂γ_{k'}^I)`, `k ∈ 𝒦`, with the
printed gradients. Source: arXiv:2006.10038v2, lines 497–500. -/
def EquationsOfMotion [DecidableEq ι] (e : ℝ) (ε : ZMod L × ZMod L → ℝ) (ρ : ι → Momentum L)
    (g h g' h' : ZMod L × ZMod L → ℝ) : Prop :=
  ∀ i, I * (g' (ρ i) + I * h' (ρ i)) = 1 / 2 * ∑ j,
    (of fun i j ↦ gram g h ε (ρ i) (ρ j))⁻¹ i j *
      (gradRe e g h ε (ρ j) + I * gradIm e g h ε (ρ j))

/-- **The time-dependent variational principle for the periodic Gaussian states**: the velocity
`Σ_{k ∈ 𝒦} (γ̇_k^R + iγ̇_k^I) ∂Φ/∂γ_k^R` solves the Schrödinger equation projected on the tangent
space, modulo the multiples of the state, if and only if the equations of motion of the source hold.
The Gram matrix is invertible, because the projected tangent vectors are linearly independent.
Source: arXiv:2006.10038v2, lines 489–500. -/
theorem isRealTimeVelocity_iff_equationsOfMotion [DecidableEq ι] (hg : ∀ k, g (-k) = g k)
    (hh : ∀ k, h (-k) = h k) (h0 : ∀ k ≠ 0, 0 < g k) (e EC : ℝ) (ε : ZMod L × ZMod L → ℝ)
    {ρ : ι → Momentum L} (hρ : IsHalfSystem ρ) (g' h' : ZMod L × ZMod L → ℝ) :
    IsRealTimeVelocity (hamiltonianL2 e EC ε)
        (Submodule.span ℂ (Set.range fun i ↦ tangentVec g h ε (ρ i))) (gaussianElt e EC g h ε h0)
        (∑ i, (g' (ρ i) + I * h' (ρ i) : ℂ) • tangentVec g h ε (ρ i)) ↔
      EquationsOfMotion e ε ρ g h g' h' := by
  have hG : tangentGram ((gaussianElt e EC g h ε h0 : _) : ℓ²(Heights L ℤ, ℂ))
      (fun i ↦ tangentVec g h ε (ρ i)) = of fun i j ↦ gram g h ε (ρ i) (ρ j) := by
    ext i j
    exact tangentGram_eq_gram hg hh h0 ε ρ i j
  refine (isRealTimeVelocity_sum_iff_inv (x := gaussianElt e EC g h ε h0)
    (gaussianState_ne_zero hg hh h0 ε) (linearIndependent_orthPart_tangentVec h0 ε hρ) _).trans ?_
  rw [hG, energyGradient_eq hg hh h0 e EC ε hρ, funext_iff, EquationsOfMotion]
  refine forall_congr' fun i ↦ ?_
  rw [mulVec, dotProduct, mul_sum, Pi.smul_apply, smul_eq_mul]
  simp only [mul_left_comm]

/-- **Conservation of the energy**: the variational energy is constant along the solutions of the
equations of motion. Source: arXiv:2006.10038v2, lines 487 and 535, where this is checked
numerically. -/
theorem varEnergy_eq_of_equationsOfMotion [DecidableEq ι] {g h g' h' : ℝ → ZMod L × ZMod L → ℝ}
    (hg : ∀ t k, g t (-k) = g t k) (hh : ∀ t k, h t (-k) = h t k) (h0 : ∀ t, ∀ k ≠ 0, 0 < g t k)
    (hdg : ∀ t, ∀ k ≠ 0, HasDerivAt (fun s ↦ g s k) (g' t k) t)
    (hdh : ∀ t, ∀ k ≠ 0, HasDerivAt (fun s ↦ h s k) (h' t k) t) (e EC : ℝ)
    (ε : ZMod L × ZMod L → ℝ) {ρ : ι → Momentum L} (hρ : IsHalfSystem ρ)
    (hm : ∀ t, EquationsOfMotion e ε ρ (g t) (h t) (g' t) (h' t)) (s t : ℝ) :
    varEnergy e EC (g s) (h s) ε = varEnergy e EC (g t) (h t) ε := by
  have hg' : ∀ t, ∀ k ≠ 0, g' t (-k) = g' t k := fun t k hk ↦
    ((hdg t (-k) (neg_ne_zero.mpr hk)).congr_of_eventuallyEq
      (.of_forall fun s ↦ (hg s k).symm)).unique (hdg t k hk)
  have hh' : ∀ t, ∀ k ≠ 0, h' t (-k) = h' t k := fun t k hk ↦
    ((hdh t (-k) (neg_ne_zero.mpr hk)).congr_of_eventuallyEq
      (.of_forall fun s ↦ (hh s k).symm)).unique (hdh t k hk)
  rw [← energy_gaussianElt (hg s) (hh s) (h0 s), ← energy_gaussianElt (hg t) (hh t) (h0 t)]
  refine congrArg _ (energy_eq_of_isRealTimeVelocity (isFormalAdjoint_hamiltonianL2 e EC ε)
    (u := fun s ↦ gaussianElt e EC (g s) (h s) ε (h0 s))
    (fun t ↦ hasDerivAt_gaussianState (hg t) (hh t) (h0 t) (hg' t) (hh' t) (hdg t) (hdh t) ε hρ)
    (continuous_iff_continuousAt.mpr fun t ↦ continuousAt_hamiltonianL2 h0 (hdg t) (hdh t) e EC ε)
    (fun t ↦ gaussianState_ne_zero (hg t) (hh t) (h0 t) ε)
    (fun t ↦ (isRealTimeVelocity_iff_equationsOfMotion (hg t) (hh t) (h0 t) e EC ε hρ _ _).mpr
      (hm t)) s t)

end CompactQED

end LGT

end
