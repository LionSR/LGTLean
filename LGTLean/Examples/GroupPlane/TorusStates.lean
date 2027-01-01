/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GroupPlane.Potential
import LGTLean.Examples.LargeGroupTransition

/-!
# The ground state of a torus as a state of the links of the plane

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`, `a > 0`, for a finite group `G`, abelian or not, on the
`L × L` torus, cut open and placed on the plane (`LGT.GroupPlane.onPlane`).

* `LGT.LinkPotential.IsTop.sum_mul_op_le`: the eigenvalue of `a Σ_e P_e + U` with a positive
  eigenvector is the largest one, as a bound for the quadratic form.
* `LGT.LinkPotential.IsTop.comp_eq`: the positive eigenvector is invariant under the permutations of
  the links that preserve `U`.
* `LGT.GroupPlane.exists_torusState`: **there is a unit vector `u` in the space of the states of the
  torus that is an eigenvector of `H` with the lowest energy on all states of the torus, and the
  mean of `1 - Q_p` in it is the same for all plaquettes `p`**, `1/L²` times the mean number of the
  excited plaquettes in any gauge-invariant ground state. It is invariant under the gauge
  transformations and the translations of the torus.
* `LGT.GroupPlane.vertexOp`: the gauge transformation by `k` at the vertex `v`, as an operator on
  the four links at `v`, for any successor map of the coordinates. For the cyclic shift of a square
  it acts on the states of the torus as the gauge transformation of the torus
  (`LGT.GroupPlane.vertexOp_onPlane`), and near the origin it is the one of the plane
  (`LGT.GroupPlane.vertexOp_congr`).
* `LGT.GroupPlane.inner_relabel_onPlane`: in a translation-invariant state of a large torus a local
  operator and its translate have the same mean.
-/

open Finset Function ManyBody
open scoped InnerProductSpace lp

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.LinkPotential

variable {E G : Type*} [Fintype E] [DecidableEq E] [Fintype G] [Nonempty G]
  {a l : ℝ} {U : (E → G) → ℝ} {φ : (E → G) → ℝ}

/-- The mean over one link, compared with a positive function. -/
theorem sum_mul_mean_le (hφ : ∀ h, 0 < φ h) (e : E) (f : (E → G) → ℝ) :
    ∑ h, f h * mean e f h ≤ ∑ h, f h ^ 2 / φ h * mean e φ h := by
  classical
  set c := (Fintype.card G : ℝ)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  set F : (E → G) → (E → G) → ℝ := fun h h' ↦ c * (f h ^ 2 / φ h * φ h') with hF
  have h1 : ∀ h h', c * (f h * f h') ≤ (F h h' + F h' h) / 2 := fun h h' ↦ by
    have h2 := hφ h
    have h3 := hφ h'
    have h4 : 2 * (f h * f h') ≤ f h ^ 2 / φ h * φ h' + f h' ^ 2 / φ h' * φ h := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_add_div _ _ h2.ne' h3.ne',
        le_div_iff₀ (mul_pos h2 h3)]
      nlinarith [sq_nonneg (f h * φ h' - f h' * φ h)]
    have h5 := mul_le_mul_of_nonneg_left h4 hc0
    simp only [hF]
    linarith
  have h2 : ∀ f f' : (E → G) → ℝ, ∑ h, f h * mean e f' h =
      ∑ h, ∑ g : G, c * (f h * f' (update h e g)) := fun f f' ↦ by
    refine sum_congr rfl fun h _ ↦ ?_
    rw [mean, mul_sum, mul_sum]
    exact sum_congr rfl fun g _ ↦ by ring
  rw [h2, h2 (fun h ↦ f h ^ 2 / φ h) φ]
  have h3 : ∑ h, ∑ g : G, F (update h e g) h = ∑ h, ∑ g : G, F h (update h e g) :=
    (VariableRates.sum_update e F).symm
  calc _ ≤ ∑ h, ∑ g : G, (F h (update h e g) + F (update h e g) h) / 2 :=
        sum_le_sum fun h _ ↦ sum_le_sum fun g _ ↦ h1 _ _
    _ = ∑ h, ∑ g : G, F h (update h e g) := by
        simp only [add_div, sum_add_distrib, ← sum_div]
        rw [h3]
        ring

/-- **The eigenvalue with a positive eigenvector is the largest one.** -/
theorem IsTop.sum_mul_op_le (hφ : IsTop a U l φ) (ha : 0 ≤ a) (f : (E → G) → ℝ) :
    ∑ h, f h * op a U f h ≤ l * ∑ h, f h ^ 2 := by
  have h1 : ∀ f f' : (E → G) → ℝ, ∑ h, f h * op a U f' h =
      a * ∑ e, ∑ h, f h * mean e f' h + ∑ h, U h * (f h * f' h) := fun f f' ↦ by
    rw [sum_comm, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [op, VariableRates.op, ← mul_sum, ← mul_sum]
    ring
  have h2 : l * ∑ h, f h ^ 2 = ∑ h, f h ^ 2 / φ h * op a U φ h := by
    rw [mul_sum]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [show op a U φ h = l * φ h from hφ.op_eq h]
    field_simp [(hφ.pos h).ne']
  rw [h2, h1, h1 (fun h ↦ f h ^ 2 / φ h) φ]
  refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun e _ ↦
    sum_mul_mean_le hφ.pos e f) ha) (le_of_eq (sum_congr rfl fun h _ ↦ ?_))
  rw [div_mul_cancel₀ _ (hφ.pos h).ne', sq]

/-- **The positive eigenvector is invariant** under the permutations of the links that preserve the
potential. -/
theorem IsTop.comp_eq (hφ : IsTop a U l φ) (ha : 0 < a) (σ : Equiv.Perm E)
    (hU : ∀ h, U (h ∘ σ) = U h) (h : E → G) : φ (h ∘ σ) = φ h := by
  classical
  have h1 : ∀ h, op a U (fun h ↦ φ (h ∘ σ)) h = l * φ (h ∘ σ) := fun h ↦ by
    rw [← show op a U φ (h ∘ σ) = l * φ (h ∘ σ) from hφ.op_eq (h ∘ σ), op, op, VariableRates.op,
      VariableRates.op, ← mul_sum, ← mul_sum, hU,
      ← Equiv.sum_comp σ fun e ↦ mean e (fun h ↦ φ (h ∘ σ)) h]
    congr 2
    refine sum_congr rfl fun e _ ↦ ?_
    rw [mean, mean]
    congr 1
    refine sum_congr rfl fun g _ ↦ congrArg φ ?_
    rw [update_comp_equiv, Equiv.symm_apply_apply]
  obtain ⟨c, hc⟩ := hφ.eq_mul ha h1
  have h2 : ∑ h : E → G, φ (h ∘ σ) = ∑ h, φ h :=
    Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl G)) φ
  have h3 : 0 < ∑ h, φ h := sum_pos (fun h _ ↦ hφ.pos h) univ_nonempty
  simp only [hc, ← mul_sum] at h2
  rw [hc, (mul_eq_right₀ h3.ne').1 h2, one_mul]

end LGT.LinkPotential

namespace LGT.GroupPlane

open GroupElement LinkPotential TorusDensity HistoryCells
open Z2 (torusShift torusWindow)

local notation "𝔼" => (ℤ × ℤ) × Bool

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

theorem flat_comp_linkShift (w p : ZMod L × ZMod L) (h : (ZMod L × ZMod L) × Bool → G) :
    Flat p (h ∘ SquareTorus.linkTranslation w) ↔ Flat (p + w) h := by
  rw [flat_iff, flat_iff]
  have h1 : ((p.1 + 1, p.2) : ZMod L × ZMod L) + w = ((p + w).1 + 1, (p + w).2) :=
    Prod.ext (add_right_comm _ _ _) rfl
  have h2 : ((p.1, p.2 + 1) : ZMod L × ZMod L) + w = ((p + w).1, (p + w).2 + 1) :=
    Prod.ext rfl (add_right_comm _ _ _)
  change h (p + w, false) * h (_ + w, true) = h (p + w, true) * h (_ + w, false) ↔ _
  rw [h1, h2]

theorem flatNumber_comp_linkShift (w : ZMod L × ZMod L) (h : (ZMod L × ZMod L) × Bool → G) :
    flatNumber L (h ∘ SquareTorus.linkTranslation w) = flatNumber L h := by
  classical
  simp only [flatNumber, flat_comp_linkShift]
  exact Equiv.sum_comp (Equiv.addRight w) fun p ↦ if Flat p h then (1 : ℝ) else 0

/-- The Hamiltonian of the torus on wave functions. -/
def torusOp (a b : ℝ) (f : ((ZMod L × ZMod L) × Bool → G) → ℂ)
    (g : (ZMod L × ZMod L) × Bool → G) : ℂ :=
  a * ∑ e, (f g - (Fintype.card G : ℂ)⁻¹ * ∑ k, f (Function.update g e k)) +
    b * ∑ v, (f g - if (squarePlaquette v).holonomy g = 1 then f g else 0)

/-- On real functions it is a constant minus the operator `a Σ_e P_e + b Σ_p Q_p`. -/
theorem torusOp_eq (a b : ℝ) (f : ((ZMod L × ZMod L) × Bool → G) → ℂ)
    (g : (ZMod L × ZMod L) × Bool → G) : torusOp a b f g =
      (((2 * a * L ^ 2 + b * L ^ 2) * (f g).re -
        op a (fun h ↦ b * flatNumber L h) (fun g ↦ (f g).re) g : ℝ) : ℂ) +
      (((2 * a * L ^ 2 + b * L ^ 2) * (f g).im -
        op a (fun h ↦ b * flatNumber L h) (fun g ↦ (f g).im) g : ℝ) : ℂ) * Complex.I := by
  classical
  have h1 : ∑ v : ZMod L × ZMod L, (f g - if (squarePlaquette v).holonomy g = 1 then f g else 0) =
      (L ^ 2 - flatNumber L g : ℝ) * f g := by
    have h2 : ∀ v : ZMod L × ZMod L, (if (squarePlaquette v).holonomy g = 1 then f g else 0) =
        ((if Flat v g then (1 : ℝ) else 0 : ℝ) : ℂ) * f g := fun v ↦ by
      by_cases h : (squarePlaquette v).holonomy g = 1
      · rw [ite_eq_left h, ite_eq_left (c := Flat v g) h]
        simp
      · rw [ite_eq_right h, ite_eq_right (c := Flat v g) h]
        simp
    simp only [h2]
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, ← sub_mul]
    have h3 : (Fintype.card (ZMod L × ZMod L) : ℂ) = ((L ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast congrArg (fun x : ℝ ↦ (x : ℂ)) (card_plaquettes (L := L))
    rw [h3, flatNumber]
    push_cast
    rfl
  have h4 : (Fintype.card ((ZMod L × ZMod L) × Bool) : ℂ) = ((2 * L ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast congrArg (fun x : ℝ ↦ (x : ℂ)) (card_squareTorus_links L)
  rw [torusOp, h1, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, h4]
  refine Complex.ext ?_ ?_
  · simp only [op, VariableRates.op, ← mul_sum, mean, Complex.add_re, Complex.sub_re,
      Complex.re_sum, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    ring_nf
  · simp only [op, VariableRates.op, ← mul_sum, mean, Complex.add_im, Complex.sub_im,
      Complex.im_sum, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, ← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    ring_nf

theorem totalOn_eq_torusOp (a b : ℝ) (f : ((ZMod L × ZMod L) × Bool → G) → ℂ) :
    Potential.totalOn (torusWindow L) (gaugePotential G (torusShift L) a b) (onPlane f) =
      onPlane (torusOp a b f) := totalOn_gaugePotential a b f

/-- **The ground state of the torus.** See the module docstring. -/
theorem exists_torusState {a b E₀ : ℝ} (ha : 0 < a)
    {φ : PureState ℂ G (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)} (h : IsGroundState a b E₀ φ) :
    ∃ (f : ((ZMod L × ZMod L) × Bool → G) → ℂ) (u : ConfigL2 𝔼 G), u = onPlane f ∧ ‖u‖ = 1 ∧
      (∀ k g, f (gaugeAct (Λ := squareTorus L) k g) = f g) ∧
      (∀ w g, f (g ∘ SquareTorus.linkTranslation w) = f g) ∧
      Potential.totalOn (torusWindow L) (gaugePotential G (torusShift L) a b) u = (E₀ : ℂ) • u ∧
      (∀ x ∈ planeSpace G L, E₀ * ‖x‖ ^ 2 ≤ (⟪x, Potential.totalOn (torusWindow L)
        (gaugePotential G (torusShift L) a b) x⟫_ℂ).re) ∧
      ∀ v : ZMod L × ZMod L, ⟪u, (1 - flatPlane (torusShift L) (planeVertex L v) :
        ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G) u⟫_ℂ = ((excitedPlaquettes φ / L ^ 2 : ℝ) : ℂ) := by
  classical
  obtain ⟨ψ, hψ⟩ := h.isTop ha
  set D : ℝ := 2 * a * L ^ 2 + b * L ^ 2 with hD
  set U : ((ZMod L × ZMod L) × Bool → G) → ℝ := fun h ↦ b * flatNumber L h
  set N := ∑ g, ψ g ^ 2 with hN
  have hN0 : 0 < N := sum_pos (fun g _ ↦ pow_pos (hψ.pos g) 2) univ_nonempty
  set f : ((ZMod L × ZMod L) × Bool → G) → ℂ := fun g ↦ (((√N)⁻¹ * ψ g : ℝ) : ℂ) with hf
  have hsq : (√N)⁻¹ ^ 2 * N = 1 := by
    rw [inv_pow, Real.sq_sqrt hN0.le, inv_mul_cancel₀ hN0.ne']
  -- the norm of a state
  have hnorm : ∀ f : ((ZMod L × ZMod L) × Bool → G) → ℂ,
      ‖onPlane f‖ ^ 2 = ∑ g, ((f g).re ^ 2 + (f g).im ^ 2) := fun f ↦ by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (onPlane f)
    rw [inner_onPlane_eq_sum] at h1
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_pow]
    refine h1.symm.trans ?_
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun g _ ↦ ?_
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_apply]
    congr 1
    ring
  have hshift : ∀ w g, ψ (g ∘ SquareTorus.linkTranslation w) = ψ g := fun w ↦ hψ.comp_eq ha
      (SquareTorus.linkTranslation w)
    fun h ↦ by simp only [U, flatNumber_comp_linkShift]
  refine ⟨f, onPlane f, rfl, ?_, fun k g ↦ ?_, fun w g ↦ by simp only [hf, hshift], ?_, ?_,
    fun v ↦ ?_⟩
  · have h1 : ‖onPlane f‖ ^ 2 = 1 := by
      rw [hnorm]
      simp only [hf, Complex.ofReal_re, Complex.ofReal_im, mul_pow]
      rw [← hsq, hN, mul_sum]
      exact sum_congr rfl fun g _ ↦ by ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  · -- the Gauss law
    obtain ⟨z, hz⟩ := h.exists_eq_mul ha hψ
    have h1 : waveEquiv G _ _ φ (gaugeAct (Λ := squareTorus L) k g) = waveEquiv G _ _ φ g :=
      mem_torusPhysical_iff.1 h.mem k g
    have hz0 : z ≠ 0 := fun h0 ↦ h.ne_zero ((waveEquiv G _ _).map_eq_zero_iff.1 (by
      ext g
      rw [hz, h0, zero_mul]
      rfl))
    rw [hz, hz] at h1
    simp only [hf]
    rw [Complex.ofReal_injective (mul_left_cancel₀ hz0 h1)]
  · rw [totalOn_eq_torusOp, ← onPlane_smul]
    congr 1
    funext g
    have h1 : op a U (fun g ↦ (√N)⁻¹ * ψ g) g = (√N)⁻¹ * op a U ψ g := by
      simp only [op, VariableRates.op, mean, ← mul_sum]
      simp only [mul_left_comm _ (√N)⁻¹]
      ring
    have h2 : op a U (fun _ ↦ 0) g = 0 := by simp [op, VariableRates.op, mean]
    rw [torusOp_eq]
    simp only [hf, Complex.ofReal_re, Complex.ofReal_im]
    change (((D * _ - op a U _ g : ℝ)) : ℂ) + (((D * 0 - op a U _ g : ℝ)) : ℂ) * _ = _
    rw [h1, h2, show op a U ψ g = _ from hψ.op_eq g, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  · rintro _ ⟨f, rfl⟩
    change E₀ * ‖onPlane f‖ ^ 2 ≤ (⟪onPlane f, Potential.totalOn (torusWindow L)
      (gaugePotential G (torusShift L) a b) (onPlane f)⟫_ℂ).re
    rw [totalOn_eq_torusOp, inner_onPlane_eq_sum, hnorm, Complex.re_sum]
    have h1 : ∀ g, ((starRingEnd ℂ) (f g) * torusOp a b f g).re =
        D * ((f g).re ^ 2 + (f g).im ^ 2) - ((f g).re * op a U (fun g ↦ (f g).re) g +
          (f g).im * op a U (fun g ↦ (f g).im) g) := fun g ↦ by
      rw [torusOp_eq]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    simp only [h1]
    rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib]
    have h2 := hψ.sum_mul_op_le ha.le fun g ↦ (f g).re
    have h3 := hψ.sum_mul_op_le ha.le fun g ↦ (f g).im
    linarith
  · -- the plaquettes
    set ρ : ZMod L × ZMod L → ℝ := fun v ↦ ∑ g, if Flat v g then ψ g ^ 2 else 0 with hρ
    have hρ0 : ∀ v, ρ v = ρ 0 := fun v ↦ by
      simp only [hρ]
      rw [← Equiv.sum_comp (Equiv.arrowCongr (SquareTorus.linkTranslation v).symm (Equiv.refl G))
        fun g ↦ if Flat 0 g then ψ g ^ 2 else 0]
      refine sum_congr rfl fun g _ ↦ ?_
      change _ = if Flat 0 (g ∘ SquareTorus.linkTranslation v) then ψ (g ∘
          SquareTorus.linkTranslation v) ^ 2 else 0
      rw [hshift]
      simp only [flat_comp_linkShift, zero_add]
    have hL : (0 : ℝ) < L ^ 2 := by have := NeZero.pos L; positivity
    have hexc : excitedPlaquettes φ / L ^ 2 = 1 - ρ v / N := by
      obtain ⟨z, hz⟩ := h.exists_eq_mul ha hψ
      have hn := norm_wave_pos h.ne_zero
      have h1 : ‖waveEquiv G _ _ φ‖ ^ 2 = ‖z‖ ^ 2 * N := by
        rw [EuclideanSpace.norm_sq_eq, hN, mul_sum]
        refine sum_congr rfl fun g _ ↦ ?_
        rw [hz, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have h2 : ∀ p, ‖flatPart (squareTorus L) (squareTorusPlaquettes L p).2
          (waveEquiv G _ _ φ)‖ ^ 2 = ‖z‖ ^ 2 * ρ p := fun p ↦ by
        rw [EuclideanSpace.norm_sq_eq, hρ, mul_sum]
        refine sum_congr rfl fun g _ ↦ ?_
        rw [flatPart_apply]
        by_cases hg : Flat p g
        · rw [ite_eq_left hg, ite_eq_left (show (squareTorusPlaquettes L p).2.holonomy g = 1 from
            hg),
            hz, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        · rw [ite_eq_right hg, ite_eq_right (show ¬(squareTorusPlaquettes L p).2.holonomy g = 1 from
            hg)]
          simp
      have hz0 : 0 < ‖z‖ ^ 2 := by
        rw [h1] at hn
        exact pos_of_mul_pos_left hn hN0.le
      have hz1 : ‖z‖ ≠ 0 := fun h0 ↦ by simp [h0] at hz0
      have hL1 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
      rw [excitedPlaquettes, vortexForm]
      simp only [h2, h1, hρ0]
      rw [sum_const, card_univ, nsmul_eq_mul, card_plaquettes]
      field_simp
    rw [hexc, _root_.sub_apply, one_apply_eq_self, flatPlane_onPlane_holonomy, inner_sub_right,
      inner_onPlane_eq_sum, inner_onPlane_eq_sum, ← sum_sub_distrib]
    have h1 : ∀ g, (starRingEnd ℂ) (f g) * f g - (starRingEnd ℂ) (f g) *
        (if (squarePlaquette v).holonomy g = 1 then f g else 0) =
          (((√N)⁻¹ ^ 2 * (ψ g ^ 2 - if Flat v g then ψ g ^ 2 else 0) : ℝ) : ℂ) := fun g ↦ by
      by_cases hg : Flat v g
      · rw [ite_eq_left hg, ite_eq_left (show (squarePlaquette v).holonomy g = 1 from hg)]
        simp
      · rw [ite_eq_right hg, ite_eq_right (show ¬(squarePlaquette v).holonomy g = 1 from hg)]
        simp only [hf, Complex.conj_ofReal]
        push_cast
        ring
    simp only [h1]
    rw [← Complex.ofReal_sum, ← mul_sum, sum_sub_distrib]
    congr 1
    change (√N)⁻¹ ^ 2 * (N - ρ v) = _
    rw [mul_sub, hsq, inv_pow, Real.sq_sqrt hN0.le]
    ring

/-! ### The gauge transformations at a vertex of the plane -/

/-- The second end of a link, if `s` is the successor map of both coordinates. -/
def planeEnd (s : Equiv.Perm ℤ) (e : 𝔼) : ℤ × ℤ :=
  if e.2 then (e.1.1, s e.1.2) else (s e.1.1, e.1.2)

/-- The gauge transformation by `k` at the vertex `v`: links that start at `v` are multiplied with
`k` from the left, links that end at `v` with `k⁻¹` from the right. -/
def vertexAct (s : Equiv.Perm ℤ) (v : ℤ × ℤ) (k : G) (x : 𝔼 → G) (e : 𝔼) : G :=
  (if e.1 = v then k else 1) * x e * (if planeEnd s e = v then k else 1)⁻¹

variable {s : Equiv.Perm ℤ}

theorem vertexAct_of_notMem {v : ℤ × ℤ} {e : 𝔼} (he : e ∉ vertexLinks s v) (k : G) (x : 𝔼 → G) :
    vertexAct s v k x e = x e := by
  obtain ⟨⟨i, j⟩, c⟩ := e
  obtain ⟨v₁, v₂⟩ := v
  have h1 : ¬((i, j) : ℤ × ℤ) = (v₁, v₂) := fun h ↦ he (by
    rw [h]
    cases c <;> simp [vertexLinks])
  have h2 : ¬planeEnd s ((i, j), c) = (v₁, v₂) := fun h ↦ he (by
    cases c
    · obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h
      simp only [planeEnd, Bool.false_eq_true, ite_false] at h3 h4
      simp [vertexLinks, ← h3, ← h4]
    · obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h
      simp only [planeEnd, ite_true] at h3 h4
      simp [vertexLinks, ← h3, ← h4])
  rw [vertexAct, ite_eq_right h1, ite_eq_right h2, one_mul, inv_one, mul_one]

variable (s) in
/-- **The gauge transformation by `k` at `v`** as an operator on the links at `v`. -/
def vertexOp (v : ℤ × ℤ) (k : G) : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  regionOperator (vertexLinks s v) fun h h' ↦
    if h' = valuesOn (vertexLinks s v) (vertexAct s v k (withValues (vertexLinks s v) h 1))
      then 1 else 0

theorem vertexOp_mem_region (v : ℤ × ℤ) (k : G) :
    vertexOp s v k ∈ (configNet 𝔼 G).region (vertexLinks s v) := regionOperator_mem_region _

theorem vertexOp_apply (v : ℤ × ℤ) (k : G) (f : ConfigL2 𝔼 G) (x : 𝔼 → G) :
    vertexOp s v k f x = f (vertexAct s v k x) := by
  classical
  rw [vertexOp, regionOperator_apply]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  refine congrArg f (funext fun e ↦ ?_)
  by_cases he : e ∈ vertexLinks s v
  · have h1 : ∀ (h : {e // e ∈ vertexLinks s v} → G) (y : 𝔼 → G),
        withValues (vertexLinks s v) h y e = h ⟨e, he⟩ := fun h y ↦
      congrFun (valuesOn_withValues h y) ⟨e, he⟩
    rw [h1]
    change vertexAct s v k _ e = _
    rw [vertexAct, vertexAct, h1]
    rfl
  · rw [withValues_of_notMem _ _ he, vertexAct_of_notMem he]

/-- The operator depends only on the predecessors of the coordinates of the vertex. -/
theorem vertexOp_congr {s' : Equiv.Perm ℤ} {v : ℤ × ℤ} (h1 : s.symm v.1 = s'.symm v.1)
    (h2 : s.symm v.2 = s'.symm v.2) (k : G) : vertexOp s v k = vertexOp s' v k := by
  have h3 : ∀ e : 𝔼, planeEnd s e = v ↔ planeEnd s' e = v := fun e ↦ by
    obtain ⟨⟨i, j⟩, c⟩ := e
    cases c
    · simp only [planeEnd, Bool.false_eq_true, ite_false, Prod.ext_iff, ← Equiv.eq_symm_apply, h1]
    · simp only [planeEnd, ite_true, Prod.ext_iff, ← Equiv.eq_symm_apply, h2]
  refine ContinuousLinearMap.ext fun f ↦ lp.ext (funext fun x ↦ ?_)
  rw [vertexOp_apply, vertexOp_apply]
  refine congrArg f (funext fun e ↦ ?_)
  simp only [vertexAct, h3]

/-- **On the states of the torus** it is the gauge transformation of the torus. -/
theorem vertexOp_onPlane (w : ZMod L × ZMod L) (k : G) (f : ((ZMod L × ZMod L) × Bool → G) → ℂ) :
    vertexOp (torusShift L) (planeVertex L w) k (onPlane f) =
      onPlane fun g ↦ f (gaugeAct (Λ := squareTorus L) (Pi.mulSingle w k) g) := by
  classical
  -- the ends of the links
  have hs : ∀ v : ZMod L × ZMod L, planeVertex L v = planeVertex L w ↔ v = w := fun v ↦
    (planeVertex L).injective.eq_iff
  have ht1 : ∀ v : ZMod L × ZMod L, planeEnd (torusShift L) (planeVertex L v, false) =
      planeVertex L w ↔ ((v.1 + 1, v.2) : ZMod L × ZMod L) = w := fun v ↦ by
    rw [← hs, ← torusShift_planeVertex_fst]
    rfl
  have ht2 : ∀ v : ZMod L × ZMod L, planeEnd (torusShift L) (planeVertex L v, true) =
      planeVertex L w ↔ ((v.1, v.2 + 1) : ZMod L × ZMod L) = w := fun v ↦ by
    rw [← hs, ← torusShift_planeVertex_snd]
    rfl
  have key : ∀ (g : (ZMod L × ZMod L) × Bool → G) (e : (ZMod L × ZMod L) × Bool),
      vertexAct (torusShift L) (planeVertex L w) k (placeValues (planeLink L) g) (planeLink L e) =
        gaugeAct (Λ := squareTorus L) (Pi.mulSingle w k) g e := fun g e ↦ by
    obtain ⟨v, c⟩ := e
    rw [vertexAct, placeValues_apply, planeLink_apply]
    simp only [hs]
    cases c
    · simp only [ht1]
      change _ = (Pi.mulSingle w k : ZMod L × ZMod L → G) v * g (v, false) *
        ((Pi.mulSingle w k : ZMod L × ZMod L → G) (v.1 + 1, v.2))⁻¹
      simp only [Pi.mulSingle_apply]
    · simp only [ht2]
      change _ = (Pi.mulSingle w k : ZMod L × ZMod L → G) v * g (v, true) *
        ((Pi.mulSingle w k : ZMod L × ZMod L → G) (v.1, v.2 + 1))⁻¹
      simp only [Pi.mulSingle_apply]
  -- the links at the vertex are links of the torus
  have hstar : ∀ y, (∀ e, planeLink L e ≠ y) →
      y ∉ vertexLinks (torusShift L) (planeVertex L w) := fun y hy hyS ↦ by
    simp only [vertexLinks, mem_insert, mem_singleton] at hyS
    rcases hyS with rfl | rfl | rfl | rfl
    · exact hy (w, false) rfl
    · exact hy (w, true) rfl
    · refine hy ((w.1 - 1, w.2), false) ?_
      rw [planeLink_apply, ← torusShift_symm_planeVertex_fst]
    · refine hy ((w.1, w.2 - 1), true) ?_
      rw [planeLink_apply, ← torusShift_symm_planeVertex_snd]
  refine lp.ext (funext fun x ↦ ?_)
  rw [vertexOp_apply]
  by_cases hx : ∃ g, placeValues (planeLink L) g = x
  · obtain ⟨g, rfl⟩ := hx
    have h3 : vertexAct (torusShift L) (planeVertex L w) k (placeValues (planeLink L) g) =
        placeValues (planeLink L) (gaugeAct (Λ := squareTorus L) (Pi.mulSingle w k) g) :=
      funext fun y ↦ by
      by_cases hy : ∃ e, planeLink L e = y
      · obtain ⟨e, rfl⟩ := hy
        rw [key, placeValues_apply]
      · push Not at hy
        rw [vertexAct_of_notMem (hstar y hy), placeValues_of_notMem _ _ hy,
          placeValues_of_notMem _ _ hy]
    rw [h3, onPlane, onPlane, finiteL2_apply, finiteL2_apply]
  · push Not at hx
    rw [onPlane, onPlane, finiteL2_apply_of_notMem _ _ hx, finiteL2_apply_of_notMem]
    intro g hg
    have h1 : x ∉ Set.range (placeValues (G := G) (planeLink L)) := fun ⟨g, hg⟩ ↦ hx g hg
    rw [mem_range_placeValues] at h1
    push Not at h1
    obtain ⟨y, hy, hxy⟩ := h1
    refine hxy ?_
    rw [← vertexAct_of_notMem (hstar y hy) k x, ← hg, placeValues_of_notMem _ _ hy]

/-! ### The translations of the plane -/

/-- The translation of the links of the plane by `z`. -/
def planeShift (z : ℤ × ℤ) : Equiv.Perm 𝔼 := (Equiv.addRight z).prodCongr (Equiv.refl Bool)

theorem planeVertex_intCast {x : ℤ × ℤ} (h1 : 2 * x.1.natAbs < L) (h2 : 2 * x.2.natAbs < L) :
    planeVertex L (((x.1 : ZMod L), (x.2 : ZMod L)) + middle L) = x := by
  change (Z2.centred L ((x.1 : ZMod L) + (middle L).1 - (middle L).1),
    Z2.centred L ((x.2 : ZMod L) + (middle L).2 - (middle L).2)) = x
  rw [add_sub_cancel_right, add_sub_cancel_right, Z2.centred_intCast L h1,
    Z2.centred_intCast L h2]

/-- The value of a relabelled operator. -/
theorem relabelOperator_apply (e : Equiv.Perm 𝔼) (X : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G)
    (F : ConfigL2 𝔼 G) (y : 𝔼 → G) : relabelOperator e X F y =
      X (ContinuousLinearMap.adjoint (embedL2 (configRelabel G e)).toContinuousLinearMap F)
        (y ∘ e) := by
  have h : configRelabel G e (y ∘ e) = y := funext fun i ↦ by
    change y (e (e.symm i)) = y i
    rw [e.apply_symm_apply]
  conv_lhs => rw [← h]
  exact embedL2_apply_map (configRelabel G e)
    (X (ContinuousLinearMap.adjoint (embedL2 (configRelabel G e)).toContinuousLinearMap F))
    (y ∘ e)

/-- **Local operators and their translates** have the same mean in a translation-invariant state of
a large torus. -/
theorem inner_relabel_onPlane {S : Finset 𝔼} {X : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G}
    (hX : X ∈ (configNet 𝔼 G).region S) {z : ℤ × ℤ}
    (hS : ∀ e ∈ S, 2 * (Z2.linkDistance e + z.1.natAbs + z.2.natAbs) < L)
    {f : ((ZMod L × ZMod L) × Bool → G) → ℂ} (hf : ∀ w g, f (g ∘ SquareTorus.linkTranslation w) = f
        g) :
    ⟪onPlane f, relabelOperator (planeShift z) X (onPlane f)⟫_ℂ =
      ⟪onPlane f, X (onPlane f)⟫_ℂ := by
  classical
  set w : ZMod L × ZMod L := ((z.1 : ZMod L), (z.2 : ZMod L)) with hw
  -- the links of `S` on the torus
  have key : ∀ s ∈ S, ∃ l, planeLink L l = s ∧ planeLink L (SquareTorus.linkTranslation w l) =
      planeShift z s := by
    rintro ⟨x, i⟩ hs
    have h1 := hS _ hs
    rw [Z2.linkDistance] at h1
    dsimp only at h1
    refine ⟨(((x.1 : ZMod L), (x.2 : ZMod L)) + middle L, i), ?_, ?_⟩
    · rw [planeLink_apply, planeVertex_intCast (by omega) (by omega)]
    · change planeLink L (((x.1 : ZMod L), (x.2 : ZMod L)) + middle L + w, i) = (x + z, i)
      have h2 : (((x.1 : ZMod L), (x.2 : ZMod L)) + middle L + w : ZMod L × ZMod L) =
          (((x + z).1 : ZMod L), ((x + z).2 : ZMod L)) + middle L := by
        rw [add_right_comm]
        congr 1
        refine Prod.ext ?_ ?_ <;> simp [hw]
      rw [h2, planeLink_apply, planeVertex_intCast (by rw [Prod.fst_add]; omega)
        (by rw [Prod.snd_add]; omega)]
  have hiff : ∀ l, (planeShift z).symm (planeLink L (SquareTorus.linkTranslation w l)) ∈ S ↔
      planeLink L l ∈ S :=
    fun l ↦ by
      constructor
      · intro h
        obtain ⟨l', h1, h2⟩ := key _ h
        rw [Equiv.apply_symm_apply] at h2
        obtain rfl := (SquareTorus.linkTranslation w).injective ((planeLink L).injective h2)
        rwa [h1]
      · intro h
        obtain ⟨l', h1, h2⟩ := key _ h
        rw [← (planeLink L).injective h1, h2, Equiv.symm_apply_apply]
        exact h
  have hval : ∀ l, planeLink L l ∈ S →
      (planeShift z).symm (planeLink L (SquareTorus.linkTranslation w l)) = planeLink L l := fun l h
          ↦ by
    obtain ⟨l', h1, h2⟩ := key _ h
    rw [← (planeLink L).injective h1, h2, Equiv.symm_apply_apply, h1]
  -- the two sums over the configurations
  rw [eq_regionOperator hX]
  set A : ({e // e ∈ S} → G) → ({e // e ∈ S} → G) → ℂ := fun h h' ↦
    X (ketL2 (withValues S h' 1)) (withValues S h 1)
  have hsum : ∀ F : ConfigL2 𝔼 G, ⟪onPlane f, F⟫_ℂ =
      ∑ g, (starRingEnd ℂ) (f g) * F (placeValues (planeLink L) g) := fun F ↦ by
    rw [onPlane, inner_finiteL2_left]
    rfl
  rw [hsum, hsum, ← Equiv.sum_comp (Equiv.arrowCongr (SquareTorus.linkTranslation w).symm
      (Equiv.refl G))
    fun g ↦ (starRingEnd ℂ) (f g) *
      regionOperator S A (onPlane f) (placeValues (planeLink L) g)]
  refine sum_congr rfl fun g _ ↦ ?_
  change _ = (starRingEnd ℂ) (f (g ∘ SquareTorus.linkTranslation w)) *
    regionOperator S A (onPlane f) (placeValues (planeLink L) (g ∘ SquareTorus.linkTranslation w))
  rw [hf]
  congr 1
  rw [relabelOperator_apply, regionOperator_apply, regionOperator_apply]
  have h1 : valuesOn S (placeValues (planeLink L) g ∘ planeShift z) =
      valuesOn S (placeValues (planeLink L) (g ∘ SquareTorus.linkTranslation w)) := funext fun ⟨s,
          hs⟩ ↦ by
    obtain ⟨l, h2, h3⟩ := key s hs
    change placeValues (planeLink L) g (planeShift z s) = placeValues (planeLink L) _ s
    rw [← h3, placeValues_apply, ← h2, placeValues_apply]
    rfl
  rw [h1]
  refine sum_congr rfl fun h' _ ↦ congrArg _ ?_
  rw [inner_embedL2_ketL2]
  -- the changed configurations
  set g₁ : (ZMod L × ZMod L) × Bool → G := fun l ↦
    withValues S h' (placeValues (planeLink L) g ∘ planeShift z)
      ((planeShift z).symm (planeLink L l)) with hg₁
  have h2 : configRelabel G (planeShift z)
      (withValues S h' (placeValues (planeLink L) g ∘ planeShift z)) =
        placeValues (planeLink L) g₁ := funext fun y ↦ by
    change withValues S h' _ ((planeShift z).symm y) = _
    by_cases hy : ∃ l, planeLink L l = y
    · obtain ⟨l, rfl⟩ := hy
      rw [placeValues_apply]
    · push Not at hy
      have h3 : (planeShift z).symm y ∉ S := fun h ↦ by
        obtain ⟨l, -, h4⟩ := key _ h
        rw [Equiv.apply_symm_apply] at h4
        exact hy _ h4
      rw [withValues_of_notMem _ _ h3, placeValues_of_notMem _ _ hy, Function.comp_apply,
        Equiv.apply_symm_apply, placeValues_of_notMem _ _ hy]
  have h3 : withValues S h' (placeValues (planeLink L) (g ∘ SquareTorus.linkTranslation w)) =
      placeValues (planeLink L) (g₁ ∘ SquareTorus.linkTranslation w) := funext fun y ↦ by
    by_cases hy : ∃ l, planeLink L l = y
    · obtain ⟨l, rfl⟩ := hy
      rw [placeValues_apply, Function.comp_apply, hg₁]
      beta_reduce
      by_cases hl : planeLink L l ∈ S
      · rw [hval l hl]
        unfold withValues
        rw [dite_eq_left hl, dite_eq_left hl]
      · rw [withValues_of_notMem _ _ hl, withValues_of_notMem _ _ (mt (hiff l).1 hl),
          placeValues_apply, Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply,
          placeValues_apply]
    · push Not at hy
      have h4 : y ∉ S := fun h ↦ by
        obtain ⟨l, h5, -⟩ := key _ h
        exact hy l h5
      rw [withValues_of_notMem _ _ h4, placeValues_of_notMem _ _ hy, placeValues_of_notMem _ _ hy]
  rw [h2, h3, onPlane, finiteL2_apply, finiteL2_apply, hf]

end LGT.GroupPlane

end
