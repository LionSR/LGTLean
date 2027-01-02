/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.EvenFirst
import LGTLean.Examples.IsingBoundary.LinkProjection

/-!
# The first spacing in the physical untwisted sector

The first even spacing is attained in the space of link states with
trivial charges and trivial winding. The statement concerns the
distance between the two lowest levels counted with multiplicity in
that sector, including at the transition.
-/

open Matrix Finset

noncomputable section

namespace LGT.Z2

open GroupElement Ising Ising.Boundary

variable {L : ℕ} [NeZero L] {a b d E : ℝ}

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

theorem lift_level {f : 𝕌 → ℝ} (hf : f ≠ 0) (he : ∀ U, f (flipAll U) = f U)
    (hv : periodicMatrix L a b *ᵥ f = E • f) :
    untwistedLift f ∈ chargeClass L 1 1 ∧ untwistedLift f ≠ 0 ∧
      (couplings (L := L) a b).interaction.hamiltonian (untwistedLift f) =
        ((-E - b * L ^ 2 : ℝ) : ℂ) • untwistedLift f := by
  let x := dualFourierEquiv.symm (fun U ↦ (f U : ℂ))
  have hx : dualFourier x = fun U ↦ (f U : ℂ) := dualFourierEquiv.apply_symm_apply _
  have hx' : x ∈ dualConstraint L := mem_dualConstraint_of_even fun U ↦ by
    rw [hx]
    simp only [he]
  have hx₀ : x ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hx
    exact hf (funext fun U ↦ Complex.ofReal_eq_zero.mp (congrFun hx.symm U))
  refine ⟨torusDualityMap_one_mem _, fun h ↦ hx₀ (torusDualityMap_injective 1 hx' h), ?_⟩
  have hd : twistedDualHamiltonian 1 a b x = ((-E - b * L ^ 2 : ℝ) : ℂ) • x := by
    rw [mulVec_dualFourier, sign_trivial, hx]
    have h₁ : -((-E - b * L ^ 2 : ℝ) : ℂ) - ((b * L ^ 2 : ℝ) : ℂ) = E := by
      push_cast
      ring
    rw [h₁]
    funext U
    have hu := congrArg (fun z : ℝ ↦ (z : ℂ)) (congrFun hv U)
    simpa only [periodicMatrix, mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_sum, Complex.ofReal_mul] using hu
  have hh := LinearMap.congr_fun (hamiltonian_comp_torusDualityMap 1 a b) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hd, map_smul] at hh
  exact hh

private theorem untwisted_lower (hb : 0 < b) {i : 𝕌}
    (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    {ψ : 𝓗} (hψ : ψ ∈ chargeClass L 1 1) (hne : ψ ≠ 0)
    (hE : (couplings (L := L) a b).interaction.hamiltonian ψ = (E : ℂ) • ψ)
    (h₀ : (couplings (L := L) a b).interaction.hamiltonian
      (untwistedLift ((𝕄).eigenfunction i)) = ((-(𝕄).eigenvalues i - b * L ^ 2 : ℝ) : ℂ) •
        untwistedLift ((𝕄).eigenfunction i)) :
    -(𝕄).eigenvalues i - b * L ^ 2 ≤ E := by
  obtain ⟨v, hv⟩ := exists_isSectorGround L a hb 1
  obtain ⟨c, _, hc⟩ := lift_ground_line hb hi hv
  obtain ⟨_, hv₀, _, x, hx, hmin⟩ := hv
  have he : x = -(𝕄).eigenvalues i - b * L ^ 2 := by
    have hh : (couplings (L := L) a b).interaction.hamiltonian v =
        ((-(𝕄).eigenvalues i - b * L ^ 2 : ℝ) : ℂ) • v := by
      rw [hc, map_smul, h₀, smul_comm]
    exact_mod_cast smul_left_injective ℂ hv₀ (hx.symm.trans hh)
  have hphys : ψ ∈ (system (L := L)).physical := by
    obtain ⟨y, _, hy⟩ := exists_dual_of_mem_chargeClass_one hψ
    rw [← hy]
    exact torusDualityMap_mem_physical _ _
  obtain ⟨y, hy, hy'⟩ := hmin ψ hphys hne (mem_chargeClass.mp hψ).2 _ hE
  have he' : E = y := Complex.ofReal_injective hy
  exact he.ge.trans (hy'.trans_eq he'.symm)

/-- Existence of an actual first spacing on every square of width
at least two. The same number works in the even variational bound. -/
theorem exists_untwisted_first (a : ℝ) (hb : 0 < b) (hl : 2 ≤ L) :
    ∃ d : ℝ, 0 < d ∧ HasEvenGap L a b d ∧
      HasFirstGap (chargeClass L 1 1) (couplings (L := L) a b).interaction.hamiltonian d := by
  let M := isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
  obtain ⟨i, hi⟩ := Finite.exists_max M.eigenvalues
  obtain ⟨d, hd, hg, f, hf, he, hv⟩ := exists_even_first hb hl hi
  obtain ⟨E, Ω, hΩ, hΩ₀, hE, hsep⟩ := hasUntwistedGap_of_even hb hg
  have hn : M.eigenfunction i ≠ 0 := by
    intro h
    have hh : ∑ U, M.eigenfunction i U ^ 2 = 1 := sum_eigenfunction_sq a b i
    simp [h] at hh
  obtain ⟨hm, hm₀, hm'⟩ := lift_level hn (twistedMatrix_top _ a hb hi).2 (M.mulVec_eigenfunction i)
  have he₀ : -M.eigenvalues i - b * L ^ 2 = E := by
    refine le_antisymm (untwisted_lower hb hi hΩ hΩ₀ hE hm') ?_
    obtain ⟨z, hz, hz'⟩ := hsep _ hm hm₀ _ hm'
    have hz₀ : -M.eigenvalues i - b * L ^ 2 = z := by exact_mod_cast hz
    rcases hz' with ⟨hz', _⟩ | hz' <;> linarith only [hd, hz₀, hz']
  obtain ⟨hφ, hφ₀, hφ'⟩ := lift_level hf he hv
  rw [show -(M.eigenvalues i - d) - b * L ^ 2 = E + d by linarith] at hφ'
  refine ⟨d, hd, hg, hd.le, E, Ω, _, hΩ, hφ, hΩ₀, ?_, hE, hφ', ?_⟩
  · intro hm
    have hh := eigenvalue_eq_of_mem_span hφ₀ hm hE hφ'
    linarith
  intro φ hφ hne μ hμ
  obtain ⟨x, hx, hx'⟩ := hsep φ hφ hne μ hμ
  exact ⟨x, hx, hx'.imp_left And.right⟩

/-- The actual first gap in the link sector is admissible in the
even variational inequality. -/
theorem even_of_first (hb : 0 < b) (hl : 2 ≤ L)
    (h : HasFirstGap (chargeClass L 1 1) (couplings (L := L) a b).interaction.hamiltonian d) :
    HasEvenGap L a b d := by
  obtain ⟨δ, hδ, he, hf⟩ := exists_untwisted_first a hb hl
  refine even_weaken he ?_
  rcases le_or_gt d 0 with hd | hd
  · exact hd.trans hδ.le
  obtain ⟨_, E, Ω, φ, hΩ, _, hΩ₀, _, hE, _, hg⟩ := h
  exact hf.ge_of_unique hd hΩ hΩ₀ hE hg

/-- The gap in the link sector is the largest admissible constant in the
even variational inequality. This includes the case of a repeated first
excited energy. -/
theorem first_iff_even (hb : 0 < b) (hl : 2 ≤ L)
    (h : HasFirstGap (chargeClass L 1 1) (couplings (L := L) a b).interaction.hamiltonian d)
    (g : ℝ) : HasEvenGap L a b g ↔ g ≤ d := by
  refine ⟨fun he ↦ ?_, even_weaken (even_of_first hb hl h)⟩
  rcases le_or_gt g 0 with hg | hg
  · exact hg.trans h.1
  obtain ⟨e, ψ, hp, hn, hv, hh⟩ := hasUntwistedGap_of_even hb he
  refine h.ge_of_unique hg hp hn hv fun φ hφ hn μ hv ↦ ?_
  obtain ⟨x, hx, hor⟩ := hh _ hφ hn μ hv
  exact ⟨x, hx, hor.imp_left And.right⟩

/-- Attainment of the first spacing above a simple lowest state, with a
constant independent of the side and of the coupling ratio. -/
theorem exists_uniform_first : ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) [NeZero L], 2 ≤ L →
    ∀ a b : ℝ, 0 ≤ a → 0 < b → ∃ d : ℝ, c * b / (L : ℝ) ^ 38 ≤ d ∧
      HasFirstGap (chargeClass L 1 1) (couplings (L := L) a b).interaction.hamiltonian d := by
  obtain ⟨c, hc, h⟩ := uniform_even
  refine ⟨c, hc, fun L _ hl a b ha hb ↦ ?_⟩
  obtain ⟨d, _, _, hd⟩ := exists_untwisted_first a hb hl
  exact ⟨d, (first_iff_even hb hl hd _).mp (h L a b ha hb), hd⟩

end LGT.Z2
