/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingCriticalFlux
import LGTLean.Examples.Z2Square.PhaseDiagram

/-!
# The `ℤ₂` gauge theory has no topological order at its critical point

`H = κ Σ_e (1 - X_e) - b Σ_p W_p`, `κ > 0`, `b = 2 |β| > 0`, on the gauge-invariant states of the
`L × L` torus. With the critical value `l` of `LGT.Z2.exists_sharp_phases`: there is topological
order (`LGT.Z2.HasTopologicalOrder`) **if and only if** `κ < l |β|`
(`LGT.Z2.exists_topologicalOrder_iff`).

*Proof.* Only `κ = l |β|` is new. Topological order gives a gap of the even states of the dual
Ising model that is uniform in `L` (`LGT.Z2.hasEvenGap_of_levels`), and an energy of the electric
flux around the torus that is exponentially small in `L`. The finite criterion fails for all
`κ > l |β|`, since there is linear confinement. By `LGT.Ising.eventually_lt_seam_energy` the energy
of the flux is then not exponentially small for large odd `L`.

**Scope.** Two space dimensions and the group `ℤ₂`. Topological order means here four levels that
are exponentially close in `L` *and* a gap above them that is uniform in `L`, for all large `L`. The
theorem says that these cannot hold together at the critical point; it does not say which of them
fails. The spectrum at the critical point is not determined.

## Main results

* `LGT.Z2.exists_topologicalOrder_iff` — topological order holds if and only if `κ < l |β|`.
* `LGT.Z2.not_hasTopologicalOrder_of` — the critical point.
-/

open Finset Filter LGT.Ising LGT.FieldResponse

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement

local notation "ℤ₂" => Multiplicative (ZMod 2)

variable {L : ℕ} [NeZero L]

/-- **The gap above four levels is a gap of the even states** of the dual Ising model: if there are
four independent eigenvectors, one for each pair of values of the 't Hooft loops, and all
gauge-invariant eigenvectors with an energy below `E₀ + g` are combinations of them, then the even
states of the periodic dual model have the gap `g`. -/
theorem hasEvenGap_of_levels {κ b g E₀ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (hE₀ : IsLowestEnergy L κ b E₀) {E : ℤˣ × ℤˣ → ℝ}
    {ψ : ℤˣ × ℤˣ → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)}
    (hli : LinearIndependent ℂ ψ) (hE1 : E 1 = E₀)
    (hψ : ∀ s, (couplings (L := L) κ b).interaction.hamiltonian (ψ s) = (E s : ℂ) • ψ s ∧
      ∀ w, tHooftLoop L w (ψ s) = ((sectorSign s w : ℤ) : ℂ) • ψ s)
    (hlow : ∀ φ ∈ (system (L := L)).physical, φ ≠ 0 → ∀ μ : ℂ,
      (couplings (L := L) κ b).interaction.hamiltonian φ = μ • φ →
        ∃ x : ℝ, μ = x ∧ E₀ ≤ x ∧ (x < E₀ + g → φ ∈ Submodule.span ℂ (Set.range ψ))) :
    HasEvenGap L κ b g := by
  intro i₀ hi₀ f hf hf0
  have hM := isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) κ b
  have htop := isGreatest_of_isLowestEnergy hκ hb hE₀
  have hΛ : hM.eigenvalues i₀ = -E₀ - b * L ^ 2 :=
    le_antisymm (htop.2 ⟨i₀, rfl⟩) (by obtain ⟨j, hj⟩ := htop.1; exact hj ▸ hi₀ j)
  have hlt := (twistedMatrix_top (l := L) (fun _ ↦ 1) κ hb hi₀).1
  have hone : (torusSign ![(1 : ℤˣ × ℤˣ).2, (1 : ℤˣ × ℤˣ).1] :
      (Fin 2 → ZMod L) × Fin 2 → ℤˣ) = fun _ ↦ 1 := by
    have h1 : (![(1 : ℤˣ × ℤˣ).2, (1 : ℤˣ × ℤˣ).1] : Fin 2 → ℤˣ) = 1 := by
      funext i
      fin_cases i <;> rfl
    rw [h1, torusSign_one]
  -- the levels that `f` contains
  have key : ∀ i, i ≠ i₀ → hM.realCoefficient f i = 0 ∨
      hM.eigenvalues i ≤ hM.eigenvalues i₀ - g := by
    intro i hi
    by_contra! hcon
    obtain ⟨hc, hgi⟩ := hcon
    set o : ((Fin 2 → ZMod L) → ℤ₂) → ℝ :=
      fun U ↦ hM.eigenfunction i U + hM.eigenfunction i (flipAll U) with ho
    have ho1 : ∀ U, o (flipAll U) = o U := fun U ↦ by
      simp only [ho, flipAll_flipAll, add_comm]
    have ho0 : o ≠ 0 := fun h0 ↦ hc (by
      have h4 : ∑ U, hM.eigenfunction i (flipAll U) * f U = ∑ U, hM.eigenfunction i U * f U := by
        rw [← sum_flipAll]
        simp only [flipAll_flipAll, hf]
      have h5 : ∑ U, o U * f U = 2 * hM.realCoefficient f i := by
        rw [Matrix.IsHermitian.realCoefficient]
        simp only [ho, add_mul, sum_add_distrib, h4]
        ring
      rw [h0] at h5
      simp only [Pi.zero_apply, zero_mul, sum_const_zero] at h5
      linarith)
    have ho3 : ∀ U, (periodicMatrix L κ b).mulVec o U = hM.eigenvalues i * o U := fun U ↦ by
      have h1 : o = hM.eigenfunction i + fun U ↦ hM.eigenfunction i (flipAll U) := rfl
      have h2 := hM.mulVec_eigenfunction i
      rw [h1, Matrix.mulVec_add, Pi.add_apply, mulVec_flipAll]
      change ((twistedMatrix _ κ b).mulVec _) U + ((twistedMatrix _ κ b).mulVec _) (flipAll U) = _
      rw [h2]
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
      ring
    -- the state of the gauge theory
    set y : DualSpace (ZMod L × ZMod L) := dualFourierEquiv.symm fun U ↦ (o U : ℂ) with hy
    have hyf : dualFourier y = fun U ↦ (o U : ℂ) := dualFourierEquiv.apply_symm_apply _
    have hyc : y ∈ dualConstraint L := mem_dualConstraint_of_even fun U ↦ by
      rw [hyf]
      dsimp only
      rw [ho1]
    have hy0 : y ≠ 0 := fun h0 ↦ ho0 (by
      rw [h0, map_zero] at hyf
      funext U
      exact Complex.ofReal_eq_zero.1 (congrFun hyf U).symm)
    have hev : twistedDualHamiltonian 1 κ b y =
        ((-hM.eigenvalues i - b * L ^ 2 : ℝ) : ℂ) • y := by
      rw [mulVec_dualFourier, hone, hyf]
      funext U
      have h1 : ((periodicMatrix L κ b).map ((↑) : ℝ → ℂ)).mulVec (fun U ↦ (o U : ℂ)) U =
          (((periodicMatrix L κ b).mulVec o U : ℝ) : ℂ) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
        push_cast
        rfl
      refine h1.trans ?_
      rw [ho3, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    set φ := torusDualityMap 1 y with hφ
    have hφ0 : φ ≠ 0 := fun h0 ↦ hy0 (torusDualityMap_injective 1 hyc h0)
    have hH : (couplings (L := L) κ b).interaction.hamiltonian φ =
        ((-hM.eigenvalues i - b * L ^ 2 : ℝ) : ℂ) • φ := by
      have h1 := LinearMap.congr_fun (hamiltonian_comp_torusDualityMap (L := L) 1 κ b) y
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hev, map_smul] at h1
      exact h1
    obtain ⟨x, hx, -, hspan⟩ := hlow φ (torusDualityMap_mem_physical 1 _) hφ0 _ hH
    have hx' : -hM.eigenvalues i - b * L ^ 2 = x := by exact_mod_cast hx
    obtain ⟨c, hcφ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hspan (by linarith))
    -- only the sector without flux contributes
    have hT : ∀ w, tHooftLoop L w φ = ((sectorSign 1 w : ℤ) : ℂ) • φ := fun w ↦
      LinearMap.congr_fun (tHooftLoop_comp_torusDualityMap w 1) y
    have hcs : ∀ s, s ≠ 1 → c s = 0 := fun s hs ↦ by
      obtain ⟨w, hw⟩ : ∃ w, sectorSign s w ≠ sectorSign 1 w := by
        have h1 : ∀ s s' : ℤˣ × ℤˣ, s' ≠ s → ∃ w, sectorSign s' w ≠ sectorSign s w := by
          unfold sectorSign signPairing
          decide
        exact h1 1 s hs
      have h1 := hT w
      rw [← hcφ, map_sum, smul_sum] at h1
      simp only [map_smul, (hψ _).2] at h1
      have h2 : ∑ s', (c s' * (((sectorSign s' w : ℤ) : ℂ) - ((sectorSign 1 w : ℤ) : ℂ))) • ψ s' =
          0 := by
        rw [← sub_eq_zero, ← sum_sub_distrib] at h1
        rw [← h1]
        refine sum_congr rfl fun s' _ ↦ ?_
        module
      have h3 := Fintype.linearIndependent_iff.1 hli _ h2 s
      refine (mul_eq_zero.1 h3).resolve_right fun h4 ↦ hw ?_
      exact Units.ext (by exact_mod_cast sub_eq_zero.1 h4)
    have h1 : φ = c 1 • ψ 1 := by
      rw [← hcφ]
      exact sum_eq_single 1 (fun s _ hs ↦ by rw [hcs s hs, zero_smul])
        fun h ↦ (h (mem_univ _)).elim
    have h2 : (couplings (L := L) κ b).interaction.hamiltonian φ = (E₀ : ℂ) • φ := by
      rw [h1, map_smul, (hψ 1).1, hE1, smul_comm]
    rw [hH] at h2
    have h3 : -hM.eigenvalues i - b * L ^ 2 = E₀ := by
      exact_mod_cast smul_left_injective ℂ hφ0 h2
    have h4 := hlt i hi
    linarith
  -- the energy of `f`
  rw [form, hM.sum_mul_mulVec, hM.sum_sq, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hi : i = i₀
  · rw [hi, hf0]
    simp
  · rcases key i hi with h | h
    · rw [h]
      simp
    · exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

/-- **No topological order** where the finite criterion fails at all larger couplings. -/
theorem not_hasTopologicalOrder_of {a β : ℝ} (ha : 0 < a) (hβ : β < 0)
    (hno : ∀ a' > a, ¬ HasFiniteCriterion a' β) : ¬ HasTopologicalOrder a (-(2 * β)) := by
  rintro ⟨C, c, g, hc, hg, L₀, h⟩
  have hb : 0 < -(2 * β) := by linarith
  obtain ⟨K, hK, hK₀⟩ := ((eventually_lt_seam_energy C ha hβ hno hg hc).and
    (eventually_ge_atTop L₀)).exists
  obtain ⟨E₀, E, ψ, hli, hE1, hψ, hlow⟩ := h (2 * K + 1) (by omega)
  have hE₀ : IsLowestEnergy (2 * K + 1) a (-(2 * β)) E₀ := by
    refine ⟨⟨ψ 1, (hψ 1).1, hli.ne_zero 1, ?_⟩, fun φ hφ hφ0 μ hμ ↦ ?_⟩
    · rw [(hψ 1).2.1, hE1]
    · obtain ⟨x, hx, hE, -⟩ := hlow φ hφ hφ0 μ hμ
      exact ⟨x, hx, hE⟩
  have hgap := hasEvenGap_of_levels ha.le hb hE₀ hli hE1
    (fun s ↦ ⟨(hψ s).2.1, (hψ s).2.2.1⟩) hlow
  -- the state with one flux
  obtain ⟨h1, h2, h3, -, h4⟩ := hψ (-1, 1)
  obtain ⟨x, hx, hxsum, hev, s₀, hs₀⟩ := exists_components a (-(2 * β)) h1 (hli.ne_zero _) h2
  have hs0 : s₀ = (-1, 1) := by
    by_contra hne
    refine hs₀ (components_eq_zero hx (s := (-1, 1)) (fun w ↦ ?_) hne)
    rw [hxsum]
    exact h3 w
  subst hs0
  obtain ⟨i, hi, -⟩ := eq_smul_sectorState (-1, 1) hs₀ (hev _)
  have h5 := hK hgap _ (isGreatest_of_isLowestEnergy ha.le hb hE₀) ![(1 : ℤˣ), -1] 1 rfl i
  have h6 : E (-1, 1) = -sectorEigenvalue (L := 2 * K + 1) a (-(2 * β)) ![(1 : ℤˣ), -1] i -
      -(2 * β) * ((2 * K + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hi
  linarith

/-- **The phases of the `ℤ₂` gauge theory in two space dimensions**, `H = a Σ_e (1 - X_e) -
2 |β| Σ_p W_p` on the gauge-invariant states of the `L × L` torus. There is one number
`l ∈ (0, ∞)` such that for all `a > 0`, `β < 0`

* there is topological order if and only if `a < l |β|`;
* for `a < l |β|` a reversed plaquette costs an energy that is uniform in `L`, and the energy of two
  static charges is bounded;
* for `a > l |β|` the electric flux around the torus has an energy proportional to `L`, for even
  `L`, and static charges are linearly confined on large tori. -/
theorem exists_topologicalOrder_iff : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
    (a < l * |β| → HasFrustrationGap a (2 * |β|) ∧ HasBoundedEnergy a β) ∧
    (l * |β| < a → HasFluxTension a (2 * |β|) ∧ HasLinearEnergyLimit a β) := by
  obtain ⟨l, hl, h⟩ := exists_sharp_phases
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨⟨fun h1 ↦ ?_, fun h1 ↦ ((h ha hβ).1 h1).1⟩,
    fun h1 ↦ ((h ha hβ).1 h1).2, fun h1 ↦ ⟨((h ha hβ).2.1 h1).1, ((h ha hβ).2.1 h1).2.2⟩⟩⟩
  by_contra! h2
  rw [abs_of_neg hβ, mul_neg] at h1
  refine not_hasTopologicalOrder_of ha hβ (fun a' ha' hcrit ↦ ?_) h1
  have ha'0 : 0 < a' := ha.trans ha'
  exact (hcrit.hasBoundedEnergy ha'0.le hβ).not_hasLinearEnergyLimit
    ((h ha'0 hβ).2.1 (h2.trans_lt ha')).2.2

end LGT.Z2

end
