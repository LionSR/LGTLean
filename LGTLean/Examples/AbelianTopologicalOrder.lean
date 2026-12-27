/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianPottsDuality
import LGTLean.Net.SpaceTimeCritical
import LGTLean.Net.TwistedPottsLevels

/-!
# Topological levels up to the critical point for every finite abelian gauge group

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`, `a, b > 0`, on the gauge-invariant states of the `L × L`
torus, for a finite abelian group `G` with `q` elements; `P_e` is the projection of a link on zero
flux and `Q_p` that of a plaquette on trivial holonomy.

**Levels and gap** (`LGT.AbelianPotts.HasTopologicalLevels`): there are `C` and `c, g > 0`
independent of `L`, such that for all large `L` there are `q²` linearly independent gauge-invariant
eigenvectors `ψ_γ`, one in each sector `γ` of the electric flux, with energies `E_γ` that differ by
at most `C e^{-cL}`, and every gauge-invariant eigenvector with an energy below `E_γ + g`, `γ = 1`,
is a linear combination of the `ψ_γ`. So the low energies are exactly `q²`, with multiplicity.

* `LGT.AbelianPotts.hasTopologicalLevels_of_hasDecay`: this holds if the random clusters of the
  dual Potts model with `q` colours decay exponentially (`LGT.SpaceTime.HasDecay`).
* `LGT.AbelianPotts.exists_criticalCoupling`: **for every `b > 0` there is `a_c ∈ (0, ∞)` such that
  the clusters decay and this holds for every `0 < a < a_c`; and for every `a > a_c` the clusters
  have long-range order with a wired boundary, `θ_n ≥ κ (a - a_c)` for all `n`**, with one `κ > 0`
  for all `a` in a bounded interval, all `n` and all large numbers of time steps.

**What `a_c` is.** The statement determines it by the decay of the clusters below and not above. That
the levels split for `a > a_c` is not proved here, so `a_c` is a lower bound for the end of the
phase with these levels. That no local operator distinguishes the levels is not proved here either. For `ℤ₂` the
splitting is known (`LGTLean/Examples/Z2Square/CriticalPoint.lean`); the two numbers are not
compared here. Nothing is said at `a = a_c`.

*Proof.* The duality `LGT.AbelianPotts.duality` maps every flux sector to the Potts model with a
twist, on the functions that are invariant under the global group. There is one lowest level for
each twist (`LGT.TwistedPotts.exists_lowest`), and the sharpness is
`LGT.SpaceTime.exists_criticalPoint`.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianPotts

open AbelianDuality GroupElement TwistedPotts

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

variable (G) in
/-- **The `q²` levels and the gap.** See the module docstring. -/
def HasTopologicalLevels (a b : ℝ) : Prop :=
  ∃ C c g : ℝ, 0 < c ∧ 0 < g ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
    ∃ (E : Dual G × Dual G → ℝ) (ψ : Dual G × Dual G → TorusState G L L),
      LinearIndependent ℂ ψ ∧
      (∀ γ, ψ γ ∈ (pureSystem (𝕜 := ℂ) (regularRep ℂ G) (rectangularTorus L L)).physical ∧
        groupFun G _ _ (ψ γ) ∈ fluxSector L L γ ∧
        projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b (ψ γ) =
          (E γ : ℂ) • ψ γ ∧ |E γ - E 1| ≤ C * Real.exp (-(c * L))) ∧
      ∀ φ ∈ (pureSystem (𝕜 := ℂ) (regularRep ℂ G) (rectangularTorus L L)).physical, ∀ z : ℂ,
        φ ≠ 0 → projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b φ =
          z • φ → z.re < E 1 + g → φ ∈ Submodule.span ℂ (Set.range ψ)

/-! ### The parts in the flux sectors -/

variable {M N : ℕ} [NeZero M] [NeZero N]

theorem gaugeHamiltonian_translate (a b : ℂ) (f : (TorusLink M N → G) → ℂ) {w : TorusLink M N → G}
    (hw : flux (torusPlaquettes M N) w = 1) (g : TorusLink M N → G) :
    gaugeHamiltonian a b (fun g ↦ f (w * g)) g = gaugeHamiltonian a b f (w * g) := by
  simp only [gaugeHamiltonian]
  have h1 : ∀ e, ∑ h, f (w * Function.update g e h) = ∑ h, f (Function.update (w * g) e h) :=
    fun e ↦ by
      refine Fintype.sum_equiv (Equiv.mulLeft (w e)) _ _ fun h ↦ congrArg f (funext fun e' ↦ ?_)
      by_cases he : e' = e
      · subst he
        simp
      · simp [he]
  have h2 : flux (torusPlaquettes M N) (w * g) = flux (torusPlaquettes M N) g := by
    rw [map_mul, hw, one_mul]
  simp only [h1, h2]

variable (M N) in
/-- The Hamiltonian on the wave functions as a linear map. -/
def gaugeHamiltonianLinear (a b : ℂ) : Module.End ℂ ((TorusLink M N → G) → ℂ) :=
  (groupFun G (ZMod M × ZMod N) (TorusLink M N)).toLinearMap ∘ₗ
    projectionHamiltonian G (rectangularTorus M N) (torusPlaquettes M N) a b ∘ₗ
      (groupFun G (ZMod M × ZMod N) (TorusLink M N)).symm.toLinearMap

theorem gaugeHamiltonianLinear_apply (a b : ℂ) (f : (TorusLink M N → G) → ℂ) :
    gaugeHamiltonianLinear M N a b f = gaugeHamiltonian a b f := by
  change groupFun G _ _ (projectionHamiltonian G _ _ a b ((groupFun G _ _).symm f)) = _
  rw [groupFun_projectionHamiltonian, LinearEquiv.apply_symm_apply]

/-- The Hamiltonian preserves the flux sectors. -/
theorem gaugeHamiltonian_sectorPart (γ : Dual G × Dual G) (a b : ℂ)
    (f : (TorusLink M N → G) → ℂ) :
    gaugeHamiltonian a b (sectorPart γ f) = sectorPart γ (gaugeHamiltonian a b f) := by
  have h1 : sectorPart γ f = ((Fintype.card G : ℂ) ^ 2)⁻¹ • ∑ x, ∑ y, (chr γ.1 x⁻¹ * chr γ.2 y⁻¹) •
      fun g ↦ f (windingLoop 0 0 x y * g) := by
    funext g
    simp only [sectorPart, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [← gaugeHamiltonianLinear_apply, h1]
  simp only [map_smul, map_sum, gaugeHamiltonianLinear_apply]
  funext g
  simp only [sectorPart, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [gaugeHamiltonian_translate a b f (flux_windingLoop 0 0 x y)]

theorem sectorPart_smul (γ : Dual G × Dual G) (z : ℂ) (f : (TorusLink M N → G) → ℂ) :
    sectorPart γ (z • f) = z • sectorPart γ f := by
  funext g
  simp only [sectorPart, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring

/-! ### Levels and gap -/

/-- **The levels and the gap, where the clusters of the dual model decay.** -/
theorem hasTopologicalLevels_of_hasDecay {a b c : ℝ} (H : SpaceTime.HasDecay (Dual G) 2 a b c)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : HasTopologicalLevels G a b := by
  obtain ⟨Δ, c', hΔ, hc', L₀, h⟩ := TwistedPotts.exists_lowest H ha hb hc
  obtain ⟨L₁, hL₁⟩ := Filter.eventually_atTop.1
    (SpaceTime.eventually_mul_pow_le hc' (2 / Δ) 0)
  refine ⟨2, c', Δ / 2, hc', by positivity, max L₀ L₁, fun L _ hL ↦ ?_⟩
  have hsmall := hL₁ L ((le_max_right _ _).trans hL)
  simp only [pow_zero, mul_one, zero_mul, neg_zero, Real.exp_zero] at hsmall
  rw [div_mul_eq_mul_div, div_le_one hΔ] at hsmall
  obtain ⟨E₀, hE₀⟩ := h L ((le_max_left _ _).trans hL)
  choose φ hφinv hφ0 E hE hHφ hgap using hE₀
  have hE' := fun γ ↦ abs_le.1 (hE γ)
  set F := groupFun G (ZMod L × ZMod L) (TorusLink L L) with hF
  have hsec : ∀ γ, F (stateMap γ (φ γ)) ∈ fluxSector L L γ := fun γ ↦ by
    rw [hF, groupFun_stateMap]
    exact dualMap_mem_fluxSector γ (φ γ)
  have hne : ∀ γ, F (stateMap γ (φ γ)) ≠ 0 := fun γ h0 ↦ by
    rw [hF, groupFun_stateMap] at h0
    refine hφ0 γ (dualMap_injOn γ (hφinv γ) (Submodule.zero_mem _) ?_)
    rw [h0, map_zero]
  refine ⟨E, fun γ ↦ stateMap γ (φ γ), ?_, fun γ ↦ ⟨mem_physical_iff.2 (hsec γ).1, hsec γ, ?_, ?_⟩,
    fun f hf z hf0 hz hlt ↦ ?_⟩
  · -- different sectors are orthogonal
    refine LinearIndependent.of_comp F.toLinearMap (Fintype.linearIndependent_iff.2
      fun k hk γ ↦ ?_)
    have h1 : dot (F (stateMap γ (φ γ))) (∑ γ', k γ' • F (stateMap γ' (φ γ'))) = 0 := by
      have h2 : ∑ γ', k γ' • F (stateMap γ' (φ γ')) = 0 := hk
      rw [h2]
      simp [dot]
    have h2 : dot (F (stateMap γ (φ γ))) (∑ γ', k γ' • F (stateMap γ' (φ γ'))) =
        ∑ γ', k γ' * dot (F (stateMap γ (φ γ))) (F (stateMap γ' (φ γ'))) := by
      simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun γ' _ ↦ sum_congr rfl fun g _ ↦ by ring
    rw [h2, sum_eq_single γ (fun γ' _ hγ' ↦ by
      rw [dot_eq_zero_of_ne hγ'.symm (hsec γ) (hsec γ'), mul_zero]) fun h ↦
        (h (mem_univ _)).elim] at h1
    exact (mul_eq_zero.1 h1).resolve_right fun h3 ↦ hne γ (dot_self_eq_zero h3)
  · rw [(duality γ a b).1, hHφ, map_smul]
  · rw [abs_le]
    constructor <;> linarith [hE' γ, hE' 1, (hE' γ).1, (hE' γ).2, (hE' 1).1, (hE' 1).2]
  · -- the other eigenvectors
    have hf1 : F f ∈ gaugeInvariant G L L := mem_physical_iff.1 hf
    have hHf : gaugeHamiltonian a b (F f) = z • F f := by
      rw [hF, ← groupFun_projectionHamiltonian, hz, map_smul]
    have key : ∀ γ, F.symm (sectorPart γ (F f)) ∈ Submodule.span ℂ
        (Set.range fun γ ↦ stateMap γ (φ γ)) := fun γ ↦ by
      obtain ⟨φ', hφ', h1⟩ := exists_dualMap_eq (sectorPart_mem γ hf1)
      have h2 : dualMap γ (hamiltonian γ a b φ') = dualMap γ (z • φ') := by
        rw [← gaugeHamiltonian_dualMap, h1, gaugeHamiltonian_sectorPart, hHf, sectorPart_smul,
          map_smul, h1]
      have h3 := dualMap_injOn γ (hamiltonian_mem_invariant γ a b hφ')
        (Submodule.smul_mem _ z hφ') h2
      by_cases h0 : φ' = 0
      · rw [← h1, h0, map_zero, map_zero]
        exact Submodule.zero_mem _
      · obtain ⟨k, rfl⟩ := hgap γ φ' z h0 h3 (by linarith [(hE' 1).2])
        have h4 : F.symm (sectorPart γ (F f)) = k • stateMap γ (φ γ) := by
          rw [← h1, map_smul, map_smul]
          rfl
        rw [h4]
        exact Submodule.smul_mem _ k (Submodule.subset_span ⟨γ, rfl⟩)
    have h1 : f = ∑ γ, F.symm (sectorPart γ (F f)) := by
      rw [← map_sum, sum_sectorPart, LinearEquiv.symm_apply_apply]
    rw [h1]
    exact Submodule.sum_mem _ fun γ _ ↦ key γ

/-- The levels and the gap for a multiple of the Hamiltonian. -/
theorem HasTopologicalLevels.of_mul {a b r : ℝ} (hr : 0 < r)
    (H : HasTopologicalLevels G (r * a) (r * b)) : HasTopologicalLevels G a b := by
  obtain ⟨C, c, g, hc, hg, L₀, h⟩ := H
  refine ⟨C / r, c, g / r, hc, by positivity, L₀, fun L _ hL ↦ ?_⟩
  obtain ⟨E, ψ, h1, h2, h3⟩ := h L hL
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hH : ∀ φ : TorusState G L L, projectionHamiltonian G (rectangularTorus L L)
      (torusPlaquettes L L) ((r * a : ℝ) : ℂ) ((r * b : ℝ) : ℂ) φ =
        (r : ℂ) • projectionHamiltonian G (rectangularTorus L L) (torusPlaquettes L L) a b φ :=
    fun φ ↦ by
      rw [projectionHamiltonian_eq, projectionHamiltonian_eq]
      push_cast
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul]
  refine ⟨fun γ ↦ E γ / r, ψ, h1, fun γ ↦ ?_, fun φ hφ z hφ0 hz hlt ↦ ?_⟩
  · obtain ⟨h4, h5, h6, h7⟩ := h2 γ
    refine ⟨h4, h5, ?_, ?_⟩
    · rw [hH] at h6
      have h8 := congrArg ((r : ℂ)⁻¹ • ·) h6
      simp only [smul_smul, inv_mul_cancel₀ hr', one_smul] at h8
      rw [h8]
      congr 1
      push_cast
      field_simp
    · rw [← sub_div, abs_div, abs_of_pos hr, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h7 hr.le
  · refine h3 φ hφ (r * z) hφ0 (by rw [hH, hz, smul_smul]) ?_
    rw [Complex.re_ofReal_mul]
    rw [← add_div, lt_div_iff₀ hr] at hlt
    linarith

/-- **The levels and the gap up to the critical point, for every finite abelian group.** For every
`b > 0` there is `a_c > 0` such that, for the random clusters of the dual Potts model with the
couplings `b e^t` in space and `b e^{-t}` in time, `t = log(a/b)/2`, which are `√(b/a)` times `a`
and `b`,

* for `0 < a < a_c` the clusters decay exponentially (`LGT.SpaceTime.Decays`), and the gauge theory
  `a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)` has the `|G|²` levels and the gap;
* for `a > a_c` the clusters do not decay, and they have long-range order with a wired boundary, at
  least linear in `a - a_c`: for every `A > a_c` there is `κ > 0` such that for all `a_c < a ≤ A`
  and every `n`, for all large numbers `m + 1` of time steps in a unit of time and all large tori,
  the probability of a connection to the distance `n` is at least `κ (a - a_c)`.

So `a_c` is unique. The constants of the levels depend on `a`, `b` and `G`. -/
theorem exists_criticalCoupling {b : ℝ} (hb : 0 < b) : ∃ ac : ℝ, 0 < ac ∧
    (∀ a, 0 < a → a < ac → HasTopologicalLevels G a b ∧
      SpaceTime.Decays (Dual G) 2 (Fintype.card (Dual G)) b b (Real.log (a / b) / 2)) ∧
    ∀ A, ac < A → ∃ κ : ℝ, 0 < κ ∧ ∀ a, ac < a → a ≤ A →
      ¬SpaceTime.Decays (Dual G) 2 (Fintype.card (Dual G)) b b (Real.log (a / b) / 2) ∧
      ∀ n : ℕ, ∀ᶠ m : ℕ in Filter.atTop, ∀ (M T : ℕ) [NeZero M] [NeZero T],
        SpaceTime.IsLarge M T ((m : ℝ) + 1) (2 * n : ℕ) →
          κ * (a - ac) ≤ SpaceTime.curveProb (Dual G) 2 M T (Fintype.card (Dual G)) b b (m + 1) n
            (Real.log (a / b) / 2) := by
  have hq : (0 : ℝ) < Fintype.card (Dual G) := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨tc, h1, h2⟩ := SpaceTime.exists_criticalPoint (Dual G) (d := 2) (by norm_num) hq hb hb
  have hac : 0 < b * Real.exp (2 * tc) := mul_pos hb (Real.exp_pos _)
  refine ⟨b * Real.exp (2 * tc), hac, fun a ha hlt ↦ ?_, fun A hA ↦ ?_⟩
  · set t := Real.log (a / b) / 2 with ht
    have ht2 : Real.exp t * Real.exp t = a / b := by
      rw [← Real.exp_add, ht, add_halves, Real.exp_log (div_pos ha hb)]
    have htc : t < tc := by
      rw [ht, div_lt_iff₀ two_pos, Real.log_lt_iff_lt_exp (div_pos ha hb), div_lt_iff₀ hb,
        mul_comm tc, mul_comm _ b]
      exact hlt
    refine ⟨?_, h1 t htc⟩
    obtain ⟨c, hc, h3⟩ := SpaceTime.Decays.exists_hasDecay hb hb (h1 t htc)
    refine HasTopologicalLevels.of_mul (r := Real.exp (-t)) (Real.exp_pos _) ?_
    have h4 : Real.exp (-t) * a = b * Real.exp t := by
      have h5 : a = b * (Real.exp t * Real.exp t) := by rw [ht2]; field_simp
      rw [h5, Real.exp_neg]
      field_simp
    rw [h4, mul_comm _ b]
    exact hasTopologicalLevels_of_hasDecay h3 (mul_pos hb (Real.exp_pos _))
      (mul_pos hb (Real.exp_pos _)) hc
  · have hA0 := hac.trans hA
    set s := Real.log (A / b) / 2 with hs
    set K := SpaceTime.curveConst 2 (Fintype.card (Dual G)) b b s with hK
    have hK0 : 0 < K := SpaceTime.curveConst_pos hq hb s
    refine ⟨K / 6 / (2 * A), by positivity, fun a hlt hle ↦ ?_⟩
    have ha := hac.trans hlt
    set t := Real.log (a / b) / 2 with ht
    have htc : tc < t := by
      rw [ht, lt_div_iff₀ two_pos, Real.lt_log_iff_exp_lt (div_pos ha hb), lt_div_iff₀ hb,
        mul_comm tc, mul_comm _ b]
      exact hlt
    have hts : t ≤ s := by
      have := Real.log_le_log (div_pos ha hb) (div_le_div_of_nonneg_right hle hb.le)
      linarith
    have hlog : a - b * Real.exp (2 * tc) ≤ 2 * a * (t - tc) := by
      have h3 := Real.add_one_le_exp (2 * tc - 2 * t)
      have h4 : a * Real.exp (2 * tc - 2 * t) = b * Real.exp (2 * tc) := by
        have h5 : Real.exp (2 * t) = a / b := by
          rw [ht, mul_div_cancel₀ _ two_ne_zero, Real.exp_log (div_pos ha hb)]
        rw [Real.exp_sub, h5]
        field_simp
      nlinarith [mul_le_mul_of_nonneg_left h3 ha.le]
    refine ⟨(h2 t htc).1, fun n ↦ ((h2 t htc).2 n).mono fun m hm M T _ _ hL ↦
      le_trans ?_ (hm M T hL)⟩
    have h6 : a - b * Real.exp (2 * tc) ≤ 2 * A * (t - tc) :=
      hlog.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    calc K / 6 / (2 * A) * (a - b * Real.exp (2 * tc))
        ≤ K / 6 / (2 * A) * (2 * A * (t - tc)) := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = K / 6 * (t - tc) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (SpaceTime.curveConst_anti hq hb hb hts) (by norm_num))
          (by linarith)

end LGT.AbelianPotts

end
