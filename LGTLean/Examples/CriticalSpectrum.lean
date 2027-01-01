/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CriticalThermalTraces
import LGTLean.Examples.LargeAbelianOrder

/-!
# The physical spectrum at the large abelian transition

The finite-size assertion proposed in §4.3 of
`docs/conjectures/large_group_quantum_transition.md`, for **even** sides.
For background on the cyclic projection model see Kogut and Sinclair,
Phys. Rev. D 23 (1981), 2967, §II (2.2), (2.8), (2.11). Their series
comparison in §III is not a spectral assumption or a finite-size theorem.

The temperature scale depends on the group and on the overall energy
scale. The critical *coupling* is fixed, independent of the size and of
the three temperatures. Eigenvalues are counted with multiplicity.
-/

open Filter Topology

noncomputable section

namespace LGT.AbelianPotts

open SpaceTime HistoryCells GroupElement AbelianDuality

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {M : ℕ} [NeZero M]
  {a b u lam : ℝ} {e : ℝ → ℝ}

/-- Complete orthogonal physical bases, with exactly two low levels in
zero flux and one in each remaining sector. All share an extensive energy
reference `M² e₀`. For positive `g` the gap above this band is at least
`3g/4`. -/
def HasCriticalBand (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G] (M : ℕ)
    [NeZero M] (a b e₀ g : ℝ) : Prop :=
  ∃ (J : Dual G × Dual G → Finset ((Fin 2 → ZMod M) → Dual G))
    (ψ : ∀ γ, J γ → TorusState G M M) (E : ∀ γ, J γ → ℝ) (S : ∀ γ, Finset (J γ)),
    (∑ γ, (S γ).card) = Fintype.card G ^ 2 + 1 ∧
    (let f := fun i : Σ γ, J γ ↦ groupFun G _ _ (ψ i.1 i.2)
     LinearIndependent ℂ f ∧ ∀ φ : TorusState G M M,
       φ ∈ (pureSystem (𝕜 := ℂ) (regularRep ℂ G) (rectangularTorus M M)).physical ↔
       groupFun G _ _ φ ∈ Submodule.span ℂ (Set.range f)) ∧
    ∀ γ, FluxSpectrum M γ a b (ψ γ) (E γ) ∧
      (S γ).card = (if γ = 1 then 2 else 1) ∧
      (∀ i ∈ S γ, |E γ i - M ^ 2 * e₀| ≤ g / 4 * Real.exp (-(M : ℝ) / 4096)) ∧
      ∀ i ∉ S γ, M ^ 2 * e₀ + g ≤ E γ i

/-- Remove the temperature multiplier from a physical basis. -/
theorem FluxSpectrum.of_mul {γ : Dual G × Dual G} {J : Type*} {ψ : J → TorusState G M M}
    {E : J → ℝ} (h : FluxSpectrum M γ (u * a) (u * b) ψ E) (hu : 0 < u) :
    FluxSpectrum M γ a b ψ (fun i ↦ E i / u) := by
  refine ⟨h.orthogonal, fun i ↦ ?_, h.complete⟩
  have h1 := h.eigen i
  rw [projectionHamiltonian_eq] at h1 ⊢
  have hu' := Complex.ofReal_ne_zero.mpr hu.ne'
  push_cast at h1 ⊢
  apply smul_right_injective _ hu'
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul,
    mul_div_cancel₀ _ hu'] at h1 ⊢
  exact h1

private theorem eventually_spectral_error (q : ℝ) (hq : 0 ≤ q) :
    ∀ᶠ M : ℕ in atTop, let x := (M : ℝ)
      let δ := Real.exp (-x / 1024)
      let ε := Real.exp (-x / 512)
      ε + Real.exp (-x / 64) * (q + 1 + ε) ≤ δ ∧ δ ≤ 1 / 100 ∧
      16 * δ ≤ Real.exp (-x * (1 / 2048)) ∧
      2 * Real.sqrt (8 * δ) / x ≤ 1 / 2048 / 4 * Real.exp (-x / 4096) := by
  filter_upwards [eventually_exp_const_le (by norm_num : (0 : ℝ) < 512)
      (by norm_num : (512 : ℝ) < 1024) (q + 3),
    eventually_exp_small (by norm_num : (0 : ℝ) < 1024) (by norm_num : (0 : ℝ) < 1 / 100),
    eventually_exp_const_le (by norm_num : (0 : ℝ) < 1024)
      (by norm_num : (1024 : ℝ) < 2048) 16,
    eventually_exp_const_le (by norm_num : (0 : ℝ) < 1024)
      (by norm_num : (1024 : ℝ) < 2048) (8 * 16384 ^ 2),
    eventually_ge_atTop 1] with M h₁ h₂ h₃ h₄ hm
  have hx : 1 ≤ (M : ℝ) := by exact_mod_cast hm
  refine ⟨le_trans ?_ h₁, h₂, by rwa [← div_eq_mul_one_div], ?_⟩
  · have h := mul_le_mul (Real.exp_le_exp.mpr (by linarith only [hx] :
        -(M : ℝ) / 64 ≤ -M / 512))
        (add_le_add_right (Real.exp_le_one_iff.mpr (show -(M : ℝ) / 512 ≤ 0 by linarith)) (q + 1))
        (by positivity) (Real.exp_pos _).le
    linarith only [h]
  · have h : Real.sqrt (8 * Real.exp (-(M : ℝ) / 1024)) ≤
        Real.exp (-(M : ℝ) / 4096) / 16384 := by
      rw [Real.sqrt_le_iff, div_pow, sq, ← Real.exp_add, show -(M : ℝ) / 4096 +
        -M / 4096 = -M / 2048 by ring]
      exact ⟨by positivity, by linarith only [h₄]⟩
    refine (div_le_self (by positivity) hx).trans ?_
    linarith only [h]

/-- Spectral conclusion from the bulk slopes alone, with explicit gap
scale `1 / (2048 u)` when the shortest slab has length `u`. -/
theorem eventually_critical_band [Nontrivial (Dual G)] (hs : HasCornerSlopes G lam)
    (hlam : 0 < lam) (hlam' : lam < 4 / 5) (he : IsBulkEnergy G a e)
    (ha : 0 < a) (hcrit : a = lam * b)
    (hG : IsLargeOrderFor (Fintype.card G) 8) (hq : 1 ≤ Real.log (Fintype.card G))
    (hu : u * a = 8 * Real.log (Fintype.card G)) :
    ∀ᶠ j : ℕ in atTop, ∀ [NeZero j], HasCriticalBand G (2 * j) a b (e b) (1 / 2048 / u) := by
  classical
  have hu' : 0 < u := pos_of_mul_pos_left (by rw [hu]; linarith) ha.le
  filter_upwards [eventually_threeTraces hs hlam hlam' he ha hcrit hG hq hu,
    tendsto_two_mul.eventually (eventually_spectral_error (Fintype.card G) (by positivity))]
    with j h h' inst
  obtain ⟨hd, hδ, hg, hlow⟩ := h'
  have hall := exists_critical_levels_of_two_traces (fun k hk hk' ↦ (h k hk hk').1)
    (fun k hk hk' ↦ (h k hk hk').2) (Real.exp_pos _).le hd hδ hg
  choose J ψ E S hJ hs' hin hout using hall
  refine ⟨J, ψ, fun γ i ↦ E γ i / u, S, ?_,
    FluxSpectrum.physical_basis (fun γ ↦ (hJ γ).of_mul hu'), fun γ ↦
    ⟨(hJ γ).of_mul hu', hs' γ, fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · simp_rw [hs']
    exact sum_sector_counts G
  · have hle := div_le_div_of_nonneg_right ((hin γ i hi).trans hlow) hu'.le
    rw [← abs_of_pos hu', ← abs_div, abs_of_pos hu', sub_div, mul_div_cancel_left₀ _ hu'.ne'] at hle
    exact hle.trans_eq (by ring)
  · rw [le_div_iff₀ hu']
    linarith only [hout γ i hi, div_mul_cancel₀ ((1 : ℝ) / 2048) hu'.ne']

/-- **The spectrum at the end of abelian topological order.**

For every sufficiently large finite abelian group, for every electric
coefficient `a > 0`, the *same* ratio `lam` gives the bulk energy corner,
the boundary of the two open phases and the finite-size critical band.
On every sufficiently large **even** torus at `b = a / lam` there are
`|G|² + 1` levels with exponentially small splitting, separated from
everything else by a size-independent gap. See `HasCriticalBand` for the
multiplicities and constants. No effective order threshold is claimed. -/
theorem exists_critical_spectrum : ∃ q₀ : ℕ, ∀ (G : Type*) [CommGroup G] [Fintype G]
    [DecidableEq G], q₀ ≤ Fintype.card G →
    ∃ lam : ℝ, 0 < lam ∧ |2 * lam - 1| ≤ 4 / √(Fintype.card G) ∧
      (∀ a b : ℝ, 0 < a → 0 < b → (a < lam * b → HasTopologicalOrder G a b) ∧
        (lam * b < a → ¬HasLevels G a b ∧ ¬HasTopologicalOrder G a b)) ∧
      ∀ a : ℝ, 0 < a → ∃ e : ℝ → ℝ, IsBulkEnergy G a e ∧ ¬DifferentiableAt ℝ e (a / lam) ∧
        let g := a / (16384 * Real.log (Fintype.card G))
        0 < g ∧ ∀ᶠ j : ℕ in atTop, ∀ [NeZero j],
          HasCriticalBand G (2 * j) a (a / lam) (e (a / lam)) g := by
  obtain ⟨C, q₀, -, hsmall, H⟩ := exists_corner_eq_end
  obtain ⟨q₁, hlarge⟩ := eventually_atTop.1
    (eventually_isLargeOrderFor (by norm_num : (0 : ℝ) < 8))
  refine ⟨max q₀ (max q₁ 256), fun G _ _ _ hG ↦ ?_⟩
  have h₀ : q₀ ≤ Fintype.card G := by omega
  have h₁ : q₁ ≤ Fintype.card G := by omega
  have : Nontrivial (Dual G) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_dual]; omega)
  have hq : 256 ≤ (Fintype.card G : ℝ) := by
    exact_mod_cast (show 256 ≤ Fintype.card G by omega)
  have hlog : 1 ≤ Real.log (Fintype.card G) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith [Real.exp_one_lt_d9])
  obtain ⟨lam, hlam, hnear, hord, he⟩ := H G h₀ _ rfl
  have hlam' : lam < 4 / 5 := by
    have h16 : 16 ≤ Real.sqrt (Fintype.card G) :=
      (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    have h4 : 4 / Real.sqrt (Fintype.card G) ≤ 1 / 4 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith only [(abs_le.mp hnear).2, h4]
  have hs : HasCornerSlopes G lam := by
    intro x hx
    obtain ⟨e, h, hleft, hright, -⟩ := he x hx
    refine ⟨e, h, fun s t hs ht h' ↦ le_trans ?_ (hleft s t hs ht h'),
      fun s t hs ht ↦ (hright s t hs ht).trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (by linarith only [hsmall _ h₀]) (sub_nonneg.mpr ht.le)
    · exact mul_le_mul_of_nonneg_right (hsmall _ h₀) (sub_nonneg.mpr ht.le)
  refine ⟨lam, hlam, hnear, hord, fun a ha ↦ ?_⟩
  obtain ⟨e, h, -, -, hcorner⟩ := he a ha
  have hpos := zero_lt_one.trans_le hlog
  refine ⟨e, h, hcorner, by positivity, ?_⟩
  have hband := eventually_critical_band hs hlam hlam' h ha
    (mul_div_cancel₀ a hlam.ne').symm (hlarge _ h₁) hlog
    (div_mul_cancel₀ (8 * Real.log (Fintype.card G)) ha.ne')
  rwa [show 1 / 2048 / (8 * Real.log (Fintype.card G) / a) =
    a / (16384 * Real.log (Fintype.card G)) by field_simp; ring] at hband

end LGT.AbelianPotts

end
