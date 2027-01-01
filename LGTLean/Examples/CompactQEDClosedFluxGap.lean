/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianShiftGap
import LGTLean.Examples.CompactQEDStrongCouplingGap
import LGTLean.States.PEPS.SquareFluxSupport

/-!
# The gap of compact QED without charges for `g⁴ ≥ 21`

Compact QED on the `L × L` square lattice, on all integer fluxes, has for `21 ≤ g⁴` a ground state
among the states without static charges with a gap of at least `(5/4) g²`, for every `L`
(`LGT.CompactQED.exists_isGappedGroundStateOn_square_of_le`). The condition `40 e ≤ g⁴` of
`LGT.CompactQED.exists_isGappedGroundStateOn_square` is `108.7 ≤ g⁴`.

Among all states, with charges, this file gives a smaller gap (`LGT.CompactQED.closedFluxGap`); the
theorems on the entropy use the gap among the states without charges only.

*The gain* has two sources. A plaquette operator changes the flux of all its links, so that the left
factor of `e^{-S} U_p e^S` acts only on links that the right factor has filled
(`LGTLean/Reduction/ProductVacuum/ShiftBound.lean`). A closed flux other than zero occupies at least
four links (`LGT.PlanarLinks.four_le_card_of_isDivergenceFree`), so that the sum of the coefficients
of `S` at a link is at most a quarter of their sum with the number of links as a weight.

*Proof.* With the fluxes cut off at `|l_e| ≤ M` the theory is a perturbation of the state without
flux by shifts of closed fluxes (`LGT.StrongCoupling.isShiftPerturbation_plaquettes`), and no
constant depends on `M`. The inequality for the quadratic form on the states without charges passes
to the limit `M → ∞`.

The sharper estimate for `19 ≤ g⁴` in `LGTLean/Examples/CompactQEDPlaquetteGap.lean` uses the
first cluster iterate and counts the plaquettes meeting each closed flux.
-/

open ManyBody Matrix LGT.FluxTail LGT.ZNLimit LGT.AbelianFlux LGT.StrongCoupling LGT.PlanarLinks
open LGT.PureFlux Filter Topology
open scoped lp InnerProductSpace ENNReal

noncomputable section

namespace LGT

/-! ### Closed fluxes on the square lattice -/

namespace PlanarLinks

variable {L : ℕ}

/-- A nonzero closed flux on the square lattice occupies at least four links. -/
theorem four_le_card_of_isDivergenceFree {F : Type*} [AddCommGroup F] [DecidableEq F]
    {l : Link L → F} (hl : (squareLinks L).IsDivergenceFree l) (h0 : l ≠ 0) :
    4 ≤ (Finset.univ.filter fun e ↦ l e ≠ 0).card := by
  have hs : (fun e ↦ e ∈ Finset.univ.filter fun e ↦ l e ≠ 0) = (fun e ↦ l e ≠ 0) := by
    funext e
    simp
  refine four_le_card_of_isBridgeless (hs.symm ▸ hl.isBridgeless) ?_
  obtain ⟨e, he⟩ := Function.ne_iff.mp h0
  exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩

end PlanarLinks

namespace CompactQED

/-- A gap may be replaced by a smaller one. -/
theorem _root_.LGT.FluxTail.HopData.IsGappedGroundStateOn.mono_gap {X K : Type*} [Fintype K]
    {𝓗 : HopData X K} {A : Set X} {Ω : ℓ²(X, ℂ)} {E₀ Δ Δ' : ℝ}
    (h : 𝓗.IsGappedGroundStateOn A Ω E₀ Δ) (hΔ : Δ' ≤ Δ) : 𝓗.IsGappedGroundStateOn A Ω E₀ Δ' :=
  ⟨h.norm_eq_one, h.eigen, h.eq_zero, fun y h1 h2 ↦
    (mul_le_mul_of_nonneg_right (add_le_add_right hΔ E₀)
      (tsum_nonneg fun _ ↦ sq_nonneg _)).trans (h.gap y h1 h2)⟩

/-! ### Any finite lattice -/

section General

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (Λ : Lattice V E)
  {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) {g : ℝ}

/-- The gap for one link, `g²/2 - d (1 + 2 τ) q^{k-1} / g²` with `q = 1 + τ + τ²`. -/
def closedFluxGap (g τ : ℝ) (k d : ℕ) : ℝ :=
  g ^ 2 / 2 - d * ((1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (k - 1)) / g ^ 2

/-- A common vacuum at cutoff `M`, with a gap `δ` on all fluxes and a
possibly larger gap `γ` on the closed fluxes. -/
def HasCutoffGaps (g δ γ : ℝ) (M : ℕ) : Prop :=
  0 < δ ∧
  ∃ (E₀ : ℝ) (χ : EuclideanSpace ℂ (Config fun _ : E ↦ ↥(Finset.Icc (-(M : ℤ)) M))), ‖χ‖ = 1 ∧
    IsGapped (configMatrix (Finset.Icc (-(M : ℤ)) M) (hamiltonianKS Λ plaq g)) E₀ δ ∧
    groundSpace (configMatrix (Finset.Icc (-(M : ℤ)) M) (hamiltonianKS Λ plaq g)) E₀ =
      Submodule.span ℂ {χ} ∧
    (∀ x, windowEmb E (Finset.Icc (-(M : ℤ)) M) x ∉ fluxSector Λ 0 → χ x = 0) ∧
    ∀ φ : (Config fun _ : E ↦ ↥(Finset.Icc (-(M : ℤ)) M)) → ℂ,
      (∀ x, windowEmb E (Finset.Icc (-(M : ℤ)) M) x ∉ fluxSector Λ 0 → φ x = 0) →
      E₀ * ‖WithLp.toLp 2 φ‖ ^ 2 + γ *
        (‖WithLp.toLp 2 φ‖ ^ 2 - ‖star (WithLp.ofLp χ) ⬝ᵥ φ‖ ^ 2) ≤
      (star φ ⬝ᵥ (configMatrix (Finset.Icc (-(M : ℤ)) M) (hamiltonianKS Λ plaq g) *ᵥ φ)).re

omit [Fintype V] in
/-- The charge-preserving shifts of the cutoff Hamiltonian, with the
geometric hypotheses separated from the bound on the coupling. -/
theorem isShiftFamily_hamiltonianKS (hg : g ≠ 0) {K : Finset ℤ} (h0 : 0 ∈ K) {k d m : ℕ}
    (hk : 1 ≤ k)
    (hplaq : ∀ p, (plaq p).2.links.card ≤ k)
    (hlink : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d)
    (hm : ∀ l : E → ℤ, Λ.IsDivergenceFree l → l ≠ 0 →
      m ≤ (Finset.univ.filter fun e ↦ l e ≠ 0).card) (hm1 : 1 ≤ m) :
    ProductVacuum.IsShiftFamily (fun _ : E ↦ (⟨0, h0⟩ : K))
      (fun _ a ↦ g ^ 2 / 2 * ((a : ℤ) : ℝ) ^ 2)
      (plaquetteShiftSupport fun p ↦ (plaq p).2.flow)
      (plaquetteShift K (-((g ^ 2)⁻¹ / 2)) fun p ↦ (plaq p).2.flow)
      (fun x ↦ Λ.divergence fun e ↦ (x e : ℤ)) (g ^ 2 / 2) ((g ^ 2)⁻¹ / 2) k (2 * d) m := by
  have hg2 : 0 < g ^ 2 := by positivity
  have habs : |(-((g ^ 2)⁻¹ / 2) : ℝ)| = (g ^ 2)⁻¹ / 2 := by
    rw [abs_neg, abs_of_pos (by positivity)]
  have hflow : ∀ p, (Finset.univ.filter fun e ↦ (plaq p).2.flow e ≠ 0) ⊆ (plaq p).2.links :=
    fun p e he ↦ by
      by_contra h
      exact (Finset.mem_filter.1 he).2 ((plaq p).2.flow_eq_zero_of_notMem_links h)
  have hshift := isShiftFamily_plaquettes (K := K) Λ h0
    (w := fun p ↦ (plaq p).2.flow) (c := -((g ^ 2)⁻¹ / 2))
    (f := fun a : ℤ ↦ g ^ 2 / 2 * (a : ℝ) ^ 2) (Δ := g ^ 2 / 2) (k := k) (d := d) (m := m)
    (by simp)
    (fun a _ ha ↦ by
      have h1 : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by
        exact_mod_cast (one_le_sq_iff_one_le_abs a).mpr (Int.one_le_abs ha)
      nlinarith) (by positivity)
    (fun p v ↦ congrFun (funext fun v ↦ (plaq p).2.divergence_flow_loop v) v)
    (fun p ↦ (Finset.card_le_card (hflow p)).trans (hplaq p)) hk
    (fun e ↦ (Finset.card_le_card fun p hp ↦ by
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hflow p (Finset.mem_filter.2 ⟨Finset.mem_univ e, hp.2⟩)⟩).trans (hlink e))
    hm hm1
  rwa [habs] at hshift

/-- The cutoff Kogut–Susskind Hamiltonian in the product vacuum coordinates. -/
theorem diagonal_add_sum_plaquetteShift_KS (K : Finset ℤ) :
    Matrix.diagonal (fun x ↦ (ProductVacuum.energy
      (fun _ : E ↦ fun a : K ↦ g ^ 2 / 2 * ((a : ℤ) : ℝ) ^ 2) x : ℂ)) +
      ∑ i, plaquetteShift K (-((g ^ 2)⁻¹ / 2)) (fun p ↦ (plaq p).2.flow) i =
        configMatrix K (hamiltonianKS Λ plaq g) := by
  exact diagonal_add_sum_plaquetteShift (K := K) (w := fun p ↦ (plaq p).2.flow)
    (c := -((g ^ 2)⁻¹ / 2)) (f := fun a : ℤ ↦ g ^ 2 / 2 * (a : ℝ) ^ 2)
    (T := hamiltonianKS Λ plaq g) (by
      rw [hamiltonianKS_eq, ← diagEnd_const_mul]
      congr 2
      funext l
      push_cast
      rw [Finset.mul_sum])

/-- Two spectral bounds for the same dressed vacuum give the two cutoff
inequalities. -/
theorem hasCutoffGaps_of_dressed {δ γ : ℝ} (hδ : 0 < δ) {M : ℕ}
    {o : Config fun _ : E ↦ ↥(Finset.Icc (-(M : ℤ)) M)} {E₀ : ℂ}
    {ψ : (Config fun _ : E ↦ ↥(Finset.Icc (-(M : ℤ)) M)) → ℂ}
    (hψ : ProductVacuum.IsDressedVacuum o
      (configMatrix (Finset.Icc (-(M : ℤ)) M) (hamiltonianKS Λ plaq g)) δ
      (fun x ↦ Λ.divergence fun e ↦ (x e : ℤ)) E₀ ψ)
    (hγ : ProductVacuum.HasGapOfCharge
      (configMatrix (Finset.Icc (-(M : ℤ)) M) (hamiltonianKS Λ plaq g))
      (fun x ↦ Λ.divergence fun e ↦ (x e : ℤ)) 0 E₀ γ) :
    HasCutoffGaps Λ plaq g δ γ M := by
  classical
  let K := Finset.Icc (-(M : ℤ)) M
  have hHherm := isHermitian_configMatrix_hamiltonianKS Λ plaq (g := g) K
  obtain ⟨hgap, hspan⟩ := hψ.isGapped hHherm
  have hcharge : ∀ x y, configMatrix K (hamiltonianKS Λ plaq g) x y ≠ 0 →
      (Λ.divergence fun e ↦ (x e : ℤ)) = Λ.divergence fun e ↦ (y e : ℤ) := fun x y h ↦
    divergence_eq_of_hamiltonianKS Λ plaq (g := g) (windowEmb E K y) (windowEmb E K x) h
  have hn : ‖WithLp.toLp 2 ψ‖ ≠ 0 := norm_ne_zero_iff.2 fun h0 ↦
    hψ.ne_zero ((WithLp.toLp_eq_zero 2).1 h0)
  have hr0 : ((‖WithLp.toLp 2 ψ‖⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero hn)
  set χ : EuclideanSpace ℂ (Config fun _ : E ↦ ↥K) :=
    ((‖WithLp.toLp 2 ψ‖⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 ψ with hχ
  have hχ1 : ‖χ‖ = 1 := by
    rw [hχ, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hspan' : groundSpace (configMatrix K (hamiltonianKS Λ plaq g)) E₀.re =
      Submodule.span ℂ {χ} := by
    rw [hspan, hχ, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 hr0)]
  refine ⟨hδ, E₀.re, χ, hχ1, hgap, hspan', fun x hx ↦ ?_, fun φ hφ ↦ ?_⟩
  · rw [hχ, PiLp.smul_apply, show (WithLp.toLp 2 ψ : EuclideanSpace ℂ _) x = ψ x from rfl,
      hψ.neutral x hx, smul_zero]
  · exact hψ.le_re_dotProduct_of_charge_gap hHherm hcharge hγ hχ1 hspan' φ hφ

/-- **The ground state with a cutoff** `|l_e| ≤ M`: it is unique and has no charges, and it has the
gap `m closedFluxGap` among the states without charges, for every `M`. -/
theorem exists_cutoff_groundVector_of_closed (hg : g ≠ 0) {τ : ℝ} {k d m : ℕ} (hk : 1 ≤ k)
    (hplaq : ∀ p, (plaq p).2.links.card ≤ k)
    (hlink : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d)
    (hm : ∀ l : E → ℤ, Λ.IsDivergenceFree l → l ≠ 0 →
      m ≤ (Finset.univ.filter fun e ↦ l e ≠ 0).card) (hm1 : 1 ≤ m) (hτ : 0 < τ)
    (hstrong : 2 * d * ((1 + τ * (1 + τ)) ^ k +
      (1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (k - 1) * (m * τ)) ≤ g ^ 4 * (m * τ)) (M : ℕ) :
    HasCutoffGaps Λ plaq g (closedFluxGap g τ k d) (closedFluxGap g τ k d * m) M := by
  classical
  have hg2 : 0 < g ^ 2 := by positivity
  set K := Finset.Icc (-(M : ℤ)) M with hK
  have h0 : (0 : ℤ) ∈ K := by simp [hK]
  have hfam := isShiftFamily_hamiltonianKS Λ plaq hg h0 hk hplaq hlink hm hm1
  have hweak : ((2 * d : ℕ) : ℝ) * ((g ^ 2)⁻¹ / 2) * ((1 + τ * (1 + τ)) ^ k +
      (1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (k - 1) * (m * τ)) ≤ g ^ 2 / 2 * (m * τ) := by
    push_cast
    calc _ = (g ^ 2)⁻¹ / 2 * (2 * d * ((1 + τ * (1 + τ)) ^ k +
          (1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (k - 1) * (m * τ))) := by ring
      _ ≤ (g ^ 2)⁻¹ / 2 * (g ^ 4 * (m * τ)) := by gcongr
      _ = _ := by field_simp
  have hshift := ProductVacuum.IsShiftPerturbation.mk hfam hτ hweak
  have hloss := hshift.loss_lt
  have hδ : g ^ 2 / 2 - ((2 * d : ℕ) : ℝ) * ((g ^ 2)⁻¹ / 2) *
      ((1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (k - 1)) = closedFluxGap g τ k d := by
    rw [closedFluxGap]
    push_cast
    field_simp
  obtain ⟨E₀, ψ, hψ⟩ := hshift.exists_isDressedVacuum
  rw [hδ, diagonal_add_sum_plaquetteShift_KS] at hψ
  exact hasCutoffGaps_of_dressed Λ plaq (hδ ▸ sub_pos.2 hloss) hψ
    (hψ.charge_gap 0 m hshift.le_card_excited)

/-- **Removal of the electric cutoff with two different gaps.** The gap `δ` on
the full space suffices for convergence and simplicity. The better form
bound `γ` on the neutral sector survives unchanged. -/
theorem exists_gaps_of_cutoff (hg : g ≠ 0) {δ γ : ℝ}
    (hcut : ∀ M, HasCutoffGaps Λ plaq g δ γ M) :
    ∃ (Ω : ℓ²(E → ℤ, ℂ)) (E₀ : ℝ),
      (hopData Λ plaq g).IsGappedGroundState Ω E₀ δ ∧
      (hopData Λ plaq g).IsGappedGroundStateOn (fluxSector Λ 0) Ω E₀ γ ∧
      ∀ u : ℓ²(E → ℤ, ℂ), (∀ x, (hopData Λ plaq g).act u x = E₀ * u x) →
        u = ⟪Ω, u⟫_ℂ • Ω := by
  classical
  obtain ⟨E₀, Ω, hΩ⟩ := exists_groundVector_hamiltonianKS Λ plaq hg
  have hδ := (hcut 0).1
  choose En χ hχ1 hgap hspan hneutral hform using fun M ↦ (hcut M).2
  have hle := le_cutoff_energy hΩ hχ1 hspan
  have hev := eventually_gap_of_cutoff hχ1 hgap hspan
  have hfull := isGappedGroundState_of_cutoff hΩ hδ hχ1 hgap hspan
  have hunique : ∀ u : ℓ²(E → ℤ, ℂ), (∀ x, (hopData Λ plaq g).act u x = E₀ * u x) →
      u = ⟪Ω, u⟫_ℂ • Ω := fun u hu ↦
    hfull.isGappedGroundState.eq_smul hδ (fun x ↦ by rw [← act_eq, hu])
  refine ⟨Ω, E₀, hfull, ⟨hΩ.norm_eq_one, hfull.eigen,
    eq_zero_of_cutoff hΩ hδ hχ1 hgap hspan hneutral, fun y hy0 hy ↦ ?_⟩, hunique⟩
  set f := toL2 (fluxBasis ℤ E) y with hf
  set χ' : ℕ → ℓ²(E → ℤ, ℂ) := fun M ↦
    finiteL2 (windowEmb E (Finset.Icc (-(M : ℤ)) M)) (WithLp.ofLp (χ M)) with hχ'
  have hχ'1 : ∀ M, ‖χ' M‖ = 1 := fun M ↦ (norm_finiteL2 _ _).trans (hχ1 M)
  -- the overlap with the approximate ground states tends to zero
  have hoverlap : Tendsto (fun M ↦ ‖⟪χ' M, f⟫_ℂ‖ ^ 2) atTop (𝓝 0) := by
    have h1 : ∀ h : ℓ²(E → ℤ, ℂ),
        ⟪h, ((innerSL ℂ f).smulRight f : ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ)) h⟫_ℂ =
          ((‖⟪h, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun h ↦ by
      rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right, mul_comm,
        ← inner_conj_symm f h, Complex.mul_conj', Complex.ofReal_pow]
    have h2 := (Complex.continuous_re.tendsto _).comp
      (hΩ.tendsto_inner_apply hχ'1 hle hδ hev ((innerSL ℂ f).smulRight f))
    have h3 : Tendsto (fun M ↦ ‖⟪χ' M, f⟫_ℂ‖ ^ 2) atTop (𝓝 (‖⟪Ω, f⟫_ℂ‖ ^ 2)) := by
      simpa only [Function.comp_def, h1, Complex.ofReal_re] using h2
    rwa [hf, inner_toL2_eq_zero hy, norm_zero, zero_pow two_ne_zero, ← hf] at h3
  -- the inequality with a cutoff
  have hineq : ∀ᶠ M : ℕ in atTop, En M * ‖f‖ ^ 2 +
      γ * (‖f‖ ^ 2 - ‖⟪χ' M, f⟫_ℂ‖ ^ 2) ≤
        (basisInner (fluxBasis ℤ E) y (hamiltonianKS Λ plaq g y)).re := by
    filter_upwards [(eventually_all_finset ((fluxBasis ℤ E).repr y).support).2 fun l _ ↦
      eventually_mem_range_windowEmb l] with M hM
    have h2 : ∀ l, (fluxBasis ℤ E).repr y l ≠ 0 →
        l ∈ Set.range (windowEmb E (Finset.Icc (-(M : ℤ)) M)) :=
      fun l hl ↦ hM l (Finsupp.mem_support_iff.2 hl)
    rw [basisInner_apply_eq_dotProduct (windowEmb E (Finset.Icc (-(M : ℤ)) M)) _ h2, hf,
      toL2_eq_finiteL2 (windowEmb E (Finset.Icc (-(M : ℤ)) M)) h2, norm_finiteL2, hχ',
      inner_finiteL2_left]
    simp only [finiteL2_apply]
    exact hform M _ fun x hx ↦ hy0 _ hx
  have h3 : E₀ * ‖f‖ ^ 2 + γ * (‖f‖ ^ 2 - 0) ≤
      (basisInner (fluxBasis ℤ E) y (hamiltonianKS Λ plaq g y)).re := by
    refine le_of_tendsto (((hoverlap.const_sub (‖f‖ ^ 2)).const_mul _).const_add _) ?_
    filter_upwards [hineq] with M hM
    refine le_trans ?_ hM
    have := hle M
    gcongr
  rw [hf, norm_toL2_sq_eq_tsum] at h3
  rw [form_eq]
  refine le_trans (le_of_eq (by ring)) h3

/-- **The gap of compact QED without charges.** Let every plaquette have at most `k` links, let
every link lie in at most `d` plaquettes, and let every nonzero closed flux occupy at least `m`
links. If `2 d (q^k + (1 + 2 τ) q^{k-1} m τ) ≤ g⁴ m τ` for some `τ > 0`, `q = 1 + τ + τ²`, the
Kogut–Susskind Hamiltonian on all integer fluxes has a ground state among the states without static
charges, with the gap `m (g²/2 - d (1 + 2 τ) q^{k-1} / g²) > 0`. The gap does not depend on the
lattice. -/
theorem exists_isGappedGroundStateOn_of_closed (hg : g ≠ 0) {τ : ℝ} {k d m : ℕ} (hk : 1 ≤ k)
    (hplaq : ∀ p, (plaq p).2.links.card ≤ k)
    (hlink : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d)
    (hm : ∀ l : E → ℤ, Λ.IsDivergenceFree l → l ≠ 0 →
      m ≤ (Finset.univ.filter fun e ↦ l e ≠ 0).card) (hm1 : 1 ≤ m) (hτ : 0 < τ)
    (hstrong : 2 * d * ((1 + τ * (1 + τ)) ^ k +
      (1 + 2 * τ) * (1 + τ * (1 + τ)) ^ (k - 1) * (m * τ)) ≤ g ^ 4 * (m * τ)) :
    ∃ (Ω : ℓ²(E → ℤ, ℂ)) (E₀ : ℝ), (hopData Λ plaq g).IsGappedGroundStateOn (fluxSector Λ 0) Ω E₀
      (closedFluxGap g τ k d * m) := by
  obtain ⟨Ω, E₀, -, h, -⟩ := exists_gaps_of_cutoff Λ plaq hg
    (exists_cutoff_groundVector_of_closed Λ plaq hg hk hplaq hlink hm hm1 hτ hstrong)
  exact ⟨Ω, E₀, h⟩

end General

/-! ### The square lattice -/

/-- **The gap of compact QED without charges for `g⁴ ≥ 21`**: for every `L`, compact QED on the
`L × L` square lattice, on all integer fluxes, has a gapped ground state among the states without
static charges, with a gap of at least `(5/4) g²`, which does not depend on `L`. -/
theorem exists_isGappedGroundStateOn_square_of_le {g : ℝ} (hg : 21 ≤ g ^ 4) (L : ℕ) :
    ∃ (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
      (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
        (fluxSector (squareLinks L) 0) Ω E₀ (5 / 4 * g ^ 2) := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    norm_num at hg
  have hg2 : 0 < g ^ 2 := by positivity
  obtain ⟨Ω, E₀, h⟩ := exists_isGappedGroundStateOn_of_closed (squareLinks L) (plaquettes L) hg0
    (τ := 103 / 840) (k := 4) (d := 2) (m := 4) (by norm_num) card_links_plaquette_le
    card_filter_mem_links_plaquette_le (fun l hl h0 ↦ four_le_card_of_isDivergenceFree hl h0)
    (by norm_num) (by norm_num) (by
      push_cast
      norm_num
      linarith)
  refine ⟨Ω, E₀, h.mono_gap ?_⟩
  rw [closedFluxGap]
  push_cast
  have h1 : (1 : ℝ) / g ^ 2 ≤ g ^ 2 / 21 := by
    rw [div_le_div_iff₀ hg2 (by norm_num)]
    nlinarith
  have h2 : (2 : ℝ) * ((1 + 2 * (103 / 840)) * (1 + 103 / 840 * (1 + 103 / 840)) ^ (4 - 1)) /
      g ^ 2 = 2 * ((1 + 2 * (103 / 840)) * (1 + 103 / 840 * (1 + 103 / 840)) ^ (4 - 1)) *
        (1 / g ^ 2) := by ring
  rw [h2]
  have h3 : (2 : ℝ) * ((1 + 2 * (103 / 840)) * (1 + 103 / 840 * (1 + 103 / 840)) ^ (4 - 1)) ≤
      3.7 := by norm_num
  have h4 : 0 < 1 / g ^ 2 := by positivity
  nlinarith

end CompactQED

end LGT

end
