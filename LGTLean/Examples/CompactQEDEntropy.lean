/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDCutoffEntropy
import LGTLean.Examples.StrongCouplingAreaLawUntruncated
import LGTLean.States.PlanarAreaLaw

/-!
# The entropy of a state of integer fluxes without a cutoff, and of the ground state of compact QED

A unit vector `Ω` of `ℓ²(E → ℤ)`, a state of the integer fluxes of finitely many links, has for
every set `B` of links an entropy `S_B(Ω)` in `[0, ∞]` (`LGT.CompactQED.fluxEntropy`). It is the
entropy `LGT.BoxEntropy.configEntropy` of a state with infinitely many states of a site, for the
integers.

**It is the limit of the entropies with a cutoff**
(`LGT.CompactQED.tendsto_regionEntropy_heightState`): for every unit vector `Ω`, the entropies of
its normalized restrictions to `|l_e| ≤ M_e` converge to `S_B(Ω)` as all heights `M_e` tend to
infinity, in any way, also if `S_B(Ω) = ∞`. If `Ω` has finitely many fluxes, `S_B(Ω)` is the entropy
of the library (`LGT.CompactQED.fluxEntropy_boxIncl`). So the statements about all large cutoffs are
statements about `Ω`.

**Compact QED with a gap** `Δ` among the states without static charges, on the `L × L` square
lattice; the gap is a hypothesis, and all constants are independent of `L`.

* `LGT.CompactQED.exists_fluxEntropy_le_rpow`: `S(Ω) ≤ C r^(1 + e₀)`, `e₀ < 1`, for the outgoing
  links of the vertices of a rectangle of size `r`. This is
  `LGT.LocalCutoff.exists_configEntropy_le_rpow` for compact QED.
* `LGT.CompactQED.exists_entropy_restrictVector_le_rpow`: the same for the restriction of `Ω` to one
  finite set of fluxes for all links, multiplied by its weight.
* `LGT.CompactQED.exists_abs_fluxEntropy_logHeight_sub_le`: near a point `c`, the entropy of `Ω`
  differs from that of the ground state with the cutoffs `⌈log (n + d(e, c))⌉` by at most `n^{-s}`.

The area law is in `LGTLean/Examples/CompactQEDAreaLaw.lean`.

**Scope restriction (sub-volume law):** the bound `r^(1 + e₀)` is not an area law, since
`1 + e₀ > 1`. The gap, uniform in the size of the lattice, is a hypothesis. See
`docs/paper-gaps/area_law_subvolume.tex` and `docs/conjectures/area_law_2d.md`.

## Main definitions

* `LGT.CompactQED.fluxEntropy` — the entropy of a set of links.
* `LGT.CompactQED.linksOf` — the outgoing links of a set of vertices.
-/

open ManyBody hiding cutMatrix
open Matrix LGT.FluxTail LGT.PlanarLinks LGT.SiteEntropy LGT.BoxEntropy LGT.LocalCutoff
open LGT.StrongCoupling
open LGT.ProductVacuum (cutMatrix L1)
open Filter Topology TNLean.PEPS
open scoped lp ENNReal

noncomputable section

namespace LGT

namespace CompactQED

section General

variable {E : Type*} [DecidableEq E]

/-- **The entropy of a set `B` of links** for a state of integer fluxes without a cutoff, in
`[0, ∞]`. -/
abbrev fluxEntropy (Ω : (E → ℤ) → ℂ) (B : Finset E) : ℝ≥0∞ := configEntropy Ω B

omit [DecidableEq E] in
/-- The fluxes `|l_e| ≤ M_e` exhaust all fluxes as the heights grow. -/
theorem tendsto_fluxWindow [Finite E] :
    Tendsto (fun M : E → ℕ ↦ fluxWindow M) atTop atTop := by
  refine tendsto_atTop.2 fun s ↦ ?_
  filter_upwards [eventually_ge_atTop fun e ↦ (s e).sup Int.natAbs] with M hM e l hl
  have h1 : l.natAbs ≤ M e := (Finset.le_sup (f := Int.natAbs) hl).trans (hM e)
  rw [Finset.mem_Icc]
  omega

variable [Fintype E]

/-- **The entropy without a cutoff is the limit of the entropies with a cutoff**, for every unit
vector `Ω`, as all heights tend to infinity. -/
theorem tendsto_regionEntropy_heightState {Ω : ℓ²(E → ℤ, ℂ)} (hΩ : ‖Ω‖ = 1) (B : Finset E) :
    Tendsto (fun M : E → ℕ ↦ ENNReal.ofReal (regionEntropy (heightState Ω M) B)) atTop
      (𝓝 (fluxEntropy Ω B)) :=
  (tendsto_regionEntropy_boxState hΩ B).comp tendsto_fluxWindow

/-- If the entropies for all large boxes are within `ε` of `x`, the entropy without a cutoff is
finite and within `ε` of `x`. -/
theorem abs_fluxEntropy_sub_le_of_eventually {Ω : ℓ²(E → ℤ, ℂ)} (hΩ : ‖Ω‖ = 1) {B : Finset E}
    {x ε : ℝ} (h : ∀ᶠ s : E → Finset ℤ in atTop, |regionEntropy (boxState Ω s) B - x| ≤ ε) :
    fluxEntropy Ω B ≠ ∞ ∧ |(fluxEntropy Ω B).toReal - x| ≤ ε := by
  have h1 : fluxEntropy Ω B ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (configEntropy_le_of_eventually hΩ (b := x + ε) (h.mono fun s hs ↦ by
      linarith [(abs_le.1 hs).2]))
  refine ⟨h1, ?_⟩
  have h2 := (ENNReal.tendsto_toReal h1).comp (tendsto_regionEntropy_boxState hΩ B)
  refine le_of_tendsto ((h2.sub_const x).abs) ?_
  have h3 := tendsto_norm_cut_box Ω
  rw [hΩ] at h3
  filter_upwards [h, h3.eventually (lt_mem_nhds one_pos)] with s hs hs0
  have h5 : ‖boxState Ω s‖ = 1 := by
    rw [← (boxIncl (boxConfig s)).norm_map, boxIncl_boxState]
    exact norm_smul_inv_norm (𝕜 := ℂ) (norm_pos_iff.1 hs0)
  rw [Function.comp_apply, ENNReal.toReal_ofReal (regionEntropy_nonneg h5 B)]
  exact hs

/-- **For finitely many fluxes this is the entropy of the library.** -/
theorem fluxEntropy_boxIncl {M : E → ℕ} {χ : EuclideanSpace ℂ (HeightConfig M)} (hχ : ‖χ‖ = 1)
    (B : Finset E) :
    fluxEntropy (boxIncl (heightEmb M) χ) B = ENNReal.ofReal (regionEntropy χ B) := by
  have hΩ : ‖boxIncl (heightEmb M) χ‖ = 1 := (LinearIsometry.norm_map _ _).trans hχ
  refine tendsto_nhds_unique (tendsto_regionEntropy_boxState hΩ B) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop (fluxWindow M)] with s hs
  have h1 : ‖cut (Set.range (boxConfig s)) (boxIncl (heightEmb M) χ)‖ = 1 := by
    rw [← boxIncl_boxRestr]
    exact (congrArg norm (boxIncl_boxExtend (s := fluxWindow M) hs χ)).trans hΩ
  rw [boxState, h1, Complex.ofReal_one, inv_one, one_smul]
  exact congrArg ENNReal.ofReal (regionEntropy_boxExtend (s := fluxWindow M) hs B χ).symm

end General

/-! ### Compact QED -/

/-- The outgoing links of a set of vertices. -/
abbrev linksOf {L : ℕ} (B : Finset ↥(rectangularDomain L L)) : Finset (Link L) :=
  sitesOver linkPos B

theorem linksOf_rectRegion {L : ℕ} (Q : IntRect) :
    linksOf (rectRegion Finset.univ Q) = boxLinks L Q := by
  ext e
  rw [mem_sitesOver, mem_rectRegion, linkPos, rectangleSiteEquiv_val]
  simp [boxLinks, boxVertices]

/-- **The sub-volume law for the ground state itself.** For every `g ≠ 0` and `Δ > 0` there are
`C ≥ 0` and `e₀ ∈ (0, 1)` such that for every `L`, every ground state `Ω` of the untruncated
Hamiltonian of compact QED on the `L × L` square lattice among the states without static charges,
with a gap `Δ` among these states, and every rectangle `Q`, the entropy of the outgoing links of the
vertices in `Q` is at most `C (size Q)^(1 + e₀)`. The gap is a hypothesis. -/
theorem exists_fluxEntropy_le_rpow {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ C e₀ : ℝ, 0 ≤ C ∧ 0 < e₀ ∧ e₀ < 1 ∧
      ∀ (L : ℕ) (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
        (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
          (fluxSector (squareLinks L) 0) Ω E₀ Δ →
        ∀ Q : IntRect,
          fluxEntropy Ω (boxLinks L Q) ≤ ENNReal.ofReal (C * (Q.size : ℝ) ^ (1 + e₀)) := by
  obtain ⟨lam, hlam, k, hpen⟩ := exists_isGappedGroundState_planarTerm hg hΔ
  obtain ⟨C, e₀, hC, h0, h1, H⟩ := exists_configEntropy_le_rpow (planarBounds hg hlam)
    (max (g ^ 2)⁻¹ lam) 3 hΔ
  refine ⟨C, e₀, hC, h0, h1, fun L Ω E₀ hsec Q ↦ ?_⟩
  rw [← linksOf_rectRegion]
  exact H (isPlanarHamiltonian_planarTerm hg hlam k) (hpen L Ω E₀ hsec)
    (fun p ↦ hasSiteProducts_planarTerm g hlam k p) Finset.univ Q
    fun e he ↦ by simp [edgeBoundary] at he

/-- **A sub-volume law for compact QED in 2+1 dimensions without a cutoff.** For every coupling
`g ≠ 0` and every `Δ > 0` there are `C ≥ 0` and `e₀ ∈ (0, 1)` with the following property. Let `Ω`
be a normalized ground state of the untruncated Kogut–Susskind Hamiltonian
`(g²/2) ∑_e l_e² - (1/(2g²)) ∑_p (U_p + U_p†)` on the links of the `L × L` square lattice, for any
`L`, among the states without static charges, with a gap `Δ` among these states. For a rectangle `Q`
of side `r` and a finite set `K` of fluxes let `Ω_K` be the restriction of `Ω` to the configurations
with fluxes in `K`, not zero, and `n = ‖Ω_K‖`. Then

`n² S(Ω_K / n) ≤ C r^(1 + e₀)`,

`S` the entropy of the outgoing links of the vertices in `Q`. The weight `n²` tends to one as `K`
grows, so this bounds the entropy of `Ω`. -/
theorem exists_entropy_restrictVector_le_rpow {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ C e₀ : ℝ, 0 ≤ C ∧ 0 < e₀ ∧ e₀ < 1 ∧
      ∀ (L : ℕ) (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
        (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
          (fluxSector (squareLinks L) 0) Ω E₀ Δ →
        ∀ (Q : IntRect) (K : Finset ℤ) (n : ℝ), 0 < n →
          n = ‖WithLp.toLp 2 (WithLp.ofLp (restrictVector K Ω))‖ →
          n ^ 2 * regionEntropy (((n⁻¹ : ℝ) : ℂ) •
            WithLp.toLp 2 (WithLp.ofLp (restrictVector K Ω))) (boxLinks L Q) ≤
              C * (Q.size : ℝ) ^ (1 + e₀) := by
  obtain ⟨C, e₀, hC, h0, h1, H⟩ := exists_fluxEntropy_le_rpow hg hΔ
  refine ⟨C, e₀, hC, h0, h1, fun L Ω E₀ hsec Q K n hn hnK ↦ ?_⟩
  have h2 : ‖cut (Set.range (boxConfig fun _ : Link L ↦ K)) Ω‖ = n := by
    rw [hnK, ← boxIncl_boxRestr, LinearIsometry.norm_map]
    rfl
  have h3 := sq_mul_regionEntropy_boxState (Ω := Ω) (s := fun _ : Link L ↦ K) (by rwa [h2])
    (boxLinks L Q)
  have h4 : boxState Ω (fun _ : Link L ↦ K) = ((n⁻¹ : ℝ) : ℂ) •
      WithLp.toLp 2 (WithLp.ofLp (restrictVector K Ω)) := by
    rw [boxState, h2, Complex.ofReal_inv]
    rfl
  rw [h2, h4] at h3
  rw [h3]
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (le_trans ?_ (H L Ω E₀ hsec Q))
  exact ofReal_weightedEntropy_le _
    (fun a a' h ↦ funext fun e ↦ Subtype.ext (congrFun h e))
    fun b b' h ↦ funext fun e ↦ Subtype.ext (congrFun h e)

/-- **The entropy of the ground state near a point, from the ground state with a cutoff.** This is
`LGT.CompactQED.exists_abs_regionEntropy_logHeight_sub_le` without a cutoff for `Ω`: for a set `B`
of links at distance at most `n` from `c` the entropy of `Ω` is finite and differs from that of the
ground state `Φ` with the heights `⌈log (n + d(e, c))⌉` by at most `n^{-s}`. -/
theorem exists_abs_fluxEntropy_logHeight_sub_le {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ (lam : ℝ) (hlam : 0 ≤ lam) (k : ℕ), ∀ s : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ L : ℕ, 0 < L → ∀ (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
        (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
          (fluxSector (squareLinks L) 0) Ω E₀ Δ →
        ∀ c : ℤ × ℤ, ∃ (E : ℝ) (Φ : EuclideanSpace ℂ (Config fun e : Link L ↦
            states Int.natAbs (posHeight linkPos n c e))), ‖Φ‖ = 1 ∧
          IsGapped (boxMatrix (boxConfig fun e : Link L ↦
            states Int.natAbs (posHeight linkPos n c e)) (fun l ↦ ∑ e, g ^ 2 / 2 * (l e : ℝ) ^ 2)
              (∑ p, planarTerm L g hlam k p)) E (Δ / 2) ∧
          groundSpace (boxMatrix (boxConfig fun e : Link L ↦
            states Int.natAbs (posHeight linkPos n c e)) (fun l ↦ ∑ e, g ^ 2 / 2 * (l e : ℝ) ^ 2)
              (∑ p, planarTerm L g hlam k p)) E = Submodule.span ℂ {Φ} ∧
          ∀ B : Finset (Link L), (∀ e ∈ B, supDist (linkPos e).val c ≤ n) →
            fluxEntropy Ω B ≠ ∞ ∧
              |(fluxEntropy Ω B).toReal - regionEntropy Φ B| ≤ ((n : ℝ) ^ s)⁻¹ := by
  obtain ⟨lam, hlam, k, H⟩ := exists_abs_regionEntropy_logHeight_sub_le hg hΔ
  refine ⟨lam, hlam, k, fun s ↦ ?_⟩
  obtain ⟨n₀, H⟩ := H s
  refine ⟨n₀, fun n hn L hL Ω E₀ hsec c ↦ ?_⟩
  obtain ⟨E, Φ, hΦ, hgap, hspan, -, h⟩ := H n hn L hL Ω E₀ hsec c
  refine ⟨E, Φ, hΦ, hgap, hspan, fun B hB ↦
    abs_fluxEntropy_sub_le_of_eventually hsec.norm_eq_one ?_⟩
  filter_upwards [eventually_ge_atTop fun e ↦
    states Int.natAbs (posHeight linkPos n c e)] with s' hs'
  exact (h B hB s' hs').1

end CompactQED

end LGT

end
