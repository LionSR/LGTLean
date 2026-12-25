/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDAreaLawReduction
import LGTLean.Net.EntanglementEntropy

/-!
# The entropy of a state of integer fluxes without a cutoff, and of the ground state of compact QED

A unit vector `Ω` of `ℓ²(E → ℤ)`, a state of the integer fluxes of finitely many links, has for
every set `B` of links an entropy `S_B(Ω)` in `[0, ∞]` (`LGT.CompactQED.fluxEntropy`). It is the
supremum of the weighted entropies of the restrictions to finitely many configurations of `B` and of
its complement (`LGT.SiteEntropy.entanglementEntropy`).

**It is the limit of the entropies with a cutoff**
(`LGT.CompactQED.tendsto_regionEntropy_heightState`): for every unit vector `Ω`, the entropies of
its normalized restrictions to `|l_e| ≤ M_e` converge to `S_B(Ω)` as all heights `M_e` tend to
infinity, in any way, also if `S_B(Ω) = ∞`. If `Ω` has finitely many fluxes, `S_B(Ω)` is the entropy
of the library (`LGT.CompactQED.fluxEntropy_boxIncl`). So the statements about all large cutoffs are
statements about `Ω`.

**Compact QED with a gap** `Δ` among the states without static charges, on the `L × L` square
lattice; the gap is a hypothesis, and all constants are independent of `L`.

* `LGT.CompactQED.exists_fluxEntropy_le_rpow`: `S(Ω) ≤ C r^(1 + e₀)`, `e₀ < 1`, for the outgoing
  links of the vertices of a rectangle of size `r`.
* `LGT.CompactQED.exists_abs_fluxEntropy_logHeight_sub_le`: near a point `c`, the entropy of `Ω`
  differs from that of the ground state with the cutoffs `⌈log (n + d(e, c))⌉` by at most `n^{-s}`.
* `LGT.CompactQED.exists_fluxEntropy_le_of_scan`: the two bounds of the scan and the amplification,
  for all large cutoffs, imply `S_A(Ω) ≤ C |∂A|`. **This is an implication and not an area law**:
  these three bounds are open for compact QED.

## Main definitions

* `LGT.CompactQED.fluxEntropy` — the entropy of a set of links.
-/

open ManyBody hiding cutMatrix
open Matrix LGT.FluxTail LGT.PlanarLinks LGT.SiteEntropy LGT.AreaLawInterface LGT.StrongCoupling
open LGT.ProductVacuum (cutMatrix L1)
open Filter Topology TNLean.PEPS
open scoped lp ENNReal

noncomputable section

namespace LGT

namespace CompactQED

section General

variable {E : Type*} [DecidableEq E]

/-- The coefficients of a function of the fluxes, with the fluxes of the links of `B` as rows and
those of the other links as columns. -/
def fluxMatrix (Ω : (E → ℤ) → ℂ) (B : Finset E) (a : {e // e ∈ B} → ℤ) (b : {e // e ∉ B} → ℤ) : ℂ :=
  Ω fun e ↦ if h : e ∈ B then a ⟨e, h⟩ else b ⟨e, h⟩

/-- **The entropy of a set `B` of links** for a state of integer fluxes without a cutoff, in
`[0, ∞]`. -/
def fluxEntropy (Ω : (E → ℤ) → ℂ) (B : Finset E) : ℝ≥0∞ :=
  entanglementEntropy (fluxMatrix Ω B)

variable [Fintype E]

omit [DecidableEq E] [Fintype E] in
theorem eventually_mem_range_section {P : E → Prop} (x : {e // P e} → ℤ) :
    ∀ᶠ M : E → ℕ in atTop, x ∈ Set.range fun (a : ∀ e : {e // P e},
      (Finset.Icc (-(M e : ℤ)) (M e) : Finset ℤ)) e ↦ (a e : ℤ) := by
  classical
  filter_upwards [eventually_ge_atTop fun e ↦ if h : P e then (x ⟨e, h⟩).natAbs else 0] with M hM
  refine ⟨fun e ↦ ⟨x e, ?_⟩, rfl⟩
  have h : (x e).natAbs ≤ M e.val := by simpa only [e.property, ↓reduceDIte] using hM e.val
  rw [Finset.mem_Icc]
  omega

omit [DecidableEq E] in
/-- The norm of the part inside the heights `M` tends to the norm. -/
theorem tendsto_norm_cut_heightEmb (Ω : ℓ²(E → ℤ, ℂ)) :
    Tendsto (fun M : E → ℕ ↦ ‖cut (Set.range (heightEmb M)) Ω‖) atTop (𝓝 ‖Ω‖) := by
  have h1 : Tendsto (fun M : E → ℕ ↦ ‖cut (Set.range (heightEmb M))ᶜ Ω‖) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := ((tendsto_norm_cut_window Ω).eventually (gt_mem_nhds hε)).exists
    filter_upwards [eventually_ge_atTop fun _ : E ↦ N] with M hM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    refine lt_of_le_of_lt (norm_cut_le_of_subset (Set.compl_subset_compl.2 ?_) Ω) hN
    exact range_heightEmb_mono (M := fun _ ↦ N) hM
  have h2 : ∀ M : E → ℕ, Ω = cut (Set.range (heightEmb M)) Ω + cut (Set.range (heightEmb M))ᶜ Ω :=
    fun M ↦ by
      ext x
      by_cases hx : x ∈ Set.range (heightEmb M)
      · rw [lp.coeFn_add, Pi.add_apply, cut_apply_of_mem hx,
          cut_apply_of_notMem (by simpa using hx), add_zero]
      · rw [lp.coeFn_add, Pi.add_apply, cut_apply_of_notMem hx, cut_apply_of_mem hx, zero_add]
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun M ↦ ?_) h1)
  rw [Real.dist_eq, abs_sub_comm]
  refine (abs_norm_sub_norm_le _ _).trans_eq ?_
  congr 1
  conv_lhs => rw [h2 M]
  simp only [map_add]
  rw [← map_add, ← h2 M, sub_eq_iff_eq_add']
  exact h2 M

/-- The weighted entropies of the sections converge to the entropy. -/
theorem tendsto_weightedEntropy_heightEmb (Ω : ℓ²(E → ℤ, ℂ)) (B : Finset E) :
    Tendsto (fun M : E → ℕ ↦ ENNReal.ofReal (weightedEntropy (cutMatrix B
      (WithLp.toLp 1 (WithLp.ofLp (boxRestr (heightEmb M) Ω)) : L1 (HeightConfig M))))) atTop
      (𝓝 (fluxEntropy Ω B)) := by
  have h := tendsto_ofReal_weightedEntropy (fluxMatrix Ω B) (F := atTop (α := E → ℕ))
    (a := fun M ↦ RegionConfig (fun e ↦ (Finset.Icc (-(M e : ℤ)) (M e) : Finset ℤ)) B)
    (b := fun M ↦ ComplConfig (fun e ↦ (Finset.Icc (-(M e : ℤ)) (M e) : Finset ℤ)) B)
    (f := fun M a e ↦ (a e : ℤ)) (g := fun M b e ↦ (b e : ℤ))
    (fun M a a' h ↦ funext fun e ↦ Subtype.ext (congrFun h e))
    (fun M b b' h ↦ funext fun e ↦ Subtype.ext (congrFun h e))
    (fun x ↦ eventually_mem_range_section x) fun y ↦ eventually_mem_range_section y
  refine h.congr fun M ↦ ?_
  congr 2
  ext a b
  rw [Matrix.of_apply, cutMatrix, Matrix.of_apply, fluxMatrix]
  refine congrArg (fun x ↦ Ω x) (funext fun e ↦ ?_)
  change _ = ((cutEquiv _ B).symm (a, b) e : ℤ)
  by_cases he : e ∈ B <;> simp [he]

/-- **The entropy without a cutoff is the limit of the entropies with a cutoff**, for every unit
vector `Ω`, as all heights tend to infinity. -/
theorem tendsto_regionEntropy_heightState {Ω : ℓ²(E → ℤ, ℂ)} (hΩ : ‖Ω‖ = 1) (B : Finset E) :
    Tendsto (fun M : E → ℕ ↦ ENNReal.ofReal (regionEntropy (heightState Ω M) B)) atTop
      (𝓝 (fluxEntropy Ω B)) := by
  have hn := tendsto_norm_cut_heightEmb Ω
  rw [hΩ] at hn
  have h0 := ENNReal.tendsto_ofReal (hn.pow 2)
  rw [one_pow, ENNReal.ofReal_one] at h0
  have h1 := ENNReal.Tendsto.div (tendsto_weightedEntropy_heightEmb Ω B) (Or.inr one_ne_zero) h0
    (Or.inl ENNReal.one_ne_top)
  rw [div_one] at h1
  refine h1.congr' ?_
  filter_upwards [hn.eventually (lt_mem_nhds one_pos)] with M hM
  rw [← sq_mul_regionEntropy_heightState hM, ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  exact ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.2 (pow_pos hM 2)).ne'
    ENNReal.ofReal_ne_top

/-- A bound for all large cutoffs is a bound for the entropy without a cutoff. -/
theorem fluxEntropy_le_of_eventually {Ω : ℓ²(E → ℤ, ℂ)} (hΩ : ‖Ω‖ = 1) {B : Finset E} {b : ℝ}
    (h : ∀ᶠ M : E → ℕ in atTop, regionEntropy (heightState Ω M) B ≤ b) :
    fluxEntropy Ω B ≤ ENNReal.ofReal b :=
  le_of_tendsto (tendsto_regionEntropy_heightState hΩ B)
    (h.mono fun _ hM ↦ ENNReal.ofReal_le_ofReal hM)

/-- If the entropies for all large cutoffs are within `ε` of `x`, the entropy without a cutoff is
finite and within `ε` of `x`. -/
theorem abs_fluxEntropy_sub_le_of_eventually {Ω : ℓ²(E → ℤ, ℂ)} (hΩ : ‖Ω‖ = 1) {B : Finset E}
    {x ε : ℝ} (h : ∀ᶠ M : E → ℕ in atTop, |regionEntropy (heightState Ω M) B - x| ≤ ε) :
    fluxEntropy Ω B ≠ ∞ ∧ |(fluxEntropy Ω B).toReal - x| ≤ ε := by
  have h1 : fluxEntropy Ω B ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (fluxEntropy_le_of_eventually hΩ (b := x + ε) (h.mono fun M hM ↦ by
      linarith [(abs_le.1 hM).2]))
  refine ⟨h1, ?_⟩
  have h2 := (ENNReal.tendsto_toReal h1).comp (tendsto_regionEntropy_heightState hΩ B)
  refine le_of_tendsto ((h2.sub_const x).abs) ?_
  have h3 := tendsto_norm_cut_heightEmb Ω
  rw [hΩ] at h3
  have h4 := (tendsto_const_nhds (x := (1 : ℝ))).sub (h3.pow 2)
  filter_upwards [h, h3.eventually (lt_mem_nhds one_pos)] with M hM hM0
  have h5 : ‖heightState Ω M‖ = 1 := by
    rw [← (boxIncl (heightEmb M)).norm_map, boxIncl_heightState]
    exact norm_smul_inv_norm (𝕜 := ℂ) (norm_pos_iff.1 hM0)
  rw [Function.comp_apply, ENNReal.toReal_ofReal (regionEntropy_nonneg h5 B)]
  exact hM

/-- **For finitely many fluxes this is the entropy of the library.** -/
theorem fluxEntropy_boxIncl {M : E → ℕ} {χ : EuclideanSpace ℂ (HeightConfig M)} (hχ : ‖χ‖ = 1)
    (B : Finset E) :
    fluxEntropy (boxIncl (heightEmb M) χ) B = ENNReal.ofReal (regionEntropy χ B) := by
  have hΩ : ‖boxIncl (heightEmb M) χ‖ = 1 := (LinearIsometry.norm_map _ _).trans hχ
  refine tendsto_nhds_unique (tendsto_regionEntropy_heightState hΩ B)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop M] with M' hM'
  have h1 : ‖cut (Set.range (heightEmb M')) (boxIncl (heightEmb M) χ)‖ = 1 := by
    rw [← boxIncl_boxRestr]
    exact (congrArg norm (boxIncl_extend hM' χ)).trans hΩ
  rw [heightState, h1, Complex.ofReal_one, inv_one, one_smul]
  exact congrArg ENNReal.ofReal (regionEntropy_extend hM' B χ).symm

end General

/-! ### Compact QED -/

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
  obtain ⟨C, e₀, hC, h0, h1, H⟩ := exists_entropy_restrictVector_le_rpow hg hΔ
  refine ⟨4 * C, e₀, by positivity, h0, h1, fun L Ω E₀ hsec Q ↦ ?_⟩
  have hΩ := hsec.norm_eq_one
  refine fluxEntropy_le_of_eventually hΩ ?_
  obtain ⟨n₀, hn₀⟩ := exists_norm_cut_compl_heightEmb_le hg hΔ
  filter_upwards [eventually_ge_atTop (logHeight n₀ (0, 0))] with M hM
  rw [mul_assoc]
  exact regionEntropy_heightState_le hΩ (hn₀ n₀ le_rfl L Ω E₀ hsec (0, 0) M hM)
    fun K n hn hnK ↦ H L Ω E₀ hsec Q K n hn hnK

/-- **The entropy of the ground state near a point, from the ground state with a cutoff.** This is
`LGT.CompactQED.exists_abs_regionEntropy_logHeight_sub_le` without a cutoff for `Ω`: for a set `B`
of links at distance at most `n` from `c` the entropy of `Ω` is finite and differs from that of the
ground state `Φ` with the heights `⌈log (n + d(e, c))⌉` by at most `n^{-s}`. -/
theorem exists_abs_fluxEntropy_logHeight_sub_le {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ (lam : ℝ) (k : ℕ), 0 ≤ lam ∧ ∀ s : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (L : ℕ) (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
        (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
          (fluxSector (squareLinks L) 0) Ω E₀ Δ →
        ∀ c : ℤ × ℤ, ∃ (E : ℝ) (Φ : EuclideanSpace ℂ (HeightConfig (logHeight (L := L) n c))),
          ‖Φ‖ = 1 ∧
          IsGapped (boxMatrix (heightEmb (logHeight n c))
            (penalized (squareLinks L) (plaquettes L) g lam k).diag
            (hoppingPart (penalized (squareLinks L) (plaquettes L) g lam k))) E (Δ / 2) ∧
          groundSpace (boxMatrix (heightEmb (logHeight n c))
            (penalized (squareLinks L) (plaquettes L) g lam k).diag
            (hoppingPart (penalized (squareLinks L) (plaquettes L) g lam k))) E =
              Submodule.span ℂ {Φ} ∧
          ∀ B : Finset (Link L),
            (∀ e ∈ B, |((e.1.1 : ℕ) : ℤ) - c.1| ≤ n ∧ |((e.1.2 : ℕ) : ℤ) - c.2| ≤ n) →
            fluxEntropy Ω B ≠ ∞ ∧
              |(fluxEntropy Ω B).toReal - regionEntropy Φ B| ≤ ((n : ℝ) ^ s)⁻¹ := by
  obtain ⟨lam, k, hlam, H⟩ := exists_abs_regionEntropy_logHeight_sub_le hg hΔ
  refine ⟨lam, k, hlam, fun s ↦ ?_⟩
  obtain ⟨n₀, H⟩ := H s
  refine ⟨n₀, fun n hn L Ω E₀ hsec c ↦ ?_⟩
  obtain ⟨E, Φ, hΦ, hgap, hspan, -, h⟩ := H n hn L Ω E₀ hsec c
  refine ⟨E, Φ, hΦ, hgap, hspan, fun B hB ↦
    abs_fluxEntropy_sub_le_of_eventually hsec.norm_eq_one ?_⟩
  filter_upwards [eventually_ge_atTop (logHeight n c)] with M hM
  exact (h B hB M hM).1

/-- **The area law for the ground state itself, from the two bounds of the scan and the
amplification.** This is `LGT.CompactQED.exists_regionEntropy_le_of_scan` without a cutoff in the
conclusion. The three bounds are hypotheses on the restrictions of `Ω` to `|l_e| ≤ M_e`, on the
vertices with their two outgoing links, **for all large heights `M`**; how large may depend on `L`,
on `Ω` and on `A`. Then the entropy of `Ω` on the outgoing links of `A` is at most `C |∂A|`, and `C`
does not depend on `L`, `Ω` or `A`.

**The gap and the three bounds are hypotheses**, and the three bounds are not proved for compact
QED: this is an implication and not an area law. -/
theorem exists_fluxEntropy_le_of_scan {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ e₀ < 1 ∧ ∀ {ℓ θ a : ℝ}, 0 < ℓ → ℓ < 1 → 0 < θ → θ < 1 → 0 ≤ a →
      ∀ (N : ℝ → ℕ) (K : ℝ → ℝ) (N' : ℝ → ℕ) (C₂ : ℝ → ℝ) (N₂ : ℝ → ℕ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
        (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
          (fluxSector (squareLinks L) 0) Ω E₀ Δ →
        ∀ A : Finset ↥(rectangularDomain L L),
          (∀ᶠ M : Link L → ℕ in atTop,
            RoughScanBound (vertexVector M (heightState Ω M)) A e₀ ℓ θ a N ∧
            SharpScanBound (vertexVector M (heightState Ω M)) A K N' ∧
            ∀ C₁, Amplification (vertexVector M (heightState Ω M)) A C₁ (C₂ C₁) (N₂ C₁)) →
          fluxEntropy Ω (linksOf A) ≤ ENNReal.ofReal
            (C * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card) := by
  obtain ⟨e₀, h0, h1, H⟩ := exists_regionEntropy_le_of_scan hg hΔ
  refine ⟨e₀, h0, h1, fun hℓ hℓ1 hθ hθ1 ha N K N' C₂ N₂ ↦ ?_⟩
  obtain ⟨C, hC, H⟩ := H hℓ hℓ1 hθ hθ1 ha N K N' C₂ N₂
  refine ⟨C, hC, fun L Ω E₀ hsec A hA ↦ fluxEntropy_le_of_eventually hsec.norm_eq_one ?_⟩
  obtain ⟨n₀, hn₀⟩ := exists_norm_cut_compl_heightEmb_le hg hΔ
  filter_upwards [hA, eventually_ge_atTop (logHeight n₀ (0, 0))] with M ⟨h2, h3, h4⟩ hM
  rw [← regionEntropy_vertexVector]
  exact H L Ω E₀ hsec M (hn₀ n₀ le_rfl L Ω E₀ hsec (0, 0) M hM) A h2 h3 h4

end CompactQED

end LGT

end
