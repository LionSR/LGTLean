/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDEntropy
import LGTLean.States.AmplificationPadding
import LGTLean.States.AmplificationScales

/-!
# The amplification for compact QED without a cutoff

The reduction of the area law for compact QED (`LGT.CompactQED.exists_regionEntropy_le_of_scan`) has
the amplification bound of the ground state as a hypothesis. Here this bound is **proved** for the
ground state with a gap (`LGT.CompactQED.exists_amplification`), from
`LGT.AreaLawInterface.amplificationStatement`, a theorem on a unit vector and a family of local
constraints that does not mention a gauge theory.

**The gap is a hypothesis, and this is not the area law.** The area law is reduced to the two bounds
of the scan, `LGT.AreaLawInterface.RoughScanBound` and `LGT.AreaLawInterface.SharpScanBound`, which
are open for compact QED (`LGT.CompactQED.exists_fluxEntropy_le_of_scanBounds`).

*Proof.* Let `T` be a region at the scale `n` and `c` a point of `T`. The ground state `Φ_n` of the
Hamiltonian with the fluxes cut off at `⌈log (n + d(e, c))⌉` has the same mutual information as `Ω`
up to `n^{-101}`, for regions within distance `n` of `c`
(`LGT.CompactQED.exists_abs_regionEntropy_logHeight_sub_le`). It has positive constraints with a gap
that does not depend on `n`, at the power `p = 2 · 10⁶`
(`LGT.CompactQED.exists_constraints_of_isGapped`). A vertex near the region has `O((log n)²)` of
them and `e^{O(log n)}` states, and the number of constraints grows at most as the square of the
distance. The spectrum of `Φ_n` at the cuts is concentrated
(`LGT.CompactQED.surprisalTail_vertexVector_le`), and the time and the radius are those of
`LGT.AreaLawInterface.exists_time_radius`.

## Main results

* `LGT.CompactQED.log_vertexDim_logHeight_le` — the number of states of a vertex near the region.
* `LGT.CompactQED.exists_amplification` — **the amplification bound**.
* `LGT.CompactQED.exists_regionEntropy_le_of_scanBounds`,
  `LGT.CompactQED.exists_fluxEntropy_le_of_scanBounds` — **the area law from the two bounds of the
  scan**, for the restrictions of the ground state and for the ground state itself.
-/

open Filter ManyBody Matrix LGT.FluxTail LGT.PlanarLinks LGT.AreaLawInterface LGT.StrongCoupling
open LGT.BootstrapScales
open TNLean.PEPS TNLean.PEPS.AreaLaw
open scoped lp Topology ComplexOrder MatrixOrder

noncomputable section

namespace LGT

namespace CompactQED

variable {L : ℕ}

/-- **The number of states of a vertex** within distance `4 n` of the point `c`, for the heights
`⌈log (n + d(e, c))⌉`: its logarithm is at most `4 (3 + log n)`. -/
theorem log_vertexDim_logHeight_le {n : ℕ} (hn : 1 ≤ n) {c : ℤ × ℤ}
    {u : ↥(rectangularDomain L L)} (hu : supDist u.val c ≤ 4 * n) :
    Real.log (vertexDim (logHeight (L := L) n c) u) ≤ 4 * (3 + Real.log n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set h := ⌈Real.log (n + (supDist u.val c : ℝ))⌉₊ with hh
  have hcard : vertexDim (logHeight (L := L) n c) u = (2 * h + 1) ^ 2 := by
    rw [vertexDim, Fintype.card_pi, Fin.prod_univ_two, Fintype.card_coe, Fintype.card_coe,
      Int.card_Icc, Int.card_Icc, logHeight_symm, logHeight_symm, ← hh, sq]
    have : ((h : ℤ) + 1 - -(h : ℤ)).toNat = 2 * h + 1 := by omega
    rw [this]
  have h1 : (h : ℝ) ≤ 3 + Real.log n := by
    have h2 : Real.log (n + (supDist u.val c : ℝ)) ≤ 2 + Real.log n := by
      have h3 : (n : ℝ) + (supDist u.val c : ℝ) ≤ Real.exp 2 * n := by
        have h4 : (supDist u.val c : ℝ) ≤ 4 * n := by exact_mod_cast hu
        have h5 : (5 : ℝ) ≤ Real.exp 2 := by
          have h6 := Real.exp_one_gt_d9
          have h7 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        nlinarith
      calc _ ≤ Real.log (Real.exp 2 * n) := Real.log_le_log (by positivity) h3
        _ = _ := by rw [Real.log_mul (Real.exp_pos 2).ne' hn0.ne', Real.log_exp]
    have h3 : 0 ≤ Real.log (n + (supDist u.val c : ℝ)) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [(Nat.cast_nonneg (supDist u.val c) : (0 : ℝ) ≤ _)])
    linarith [Nat.ceil_lt_add_one h3]
  rw [hcard]
  push_cast
  rw [Real.log_pow]
  have h2 : Real.log (2 * (h : ℝ) + 1) ≤ 2 * h := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * h + 1)
    linarith
  push_cast
  linarith

/-- The distance of two vertices in the plane is at most their distance in the graph. -/
theorem supDist_le_dist {u v : ↥(rectangularDomain L L)}
    (h : (planeDomainGraph (rectangularDomain L L)).Reachable u v) :
    supDist u.val v.val ≤ (planeDomainGraph (rectangularDomain L L)).dist u v := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  exact supDist_le_of_walk p hp.le

theorem supDist_le_of_mem {u v : ↥(rectangularDomain L L)} : supDist u.val v.val ≤ L := by
  have hu := mem_rectangularDomain.1 u.property
  have hv := mem_rectangularDomain.1 v.property
  simp only [supDist]
  omega

/-- The outgoing links of vertices within distance `n` of `c`. -/
theorem abs_le_of_mem_linksOf {B : Finset ↥(rectangularDomain L L)} {n : ℕ} {c : ℤ × ℤ}
    (hB : ∀ u ∈ B, supDist u.val c ≤ n) {e : Link L} (he : e ∈ linksOf B) :
    |((e.1.1 : ℕ) : ℤ) - c.1| ≤ n ∧ |((e.1.2 : ℕ) : ℤ) - c.2| ≤ n := by
  have h := hB _ (mem_linksOf.1 he)
  rw [rectangleSiteEquiv_val] at h
  have h1 : ((supDist (rectangleEmbedding e.1) c : ℕ) : ℤ) ≤ n := by exact_mod_cast h
  rw [natCast_supDist] at h1
  exact max_le_iff.1 h1

/-- The height that is sufficient for all scales at which a region can be clear in the `L × L`
lattice. -/
def sufficientHeight (L : ℕ) : ℕ := ⌈Real.log (2 * (L + 1) ^ 2 + L)⌉₊

/-- For the scales `n < (L + 1)²` and the points within distance `n` of a vertex, the heights are at
most `sufficientHeight L`. -/
theorem logHeight_le_sufficientHeight {n : ℕ} (hn1 : 1 ≤ n) (hn : n < (L + 1) ^ 2) {c : ℤ × ℤ}
    {u : ↥(rectangularDomain L L)} (hu : supDist u.val c ≤ n) (e : Link L) :
    logHeight n c e ≤ sufficientHeight L := by
  obtain ⟨v, b⟩ := e
  obtain ⟨x, rfl⟩ := (rectangleSiteEquiv L L).symm.surjective v
  rw [logHeight_symm, sufficientHeight]
  refine Nat.ceil_mono (Real.log_le_log ?_ ?_)
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    positivity
  · have h1 := (supDist_triangle x.val u.val c).trans (add_le_add supDist_le_of_mem hu)
    have h2 : n + supDist x.val c ≤ 2 * (L + 1) ^ 2 + L := by omega
    exact_mod_cast h2

/-- At the scales `n ≥ (L + 1)²` there is nothing to prove: the neighborhood of the collar is the
whole lattice. -/
theorem collar_eq_univ_of_le {A : Finset ↥(rectangularDomain L L)} {T : Finset (ℤ × ℤ)} {n : ℕ}
    (hn : (L + 1) ^ 2 ≤ n) (hT : (target A T).Nonempty) (hclear : IsClear A T n) :
    collar A T n = Finset.univ := by
  obtain ⟨x, hx⟩ := hT
  obtain ⟨hxA, hxT⟩ := Finset.mem_filter.1 hx
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast this.trans hn
  have hL (a : ℝ) (ha : 1 / 2 ≤ a) : (L : ℝ) + 1 ≤ (n : ℝ) ^ a := by
    calc (L : ℝ) + 1 = (((L : ℝ) + 1) ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
      _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by gcongr; exact_mod_cast hn
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 ha
  -- `A` has no boundary
  have hA : A = Finset.univ := by
    rcases (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).eq_empty_or_nonempty
      with h0 | hne
    · exact (eq_empty_or_eq_univ_of_edgeBoundary (preconnected_rectangularDomain L) h0).resolve_left
        fun h ↦ by simp [h] at hxA
    · obtain ⟨y, hy, z, hz, h1⟩ := exists_lt_supDist_of_isClear hne ⟨x, hx⟩ hclear
      have h2 : ((supDist y z : ℤ) : ℝ) ≤ L := by
        exact_mod_cast supDist_le_of_mem (u := ⟨y, hy⟩) (v := ⟨z, hz⟩)
      have h3 := hL (Exponents.beta : ℝ) (by norm_num [Exponents.beta, Exponents.boxError])
      linarith
  have hw : L ≤ width n := Nat.le_floor (by
    have := hL (1 - (Exponents.amplificationEpsilon : ℝ))
      (by norm_num [Exponents.amplificationEpsilon])
    linarith)
  refine Finset.eq_univ_of_forall fun y ↦ Finset.mem_filter.2 ⟨by simp [hA], ?_⟩
  have h1 := (supDist_le_of_mem (u := x) (v := y)).trans hw
  rw [mem_ambientDilation_iff]
  refine ⟨x.val, hxT, ?_⟩
  simp only [supDist] at h1
  omega

/-- A smaller gap: `γ (1 - |Ψ⟩⟨Ψ|) ≤ γ' (1 - |Ψ⟩⟨Ψ|)` for `γ ≤ γ'`. -/
theorem smul_groundComplement_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ψ : EuclideanSpace ℂ ι} (hΨ : ‖Ψ‖ = 1) {γ γ' : ℝ} (h : γ ≤ γ') :
    (γ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ))) ≤
      (γ' : ℂ) • (1 - vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ))) := by
  have hP : IsStarProjection (vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ))) :=
    Entropy.blankOuterProduct_isStarProjection _ (by simpa using hΨ)
  exact smul_le_smul_of_nonneg_right (by exact_mod_cast h) hP.one_sub.nonneg

theorem width_le {n : ℕ} (hn : 1 ≤ n) : width n ≤ n := by
  refine Nat.floor_le_of_le ?_
  calc (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) ≤ (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
          (by norm_num [Exponents.amplificationEpsilon])
    _ = n := Real.rpow_one _

/-- A square is at most a constant times a stretched exponential. -/
theorem mul_add_one_sq_le {θ α D m : ℝ} (hθ : 0 < θ) (hα : 0 < α) (hD : 0 ≤ D) (hm : 0 ≤ m) :
    m * (D + 1) ^ 2 ≤ polyStretchedExpBound θ α * m * Real.exp (θ * D ^ α) := by
  have h := one_add_sq_mul_exp_neg_rpow_le_polyStretchedExpBound hθ hα hD
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h
  calc m * (D + 1) ^ 2 = m * (1 + D) ^ 2 := by ring
    _ ≤ m * (polyStretchedExpBound θ α * Real.exp (θ * D ^ α)) := mul_le_mul_of_nonneg_left h hm
    _ = _ := by ring

/-- A vertex near the collar of a region of diameter `n` is within distance `2 n + r` of every point
of the region. -/
theorem supDist_le_of_mem_graphNeighborhood_collar {A : Finset ↥(rectangularDomain L L)}
    {T : Finset (ℤ × ℤ)} {n : ℕ} (hn : 1 ≤ n) (hdiam : ∀ x ∈ T, ∀ y ∈ T, supDist x y ≤ n)
    {c : ℤ × ℤ} (hc : c ∈ T) {r : ℕ} {u : ↥(rectangularDomain L L)}
    (hu : u ∈ graphNeighborhood (planeDomainGraph (rectangularDomain L L)) (collar A T n) r) :
    supDist u.val c ≤ 2 * n + r := by
  obtain ⟨t, ht, htu⟩ := exists_supDist_le_of_mem_graphNeighborhood ⟨c, hc⟩
    (fun x hx ↦ (Finset.mem_filter.1 hx).2) hu
  have h1 : supDist t u.val ≤ width n + r := by exact_mod_cast htu
  have h2 := supDist_triangle u.val t c
  have h3 := hdiam t ht c hc
  have h4 := width_le hn
  rw [supDist_comm] at h1
  omega

/-- The vertices of a term that crosses a cut are within distance two of the cut region. -/
theorem exists_supDist_le_of_mem_crossingTerms {Z : Finset ↥(rectangularDomain L L)}
    {j : TermLabel L} (hj : j ∈ crossingTerms (termSupport (L := L)) Z)
    {u : ↥(rectangularDomain L L)} (hu : u ∈ termSupport j) :
    ∃ y ∈ Z, supDist u.val y.val ≤ 2 := by
  obtain ⟨⟨y, hy, hyZ⟩, -⟩ := mem_crossingTerms.1 hj
  have h1 := edist_le_of_mem_termSupport j u hu y hy
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top 2) h1)
  exact ⟨y, hyZ, supDist_le_of_walk p (by
    rw [← hp] at h1
    exact_mod_cast h1)⟩

/-- **The amplification for compact QED without a cutoff.** For every coupling `g ≠ 0`, every
`Δ > 0` and every `C₀` there is `N` with the following property. Let `Ω` be a normalized ground
state of the untruncated Hamiltonian on the `L × L` square lattice, for any `L`, among the states
without static charges, with a gap `Δ` among these states, and let `M` be heights of at least
`sufficientHeight L` with a weight of at most `1/4` outside `|l_e| ≤ M_e`. Then the normalized
restriction of `Ω` to `|l_e| ≤ M_e`, on the vertices with their two outgoing links, satisfies for
every set `A` of vertices the amplification bound with the input constant `C₀`, the constant `1` and
the threshold `N`.

`N` does not depend on `L`, `Ω`, `M` or `A`. **The gap is a hypothesis.** -/
theorem exists_amplification {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) (C₀ : ℝ) :
    ∃ N : ℕ, ∀ (L : ℕ) (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
      (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
        (fluxSector (squareLinks L) 0) Ω E₀ Δ →
      ∀ M : Link L → ℕ, (∀ e, sufficientHeight L ≤ M e) →
        ‖cut (Set.range (heightEmb M))ᶜ Ω‖ ≤ 1 / 2 →
      ∀ A : Finset ↥(rectangularDomain L L),
        Amplification (vertexVector M (heightState Ω M)) A C₀ 1 N := by
  classical
  obtain ⟨lam, k, hlam, HT⟩ := exists_abs_regionEntropy_logHeight_sub_le hg hΔ
  obtain ⟨n₀, HT⟩ := HT 101
  have hg2 : 0 < (g ^ 2)⁻¹ := by positivity
  set J := (g ^ 2)⁻¹ + 2 * lam with hJ
  have hJ0 : 0 < J := by positivity
  have hΔ2 : 0 < Δ / 2 := half_pos hΔ
  have hp : 1 ≤ constraintPower := by norm_num [constraintPower]
  have hα : 0 < constraintExponent := by rw [constraintExponent_eq]; norm_num
  have hα1 : constraintExponent ≤ 1 := by rw [constraintExponent_eq]; norm_num
  -- the constants of the constraints
  set G₀ := Δ / 2 / SpectralFilter.positiveNormalization constraintPower (Δ / 2 / 2) J
  set G := min G₀ 1
  have hG : 0 < G :=
    lt_min (div_pos hΔ2 (SpectralFilter.positiveNormalization_pos _ _ _)) one_pos
  set C := SpectralFilter.positiveConstraintLocalityConst constraintPower (Δ / 2) J
    (localizationPrefactor 2 2 2) (1 / 2)
  have hC : 0 ≤ C := SpectralFilter.positiveConstraintLocalityConst_nonneg _ _ _ _ _
  set c₁ := SpectralFilter.positiveConstraintLocalityRate constraintPower (Δ / 2)
    (localizationVelocity 2 4 (6 * J)) (1 / 2)
  have hc₁ : 0 < c₁ := SpectralFilter.positiveConstraintLocalityRate_pos hp hΔ2
    (localizationVelocity_pos _ _ _) one_half_pos
  obtain ⟨a, v₁, γ, ha, hv₁, hγ, hAmp⟩ :=
    amplificationStatement C c₁ constraintExponent hC hc₁ hα hα1
  -- the data at the scale `n`
  set B := g ^ 2 * (1 + 3) ^ 2 / J + 2 + 6 with hB
  have hB1 : 1 ≤ B := by
    have : 0 ≤ g ^ 2 * (1 + 3) ^ 2 / J := by positivity
    linarith
  set θ := min (c₁ / 2) (c₁ / (4 * (2 : ℝ) ^ constraintExponent)) / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  set P := polyStretchedExpBound θ constraintExponent
  have hP1 : 1 ≤ P := one_le_polyStretchedExpBound hθ0 _
  have hN : Tendsto (fun n : ℕ ↦ n) atTop atTop := tendsto_id
  have hlog : PolyLog atTop (fun n : ℕ ↦ n) fun n : ℕ ↦ Real.log n :=
    ⟨1, 1, zero_le_one, Eventually.of_forall fun n ↦ by
      rw [abs_of_nonneg (Real.log_natCast_nonneg n)]; simp⟩
  let μ : ℕ → ℝ := fun n ↦ B * (1 + Real.log n) ^ 2
  let ν : ℕ → ℝ := fun n ↦ P * (B * (1 + Real.log n) ^ 2)
  let d : ℕ → ℝ := fun n ↦ 4 * (3 + Real.log n)
  have hμ : PolyLog atTop (fun n : ℕ ↦ n) μ :=
    (PolyLog.const hN B).mul (((PolyLog.const hN 1).add hN hlog).pow hN 2)
  have hν : PolyLog atTop (fun n : ℕ ↦ n) ν := (PolyLog.const hN P).mul hμ
  have hd : PolyLog atTop (fun n : ℕ ↦ n) d :=
    (PolyLog.const hN 4).mul ((PolyLog.const hN 3).add hN hlog)
  have hμ1 (n) : 1 ≤ μ n := one_le_mul_of_one_le_of_one_le hB1
    (one_le_pow₀ (by linarith [Real.log_natCast_nonneg n]))
  have hν1 (n) : 1 ≤ ν n := one_le_mul_of_one_le_of_one_le hP1 (hμ1 n)
  have hμ0 (n) : 0 ≤ μ n := zero_le_one.trans (hμ1 n)
  have hν0 (n) : 0 ≤ ν n := zero_le_one.trans (hν1 n)
  have hd0 (n) : 0 ≤ d n := by
    have := Real.log_natCast_nonneg n
    simp only [d]
    linarith
  set C₀' := max C₀ 0 + 1
  have hC₀' : 0 ≤ C₀' := by positivity
  have hϑ : 0 ≤ J / (Δ / 2) := by positivity
  obtain ⟨N, hNall⟩ := eventually_atTop.1 (((exists_time_radius hG hc₁ ha hv₁ hγ hC₀' hμ0 hν0 hμ hν
    101).and (eventually_tail_le hϑ hd (2 * (4 * (101 + 2))))).and
      ((((PolyLog.const hN 25).add hN ((PolyLog.const hN 240).mul hd)).eventually_le_rpow hN
        one_pos).and (eventually_ge_atTop (max n₀ 2))))
  refine ⟨N, fun L Ω E₀ hsec M hM hMcut A n hn T hdiam hT hclear hcard hX hY hS hI ↦ ?_⟩
  obtain ⟨⟨hscale, htail⟩, hout, hn01⟩ := hNall n hn
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn01
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  -- the large scales
  rcases le_or_gt ((L + 1) ^ 2) n with hbig | hsmall
  · refine ⟨0, by rw [Nat.cast_zero, one_mul]; positivity, fun Z _ J' hJ' ↦ ?_⟩
    rw [collar_eq_univ_of_le hbig hT hclear] at hJ'
    have hJ0 : J' = ∅ := Finset.eq_empty_of_forall_notMem fun y hy ↦
      Finset.disjoint_left.1 hJ' hy (subset_graphNeighborhood (Finset.mem_univ y))
    rw [hJ0, regionMutualInformation, Finset.union_empty, regionEntropy_empty _ _
      ((norm_vertexVector _).trans (norm_heightState hsec.norm_eq_one hMcut))]
    have : (0 : ℝ) ≤ 1 * ((n : ℝ) ^ 100)⁻¹ := by positivity
    linarith
  -- a point of `T` and the truncated ground state
  obtain ⟨x₀, hx₀⟩ := hT
  obtain ⟨hx₀A, hx₀T⟩ := Finset.mem_filter.1 hx₀
  set c := x₀.val with hc
  obtain ⟨E, Φ, hΦ, hgap, hspan, -, Htr⟩ := HT n ((le_max_left _ _).trans hn01) L Ω E₀ hsec c
  have hMh : ∀ e, logHeight n c e ≤ M e := fun e ↦
    (logHeight_le_sufficientHeight hn1 hsmall (u := x₀) (by simp [hc]) e).trans (hM e)
  obtain ⟨κ, _, an, K, hK, hKgap, hKtail, hKcount⟩ := exists_constraints_of_isGapped
    (logHeight (L := L) n c) g hlam k hΔ2 hJ0 le_rfl hp (by norm_num : (0 : ℝ) ≤ 3) hn1 c
    (logHeight_symm n c) hΦ hgap hspan
  set Ψ := vertexVector (logHeight (L := L) n c) Φ with hΨ
  have hΨ1 : ‖Ψ‖ = 1 := (norm_vertexVector _).trans hΦ
  let F : ConstraintFamily (q := vertexDim (logHeight (L := L) n c)) Ψ κ G C c₁
      constraintExponent :=
    { anchor := an
      term := K
      nonneg := fun i ↦ (hK i).1
      le_one := fun i ↦ (hK i).2.1
      mulVec_eq_zero := fun i ↦ (hK i).2.2
      gap := (smul_groundComplement_mono hΨ1 (min_le_left _ _)).trans hKgap
      tail := hKtail }
  set X := target A T with hXdef
  set S₀ := collar A T n with hS₀def
  -- distances
  have hXc : ∀ u ∈ X, supDist u.val c ≤ n := fun u hu ↦
    hdiam _ (Finset.mem_filter.1 hu).2 _ hx₀T
  have hnear (r : ℕ) (u) (hu : u ∈ graphNeighborhood (planeDomainGraph (rectangularDomain L L))
      S₀ r) : supDist u.val c ≤ 2 * n + r :=
    supDist_le_of_mem_graphNeighborhood_collar hn1 hdiam hx₀T hu
  have hS₀c : ∀ u ∈ S₀, supDist u.val c ≤ 2 * n := fun u hu ↦ by
    simpa using hnear 0 u (subset_graphNeighborhood hu)
  have hXS : X ⊆ S₀ := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨h1, mem_ambientDilation_iff.2 ⟨x.val, h2, by omega, by omega,
      by omega, by omega⟩⟩
  -- the transfer of the mutual information
  have Htr' (Z J' : Finset ↥(rectangularDomain L L)) (hZ : Z ⊆ X) (hZJ : Disjoint Z J') :
      |regionMutualInformation (vertexVector M (heightState Ω M)) Z J' -
        regionMutualInformation Ψ Z J'| ≤ ((n : ℝ) ^ 101)⁻¹ := by
    rw [regionMutualInformation_vertexVector, hΨ, regionMutualInformation_vertexVector]
    exact ((Htr (linksOf Z) (fun e he ↦ abs_le_of_mem_linksOf (fun u hu ↦ hXc u (hZ hu)) he) M
      hMh).2 _ (linksOf_disjoint hZJ))
  have hpow : ((n : ℝ) ^ 101)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hnR)
  have hdisj : Disjoint X S₀ᶜ := Finset.disjoint_left.2 fun x hx hx' ↦
    Finset.mem_compl.1 hx' (hXS hx)
  set I := regionMutualInformation Ψ X S₀ᶜ with hIdef
  have hI0 : 0 ≤ I := regionMutualInformation_nonneg _ Ψ hΨ1 _ _ hdisj
  have hIle : I ≤ C₀' * (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) := by
    have h1 := (abs_le.1 (Htr' X S₀ᶜ subset_rfl hdisj)).1
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) :=
      Real.one_le_rpow hnR (by norm_num [Exponents.amplificationEpsilon])
    have h3 : C₀ * (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) ≤
        max C₀ 0 * (n : ℝ) ^ (1 - (Exponents.amplificationEpsilon : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    simp only [C₀', add_mul, one_mul]
    linarith
  obtain ⟨t, r, ht, hr, b1, b2, b3⟩ := hscale I hI0 hIle S₀.card hcard
  have hrn : r ≤ n := by
    have : (r : ℝ) ≤ n := hr.trans (by
      calc (n : ℝ) ^ (Exponents.radiusExponent : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR (by
              norm_num [Exponents.radiusExponent, Exponents.alpha, Exponents.amplificationPower,
                Exponents.amplificationEpsilon])
        _ = n := Real.rpow_one _)
    exact_mod_cast this
  refine ⟨r, by rwa [one_mul], fun X' hX' J' hJ' ↦ ?_⟩
  -- the number of constraints
  have hcount (x) (D : ℝ) (hD : 0 ≤ D) (hx : (supDist x.val c : ℝ) ≤ 3 * n + D) :
      (F.count x : ℝ) ≤ μ n * (D + 1) ^ 2 := by
    have h1 := hKcount x D hD hx
    exact le_trans (le_of_eq (by rw [ConstraintFamily.count])) h1
  have hmain := hAmp _ _ κ G Ψ hΨ1 F X S₀ hXS 101 n r t ((n : ℝ) ^ ((3 : ℝ) / 5)) (μ n) (ν n)
    (10 * d n) hn2 (min_le_right _ _) ht (by positivity) (hμ1 n)
    (hν1 n) ?_ ?_ ?_ ?_ b1 b2 b3 X' hX' J' hJ'
  · -- back to `Ω`
    have hdisj' : Disjoint X' J' := (hJ'.mono_right
      ((hX'.trans hXS).trans subset_graphNeighborhood)).symm
    have h1 := (abs_le.1 (Htr' X' J' hX' hdisj')).2
    have h2 : 25 + 240 * d n ≤ n := by simpa using (le_abs_self _).trans hout
    have h3 : ((n : ℝ) ^ 100)⁻¹ = n * ((n : ℝ) ^ 101)⁻¹ := by
      rw [pow_succ]
      field_simp
    have h4 : 0 ≤ ((n : ℝ) ^ 101)⁻¹ := by positivity
    rw [one_mul, h3]
    nlinarith [mul_le_mul_of_nonneg_right h2 h4]
  · -- the dimension of the target
    calc ∑ v ∈ X, Real.log (vertexDim (logHeight (L := L) n c) v) ≤ X.card • d n :=
          Finset.sum_le_card_nsmul _ _ _ fun v hv ↦
            log_vertexDim_logHeight_le hn1 ((hXc v hv).trans (by omega))
      _ ≤ 10 * d n * (n : ℝ) ^ 2 := by
          have h1 : (X.card : ℝ) ≤ 10 * (n : ℝ) ^ 2 := by
            exact_mod_cast (Finset.card_le_card hXS).trans hcard
          rw [nsmul_eq_mul]
          nlinarith [mul_le_mul_of_nonneg_right h1 (hd0 n)]
  · -- near the region
    intro x hx
    have h1 : supDist x.val c ≤ 3 * n := (hnear r x hx).trans (by omega)
    simpa using hcount x 0 le_rfl (by rw [add_zero]; exact_mod_cast h1)
  · -- far from the region
    intro x s hs hreach
    set D := ((planeDomainGraph (rectangularDomain L L)).dist x s : ℝ)
    have hD : 0 ≤ D := Nat.cast_nonneg _
    have h1 : supDist x.val c ≤ 3 * n + (planeDomainGraph (rectangularDomain L L)).dist x s := by
      have h2 := supDist_triangle x.val s.val c
      have h3 := supDist_le_dist hreach
      have h4 := hS₀c s hs
      omega
    refine (hcount x D hD (by simp only [D]; exact_mod_cast h1)).trans ?_
    exact mul_add_one_sq_le hθ0 hα hD (hμ0 n)
  · -- the tails at the three cuts
    intro Z hZ
    have hZS : Z ⊆ S₀ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
      rcases hZ with rfl | rfl | rfl
      exacts [hXS, Finset.sdiff_subset, subset_rfl]
    have hZb : (edgeBoundary (planeDomainGraph (rectangularDomain L L)) Z).card ≤ 8 * n := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
      rcases hZ with rfl | rfl | rfl
      exacts [hX, hY, hS]
    refine (surprisalTail_vertexVector_le (logHeight (L := L) n c) g hlam k hΔ2 hJ0 le_rfl hΦ hgap
      hspan Z (hd0 n) (fun j hj u hu ↦ ?_) (by positivity)).trans (htail _ hZb)
    obtain ⟨y, hyZ, h2⟩ := exists_supDist_le_of_mem_crossingTerms hj hu
    have h3 := hS₀c y (hZS hyZ)
    have h4 := supDist_triangle u.val y.val c
    exact log_vertexDim_logHeight_le hn1 (by omega)

/-- **The area law for compact QED without a cutoff, from the two bounds of the scan.** This is
`LGT.CompactQED.exists_regionEntropy_le_of_scan` without the hypothesis on the amplification. **The
gap and the two bounds of the scan are hypotheses**, and the two bounds are not proved for compact
QED: this is an implication and not an area law. -/
theorem exists_regionEntropy_le_of_scanBounds {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ e₀ < 1 ∧ ∀ {ℓ θ a : ℝ}, 0 < ℓ → ℓ < 1 → 0 < θ → θ < 1 → 0 ≤ a →
      ∀ (N : ℝ → ℕ) (K : ℝ → ℝ) (N' : ℝ → ℕ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
        (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
          (fluxSector (squareLinks L) 0) Ω E₀ Δ →
        ∀ M : Link L → ℕ, (∀ e, sufficientHeight L ≤ M e) →
          ‖cut (Set.range (heightEmb M))ᶜ Ω‖ ≤ 1 / 2 →
        ∀ A : Finset ↥(rectangularDomain L L),
          RoughScanBound (vertexVector M (heightState Ω M)) A e₀ ℓ θ a N →
          SharpScanBound (vertexVector M (heightState Ω M)) A K N' →
          regionEntropy (vertexVector M (heightState Ω M)) A ≤
            C * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card := by
  obtain ⟨e₀, h0, h1, H⟩ := exists_regionEntropy_le_of_scan hg hΔ
  choose N₂ hN₂ using exists_amplification hg hΔ
  refine ⟨e₀, h0, h1, fun hℓ hℓ1 hθ hθ1 ha N K N' ↦ ?_⟩
  obtain ⟨C, hC, H⟩ := H hℓ hℓ1 hθ hθ1 ha N K N' (fun _ ↦ 1) N₂
  exact ⟨C, hC, fun L Ω E₀ hsec M hM hMcut A hrough hsharp ↦ H L Ω E₀ hsec M hMcut A hrough hsharp
    fun C₁ ↦ hN₂ C₁ L Ω E₀ hsec M hM hMcut A⟩

/-- **The area law for the entropy of the ground state of compact QED without a cutoff, from the two
bounds of the scan.** The entropy is that of `Ω` itself, on the outgoing links of a set `A` of
vertices. The two bounds are asked for the normalized restrictions of `Ω` to `|l_e| ≤ M_e`, for all
large heights `M`, with constants that do not depend on `M`, `L`, `Ω` or `A`. **The gap and the two
bounds are hypotheses**, and the two bounds are not proved: this is an implication and not an area
law. -/
theorem exists_fluxEntropy_le_of_scanBounds {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ e₀ < 1 ∧ ∀ {ℓ θ a : ℝ}, 0 < ℓ → ℓ < 1 → 0 < θ → θ < 1 → 0 ≤ a →
      ∀ (N : ℝ → ℕ) (K : ℝ → ℝ) (N' : ℝ → ℕ),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
        (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
          (fluxSector (squareLinks L) 0) Ω E₀ Δ →
        ∀ A : Finset ↥(rectangularDomain L L),
          (∀ᶠ M : Link L → ℕ in atTop,
            RoughScanBound (vertexVector M (heightState Ω M)) A e₀ ℓ θ a N ∧
            SharpScanBound (vertexVector M (heightState Ω M)) A K N') →
          fluxEntropy Ω (linksOf A) ≤ ENNReal.ofReal
            (C * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card) := by
  obtain ⟨e₀, h0, h1, H⟩ := exists_fluxEntropy_le_of_scan hg hΔ
  choose N₂ hN₂ using exists_amplification hg hΔ
  obtain ⟨n₀, hn₀⟩ := exists_norm_cut_compl_heightEmb_le hg hΔ
  refine ⟨e₀, h0, h1, fun hℓ hℓ1 hθ hθ1 ha N K N' ↦ ?_⟩
  obtain ⟨C, hC, H⟩ := H hℓ hℓ1 hθ hθ1 ha N K N' (fun _ ↦ 1) N₂
  refine ⟨C, hC, fun L Ω E₀ hsec A hA ↦ H L Ω E₀ hsec A ?_⟩
  filter_upwards [hA, eventually_ge_atTop (logHeight n₀ (0, 0)),
    eventually_ge_atTop fun _ ↦ sufficientHeight L] with M ⟨h2, h3⟩ hM hM'
  exact ⟨h2, h3, fun C₁ ↦ hN₂ C₁ L Ω E₀ hsec M hM'
    (hn₀ n₀ le_rfl L Ω E₀ hsec (0, 0) M hM) A⟩

end CompactQED

end LGT
