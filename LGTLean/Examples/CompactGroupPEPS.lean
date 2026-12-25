/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupStrongCouplingGap
import LGTLean.States.PEPS.GaugeInvariantApproximation

/-!
# Projected entangled pair states for the pure gauge theory of a compact group, without a cutoff

Let `H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + β̄_p tr U_p†)` be the Hamiltonian of the pure theory of a
compact matrix group on the `L × L` square lattice, with `a₀ ≤ a_e ≤ a₁` and `|β_p| ≤ B`, on the
untruncated space `ℓ²(links → κ)`, where `κ` labels an orthonormal eigenbasis of the electric energy
of a link.

* `LGT.YangMills.IsLinkBasis.exists_hasInvariantPEPS_of_physical_gap`: if a gauge-invariant ground
  vector `Ω` has a gap `Δ` on the gauge-invariant states, then a unit vector within `3/(2 L)` of `Ω`
  is a multiple of a projected entangled pair state on the vertices of bond dimension at most
  `A L^w`, on the states of the links with `E² ≤ C ⌈log (L + h₀)⌉²`, **and it is gauge
  invariant**. The constants depend on the group, `a₀`, `a₁`, `B` and `Δ` only. **The gap is a
  hypothesis.**
* `LGT.YangMills.IsLinkBasis.exists_groundVector_hasInvariantPEPS`: the same at strong coupling,
  `160 e N B < a₀ c`, **without a hypothesis on the gap**.
* `LGT.YangMills.IsLinkBasis.exists_groundVector_hasInvariantPEPS_of_scalar_commutant`: the same
  for `20 N B ≤ a₀ c`, if the commutant of the representation is the scalars and `N ≥ 2`.
* `LGT.YangMills.exists_hasInvariantPEPS_specialUnitary`: the same for `SU(N)`, `N ≥ 2`, with the
  Kogut–Susskind couplings, for `20 N ≤ g⁴ C_F`.

**What is not claimed.** The vector of the network is gauge invariant; symmetric single tensors are
the subject of `LGTLean/Examples/CompactGroupSymmetricPEPS.lean`. An error of the order of `1/L` is
that of the theorem in TNLean on which the proof rests; a smaller error is not treated. The
statements are about a lattice at a fixed coupling, uniform in its size, and not about a continuum
limit; the constants depend on the coupling.

**The bound is asymptotic.** The exponent `w` of the proof contains the congestion
`685013510424821760` of the routing in TNLean as a factor. An exact network for the state has a
smaller bond dimension than `A L^w` until `L` is of the order `10⁸` (an estimate). The physical
space of a tensor is that of two links below the cutoff, so its dimension grows like a power of
`log L`.

*The lattice.* `Link L` are the links that begin at the `L × L` vertices. The `2 L` links that leave
the square lie in no plaquette, and Gauss' law at their ends forces them into the constant function.
So `Ω` is the state of the open `L × L` lattice with its `(L - 1)²` plaquettes, times `2 L` links
without flux.

*Proof.* As for the area law (`LGTLean.Examples.CompactGroupAreaLaw`), with
`LGT.LocalCutoff.exists_hasNearbyPEPS`. The number of states of a link with `E² ≤ r` is at most a
power of `r` (`LGT.RepFunctions.exists_card_casimir_le`). The projection onto the gauge-invariant
vectors keeps the form of the network (`LGT.LocalCutoff.HasNearbyPEPS.exists_invariant`).
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PlanarLinks
open Matrix (specialUnitaryGroup)
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions CompactQED

theorem le_of_mem_states {κ : Type*} {f : κ → ℕ} {M : ℕ} {l : κ} (hl : l ∈ states f M) :
    f l ≤ M := by
  unfold states at hl
  split_ifs at hl with h
  · simpa using hl
  · simp at hl

section General

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- The number of states of a link with height at most `M` is at most `K e^(4 N² M)`. -/
theorem IsLinkBasis.exists_card_states_le {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) {C : ℝ} (hC : 0 < C) :
    ∃ K : ℝ, ∀ M : ℕ, ((states (fun k ↦ casimirHeight C (ev k)) M).card : ℝ) ≤
      K * Real.exp ((4 * Fintype.card n ^ 2 : ℕ) * M) := by
  obtain ⟨K, hK, H⟩ := exists_card_casimir_le μ hD hU hT
  refine ⟨K * (C + 1) ^ (2 * Fintype.card n ^ 2), fun M ↦ ?_⟩
  refine (H hb.haarInner_eq hb.casimir_eq (C * M ^ 2) _ fun k hk ↦
    (casimirHeight_le_iff hC).1
      (le_of_mem_states (f := fun k ↦ casimirHeight C (ev k)) hk)).trans ?_
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h1 : (M : ℝ) ≤ Real.exp M := by linarith [Real.add_one_le_exp (M : ℝ)]
  have h2 : 1 ≤ Real.exp M := Real.one_le_exp hM
  have h3 : max (C * (M : ℝ) ^ 2) 1 ≤ (C + 1) * Real.exp M ^ 2 := by
    have h4 : (M : ℝ) ^ 2 ≤ Real.exp M ^ 2 := pow_le_pow_left₀ hM h1 2
    have h5 : 1 ≤ Real.exp M ^ 2 := one_le_pow₀ h2
    exact max_le (by nlinarith) (by nlinarith)
  calc _ ≤ K * ((C + 1) * Real.exp M ^ 2) ^ (2 * Fintype.card n ^ 2) := by gcongr
    _ = _ := by
      rw [Real.exp_natCast_mul, mul_pow, ← pow_mul]
      ring

/-- **Projected entangled pair states for a compact gauge group on the square lattice, from a gap on
the gauge-invariant states.** For all bounds `0 < a₀ ≤ a₁` and `B` of the couplings and every
`Δ > 0` there are `C > 0`, `h₀`, `A` and `w` with the following property. Let `L ≥ 2`, and let `Ω`
be a normalized gauge-invariant vector with `H Ω = E₀ Ω` and
`E₀ ‖y‖² + Δ (‖y‖² - |⟨Ω, y⟩|²) ≤ ⟨y, H y⟩` for the gauge-invariant algebraic states `y`. Then a
unit vector within `3/(2 L)` of `Ω`, on the states of the links with `E² ≤ C ⌈log (L + h₀)⌉²`, is a
multiple of a projected entangled pair state on the vertices, with the two outgoing links of a
vertex as its physical space and with bond dimensions at most `A L^w`.

The constants do not depend on `L`, on the couplings within the bounds or on `Ω`. **The gap `Δ` is a
hypothesis.** For a gauge-invariant network see
`LGT.YangMills.IsLinkBasis.exists_hasInvariantPEPS_of_physical_gap`. -/
theorem IsLinkBasis.exists_hasNearbyPEPS_of_physical_gap [DecidableEq κ]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian)
    {a₀ a₁ B : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ (C : ℝ) (h₀ : ℕ) (A w : ℝ), 0 < C ∧ 0 < A ∧ 0 < w ∧
      ∀ {L : ℕ} {a : Link L → ℝ} {β : Corner L → ℂ} {Ω : ConfigL2 (Link L) κ} {E₀ : ℝ}, 2 ≤ L →
      (∀ e, a₀ ≤ a e) → (∀ e, a e ≤ a₁) → (∀ p, ‖β p‖ ≤ B) → ‖Ω‖ = 1 →
      (∀ v g, vertexGaugeL2 b (squareLinks L) v g Ω = Ω) →
      (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω k +
        (∑ p, hb.magneticOperator (β p) (plaquette p).steps) Ω k = E₀ * Ω k) →
      (∀ y ∈ (system (squareLinks L) (noMatter _ D)).physical,
        E₀ * ‖toL2 (configBasis b _ (Link L)) y‖ ^ 2 +
          Δ * (‖toL2 (configBasis b _ (Link L)) y‖ ^ 2 -
            ‖⟪Ω, toL2 (configBasis b _ (Link L)) y⟫_ℂ‖ ^ 2) ≤
          energyForm (fun k ↦ ∑ e, a e * ev (k e))
            (∑ p, hb.magneticOperator (β p) (plaquette p).steps)
              (toL2 (configBasis b _ (Link L)) y)) →
      HasNearbyPEPS (states (fun k ↦ casimirHeight C (ev k)) (uniformHeight (L + h₀))) A w
        (3 / (2 * L)) Ω := by
  have hev (k : κ) : 0 ≤ ev k :=
    casimir_eigenvalue_nonneg hD hU μ hTh hb.haarInner_eq hb.casimir_eq k
  obtain ⟨M, hM, hMD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have h := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hM hb.casimir_eq hMD
  obtain ⟨Z, hZ⟩ := exists_sum_exp_casimir_le μ hD hU hT ha₀
  obtain ⟨s, hs⟩ := hb.exists_isGappedGroundState_gaugeTerm hT hTh ha₀ hΔ.le
  obtain ⟨K, hK⟩ := hb.exists_card_states_le hT hM
  have hr : 0 ≤ 32 * Δ := by positivity
  obtain ⟨h₀, A, w, hA, hw, H⟩ := exists_hasNearbyPEPS
    (gaugeBounds (Fintype.card n) hM ha₀ ha₁ hB (2 * (32 * Δ) * s.card) Z) one_le_two
    (max B (32 * Δ)) (max (2 * Fintype.card n ^ 4) (3 * s.card)) hΔ K (4 * Fintype.card n ^ 2)
  refine ⟨M, h₀, A, w, hM, hA, hw, fun {L a β Ω E₀} hL ha ha' hβ hΩ1 hΩg hΩe hgap ↦ ?_⟩
  exact H hL
    (isPlanarHamiltonian_vertexTerm hb hev hM ha₀ ha₁ hB h (hZ hb.haarInner_eq hb.casimir_eq)
      ha ha' hβ (hb.isVertexTerm_vertexPenaltyL2 hT M s hr))
    (hb.hasSiteProducts_gaugeTerm_vertexPenaltyL2 s hr hβ) hK (hs ha hΩ1 hΩg hΩe hgap)

/-- **A gauge-invariant projected entangled pair state near a state without a cutoff.** There is a
unit vector `χ` on the links of the `L × L` square lattice with states in the finite set `s`, within
`ε` of `Ω` and **invariant under all gauge transformations at the vertices**, that is a multiple of
the vector of a projected entangled pair state on the vertices, with the two outgoing links of a
vertex as its physical space and with bond dimensions at most `A L^w`. -/
def HasInvariantPEPS [DecidableEq κ] (b : Module.Basis κ ℂ (Space D)) {L : ℕ} (s : Finset κ)
    (A w ε : ℝ) (Ω : ConfigL2 (Link L) κ) : Prop :=
  ∃ (χ : EuclideanSpace ℂ (Config fun _ : Link L ↦ ↥s))
    (P : TNLean.PEPS.Tensor (squareLatticeGraph L L) (Fintype.card ↥s ^ 2)) (z : ℂ), ‖χ‖ = 1 ∧
    ‖Ω - boxIncl (boxConfig fun _ : Link L ↦ s) χ‖ ≤ ε ∧
    blockVector χ = z • TNLean.PEPS.Approximation.pepsVector P ∧ (∀ e, 0 < P.bondDim e) ∧
    (∀ e, (P.bondDim e : ℝ) ≤ A * (L : ℝ) ^ w) ∧
    ∀ v g, vertexGaugeL2 b (squareLinks L) v g (boxIncl (boxConfig fun _ : Link L ↦ s) χ) =
      boxIncl (boxConfig fun _ : Link L ↦ s) χ

theorem mem_states_congr {κ : Type*} {f : κ → ℕ} {M : ℕ} {l l' : κ} (h : f l = f l') :
    l ∈ states f M ↔ l' ∈ states f M := by
  unfold states
  split_ifs
  · simp [h]
  · simp

/-- **The network may be taken gauge invariant**, if `Ω` is. -/
theorem IsLinkBasis.exists_invariant_of_hasNearbyPEPS [DecidableEq κ]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) {L : ℕ} (hL : 0 < L) {C : ℝ}
    {M : ℕ} {A w ε : ℝ} {Ω : ConfigL2 (Link L) κ}
    (h : HasNearbyPEPS (states (fun k ↦ casimirHeight C (ev k)) M) A w ε Ω) (hΩ : ‖Ω‖ = 1)
    (hε : ε < 1) (hinv : ∀ v g, vertexGaugeL2 b (squareLinks L) v g Ω = Ω) :
    HasInvariantPEPS b (states (fun k ↦ casimirHeight C (ev k)) M)
      ((Fintype.card ↥(states (fun k ↦ casimirHeight C (ev k)) M) : ℝ) ^ 4 * A) w ε Ω := by
  refine h.exists_invariant hL hΩ hε (Θ := vertexGaugeL2 b (squareLinks L))
    (fun x g ↦ hb.vertexGaugeL2_mem _ x g fun _ he ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)
    (fun x g ↦ ⟨g⁻¹, adjoint_extendL2 zero_le_one (hb.isL2Bounded_vertexGauge _ x g)
      ((isAdjoint_configBasis_iff b).2 (isAdjoint_vertexGauge _ x μ hD hU hb.haarInner_eq g))⟩)
    (fun x y hxy g g' ↦ ?_) (fun x g ψ ↦ ?_) hinv
  · have h1 := hb.isL2Bounded_vertexGauge (squareLinks L) x g
    have h2 := hb.isL2Bounded_vertexGauge (squareLinks L) y g'
    change extendL2 _ _ * extendL2 _ _ = extendL2 _ _ * extendL2 _ _
    rw [← extendL2_mul zero_le_one h1 h2, ← extendL2_mul zero_le_one h2 h1,
      (commute_vertexGauge_of_ne _ hxy g g').eq]
  · refine cut_extendL2 (hb.isL2Bounded_vertexGauge _ x g) (fun k k' h ↦ ?_) ψ
    have h1 := hb.ev_eq_of_repr_vertexGauge_ne_zero _ hT x g h
    rw [BoxEntropy.mem_range_boxConfig, BoxEntropy.mem_range_boxConfig]
    exact forall_congr' fun e ↦ mem_states_congr (by rw [h1 e])

/-- **Gauge-invariant projected entangled pair states for a compact gauge group on the square
lattice, from a gap on the gauge-invariant states.** For all bounds `0 < a₀ ≤ a₁` and `B` of the
couplings and every `Δ > 0` there are `C > 0`, `h₀`, `A` and `w` with the following property. Let
`L ≥ 2`, and let `Ω` be a normalized gauge-invariant vector with `H Ω = E₀ Ω` and
`E₀ ‖y‖² + Δ (‖y‖² - |⟨Ω, y⟩|²) ≤ ⟨y, H y⟩` for the gauge-invariant algebraic states `y`. Then a
**gauge-invariant** unit vector within `3/(2 L)` of `Ω`, on the states of the links with
`E² ≤ C ⌈log (L + h₀)⌉²`, is a multiple of a projected entangled pair state on the vertices, with
the two outgoing links of a vertex as its physical space and with bond dimensions at most `A L^w`.

The constants do not depend on `L`, on the couplings within the bounds or on `Ω`. **The gap `Δ` is a
hypothesis.** -/
theorem IsLinkBasis.exists_hasInvariantPEPS_of_physical_gap [DecidableEq κ]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian)
    {a₀ a₁ B : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ (C : ℝ) (h₀ : ℕ) (A w : ℝ), 0 < C ∧ 0 < A ∧ 0 < w ∧
      ∀ {L : ℕ} {a : Link L → ℝ} {β : Corner L → ℂ} {Ω : ConfigL2 (Link L) κ} {E₀ : ℝ}, 2 ≤ L →
      (∀ e, a₀ ≤ a e) → (∀ e, a e ≤ a₁) → (∀ p, ‖β p‖ ≤ B) → ‖Ω‖ = 1 →
      (∀ v g, vertexGaugeL2 b (squareLinks L) v g Ω = Ω) →
      (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω k +
        (∑ p, hb.magneticOperator (β p) (plaquette p).steps) Ω k = E₀ * Ω k) →
      (∀ y ∈ (system (squareLinks L) (noMatter _ D)).physical,
        E₀ * ‖toL2 (configBasis b _ (Link L)) y‖ ^ 2 +
          Δ * (‖toL2 (configBasis b _ (Link L)) y‖ ^ 2 -
            ‖⟪Ω, toL2 (configBasis b _ (Link L)) y⟫_ℂ‖ ^ 2) ≤
          energyForm (fun k ↦ ∑ e, a e * ev (k e))
            (∑ p, hb.magneticOperator (β p) (plaquette p).steps)
              (toL2 (configBasis b _ (Link L)) y)) →
      HasInvariantPEPS b (states (fun k ↦ casimirHeight C (ev k)) (uniformHeight (L + h₀))) A w
        (3 / (2 * L)) Ω := by
  obtain ⟨C, h₀, A, w, hC, hA, hw, H⟩ :=
    hb.exists_hasNearbyPEPS_of_physical_gap hT hTh ha₀ ha₁ hB hΔ
  obtain ⟨K, hK⟩ := hb.exists_card_states_le hT hC
  set d := 4 * Fintype.card n ^ 2 with hd
  set W : ℝ := max K 1 * (Real.exp 1 * (1 + h₀)) ^ d with hW
  have hW0 : 0 < W := by positivity
  refine ⟨C, h₀, W ^ 4 * A, 4 * d + w, hC, by positivity, by positivity,
    fun {L a β Ω E₀} hL ha ha' hβ hΩ1 hΩg hΩe hgap ↦ ?_⟩
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  obtain ⟨χ, P, z, h1, h2, h3, h4, h5, h6⟩ := hb.exists_invariant_of_hasNearbyPEPS hT (by omega)
    (H hL ha ha' hβ hΩ1 hΩg hΩe hgap) hΩ1
    (by rw [div_lt_one (by positivity)]; linarith) hΩg
  refine ⟨χ, P, z, h1, h2, h3, h4, fun e ↦ (h5 e).trans ?_, h6⟩
  · have h7 : (Fintype.card ↥(states (fun k ↦ casimirHeight C (ev k)) (uniformHeight (L + h₀))) :
        ℝ) ≤ W * (L : ℝ) ^ d :=
      card_le_of_card_states_le hL (by rw [Fintype.card_coe]; exact hK _)
    calc _ ≤ (W * (L : ℝ) ^ d) ^ 4 * A * (L : ℝ) ^ w := by gcongr
      _ = W ^ 4 * A * ((L : ℝ) ^ (4 * d) * (L : ℝ) ^ w) := by ring
      _ = _ := by
        rw [Real.rpow_add hL0]
        congr 2
        rw [← Real.rpow_natCast]
        push_cast
        rfl

/-- **Gauge-invariant projected entangled pair states at strong coupling, without a hypothesis on
the gap.** Let the electric energy `E²` of a link have a gap `c > 0` above the constant functions,
and let `160 e N B < a₀ c`, `N` the size of the matrices. There are
`C > 0`, `h₀`, `A` and `w` such that for every `L ≥ 2`, all `a₀ ≤ a_e ≤ a₁` and all `|β_p| ≤ B`
there are a normalized vector `Ω` and a number `E₀` with the following properties.

* `Ω` is gauge invariant and `H Ω = E₀ Ω`.
* `E₀` is the lowest energy on all states, with or without static charges, with the gap
  `(4/5) a₀ c` above it.
* A **gauge-invariant** unit vector within `3/(2 L)` of `Ω`, on the states of the links with
  `E² ≤ C ⌈log (L + h₀)⌉²`, is a multiple of a projected entangled pair state on the vertices
  with bond dimensions at most `A L^w`.

The constants depend on the group and its representation, on `E²`, `a₀`, `a₁` and `B` only. -/
theorem IsLinkBasis.exists_groundVector_hasInvariantPEPS [DecidableEq κ]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian)
    (hc : 0 < c) {a₀ a₁ B : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B)
    (hstrong : 160 * Real.exp 1 * Fintype.card n * B < a₀ * c) :
    ∃ (C : ℝ) (h₀ : ℕ) (A w : ℝ), 0 < C ∧ 0 < A ∧ 0 < w ∧
      ∀ {L : ℕ} {a : Link L → ℝ} {β : Corner L → ℂ}, 2 ≤ L →
        (∀ e, a₀ ≤ a e) → (∀ e, a e ≤ a₁) → (∀ p, ‖β p‖ ≤ B) →
        ∃ (Ω : ConfigL2 (Link L) κ) (E₀ : ℝ), ‖Ω‖ = 1 ∧
          (∀ v g, vertexGaugeL2 b (squareLinks L) v g Ω = Ω) ∧
          (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω k +
            (∑ p, hb.magneticOperator (β p) (plaquette p).steps) Ω k = E₀ * Ω k) ∧
          (∀ y, E₀ * ‖toL2 (configBasis b (Fin (L + 1) × Fin (L + 1)) (Link L)) y‖ ^ 2 +
              4 / 5 * (a₀ * c) * (‖toL2 (configBasis b _ (Link L)) y‖ ^ 2 -
                ‖⟪Ω, toL2 (configBasis b _ (Link L)) y⟫_ℂ‖ ^ 2) ≤
            energyForm (fun k ↦ ∑ e, a e * ev (k e))
              (∑ p, hb.magneticOperator (β p) (plaquette p).steps)
                (toL2 (configBasis b _ (Link L)) y)) ∧
          HasInvariantPEPS b (states (fun k ↦ casimirHeight C (ev k)) (uniformHeight (L + h₀))) A w
            (3 / (2 * L)) Ω := by
  have hΔ : 0 < 4 / 5 * (a₀ * c) := by positivity
  obtain ⟨C, h₀, A, w, hC, hA, hw, H⟩ :=
    hb.exists_hasInvariantPEPS_of_physical_gap hT hTh ha₀ ha₁ hB hΔ
  refine ⟨C, h₀, A, w, hC, hA, hw, fun {L a β} hL ha ha' hβ ↦ ?_⟩
  obtain ⟨Ω, E₀, h1, h2, h3, h4⟩ := hb.exists_groundVector_square hT hc ha₀ hB hstrong ha hβ
  exact ⟨Ω, E₀, h1, h2, h3, h4, H hL ha ha' hβ h1 h2 h3 fun y _ ↦ h4 y⟩

/-- **Gauge-invariant projected entangled pair states at strong coupling, for a representation with
scalar commutant.** The statement of
`LGT.YangMills.IsLinkBasis.exists_groundVector_hasInvariantPEPS`
for `20 N B ≤ a₀ c`, with the gap `a₀ c - (36/5) N B ≥ (16/25) a₀ c`, if the commutant of the
representation is the scalars and its dimension `N` is at least two. -/
theorem IsLinkBasis.exists_groundVector_hasInvariantPEPS_of_scalar_commutant [DecidableEq κ]
    [Nontrivial n] (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (hc : 0 < c)
    (hcomm : ∀ X : Matrix n n ℂ, (∀ g, D g * X = X * D g) → X ∈ Set.range (Matrix.scalar n))
    {a₀ a₁ B : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B)
    (hstrong : 20 * Fintype.card n * B ≤ a₀ * c) :
    ∃ (C : ℝ) (h₀ : ℕ) (A w : ℝ), 0 < C ∧ 0 < A ∧ 0 < w ∧
      ∀ {L : ℕ} {a : Link L → ℝ} {β : Corner L → ℂ}, 2 ≤ L →
        (∀ e, a₀ ≤ a e) → (∀ e, a e ≤ a₁) → (∀ p, ‖β p‖ ≤ B) →
        ∃ (Ω : ConfigL2 (Link L) κ) (E₀ : ℝ), ‖Ω‖ = 1 ∧
          (∀ v g, vertexGaugeL2 b (squareLinks L) v g Ω = Ω) ∧
          (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω k +
            (∑ p, hb.magneticOperator (β p) (plaquette p).steps) Ω k = E₀ * Ω k) ∧
          (∀ y, E₀ * ‖toL2 (configBasis b (Fin (L + 1) × Fin (L + 1)) (Link L)) y‖ ^ 2 +
              (a₀ * c - 36 / 5 * (Fintype.card n * B)) *
                (‖toL2 (configBasis b _ (Link L)) y‖ ^ 2 -
                  ‖⟪Ω, toL2 (configBasis b _ (Link L)) y⟫_ℂ‖ ^ 2) ≤
            energyForm (fun k ↦ ∑ e, a e * ev (k e))
              (∑ p, hb.magneticOperator (β p) (plaquette p).steps)
                (toL2 (configBasis b _ (Link L)) y)) ∧
          HasInvariantPEPS b (states (fun k ↦ casimirHeight C (ev k)) (uniformHeight (L + h₀))) A w
            (3 / (2 * L)) Ω := by
  have hac : 0 < a₀ * c := mul_pos ha₀ hc
  have hΔ : 0 < a₀ * c - 36 / 5 * (Fintype.card n * B) := by linarith
  obtain ⟨C, h₀, A, w, hC, hA, hw, H⟩ :=
    hb.exists_hasInvariantPEPS_of_physical_gap hT hTh ha₀ ha₁ hB hΔ
  refine ⟨C, h₀, A, w, hC, hA, hw, fun {L a β} hL ha ha' hβ ↦ ?_⟩
  obtain ⟨Ω, E₀, h1, h2, h3, h4⟩ :=
    hb.exists_groundVector_square_of_scalar_commutant hT hc hcomm ha₀ hB hstrong ha hβ
  exact ⟨Ω, E₀, h1, h2, h3, h4, H hL ha ha' hβ h1 h2 h3 fun y _ ↦ h4 y⟩

end General

/-- **Gauge-invariant projected entangled pair states for `SU(N)` at strong coupling, without a
cutoff and without a hypothesis on the gap.** Let `N ≥ 2` and
`H = (g²/2) Σ_e E_e² - (1/(2 g²)) Σ_p (tr U_p + tr U_p†)`, with `20 N ≤ g⁴ C_F`,
`C_F = (N² - 1)/(2 N)`. There are an orthonormal eigenbasis `b` of the electric energy of a link and
`C > 0`, `h₀`, `A`, `w` such that for every `L ≥ 2`, on the `L × L` square lattice, there are a
normalized gauge-invariant `Ω` and a number `E₀` with `H Ω = E₀ Ω`, such that `E₀` is the lowest
energy on all states, with or without static charges, with the gap
`(g²/2) C_F - (18/5) N/g² ≥ (8/25) g² C_F` above it, and a
**gauge-invariant** unit vector within `3/(2 L)` of `Ω`, on the states of the links with
`E² ≤ C ⌈log (L + h₀)⌉²`, is a multiple of a projected entangled pair state on the vertices,
with the two outgoing links of a vertex as its physical space and with bond dimensions at most
`A L^w`.

`C`, `h₀`, `A` and `w` do not depend on `L`. The condition on `g` is sufficient and not sharp;
nothing is said about smaller `g` or about the continuum limit. -/
theorem exists_hasInvariantPEPS_specialUnitary {n : Type*} [Fintype n] [DecidableEq n]
    [Nontrivial n] (μ : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {g : ℝ}
    (hg : 20 * Fintype.card n ≤ g ^ 4 * fundamentalCasimir n) :
    ∃ (κ : Type) (_ : DecidableEq κ) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n)))
      (ev : κ → ℝ) (o : κ)
      (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)) (C : ℝ) (h₀ : ℕ) (A w : ℝ), 0 < C ∧ 0 < A ∧ 0 < w ∧
      ∀ L : ℕ, 2 ≤ L → ∃ (Ω : ConfigL2 (Link L) κ) (E₀ : ℝ), ‖Ω‖ = 1 ∧
        (∀ v h, vertexGaugeL2 b (squareLinks L) v h Ω = Ω) ∧
        (∀ k, ((∑ e, g ^ 2 / 2 * ev (k e) : ℝ) : ℂ) * Ω k +
          (∑ p, hb.magneticOperator (-(1 / (2 * (g : ℂ) ^ 2))) (plaquette p).steps) Ω k =
            E₀ * Ω k) ∧
        (∀ y, E₀ * ‖toL2 (configBasis b (Fin (L + 1) × Fin (L + 1)) (Link L)) y‖ ^ 2 +
            (g ^ 2 / 2 * fundamentalCasimir n - 18 / 5 * (Fintype.card n / g ^ 2)) *
              (‖toL2 (configBasis b _ (Link L)) y‖ ^ 2 -
                ‖⟪Ω, toL2 (configBasis b _ (Link L)) y⟫_ℂ‖ ^ 2) ≤
          energyForm (fun k ↦ ∑ e, g ^ 2 / 2 * ev (k e))
            (∑ p, hb.magneticOperator (-(1 / (2 * (g : ℂ) ^ 2))) (plaquette p).steps)
              (toL2 (configBasis b _ (Link L)) y)) ∧
        HasInvariantPEPS b (states (fun k ↦ casimirHeight C (ev k)) (uniformHeight (L + h₀))) A w
          (3 / (2 * L)) Ω := by
  classical
  have hF : 0 < fundamentalCasimir n := fundamentalCasimir_pos
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hg0 : g ≠ 0 := by
    rintro rfl
    norm_num at hg
    linarith
  have hg2 : 0 < g ^ 2 := by positivity
  obtain ⟨κ, b, ev, o, hb⟩ := exists_isLinkBasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT (hasLinkGap_specialUnitary hT)
  obtain ⟨hstrong, h4⟩ := kogutSusskind_strong hg0 hg
  obtain ⟨C, h₀, A, w, hC, hA, hw, H⟩ :=
    hb.exists_groundVector_hasInvariantPEPS_of_scalar_commutant hT hTh hF
      (fun _ ↦ mem_range_scalar_of_commute_specialUnitary) (a₀ := g ^ 2 / 2) (a₁ := g ^ 2 / 2)
      (B := 1 / (2 * g ^ 2)) (by positivity) le_rfl (by positivity) hstrong
  refine ⟨κ, inferInstance, b, ev, o, hb, C, h₀, A, w, hC, hA, hw, fun L hL ↦ ?_⟩
  rw [← h4]
  exact H (L := L) (a := fun _ ↦ g ^ 2 / 2) (β := fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) hL
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) fun _ ↦ by
      rw [norm_neg, norm_div, norm_one, norm_mul, norm_pow, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_eq_abs, sq_abs]

end YangMills

end LGT

end
