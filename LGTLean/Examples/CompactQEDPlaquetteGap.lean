/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDClosedFluxGap
import LGTLean.Reduction.ProductVacuum.ShiftResidual

/-!
# The gap of compact QED on the open square for `g⁴ ≥ 19`

Theorem 1 of `docs/conjectures/compact_qed_gap.md`, §1. In the units `g²/2`
the charge-free gap is at least `4 - 10 κ M`, where `κ = 1/g⁴`,
`σ = κ + 3/40` and `M = (1 + 2 σ) (1 + σ (1 + σ))³`. This bound is larger
than three, uniformly in the size of the square and the electric cutoff.

The first iterate is supported on single plaquettes. Only six oriented shifts
can meet such a plaquette without containing a specified link of it.
The translated ball estimate then gives a cluster solution. In the spectral
estimate an excitation with `n` links meets at most `4 n - 6` oriented shifts.
The minimum of the resulting affine lower bound is attained at `n = 4`.

The proof takes the electric cutoff to infinity after proving the two gaps
at each cutoff. The neutral form inequality is for finitely supported test
vectors. Uniqueness holds among all square-summable eigenvectors.
-/

open ManyBody LGT.FluxTail LGT.StrongCoupling LGT.PlanarLinks LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT.CompactQED

variable {L : ℕ}

private def squareSupports (L : ℕ) : Corner L × Bool → Finset (Link L) :=
  plaquetteShiftSupport fun p ↦ (plaquettes L p).2.flow

private theorem mem_squareSupports {i : Corner L × Bool} {e : Link L} :
    e ∈ squareSupports L i ↔ (plaquette i.1).flow e ≠ 0 :=
  mem_plaquetteShiftSupport

/-- A nonzero plaquette flow already occupies four links. Thus its support
is the entire boundary of the plaquette. -/
private theorem squareSupports_eq_of_mem {i : Corner L × Bool} {e : Link L}
    (he : e ∈ squareSupports L i) : squareSupports L i = (plaquette i.1).links := by
  have hsub : squareSupports L i ⊆ (plaquette i.1).links := fun f hf ↦
    by_contra fun h ↦ mem_squareSupports.mp hf
      ((plaquette i.1).flow_eq_zero_of_notMem_links h)
  have hn : (plaquette i.1).flow ≠ 0 := fun h ↦ mem_squareSupports.mp he (congrFun h e)
  have hd : (squareLinks L).IsDivergenceFree (plaquette i.1).flow :=
    (plaquette i.1).divergence_flow_loop
  have hs : squareSupports L i = Finset.univ.filter fun f ↦ (plaquette i.1).flow f ≠ 0 := by
    ext f
    simp [mem_squareSupports]
  refine Finset.eq_of_subset_of_card_le hsub ((card_links_plaquette_le _).trans ?_)
  rw [hs]
  exact PlanarLinks.four_le_card_of_isDivergenceFree hd hn

/-- The factor of two counts the two signs of a shift. -/
private theorem meeting_square_subset (J : Finset (Link L)) :
    meeting (squareSupports L) J ⊆
      (Finset.univ.filter fun p : Corner L ↦ ∃ e ∈ (plaquette p).links, e ∈ J) ×ˢ
        Finset.univ := by
  intro i hi
  obtain ⟨e, he, heJ⟩ := (mem_meeting _).mp hi
  rw [squareSupports_eq_of_mem he] at he
  exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, heJ⟩,
    Finset.mem_univ _⟩

private theorem card_meeting_square_le {J : Finset (Link L)}
    (hb : (squareLinks L).IsBridgeless (· ∈ J)) (hne : J.Nonempty) :
    (meeting (squareSupports L) J).card + 6 ≤ 4 * J.card := by
  have hle := Finset.card_le_card (meeting_square_subset J)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at hle
  have hcount := card_meeting_plaquettes_add_three_le hb hne
  omega

private theorem card_avoiding_square_le (j : Corner L × Bool) (e : Link L)
    (he : e ∈ squareSupports L j) :
    ((meeting (squareSupports L) (squareSupports L j)).filter
      fun i ↦ e ∉ squareSupports L i).card ≤ 6 := by
  let J := squareSupports L j
  have hb : (squareLinks L).IsBridgeless (· ∈ J) := by
    have h : (fun f ↦ f ∈ J) = (fun f ↦ (plaquette j.1).flow f ≠ 0) :=
      funext fun _ ↦ propext mem_squareSupports
    rw [h]
    have hd : (squareLinks L).IsDivergenceFree (plaquette j.1).flow :=
      (plaquette j.1).divergence_flow_loop
    exact hd.isBridgeless
  have hcard : J.card ≤ 4 := by
    unfold J
    rw [squareSupports_eq_of_mem he]
    exact card_links_plaquette_le _
  have hcount := card_meeting_plaquettes_avoiding_add_five_le hb he
  have hsub : ((meeting (squareSupports L) J).filter fun i ↦ e ∉ squareSupports L i) ⊆
      ((Finset.univ.filter fun p : Corner L ↦ ∃ f ∈ (plaquette p).links, f ∈ J).filter
        fun p ↦ e ∉ (plaquette p).links) ×ˢ Finset.univ := by
    intro i hi
    obtain ⟨hm, hn⟩ := Finset.mem_filter.mp hi
    obtain ⟨f, hf, _⟩ := (mem_meeting _).mp hm
    rw [squareSupports_eq_of_mem hf] at hn
    obtain ⟨hp, ht⟩ := Finset.mem_product.mp (meeting_square_subset J hm)
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp, hn⟩, ht⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at hle
  change ((meeting (squareSupports L) J).filter fun i ↦ e ∉ squareSupports L i).card ≤ 6
  omega

/-! ### The scalar inequalities -/

/-- The value of `σ` in §1, equation (2), with `R = 3/10`. -/
def squareClusterRadius (κ : ℝ) : ℝ := κ + 3 / 40

/-- The factor `M` in `docs/conjectures/compact_qed_gap.md`, §1, equation (1),
evaluated at the radius in equation (2). The argument is `κ = 1/g⁴`. -/
def plaquetteFactor (κ : ℝ) : ℝ :=
  (1 + 2 * squareClusterRadius κ) *
    (1 + squareClusterRadius κ * (1 + squareClusterRadius κ)) ^ 3

/-- The lower bound in Theorem 1, in the original energy units. -/
def squareNeutralGap (g : ℝ) : ℝ :=
  g ^ 2 / 2 * (4 - 10 * (g ^ 4)⁻¹ * plaquetteFactor (g ^ 4)⁻¹)

variable {κ g : ℝ}

/-- The bounds in §1 after equation (2), checked with rational arithmetic. -/
theorem plaquetteFactor_bounds (hκ : 0 ≤ κ) (h : κ ≤ 1 / 19) :
    plaquetteFactor κ < 1.88 ∧ κ * plaquetteFactor κ < 0.0989 := by
  have hσ : 0 ≤ squareClusterRadius κ := by unfold squareClusterRadius; positivity
  have hσ' : squareClusterRadius κ ≤ 97 / 760 := by unfold squareClusterRadius; linarith
  have hM : plaquetteFactor κ ≤ (1 + 2 * (97 / 760)) *
      (1 + 97 / 760 * (1 + 97 / 760)) ^ 3 := by
    unfold plaquetteFactor
    gcongr
  refine ⟨hM.trans_lt (by norm_num), ?_⟩
  exact (mul_le_mul h hM (by unfold plaquetteFactor; positivity) (by norm_num)).trans_lt
    (by norm_num)

/-- Equation (2) of `docs/conjectures/compact_qed_gap.md` for all `κ ≤ 1/19`
and the single choice `R = 3/10`. -/
theorem square_cluster_inequality (hκ : 0 ≤ κ) (h : κ ≤ 1 / 19) :
    4 * κ * ((1 + squareClusterRadius κ * (1 + squareClusterRadius κ)) ^ 4 - 1) +
      κ * plaquetteFactor κ * (6 * κ + 4 * (3 / 10)) ≤ 3 / 10 := by
  have hσ : 0 ≤ squareClusterRadius κ := by unfold squareClusterRadius; positivity
  have hσ' : squareClusterRadius κ ≤ 97 / 760 := by unfold squareClusterRadius; linarith
  have hq : 1 ≤ 1 + squareClusterRadius κ * (1 + squareClusterRadius κ) := by
    exact le_add_of_nonneg_right (by positivity)
  have hq' := sub_nonneg.mpr (one_le_pow₀ (n := 4) hq)
  have hM := (plaquetteFactor_bounds hκ h).2.le
  calc _ ≤ (4 : ℝ) * (1 / 19) * ((1 + 97 / 760 * (1 + 97 / 760)) ^ 4 - 1) +
          0.0989 * (6 * (1 / 19) + 4 * (3 / 10)) := by gcongr
    _ ≤ _ := by norm_num

private theorem inv_four_le (hg : 19 ≤ g ^ 4) : (g ^ 4)⁻¹ ≤ 1 / 19 := by
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hg

/-- The gap bound exceeds `(3/2) g²`. In fact the estimate in units of
`g²/2` exceeds `3.011` throughout the stated interval. -/
theorem squareNeutralGap_gt (hg : 19 ≤ g ^ 4) : 3.011 * (g ^ 2 / 2) < squareNeutralGap g := by
  have hg0 : g ≠ 0 := by rintro rfl; norm_num at hg
  rw [squareNeutralGap, mul_comm 3.011]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  linarith [(plaquetteFactor_bounds (by positivity) (inv_four_le hg)).2]

private theorem scale_shift (hg : g ≠ 0) : (g ^ 2)⁻¹ / 2 = g ^ 2 / 2 * (g ^ 4)⁻¹ := by
  field_simp

private theorem squareNeutralGap_le (hg : 19 ≤ g ^ 4) {J : Finset (Link L)}
    (hb : (squareLinks L).IsBridgeless (· ∈ J)) (hne : J.Nonempty) :
    squareNeutralGap g ≤
      g ^ 2 / 2 * J.card - (g ^ 2)⁻¹ / 2 * plaquetteFactor (g ^ 4)⁻¹ *
        (meeting (squareSupports L) J).card := by
  have hg0 : g ≠ 0 := by rintro rfl; norm_num at hg
  rw [squareNeutralGap, scale_shift hg0, mul_assoc (g ^ 2 / 2) _ (plaquetteFactor _),
    mul_assoc (g ^ 2 / 2), ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hn : (4 : ℝ) ≤ J.card := by exact_mod_cast four_le_card_of_isBridgeless hb hne
  have hc : ((meeting (squareSupports L) J).card : ℝ) + 6 ≤ 4 * J.card := by
    exact_mod_cast card_meeting_square_le hb hne
  have hM : 0 ≤ (g ^ 4)⁻¹ * plaquetteFactor (g ^ 4)⁻¹ := by
    unfold plaquetteFactor squareClusterRadius
    positivity
  have he : 0 ≤ 1 - 4 * ((g ^ 4)⁻¹ * plaquetteFactor (g ^ 4)⁻¹) := by
    linarith [(plaquetteFactor_bounds (by positivity) (inv_four_le hg)).2]
  linarith [mul_nonneg he (sub_nonneg.mpr hn), mul_le_mul_of_nonneg_left hc hM]

/-! ### The two gaps -/

/-- Theorem 1 of `docs/conjectures/compact_qed_gap.md` at each electric
cutoff. The first bound is for all fluxes, and the second for closed fluxes. -/
theorem hasCutoffGaps_square (hg : 19 ≤ g ^ 4) (L N : ℕ) :
    HasCutoffGaps (squareLinks L) (plaquettes L) g
      (closedFluxGap g (squareClusterRadius (g ^ 4)⁻¹) 4 2) (squareNeutralGap g) N := by
  classical
  have hg0 : g ≠ 0 := by rintro rfl; norm_num at hg
  have hΔ : 0 < g ^ 2 / 2 := by positivity
  let K := Finset.Icc (-(N : ℤ)) N
  have h0 : (0 : ℤ) ∈ K := by simp [K]
  have h := isShiftFamily_hamiltonianKS (squareLinks L) (plaquettes L) hg0 h0 (k := 4)
    (d := 2) (m := 4) (by norm_num) card_links_plaquette_le
    card_filter_mem_links_plaquette_le
    (fun l hl hn ↦ PlanarLinks.four_le_card_of_isDivergenceFree hl hn) (by norm_num)
  set κ := (g ^ 4)⁻¹ with hκ
  set σ := squareClusterRadius κ with hσ
  have hk : 0 ≤ κ := by positivity
  have hs : 0 ≤ σ := by rw [hσ, squareClusterRadius]; positivity
  have hscale : (g ^ 2)⁻¹ / 2 = g ^ 2 / 2 * κ := scale_shift hg0
  have hinit : ((2 * 2 : ℕ) : ℝ) * ((g ^ 2)⁻¹ / 2) ≤ g ^ 2 / 2 * ((4 : ℕ) * κ) := by
    rw [hscale]
    push_cast
    exact le_of_eq (by ring)
  obtain ⟨T, hTq, hT0, hex, heq⟩ := h.exists_solution_of_first hinit
    (b := 6) card_avoiding_square_le (R := 3 / 10) (by norm_num) hs (by
      push_cast
      rw [hσ, squareClusterRadius]
      linarith) (by
        rw [hscale]
        push_cast
        have hball := mul_le_mul_of_nonneg_left
          (square_cluster_inequality hk (inv_four_le hg)) hΔ.le
        unfold plaquetteFactor at hball
        rw [← hσ] at hball
        norm_num only [Nat.reduceSub]
        linarith)
  have hloss : ((2 * 2 : ℕ) : ℝ) * ((g ^ 2)⁻¹ / 2) *
      ((1 + 2 * σ) * (1 + σ * (1 + σ)) ^ (4 - 1)) < g ^ 2 / 2 := by
    change _ * plaquetteFactor κ < _
    rw [hscale]
    push_cast
    have hM := (plaquetteFactor_bounds hk (inv_four_le hg)).2
    have hv : 4 * (κ * plaquetteFactor κ) < 1 := by linarith
    linarith [mul_lt_mul_of_pos_left hv hΔ]
  obtain ⟨E₀, ψ, hψ, hγ⟩ := h.exists_gap_of_meeting hs hloss hTq hT0 hex heq
    (a := 0) (γ := squareNeutralGap g) (by
      intro x hx hne
      let J := excited (fun _ : Link L ↦ (⟨0, h0⟩ : K)) x
      have hclosed : (squareLinks L).IsDivergenceFree (fun e ↦ (x e : ℤ)) :=
        fun v ↦ congrFun hx v
      have hset : (fun e ↦ e ∈ J) = (fun e ↦ (x e : ℤ) ≠ 0) := by
        funext e
        rw [show (e ∈ J) = _ from propext (mem_excited _)]
        exact propext (not_congr ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩)
      have hb : (squareLinks L).IsBridgeless (· ∈ J) := hset.symm ▸ hclosed.isBridgeless
      have hn : J.Nonempty := Finset.card_pos.mp (one_le_card_excited _ hne)
      exact squareNeutralGap_le hg hb hn)
  have hδ : g ^ 2 / 2 - ((2 * 2 : ℕ) : ℝ) * ((g ^ 2)⁻¹ / 2) *
      ((1 + 2 * σ) * (1 + σ * (1 + σ)) ^ (4 - 1)) = closedFluxGap g σ 4 2 := by
    rw [closedFluxGap]
    push_cast
    ring
  rw [hδ, diagonal_add_sum_plaquetteShift_KS] at hψ
  rw [diagonal_add_sum_plaquetteShift_KS] at hγ
  exact hasCutoffGaps_of_dressed (squareLinks L) (plaquettes L) (hδ ▸ sub_pos.mpr hloss) hψ hγ

/-- **The uniform gap and the simple vacuum of compact QED**, Theorem 1 of
`docs/conjectures/compact_qed_gap.md`, §1. On the open `L × L` square with
all integer electric fluxes and `g⁴ ≥ 19`, the same vacuum has a gap on all
states and a gap of at least `(g²/2)(4 - 10 κ M)` on the states without
static charges. Every square-summable eigenvector of its energy is a multiple
of the vacuum. The gap statements are in the quadratic form sense of
`HopData.IsGappedGroundState` and `HopData.IsGappedGroundStateOn`. -/
theorem exists_gaps_square (hg : 19 ≤ g ^ 4) (L : ℕ) :
    ∃ (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
      (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundState Ω E₀
        (closedFluxGap g (squareClusterRadius (g ^ 4)⁻¹) 4 2) ∧
      (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
        (fluxSector (squareLinks L) 0) Ω E₀ (squareNeutralGap g) ∧
      ∀ u : ℓ²(Link L → ℤ, ℂ),
        (∀ x, (hopData (squareLinks L) (plaquettes L) g).act u x = E₀ * u x) →
        u = ⟪Ω, u⟫_ℂ • Ω := by
  have hg0 : g ≠ 0 := by rintro rfl; norm_num at hg
  exact exists_gaps_of_cutoff (squareLinks L) (plaquettes L) hg0 (hasCutoffGaps_square hg L)

/-- **The numerical bound in Theorem 1** of `docs/conjectures/compact_qed_gap.md`.
The gap among closed fluxes is at least `(3/2) g²`, independently of `L`. -/
theorem exists_isGappedGroundStateOn_square_of_nineteen (hg : 19 ≤ g ^ 4) (L : ℕ) :
    ∃ (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
      (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
        (fluxSector (squareLinks L) 0) Ω E₀ (3 / 2 * g ^ 2) := by
  obtain ⟨Ω, E₀, -, hgap, -⟩ := exists_gaps_square hg L
  exact ⟨Ω, E₀, hgap.mono_gap (by linarith [squareNeutralGap_gt hg, sq_nonneg g])⟩

end LGT.CompactQED

end
