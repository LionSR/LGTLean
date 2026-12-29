/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PhaseRelaxation
import LGTLean.Net.AngularSupports

/-!
# An oscillation bound without a single-well hypothesis

On a connected graph, zero-sum changes of lifted phases can be carried
by link motions. For a large graph the excess cost of connecting to a
common reference is at most the oscillation of the one-phase energy,
up to arbitrary slack. We first free a fixed set of phases by sharing
each required rotation over its large complement. Then the freed set
can carry any residual product at uniformly small cost while the
remaining phases move to the identity one at a time.
-/

noncomputable section

open Finset Real Filter Topology

namespace LGT.Lattice

open AngleModel HeatBath.Landscape

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
  {Λ : Lattice V E} {r i : V} {Q : V → Circle} {a : C(Circle, ℝ)}
  {S R : Finset V} {D ε c s : ℝ} {x y : E → Circle}

/-- Energy supported on a set of vertices. -/
def phaseTotal (Λ : Lattice V E) (Q : V → Circle) (a : C(Circle, ℝ))
    (S : Finset V) (x : E → Circle) : ℝ := ∑ v ∈ S, a (Λ.phaseField Q x v)

theorem phaseTotal_add_compl (Λ : Lattice V E) (Q : V → Circle) (a : C(Circle, ℝ))
    (S : Finset V) (x : E → Circle) :
    Λ.phaseTotal Q a S x + Λ.phaseTotal Q a Sᶜ x = Λ.phaseEnergy Q a x :=
  sum_add_sum_compl _ _

omit [Fintype V] in
theorem phaseTotal_nonneg (ha : 0 ≤ a) : 0 ≤ Λ.phaseTotal Q a S x :=
  sum_nonneg fun _ _ ↦ ha _

/-- Outside the designated set only one vertex moves. -/
theorem phaseTotal_compl_eq (hi : i ∉ S)
    (ho : ∀ v ∉ S, v ≠ i → Λ.phaseField Q y v = Λ.phaseField Q x v)
    (a : C(Circle, ℝ)) :
    Λ.phaseTotal Q a Sᶜ y + a (Λ.phaseField Q x i) =
      Λ.phaseTotal Q a Sᶜ x + a (Λ.phaseField Q y i) := by
  have h : ∑ v ∈ Sᶜ.erase i, a (Λ.phaseField Q y v) =
      ∑ v ∈ Sᶜ.erase i, a (Λ.phaseField Q x v) := by
    refine sum_congr rfl fun v hv ↦ congrArg a ?_
    exact ho v (mem_compl.mp (mem_erase.mp hv).2) (mem_erase.mp hv).1
  have hi' : i ∈ Sᶜ := mem_compl.mpr hi
  unfold phaseTotal
  rw [← sum_erase_add _ _ hi', ← sum_erase_add _ (fun v ↦ a (Λ.phaseField Q x v)) hi', h]
  ring

omit [Fintype V] in
/-- Transfer `s` from one vertex to a designated set, splitting it
as prescribed. Intermediate states depend continuously on time. -/
theorem phase_transfer [Finite V] (p : ∀ v, Λ.Path v r) (Q : V → Circle) (x : E → Circle)
    (hi : i ∉ S) {w : V → ℝ} (hw : ∑ v ∈ S, w v = s) :
    ∃ u : ℝ → E → Circle, Continuous u ∧ u 0 = x ∧ ∀ t,
      Λ.phaseField Q (u t) i = Λ.phaseField Q x i * Circle.exp (-(t * s)) ∧
      (∀ v ∈ S, Λ.phaseField Q (u t) v = Λ.phaseField Q x v * Circle.exp (t * w v)) ∧
      ∀ v ∉ S, v ≠ i → Λ.phaseField Q (u t) v = Λ.phaseField Q x v := by
  let := Fintype.ofFinite V
  let d (v : V) : ℝ := (if v ∈ S then w v else 0) - if v = i then s else 0
  have hd : ∑ v, d v = 0 := by
    simp [d, sum_sub_distrib, hw]
  obtain ⟨u, hu, h₀, h⟩ := circleDivergence_motion p x hd
  refine ⟨u, hu, h₀, fun t ↦ ?_⟩
  have hh (v : V) : Λ.phaseField Q (u t) v =
      Λ.phaseField Q x v * Circle.exp (t * d v) := by rw [phaseField, h, ← mul_assoc]; rfl
  refine ⟨by simp [hh, d, hi], fun v hv ↦ ?_, fun v hv hn ↦ ?_⟩
  · have hn : v ≠ i := ne_of_mem_of_not_mem hv hi
    simp [hh, d, hv, hn]
  · simp [hh, d, hv, hn]

omit [Fintype V] in
private theorem share_motion [Finite V] (p : ∀ v, Λ.Path v r) (Q : V → Circle) (x : E → Circle)
    (hi : i ∉ S) (hS : 0 < #S) (s : ℝ) :
    ∃ u : ℝ → E → Circle, Continuous u ∧ u 0 = x ∧ ∀ t,
      Λ.phaseField Q (u t) i = Λ.phaseField Q x i * Circle.exp (-(t * s)) ∧
      (∀ v ∈ S, Λ.phaseField Q (u t) v = Λ.phaseField Q x v * Circle.exp (t * s / #S)) ∧
      ∀ v ∉ S, v ≠ i → Λ.phaseField Q (u t) v = Λ.phaseField Q x v := by
  have hw : ∑ _v ∈ S, s / (#S : ℝ) = s := by
    rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
  simpa only [mul_div_assoc] using phase_transfer p Q x hi hw

/-- Prepare designated vertices at the identity. The rest absorb
the changes with at most `ε` extra cost per vertex prepared. -/
private theorem prepare (p : ∀ v, Λ.Path v r) (ha : 0 ≤ a)
    (h₀ : a 1 = 0) (hD : ∀ z, a z ≤ D) (he : 0 < ε)
    (hS : 0 < #S) (hshare : ∀ (q : V → Circle) (z : Circle),
      ∃ s : ℝ, Circle.exp s = z ∧ |s| ≤ 2 * π ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∑ v ∈ S, a (q v * Circle.exp (t * s / #S)) ≤
          ∑ v ∈ S, a (q v) + ε)
    (hr : Disjoint R S) (hc : Λ.phaseEnergy Q a x + D + #R * ε < c) :
    ∃ y, ConnectedBelow (Λ.phaseEnergy Q a) c x y ∧
      Λ.phaseEnergy Q a y ≤ Λ.phaseEnergy Q a x + #R * ε ∧
      ∀ v ∈ R, Λ.phaseField Q y v = 1 := by
  have hD₀ : 0 ≤ D := h₀.symm.le.trans (hD _)
  induction R using Finset.induction_on with
  | empty =>
    simp only [card_empty, Nat.cast_zero, zero_mul, add_zero] at hc
    exact ⟨x, .refl (by linarith), by simp, by simp⟩
  | @insert i R hi ih =>
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hc ⊢
    obtain ⟨hiS, hrs⟩ := disjoint_insert_left.mp hr
    obtain ⟨y, hy, hya, hyR⟩ := ih hrs (by linarith)
    obtain ⟨s, hs, _, hcst⟩ := hshare (Λ.phaseField Q y) (Λ.phaseField Q y i)
    obtain ⟨u, hu, hu₀, hu'⟩ := share_motion p Q y hiS hS s
    have hv : Λ.phaseField Q (u 1) i = 1 := by
      rw [(hu' 1).1, one_mul, Circle.exp_neg, hs, mul_inv_cancel]
    have ha' (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        Λ.phaseEnergy Q a (u t) ≤ Λ.phaseEnergy Q a y + a (Λ.phaseField Q (u t) i) + ε := by
      have h₁ := phaseTotal_compl_eq hiS (hu' t).2.2 a
      have h₂ : Λ.phaseTotal Q a S (u t) ≤ Λ.phaseTotal Q a S y + ε := by
        unfold phaseTotal
        rw [sum_congr rfl (fun v hv ↦ congrArg a ((hu' t).2.1 v hv))]
        exact hcst _ ht
      rw [← phaseTotal_add_compl Λ Q a S, ← phaseTotal_add_compl Λ Q a S y]
      linarith only [h₁, h₂, show 0 ≤ a (Λ.phaseField Q y i) from ha _]
    refine ⟨u 1, hy.trans ?_, ?_, ?_⟩
    · rw [← hu₀]
      refine ConnectedBelow.of_curve isPreconnected_Icc hu.continuousOn ?_
        (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      intro t ht
      linarith only [ha' t ht, hD (Λ.phaseField Q (u t) i), hya, hc]
    · have h := ha' _ (Set.right_mem_Icc.mpr zero_le_one)
      rw [hv, h₀] at h
      linarith only [h, hya]
    · intro v hv'
      rcases mem_insert.mp hv' with rfl | h
      · exact hv
      rw [(hu' 1).2.2 v (disjoint_left.mp hrs h) (ne_of_mem_of_not_mem h hi), hyR v h]

private def Filled (Λ : Lattice V E) (Q : V → Circle) (S : Finset V)
    (x : E → Circle) : Prop :=
  ∃ s ∈ Set.Ioc (-π) π, ∀ v ∈ S, Λ.phaseField Q x v = Circle.exp (s / #S)

omit [Fintype V] in
private theorem share_cost (a : C(Circle, ℝ)) (hS : 0 < #S)
    (hsmall : ∀ t, |t| ≤ π / #S → #S * a (Circle.exp t) < ε)
    (hs : |s| ≤ π) (hf : ∀ v ∈ S, Λ.phaseField Q x v = Circle.exp (s / #S)) :
    Λ.phaseTotal Q a S x < ε := by
  unfold phaseTotal
  rw [sum_congr rfl (fun v hv ↦ congrArg a (hf v hv)), sum_const, nsmul_eq_mul]
  apply hsmall
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < #S)]
  exact div_le_div_of_nonneg_right hs (by positivity)

/-- Move one more site to the identity. During this transfer the
designated vertices need carry at most a principal angle in total. -/
private theorem discharge (p : ∀ v, Λ.Path v r) (ha : 0 ≤ a)
    (h₀ : a 1 = 0) (hD : ∀ z, a z ≤ D)
    (hS : 0 < #S) (hsmall : ∀ t, |t| ≤ π / #S → #S * a (Circle.exp t) < ε)
    (hx : Λ.Filled Q S x) (hi : i ∉ S)
    (hc : Λ.phaseTotal Q a Sᶜ x + D + ε < c) :
    ∃ y, ConnectedBelow (Λ.phaseEnergy Q a) c x y ∧ Λ.Filled Q S y ∧
      Λ.phaseTotal Q a Sᶜ y ≤ Λ.phaseTotal Q a Sᶜ x ∧ Λ.phaseField Q y i = 1 ∧
      ∀ v ∉ S, v ≠ i → Λ.phaseField Q y v = Λ.phaseField Q x v := by
  obtain ⟨s, hs, hx⟩ := hx
  let z := Circle.exp s * Λ.phaseField Q x i
  let s' := (z : ℂ).arg
  have hs' : s' ∈ Set.Ioc (-π) π := ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  obtain ⟨u, hu, hu₀, hu'⟩ := share_motion p Q x hi hS (s' - s)
  have hq (t) (v) (hv : v ∈ S) :
      Λ.phaseField Q (u t) v = Circle.exp ((s + t * (s' - s)) / #S) := by
    rw [(hu' t).2.1 v hv, hx v hv, ← Circle.exp_add, add_div]
  have hv : Λ.phaseField Q (u 1) i = 1 := by
    have hz : Circle.exp s' = z := Circle.exp_arg _
    rw [(hu' 1).1, one_mul, Circle.exp_neg, Circle.exp_sub, hz]
    unfold z
    rw [mul_div_cancel_left, mul_inv_cancel]
  have hh (t) := phaseTotal_compl_eq hi (hu' t).2.2 a
  have h₁ : 0 ≤ a (Λ.phaseField Q x i) := ha _
  refine ⟨u 1, ?_, ⟨s', hs', fun v h ↦ by simpa using hq 1 v h⟩, ?_, hv, (hu' 1).2.2⟩
  · rw [← hu₀]
    refine ConnectedBelow.of_curve isPreconnected_Icc hu.continuousOn ?_
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    intro t ht
    have hm : |s + t * (s' - s)| ≤ π := by
      rw [abs_le]
      constructor
      · nlinarith only [mul_le_mul_of_nonneg_left hs.1.le (sub_nonneg.mpr ht.2),
          mul_le_mul_of_nonneg_left hs'.1.le ht.1]
      · nlinarith only [mul_le_mul_of_nonneg_left hs.2 (sub_nonneg.mpr ht.2),
          mul_le_mul_of_nonneg_left hs'.2 ht.1]
    rw [← phaseTotal_add_compl Λ Q a S]
    linarith only [share_cost a hS hsmall hm (hq t), hh t, hD (Λ.phaseField Q (u t) i),
      h₁, hc]
  · have h := hh 1
    rw [hv, h₀] at h
    linarith only [h, h₁]

private theorem drain (p : ∀ v, Λ.Path v r) (ha : 0 ≤ a)
    (h₀ : a 1 = 0) (hD : ∀ z, a z ≤ D)
    (hS : 0 < #S) (hsmall : ∀ t, |t| ≤ π / #S → #S * a (Circle.exp t) < ε)
    (hx : Λ.Filled Q S x) (hr : Disjoint R S)
    (hc : Λ.phaseTotal Q a Sᶜ x + D + ε < c) :
    ∃ y, ConnectedBelow (Λ.phaseEnergy Q a) c x y ∧ Λ.Filled Q S y ∧
      Λ.phaseTotal Q a Sᶜ y ≤ Λ.phaseTotal Q a Sᶜ x ∧
      ∀ v ∈ R, Λ.phaseField Q y v = 1 := by
  induction R using Finset.induction_on with
  | empty =>
    refine ⟨x, ConnectedBelow.refl ?_, hx, le_rfl, by simp⟩
    obtain ⟨s, hs, hx⟩ := hx
    rw [← phaseTotal_add_compl Λ Q a S]
    have h := share_cost a hS hsmall (abs_le.mpr ⟨hs.1.le, hs.2⟩) hx
    linarith only [h, hc, hD 1, h₀]
  | @insert i R hi ih =>
    obtain ⟨hiS, hrs⟩ := disjoint_insert_left.mp hr
    obtain ⟨y, hy, hy', hya, hyR⟩ := ih hrs
    obtain ⟨z, hz, hz', hza, hzi, ho⟩ :=
      discharge p ha h₀ hD hS hsmall hy' hiS (c := c) (by linarith only [hc, hya])
    refine ⟨z, hy.trans hz, hz', hza.trans hya, fun v hv ↦ ?_⟩
    rcases mem_insert.mp hv with rfl | h
    · exact hzi
    exact (ho v (disjoint_left.mp hrs h) (ne_of_mem_of_not_mem h hi)).trans (hyR v h)

private theorem Filled.unique (hS : 0 < #S)
    (hx : Λ.Filled Q S x) (ho : ∀ v ∈ Sᶜ, Λ.phaseField Q x v = 1) :
    Λ.phaseField Q x =
      fun v ↦ if v ∈ S then Circle.exp (((∏ v, Q v : Circle) : ℂ).arg / #S) else 1 := by
  obtain ⟨s, hs, hx⟩ := hx
  have hp := Λ.prod_phaseField Q x
  rw [← prod_mul_prod_compl S, prod_eq_one ho, mul_one, prod_congr rfl hx,
    prod_const, ← Circle.exp_natCast_mul, mul_div_cancel₀ _ (by positivity)] at hp
  rw [← hp, Circle.arg_exp hs.1 hs.2]
  funext v
  split
  · exact hx _ ‹_›
  · exact ho _ (mem_compl.mpr ‹_›)

/-- **Uniform angular height bound for multiple wells.** In a sufficiently
large graph one site may cross the full range of the potential. All
compensating phases together need only arbitrarily small excess cost,
uniformly over the initial condition and background. -/
theorem continuousPasses_of_upperTangents
    (h : UpperTangents a) (ha : 0 ≤ a) (h₀ : a 1 = 0) (hD : ∀ z, a z ≤ D) (he : 0 < ε) :
    ∃ N : ℕ, ∀ {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
      {Λ : Lattice V E} {r : V}, (∀ v, Λ.Path v r) → N ≤ Fintype.card V →
      ∀ Q, ∃ z, ContinuousPasses (Λ.phaseEnergy Q a) z (D + ε) := by
  obtain ⟨k, hk, hsmall⟩ := ((eventually_gt_atTop 0).and
    (small_phase_costs h₀ (h.deriv_zero ha h₀) pi_pos (half_pos he))).exists
  have he' : 0 < ε / 2 / k := by positivity
  obtain ⟨n, hn, hshare⟩ := h.share he'
  refine ⟨k + n, ?_⟩
  intro V E _ _ _ Λ r p hn' Q
  obtain ⟨S, _, hs⟩ := exists_subset_card_eq
    (show k ≤ #(univ : Finset V) by rw [card_univ]; omega)
  have hs' : 0 < #S := hs.symm ▸ hk
  have hc : n ≤ #Sᶜ := by rw [card_compl]; omega
  have hsm : ∀ t, |t| ≤ π / #S → #S * a (Circle.exp t) < ε / 2 := by rwa [hs]
  let q : V → Circle :=
    fun v ↦ if v ∈ S then Circle.exp (((∏ v, Q v : Circle) : ℂ).arg / #S) else 1
  have finish (x : E → Circle) (c : ℝ) (ht : Λ.phaseEnergy Q a x + (D + ε) < c) :
      ∃ y, ConnectedBelow (Λ.phaseEnergy Q a) c x y ∧ Λ.phaseField Q y = q := by
    have hε : #S * (ε / 2 / (k : ℝ)) = ε / 2 := by
      rw [hs, mul_div_cancel₀ _ (by positivity)]
    obtain ⟨u, hu, hA, hu'⟩ := prepare p ha h₀ hD he' (hn.trans_le hc)
      (hshare _ hc) (R := S) disjoint_compl_right (Q := Q) (x := x) (c := c)
      (by linarith only [ht, hε, he])
    have hfill : Λ.Filled Q S u := ⟨0, ⟨neg_lt_zero.mpr pi_pos, pi_pos.le⟩,
      fun v hv ↦ by simp [hu' v hv]⟩
    have hU : Λ.phaseTotal Q a Sᶜ u + D + ε / 2 < c := by
      have h₁ := phaseTotal_nonneg (Λ := Λ) (Q := Q) (S := S) (x := u) ha
      linarith only [hA, ht, hε, h₁, Λ.phaseTotal_add_compl Q a S u]
    obtain ⟨y, hy, hf, _, ho⟩ := drain p ha h₀ hD hs' hsm hfill disjoint_compl_left hU
    exact ⟨y, hu.trans hy, Filled.unique hs' hf ho⟩
  obtain ⟨z, _, hz⟩ := finish 1 _ (lt_add_one _)
  refine ⟨z, fun x c ht ↦ ?_⟩
  obtain ⟨y, hy, hy'⟩ := finish x c ht
  exact (phaseEnergy_connected p (hy'.trans hz.symm) hy.finish).symm.trans hy.symm

theorem phaseBarriers_of_upperTangents (h : UpperTangents a) (ha : 0 ≤ a)
    (h₀ : a 1 = 0) (hD : ∀ z, a z ≤ D) : PhaseBarriers a D D := by
  intro ε he
  obtain ⟨N, hN⟩ := continuousPasses_of_upperTangents h ha h₀ hD he
  filter_upwards [eventually_ge_atTop N] with k hk
  intro n m hn _ Λ r p Q
  obtain ⟨z, hz⟩ := hN p (by rw [Fintype.card_fin]; omega) Q
  exact ⟨z, hz.passes, hz⟩

end LGT.Lattice
