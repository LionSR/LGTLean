/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PhaseRelaxation
import LGTLean.Net.AngularSupports

/-!
# A product constraint on two phases

A single heat-bath update can realize any factorization of the product
of two neighboring phases. Along a continuous deformation one can pay
for the cheapest factorization at each point, without choosing the
factors continuously. The largest such minimum over all products is
the relevant upper bound on a jump barrier.

For costs with connected sublevel sets this gives a path bound on
every finite graph of at least two vertices, with no convexity or
symmetry assumption.
-/

noncomputable section

open Finset Real Filter Topology

namespace LGT.Lattice

open AngleModel HeatBath HeatBath.Landscape

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
  {Λ : Lattice V E} {r i : V} {e : E} {Q : V → Circle} {a : C(Circle, ℝ)}
  {J D c : ℝ} {x y : E → Circle}

/-- The total energy outside a set is unaffected by rotations on
links with both ends in that set. -/
theorem phaseEnergy_pair (Q : V → Circle) (a : C(Circle, ℝ)) (x : E → Circle)
    (he : Λ.src e ≠ Λ.dst e) :
    Λ.phaseEnergy Q a x = a (Λ.phaseField Q x (Λ.src e)) + a (Λ.phaseField Q x (Λ.dst e)) +
      ∑ v ∈ ({Λ.src e, Λ.dst e} : Finset V)ᶜ, a (Λ.phaseField Q x v) := by
  change (∑ v, a (Λ.phaseField Q x v)) = _
  rw [← sum_add_sum_compl {Λ.src e, Λ.dst e}, sum_pair he]

/-- The cheapest split can be implemented by an actual link update. -/
theorem phase_split (he : Λ.src e ≠ Λ.dst e) (hj : PairCover a J)
    (Q : V → Circle) (x : E → Circle) :
    ∃ y, AgreeOff {e} x y ∧
      Λ.phaseEnergy Q a y ≤ J +
        ∑ v ∈ ({Λ.src e, Λ.dst e} : Finset V)ᶜ, a (Λ.phaseField Q x v) := by
  classical
  obtain ⟨u, v, huv, hc⟩ := hj (Λ.phaseField Q x (Λ.src e) * Λ.phaseField Q x (Λ.dst e))
  let t := u / Λ.phaseField Q x (Λ.src e)
  let y := x * Pi.mulSingle e t
  have h (w : V) : Λ.phaseField Q y w = Λ.phaseField Q x w *
      ((if Λ.src e = w then t else 1) / (if Λ.dst e = w then t else 1)) := by
    simp only [phaseField, y, map_mul, circleDivergence_mulSingle, mul_assoc]
  have hs : Λ.phaseField Q y (Λ.src e) = u := by simp [h, he.symm, t]
  have hd : Λ.phaseField Q y (Λ.dst e) = v := by
    rw [h, ite_eq_right he, ite_eq_left rfl, one_div, show t⁻¹ = Λ.phaseField Q x (Λ.src e) / u by
      simp [t], ← mul_div_assoc, mul_comm, ← huv, mul_div_cancel_left]
  refine ⟨y, fun f hf ↦ ?_, ?_⟩
  · simp [y, Pi.mulSingle_eq_of_ne (show f ≠ e by simpa using hf)]
  rw [phaseEnergy_pair _ _ _ he, hs, hd]
  refine add_le_add hc (le_of_eq (sum_congr rfl fun w hw ↦ ?_))
  have h₁ : Λ.src e ≠ w := by intro h'; exact mem_compl.mp hw (by simp [h'])
  have h₂ : Λ.dst e ≠ w := by intro h'; exact mem_compl.mp hw (by simp [h'])
  simp [h, h₁, h₂]

/-- A connected motion can ignore a neighboring pair throughout,
even if an optimal split jumps at some products. -/
theorem reach_of_phase_pair {s : Set (E → Circle)}
    (he : Λ.src e ≠ Λ.dst e) (hj : PairCover a J) (hs : IsPreconnected s)
    (h : ∀ w ∈ s, J +
      ∑ v ∈ ({Λ.src e, Λ.dst e} : Finset V)ᶜ, a (Λ.phaseField Q w v) < c)
    (hx : x ∈ s) (hxa : Λ.phaseEnergy Q a x < c)
    (hy : y ∈ s) (hya : Λ.phaseEnergy Q a y < c) :
    Reach (Λ.phaseEnergy Q a) c x y := by
  refine reach_of_preconnected_resample hs e ?_ hx hxa hy hya
  intro w hw
  obtain ⟨z, hz, hz'⟩ := phase_split he hj Q w
  exact ⟨z, hz, hz'.trans_lt (h w hw)⟩

omit [Fintype V] in
/-- All phases except a designated one can be chosen freely and
lifted continuously to the links. The missing phase is then forced. -/
theorem continuous_phase_section [Finite V] (p : ∀ v, Λ.Path v i) (Q : V → Circle) :
    ∃ f : (V → Circle) → E → Circle, Continuous f ∧
      (∀ q v, v ≠ i → Λ.phaseField Q (f q) v = q v) ∧
      ∀ x, Λ.phaseField Q (f (Λ.phaseField Q x)) = Λ.phaseField Q x := by
  classical
  let := Fintype.ofFinite V
  let l (q : V → Circle) : E → Additive Circle :=
    ∑ v, fun e ↦ (p v).flow e • Additive.ofMul (q v / Q v)
  let f (q : V → Circle) (e : E) := Additive.toMul (l q e)
  have hf : Continuous f := by
    refine continuous_pi fun e ↦ ?_
    have he (q : V → Circle) : f q e = ∏ v, (q v / Q v) ^ (p v).flow e := by
      unfold f l
      rw [Finset.sum_apply, toMul_sum]
      rfl
    simp_rw [he]
    exact continuous_finsetProd _ fun v _ ↦
      ((continuous_apply v).div' continuous_const).zpow _
  have he (q : V → Circle) (v : V) (hv : v ≠ i) : Λ.phaseField Q (f q) v = q v := by
    have hd : Λ.divergence (l q) v = Additive.ofMul (q v / Q v) := by
      simp [l, divergence_sum, divergence_zsmul_right, Path.divergence_flow,
        ite_smul, hv.symm]
    change Q v * Additive.toMul (Λ.divergence (l q) v) = q v
    rw [hd]
    exact mul_div_cancel _ _
  refine ⟨f, hf, he, fun x ↦ ?_⟩
  funext v
  by_cases hv : v = i
  · subst v
    have hp := (Λ.prod_phaseField Q (f (Λ.phaseField Q x))).trans (Λ.prod_phaseField Q x).symm
    rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ (Λ.phaseField Q x) (mem_univ i),
      prod_congr rfl (fun w hw ↦ he _ w (mem_erase.mp hw).1)] at hp
    exact mul_left_cancel hp
  exact he _ v hv

omit [Fintype E] [DecidableEq V] in
/-- Every vertex of a connected nontrivial graph has a non-loop incident edge. -/
theorem incident_phase_edge (p : ∀ v, Λ.Path v r) (hn : 2 ≤ Fintype.card V) (i : V) :
    ∃ e, Λ.src e ≠ Λ.dst e ∧ (Λ.src e = i ∨ Λ.dst e = i) := by
  classical
  obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card
    (show #{i} < #(univ : Finset V) by rw [card_univ, card_singleton]; omega)
  by_contra! h
  have h' {u w : V} (q : Λ.Path u w) (hu : u = i) : w = i := by
    induction q with
    | nil _ => exact hu
    | forward e _ ih =>
      exact ih (by by_contra hc; exact (h e (fun he ↦ hc (he.symm.trans hu))).1 hu)
    | backward e _ ih =>
      exact ih (by by_contra hc; exact (h e (fun he ↦ hc (he.trans hu))).2 hu)
  exact hv (mem_singleton.mpr (h' ((p i).append (p v).reverse) rfl))

/-- Ignore any one phase along the motion. Its incident edge can
be resampled on demand, saving the cost of a large excursion. -/
theorem reach_of_phase_motion (p : ∀ v, Λ.Path v r) (hn : 2 ≤ Fintype.card V)
    (ha : 0 ≤ a) (hj : PairCover a J) (i : V) {s : Set (E → Circle)}
    (hs : IsPreconnected s)
    (h : ∀ w ∈ s, Λ.phaseEnergy Q a w - a (Λ.phaseField Q w i) + J < c)
    (hx : x ∈ s) (hxa : Λ.phaseEnergy Q a x < c)
    (hy : y ∈ s) (hya : Λ.phaseEnergy Q a y < c) :
    Reach (Λ.phaseEnergy Q a) c x y := by
  obtain ⟨e, he, hi⟩ := incident_phase_edge p hn i
  refine reach_of_phase_pair he hj hs ?_ hx hxa hy hya
  intro w hw
  have h' := h w hw
  rw [phaseEnergy_pair _ _ _ he] at h'
  rcases hi with rfl | rfl
  · linarith only [h', show 0 ≤ a (Λ.phaseField Q w (Λ.dst e)) from ha _]
  · linarith only [h', show 0 ≤ a (Λ.phaseField Q w (Λ.src e)) from ha _]

/-- Lift the union of two boxes of sublevels to the links, using one
site to absorb the product constraint. The total energy at all other
sites stays below the larger of the two endpoint costs. -/
private theorem singleWell_motion (hw : SingleWell a) (ha : 0 ≤ a)
    (p : ∀ v, Λ.Path v r) (Q : V → Circle) (x y : E → Circle)
    (hy : Λ.phaseEnergy Q a y ≤ Λ.phaseEnergy Q a x) :
    ∃ (s : Set (E → Circle)) (u v : E → Circle),
      IsPreconnected s ∧ u ∈ s ∧ v ∈ s ∧
      Λ.phaseField Q u = Λ.phaseField Q x ∧ Λ.phaseField Q v = Λ.phaseField Q y ∧
      ∀ w ∈ s, Λ.phaseEnergy Q a w - a (Λ.phaseField Q w r) ≤ Λ.phaseEnergy Q a x := by
  obtain ⟨f, hf, he, hf'⟩ := continuous_phase_section p Q
  let B (z : E → Circle) := Set.univ.pi fun i ↦ {q | a q ≤ a (Λ.phaseField Q z i)}
  have hB (z) : IsPreconnected (B z) := isPreconnected_univ_pi fun _ ↦ hw _
  obtain ⟨m, _, hm⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty a.continuous.continuousOn
  have hb (z) : (fun _ ↦ m) ∈ B z := fun _ _ ↦ hm (Set.mem_univ _)
  have hc := IsPreconnected.union _ (hb x) (hb y) (hB x) (hB y)
  refine ⟨f '' (B x ∪ B y), _, _, hc.image _ hf.continuousOn,
    ⟨Λ.phaseField Q x, .inl (fun i _ ↦ le_refl (a (Λ.phaseField Q x i))), rfl⟩,
    ⟨Λ.phaseField Q y, .inr (fun i _ ↦ le_refl (a (Λ.phaseField Q y i))), rfl⟩, hf' x, hf' y, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have h (z : E → Circle) (hz : q ∈ B z) :
      Λ.phaseEnergy Q a (f q) - a (Λ.phaseField Q (f q) r) ≤ Λ.phaseEnergy Q a z := by
    change (∑ v, a (Λ.phaseField Q (f q) v)) - _ ≤ ∑ v, a (Λ.phaseField Q z v)
    rw [← sum_erase_add _ _ (mem_univ r), add_sub_cancel_right]
    refine (sum_le_sum ?_).trans (sum_le_univ_sum_of_nonneg (fun _ ↦ ha _))
    intro v hv
    rw [he _ v (mem_erase.mp hv).1]
    exact hz v (Set.mem_univ _)
  exact hq.elim (h x) fun h' ↦ (h y h').trans hy

/-- **Unimodal costs on a fixed graph.** No smoothness, symmetry or
convexity assumption is needed. A connected sublevel at each height
suffices. Both bounds hold for the same reference minimizer. -/
theorem passes_of_singleWell (hw : SingleWell a) (ha : 0 ≤ a)
    (hj : PairCover a J) (hd : ∀ z, a z ≤ D)
    (p : ∀ v, Λ.Path v r) (hn : 2 ≤ Fintype.card V)
    {z : E → Circle} (hz : ∀ x, Λ.phaseEnergy Q a z ≤ Λ.phaseEnergy Q a x) :
    Passes (Λ.phaseEnergy Q a) z J ∧ ContinuousPasses (Λ.phaseEnergy Q a) z D := by
  have h₁ := hj.nonneg ha
  have h₂ := (show 0 ≤ a 1 from ha _).trans (hd _)
  have transfer {c : ℝ} {u w : E → Circle} (hu : Λ.phaseField Q u = Λ.phaseField Q w)
      (hc : Λ.phaseEnergy Q a w < c) :
      ConnectedBelow (Λ.phaseEnergy Q a) c w u := phaseEnergy_connected p hu.symm hc
  constructor
  · intro x c hc
    obtain ⟨s, u, v, hs, hu, hv, hu', hv', h⟩ := singleWell_motion hw ha p Q x z (hz x)
    have hxu := (transfer hu' (c := c) (by linarith only [hc, h₁])).reach
    have hzv := (transfer hv' (c := c) (by linarith only [hc, h₁, hz x])).reach
    refine hzv.trans ((reach_of_phase_motion p hn ha hj r hs ?_ hu hxu.finish
      hv hzv.finish).symm.trans hxu.symm)
    exact fun w hw ↦ (add_le_add (h w hw) le_rfl).trans_lt hc
  · intro x c hc
    obtain ⟨s, u, v, hs, hu, hv, hu', hv', h⟩ := singleWell_motion hw ha p Q x z (hz x)
    have hxu := transfer hu' (c := c) (by linarith only [hc, h₂])
    have hzv := transfer hv' (c := c) (by linarith only [hc, h₂, hz x])
    refine hzv.trans (ConnectedBelow.trans ⟨s, hs, hv, hu, ?_⟩ hxu.symm)
    intro w hw
    linarith only [hc, h w hw, hd (Λ.phaseField Q w r)]

theorem phaseBarriers_of_singleWell (hw : SingleWell a) (ha : 0 ≤ a) (hd : ∀ z, a z ≤ D) :
    PhaseBarriers a (pairHeight a) D := by
  intro ε he
  filter_upwards [eventually_ge_atTop 2] with k hk
  intro n m hn _ Γ r p Q
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (Γ.phaseEnergy Q a).continuous.continuousOn
  obtain ⟨hj, hd⟩ := passes_of_singleWell hw ha (pairHeight_cover a) hd p
    (by rw [Fintype.card_fin]; omega) (z := z) (Q := Q) (fun _ ↦ hz (Set.mem_univ _))
  exact ⟨z, fun x c hc ↦ hj x c (by linarith), fun x c hc ↦ hd x c (by linarith)⟩

end LGT.Lattice
