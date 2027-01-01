/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ChainEntropy
import LGTLean.Net.HeatBathBarrier
import LGTLean.Net.HeatBathRates

/-!
# The activation energy of a finite product heat bath

A path may change one coordinate at a time. Its height is the highest
action at its vertices. In particular the space of a single spin need
not be connected. The depth is the least excess height sufficient to
join any configuration to a fixed global minimizer.

The reference law is a product of full-support probabilities on compact
spaces. The proof uses continuous localizations of the product integrals.
It requires neither atoms nor a finite discretization of the spin space.
-/

noncomputable section

open Finset MeasureTheory

namespace LGT.HeatBath.Landscape

variable {E G : Type*} [TopologicalSpace G]
  {A : C(E → G, ℝ)} {x y z : E → G} {a b D : ℝ}

/-- Communication below a strict threshold by single-coordinate changes. -/
inductive Reach (A : C(E → G, ℝ)) (a : ℝ) (z : E → G) : (E → G) → Prop
  | refl (hz : A z < a) : Reach A a z z
  | step {x y : E → G} (hx : Reach A a z x) (hy : A y < a)
      (e : E) (h : AgreeOff {e} x y) : Reach A a z y

theorem Reach.start (h : Reach A a x y) : A x < a := by
  induction h with
  | refl hz => exact hz
  | step _ _ _ _ ih => exact ih

theorem Reach.finish (h : Reach A a x y) : A y < a := by
  cases h with
  | refl hx => exact hx
  | step _ hy _ _ => exact hy

theorem Reach.trans (h : Reach A a x y) (h' : Reach A a y z) : Reach A a x z := by
  induction h' with
  | refl => exact h
  | step _ hz e he ih => exact ih.step hz e he

theorem Reach.symm (h : Reach A a x y) : Reach A a y x := by
  induction h with
  | refl hx => exact .refl hx
  | step h hy e he ih => exact ((Reach.refl hy).step h.finish e he.symm).trans ih

theorem Reach.mono (h : Reach A a x y) (hab : a ≤ b) : Reach A b x y := by
  induction h with
  | refl hx => exact .refl (hx.trans_le hab)
  | step _ hy e he ih => exact ih.step (hy.trans_le hab) e he

/-- Every state can be joined to the reference configuration with excess
height at most `D`, allowing arbitrary positive slack. -/
def Passes (A : C(E → G, ℝ)) (z : E → G) (D : ℝ) : Prop :=
  ∀ x a, A x + D < a → Reach A a z x

theorem Passes.nonneg (h : Passes A z D) : 0 ≤ D := by
  by_contra! hD
  exact lt_irrefl _ (h z (A z) (by linarith)).start

/-- Critical depth, measured from the action of the starting state. -/
def depth (A : C(E → G, ℝ)) (z : E → G) : ℝ := sInf {D | Passes A z D}

/-- Boltzmann form, with an arbitrary additive offset in the action. -/
def Law (A : C(E → G, ℝ)) (β c : ℝ) (W : Weight E G) : Prop :=
  ∀ x, W.val x = Real.exp (β * (c - A x))

private def cutoff (A : C(E → G, ℝ)) (a : ℝ) : C(E → G, ℝ) :=
  ⟨fun x ↦ min 1 (max 0 (a - A x)), by fun_prop⟩

private theorem cutoff_nonneg (A : C(E → G, ℝ)) (a : ℝ) : 0 ≤ cutoff A a :=
  fun _ ↦ le_min zero_le_one (le_max_left _ _)

private theorem cutoff_pos (h : A x < a) : 0 < cutoff A a x :=
  lt_min one_pos ((sub_pos.mpr h).trans_le (le_max_right (0 : ℝ) (a - A x)))

private theorem cutoff_le_one (A : C(E → G, ℝ)) (a : ℝ) : cutoff A a ≤ 1 :=
  fun _ ↦ min_le_left _ _

private theorem cutoff_cost {β : ℝ} (hβ : 0 ≤ β) (A : C(E → G, ℝ)) (a : ℝ) (x : E → G) :
    cutoff A a x ≤ Real.exp (β * (a - A x)) := by
  rcases le_total (A x) a with h | h
  · exact (cutoff_le_one A a x).trans
      (Real.one_le_exp_iff.mpr (mul_nonneg hβ (sub_nonneg.mpr h)))
  · simpa [cutoff, max_eq_left (sub_nonpos.mpr h)] using (Real.exp_pos (β * (a - A x))).le

open Filter Topology

/-- An exponential squeeze with arbitrarily small slack on each side. -/
theorem tendsto_log_of_exp_bounds {ι : Type*} {l : Filter ι} {β Δ : ι → ℝ}
    (hb : Tendsto β l atTop)
    (hl : ∀ d > D, ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, (C * Real.exp (β i * d))⁻¹ ≤ Δ i)
    (hu : ∀ d < D, ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, Δ i ≤ (C * Real.exp (β i * d))⁻¹) :
    Tendsto (fun i ↦ Real.log (Δ i) / β i) l (𝓝 (-D)) := by
  have ht (d : ℝ) {C : ℝ} (hc : 0 < C) :
      Tendsto (fun i ↦ Real.log ((C * Real.exp (β i * d))⁻¹) / β i) l (𝓝 (-d)) := by
    have h := ((hb.const_div_atTop (-Real.log C)).sub_const d)
    rw [zero_sub] at h
    refine h.congr' ?_
    filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hi
    rw [Real.log_inv, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
    field_simp
    ring
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨d, hd, hd'⟩ := exists_between (show D < -a by linarith)
    obtain ⟨C, hc, hl⟩ := hl d hd
    filter_upwards [hl, hb.eventually (eventually_gt_atTop 0),
      (ht d hc).eventually_const_lt (by linarith : a < -d)] with i hi hp h
    exact h.trans_le (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hi) hp.le)
  · intro a ha
    obtain ⟨d, hd, hd'⟩ := exists_between (show -a < D by linarith)
    obtain ⟨C, hc, hu⟩ := hu d hd'
    obtain ⟨_, hk, hl⟩ := hl _ (lt_add_one D)
    filter_upwards [hu, hl, hb.eventually (eventually_gt_atTop 0),
      (ht d hc).eventually_lt_const (by linarith : -d < a)] with i hi hl' hp h
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (Real.log_le_log (lt_of_lt_of_le (by positivity) hl') hi) hp.le) h

section Geometry

variable [Finite E]

theorem reach_of_box [DecidableEq E] (h : ∀ S : Finset E, A (S.piecewise y x) < a) :
    Reach A a x y := by
  let := Fintype.ofFinite E
  suffices hs : ∀ S : Finset E, Reach A a x (S.piecewise y x) by
    simpa using hs univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact .refl (by simpa using h ∅)
  | @insert e S _ ih =>
    refine ih.step (h _) e ?_
    intro i hi
    rw [piecewise_insert, Function.update_of_ne (by simpa using hi)]

private theorem open_of_reach (P : (E → G) → Prop)
    (h : ∀ x, P x → A x < a) (hp : ∀ x y, P x → Reach A a x y → P y) :
    IsOpen {x | P x} := by
  classical
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  let U (S : Finset E) := {y | A (S.piecewise y x) < a}
  refine ⟨⋂ S, U S, fun y hy ↦ hp x y hx (reach_of_box (Set.mem_iInter.mp hy)),
    isOpen_iInter_of_finite (fun S ↦ ?_), Set.mem_iInter.mpr (fun S ↦ ?_)⟩
  · have hc : Continuous (fun y ↦ S.piecewise y x) := by
      apply continuous_pi
      intro e
      by_cases he : e ∈ S
      · simpa only [piecewise_eq_of_mem _ _ _ he] using
          (continuous_apply e : Continuous (fun y : E → G ↦ y e))
      · simpa only [piecewise_eq_of_notMem _ _ _ he] using
          (continuous_const (y := x e) : Continuous (fun _ : E → G ↦ x e))
    exact isOpen_lt (A.continuous.comp hc) continuous_const
  · simpa only [U, Set.mem_ofPred_eq, piecewise_same] using h x hx

theorem isOpen_reach (A : C(E → G, ℝ)) (a : ℝ) (z : E → G) :
    IsOpen {x | Reach A a z x} :=
  open_of_reach _ (fun _ hx ↦ hx.finish) (fun _ _ hx hy ↦ hx.trans hy)

theorem isOpen_not_reach (A : C(E → G, ℝ)) (a : ℝ) (z : E → G) :
    IsOpen {x | A x < a ∧ ¬ Reach A a z x} :=
  open_of_reach _ (fun _ hx ↦ hx.1)
    (fun _ _ hx hy ↦ ⟨hy.finish, fun h ↦ hx.2 (h.trans hy.symm)⟩)

/-- A continuous deformation below the threshold is enough for the
single-coordinate heat bath. The converse can fail for disconnected spins. -/
theorem reach_of_preconnected {s : Set (E → G)} (hs : IsPreconnected s)
    (h : ∀ x ∈ s, A x < a) (hx : x ∈ s) (hy : y ∈ s) : Reach A a x y := by
  refine hs.subset_left_of_subset_union (isOpen_reach A a x) (isOpen_not_reach A a x)
    (Set.disjoint_left.mpr fun _ h h' ↦ h'.2 h) ?_ ⟨x, hx, Reach.refl (h _ hx)⟩ hy
  intro z hz
  exact or_iff_not_imp_left.mpr fun hn ↦ ⟨h z hz, hn⟩

/-- The height along a connected set need only hold after minimizing
one coordinate. The minimizing spin may jump. Two choices above the
same base point communicate in one update, so no continuous selection
is required. -/
theorem reach_of_preconnected_resample {s : Set (E → G)} (hs : IsPreconnected s)
    (e : E) (h : ∀ u ∈ s, ∃ v, AgreeOff {e} u v ∧ A v < a)
    (hx : x ∈ s) (hxa : A x < a) (hy : y ∈ s) (hya : A y < a) : Reach A a x y := by
  classical
  let U (t : Set (E → G)) := {u | ∃ v ∈ t, AgreeOff {e} u v}
  have hu {t : Set (E → G)} (ht : IsOpen t) : IsOpen (U t) := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro u ⟨v, hv, he⟩
    let f := fun w : E → G ↦ Function.update w e (v e)
    have hfu : f u = v := by
      funext i
      by_cases hi : i = e
      · simp [f, hi]
      · simpa [f, hi] using he i (by simpa using hi)
    refine ⟨f ⁻¹' t, fun w hw ↦ ⟨f w, hw, fun i hi ↦ ?_⟩,
      ht.preimage (continuous_id.update e continuous_const),
      by simpa only [Set.mem_preimage, hfu] using hv⟩
    exact (Function.update_of_ne (by simpa using hi) _ _).symm
  have hr : s ⊆ U {v | Reach A a x v} := by
    refine hs.subset_left_of_subset_union (hu (isOpen_reach A a x))
      (hu (isOpen_not_reach A a x)) ?_ ?_ ⟨x, hx, x, Reach.refl hxa, fun _ _ ↦ rfl⟩
    · apply Set.disjoint_left.mpr
      rintro u ⟨v, hv, huv⟩ ⟨w, ⟨hw, hn⟩, huw⟩
      exact hn (Reach.step hv hw e (huv.symm.trans huw))
    · intro u hu
      obtain ⟨v, he, hv⟩ := h u hu
      by_cases hp : Reach A a x v
      · exact Or.inl ⟨v, hp, he⟩
      · exact Or.inr ⟨v, ⟨hv, hp⟩, he⟩
  obtain ⟨v, hv, he⟩ := hr hy
  exact Reach.step hv hya e he.symm

theorem reach_of_curve {I : Type*} [TopologicalSpace I] {s : Set I} {p : I → E → G}
    {i j : I} (hs : IsPreconnected s) (hc : ContinuousOn p s)
    (h : ∀ t ∈ s, A (p t) < a) (hi : i ∈ s) (hj : j ∈ s) :
    Reach A a (p i) (p j) := by
  refine reach_of_preconnected (hs.image p hc) ?_ ⟨_, hi, rfl⟩ ⟨_, hj, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

variable [CompactSpace G]

theorem depth_spec (A : C(E → G, ℝ)) (z : E → G) :
    IsLeast {D | Passes A z D} (depth A z) := by
  classical
  have hn : {D | Passes A z D}.Nonempty := by
    refine ⟨2 * ‖A‖, fun x a h ↦ reach_of_box fun S ↦ ?_⟩
    have h' (y : E → G) : |A y| ≤ ‖A‖ := by
      simpa only [Real.norm_eq_abs] using A.norm_coe_le_norm y
    linarith only [(abs_le.mp (h' x)).1, (abs_le.mp (h' (S.piecewise x z))).2, h]
  refine ⟨?_, fun _ h ↦ csInf_le ⟨0, fun _ h ↦ Passes.nonneg h⟩ h⟩
  intro x a ha
  obtain ⟨D, hD, hd⟩ := exists_lt_of_csInf_lt hn (show depth A z < a - A x by linarith)
  exact hD x a (by linarith)

/-- The only possible obstruction to passage is a minimum of the action
on a component of the strict sublevel set. -/
theorem passes_of_minima (hD : 0 ≤ D)
    (h : ∀ x a, A x < a → A x + D < a → (∀ y, Reach A a x y → A x ≤ A y) → Reach A a z x) :
    Passes A z D := by
  intro x a ha
  by_contra hn
  obtain ⟨y, hy, hm⟩ := (isOpen_reach A a z).isClosed_compl.isCompact.exists_isMinOn
    ⟨x, hn⟩ A.continuous.continuousOn
  have hyx : A y ≤ A x := hm hn
  exact hy (h y a (by linarith only [hD, ha, hyx]) (by linarith only [ha, hyx])
    (fun w hw ↦ hm (fun hw' ↦ hy (Reach.trans hw' hw.symm))))

theorem le_depth_of_not_reach (h : ¬Reach A a z x) : a - A x ≤ depth A z := by
  by_contra! hn
  exact h ((depth_spec A z).1 x a (by linarith))

/-- The two sides of a cut strictly inside a sublevel set are compact.
Their images after erasing any one coordinate are still disjoint. -/
theorem separated [T2Space G] (h : ¬Reach A a z x) (hz : A z ≤ b) (hx : A x ≤ b) (hb : b < a) :
    ∃ f : C(E → G, ℝ), f z = 0 ∧ f x = 1 ∧ (∀ y, f y ∈ Set.Icc 0 1) ∧
      ∀ e : E, ∃ g : C(E → G, ℝ), Off {e} g ∧ (∀ y, g y ∈ Set.Icc 0 1) ∧
        ∀ y, A y ≤ b → f y = g y := by
  classical
  let U := {y | A y ≤ b ∧ Reach A a z y}
  let V := {y | A y ≤ b ∧ ¬Reach A a z y}
  have hu : IsClosed U := by
    have he : U = {y | A y ≤ b} ∩ {y | A y < a ∧ ¬Reach A a z y}ᶜ := by
      ext y
      change _ ∧ Reach A a z y ↔ _ ∧ ¬(_ ∧ ¬Reach A a z y)
      constructor
      · exact fun ⟨hy, hr⟩ ↦ ⟨hy, fun h' ↦ h'.2 hr⟩
      · exact fun ⟨hy, hn⟩ ↦ ⟨hy, by_contra fun h' ↦ hn ⟨hy.trans_lt hb, h'⟩⟩
    rw [he]
    exact (isClosed_le A.continuous continuous_const).inter (isOpen_not_reach A a z).isClosed_compl
  have hv : IsClosed V :=
    (isClosed_le A.continuous continuous_const).inter (isOpen_reach A a z).isClosed_compl
  obtain ⟨f, hf, hf', hf₀⟩ := exists_continuous_zero_one_of_isClosed hu hv
    (Set.disjoint_left.mpr fun _ hu hv ↦ hv.2 hu.2)
  refine ⟨f, hf ⟨hz, .refl (hz.trans_lt hb)⟩, hf' ⟨hx, h⟩, hf₀, ?_⟩
  intro e
  let r (y : E → G) := Function.update y e (z e)
  have hr : Continuous r := continuous_id.update e continuous_const
  have hd : Disjoint (r '' U) (r '' V) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    refine hv.2 (hu.2.step (hv.1.trans_lt hb) e ?_)
    intro i hi
    have hi' : i ≠ e := by simpa using hi
    simpa only [r, Function.update_of_ne hi'] using congrFun he.symm i
  obtain ⟨g, hg, hg', hg₀⟩ := exists_continuous_zero_one_of_isClosed
    (hu.isCompact.image hr).isClosed (hv.isCompact.image hr).isClosed hd
  refine ⟨⟨g ∘ r, g.continuous.comp hr⟩, ?_, fun y ↦ hg₀ _, ?_⟩
  · intro u v huv
    apply congrArg g
    ext i
    by_cases hi : i = e
    · simp [r, hi]
    · simp only [r, Function.update_of_ne hi]
      exact huv i (by simpa using hi)
  · intro y hy
    by_cases hr : Reach A a z y
    · exact (hf ⟨hy, hr⟩).trans (hg ⟨y, ⟨hy, hr⟩, rfl⟩).symm
    · exact (hf' ⟨hy, hr⟩).trans (hg' ⟨y, ⟨hy, hr⟩, rfl⟩).symm

end Geometry

variable [CompactSpace G] [DecidableEq E]

/-- A sum of independent single-coordinate penalties majorizes the
action difference from a reference point, with equality at that point. -/
private def penalty (A : C(E → G, ℝ)) (z : E → G) (i : E) : C(G, ℝ) :=
  let H (u : G) (y : E → G) := A (Function.update y i u) - A (Function.update y i (z i))
  ⟨fun u ↦ sSup (H u '' Set.univ), isCompact_univ.continuous_sSup (f := H) (by
    change Continuous (fun p : G × (E → G) ↦ H p.1 p.2)
    unfold H
    exact (A.continuous.comp (continuous_snd.update i continuous_fst)).sub
      (A.continuous.comp (continuous_snd.update i continuous_const)))⟩

private theorem penalty_self (A : C(E → G, ℝ)) (z : E → G) (i : E) :
    penalty A z i (z i) = 0 := by
  have : Nonempty (E → G) := ⟨z⟩
  simp [penalty]

private theorem le_penalty (A : C(E → G, ℝ)) (z x : E → G) (u : G) (i : E) :
    A (Function.update x i u) - A (Function.update x i (z i)) ≤ penalty A z i u := by
  let H (y : E → G) := A (Function.update y i u) - A (Function.update y i (z i))
  have hc : Continuous H := (A.continuous.comp (continuous_id.update i continuous_const)).sub
    (A.continuous.comp (continuous_id.update i continuous_const))
  exact le_csSup (isCompact_univ.image hc).bddAbove ⟨x, Set.mem_univ _, rfl⟩

omit [DecidableEq E] in
private theorem Law.cut {β c : ℝ} {W : Weight E G} (hw : Law A β c W) (hβ : 0 ≤ β)
    (S T : Finset E) : W.Cut S T (Real.exp (β * (2 * ‖A‖))) := by
  refine ⟨⟨1, fun _ ↦ one_pos⟩,
    ⟨ContinuousMap.const _ (Real.exp (β * (c - ‖A‖))), fun _ ↦ Real.exp_pos _⟩,
    Off.one _, (fun _ _ _ ↦ rfl), ?_⟩
  intro x
  change 1 * Real.exp (β * (c - ‖A‖)) ≤ W.val x ∧ W.val x ≤
    Real.exp (β * (2 * ‖A‖)) * (1 * Real.exp (β * (c - ‖A‖)))
  obtain ⟨hl, hu⟩ := abs_le.mp (show |A x| ≤ ‖A‖ by
    simpa only [Real.norm_eq_abs] using A.norm_coe_le_norm x)
  rw [one_mul, hw x, ← Real.exp_add, ← mul_add, Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith) hβ, mul_le_mul_of_nonneg_left (by linarith) hβ⟩

variable [Fintype E]

private theorem sum_penalty (A : C(E → G, ℝ)) (z x : E → G) :
    A x - A z ≤ ∑ i, penalty A z i (x i) := by
  suffices h : ∀ S : Finset E, A (S.piecewise x z) - A z ≤ ∑ i ∈ S, penalty A z i (x i) by
    simpa using h univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have he : Function.update (S.piecewise x z) i (z i) = S.piecewise x z := by
      have hn : S.piecewise x z i = z i := piecewise_eq_of_notMem _ _ _ hi
      rw [← hn, Function.update_eq_self]
    have h := le_penalty A z (S.piecewise x z) (x i) i
    rw [he] at h
    rw [sum_insert hi, piecewise_insert]
    linarith only [ih, h]

private def reference (A : C(E → G, ℝ)) (z : E → G) (β : ℝ) (S : Finset E := univ) :
    Weight E G where
  val := ⟨fun x ↦ Real.exp (-β * ∑ i ∈ S, penalty A z i (x i)), by fun_prop⟩
  pos _ := Real.exp_pos _

private theorem reference_cut (A : C(E → G, ℝ)) (z : E → G) (β : ℝ)
    {S T : Finset E} (h : Disjoint S T) : (reference A z β).Cut S T 1 := by
  have ho (I J : Finset E) (hd : Disjoint I J) : Off J (reference A z β I).val := by
    intro x y he
    apply congrArg Real.exp
    apply congrArg ((-β) * ·)
    exact sum_congr rfl fun i hi ↦ congrArg (penalty A z i)
      (he i (disjoint_left.mp hd hi))
  refine ⟨reference A z β S, reference A z β Sᶜ, ho _ _ h, ho _ _ disjoint_compl_left, ?_⟩
  intro x
  simp only [reference, ContinuousMap.coe_mk, ← Real.exp_add, ← mul_add,
    sum_add_sum_compl, one_mul, le_refl, and_self]

variable [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : E → Measure G) [∀ e, IsProbabilityMeasure (μ e)]

private theorem reference_poincare (A : C(E → G, ℝ)) (z : E → G) (β : ℝ) :
    (reference A z β).Poincare μ univ 32 := by
  let p (e : E) := ((Fintype.equivFin E) e).val
  have hp : Set.InjOn p (univ : Finset E) :=
    fun _ _ _ _ he ↦ (Fintype.equivFin E).injective (Fin.ext he)
  have hc (k l : ℕ) (hle : k ≤ l) :
      (reference A z β).Cut (univ.filter fun e ↦ l ≤ p e) (univ.filter fun e ↦ p e < k) 1 :=
    reference_cut _ _ _ (disjoint_left.mpr fun e he he' ↦
      (mem_filter.mp he').2.not_ge (hle.trans (mem_filter.mp he).2))
  intro f
  simpa using (reference A z β).energy_le_of_order μ univ p hp le_rfl
    (fun k ↦ hc k k le_rfl) (d := 1) one_pos (fun k ↦ hc k (k + 1) (by omega)) f

private def loc (μ : E → Measure G) [∀ i, IsProbabilityMeasure (μ i)]
    (u f : C(E → G, ℝ)) : ℝ := mean μ (u * f ^ 2)

omit [DecidableEq E] [T2Space G] in
private theorem loc_le {u v : C(E → G, ℝ)} {b : ℝ} (h : ∀ x, u x ≤ b * v x)
    (f : C(E → G, ℝ)) : loc μ u f ≤ b * loc μ v f := by
  unfold loc
  rw [← smul_eq_mul b, ← map_smul]
  apply mean_mono μ
  intro x
  change u x * (f x) ^ 2 ≤ b * (v x * (f x) ^ 2)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x) (sq_nonneg _)

omit [DecidableEq E] [T2Space G] in
private theorem loc_triangle {u : C(E → G, ℝ)} (hu : 0 ≤ u) (f g h : C(E → G, ℝ)) :
    loc μ u (f - h) ≤ 2 * (loc μ u (f - g) + loc μ u (g - h)) := by
  unfold loc
  rw [← map_add, ← smul_eq_mul (2 : ℝ), ← map_smul]
  apply mean_mono μ
  intro x
  change u x * (f x - h x) ^ 2 ≤ 2 * (u x * (f x - g x) ^ 2 + u x * (g x - h x) ^ 2)
  rw [← mul_add, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hu x)
  linarith only [sq_nonneg (f x + h x - 2 * g x)]

private def LocalBound (A : C(E → G, ℝ)) (z : E → G) (a : ℝ)
    (u : C(E → G, ℝ)) (K : ℝ) : Prop :=
  ∀ (β c : ℝ), 0 ≤ β → ∀ W : Weight E G, Law A β c W → ∀ f,
    loc μ u (f - (reference A z β).proj μ univ f) ≤
      K * (Real.exp (β * (a - c)) * ∑ i, W.energy μ {i} f)

/-- The localized bound only has to hold near the point in question. -/
private def Controlled (A : C(E → G, ℝ)) (z : E → G) (a : ℝ) (x : E → G) : Prop :=
  ∃ u : C(E → G, ℝ), 0 ≤ u ∧ u ≤ cutoff A a ∧ 0 < u x ∧
    ∃ K : ℝ, 0 < K ∧ LocalBound μ A z a u K

private theorem controlled_start (h : A z < a) : Controlled μ A z a z := by
  let S : C(E → G, ℝ) := ⟨fun x ↦ ∑ i, penalty A z i (x i), by fun_prop⟩
  have he : S z = 0 := by simp [S, penalty_self]
  let u := cutoff A a * cutoff S (a - A z)
  have hu : 0 ≤ u := mul_nonneg (cutoff_nonneg _ _) (cutoff_nonneg _ _)
  refine ⟨u, hu, mul_le_of_le_one_right (cutoff_nonneg _ _) (cutoff_le_one _ _),
    mul_pos (cutoff_pos h) (cutoff_pos (by rw [he]; linarith)), 32, by norm_num, ?_⟩
  intro β c hβ W hw f
  have h₁ (x : E → G) : u x ≤ Real.exp (β * (a - A z)) * (reference A z β).val x := by
    change cutoff A a x * cutoff S (a - A z) x ≤
      Real.exp (β * (a - A z)) * Real.exp (-β * S x)
    rw [← Real.exp_add, show β * (a - A z) + -β * S x = β * (a - A z - S x) by ring]
    exact (mul_le_of_le_one_left (cutoff_nonneg _ _ _) (cutoff_le_one _ _ _)).trans
      (cutoff_cost hβ S _ _)
  have h₂ (x : E → G) : (reference A z β).val x ≤ Real.exp (β * (A z - c)) * W.val x := by
    change Real.exp (-β * S x) ≤ _
    rw [hw x, ← Real.exp_add, Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (show A x - A z ≤ S x from sum_penalty A z x) hβ]
  refine (loc_le μ h₁ _).trans (le_trans (mul_le_mul_of_nonneg_left
    ((reference_poincare μ A z β f).trans (mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ ↦ (reference A z β).energy_le_mul μ h₂ {i} f) (by norm_num)))
    (Real.exp_pos _).le) ?_)
  rw [← mul_sum, show Real.exp (β * (a - c)) =
      Real.exp (β * (a - A z)) * Real.exp (β * (A z - c)) by rw [← Real.exp_add]; ring_nf]
  exact le_of_eq (by ring)

private theorem loc_residual {u : C(E → G, ℝ)} (hu : u ≤ cutoff A a) {β c : ℝ}
    (hβ : 0 ≤ β) {W : Weight E G} (hw : Law A β c W) (f : C(E → G, ℝ)) (e : E) :
    loc μ u (f - W.proj μ {e} f) ≤ Real.exp (β * (a - c)) * ∑ i, W.energy μ {i} f := by
  have h (x : E → G) : u x ≤ Real.exp (β * (a - c)) * W.val x := by
    rw [hw, ← Real.exp_add, show β * (a - c) + β * (c - A x) = β * (a - A x) by ring]
    exact (hu x).trans (cutoff_cost hβ A a x)
  exact (loc_le μ h _).trans (mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun i ↦ W.energy μ {i} f)
      (fun i _ ↦ W.energy_nonneg μ _ _) (mem_univ e)) (Real.exp_pos _).le)

private theorem loc_transfer {u v f : C(E → G, ℝ)} {e : E}
    (h : v ≤ resample μ {e} u) (hf : Off {e} f) : loc μ v f ≤ loc μ u f := by
  refine (loc_le μ (v := resample μ {e} u) (b := 1) (fun x ↦ by simpa using h x) f).trans_eq ?_
  unfold loc
  rw [one_mul, mul_comm (resample μ {e} u), pow_two, ← resample_mul μ (hf.mul hf),
    mean_resample, mul_comm]

variable [(Measure.pi μ).IsOpenPosMeasure]

private theorem resample_pos {u : C(E → G, ℝ)} (hu : 0 ≤ u) (hx : 0 < u x)
    {e : E} (he : AgreeOff {e} x y) : 0 < resample μ {e} u y := by
  have hc : Continuous (fun z ↦ ({e} : Finset E).piecewise z y) := by
    simp only [piecewise_singleton]
    exact continuous_const.update e (continuous_apply _)
  have h : 0 < u (({e} : Finset E).piecewise x y) := by
    have hxy : ({e} : Finset E).piecewise x y = x := by
      ext i
      by_cases hi : i ∈ ({e} : Finset E)
      · exact piecewise_eq_of_mem _ _ _ hi
      · rw [piecewise_eq_of_notMem _ _ _ hi, he i hi]
    rwa [hxy]
  exact (u.continuous.comp hc).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun _ ↦ hu _) h.ne'

private theorem controlled_step (hx : Controlled μ A z a x) (hy : A y < a)
    {e : E} (he : AgreeOff {e} x y) : Controlled μ A z a y := by
  obtain ⟨u, hu, hcut, hux, K, hK, h⟩ := hx
  let v := cutoff A a * resample μ {e} u
  have hp : 0 ≤ resample μ {e} u := by
    simpa only [map_zero] using resample_mono μ {e} hu
  have hl : resample μ {e} u ≤ 1 := by
    have h₀ := resample_mono μ {e} (hcut.trans (cutoff_le_one _ _))
    rwa [resample_fixed μ (Off.one _)] at h₀
  have hv : 0 ≤ v := mul_nonneg (cutoff_nonneg _ _) hp
  have hv' : v ≤ cutoff A a := mul_le_of_le_one_right (cutoff_nonneg _ _) hl
  have hv'' : v ≤ resample μ {e} u := mul_le_of_le_one_left hp (cutoff_le_one _ _)
  refine ⟨v, hv, hv', mul_pos (cutoff_pos hy) (resample_pos μ hu hux he), 6 + 4 * K,
    by positivity, ?_⟩
  intro β c hβ W hw f
  let m := (reference A z β).proj μ univ f
  let p := W.proj μ {e} f
  have ho : Off {e} (p - m) := (W.proj_off μ {e} f).sub
    (((reference A z β).proj_off μ univ f).subset (subset_univ _))
  have h₁ := loc_residual μ hv' hβ hw f e
  have h₂ := loc_residual μ hcut hβ hw f e
  have h₃ := h β c hβ W hw f
  have h₄ := loc_transfer μ hv'' ho
  have h₅ := loc_triangle μ hv f p m
  have h₆ := loc_triangle μ hu p f m
  have hpf : loc μ u (p - f) = loc μ u (f - p) := by unfold loc; rw [sub_sq_comm]
  rw [hpf] at h₆
  unfold m p at h₄ h₅ h₆
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆]

private theorem controlled_of_reach (h : Reach A a z x) : Controlled μ A z a x := by
  induction h with
  | refl hz => exact controlled_start μ hz
  | step _ hy _ he ih => exact controlled_step μ ih hy he

omit [(Measure.pi μ).IsOpenPosMeasure] in
private theorem weighted_local {u : C(E → G, ℝ)} {K δ : ℝ}
    (hu : 0 ≤ u) (h : LocalBound μ A z (A x + D + δ) u K)
    {β c : ℝ} (hβ : 0 ≤ β) {W : Weight E G} (hw : Law A β c W) (f : C(E → G, ℝ)) :
    loc μ (W.val * (u * cutoff (-A) (δ - A x))) (f - (reference A z β).proj μ univ f) ≤
      K * (Real.exp (β * (D + 2 * δ)) * ∑ i, W.energy μ {i} f) := by
  have h' (y : E → G) : (W.val * (u * cutoff (-A) (δ - A x))) y ≤
      Real.exp (β * (c + δ - A x)) * u y := by
    change W.val y * (u y * cutoff (-A) (δ - A x) y) ≤ _
    rw [mul_comm (u y), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hu y)
    exact (mul_le_mul_of_nonneg_left (cutoff_cost hβ _ _ _) (W.pos y).le).trans_eq (by
      rw [hw, ← Real.exp_add, neg_apply]
      congr 1
      ring)
  refine (loc_le μ h' _).trans (le_trans (mul_le_mul_of_nonneg_left
    (h β c hβ W hw f) (Real.exp_pos _).le) ?_)
  have he : Real.exp (β * (D + 2 * δ)) =
      Real.exp (β * (c + δ - A x)) * Real.exp (β * (A x + D + δ - c)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  exact le_of_eq (by ring)

/-- A single-coordinate passage bound gives a Poincaré inequality
with any strictly larger activation exponent. The prefactor can depend
on the action, the volume, the reference measures and the slack. -/
theorem Passes.poincare (h : Passes A z D) {η : ℝ} (hη : D < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β c : ℝ}, 0 ≤ β → ∀ {W : Weight E G}, Law A β c W →
      W.Poincare μ univ (C * Real.exp (β * η)) := by
  classical
  let δ := (η - D) / 2
  have hδ : 0 < δ := by unfold δ; linarith
  have h₀ (x : E → G) : Controlled μ A z (A x + D + δ) x :=
    controlled_of_reach μ (h x _ (lt_add_of_pos_right _ hδ))
  choose u hu hu' hp K hK hloc using h₀
  let v (x : E → G) := u x * cutoff (-A) (δ - A x)
  have hv (x : E → G) : 0 ≤ v x := mul_nonneg (hu x) (cutoff_nonneg _ _)
  have hv' (x : E → G) : 0 < v x x := mul_pos (hp x) (cutoff_pos (by
    rw [neg_apply]; linarith))
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ {y | 0 < v x y})
    (fun x ↦ isOpen_lt continuous_const (v x).continuous)
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hv' y⟩)
  let V := ∑ x ∈ I, v x
  obtain ⟨w, _, hw⟩ := isCompact_univ.exists_isMinOn ⟨z, Set.mem_univ _⟩ V.continuous.continuousOn
  obtain ⟨x, hx, hx'⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ w))
  have hV : 0 < V w := by
    unfold V
    rw [sum_apply]
    exact lt_of_lt_of_le hx' (single_le_sum (f := fun y ↦ v y w) (fun y _ ↦ hv y w) hx)
  refine ⟨(V w)⁻¹ * ∑ x ∈ I, K x, mul_pos (by positivity)
    (sum_pos (fun y _ ↦ hK y) ⟨x, hx⟩), ?_⟩
  intro β c hβ W hl f
  let g := f - (reference A z β).proj μ univ f
  have hw' (y : E → G) : W.val y ≤ (V w)⁻¹ * (W.val * V) y := by
    rw [le_inv_mul_iff₀ hV, mul_comm (V w)]
    exact mul_le_mul_of_nonneg_left (hw (Set.mem_univ y)) (W.pos y).le
  refine (W.energy_le μ f ((reference A z β).proj_off μ univ f)).trans
    ((loc_le μ hw' g).trans ?_)
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold loc V
  rw [mul_sum, sum_mul, map_sum, sum_mul]
  refine sum_le_sum fun y _ ↦ ?_
  rw [show η = D + 2 * δ by unfold δ; ring]
  exact weighted_local μ (hu y) (hloc y) hβ hl f

/-- Passing from the variance to the entropy of a density loses
arbitrarily little in the activation exponent. -/
theorem Passes.tensorizes (h : Passes A z D) {η : ℝ} (hη : D < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β c : ℝ}, 0 ≤ β → ∀ {W : Weight E G}, Law A β c W →
      W.Tensorizes μ univ (C * Real.exp (β * η)) := by
  obtain ⟨d, hd, hd'⟩ := exists_between hη
  obtain ⟨C, hC, hp⟩ := Passes.poincare μ h hd
  let L := 1 + 4 * ‖A‖ / (η - d)
  have hd₀ := sub_pos.mpr hd'
  have hL : 0 < L := by unfold L; positivity
  refine ⟨2 + 16 * Fintype.card E * L * C, by positivity, ?_⟩
  intro β c hβ W hw
  have hr : 1 ≤ Real.exp (β * (2 * ‖A‖)) := Real.one_le_exp_iff.mpr (by positivity)
  refine ((hp hβ hw).tensorizes_of_cuts μ (by positivity) hr
    (fun e _ ↦ hw.cut hβ univ {e})).mono ?_
  rw [Real.log_exp, card_univ, add_mul]
  have h₀ : 0 ≤ η := h.nonneg.trans hη.le
  have he : 1 + 2 * (β * (2 * ‖A‖)) ≤ L * Real.exp (β * (η - d)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hL.le)
    apply le_of_mul_le_mul_right _ hd₀
    unfold L
    field_simp
    linarith only [norm_nonneg A, mul_nonneg hβ (sq_nonneg (η - d))]
  refine add_le_add (le_mul_of_one_le_right (by norm_num)
    (Real.one_le_exp_iff.mpr (by positivity))) ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ 16 * (Fintype.card E : ℝ)))
    (by positivity : 0 ≤ C * Real.exp (β * d))).trans (le_of_eq ?_)
  rw [show Real.exp (β * η) = Real.exp (β * (η - d)) * Real.exp (β * d) by
    rw [← Real.exp_add]; congr 1; ring]
  ring

omit [DecidableEq E] [T2Space G] in
private theorem pos_mean {f : C(E → G, ℝ)} (hf : 0 ≤ f) (hx : 0 < f x) : 0 < mean μ f :=
  f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) hf hx.ne'

/-- Any observable taking different values strictly below `b` has at least
this much unnormalized variance. This lower estimate works for other
Dirichlet forms with the same equilibrium measure. -/
theorem energy_ge {f : C(E → G, ℝ)} (hx : A x < b) (hy : A y < b) (hf : f x < f y) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β c : ℝ}, 0 ≤ β → ∀ {W : Weight E G}, Law A β c W →
      C * Real.exp (β * (c - b)) ≤ W.energy μ univ f := by
  let m := (f x + f y) / 2
  let u : C(E → G, ℝ) := ⟨fun z ↦ max 0 (m - f z), by fun_prop⟩
  let v : C(E → G, ℝ) := ⟨fun z ↦ max 0 (f z - m), by fun_prop⟩
  have hu : 0 < u x := lt_of_lt_of_le (by unfold m; linarith : 0 < m - f x) (le_max_right _ _)
  have hv : 0 < v y := lt_of_lt_of_le (by unfold m; linarith : 0 < f y - m) (le_max_right _ _)
  have hp (g : C(E → G, ℝ)) (z : E → G) (hz : A z < b) (hg : 0 < g z) :
      0 < loc μ (cutoff A b) g :=
    pos_mean μ (fun t ↦ mul_nonneg (cutoff_nonneg _ _ t) (sq_nonneg (g t)))
      (mul_pos (cutoff_pos hz) (pow_pos hg _))
  refine ⟨_, lt_min (hp u _ hx hu) (hp v _ hy hv), ?_⟩
  intro β c hβ W hw
  let p := W.proj μ univ f
  have he (w : E → G) : p w = p x := W.proj_off μ univ f (fun i hi ↦ by simp at hi)
  have hl (g : C(E → G, ℝ)) (h : ∀ w, g w ^ 2 ≤ (f w - p w) ^ 2) :
      loc μ (cutoff A b) g * Real.exp (β * (c - b)) ≤ W.energy μ univ f := by
    rw [mul_comm, loc, ← smul_eq_mul (Real.exp _), ← map_smul]
    refine mean_mono μ fun w ↦ ?_
    change Real.exp (β * (c - b)) * (cutoff A b w * g w ^ 2) ≤ W.val w * (f w - p w) ^ 2
    rw [← mul_assoc]
    refine mul_le_mul ?_ (h w) (sq_nonneg _) (W.pos w).le
    refine (mul_le_mul_of_nonneg_left (cutoff_cost hβ A b w) (Real.exp_pos _).le).trans_eq ?_
    rw [hw, ← Real.exp_add]
    congr 1
    ring
  rcases le_total m (p x) with hm | hm
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans (hl u ?_)
    intro w
    rw [he, sub_sq_comm]
    change max 0 (m - f w) ^ 2 ≤ _
    rcases le_total (f w) m with h | h
    · rw [max_eq_right (sub_nonneg.mpr h)]
      exact pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith) 2
    · rw [max_eq_left (sub_nonpos.mpr h)]
      simpa using sq_nonneg (p x - f w)
  · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le).trans (hl v ?_)
    intro w
    rw [he]
    change max 0 (f w - m) ^ 2 ≤ _
    rcases le_total m (f w) with h | h
    · rw [max_eq_right (sub_nonneg.mpr h)]
      exact pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith) 2
    · rw [max_eq_left (sub_nonpos.mpr h)]
      simpa using sq_nonneg (f w - p x)

omit [(Measure.pi μ).IsOpenPosMeasure] in
private theorem energy_le {β c : ℝ} (hβ : 0 ≤ β) {W : Weight E G} (hw : Law A β c W)
    {e : E} {f g : C(E → G, ℝ)} (hf : ∀ y, f y ∈ Set.Icc 0 1)
    (ho : Off {e} g) (hg : ∀ y, g y ∈ Set.Icc 0 1) (he : ∀ y, A y ≤ a → f y = g y) :
    W.energy μ {e} f ≤ Real.exp (β * (c - a)) := by
  apply (W.energy_le μ f ho).trans
  let u := ContinuousMap.const (E → G) (Real.exp (β * (c - a)))
  have hu : mean μ u = Real.exp (β * (c - a)) := by
    change (∫ _ : E → G, Real.exp (β * (c - a)) ∂Measure.pi μ) = _
    simp
  refine (mean_mono μ (b := u) ?_).trans_eq hu
  intro y
  change W.val y * (f y - g y) ^ 2 ≤ Real.exp (β * (c - a))
  rcases le_total (A y) a with h | h
  · simp [he y h, (Real.exp_pos _).le]
  · refine (mul_le_of_le_one_right (W.pos y).le ?_).trans ?_
    · obtain ⟨hl, hu⟩ := hf y
      obtain ⟨hl', hu'⟩ := hg y
      simpa using (sq_le_sq' (by linarith : -1 ≤ f y - g y) (by linarith))
    rw [hw, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left h _) hβ

variable [Nonempty E] [Nontrivial G]

/-- A communication obstruction gives the converse bound for every
Poincaré constant of the heat bath. -/
theorem poincare_ge (hz : ∀ y, A z ≤ A y) (hD : D < depth A z) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β c : ℝ}, 0 ≤ β → ∀ {W : Weight E G}, Law A β c W →
      ∀ {K : ℝ}, W.Poincare μ univ K → C * Real.exp (β * D) ≤ K := by
  rcases le_or_gt D 0 with hn | hn
  · refine ⟨1, one_pos, ?_⟩
    intro β c hβ W _ K hK
    rw [one_mul]
    exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hβ hn)).trans
      (hK.one_le univ_nonempty)
  have h : ¬Passes A z D := fun h ↦ hD.not_ge ((depth_spec A z).2 h)
  unfold Passes at h
  push Not at h
  obtain ⟨x, a, ha, hx⟩ := h
  let δ := (a - A x - D) / 3
  have hδ : 0 < δ := by unfold δ; linarith
  have hδ' : D ≤ (a - δ) - (A x + δ) := by unfold δ; linarith
  obtain ⟨f, hfz, hfx, hf, hg⟩ := separated hx (show A z ≤ a - δ by linarith [hz x])
    (by linarith) (by linarith)
  obtain ⟨C, hC, hl⟩ := energy_ge μ (f := f) (x := z) (y := x)
    (show A z < A x + δ by linarith [hz x]) (by linarith) (by rw [hfz, hfx]; norm_num)
  have hp : 0 < (Fintype.card E : ℝ) := by positivity
  refine ⟨C / Fintype.card E, by positivity, ?_⟩
  intro β c hβ W hw K hK
  have hK' := zero_le_one.trans (hK.one_le univ_nonempty)
  have hsum : (∑ e, W.energy μ {e} f) ≤ Fintype.card E * Real.exp (β * (c - (a - δ))) := by
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_le_sum fun e _ ↦ ?_
    obtain ⟨g, ho, hg', he⟩ := hg e
    exact energy_le μ hβ hw hf ho hg' he
  have h' := (hl hβ hw).trans ((hK f).trans (mul_le_mul_of_nonneg_left hsum hK'))
  apply le_of_mul_le_mul_right _ (mul_pos hp (Real.exp_pos (β * (c - (a - δ)))))
  refine le_trans ?_ h'
  rw [show C / Fintype.card E * Real.exp (β * D) *
      (Fintype.card E * Real.exp (β * (c - (a - δ)))) =
      C * (Real.exp (β * D) * Real.exp (β * (c - (a - δ)))) by field_simp,
    ← Real.exp_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [hδ']) hβ)) hC.le

variable [One G]

theorem gap_upper {ι : Type*} {l : Filter ι} {β : ι → ℝ} {W : ι → Weight E G}
    (hz : ∀ y, A z ≤ A y) (hb : Tendsto β l atTop)
    (hw : ∀ᶠ i in l, ∃ c, Law A (β i) c (W i)) :
    ∀ d < depth A z, ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, (W i).gapL2 μ ≤ (C * Real.exp (β i * d))⁻¹ := by
  have h₀ := (depth_spec A z).1
  intro d hd
  obtain ⟨C, hc, hl⟩ := poincare_ge μ hz hd
  obtain ⟨_, _, h⟩ := Passes.poincare μ h₀ (lt_add_one _)
  refine ⟨C, hc, ?_⟩
  filter_upwards [hw, hb.eventually (eventually_ge_atTop 0)] with i hi hp
  obtain ⟨c, hi⟩ := hi
  have hg := (h hp hi).gapL2_spec_of_fullSupport.2.1
  have h' := hl hp hi (Weight.poincare_of_isGappedOperator hg)
  simpa using (inv_le_inv₀ (inv_pos.mpr hg.gap_pos) (by positivity)).mpr h'

/-- The logarithmic low-temperature asymptotic of the actual complex
Gibbs-space spectral gap, at fixed finite volume. -/
theorem tendsto_log_gap {ι : Type*} {l : Filter ι} {β : ι → ℝ} {W : ι → Weight E G}
    (hz : ∀ y, A z ≤ A y) (hb : Tendsto β l atTop)
    (hw : ∀ᶠ i in l, ∃ c, Law A (β i) c (W i)) :
    Tendsto (fun i ↦ Real.log ((W i).gapL2 μ) / β i) l (𝓝 (-depth A z)) := by
  have h₀ := (depth_spec A z).1
  refine tendsto_log_of_exp_bounds hb ?_ ?_
  · intro d hd
    obtain ⟨C, hc, h⟩ := Passes.poincare μ h₀ hd
    refine ⟨C, hc, ?_⟩
    filter_upwards [hw, hb.eventually (eventually_ge_atTop 0)] with i hi hp
    obtain ⟨c, hi⟩ := hi
    exact (h hp hi).gapL2_spec_of_fullSupport.2.2.1
  · exact gap_upper μ hz hb hw

/-- The activation energy is identical for the optimal tensorization
rate (`θ = 0`) and for modified log-Sobolev (`θ = 1`). -/
theorem tendsto_log_entropyRate {ι : Type*} {l : Filter ι} {β : ι → ℝ} {W : ι → Weight E G}
    (hz : ∀ y, A z ≤ A y) (hb : Tendsto β l atTop)
    (hw : ∀ᶠ i in l, ∃ c, Law A (β i) c (W i)) {θ : ℝ} (hθ : 0 ≤ θ) :
    Tendsto (fun i ↦ Real.log ((W i).entropyRate μ univ θ) / β i) l (𝓝 (-depth A z)) := by
  have h₀ := (depth_spec A z).1
  refine tendsto_log_of_exp_bounds hb ?_ ?_
  · intro d hd
    obtain ⟨C, hc, h⟩ := Passes.tensorizes μ h₀ hd
    refine ⟨C, hc, ?_⟩
    filter_upwards [hw, hb.eventually (eventually_ge_atTop 0)] with i hi hp
    obtain ⟨c, hi⟩ := hi
    exact ((h hp hi).entropyRate_spec (by positivity) hθ).2.1
  · intro d hd
    obtain ⟨C, hc, hu⟩ := gap_upper μ hz hb hw d hd
    obtain ⟨K, hk, h⟩ := Passes.tensorizes μ h₀ (lt_add_one _)
    refine ⟨C / (1 + θ), by positivity, ?_⟩
    filter_upwards [hw, hu, hb.eventually (eventually_ge_atTop 0)] with i hi hg hp
    obtain ⟨c, hi⟩ := hi
    refine ((h hp hi).entropyRate_spec (by positivity) hθ).2.2.trans
      ((mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq ?_)
    field_simp

end LGT.HeatBath.Landscape
