/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PhaseDepth
import LGTLean.Net.TranslationVariance

/-!
# Fluctuations of winding on arbitrary connected graphs

A fixed number of phases can absorb any constraint and one extra full
turn. A finite family of translations finds the two fillings uniformly
in the original configuration. This gives both a local exponential
moment bound and a contribution to the winding variance per block.

The translations lift through the incidence map. Only their phase
supports must be disjoint, so neither the lengths nor the congestion
of the paths in these lifts affect the estimate.
-/

noncomputable section

open Finset Real MeasureTheory

namespace LGT

namespace AngleModel

/-- A local comparison with an unnormalized action. No regularity of
the logarithmic derivative of the weight is required. -/
structure PhaseBounds (a : C(Circle, ℝ)) (w : Circle → ℝ) (β B : ℝ) : Prop where
  continuous : Continuous w
  nonneg : 0 ≤ a
  coupling : 0 ≤ β
  one_le : 1 ≤ B
  bounds : ∀ z, exp (β * -a z) ≤ w z ∧ w z ≤ B * exp (β * -a z)

variable {a g : C(Circle, ℝ)} {w : Circle → ℝ} {β B ε : ℝ} {k : ℕ}

theorem PhaseBounds.pos (h : PhaseBounds a w β B) (z : Circle) :
    0 < w z := (exp_pos _).trans_le (h.bounds z).1

open Filter Topology

/-- The action of a fixed angle spread among a large number of sites
can be made arbitrarily small. The estimate is uniform over all the
individual angles bounded by `R / k`. -/
theorem small_phase_costs (h₀ : a 1 = 0)
    (hd : HasDerivAt (fun t ↦ a (Circle.exp t)) 0 0) {R : ℝ} (hR : 0 < R)
    (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ t : ℝ, |t| ≤ R / k → k * a (Circle.exp t) < ε := by
  have h := hd.isLittleO.bound (show 0 < ε / 2 / R by positivity)
  simp only [Circle.exp_zero, h₀, sub_zero, smul_zero, norm_eq_abs] at h
  obtain ⟨δ, hδ, hc⟩ := Metric.eventually_nhds_iff.mp h
  have ht : Tendsto (fun k : ℕ ↦ R / k) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  filter_upwards [ht.eventually (gt_mem_nhds hδ), eventually_gt_atTop 0] with k hk hk'
  intro t th
  have hl := (le_abs_self _).trans (hc (by simpa [Real.dist_eq] using th.trans_lt hk))
  have hp : (0 : ℝ) < k := by positivity
  refine (mul_le_mul_of_nonneg_left (hl.trans
    (mul_le_mul_of_nonneg_left th (by positivity))) hp.le).trans_lt ?_
  rw [show (k : ℝ) * (ε / 2 / R * (R / k)) = ε / 2 by field_simp]
  exact half_lt_self hε

/-- A simultaneous rotation preserving the total phase. -/
abbrev Rotation (k : ℕ) := {t : Fin k → Circle // ∏ i, t i = 1}

/-- A single twist and a finite family of placements of its two ends.
For every initial condition some placement has small cost at both ends
and changes the additive test by at least one. -/
structure PhaseCover (a g : C(Circle, ℝ)) (k : ℕ) (ε : ℝ) where
  twist : Rotation k
  placements : Finset (Rotation k)
  covers : ∀ x : Fin k → Circle, ∃ t ∈ placements,
    ∑ i, a (x i * t.val i) < ε ∧
    ∑ i, a (x i * t.val i * twist.val i) < ε ∧
    1 < ∑ i, (g (x i * t.val i * twist.val i) - g (x i * t.val i))

theorem PhaseCover.nonempty (P : PhaseCover a g k ε) : P.placements.Nonempty :=
  let ⟨t, ht, _⟩ := P.covers 1
  ⟨t, ht⟩

/-- The two uniform lifts of the constrained product have angles of
absolute value at most `3π/k`. Compactness then gives a finite cover. -/
theorem exists_phaseCover (hk : 0 < k)
    (ha : ∀ t : ℝ, |t| ≤ 3 * π / k → k * a (Circle.exp t) < ε)
    (hg : ∀ t : ℝ, |t| ≤ 3 * π / k → g (Circle.exp t) = t) :
    Nonempty (PhaseCover a g k ε) := by
  have hp : (0 : ℝ) < k := by positivity
  let u : Rotation k := ⟨fun _ ↦ Circle.exp (2 * π / k), by
    rw [prod_const, card_univ, Fintype.card_fin, ← Circle.exp_natCast_mul,
      mul_div_cancel₀ _ hp.ne', Circle.exp_two_pi]⟩
  let D (t : Rotation k) := {x : Fin k → Circle |
    ∑ i, a (x i * t.val i) < ε ∧
    ∑ i, a (x i * t.val i * u.val i) < ε ∧
    1 < ∑ i, (g (x i * t.val i * u.val i) - g (x i * t.val i))}
  have ho (t) : IsOpen (D t) := by
    unfold D
    rw [Set.ofPred_and, Set.ofPred_and]
    refine IsOpen.inter (isOpen_lt ?_ continuous_const)
      (IsOpen.inter (isOpen_lt ?_ continuous_const) (isOpen_lt continuous_const ?_)) <;>
      refine continuous_finsetSum _ fun i _ ↦ ?_
    · exact a.continuous.comp ((continuous_apply i).mul continuous_const)
    · exact a.continuous.comp (((continuous_apply i).mul continuous_const).mul continuous_const)
    · exact (g.continuous.comp (((continuous_apply i).mul continuous_const).mul
        continuous_const)).sub (g.continuous.comp ((continuous_apply i).mul continuous_const))
  have hc : Set.univ ⊆ ⋃ t, D t := by
    intro x _
    let φ := (↑(∏ i, x i) : ℂ).arg
    have hφ : |φ| ≤ π := Complex.abs_arg_le_pi _
    have h₁ : |φ / k| ≤ 3 * π / k := by
      rw [abs_div, abs_of_pos hp]
      exact div_le_div_of_nonneg_right (by linarith [pi_pos]) hp.le
    have h₂ : |(φ + 2 * π) / k| ≤ 3 * π / k := by
      rw [abs_div, abs_of_pos hp]
      apply div_le_div_of_nonneg_right _ hp.le
      exact (abs_add_le _ _).trans (by rw [abs_of_pos (by positivity : 0 < 2 * π)]; linarith)
    let t : Rotation k := ⟨fun i ↦ Circle.exp (φ / k) / x i, by
      rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, ← Circle.exp_natCast_mul,
        mul_div_cancel₀ _ hp.ne', Circle.exp_arg, div_self']⟩
    refine Set.mem_iUnion.mpr ⟨t, ?_⟩
    dsimp only [D, Set.mem_ofPred_eq]
    simp only [t, mul_div_cancel, u, ← Circle.exp_add, ← add_div, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, hg _ h₁, hg _ h₂]
    refine ⟨ha _ h₁, ha _ h₂, ?_⟩
    rw [← sub_div, add_sub_cancel_left, mul_div_cancel₀ _ hp.ne']
    linarith only [pi_gt_three]
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover D ho hc
  refine ⟨⟨u, T, fun x ↦ ?_⟩⟩
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hT (Set.mem_univ x))
  obtain ⟨hm, ht⟩ := Set.mem_iUnion.mp ht
  exact ⟨t, hm, ht⟩

theorem PhaseBounds.prod (h : PhaseBounds a w β B) (x : Fin k → Circle) :
    exp (β * -(∑ i, a (x i))) ≤ ∏ i, w (x i) ∧
      (∏ i, w (x i)) ≤ B ^ k * exp (β * -(∑ i, a (x i))) := by
  simp only [← sum_neg_distrib, mul_sum, exp_sum]
  refine ⟨prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le) (fun _ _ ↦ (h.bounds _).1), ?_⟩
  exact (prod_le_prod₀ (fun _ _ ↦ (h.pos _).le) (fun _ _ ↦ (h.bounds _).2)).trans_eq
    (by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin])

theorem PhaseBounds.compare (h : PhaseBounds a w β B) (x y : Fin k → Circle)
    (hy : ∑ i, a (y i) ≤ ε) :
    (∏ i, w (x i)) * exp (β * ∑ i, a (x i)) ≤ B ^ k * exp (β * ε) * ∏ i, w (y i) := by
  have hb := zero_le_one.trans h.one_le
  refine (mul_le_mul_of_nonneg_right (h.prod x).2 (exp_pos _).le).trans ?_
  rw [mul_assoc, ← exp_add, ← mul_add, neg_add_cancel, mul_zero, exp_zero, mul_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.prod y).1 (by positivity))
  rw [mul_assoc, ← exp_add, ← mul_add]
  exact le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr
    (mul_nonneg h.coupling (by linarith only [hy])))

end AngleModel

open AngleModel HeatBath

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {r : V}
  {a g : C(Circle, ℝ)} {w : Circle → ℝ} {β B ε : ℝ} {k : ℕ}
  (Λ : Lattice V E) (Q : V → Circle)

/-- The weight associated to the local comparison, with an arbitrary
fixed phase at each vertex. -/
def AngleModel.PhaseBounds.density (h : PhaseBounds a w β B) : Weight E Circle :=
  Λ.phaseWeight Q w h.continuous h.pos

namespace Lattice

/-- An additive phase observable. -/
def phaseTest (g : C(Circle, ℝ)) : C(E → Circle, ℝ) :=
  ⟨fun x ↦ ∑ v, g (Λ.phaseField Q x v),
    continuous_finsetSum _ fun v _ ↦ g.continuous.comp (Λ.continuous_phaseField Q v)⟩

theorem phaseTest_mem (g : C(Circle, ℝ)) :
    Λ.phaseTest Q g ∈ Landscape.fiberTests (Λ.phaseField Q) := by
  intro x y he
  simp only [phaseTest, ContinuousMap.coe_mk, he]

/-- The exponential moment that cancels the cost on `k` selected vertices. -/
def phasePenalty (a : C(Circle, ℝ)) (β : ℝ) (e : Fin k ↪ V) : C(E → Circle, ℝ) :=
  ⟨fun x ↦ exp (β * ∑ i, a (Λ.phaseField Q x (e i))),
    (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
      a.continuous.comp (Λ.continuous_phaseField Q (e i)))).rexp⟩

omit [Fintype V] in
theorem phaseField_mul (x y : E → Circle) (v : V) :
    Λ.phaseField Q (x * y) v = Λ.phaseField Q x v * Λ.circleDivergence v y := by
  simp [phaseField, mul_assoc]

/-- A rotation on selected vertices, represented by a translation in link space. -/
def LiftsRotation (e : Fin k ↪ V) (t : Rotation k) (y : E → Circle) : Prop :=
  (∀ i, Λ.circleDivergence (e i) y = t.val i) ∧
  ∀ v ∉ Set.range e, Λ.circleDivergence v y = 1

variable {Λ}

omit [Fintype V] in
theorem exists_lift_rotation [Finite V] (p : ∀ v, Λ.Path v r) (e : Fin k ↪ V) (t : Rotation k) :
    ∃ y, Λ.LiftsRotation e t y := by
  let := Fintype.ofFinite V
  let q (v : V) := ∏ i, if v = e i then t.val i else 1
  have hq : ∏ v, q v = 1 := by
    unfold q
    rw [prod_comm]
    simpa using t.property
  obtain ⟨y, hy⟩ := exists_circleDivergence p hq
  refine ⟨y, fun i ↦ ?_, fun v hv ↦ ?_⟩
  · rw [hy]
    simp [q, e.injective.eq_iff]
  · rw [hy]
    exact prod_eq_one fun i _ ↦ ite_eq_right (fun h ↦ hv ⟨i, h.symm⟩)

variable {Q} {e : Fin k ↪ V} {t : Rotation k} {y : E → Circle}

omit [Fintype V] in
theorem LiftsRotation.field (h : Λ.LiftsRotation e t y) (Q : V → Circle)
    (x : E → Circle) (i : Fin k) :
    Λ.phaseField Q (x * y) (e i) = Λ.phaseField Q x (e i) * t.val i := by
  rw [phaseField_mul, h.1]

theorem LiftsRotation.test (h : Λ.LiftsRotation e t y) (Q : V → Circle)
    (x : E → Circle) (g : C(Circle, ℝ)) :
    Λ.phaseTest Q g (x * y) - Λ.phaseTest Q g x =
      ∑ i, (g (Λ.phaseField Q x (e i) * t.val i) - g (Λ.phaseField Q x (e i))) := by
  have hl {v} (hv : v ∉ univ.map e) :
      Λ.phaseField Q (x * y) v = Λ.phaseField Q x v := by
    rw [phaseField_mul, h.2 v (by simpa using hv), mul_one]
  simp only [phaseTest, ContinuousMap.coe_mk, ← sum_sub_distrib]
  rw [← sum_subset (subset_univ (univ.map e)) (fun v _ hv ↦ by rw [hl hv, sub_self]), sum_map]
  exact sum_congr rfl fun i _ ↦ by rw [h.field]

theorem LiftsRotation.compare (h : Λ.LiftsRotation e t y)
    (hw : PhaseBounds a w β B) (Q : V → Circle) (x : E → Circle)
    (hy : ∑ i, a (Λ.phaseField Q (x * y) (e i)) ≤ ε) :
    (hw.density Λ Q).val x * Λ.phasePenalty Q a β e x ≤
      B ^ k * exp (β * ε) * (hw.density Λ Q).val (x * y) := by
  let R (z : E → Circle) (v : V) := w (Λ.phaseField Q z v)
  have hr : ∏ v ∈ (univ.map e)ᶜ, R (x * y) v = ∏ v ∈ (univ.map e)ᶜ, R x v := by
    refine prod_congr rfl fun v hv ↦ ?_
    unfold R
    rw [phaseField_mul, h.2 v (by simpa using (mem_compl.mp hv)), mul_one]
  change (∏ v, R x v) * _ ≤ _ * ∏ v, R (x * y) v
  rw [← prod_mul_prod_compl (univ.map e) (R x),
    ← prod_mul_prod_compl (univ.map e) (R (x * y)), hr, mul_right_comm, ← mul_assoc,
    prod_map, prod_map]
  exact mul_le_mul_of_nonneg_right
    (hw.compare (fun i ↦ Λ.phaseField Q x (e i)) _ hy) (prod_nonneg fun _ _ ↦ (hw.pos _).le)

theorem compatible_of_disjoint (Q : V → Circle) (hw : PhaseBounds a w β B)
    (g : C(Circle, ℝ)) {s t : E → Circle}
    (hd : ∀ v, Λ.circleDivergence v s = 1 ∨ Λ.circleDivergence v t = 1) :
    (hw.density Λ Q).Compatible (Λ.phaseTest Q g) s t := by
  intro x
  constructor
  · simp only [PhaseBounds.density, phaseWeight, ContinuousMap.coe_mk, ← prod_mul_distrib]
    refine prod_congr rfl fun v _ ↦ ?_
    rcases hd v with hs | ht
    · simp only [phaseField_mul, hs, mul_one]
      exact mul_comm _ _
    · simp only [phaseField_mul, ht, mul_one]
  · simp only [phaseTest, ContinuousMap.coe_mk, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ ↦ ?_
    rcases hd v with hs | ht
    · simp only [phaseField_mul, hs, mul_one]
    · simp only [phaseField_mul, ht, mul_one, sub_self]

end Lattice

namespace AngleModel.PhaseCover

variable (P : PhaseCover a g k ε) (ν : Measure Circle) [ν.IsHaarMeasure]
  [IsProbabilityMeasure ν] {Λ}

/-- The comparison cost is a constant times `exp (β ε)`, independently
of the underlying graph and the background. -/
def price (B β : ℝ) : ℝ := B ^ k * exp (β * ε) * #P.placements

theorem price_pos (hb : 1 ≤ B) : 0 < P.price B β :=
  mul_pos (mul_pos (pow_pos (zero_lt_one.trans_le hb) _) (exp_pos _))
    (Nat.cast_pos.mpr (card_pos.mpr P.nonempty))

omit [ν.IsHaarMeasure] in
private theorem mass_eq_mean (W : Weight E Circle) (F : C(E → Circle, ℝ)) :
    W.mass (fun _ ↦ ν) F = mean (fun _ ↦ ν) (W.val * F) := rfl

theorem phasePenalty_le (p : ∀ v, Λ.Path v r)
    (hw : PhaseBounds a w β B) (e : Fin k ↪ V) :
    (hw.density Λ Q).mass (fun _ ↦ ν) (Λ.phasePenalty Q a β e) ≤
      P.price B β * (hw.density Λ Q).mass (fun _ ↦ ν) 1 := by
  let W := hw.density Λ Q
  choose y hy using Λ.exists_lift_rotation p e
  rw [mass_eq_mean, mass_eq_mean, mul_one, price]
  have hb := zero_le_one.trans hw.one_le
  refine mean_le_of_translations ν P.placements y (K := B ^ k * exp (β * ε))
    (g := W.val) (by positivity) (fun z ↦ (W.pos z).le) ?_
  intro x
  obtain ⟨t, ht, ha, _⟩ := P.covers (fun i ↦ Λ.phaseField Q x (e i))
  exact ⟨t, ht, (hy t).compare hw Q x (ε := ε) (by simp_rw [(hy t).field]; exact ha.le)⟩

theorem displacement_ge (p : ∀ v, Λ.Path v r)
    (hw : PhaseBounds a w β B) {e : Fin k ↪ V} {z : E → Circle}
    (hz : Λ.LiftsRotation e P.twist z) :
    (hw.density Λ Q).mass (fun _ ↦ ν) 1 ≤
      P.price B β * mean (fun _ ↦ ν) ((hw.density Λ Q).displacement (Λ.phaseTest Q g) z) := by
  let W := hw.density Λ Q
  let F := Λ.phaseTest Q g
  choose y hy using Λ.exists_lift_rotation p e
  rw [mass_eq_mean, mul_one, price]
  have hb := zero_le_one.trans hw.one_le
  refine mean_le_of_translations ν P.placements y (K := B ^ k * exp (β * ε))
    (f := W.val) (by positivity) (W.displacement_nonneg F z) ?_
  intro x
  obtain ⟨t, ht, ha, ha', hg⟩ := P.covers (fun i ↦ Λ.phaseField Q x (e i))
  have h₁ := (hy t).compare hw Q x (ε := ε) (by simp_rw [(hy t).field]; exact ha.le)
  let u : Rotation k := ⟨t.val * P.twist.val, by simp [prod_mul_distrib, t.property,
    P.twist.property]⟩
  have hu : Λ.LiftsRotation e u (y t * z) := by
    constructor
    · intro i
      rw [map_mul, (hy t).1, hz.1]
      rfl
    · intro v hv
      rw [map_mul, (hy t).2 v hv, hz.2 v hv, mul_one]
  have h₂ := hu.compare hw Q x (ε := ε) (by
    simp_rw [← mul_assoc, hz.field, (hy t).field]
    exact ha'.le)
  rw [← mul_assoc x] at h₂
  have h₀ : 1 ≤ Λ.phasePenalty Q a β e x := one_le_exp_iff.mpr
    (mul_nonneg hw.coupling (sum_nonneg fun _ _ ↦ hw.nonneg _))
  have hc : 1 < F (x * y t * z) - F (x * y t) := by
    unfold F
    rw [hz.test]
    simp_rw [(hy t).field]
    exact hg
  refine ⟨t, ht, ?_⟩
  change W.val x ≤ B ^ k * exp (β * ε) *
    (min (W.val (x * y t)) (W.val (x * y t * z)) * (F (x * y t * z) - F (x * y t)) ^ 2)
  rw [← mul_assoc, mul_min_of_nonneg _ _ (by positivity)]
  exact ((le_mul_of_one_le_right (W.pos x).le h₀).trans (le_min h₁ h₂)).trans
    (le_mul_of_one_le_right (le_min (by have := W.pos (x * y t); positivity)
      (by have := W.pos (x * y t * z); positivity)) (one_le_pow₀ hc.le))

variable [DecidableEq E]

/-- Winding variance is extensive up to an arbitrarily small exponential
loss when covers exist with arbitrarily small `ε`. -/
theorem phaseTest_variance (p : ∀ v, Λ.Path v r) (hw : PhaseBounds a w β B)
    (hk : 0 < k) (hn : k ≤ Fintype.card V) :
    Fintype.card V * (hw.density Λ Q).mass (fun _ ↦ ν) 1 ≤
      8 * k * P.price B β * (hw.density Λ Q).energy (fun _ ↦ ν) univ (Λ.phaseTest Q g) := by
  let W := hw.density Λ Q
  let F := Λ.phaseTest Q g
  let μ := fun _ : E ↦ ν
  let n := Fintype.card V / k
  have h₀ : 0 < n := Nat.div_pos hn hk
  have hs : Fintype.card (Fin n × Fin k) ≤ Fintype.card V := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.div_mul_le_self _ _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hs
  let b (j : Fin n) : Fin k ↪ V :=
    ⟨fun i ↦ e (j, i), fun _ _ h ↦ congrArg Prod.snd (e.injective h)⟩
  choose z hz using fun i ↦ Λ.exists_lift_rotation p (b i) P.twist
  have hc (i : Fin n) (_ : i ∈ univ) (j : Fin n) (_ : j ∈ univ) (hij : i ≠ j) :
      W.Compatible F (z i) (z j) := by
    refine Lattice.compatible_of_disjoint Q hw g fun v ↦ ?_
    by_cases hv : v ∈ Set.range (b i)
    · obtain ⟨s, rfl⟩ := hv
      refine Or.inr ((hz j).2 _ ?_)
      rintro ⟨t, ht⟩
      exact hij (congrArg Prod.fst (e.injective ht.symm))
    exact Or.inl ((hz i).2 _ hv)
  have hu := Weight.sum_displacement_le ν univ z hc
  have hl := sum_le_sum (s := univ) fun i _ ↦ P.displacement_ge Q ν p hw (hz i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at hl
  have hcard : (Fintype.card V : ℝ) ≤ 2 * k * n := by
    have h₁ := Nat.mod_add_div (Fintype.card V) k
    have h₂ := Nat.mod_lt (Fintype.card V) hk
    have h₃ : k ≤ k * n := Nat.le_mul_of_pos_right _ h₀
    exact_mod_cast (by unfold n at *; nlinarith : Fintype.card V ≤ 2 * k * n)
  have hp := P.price_pos (β := β) hw.one_le
  calc
    _ ≤ 2 * k * n * W.mass μ 1 :=
      mul_le_mul_of_nonneg_right hcard (W.mass_one_pos μ).le
    _ = 2 * k * ((n : ℝ) * W.mass μ 1) := by ring
    _ ≤ 2 * k * (P.price B β * (4 * W.energy μ univ F)) :=
      mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left hu hp.le)) (by positivity)
    _ = 8 * k * P.price B β * W.energy μ univ F := by ring

end AngleModel.PhaseCover

/-- A smooth winding test. Its pair sum is fixed by the product below
the jump threshold `j`. Its opposing angular derivatives cancel below
the continuous threshold `d`. The constant `C` controls both squares.
The product lift `F` need not be continuous or use the same branch as
the one-site test. Only its values on low-cost products are used. -/
structure AngleModel.SlipTest (a g h : C(Circle, ℝ)) (j d C : ℝ)
    (F : Circle → ℝ := fun z ↦ (z : ℂ).arg) : Prop where
  jump : ∀ p q, a p + a q < j → g p + g q = F (p * q)
  derivative : ∀ p q, HasDerivAt
    (fun t ↦ g (Circle.exp t * p) + g (Circle.exp (-t) * q)) (h p - h q) 0
  flat : ∀ p q, a p + a q < d → h p = h q
  jump_sq : ∀ p q s t, (g p + g q - (g s + g t)) ^ 2 ≤ C
  derivative_sq : ∀ p q, (h p - h q) ^ 2 ≤ C

variable {h : C(Circle, ℝ)} {j d C : ℝ} {Λ} [DecidableEq E] {F : Circle → ℝ}

namespace Lattice

/-- The link derivatives of an additive test in terms of its one-phase derivative. -/
def phaseGradient (Λ : Lattice V E) (Q : V → Circle) (h : C(Circle, ℝ)) (e : E) :
    C(E → Circle, ℝ) :=
  ⟨fun x ↦ h (Λ.phaseField Q x (Λ.src e)) - h (Λ.phaseField Q x (Λ.dst e)),
    (h.continuous.comp (Λ.continuous_phaseField Q _)).sub
      (h.continuous.comp (Λ.continuous_phaseField Q _))⟩

private theorem phaseTest_loop (g : C(Circle, ℝ)) {e : E} (he : Λ.src e = Λ.dst e)
    (x : E → Circle) (t : Circle) :
    Λ.phaseTest Q g (x * Pi.mulSingle e t) = Λ.phaseTest Q g x := by
  apply sum_congr rfl
  intro v _
  simp [phaseField_mul, circleDivergence_mulSingle, he]

private theorem phaseTest_pair (g : C(Circle, ℝ)) {e : E} (he : Λ.src e ≠ Λ.dst e)
    (x : E → Circle) (t : Circle) :
    let p := Λ.phaseField Q x (Λ.src e)
    let q := Λ.phaseField Q x (Λ.dst e)
    Λ.phaseTest Q g (x * Pi.mulSingle e t) =
      g (t * p) + g (t⁻¹ * q) + (Λ.phaseTest Q g x - (g p + g q)) := by
  let u (v) := g (Λ.phaseField Q (x * Pi.mulSingle e t) v) - g (Λ.phaseField Q x v)
  have hh : ∑ v, u v = u (Λ.src e) + u (Λ.dst e) := by
    rw [← sum_subset (subset_univ {Λ.src e, Λ.dst e})]
    · rw [sum_pair he]
    intro v _ hv
    simp only [mem_insert, mem_singleton, not_or] at hv
    simp [u, phaseField_mul, circleDivergence_mulSingle, Ne.symm hv.1, Ne.symm hv.2]
  have hu : Λ.phaseTest Q g (x * Pi.mulSingle e t) - Λ.phaseTest Q g x =
      u (Λ.src e) + u (Λ.dst e) := by
    rw [← hh]
    simp only [u, phaseTest, ContinuousMap.coe_mk, sum_sub_distrib]
  simp only [u, phaseField_mul, circleDivergence_mulSingle, he, Ne.symm he, ↓reduceIte,
    div_one, one_div, mul_comm _ t, mul_comm _ t⁻¹] at hu
  dsimp only
  linarith only [hu]

theorem phaseTest_gradient (ht : SlipTest a g h j d C F) :
    HasAngularGradient (Λ.phaseTest Q g) (Λ.phaseGradient Q h) := by
  intro e x
  have he (t : Circle) : Function.update x e (t * x e) = x * Pi.mulSingle e t := by
    funext i
    by_cases hi : i = e <;> simp [hi, mul_comm]
  simp_rw [he]
  by_cases hl : Λ.src e = Λ.dst e
  · simp only [phaseTest_loop Q _ hl, phaseGradient, ContinuousMap.coe_mk, hl, sub_self]
    exact hasDerivAt_const _ _
  simp_rw [phaseTest_pair Q _ hl, ← Circle.exp_neg]
  exact (ht.derivative _ _).add_const _

end Lattice

namespace AngleModel.PhaseCover

variable (P : PhaseCover a g k ε) (ν : Measure Circle)
  [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

omit [DecidableEq E] in
private theorem pair_penalty (p : ∀ v, Λ.Path v r) (hw : PhaseBounds a w β B)
    (hk : 2 ≤ k) (hn : k ≤ Fintype.card V) {u v : V} (hne : u ≠ v) :
    ∃ e : Fin k ↪ V, (hw.density Λ Q).mass (fun _ ↦ ν) (Λ.phasePenalty Q a β e) ≤
        P.price B β * (hw.density Λ Q).mass (fun _ ↦ ν) 1 ∧
      ∀ x, exp (β * (a (Λ.phaseField Q x u) + a (Λ.phaseField Q x v))) ≤
        Λ.phasePenalty Q a β e x := by
  obtain ⟨s, hs, hc⟩ := exists_superset_card_eq
    (s := {u, v}) (by simpa [hne] using hk) hn
  let e : Fin k ↪ V := ⟨fun i ↦ ((equivFinOfCardEq hc).symm i).val,
    fun _ _ h ↦ (equivFinOfCardEq hc).symm.injective (Subtype.ext h)⟩
  have he : univ.map e = s := by
    ext z
    constructor
    · intro h
      obtain ⟨i, _, rfl⟩ := mem_map.mp h
      exact ((equivFinOfCardEq hc).symm i).property
    · intro h
      exact mem_map.mpr ⟨equivFinOfCardEq hc ⟨z, h⟩, mem_univ _,
        congrArg Subtype.val ((equivFinOfCardEq hc).symm_apply_apply ⟨z, h⟩)⟩
  refine ⟨e, P.phasePenalty_le Q ν p hw e, fun x ↦ ?_⟩
  have hl := sum_le_sum_of_subset_of_nonneg (f := fun z ↦ a (Λ.phaseField Q x z)) hs
    (fun _ _ _ ↦ hw.nonneg _)
  rw [sum_pair hne, ← he, sum_map] at hl
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl hw.coupling)

private theorem penalize {t L A : ℝ} (hβ : 0 ≤ β) (ht : t ≤ L)
    (hc : 0 ≤ C) (ha : exp (β * L) ≤ A) :
    C ≤ C * exp (-(β * t)) * A := by
  rw [mul_assoc]
  refine le_mul_of_one_le_right hc (le_trans ?_ (mul_le_mul_of_nonneg_left ha (exp_pos _).le))
  rw [← exp_add, ← mul_neg, ← mul_add, one_le_exp_iff]
  exact mul_nonneg hβ (by linarith)

theorem link_energy (p : ∀ v, Λ.Path v r) (hw : PhaseBounds a w β B)
    (ht : SlipTest a g h j d C F) (hc : 0 ≤ C)
    (hk : 2 ≤ k) (hn : k ≤ Fintype.card V) (e : E) :
    (hw.density Λ Q).energy (fun _ ↦ ν) {e} (Λ.phaseTest Q g) ≤
      C * exp (-(β * j)) * (P.price B β * (hw.density Λ Q).mass (fun _ ↦ ν) 1) := by
  let W := hw.density Λ Q
  let μ : E → Measure Circle := fun _ ↦ ν
  have hp := P.price_pos (β := β) hw.one_le
  have hz := W.mass_one_pos μ
  have he {x y : E → Circle} (hxy : AgreeOff {e} x y) :
      ∃ t, y = x * Pi.mulSingle e t := by
    refine ⟨y e / x e, ?_⟩
    funext i
    by_cases hi : i = e
    · simp [hi]
    · simp [hi, hxy i (by simp [hi])]
  by_cases hl : Λ.src e = Λ.dst e
  · refine (W.energy_le_of_endpoints μ (g := 0) ?_).trans ?_
    · intro x y hxy
      obtain ⟨t, rfl⟩ := he hxy
      simp [Lattice.phaseTest_loop Q _ hl]
    rw [map_zero]
    exact mul_nonneg (by positivity) (mul_nonneg hp.le hz.le)
  obtain ⟨b, hb, hcost⟩ := P.pair_penalty Q ν p hw hk hn hl
  let A := C * exp (-(β * j))
  let D := Λ.phasePenalty Q a β b
  refine (W.energy_le_of_endpoints μ (g := A • D) ?_).trans ?_
  · intro x y hxy
    obtain ⟨t, rfl⟩ := he hxy
    let y := x * Pi.mulSingle e t
    let u := Λ.phaseField Q x (Λ.src e)
    let v := Λ.phaseField Q x (Λ.dst e)
    have hf : t * u = Λ.phaseField Q y (Λ.src e) := by
      simp [y, u, Lattice.phaseField_mul, Lattice.circleDivergence_mulSingle, Ne.symm hl,
        mul_comm]
    have hf' : t⁻¹ * v = Λ.phaseField Q y (Λ.dst e) := by
      simp [y, v, Lattice.phaseField_mul, Lattice.circleDivergence_mulSingle, hl, mul_comm]
    have hd (z) : 0 ≤ A * D z := mul_nonneg (by unfold A; positivity) (exp_pos _).le
    rw [Lattice.phaseTest_pair Q _ hl]
    change (_ - (g (t * u) + g (t⁻¹ * v) + (_ - (g u + g v)))) ^ 2 ≤ A * D x + A * D y
    rw [show Λ.phaseTest Q g x - (g (t * u) + g (t⁻¹ * v) +
      (Λ.phaseTest Q g x - (g u + g v))) = g u + g v - (g (t * u) + g (t⁻¹ * v)) by ring]
    by_cases H' : j ≤ a u + a v
    · exact (ht.jump_sq _ _ _ _).trans
        (le_add_of_le_of_nonneg (penalize hw.coupling H' hc (hcost x)) (hd y))
    by_cases H : j ≤ a (t * u) + a (t⁻¹ * v)
    · rw [hf, hf'] at H
      exact (ht.jump_sq _ _ _ _).trans
        (le_add_of_nonneg_of_le (hd x) (penalize hw.coupling H hc (hcost y)))
    rw [ht.jump _ _ (lt_of_not_ge H'), ht.jump _ _ (lt_of_not_ge H),
      mul_mul_mul_comm, mul_inv_cancel, one_mul, sub_self, zero_pow (by decide)]
    exact add_nonneg (hd x) (hd y)
  rw [map_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hb (by unfold A; positivity)

omit [DecidableEq E] in
theorem link_gradient (p : ∀ v, Λ.Path v r) (hw : PhaseBounds a w β B)
    (ht : SlipTest a g h j d C F) (hc : 0 ≤ C)
    (hk : 2 ≤ k) (hn : k ≤ Fintype.card V) (e : E) :
    (hw.density Λ Q).sq (fun _ ↦ ν) (Λ.phaseGradient Q h e) ≤
      C * exp (-(β * d)) * (P.price B β * (hw.density Λ Q).mass (fun _ ↦ ν) 1) := by
  let W := hw.density Λ Q
  let μ : E → Measure Circle := fun _ ↦ ν
  have hp := P.price_pos (β := β) hw.one_le
  have hz := W.mass_one_pos μ
  by_cases hl : Λ.src e = Λ.dst e
  · have he : Λ.phaseGradient Q h e = 0 := by
      ext x
      simp [Lattice.phaseGradient, hl]
    rw [he, Weight.sq_zero]
    exact mul_nonneg (by positivity) (mul_nonneg hp.le hz.le)
  obtain ⟨b, hb, hcost⟩ := P.pair_penalty Q ν p hw hk hn hl
  let A := C * exp (-(β * d))
  have ha : 0 ≤ A := by unfold A; positivity
  have hs : Λ.phaseGradient Q h e ^ 2 ≤ A • Λ.phasePenalty Q a β b := by
    intro x
    let u := Λ.phaseField Q x (Λ.src e)
    let v := Λ.phaseField Q x (Λ.dst e)
    change (h u - h v) ^ 2 ≤ A * Λ.phasePenalty Q a β b x
    rcases lt_or_ge (a u + a v) d with h' | h'
    · rw [ht.flat _ _ h', sub_self, zero_pow (by decide)]
      exact mul_nonneg ha (exp_pos _).le
    exact (ht.derivative_sq u v).trans (penalize hw.coupling h' hc (hcost x))
  refine (W.mass_mono μ hs).trans ?_
  rw [map_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hb ha

/-- Constant independent of volume, background, graph and coupling. -/
def prefactor (B C : ℝ) : ℝ := 8 * k * C * (B ^ k * #P.placements) ^ 2

theorem prefactor_pos (hk : 0 < k) (hb : 1 ≤ B) (hc : 0 < C) :
    0 < P.prefactor B C := by
  have := zero_lt_one.trans_le hb
  have := card_pos.mpr P.nonempty
  unfold prefactor
  positivity

private theorem rate (p : ∀ v, Λ.Path v r) (hw : PhaseBounds a w β B)
    (hk : 2 ≤ k) (hn : k ≤ Fintype.card V) (hc : 0 ≤ C) {δ D : ℝ} {J : E → ℝ}
    (hδ : δ * (hw.density Λ Q).energy (fun _ ↦ ν) univ (Λ.phaseTest Q g) ≤ ∑ e, J e)
    (hJ : ∀ e, J e ≤ C * exp (-(β * D)) *
      (P.price B β * (hw.density Λ Q).mass (fun _ ↦ ν) 1)) :
    δ ≤ P.prefactor B C * (Fintype.card E / (Fintype.card V : ℝ)) *
      exp (β * (2 * ε - D)) := by
  have hn' : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp := P.price_pos (β := β) hw.one_le
  let W := hw.density Λ Q
  let Z := W.mass (fun _ ↦ ν) 1
  have hz : 0 < Z := W.mass_one_pos _
  have hv := P.phaseTest_variance Q ν p hw (by omega) hn
  have hu := hδ.trans (sum_le_sum (s := univ) fun e _ ↦ hJ e)
  rw [sum_const, card_univ, nsmul_eq_mul] at hu
  rcases le_total δ 0 with h | h
  · exact h.trans (by unfold prefactor; positivity)
  apply le_of_mul_le_mul_right _ (mul_pos hn' hz)
  refine (mul_le_mul_of_nonneg_left hv h).trans ?_
  rw [mul_left_comm δ]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq ?_
  change 8 * k * P.price B β * (Fintype.card E * (C * exp (-(β * D)) *
    (P.price B β * Z))) = _
  rw [mul_sub, exp_sub, show β * (2 * ε) = β * ε + β * ε by ring, exp_add, exp_neg]
  unfold price prefactor
  field_simp

open Landscape

/-- All rate upper bounds from one winding test. There is no relation
required between volume and coupling. The only dependence on the graph
beyond the minimum number of vertices is through `|E|/|V|`. -/
theorem rates_upper (p : ∀ v, Λ.Path v r) (hw : PhaseBounds a w β B)
    (ht : SlipTest a g h j d C F) (hc : 0 ≤ C)
    (hk : 2 ≤ k) (hn : k ≤ Fintype.card V)
    {S : Set C(E → Circle, ℝ)} (hS : Λ.phaseTest Q g ∈ S)
    (hs : ∀ f ∈ S, ∀ c, ContinuousMap.const _ c + f ∈ S) :
    let W := hw.density Λ Q
    let R := P.prefactor B C * (Fintype.card E / (Fintype.card V : ℝ))
    W.gapL2 (fun _ ↦ ν) ≤ R * exp (β * (2 * ε - j)) ∧
    (∀ θ : ℝ, 0 ≤ θ → W.entropyRate (fun _ ↦ ν) univ θ ≤
      (1 + θ) * (R * exp (β * (2 * ε - j)))) ∧
    W.gradientGap ν S ≤ R * exp (β * (2 * ε - d)) ∧
    2 * W.gradientEntropyRate ν S ≤ R * exp (β * (2 * ε - d)) := by
  let W := hw.density Λ Q
  let μ : E → Measure Circle := fun _ ↦ ν
  obtain ⟨e, _⟩ := Lattice.exists_phase_edge p (hk.trans hn)
  have : Nonempty E := ⟨e⟩
  have : Nontrivial Circle := ⟨1, -1, by
    intro h
    have h' := congrArg (fun z : Circle ↦ (z : ℂ).re) h
    norm_num at h'⟩
  obtain ⟨K, hK, hW⟩ := Passes.tensorizes μ (depth_spec (-W.logVal) 1).1 (lt_add_one _)
  have hL : Law (-W.logVal) 1 0 W := fun x ↦ by
    simp [Weight.logVal, exp_log (W.pos x)]
  have hat := hW zero_le_one hL
  have hg := (hat.poincare (by positivity)).gapL2_spec_of_fullSupport.2.1
  have h' := (le_inv_mul_iff₀ hg.gap_pos).mp
    (Weight.poincare_of_isGappedOperator hg (Λ.phaseTest Q g))
  have hj := P.rate Q ν p hw hk hn hc h' (P.link_energy Q ν p hw ht hc hk hn)
  have hn' : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hv := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hn' (W.mass_one_pos μ))
    (P.phaseTest_variance Q ν p hw (by omega) hn))
      (mul_nonneg (by positivity) (P.price_pos hw.one_le).le)
  have hd := Lattice.phaseTest_gradient (Λ := Λ) Q ht
  have hG := W.gradientGap_spec ν hS hd hv
  have hl := P.rate Q ν p hw hk hn hc (hG.1 _ hS _ hd)
    (P.link_gradient Q ν p hw ht hc hk hn)
  exact ⟨hj, fun θ hθ ↦ ((hat.entropyRate_spec (by positivity) hθ).2.2.trans
    (mul_le_mul_of_nonneg_left hj (by positivity))), hl,
    (Weight.gradientEntropyRate_spec hs hG).2.trans hl⟩

end AngleModel.PhaseCover

end LGT
