/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AngularDepth
import LGTLean.Net.MixtureEntropy

/-!
# Continuous and coordinate communication heights

A continuous path through a strict sublevel can be replaced by coordinate
jumps. The reverse implication needs a hypothesis on the slices. In particular
the two depths can differ even for a connected spin space.

The definitions use connected subsets, so no differentiability of the action
is required. On products of circles the strict sublevels are locally path
connected. This interface belongs with product heat baths in QICLean once
the two communication relations are stable.

The proof of the gradient log-Sobolev bound places a product von Mises law
at each center. Its action lies above the true action up to arbitrarily
small uniform error. Overlaps along a sublevel compare the local means.
After integration, the depth remains as the only exponential cost.
The converse separates closed pieces by tests with continuous angular
derivatives. They can be chosen on a quotient with connected fibers.

For the classical compact-manifold result see Holley, Kusuoka and Stroock,
J. Funct. Anal. 83 (1989), (1.4) and Theorem 1.14, DOI 10.1016/0022-1236(89)90023-2.
Here the state space is a torus and the energy need only be continuous.
We compute exponential rates without estimating the polynomial prefactors.
-/

noncomputable section

open Finset

namespace LGT.HeatBath.Landscape

variable {E G : Type*} [TopologicalSpace G]
  {A B : C(E → G, ℝ)} {x y z : E → G} {a b D : ℝ}

/-- The two states lie on the same connected piece below `a`. -/
def ConnectedBelow (A : C(E → G, ℝ)) (a : ℝ) (x y : E → G) : Prop :=
  ∃ s : Set (E → G), IsPreconnected s ∧ x ∈ s ∧ y ∈ s ∧ ∀ u ∈ s, A u < a

theorem ConnectedBelow.refl (hx : A x < a) : ConnectedBelow A a x x :=
  ⟨{x}, isPreconnected_singleton, rfl, rfl, by rintro _ rfl; exact hx⟩

theorem ConnectedBelow.start (h : ConnectedBelow A a x y) : A x < a := by
  obtain ⟨_, _, hx, _, hp⟩ := h
  exact hp _ hx

theorem ConnectedBelow.finish (h : ConnectedBelow A a x y) : A y < a := by
  obtain ⟨_, _, _, hy, hp⟩ := h
  exact hp _ hy

theorem ConnectedBelow.symm (h : ConnectedBelow A a x y) : ConnectedBelow A a y x := by
  obtain ⟨s, hs, hx, hy, hp⟩ := h
  exact ⟨s, hs, hy, hx, hp⟩

theorem ConnectedBelow.trans (h : ConnectedBelow A a x y) (h' : ConnectedBelow A a y z) :
    ConnectedBelow A a x z := by
  obtain ⟨s, hs, hx, hy, hp⟩ := h
  obtain ⟨t, ht, hy', hz, hq⟩ := h'
  exact ⟨s ∪ t, IsPreconnected.union y hy hy' hs ht, .inl hx, .inr hz,
    fun u hu ↦ hu.elim (hp u) (hq u)⟩

theorem ConnectedBelow.of_curve {I : Type*} [TopologicalSpace I] {s : Set I} {p : I → E → G}
    {i j : I} (hs : IsPreconnected s) (hc : ContinuousOn p s)
    (h : ∀ t ∈ s, A (p t) < a) (hi : i ∈ s) (hj : j ∈ s) :
    ConnectedBelow A a (p i) (p j) := by
  refine ⟨p '' s, hs.image p hc, ⟨_, hi, rfl⟩, ⟨_, hj, rfl⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact h t ht

theorem ConnectedBelow.of_le (h : ConnectedBelow A a x y) (hab : ∀ u, A u < a → B u < b) :
    ConnectedBelow B b x y := by
  obtain ⟨s, hs, hx, hy, hp⟩ := h
  exact ⟨s, hs, hx, hy, fun u hu ↦ hab u (hp u hu)⟩

theorem ConnectedBelow.reach [Finite E] (h : ConnectedBelow A a x y) : Reach A a x y := by
  obtain ⟨_, hs, hx, hy, hp⟩ := h
  exact reach_of_preconnected hs hp hx hy

/-- Every state can be joined to `z` through connected sublevels with
excess at most `D`, allowing arbitrary positive slack. -/
def ContinuousPasses (A : C(E → G, ℝ)) (z : E → G) (D : ℝ) : Prop :=
  ∀ x a, A x + D < a → ConnectedBelow A a z x

theorem ContinuousPasses.nonneg (h : ContinuousPasses A z D) : 0 ≤ D := by
  by_contra! hn
  exact lt_irrefl _ (h z (A z) (by linarith)).start

theorem ContinuousPasses.passes [Finite E] (h : ContinuousPasses A z D) : Passes A z D :=
  fun x a ha ↦ (h x a ha).reach

/-- Activation energy for continuous motion in the state space. -/
def continuousDepth (A : C(E → G, ℝ)) (z : E → G) : ℝ := sInf {D | ContinuousPasses A z D}

section Compact

variable [CompactSpace G] [PreconnectedSpace G]

theorem continuousDepth_spec (A : C(E → G, ℝ)) (z : E → G) :
    IsLeast {D | ContinuousPasses A z D} (continuousDepth A z) := by
  have hn : {D | ContinuousPasses A z D}.Nonempty := by
    refine ⟨2 * ‖A‖, fun x a ha ↦ ⟨Set.univ, isPreconnected_univ, Set.mem_univ _,
      Set.mem_univ _, fun y _ ↦ ?_⟩⟩
    have h (u : E → G) : |A u| ≤ ‖A‖ := by
      simpa only [Real.norm_eq_abs] using A.norm_coe_le_norm u
    linarith only [(abs_le.mp (h x)).1, (abs_le.mp (h y)).2, ha]
  refine ⟨?_, fun _ h ↦ csInf_le ⟨0, fun _ h ↦ ContinuousPasses.nonneg h⟩ h⟩
  intro x a ha
  obtain ⟨D, hD, hd⟩ := exists_lt_of_csInf_lt hn
    (show continuousDepth A z < a - A x by linarith)
  exact hD x a (by linarith)

theorem le_continuousDepth_of_not_connectedBelow (h : ¬ConnectedBelow A a z x) :
    a - A x ≤ continuousDepth A z := by
  by_contra! hn
  exact h ((continuousDepth_spec A z).1 x a (by linarith))

/-- A coordinate jump can bypass an intermediate barrier. -/
theorem depth_le_continuousDepth [Finite E] (A : C(E → G, ℝ)) (z : E → G) :
    depth A z ≤ continuousDepth A z :=
  (depth_spec A z).2 (ContinuousPasses.passes (continuousDepth_spec A z).1)

/-- A uniform bound on the oscillation of a perturbation also bounds
the change of the continuous depth. -/
theorem continuousDepth_le_of_oscillation (h : ∀ x y, A x - A y ≤ B x - B y + D) :
    continuousDepth A z ≤ continuousDepth B z + D := by
  apply (continuousDepth_spec A z).2
  intro x a ha
  refine ((continuousDepth_spec B z).1 x (a - A x + B x - D)
    (by linarith)).of_le (fun y hy ↦ ?_)
  linarith only [h y x, hy]

end Compact

/-- First-harmonic slices allow every jump to be filled by continuous motion. -/
theorem FirstHarmonic.continuousDepth_eq [Finite E] [DecidableEq E]
    {A : C(E → Circle, ℝ)} (h : FirstHarmonic A) (z : E → Circle) :
    continuousDepth A z = depth A z :=
  le_antisymm ((continuousDepth_spec A z).2 (fun x a ha ↦
    h.preconnected ((depth_spec A z).1 x a ha))) (depth_le_continuousDepth A z)

section Circle

variable {A : C(E → Circle, ℝ)} {z : E → Circle}

private theorem circle_locallyConnected : LocallyConnectedSpace Circle :=
  (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap
    Circle.exp.continuous Circle.exp_surjective).isCoinducing.locallyConnectedSpace

theorem isOpen_connectedBelow (A : C(E → Circle, ℝ)) (a : ℝ) (z : E → Circle) :
    IsOpen {x | ConnectedBelow A a z x} := by
  let := circle_locallyConnected
  by_cases hz : A z < a
  · have he : {x | ConnectedBelow A a z x} = connectedComponentIn {y | A y < a} z := by
      ext x
      constructor
      · rintro ⟨s, hs, hsz, hsx, hp⟩
        exact hs.subset_connectedComponentIn hsz (fun y hy ↦ hp y hy) hsx
      · exact fun hx ↦ ⟨_, isPreconnected_connectedComponentIn, mem_connectedComponentIn hz,
          hx, fun _ hy ↦ connectedComponentIn_subset _ _ hy⟩
    rw [he]
    exact (isOpen_lt A.continuous continuous_const).connectedComponentIn
  · convert isOpen_empty (X := E → Circle) using 1
    exact Set.eq_empty_of_forall_notMem fun _ h ↦ hz h.start

theorem isOpen_not_connectedBelow (A : C(E → Circle, ℝ)) (a : ℝ) (z : E → Circle) :
    IsOpen {x | A x < a ∧ ¬ConnectedBelow A a z x} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  exact ⟨{y | ConnectedBelow A a x y}, fun y hy ↦ ⟨ConnectedBelow.finish hy,
    fun h ↦ hx.2 (h.trans (ConnectedBelow.symm hy))⟩,
    isOpen_connectedBelow A a x, ConnectedBelow.refl hx.1⟩

/-- It suffices to find a passage from each component minimum. -/
theorem continuousPasses_of_minima (hD : 0 ≤ D)
    (h : ∀ x a, A x < a → A x + D < a →
      (∀ y, ConnectedBelow A a x y → A x ≤ A y) → ConnectedBelow A a z x) :
    ContinuousPasses A z D := by
  intro x a ha
  by_contra hn
  obtain ⟨y, hy, hm⟩ := (isOpen_connectedBelow A a z).isClosed_compl.isCompact.exists_isMinOn
    ⟨x, hn⟩ A.continuous.continuousOn
  have hyx : A y ≤ A x := hm hn
  exact hy (h y a (by linarith only [hD, ha, hyx]) (by linarith only [ha, hyx])
    (fun w hw ↦ hm (fun hw' ↦ hy (ConnectedBelow.trans hw' hw.symm))))

end Circle

open Real MeasureTheory

section Wells

variable [Fintype E] {A : C(E → Circle, ℝ)} {x y z : E → Circle} {δ k β c : ℝ}

/-- The sum of independent cosine costs relative to an arbitrary center. -/
def cosineDistance (x : E → Circle) : C(E → Circle, ℝ) where
  toFun y := ∑ e, (1 - (↑((x e)⁻¹ * y e) : ℂ).re)
  continuous_toFun := by fun_prop

theorem cosineDistance_nonneg (x y : E → Circle) : 0 ≤ cosineDistance x y :=
  sum_nonneg fun _ _ ↦ sub_nonneg.mpr ((Complex.re_le_norm _).trans (Circle.norm_coe _).le)

@[simp] theorem cosineDistance_self (x : E → Circle) : cosineDistance x x = 0 := by
  simp only [cosineDistance, ContinuousMap.coe_mk, inv_mul_cancel, Circle.coe_one,
    Complex.one_re, sub_self, sum_const_zero]

@[simp] theorem cosineDistance_eq_zero : cosineDistance x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact cosineDistance_self x⟩
  funext e
  have h₁ (i : E) : 0 ≤ 1 - (↑((x i)⁻¹ * y i) : ℂ).re :=
    sub_nonneg.mpr ((Complex.re_le_norm _).trans (Circle.norm_coe _).le)
  have he := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ h₁ i)).mp h e (mem_univ _)
  let u := (x e)⁻¹ * y e
  have hu : (u : ℂ).re = 1 := (sub_eq_zero.mp he).symm
  have hn := Complex.sq_norm (u : ℂ)
  rw [Complex.normSq_apply, hu, Circle.norm_coe] at hn
  have ho : u = 1 := Circle.ext (by
    rw [Circle.coe_one]
    exact Complex.ext hu (show (u : ℂ).im = 0 by nlinarith))
  exact inv_mul_eq_one.mp ho

theorem cosineDistance_harmonic [DecidableEq E] (x : E → Circle) :
    FirstHarmonic (cosineDistance x) := by
  intro e y
  let v (i : E) := 1 - (↑((x i)⁻¹ * y i) : ℂ).re
  refine ⟨1 + ∑ i ∈ univ.erase e, v i, (↑((x e)⁻¹) : ℂ), fun t ↦ ?_⟩
  unfold cosineDistance
  rw [ContinuousMap.coe_mk, ← add_sum_erase _ _ (mem_univ e)]
  simp only [Function.update_self, Circle.coe_mul]
  rw [add_sub_right_comm]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  simp [v, Function.update_of_ne (mem_erase.mp hi).1]

/-- A single steepness works at all centers, even when the action has
no differentiability or specified modulus of continuity. -/
private theorem exists_steep (A : C(E → Circle, ℝ)) (hδ : 0 < δ) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ x y, A y ≤ A x + δ + k * cosineDistance x y := by
  let S := {p : (E → Circle) × (E → Circle) | A p.1 + δ ≤ A p.2}
  have hc : IsCompact S :=
    (isClosed_le ((A.continuous.comp continuous_fst).add continuous_const)
      (A.continuous.comp continuous_snd)).isCompact
  let f (p : (E → Circle) × (E → Circle)) := cosineDistance p.1 p.2
  have hf : Continuous f := by unfold f cosineDistance; simp only [ContinuousMap.coe_mk]; fun_prop
  by_cases hs : S.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn hs hf.continuousOn
    have hp' : 0 < f p := (cosineDistance_nonneg _ _).lt_of_ne fun he ↦ by
      have he' := cosineDistance_eq_zero.mp he.symm
      have hh : A p.1 + δ ≤ A p.2 := hp
      rw [he'] at hh
      linarith
    have hk : 0 ≤ 2 * ‖A‖ / f p := div_nonneg (mul_nonneg zero_le_two (norm_nonneg A)) hp'.le
    refine ⟨2 * ‖A‖ / f p, hk, fun x y ↦ ?_⟩
    by_cases hxy : A x + δ ≤ A y
    · have ha (u : E → Circle) : |A u| ≤ ‖A‖ := by
        simpa only [Real.norm_eq_abs] using A.norm_coe_le_norm u
      have hh' : f p ≤ f (x, y) := @hmin (x, y) hxy
      change f p ≤ cosineDistance x y at hh'
      have hh := mul_le_mul_of_nonneg_left hh' hk
      rw [div_mul_cancel₀ _ hp'.ne'] at hh
      linarith only [hh, hδ, (abs_le.mp (ha x)).1, (abs_le.mp (ha y)).2]
    · exact (le_of_not_ge hxy).trans (le_add_of_nonneg_right
        (mul_nonneg hk (cosineDistance_nonneg _ _)))
  · exact ⟨0, le_rfl, fun x y ↦ by
      rw [zero_mul, add_zero]
      exact le_of_not_ge fun h ↦ hs ⟨(x, y), h⟩⟩

private structure Cover (A : C(E → Circle, ℝ)) (δ : ℝ) where
  pos : 0 < δ
  k : ℝ
  nonneg : 0 ≤ k
  major : ∀ x y, A y ≤ A x + δ + k * cosineDistance x y

namespace Cover

variable (P : Cover A δ)

private def cost (x : E → Circle) : C(E → Circle, ℝ) :=
  ContinuousMap.const _ (A x - δ) + P.k • cosineDistance x

@[simp] private theorem self (x : E → Circle) : P.cost x x = A x - δ := by simp [cost]

private theorem floor (x y : E → Circle) : A x - δ ≤ P.cost x y :=
  le_add_of_nonneg_right (mul_nonneg P.nonneg (cosineDistance_nonneg x y))

private theorem majorizes (x y : E → Circle) : A y ≤ P.cost x y + 2 * δ := by
  change A y ≤ A x - δ + P.k * cosineDistance x y + 2 * δ
  linarith only [P.major x y]

private def law (β c : ℝ) (x : E → Circle) : Weight E Circle where
  val := ⟨fun y ↦ Real.exp (β * (c - P.cost x y)), by fun_prop⟩
  pos _ := Real.exp_pos _

private theorem le_law (hβ : 0 ≤ β) {W : Weight E Circle} (hw : Law A β c W)
    (x y : E → Circle) : (P.law β c x).val y ≤ Real.exp (β * (2 * δ)) * W.val y := by
  rw [hw, ← Real.exp_add, ← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (by linarith only [P.majorizes x y] : c - P.cost x y ≤ _) hβ)

variable [DecidableEq E]

private theorem harmonic (x : E → Circle) : FirstHarmonic (P.cost x) := by
  intro e y
  obtain ⟨c, u, hu⟩ := cosineDistance_harmonic x e y
  refine ⟨A x - δ + P.k * c, P.k * u, fun t ↦ ?_⟩
  change A x - δ + P.k * cosineDistance x (Function.update y e t) = _
  rw [hu, mul_assoc (P.k : ℂ), Complex.re_ofReal_mul]
  ring

omit [DecidableEq E] in
private theorem cut (x : E → Circle) (β c : ℝ)
    {S T : Finset E} (h : Disjoint S T) : (P.law β c x).Cut S T 1 := by
  classical
  let v (y : E → Circle) (i : E) := 1 - (↑((x i)⁻¹ * y i) : ℂ).re
  let U (s : Finset E) (b : ℝ) : Weight E Circle :=
    ⟨⟨fun y ↦ Real.exp (β * (b - P.k * ∑ i ∈ s, v y i)), by unfold v; fun_prop⟩,
      fun _ ↦ Real.exp_pos _⟩
  have ho (I J : Finset E) (b : ℝ) (hd : Disjoint I J) : Off J (U I b).val := by
    intro u w he
    have hv : ∑ i ∈ I, v u i = ∑ i ∈ I, v w i := sum_congr rfl fun i hi ↦ by
      rw [show v u i = v w i by unfold v; rw [he i (disjoint_left.mp hd hi)]]
    simp only [U, ContinuousMap.coe_mk, hv]
  refine ⟨U S (c - (A x - δ)), U Sᶜ 0, ho _ _ _ h, ho _ _ _ disjoint_compl_left, ?_⟩
  intro y
  have he : (U S (c - (A x - δ))).val y * (U Sᶜ 0).val y = (P.law β c x).val y := by
    change Real.exp (β * (c - (A x - δ) - P.k * ∑ i ∈ S, v y i)) *
      Real.exp (β * (0 - P.k * ∑ i ∈ Sᶜ, v y i)) =
      Real.exp (β * (c - (A x - δ + P.k * ∑ i, v y i)))
    rw [← Real.exp_add, ← sum_add_sum_compl S (fun i ↦ v y i)]
    congr 1
    ring
  rw [he, one_mul]
  exact ⟨le_rfl, le_rfl⟩

variable (ν : Measure Circle) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]

omit [ν.IsHaarMeasure] in
private theorem tensorizes (β c : ℝ) (x : E → Circle) :
    (P.law β c x).Tensorizes (fun _ ↦ ν) univ 15360 := by
  let p (e : E) := ((Fintype.equivFin E) e).val
  have hp : Set.InjOn p (univ : Finset E) :=
    fun _ _ _ _ he ↦ (Fintype.equivFin E).injective (Fin.ext he)
  have hc (i j : ℕ) (hle : i ≤ j) :
      (P.law β c x).Cut (univ.filter fun e ↦ j ≤ p e) (univ.filter fun e ↦ p e < i) 1 :=
    P.cut _ _ _ (disjoint_left.mpr fun e he he' ↦
      (mem_filter.mp he').2.not_ge (hle.trans (mem_filter.mp he).2))
  simpa using (P.law β c x).tensorizes_of_order (fun _ ↦ ν) univ p hp le_rfl
    (fun i ↦ hc i i le_rfl) (d := 1) one_pos (fun i ↦ hc i (i + 1) (by omega))

variable {f : C(E → Circle, ℝ)} {J : E → C(E → Circle, ℝ)} {W : Weight E Circle}

private theorem localized (x : E → Circle) (hβ : 0 ≤ β) (hw : Law A β c W)
    (hj : HasAngularGradient f J) :
    (P.law β c x).energy (fun _ ↦ ν) univ f ≤
      (2 * π ^ 2 * 15360) * (Real.exp (β * (2 * δ)) * ∑ e, W.sq (fun _ ↦ ν) (J e)) := by
  have h : Law (P.cost x) β c (P.law β c x) := fun _ ↦ rfl
  refine ((P.harmonic x).poincare ν h (by norm_num)
    ((P.tensorizes ν β c x).poincare (by norm_num)) hj).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum]
  exact sum_le_sum fun e _ ↦ (P.law β c x).sq_le_mul (fun _ ↦ ν) (P.le_law hβ hw x) (J e)

private theorem localized_entropy (x : E → Circle) (hβ : 0 ≤ β) (hw : Law A β c W)
    (hj : HasAngularGradient f J) :
    (P.law β c x).entropyOf (fun _ ↦ ν) univ (f ^ 2) ≤
      (15360 * 125760) * (Real.exp (β * (2 * δ)) * ∑ e, W.sq (fun _ ↦ ν) (J e)) := by
  have h : Law (P.cost x) β c (P.law β c x) := fun _ ↦ rfl
  refine ((P.harmonic x).logSobolev ν h (by norm_num) (P.tensorizes ν β c x) hj).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum]
  exact sum_le_sum fun e _ ↦ (P.law β c x).sq_le_mul (fun _ ↦ ν) (P.le_law hβ hw x) (J e)

/-- A bound for the displacement of two local means at height `a`.
The point of evaluation is immaterial since both means are constants. -/
private def Linked (a : ℝ) (x y : E → Circle) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ {β c : ℝ}, 0 ≤ β → ∀ {W : Weight E Circle}, Law A β c W →
    ∀ {f J}, HasAngularGradient f J →
    ((P.law β c x).proj (fun _ ↦ ν) univ f 1 -
      (P.law β c y).proj (fun _ ↦ ν) univ f 1) ^ 2 ≤
      K * (Real.exp (β * (a - c + 2 * δ)) * ∑ e, W.sq (fun _ ↦ ν) (J e))

variable {P ν}

omit [ν.IsHaarMeasure] in
private theorem Linked.trans (h : P.Linked ν a x y) (h' : P.Linked ν a y z) :
    P.Linked ν a x z := by
  obtain ⟨K, hK, h⟩ := h
  obtain ⟨L, hL, h'⟩ := h'
  refine ⟨2 * (K + L), by positivity, ?_⟩
  intro β c hβ W hw f J hj
  specialize h hβ hw hj
  specialize h' hβ hw hj
  linarith only [h, h', sq_nonneg ((P.law β c x).proj (fun _ ↦ ν) univ f 1 +
    (P.law β c z).proj (fun _ ↦ ν) univ f 1 -
    2 * (P.law β c y).proj (fun _ ↦ ν) univ f 1)]

variable (P ν)

/-- Intersection of two strict sublevels suffices. Its Haar volume
enters the prefactor, never the exponent. -/
private theorem overlap {u : E → Circle} (hx : P.cost x u < a) (hy : P.cost y u < a) :
    P.Linked ν a x y := by
  let μ := fun _ : E ↦ ν
  let v : C(E → Circle, ℝ) :=
    ⟨fun w ↦ min 1 (max 0 (a - max (P.cost x w) (P.cost y w))), by fun_prop⟩
  have hv : 0 ≤ v := fun _ ↦ le_min zero_le_one (le_max_left _ _)
  have hvu : 0 < v u := by
    change 0 < min 1 (max 0 (a - max (P.cost x u) (P.cost y u)))
    exact lt_min one_pos ((sub_pos.mpr (max_lt hx hy)).trans_le (le_max_right _ _))
  have hm : 0 < mean μ v := v.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (HasCompactSupport.of_compactSpace _) (fun _ ↦ hv _) hvu.ne'
  refine ⟨4 * (2 * π ^ 2 * 15360) / mean μ v, by positivity, ?_⟩
  intro β c hβ W hw f J hj
  have hl (z w : E → Circle) (hz : P.cost z w ≤ max (P.cost x w) (P.cost y w)) :
      v w ≤ Real.exp (β * (a - c)) * (P.law β c z).val w := by
    rcases lt_or_ge (P.cost z w) a with h | h
    · refine (min_le_left _ _).trans ?_
      change 1 ≤ Real.exp (β * (a - c)) * Real.exp (β * (c - P.cost z w))
      rw [← Real.exp_add, ← mul_add]
      exact Real.one_le_exp_iff.mpr (mul_nonneg hβ (by linarith only [h]))
    · have hh : v w = 0 := by
        simp [v, max_eq_left (sub_nonpos.mpr (h.trans hz))]
      rw [hh]
      exact mul_nonneg (Real.exp_pos _).le ((P.law β c z).pos _).le
  rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm _ (mean μ v)]
  refine ((P.law β c x).sq_sub_means_le μ (P.law β c y) hv
    (fun w ↦ hl x w (le_max_left _ _)) (fun w ↦ hl y w (le_max_right _ _)) f 1).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (P.localized ν x hβ hw hj)
    (P.localized ν y hβ hw hj)) (by positivity)).trans_eq ?_
  rw [mul_add β (a - c), Real.exp_add]
  ring

private theorem linked (h : ConnectedBelow A a x y) : P.Linked ν a x y := by
  let U := {v | ∃ w, P.Linked ν a x w ∧ P.cost w v < a}
  let V := {v | ∃ w, ¬ P.Linked ν a x w ∧ P.cost w v < a}
  have ho (Q : (E → Circle) → Prop) : IsOpen {v | ∃ w, Q w ∧ P.cost w v < a} := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro v ⟨w, hw, hv⟩
    exact ⟨{v | P.cost w v < a}, fun _ hi ↦ ⟨w, hw, hi⟩,
      isOpen_lt (P.cost w).continuous continuous_const, hv⟩
  have hd : Disjoint U V := by
    refine Set.disjoint_left.mpr ?_
    rintro u ⟨v, hv, hu⟩ ⟨w, hw, hu'⟩
    exact hw (hv.trans (P.overlap ν hu hu'))
  have hb (v) (hv : A v < a) : P.cost v v < a := by
    rw [P.self]
    exact (sub_lt_self _ P.pos).trans hv
  obtain ⟨s, hs, hx, hy, hl⟩ := h
  have hu : s ⊆ U ∪ V := fun v hv ↦ (em (P.Linked ν a x v)).imp
    (fun h ↦ ⟨v, h, hb _ (hl v hv)⟩) (fun h ↦ ⟨v, h, hb _ (hl v hv)⟩)
  have h₀ := hb x (hl _ hx)
  have hx' : x ∈ U := ⟨x, P.overlap ν h₀ h₀, h₀⟩
  obtain ⟨w, hw, hw'⟩ := hs.subset_left_of_subset_union
    (ho fun v ↦ P.Linked ν a x v) (ho fun v ↦ ¬ P.Linked ν a x v)
    hd hu ⟨x, hx, hx'⟩ hy
  exact hw.trans (P.overlap ν hw' (hb _ (hl y hy)))

omit [DecidableEq E] in
private theorem finite_cover : ∃ I : Finset (E → Circle),
    ∀ y, ∃ x ∈ I, P.cost x y < A y := by
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ {y | P.cost x y < A y})
    (fun x ↦ isOpen_lt (P.cost x).continuous A.continuous)
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, by rw [Set.mem_ofPred, P.self]; exact sub_lt_self _ P.pos⟩)
  refine ⟨I, fun y ↦ ?_⟩
  obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ y))
  exact ⟨x, hx, hy⟩

variable {I : Finset (E → Circle)}

omit [DecidableEq E] in
private theorem covered (hI : ∀ y, ∃ x ∈ I, P.cost x y < A y)
    (hβ : 0 ≤ β) (hw : Law A β c W) (y : E → Circle) :
    W.val y ≤ ∑ x ∈ I, (P.law β c x).val y := by
  obtain ⟨x, hx, hx'⟩ := hI y
  rw [hw y]
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_left hx'.le c) hβ)).trans
    (single_le_sum (f := fun u ↦ (P.law β c u).val y)
      (fun u _ ↦ ((P.law β c u).pos y).le) hx)

omit [DecidableEq E] [ν.IsHaarMeasure] in
private theorem mass_le (x : E → Circle) (hβ : 0 ≤ β) :
    mean (fun _ ↦ ν) (P.law β c x).val ≤ Real.exp (β * (c - A x + δ)) := by
  let t := Real.exp (β * (c - A x + δ))
  let μ := fun _ : E ↦ ν
  have hh : mean μ (ContinuousMap.const _ t) = t := by
    change (∫ _ : E → Circle, t ∂Measure.pi μ) = t
    simp
  refine (mean_mono μ (b := ContinuousMap.const _ t) ?_).trans_eq hh
  exact fun y ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (show c - P.cost x y ≤ c - A x + δ by linarith only [P.floor x y]) hβ)

/-- After centering at the same mean, the action at each center cancels
against the mass of that well. -/
private theorem global_variance (hI : ∀ y, ∃ x ∈ I, P.cost x y < A y)
    (h : ContinuousPasses A z D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β c : ℝ}, 0 ≤ β → ∀ {W : Weight E Circle}, Law A β c W →
      ∀ {f J}, HasAngularGradient f J →
      W.energy (fun _ ↦ ν) univ f ≤ C * Real.exp (β * (D + 4 * δ)) *
        ∑ e, W.sq (fun _ ↦ ν) (J e) := by
  let μ := fun _ : E ↦ ν
  have h₀ (x : E → Circle) : P.Linked ν (A x + D + δ) x z :=
    P.linked ν (h x _ (lt_add_of_pos_right _ P.pos)).symm
  unfold Linked at h₀
  choose K hK hk using h₀
  let B := 2 * π ^ 2 * 15360
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨x, hx, _⟩ := hI z
  refine ⟨∑ y ∈ I, (B + K y), sum_pos (fun y _ ↦ add_pos hb (hK y)) ⟨x, hx⟩, ?_⟩
  intro β c hβ W hw f J hj
  refine (W.energy_le μ f ((P.law β c z).proj_off μ univ f)).trans
    ((Weight.sq_le_sum_of_cover μ (P.covered hI hβ hw) _).trans ?_)
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun y _ ↦ ?_
  rw [(P.law β c y).sq_sub_proj_univ μ (P.law β c z) f 1, add_mul, add_mul]
  have hE := sum_nonneg (s := univ) (fun i _ ↦ W.sq_nonneg μ (J i))
  refine add_le_add ((P.localized ν y hβ hw hj).trans ?_) ?_
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by linarith only [h.nonneg, P.pos]) hβ)) hb.le) hE
  · refine (mul_le_mul (P.mass_le ν y hβ) (hk y hβ hw hj) (sq_nonneg _)
      (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm _ (K y), ← mul_assoc (Real.exp _), ← Real.exp_add]
    rw [show β * (c - A y + δ) + β * (A y + D + δ - c + 2 * δ) = β * (D + 4 * δ) by ring]
    exact (mul_assoc _ _ _).symm

omit [DecidableEq E] in
private theorem ratios (I : Finset (E → Circle)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {β c : ℝ}, 0 ≤ β → ∀ {W : Weight E Circle}, Law A β c W →
      ∀ x ∈ I, ∀ y, (P.law β c x).val y ≤ Real.exp (β * R) * W.val y ∧
        W.val y ≤ Real.exp (β * R) * (P.law β c x).val y := by
  let R := ‖A‖ + ∑ x ∈ I, ‖P.cost x‖
  refine ⟨R, by unfold R; positivity, ?_⟩
  intro β c hβ W hw x hx y
  have hu (g : C(E → Circle, ℝ)) : |g y| ≤ ‖g‖ := by
    simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm y
  have hv : ‖P.cost x‖ ≤ ∑ u ∈ I, ‖P.cost u‖ :=
    single_le_sum (f := fun u ↦ ‖P.cost u‖) (fun _ _ ↦ norm_nonneg _) hx
  obtain ⟨ha, hb⟩ := abs_le.mp (hu A)
  obtain ⟨hc, hd⟩ := abs_le.mp (hu (P.cost x))
  change Real.exp (β * (c - P.cost x y)) ≤ _ ∧
    W.val y ≤ Real.exp (β * R) * Real.exp (β * (c - P.cost x y))
  rw [hw, ← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add]
  constructor <;> apply Real.exp_le_exp.mpr <;> apply mul_le_mul_of_nonneg_left _ hβ <;>
    unfold R <;> linarith only [ha, hb, hc, hd, hv]

include P in
private theorem global_entropy (h : ContinuousPasses A z D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β c : ℝ}, 0 ≤ β → ∀ {W : Weight E Circle}, Law A β c W →
      ∀ {f J}, HasAngularGradient f J →
      W.entropyOf (fun _ ↦ ν) univ (f ^ 2) ≤ C * Real.exp (β * (D + 7 * δ)) *
        ∑ e, W.sq (fun _ ↦ ν) (J e) := by
  let μ := fun _ : E ↦ ν
  obtain ⟨I, hI⟩ := P.finite_cover
  obtain ⟨R, hR, hr⟩ := P.ratios I
  obtain ⟨K, hK, hk⟩ := P.global_variance ν hI h
  let B : ℝ := 15360 * 125760
  let L := 1 + 2 * R / δ
  have hδ := P.pos
  have hL : 0 < L := by unfold L; positivity
  have hB : 0 < B := by unfold B; positivity
  have hn : 0 < (#I : ℝ) := by
    obtain ⟨x, hx, _⟩ := hI z
    exact_mod_cast card_pos.mpr (show I.Nonempty from ⟨x, hx⟩)
  refine ⟨2 * #I * B + 16 * L * #I * K, by positivity, ?_⟩
  intro β c hβ W hw f J hj
  let b := (#I : ℝ) * Real.exp (β * (2 * δ))
  let E₀ := ∑ e, W.sq μ (J e)
  have he : 0 ≤ E₀ := sum_nonneg (fun _ _ ↦ W.sq_nonneg μ _)
  have hu (y) : ∑ x ∈ I, (P.law β c x).val y ≤ b * W.val y := by
    refine (sum_le_sum (s := I) fun x _ ↦ P.le_law hβ hw x y).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, ← mul_assoc]
  refine (Weight.entropyOf_le_sum_of_cover μ (by unfold b; positivity)
    (Real.one_le_exp_iff.mpr (mul_nonneg hβ hR)) (P.covered hI hβ hw) hu
    (hr hβ hw) univ f).trans ?_
  rw [Real.log_exp, add_mul, add_mul]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := I) (fun x _ ↦
      P.localized_entropy ν x hβ hw hj)) zero_le_two).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hex : Real.exp (β * (2 * δ)) ≤ Real.exp (β * (D + 7 * δ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [h.nonneg, hδ]) hβ)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hex (by positivity : 0 ≤ 2 * (#I : ℝ) * B)) he)
    unfold B
    ring
  · have hl : 1 + 2 * (β * R) ≤ L * Real.exp (β * δ) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hL.le)
      apply le_of_mul_le_mul_right _ hδ
      unfold L
      field_simp
      linarith only [hR, mul_nonneg hβ (sq_nonneg δ)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl
      (by norm_num : (0 : ℝ) ≤ 16)) (by unfold b; positivity : 0 ≤ b))
      (hk hβ hw hj) (W.energy_nonneg μ univ f) (by unfold b; positivity)).trans_eq ?_
    rw [show Real.exp (β * (D + 7 * δ)) =
        Real.exp (β * δ) * Real.exp (β * (2 * δ)) * Real.exp (β * (D + 4 * δ)) by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring]
    unfold b
    ring

end Cover

end Wells

section Lower

variable [DecidableEq E] [Fintype E] {A : C(E → Circle, ℝ)} {z : E → Circle}
  (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- A continuous passage bound gives a log-Sobolev inequality at every
strictly larger exponent. No regularity beyond continuity of the action
is needed. The prefactor may depend on the dimension and the slack. -/
theorem ContinuousPasses.gradient_lower (h : ContinuousPasses A z D) {η : ℝ} (hη : D < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β c : ℝ}, 0 ≤ β → ∀ {W : Weight E Circle}, Law A β c W →
      ∀ S, (C * Real.exp (β * η))⁻¹ ∈ W.gradientEntropyRates ν S := by
  let δ := (η - D) / 7
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨k, hk, hm⟩ := exists_steep A hδ
  let P : Cover A δ := ⟨hδ, k, hk, hm⟩
  obtain ⟨C, hC, hc⟩ := P.global_entropy ν h
  refine ⟨C, hC, ?_⟩
  intro β c hβ W hw S f _ J hj
  rw [inv_mul_le_iff₀ (by positivity), show η = D + 7 * δ by unfold δ; ring]
  exact hc hβ hw hj

end Lower

section Trials

open Filter Topology

variable {Y : Type*} {q : (E → Circle) → Y} {A : C(E → Circle, ℝ)}
  {x y z : E → Circle} {a b d : ℝ}

/-- Observables depending only on the value of `q`. -/
def fiberTests (q : (E → Circle) → Y) : Set C(E → Circle, ℝ) :=
  {f | ∀ x y, q x = q y → f x = f y}

theorem fiberTests_add_const (f : C(E → Circle, ℝ)) (hf : f ∈ fiberTests q) (c : ℝ) :
    ContinuousMap.const _ c + f ∈ fiberTests q :=
  fun x y he ↦ congrArg (c + ·) (hf x y he)

variable [DecidableEq E]

/-- A quotient with connected fibers in each strict sublevel and enough
differentiable functions to distinguish different fibers. The quotient
itself needs no smooth structure. -/
structure SmoothQuotient (A : C(E → Circle, ℝ)) (q : (E → Circle) → Y) : Prop where
  connects : ∀ x y, q x = q y → ∀ a, A x < a → ConnectedBelow A a x y
  separates : ∀ x, ∃ f ∈ fiberTests q, (∃ J, HasAngularGradient f J) ∧
    f x = 0 ∧ ∀ y, q x ≠ q y → 0 < f y

theorem smoothQuotient_id [Finite E] (A : C(E → Circle, ℝ)) : SmoothQuotient A id where
  connects x y he a hx := by rw [show y = x from he.symm]; exact ConnectedBelow.refl hx
  separates x := by
    let := Fintype.ofFinite E
    exact ⟨cosineDistance x, fun _ _ h ↦ congrArg _ h,
      (cosineDistance_harmonic x).gradient, cosineDistance_self _,
      fun y h ↦ (cosineDistance_nonneg x y).lt_of_ne
      (fun hz ↦ h (cosineDistance_eq_zero.mp hz.symm))⟩

private def Regular (q : (E → Circle) → Y) (f : C(E → Circle, ℝ)) : Prop :=
  f ∈ fiberTests q ∧ ∃ J, HasAngularGradient f J

private theorem Regular.comp {f : C(E → Circle, ℝ)} (h : Regular q f)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) : Regular q ((⟨g, hg.continuous⟩ : C(ℝ, ℝ)).comp f) := by
  obtain ⟨hf, J, hJ⟩ := h
  let v : C(E → Circle, ℝ) := ⟨fun x ↦ deriv g (f x), (hg.continuous_deriv le_rfl).comp
    f.continuous⟩
  refine ⟨fun x y he ↦ congrArg g (hf x y he), fun e ↦ v * J e, fun e x ↦ ?_⟩
  refine ((hg.differentiable one_ne_zero _).hasDerivAt.comp _ (hJ e x)).congr_deriv ?_
  simp [v]

private theorem Regular.sum {ι : Type*} {f : ι → C(E → Circle, ℝ)}
    (h : ∀ i, Regular q (f i)) (I : Finset ι) : Regular q (∑ i ∈ I, f i) := by
  choose J hJ using (fun i ↦ (h i).2)
  refine ⟨?_, fun e ↦ ∑ i ∈ I, J i e, ?_⟩
  · intro x y he
    rw [sum_apply, sum_apply]
    exact sum_congr rfl fun i _ ↦ (h i).1 x y he
  · intro e x
    simp only [sum_apply]
    exact HasDerivAt.fun_sum (fun i _ ↦ hJ i e x)

private theorem bump (h : SmoothQuotient A q)
    {V : Set (E → Circle)} (hc : IsCompact V) (hn : V.Nonempty)
    (hx : ∀ y ∈ V, q x ≠ q y) :
    ∃ f : C(E → Circle, ℝ), Regular q f ∧ 0 ≤ f ∧ 0 < f x ∧ ∀ y ∈ V, f y = 0 := by
  obtain ⟨g, hg, hJ, hgx, hp⟩ := h.separates x
  obtain ⟨u, hu, hmin⟩ := hc.exists_isMinOn hn g.continuous.continuousOn
  let t (r : ℝ) := Real.smoothTransition (g u - r)
  have ht : ContDiff ℝ 1 t := (Real.smoothTransition.contDiff (n := 1)).comp (by fun_prop)
  refine ⟨_, (show Regular q g from ⟨hg, hJ⟩).comp ht,
    fun _ ↦ Real.smoothTransition.nonneg _, Real.smoothTransition.pos_of_pos
      (sub_pos.mpr (hgx.trans_lt (hp u (hx _ hu)))), fun y hy ↦ ?_⟩
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (hmin hy))

private theorem separate_compact (h : SmoothQuotient A q)
    {U V : Set (E → Circle)} (hu : IsCompact U) (hv : IsCompact V)
    (hu' : U.Nonempty) (hv' : V.Nonempty) (hd : ∀ x ∈ U, ∀ y ∈ V, q x ≠ q y) :
    ∃ f : C(E → Circle, ℝ), Regular q f ∧ (∀ x ∈ U, f x = 1) ∧ ∀ y ∈ V, f y = 0 := by
  choose g hg hnn hpos hzero using (fun x : U ↦ bump h hv hv' (hd _ x.property))
  obtain ⟨I, hI⟩ := hu.elim_finite_subcover (fun i ↦ {y | 0 < g i y})
    (fun i ↦ isOpen_lt continuous_const (g i).continuous)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hpos _⟩)
  let G := ∑ i ∈ I, g i
  have hG (x) (hx : x ∈ U) : 0 < G x := by
    obtain ⟨i, hi, hi'⟩ := Set.mem_iUnion₂.mp (hI hx)
    unfold G
    rw [sum_apply]
    exact lt_of_lt_of_le hi' (single_le_sum (f := fun i ↦ g i x) (fun i _ ↦ hnn i x) hi)
  obtain ⟨u, hu, hmin⟩ := hu.exists_isMinOn hu' G.continuous.continuousOn
  let t (s : ℝ) := Real.smoothTransition (s / G u)
  have ht : ContDiff ℝ 1 t := (Real.smoothTransition.contDiff (n := 1)).comp (by fun_prop)
  refine ⟨_, (Regular.sum hg I).comp ht, fun x hx ↦
    Real.smoothTransition.one_of_one_le ((one_le_div (hG u hu)).mpr (hmin hx)), ?_⟩
  intro y hy
  have he : G y = 0 := by
    unfold G
    rw [sum_apply]
    exact sum_eq_zero (fun i _ ↦ hzero i y hy)
  change Real.smoothTransition (G y / G u) = 0
  rw [he, zero_div, Real.smoothTransition.zero]

private theorem zero_of_constant {f : C(E → Circle, ℝ)} {J : E → C(E → Circle, ℝ)}
    (h : HasAngularGradient f J) {t : ℝ} (he : ∀ᶠ y in 𝓝 x, f y = t) (e : E) :
    J e x = 0 := by
  let p (s : ℝ) := Function.update x e (Circle.exp s * x e)
  have hp : Continuous p := continuous_const.update _ (by fun_prop)
  have hp₀ : p 0 = x := by simp [p]
  have ht : Tendsto p (𝓝 0) (𝓝 x) := hp₀ ▸ hp.continuousAt (x := 0)
  exact (h e x).unique ((hasDerivAt_const 0 t).congr_of_eventuallyEq (ht.eventually he))

private theorem smooth_cut (h : SmoothQuotient A q)
    (hb : b < a) (hz : A z ≤ b) (hx : A x ≤ b) (hn : ¬ConnectedBelow A a z x) :
    ∃ f ∈ fiberTests q, ∃ J, HasAngularGradient f J ∧ f x < f z ∧
      ∀ e y, A y < b → J e y = 0 := by
  let U := {y | A y ≤ b} ∩ {y | A y < a ∧ ¬ConnectedBelow A a z y}ᶜ
  let V := {y | A y ≤ b} ∩ {y | ConnectedBelow A a z y}ᶜ
  have hu : IsCompact U := ((isClosed_le A.continuous continuous_const).inter
    (isOpen_not_connectedBelow A a z).isClosed_compl).isCompact
  have hv : IsCompact V := ((isClosed_le A.continuous continuous_const).inter
    (isOpen_connectedBelow A a z).isClosed_compl).isCompact
  have uz : z ∈ U := ⟨hz, fun h ↦ h.2 (ConnectedBelow.refl h.1)⟩
  have vx : x ∈ V := ⟨hx, hn⟩
  have hd (u) (hu : u ∈ U) (v) (hv : v ∈ V) : q u ≠ q v := by
    intro he
    have hh : A u < a := lt_of_le_of_lt hu.1 hb
    exact hu.2 ⟨hh, fun h' ↦ hv.2 (h'.trans (h.connects u v he a hh))⟩
  obtain ⟨f, ⟨hf, J, hj⟩, fu, fv⟩ := separate_compact h hu hv ⟨z, uz⟩ ⟨x, vx⟩ hd
  refine ⟨f, hf, J, hj, by rw [fu _ uz, fv _ vx]; exact zero_lt_one, ?_⟩
  intro e y hy
  have hl := (isOpen_lt A.continuous (continuous_const (y := b))).mem_nhds hy
  by_cases hc : ConnectedBelow A a z y
  · refine zero_of_constant hj (t := 1) ?_ e
    filter_upwards [hl, (isOpen_connectedBelow A a z).mem_nhds hc] with w hw hw'
    exact fu _ ⟨le_of_lt hw, fun h ↦ h.2 hw'⟩
  · refine zero_of_constant hj (t := 0) ?_ e
    filter_upwards [hl, (isOpen_not_connectedBelow A a z).mem_nhds
      (show y ∈ {u | A u < a ∧ ¬ConnectedBelow A a z u} from ⟨hy.trans hb, hc⟩)] with w hw hw'
    exact fv _ ⟨le_of_lt hw, hw'.2⟩

/-- Smooth barrier tests can be chosen on the quotient. This works even
if the original potential has corners on a branch cut. -/
theorem SmoothQuotient.trial (h : SmoothQuotient A q)
    (hz : ∀ y, A z ≤ A y) (hn : ∃ y, q z ≠ q y) (hd : d < continuousDepth A z) :
    ∃ f ∈ fiberTests q, ∃ (J : E → C(E → Circle, ℝ)) (x y : E → Circle) (b : ℝ),
      HasAngularGradient f J ∧ A x < b ∧ A y < b ∧ f x < f y ∧
      ∀ e u, A u < b + d → J e u = 0 := by
  by_cases hneg : d < 0
  · obtain ⟨y, hy⟩ := hn
    have hx : ∃ x, A x < A z - d ∧ q z ≠ q x := by
      rcases lt_or_ge (A y) (A z - d) with hl | hl
      · exact ⟨y, hl, hy⟩
      obtain ⟨t, ht, ht'⟩ := exists_between (show A z < A z - d by linarith)
      obtain ⟨x, hx⟩ := intermediate_value_univ z y A.continuous
        (show t ∈ Set.Icc (A z) (A y) from ⟨ht.le, ht'.le.trans hl⟩)
      exact ⟨x, hx.trans_lt ht', fun he ↦ lt_irrefl _
        (h.connects z x he (A x) (ht.trans_eq hx.symm)).finish⟩
    obtain ⟨x, hx, hx'⟩ := hx
    obtain ⟨f, hf, ⟨J, hj⟩, hfz, hp⟩ := h.separates z
    refine ⟨f, hf, J, z, x, A z - d, hj, (hz x).trans_lt hx, hx, hfz.trans_lt (hp _ hx'), ?_⟩
    intro e u hu
    rw [sub_add_cancel] at hu
    exact ((hz u).not_gt hu).elim
  have hn' : ¬ContinuousPasses A z d := fun h ↦ hd.not_ge ((continuousDepth_spec A z).2 h)
  unfold ContinuousPasses at hn'
  push Not at hn'
  obtain ⟨x, a, hax, hx⟩ := hn'
  obtain ⟨b, hb, hb'⟩ := exists_between (show A x < a - d by linarith)
  have hz' := (hz x).trans_lt hb
  obtain ⟨f, hf, J, hj, he, hlow⟩ := smooth_cut h
    (show b + d < a by linarith) (show A z ≤ b + d by linarith)
    (show A x ≤ b + d by linarith) hx
  exact ⟨f, hf, J, x, z, b, hj, hb, hz', he, hlow⟩

variable [Fintype E] (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- The continuous depth gives both angular activation exponents, including
on a quotient with connected fibers. -/
theorem SmoothQuotient.gradientBounds (h : SmoothQuotient A q)
    (hz : ∀ y, A z ≤ A y) (hn : ∃ y, q z ≠ q y) :
    GradientBounds ν A (fiberTests q) (continuousDepth A z) where
  trial := fun hd ↦ h.trial hz hn hd
  lower := fun hd ↦ ContinuousPasses.gradient_lower ν (continuousDepth_spec A z).1 hd

/-- Exact Arrhenius limits of both variational angular rates for *any*
continuous action on a nontrivial finite product of circles. -/
theorem tendsto_log_angular_rates [Nonempty E] (hz : ∀ y, A z ≤ A y)
    {ι : Type*} {l : Filter ι} {β : ι → ℝ} {W : ι → Weight E Circle}
    (hb : Tendsto β l atTop) (hw : ∀ᶠ i in l, ∃ c, Law A (β i) c (W i)) :
    Tendsto (fun i ↦ Real.log ((W i).gradientGap ν Set.univ) / β i)
        l (𝓝 (-continuousDepth A z)) ∧
      Tendsto (fun i ↦ Real.log ((W i).gradientEntropyRate ν Set.univ) / β i)
        l (𝓝 (-continuousDepth A z)) := by
  have hn : ∃ y, id z ≠ id y := by
    obtain ⟨e⟩ := ‹Nonempty E›
    refine ⟨fun i ↦ -z i, fun he ↦ ?_⟩
    have hh : (z e : ℂ) = -(z e : ℂ) := congrArg Subtype.val (congrFun he e)
    exact (Circle.coe_ne_zero (z e)) (by linear_combination (norm := ring) hh / 2)
  have h := (smoothQuotient_id A).gradientBounds ν hz hn
  exact ⟨h.tendsto_log_gradient_gap ν hb hw (Eventually.of_forall fun _ ↦ Set.subset_univ _),
    h.tendsto_log_gradient_entropy ν hb hw (Eventually.of_forall fun _ ↦ Set.subset_univ _)
      (Eventually.of_forall fun _ _ _ _ ↦ Set.mem_univ _)⟩

end Trials
end LGT.HeatBath.Landscape
