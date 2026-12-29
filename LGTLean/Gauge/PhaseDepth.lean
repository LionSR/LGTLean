/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.CircleDivergence
import LGTLean.Net.ActivationStability
import LGTLean.Net.ContinuousDepth
import LGTLean.Net.ConvexPhase

/-!
# Different activation energies for jumps and continuous motion

Let `q` be circle-valued divergence times an arbitrary fixed background.
The product of its entries is prescribed. Each link moves its two endpoint
phases oppositely. A connected graph permits every continuous conservative
motion, including a deformation within a fixed winding to its uniform lift.

For an even convex function of the principal angle, a continuous trajectory
must take one phase to the branch cut. A heat-bath jump can share the half
turn between two endpoints instead. These two exit mechanisms give exact
depths depending only on the number of vertices and the total background.
-/

noncomputable section

open Finset Real Filter Topology MeasureTheory

namespace LGT.Lattice

open AngleModel HeatBath HeatBath.Landscape

variable {V E : Type*} [DecidableEq V] [Fintype E]
  (Λ : Lattice V E) (Q : V → Circle)

/-- A fixed background times the multiplicative divergence. -/
def phaseField (x : E → Circle) (v : V) : Circle := Q v * Λ.circleDivergence v x

theorem continuous_phaseField (v : V) : Continuous (fun x ↦ Λ.phaseField Q x v) :=
  continuous_const.mul (Λ.continuous_circleDivergence v)

variable [Fintype V] {f : ℝ → ℝ}

/-- Additive cost of the phases, with arbitrary local action. -/
def phaseEnergy (u : C(Circle, ℝ)) : C(E → Circle, ℝ) where
  toFun x := ∑ v, u (Λ.phaseField Q x v)
  continuous_toFun := continuous_finsetSum _ fun v _ ↦
    u.continuous.comp (Λ.continuous_phaseField Q v)

/-- The energy of a convex lifted potential on the principal branches. -/
def phaseAction (hf : ConvexPhase f) : C(E → Circle, ℝ) :=
  Λ.phaseEnergy Q hf.action

/-- The product density for one positive continuous weight per vertex. -/
def phaseWeight (w : Circle → ℝ) (hc : Continuous w) (hw : ∀ z, 0 < w z) :
    Weight E Circle where
  val := ⟨fun x ↦ ∏ v, w (Λ.phaseField Q x v),
    continuous_finsetProd _ fun v _ ↦ hc.comp (Λ.continuous_phaseField Q v)⟩
  pos _ := prod_pos fun _ _ ↦ hw _

/-- A bounded factor at each vertex is subexponential for a fixed finite graph. -/
theorem scales_of_phase_product (hf : ConvexPhase f) {ι : Type*} {l : Filter ι}
    {β : ι → ℝ} {W : ι → Weight E Circle} {w : ι → Circle → ℝ} {B : ℝ}
    (hb : Tendsto β l atTop)
    (hw : ∀ᶠ i in l, ∀ x, (W i).val x = ∏ v, w i (Λ.phaseField Q x v))
    (he : ∀ᶠ i in l, ∀ z, exp (β i * -phaseCost f z) ≤ w i z ∧
      w i z ≤ B * exp (β i * -phaseCost f z)) :
    Scales (Λ.phaseAction Q hf) β W l := by
  apply Scales.of_bounded hb (C := B ^ Fintype.card V)
  filter_upwards [hw, he] with i hi h
  refine ⟨0, fun x ↦ ?_⟩
  rw [hi, zero_sub]
  change exp (β i * -∑ v, phaseCost f (Λ.phaseField Q x v)) ≤ _ ∧
    _ ≤ B ^ Fintype.card V * exp (β i * -∑ v, phaseCost f (Λ.phaseField Q x v))
  simp only [← sum_neg_distrib, mul_sum, exp_sum]
  refine ⟨prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le) (fun _ _ ↦ (h _).1), ?_⟩
  refine (prod_le_prod₀ (fun _ _ ↦ (exp_pos _).le.trans (h _).1)
    (fun _ _ ↦ (h _).2)).trans_eq ?_
  rw [prod_mul_distrib, prod_const, card_univ]

/-- Sum of the principal arguments. It is a real-valued lift of the fixed total phase. -/
def phaseSum (x : E → Circle) : ℝ := ∑ v, (Λ.phaseField Q x v : ℂ).arg

theorem prod_phaseField (x : E → Circle) : ∏ v, Λ.phaseField Q x v = ∏ v, Q v := by
  simp only [phaseField, prod_mul_distrib, prod_circleDivergence, mul_one]

theorem exp_phaseSum (x : E → Circle) : Circle.exp (Λ.phaseSum Q x) = ∏ v, Q v := by
  unfold phaseSum
  change Additive.toMul (Circle.expHom _) = _
  rw [map_sum, toMul_sum]
  simp only [Circle.expHom_apply, Function.comp_apply, Circle.exp_arg]
  exact Λ.prod_phaseField Q x

variable {Λ Q} {r : V} {x y z : E → Circle} {Φ a t σ : ℝ} {hf : ConvexPhase f}

theorem exists_phaseField (p : ∀ v, Λ.Path v r) {q : V → Circle}
    (hq : ∏ v, q v = ∏ v, Q v) : ∃ x, Λ.phaseField Q x = q := by
  obtain ⟨x, hx⟩ := exists_circleDivergence p (q := fun v ↦ q v / Q v)
    (by rw [prod_div_distrib, div_eq_one]; exact hq)
  exact ⟨x, funext fun v ↦ by rw [phaseField, hx, mul_div_cancel]⟩

/-- A field giving a homogeneous lift for any representative of the total phase. -/
theorem exists_uniform_phase (p : ∀ v, Λ.Path v r)
    (ht : ∏ v, Q v = Circle.exp t) :
    ∃ x, ∀ v, Λ.phaseField Q x v = Circle.exp (t / Fintype.card V) := by
  have hn : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty V from ⟨r⟩)
  obtain ⟨x, hx⟩ := exists_phaseField p
    (q := fun _ ↦ Circle.exp (t / Fintype.card V)) (Q := Q) (by
      rw [prod_const, card_univ, ← Circle.exp_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne', ht])
  exact ⟨x, fun v ↦ congrFun hx v⟩

theorem phaseAction_eq (hf : ConvexPhase f) (Λ : Lattice V E) (Q : V → Circle)
    (x : E → Circle) :
    Λ.phaseAction Q hf x = ∑ v, f (Λ.phaseField Q x v : ℂ).arg :=
  sum_congr rfl (fun _ _ ↦ hf.phaseCost_arg _)

theorem uniformCost_le_phaseAction (hf : ConvexPhase f)
    (hQ : ∏ v, Q v = Circle.exp Φ) (hΦ : |Φ| ≤ π)
    (Λ : Lattice V E) (x : E → Circle) :
    uniformCost f (Fintype.card V) Φ ≤ Λ.phaseAction Q hf x := by
  refine (hf.uniformCost_min (by positivity) hΦ ((Λ.exp_phaseSum Q x).trans hQ)).trans ?_
  rw [phaseAction_eq, phaseSum, ← card_univ]
  exact hf.uniformCost_le_sum _ _

theorem phaseAction_uniform (hf : ConvexPhase f)
    (hx : ∀ v, Λ.phaseField Q x v = Circle.exp (t / Fintype.card V))
    (ht : |t / Fintype.card V| ≤ π) :
    Λ.phaseAction Q hf x = uniformCost f (Fintype.card V) t := by
  change (∑ v, phaseCost f (Λ.phaseField Q x v)) = _
  simp only [hx, hf.phaseCost_exp ht, sum_const, nsmul_eq_mul, card_univ, uniformCost]

/-- The fibers of the phase map can be traversed at constant action. -/
theorem phaseEnergy_connected {u : C(Circle, ℝ)} (p : ∀ v, Λ.Path v r)
    (he : Λ.phaseField Q x = Λ.phaseField Q y) (ha : Λ.phaseEnergy Q u x < a) :
    ConnectedBelow (Λ.phaseEnergy Q u) a x y := by
  have h (v) : Λ.circleDivergence v (y / x) = 1 := by
    rw [map_div, div_eq_one]
    exact (mul_left_cancel (show Q v * Λ.circleDivergence v x = Q v * Λ.circleDivergence v y
      from congrFun he v)).symm
  obtain ⟨u, hu, hu₀, hu₁, hq⟩ := flat_motion p h
  let g (t : ℝ) := u t * x
  have hg₀ : g 0 = x := by simp [g, hu₀]
  have hg₁ : g 1 = y := by simp [g, hu₁]
  rw [← hg₀, ← hg₁]
  refine ConnectedBelow.of_curve isPreconnected_univ
    (show Continuous g from hu.mul continuous_const).continuousOn ?_
    (Set.mem_univ _) (Set.mem_univ _)
  intro t _
  simpa only [g, phaseEnergy, ContinuousMap.coe_mk, phaseField, map_mul, hq, one_mul] using ha

theorem phaseEnergy_quotient [DecidableEq E] (p : ∀ v, Λ.Path v r)
    (Q : V → Circle) (u : C(Circle, ℝ)) :
    SmoothQuotient (Λ.phaseEnergy Q u) (Λ.phaseField Q) where
  connects _ _ he _ ha := phaseEnergy_connected p he ha
  separates x := by
    let g : C(E → Circle, ℝ) :=
      ⟨fun y ↦ Λ.circleAction (x⁻¹ * y), Λ.circleAction.continuous.comp
        (continuous_const.mul continuous_id)⟩
    have he (y) : g y = cosineDistance (Λ.phaseField Q x) (Λ.phaseField Q y) := by
      change (∑ v, (1 - (Λ.circleDivergence v (x⁻¹ * y) : ℂ).re)) =
        ∑ v, (1 - (↑((Λ.phaseField Q x v)⁻¹ * Λ.phaseField Q y v) : ℂ).re)
      refine sum_congr rfl fun v _ ↦ ?_
      rw [map_mul, map_inv, phaseField, phaseField, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    have hh : FirstHarmonic g := by
      intro e y
      obtain ⟨c, b, hb⟩ := Λ.circleAction_harmonic e (x⁻¹ * y)
      refine ⟨c, b * (↑((x e)⁻¹) : ℂ), fun u ↦ ?_⟩
      have ho : x⁻¹ * Function.update y e u = Function.update (x⁻¹ * y) e ((x e)⁻¹ * u) := by
        funext i
        by_cases hi : i = e <;> simp [hi]
      change Λ.circleAction (x⁻¹ * Function.update y e u) = _
      rw [ho, hb, Circle.coe_mul, mul_assoc]
    refine ⟨g, fun y w hy ↦ by rw [he, he, hy], hh.gradient, by rw [he, cosineDistance_self],
      fun y hy ↦ ?_⟩
    rw [he]
    exact (cosineDistance_nonneg _ _).lt_of_ne (fun h ↦ hy (cosineDistance_eq_zero.mp h.symm))

theorem phaseField_connected (p : ∀ v, Λ.Path v r)
    (he : Λ.phaseField Q x = Λ.phaseField Q y) (ha : Λ.phaseAction Q hf x < a) :
    ConnectedBelow (Λ.phaseAction Q hf) a x y :=
  phaseEnergy_connected p he ha

theorem phaseField_quotient [DecidableEq E] (p : ∀ v, Λ.Path v r)
    (Q : V → Circle) (hf : ConvexPhase f) :
    SmoothQuotient (Λ.phaseAction Q hf) (Λ.phaseField Q) :=
  phaseEnergy_quotient p Q hf.action

section Passage

private def Lifts (Λ : Lattice V E) (Q : V → Circle) (σ : ℝ)
    (x : E → Circle) (θ : V → ℝ) : Prop :=
  ∀ v, Λ.phaseField Q x v = Circle.exp (σ * θ v)

variable {θ ψ : V → ℝ}

private theorem Lifts.cost (h : Λ.Lifts Q σ x θ) (hf : ConvexPhase f) (hs : |σ| = 1) :
    Λ.phaseAction Q hf x ≤ ∑ v, f (θ v) := by
  refine sum_le_sum fun v _ ↦ ?_
  change phaseCost f (Λ.phaseField Q x v) ≤ _
  rw [h]
  exact (hf.phaseCost_exp_le _).trans (hf.mono (by rw [abs_mul, hs, one_mul]))

/-- Constant-sum linear interpolation of real lifts is possible at
no higher action than the larger endpoint cost. -/
private theorem Lifts.interpolate (h : Λ.Lifts Q σ x θ) (p : ∀ v, Λ.Path v r)
    (hs : |σ| = 1) (he : ∑ v, ψ v = ∑ v, θ v)
    (hθ : ∑ v, f (θ v) < a) (hψ : ∑ v, f (ψ v) < a) (hf : ConvexPhase f) :
    ∃ y, Λ.Lifts Q σ y ψ ∧ ConnectedBelow (Λ.phaseAction Q hf) a x y := by
  let q (v : V) := σ * (ψ v - θ v)
  have hq : ∑ v, q v = 0 := by simp only [q, ← mul_sum, sum_sub_distrib, he, sub_self, mul_zero]
  obtain ⟨u, hu, hu₀, hqu⟩ := circleDivergence_motion p x hq
  let w (t : ℝ) (v : V) := (1 - t) * θ v + t * ψ v
  have hw (t : ℝ) : Λ.Lifts Q σ (u t) (w t) := by
    intro v
    rw [phaseField, hqu, ← mul_assoc, ← phaseField, h, ← Circle.exp_add]
    congr 1
    unfold w q
    ring
  refine ⟨u 1, by simpa [w] using hw 1, ?_⟩
  rw [← hu₀]
  refine ConnectedBelow.of_curve isPreconnected_Icc hu.continuousOn ?_
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  intro t ht
  refine ((hw t).cost hf hs).trans_lt ?_
  have he (v) : f (w t v) ≤ (1 - t) * f (θ v) + t * f (ψ v) :=
    hf.convex.2 (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel _ _)
  refine (sum_le_sum (s := univ) fun v _ ↦ he v).trans_lt ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  rcases ht.1.eq_or_lt with ht₀ | ht₀
  · simpa [← ht₀] using hθ
  · linarith only [mul_le_mul_of_nonneg_left hθ.le (sub_nonneg.mpr ht.2),
      mul_lt_mul_of_pos_left hψ ht₀]

omit [DecidableEq V] in
private theorem uniform_sum {t : ℝ} (r : V) :
    (∑ _v : V, t / Fintype.card V) = t := by
  have hn : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty V from ⟨r⟩)
  rw [sum_const, nsmul_eq_mul, card_univ, mul_div_cancel₀ _ hn.ne']

private theorem Lifts.to_uniform (h : Λ.Lifts Q σ x θ) (p : ∀ v, Λ.Path v r)
    (hs : |σ| = 1) (he : ∑ v, θ v = σ * Φ) (hθ : ∑ v, f (θ v) < a)
    (hz : ∀ v, Λ.phaseField Q z v = Circle.exp (Φ / Fintype.card V))
    (hf : ConvexPhase f) : ConnectedBelow (Λ.phaseAction Q hf) a z x := by
  have hc := hf.uniformCost_le_sum univ θ
  rw [card_univ, he] at hc
  obtain ⟨y, hy, hxy⟩ := h.interpolate p hs (ψ := fun _ ↦ σ * Φ / Fintype.card V)
    ((uniform_sum r).trans he.symm) (hf := hf) hθ
    (by rw [sum_const, nsmul_eq_mul, card_univ]; exact hc.trans_lt hθ)
  have he' : Λ.phaseField Q y = Λ.phaseField Q z := by
    funext v
    rw [hy, hz, ← mul_div_assoc, ← mul_assoc, ← pow_two, ← sq_abs, hs, one_pow, one_mul]
  exact ((phaseField_connected p he' hxy.finish).symm).trans hxy.symm

omit [DecidableEq V] [Fintype E] [Fintype V] in
private theorem winding_sign {s : ℝ} (he : Circle.exp s = Circle.exp Φ) :
    ∃ (σ : ℝ) (k : ℕ), |σ| = 1 ∧ σ * s = σ * Φ + (k : ℝ) * (2 * π) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp he
  rcases le_total 0 k with h | h
  · refine ⟨1, k.toNat, abs_one, ?_⟩
    rw [one_mul, one_mul, ← Int.cast_natCast, Int.toNat_of_nonneg h, hk]
  · refine ⟨-1, (-k).toNat, by simp, ?_⟩
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (neg_nonneg.mpr h), Int.cast_neg]
    linarith

private theorem phase_lifts (Λ : Lattice V E) (hf : ConvexPhase f)
    (hQ : ∏ v, Q v = Circle.exp Φ) (x : E → Circle) :
    ∃ (σ : ℝ) (θ : V → ℝ) (k : ℕ), |σ| = 1 ∧ Λ.Lifts Q σ x θ ∧
      (∑ v, θ v) = σ * Φ + (k : ℝ) * (2 * π) ∧ ∑ v, f (θ v) = Λ.phaseAction Q hf x := by
  obtain ⟨σ, k, hs, hk⟩ := winding_sign ((Λ.exp_phaseSum Q x).trans hQ)
  let θ (v : V) := σ * (Λ.phaseField Q x v : ℂ).arg
  refine ⟨σ, θ, k, hs, fun v ↦ ?_, ?_, ?_⟩
  · unfold θ
    rw [← mul_assoc, ← pow_two, ← sq_abs, hs, one_pow, one_mul, Circle.exp_arg]
  · unfold θ
    rw [← mul_sum]
    exact hk
  · rw [phaseAction_eq]
    refine sum_congr rfl fun v _ ↦ ?_
    unfold θ
    rw [← hf.map_abs (σ * _), abs_mul, hs, one_mul, hf.map_abs]

/-- Remove one winding at a time. A continuous passage and a jump
passage differ only in the size of the set that can take the slip. -/
private theorem phase_passage (p : ∀ v, Λ.Path v r) (hf : ConvexPhase f)
    (hQ : ∏ v, Q v = Circle.exp Φ) (hΦ : |Φ| ≤ π)
    (hz : ∀ v, Λ.phaseField Q z v = Circle.exp (Φ / Fintype.card V))
    {S : Finset V} (hm : 0 < #S) (hn : 2 * #S ≤ Fintype.card V)
    (ha : Λ.phaseAction Q hf x + slipDepth f (Fintype.card V) #S Φ < a)
    (R : (E → Circle) → (E → Circle) → Prop)
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    (hmove : ∀ {x y}, ConnectedBelow (Λ.phaseAction Q hf) a x y → R x y)
    (hstep : ∀ {σ : ℝ} {u v : V → ℝ} {y : E → Circle},
      |σ| = 1 → Λ.Lifts Q σ y u → (∀ i, v i = u i - if i ∈ S then 2 * π / #S else 0) →
      (∑ i, f (u i)) < a → (∑ i, f (v i)) < a → ∃ w, Λ.Lifts Q σ w v ∧ R w y) :
    R z x := by
  let n : ℝ := Fintype.card V
  let D := slipDepth f n #S Φ
  have h₀ : 0 < n := by unfold n; exact_mod_cast (by omega : 0 < Fintype.card V)
  have hD : 0 ≤ D := hf.slipDepth_nonneg (by positivity)
    (show (#S : ℝ) < n by unfold n; exact_mod_cast (by omega : #S < Fintype.card V)) _
  obtain ⟨σ, θ, k, hs, hx, ht, hc⟩ := phase_lifts Λ hf hQ x
  have hσ : |σ * Φ| ≤ π := by rw [abs_mul, hs, one_mul]; exact hΦ
  let t (k : ℕ) := σ * Φ + (k : ℝ) * (2 * π)
  have hb : uniformCost f n (t k) + D < a := by
    have hh := hf.uniformCost_le_sum univ θ
    rw [card_univ, ht, hc] at hh
    exact lt_of_le_of_lt (add_le_add hh le_rfl) ha
  have hθ : ∑ i, f (θ i) < a := by
    rw [hc]
    exact lt_of_le_of_lt (le_add_of_nonneg_right hD) ha
  clear ha hc
  change ∑ i, θ i = t k at ht
  induction k generalizing x θ with
  | zero =>
    simp only [t, Nat.cast_zero, zero_mul, add_zero] at ht
    exact hmove (hx.to_uniform p hs ht hθ hz hf)
  | succ k ih =>
    have hdiff : t (k + 1) = t k + 2 * π := by simp [t]; ring
    have htk : -π ≤ t k := (abs_le.mp hσ).1.trans
      (le_add_of_nonneg_right (by positivity))
    have hm' : 2 * π - |Φ| ≤ t (k + 1) := by
      have hh : -|Φ| ≤ σ * Φ := by simpa [abs_mul, hs] using neg_abs_le (σ * Φ)
      rw [hdiff]
      unfold t
      linarith only [hh, show 0 ≤ (k : ℝ) * (2 * π) by positivity]
    obtain ⟨u, v, hu, hv, huv, hcost, hhigh⟩ := hf.exists_slip hm hn hm'
    have hua := hhigh.trans_lt hb
    have hva := hcost.trans_lt hua
    obtain ⟨y, hy, hxy⟩ := hx.interpolate p hs (hu.trans ht.symm) hθ hua hf
    obtain ⟨w, hw, hwy⟩ := hstep hs hy huv hua hva
    have ht' : |t k| ≤ |t (k + 1)| := by
      rw [hdiff, abs_of_nonneg (show 0 ≤ t k + 2 * π by linarith [pi_pos]), abs_le]
      constructor <;> linarith [pi_pos]
    have hb' := lt_of_le_of_lt (add_le_add (hf.uniformCost_mono h₀.le ht') (le_refl D)) hb
    have hh : (∑ i, v i) = t k := by rw [hv, hdiff, add_sub_cancel_right]
    exact htrans (htrans (ih v hw hb' hva hh) hwy) (hmove hxy.symm)

/-- Continuous motion crosses the cut at a single coordinate. -/
theorem continuousPasses_phaseAction (p : ∀ v, Λ.Path v r) (hf : ConvexPhase f)
    (hn : 2 ≤ Fintype.card V) (hQ : ∏ v, Q v = Circle.exp Φ) (hΦ : |Φ| ≤ π)
    (hz : ∀ v, Λ.phaseField Q z v = Circle.exp (Φ / Fintype.card V)) :
    ContinuousPasses (Λ.phaseAction Q hf) z (slipDepth f (Fintype.card V) 1 Φ) := by
  intro x a ha
  refine phase_passage p hf hQ hΦ hz (S := {r}) (by simp) (by simpa using hn)
    (by simpa using ha) (ConnectedBelow (Λ.phaseAction Q hf) a)
    (fun h h' ↦ h.trans h') (fun h ↦ h) ?_
  intro σ u v y hs hy he hu _
  refine ⟨y, ?_, ConnectedBelow.refl ((hy.cost hf hs).trans_lt hu)⟩
  intro i
  rw [hy, he, mul_sub, Circle.exp_sub]
  by_cases hi : i = r
  · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hs with hs | hs <;>
      simp [hi, hs, Circle.exp_two_pi, Circle.exp_neg]
  · simp [hi]

omit [Fintype E] [Fintype V] [DecidableEq V] in
private theorem eq_of_loops {u w : V} (p : Λ.Path u w) (h : ∀ e, Λ.src e = Λ.dst e) : u = w := by
  induction p with
  | nil _ => rfl
  | forward e _ ih => exact (h e).trans ih
  | backward e _ ih => exact (h e).symm.trans ih

omit [Fintype E] [DecidableEq V] in
theorem exists_phase_edge (p : ∀ v, Λ.Path v r) (hn : 2 ≤ Fintype.card V) :
    ∃ e, Λ.src e ≠ Λ.dst e := by
  classical
  obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card
    (show #{r} < #(univ : Finset V) by rw [card_univ, card_singleton]; omega)
  by_contra! h
  exact hv (mem_singleton.mpr (eq_of_loops (p v) h))

omit [Fintype E] [Fintype V] [DecidableEq V] in
private theorem half_turn_inv (hs : |σ| = 1) :
    (Circle.exp (σ * π))⁻¹ = Circle.exp (σ * π) := by
  apply inv_eq_iff_mul_eq_one.mpr
  rw [← Circle.exp_add, show σ * π + σ * π = σ * (2 * π) by ring]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hs with hs | hs <;>
    simp [hs, Circle.exp_two_pi, Circle.exp_neg]

/-- A single link update can reverse two half-angle phases at once. -/
theorem passes_phaseAction (p : ∀ v, Λ.Path v r) (hf : ConvexPhase f)
    (hn : 4 ≤ Fintype.card V) (hQ : ∏ v, Q v = Circle.exp Φ) (hΦ : |Φ| ≤ π)
    (hz : ∀ v, Λ.phaseField Q z v = Circle.exp (Φ / Fintype.card V)) :
    Passes (Λ.phaseAction Q hf) z (slipDepth f (Fintype.card V) 2 Φ) := by
  classical
  obtain ⟨e, he⟩ := exists_phase_edge p (by omega : 2 ≤ Fintype.card V)
  intro x a ha
  refine phase_passage p hf hQ hΦ hz (S := {Λ.src e, Λ.dst e}) (by simp [card_pair he])
    (by simpa [card_pair he] using hn) (by simpa [card_pair he] using ha)
    (Reach (Λ.phaseAction Q hf) a) (fun h h' ↦ h.trans h') (fun h ↦ h.reach) ?_
  intro σ u v y hs hy huv hu hv
  let w := y * Pi.mulSingle e (Circle.exp (σ * π))
  have hw : Λ.Lifts Q σ w v := by
    intro i
    rw [show Λ.phaseField Q w i = Λ.phaseField Q y i *
      Λ.circleDivergence i (Pi.mulSingle e (Circle.exp (σ * π))) by
        unfold w
        rw [phaseField, phaseField, map_mul, mul_assoc],
      hy, circleDivergence_mulSingle, huv, card_pair he, Nat.cast_ofNat,
      mul_sub, Circle.exp_sub, mul_div_cancel_left₀ π (by norm_num : (2 : ℝ) ≠ 0)]
    by_cases h₁ : i = Λ.src e
    · simp [h₁, he.symm, div_eq_mul_inv, half_turn_inv hs]
    by_cases h₂ : i = Λ.dst e
    · simp [h₂, he, div_eq_mul_inv]
    simp [h₁, h₂, Ne.symm h₁, Ne.symm h₂]
  refine ⟨w, hw, (Reach.refl ((hw.cost hf hs).trans_lt hv)).step
    ((hy.cost hf hs).trans_lt hu) e ?_⟩
  intro i hi
  simp [w, Pi.mulSingle_eq_of_ne (show i ≠ e by simpa using hi)]

end Passage

section Obstruction

omit [DecidableEq V] [Fintype E] [Fintype V] in
private theorem separated_lifts {s t : ℝ} (h : Circle.exp s = Circle.exp t) (hne : s ≠ t) :
    2 * π ≤ |s - t| := by
  have he : Circle.exp (s - t) = Circle.exp 0 := by
    rw [Circle.exp_sub, h, div_self', Circle.exp_zero]
  rcases winding_alternative he with he' | he'
  · exact (hne (sub_eq_zero.mp he')).elim
  · simpa using he'

theorem phaseSum_uniform (r : V)
    (hx : ∀ v, Λ.phaseField Q x v = Circle.exp (t / Fintype.card V))
    (ht : |t / Fintype.card V| < π) : Λ.phaseSum Q x = t := by
  have hh (v) : (Λ.phaseField Q x v : ℂ).arg = t / Fintype.card V := by
    by_contra hn
    have he := separated_lifts ((Circle.exp_arg _).trans (hx v)) hn
    linarith only [ht, he, Complex.abs_arg_le_pi (Λ.phaseField Q x v),
      abs_sub (Λ.phaseField Q x v : ℂ).arg (t / Fintype.card V)]
  simp only [phaseSum, hh, uniform_sum r]

private theorem phase_sum_lt {S : Finset V} (hm : 0 < #S) (hn : 2 * #S ≤ Fintype.card V)
    (hQ : ∏ v, Q v = Circle.exp Φ) (hΦ : |Φ| ≤ π)
    (hx : Λ.phaseAction Q hf x < slipHeight f (Fintype.card V) #S Φ) :
    |∑ v ∈ S, (Λ.phaseField Q x v : ℂ).arg| < π := by
  rw [phaseAction_eq] at hx
  exact hf.sum_lt_pi hm hn hΦ ((Λ.exp_phaseSum Q x).trans hQ) hx

/-- Along continuous motion the sum of principal angles is conserved
until the single-angle height has been reached. -/
theorem phaseSum_eq_of_connectedBelow (hn : 2 ≤ Fintype.card V)
    (hQ : ∏ v, Q v = Circle.exp Φ) (hΦ : |Φ| ≤ π)
    (h : ConnectedBelow (Λ.phaseAction Q hf) (slipHeight f (Fintype.card V) 1 Φ) x y) :
    Λ.phaseSum Q x = Λ.phaseSum Q y := by
  obtain ⟨s, hs, hx, hy, hh⟩ := h
  have hc : ContinuousOn (Λ.phaseSum Q) s := by
    refine continuousOn_finsetSum _ fun v _ z hz ↦ ?_
    have hv := phase_sum_lt (S := {v}) (by simp) (by simpa using hn) hQ hΦ
      (Λ := Λ) (hf := hf) (x := z) (by simpa using hh z hz)
    rw [sum_singleton] at hv
    have ho := Complex.mem_slitPlane_iff_arg.mpr
      ⟨(abs_lt.mp hv).2.ne, Circle.coe_ne_zero _⟩
    exact ((Complex.continuousAt_arg ho).comp (f := fun w ↦ (Λ.phaseField Q w v : ℂ))
      (continuous_subtypeVal.comp (Λ.continuous_phaseField Q v)).continuousAt).continuousWithinAt
  by_contra hn'
  have ht (z) : Circle.exp (Λ.phaseSum Q z) = Circle.exp (Λ.phaseSum Q x) := by
    rw [exp_phaseSum, exp_phaseSum]
  have hd := separated_lifts (ht y) (Ne.symm hn')
  let g (u) := |Λ.phaseSum Q u - Λ.phaseSum Q x|
  obtain ⟨z, _, hz⟩ := hs.intermediate_value hx hy
    (show ContinuousOn g s from (hc.sub continuousOn_const).abs)
    (show π ∈ Set.Icc (g x) (g y) from ⟨by simp [g, pi_pos.le], by unfold g; linarith [pi_pos]⟩)
  unfold g at hz
  have he : Λ.phaseSum Q z ≠ Λ.phaseSum Q x := by
    intro he
    rw [he, sub_self, abs_zero] at hz
    exact pi_pos.ne hz
  linarith only [hz, separated_lifts (ht z) he, pi_pos]

omit [Fintype V] in
theorem phaseField_eq_off {e : E} (he : AgreeOff {e} x y)
    (v : V) (hv : Λ.src e = v ↔ Λ.dst e = v) : Λ.phaseField Q x v = Λ.phaseField Q y v := by
  classical
  have hy : y = x * Pi.mulSingle e (y e / x e) := by
    funext i
    by_cases hi : i = e
    · simp [hi]
    · simp [Pi.mulSingle_eq_of_ne hi, he i (by simpa using hi)]
  have hh : Λ.circleDivergence v y = Λ.circleDivergence v x := by
    rw [hy, map_mul, circleDivergence_mulSingle]
    simp only [hv, div_self', mul_one]
  rw [phaseField, phaseField, hh]

private theorem phaseSum_eq_of_update {e : E} (hn : 4 ≤ Fintype.card V)
    (hQ : ∏ v, Q v = Circle.exp Φ) (hΦ : |Φ| ≤ π) (he : AgreeOff {e} x y)
    (hx : Λ.phaseAction Q hf x < slipHeight f (Fintype.card V) 2 Φ)
    (hy : Λ.phaseAction Q hf y < slipHeight f (Fintype.card V) 2 Φ) :
    Λ.phaseSum Q x = Λ.phaseSum Q y := by
  by_cases hlo : Λ.src e = Λ.dst e
  · unfold phaseSum
    exact sum_congr rfl fun v _ ↦ congrArg (fun z : Circle ↦ (z : ℂ).arg)
      (phaseField_eq_off he v (by rw [hlo]))
  let S : Finset V := {Λ.src e, Λ.dst e}
  have hS : #S = 2 := card_pair hlo
  let g (w : E → Circle) (v : V) := (Λ.phaseField Q w v : ℂ).arg
  have hl (w) (h : Λ.phaseAction Q hf w < slipHeight f (Fintype.card V) 2 Φ) :
      |∑ i ∈ S, g w i| < π :=
    phase_sum_lt (S := S) (by omega) (by omega) hQ hΦ (hf := hf) (by simpa [hS] using h)
  have ho : ∑ v ∈ Sᶜ, g x v = ∑ v ∈ Sᶜ, g y v := by
    refine sum_congr rfl fun v hv ↦ ?_
    have hv' : v ≠ Λ.src e ∧ v ≠ Λ.dst e := by simpa [S] using hv
    unfold g
    rw [phaseField_eq_off (Λ := Λ) he v (by simp [hv'.1.symm, hv'.2.symm])]
  by_contra h
  have hh := separated_lifts ((Λ.exp_phaseSum Q x).trans (Λ.exp_phaseSum Q y).symm) h
  change 2 * π ≤ |(∑ i, g x i) - ∑ i, g y i| at hh
  rw [← sum_add_sum_compl S (g x), ← sum_add_sum_compl S (g y), ho,
    add_sub_add_right_eq_sub] at hh
  linarith only [hl x hx, hl y hy, abs_sub (∑ i ∈ S, g x i) (∑ i ∈ S, g y i), hh]

/-- An arbitrary link jump can only change the winding if one of
its endpoints in configuration space reaches the two-angle height. -/
theorem phaseSum_eq_of_reach (hn : 4 ≤ Fintype.card V)
    (hQ : ∏ v, Q v = Circle.exp Φ) (hΦ : |Φ| ≤ π)
    (h : Reach (Λ.phaseAction Q hf) (slipHeight f (Fintype.card V) 2 Φ) x y) :
    Λ.phaseSum Q x = Λ.phaseSum Q y := by
  induction h with
  | refl _ => rfl
  | step h hy _ he ih => exact ih.trans (phaseSum_eq_of_update hn hQ hΦ he h.finish hy)

end Obstruction

/-- A least-cost uniform winding different from the chosen ground winding.
The two costs may tie, for instance at total phase `-1`. -/
theorem exists_phase_competitor (p : ∀ v, Λ.Path v r) (hf : ConvexPhase f)
    (hn : 3 ≤ Fintype.card V) (hQ : ∏ v, Q v = Circle.exp Φ) (hΦ : |Φ| ≤ π)
    (hz : ∀ v, Λ.phaseField Q z v = Circle.exp (Φ / Fintype.card V)) :
    ∃ x, Λ.phaseSum Q z ≠ Λ.phaseSum Q x ∧
      Λ.phaseAction Q hf x = uniformCost f (Fintype.card V) (2 * π - |Φ|) := by
  have he : ∃ t, t ≠ Φ ∧ Circle.exp t = Circle.exp Φ ∧ |t| = 2 * π - |Φ| := by
    rcases le_total 0 Φ with hp | hp
    · rw [abs_of_nonneg hp] at hΦ ⊢
      refine ⟨Φ - 2 * π, by linarith [pi_pos], by rw [Circle.exp_sub,
        Circle.exp_two_pi, div_one], ?_⟩
      rw [abs_of_nonpos (by linarith [pi_pos] : Φ - 2 * π ≤ 0)]
      ring
    · rw [abs_of_nonpos hp] at hΦ ⊢
      exact ⟨Φ + 2 * π, by linarith [pi_pos], Circle.periodic_exp _,
        by rw [abs_of_nonneg (by linarith [pi_pos] : 0 ≤ Φ + 2 * π)]; ring⟩
  obtain ⟨t, ht, ht', he⟩ := he
  obtain ⟨x, hx⟩ := exists_uniform_phase p (hQ.trans ht'.symm)
  have hn' : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hh (s : ℝ) (hs : |s| ≤ 2 * π) : |s / Fintype.card V| < π := by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ _),
      div_lt_iff₀ (by linarith : (0 : ℝ) < Fintype.card V)]
    linarith only [hs, mul_le_mul_of_nonneg_left hn' pi_pos.le, pi_pos]
  have hu := hh t (by rw [he]; exact sub_le_self _ (abs_nonneg _))
  refine ⟨x, ?_, ?_⟩
  · rw [phaseSum_uniform r hz (hh Φ (by linarith [pi_pos])), phaseSum_uniform r hx hu]
    exact ht.symm
  · rw [phaseAction_uniform hf hx hu.le, ← he, hf.uniformCost_abs]

/-- Exact continuous activation for arbitrary backgrounds and convex
costs on a connected graph. -/
theorem continuousDepth_phaseAction (p : ∀ v, Λ.Path v r) (hf : ConvexPhase f)
    (hn : 3 ≤ Fintype.card V) (hQ : ∏ v, Q v = Circle.exp Φ) (hΦ : |Φ| ≤ π)
    (hz : ∀ v, Λ.phaseField Q z v = Circle.exp (Φ / Fintype.card V)) :
    continuousDepth (Λ.phaseAction Q hf) z = slipDepth f (Fintype.card V) 1 Φ := by
  have hn' : 2 ≤ Fintype.card V := by omega
  refine le_antisymm ((continuousDepth_spec _ _).2
    (continuousPasses_phaseAction p hf hn' hQ hΦ hz)) ?_
  obtain ⟨x, hx, he⟩ := exists_phase_competitor p hf hn hQ hΦ hz
  rw [slipDepth, ← he]
  exact le_continuousDepth_of_not_connectedBelow
    (fun h ↦ hx (phaseSum_eq_of_connectedBelow hn' hQ hΦ h))

/-- Exact single-link heat-bath activation. Only two angles must
share a half turn, independently of the geometry of the graph. -/
theorem depth_phaseAction (p : ∀ v, Λ.Path v r) (hf : ConvexPhase f)
    (hn : 4 ≤ Fintype.card V) (hQ : ∏ v, Q v = Circle.exp Φ) (hΦ : |Φ| ≤ π)
    (hz : ∀ v, Λ.phaseField Q z v = Circle.exp (Φ / Fintype.card V)) :
    depth (Λ.phaseAction Q hf) z = slipDepth f (Fintype.card V) 2 Φ := by
  refine le_antisymm ((depth_spec _ _).2 (passes_phaseAction p hf hn hQ hΦ hz)) ?_
  obtain ⟨x, hx, he⟩ := exists_phase_competitor p hf (by omega) hQ hΦ hz
  rw [slipDepth, ← he]
  exact le_depth_of_not_reach (fun h ↦ hx (phaseSum_eq_of_reach hn hQ hΦ h))

private theorem phase_minimal (hf : ConvexPhase f) (hn : 1 ≤ Fintype.card V)
    (hQ : ∏ v, Q v = Circle.exp Φ) (hΦ : |Φ| ≤ π)
    (hz : ∀ v, Λ.phaseField Q z v = Circle.exp (Φ / Fintype.card V)) (x : E → Circle) :
    Λ.phaseAction Q hf z ≤ Λ.phaseAction Q hf x := by
  have hn' : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hh : |Φ / Fintype.card V| ≤ π := by
    rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ _)]
    exact (div_le_self (abs_nonneg _) hn').trans hΦ
  rw [phaseAction_uniform hf hz hh]
  exact uniformCost_le_phaseAction hf hQ hΦ Λ x

/-- **Two exact Arrhenius laws on every fixed connected graph.**
Set `θ = 0` for tensorization and `θ = 1` for modified log-Sobolev.
Both angular rates may use any class containing observables of the
vertex phases, closed under addition of constants. The background
and graph are fixed as the coupling tends to infinity. -/
theorem tendsto_log_phase_rates_of_scales [DecidableEq E]
    (p : ∀ v, Λ.Path v r) (hf : ConvexPhase f) (hn : 4 ≤ Fintype.card V)
    (hQ : ∏ v, Q v = Circle.exp Φ) (hΦ : |Φ| ≤ π)
    (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    {ι : Type*} {l : Filter ι} {β : ι → ℝ} {W : ι → Weight E Circle}
    (hb : Tendsto β l atTop) (hw : Scales (Λ.phaseAction Q hf) β W l)
    {θ : ℝ} (hθ : 0 ≤ θ) {S : ι → Set C(E → Circle, ℝ)}
    (hS : ∀ᶠ i in l, fiberTests (Λ.phaseField Q) ⊆ S i)
    (hs : ∀ᶠ i in l, ∀ f ∈ S i, ∀ c, ContinuousMap.const _ c + f ∈ S i) :
    let j := 𝓝 (-slipDepth f (Fintype.card V) 2 Φ)
    let g := 𝓝 (-slipDepth f (Fintype.card V) 1 Φ)
    Tendsto (fun i ↦ Real.log ((W i).gapL2 (fun _ ↦ ν)) / β i) l j ∧
    Tendsto (fun i ↦ Real.log ((W i).entropyRate (fun _ ↦ ν) univ θ) / β i) l j ∧
    Tendsto (fun i ↦ Real.log ((W i).gradientGap ν (S i)) / β i) l g ∧
    Tendsto (fun i ↦ Real.log ((W i).gradientEntropyRate ν (S i)) / β i) l g := by
  obtain ⟨z, hz⟩ := exists_uniform_phase p hQ
  have hmin := phase_minimal hf (by omega) hQ hΦ hz
  obtain ⟨x, hx, _⟩ := exists_phase_competitor p hf (by omega) hQ hΦ hz
  have hne : Λ.phaseField Q z ≠ Λ.phaseField Q x := by
    intro he
    exact hx (by unfold phaseSum; rw [he])
  obtain ⟨e, he⟩ := Function.ne_iff.mp (show z ≠ x from fun h ↦ hne (congrArg _ h))
  have : Nonempty E := ⟨e⟩
  have : Nontrivial Circle := ⟨z e, x e, he⟩
  have h := (phaseField_quotient p Q hf).gradientBounds ν hmin ⟨x, hne⟩
  dsimp only
  rw [← depth_phaseAction p hf hn hQ hΦ hz,
    ← continuousDepth_phaseAction p hf (by omega) hQ hΦ hz]
  obtain ⟨h₁, h₂⟩ := hw.tendsto_log_jump_rates (fun _ ↦ ν) hb hmin hθ
  exact ⟨h₁, h₂, hw.tendsto_log_angular_rates ν hb h hS hs⟩

/-- The exact Boltzmann case. -/
theorem tendsto_log_phase_rates [DecidableEq E]
    (p : ∀ v, Λ.Path v r) (hf : ConvexPhase f) (hn : 4 ≤ Fintype.card V)
    (hQ : ∏ v, Q v = Circle.exp Φ) (hΦ : |Φ| ≤ π)
    (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    {ι : Type*} {l : Filter ι} {β : ι → ℝ} {W : ι → Weight E Circle}
    (hb : Tendsto β l atTop) (hw : ∀ᶠ i in l, ∃ c, Law (Λ.phaseAction Q hf) (β i) c (W i))
    {θ : ℝ} (hθ : 0 ≤ θ) {S : ι → Set C(E → Circle, ℝ)}
    (hS : ∀ᶠ i in l, fiberTests (Λ.phaseField Q) ⊆ S i)
    (hs : ∀ᶠ i in l, ∀ f ∈ S i, ∀ c, ContinuousMap.const _ c + f ∈ S i) :
    let j := 𝓝 (-slipDepth f (Fintype.card V) 2 Φ)
    let g := 𝓝 (-slipDepth f (Fintype.card V) 1 Φ)
    Tendsto (fun i ↦ Real.log ((W i).gapL2 (fun _ ↦ ν)) / β i) l j ∧
    Tendsto (fun i ↦ Real.log ((W i).entropyRate (fun _ ↦ ν) univ θ) / β i) l j ∧
    Tendsto (fun i ↦ Real.log ((W i).gradientGap ν (S i)) / β i) l g ∧
    Tendsto (fun i ↦ Real.log ((W i).gradientEntropyRate ν (S i)) / β i) l g := by
  exact tendsto_log_phase_rates_of_scales p hf hn hQ hΦ ν hb (Scales.of_law hb hw) hθ hS hs

end LGT.Lattice
