/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The activation energy of the cosine under a product constraint

The first nonzero uniform twist on `n` phases has angle `2π/n`. Moving
one phase forwards as the others move backwards reaches the barrier at
one angle `π - α` and `n - 1` angles `α = π/(n - 2)`. Larger uniform
twists have a smaller excess height along the same deformation.

Conversely the tangent line at `α` lies below the cosine cost on the
whole interval `[α - π, π - α]`. This bounds the action when any angle
first reaches the boundary of the interval.
-/

noncomputable section

open Real Set Filter Topology

namespace LGT.AngleModel

/-- Angle of the first nonzero homogeneous winding. -/
def turn (n : ℝ) : ℝ := 2 * π / n

/-- Angle on all but the distinguished face at the transition. -/
def saddleAngle (n : ℝ) : ℝ := π / (n - 2)

/-- Action at this transition. -/
def saddleHeight (n : ℝ) : ℝ := 2 + (n - 2) * (1 - Real.cos (saddleAngle n))

/-- Height above the first nonzero uniform state. For the nearest-neighbor
Kuramoto ring this is `(2π/K) ΔU(0)` of Berglund, Medvedev and Simpson,
arXiv:2412.15136v2, lines 1742–1759. The estimates below treat `n` as real. -/
def activation (n : ℝ) : ℝ := saddleHeight n - n * (1 - Real.cos (turn n))

/-- A lift of one phase by a full turn relative to the other phases,
parametrized by the amount subtracted from each of the other angles. -/
def slip (n θ t : ℝ) : ℝ :=
  1 - Real.cos (θ + (n - 1) * t) + (n - 1) * (1 - Real.cos (θ - t))

variable {n θ t : ℝ}

theorem angles (hn : 4 ≤ n) :
    0 < saddleAngle n ∧ saddleAngle n ≤ turn n ∧ turn n ≤ π / 2 := by
  have hn' : 0 < n := by linarith
  have h : 0 < n - 2 := by linarith
  unfold saddleAngle turn
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ h hn']
    linarith only [mul_le_mul_of_nonneg_left hn Real.pi_pos.le]
  · rw [div_le_iff₀ hn']
    linarith only [mul_le_mul_of_nonneg_left hn Real.pi_pos.le]

theorem turn_pos (hn : 4 ≤ n) : 0 < turn n :=
  (angles hn).1.trans_le (angles hn).2.1

theorem mul_turn (hn : 4 ≤ n) : n * turn n = 2 * π :=
  mul_div_cancel₀ _ (by linarith)

private theorem sin_order {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hs : a + b ≤ π) :
    Real.sin a ≤ Real.sin b := by
  rw [← sub_nonneg, Real.sin_sub_sin]
  exact mul_nonneg (mul_nonneg (by norm_num)
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])))
    (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith))

/-- The lower supporting line stays valid well beyond the convexity interval. -/
theorem cosine_tangent {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ π / 2) (ht : |t| ≤ π - a) :
    1 - Real.cos a + Real.sin a * (t - a) ≤ 1 - Real.cos t := by
  let f (u : ℝ) := 1 - Real.cos u - Real.sin a * u
  have hd (u : ℝ) : HasDerivAt f (Real.sin u - Real.sin a) u :=
    (((Real.hasDerivAt_cos u).const_sub 1).sub ((hasDerivAt_id' u).const_mul (Real.sin a))
      ).congr_deriv (by ring)
  have hc : Continuous f := by unfold f; fun_prop
  have hm : f a ≤ f |t| := by
    rcases le_total |t| a with h | h
    · have h' : AntitoneOn f (Icc 0 a) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc.continuousOn
          (fun u _ ↦ (hd u).hasDerivWithinAt) ?_
        intro u hu'
        obtain ⟨hl, hh⟩ := interior_subset hu'
        exact sub_nonpos.mpr (sin_order hl hh (by linarith))
      exact h' ⟨abs_nonneg _, h⟩ ⟨ha, le_rfl⟩ h
    · have h' : MonotoneOn f (Icc a (π - a)) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc.continuousOn
          (fun u _ ↦ (hd u).hasDerivWithinAt) ?_
        intro u hu'
        obtain ⟨hl, hh⟩ := interior_subset hu'
        exact sub_nonneg.mpr (sin_order ha hl (by linarith))
      exact h' ⟨le_rfl, h.trans ht⟩ ⟨h, ht⟩ h
  unfold f at hm
  rw [Real.cos_abs] at hm
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith)
  linarith only [hm, mul_le_mul_of_nonneg_left (le_abs_self t) hs]

private theorem slip_deriv (n θ t : ℝ) :
    HasDerivAt (slip n θ)
      ((n - 1) * 2 * Real.sin (n * t / 2) * Real.cos (θ + (n - 2) * t / 2)) t := by
  have h := hasDerivAt_id' t
  have hd := ((((h.const_mul (n - 1)).const_add θ).cos.const_sub 1).add
    (((h.const_sub θ).cos.const_sub 1).const_mul (n - 1)))
  refine hd.congr_deriv ?_
  calc
    _ = (n - 1) * (Real.sin (θ + (n - 1) * t) - Real.sin (θ - t)) := by ring
    _ = _ := by
      rw [Real.sin_sub_sin,
        show (θ + (n - 1) * t - (θ - t)) / 2 = n * t / 2 by ring,
        show (θ + (n - 1) * t + (θ - t)) / 2 = θ + (n - 2) * t / 2 by ring]
      ring

private def high (n θ : ℝ) : ℝ :=
  2 + (n - 2) * (1 - Real.cos ((n * θ - π) / (n - 2)))

private theorem slip_le_high (hn : 4 ≤ n) (hθ : turn n ≤ θ) (hu : θ ≤ π / 2)
    (ht : t ∈ Icc 0 (turn n)) : slip n θ t ≤ high n θ := by
  let u := (π - 2 * θ) / (n - 2)
  have hd : 0 < n - 2 := by linarith
  have hp : 0 < n := by linarith
  have h₀ : 0 < θ := (turn_pos hn).trans_le hθ
  have h₁ : 0 ≤ u := div_nonneg (by linarith) hd.le
  have h₂ : u ≤ turn n := by
    unfold u
    rw [div_le_iff₀ hd]
    linarith only [mul_turn hn, hθ, Real.pi_pos]
  have h₃ : (n - 2) * u = π - 2 * θ := mul_div_cancel₀ _ hd.ne'
  have he : slip n θ u = high n θ := by
    have h₄ : θ + (n - 1) * u = π - (θ - u) := by linarith only [h₃]
    have h₅ : (n * θ - π) / (n - 2) = θ - u :=
      (div_eq_iff hd.ne').mpr (by linarith only [h₃])
    rw [slip, high, h₄, h₅, Real.cos_pi_sub]
    ring
  have hc : Continuous (slip n θ) := by unfold slip; fun_prop
  have hs (v : ℝ) (hv : v ∈ Icc 0 (turn n)) :
      0 ≤ (n - 1) * 2 * Real.sin (n * v / 2) := by
    have hv' := mul_le_mul_of_nonneg_left hv.2 hp.le
    exact mul_nonneg (by linarith) (Real.sin_nonneg_of_nonneg_of_le_pi
      (div_nonneg (mul_nonneg hp.le hv.1) (by norm_num)) (by linarith only [hv', mul_turn hn]))
  rw [← he]
  rcases le_total t u with h | h
  · have hm : MonotoneOn (slip n θ) (Icc 0 u) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc.continuousOn
        (fun v _ ↦ (slip_deriv n θ v).hasDerivWithinAt) ?_
      intro v hv
      obtain ⟨hl, hh⟩ := interior_subset hv
      refine mul_nonneg (hs v ⟨hl, hh.trans h₂⟩)
        (Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_)
      · linarith only [Real.pi_pos, h₀, mul_nonneg hd.le hl]
      · linarith only [h₃, mul_le_mul_of_nonneg_left hh hd.le]
    exact hm ⟨ht.1, h⟩ ⟨h₁, le_rfl⟩ h
  · have hm : AntitoneOn (slip n θ) (Icc u (turn n)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc.continuousOn
        (fun v _ ↦ (slip_deriv n θ v).hasDerivWithinAt) ?_
      intro v hv
      obtain ⟨hl, hh⟩ := interior_subset hv
      have hv' := h₁.trans hl
      refine mul_nonpos_of_nonneg_of_nonpos (hs v ⟨hv', hh⟩)
        (Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_)
      · linarith only [h₃, mul_le_mul_of_nonneg_left hl hd.le]
      · linarith only [hu, hv', mul_turn hn, mul_le_mul_of_nonneg_left hh hp.le]
    exact hm ⟨le_rfl, h₂⟩ ⟨h, ht.2⟩ h

private theorem high_turn (hn : 4 ≤ n) : high n (turn n) = saddleHeight n := by
  rw [high, mul_turn hn, show 2 * π - π = π by ring]
  rfl

theorem activation_nonneg (hn : 4 ≤ n) : 0 ≤ activation n := by
  have h := slip_le_high hn le_rfl (angles hn).2.2 ⟨le_rfl, (turn_pos hn).le⟩
  rw [high_turn hn, slip, mul_zero, add_zero, sub_zero] at h
  unfold activation
  linarith only [h]

/-- Larger twists have smaller excess heights. -/
theorem slip_le (hn : 4 ≤ n) (hθ : turn n ≤ θ) (hu : θ ≤ π / 2)
    (ht : t ∈ Icc 0 (turn n)) :
    slip n θ t ≤ n * (1 - Real.cos θ) + activation n := by
  let B (x : ℝ) := high n x - n * (1 - Real.cos x)
  have hd : 0 < n - 2 := by linarith
  have hb (x : ℝ) : HasDerivAt B
      (n * (Real.sin ((n * x - π) / (n - 2)) - Real.sin x)) x := by
    have h := hasDerivAt_id' x
    have h' := ((((((h.const_mul n).sub_const π).div_const (n - 2)).cos.const_sub 1).const_mul
      (n - 2)).const_add 2).sub ((h.cos.const_sub 1).const_mul n)
    exact h'.congr_deriv (by field_simp)
  have hm : AntitoneOn B (Icc (turn n) (π / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (continuous_iff_continuousAt.mpr (fun x ↦ (hb x).continuousAt)).continuousOn
      (fun x _ ↦ (hb x).hasDerivWithinAt) ?_
    intro x hx
    obtain ⟨hl, hu⟩ := interior_subset hx
    have hx' : 0 ≤ (n * x - π) / (n - 2) := by
      refine div_nonneg ?_ hd.le
      linarith only [Real.pi_pos, mul_turn hn, mul_le_mul_of_nonneg_left hl
        (by linarith : 0 ≤ n)]
    have he : (n * x - π) / (n - 2) ≤ x := (div_le_iff₀ hd).mpr (by linarith)
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
      (sub_nonpos.mpr (sin_order hx' he (by linarith)))
  have h := hm ⟨le_rfl, (angles hn).2.2⟩ ⟨hθ, hu⟩ hθ
  unfold B at h
  rw [high_turn hn] at h
  unfold activation
  linarith only [h, slip_le_high hn hθ hu ht]

theorem activation_four : activation 4 = 0 := by
  have ht : turn 4 = π / 2 := by unfold turn; ring
  have ha : saddleAngle 4 = π / 2 := by unfold saddleAngle; ring
  norm_num [activation, saddleHeight, ht, ha, Real.cos_pi_div_two]

theorem activation_bounds (hn : 4 ≤ n) :
    2 - 2 * π ^ 2 / n ≤ activation n ∧ activation n ≤ 2 := by
  have hp : 0 < n := by linarith
  obtain ⟨ha, ht, hu⟩ := angles hn
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi ha.le (by linarith [Real.pi_pos]) ht
  unfold activation saddleHeight
  constructor
  · have he : n * (1 - Real.cos (turn n)) ≤ 2 * π ^ 2 / n := by
      refine (mul_le_mul_of_nonneg_left (by
        linarith only [Real.one_sub_sq_div_two_le_cos (x := turn n)] :
        1 - Real.cos (turn n) ≤ (turn n) ^ 2 / 2) hp.le).trans_eq ?_
      unfold turn
      field_simp
    linarith only [he, mul_nonneg (by linarith : 0 ≤ n - 2)
      (sub_nonneg.mpr (Real.cos_le_one (saddleAngle n)))]
  · linarith only [mul_le_mul_of_nonneg_left hc hp.le, Real.cos_le_one (saddleAngle n)]


/-- With at least one turn, if all angles stay in the allowed interval
and one reaches its endpoint, the saddle height is unavoidable. -/
theorem saddle_le {V : Type*} [Fintype V] (θ : V → ℝ) (hn : (4 : ℝ) ≤ Fintype.card V)
    (hθ : ∀ v, |θ v| ≤ π - saddleAngle (Fintype.card V)) (hs : 2 * π ≤ ∑ v, θ v)
    {j : V} (hj : |θ j| = π - saddleAngle (Fintype.card V)) :
    saddleHeight (Fintype.card V) ≤ ∑ v, (1 - Real.cos (θ v)) := by
  classical
  let n : ℝ := Fintype.card V
  let a := saddleAngle n
  obtain ⟨hp, ht, hu⟩ := angles hn
  have ha : (n - 2) * a = π := mul_div_cancel₀ _ (by unfold n; linarith)
  have hle : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi hp.le
    (by linarith only [ht, hu, pi_pos])
  have hm : 0 ≤ Real.sin a * ((∑ v, θ v) - (n - 1) * a - θ j) := by
    apply mul_nonneg hle
    have hh : |θ j| = π - a := hj
    linarith only [hs, ha, hh, le_abs_self (θ j)]
  let f (t : ℝ) := 1 - Real.cos a + Real.sin a * (t - a)
  have h (v : V) :
      f (θ v) + (if v = j then 1 + Real.cos a - f (θ j) else 0) ≤ 1 - Real.cos (θ v) := by
    by_cases hv : v = j
    · rw [ite_eq_left hv, hv, ← Real.cos_abs (θ j), hj, Real.cos_pi_sub]
      change f (θ j) + (1 + Real.cos a - f (θ j)) ≤ 1 - -Real.cos a
      linarith
    · rw [ite_eq_right hv, add_zero]
      exact cosine_tangent hp.le (ht.trans hu) (hθ v)
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ) (fun v _ ↦ h v))
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  unfold f
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib θ, Finset.sum_const,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
  change 2 + (n - 2) * (1 - Real.cos a) ≤ n * (1 - Real.cos a) +
    Real.sin a * ((∑ v, θ v) - n * a) + (1 + Real.cos a -
      (1 - Real.cos a + Real.sin a * (θ j - a)))
  linarith only [hm]


theorem tendsto_activation : Tendsto activation atTop (𝓝 2) := by
  have hl := (tendsto_const_nhds (x := (2 : ℝ))).sub
    ((show Tendsto (fun x : ℝ ↦ x) atTop atTop from tendsto_id).const_div_atTop (2 * π ^ 2))
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    ((eventually_ge_atTop 4).mono fun _ h ↦ (activation_bounds h).1)
    ((eventually_ge_atTop 4).mono fun _ h ↦ (activation_bounds h).2)


/-- Combine estimates at fixed size with a joint limit along every
sequence of growing systems. There need only be finitely many admissible
systems below any fixed size. The predicate records a failure. -/
theorem uniform_of_sequences {I : Type*} (V : I → ℕ) (D : I → Prop) (P : ℝ → I → Prop)
    (hf : ∀ k, {j | D j ∧ V j < k}.Finite)
    (hfixed : ∀ j, D j → ∀ b : ℕ → ℝ, Tendsto b atTop atTop → (∀ i, P (b i) j) → False)
    (hlarge : ∀ (b : ℕ → ℝ) (u : ℕ → I), Tendsto b atTop atTop →
      (∀ i, D (u i)) → Tendsto (fun i ↦ V (u i)) atTop atTop → (∀ i, P (b i) (u i)) → False) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b ≥ b₀, ∀ j, D j → ¬P b j := by
  have ht (j) (hj : D j) : ∃ r : ℝ, ∀ b ≥ r, ¬P b j := by
    by_contra! hn
    choose b hb hp using fun i : ℕ ↦ hn i
    exact hfixed j hj b (tendsto_atTop_mono hb tendsto_natCast_atTop_atTop) hp
  by_contra! hn
  choose b hb u hu hp using fun i : ℕ ↦ hn ((i : ℝ) + 1) (by positivity)
  have hl : Tendsto b atTop atTop := tendsto_atTop_mono
    (fun i ↦ (lt_add_one _).le.trans (hb i)) tendsto_natCast_atTop_atTop
  refine hlarge b u hl hu (tendsto_atTop.mpr ?_) hp
  intro k
  have := (hf k).fintype
  have he : ∀ᶠ i in atTop, ∀ j : {j // D j ∧ V j < k}, ¬P (b i) j := by
    refine eventually_all.mpr fun j ↦ ?_
    obtain ⟨r, hr⟩ := ht _ j.property.1
    exact (hl.eventually (eventually_ge_atTop r)).mono (fun i h ↦ hr _ h)
  filter_upwards [he] with i hi
  by_contra! h
  exact hi ⟨u i, hu i, h⟩ (hp i)

/-- Simultaneous convergence of the two gaps and two entropy rates.
The heat-bath entropy parameter distinguishes tensorization and MLSI. -/
theorem eventually_close_rates {ι : Type*} {l : Filter ι} {X₁ X₂ X₃ X₄ Y : ι → ℝ}
    {d ε : ℝ} (hε : 0 < ε) (h₁ : Tendsto X₁ l (𝓝 (-d))) (h₂ : Tendsto X₂ l (𝓝 (-d)))
    (h₃ : Tendsto X₃ l (𝓝 (-d))) (h₄ : Tendsto X₄ l (𝓝 (-d))) (hy : Tendsto Y l (𝓝 d)) :
    ∀ᶠ i in l, |X₁ i + Y i| < ε ∧ |X₂ i + Y i| < ε ∧
      |X₃ i + Y i| < ε ∧ |X₄ i + Y i| < ε := by
  have close {X : ι → ℝ} (hx : Tendsto X l (𝓝 (-d))) :
      ∀ᶠ i in l, |X i + Y i| < ε := by
    have h := hx.add hy
    rw [neg_add_cancel] at h
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp h ε hε
  exact (close h₁).and ((close h₂).and ((close h₃).and (close h₄)))

end LGT.AngleModel
