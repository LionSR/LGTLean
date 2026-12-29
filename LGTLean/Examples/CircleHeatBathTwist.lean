/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleHeatBath
import LGTLean.Gauge.PlanarTwist
import LGTLean.Net.AngleConcentration

/-!
# A finite-area upper bound for the periodic U(1) gap

The total charge changes by a full turn under a distributed flux insertion on
a rectangle whose plaquettes have low action. At least one of the two signs of the translation
costs at most the *quadratic* twist energy. This gives
a variance estimate with a finite-area correction, uniform over aspect ratios.
The exponential moment from Ginibre's inequality is used both for the small set
where the charge identity fails and for single-link updates across the barrier.
-/

noncomputable section

open Finset MeasureTheory Real

namespace LGT.CircleHeatBath

open HeatBath AngleModel

variable {β b : ℝ} {M N : ℕ} [NeZero M] [NeZero N]

private theorem central (f : Circle → ℝ) (g h : Circle) : f (h * g * h⁻¹) = f g := by
  rw [mul_comm h, mul_inv_cancel_right]

/-- Total regularized charge, including the orientation convention of the chart. -/
def totalCharge (M N : ℕ) [NeZero M] [NeZero N] (hb : b < 2) :
    C((ZMod M × ZMod N) × Bool → Circle, ℝ) :=
  ⟨torusPlaquetteSum (charge b), by
    rw [torusPlaquetteSum_eq_total (central _) (central action) (0 : ZMod M × ZMod N)]
    exact PlanarChart.continuous_total _ (continuous_charge hb)⟩

theorem charge_eq_total (hβ : 0 ≤ β) (hb : b < 2) (v : ZMod M × ZMod N) :
    ⇑(totalCharge M N hb) = ((wilson hβ).chart v).total (charge b) :=
  torusPlaquetteSum_eq_total (central _) (wilson hβ).central v

theorem wilson_eq_total (hβ : 0 ≤ β) (v : ZMod M × ZMod N)
    (x : (ZMod M × ZMod N) × Bool → Circle) :
    ((wilson hβ).torus M N).val x =
      Real.exp (β * (M * (N : ℝ) - ((wilson hβ).chart v).total action x)) := by
  have h := torusWeight_exp_eq (a := action) (c := 1)
    (w := fun z : Circle ↦ Real.exp (β * (z : ℂ).re)) (β := β) (by simp [action]) x
  rw [mul_one, torusPlaquetteSum_eq_total (central _)
    (w := fun z : Circle ↦ Real.exp (β * (z : ℂ).re)) (wilson hβ).central v] at h
  exact h

theorem wilson_eq_weight (hβ : 0 ≤ β) (v : ZMod M × ZMod N) :
    ⇑((wilson hβ).torus M N).val =
      weight ((wilson hβ).chart v).faceHom β (range M ×ˢ range N) := by
  funext x
  rw [((wilson hβ).chart v).weight_eq]
  change 1 * _ = _
  rw [one_mul]
  refine prod_congr rfl fun p _ ↦ ?_
  simp only [Circle.coe_inv_eq_conj, Complex.conj_re]
  rfl

/-- Exponential moment of the action on a set of faces. -/
def penalty (hβ : 0 ≤ β) (v : ZMod M × ZMod N) (D : Finset (ℕ × ℕ)) :
    C((ZMod M × ZMod N) × Bool → Circle, ℝ) :=
  ⟨fun x ↦ Real.exp (β * ((wilson hβ).chart v).faceSum action x D),
    (continuous_const.mul (PlanarChart.continuous_faceSum _ continuous_action D)).rexp⟩

theorem penalty_pos (hβ : 0 ≤ β) (v : ZMod M × ZMod N) (D : Finset (ℕ × ℕ)) (x) :
    0 < penalty hβ v D x := Real.exp_pos _

variable (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

theorem mass_penalty (hβ : 0 ≤ β) (hN : 2 ≤ N) (v : ZMod M × ZMod N)
    {D : Finset (ℕ × ℕ)} (hD : D ⊆ range M ×ˢ range N) :
    ((wilson hβ).torus M N).mass (fun _ ↦ ν) (penalty hβ v D) ≤
      cost β ^ #D * ((wilson hβ).torus M N).mass (fun _ ↦ ν) 1 := by
  let C := (wilson hβ).chart v
  let μ := Measure.pi (fun _ : (ZMod M × ZMod N) × Bool ↦ ν)
  have hsq (x : (ZMod M × ZMod N) × Bool → Circle) : ∃ y, y * y = x := by
    refine ⟨fun e ↦ Circle.exp ((x e : ℂ).arg / 2), ?_⟩
    funext e
    rw [Pi.mul_apply, ← Circle.exp_add, add_halves, Circle.exp_arg]
  change (∫ x, ((wilson hβ).torus M N).val x * penalty hβ v D x ∂μ) ≤
    cost β ^ #D * ∫ x, ((wilson hβ).torus M N).val x * 1 ∂μ
  rw [wilson_eq_weight hβ v]
  simp only [mul_one]
  exact exp_moment ν μ C.faceHom hsq C.continuous_faceHom hβ hD
    (fun i hi ↦ C.surjective_faceHom hN i (hD hi))
/-- Pairwise charge variations are charged to high-action endpoints. -/
theorem cost_pair (hβ : 0 ≤ β) (hb : b < 2) (p q r z : Circle)
    (h : p * q = r * z) :
    (charge b p + charge b q - (charge b r + charge b z)) ^ 2 ≤
      ((4 * π) ^ 2 * Real.exp (-(β * b))) * Real.exp (β * (action p + action q)) +
      ((4 * π) ^ 2 * Real.exp (-(β * b))) * Real.exp (β * (action r + action z)) := by
  have h' : |charge b p + charge b q - (charge b r + charge b z)| ≤ 4 * π := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (charge_bound b p), abs_le.mp (charge_bound b q),
      abs_le.mp (charge_bound b r), abs_le.mp (charge_bound b z)]
  have hs := pow_le_pow_left₀ (abs_nonneg _) h' 2
  rw [sq_abs] at hs
  have hc {a : ℝ} (ha : b ≤ a) :
      (4 * π) ^ 2 ≤ ((4 * π) ^ 2 * Real.exp (-(β * b))) * Real.exp (β * a) := by
    rw [mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr
      (by linarith only [mul_le_mul_of_nonneg_left ha hβ]))
  by_cases h₁ : action p + action q < b
  · by_cases h₂ : action r + action z < b
    · rw [pair_charge hb (charge_eq hb) _ _ h₁, pair_charge hb (charge_eq hb) _ _ h₂, h,
        sub_self, sq, zero_mul]
      positivity
    exact hs.trans (le_add_of_nonneg_of_le (by positivity) (hc (le_of_not_gt h₂)))
  exact hs.trans (le_add_of_le_of_nonneg (hc (le_of_not_gt h₁)) (by positivity))

/-- A single heat-bath update can change total charge only if its pair has
joint action at least `b` at one endpoint. -/
theorem energy_link_le (hβ : 0 ≤ β) (hb : b < 2) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (e : (ZMod M × ZMod N) × Bool) :
    ((wilson hβ).torus M N).energy (fun _ ↦ ν) {e} (totalCharge M N hb) ≤
      ((4 * π) ^ 2 * Real.exp (-(β * b)) * cost β ^ 2) *
        ((wilson hβ).torus M N).mass (fun _ ↦ ν) 1 := by
  let W := (wilson hβ).torus M N
  obtain ⟨v, he⟩ := exists_chart_of_link (w := fun z : Circle ↦ Real.exp (β * (z : ℂ).re))
    (wilson hβ).central e
  let C := (wilson hβ).chart v
  obtain ⟨D, hD, hd, _, p, q, hpair⟩ := C.link_faces hM hN he
  let B := (4 * π) ^ 2 * Real.exp (-(β * b))
  refine le_trans (W.energy_le_of_endpoints (fun _ ↦ ν) (g := B • penalty hβ v D) ?_) ?_
  · intro x y hxy
    have hp := hpair x
    have hx := hp x (fun _ _ ↦ rfl)
    have hy := hp y hxy
    rw [charge_eq_total hβ hb v, ← neg_sub, (hy _ (central (charge b))).1, neg_sub,
      (hx _ (central (charge b))).2, (hy _ (central (charge b))).2]
    change _ ≤ B * Real.exp (β * C.faceSum action x D) + B * Real.exp (β * C.faceSum action y D)
    rw [(hx _ (central action)).2, (hy _ (central action)).2]
    exact cost_pair hβ hb _ _ _ _ (by group)
  · rw [map_smul, smul_eq_mul, mul_assoc B (cost β ^ 2)]
    have hm := mass_penalty ν hβ hN v hD
    rw [hd] at hm
    exact mul_le_mul_of_nonneg_left hm (by unfold B; positivity)

private theorem exists_exception (hβ : 0 ≤ β) (hN : 2 ≤ N) (v : ZMod M × ZMod N)
    {D : Finset (ℕ × ℕ)} (hD : D ⊆ range M ×ˢ range N)
    (h : (#D : ℝ) * cost β * Real.exp (-(β / 4)) ≤ 1 / 2) :
    ∃ g : C((ZMod M × ZMod N) × Bool → Circle, ℝ), 0 ≤ g ∧
      ((wilson hβ).torus M N).mass (fun _ ↦ ν) g ≤
        ((wilson hβ).torus M N).mass (fun _ ↦ ν) 1 / 2 ∧
      ∀ x, g x < 1 → ∀ p ∈ D, action (((wilson hβ).chart v).faceHom p x) < 1 / 4 := by
  let W := (wilson hβ).torus M N
  let B := Real.exp (-(β / 4))
  let g := ∑ p ∈ D, penalty hβ v {p}
  have hB : 0 < B := Real.exp_pos _
  have hp (p : ℕ × ℕ) (x) : 0 ≤ penalty hβ v {p} x := (penalty_pos _ _ _ _).le
  refine ⟨B • g, ?_, ?_, ?_⟩
  · intro x
    change 0 ≤ B * g x
    apply mul_nonneg hB.le
    unfold g
    rw [sum_apply]
    exact sum_nonneg fun p _ ↦ hp p _
  · let μ := fun _ : (ZMod M × ZMod N) × Bool ↦ ν
    have hl (p) (hp : p ∈ D) : W.mass μ (penalty hβ v {p}) ≤ cost β * W.mass μ 1 := by
      simpa only [card_singleton, pow_one] using mass_penalty ν hβ hN v
        (singleton_subset_iff.mpr (hD hp))
    rw [map_smul, smul_eq_mul]
    have hh : W.mass μ g ≤ #D * (cost β * W.mass μ 1) := by
      unfold g
      rw [map_sum]
      simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hl
    refine (mul_le_mul_of_nonneg_left hh hB.le).trans ?_
    calc
      _ = (#D * cost β * B) * W.mass μ 1 := by ring
      _ ≤ 1 / 2 * W.mass μ 1 := mul_le_mul_of_nonneg_right h (W.mass_one_pos _).le
      _ = _ := by change _ = W.mass μ 1 / 2; ring
  · intro x hx p hp'
    change B * g x < 1 at hx
    have h₁ : penalty hβ v {p} x ≤ g x := by
      unfold g
      rw [sum_apply]
      exact single_le_sum (f := fun q ↦ penalty hβ v {q} x) (fun q _ ↦ hp q x) hp'
    have ht := (mul_le_mul_of_nonneg_left h₁ hB.le).trans_lt hx
    change Real.exp (-(β / 4)) * Real.exp (β * ((wilson hβ).chart v).faceSum action x {p}) < 1 at ht
    rw [← Real.exp_add, Real.exp_lt_one_iff, PlanarChart.faceSum, sum_singleton] at ht
    apply lt_of_mul_lt_mul_left _ hβ
    change β * action (planarHolonomy _ _ x p.1 p.2) < β * (1 / 4)
    linarith only [ht]

private theorem charge_mul {u : ℝ} (hu : |u| ≤ 2 / 3)
    (hb : 1 ≤ b) (hb' : b < 2) {z : Circle} (hz : action z < 1 / 4) :
    charge b (z * Circle.exp u) - charge b z = u := by
  have h₁ : action (Circle.exp u) ≤ 1 / 4 :=
    (action_exp_le u).trans (by nlinarith [sq_abs u, pow_le_pow_left₀ (abs_nonneg u) hu 2])
  have h₂ : action (z * Circle.exp u) ≤ b := (action_mul_le _ _).trans (by linarith)
  rw [charge_eq hb' _ h₂, charge_eq hb' _ (by linarith), arg_mul_of_action_lt (by linarith),
    Circle.arg_exp (by linarith [(abs_le.mp hu).1, pi_gt_three])
      (by linarith [(abs_le.mp hu).2, pi_gt_three]), add_sub_cancel_left]

omit [NeZero M] [NeZero N] in
private theorem translated_total {E : Type*} {W : (E → Circle) → ℝ} {w : Circle → ℝ}
    (C : PlanarChart W w M N) {D : Finset (ℕ × ℕ)} (hD : D ⊆ range M ×ˢ range N)
    (hb : 1 ≤ b) (hb' : b < 2) {u : ℝ} (hu : |u| ≤ 2 / 3)
    {r x : E → Circle} (hr : ∀ p ∈ range M ×ˢ range N,
      C.faceHom p r = if p ∈ D then Circle.exp u else 1)
    (hx : ∀ p ∈ D, action (C.faceHom p x) < 1 / 4) :
    |C.total (charge b) x - C.total (charge b) (x * r)| = #D * |u| := by
  rw [abs_sub_comm, C.total_sub_of_congr (charge b) hD (x := x * r) (y := x)]
  · rw [← sum_sub_distrib]
    have he : ∀ p ∈ D,
        charge b (planarHolonomy C.h C.v (x * r) p.1 p.2) -
        charge b (planarHolonomy C.h C.v x p.1 p.2) = u := by
      intro p hp
      change charge b (C.faceHom p (x * r)) - charge b (C.faceHom p x) = u
      rw [map_mul, hr p (hD hp), ite_eq_left hp]
      exact charge_mul hu hb hb' (hx p hp)
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul, abs_mul, Nat.abs_cast]
  · intro p hp hn
    change C.faceHom p (x * r) = C.faceHom p x
    rw [map_mul, hr p hp, ite_eq_right hn, mul_one]

omit [NeZero M] [NeZero N] in
private theorem total_twist {E : Type*} {W : (E → Circle) → ℝ} {w : Circle → ℝ}
    (C : PlanarChart W w M N) {D : Finset (ℕ × ℕ)} (hD : D ⊆ range M ×ˢ range N)
    {u : ℝ} {r : E → Circle} (hr : ∀ p ∈ range M ×ˢ range N,
      C.faceHom p r = if p ∈ D then Circle.exp u else 1) :
    ∑ p ∈ range M ×ˢ range N, (1 - (C.faceHom p r : ℂ).re) =
      #D * action (Circle.exp u) := by
  calc
    _ = ∑ p ∈ range M ×ˢ range N, if p ∈ D then action (Circle.exp u) else 0 := by
      refine sum_congr rfl fun p hp ↦ ?_
      rw [hr p hp]
      split <;> simp [action]
    _ = _ := by rw [sum_ite_mem, inter_eq_right.mpr hD, sum_const, nsmul_eq_mul]

/-- Cost of spreading one full turn evenly over `k` faces. -/
def twistCost (k : ℕ) : ℝ := k * action (Circle.exp (2 * π / k))

theorem twistCost_nonneg (k : ℕ) : 0 ≤ twistCost k :=
  mul_nonneg (Nat.cast_nonneg _) (action_nonneg _)

theorem twistCost_le {k : ℕ} (hk : 0 < k) : twistCost k ≤ 2 * π ^ 2 / k := by
  refine (cost_of_root hk (2 * π)).trans ?_
  exact le_of_eq (by field_simp)

/-- Fix the boundary links of a rectangle and insert one unit of flux.
The only small-probability loss comes from the event that some plaquette of
the rectangle has action at least one quarter. -/
theorem energy_rectangle_ge (hβ : 0 ≤ β) (hb : 1 ≤ b) (hb' : b < 2)
    (hN : 2 ≤ N) (v : ZMod M × ZMod N) {i j m n : ℕ} (hi : i + m ≤ M) (hj : j + n ≤ N)
    (hk : 12 ≤ m * n) (h : (↑(m * n) : ℝ) * cost β * Real.exp (-(β / 4)) ≤ 1 / 2) :
    π ^ 2 / (6 * Real.exp (β * twistCost (m * n))) *
      ((wilson hβ).torus M N).mass (fun _ ↦ ν) 1 ≤
    ((wilson hβ).torus M N).energy (fun _ ↦ ν)
      (((wilson hβ).chart v).region i (i + m) j (j + n)) (totalCharge M N hb') := by
  let C := (wilson hβ).chart v
  let D := Ico i (i + m) ×ˢ Ico j (j + n)
  let u := 2 * π / ↑(m * n)
  have hd : #D = m * n := by simp [D]
  have hD : D ⊆ range M ×ˢ range N := by
    intro p hp
    simp only [D, mem_product, mem_range, mem_Ico] at hp ⊢
    omega
  have hp : 0 < (↑(m * n) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu : |u| ≤ 2 / 3 := by
    rw [abs_of_pos (show 0 < u by unfold u; positivity), div_le_iff₀ hp]
    have hk' : 12 ≤ (↑(m * n) : ℝ) := by exact_mod_cast hk
    linarith [pi_lt_four]
  have he : (#D : ℝ) * |u| = 2 * π := by
    rw [hd, abs_of_pos (show 0 < u by unfold u; positivity)]
    exact mul_div_cancel₀ _ hp.ne'
  obtain ⟨r, hr, hr'⟩ := C.exists_rectangle_shift hi hj
    (z := Circle.exp u) ((root_pow (by omega) _).trans Circle.exp_two_pi)
  obtain ⟨g, hg, hmass, hgood⟩ := exists_exception ν hβ hN v hD (by rw [hd]; exact h)
  have hL := Real.one_le_exp_iff.mpr (mul_nonneg hβ (twistCost_nonneg (m * n)))
  refine Weight.energy_ge_of_translation ν hr pi_pos hL hg hmass ?_
  intro x hx
  have hw := weight_shift_or_inv C.faceHom (range M ×ˢ range N) hβ x r
    (B := twistCost (m * n)) (by rw [total_twist C hD hr', hd]; exact le_rfl)
  rw [wilson_eq_weight hβ v, charge_eq_total hβ hb' v]
  rcases hw with hw | hw
  · exact ⟨x * r, .inl rfl, hw,
      ((translated_total C hD hb hb' hu hr' (hgood x hx)).trans he).symm.le⟩
  · have hr'' (p) (hp : p ∈ range M ×ˢ range N) :
        C.faceHom p r⁻¹ = if p ∈ D then Circle.exp (-u) else 1 := by
      rw [map_inv, hr' p hp, Circle.exp_neg]
      split <;> simp
    refine ⟨x * r⁻¹, .inr rfl, hw, ?_⟩
    rw [translated_total C hD hb hb' (by rw [abs_neg]; exact hu) hr'' (hgood x hx),
      abs_neg, he]

variable {m n : ℕ} {t K : ℝ}

/-- Compare a sum of local energies on the charge observable against the
variance obtained by packing rectangles of size `m × n` into the torus. -/
theorem ge_of_charge (hβ : 0 ≤ β) (hb : 1 ≤ b) (hb' : b < 2) (hN : 2 ≤ N)
    (hm : m ≤ M) (hn : n ≤ N) (hk : 12 ≤ m * n)
    (h : (↑(m * n) : ℝ) * cost β * Real.exp (-(β / 4)) ≤ 1 / 2)
    (T : (ZMod M × ZMod N) × Bool → ℝ) (hT : ∀ e, 0 ≤ T e) (ht : 0 < t)
    (he : ∀ e, T e ≤ t * ((wilson hβ).torus M N).mass (fun _ ↦ ν) 1)
    (hK : ((wilson hβ).torus M N).energy (fun _ ↦ ν) univ (totalCharge M N hb') ≤
      K * ∑ e, T e) :
    (48 * ↑(m * n) * Real.exp (β * twistCost (m * n)) * t / π ^ 2)⁻¹ ≤ K := by
  have hm' : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  have hn' : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  let v : ZMod M × ZMod N := 0
  have h₁ := ((wilson hβ).chart v).ge_of_rectangles (fun _ ↦ ν)
    hm' hn' hm hn continuous_action (continuous_charge hb')
    (wilson_eq_total hβ v) (congrFun (charge_eq_total hβ hb' v))
    T hT hK (by positivity) (PlaquetteBarrier.torus_packing hm' hn' hm hn)
    (s := π ^ 2 / (6 * Real.exp (β * twistCost (m * n)))) (by positivity) ht
    (fun _ _ hi hj ↦ energy_rectangle_ge ν hβ hb hb' hN v hi hj hk h) he
  refine le_trans (le_of_eq ?_) h₁
  rw [inv_div]
  field_simp
  norm_num

/-- The finite-size upper bound for the bottom of the positive spectrum.
The area `m * n` may be chosen to optimize the exponential correction. -/
theorem gap_le_of_rectangle (hβ : 0 ≤ β) (hb : 1 ≤ b) (hb' : b < 2)
    (hM : 2 ≤ M) (hN : 2 ≤ N) (hm : m ≤ M) (hn : n ≤ N) (hk : 12 ≤ m * n)
    (h : (↑(m * n) : ℝ) * cost β * Real.exp (-(β / 4)) ≤ 1 / 2) :
    gap ν M N hβ ≤ 768 * ↑(m * n) * cost β ^ 2 *
      Real.exp (β * (twistCost (m * n) - b)) := by
  have hc := cost_pos hβ
  have hp : 0 < (↑(m * n) : ℝ) := Nat.cast_pos.mpr (by omega)
  let t := (4 * π) ^ 2 * Real.exp (-(β * b)) * cost β ^ 2
  have ht : 0 < t := by unfold t; positivity
  have hk' : 0 < (48 * ↑(m * n) * Real.exp (β * twistCost (m * n)) * t / π ^ 2)⁻¹ :=
    by positivity
  have hu := (poincare_le ν hβ hM hN).gapL2_spec (by positivity) hk' (by
    intro K hK
    let W := (wilson hβ).torus M N
    exact ge_of_charge ν hβ hb hb' hN hm hn hk h
      (fun e ↦ W.energy (fun _ ↦ ν) {e} (totalCharge M N hb')) (fun e ↦ W.energy_nonneg _ _ _)
      ht (energy_link_le ν hβ hb' hM hN) (hK _))
  refine hu.2.2.2.trans (le_of_eq ?_)
  rw [inv_inv, mul_sub, sub_eq_add_neg, Real.exp_add]
  unfold t
  field_simp
  norm_num

open Filter Topology

/-- Let the cutoff approach the plaquette barrier. This does not require the
discontinuous limiting charge itself to belong to the domain of the form. -/
theorem gap_le_of_area (hβ : 0 ≤ β) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hm : m ≤ M) (hn : n ≤ N) (hk : 12 ≤ m * n)
    (h : (↑(m * n) : ℝ) * cost β * Real.exp (-(β / 4)) ≤ 1 / 2) :
    gap ν M N hβ ≤ 768 * ↑(m * n) * cost β ^ 2 *
      Real.exp (β * (twistCost (m * n) - 2)) := by
  let f (a : ℝ) := 768 * ↑(m * n) * cost β ^ 2 * Real.exp (β * (twistCost (m * n) - a))
  have hc : Continuous f := by unfold f; fun_prop
  refine ge_of_tendsto (hc.continuousWithinAt (x := 2) (s := Set.Iio 2)) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (1 : ℝ) < 2 by norm_num)] with a ha
  exact gap_le_of_rectangle ν hβ ha.1.le ha.2 hM hN hm hn hk h

private theorem tail_estimate {k : ℕ} (hβ : 52 ≤ β) (hk : (k : ℝ) ≤ 40 * (β + 1)) :
    (k : ℝ) * cost β * Real.exp (-(β / 4)) ≤ 1 / 2 := by
  have hp : 0 ≤ β := by linarith
  have hr : √(β + 1) ≤ (β + 1) / 7 := by
    rw [Real.sqrt_le_iff]
    constructor
    · positivity
    nlinarith [mul_nonneg (show 0 ≤ β - 48 by linarith) (show 0 ≤ β + 1 by positivity)]
  have hc : π * Real.exp 1 ≤ 10 := by
    nlinarith only [mul_le_mul pi_lt_d2.le Real.exp_one_lt_three.le (Real.exp_pos 1).le
      (show 0 ≤ (3.15 : ℝ) by norm_num)]
  have he : (800 / 7 : ℝ) * 53 ^ 2 ≤ Real.exp 13 := by
    calc
      _ ≤ (2.7 : ℝ) ^ 13 := by norm_num
      _ ≤ Real.exp 1 ^ 13 := pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.exp_one_gt_d9]) _
      _ = _ := by rw [← Real.exp_natCast_mul]; norm_num
  let x := (β - 52) / 8
  have hx : β + 1 ≤ 53 * Real.exp x := by
    have h := Real.add_one_le_exp x
    unfold x at *
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  calc
    _ ≤ 40 * (β + 1) * (10 * ((β + 1) / 7)) * 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hk (mul_le_mul hc hr (by positivity) (by norm_num))
        (cost_pos hp).le (by positivity)) (by norm_num)
    _ = (800 / 7) * (β + 1) ^ 2 := by ring
    _ ≤ (800 / 7) * (53 * Real.exp x) ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hx 2) (by norm_num)
    _ = (800 / 7) * 53 ^ 2 * Real.exp x ^ 2 := by ring
    _ ≤ Real.exp 13 * Real.exp x ^ 2 := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by rw [sq, ← Real.exp_add, ← Real.exp_add, one_mul]; congr 1; unfold x; ring

private theorem select_size (A : ℕ) :
    ∃ m n, m ≤ M ∧ n ≤ N ∧ min A (M * N) ≤ m * n ∧ m * n ≤ 2 * A := by
  have hM : 0 < M := NeZero.pos _
  have hN : 0 < N := NeZero.pos _
  by_cases h : A ≤ N
  · exact ⟨1, A, hM, h, by rw [one_mul]; exact min_le_left _ _, by omega⟩
  have h₁ : A < (A / N + 1) * N := (Nat.div_lt_iff_lt_mul hN).mp (by omega)
  have h₂ : (A / N + 1) * N ≤ 2 * A := by
    rw [add_mul, one_mul]
    have := Nat.div_mul_le_self A N
    omega
  rcases le_total M (A / N + 1) with h | h
  · exact ⟨M, N, le_rfl, le_rfl, min_le_right _ _, (Nat.mul_le_mul_right _ h).trans h₂⟩
  exact ⟨A / N + 1, N, h, le_rfl, (min_le_left _ _).trans h₁.le, h₂⟩

/-- Choose a rectangle whose area is comparable to the smaller of the
torus area and the inverse temperature. Its exponential cost is bounded by a
constant when the physical area `M N / β` stays away from zero. -/
theorem exists_rectangle (hβ : 52 ≤ β) (hV : 12 ≤ M * N) :
    ∃ m n, m ≤ M ∧ n ≤ N ∧ 12 ≤ m * n ∧
      (↑(m * n) : ℝ) ≤ 40 * (β + 1) ∧
      (↑(m * n) : ℝ) * cost β * Real.exp (-(β / 4)) ≤ 1 / 2 ∧
      β * twistCost (m * n) ≤ max 1 (2 * π ^ 2 * β / ↑(M * N)) := by
  let A := 20 * ⌈β⌉₊
  have hp : 0 ≤ β := by linarith
  have ha : 20 * β ≤ (A : ℝ) := by
    unfold A
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
  have hA : 12 ≤ A := by exact_mod_cast (show (12 : ℝ) ≤ A by linarith)
  obtain ⟨m, n, hm, hn, hl, hu⟩ := select_size (M := M) (N := N) A
  have hk : 12 ≤ m * n := (le_min hA hV).trans hl
  have hk' : 0 < (↑(m * n) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h₁ : (↑(m * n) : ℝ) ≤ 40 * (β + 1) := by
    have hc : (↑(m * n) : ℝ) ≤ 2 * ↑A := by exact_mod_cast hu
    unfold A at hc
    push_cast at hc ⊢
    linarith [Nat.ceil_lt_add_one hp]
  refine ⟨m, n, hm, hn, hk, h₁, tail_estimate hβ h₁, ?_⟩
  refine (mul_le_mul_of_nonneg_left (twistCost_le (k := m * n) (by omega)) hp).trans ?_
  rw [← mul_div_assoc, mul_comm β]
  rcases le_total A (M * N) with ha' | ha'
  · rw [min_eq_left ha'] at hl
    refine le_max_of_le_left ?_
    rw [div_le_iff₀ hk', one_mul]
    exact (mul_le_mul_of_nonneg_right (show 2 * π ^ 2 ≤ 20 by
      nlinarith [pi_pos, pi_lt_d2]) hp).trans (ha.trans (Nat.cast_le.mpr hl))
  rw [min_eq_right ha'] at hl
  exact le_max_of_le_right (div_le_div_of_nonneg_left (by positivity)
    (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hl))

/-- **Polynomial prefactor at fixed or growing physical area.** The correction
depends on the area in lattice units `M N`, uniformly over all aspect ratios.
In particular the gap is `O((β+1)² exp(−2β))` for `M N ≥ c β` at fixed `c > 0`. -/
theorem gap_upper (hβ : 0 ≤ β) (h : 52 ≤ β) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (hV : 12 ≤ M * N) :
    gap ν M N hβ ≤ 30720 * (π * Real.exp 1) ^ 2 * (β + 1) ^ 2 *
      Real.exp (max 1 (2 * π ^ 2 * β / ↑(M * N)) - 2 * β) := by
  obtain ⟨m, n, hm, hn, hk, hu, he, ht⟩ := exists_rectangle h hV
  refine (gap_le_of_area ν hβ hM hN hm hn hk he).trans ?_
  refine mul_le_mul ?_ (Real.exp_le_exp.mpr (by linarith only [ht]))
    (Real.exp_pos _).le (by positivity)
  rw [cost_sq hβ]
  calc
    _ ≤ 768 * (40 * (β + 1)) * ((π * Real.exp 1) ^ 2 * (β + 1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num)) (by positivity)
    _ = _ := by ring

end LGT.CircleHeatBath
