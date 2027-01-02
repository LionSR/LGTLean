/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleHeatBathMixing
import LGTLean.Gauge.CircleDepth

/-!
# Heat-bath and gradient rates of the conserved cosine model on a connected graph

Let `Λ` be a finite connected graph with vertices `V` and links `E`, and let `x ∈ U(1)^E`. The
divergence `z_v` is the product of the `x_e` on the links leaving `v`, divided by that on the
links entering `v`. The model has the density `∏_v exp(β Re z_v)` with respect to Haar measure
(`circleWeight`). On the dual of a two-dimensional torus it is the Wilson lattice gauge theory of
`U(1)`.

The winding `∑_v arg z_v` is an integer multiple of `2 π`. Its regularization `circleCharge` cuts
off the argument near `z_v = -1`, where `1 - Re z_v` is larger than `b < 2`. Its variance and its
expected square gradient give bounds from above for spectral gaps. For `β ≥ 52` and `|V| ≥ 12`,
with a universal constant `C`,

    gap ≤ C (|E| / |V|) (β + 1)² exp (max (1, 2 π² β / |V|) - 2 β),

for the heat-bath dynamics of single links (`gapL2`) and for the gradient form (`gradientGap`).
The variance does not depend on the graph with the given vertices, since the divergences of Haar
distributed links always have the same law. So it can be computed on the dual of a torus with one
column.

Conversely, suppose that the entropy tensorizes over the links with a constant of the order
`poly(β) e^{2β}`. Then these two gaps and the two corresponding entropy rates are `e^{-2β + o(β)}`,
for `β → ∞`, `|V| → ∞` and `|E| / |V|` bounded.

## Main definitions

* `LGT.Lattice.circleWeight`, `LGT.Lattice.circleCharge`, `LGT.Lattice.divergenceTests`.

## Main results

* `LGT.Lattice.circleCharge_lower`, `LGT.Lattice.circleGap_upper`,
  `LGT.Lattice.circleGradient_upper`, `LGT.Lattice.circleRates_lower`,
  `LGT.Lattice.tendsto_log_circle_rates_of_tensorizes`.
-/

noncomputable section

open Finset Real Filter Topology MeasureTheory

namespace LGT.CircleHeatBath

open HeatBath Landscape AngleModel

variable {β b : ℝ} {M N : ℕ} [NeZero M] [NeZero N]

/-- The Wilson weight of `U(1)` on the `M × N` torus is `exp (β (M N - A))`, where
`A = ∑_v (1 - Re z_v)` is the action of the divergences on the dual torus. -/
theorem law_dualTorus (hβ : 0 ≤ β) :
    Law (dualTorus M N).circleAction β (M * (N : ℝ)) ((wilson hβ).torus M N) := by
  intro x
  rw [wilson_eq_sum hβ]
  simp only [Lattice.circleAction, ContinuousMap.coe_mk, dualTorus_divergence,
    torusPlaquetteSum, action]

private def gate (b : ℝ) (z : Circle) := 2 * (2 - action z) / (2 - b) - 1

private theorem continuous_gate (b : ℝ) : Continuous (gate b) := by
  unfold gate action
  fun_prop

private theorem smooth_deriv : Continuous (deriv Real.smoothTransition) :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl

private theorem deriv_zero {t : ℝ} (ht : t < 0) : deriv Real.smoothTransition t = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with y hy
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
  rw [h.deriv_eq, deriv_const']

private theorem deriv_one {t : ℝ} (ht : 1 < t) : deriv Real.smoothTransition t = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
  rw [h.deriv_eq, deriv_const']

/-- The derivative `d/dt charge b (e^{it} z)` at `t = 0` of the regularized argument `charge b` of a
point `z` of the circle. It is `1` for `1 - Re z < b`. -/
def slope (b : ℝ) (z : Circle) : ℝ :=
  deriv Real.smoothTransition (gate b z) * (2 * -(z : ℂ).im / (2 - b)) * (z : ℂ).arg +
    Real.smoothTransition (gate b z)

private theorem gate_neg (hb : b < 2) {z : Circle} (hz : 2 ≤ action z) : gate b z < 0 := by
  rw [gate, sub_neg, div_lt_iff₀ (sub_pos.mpr hb)]
  linarith

private theorem slope_zero {z : Circle} (hz : gate b z < 0) : slope b z = 0 := by
  rw [slope, deriv_zero hz, Real.smoothTransition.zero_of_nonpos hz.le, zero_mul, zero_mul,
    add_zero]

theorem continuous_slope (hb : b < 2) : Continuous (slope b) := by
  rw [continuous_iff_continuousAt]
  intro z
  rcases lt_or_ge (action z) 2 with hz | hz
  · have hs : ContinuousAt (fun w : Circle ↦ (w : ℂ).arg) z :=
      (Complex.continuousAt_arg (slitPlane_of_action_lt hz)).comp
        (f := fun w : Circle ↦ (w : ℂ)) (by fun_prop)
    exact (((smooth_deriv.comp (continuous_gate b)).continuousAt.mul
      (show ContinuousAt (fun w : Circle ↦ 2 * -(w : ℂ).im / (2 - b)) z by fun_prop)).mul hs).add
      (Real.smoothTransition.continuous.comp (continuous_gate b)).continuousAt
  · refine continuousAt_const.congr (f := fun _ ↦ (0 : ℝ)) ?_
    filter_upwards [(continuous_gate b).continuousAt.eventually
      (Iio_mem_nhds (gate_neg hb hz))] with y hy
    exact (slope_zero hy).symm

private theorem deriv_action (z : Circle) :
    HasDerivAt (fun t ↦ action (Circle.exp t * z)) (z : ℂ).im 0 := by
  have h := (((Real.hasDerivAt_cos 0).mul_const (z : ℂ).re).sub
    ((Real.hasDerivAt_sin 0).mul_const (z : ℂ).im)).const_sub 1
  simp only [action, re_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  simpa using h

private theorem deriv_arg {z : Circle} (hz : action z < 2) :
    HasDerivAt (fun t ↦ ((Circle.exp t * z : Circle) : ℂ).arg) 1 0 := by
  refine ((hasDerivAt_id' (0 : ℝ)).add_const (z : ℂ).arg).congr_of_eventuallyEq ?_
  have hc : Continuous (fun t ↦ action (Circle.exp t) + action z) :=
    (continuous_action.comp (by fun_prop : Continuous Circle.exp)).add continuous_const
  have ha : action (Circle.exp 0) + action z < 2 := by simpa [action] using hz
  filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds ha),
    Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos] with t ht ht'
  rw [arg_mul_of_action_lt ht, Circle.arg_exp ht'.1 ht'.2.le]

private theorem deriv_charge (hb : b < 2) (z : Circle) :
    HasDerivAt (fun t ↦ charge b (Circle.exp t * z)) (slope b z) 0 := by
  rcases lt_or_ge (action z) 2 with hz | hz
  · have hd := ((((deriv_action z).const_sub 2).const_mul 2).div_const (2 - b)).sub_const 1
    have ht : Differentiable ℝ Real.smoothTransition :=
      (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    have hu := ((ht _).hasDerivAt.comp 0 hd).mul (deriv_arg hz)
    simpa only [slope, gate, charge, Function.comp_apply, Pi.mul_def, Circle.exp_zero, one_mul,
      mul_one, Function.comp_def] using hu
  · have hc : Continuous (fun t ↦ gate b (Circle.exp t * z)) :=
      (continuous_gate b).comp (by fun_prop : Continuous (fun t ↦ Circle.exp t * z))
    have ha : gate b (Circle.exp 0 * z) < 0 := by simpa using gate_neg hb hz
    rw [slope_zero (gate_neg hb hz)]
    refine (hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq ?_
    filter_upwards [hc.continuousAt.eventually (Iio_mem_nhds ha)] with t ht
    change Real.smoothTransition (gate b (Circle.exp t * z)) * _ = _
    rw [Real.smoothTransition.zero_of_nonpos (le_of_lt ht), zero_mul]

/-- The cutoff `b = 2 - 1 / (β + 1)` for the action `1 - Re z` of a phase. The argument is then
modified at a distance of order `1 / √(1 + β)` from `z = -1`. -/
def cutoff (β : ℝ) : ℝ := 2 - (β + 1)⁻¹

theorem cutoff_lt (hβ : 0 ≤ β) : cutoff β < 2 := sub_lt_self _ (by positivity)

theorem one_le_cutoff (hβ : 0 ≤ β) : 1 ≤ cutoff β := by
  unfold cutoff
  linarith only [inv_le_one_of_one_le₀ (show 1 ≤ β + 1 by linarith)]

/-- The derivative of the regularized argument is `1` where `1 - Re z < b`. -/
theorem slope_one (hb : b < 2) {z : Circle} (hz : action z < b) :
    slope b z = 1 := by
  have h : 1 < gate b z := by
    rw [gate, lt_sub_iff_add_lt, lt_div_iff₀ (sub_pos.mpr hb)]
    linarith
  rw [slope, deriv_one h, Real.smoothTransition.one_of_one_le h.le, zero_mul, zero_mul, zero_add]

private theorem slope_factor (hβ : 0 ≤ β) {z : Circle} (hz : cutoff β ≤ action z) :
    (2 * -(z : ℂ).im / (2 - cutoff β)) ^ 2 ≤ 8 * (β + 1) := by
  have hb : 0 < β + 1 := by positivity
  have hr := Complex.sq_norm_sub_sq_re (z : ℂ)
  rw [Circle.norm_coe] at hr
  have hu : (z : ℂ).im ^ 2 ≤ 2 * (β + 1)⁻¹ := by
    unfold cutoff action at hz
    nlinarith only [hr, hz, sq_nonneg ((z : ℂ).re + 1)]
  rw [cutoff, sub_sub_cancel, div_inv_eq_mul, mul_pow, mul_pow, neg_sq]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu
    (by norm_num : 0 ≤ (2 : ℝ) ^ 2)) (sq_nonneg _)).trans ?_
  field_simp
  norm_num

/-- There is a constant `A > 0` such that for all `β ≥ 0` and `z` in the circle, with the cutoff
`b = 2 - 1 / (β + 1)`, `(slope b z - 1)² ≤ A (β + 1) e^{-2β} e^{-2β Re z}`. -/
theorem exists_slope_cost :
    ∃ A : ℝ, 0 < A ∧ ∀ {β : ℝ}, 0 ≤ β → ∀ z : Circle,
      (slope (cutoff β) z - 1) ^ 2 ≤
        A * (β + 1) * Real.exp (-(2 * β)) * Real.exp (-(2 * β * (z : ℂ).re)) := by
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) smooth_deriv.continuousOn
  have hd (u : ℝ) : deriv Real.smoothTransition u ^ 2 ≤ L ^ 2 := by
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
    · have h := hL u hu
      rw [Real.norm_eq_abs] at h
      exact sq_le_sq.mpr (h.trans (le_abs_self _))
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with hu | hu
    · rw [deriv_zero hu, zero_pow (by decide)]
      exact sq_nonneg _
    · rw [deriv_one hu, zero_pow (by decide)]
      exact sq_nonneg _
  let K := 16 * L ^ 2 * π ^ 2 + 2
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K * Real.exp 2, by positivity, ?_⟩
  intro β hβ z
  rcases lt_or_ge (action z) (cutoff β) with hz | hz
  · rw [slope_one (cutoff_lt hβ) hz, sub_self, zero_pow (by decide)]
    positivity
  let u := gate (cutoff β) z
  let d := 2 * -(z : ℂ).im / (2 - cutoff β)
  have hx : (deriv Real.smoothTransition u * d * (z : ℂ).arg) ^ 2 ≤
      L ^ 2 * (8 * (β + 1)) * π ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul (mul_le_mul (hd u) (slope_factor hβ hz) (sq_nonneg _) (sq_nonneg _))
      (sq_le_sq.mpr ((Complex.abs_arg_le_pi _).trans (le_abs_self _)))
      (sq_nonneg _) (by positivity)
  have hy : (Real.smoothTransition u - 1) ^ 2 ≤ 1 := by
    nlinarith only [Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u]
  have hsq : (slope (cutoff β) z - 1) ^ 2 ≤ K * (β + 1) := by
    change (_ * d * _ + Real.smoothTransition u - 1) ^ 2 ≤ _
    unfold K
    nlinarith only [hx, hy, hβ, sq_nonneg (deriv Real.smoothTransition u * d * (z : ℂ).arg -
      (Real.smoothTransition u - 1))]
  refine hsq.trans ?_
  have h : β * (1 + (z : ℂ).re) ≤ 1 := by
    have he : β * (β + 1)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    apply le_trans _ he
    apply mul_le_mul_of_nonneg_left _ hβ
    unfold cutoff action at hz
    linarith
  rw [mul_right_comm K, mul_assoc, mul_assoc (K * _), ← Real.exp_add, ← Real.exp_add]
  apply le_mul_of_one_le_right (by positivity)
  exact Real.one_le_exp_iff.mpr (by linarith)

/-- If `p` is rotated by `t` and `q` by `-t`, the sum of their regularized arguments has the
derivative `slope b p - slope b q` at `t = 0`. -/
theorem along_pair (hb : b < 2) (p q : Circle) :
    HasDerivAt (fun t ↦ charge b (Circle.exp t * p) + charge b (Circle.exp (-t) * q))
      (slope b p - slope b q) 0 := by
  have h := (deriv_charge hb q).comp_of_eq 0 (hasDerivAt_id' (0 : ℝ)).neg (by simp)
  simpa only [Pi.add_def, Function.comp_def, Pi.neg_apply, mul_neg, mul_one, sub_eq_add_neg] using
    (deriv_charge hb p).add h

end LGT.CircleHeatBath

namespace LGT.Lattice

open HeatBath Landscape AngleModel CircleHeatBath

variable {V E U D : Type*} [DecidableEq V] [Fintype V] [Fintype E]
  [DecidableEq U] [Fintype U] [Fintype D]
  {Λ : Lattice V E} {Γ : Lattice U D} {r : V} {s : U}
  (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

omit [Fintype V] [Fintype U] in
/-- Let `Λ` and `Γ` be connected graphs with an identification of their vertices. A continuous
function of the divergences at all vertices has the same integral over independent Haar distributed
links for both graphs. -/
theorem integral_circleDivergence [Finite V] [Finite U] (p : ∀ v, Λ.Path v r)
    (q : ∀ u, Γ.Path u s) (e : V ≃ U)
    {f : (V → Circle) → ℝ} (hf : Continuous f) :
    (∫ x, f (fun v ↦ Λ.circleDivergence v x) ∂Measure.pi (fun _ ↦ ν)) =
      ∫ y, f (fun v ↦ Γ.circleDivergence (e v) y) ∂Measure.pi (fun _ ↦ ν) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite U
  let m := Measure.pi (fun _ : E ↦ ν)
  let n := Measure.pi (fun _ : D ↦ ν)
  let a (x : E → Circle) (v : V) := Λ.circleDivergence v x
  let b (y : D → Circle) (v : V) := Γ.circleDivergence (e v) y
  let F (x : E → Circle) (y : D → Circle) := f (a x * b y)
  have hc : Continuous F.uncurry := hf.comp (((continuous_pi
    (fun v ↦ Λ.continuous_circleDivergence v)).comp continuous_fst).mul
      ((continuous_pi fun v ↦ Γ.continuous_circleDivergence (e v)).comp continuous_snd))
  have h₁ (x : E → Circle) : ∫ y, F x y ∂n = ∫ y, f (b y) ∂n := by
    obtain ⟨z, hz⟩ := exists_circleDivergence q (q := fun u ↦ a x (e.symm u))
      (by rw [e.symm.prod_comp (a x)]; exact Λ.prod_circleDivergence x)
    have he (y : D → Circle) : F x y = f (b (z * y)) := by
      apply congrArg f
      funext v
      simp [b, hz]
    simp_rw [he]
    exact integral_mul_left_eq_self (fun y ↦ f (b y)) z
  have h₂ (y : D → Circle) : ∫ x, F x y ∂m = ∫ x, f (a x) ∂m := by
    obtain ⟨z, hz⟩ := exists_circleDivergence p (q := b y)
      (by
        unfold b
        rw [e.prod_comp (fun u ↦ Γ.circleDivergence u y)]
        exact Γ.prod_circleDivergence y)
    have he (x : E → Circle) : F x y = f (a (z * x)) := by
      apply congrArg f
      funext v
      simp [a, hz, mul_comm]
    simp_rw [he]
    exact integral_mul_left_eq_self (fun x ↦ f (a x)) z
  have hi : Integrable F.uncurry (m.prod n) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh := integral_integral_swap hi
  simp_rw [h₁, h₂] at hh
  rw [integral_const, integral_const, probReal_univ, probReal_univ, one_smul, one_smul] at hh
  exact hh.symm

variable (Λ) {β b : ℝ}

/-- The density `∏_v exp (β Re z_v)` of the links, where `z_v` is the divergence at the vertex `v`.
-/
def circleWeight (β : ℝ) : Weight E Circle where
  val := ⟨weight Λ.circleDivergence β univ,
    continuous_weight Λ.circleDivergence Λ.continuous_circleDivergence _⟩
  pos _ := prod_pos fun _ _ ↦ Real.exp_pos _

/-- The density is `exp (β (|V| - A))` with the action `A = ∑_v (1 - Re z_v)`. -/
theorem law_circleWeight : Law Λ.circleAction β (Fintype.card V) (Λ.circleWeight β) := by
  intro x
  change (∏ v, Real.exp (β * (Λ.circleDivergence v x : ℂ).re)) = _
  rw [← Real.exp_sum, ← mul_sum]
  simp [circleAction, nsmul_eq_mul]

/-- The regularized winding `∑_v charge b (z_v)`, with the argument of the divergence `z_v` cut off
where `1 - Re z_v` is larger than `b`. -/
def circleCharge (hb : b < 2) : C(E → Circle, ℝ) :=
  ⟨fun x ↦ ∑ v, charge b (Λ.circleDivergence v x), continuous_finsetSum _ fun v _ ↦
    (continuous_charge hb).comp (Λ.continuous_circleDivergence v)⟩

variable {Λ}

/-- For connected graphs with the same number of vertices, a function of the regularized winding has
the same unnormalized expectation value. -/
theorem mass_circleCharge (p : ∀ v, Λ.Path v r) (q : ∀ u, Γ.Path u s) (e : V ≃ U)
    (β : ℝ) (hb : b < 2) (φ : C(ℝ, ℝ)) :
    (Λ.circleWeight β).mass (fun _ ↦ ν) (φ.comp (Λ.circleCharge hb)) =
    (Γ.circleWeight β).mass (fun _ ↦ ν) (φ.comp (Γ.circleCharge hb)) := by
  let f (z : V → Circle) := (∏ v, Real.exp (β * (z v : ℂ).re)) * φ (∑ v, charge b (z v))
  have hf : Continuous f :=
    (continuous_finsetProd _ (fun _ _ ↦ by fun_prop)).mul
      (φ.continuous.comp (continuous_finsetSum _ fun v _ ↦
        (continuous_charge hb).comp (continuous_apply v)))
  refine (integral_circleDivergence ν p q e hf).trans ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun y ↦ ?_
  dsimp only [f]
  rw [e.prod_comp (fun u ↦ Real.exp (β * (Γ.circleDivergence u y : ℂ).re)),
    e.sum_comp (fun u ↦ charge b (Γ.circleDivergence u y))]
  rfl

/-- For connected graphs with the same number of vertices, the partition functions are equal. -/
theorem mass_one_circleWeight (p : ∀ v, Λ.Path v r) (q : ∀ u, Γ.Path u s) (e : V ≃ U)
    (β : ℝ) :
    (Λ.circleWeight β).mass (fun _ ↦ ν) 1 = (Γ.circleWeight β).mass (fun _ ↦ ν) 1 :=
  mass_circleCharge ν p q e β (by norm_num : (0 : ℝ) < 2) 1

variable [DecidableEq E] [DecidableEq D]

private theorem energy_circleCharge_le (p : ∀ v, Λ.Path v r) (q : ∀ u, Γ.Path u s) (e : V ≃ U)
    (β : ℝ) (hb : b < 2) :
    (Λ.circleWeight β).energy (fun _ ↦ ν) univ (Λ.circleCharge hb) ≤
    (Γ.circleWeight β).energy (fun _ ↦ ν) univ (Γ.circleCharge hb) := by
  let P := (Γ.circleWeight β).proj (fun _ ↦ ν) univ (Γ.circleCharge hb)
  let c := P 1
  have hP : P = ContinuousMap.const _ c := by
    ext x
    have h : Off univ P := (Γ.circleWeight β).proj_off _ _ _
    exact h (x := x) (y := 1) (fun i hi ↦ False.elim (by simp at hi))
  apply ((Λ.circleWeight β).energy_le (fun _ ↦ ν) (Λ.circleCharge hb)
    (g := ContinuousMap.const _ c) (fun _ _ _ ↦ rfl)).trans_eq
  change _ = (Γ.circleWeight β).sq (fun _ ↦ ν) (Γ.circleCharge hb - P)
  rw [hP]
  exact mass_circleCharge ν p q e β hb ⟨fun t ↦ (t - c) ^ 2, by fun_prop⟩

/-- For connected graphs with the same number of vertices, the unnormalized variances of the
regularized winding are equal. -/
theorem energy_circleCharge (p : ∀ v, Λ.Path v r) (q : ∀ u, Γ.Path u s) (e : V ≃ U)
    (β : ℝ) (hb : b < 2) :
    (Λ.circleWeight β).energy (fun _ ↦ ν) univ (Λ.circleCharge hb) =
    (Γ.circleWeight β).energy (fun _ ↦ ν) univ (Γ.circleCharge hb) := by
  exact le_antisymm (energy_circleCharge_le ν p q e β hb)
    (energy_circleCharge_le ν q p e.symm β hb)

/-- On the dual of the `M × N` torus the density is the Wilson weight of `U(1)`. -/
theorem circleWeight_dualTorus (M N : ℕ) [NeZero M] [NeZero N] (hβ : 0 ≤ β) :
    (dualTorus M N).circleWeight β = (wilson hβ).torus M N := by
  apply Weight.ext
  ext x
  rw [law_circleWeight, law_dualTorus hβ, Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul]

/-- On the dual of the `M × N` torus the regularized winding is the regularized topological charge.
-/
theorem circleCharge_dualTorus (M N : ℕ) [NeZero M] [NeZero N] (hb : b < 2) :
    (dualTorus M N).circleCharge hb = totalCharge M N hb := by
  ext x
  simp only [circleCharge, totalCharge, torusPlaquetteSum, ContinuousMap.coe_mk,
    dualTorus_divergence]

/-- Let `Λ` be connected, `β ≥ 0`, `1 ≤ b < 2` and `12 ≤ k ≤ |V|` with
`k · cost β · e^{-β/4} ≤ 1/2`. The unnormalized variance of the regularized winding is at least the
partition function times `2 |V| π² / (48 k e^{β twistCost k})`, where `twistCost k` is the action of
one full turn spread over `k` vertices. -/
theorem energy_circleCharge_ge (p : ∀ v, Λ.Path v r) (hβ : 0 ≤ β)
    (hb : 1 ≤ b) (hb' : b < 2) {k : ℕ} (hk : 12 ≤ k) (hn : k ≤ Fintype.card V)
    (he : (k : ℝ) * cost β * Real.exp (-(β / 4)) ≤ 1 / 2) :
    (2 * (Fintype.card V : ℝ) * (Λ.circleWeight β).mass (fun _ ↦ ν) 1) /
      (48 * (k : ℝ) * Real.exp (β * twistCost k) / π ^ 2) ≤
      (Λ.circleWeight β).energy (fun _ ↦ ν) univ (Λ.circleCharge hb') := by
  let n := Fintype.card V
  have hn' : 2 ≤ n := by unfold n; omega
  have : NeZero n := ⟨by omega⟩
  let e : V ≃ ZMod 1 × ZMod n := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, one_mul])
  let q (v : ZMod 1 × ZMod n) := (dualTorus_connected v).some
  rw [mass_one_circleWeight ν p q e, energy_circleCharge ν p q e,
    circleWeight_dualTorus 1 n hβ, circleCharge_dualTorus]
  let W := (wilson hβ).torus 1 n
  let μ := fun _ : (ZMod 1 × ZMod n) × Bool ↦ ν
  let Z := W.mass μ 1
  let R := W.energy μ univ (totalCharge 1 n hb')
  have hZ : 0 < Z := W.mass_one_pos μ
  have hn₀ : 0 < (n : ℝ) := by positivity
  have hh := ge_of_charge ν hβ hb hb' hn' (le_refl 1) hn (by simpa using hk) (by simpa using he)
    (fun _ ↦ Z) (fun _ ↦ hZ.le) (t := 1) (by norm_num) (fun _ ↦ (one_mul Z).symm.le)
    (K := R / (2 * n * Z)) (by
      rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card,
        Fintype.card_bool, one_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_comm _ (2 : ℝ),
        div_mul_cancel₀ _ (by positivity)])
  rw [one_mul, mul_one, le_div_iff₀ (by positivity), inv_mul_eq_div] at hh
  exact hh

variable (Λ)

omit [Fintype E] in
private theorem update_field (x : E → Circle) (e : E) (t : Circle) :
    Function.update x e (t * x e) = Pi.mulSingle e t * x := by
  ext i
  by_cases hi : i = e <;> simp [hi]

private theorem unchanged_loop (hb : b < 2) (x : E → Circle) {e : E}
    (he : Λ.src e = Λ.dst e) (t : Circle) :
    Λ.circleCharge hb (Pi.mulSingle e t * x) = Λ.circleCharge hb x := by
  apply sum_congr rfl
  intro v _
  simp [circleDivergence_mulSingle, he]

private theorem rotated_pair (hb : b < 2) (x : E → Circle) {e : E}
    (he : Λ.src e ≠ Λ.dst e) (t : Circle) :
    Λ.circleCharge hb (Pi.mulSingle e t * x) =
      charge b (t * Λ.circleDivergence (Λ.src e) x) +
      charge b (t⁻¹ * Λ.circleDivergence (Λ.dst e) x) +
      (Λ.circleCharge hb x - (charge b (Λ.circleDivergence (Λ.src e) x) +
        charge b (Λ.circleDivergence (Λ.dst e) x))) := by
  let f (v : V) := charge b (Λ.circleDivergence v (Pi.mulSingle e t * x)) -
    charge b (Λ.circleDivergence v x)
  have h (v : V) :
      f v = (if v = Λ.src e then f (Λ.src e) else 0) +
        (if v = Λ.dst e then f (Λ.dst e) else 0) := by
    by_cases hs : v = Λ.src e
    · simp [hs, he]
    by_cases ht : v = Λ.dst e
    · simp [ht, he.symm]
    simp [f, circleDivergence_mulSingle, hs, ht, Ne.symm hs, Ne.symm ht]
  have hs : Λ.circleCharge hb (Pi.mulSingle e t * x) - Λ.circleCharge hb x =
      f (Λ.src e) + f (Λ.dst e) := by
    rw [show Λ.circleCharge hb (Pi.mulSingle e t * x) - Λ.circleCharge hb x =
      ∑ v, f v by simp only [circleCharge, ContinuousMap.coe_mk, f, sum_sub_distrib],
      sum_congr rfl (fun v _ ↦ h v)]
    simp [sum_add_distrib]
  simp only [f, map_mul, circleDivergence_mulSingle, he, he.symm, ↓reduceIte,
    div_one, one_div] at hs
  linarith only [hs]

/-- The angular derivative of the regularized winding with respect to the link `e`: the difference
of the slopes at the source and at the target of `e`. -/
def chargeGradient (hb : b < 2) (e : E) : C(E → Circle, ℝ) :=
  ⟨fun x ↦ slope b (Λ.circleDivergence (Λ.src e) x) - slope b (Λ.circleDivergence (Λ.dst e) x),
    ((continuous_slope hb).comp (Λ.continuous_circleDivergence _)).sub
      ((continuous_slope hb).comp (Λ.continuous_circleDivergence _))⟩

/-- The functions `chargeGradient` are the partial derivatives of the regularized winding. -/
theorem hasAngularGradient_circleCharge (hb : b < 2) :
    HasAngularGradient (Λ.circleCharge hb) (Λ.chargeGradient hb) := by
  intro e x
  simp_rw [update_field]
  by_cases he : Λ.src e = Λ.dst e
  · simp only [unchanged_loop Λ hb x he, chargeGradient, ContinuousMap.coe_mk, he, sub_self]
    exact hasDerivAt_const _ _
  simp_rw [rotated_pair Λ hb x he, ← Circle.exp_neg]
  exact (along_pair hb _ _).add_const _

private def flipPenalty (β : ℝ) (v : V) : C(E → Circle, ℝ) :=
  ⟨fun x ↦ Real.exp (-(2 * β * (Λ.circleDivergence v x : ℂ).re)),
    (continuous_const.mul (Complex.continuous_re.comp (continuous_subtypeVal.comp
      (Λ.continuous_circleDivergence v)))).neg.rexp⟩

omit [DecidableEq E] in
private theorem flipPenalty_le (hβ : 0 ≤ β) (v : V) :
    (Λ.circleWeight β).mass (fun _ ↦ ν) (Λ.flipPenalty β v) ≤
      (Λ.circleWeight β).mass (fun _ ↦ ν) 1 := by
  let μ := Measure.pi (fun _ : E ↦ ν)
  change (∫ x, weight Λ.circleDivergence β univ x * Λ.flipPenalty β v x ∂μ) ≤
    ∫ x, weight Λ.circleDivergence β univ x * 1 ∂μ
  simp only [mul_one]
  simpa only [sum_singleton, flipPenalty, ContinuousMap.coe_mk] using
    flip_moment μ Λ.circleDivergence Λ.continuous_circleDivergence hβ
      (singleton_subset_iff.mpr (mem_univ v))

omit [DecidableEq E] in
/-- Let `β ≥ 0` and `(slope b z - 1)² ≤ A e^{-2β Re z}` for all `z`. Then the unnormalized mean
square of every partial derivative of the regularized winding is at most `4 A` times the partition
function. -/
theorem chargeGradient_le {A : ℝ} (hA : 0 < A) (hβ : 0 ≤ β) (hb : b < 2)
    (hc : ∀ z : Circle, (slope b z - 1) ^ 2 ≤ A * Real.exp (-(2 * β * (z : ℂ).re)))
    (e : E) :
    (Λ.circleWeight β).sq (fun _ ↦ ν) (Λ.chargeGradient hb e) ≤
      4 * A * (Λ.circleWeight β).mass (fun _ ↦ ν) 1 := by
  let W := Λ.circleWeight β
  let μ := fun _ : E ↦ ν
  let F := Λ.flipPenalty β (Λ.src e) + Λ.flipPenalty β (Λ.dst e)
  have hF : W.mass μ F ≤ 2 * W.mass μ 1 := by
    unfold F
    rw [map_add, two_mul]
    exact add_le_add (Λ.flipPenalty_le ν hβ _) (Λ.flipPenalty_le ν hβ _)
  have hle : (Λ.chargeGradient hb e) ^ 2 ≤ (2 * A) • F := by
    intro x
    let p := Λ.circleDivergence (Λ.src e) x
    let q := Λ.circleDivergence (Λ.dst e) x
    change (slope b p - slope b q) ^ 2 ≤ 2 * A *
      (Real.exp (-(2 * β * (p : ℂ).re)) + Real.exp (-(2 * β * (q : ℂ).re)))
    linarith only [hc p, hc q, sq_nonneg (slope b p + slope b q - 2)]
  refine (W.mass_mono μ hle).trans ?_
  rw [map_smul, smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 2 * A)).trans
    (le_of_eq (by change _ = 4 * A * W.mass μ 1; ring))

private def pairPenalty (β : ℝ) (e : E) : C(E → Circle, ℝ) :=
  ⟨fun x ↦ Real.exp (β * (action (Λ.circleDivergence (Λ.src e) x) +
    action (Λ.circleDivergence (Λ.dst e) x))), (continuous_const.mul
      ((continuous_action.comp (Λ.continuous_circleDivergence _)).add
        (continuous_action.comp (Λ.continuous_circleDivergence _)))).rexp⟩

omit [DecidableEq E] in
private theorem pairPenalty_le (hβ : 0 ≤ β) {e : E} (he : Λ.src e ≠ Λ.dst e) :
    (Λ.circleWeight β).mass (fun _ ↦ ν) (Λ.pairPenalty β e) ≤
      cost β ^ 2 * (Λ.circleWeight β).mass (fun _ ↦ ν) 1 := by
  classical
  let μ := Measure.pi (fun _ : E ↦ ν)
  have hsq (x : E → Circle) : ∃ y, y * y = x := by
    refine ⟨fun e ↦ Circle.exp ((x e : ℂ).arg / 2), ?_⟩
    funext e
    rw [Pi.mul_apply, ← Circle.exp_add, add_halves, Circle.exp_arg]
  have hs : ∀ i ∈ ({Λ.src e, Λ.dst e} : Finset V), Function.Surjective (Λ.circleDivergence i) := by
    intro i hi z
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ⟨Pi.mulSingle e z, by simp [circleDivergence_mulSingle, he.symm]⟩
    · exact ⟨Pi.mulSingle e z⁻¹, by simp [circleDivergence_mulSingle, he]⟩
  change (∫ x, weight Λ.circleDivergence β univ x * Λ.pairPenalty β e x ∂μ) ≤
    cost β ^ 2 * ∫ x, weight Λ.circleDivergence β univ x * 1 ∂μ
  simpa only [pairPenalty, ContinuousMap.coe_mk, action, he, not_false_eq_true,
    mem_singleton, sum_insert, sum_singleton, card_insert_of_notMem, card_singleton,
    Nat.reduceAdd, mul_one] using exp_moment ν μ Λ.circleDivergence hsq
    Λ.continuous_circleDivergence hβ (subset_univ _) hs

omit [Fintype E] in
private theorem single_update {e : E} {x y : E → Circle} (h : AgreeOff {e} x y) :
    ∃ t, y = Pi.mulSingle e t * x := by
  refine ⟨y e / x e, ?_⟩
  funext i
  by_cases hi : i = e
  · simp [hi]
  · simp [hi, h i (by simpa using hi)]

/-- For `β ≥ 0` and `b < 2`, the heat-bath form of the regularized winding at one link is at most
`(4 π)² e^{-β b} (cost β)²` times the partition function. -/
theorem link_circleCharge_le (hβ : 0 ≤ β) (hb : b < 2) (e : E) :
    (Λ.circleWeight β).energy (fun _ ↦ ν) {e} (Λ.circleCharge hb) ≤
      ((4 * π) ^ 2 * Real.exp (-(β * b)) * cost β ^ 2) *
        (Λ.circleWeight β).mass (fun _ ↦ ν) 1 := by
  let W := Λ.circleWeight β
  let μ := fun _ : E ↦ ν
  by_cases he : Λ.src e = Λ.dst e
  · refine le_trans (W.energy_le_of_endpoints μ (g := 0) ?_) ?_
    · intro x y hxy
      obtain ⟨t, rfl⟩ := single_update hxy
      simp [Λ.unchanged_loop hb x he]
    rw [map_zero]
    exact mul_nonneg (by positivity) (W.mass_one_pos μ).le
  let B := (4 * π) ^ 2 * Real.exp (-(β * b))
  refine le_trans (W.energy_le_of_endpoints μ (g := B • Λ.pairPenalty β e) ?_) ?_
  · intro x y hxy
    obtain ⟨t, rfl⟩ := single_update hxy
    rw [Λ.rotated_pair hb x he t]
    simp only [smul_apply, smul_eq_mul, pairPenalty, ContinuousMap.coe_mk,
      map_mul, circleDivergence_mulSingle, he, Ne.symm he, ↓reduceIte, div_one, one_div]
    have h := cost_pair hβ hb (Λ.circleDivergence (Λ.src e) x) (Λ.circleDivergence (Λ.dst e) x)
      (t * Λ.circleDivergence (Λ.src e) x) (t⁻¹ * Λ.circleDivergence (Λ.dst e) x)
      (by rw [mul_mul_mul_comm, mul_inv_cancel, one_mul])
    refine le_trans (le_of_eq ?_) h
    congr 1
    ring
  rw [map_smul, smul_eq_mul, mul_assoc B (cost β ^ 2)]
  exact mul_le_mul_of_nonneg_left (Λ.pairPenalty_le ν hβ he) (by unfold B; positivity)

variable {Λ}

/-- Let `Λ` be connected, `β ≥ 52`, `|V| ≥ 12` and `1 ≤ b < 2`. The variance of the regularized
winding is at least `2 π² |V| / (1920 (β + 1) exp (max (1, 2 π² β / |V|)))`. -/
theorem circleCharge_lower (p : ∀ v, Λ.Path v r) (hβ : 52 ≤ β)
    (hV : 12 ≤ Fintype.card V) (hb : 1 ≤ b) (hb' : b < 2) :
    (2 * (Fintype.card V : ℝ) * (Λ.circleWeight β).mass (fun _ ↦ ν) 1) /
      (1920 * (β + 1) * Real.exp (max 1 (2 * π ^ 2 * β / Fintype.card V)) / π ^ 2) ≤
      (Λ.circleWeight β).energy (fun _ ↦ ν) univ (Λ.circleCharge hb') := by
  have h₀ : 0 ≤ β := by linarith
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  obtain ⟨m, n, hm, hn, hk, hu, he, ht⟩ :=
    exists_rectangle hβ (M := 1) (N := Fintype.card V) (by simpa)
  rw [one_mul] at ht
  have hk' : m * n ≤ Fintype.card V :=
    (Nat.mul_le_mul hm hn).trans_eq (one_mul _)
  have hp : 0 < (↑(m * n) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hZ := (Λ.circleWeight β).mass_one_pos (fun _ ↦ ν)
  refine le_trans ?_ (energy_circleCharge_ge ν p h₀ hb hb' hk hk' he)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul (by linarith only [hu]) (Real.exp_le_exp.mpr ht) (Real.exp_pos _).le
    (by positivity)

private theorem circleCharge_rate (p : ∀ v, Λ.Path v r) (hβ : 52 ≤ β)
    (hV : 12 ≤ Fintype.card V) (hb : 1 ≤ b) (hb' : b < 2)
    {A a δ : ℝ} (hA : 0 ≤ A) {J : E → ℝ}
    (hδ : δ * (Λ.circleWeight β).energy (fun _ ↦ ν) univ (Λ.circleCharge hb') ≤ ∑ e, J e)
    (hj : ∀ e, J e ≤ A * (β + 1) * Real.exp (-(β * a)) *
        (Λ.circleWeight β).mass (fun _ ↦ ν) 1) :
    δ ≤ 960 * A / π ^ 2 * (Fintype.card E / (Fintype.card V : ℝ)) * (β + 1) ^ 2 *
      Real.exp (max 1 (2 * π ^ 2 * β / Fintype.card V) - β * a) := by
  have h₀ : 0 ≤ β := by linarith
  rcases le_or_gt δ 0 with hd | hd
  · exact hd.trans (by positivity)
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hZ := (Λ.circleWeight β).mass_one_pos (fun _ ↦ ν)
  have h := (mul_le_mul_of_nonneg_left (circleCharge_lower ν p hβ hV hb hb') hd.le).trans
    (hδ.trans (sum_le_sum (fun e _ ↦ hj e)))
  rw [sum_const, card_univ, nsmul_eq_mul] at h
  rw [sub_eq_add_neg, Real.exp_add]
  field_simp at h ⊢
  linarith only [h]

/-- **The heat-bath gap is at most of order `e^{-2β}` up to powers of `β`.** For a connected graph
with `β ≥ 52` and `|V| ≥ 12`, the spectral gap of the dynamics that resamples single links is at
most `15360 (π e)² (|E| / |V|) (β + 1)² exp (max (1, 2 π² β / |V|) - 2 β)`. -/
theorem circleGap_upper [Nonempty E] (p : ∀ v, Λ.Path v r) (hβ : 52 ≤ β)
    (hV : 12 ≤ Fintype.card V) :
    (Λ.circleWeight β).gapL2 (fun _ ↦ ν) ≤
      15360 * (π * Real.exp 1) ^ 2 * (Fintype.card E / (Fintype.card V : ℝ)) * (β + 1) ^ 2 *
        Real.exp (max 1 (2 * π ^ 2 * β / Fintype.card V) - 2 * β) := by
  have h₀ : 0 ≤ β := by linarith
  let W := Λ.circleWeight β
  let μ := fun _ : E ↦ ν
  obtain ⟨_, _, hp⟩ := Passes.poincare μ (passes_circleAction p (by omega)) (lt_add_one _)
  have := nontrivial_circle
  have hg := (hp h₀ Λ.law_circleWeight).gapL2_spec_of_fullSupport.2.1
  have hP := Weight.poincare_of_isGappedOperator hg
  let f (b : ℝ) := 15360 * (π * Real.exp 1) ^ 2 * (Fintype.card E / (Fintype.card V : ℝ)) *
    (β + 1) ^ 2 * Real.exp (max 1 (2 * π ^ 2 * β / Fintype.card V) - β * b)
  have hc : Continuous f := by unfold f; fun_prop
  rw [mul_comm 2 β]
  refine ge_of_tendsto (hc.continuousWithinAt (x := 2) (s := Set.Iio 2)) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (1 : ℝ) < 2 by norm_num)] with b hb
  have hh := (le_inv_mul_iff₀ hg.gap_pos).mp (hP (Λ.circleCharge hb.2))
  refine (circleCharge_rate ν p hβ hV hb.1.le hb.2
    (A := (4 * π) ^ 2 * (π * Real.exp 1) ^ 2) (a := b) (by positivity) hh ?_).trans_eq ?_
  · intro e
    refine (Λ.link_circleCharge_le ν h₀ hb.2 e).trans_eq ?_
    rw [cost_sq h₀]
    ring
  unfold f
  field_simp
  ring

/-- There is a universal constant `C > 0` such that for every connected graph with `β ≥ 52` and
`|V| ≥ 12`, and every set `S` of test functions containing the regularized winding with the cutoff
`cutoff β`, the gap of the gradient form on `S` is at most
`C (|E| / |V|) (β + 1)² exp (max (1, 2 π² β / |V|) - 2 β)`. -/
theorem circleGradient_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
      {Λ : Lattice V E} {r : V} (_ : ∀ v, Λ.Path v r) {β : ℝ} (h₀ : 0 ≤ β)
      {S : Set C(E → Circle, ℝ)}, 52 ≤ β → 12 ≤ Fintype.card V →
      Λ.circleCharge (cutoff_lt h₀) ∈ S →
      (Λ.circleWeight β).gradientGap ν S ≤
        C * (Fintype.card E / (Fintype.card V : ℝ)) * (β + 1) ^ 2 *
          Real.exp (max 1 (2 * π ^ 2 * β / Fintype.card V) - 2 * β) := by
  obtain ⟨A, hA, hc⟩ := exists_slope_cost
  refine ⟨960 * (4 * A) / π ^ 2, by positivity, ?_⟩
  intro V E _ _ _ _ Λ r p β h₀ S hβ hV hS
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hZ := (Λ.circleWeight β).mass_one_pos (fun _ ↦ ν)
  have hh := circleCharge_lower ν p hβ hV (one_le_cutoff h₀) (cutoff_lt h₀)
  have hd := Λ.hasAngularGradient_circleCharge (cutoff_lt h₀)
  have hg := (Λ.circleWeight β).gradientGap_spec ν hS hd (lt_of_lt_of_le (by positivity) hh)
  rw [mul_comm 2 β]
  refine circleCharge_rate ν p hβ hV (one_le_cutoff h₀) (cutoff_lt h₀) (by positivity)
    (hg.1 _ hS _ hd) ?_
  intro e
  refine (Λ.chargeGradient_le ν (by positivity) h₀ (cutoff_lt h₀) (hc h₀) e).trans_eq ?_
  rw [mul_comm 2 β]
  ring

end LGT.Lattice

namespace LGT.Lattice

open HeatBath Landscape AngleModel CircleHeatBath

variable {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
  (Λ : Lattice V E) {r : V}

/-- The continuous functions of the links which depend only on the divergences at the vertices. -/
def divergenceTests : Set C(E → Circle, ℝ) :=
  {f | ∀ x y, (∀ v, Λ.circleDivergence v x = Λ.circleDivergence v y) → f x = f y}

variable {Λ}

omit [Fintype V] in
/-- The set of functions of the divergences is invariant under addition of constants. -/
theorem divergenceTests_add_const (f : C(E → Circle, ℝ)) (hf : f ∈ Λ.divergenceTests) (c : ℝ) :
    ContinuousMap.const _ c + f ∈ Λ.divergenceTests := fun x y h ↦
  congrArg (c + ·) (hf x y h)

/-- The regularized winding is a function of the divergences. -/
theorem circleCharge_mem {b : ℝ} (hb : b < 2) : Λ.circleCharge hb ∈ Λ.divergenceTests := by
  intro x y h
  simp only [circleCharge, ContinuousMap.coe_mk, h]

/-- On a connected graph, a continuous function which is constant on every connected subset of a
level set of the action depends only on the divergences. -/
theorem levelTests_subset_divergenceTests (p : ∀ v, Λ.Path v r) :
    levelTests Λ.circleAction ⊆ Λ.divergenceTests := by
  intro f hf x y hxy
  obtain ⟨u, hu, h₀, h₁, h⟩ := flat_motion p (x := y / x) (by simp [hxy])
  let v (t : ℝ) := u t * x
  have hv : Continuous v := hu.mul continuous_const
  refine hf (Set.range v) (isPreconnected_range hv) x ⟨0, by simp [v, h₀]⟩
    y ⟨1, by simp [v, h₁]⟩ ?_
  rintro _ ⟨t, rfl⟩
  simp [circleAction, v, h]

variable [DecidableEq E] (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- Let `Λ` be connected with at least four vertices, and suppose that the entropy tensorizes over
the links with the constant `K`. Then the heat-bath gap and the heat-bath entropy rate are at least
`1 / K`, and for a set `S` of test functions which contains those of the divergences and is
invariant under constants, the gradient entropy rate on `S` is at least `1 / (125760 K)`. The
entropy rate is at most `1 + θ` times the gap, and twice the gradient entropy rate is at most the
gradient gap. -/
theorem circleRates_lower [Nonempty E] (p : ∀ v, Λ.Path v r) (hn : 4 ≤ Fintype.card V)
    {β K θ : ℝ} (hK : 0 < K) (hθ : 0 ≤ θ)
    (ht : (Λ.circleWeight β).Tensorizes (fun _ ↦ ν) univ K)
    {S : Set C(E → Circle, ℝ)} (hS : Λ.divergenceTests ⊆ S)
    (hs : ∀ f ∈ S, ∀ c, ContinuousMap.const _ c + f ∈ S) :
    let W := Λ.circleWeight β
    let μ := fun _ : E ↦ ν
    K⁻¹ ≤ W.gapL2 μ ∧
    K⁻¹ ≤ W.entropyRate μ univ θ ∧ W.entropyRate μ univ θ ≤ (1 + θ) * W.gapL2 μ ∧
    (125760 * K)⁻¹ ≤ W.gradientEntropyRate ν S ∧
    2 * W.gradientEntropyRate ν S ≤ W.gradientGap ν S := by
  have hh : FirstHarmonic Λ.circleAction := Λ.circleAction_harmonic
  have h := exists_circleAction_pos p hn
  rcases h with ⟨y, hy⟩
  obtain ⟨e, he⟩ := Function.ne_iff.mp (show (1 : E → Circle) ≠ y from
    fun h ↦ hy.ne (congrArg Λ.circleAction h))
  have : Nontrivial Circle := ⟨1, y e, he⟩
  have hg := hh.gradientGap_spec ν ⟨y, hy⟩ ((levelTests_subset_divergenceTests p).trans hS)
    (Λ.circleWeight β)
  obtain ⟨hm, hu⟩ := Weight.gradientEntropyRate_spec hs hg
  obtain ⟨_, hl, hu'⟩ := ht.entropyRate_spec hK hθ
  refine ⟨(ht.poincare hK.le).gapL2_spec_of_fullSupport.2.2.1, hl, hu', hm.2 ?_, hu⟩
  intro f _ D hd
  rw [inv_mul_le_iff₀ (by positivity), mul_comm (125760 : ℝ)]
  exact hh.logSobolev ν Λ.law_circleWeight hK.le ht hd

/-- Consider a family of connected graphs with `β → ∞`, `|V| → ∞` and `|E| / |V|` bounded, and
suppose that the entropy tensorizes over the links with the constant `c (β + 1)^m e^{2β}`. Then the
logarithms of the heat-bath gap, the heat-bath entropy rate, the gradient gap and the gradient
entropy rate, divided by `β`, all tend to `-2`. No relation between `β` and `|V|` is assumed. -/
theorem tendsto_log_circle_rates_of_tensorizes
    {ι : Type*} {l : Filter ι} {β : ι → ℝ} (hb : Tendsto β l atTop)
    {V E : ι → Type*} [∀ i, DecidableEq (V i)] [∀ i, Fintype (V i)]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] [∀ i, Nonempty (E i)]
    {Λ : ∀ i, Lattice (V i) (E i)} {r : ∀ i, V i} (p : ∀ i v, (Λ i).Path v (r i))
    (hn : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    {D c θ : ℝ} (hD : 0 < D)
    (hd : ∀ᶠ i in l, Fintype.card (E i) / (Fintype.card (V i) : ℝ) ≤ D)
    (hc : 0 < c) (m : ℕ)
    (ht : ∀ᶠ i in l, ((Λ i).circleWeight (β i)).Tensorizes (fun _ ↦ ν) univ
      (c * (β i + 1) ^ m * Real.exp (2 * β i)))
    (hθ : 0 ≤ θ) {S : ∀ i, Set C(E i → Circle, ℝ)}
    (hS : ∀ᶠ i in l, (Λ i).divergenceTests ⊆ S i)
    (hs : ∀ᶠ i in l, ∀ f ∈ S i, ∀ a, ContinuousMap.const _ a + f ∈ S i) :
    let W (i) := (Λ i).circleWeight (β i)
    Tendsto (fun i ↦ Real.log ((W i).gapL2 (fun _ ↦ ν)) / β i) l (𝓝 (-2)) ∧
    Tendsto (fun i ↦ Real.log ((W i).entropyRate (fun _ ↦ ν) univ θ) / β i) l (𝓝 (-2)) ∧
    Tendsto (fun i ↦ Real.log ((W i).gradientGap ν (S i)) / β i) l (𝓝 (-2)) ∧
    Tendsto (fun i ↦ Real.log ((W i).gradientEntropyRate ν (S i)) / β i) l (𝓝 (-2)) := by
  let W (i) := (Λ i).circleWeight (β i)
  let μ (i) := fun _ : E i ↦ ν
  let R (i) := Real.exp (max 1 (2 * π ^ 2 * β i / Fintype.card (V i)) - 2 * β i)
  let B (i) := (β i + 1) ^ 2 * R i
  let L (i) := Real.exp (-(2 * β i)) / (c * (β i + 1) ^ m)
  let A := 15360 * (π * Real.exp 1) ^ 2
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨C, hC, hu⟩ := circleGradient_upper ν
  have h : ∀ᶠ i in l, L i ≤ (W i).gapL2 (μ i) ∧ (W i).gapL2 (μ i) ≤ A * D * B i ∧
      L i ≤ (W i).entropyRate (μ i) univ θ ∧
      (W i).entropyRate (μ i) univ θ ≤ (1 + θ) * (A * D) * B i ∧
      Real.exp (-(2 * β i)) / (125760 * c * (β i + 1) ^ m) ≤
        (W i).gradientEntropyRate ν (S i) ∧
      (W i).gradientEntropyRate ν (S i) ≤ (W i).gradientGap ν (S i) ∧
      (W i).gradientGap ν (S i) ≤ C * D * B i := by
    filter_upwards [hn.eventually (eventually_ge_atTop 12), hb.eventually (eventually_ge_atTop 52),
      hd, ht, hS, hs] with i hn' hb' hd' ht' hS' hs'
    have h₀ : 0 ≤ β i := by linarith
    have hB : 0 ≤ B i := by unfold B R; positivity
    obtain ⟨hl, hl', hu', hg, hgg⟩ := circleRates_lower ν (p i) (by omega)
      (by positivity) hθ ht' hS' hs'
    have hk : (W i).gapL2 (μ i) ≤ A * D * B i := by
      refine (circleGap_upper ν (p i) hb' hn').trans ?_
      unfold B R
      rw [← mul_assoc (A * D)]
      unfold A
      gcongr
    have hle : 0 ≤ (W i).gradientEntropyRate ν (S i) := le_trans (by positivity) hg
    refine ⟨?_, hk, ?_, hu'.trans ?_, ?_, ?_, ?_⟩
    · unfold L
      rwa [Real.exp_neg, inv_div_left]
    · unfold L
      rwa [Real.exp_neg, inv_div_left]
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
    · rw [Real.exp_neg, inv_div_left, mul_assoc 125760 c,
        mul_assoc 125760]
      exact hg
    · exact (le_mul_of_one_le_left hle (by norm_num : (1 : ℝ) ≤ 2)).trans hgg
    · refine (hu (p i) h₀ hb' hn' (hS' (circleCharge_mem _))).trans ?_
      unfold B R
      rw [← mul_assoc (C * D)]
      gcongr
  have h₁ := tendsto_log_of_bounds hn hb hc (mul_pos hA hD) m 2
    (Δ := fun i ↦ (W i).gapL2 (μ i)) (by
      filter_upwards [h] with i hi
      exact ⟨hi.1, (hi.2.1.trans_eq (mul_assoc _ _ _).symm)⟩)
  refine ⟨h₁, tendsto_log_of_bounds hn hb hc
      (mul_pos (by positivity : 0 < 1 + θ) (mul_pos hA hD)) m 2 ?_,
    tendsto_log_of_bounds hn hb (mul_pos (by norm_num : (0 : ℝ) < 125760) hc)
      (mul_pos hC hD) m 2 ?_,
    tendsto_log_of_bounds hn hb (mul_pos (by norm_num : (0 : ℝ) < 125760) hc)
      (mul_pos hC hD) m 2 ?_⟩
  · filter_upwards [h] with i hi
    exact ⟨hi.2.2.1, hi.2.2.2.1.trans_eq (mul_assoc _ _ _).symm⟩
  · filter_upwards [h] with i hi
    obtain ⟨_, _, _, _, hl, hm, h'⟩ := hi
    exact ⟨hl.trans hm, h'.trans_eq (mul_assoc _ _ _).symm⟩
  filter_upwards [h] with i hi
  obtain ⟨_, _, _, _, hl, hm, h'⟩ := hi
  exact ⟨hl, (hm.trans h').trans_eq (mul_assoc _ _ _).symm⟩

end LGT.Lattice
