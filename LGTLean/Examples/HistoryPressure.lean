/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryTwoTimes
import LGTLean.Examples.TorusEnergyDensity
import LGTLean.Net.LinkStep
import LGTLean.Net.PressureJump

/-!
# The pressure of the closed histories

The partition functions of the closed histories of `LGTLean/Examples/HistoryTwoTimes.lean`, for a
finite group `G` of large order, on the `L × L` torus, `L = 2 ℓ`, with `r` steps in each of the `L`
slabs of time.

* `LGT.HistoryCells.eventually_log_sum`: at fixed `L` and for large `r` the logarithm of the total
  weight is `L l`, up to an error `1 + log |G ^ E|` that does not depend on `r`. Here `l` is the
  eigenvalue of `a Σ_e P_e + b Σ_p Q_p` with a positive eigenvector. The matrix of a step acts on
  this eigenvector nearly as `e^{l/r}` (`LGT.LinkStep.eventually_step`), and the trace of its power
  follows from `LGTLean/Net/PositiveEigenvector.lean`; no exponential of a matrix is used.
* `LGT.HistoryCells.densityLaw`: the law of the density of the flat plaquettes, for which the total
  weight is `∫ e^{b V y}` (`LGT.HistoryCells.partition_densityLaw`).
* `LGT.HistoryCells.exists_jump_eigenvalue`: **the limit of `l / L²` as a function of `b` has a
  jump of its slope** for large `|G|`. First `r` and then `L` becomes large; the limits are along
  one filter, `LGT.HistoryCells.iterated`, so that no uniformity in `b` is needed.
-/

open Finset Function Filter Topology MeasureTheory

noncomputable section

namespace LGT.HistoryCells

open LinkPotential LinkStep TorusDensity PressureJump

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

/-- The total weight of the histories as a trace. -/
theorem sum_circleWeight_eq_trace {w : ℝ} (hw : 0 < w) (x : ℝ) :
    ∑ g : Site ℓ r → G, circleWeight x w g = (symStep G ℓ x w ^ (2 * ℓ * r)).trace := by
  have hR : 1 < 2 * ℓ * r := by
    have h1 := NeZero.pos ℓ
    have h2 := NeZero.pos r
    nlinarith
  have h1 := sum_circleWeight_two (G := G) (ℓ := ℓ) (r := r) hw x (fun _ ↦ 1) (fun _ ↦ 1)
    one_pos hR
  have h3 : (Matrix.diagonal fun _ : Conf G ℓ ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one
  rw [h3, Matrix.one_mul, Matrix.mul_one, ← pow_add, Nat.add_sub_cancel' hR.le] at h1
  rw [← h1]
  simp

theorem flatNumber_eq (h : Conf G ℓ) : flatNumber (2 * ℓ) h = flatCount h := by
  simp [flatNumber, flatCount]

theorem symStep_nonneg {x w : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w) (h h' : Conf G ℓ) :
    0 ≤ symStep G ℓ x w h h' := by
  rw [symStep, Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine mul_nonneg (mul_nonneg (pow_nonneg hw _) (prod_nonneg fun e _ ↦ ?_)) (pow_nonneg hw _)
  split_ifs <;> linarith

/-- The matrix of a step is a step of the operator `K = a Σ_e P_e + b Σ_p Q_p`. -/
theorem symStep_mulVec {a b s x w : ℝ} (hx : x = s * (a / Fintype.card G))
    (hw : w = Real.exp (s * b / 4)) (φ : Conf G ℓ → ℝ) (h : Conf G ℓ) :
    (symStep G ℓ x w).mulVec (fun h' ↦ (w ^ (2 * flatCount h'))⁻¹ * φ h') h =
      (w ^ (2 * flatCount h))⁻¹ * step a (fun h ↦ b * flatNumber (2 * ℓ) h) s φ h := by
  have hw0 : 0 < w := by rw [hw]; exact Real.exp_pos _
  have h1 : Real.exp (s * (b * flatNumber (2 * ℓ) h)) =
      w ^ (2 * flatCount h) * w ^ (2 * flatCount h) := by
    rw [← pow_add, hw, ← Real.exp_natCast_mul, flatNumber_eq]
    congr 1
    push_cast
    ring
  rw [step_eq, h1, mul_assoc, inv_mul_cancel_left₀ (pow_pos hw0 _).ne', Matrix.mulVec, dotProduct,
    mul_sum]
  refine sum_congr rfl fun h' _ ↦ ?_
  rw [symStep, Matrix.mul_diagonal, Matrix.diagonal_mul, linkMatrix, Matrix.of_apply, ← hx]
  have h2 := (pow_pos hw0 (2 * flatCount h')).ne'
  field_simp

/-- **The rate of the total weight at a fixed size**, for short steps. -/
theorem eventually_log_sum {a b l ε : ℝ} (ha : 0 < a) {φ : Conf G ℓ → ℝ}
    (hφ : IsTop a (fun h ↦ b * flatNumber (2 * ℓ) h) l φ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], |Real.log (∑ g : Site ℓ r → G,
      circleWeight ((r : ℝ)⁻¹ * (a / Fintype.card G)) (Real.exp ((r : ℝ)⁻¹ * b / 4)) g) -
        2 * ℓ * l| ≤ ε + Real.log (Fintype.card (Conf G ℓ)) := by
  have hℓ : (0 : ℝ) < ℓ := Nat.cast_pos.2 (NeZero.pos ℓ)
  set ε' := ε / (2 * ℓ) with hε'
  have h0 : 0 < ε' := by positivity
  have h1 := (tendsto_inv_atTop_nhdsGT_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_step hφ h0)
  filter_upwards [h1, eventually_gt_atTop 0] with r h2 hr _
  simp only [comp_apply] at h2
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  set x := (r : ℝ)⁻¹ * (a / Fintype.card G) with hx
  set w := Real.exp ((r : ℝ)⁻¹ * b / 4) with hw
  have hx0 : 0 ≤ x := by positivity
  have hw0 : 0 < w := Real.exp_pos _
  rw [sum_circleWeight_eq_trace hw0]
  set Φ : Conf G ℓ → ℝ := fun h' ↦ (w ^ (2 * flatCount h'))⁻¹ * φ h' with hΦ
  have hΦ0 : ∀ h, 0 < Φ h := fun h ↦ mul_pos (inv_pos.2 (pow_pos hw0 _)) (hφ.pos h)
  have hc : (0 : ℝ) < Fintype.card (Conf G ℓ) := Nat.cast_pos.2 Fintype.card_pos
  have hexp : ∀ y : ℝ, Real.exp ((r : ℝ)⁻¹ * y) ^ (2 * ℓ * r) = Real.exp (2 * ℓ * y) := fun y ↦ by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  have h3 := PositiveEigenvector.trace_pow_le (S := symStep G ℓ x w) (Φ := Φ)
    (ρ := Real.exp ((r : ℝ)⁻¹ * (l + ε'))) (symStep_nonneg hx0 hw0.le) hΦ0 (Real.exp_pos _).le
    (fun h ↦ by
      rw [hΦ, symStep_mulVec hx hw, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h2 h).2 (inv_pos.2 (pow_pos hw0 _)).le) (2 * ℓ * r)
  have h4 := PositiveEigenvector.le_trace_pow (S := symStep G ℓ x w) (Φ := Φ)
    (ρ := Real.exp ((r : ℝ)⁻¹ * (l - ε'))) (symStep_nonneg hx0 hw0.le) (symStep_posSemidef hx0 w)
    hΦ0 (Real.exp_pos _).le
    (fun h ↦ by
      rw [hΦ, symStep_mulVec hx hw, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h2 h).1 (inv_pos.2 (pow_pos hw0 _)).le) (2 * ℓ * r)
  rw [hexp] at h3 h4
  have ht : 0 < (symStep G ℓ x w ^ (2 * ℓ * r)).trace :=
    (mul_pos_iff_of_pos_left hc).1 ((Real.exp_pos _).trans_le h4)
  have h5 := Real.log_le_log ht h3
  have h6 := Real.log_le_log (Real.exp_pos _) h4
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at h5
  rw [Real.log_mul hc.ne' ht.ne', Real.log_exp] at h6
  have h7 : 2 * ℓ * ε' = ε := by rw [hε']; field_simp
  rw [abs_le]
  constructor <;> nlinarith

/-! ### The law of the density -/

/-- The law of the density of the flat plaquettes without the magnetic term. -/
def densityLaw (G : Type*) [Group G] [Fintype G] [DecidableEq G] (ℓ r : ℕ) [NeZero ℓ] [NeZero r]
    (x : ℝ) : Measure ℝ :=
  ∑ g : Site ℓ r → G, ENNReal.ofReal (circleWeight x 1 g) • Measure.dirac (flatDensity g)

instance (x : ℝ) : IsFiniteMeasure (densityLaw G ℓ r x) :=
  Finset.sum_induction _ (fun μ : Measure ℝ ↦ IsFiniteMeasure μ) (fun _ _ _ _ ↦ inferInstance)
    inferInstance fun _ _ ↦ Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem integral_densityLaw {x : ℝ} (hx : 0 ≤ x) (f : ℝ → ℝ) :
    ∫ y, f y ∂densityLaw G ℓ r x = ∑ g : Site ℓ r → G, circleWeight x 1 g * f (flatDensity g) := by
  rw [densityLaw, integral_finsetSum_measure fun g _ ↦ ?_]
  · refine sum_congr rfl fun g _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
      (circleWeight_nonneg hx zero_le_one g), smul_eq_mul]
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem densityLaw_mem (x : ℝ) : ∀ᵐ y ∂densityLaw G ℓ r x, y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [densityLaw, ae_finsetSum_measure_iff]
  intro g _
  refine Measure.ae_smul_measure ?_ _
  exact (mem_ae_dirac_iff measurableSet_Icc).2 (flatDensity_mem g)

/-- The magnetic factor of a history is a function of the density. -/
theorem circleWeight_eq_exp {x b : ℝ} (g : Site ℓ r → G) :
    circleWeight x (Real.exp ((r : ℝ)⁻¹ * b / 4)) g = circleWeight x 1 g *
      Real.exp (b * (2 * ℓ * (2 * ℓ) ^ 2) * flatDensity g) := by
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  have hℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne ℓ)
  have h1 : b * (2 * ℓ * (2 * ℓ) ^ 2) * flatDensity g =
      ∑ t : ZMod (2 * ℓ * r), (4 * flatCount (conf g t) : ℕ) * ((r : ℝ)⁻¹ * b / 4) := by
    rw [flatDensity, ← sum_mul]
    simp only [Fintype.card_prod, ZMod.card]
    push_cast
    rw [← mul_sum]
    field_simp
  rw [h1, Real.exp_sum, circleWeight, circleWeight, ← prod_mul_distrib]
  refine prod_congr rfl fun t _ ↦ ?_
  rw [Real.exp_natCast_mul, one_pow, mul_one]
  rfl

theorem partition_densityLaw {x : ℝ} (hx : 0 ≤ x) (b : ℝ) :
    partition (densityLaw G ℓ r x) (2 * ℓ * (2 * ℓ) ^ 2) b =
      ∑ g : Site ℓ r → G, circleWeight x (Real.exp ((r : ℝ)⁻¹ * b / 4)) g := by
  rw [partition, integral_densityLaw hx]
  exact sum_congr rfl fun g _ ↦ (circleWeight_eq_exp g).symm

theorem densityLaw_ne_zero {x : ℝ} (hx : 0 ≤ x) : densityLaw G ℓ r x ≠ 0 := fun h ↦ by
  have h1 := integral_densityLaw (G := G) (ℓ := ℓ) (r := r) hx fun _ ↦ 1
  rw [h, integral_zero_measure] at h1
  have h2 : 0 < ∑ g : Site ℓ r → G, circleWeight x 1 g * 1 :=
    sum_pos' (fun g _ ↦ by rw [mul_one]; exact circleWeight_nonneg hx zero_le_one g)
      ⟨fun _ ↦ 1, mem_univ _, by
        rw [mul_one, circleWeight]
        refine prod_pos fun t _ ↦ mul_pos (prod_pos fun e _ ↦ ?_) (by simp)
        simp only [conf, ite_true]
        positivity⟩
  exact h2.ne h1

theorem card_conf : Real.log (Fintype.card (Conf G ℓ)) =
    2 * (2 * ℓ) ^ 2 * Real.log (Fintype.card G) := by
  rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow, Fintype.card_prod, Fintype.card_prod, ZMod.card,
    Fintype.card_bool]
  push_cast
  ring

/-! ### The jump of the pressure -/

/-- First the number of the steps in a slab, and then the size of the torus, becomes large. -/
def iterated : Filter (ℕ × ℕ) := atTop.bind fun m ↦ map (Prod.mk m) atTop

theorem eventually_iterated {p : ℕ × ℕ → Prop} :
    (∀ᶠ n in iterated, p n) ↔ ∀ᶠ m in atTop, ∀ᶠ k in atTop, p (m, k) := by
  simp only [iterated, eventually_bind, eventually_map]

instance : iterated.NeBot := by
  refine ⟨fun h ↦ ?_⟩
  have h1 : ∀ᶠ n in iterated, False := by rw [h]; exact eventually_bot
  rw [eventually_iterated] at h1
  obtain ⟨m, hm⟩ := h1.exists
  exact hm.exists.elim fun _ h ↦ h

set_option maxRecDepth 4096 in
/-- **The jump of the largest eigenvalue per plaquette.** Let `t ^ 224 = |G|` be large, `a > 0`, and
for `b ∈ (a, 4 a)` let `g b` be the limit of `l_L / L²`, `l_L` the eigenvalue of
`a Σ_e P_e + b Σ_p Q_p` with a positive eigenvector on the `L × L` torus. There is one point `c`
such that all slopes of `g` in `(a, c)` are at most `η`, and all slopes in `(c, 4 a)` at least
`1 - η`, if `4 (768 e + 2) u ≤ η²` and `24 / t ≤ u ^ 4`. -/
theorem exists_jump_eigenvalue {t u η : ℝ} (ht : 1 < t) (hq : t ^ 224 = Fintype.card G)
    (hlog : 4928 * Real.log (t ^ 4) ≤ t ^ 4) (hu0 : 0 ≤ u) (hu : 32 * Real.exp 1 * u ≤ 1)
    (htu : 24 / t ≤ u ^ 4) (hη : 0 < η) (hη1 : η < 1 / 2)
    (huη : 4 * (768 * Real.exp 1 + 2) * u ≤ η ^ 2) {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    {l : ℝ → ℕ → ℝ} (hl : ∀ b, ∀ (L : ℕ) [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      IsTop a (fun h ↦ b * flatNumber L h) (l b L) φ)
    (hg : ∀ b ∈ Set.Ioo a (4 * a), Tendsto (fun L : ℕ ↦ l b L / (L : ℝ) ^ 2) atTop (𝓝 (g b))) :
    ∃ c ∈ Set.Icc a (4 * a), (∀ x y, a < x → x < y → y < c → g y - g x ≤ η * (y - x)) ∧
      ∀ x y, c < x → x < y → y < 4 * a → (1 - η) * (y - x) ≤ g y - g x := by
  set lg := Real.log (Fintype.card G) with hlg
  have hq1 : (1 : ℝ) < Fintype.card G := by rw [← hq]; exact one_lt_pow₀ ht (by norm_num : (224 : ℕ) ≠ 0)
  have hlg0 : 0 < lg := Real.log_pos hq1
  set τ := 4 * lg / a with hτ
  have hτ0 : 0 < τ := by positivity
  have hτa : τ * a = 4 * lg := by rw [hτ]; field_simp
  -- the couplings for one slab
  have hl' : ∀ b, ∀ (L : ℕ) [NeZero L], ∃ φ : ((ZMod L × ZMod L) × Bool → G) → ℝ,
      IsTop (4 * lg) (fun h ↦ τ * b * flatNumber L h) (τ * l b L) φ := fun b L _ ↦ by
    obtain ⟨φ, h1⟩ := hl b L
    refine ⟨φ, h1.pos, fun h ↦ ?_⟩
    have h2 : op a (fun h ↦ b * flatNumber L h) φ h = l b L * φ h := h1.op_eq h
    change op (4 * lg) (fun h ↦ τ * b * flatNumber L h) φ h = _
    rw [op_eq] at h2 ⊢
    rw [← hτa, mul_assoc τ (l b L), ← h2]
    ring
  set x : ℕ × ℕ → ℝ := fun n ↦ ((n.2 + 1 : ℕ) : ℝ)⁻¹ * (4 * lg / Fintype.card G) with hx
  have hx0 : ∀ n, 0 ≤ x n := fun n ↦ by positivity
  set V : ℕ × ℕ → ℝ := fun n ↦
    τ * (2 * ((n.1 + 1 : ℕ) : ℝ) * (2 * ((n.1 + 1 : ℕ) : ℝ)) ^ 2) with hV
  have hpart : ∀ n b, partition (densityLaw G (n.1 + 1) (n.2 + 1) (x n)) (V n) b =
      ∑ g : Site (n.1 + 1) (n.2 + 1) → G,
        circleWeight (x n) (Real.exp (((n.2 + 1 : ℕ) : ℝ)⁻¹ * (τ * b) / 4)) g := fun n b ↦ by
    rw [← partition_densityLaw (hx0 n) (τ * b), partition, partition]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with y
    rw [hV]
    ring_nf
  have hsize : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hstep : ∀ {p : ℕ → Prop}, (∀ᶠ r in atTop, p r) → ∀ᶠ k in atTop, p (k + 1) := fun h ↦
    (tendsto_add_atTop_nat 1).eventually h
  have hV1 : Tendsto V iterated atTop := by
    have h1 : Tendsto (fun m : ℕ ↦ τ * (2 * ((m + 1 : ℕ) : ℝ) * (2 * ((m + 1 : ℕ) : ℝ)) ^ 2)) atTop
        atTop := by
      have h2 := hsize.const_mul_atTop (two_pos : (0 : ℝ) < 2)
      exact (h2.atTop_mul_atTop₀ ((tendsto_pow_atTop two_ne_zero).comp h2)).const_mul_atTop hτ0
    refine tendsto_atTop.2 fun M ↦ eventually_iterated.2 ?_
    filter_upwards [h1.eventually (eventually_ge_atTop M)] with m hm
    exact .of_forall fun _ ↦ hm
  refine exists_jump (F := iterated) (ν := fun n ↦ densityLaw G (n.1 + 1) (n.2 + 1) (x n)) (V := V)
    (fun n ↦ densityLaw_mem _) (fun n ↦ densityLaw_ne_zero (hx0 n)) hV1 hη hη1 (by linarith)
    (fun b hb ↦ ?_) fun b hb ↦ ?_
  · -- the limit of the pressure
    refine Metric.tendsto_nhds.2 fun ε hε ↦ eventually_iterated.2 ?_
    have hV2 : Tendsto (fun m : ℕ ↦ (τ * (2 * ((m + 1 : ℕ) : ℝ) *
        (2 * ((m + 1 : ℕ) : ℝ)) ^ 2))⁻¹ * 1 + a / (4 * ((m + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have h2 := hsize.const_mul_atTop (two_pos : (0 : ℝ) < 2)
      have h3 := ((h2.atTop_mul_atTop₀
        ((tendsto_pow_atTop two_ne_zero).comp h2)).const_mul_atTop hτ0).inv_tendsto_atTop.mul_const
          (1 : ℝ)
      have h4 := (hsize.const_mul_atTop (four_pos : (0 : ℝ) < 4)).const_div_atTop a
      simpa using h3.add h4
    have h5 : Tendsto (fun m : ℕ ↦ l b (2 * (m + 1)) / ((2 * (m + 1) : ℕ) : ℝ) ^ 2) atTop
        (𝓝 (g b)) := (hg b hb).comp (tendsto_atTop_mono (fun m ↦ by simp only [id]; omega)
        tendsto_id)
    filter_upwards [hV2.eventually (gt_mem_nhds (half_pos hε)),
      h5.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with m h6 h7
    obtain ⟨φ, hφ⟩ := hl' b (2 * (m + 1))
    have h8 := hstep (eventually_log_sum (G := G) (ℓ := m + 1) (by positivity : 0 < 4 * lg) hφ
      one_pos)
    filter_upwards [h8] with k h9
    have h10 := h9
    rw [card_conf, ← hlg] at h10
    have hp := hpart (m, k) b
    dsimp only at hp
    rw [hp]
    set Z := Real.log (∑ g : Site (m + 1) (k + 1) → G,
      circleWeight (x (m, k)) (Real.exp (((k + 1 : ℕ) : ℝ)⁻¹ * (τ * b) / 4)) g) with hZ
    have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hVp : 0 < V (m, k) := by positivity
    have h11 : (V (m, k))⁻¹ * Z - l b (2 * (m + 1)) / ((2 * (m + 1) : ℕ) : ℝ) ^ 2 =
        (V (m, k))⁻¹ * (Z - 2 * ((m + 1 : ℕ) : ℝ) * (τ * l b (2 * (m + 1)))) := by
      simp only [hV]
      push_cast
      field_simp
    have h12 : (V (m, k))⁻¹ * (1 + 2 * (2 * ((m + 1 : ℕ) : ℝ)) ^ 2 * lg) =
        (V (m, k))⁻¹ * 1 + a / (4 * ((m + 1 : ℕ) : ℝ)) := by
      have : lg = τ * a / 4 := by linarith
      simp only [hV]
      rw [this]
      field_simp
    have h13 : |(V (m, k))⁻¹ * Z - l b (2 * (m + 1)) / ((2 * (m + 1) : ℕ) : ℝ) ^ 2| < ε / 2 := by
      rw [h11, abs_mul, abs_of_pos (inv_pos.2 hVp)]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h10 (inv_pos.2 hVp).le) ?_
      rw [h12]
      exact h6
    rw [Real.dist_eq] at h7 ⊢
    calc _ = |((V (m, k))⁻¹ * Z - l b (2 * (m + 1)) / ((2 * (m + 1) : ℕ) : ℝ) ^ 2) +
          (l b (2 * (m + 1)) / ((2 * (m + 1) : ℕ) : ℝ) ^ 2 - g b)| := by apply congrArg abs; ring
      _ ≤ _ := abs_add_le _ _
      _ < ε := by linarith
  · -- the density is nearly zero or nearly one
    refine eventually_iterated.2 ?_
    filter_upwards [eventually_ge_atTop 232] with m hm
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4 * lg))] with k hk
    have hp := hpart (m, k) b
    dsimp only at hp
    rw [integral_densityLaw (hx0 _), hp]
    have h1 := sum_density_le_of_large (G := G) (ℓ := m + 1) (r := k + 1) (β := τ * b / 4) ht.le hq
      hlog (by omega) (by push_cast; linarith) (by
        have : τ * a ≤ τ * b := mul_le_mul_of_nonneg_left hb.1.le hτ0.le
        linarith) hu0 hu htu (x := x (m, k))
      (w := Real.exp (((k + 1 : ℕ) : ℝ)⁻¹ * (τ * b) / 4)) (by
        rw [show x (m, k) = ((k + 1 : ℕ) : ℝ)⁻¹ * (4 * lg / Fintype.card G) from rfl,
          inv_mul_eq_div, div_div, mul_comm (Fintype.card G : ℝ)]) (by congr 1; ring)
    refine (le_of_eq (sum_congr rfl fun g _ ↦ ?_)).trans (h1.trans ?_)
    · rw [circleWeight_eq_exp]
      simp only [hV]
      ring_nf
    · have h2 : 0 ≤ ∑ g : Site (m + 1) (k + 1) → G,
          circleWeight (x (m, k)) (Real.exp (((k + 1 : ℕ) : ℝ)⁻¹ * (τ * b) / 4)) g :=
        sum_nonneg fun g _ ↦ circleWeight_nonneg (hx0 _) (Real.exp_pos _).le g
      nlinarith [mul_le_mul_of_nonneg_right huη h2]

end LGT.HistoryCells

end
