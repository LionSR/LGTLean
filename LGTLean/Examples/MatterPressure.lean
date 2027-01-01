/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MatterPhases

/-!
# The pressure of the histories of links and matter variables

On the `L × L` torus let `l` be the eigenvalue with a positive eigenvector of

`Σ_e a P_e + Σ_v J P_v + b #{flat plaquettes} + h #{aligned links}`

on the functions of the links and matter variables, for a finite group `G` (`LGT.MatterCells.pot` is
the diagonal part). No Gauss law is imposed.

* `LGT.CircleLaw.densityLaw`, `LGT.CircleLaw.partition_densityLaw`: the total weight of the closed
  histories as a function of the coupling of a density.
* `LGT.MatterCells.exists_jump_of_density`: if a density of events has the values nearly zero or
  nearly one only, then the limit of the eigenvalue per event, as a function of the coupling of
  this density, has one jump of its slope.
* `LGT.MatterCells.exists_jump_aligned`: **so it is for the aligned links, that is for `h`**, for
  all groups of large order, at fixed `a, b, J > 0` and on every interval of `h ≥ 0`.
* `LGT.MatterCells.exists_jump_flat`: **and for the flat plaquettes, that is for `b`**, at fixed
  `a, J > 0` and `h ≥ 0`, on every interval of `b` above a positive number.

First the number of the steps and then the size of the torus becomes large, as in
`LGTLean/Examples/HistoryPressure.lean`.
-/

open Finset Function Filter Topology MeasureTheory

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT.CircleLaw

open HistoryCells PressureJump

variable {ℓ r : ℕ} [NeZero ℓ] [NeZero r] {V X ι : Type*} [Fintype V] [DecidableEq V] [Fintype X]
  [DecidableEq X] [Fintype ι] (Q : ι → (V → X) → Prop)

open scoped Classical in
/-- The number of the events. -/
def count (U : V → X) : ℝ := ∑ i, if Q i U then 1 else 0

/-- The law of the density of the events. -/
def densityLaw (ℓ r : ℕ) [NeZero ℓ] [NeZero r] (z : V → ℝ) (W : (V → X) → ℝ) : Measure ℝ :=
  ∑ g : V × ZMod (2 * ℓ * r) → X, ENNReal.ofReal (law z W g) • Measure.dirac (density Q g)

instance (z : V → ℝ) (W : (V → X) → ℝ) : IsFiniteMeasure (densityLaw Q ℓ r z W) :=
  Finset.sum_induction _ (fun μ : Measure ℝ ↦ IsFiniteMeasure μ) (fun _ _ _ _ ↦ inferInstance)
    inferInstance fun _ _ ↦ Measure.smul_finite _ ENNReal.ofReal_ne_top

variable {z : V → ℝ} {W : (V → X) → ℝ}

theorem integral_densityLaw (hz : ∀ e, 0 ≤ z e) (hW : ∀ h, 0 < W h) (f : ℝ → ℝ) :
    ∫ y, f y ∂densityLaw Q ℓ r z W =
      ∑ g : V × ZMod (2 * ℓ * r) → X, law z W g * f (density Q g) := by
  rw [densityLaw, integral_finsetSum_measure fun g _ ↦ ?_]
  · refine sum_congr rfl fun g _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (law_nonneg hz hW g),
      smul_eq_mul]
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem densityLaw_mem (z : V → ℝ) (W : (V → X) → ℝ) :
    ∀ᵐ y ∂densityLaw Q ℓ r z W, y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [densityLaw, ae_finsetSum_measure_iff]
  intro g _
  refine Measure.ae_smul_measure ?_ _
  exact (mem_ae_dirac_iff measurableSet_Icc).2 (density_mem Q g)

theorem densityLaw_ne_zero [Nonempty X] (hz : ∀ e, 0 ≤ z e) (hW : ∀ h, 0 < W h) :
    densityLaw Q ℓ r z W ≠ 0 := fun h ↦ by
  have h1 := integral_densityLaw (ℓ := ℓ) (r := r) Q hz hW fun _ ↦ 1
  rw [h, integral_zero_measure] at h1
  obtain ⟨x⟩ := ‹Nonempty X›
  have h2 : 0 < ∑ g : V × ZMod (2 * ℓ * r) → X, law z W g * 1 :=
    sum_pos' (fun g _ ↦ by rw [mul_one]; exact law_nonneg hz hW g)
      ⟨fun _ ↦ x, mem_univ _, by
        rw [mul_one, law]
        refine prod_pos fun t _ ↦ mul_pos (prod_pos fun e _ ↦ ?_) (hW _)
        have := hz e
        simp only [conf, ite_true]
        positivity⟩
  exact h2.ne h1

/-- A factor for each event is a function of the density. -/
theorem law_mul_exp (z : V → ℝ) (W : (V → X) → ℝ) (c : ℝ) (g : V × ZMod (2 * ℓ * r) → X) :
    law z (fun h ↦ W h * Real.exp ((r : ℝ)⁻¹ * (c * count Q h))) g =
      law z W g * Real.exp (c * (2 * ℓ * Fintype.card ι) * density Q g) := by
  classical
  have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
  have hℓ : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne ℓ)
  have h1 : c * (2 * ℓ * Fintype.card ι) * density Q g =
      ∑ t : ZMod (2 * ℓ * r), (r : ℝ)⁻¹ * (c * count Q (conf g t)) := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [count, density]
    have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [← mul_sum, ← mul_sum, density, Fintype.sum_prod_type, Fintype.card_prod, ZMod.card]
    have h2 : ∀ S : ℝ, c * (2 * ℓ * Fintype.card ι) * (S / ((2 * ℓ * r * Fintype.card ι : ℕ) : ℝ))
        = (r : ℝ)⁻¹ * (c * S) := fun S ↦ by
      push_cast
      field_simp
    rw [h2]
    congr!
  rw [h1, Real.exp_sum, law, law, ← prod_mul_distrib]
  exact prod_congr rfl fun t _ ↦ (mul_assoc _ _ _).symm

theorem partition_densityLaw (hz : ∀ e, 0 ≤ z e) (hW : ∀ h, 0 < W h) (c : ℝ) :
    partition (densityLaw Q ℓ r z W) (2 * ℓ * Fintype.card ι) c =
      ∑ g : V × ZMod (2 * ℓ * r) → X,
        law z (fun h ↦ W h * Real.exp ((r : ℝ)⁻¹ * (c * count Q h))) g := by
  rw [partition, integral_densityLaw Q hz hW]
  exact sum_congr rfl fun g _ ↦ (law_mul_exp Q z W c g).symm

end LGT.CircleLaw

namespace LGT.MatterCells

open GroupElement HistoryCells CircleLaw PressureJump VariableRates

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- **The diagonal part of the operator**: `b` for each flat plaquette, `h` for each aligned
link. -/
def pot {L : ℕ} [NeZero L] (b h : ℝ) (U : Var L → G) : ℝ :=
  b * count FlatAt U + h * count Aligned U

theorem weight_eq_exp {L : ℕ} [NeZero L] {r : ℝ} (hr : r ≠ 0) (β η : ℝ) (U : Var L → G) :
    weight (Real.exp (β / (2 * r)) ^ 2) (Real.exp (η / (4 * r)) ^ 4) U =
      Real.exp (r⁻¹ * pot β η U) := by
  classical
  have h1 : Real.exp (β / (2 * r)) ^ 2 = Real.exp (r⁻¹ * β) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  have h2 : Real.exp (η / (4 * r)) ^ 4 = Real.exp (r⁻¹ * η) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  have h3 : ∀ (P : Prop) [Decidable P] (y : ℝ), (if P then Real.exp y else 1) =
      Real.exp (y * if P then 1 else 0) := fun P _ y ↦ by split_ifs <;> simp
  rw [h1, h2, weight]
  simp only [h3, ← Real.exp_sum, ← Real.exp_add, ← mul_sum]
  rw [pot, count, count]
  congr 1
  rw [mul_add, mul_assoc, mul_assoc]
  congr!

theorem rate_smul {L : ℕ} (c x y : ℝ) (e : Var L) : c * rate x y e = rate (c * x) (c * y) e := by
  rcases e with e | v <;> rfl

theorem card_values (L : ℕ) [NeZero L] : Real.log (Fintype.card (Var L → G)) =
    3 * (L : ℝ) ^ 2 * Real.log (Fintype.card G) := by
  rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_prod, ZMod.card, Fintype.card_bool]
  push_cast
  ring

/-- **The jump of the slope for a density with the values zero and one only.** `Q L` are events on
the `L × L` torus, `k L²` of them, and `c` is their coupling; `b' c`, `h' c` are the couplings of
the operator. `τ` is the length of a slab. -/
theorem exists_jump_of_density {ι : ℕ → Type*} [instF : ∀ L [NeZero L], Fintype (ι L)]
    (Q : ∀ L, ι L → (Var L → G) → Prop) {k : ℝ} (hk : 0 < k)
    (hcard : ∀ L [NeZero L], (Fintype.card (ι L) : ℝ) = k * (L : ℝ) ^ 2)
    {a J : ℝ} (ha : 0 < a) (hJ : 0 < J) {b' h' : ℝ → ℝ} {p₀ : ∀ L, (Var L → G) → ℝ}
    (hpot : ∀ c L [NeZero L] (U : Var L → G), pot (b' c) (h' c) U = p₀ L U + c * count (Q L) U)
    {A B τ η : ℝ} (hAB : A < B) (hτ : 0 < τ) (hη : 0 < η) (hη1 : η < 1 / 2)
    (hdens : ∀ c ∈ Set.Ioo A B, ∀ᶠ ℓ : ℕ in atTop, ∀ [NeZero ℓ], ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      ∑ g : Hist G ℓ r, circleWeight (τ * a / (r * Fintype.card G)) (τ * J / (r * Fintype.card G))
        (Real.exp (τ * b' c / (2 * r))) (Real.exp (τ * h' c / (4 * r))) g *
          (density (Q (2 * ℓ)) g * (1 - density (Q (2 * ℓ)) g)) ≤
        η ^ 2 / 2 * ∑ g : Hist G ℓ r, circleWeight (τ * a / (r * Fintype.card G))
          (τ * J / (r * Fintype.card G)) (Real.exp (τ * b' c / (2 * r)))
            (Real.exp (τ * h' c / (4 * r))) g)
    {g : ℝ → ℝ} {l : ℝ → ℕ → ℝ} (hl : ∀ c, ∀ (L : ℕ) [NeZero L], ∃ φ : (Var L → G) → ℝ,
      IsTop (rate a J) (pot (b' c) (h' c)) (l c L) φ)
    (hg : ∀ c ∈ Set.Ioo A B, Tendsto (fun L : ℕ ↦ l c L / (k * (L : ℝ) ^ 2)) atTop (𝓝 (g c))) :
    ∃ c ∈ Set.Icc A B, (∀ x y, A < x → x < y → y < c → g y - g x ≤ η * (y - x)) ∧
      ∀ x y, c < x → x < y → y < B → (1 - η) * (y - x) ≤ g y - g x := by
  set lg := Real.log (Fintype.card G) with hlg
  have hlg0 : 0 ≤ lg := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := G))
  -- the law without the coupling
  set z : ∀ n : ℕ × ℕ, Var (2 * (n.1 + 1)) → ℝ := fun n ↦
    rate (τ * a / (((n.2 + 1 : ℕ) : ℝ) * Fintype.card G))
      (τ * J / (((n.2 + 1 : ℕ) : ℝ) * Fintype.card G)) with hz
  have hz0 : ∀ n e, 0 ≤ z n e := fun n ↦ rate_nonneg (by positivity) (by positivity)
  set W : ∀ n : ℕ × ℕ, (Var (2 * (n.1 + 1)) → G) → ℝ := fun n U ↦
    Real.exp (((n.2 + 1 : ℕ) : ℝ)⁻¹ * (τ * p₀ _ U)) with hW
  have hW0 : ∀ n U, 0 < W n U := fun n U ↦ Real.exp_pos _
  set V : ℕ × ℕ → ℝ := fun n ↦
    τ * (2 * ((n.1 + 1 : ℕ) : ℝ) * (k * (2 * ((n.1 + 1 : ℕ) : ℝ)) ^ 2)) with hV
  have hweight : ∀ (n : ℕ × ℕ) c (U : Var (2 * (n.1 + 1)) → G),
      W n U * Real.exp (((n.2 + 1 : ℕ) : ℝ)⁻¹ * (τ * c * count (Q _) U)) =
        Real.exp (((n.2 + 1 : ℕ) : ℝ)⁻¹ * pot (τ * b' c) (τ * h' c) U) := fun n c U ↦ by
    have h1 : pot (τ * b' c) (τ * h' c) U = τ * pot (b' c) (h' c) U := by
      rw [pot, pot]
      ring
    simp only [hW]
    rw [← Real.exp_add, h1, hpot]
    congr 1
    ring
  have hlaw : ∀ (n : ℕ × ℕ) c (g : Hist G (n.1 + 1) (n.2 + 1)),
      circleWeight (τ * a / (((n.2 + 1 : ℕ) : ℝ) * Fintype.card G))
        (τ * J / (((n.2 + 1 : ℕ) : ℝ) * Fintype.card G))
        (Real.exp (τ * b' c / (2 * ((n.2 + 1 : ℕ) : ℝ))))
        (Real.exp (τ * h' c / (4 * ((n.2 + 1 : ℕ) : ℝ)))) g =
      law (z n) (fun U ↦ W n U * Real.exp (((n.2 + 1 : ℕ) : ℝ)⁻¹ * (τ * c * count (Q _) U))) g :=
    fun n c g ↦ by
      rw [circleWeight_eq_law]
      congr 1
      funext U
      rw [hweight, weight_eq_exp (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))]
  have hVcard : ∀ n : ℕ × ℕ, ∀ c, c * V n =
      τ * c * (2 * ((n.1 + 1 : ℕ) : ℝ) * Fintype.card (ι (2 * (n.1 + 1)))) := fun n c ↦ by
    rw [hcard]
    simp only [hV]
    push_cast
    ring
  have hpart : ∀ n c, partition (densityLaw (Q (2 * (n.1 + 1))) (n.1 + 1) (n.2 + 1) (z n) (W n))
      (V n) c = ∑ g : Hist G (n.1 + 1) (n.2 + 1), law (z n) (fun U ↦ W n U *
        Real.exp (((n.2 + 1 : ℕ) : ℝ)⁻¹ * (τ * c * count (Q _) U))) g := fun n c ↦ by
    rw [← partition_densityLaw (Q (2 * (n.1 + 1))) (hz0 n) (hW0 n) (τ * c), partition, partition]
    congr 1
    funext y
    rw [hVcard]
  have hsize : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hstep : ∀ {p : ℕ → Prop}, (∀ᶠ r in atTop, p r) → ∀ᶠ k in atTop, p (k + 1) := fun h ↦
    (tendsto_add_atTop_nat 1).eventually h
  have hvol : Tendsto (fun m : ℕ ↦ τ * (2 * ((m + 1 : ℕ) : ℝ) * (k * (2 * ((m + 1 : ℕ) : ℝ)) ^ 2)))
      atTop atTop := by
    have h2 := hsize.const_mul_atTop (two_pos : (0 : ℝ) < 2)
    exact (h2.atTop_mul_atTop₀ (((tendsto_pow_atTop two_ne_zero).comp h2).const_mul_atTop
      hk)).const_mul_atTop hτ
  have hV1 : Tendsto V iterated atTop := by
    refine tendsto_atTop.2 fun M ↦ eventually_iterated.2 ?_
    filter_upwards [hvol.eventually (eventually_ge_atTop M)] with m hm
    exact .of_forall fun _ ↦ hm
  refine exists_jump (F := iterated)
    (ν := fun n ↦ densityLaw (Q (2 * (n.1 + 1))) (n.1 + 1) (n.2 + 1) (z n) (W n)) (V := V)
    (fun n ↦ densityLaw_mem _ _ _) (fun n ↦ densityLaw_ne_zero _ (hz0 n) (hW0 n)) hV1 hη hη1 hAB
    (fun c hc ↦ ?_) fun c hc ↦ ?_
  · -- the limit of the pressure
    refine Metric.tendsto_nhds.2 fun ε hε ↦ eventually_iterated.2 ?_
    have hV2 : Tendsto (fun m : ℕ ↦ (τ * (2 * ((m + 1 : ℕ) : ℝ) *
        (k * (2 * ((m + 1 : ℕ) : ℝ)) ^ 2)))⁻¹ * 1 + 3 * lg / (τ * k * 2 * ((m + 1 : ℕ) : ℝ))) atTop
          (𝓝 0) := by
      have h3 := hvol.inv_tendsto_atTop.mul_const (1 : ℝ)
      have h4 := (hsize.const_mul_atTop (show 0 < τ * k * 2 by positivity)).const_div_atTop (3 * lg)
      simpa using h3.add h4
    have h5 : Tendsto (fun m : ℕ ↦ l c (2 * (m + 1)) / (k * ((2 * (m + 1) : ℕ) : ℝ) ^ 2)) atTop
        (𝓝 (g c)) := (hg c hc).comp (tendsto_atTop_mono (fun m ↦ by simp only [id]; omega)
        tendsto_id)
    filter_upwards [hV2.eventually (gt_mem_nhds (half_pos hε)),
      h5.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with m h6 h7
    obtain ⟨φ, hφ⟩ := hl c (2 * (m + 1))
    have hφ' := hφ.scale τ
    have h8 := hstep (eventually_log_sum (ℓ := m + 1) (fun e ↦ by
      rw [rate_smul]
      exact rate_nonneg (by positivity) (by positivity) e) hφ' one_pos)
    filter_upwards [h8] with i h9
    have h10 := h9
    rw [card_values, ← hlg] at h10
    have hp := hpart (m, i) c
    dsimp only at hp
    rw [hp]
    have h11 : ∀ g : Hist G (m + 1) (i + 1), law (z (m, i)) (fun U ↦ W (m, i) U *
        Real.exp (((i + 1 : ℕ) : ℝ)⁻¹ * (τ * c * count (Q _) U))) g =
        law (fun e ↦ ((i + 1 : ℕ) : ℝ)⁻¹ * (τ * rate a J e / Fintype.card G))
          (fun U ↦ Real.exp (((i + 1 : ℕ) : ℝ)⁻¹ * (τ * pot (b' c) (h' c) U))) g := fun g ↦ by
      congr 1
      · funext e
        have hq : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
        rcases e with e | v <;> simp only [hz, rate, Sum.elim_inl, Sum.elim_inr] <;> field_simp
      · funext U
        rw [hweight (m, i), pot, pot]
        congr 1
        ring
    rw [sum_congr rfl fun g _ ↦ h11 g]
    set Z := Real.log (∑ g : Hist G (m + 1) (i + 1),
      law (fun e ↦ ((i + 1 : ℕ) : ℝ)⁻¹ * (τ * rate a J e / Fintype.card G))
        (fun U ↦ Real.exp (((i + 1 : ℕ) : ℝ)⁻¹ * (τ * pot (b' c) (h' c) U))) g) with hZ
    have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hVp : 0 < V (m, i) := by positivity
    have h12 : (V (m, i))⁻¹ * Z - l c (2 * (m + 1)) / (k * ((2 * (m + 1) : ℕ) : ℝ) ^ 2) =
        (V (m, i))⁻¹ * (Z - 2 * ((m + 1 : ℕ) : ℝ) * (τ * l c (2 * (m + 1)))) := by
      simp only [hV]
      push_cast
      field_simp
    have h13 : (V (m, i))⁻¹ * (1 + 3 * ((2 * (m + 1) : ℕ) : ℝ) ^ 2 * lg) =
        (V (m, i))⁻¹ * 1 + 3 * lg / (τ * k * 2 * ((m + 1 : ℕ) : ℝ)) := by
      simp only [hV]
      push_cast
      field_simp
    have h14 : |(V (m, i))⁻¹ * Z - l c (2 * (m + 1)) / (k * ((2 * (m + 1) : ℕ) : ℝ) ^ 2)| <
        ε / 2 := by
      rw [h12, abs_mul, abs_of_pos (inv_pos.2 hVp)]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h10 (inv_pos.2 hVp).le) ?_
      rw [h13]
      exact h6
    rw [Real.dist_eq] at h7 ⊢
    calc _ = |((V (m, i))⁻¹ * Z - l c (2 * (m + 1)) / (k * ((2 * (m + 1) : ℕ) : ℝ) ^ 2)) +
          (l c (2 * (m + 1)) / (k * ((2 * (m + 1) : ℕ) : ℝ) ^ 2) - g c)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ < ε := by linarith
  · -- the density is nearly zero or nearly one
    refine eventually_iterated.2 ?_
    filter_upwards [hstep (hdens c hc)] with m hm
    filter_upwards [hstep hm] with i hi
    have hp := hpart (m, i) c
    dsimp only at hp
    rw [integral_densityLaw (ℓ := m + 1) (r := i + 1) (Q (2 * (m + 1))) (hz0 (m, i)) (hW0 (m, i)),
      hp]
    refine (le_of_eq (sum_congr rfl fun g _ ↦ ?_)).trans (hi.trans (le_of_eq ?_))
    · rw [hlaw (m, i), hVcard (m, i),
        law_mul_exp (Q (2 * (m + 1))) (z (m, i)) (W (m, i)) (τ * c) g]
      ring
    · congr 1
      exact sum_congr rfl fun g _ ↦ hlaw (m, i) c g

/-- **The jump in `h`**: at fixed `a, b, J > 0`, for a group of large order. `g h` is the limit of
the eigenvalue per link. The length of a slab is `τ`. -/
theorem exists_jump_aligned {t u η τ : ℝ} (ht : 1 ≤ t) (hq : t ^ 1024 = Fintype.card G)
    (hu0 : 0 ≤ u) (hu : 32 * Real.exp 1 * u ≤ 1) (htu : 18 / t ≤ u ^ 4) (hη : 0 < η)
    (hη1 : η < 1 / 2) (huη : 4 * (768 * Real.exp 1 + 2) * u ≤ η ^ 2) {a b J : ℝ} (ha : 0 < a)
    (hJ : 0 < J) (hτ : 0 < τ) (hτa : 8 * Real.log (Fintype.card G) ≤ τ * a)
    (hτJ : 8 * Real.log (Fintype.card G) ≤ τ * J) (hτb : 4 * Real.log (Fintype.card G) ≤ τ * b)
    (hM : 51 * (τ * max a J) ≤ t ^ 8) {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B) {g : ℝ → ℝ}
    {l : ℝ → ℕ → ℝ} (hl : ∀ h, ∀ (L : ℕ) [NeZero L], ∃ φ : (Var L → G) → ℝ,
      IsTop (rate a J) (pot b h) (l h L) φ)
    (hg : ∀ h ∈ Set.Ioo A B, Tendsto (fun L : ℕ ↦ l h L / (2 * (L : ℝ) ^ 2)) atTop (𝓝 (g h))) :
    ∃ c ∈ Set.Icc A B, (∀ x y, A < x → x < y → y < c → g y - g x ≤ η * (y - x)) ∧
      ∀ x y, c < x → x < y → y < B → (1 - η) * (y - x) ≤ g y - g x := by
  refine exists_jump_of_density (ι := fun L ↦ (ZMod L × ZMod L) × Bool)
    (instF := fun L _ ↦ inferInstance) (fun L ↦ Aligned)
    two_pos (fun L _ ↦ by
      rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]
      push_cast
      ring) ha hJ (b' := fun _ ↦ b) (h' := fun h ↦ h)
    (p₀ := fun L U ↦ if h : L = 0 then 0 else haveI : NeZero L := ⟨h⟩; b * count FlatAt U)
    (fun c L hL U ↦ by rw [dite_eq_right hL.out, pot]) hAB hτ hη hη1 (fun c hc ↦ ?_) hl hg
  filter_upwards [eventually_ge_atTop 1560] with ℓ hℓ _
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (τ * max a J))]
    with r hr _
  have h1 := aligned_density_le (G := G) (ℓ := ℓ) (r := r) (t := t) (u := u) (α := τ * a)
    (β := τ * b) (γ := τ * J) (η := τ * c) (M := τ * max a J)
    ⟨ht, hq, hτa, mul_le_mul_of_nonneg_left (le_max_left _ _) hτ.le, hτJ,
      mul_le_mul_of_nonneg_left (le_max_right _ _) hτ.le, hτb,
      mul_nonneg hτ.le (hA.trans hc.1.le), hM, by omega, hr, hu0, hu, htu⟩
  refine h1.trans ?_
  have h2 : 0 ≤ ∑ g : Hist G ℓ r, circleWeight (τ * a / (r * Fintype.card G))
      (τ * J / (r * Fintype.card G)) (Real.exp (τ * b / (2 * r))) (Real.exp (τ * c / (4 * r))) g :=
    sum_nonneg fun g _ ↦ circleWeight_nonneg (by positivity) (by positivity) _ _ g
  linarith only [mul_le_mul_of_nonneg_right huη h2]

/-- **The jump in `b`**: at fixed `a, J > 0` and `h ≥ 0`, for a group of large order. `g b` is the
limit of the eigenvalue per plaquette. -/
theorem exists_jump_flat {t u η τ : ℝ} (ht : 1 ≤ t) (hq : t ^ 1024 = Fintype.card G)
    (hu0 : 0 ≤ u) (hu : 32 * Real.exp 1 * u ≤ 1) (htu : 18 / t ≤ u ^ 4) (hη : 0 < η)
    (hη1 : η < 1 / 2) (huη : 4 * (768 * Real.exp 1 + 2) * u ≤ η ^ 2) {a J h : ℝ} (ha : 0 < a)
    (hJ : 0 < J) (hh : 0 ≤ h) (hτ : 0 < τ) (hτa : 8 * Real.log (Fintype.card G) ≤ τ * a)
    (hτJ : 8 * Real.log (Fintype.card G) ≤ τ * J) {A B : ℝ}
    (hτA : 4 * Real.log (Fintype.card G) ≤ τ * A) (hM : 51 * (τ * max a J) ≤ t ^ 8)
    (hAB : A < B) {g : ℝ → ℝ}
    {l : ℝ → ℕ → ℝ} (hl : ∀ b, ∀ (L : ℕ) [NeZero L], ∃ φ : (Var L → G) → ℝ,
      IsTop (rate a J) (pot b h) (l b L) φ)
    (hg : ∀ b ∈ Set.Ioo A B, Tendsto (fun L : ℕ ↦ l b L / (1 * (L : ℝ) ^ 2)) atTop (𝓝 (g b))) :
    ∃ c ∈ Set.Icc A B, (∀ x y, A < x → x < y → y < c → g y - g x ≤ η * (y - x)) ∧
      ∀ x y, c < x → x < y → y < B → (1 - η) * (y - x) ≤ g y - g x := by
  refine exists_jump_of_density (ι := fun L ↦ ZMod L × ZMod L)
    (instF := fun L _ ↦ inferInstance) (fun L ↦ FlatAt)
    one_pos (fun L _ ↦ by
      rw [Fintype.card_prod, ZMod.card]
      push_cast
      ring) ha hJ (b' := fun b ↦ b) (h' := fun _ ↦ h)
    (p₀ := fun L U ↦ if h' : L = 0 then 0 else haveI : NeZero L := ⟨h'⟩; h * count Aligned U)
    (fun c L hL U ↦ by rw [dite_eq_right hL.out, pot, add_comm]) hAB hτ hη hη1 (fun c hc ↦ ?_) hl
      hg
  filter_upwards [eventually_ge_atTop 1560] with ℓ hℓ _
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (τ * max a J))]
    with r hr _
  have h1 := flat_density_le (G := G) (ℓ := ℓ) (r := r) (t := t) (u := u) (α := τ * a)
    (β := τ * c) (γ := τ * J) (η := τ * h) (M := τ * max a J)
    ⟨ht, hq, hτa, mul_le_mul_of_nonneg_left (le_max_left _ _) hτ.le, hτJ,
      mul_le_mul_of_nonneg_left (le_max_right _ _) hτ.le,
      hτA.trans (mul_le_mul_of_nonneg_left hc.1.le hτ.le),
      mul_nonneg hτ.le hh, hM, by omega, hr, hu0, hu, htu⟩
  refine h1.trans ?_
  have h2 : 0 ≤ ∑ g : Hist G ℓ r, circleWeight (τ * a / (r * Fintype.card G))
      (τ * J / (r * Fintype.card G)) (Real.exp (τ * c / (2 * r))) (Real.exp (τ * h / (4 * r))) g :=
    sum_nonneg fun g _ ↦ circleWeight_nonneg (by positivity) (by positivity) _ _ g
  linarith only [mul_le_mul_of_nonneg_right huη h2]

end LGT.MatterCells

end
