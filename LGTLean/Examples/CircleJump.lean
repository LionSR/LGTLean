/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleLaw

/-!
# The jump of the slope for a density in closed histories

The closed histories of any finite set of variables with a positive weight are those of
`LGTLean/Examples/CircleLaw.lean`.

* `LGT.CircleLaw.densityLaw`, `LGT.CircleLaw.partition_densityLaw`: the total weight of the closed
  histories as a function of the coupling of a density.
* `LGT.CircleLaw.exists_jump`: **if for a sequence of systems with more and more slabs a density of
  events has the values nearly zero or nearly one only, then the limit of the largest eigenvalue per
  event, as a function of the coupling of this density, has one jump of its slope.** The systems
  need not be on a lattice.

First the number of the steps and then the size of the system becomes large, as in
`LGTLean/Examples/HistoryPressure.lean`.
-/

open Finset Function Filter Topology MeasureTheory

noncomputable section

namespace LGT.CircleLaw

open HistoryCells PressureJump

variable {ℓ r : ℕ} [NeZero ℓ] [NeZero r] {V X ι : Type*} [Fintype V] [DecidableEq V] [Fintype X]
  [DecidableEq X] [Fintype ι] (Q : ι → (V → X) → Prop)

open scoped Classical in
/-- The number of the events. -/
def count (U : V → X) : ℝ := ∑ i, if Q i U then 1 else 0

/-- The kernelLaw of the density of the events. -/
def densityLaw (ℓ r : ℕ) [NeZero ℓ] [NeZero r] (z : V → X → X → ℝ) (W : (V → X) → ℝ) : Measure ℝ :=
  ∑ g : V × ZMod (2 * ℓ * r) → X, ENNReal.ofReal (kernelLaw z W g) • Measure.dirac (density Q g)

instance (z : V → X → X → ℝ) (W : (V → X) → ℝ) : IsFiniteMeasure (densityLaw Q ℓ r z W) :=
  Finset.sum_induction _ (fun μ : Measure ℝ ↦ IsFiniteMeasure μ) (fun _ _ _ _ ↦ inferInstance)
    inferInstance fun _ _ ↦ Measure.smul_finite _ ENNReal.ofReal_ne_top

variable {z : V → X → X → ℝ} {W : (V → X) → ℝ}

theorem integral_densityLaw (hz : ∀ e x y, 0 ≤ z e x y) (hW : ∀ h, 0 < W h) (f : ℝ → ℝ) :
    ∫ y, f y ∂densityLaw Q ℓ r z W =
      ∑ g : V × ZMod (2 * ℓ * r) → X, kernelLaw z W g * f (density Q g) := by
  rw [densityLaw, integral_finsetSum_measure fun g _ ↦ ?_]
  · refine sum_congr rfl fun g _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (kernelLaw_nonneg hz hW g),
      smul_eq_mul]
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem densityLaw_mem (z : V → X → X → ℝ) (W : (V → X) → ℝ) :
    ∀ᵐ y ∂densityLaw Q ℓ r z W, y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [densityLaw, ae_finsetSum_measure_iff]
  intro g _
  refine Measure.ae_smul_measure ?_ _
  exact (mem_ae_dirac_iff measurableSet_Icc).2 (density_mem Q g)

theorem densityLaw_ne_zero [Nonempty X] (hz : ∀ e x y, 0 ≤ z e x y) (hW : ∀ h, 0 < W h) :
    densityLaw Q ℓ r z W ≠ 0 := fun h ↦ by
  have h1 := integral_densityLaw (ℓ := ℓ) (r := r) Q hz hW fun _ ↦ 1
  rw [h, integral_zero_measure] at h1
  obtain ⟨x⟩ := ‹Nonempty X›
  have h2 : 0 < ∑ g : V × ZMod (2 * ℓ * r) → X, kernelLaw z W g * 1 :=
    sum_pos' (fun g _ ↦ by rw [mul_one]; exact kernelLaw_nonneg hz hW g)
      ⟨fun _ ↦ x, mem_univ _, by
        rw [mul_one, kernelLaw]
        refine prod_pos fun t _ ↦ mul_pos (prod_pos fun e _ ↦ ?_) (hW _)
        have := hz e x x
        simp only [conf, ite_true]
        positivity⟩
  exact h2.ne h1

/-- A factor for each event is a function of the density. -/
theorem kernelLaw_mul_exp (z : V → X → X → ℝ) (W : (V → X) → ℝ) (c : ℝ)
    (g : V × ZMod (2 * ℓ * r) → X) :
    kernelLaw z (fun h ↦ W h * Real.exp ((r : ℝ)⁻¹ * (c * count Q h))) g =
      kernelLaw z W g * Real.exp (c * (2 * ℓ * Fintype.card ι) * density Q g) := by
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
  rw [h1, Real.exp_sum, kernelLaw, kernelLaw, ← prod_mul_distrib]
  exact prod_congr rfl fun t _ ↦ (mul_assoc _ _ _).symm

theorem partition_densityLaw (hz : ∀ e x y, 0 ≤ z e x y) (hW : ∀ h, 0 < W h) (c : ℝ) :
    partition (densityLaw Q ℓ r z W) (2 * ℓ * Fintype.card ι) c =
      ∑ g : V × ZMod (2 * ℓ * r) → X,
        kernelLaw z (fun h ↦ W h * Real.exp ((r : ℝ)⁻¹ * (c * count Q h))) g := by
  rw [partition, integral_densityLaw Q hz hW]
  exact sum_congr rfl fun g _ ↦ (kernelLaw_mul_exp Q z W c g).symm

/-! ### The jump -/

section Jump

variable {V ι : ℕ → Type*} [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)] [∀ m, Fintype (ι m)]
  {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

/-- The law of the histories in slabs of the length `τ`, with the rates `a` and the potential `U`
of the operator. -/
def slabLaw {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ} [NeZero ℓ] (τ : ℝ) (a : V → ℝ)
    (U : (V → X) → ℝ) (r : ℕ) [NeZero r] (g : V × ZMod (2 * ℓ * r) → X) : ℝ :=
  law (fun e ↦ (r : ℝ)⁻¹ * (τ * a e / Fintype.card X)) (fun h ↦ Real.exp ((r : ℝ)⁻¹ * (τ * U h))) g

/-- The law of the histories in slabs of the length `τ`, with the rates `a`, stochastic matrices `K`
for the new values, and the potential `U` of the operator. -/
def slabKernelLaw {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ} [NeZero ℓ] (τ : ℝ) (a : V → ℝ)
    (K : V → X → X → ℝ) (U : (V → X) → ℝ) (r : ℕ) [NeZero r] (g : V × ZMod (2 * ℓ * r) → X) : ℝ :=
  kernelLaw (fun e x y ↦ (r : ℝ)⁻¹ * (τ * a e * K e x y))
    (fun h ↦ Real.exp ((r : ℝ)⁻¹ * (τ * U h))) g

/-- The coupling of the events as a factor of the weight. -/
theorem slabKernelLaw_add {V : Type*} [Fintype V] [DecidableEq V] {ℓ : ℕ} [NeZero ℓ] {τ : ℝ}
    (a : V → ℝ) (K : V → X → X → ℝ) (p q : (V → X) → ℝ) (c : ℝ) {r : ℕ} [NeZero r]
    (g : V × ZMod (2 * ℓ * r) → X) :
    kernelLaw (fun e x y ↦ (r : ℝ)⁻¹ * (τ * a e * K e x y)) (fun U ↦
      Real.exp ((r : ℝ)⁻¹ * (τ * p U)) * Real.exp ((r : ℝ)⁻¹ * (τ * c * q U))) g =
        slabKernelLaw τ a K (fun U ↦ p U + c * q U) r g := by
  rw [slabKernelLaw]
  congr 1
  funext U
  rw [← Real.exp_add]
  congr 1
  ring

theorem curry_atTop_neBot (F : Filter ℕ) [F.NeBot] :
    (F.curry (atTop : Filter ℕ)).NeBot := ⟨fun h ↦ by
  have h1 : ∀ᶠ n in F.curry (atTop : Filter ℕ), False := by rw [h]; exact eventually_bot
  rw [eventually_curry_iff] at h1
  exact h1.exists.elim fun _ hm ↦ hm.exists.elim fun _ h ↦ h⟩

/-- The logarithm of the partition function for the volume `N = τ (2 M ι)`, up to an error that is
small for a long time `M`. -/
theorem abs_log_sub_le {τ M ι κ lg Z l : ℝ} (hτ : 0 < τ) (hM : 0 < M) (hι : 1 ≤ ι)
    (h : |Z - 2 * M * (τ * l)| ≤ 1 + κ * ι * lg) :
    |(τ * (2 * M * ι))⁻¹ * Z - l / ι| ≤ (1 + κ * lg) / (τ * (2 * M)) := by
  have hι0 : 0 < ι := by linarith
  have hN : 0 < τ * (2 * M * ι) := by positivity
  have h1 : (τ * (2 * M * ι))⁻¹ * Z - l / ι = (τ * (2 * M * ι))⁻¹ * (Z - 2 * M * (τ * l)) := by
    field_simp
  rw [h1, abs_mul, abs_of_pos (inv_pos.2 hN)]
  refine (mul_le_mul_of_nonneg_left h (inv_pos.2 hN).le).trans ?_
  rw [inv_mul_eq_div, div_le_div_iff₀ hN (by positivity)]
  have h2 : 0 ≤ τ * (2 * M) * (ι - 1) := mul_nonneg (by positivity) (by linarith)
  linarith

/-- **The jump of the slope along a filter.** `V m` are the variables and `Q m` the events of the
system `m`, which has `2 (m + 1)` slabs, and `c` is the coupling of the events. The new values are
chosen with symmetric stochastic matrices `K m`. The sizes `m` go to infinity along the filter `F`,
for instance an ultrafilter. -/
theorem exists_jump_kernel {F : Filter ℕ} [F.NeBot] (hF : F ≤ atTop)
    (Q : ∀ m, ι m → (V m → X) → Prop) {a : ∀ m, V m → ℝ} (ha : ∀ m e, 0 ≤ a m e)
    {K : ∀ m, V m → X → X → ℝ} (hK0 : ∀ m e x y, 0 ≤ K m e x y)
    (hK : ∀ m e x y, K m e x y = K m e y x) (hK1 : ∀ m e x, ∑ y, K m e x y = 1)
    (p₀ : ∀ m, (V m → X) → ℝ) {κ : ℝ} (hι : ∀ m, 0 < Fintype.card (ι m))
    (hV : ∀ m, (Fintype.card (V m) : ℝ) ≤ κ * Fintype.card (ι m)) {A B τ η : ℝ} (hAB : A < B)
    (hτ : 0 < τ) (hη : 0 < η) (hη1 : η < 1 / 2)
    (hdens : ∀ c ∈ Set.Ioo A B, ∀ᶠ m : ℕ in F, ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      ∑ g : V m × ZMod (2 * (m + 1) * r) → X,
        slabKernelLaw τ (a m) (K m) (fun U ↦ p₀ m U + c * count (Q m) U) r g *
          (density (Q m) g * (1 - density (Q m) g)) ≤
      η ^ 2 / 2 * ∑ g : V m × ZMod (2 * (m + 1) * r) → X,
        slabKernelLaw τ (a m) (K m) (fun U ↦ p₀ m U + c * count (Q m) U) r g)
    {g : ℝ → ℝ} {l : ℝ → ℕ → ℝ} (hl : ∀ c m, ∃ φ,
      KernelRates.IsTop (a m) (K m) (fun U ↦ p₀ m U + c * count (Q m) U) (l c m) φ)
    (hg : ∀ c ∈ Set.Ioo A B, Tendsto (fun m : ℕ ↦ l c m / Fintype.card (ι m)) F (𝓝 (g c))) :
    ∃ c ∈ Set.Icc A B, (∀ x y, A < x → x < y → y < c → g y - g x ≤ η * (y - x)) ∧
      ∀ x y, c < x → x < y → y < B → (1 - η) * (y - x) ≤ g y - g x := by
  set lg := Real.log (Fintype.card X) with hlg
  have hlg0 : 0 ≤ lg := Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := X))
  have hιr : ∀ m, (1 : ℝ) ≤ Fintype.card (ι m) := fun m ↦ by exact_mod_cast hι m
  have hκ : 0 ≤ κ := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (hV 0))
    (zero_lt_one.trans_le (hιr 0))
  -- the law without the coupling
  set z : ∀ n : ℕ × ℕ, V n.1 → X → X → ℝ := fun n e x y ↦
    ((n.2 + 1 : ℕ) : ℝ)⁻¹ * (τ * a n.1 e * K n.1 e x y) with hz
  have hz0 : ∀ n e x y, 0 ≤ z n e x y := fun n e x y ↦ by
    have := ha n.1 e
    have := hK0 n.1 e x y
    positivity
  set W : ∀ n : ℕ × ℕ, (V n.1 → X) → ℝ := fun n U ↦
    Real.exp (((n.2 + 1 : ℕ) : ℝ)⁻¹ * (τ * p₀ n.1 U)) with hW
  have hW0 : ∀ n U, 0 < W n U := fun n U ↦ Real.exp_pos _
  set N : ℕ × ℕ → ℝ := fun n ↦ τ * (2 * ((n.1 + 1 : ℕ) : ℝ) * Fintype.card (ι n.1)) with hN
  have hlaw : ∀ (n : ℕ × ℕ) c, kernelLaw (ℓ := n.1 + 1) (r := n.2 + 1) (z n) (fun U ↦ W n U *
      Real.exp (((n.2 + 1 : ℕ) : ℝ)⁻¹ * (τ * c * count (Q n.1) U))) =
        slabKernelLaw τ (a n.1) (K n.1) (fun U ↦ p₀ n.1 U + c * count (Q n.1) U) (n.2 + 1) :=
      fun n c ↦ by
    funext g
    exact slabKernelLaw_add _ _ _ _ _ g
  have hVc : ∀ (n : ℕ × ℕ) c, c * N n = τ * c * (2 * ((n.1 + 1 : ℕ) : ℝ) * Fintype.card (ι n.1)) :=
    fun n c ↦ by simp only [hN]; ring
  have hpart : ∀ n c, partition (densityLaw (Q n.1) (n.1 + 1) (n.2 + 1) (z n) (W n)) (N n) c =
      ∑ g, slabKernelLaw (ℓ := n.1 + 1) τ (a n.1) (K n.1)
        (fun U ↦ p₀ n.1 U + c * count (Q n.1) U) (n.2 + 1) g :=
    fun n c ↦ by
      rw [← hlaw, ← partition_densityLaw (Q n.1) (hz0 n) (hW0 n) (τ * c), partition, partition]
      congr 1
      funext y
      rw [hVc]
  have hsize : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hstep : ∀ {p : ℕ → Prop}, (∀ᶠ r in atTop, p r) → ∀ᶠ k in atTop, p (k + 1) := fun h ↦
    (tendsto_add_atTop_nat 1).eventually h
  have hNle : ∀ n : ℕ × ℕ, τ * (2 * ((n.1 + 1 : ℕ) : ℝ)) ≤ N n := fun n ↦
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) (hιr _)) hτ.le
  have hvol := (hsize.const_mul_atTop (two_pos : (0 : ℝ) < 2)).const_mul_atTop hτ
  have hV1 : Tendsto N (F.curry atTop) atTop := by
    refine tendsto_atTop.2 fun M ↦ eventually_curry_iff.2 ?_
    filter_upwards [(hvol.mono_left hF).eventually (eventually_ge_atTop M)] with m hm
    exact .of_forall fun i ↦ hm.trans (hNle (m, i))
  have hne := curry_atTop_neBot F
  refine PressureJump.exists_jump (F := F.curry atTop)
    (ν := fun n ↦ densityLaw (Q n.1) (n.1 + 1) (n.2 + 1) (z n) (W n)) (V := N)
    (fun n ↦ densityLaw_mem _ _ _) (fun n ↦ densityLaw_ne_zero _ (hz0 n) (hW0 n)) hV1 hη hη1 hAB
    (fun c hc ↦ ?_) fun c hc ↦ ?_
  · -- the limit of the pressure
    refine Metric.tendsto_nhds.2 fun ε hε ↦ eventually_curry_iff.2 ?_
    have hV2 := hvol.const_div_atTop (1 + κ * lg)
    filter_upwards [(hV2.mono_left hF).eventually (gt_mem_nhds (half_pos hε)),
      (hg c hc).eventually (Metric.ball_mem_nhds _ (half_pos hε))] with m h6 h7
    obtain ⟨φ, hφ⟩ := hl c m
    have h8 := hstep (eventually_log_sum_kernel (ℓ := m + 1)
      (fun e ↦ mul_nonneg hτ.le (ha m e)) (hK0 m) (hK m) (hK1 m) (hφ.scale τ) one_pos)
    filter_upwards [h8] with i h9
    rw [hpart (m, i) c]
    have hcv : Real.log (Fintype.card (V m → X)) ≤ κ * Fintype.card (ι m) * lg := by
      rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]
      exact mul_le_mul_of_nonneg_right (hV m) hlg0
    set Z := Real.log (∑ g, slabKernelLaw (ℓ := m + 1) τ (a m) (K m)
      (fun U ↦ p₀ m U + c * count (Q m) U) (i + 1) g) with hZ
    have h10 : |Z - 2 * ((m + 1 : ℕ) : ℝ) * (τ * l c m)| ≤ 1 + κ * Fintype.card (ι m) * lg :=
      h9.trans (add_le_add_right hcv 1)
    have h14 : |(N (m, i))⁻¹ * Z - l c m / Fintype.card (ι m)| < ε / 2 :=
      (abs_log_sub_le hτ (by positivity) (hιr m) h10).trans_lt h6
    rw [Real.dist_eq] at h7 ⊢
    calc _ = |((N (m, i))⁻¹ * Z - l c m / Fintype.card (ι m)) +
          (l c m / Fintype.card (ι m) - g c)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ < ε := by linarith
  · -- the density is nearly zero or nearly one
    refine eventually_curry_iff.2 ?_
    filter_upwards [hdens c hc] with m hm
    filter_upwards [hstep hm] with i hi
    rw [integral_densityLaw (ℓ := m + 1) (r := i + 1) (Q m) (hz0 (m, i)) (hW0 (m, i)),
      hpart (m, i) c]
    refine (le_of_eq (sum_congr rfl fun g _ ↦ ?_)).trans hi
    rw [← hlaw (m, i) c, hVc (m, i), kernelLaw_mul_exp (Q m) (z (m, i)) (W (m, i)) (τ * c) g]
    ring

/-- **The jump of the slope along a filter.** `V m` are the variables and `Q m` the events of the
system `m`, which has `2 (m + 1)` slabs, and `c` is the coupling of the events. The sizes `m`
go to infinity along the filter `F`, for instance an ultrafilter. -/
theorem exists_jump_of_filter {F : Filter ℕ} [F.NeBot] (hF : F ≤ atTop)
    (Q : ∀ m, ι m → (V m → X) → Prop) {a : ∀ m, V m → ℝ} (ha : ∀ m e, 0 ≤ a m e)
    (p₀ : ∀ m, (V m → X) → ℝ) {κ : ℝ} (hι : ∀ m, 0 < Fintype.card (ι m))
    (hV : ∀ m, (Fintype.card (V m) : ℝ) ≤ κ * Fintype.card (ι m)) {A B τ η : ℝ} (hAB : A < B)
    (hτ : 0 < τ) (hη : 0 < η) (hη1 : η < 1 / 2)
    (hdens : ∀ c ∈ Set.Ioo A B, ∀ᶠ m : ℕ in F, ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      ∑ g : V m × ZMod (2 * (m + 1) * r) → X, slabLaw τ (a m) (fun U ↦ p₀ m U + c * count (Q m) U) r
        g * (density (Q m) g * (1 - density (Q m) g)) ≤
      η ^ 2 / 2 * ∑ g : V m × ZMod (2 * (m + 1) * r) → X,
        slabLaw τ (a m) (fun U ↦ p₀ m U + c * count (Q m) U) r g)
    {g : ℝ → ℝ} {l : ℝ → ℕ → ℝ} (hl : ∀ c m, ∃ φ,
      VariableRates.IsTop (a m) (fun U ↦ p₀ m U + c * count (Q m) U) (l c m) φ)
    (hg : ∀ c ∈ Set.Ioo A B, Tendsto (fun m : ℕ ↦ l c m / Fintype.card (ι m)) F (𝓝 (g c))) :
    ∃ c ∈ Set.Icc A B, (∀ x y, A < x → x < y → y < c → g y - g x ≤ η * (y - x)) ∧
      ∀ x y, c < x → x < y → y < B → (1 - η) * (y - x) ≤ g y - g x := by
  have hq : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine exists_jump_kernel hF Q ha (K := fun _ _ _ _ ↦ (Fintype.card X : ℝ)⁻¹)
    (fun _ _ _ _ ↦ by positivity) (fun _ _ _ _ ↦ rfl) (fun _ _ _ ↦ by simp [hq]) p₀ hι hV hAB hτ
    hη hη1 hdens (fun c m ↦ ?_) hg
  obtain ⟨φ, hφ⟩ := hl c m
  exact ⟨φ, hφ.pos, fun h ↦ by rw [KernelRates.op_const, hφ.op_eq]⟩

/-- **The jump of the slope.** `V m` are the variables and `Q m` the events of the system `m`, which
has `2 (m + 1)` slabs, and `c` is the coupling of the events. -/
theorem exists_jump (Q : ∀ m, ι m → (V m → X) → Prop) {a : ∀ m, V m → ℝ} (ha : ∀ m e, 0 ≤ a m e)
    (p₀ : ∀ m, (V m → X) → ℝ) {κ : ℝ} (hι : ∀ m, 0 < Fintype.card (ι m))
    (hV : ∀ m, (Fintype.card (V m) : ℝ) ≤ κ * Fintype.card (ι m)) {A B τ η : ℝ} (hAB : A < B)
    (hτ : 0 < τ) (hη : 0 < η) (hη1 : η < 1 / 2)
    (hdens : ∀ c ∈ Set.Ioo A B, ∀ᶠ m : ℕ in atTop, ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      ∑ g : V m × ZMod (2 * (m + 1) * r) → X, slabLaw τ (a m) (fun U ↦ p₀ m U + c * count (Q m) U) r
        g * (density (Q m) g * (1 - density (Q m) g)) ≤
      η ^ 2 / 2 * ∑ g : V m × ZMod (2 * (m + 1) * r) → X,
        slabLaw τ (a m) (fun U ↦ p₀ m U + c * count (Q m) U) r g)
    {g : ℝ → ℝ} {l : ℝ → ℕ → ℝ} (hl : ∀ c m, ∃ φ,
      VariableRates.IsTop (a m) (fun U ↦ p₀ m U + c * count (Q m) U) (l c m) φ)
    (hg : ∀ c ∈ Set.Ioo A B, Tendsto (fun m : ℕ ↦ l c m / Fintype.card (ι m)) atTop (𝓝 (g c))) :
    ∃ c ∈ Set.Icc A B, (∀ x y, A < x → x < y → y < c → g y - g x ≤ η * (y - x)) ∧
      ∀ x y, c < x → x < y → y < B → (1 - η) * (y - x) ≤ g y - g x :=
  exists_jump_of_filter le_rfl Q ha p₀ hι hV hAB hτ hη hη1 hdens hl hg

end Jump

end LGT.CircleLaw

end
