/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.Gap
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# The dressing of a product vacuum is analytic in the couplings

Let `H(c) = Σ_e ε_e + Σ_i c_i V_i` with a complex coupling `c_i` for every term, and let the terms
`V_i` satisfy the weak-coupling condition (`LGT.ProductVacuum.IsWeakPerturbationIn`). For
`|c_i| ≤ 1` the interaction with the terms `c_i V_i` satisfies the same condition, so the iterates

`T₀ = 0`, `T_{n+1}(x) = - ⟨x| e^{-T_n} (Σ_i c_i V_i) e^{T_n} |o⟩ / ε(x)`

of the cluster equation stay in the ball of radius `1/(2k)`. The difference `T_{n+1} - T_n` vanishes
to the order `n + 1` at `c = 0`, since the cluster map is linear in `c`, and so the Schwarz lemma of
order `n + 1` gives

`|T_{n+1}(x) - T_n(x)| ≤ (1/k) ‖c‖^{n+1}`, `‖c‖ = max_i |c_i| < 1`.

Hence the iterates converge, uniformly for `‖c‖ ≤ ρ < 1`, and the limit `T(c)` is an analytic
solution of the cluster equation. No contraction estimate is needed, and the couplings may differ
from term to term; this is used in `LGTLean/Reduction/ProductVacuum/Locality.lean` to switch off the
terms on a shell.

This file mentions no gauge theory; it belongs in QICLean.

## Main definitions

* `LGT.ProductVacuum.coupled` — the interaction with the terms `c_i V_i`.
* `LGT.ProductVacuum.clusterIterate`, `LGT.ProductVacuum.dressing` — the iterates and their limit.

## Main results

* `LGT.ProductVacuum.IsWeakPerturbationIn.norm_clusterIterate_succ_sub_le` — the rate.
* `LGT.ProductVacuum.IsWeakPerturbationIn.dressing_eq` — the cluster equation of the limit.
* `LGT.ProductVacuum.IsWeakPerturbationIn.differentiableOn_dressing` — analyticity.
-/

open ManyBody Filter Topology Metric
open scoped ENNReal Matrix

noncomputable section

namespace LGT

namespace ProductVacuum

open ExchangeFactor

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {ι : Type*} {S : ι → Finset E}

/-! ### Interactions with couplings -/

/-- The interaction with the terms `c_i V_i`. -/
def coupled (Φ : Interaction X S) (c : ι → ℂ) : Interaction X S where
  term i := c i • Φ.term i
  mem i := Subalgebra.smul_mem _ (Φ.mem i) (c i)

@[simp]
theorem coupled_term (Φ : Interaction X S) (c : ι → ℂ) (i : ι) :
    (coupled Φ c).term i = c i • Φ.term i :=
  rfl

variable [Fintype ι] {ε : ∀ e, X e → ℝ} {Φ : Interaction X S} {Δ v : ℝ} {k d : ℕ} {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

omit [∀ e, DecidableEq (X e)] in
theorem ofMatrix_smul (c : ℂ) (A : Matrix (Config X) (Config X) ℂ) :
    ofMatrix (c • A) = c • ofMatrix A := by
  classical exact ext_ket fun y ↦ by ext x; simp

theorem conjExp_smul {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (a V : A) (c : ℂ) :
    conjExp a (c • V) = c • conjExp a V := by
  simp [conjExp]

/-- Couplings of absolute value at most one keep the perturbation weak. -/
theorem IsWeakPerturbationIn.withCouplings
    (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) {c : ι → ℂ} (hc : ‖c‖ ≤ 1) :
    IsWeakPerturbationIn (.trivial o) p ε S (coupled Φ c).term Δ v k d where
  toIsWeakCoupling := h.toIsWeakCoupling
  isLocal i := isLocal_of_mem_supportedOperators ((coupled Φ c).mem i)
  term_le i f := by
    rw [coupled_term, Matrix.smul_mulVec, blockNorm_smul]
    exact (mul_le_of_le_one_left (blockNorm_nonneg p o _) ((norm_le_pi_norm c i).trans hc)).trans
      (h.term_le i f)

/-- The cluster map with couplings is linear in the couplings. -/
theorem clusterStep_coupled (Φ : Interaction X S) (c : ι → ℂ) (T : Config X → ℂ) (x : Config X) :
    clusterStep ε (.trivial o) (coupled Φ c).term T x =
      -(∑ i, c i * conjExp (creation (.trivial o) T) (ofMatrix (Φ.term i)) (ket o) x) /
        (energy ε x : ℂ) := by
  rw [clusterStep, ofMatrix_sum, conjExp_sum]
  simp [ofMatrix_smul, conjExp_smul, sum_apply]

/-! ### Differentiability in finite dimension -/

theorem differentiable_creation (o : Config X) :
    Differentiable ℂ (creation (.trivial o)) := by
  unfold creation
  fun_prop

omit [∀ e, DecidableEq (X e)] in
/-- The component `x` of the image of `f` under an operator, as a function of the operator. -/
theorem differentiable_apply_apply (f : L1 (Config X)) (x : Config X) :
    Differentiable ℂ fun A : L1 (Config X) →L[ℂ] L1 (Config X) ↦ A f x :=
  ((PiLp.proj 1 (fun _ : Config X ↦ ℂ) x).comp
    (ContinuousLinearMap.apply ℂ (L1 (Config X)) f)).differentiable

variable (o ε) in
/-- The cluster map is smooth. -/
theorem contDiff_clusterStep (Ψ : Interaction X S) :
    ContDiff ℂ 1 (clusterStep ε (.trivial o) Ψ.term) := by
  refine contDiff_pi.2 fun x ↦ ?_
  have h1 : ContDiff ℂ 1 (creation (.trivial o)) := by
    unfold creation
    fun_prop
  have h2 : ContDiff ℂ 1 fun T ↦ conjExp (creation (.trivial o) T) (ofMatrix Ψ.hamiltonian) := by
    have h : ContDiff ℂ 1 (NormedSpace.exp : (L1 (Config X) →L[ℂ] L1 (Config X)) → _) :=
      contDiff_iff_contDiffAt.2 fun x ↦ (NormedSpace.exp_analytic (𝕂 := ℂ) x).contDiffAt
    exact ((h.comp h1.neg).mul contDiff_const).mul (h.comp h1)
  have h3 : ContDiff ℂ 1 fun A : L1 (Config X) →L[ℂ] L1 (Config X) ↦ A (ket o) x :=
    ((PiLp.proj 1 (fun _ : Config X ↦ ℂ) x).comp
      (ContinuousLinearMap.apply ℂ (L1 (Config X)) (ket o))).contDiff
  exact (h3.comp h2).neg.div_const _

/-- The cluster map is the combination, with the couplings, of the cluster maps of the terms. -/
theorem clusterStep_coupled_eq_sum [DecidableEq ι] (c : ι → ℂ) (T : Config X → ℂ) :
    clusterStep ε (.trivial o) (coupled Φ c).term T =
      ∑ i, c i • clusterStep ε (.trivial o) (coupled Φ (Pi.single i 1)).term T := by
  funext x
  simp only [clusterStep_coupled, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Pi.single_apply]
  ring

/-! ### The iterates -/

variable (o ε Φ) in
/-- The iterates of the cluster map with the couplings `c`, from zero. -/
def clusterIterate (n : ℕ) (c : ι → ℂ) : Config X → ℂ :=
  (clusterStep ε (.trivial o) (coupled Φ c).term)^[n] 0

@[simp]
theorem clusterIterate_zero (c : ι → ℂ) : clusterIterate o ε Φ 0 c = 0 :=
  rfl

theorem clusterIterate_succ (n : ℕ) (c : ι → ℂ) :
    clusterIterate o ε Φ (n + 1) c =
      clusterStep ε (.trivial o) (coupled Φ c).term (clusterIterate o ε Φ n c) :=
  Function.iterate_succ_apply' _ _ _

theorem clusterIterate_couplings_zero (n : ℕ) : clusterIterate o ε Φ n 0 = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [clusterIterate_succ]
    funext x
    simp [clusterStep_coupled]

theorem differentiable_clusterIterate (n : ℕ) : Differentiable ℂ (clusterIterate o ε Φ n) := by
  induction n with
  | zero => exact differentiable_const 0
  | succ n ih =>
    classical
    have h1 : clusterIterate o ε Φ (n + 1) = fun c ↦ ∑ i, c i •
        clusterStep ε (.trivial o) (coupled Φ (Pi.single i 1)).term (clusterIterate o ε Φ n c) :=
      funext fun c ↦ (clusterIterate_succ n c).trans (clusterStep_coupled_eq_sum c _)
    rw [h1]
    refine Differentiable.fun_sum fun i _ ↦ ?_
    have h2 : Differentiable ℂ fun c : ι → ℂ ↦ c i := by fun_prop
    exact h2.smul (((contDiff_clusterStep o ε _).differentiable one_ne_zero).comp ih)

variable (o ε Φ) in
/-- The dressing `T(c)`: the limit of the iterates of the cluster equation. -/
def dressing (c : ι → ℂ) : Config X → ℂ :=
  ∑' n, (clusterIterate o ε Φ (n + 1) c - clusterIterate o ε Φ n c)

namespace IsWeakPerturbationIn

/-- The iterates stay in the ball of the cluster equation and have no vacuum component. -/
theorem clusterIterate_mem (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) {c : ι → ℂ}
    (hc : ‖c‖ ≤ 1)
    (n : ℕ) : clusterIterate o ε Φ n c o = 0 ∧
      ∀ e, siteNorm o p (clusterIterate o ε Φ n c) e ≤ 1 / (2 * k) := by
  induction n with
  | zero =>
    refine ⟨rfl, fun e ↦ ?_⟩
    have h1 : weigh o (fun I ↦ if e ∈ I then (I.card : ℝ) else 0) (0 : Config X → ℂ) = 0 :=
      funext fun x ↦ mul_zero _
    rw [clusterIterate_zero, siteNorm, h1, blockNorm_zero]
    positivity
  | succ n ih =>
    rw [clusterIterate_succ]
    exact ⟨by simp [clusterStep, h.energy_eq_zero],
      (h.withCouplings hc).siteNorm_clusterStep_le (isCentralFun_trivial _) ih.2⟩

omit [Fintype ι] in
/-- A function without vacuum component in the ball of the cluster equation is bounded by
`1/(2k)`. -/
theorem _root_.LGT.ProductVacuum.norm_le_of_siteNorm_le {T : Config X → ℂ} (h0 : T o = 0)
    (hT : ∀ e, siteNorm o p T e ≤ 1 / (2 * k)) : ‖T‖ ≤ 1 / (2 * k) := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro x
  by_cases hx : x = o
  · rw [hx, h0, norm_zero]
    positivity
  · obtain ⟨e, he⟩ := Function.ne_iff.mp hx
    exact (norm_le_siteNorm o p T he).trans (hT e)

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] [Fintype ι] in
/-- A differentiable function is locally Lipschitz. -/
private theorem isBigO_sub_sub {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {g : F → G} (hg : ContDiffAt ℂ 1 g 0) {Ω : Type*} {l : Filter Ω} {a b : Ω → F}
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0)) :
    (fun w ↦ g (a w) - g (b w)) =O[l] fun w ↦ a w - b w :=
  (hg.hasStrictFDerivAt (hg.differentiableAt one_ne_zero).hasFDerivAt
    one_ne_zero).isBigO_sub.comp_tendsto (ha.prodMk_nhds hb)

/-- The difference of consecutive iterates vanishes to the order `n + 1` in the couplings. -/
theorem _root_.LGT.ProductVacuum.isBigO_clusterIterate_succ_sub (n : ℕ) :
    (fun c ↦ clusterIterate o ε Φ (n + 1) c - clusterIterate o ε Φ n c) =O[𝓝 0]
      fun c : ι → ℂ ↦ ‖c‖ ^ (n + 1) := by
  classical
  induction n with
  | zero =>
    have h1 := (differentiable_clusterIterate (o := o) (ε := ε) (Φ := Φ) 1 0).isBigO_sub
    simpa [clusterIterate_couplings_zero] using h1.norm_right
  | succ n ih =>
    -- The cluster map of one coupling, locally Lipschitz in the unknown.
    set g : ι → (Config X → ℂ) → Config X → ℂ := fun i T ↦
      clusterStep ε (.trivial o) (coupled Φ (Pi.single i 1)).term T with hg
    have hlin : ∀ (c : ι → ℂ) T,
        clusterStep ε (.trivial o) (coupled Φ c).term T = ∑ i, c i • g i T :=
      clusterStep_coupled_eq_sum
    have hgd : ∀ i, ContDiffAt ℂ 1 (g i) 0 := fun i ↦
      (contDiff_clusterStep o ε (coupled Φ (Pi.single i 1))).contDiffAt
    have ht : ∀ m, Tendsto (clusterIterate o ε Φ m) (𝓝 0) (𝓝 0) := fun m ↦ by
      have := (differentiable_clusterIterate (o := o) (ε := ε) (Φ := Φ) m).continuous.tendsto 0
      rwa [clusterIterate_couplings_zero] at this
    have hO : ∀ i, (fun c ↦ g i (clusterIterate o ε Φ (n + 1) c) - g i (clusterIterate o ε Φ n c))
        =O[𝓝 0] fun c : ι → ℂ ↦ ‖c‖ ^ (n + 1) := fun i ↦
      (isBigO_sub_sub (hgd i) (ht (n + 1)) (ht n)).trans ih
    have h2 : (fun c ↦ clusterIterate o ε Φ (n + 1 + 1) c - clusterIterate o ε Φ (n + 1) c) =
        fun c ↦ ∑ i, c i • (g i (clusterIterate o ε Φ (n + 1) c) -
          g i (clusterIterate o ε Φ n c)) := by
      funext c
      rw [clusterIterate_succ (n + 1), hlin]
      conv_lhs => rw [clusterIterate_succ n, hlin]
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [clusterIterate_succ n, hlin]
    rw [h2]
    refine Asymptotics.IsBigO.fun_sum (E' := Config X → ℂ) fun i _ ↦ ?_
    have h3 : (fun c : ι → ℂ ↦ c i) =O[𝓝 0] fun c ↦ ‖c‖ :=
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun c ↦ by
        simpa using norm_le_pi_norm c i)
    simpa [pow_succ, mul_comm] using h3.smul (hO i)

/-- **The rate of the iteration**: `|T_{n+1} - T_n| ≤ (1/k) ‖c‖^{n+1}`, by the Schwarz lemma of
order `n + 1`. -/
theorem norm_clusterIterate_succ_sub_le (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d)
    {c : ι → ℂ}
    (hc : ‖c‖ < 1) (n : ℕ) :
    ‖clusterIterate o ε Φ (n + 1) c - clusterIterate o ε Φ n c‖ ≤ 1 / k * ‖c‖ ^ (n + 1) := by
  have hb : ∀ m, ∀ c ∈ ball (0 : ι → ℂ) 1, ‖clusterIterate o ε Φ m c‖ ≤ 1 / (2 * k) :=
    fun m c hc ↦ by
      obtain ⟨h1, h2⟩ := h.clusterIterate_mem (mem_ball_zero_iff.1 hc).le m
      exact norm_le_of_siteNorm_le h1 h2
  have h1 := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := n) (R₁ := 1)
    (R₂ := 1 / k) (c := (0 : ι → ℂ)) (z := c)
    (f := fun c ↦ clusterIterate o ε Φ (n + 1) c - clusterIterate o ε Φ n c)
    ((differentiable_clusterIterate _).sub (differentiable_clusterIterate _)).differentiableOn
    (fun c hc ↦ ?_) ?_ (mem_ball_zero_iff.2 hc)
  · simpa [dist_eq_norm, clusterIterate_couplings_zero] using h1
  · rw [clusterIterate_couplings_zero, clusterIterate_couplings_zero, sub_zero,
      mem_closedBall_zero_iff]
    refine (norm_sub_le _ _).trans ((add_le_add (hb _ c hc) (hb _ c hc)).trans (le_of_eq ?_))
    field_simp
    ring
  · simp only [clusterIterate_couplings_zero, sub_zero]
    refine (isBigO_clusterIterate_succ_sub n).trans_isLittleO ?_
    have h2 : (fun c : ι → ℂ ↦ ‖c‖) =o[𝓝 0] fun _ ↦ (1 : ℝ) :=
      (Asymptotics.isLittleO_one_iff ℝ).2 (by simpa using tendsto_norm_zero (E := ι → ℂ))
    simpa [pow_succ] using
      (Asymptotics.isBigO_refl (fun c : ι → ℂ ↦ ‖c‖ ^ n) (𝓝 0)).mul_isLittleO h2

private theorem sum_range_eq (N : ℕ) (c : ι → ℂ) :
    ∑ n ∈ Finset.range N, (clusterIterate o ε Φ (n + 1) c - clusterIterate o ε Φ n c) =
      clusterIterate o ε Φ N c := by
  rw [Finset.sum_range_sub fun n ↦ clusterIterate o ε Φ n c, clusterIterate_zero, sub_zero]

/-- The iterates converge uniformly for couplings of absolute value at most `ρ < 1`. -/
theorem tendstoUniformlyOn_clusterIterate
    (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) {ρ : ℝ}
    (hρ : ρ < 1) : TendstoUniformlyOn (clusterIterate o ε Φ) (dressing o ε Φ) atTop
      (closedBall (0 : ι → ℂ) ρ) := by
  rcases lt_or_ge ρ 0 with h0 | h0
  · rw [closedBall_eq_empty.2 h0]
    exact tendstoUniformlyOn_empty
  have h1 := tendstoUniformlyOn_tsum_nat (s := closedBall (0 : ι → ℂ) ρ)
    (f := fun n c ↦ clusterIterate o ε Φ (n + 1) c - clusterIterate o ε Φ n c)
    (u := fun n ↦ 1 / k * ρ ^ (n + 1))
    (((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one h0 hρ)).mul_left _)
    fun n c hc ↦ by
      have hc' := mem_closedBall_zero_iff.1 hc
      refine (h.norm_clusterIterate_succ_sub_le (hc'.trans_lt hρ) n).trans ?_
      gcongr
  simp only [sum_range_eq] at h1
  exact h1

theorem tendsto_clusterIterate (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d)
    {c : ι → ℂ}
    (hc : ‖c‖ < 1) :
    Tendsto (fun n ↦ clusterIterate o ε Φ n c) atTop (𝓝 (dressing o ε Φ c)) :=
  (h.tendstoUniformlyOn_clusterIterate hc).tendsto_at (mem_closedBall_zero_iff.2 le_rfl)

/-- The dressing has no vacuum component and lies in the ball of the cluster equation. -/
theorem dressing_mem (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) {c : ι → ℂ}
    (hc : ‖c‖ < 1) :
    dressing o ε Φ c o = 0 ∧ ∀ e, siteNorm o p (dressing o ε Φ c) e ≤ 1 / (2 * k) := by
  have ht := h.tendsto_clusterIterate hc
  refine ⟨tendsto_nhds_unique ((tendsto_pi_nhds.1 ht) o) (by
    simp only [(h.clusterIterate_mem hc.le _).1]; exact tendsto_const_nhds), fun e ↦ ?_⟩
  have hcont : Continuous fun T ↦ siteNorm o p T e :=
    (continuous_blockNorm p o).comp
      (continuous_pi fun x ↦ continuous_const.mul (continuous_apply x))
  exact le_of_tendsto ((hcont.tendsto _).comp ht)
    (Eventually.of_forall fun n ↦ (h.clusterIterate_mem hc.le n).2 e)

/-- **The dressing solves the cluster equation.** -/
theorem dressing_eq (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) {c : ι → ℂ}
    (hc : ‖c‖ < 1) :
    clusterStep ε (.trivial o) (coupled Φ c).term (dressing o ε Φ c) = dressing o ε Φ c := by
  have ht := h.tendsto_clusterIterate hc
  refine tendsto_nhds_unique
    (((continuous_clusterStep ε (.trivial o) (coupled Φ c).term).tendsto _).comp ht) ?_
  have h1 := ht.comp (tendsto_add_atTop_nat 1)
  refine h1.congr fun n ↦ ?_
  simp [clusterIterate_succ]

/-- The cluster equation of the dressing, multiplied by the energy. -/
theorem energy_mul_dressing (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d) {c : ι → ℂ}
    (hc : ‖c‖ < 1)
    {x : Config X} (hx : x ≠ o) : (energy ε x : ℂ) * dressing o ε Φ c x =
      -(conjExp (creation (.trivial o) (dressing o ε Φ c)) (ofMatrix (coupled Φ c).hamiltonian)
        (ket o) x) := by
  have h5 : (energy ε x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.energy_pos hx).ne'
  conv_lhs => rw [← h.dressing_eq hc, clusterStep]
  field_simp
  rfl

/-- **The dressing is analytic in the couplings**: along every analytic family of couplings of
absolute value less than one it is analytic. -/
theorem differentiableOn_dressing (h : IsWeakPerturbationIn (.trivial o) p ε S Φ.term Δ v k d)
    {U : Set ℂ}
    (hU : IsOpen U) {γ : ℂ → ι → ℂ} (hγ : DifferentiableOn ℂ γ U) (hγ1 : ∀ z ∈ U, ‖γ z‖ < 1) :
    DifferentiableOn ℂ (fun z ↦ dressing o ε Φ (γ z)) U := by
  have hF : ∀ n, DifferentiableOn ℂ (fun z ↦ clusterIterate o ε Φ n (γ z)) U := fun n ↦
    (differentiable_clusterIterate (o := o) (ε := ε) (Φ := Φ) n).comp_differentiableOn hγ
  refine TendstoLocallyUniformlyOn.differentiableOn (φ := atTop)
    (F := fun n z ↦ clusterIterate o ε Φ n (γ z)) ?_ (Eventually.of_forall hF) hU
  intro u hu z hz
  obtain ⟨ρ, h1, h2⟩ := exists_between (hγ1 z hz)
  have h3 : TendstoUniformlyOn (fun n z ↦ clusterIterate o ε Φ n (γ z))
      (fun z ↦ dressing o ε Φ (γ z)) atTop {w | w ∈ U ∧ ‖γ w‖ < ρ} :=
    ((h.tendstoUniformlyOn_clusterIterate h2).comp γ).mono fun w hw ↦
      mem_closedBall_zero_iff.2 hw.2.le
  refine ⟨{w | w ∈ U ∧ ‖γ w‖ < ρ}, ?_, h3 u hu⟩
  rw [hU.nhdsWithin_eq hz]
  exact inter_mem (hU.mem_nhds hz)
    ((hγ.continuousOn.continuousAt (hU.mem_nhds hz)).norm.eventually_lt_const h1)

end IsWeakPerturbationIn

end ProductVacuum

end LGT

end
