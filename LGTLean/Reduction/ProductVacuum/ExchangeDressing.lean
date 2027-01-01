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
# The dressing of a product vacuum for an exchange factor

Let `H(c) = Σ_e ε_e + Σ_i c_i V_i` with a complex coupling `c_i` for every term, and let the terms
`V_i` satisfy the weak-coupling condition (`LGT.ProductVacuum.IsWeakPerturbationIn`), local for an
exchange factor `σ`, for example the one of fermions. The iterates

`T₀ = 0`, `T_{n+1}(x) = - ⟨x| e^{-T_n} (Σ_i c_i V_i) e^{T_n} |o⟩ / ε(x)`

of the cluster equation converge for `‖c‖ = max_i |c_i| < 1`, uniformly for `‖c‖ ≤ ρ < 1`, and the
limit `T(c)` is an analytic solution. The argument is described in
`LGTLean/Reduction/ProductVacuum/Analytic.lean`, which contains the case `σ = 1` of terms supported
on their sites.

The terms have to preserve a charge `q` for which the neutral configurations are central
(`LGT.ProductVacuum.IsCentralCharge`): for fermions the total parity. Then all iterates are neutral,
and their creation operators commute.

This file mentions no gauge theory; it belongs in QICLean.

## Main definitions

* `LGT.ProductVacuum.IsCentralCharge` — a charge preserved by the terms whose neutral configurations
  are central.
* `LGT.ProductVacuum.clusterIterateWith`, `LGT.ProductVacuum.dressingWith` — the iterates and their
  limit.

## Main results

* `LGT.ProductVacuum.IsWeakPerturbationIn.dressingWith_eq` — the cluster equation of the limit.
* `LGT.ProductVacuum.IsWeakPerturbationIn.differentiableOn_dressingWith` — analyticity.
* `LGT.ProductVacuum.IsWeakPerturbationIn.dressingWith_split` — the dressing splits with the terms.
-/

open ManyBody Filter Topology Metric
open scoped ENNReal Matrix

noncomputable section

namespace LGT

namespace ProductVacuum

open ExchangeFactor

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {ι : Type*} {S : ι → Finset E}

omit [∀ e, DecidableEq (X e)] in
theorem ofMatrix_smul (c : ℂ) (A : Matrix (Config X) (Config X) ℂ) :
    ofMatrix (c • A) = c • ofMatrix A := by
  classical exact ext_ket fun y ↦ by ext x; simp

theorem conjExp_smul {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (a V : A) (c : ℂ) :
    conjExp a (c • V) = c • conjExp a V := by
  simp [conjExp]

/-- A multiple of a local matrix is local. -/
theorem IsLocal.smul {σ : ExchangeFactor o} {s : Finset E} {A : Matrix (Config X) (Config X) ℂ}
    (h : IsLocal σ s A) (c : ℂ) : IsLocal σ s (c • A) where
  commute x hx := by
    rw [ofMatrix_smul]
    exact (h.commute x hx).smul_right c
  excited_iff x y hxy := h.excited_iff x y (right_ne_zero_of_mul hxy)

/-- **A charge whose neutral configurations are central**: it is additive over disjoint excitations
and preserved by the terms `A i`. For fermions this is the total parity. -/
structure IsCentralCharge (σ : ExchangeFactor o) (A : ι → Matrix (Config X) (Config X) ℂ)
    {Q : Type*} [AddCommGroup Q] (q : Config X → Q) : Prop where
  /-- The charge is additive. -/
  join_eq : ∀ x y, Apart o x y → q (join o x y) = q x + q y
  /-- The terms preserve the charge. -/
  eq_of_ne_zero : ∀ i x y, A i x y ≠ 0 → q x = q y
  /-- The neutral configurations are central. -/
  isCentral : ∀ x, q x = 0 → σ.IsCentral x

/-- For the trivial exchange factor the charge zero will do. -/
theorem isCentralCharge_trivial (A : ι → Matrix (Config X) (Config X) ℂ) :
    IsCentralCharge (.trivial o) A fun _ ↦ (0 : ℤ) where
  join_eq _ _ _ := rfl
  eq_of_ne_zero _ _ _ _ := rfl
  isCentral _ _ := isCentral_trivial _

variable [Fintype ι] {σ : ExchangeFactor o} {ε : ∀ e, X e → ℝ}
  {A : ι → Matrix (Config X) (Config X) ℂ} {Δ v : ℝ} {k d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Q : Type*} [AddCommGroup Q] {q : Config X → Q}

/-- Couplings of absolute value at most one keep the perturbation weak. -/
theorem IsWeakPerturbationIn.smul
    (h : IsWeakPerturbationIn σ p ε S A Δ v k d) {c : ι → ℂ} (hc : ‖c‖ ≤ 1) :
    IsWeakPerturbationIn σ p ε S (fun i ↦ c i • A i) Δ v k d where
  toIsWeakCoupling := h.toIsWeakCoupling
  isLocal i := (h.isLocal i).smul (c i)
  term_le i f := by
    rw [Matrix.smul_mulVec, blockNorm_smul]
    exact (mul_le_of_le_one_left (blockNorm_nonneg p o _) ((norm_le_pi_norm c i).trans hc)).trans
      (h.term_le i f)

/-- The cluster map with couplings is linear in the couplings. -/
theorem clusterStep_smul (c : ι → ℂ) (T : Config X → ℂ) (x : Config X) :
    clusterStep ε σ (fun i ↦ c i • A i) T x =
      -(∑ i, c i * conjExp (creation σ T) (ofMatrix (A i)) (ket o) x) /
        (energy ε x : ℂ) := by
  rw [clusterStep, ofMatrix_sum, conjExp_sum]
  simp [ofMatrix_smul, conjExp_smul, sum_apply]

/-! ### Differentiability in finite dimension -/

variable (σ) in
theorem differentiable_creationWith : Differentiable ℂ (creation σ) := by
  unfold creation
  fun_prop

omit [∀ e, DecidableEq (X e)] in
/-- The component `x` of the image of `f` under an operator, as a function of the operator. -/
theorem differentiable_apply_apply (f : L1 (Config X)) (x : Config X) :
    Differentiable ℂ fun A : L1 (Config X) →L[ℂ] L1 (Config X) ↦ A f x :=
  ((PiLp.proj 1 (fun _ : Config X ↦ ℂ) x).comp
    (ContinuousLinearMap.apply ℂ (L1 (Config X)) f)).differentiable

variable (σ ε A) in
/-- The cluster map is smooth. -/
theorem contDiff_clusterStepWith : ContDiff ℂ 1 (clusterStep ε σ A) := by
  refine contDiff_pi.2 fun x ↦ ?_
  have h1 : ContDiff ℂ 1 (creation σ) := by
    unfold creation
    fun_prop
  have h2 : ContDiff ℂ 1 fun T ↦ conjExp (creation σ T) (ofMatrix (∑ i, A i)) := by
    have h : ContDiff ℂ 1 (NormedSpace.exp : (L1 (Config X) →L[ℂ] L1 (Config X)) → _) :=
      contDiff_iff_contDiffAt.2 fun x ↦ (NormedSpace.exp_analytic (𝕂 := ℂ) x).contDiffAt
    exact ((h.comp h1.neg).mul contDiff_const).mul (h.comp h1)
  have h3 : ContDiff ℂ 1 fun A : L1 (Config X) →L[ℂ] L1 (Config X) ↦ A (ket o) x :=
    ((PiLp.proj 1 (fun _ : Config X ↦ ℂ) x).comp
      (ContinuousLinearMap.apply ℂ (L1 (Config X)) (ket o))).contDiff
  exact (h3.comp h2).neg.div_const _

/-- The cluster map is the combination, with the couplings, of the cluster maps of the terms. -/
theorem clusterStep_smul_eq_sum [DecidableEq ι] (c : ι → ℂ) (T : Config X → ℂ) :
    clusterStep ε σ (fun i ↦ c i • A i) T =
      ∑ i, c i • clusterStep ε σ (fun j ↦ (Pi.single i 1 : ι → ℂ) j • A j) T := by
  funext x
  simp only [clusterStep_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Pi.single_apply]
  ring

/-! ### The iterates -/

variable (σ ε A) in
/-- The iterates of the cluster map with the couplings `c`, from zero. -/
def clusterIterateWith (n : ℕ) (c : ι → ℂ) : Config X → ℂ :=
  (clusterStep ε σ (fun i ↦ c i • A i))^[n] 0

@[simp]
theorem clusterIterateWith_zero (c : ι → ℂ) : clusterIterateWith σ ε A 0 c = 0 :=
  rfl

theorem clusterIterateWith_succ (n : ℕ) (c : ι → ℂ) :
    clusterIterateWith σ ε A (n + 1) c =
      clusterStep ε σ (fun i ↦ c i • A i) (clusterIterateWith σ ε A n c) :=
  Function.iterate_succ_apply' _ _ _

theorem clusterIterateWith_couplings_zero (n : ℕ) : clusterIterateWith σ ε A n 0 = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [clusterIterateWith_succ]
    funext x
    rw [clusterStep_smul]
    simp

theorem differentiable_clusterIterateWith (n : ℕ) :
    Differentiable ℂ (clusterIterateWith σ ε A n) := by
  induction n with
  | zero => exact differentiable_const 0
  | succ n ih =>
    classical
    have h1 : clusterIterateWith σ ε A (n + 1) = fun c ↦ ∑ i, c i •
        clusterStep ε σ (fun j ↦ (Pi.single i 1 : ι → ℂ) j • A j)
          (clusterIterateWith σ ε A n c) :=
      funext fun c ↦ (clusterIterateWith_succ n c).trans (clusterStep_smul_eq_sum c _)
    rw [h1]
    refine Differentiable.fun_sum fun i _ ↦ ?_
    have h2 : Differentiable ℂ fun c : ι → ℂ ↦ c i := by fun_prop
    exact h2.smul (((contDiff_clusterStepWith σ ε _).differentiable one_ne_zero).comp ih)

variable (σ ε A) in
/-- The dressing `T(c)`: the limit of the iterates of the cluster equation. -/
def dressingWith (c : ι → ℂ) : Config X → ℂ :=
  ∑' n, (clusterIterateWith σ ε A (n + 1) c - clusterIterateWith σ ε A n c)

/-! ### Bounded iterates converge -/

variable (σ ε A) in
/-- The iterates are bounded by `B` for all couplings of absolute value at most one. This is all
that the convergence needs. -/
def HasBoundedIterates (B : ℝ) : Prop :=
  ∀ m, ∀ c : ι → ℂ, ‖c‖ ≤ 1 → ‖clusterIterateWith σ ε A m c‖ ≤ B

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
theorem isBigO_clusterIterateWith_succ_sub (n : ℕ) :
    (fun c ↦ clusterIterateWith σ ε A (n + 1) c - clusterIterateWith σ ε A n c) =O[𝓝 0]
      fun c : ι → ℂ ↦ ‖c‖ ^ (n + 1) := by
  classical
  induction n with
  | zero =>
    have h1 := (differentiable_clusterIterateWith (σ := σ) (ε := ε) (A := A) 1 0).isBigO_sub
    simpa [clusterIterateWith_couplings_zero] using h1.norm_right
  | succ n ih =>
    -- The cluster map of one coupling, locally Lipschitz in the unknown.
    set g : ι → (Config X → ℂ) → Config X → ℂ := fun i T ↦
      clusterStep ε σ (fun j ↦ (Pi.single i 1 : ι → ℂ) j • A j) T with hg
    have hlin : ∀ (c : ι → ℂ) T,
        clusterStep ε σ (fun i ↦ c i • A i) T = ∑ i, c i • g i T :=
      clusterStep_smul_eq_sum
    have hgd : ∀ i, ContDiffAt ℂ 1 (g i) 0 := fun i ↦
      (contDiff_clusterStepWith σ ε fun j ↦ (Pi.single i 1 : ι → ℂ) j • A j).contDiffAt
    have ht : ∀ m, Tendsto (clusterIterateWith σ ε A m) (𝓝 0) (𝓝 0) := fun m ↦ by
      have := (differentiable_clusterIterateWith (σ := σ) (ε := ε) (A := A) m).continuous.tendsto 0
      rwa [clusterIterateWith_couplings_zero] at this
    have hO : ∀ i, (fun c ↦ g i (clusterIterateWith σ ε A (n + 1) c) -
        g i (clusterIterateWith σ ε A n c)) =O[𝓝 0] fun c : ι → ℂ ↦ ‖c‖ ^ (n + 1) := fun i ↦
      (isBigO_sub_sub (hgd i) (ht (n + 1)) (ht n)).trans ih
    have h2 : (fun c ↦ clusterIterateWith σ ε A (n + 1 + 1) c -
        clusterIterateWith σ ε A (n + 1) c) =
        fun c ↦ ∑ i, c i • (g i (clusterIterateWith σ ε A (n + 1) c) -
          g i (clusterIterateWith σ ε A n c)) := by
      funext c
      rw [clusterIterateWith_succ (n + 1), hlin]
      conv_lhs => rw [clusterIterateWith_succ n, hlin]
      simp only [smul_sub, Finset.sum_sub_distrib]
      rw [clusterIterateWith_succ n, hlin]
    rw [h2]
    refine Asymptotics.IsBigO.fun_sum (E' := Config X → ℂ) fun i _ ↦ ?_
    have h3 : (fun c : ι → ℂ ↦ c i) =O[𝓝 0] fun c ↦ ‖c‖ :=
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun c ↦ by
        simpa using norm_le_pi_norm c i)
    simpa [pow_succ, mul_comm] using h3.smul (hO i)

private theorem sum_range_eq (N : ℕ) (c : ι → ℂ) :
    ∑ n ∈ Finset.range N, (clusterIterateWith σ ε A (n + 1) c - clusterIterateWith σ ε A n c) =
      clusterIterateWith σ ε A N c := by
  rw [Finset.sum_range_sub fun n ↦ clusterIterateWith σ ε A n c, clusterIterateWith_zero, sub_zero]

namespace HasBoundedIterates

variable {B : ℝ} (h : HasBoundedIterates σ ε A B)

include h

theorem nonneg : 0 ≤ B := (norm_nonneg _).trans (h 0 0 (by simp))

/-- **The rate of the iteration**: `|T_{n+1} - T_n| ≤ 2 B ‖c‖^{n+1}`, by the Schwarz lemma of
order `n + 1`. -/
theorem norm_succ_sub_le {c : ι → ℂ} (hc : ‖c‖ < 1) (n : ℕ) :
    ‖clusterIterateWith σ ε A (n + 1) c - clusterIterateWith σ ε A n c‖ ≤
      2 * B * ‖c‖ ^ (n + 1) := by
  have h1 := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := n) (R₁ := 1)
    (R₂ := 2 * B) (c := (0 : ι → ℂ)) (z := c)
    (f := fun c ↦ clusterIterateWith σ ε A (n + 1) c - clusterIterateWith σ ε A n c)
    ((differentiable_clusterIterateWith _).sub
      (differentiable_clusterIterateWith _)).differentiableOn
    (fun c hc ↦ ?_) ?_ (mem_ball_zero_iff.2 hc)
  · simpa [dist_eq_norm, clusterIterateWith_couplings_zero] using h1
  · rw [clusterIterateWith_couplings_zero, clusterIterateWith_couplings_zero, sub_zero,
      mem_closedBall_zero_iff, two_mul]
    have hc' := (mem_ball_zero_iff.1 hc).le
    exact (norm_sub_le _ _).trans (add_le_add (h _ c hc') (h _ c hc'))
  · simp only [clusterIterateWith_couplings_zero, sub_zero]
    refine (isBigO_clusterIterateWith_succ_sub n).trans_isLittleO ?_
    have h2 : (fun c : ι → ℂ ↦ ‖c‖) =o[𝓝 0] fun _ ↦ (1 : ℝ) :=
      (Asymptotics.isLittleO_one_iff ℝ).2 (by simpa using tendsto_norm_zero (E := ι → ℂ))
    simpa [pow_succ] using
      (Asymptotics.isBigO_refl (fun c : ι → ℂ ↦ ‖c‖ ^ n) (𝓝 0)).mul_isLittleO h2

/-- The iterates converge uniformly for couplings of absolute value at most `ρ < 1`. -/
theorem tendstoUniformlyOn {ρ : ℝ} (hρ : ρ < 1) :
    TendstoUniformlyOn (clusterIterateWith σ ε A) (dressingWith σ ε A) atTop
      (closedBall (0 : ι → ℂ) ρ) := by
  rcases lt_or_ge ρ 0 with h0 | h0
  · rw [closedBall_eq_empty.2 h0]
    exact tendstoUniformlyOn_empty
  have hB := h.nonneg
  have h1 := tendstoUniformlyOn_tsum_nat (s := closedBall (0 : ι → ℂ) ρ)
    (f := fun n c ↦ clusterIterateWith σ ε A (n + 1) c - clusterIterateWith σ ε A n c)
    (u := fun n ↦ 2 * B * ρ ^ (n + 1))
    (((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one h0 hρ)).mul_left _)
    fun n c hc ↦ by
      have hc' := mem_closedBall_zero_iff.1 hc
      refine (h.norm_succ_sub_le (hc'.trans_lt hρ) n).trans ?_
      gcongr
  simp only [sum_range_eq] at h1
  exact h1

theorem tendsto {c : ι → ℂ} (hc : ‖c‖ < 1) :
    Tendsto (fun n ↦ clusterIterateWith σ ε A n c) atTop (𝓝 (dressingWith σ ε A c)) :=
  (h.tendstoUniformlyOn hc).tendsto_at (mem_closedBall_zero_iff.2 le_rfl)

/-- **The dressing solves the cluster equation.** -/
theorem dressingWith_eq {c : ι → ℂ} (hc : ‖c‖ < 1) :
    clusterStep ε σ (fun i ↦ c i • A i) (dressingWith σ ε A c) = dressingWith σ ε A c := by
  have ht := h.tendsto hc
  refine tendsto_nhds_unique
    (((continuous_clusterStep ε σ (fun i ↦ c i • A i)).tendsto _).comp ht) ?_
  have h1 := ht.comp (tendsto_add_atTop_nat 1)
  refine h1.congr fun n ↦ ?_
  simp [clusterIterateWith_succ]

/-- **The dressing is analytic in the couplings**: along every analytic family of couplings of
absolute value less than one it is analytic. -/
theorem differentiableOn_dressingWith {U : Set ℂ} (hU : IsOpen U) {γ : ℂ → ι → ℂ}
    (hγ : DifferentiableOn ℂ γ U) (hγ1 : ∀ z ∈ U, ‖γ z‖ < 1) :
    DifferentiableOn ℂ (fun z ↦ dressingWith σ ε A (γ z)) U := by
  have hF : ∀ n, DifferentiableOn ℂ (fun z ↦ clusterIterateWith σ ε A n (γ z)) U := fun n ↦
    (differentiable_clusterIterateWith (σ := σ) (ε := ε) (A := A) n).comp_differentiableOn hγ
  refine TendstoLocallyUniformlyOn.differentiableOn (φ := atTop)
    (F := fun n z ↦ clusterIterateWith σ ε A n (γ z)) ?_ (Eventually.of_forall hF) hU
  intro u hu z hz
  obtain ⟨ρ, h1, h2⟩ := exists_between (hγ1 z hz)
  have h3 : TendstoUniformlyOn (fun n z ↦ clusterIterateWith σ ε A n (γ z))
      (fun z ↦ dressingWith σ ε A (γ z)) atTop {w | w ∈ U ∧ ‖γ w‖ < ρ} :=
    ((h.tendstoUniformlyOn h2).comp γ).mono fun w hw ↦ mem_closedBall_zero_iff.2 hw.2.le
  refine ⟨{w | w ∈ U ∧ ‖γ w‖ < ρ}, ?_, h3 u hu⟩
  rw [hU.nhdsWithin_eq hz]
  exact inter_mem (hU.mem_nhds hz)
    ((hγ.continuousOn.continuousAt (hU.mem_nhds hz)).norm.eventually_lt_const h1)

end HasBoundedIterates

namespace IsWeakPerturbationIn

omit [Fintype ι] [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] in
theorem _root_.LGT.ProductVacuum.IsCentralCharge.isCentralFun (hq : IsCentralCharge σ A q)
    {T : Config X → ℂ} (hT : ∀ x, q x ≠ 0 → T x = 0) : σ.IsCentralFun T := fun x hx ↦
  hq.isCentral x (by_contra fun h ↦ hx (hT x h))

/-- The iterates are neutral. -/
theorem _root_.LGT.ProductVacuum.IsCentralCharge.clusterIterateWith_eq_zero
    (hq : IsCentralCharge σ A q) (c : ι → ℂ) (n : ℕ) :
    ∀ x, q x ≠ 0 → clusterIterateWith σ ε A n c x = 0 := by
  induction n with
  | zero => exact fun x _ ↦ rfl
  | succ n ih =>
    rw [clusterIterateWith_succ]
    exact clusterStep_eq_zero_of_charge hq.join_eq
      (fun i x y h ↦ hq.eq_of_ne_zero i x y (right_ne_zero_of_mul h)) ih

/-- The iterates stay in the ball of the cluster equation and have no vacuum component. -/
theorem clusterIterateWith_mem (h : IsWeakPerturbationIn σ p ε S A Δ v k d)
    (hq : IsCentralCharge σ A q) {c : ι → ℂ}
    (hc : ‖c‖ ≤ 1)
    (n : ℕ) : clusterIterateWith σ ε A n c o = 0 ∧
      ∀ e, siteNorm o p (clusterIterateWith σ ε A n c) e ≤ 1 / (2 * k) := by
  induction n with
  | zero =>
    refine ⟨rfl, fun e ↦ ?_⟩
    have h1 : weigh o (fun I ↦ if e ∈ I then (I.card : ℝ) else 0) (0 : Config X → ℂ) = 0 :=
      funext fun x ↦ mul_zero _
    rw [clusterIterateWith_zero, siteNorm, h1, blockNorm_zero]
    positivity
  | succ n ih =>
    rw [clusterIterateWith_succ]
    exact ⟨by simp [clusterStep, h.energy_eq_zero],
      (h.smul hc).siteNorm_clusterStep_le
        (hq.isCentralFun (hq.clusterIterateWith_eq_zero c n)) ih.2⟩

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

theorem hasBoundedIterates (h : IsWeakPerturbationIn σ p ε S A Δ v k d)
    (hq : IsCentralCharge σ A q) : HasBoundedIterates σ ε A (1 / (2 * k)) := fun m _ hc ↦
  norm_le_of_siteNorm_le (h.clusterIterateWith_mem hq hc m).1 (h.clusterIterateWith_mem hq hc m).2

/-- **The rate of the iteration**: `|T_{n+1} - T_n| ≤ (1/k) ‖c‖^{n+1}`, by the Schwarz lemma of
order `n + 1`. -/
theorem norm_clusterIterateWith_succ_sub_le (h : IsWeakPerturbationIn σ p ε S A Δ v k d)
    (hq : IsCentralCharge σ A q) {c : ι → ℂ} (hc : ‖c‖ < 1) (n : ℕ) :
    ‖clusterIterateWith σ ε A (n + 1) c - clusterIterateWith σ ε A n c‖ ≤
      1 / k * ‖c‖ ^ (n + 1) := by
  refine ((h.hasBoundedIterates hq).norm_succ_sub_le hc n).trans (le_of_eq ?_)
  field_simp

/-- The iterates converge uniformly for couplings of absolute value at most `ρ < 1`. -/
theorem tendstoUniformlyOn_clusterIterateWith (h : IsWeakPerturbationIn σ p ε S A Δ v k d)
    (hq : IsCentralCharge σ A q) {ρ : ℝ} (hρ : ρ < 1) :
    TendstoUniformlyOn (clusterIterateWith σ ε A) (dressingWith σ ε A) atTop
      (closedBall (0 : ι → ℂ) ρ) :=
  (h.hasBoundedIterates hq).tendstoUniformlyOn hρ

theorem tendsto_clusterIterateWith (h : IsWeakPerturbationIn σ p ε S A Δ v k d)
    (hq : IsCentralCharge σ A q) {c : ι → ℂ} (hc : ‖c‖ < 1) :
    Tendsto (fun n ↦ clusterIterateWith σ ε A n c) atTop (𝓝 (dressingWith σ ε A c)) :=
  (h.hasBoundedIterates hq).tendsto hc

/-- The dressing has no vacuum component and lies in the ball of the cluster equation. -/
theorem dressingWith_mem (h : IsWeakPerturbationIn σ p ε S A Δ v k d)
    (hq : IsCentralCharge σ A q) {c : ι → ℂ}
    (hc : ‖c‖ < 1) :
    dressingWith σ ε A c o = 0 ∧ ∀ e, siteNorm o p (dressingWith σ ε A c) e ≤ 1 / (2 * k) := by
  have ht := h.tendsto_clusterIterateWith hq hc
  refine ⟨tendsto_nhds_unique ((tendsto_pi_nhds.1 ht) o) (by
    simp only [(h.clusterIterateWith_mem hq hc.le _).1]; exact tendsto_const_nhds), fun e ↦ ?_⟩
  have hcont : Continuous fun T ↦ siteNorm o p T e :=
    (continuous_blockNorm p o).comp
      (continuous_pi fun x ↦ continuous_const.mul (continuous_apply x))
  exact le_of_tendsto ((hcont.tendsto _).comp ht)
    (Eventually.of_forall fun n ↦ (h.clusterIterateWith_mem hq hc.le n).2 e)

/-- **The dressing solves the cluster equation.** -/
theorem dressingWith_eq (h : IsWeakPerturbationIn σ p ε S A Δ v k d)
    (hq : IsCentralCharge σ A q) {c : ι → ℂ} (hc : ‖c‖ < 1) :
    clusterStep ε σ (fun i ↦ c i • A i) (dressingWith σ ε A c) = dressingWith σ ε A c :=
  (h.hasBoundedIterates hq).dressingWith_eq hc

/-- The cluster equation of the dressing, multiplied by the energy. -/
theorem energy_mul_dressingWith (h : IsWeakPerturbationIn σ p ε S A Δ v k d)
    (hq : IsCentralCharge σ A q) {c : ι → ℂ}
    (hc : ‖c‖ < 1)
    {x : Config X} (hx : x ≠ o) : (energy ε x : ℂ) * dressingWith σ ε A c x =
      -(conjExp (creation σ (dressingWith σ ε A c)) (ofMatrix (∑ i, c i • A i))
        (ket o) x) := by
  have h5 : (energy ε x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h.energy_pos hx).ne'
  conv_lhs => rw [← h.dressingWith_eq hq hc, clusterStep]
  field_simp

/-- **The dressing is analytic in the couplings**: along every analytic family of couplings of
absolute value less than one it is analytic. -/
theorem differentiableOn_dressingWith (h : IsWeakPerturbationIn σ p ε S A Δ v k d)
    (hq : IsCentralCharge σ A q) {U : Set ℂ} (hU : IsOpen U) {γ : ℂ → ι → ℂ}
    (hγ : DifferentiableOn ℂ γ U) (hγ1 : ∀ z ∈ U, ‖γ z‖ < 1) :
    DifferentiableOn ℂ (fun z ↦ dressingWith σ ε A (γ z)) U :=
  (h.hasBoundedIterates hq).differentiableOn_dressingWith hU hγ hγ1

/-- The dressing is neutral. -/
theorem dressingWith_eq_zero (h : IsWeakPerturbationIn σ p ε S A Δ v k d)
    (hq : IsCentralCharge σ A q) {c : ι → ℂ} (hc : ‖c‖ < 1) (x : Config X) (hx : q x ≠ 0) :
    dressingWith σ ε A c x = 0 :=
  tendsto_nhds_unique ((tendsto_pi_nhds.1 (h.tendsto_clusterIterateWith hq hc)) x) (by
    simp only [fun n ↦ hq.clusterIterateWith_eq_zero (ε := ε) c n x hx]
    exact tendsto_const_nhds)

/-- The dressing is central. -/
theorem isCentralFun_dressingWith (h : IsWeakPerturbationIn σ p ε S A Δ v k d)
    (hq : IsCentralCharge σ A q) {c : ι → ℂ} (hc : ‖c‖ < 1) :
    σ.IsCentralFun (dressingWith σ ε A c) :=
  hq.isCentralFun (h.dressingWith_eq_zero hq hc)

end IsWeakPerturbationIn

end ProductVacuum

end LGT

end
