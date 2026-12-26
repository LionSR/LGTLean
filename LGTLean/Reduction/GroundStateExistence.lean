/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyDensityShift
import LGTLean.Reduction.GroundStateBox
import Mathlib.Order.Filter.Cofinite

/-!
# Existence of the ground state for a diagonal term that tends to infinity

Let `H = d + T` on `ℓ²(X)` with a real function `d` that tends to infinity, in the sense that
`{x | d x ≤ C}` is finite for every `C`, and a bounded self-adjoint operator `T`, and let `S` be a
set of configurations that `T` does not leave. Then the least energy `E₀` of the states of finite
support in `S` is attained: there is `ψ` in `ℓ²(X)`, `‖ψ‖ = 1`, supported in `S`, with
`d(x) ψ(x) + (T ψ)(x) = E₀ ψ(x)` for all `x`
(`LGT.FluxTail.exists_apply_eq_groundEnergy`,
`LGT.FluxTail.HopData.exists_act_eq_groundEnergy`).

This is the standard fact that an operator with compact resolvent has a ground state. *The proof.*
Let `y_n` be normalized states with energies tending to `E₀`. Along an ultrafilter they converge
pointwise. The mean values of `d` are bounded, so that the weight outside `{d ≤ C}` is of the order
`1/C` uniformly in `n`, and the convergence is in norm. Since `E₀ ‖z‖² ≤ ⟨z, H z⟩` for
`z = y_n + t δ_x` and all complex `t`, the components of `H y_n - E₀ y_n` tend to zero.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main results

* `LGT.FluxTail.exists_apply_eq_groundEnergy` — **the ground state exists**.
* `LGT.FluxTail.HopData.exists_act_eq_groundEnergy` — the same for a diagonal term and weighted
  permutations.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace FluxTail

open Finset Filter Topology

variable {X K : Type*}

/-- The weight of a state outside a finite set, for a set with weight at least `1 - ε`. -/
theorem tsum_norm_sq_sdiff [DecidableEq X] (y : ℓ²(X, ℂ)) (F : Finset X) :
    ∑' x, (if x ∈ F then 0 else ‖y x‖ ^ 2) = ‖y‖ ^ 2 - ∑ x ∈ F, ‖y x‖ ^ 2 := by
  have h1 : HasSum (fun x ↦ if x ∈ F then ‖y x‖ ^ 2 else 0) (∑ x ∈ F, ‖y x‖ ^ 2) := by
    have h : HasSum (fun x ↦ if x ∈ F then ‖y x‖ ^ 2 else 0)
        (∑ x ∈ F, if x ∈ F then ‖y x‖ ^ 2 else 0) :=
      hasSum_sum_of_ne_finset_zero fun x hx ↦ ite_eq_right hx
    rwa [sum_congr rfl fun x hx ↦ ite_eq_left hx] at h
  have h2 := ((summable_norm_sq y).hasSum.sub h1).tsum_eq
  rw [tsum_norm_sq] at h2
  rw [← h2]
  refine tsum_congr fun x ↦ ?_
  split_ifs <;> simp

/-- **Pointwise limits of states with a bounded mean value of a function that tends to infinity are
limits in norm.** -/
theorem tendsto_of_tendsto_apply {ι : Type*} {U : Filter ι} [U.NeBot] {y : ι → ℓ²(X, ℂ)}
    (hy : ∀ i, ‖y i‖ = 1) {ψ : ℓ²(X, ℂ)} (hψ : ∀ x, Tendsto (fun i ↦ y i x) U (𝓝 (ψ x)))
    {d : X → ℝ} (hd0 : ∀ x, 0 ≤ d x) (hd : Tendsto d cofinite atTop) {C : ℝ}
    (hC : ∀ i, (Summable fun x ↦ d x * ‖y i x‖ ^ 2) ∧ ∑' x, d x * ‖y i x‖ ^ 2 ≤ C) :
    Tendsto y U (𝓝 ψ) := by
  classical
  obtain ⟨i₀⟩ := U.nonempty_of_neBot
  have hC0 : 0 ≤ C := (tsum_nonneg fun x ↦ mul_nonneg (hd0 x) (by positivity)).trans (hC i₀).2
  have hψ1 : ‖ψ‖ ≤ 1 := lp.norm_le_of_tendsto (F := y) (l := U)
    (Eventually.of_forall fun i ↦ (hy i).le) (tendsto_pi_nhds.2 hψ)
  -- the weight outside a finite set
  have key : ∀ D : ℝ, 0 < D → ∃ F : Finset X, ∀ i, 1 - ∑ x ∈ F, ‖y i x‖ ^ 2 ≤ C / D := by
    intro D hD
    have hfin : {x | ¬D ≤ d x}.Finite := hd.eventually_ge_atTop D
    refine ⟨hfin.toFinset, fun i ↦ ?_⟩
    have h1 := tsum_norm_sq_sdiff (y i) hfin.toFinset
    rw [hy i, one_pow] at h1
    rw [← h1, le_div_iff₀ hD, ← tsum_mul_right]
    refine (Summable.tsum_le_tsum (fun x ↦ ?_) ?_ (hC i).1).trans (hC i).2
    · split_ifs with h
      · rw [zero_mul]
        exact mul_nonneg (hd0 x) (by positivity)
      · rw [mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        by_contra h2
        exact h (hfin.mem_toFinset.2 h2)
    · refine Summable.mul_right _ (Summable.of_nonneg_of_le (fun x ↦ ?_) (fun x ↦ ?_)
        (summable_norm_sq (y i)))
      · split_ifs <;> positivity
      · split_ifs
        · positivity
        · exact le_rfl
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨F, hF⟩ := key ((C + 1) * 8 / ε ^ 2) (by positivity)
  have hCD : C / ((C + 1) * 8 / ε ^ 2) ≤ ε ^ 2 / 8 := by
    rw [div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg ε]
  have h1 : Tendsto (fun i ↦ ∑ x ∈ F, ‖y i x‖ ^ 2) U (𝓝 (∑ x ∈ F, ‖ψ x‖ ^ 2)) :=
    tendsto_finsetSum _ fun x _ ↦ (hψ x).norm.pow 2
  have h2 : 1 - ε ^ 2 / 8 ≤ ∑ x ∈ F, ‖ψ x‖ ^ 2 :=
    ge_of_tendsto h1 (Eventually.of_forall fun i ↦ by linarith [hF i])
  have h3 : Tendsto (fun i ↦ ∑ x ∈ F, ‖y i x - ψ x‖ ^ 2) U (𝓝 0) := by
    have h := tendsto_finsetSum (s := F) (x := U) fun x _ ↦
      (((hψ x).sub_const (ψ x)).norm.pow 2)
    simpa using h
  filter_upwards [h3.eventually_lt_const (show (0 : ℝ) < ε ^ 2 / 4 by positivity)] with i hi
  rw [dist_eq_norm]
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  -- outside the finite set both states are small
  have h4 := tsum_norm_sq_sdiff (y i - ψ) F
  have h5 := tsum_norm_sq_sdiff (y i) F
  have h6 := tsum_norm_sq_sdiff ψ F
  have hs : ∀ z : ℓ²(X, ℂ), Summable fun x ↦ if x ∈ F then 0 else ‖z x‖ ^ 2 := fun z ↦
    Summable.of_nonneg_of_le (fun x ↦ by split_ifs <;> positivity)
      (fun x ↦ by split_ifs <;> [positivity; exact le_rfl]) (summable_norm_sq z)
  have h7 : ∑' x, (if x ∈ F then 0 else ‖(y i - ψ) x‖ ^ 2) ≤
      ∑' x, (2 * (if x ∈ F then 0 else ‖y i x‖ ^ 2) + 2 * if x ∈ F then 0 else ‖ψ x‖ ^ 2) := by
    refine Summable.tsum_le_tsum (fun x ↦ ?_) (hs _)
      (((hs (y i)).mul_left 2).add ((hs ψ).mul_left 2))
    split_ifs
    · simp
    · rw [lp.coeFn_sub, Pi.sub_apply]
      have h8 := norm_sub_le (y i x) (ψ x)
      nlinarith [norm_nonneg (y i x - ψ x), sq_nonneg (‖y i x‖ - ‖ψ x‖),
        mul_self_le_mul_self (norm_nonneg _) h8]
  rw [((hs (y i)).mul_left 2).tsum_add ((hs ψ).mul_left 2), tsum_mul_left, tsum_mul_left, h4, h5,
    h6, hy i, one_pow] at h7
  simp only [lp.coeFn_sub, Pi.sub_apply] at h7
  have h9 : ‖ψ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hψ1
  have h10 := (hF i).trans hCD
  nlinarith [sq_nonneg ε, pow_pos hε 2]

/-- The energy of `y + t δ_x`. -/
theorem energy_add_single [DecidableEq X] {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hT : IsSelfAdjoint T) {y : ℓ²(X, ℂ)} (hy : Summable fun x ↦ d x * ‖y x‖ ^ 2) (x : X) (t : ℂ) :
    energy d T (y + t • lp.single 2 x 1) = energy d T y +
      ‖t‖ ^ 2 * (d x + (T (lp.single 2 x 1) x).re) + 2 * (conj t * (d x * y x + T y x)).re := by
  set δ : ℓ²(X, ℂ) := lp.single 2 x 1 with hδ
  have h1 : ∑' z, d z * ‖(y + t • δ) z‖ ^ 2 =
      ∑' z, d z * ‖y z‖ ^ 2 + d x * (‖y x + t‖ ^ 2 - ‖y x‖ ^ 2) := by
    have h2 : HasSum (fun z ↦ if z = x then d x * (‖y x + t‖ ^ 2 - ‖y x‖ ^ 2) else 0)
        (d x * (‖y x + t‖ ^ 2 - ‖y x‖ ^ 2)) := hasSum_ite_eq _ _
    rw [← (hy.hasSum.add h2).tsum_eq]
    refine tsum_congr fun z ↦ ?_
    rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hδ]
    by_cases hz : z = x
    · subst hz
      rw [lp.single_apply_self, ite_eq_left rfl, mul_one]
      ring
    · rw [lp.single_apply_ne _ _ _ hz, ite_eq_right hz, mul_zero, add_zero, add_zero]
  have h3 : ∀ z : ℓ²(X, ℂ), inner ℂ δ z = z x := fun z ↦ by
    rw [hδ, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
  have h4 : inner ℂ y (T δ) = conj (T y x) := by
    rw [← h3 (T y), inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.isSelfAdjoint_iff'.1 hT]
  have h5 : ‖y x + t‖ ^ 2 - ‖y x‖ ^ 2 = ‖t‖ ^ 2 + 2 * (conj t * y x).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_add, mul_comm (conj t)]
    ring
  rw [energy, energy, h1, h5, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, h3, h3, h4]
  have h6 : (conj t * (t * T δ x)).re = ‖t‖ ^ 2 * (T δ x).re := by
    rw [← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.re_ofReal_mul,
      Complex.normSq_eq_norm_sq]
  have h7 : (t * conj (T y x)).re = (conj t * T y x).re := by
    rw [← Complex.conj_re (conj t * T y x), map_mul, Complex.conj_conj]
  have h8 : (conj t * ((d x : ℂ) * y x + T y x)).re =
      d x * (conj t * y x).re + (conj t * T y x).re := by
    rw [mul_add, Complex.add_re, ← Complex.re_ofReal_mul]
    congr 2
    ring
  simp only [Complex.add_re]
  rw [h6, h7, h8]
  ring

/-- **The ground state exists.** Let `d` tend to infinity along the complements of the finite sets,
let `T` be bounded and self-adjoint, and let `S` be a nonempty set of configurations with
`(T y)(x) = 0` for `x ∉ S` and `y` supported in `S`. Then there is a normalized `ψ` supported in `S`
with `d ψ + T ψ = E₀ ψ`, `E₀` the least energy of the states of finite support in `S`. -/
theorem exists_apply_eq_groundEnergy {d : X → ℝ} (hd : Tendsto d cofinite atTop)
    {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hT : IsSelfAdjoint T) {S : Set X} (hS : S.Nonempty)
    (hTS : ∀ y : ℓ²(X, ℂ), (∀ x ∉ S, y x = 0) → ∀ x ∉ S, T y x = 0) :
    ∃ ψ : ℓ²(X, ℂ), ‖ψ‖ = 1 ∧ (∀ x ∉ S, ψ x = 0) ∧
      ∀ x, d x * ψ x + T ψ x = groundEnergy d T S * ψ x := by
  classical
  have : Nonempty X := ⟨hS.some⟩
  obtain ⟨x₀, hx₀⟩ := hd.exists_forall_le
  set E₀ := groundEnergy d T S with hE₀
  -- a minimizing sequence
  have h1 : ∀ n : ℕ, ∃ y : ℓ²(X, ℂ), (y ∈ trialStates S ∧ ‖y‖ = 1) ∧
      energy d T y < E₀ + 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨_, ⟨y, hy, rfl⟩, h⟩ := exists_lt_of_csInf_lt (nonempty_energy d T hS)
      (show groundEnergy d T S < E₀ + 1 / ((n : ℝ) + 1) from lt_add_of_pos_right _ (by positivity))
    exact ⟨y, hy, h⟩
  choose y hy hyE using h1
  have hys : ∀ n, Summable fun x ↦ d x * ‖y n x‖ ^ 2 := fun n ↦
    summable_of_mem_trialStates (hy n).1 fun x hx ↦ by rw [hx]; simp
  -- a pointwise limit along an ultrafilter
  obtain ⟨f, -, hf⟩ := (isCompact_univ_pi fun _ : X ↦ isCompact_closedBall (0 : ℂ) 1)
    |>.ultrafilter_le_nhds ((hyperfilter ℕ).map fun n ↦ (y n : X → ℂ)) (by
      rw [le_principal_iff]
      refine Filter.mem_map.2 (univ_mem' fun n x _ ↦ ?_)
      rw [mem_closedBall_zero_iff]
      exact (lp.norm_apply_le_norm two_ne_zero (y n) x).trans (hy n).2.le)
  have hf' : Tendsto (fun n ↦ (y n : X → ℂ)) (hyperfilter ℕ : Filter ℕ) (𝓝 f) := hf
  have hfm : Memℓp f 2 := lp.memℓp_of_tendsto (F := y) (l := (hyperfilter ℕ : Filter ℕ))
    (isBounded_iff_forall_norm_le.2 ⟨1, by rintro _ ⟨n, rfl⟩; exact (hy n).2.le⟩) hf'
  set ψ : ℓ²(X, ℂ) := ⟨f, hfm⟩ with hψ
  have hψx : ∀ x, Tendsto (fun n ↦ y n x) (hyperfilter ℕ : Filter ℕ) (𝓝 (ψ x)) :=
    tendsto_pi_nhds.1 hf'
  -- the convergence is in norm
  have hlim : Tendsto y (hyperfilter ℕ : Filter ℕ) (𝓝 ψ) := by
    refine tendsto_of_tendsto_apply (fun n ↦ (hy n).2) hψx (d := fun x ↦ d x - d x₀)
      (fun x ↦ sub_nonneg.2 (hx₀ x)) (tendsto_atTop_add_const_right _ (-d x₀) hd)
      (C := E₀ + 1 + ‖T‖ - d x₀) fun n ↦ ?_
    have h2 : ∀ x, (d x - d x₀) * ‖y n x‖ ^ 2 = d x * ‖y n x‖ ^ 2 - d x₀ * ‖y n x‖ ^ 2 := fun x ↦
      sub_mul _ _ _
    simp_rw [h2]
    refine ⟨(hys n).sub ((summable_norm_sq _).mul_left _), ?_⟩
    rw [(hys n).tsum_sub ((summable_norm_sq _).mul_left _), tsum_mul_left, tsum_norm_sq, (hy n).2]
    have h3 := hyE n
    rw [energy] at h3
    have h4 : -‖T‖ ≤ (inner ℂ (y n) (T (y n))).re := by
      have h5 : ‖inner ℂ (y n) (T (y n))‖ ≤ ‖T‖ := by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [(hy n).2, one_mul]
        simpa [(hy n).2] using T.le_opNorm (y n)
      exact (abs_le.1 ((Complex.abs_re_le_norm _).trans h5)).1
    have h6 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  have hψS : ∀ x ∉ S, ψ x = 0 := fun x hx ↦ by
    refine tendsto_nhds_unique (hψx x) (tendsto_const_nhds.congr fun n ↦ ?_)
    by_contra h
    exact hx ((hy n).1.2 fun h' ↦ h h'.symm)
  refine ⟨ψ, tendsto_nhds_unique hlim.norm (tendsto_const_nhds.congr fun n ↦ (hy n).2.symm), hψS,
    fun x ↦ ?_⟩
  by_cases hx : x ∈ S
  · -- the components of `H y - E₀ y`
    have hTx : Tendsto (fun n ↦ T (y n) x) (hyperfilter ℕ : Filter ℕ) (𝓝 (T ψ x)) := by
      have h2 : Continuous fun z : ℓ²(X, ℂ) ↦ z x := (lp.evalCLM ℂ (fun _ : X ↦ ℂ) 2 x).continuous
      exact (h2.tendsto _).comp ((T.continuous.tendsto _).comp hlim)
    set r : ℂ := d x * ψ x + T ψ x - E₀ * ψ x with hr
    set k : ℝ := d x + (T (lp.single 2 x 1) x).re - E₀ with hk
    have h2 : ∀ t : ℂ, 0 ≤ ‖t‖ ^ 2 * k + 2 * (conj t * r).re := fun t ↦ by
      have h3 : ∀ n : ℕ, 0 ≤ 1 / ((n : ℝ) + 1) + ‖t‖ ^ 2 * k +
          2 * (conj t * (d x * y n x + T (y n) x - E₀ * y n x)).re := fun n ↦ by
        have hz : y n + t • lp.single 2 x 1 ∈ trialStates S := by
          have hsub : Function.support (y n + t • lp.single 2 x 1 : ℓ²(X, ℂ)) ⊆
              Function.support (y n) ∪ {x} := fun z hz ↦ by
            by_contra h
            rw [Set.mem_union, not_or, Set.mem_singleton_iff] at h
            refine hz ?_
            rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
              lp.single_apply_ne _ _ _ h.2, smul_zero, add_zero]
            exact Function.notMem_support.1 h.1
          exact ⟨((hy n).1.1.union (Set.finite_singleton x)).subset hsub,
            hsub.trans (Set.union_subset (hy n).1.2 (Set.singleton_subset_iff.2 hx))⟩
        have h4 := groundEnergy_mul_le hx₀ T hz
        rw [energy_add_single hT (hys n)] at h4
        have h5 : ‖y n + t • lp.single 2 x 1‖ ^ 2 = 1 + ‖t‖ ^ 2 + 2 * (conj t * y n x).re := by
          have h6 := energy_add_single (d := fun _ ↦ 1) (T := (0 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)))
            (IsSelfAdjoint.zero _) (y := y n) (by simpa using summable_norm_sq (y n)) x t
          simp only [energy, one_mul, tsum_norm_sq, (hy n).2] at h6
          simpa using h6
        rw [h5] at h4
        have h7 : (conj t * (d x * y n x + T (y n) x - E₀ * y n x)).re =
            (conj t * (d x * y n x + T (y n) x)).re - E₀ * (conj t * y n x).re := by
          rw [mul_sub, Complex.sub_re, ← Complex.re_ofReal_mul]
          congr 2
          ring
        rw [h7, hk]
        have h8 := hyE n
        change E₀ * _ ≤ _ at h4
        linarith
      have h4 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) + ‖t‖ ^ 2 * k +
          2 * (conj t * (d x * y n x + T (y n) x - E₀ * y n x)).re) (hyperfilter ℕ : Filter ℕ)
          (𝓝 (0 + ‖t‖ ^ 2 * k + 2 * (conj t * r).re)) := by
        have h5 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (hyperfilter ℕ : Filter ℕ) (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop
        refine (h5.add_const _).add (Tendsto.const_mul 2 ?_)
        refine (Complex.continuous_re.tendsto _).comp (Tendsto.const_mul _ ?_)
        exact (((hψx x).const_mul _).add hTx).sub ((hψx x).const_mul _)
      rw [zero_add] at h4
      exact ge_of_tendsto h4 (Eventually.of_forall h3)
    -- the choice `t = -s r`
    have h3 : r = 0 := by
      by_contra hr0
      have hrn : 0 < ‖r‖ ^ 2 := by
        have := norm_pos_iff.2 hr0
        positivity
      have h4 : ∀ s : ℝ, 0 < s → 2 ≤ s * k := fun s hs ↦ by
        have h5 := h2 (-((s : ℂ) * r))
        have h6 : (conj (-((s : ℂ) * r)) * r).re = -(s * ‖r‖ ^ 2) := by
          rw [map_neg, map_mul, Complex.conj_ofReal, neg_mul, Complex.neg_re, mul_assoc,
            Complex.re_ofReal_mul, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
            Complex.normSq_eq_norm_sq]
        rw [h6, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, mul_pow] at h5
        have h7 : 0 ≤ s * ‖r‖ ^ 2 * (s * k - 2) := by linarith
        have h8 := nonneg_of_mul_nonneg_right h7 (by positivity)
        linarith
      have h5 := h4 (1 / (|k| + 1)) (by positivity)
      have h6 : 1 / (|k| + 1) * k ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
        linarith [le_abs_self k]
      linarith
    rw [hr, sub_eq_zero] at h3
    exact h3
  · rw [hψS x hx, hTS ψ hψS x hx, mul_zero, mul_zero, add_zero]

/-- **The ground state exists** for a diagonal term that tends to infinity plus finitely many
weighted permutations: in every nonempty set `S` of configurations that the permutations do not
leave there is a normalized eigenstate whose eigenvalue is the least energy of the states in `S`. -/
theorem HopData.exists_act_eq_groundEnergy [Fintype K] (𝓗 : HopData X K)
    (hd : Tendsto 𝓗.diag cofinite atTop) {S : Set X} (hS : S.Nonempty)
    (hperm : ∀ k x, 𝓗.perm k x ∈ S ↔ x ∈ S) :
    ∃ ψ : ℓ²(X, ℂ), ‖ψ‖ = 1 ∧ (∀ x ∉ S, ψ x = 0) ∧
      ∀ x, 𝓗.act ψ x = 𝓗.groundEnergy S * ψ x := by
  obtain ⟨ψ, h1, h2, h3⟩ := exists_apply_eq_groundEnergy hd (isSelfAdjoint_hoppingPart 𝓗) hS
    fun y hy x hx ↦ by
      rw [hoppingPart_apply]
      refine sum_eq_zero fun k _ ↦ ?_
      have h4 : (𝓗.perm k).symm x ∉ S := fun h ↦ hx (by
        have := (hperm k ((𝓗.perm k).symm x)).2 h
        rwa [Equiv.apply_symm_apply] at this)
      rw [hy _ fun h ↦ hx ((hperm k x).1 h), hy _ h4, mul_zero, mul_zero, add_zero]
  refine ⟨ψ, h1, h2, fun x ↦ ?_⟩
  refine Eq.trans ?_ (h3 x)
  rw [hoppingPart_apply]
  rfl

end FluxTail

end LGT
