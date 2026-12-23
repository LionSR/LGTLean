/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Dyson series of a generator that climbs a filtration one step at a time

Let `F 0 ≤ F 1 ≤ …` be closed subspaces of a Hilbert space, for example the vectors on which a
quantum number is at most `n`, and `B t` a time-dependent operator, defined on the union of the
`F n`, with `B t (F n) ⊆ F (n + 1)` and `‖B t x‖ ≤ c n ‖x‖` for `x ∈ F n`
(`ManyBody.Leakage.IsStep`). The Dyson terms `D₀ = x`, `D_{n+1}(t) = ∫₀ᵗ B(s) D_n(s) ds` of a
vector `x ∈ F 0` lie in `F n` and have norm at most `(∏_{j<n} c j) |t|ⁿ / n! ‖x‖`.

*What evolves.* The generator is in general unbounded and only defined on the union of the `F n`,
and the evolved vector does not stay there. The evolution is therefore described weakly
(`ManyBody.Leakage.IsWeakSolution`): a curve `ψ` with
`⟪y, ψ t⟫ = ⟪y, x⟫ + ∫₀ᵗ ⟪B†(s) y, ψ s⟫ ds` for `y` in any `F n`, where `B†` is a formal adjoint
of `B` on the union. No domain of a closure, no self-adjointness and no differentiability of `ψ`
enters. A bounded weak solution is unique, and equal to the Dyson series, as soon as the bounds
of `B†` grow slowly enough that `(∏_{j<N} c' (m + j)) |t|ᴺ / N! → 0`
(`ManyBody.Leakage.IsWeakSolution.hasSum_dysonTerm`); this holds for `c' n = o(n)`
(`ManyBody.Leakage.summable_stepBound`), in particular for `c' n = χ (n + 1)^r`, `r < 1`.

*Leakage.* The first `m + 1` Dyson terms lie in `F m`, so the part of `ψ t` outside `F m` is at
most the rest of the series:

* `ManyBody.Leakage.IsWeakSolution.norm_sub_starProjection_le_tsum` — for any constants `c n`,
  `‖ψ t - P_m ψ t‖ ≤ ‖x‖ ∑_{n>m} (∏_{j<n} c j) |t|ⁿ / n!`;
* `ManyBody.Leakage.IsWeakSolution.norm_sub_starProjection_le_pow` — if `‖B†(s) y‖ ≤ χ ‖y‖`
  uniformly, `‖ψ t - P_m ψ t‖ ≤ M (χ |t|)^{m+1} / (m+1)!`, where `M` bounds the curve.

Both hold for all times. The short-time and long-time leakage bounds of Tong, Albert, McClean,
Preskill and Su (arXiv:2110.06942, `main_quantum.tex`, lemma `lem:short_time_bound`, lines
698–787, and theorem `thm:long_time_bound`, lines 825–833) are proved there by cutting the time
into pieces short enough for the series to be geometric; a single expansion makes this
unnecessary.

This file mentions no gauge theory and belongs in QICLean.
-/

open MeasureTheory intervalIntegral Filter Topology
open scoped InnerProductSpace Nat

noncomputable section

namespace ManyBody

namespace Leakage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ### Time-dependent generators on a filtration -/

/-- The time-dependent operator `B` **climbs the filtration `F` one step at a time with rates
`c`**: it maps `F n` into `F (n + 1)`, has norm at most `c n` on `F n`, and is strongly continuous
on every `F n`. Nothing is assumed about the values of `B t` outside the union of the `F n`, so an
unbounded operator whose domain contains the union is covered, extended in any linear way. -/
structure IsStep (F : ℕ → Submodule ℂ E) (c : ℕ → ℝ) (B : ℝ → E →ₗ[ℂ] E) : Prop where
  /-- `B t` maps `F n` into `F (n + 1)`. -/
  map_mem : ∀ t n x, x ∈ F n → B t x ∈ F (n + 1)
  /-- `B t` has norm at most `c n` on `F n`. -/
  norm_le : ∀ t n x, x ∈ F n → ‖B t x‖ ≤ c n * ‖x‖
  /-- `B` is strongly continuous on `F n`. -/
  continuous : ∀ n x, x ∈ F n → Continuous fun t ↦ B t x

/-- The number `(∏_{j<n} c j) |t|ⁿ / n!`, the bound of the `n`-th Dyson term for rates `c`. -/
def stepBound (c : ℕ → ℝ) (t : ℝ) (n : ℕ) : ℝ :=
  (∏ j ∈ Finset.range n, c j) * |t| ^ n / n !

@[simp]
theorem stepBound_zero (c : ℕ → ℝ) (t : ℝ) : stepBound c t 0 = 1 := by
  simp [stepBound]

theorem stepBound_nonneg {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) (t : ℝ) (n : ℕ) :
    0 ≤ stepBound c t n :=
  div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ hc _) (by positivity)) (by positivity)

theorem stepBound_const (χ t : ℝ) (n : ℕ) : stepBound (fun _ ↦ χ) t n = (χ * |t|) ^ n / n ! := by
  simp [stepBound, mul_pow]

theorem stepBound_mono_time {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) {s t : ℝ} (h : |s| ≤ |t|) (n : ℕ) :
    stepBound c s n ≤ stepBound c t n := by
  unfold stepBound
  have := Finset.prod_nonneg fun j (_ : j ∈ Finset.range n) ↦ hc j
  gcongr

/-- An integral over `[0, t]` of a function bounded by `C |s|ⁿ / n!` is at most
`C |t|^{n+1} / (n+1)!`, for either sign of `t`. -/
theorem norm_integral_le_pow_div_factorial {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℝ → X} {C t : ℝ} {n : ℕ} (hf : ∀ s, |s| ≤ |t| → ‖f s‖ ≤ C * |s| ^ n / n !) :
    ‖∫ s in 0..t, f s‖ ≤ C * |t| ^ (n + 1) / (n + 1)! := by
  -- the case of positive times
  have key : ∀ (g : ℝ → X) (u : ℝ), 0 ≤ u → (∀ s, |s| ≤ |u| → ‖g s‖ ≤ C * |s| ^ n / n !) →
      ‖∫ s in 0..u, g s‖ ≤ C * |u| ^ (n + 1) / (n + 1)! := by
    intro g u hu hg
    have hint : IntervalIntegrable (fun s : ℝ ↦ C * s ^ n / n !) volume 0 u :=
      (by fun_prop : Continuous fun s : ℝ ↦ C * s ^ n / n !).intervalIntegrable _ _
    refine (norm_integral_le_of_norm_le hu (Eventually.of_forall fun s hs ↦ ?_) hint).trans ?_
    · have h := hg s (by rw [abs_of_pos hs.1, abs_of_nonneg hu]; exact hs.2)
      rwa [abs_of_pos hs.1] at h
    · rw [abs_of_nonneg hu, intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
        integral_pow, Nat.factorial_succ]
      apply le_of_eq
      push_cast
      field_simp
      ring
  rcases le_total 0 t with ht | ht
  · exact key f t ht hf
  · have h := key (fun s ↦ f (-s)) (-t) (neg_nonneg.2 ht)
      fun s hs ↦ by simpa using hf (-s) (by simpa using hs)
    have hneg : ∫ s in 0..-t, f (-s) = -∫ s in 0..t, f s := by
      rw [intervalIntegral.integral_comp_neg, neg_neg, neg_zero, intervalIntegral.integral_symm]
    rwa [hneg, norm_neg, abs_neg] at h

/-- The integral of a curve in a closed subspace lies in the subspace. -/
theorem integral_mem {K : Submodule ℂ E} [K.HasOrthogonalProjection] [CompleteSpace E]
    {f : ℝ → E} (hf : ∀ s, f s ∈ K) (a b : ℝ) : ∫ s in a..b, f s ∈ K := by
  by_cases hi : IntervalIntegrable f volume a b
  · rw [← Submodule.starProjection_eq_self_iff,
      ← ContinuousLinearMap.intervalIntegral_comp_comm _ hi]
    exact intervalIntegral.integral_congr fun s _ ↦
      Submodule.starProjection_eq_self_iff.2 (hf s)
  · rw [intervalIntegral.integral_undef hi]
    exact K.zero_mem

namespace IsStep

variable {F : ℕ → Submodule ℂ E} {c : ℕ → ℝ} {B : ℝ → E →ₗ[ℂ] E}

/-- A strongly continuous, locally bounded generator applied to a continuous curve in `F n` gives
a continuous curve. -/
theorem continuous_comp (hB : IsStep F c B) {n : ℕ} {f : ℝ → E} (hf : Continuous f)
    (hmem : ∀ s, f s ∈ F n) : Continuous fun s ↦ B s (f s) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  have h1 : Tendsto (fun s ↦ B s (f s - f s₀)) (𝓝 s₀) (𝓝 0) := by
    refine squeeze_zero_norm (fun s ↦ hB.norm_le s n _ ((F n).sub_mem (hmem s) (hmem s₀))) ?_
    have : Tendsto (fun s ↦ c n * ‖f s - f s₀‖) (𝓝 s₀) (𝓝 (c n * ‖f s₀ - f s₀‖)) :=
      (by fun_prop : Continuous fun s ↦ c n * ‖f s - f s₀‖).tendsto s₀
    simpa using this
  have h2 := (hB.continuous n _ (hmem s₀)).tendsto s₀
  have h := h1.add h2
  simp only [map_sub, sub_add_cancel, zero_add] at h
  exact h

/-- The filtration may be started later. -/
theorem shift (hB : IsStep F c B) (k : ℕ) :
    IsStep (fun n ↦ F (k + n)) (fun n ↦ c (k + n)) B where
  map_mem t n x hx := hB.map_mem t (k + n) x hx
  norm_le t n x hx := hB.norm_le t (k + n) x hx
  continuous n x hx := hB.continuous (k + n) x hx

end IsStep

/-! ### The Dyson terms -/

/-- The terms of the Dyson series of the vector `x` under the generator `B`:
`D₀(t) = x` and `D_{n+1}(t) = ∫₀ᵗ B(s) D_n(s) ds`. -/
def dysonTerm (B : ℝ → E →ₗ[ℂ] E) (x : E) : ℕ → ℝ → E
  | 0, _ => x
  | n + 1, t => ∫ s in 0..t, B s (dysonTerm B x n s)

@[simp]
theorem dysonTerm_zero (B : ℝ → E →ₗ[ℂ] E) (x : E) (t : ℝ) : dysonTerm B x 0 t = x := rfl

theorem dysonTerm_succ (B : ℝ → E →ₗ[ℂ] E) (x : E) (n : ℕ) (t : ℝ) :
    dysonTerm B x (n + 1) t = ∫ s in 0..t, B s (dysonTerm B x n s) := rfl

section Dyson

variable [CompleteSpace E] {F : ℕ → Submodule ℂ E} [∀ n, (F n).HasOrthogonalProjection]
  {c : ℕ → ℝ} {B : ℝ → E →ₗ[ℂ] E}

theorem IsStep.dysonTerm_mem_and_continuous (hB : IsStep F c B) {x : E} (hx : x ∈ F 0) (n : ℕ) :
    (∀ t, dysonTerm B x n t ∈ F n) ∧ Continuous (dysonTerm B x n) := by
  induction n with
  | zero => exact ⟨fun _ ↦ hx, continuous_const⟩
  | succ n ih =>
    have hcont := hB.continuous_comp ih.2 ih.1
    exact ⟨fun t ↦ integral_mem (fun s ↦ hB.map_mem s n _ (ih.1 s)) 0 t,
      continuous_primitive (fun a b ↦ hcont.intervalIntegrable a b) 0⟩

/-- The `n`-th Dyson term of a vector of `F 0` lies in `F n`. -/
theorem IsStep.dysonTerm_mem (hB : IsStep F c B) {x : E} (hx : x ∈ F 0) (n : ℕ) (t : ℝ) :
    dysonTerm B x n t ∈ F n :=
  (hB.dysonTerm_mem_and_continuous hx n).1 t

theorem IsStep.continuous_dysonTerm (hB : IsStep F c B) {x : E} (hx : x ∈ F 0) (n : ℕ) :
    Continuous (dysonTerm B x n) :=
  (hB.dysonTerm_mem_and_continuous hx n).2

theorem IsStep.continuous_apply_dysonTerm (hB : IsStep F c B) {x : E} (hx : x ∈ F 0) (n : ℕ) :
    Continuous fun s ↦ B s (dysonTerm B x n s) :=
  hB.continuous_comp (hB.continuous_dysonTerm hx n) (hB.dysonTerm_mem hx n)

/-- **The `n`-th Dyson term is at most `(∏_{j<n} c j) |t|ⁿ / n! ‖x‖`.** -/
theorem IsStep.norm_dysonTerm_le (hB : IsStep F c B) (hc : ∀ n, 0 ≤ c n) {x : E} (hx : x ∈ F 0)
    (n : ℕ) (t : ℝ) : ‖dysonTerm B x n t‖ ≤ stepBound c t n * ‖x‖ := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [dysonTerm_succ]
    refine (norm_integral_le_pow_div_factorial (n := n)
      (C := (∏ j ∈ Finset.range (n + 1), c j) * ‖x‖) fun s _ ↦ ?_).trans (le_of_eq ?_)
    · refine (hB.norm_le s n _ (hB.dysonTerm_mem hx n s)).trans
        ((mul_le_mul_of_nonneg_left (ih s) (hc n)).trans (le_of_eq ?_))
      rw [stepBound, Finset.prod_range_succ]
      ring
    · rw [stepBound]
      ring

end Dyson

/-! ### Weak solutions -/

/-- The curve `ψ` is a **weak solution** with initial vector `x` for the generator whose formal
adjoint is `Bd`, tested on the union of the `F n`:
`⟪y, ψ t⟫ = ⟪y, x⟫ + ∫₀ᵗ ⟪Bd(s) y, ψ s⟫ ds`. The curve need not stay in the domain of the generator,
and is not assumed differentiable. -/
structure IsWeakSolution (F : ℕ → Submodule ℂ E) (Bd : ℝ → E → E) (x : E) (ψ : ℝ → E) : Prop where
  /-- The integrand is integrable. -/
  integrable : ∀ n y, y ∈ F n → ∀ t,
    IntervalIntegrable (fun s ↦ ⟪Bd s y, ψ s⟫_ℂ) volume 0 t
  /-- The integral equation, tested on `y`. -/
  inner_eq : ∀ n y, y ∈ F n → ∀ t, ⟪y, ψ t⟫_ℂ = ⟪y, x⟫_ℂ + ∫ s in 0..t, ⟪Bd s y, ψ s⟫_ℂ

/-- `Bd` is a formal adjoint of `B` on the union of the `F n`. -/
def IsFormalAdjoint (F : ℕ → Submodule ℂ E) (B : ℝ → E →ₗ[ℂ] E) (Bd : ℝ → E → E) : Prop :=
  ∀ t m n y x, y ∈ F m → x ∈ F n → ⟪Bd t y, x⟫_ℂ = ⟪y, B t x⟫_ℂ

/-- The distance of a vector from a subspace is at most its distance from any vector of it. -/
theorem norm_sub_starProjection_le_of_mem {K : Submodule ℂ E} [K.HasOrthogonalProjection]
    {w : E} (hw : w ∈ K) (v : E) : ‖v - K.starProjection v‖ ≤ ‖v - w‖ := by
  rw [Submodule.starProjection_minimal]
  exact ciInf_le (f := fun w : K ↦ ‖v - w‖) ⟨0, by rintro _ ⟨w, rfl⟩; positivity⟩ ⟨w, hw⟩

/-- A vector whose inner products with a dense union of subspaces are at most `C ‖y‖` has norm at
most `C`. -/
theorem norm_le_of_forall_inner_le {F : ℕ → Submodule ℂ E}
    (hdense : (⨆ n, F n).topologicalClosure = ⊤) (hmono : Monotone F) {z : E} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ n y, y ∈ F n → ‖⟪y, z⟫_ℂ‖ ≤ C * ‖y‖) : ‖z‖ ≤ C := by
  have hall : ∀ y : E, ‖⟪y, z⟫_ℂ‖ ≤ C * ‖y‖ := by
    intro y
    have hy : y ∈ closure ((⨆ n, F n : Submodule ℂ E) : Set E) := by
      rw [← Submodule.topologicalClosure_coe, hdense]
      trivial
    refine closure_minimal (t := {y : E | ‖⟪y, z⟫_ℂ‖ ≤ C * ‖y‖}) (fun w hw ↦ ?_)
      (isClosed_le (by fun_prop) (by fun_prop)) hy
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed F hmono.directed_le).1 hw
    exact h n w hn
  by_cases hz : z = 0
  · simpa [hz] using hC
  · have h1 := hall z
    rw [inner_self_eq_norm_sq_to_K] at h1
    have hpos : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h2 : ‖z‖ * ‖z‖ ≤ C * ‖z‖ := by simpa [pow_two] using h1
    exact le_of_mul_le_mul_right h2 hpos

namespace IsWeakSolution

variable {F : ℕ → Submodule ℂ E} {c c' : ℕ → ℝ} {B : ℝ → E →ₗ[ℂ] E} {Bd : ℝ → E → E} {x : E}
  {ψ : ℝ → E}

/-- The sum of the first `N` Dyson terms. -/
theorem sum_dysonTerm_mem [CompleteSpace E] [∀ n, (F n).HasOrthogonalProjection]
    (hmono : Monotone F) (hB : IsStep F c B) (hx : x ∈ F 0) (m : ℕ) (t : ℝ) :
    ∑ n ∈ Finset.range (m + 1), dysonTerm B x n t ∈ F m :=
  (F m).sum_mem fun n hn ↦
    hmono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)) (hB.dysonTerm_mem hx n t)

/-- The recursion of the Dyson terms, tested on a vector of `F m`. -/
theorem inner_dysonTerm_succ [CompleteSpace E] [∀ n, (F n).HasOrthogonalProjection]
    (hB : IsStep F c B) (hx : x ∈ F 0) (hadj : IsFormalAdjoint F B Bd) {m : ℕ} {y : E}
    (hy : y ∈ F m) (n : ℕ) (t : ℝ) :
    ⟪y, dysonTerm B x (n + 1) t⟫_ℂ = ∫ s in 0..t, ⟪Bd s y, dysonTerm B x n s⟫_ℂ := by
  rw [dysonTerm_succ]
  have h1 := (innerSL ℂ y).intervalIntegral_comp_comm
    ((hB.continuous_apply_dysonTerm hx n).intervalIntegrable (μ := volume) 0 t)
  simp only [innerSL_apply_apply] at h1
  rw [← h1]
  exact intervalIntegral.integral_congr fun s _ ↦
    (hadj s m n y _ hy (hB.dysonTerm_mem hx n s)).symm

/-- **The remainder of the Dyson series, tested on `F m`.** After `N` terms it is at most
`M (∏_{j<N} c' (m + j)) |t|ᴺ / N!`, where `M` bounds the curve and `c'` the formal adjoint of the
generator: `N` applications of the adjoint are moved to the test vector. -/
theorem norm_inner_sub_sum_le [CompleteSpace E] [∀ n, (F n).HasOrthogonalProjection]
    (h : IsWeakSolution F Bd x ψ) (hB : IsStep F c B) (hx : x ∈ F 0)
    (hadj : IsFormalAdjoint F B Bd) (hc' : ∀ n, 0 ≤ c' n)
    (hBd : ∀ s n y, y ∈ F n → Bd s y ∈ F (n + 1) ∧ ‖Bd s y‖ ≤ c' n * ‖y‖)
    {M T : ℝ} (hM : ∀ s, |s| ≤ T → ‖ψ s‖ ≤ M) (N : ℕ) :
    ∀ (m : ℕ) (y : E), y ∈ F m → ∀ t, |t| ≤ T →
      ‖⟪y, ψ t - ∑ n ∈ Finset.range N, dysonTerm B x n t⟫_ℂ‖ ≤
        M * stepBound (fun j ↦ c' (m + j)) t N * ‖y‖ := by
  induction N with
  | zero =>
    intro m y _ t ht
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, stepBound_zero, mul_one]
    calc ‖⟪y, ψ t⟫_ℂ‖ ≤ ‖y‖ * ‖ψ t‖ := norm_inner_le_norm _ _
      _ ≤ ‖y‖ * M := by gcongr; exact hM t ht
      _ = M * ‖y‖ := mul_comm _ _
  | succ N ih =>
    intro m y hy t ht
    -- the equation satisfied by the remainder
    have hint : ∀ n, IntervalIntegrable (fun s ↦ ⟪Bd s y, dysonTerm B x n s⟫_ℂ) volume 0 t := by
      intro n
      simp_rw [hadj _ m n y _ hy (hB.dysonTerm_mem hx n _)]
      exact (continuous_const.inner (hB.continuous_apply_dysonTerm hx n)).intervalIntegrable _ _
    have heq : ⟪y, ψ t - ∑ n ∈ Finset.range (N + 1), dysonTerm B x n t⟫_ℂ =
        ∫ s in 0..t, ⟪Bd s y, ψ s - ∑ n ∈ Finset.range N, dysonTerm B x n s⟫_ℂ := by
      have hterm : ∀ n, ⟪y, dysonTerm B x (n + 1) t⟫_ℂ =
          ∫ s in 0..t, ⟪Bd s y, dysonTerm B x n s⟫_ℂ := fun n ↦
        inner_dysonTerm_succ hB hx hadj hy n t
      rw [inner_sub_right, h.inner_eq m y hy t, Finset.sum_range_succ', inner_add_right,
        dysonTerm_zero, inner_sum]
      simp_rw [inner_sub_right, inner_sum, hterm]
      have hsum : IntervalIntegrable
          (fun s ↦ ∑ n ∈ Finset.range N, ⟪Bd s y, dysonTerm B x n s⟫_ℂ) volume 0 t := by
        have := IntervalIntegrable.sum (Finset.range N) fun n _ ↦ hint n
        simpa only [Finset.sum_fn] using this
      rw [intervalIntegral.integral_sub (h.integrable m y hy t) hsum,
        intervalIntegral.integral_finsetSum fun n _ ↦ hint n]
      ring
    rw [heq]
    refine (norm_integral_le_pow_div_factorial (n := N)
      (C := M * (∏ j ∈ Finset.range (N + 1), c' (m + j)) * ‖y‖) fun s hs ↦ ?_).trans
        (le_of_eq ?_)
    · obtain ⟨hmem, hnorm⟩ := hBd s m y hy
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t ht)
      have h0 := stepBound_nonneg (c := fun j ↦ c' (m + 1 + j)) (fun _ ↦ hc' _) s N
      refine (ih (m + 1) _ hmem s (hs.trans ht)).trans
        ((mul_le_mul_of_nonneg_left hnorm (mul_nonneg hM0 h0)).trans (le_of_eq ?_))
      rw [stepBound, Finset.prod_range_succ']
      simp only [add_zero, add_assoc, add_comm 1]
      ring
    · rw [stepBound]
      ring

/-- **A bounded weak solution is the sum of its Dyson series**, provided the series of the bounds
converges and the bounds of the formal adjoint, started at any level `m`, tend to zero. -/
theorem hasSum_dysonTerm [CompleteSpace E] [∀ n, (F n).HasOrthogonalProjection]
    (h : IsWeakSolution F Bd x ψ) (hmono : Monotone F)
    (hdense : (⨆ n, F n).topologicalClosure = ⊤) (hB : IsStep F c B) (hc : ∀ n, 0 ≤ c n)
    (hx : x ∈ F 0) (hadj : IsFormalAdjoint F B Bd) (hc' : ∀ n, 0 ≤ c' n)
    (hBd : ∀ s n y, y ∈ F n → Bd s y ∈ F (n + 1) ∧ ‖Bd s y‖ ≤ c' n * ‖y‖)
    {M t : ℝ} (hM : ∀ s, |s| ≤ |t| → ‖ψ s‖ ≤ M) (hsum : Summable (stepBound c t))
    (hlim : ∀ m, Tendsto (stepBound (fun j ↦ c' (m + j)) t) atTop (𝓝 0)) :
    HasSum (fun n ↦ dysonTerm B x n t) (ψ t) := by
  have hs : Summable fun n ↦ dysonTerm B x n t :=
    Summable.of_norm_bounded (hsum.mul_right ‖x‖) fun n ↦ hB.norm_dysonTerm_le hc hx n t
  have hz : ψ t - ∑' n, dysonTerm B x n t = 0 := by
    rw [← norm_le_zero_iff]
    refine norm_le_of_forall_inner_le hdense hmono le_rfl fun m y hy ↦ ?_
    have h1 : Tendsto (fun N ↦ ‖⟪y, ψ t - ∑ n ∈ Finset.range N, dysonTerm B x n t⟫_ℂ‖) atTop
        (𝓝 ‖⟪y, ψ t - ∑' n, dysonTerm B x n t⟫_ℂ‖) :=
      (tendsto_const_nhds.inner (tendsto_const_nhds.sub hs.hasSum.tendsto_sum_nat)).norm
    have h2 : Tendsto (fun N ↦ M * stepBound (fun j ↦ c' (m + j)) t N * ‖y‖) atTop
        (𝓝 (M * 0 * ‖y‖)) := ((hlim m).const_mul M).mul_const _
    rw [mul_zero] at h2
    exact le_of_tendsto_of_tendsto' h1 h2 fun N ↦
      h.norm_inner_sub_sum_le hB hx hadj hc' hBd hM N m y hy t le_rfl
  rw [sub_eq_zero.1 hz]
  exact hs.hasSum

/-- **Leakage out of a filtration, for any rates.** A bounded weak solution that starts in `F 0`
has distance at most `‖x‖ ∑_{n > m} (∏_{j<n} c j) |t|ⁿ / n!` from `F m` at time `t`. The rates of
the generator may differ from those of its formal adjoint; those of the adjoint enter only through
the uniqueness of the solution. -/
theorem norm_sub_starProjection_le_tsum [CompleteSpace E] [∀ n, (F n).HasOrthogonalProjection]
    (h : IsWeakSolution F Bd x ψ) (hmono : Monotone F)
    (hdense : (⨆ n, F n).topologicalClosure = ⊤) (hB : IsStep F c B) (hc : ∀ n, 0 ≤ c n)
    (hx : x ∈ F 0) (hadj : IsFormalAdjoint F B Bd) (hc' : ∀ n, 0 ≤ c' n)
    (hBd : ∀ s n y, y ∈ F n → Bd s y ∈ F (n + 1) ∧ ‖Bd s y‖ ≤ c' n * ‖y‖)
    {M t : ℝ} (hM : ∀ s, |s| ≤ |t| → ‖ψ s‖ ≤ M) (hsum : Summable (stepBound c t))
    (hlim : ∀ m, Tendsto (stepBound (fun j ↦ c' (m + j)) t) atTop (𝓝 0)) (m : ℕ) :
    ‖ψ t - (F m).starProjection (ψ t)‖ ≤ (∑' n, stepBound c t (n + (m + 1))) * ‖x‖ := by
  have hψ := h.hasSum_dysonTerm hmono hdense hB hc hx hadj hc' hBd hM hsum hlim
  have hrest : HasSum (fun n ↦ dysonTerm B x (n + (m + 1)) t)
      (ψ t - ∑ n ∈ Finset.range (m + 1), dysonTerm B x n t) :=
    (hasSum_nat_add_iff' (m + 1)).2 hψ
  have hb := (summable_nat_add_iff (m + 1)).2 hsum
  refine (norm_sub_starProjection_le_of_mem
    (sum_dysonTerm_mem hmono hB hx m t) _).trans ?_
  rw [← hrest.tsum_eq, ← tsum_mul_right]
  exact tsum_of_norm_bounded (hb.mul_right ‖x‖).hasSum fun n ↦ hB.norm_dysonTerm_le hc hx _ t

/-- **Leakage out of a filtration for a uniformly bounded generator.** If the formal adjoint of
the generator has norm at most `χ` on the whole union, a weak solution bounded by `M` that starts
in `F 0` has distance at most `M (χ |t|)^{m+1} / (m+1)!` from `F m` at time `t`. Leaving `F m` takes
`m + 1` steps, and the remainder of the Dyson series after its first `m + 1` terms is one term. -/
theorem norm_sub_starProjection_le_pow [CompleteSpace E] [∀ n, (F n).HasOrthogonalProjection]
    (h : IsWeakSolution F Bd x ψ) (hmono : Monotone F)
    (hdense : (⨆ n, F n).topologicalClosure = ⊤) (hB : IsStep F c B)
    (hx : x ∈ F 0) (hadj : IsFormalAdjoint F B Bd) {χ : ℝ} (hχ : 0 ≤ χ)
    (hBd : ∀ s n y, y ∈ F n → Bd s y ∈ F (n + 1) ∧ ‖Bd s y‖ ≤ χ * ‖y‖)
    {M t : ℝ} (hM : ∀ s, |s| ≤ |t| → ‖ψ s‖ ≤ M) (m : ℕ) :
    ‖ψ t - (F m).starProjection (ψ t)‖ ≤ M * ((χ * |t|) ^ (m + 1) / (m + 1)!) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM t le_rfl)
  refine (norm_sub_starProjection_le_of_mem (sum_dysonTerm_mem hmono hB hx m t) _).trans ?_
  refine norm_le_of_forall_inner_le hdense hmono (by positivity) fun n y hy ↦ ?_
  have := h.norm_inner_sub_sum_le (c' := fun _ ↦ χ) hB hx hadj (fun _ ↦ hχ) hBd hM (m + 1) n y hy
    t le_rfl
  rwa [stepBound_const] at this

/-- The difference of two weak solutions for the same generator is a weak solution. -/
theorem sub {Bd : ℝ → E → E} {x x' : E} {ψ ψ' : ℝ → E} (h : IsWeakSolution F Bd x ψ)
    (h' : IsWeakSolution F Bd x' ψ') : IsWeakSolution F Bd (x - x') fun t ↦ ψ t - ψ' t where
  integrable n y hy t := by
    simp_rw [inner_sub_right]
    exact (h.integrable n y hy t).sub (h'.integrable n y hy t)
  inner_eq n y hy t := by
    simp_rw [inner_sub_right]
    rw [intervalIntegral.integral_sub (h.integrable n y hy t) (h'.integrable n y hy t),
      h.inner_eq n y hy t, h'.inner_eq n y hy t]
    ring

/-- **Uniqueness of bounded weak solutions**, for any initial vector of the Hilbert space. -/
theorem unique [CompleteSpace E] [∀ n, (F n).HasOrthogonalProjection] {ψ' : ℝ → E}
    (h : IsWeakSolution F Bd x ψ) (h' : IsWeakSolution F Bd x ψ') (hmono : Monotone F)
    (hdense : (⨆ n, F n).topologicalClosure = ⊤) (hB : IsStep F c B)
    (hadj : IsFormalAdjoint F B Bd) (hc' : ∀ n, 0 ≤ c' n)
    (hBd : ∀ s n y, y ∈ F n → Bd s y ∈ F (n + 1) ∧ ‖Bd s y‖ ≤ c' n * ‖y‖)
    {M M' t : ℝ} (hM : ∀ s, |s| ≤ |t| → ‖ψ s‖ ≤ M) (hM' : ∀ s, |s| ≤ |t| → ‖ψ' s‖ ≤ M')
    (hlim : ∀ m, Tendsto (stepBound (fun j ↦ c' (m + j)) t) atTop (𝓝 0)) :
    ψ t = ψ' t := by
  have hd := h.sub h'
  rw [sub_self] at hd
  have hzero : ∀ n s, dysonTerm B (0 : E) n s = 0 := by
    intro n
    induction n with
    | zero => exact fun _ ↦ rfl
    | succ n ih => intro s; simp [dysonTerm_succ, ih]
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine norm_le_of_forall_inner_le hdense hmono le_rfl fun m y hy ↦ ?_
  have h2 : Tendsto (fun N ↦ (M + M') * stepBound (fun j ↦ c' (m + j)) t N * ‖y‖) atTop
      (𝓝 ((M + M') * 0 * ‖y‖)) := ((hlim m).const_mul _).mul_const _
  rw [mul_zero] at h2
  refine ge_of_tendsto' h2 fun N ↦ ?_
  have := hd.norm_inner_sub_sum_le hB (F 0).zero_mem hadj hc' hBd (M := M + M')
    (fun s hs ↦ (norm_sub_le _ _).trans (add_le_add (hM s hs) (hM' s hs))) N m y hy t le_rfl
  simpa [hzero] using this

end IsWeakSolution

/-! ### Sublinear rates -/

/-- **Rates that grow more slowly than linearly give an entire Dyson series**: if
`c n / (n + 1) → 0`, the bounds `(∏_{j<n} c (m + j)) |t|ⁿ / n!` are summable for all `m` and `t`. -/
theorem summable_stepBound {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (hlim : Tendsto (fun n : ℕ ↦ c n / (n + 1)) atTop (𝓝 0)) (m : ℕ) (t : ℝ) :
    Summable (stepBound (fun j ↦ c (m + j)) t) := by
  have hratio : Tendsto (fun n : ℕ ↦ c (m + n) * |t| / (n + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ c (m + n) / ((m + n : ℕ) + 1)) atTop (𝓝 0) := by
      have := (tendsto_add_atTop_iff_nat (f := fun n : ℕ ↦ c n / (n + 1)) m).2 hlim
      simpa only [add_comm m] using this
    have h2 : Tendsto (fun n : ℕ ↦ c (m + n) / ((m + n : ℕ) + 1) * ((m + 1) * |t|)) atTop
        (𝓝 0) := by
      simpa using h1.mul_const ((m + 1) * |t|)
    refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) h2
    · have := hc (m + n); positivity
    · have h3 := hc (m + n)
      have h4 : ((m : ℝ) + n + 1) ≤ (m + 1) * (n + 1) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n,
          mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) n)]
      push_cast
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc c (m + n) * |t| * (m + n + 1) ≤ c (m + n) * |t| * ((m + 1) * (n + 1)) := by gcongr
        _ = c (m + n) * ((m + 1) * |t|) * (n + 1) := by ring
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  filter_upwards [hratio.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num)] with n hn
  have h0 := stepBound_nonneg (c := fun j ↦ c (m + j)) (fun _ ↦ hc _) t n
  have h1 := stepBound_nonneg (c := fun j ↦ c (m + j)) (fun _ ↦ hc _) t (n + 1)
  rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg h1]
  have : stepBound (fun j ↦ c (m + j)) t (n + 1) =
      c (m + n) * |t| / (n + 1) * stepBound (fun j ↦ c (m + j)) t n := by
    simp only [stepBound, Finset.prod_range_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  rw [this]
  exact mul_le_mul_of_nonneg_right hn h0

end Leakage

end ManyBody

end
