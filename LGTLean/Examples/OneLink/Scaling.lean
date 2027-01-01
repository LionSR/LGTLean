/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.LimitCoeff
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Leading homogeneous parts of rational functions of `(N, q)`

`LGT.OneLink.HasSymbol d f s g` says that `f(n, q)` is built from constants, `n` and
`1 / (n + q + j)`, has degree `d`, and has the leading part `n^d g(q / n)`, where `s` is the formal
power series of `g`. It is closed under sums and products, and

* the first difference in `n` at fixed `q` has degree `d - 1` and the symbol `(d - x d/dx) s`
  (`LGT.OneLink.HasSymbol.diff`): differences become derivatives, by algebra alone;
* `f(n, q) / n^d → g(x)` when `n → ∞`, `q / n → x ≥ 0` (`LGT.OneLink.HasSymbol.tendsto`);
* `s` converges to `g` on `|x| < 1` (`LGT.OneLink.HasSymbol.hasSum`), and `g` is a rational function
  with a power of `1 + x` as denominator (`LGT.OneLink.HasSymbol.exists_rational`).

`LGT.OneLink.Scales` is the same for functions of natural numbers that agree with such an `f` for
all large `N`. Nothing here mentions a gauge theory; it belongs in QICLean once a second use fixes
its interface.
-/

open Finset PowerSeries Filter

open scoped Nat Topology

universe u

namespace LGT.OneLink

/-- Functions `f(n, q)` built from constants, `n` and `1 / (n + q + j)`, with a degree `d` and the
leading homogeneous part `n^d g(q / n)`. The symbol `g` is recorded twice, as a function and as a
formal power series `s` in `x = q / n`. -/
inductive HasSymbol : ℤ → (ℝ → ℝ → ℝ) → ℝ⟦X⟧ → (ℝ → ℝ) → Prop
  | zero (d : ℤ) : HasSymbol d (fun _ _ ↦ 0) 0 fun _ ↦ 0
  | const (c : ℝ) : HasSymbol 0 (fun _ _ ↦ c) (C c) fun _ ↦ c
  | var : HasSymbol 1 (fun n _ ↦ n) 1 fun _ ↦ 1
  | inv (j : ℝ) : HasSymbol (-1) (fun n q ↦ (n + q + j)⁻¹) (1 + X)⁻¹ fun x ↦ (1 + x)⁻¹
  | lower {d f s g} : HasSymbol d f s g → HasSymbol (d + 1) f 0 fun _ ↦ 0
  | add {d f₁ s₁ g₁ f₂ s₂ g₂} : HasSymbol d f₁ s₁ g₁ → HasSymbol d f₂ s₂ g₂ →
      HasSymbol d (fun n q ↦ f₁ n q + f₂ n q) (s₁ + s₂) fun x ↦ g₁ x + g₂ x
  | mul {d₁ d₂ f₁ s₁ g₁ f₂ s₂ g₂} : HasSymbol d₁ f₁ s₁ g₁ → HasSymbol d₂ f₂ s₂ g₂ →
      HasSymbol (d₁ + d₂) (fun n q ↦ f₁ n q * f₂ n q) (s₁ * s₂) fun x ↦ g₁ x * g₂ x

namespace HasSymbol

variable {d : ℤ} {f : ℝ → ℝ → ℝ} {s : ℝ⟦X⟧} {g : ℝ → ℝ}

theorem congr {d' : ℤ} {f' : ℝ → ℝ → ℝ} {s' : ℝ⟦X⟧} {g' : ℝ → ℝ} (h : HasSymbol d f s g)
    (hd : d = d') (hf : ∀ n q, f n q = f' n q) (hs : s = s') (hg : ∀ x, g x = g' x) :
    HasSymbol d' f' s' g' := by
  obtain rfl : f = f' := funext₂ hf
  obtain rfl : g = g' := funext hg
  exact hd ▸ hs ▸ h

/-- A shift of `n` does not change the symbol. -/
theorem shift (h : HasSymbol d f s g) (c : ℝ) : HasSymbol d (fun n q ↦ f (n + c) q) s g := by
  induction h with
  | zero d => exact .zero d
  | const a => exact .const a
  | var =>
    exact (HasSymbol.var.add (HasSymbol.const c).lower).congr rfl
      (fun _ _ ↦ rfl) (add_zero 1) fun _ ↦ add_zero 1
  | inv j =>
    exact (HasSymbol.inv (j + c)).congr (f' := fun n q ↦ (n + c + q + j)⁻¹) rfl
      (fun n q ↦ by congr 1; ring) rfl fun _ ↦ rfl
  | lower _ ih => exact ih.lower
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂

theorem eulerD_inv : eulerD (-1) (1 + X)⁻¹ = -((1 + X)⁻¹ * (1 + X)⁻¹) := by
  have h : (1 + X : ℝ⟦X⟧) * (1 + X)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  rw [eulerD, derivative_inv', map_add, Derivation.map_one_eq_zero, derivative_X, map_neg, map_one]
  linear_combination (1 + X)⁻¹ * h

theorem eulerD_mul (a b : ℝ) (s t : ℝ⟦X⟧) :
    eulerD (a + b) (s * t) = eulerD a s * t + s * eulerD b t := by
  simp only [eulerD, Derivation.leibniz, smul_eq_mul, map_add]
  ring

/-- The first difference in `n` lowers the degree by one, and acts on the symbol as the
derivative `∂/∂n` at fixed `q`. -/
theorem diff (h : HasSymbol d f s g) : ∃ f' g', HasSymbol (d - 1) f' (eulerD d s) g' ∧
    ∃ K : ℝ, ∀ n ≥ K, ∀ q ≥ 0, f (n + 1) q - f n q = f' n q := by
  induction h with
  | zero d =>
    exact ⟨_, _, (HasSymbol.zero (d - 1)).congr rfl (fun _ _ ↦ rfl)
      (by simp [eulerD]) fun _ ↦ rfl, 0, by simp⟩
  | const a =>
    exact ⟨_, _, (HasSymbol.zero (0 - 1)).congr rfl (fun _ _ ↦ rfl)
      (by simp [eulerD]) fun _ ↦ rfl, 0, by simp⟩
  | var =>
    exact ⟨_, _, (HasSymbol.const 1).congr rfl (fun _ _ ↦ rfl)
      (by simp [eulerD]) fun _ ↦ rfl, 0, by simp⟩
  | inv j =>
    refine ⟨_, _, ((HasSymbol.const (-1)).mul ((HasSymbol.inv j).mul (HasSymbol.inv (j + 1)))).congr
      (by norm_num) (fun _ _ ↦ rfl) ?_ fun _ ↦ rfl, |j| + 1, fun n hn q hq ↦ ?_⟩
    · push_cast
      rw [eulerD_inv]
      simp
    · have := neg_abs_le j
      have h1 : n + q + j ≠ 0 := by linarith [abs_nonneg j] |> fun h : 0 < n + q + j ↦ h.ne'
      have h2 : n + q + (j + 1) ≠ 0 := by
        have : 0 < n + q + (j + 1) := by linarith [abs_nonneg j]
        exact this.ne'
      have h3 : n + 1 + q + j = n + q + (j + 1) := by ring
      dsimp only
      rw [h3]
      field_simp
      ring
  | @lower d f s g _ ih =>
    obtain ⟨f', g', hf', K, hK⟩ := ih
    exact ⟨f', _, hf'.lower.congr (by ring) (fun _ _ ↦ rfl) (by simp [eulerD]) fun _ ↦ rfl, K, hK⟩
  | @add d f₁ s₁ g₁ f₂ s₂ g₂ _ _ ih₁ ih₂ =>
    obtain ⟨f₁', g₁', h₁, K₁, hK₁⟩ := ih₁
    obtain ⟨f₂', g₂', h₂, K₂, hK₂⟩ := ih₂
    refine ⟨_, _, (h₁.add h₂).congr rfl (fun _ _ ↦ rfl) ?_ fun _ ↦ rfl, max K₁ K₂,
      fun n hn q hq ↦ ?_⟩
    · simp only [eulerD, map_add]; ring
    · rw [← hK₁ n (le_of_max_le_left hn) q hq, ← hK₂ n (le_of_max_le_right hn) q hq]; ring
  | @mul d₁ d₂ f₁ s₁ g₁ f₂ s₂ g₂ h₁ h₂ ih₁ ih₂ =>
    obtain ⟨f₁', g₁', h₁', K₁, hK₁⟩ := ih₁
    obtain ⟨f₂', g₂', h₂', K₂, hK₂⟩ := ih₂
    refine ⟨_, _, ((h₁'.mul (h₂.shift 1)).congr (by ring) (fun _ _ ↦ rfl) rfl fun _ ↦ rfl).add
      ((h₁.mul h₂').congr (by ring) (fun _ _ ↦ rfl) rfl fun _ ↦ rfl) |>.congr rfl
      (fun _ _ ↦ rfl) ?_ fun _ ↦ rfl, max K₁ K₂, fun n hn q hq ↦ ?_⟩
    · push_cast
      rw [eulerD_mul]
    · rw [← hK₁ n (le_of_max_le_left hn) q hq, ← hK₂ n (le_of_max_le_right hn) q hq]; ring

/-- The scaling limit: `f(n, q) / n^d → g(x)` when `n → ∞` and `q / n → x ≥ 0`. -/
theorem tendsto (h : HasSymbol d f s g) {ι : Type*} {l : Filter ι} {n q : ι → ℝ} {x : ℝ}
    (hx : 0 ≤ x) (hn : Tendsto n l atTop) (hq : Tendsto (fun i ↦ q i / n i) l (𝓝 x)) :
    Tendsto (fun i ↦ f (n i) (q i) / n i ^ d) l (𝓝 (g x)) := by
  have hpos : ∀ᶠ i in l, 0 < n i := hn.eventually_gt_atTop 0
  induction h with
  | zero d => simpa using tendsto_const_nhds
  | const a => simpa using tendsto_const_nhds
  | var =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpos] with i hi
    rw [zpow_one, div_self hi.ne']
  | inv j =>
    have h1 : Tendsto (fun i ↦ 1 + q i / n i + j / n i) l (𝓝 (1 + x + 0)) :=
      (tendsto_const_nhds.add hq).add (hn.const_div_atTop j)
    rw [add_zero] at h1
    refine (h1.inv₀ (by positivity)).congr' ?_
    filter_upwards [hpos] with i hi
    have : 1 + q i / n i + j / n i = (n i + q i + j) / n i := by field_simp
    rw [this, zpow_neg_one, inv_div, div_inv_eq_mul, div_eq_mul_inv, mul_comm]
  | lower _ ih =>
    have := ih.mul (tendsto_inv_atTop_zero.comp hn)
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [hpos] with i hi
    rw [zpow_add₀ hi.ne', zpow_one, Function.comp_apply]
    field_simp
  | add _ _ ih₁ ih₂ => exact (ih₁.add ih₂).congr fun i ↦ by rw [add_div]
  | mul _ _ ih₁ ih₂ =>
    refine (ih₁.mul ih₂).congr' ?_
    filter_upwards [hpos] with i hi
    rw [zpow_add₀ hi.ne', div_mul_div_comm]

theorem coeff_inv_one_add_X (m : ℕ) : coeff m ((1 + X)⁻¹ : ℝ⟦X⟧) = (-1) ^ m := by
  have : ((1 + X)⁻¹ : ℝ⟦X⟧) = mk fun m ↦ (-1 : ℝ) ^ m := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
    ext n
    cases n with
    | zero => simp
    | succ n =>
      rw [mul_add, mul_one, map_add, coeff_succ_mul_X, coeff_mk, coeff_mk, coeff_one]
      simp [pow_succ]
  rw [this, coeff_mk]

/-- For `|x| < 1` the formal symbol converges absolutely to the symbol. -/
theorem hasSum (h : HasSymbol d f s g) {x : ℝ} (hx : |x| < 1) :
    Summable (fun m ↦ ‖coeff m s * x ^ m‖) ∧ HasSum (fun m ↦ coeff m s * x ^ m) (g x) := by
  have hc (c : ℝ) : Summable (fun m ↦ ‖coeff m (C c : ℝ⟦X⟧) * x ^ m‖) ∧
      HasSum (fun m ↦ coeff m (C c : ℝ⟦X⟧) * x ^ m) c := by
    have h0 : ∀ m ≠ 0, coeff m (C c : ℝ⟦X⟧) * x ^ m = 0 := fun m hm ↦ by simp [coeff_C, hm]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_, ?_⟩
    · rw [h0 m (by simpa using hm), norm_zero]
    · simpa using hasSum_single 0 h0
  induction h with
  | zero d => simp
  | const a => exact hc a
  | var => simpa using hc 1
  | inv j =>
    have h1 (m : ℕ) : coeff m ((1 + X)⁻¹ : ℝ⟦X⟧) * x ^ m = (-x) ^ m := by
      rw [coeff_inv_one_add_X, neg_pow x]
    simp_rw [h1]
    have h2 : ‖-x‖ < 1 := by simpa using hx
    refine ⟨summable_norm_geometric_of_norm_lt_one h2, ?_⟩
    simpa using hasSum_geometric_of_norm_lt_one h2
  | lower _ _ => simp
  | add _ _ ih₁ ih₂ =>
    simp_rw [map_add, add_mul]
    refine ⟨?_, ih₁.2.add ih₂.2⟩
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_add_le _ _)
      (ih₁.1.add ih₂.1)
  | @mul _ _ f₁ s₁ g₁ f₂ s₂ g₂ _ _ ih₁ ih₂ =>
    have h1 (m : ℕ) : coeff m (s₁ * s₂) * x ^ m = ∑ p ∈ antidiagonal m,
        coeff p.1 s₁ * x ^ p.1 * (coeff p.2 s₂ * x ^ p.2) := by
      rw [coeff_mul, sum_mul]
      refine sum_congr rfl fun p hp ↦ ?_
      rw [← mem_antidiagonal.mp hp, pow_add]
      ring
    simp_rw [h1]
    have h2 := summable_norm_sum_mul_antidiagonal_of_summable_norm ih₁.1 ih₂.1
    refine ⟨h2, ?_⟩
    have h3 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ih₁.1 ih₂.1
    rw [ih₁.2.tsum_eq, ih₂.2.tsum_eq] at h3
    rw [h3]
    exact h2.of_norm.hasSum

/-- The symbol is a rational function of `x` with a power of `1 + x` as denominator. -/
theorem exists_rational (h : HasSymbol d f s g) :
    ∃ (P : Polynomial ℝ) (k : ℕ), ∀ x > -1, g x = P.eval x / (1 + x) ^ k := by
  induction h with
  | zero d => exact ⟨0, 0, by simp⟩
  | const a => exact ⟨Polynomial.C a, 0, by simp⟩
  | var => exact ⟨1, 0, by simp⟩
  | inv j => exact ⟨1, 1, by simp⟩
  | lower _ _ => exact ⟨0, 0, by simp⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨P₁, k₁, h₁⟩ := ih₁
    obtain ⟨P₂, k₂, h₂⟩ := ih₂
    refine ⟨P₁ * (1 + Polynomial.X) ^ k₂ + P₂ * (1 + Polynomial.X) ^ k₁, k₁ + k₂, fun x hx ↦ ?_⟩
    have : 1 + x ≠ 0 := by linarith |> fun h : 0 < 1 + x ↦ h.ne'
    dsimp only
    rw [h₁ x hx, h₂ x hx]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one,
      Polynomial.eval_X]
    field_simp
    ring
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨P₁, k₁, h₁⟩ := ih₁
    obtain ⟨P₂, k₂, h₂⟩ := ih₂
    refine ⟨P₁ * P₂, k₁ + k₂, fun x hx ↦ ?_⟩
    dsimp only
    rw [h₁ x hx, h₂ x hx, Polynomial.eval_mul, pow_add, div_mul_div_comm]

end HasSymbol

/-- `F(N, q)` agrees for large `N`, uniformly in `q`, with a function of degree `d` and formal
symbol `s`. -/
def Scales (d : ℤ) (F : ℕ → ℕ → ℝ) (s : ℝ⟦X⟧) : Prop :=
  ∃ f g, HasSymbol d f s g ∧ ∃ K : ℕ, ∀ N ≥ K, ∀ q, F N q = f N q

namespace Scales

variable {d d₁ d₂ : ℤ} {F F₁ F₂ : ℕ → ℕ → ℝ} {s s₁ s₂ : ℝ⟦X⟧}

theorem congr {F' : ℕ → ℕ → ℝ} (h : Scales d F s) {K : ℕ}
    (hF : ∀ N ≥ K, ∀ q, F' N q = F N q) : Scales d F' s := by
  obtain ⟨f, g, h, K', hK⟩ := h
  exact ⟨f, g, h, max K K', fun N hN q ↦ by
    rw [hF N (le_of_max_le_left hN), hK N (le_of_max_le_right hN)]⟩

theorem add (h₁ : Scales d F₁ s₁) (h₂ : Scales d F₂ s₂) :
    Scales d (fun N q ↦ F₁ N q + F₂ N q) (s₁ + s₂) := by
  obtain ⟨f₁, g₁, h₁, K₁, hK₁⟩ := h₁
  obtain ⟨f₂, g₂, h₂, K₂, hK₂⟩ := h₂
  exact ⟨_, _, h₁.add h₂, max K₁ K₂, fun N hN q ↦ by
    dsimp only
    rw [hK₁ N (le_of_max_le_left hN), hK₂ N (le_of_max_le_right hN)]⟩

theorem mul (h₁ : Scales d₁ F₁ s₁) (h₂ : Scales d₂ F₂ s₂) :
    Scales (d₁ + d₂) (fun N q ↦ F₁ N q * F₂ N q) (s₁ * s₂) := by
  obtain ⟨f₁, g₁, h₁, K₁, hK₁⟩ := h₁
  obtain ⟨f₂, g₂, h₂, K₂, hK₂⟩ := h₂
  exact ⟨_, _, h₁.mul h₂, max K₁ K₂, fun N hN q ↦ by
    dsimp only
    rw [hK₁ N (le_of_max_le_left hN), hK₂ N (le_of_max_le_right hN)]⟩

theorem const (c : ℝ) : Scales 0 (fun _ _ ↦ c) (C c) :=
  ⟨_, _, .const c, 0, fun _ _ _ ↦ rfl⟩

theorem const_mul (c : ℝ) (h : Scales d F s) : Scales d (fun N q ↦ c * F N q) (C c * s) := by
  simpa using (const c).mul h

theorem sum {ι : Type*} (t : Finset ι) {F : ι → ℕ → ℕ → ℝ} {s : ι → ℝ⟦X⟧}
    (h : ∀ i ∈ t, Scales d (F i) (s i)) :
    Scales d (fun N q ↦ ∑ i ∈ t, F i N q) (∑ i ∈ t, s i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨_, _, .zero d, 0, by simp⟩
  | insert a t ha ih =>
    simp_rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi ↦ h i (mem_insert_of_mem hi))

/-- `N / (N + q)` has degree zero and symbol `1 / (1 + x)`. -/
theorem ratio : Scales 0 (fun N q ↦ (N : ℝ) / (N + q)) (1 + X)⁻¹ := by
  have h := HasSymbol.var.mul (HasSymbol.inv 0)
  rw [one_mul] at h
  exact ⟨_, _, h, 0, fun N _ q ↦ by simp [div_eq_mul_inv]⟩

/-- The second difference in `N` lowers the degree by two, and acts on the symbol as `∂²/∂N²`
at fixed `q`. -/
theorem secondDiff (h : Scales d F s) :
    Scales (d - 2) (fun N q ↦ F (N + 1) q + F (N - 1) q - 2 * F N q)
      (eulerD (d - 1) (eulerD d s)) := by
  obtain ⟨f, g, h, K, hK⟩ := h
  obtain ⟨f', g', h', K', hK'⟩ := h.diff
  obtain ⟨f'', g'', h'', K'', hK''⟩ := (h'.shift (-1)).diff
  refine ⟨f'', g'', h''.congr (by ring) (fun _ _ ↦ rfl) (by push_cast; rfl) fun _ ↦ rfl,
    K + ⌈|K'|⌉₊ + ⌈|K''|⌉₊ + 1, fun N hN q ↦ ?_⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hq : (0 : ℝ) ≤ q := by positivity
  have h1 : K' ≤ M := (le_abs_self _).trans ((Nat.le_ceil _).trans (by exact_mod_cast (by omega)))
  have h2 : K'' ≤ ((M + 1 : ℕ) : ℝ) :=
    (le_abs_self _).trans ((Nat.le_ceil _).trans (by exact_mod_cast (by omega)))
  have e1 := hK' M h1 q hq
  have e2 := hK' (M + 1) (by linarith) q hq
  have e3 := hK'' _ h2 q hq
  dsimp only
  rw [Nat.add_sub_cancel, hK (M + 1 + 1) (by omega), hK M (by omega), hK (M + 1) (by omega), ← e3]
  push_cast
  have e4 : (M + 1 + 1 + -1 : ℝ) = M + 1 := by ring
  have e5 : (M + 1 + -1 : ℝ) = M := by ring
  rw [e4, e5, ← e1, ← e2]
  ring

/-- The scaling limit of `F(N, q)`, with its two descriptions: a rational function on `x > -1`,
and for `|x| < 1` the sum of the formal symbol. -/
theorem exists_tendsto (h : Scales d F s) : ∃ (P : Polynomial ℝ) (k : ℕ),
    (∀ x : ℝ, |x| < 1 → HasSum (fun m ↦ coeff m s * x ^ m) (P.eval x / (1 + x) ^ k)) ∧
    ∀ {ι : Type u} {l : Filter ι} {N q : ι → ℕ} {x : ℝ}, 0 ≤ x → Tendsto N l atTop →
      Tendsto (fun i ↦ (q i : ℝ) / N i) l (𝓝 x) →
      Tendsto (fun i ↦ F (N i) (q i) / (N i : ℝ) ^ d) l (𝓝 (P.eval x / (1 + x) ^ k)) := by
  obtain ⟨f, g, h, K, hK⟩ := h
  obtain ⟨P, k, hP⟩ := h.exists_rational
  refine ⟨P, k, fun x hx ↦ ?_, fun {ι l N q x} hx hN hq ↦ ?_⟩
  · rw [← hP x (abs_lt.mp hx).1]
    exact (h.hasSum hx).2
  · rw [← hP x (by linarith)]
    refine (h.tendsto hx (tendsto_natCast_atTop_atTop.comp hN) hq).congr' ?_
    filter_upwards [hN.eventually_ge_atTop K] with i hi
    rw [hK _ hi]
    rfl

end Scales

end LGT.OneLink
