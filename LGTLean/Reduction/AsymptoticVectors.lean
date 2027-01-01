/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Complex.Basic

/-!
# Families of vectors in different Hilbert spaces with a common local description

Let `H_i` be Hilbert spaces, `𝒜` a vector space of "local operators" and `v_i : 𝒜 → H_i` linear
maps, `v_i(X) = X Ω_i`, such that the scalar products `⟨v_i(X), v_i(Y)⟩` converge along a filter.
This is the situation of the ground states `Ω_i` of finite volumes that converge to a state of the
infinite volume. A family of vectors `y_i ∈ H_i` is *asymptotically local* if for every `ε > 0`
there is an `X ∈ 𝒜` with `‖y_i - v_i(X)‖ ≤ ε` eventually (`LGT.IsAsymptoticallyLocal`).

* The scalar products of two such families converge
  (`LGT.IsAsymptoticallyLocal.exists_tendsto_inner`).
* The families form a vector space that is closed under uniform limits
  (`LGT.IsAsymptoticallyLocal.of_forall_le`).
* Let `R_i` be uniformly bounded operators, and let there be for every `Y ∈ 𝒜` and `ε > 0` an
  `X ∈ 𝒜` with `‖R_i v_i(Y) - v_i(X)‖ ≤ ε` eventually. Then `R_i` preserves these families
  (`LGT.IsAsymptoticallyLocal.map`).
* The spectral projection on an isolated part of the spectrum is a uniform limit of polynomials in
  the resolvents (`LGT.norm_smoothStep_sub_le`), so it preserves them, too.

No gauge theory is mentioned; this file belongs in QICLean.
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LGT

variable {I : Type*} {l : Filter I} {H : I → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜]
  {v : ∀ i, 𝒜 →ₗ[ℂ] H i}

/-- **Asymptotically local vectors.** -/
def IsAsymptoticallyLocal (l : Filter I) (v : ∀ i, 𝒜 →ₗ[ℂ] H i) (y : ∀ i, H i) : Prop :=
  ∀ ε > 0, ∃ X : 𝒜, ∀ᶠ i in l, ‖y i - v i X‖ ≤ ε

namespace IsAsymptoticallyLocal

variable {y y' : ∀ i, H i}

theorem of_local (X : 𝒜) : IsAsymptoticallyLocal l v fun i ↦ v i X := fun ε hε ↦
  ⟨X, .of_forall fun i ↦ by rw [sub_self, norm_zero]; exact hε.le⟩

/-- A family that is eventually equal to an asymptotically local one. -/
theorem congr' (h : IsAsymptoticallyLocal l v y) (hy : ∀ᶠ i in l, y i = y' i) :
    IsAsymptoticallyLocal l v y' := fun ε hε ↦ by
  obtain ⟨X, hX⟩ := h ε hε
  exact ⟨X, (hX.and hy).mono fun i hi ↦ hi.2 ▸ hi.1⟩

theorem add (h : IsAsymptoticallyLocal l v y) (h' : IsAsymptoticallyLocal l v y') :
    IsAsymptoticallyLocal l v fun i ↦ y i + y' i := fun ε hε ↦ by
  obtain ⟨X, hX⟩ := h (ε / 2) (by positivity)
  obtain ⟨X', hX'⟩ := h' (ε / 2) (by positivity)
  refine ⟨X + X', (hX.and hX').mono fun i hi ↦ ?_⟩
  rw [map_add, add_sub_add_comm]
  exact (norm_add_le _ _).trans (by linarith [hi.1, hi.2])

theorem smul (h : IsAsymptoticallyLocal l v y) (r : ℂ) :
    IsAsymptoticallyLocal l v fun i ↦ r • y i := fun ε hε ↦ by
  obtain ⟨X, hX⟩ := h (ε / (‖r‖ + 1)) (by positivity)
  refine ⟨r • X, hX.mono fun i hi ↦ ?_⟩
  rw [map_smul, ← smul_sub, norm_smul]
  refine (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg r]

theorem sub (h : IsAsymptoticallyLocal l v y) (h' : IsAsymptoticallyLocal l v y') :
    IsAsymptoticallyLocal l v fun i ↦ y i - y' i :=
  (h.add (h'.smul (-1))).congr' (.of_forall fun i ↦ by rw [neg_one_smul, sub_eq_add_neg])

/-- Finite sums of asymptotically local families. -/
theorem sum {J : Type*} (t : Finset J) {w : J → ∀ i, H i}
    (h : ∀ j ∈ t, IsAsymptoticallyLocal l v (w j)) :
    IsAsymptoticallyLocal l v fun i ↦ ∑ j ∈ t, w j i := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using of_local (l := l) (v := v) 0
  | insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add
      (ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk))

/-- **Uniform limits** of asymptotically local families are asymptotically local. -/
theorem of_forall_le (h : ∀ ε > 0, ∃ y' : ∀ i, H i, IsAsymptoticallyLocal l v y' ∧
    ∀ᶠ i in l, ‖y i - y' i‖ ≤ ε) : IsAsymptoticallyLocal l v y := fun ε hε ↦ by
  obtain ⟨y', h1, h2⟩ := h (ε / 2) (by positivity)
  obtain ⟨X, hX⟩ := h1 (ε / 2) (by positivity)
  refine ⟨X, (h2.and hX).mono fun i hi ↦ ?_⟩
  rw [← sub_add_sub_cancel (y i) (y' i)]
  exact (norm_add_le _ _).trans (by linarith [hi.1, hi.2])

/-- **Operators that preserve the asymptotically local families**: it suffices that they preserve
the local ones. -/
theorem map (h : IsAsymptoticallyLocal l v y) {R : ∀ i, H i →L[ℂ] H i} {C : ℝ}
    (hR : ∀ᶠ i in l, ‖R i‖ ≤ C) (hv : ∀ Y, IsAsymptoticallyLocal l v fun i ↦ R i (v i Y)) :
    IsAsymptoticallyLocal l v fun i ↦ R i (y i) := of_forall_le fun ε hε ↦ by
  obtain ⟨Y, hY⟩ := h (ε / (|C| + 1)) (by positivity)
  refine ⟨_, hv Y, (hR.and hY).mono fun i hi ↦ ?_⟩
  rw [← map_sub]
  refine ((R i).le_of_opNorm_le (hi.1.trans (le_abs_self C)) _).trans ?_
  refine (mul_le_mul_of_nonneg_left hi.2 (abs_nonneg _)).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg C]

/-- An asymptotically local family is eventually bounded, if the local ones are. -/
theorem exists_norm_le (h : IsAsymptoticallyLocal l v y)
    (hv : ∀ X, ∃ C, ∀ᶠ i in l, ‖v i X‖ ≤ C) : ∃ C, 0 < C ∧ ∀ᶠ i in l, ‖y i‖ ≤ C := by
  obtain ⟨X, hX⟩ := h 1 one_pos
  obtain ⟨C, hC⟩ := hv X
  refine ⟨|C| + 1, by positivity, (hX.and hC).mono fun i hi ↦ ?_⟩
  rw [← sub_add_cancel (y i) (v i X)]
  exact (norm_add_le _ _).trans (by linarith [hi.1, hi.2, le_abs_self C])

/-- **The scalar products converge.** -/
theorem exists_tendsto_inner [l.NeBot] (h : IsAsymptoticallyLocal l v y)
    (h' : IsAsymptoticallyLocal l v y')
    (hv : ∀ X Y, ∃ z : ℂ, Tendsto (fun i ↦ ⟪v i X, v i Y⟫_ℂ) l (𝓝 z)) :
    ∃ z : ℂ, Tendsto (fun i ↦ ⟪y i, y' i⟫_ℂ) l (𝓝 z) := by
  have hb : ∀ X, ∃ C, ∀ᶠ i in l, ‖v i X‖ ≤ C := fun X ↦ by
    obtain ⟨z, hz⟩ := hv X X
    refine ⟨‖z‖ + 1 + 1, (hz.norm.eventually_le_const (lt_add_one _)).mono fun i hi ↦ ?_⟩
    rw [inner_self_eq_norm_sq_to_K, norm_pow] at hi
    have h1 : ‖(RCLike.ofReal ‖v i X‖ : ℂ)‖ = ‖v i X‖ := by simp
    rw [h1] at hi
    nlinarith [norm_nonneg (v i X), sq_nonneg (‖v i X‖ - 1)]
  obtain ⟨C, hC0, hC⟩ := h.exists_norm_le hb
  obtain ⟨C', hC0', hC'⟩ := h'.exists_norm_le hb
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩)
  obtain ⟨X, hX⟩ := h (ε / (8 * C')) (by positivity)
  obtain ⟨X', hX'⟩ := h' (ε / (8 * (C + ε / (8 * C')))) (by positivity)
  obtain ⟨z, hz⟩ := hv X X'
  have h1 : ∀ᶠ i in l, dist ⟪y i, y' i⟫_ℂ z < ε / 2 := by
    filter_upwards [hX, hX', hC, hC', Metric.tendsto_nhds.1 hz (ε / 4) (by positivity)] with
      i k1 k2 k3 k4 k5
    have k6 : ‖v i X‖ ≤ C + ε / (8 * C') := by
      rw [← sub_sub_cancel (y i) (v i X)]
      exact (norm_sub_le _ _).trans (add_le_add k3 k1)
    have k7 : ⟪y i, y' i⟫_ℂ - ⟪v i X, v i X'⟫_ℂ =
        ⟪y i - v i X, y' i⟫_ℂ + ⟪v i X, y' i - v i X'⟫_ℂ := by
      rw [inner_sub_left, inner_sub_right]
      ring
    have k8 : ‖⟪y i - v i X, y' i⟫_ℂ‖ ≤ ε / 8 := by
      refine (norm_inner_le_norm _ _).trans ((mul_le_mul k1 k4 (norm_nonneg _)
        (by positivity)).trans (le_of_eq ?_))
      field_simp
    have k9 : ‖⟪v i X, y' i - v i X'⟫_ℂ‖ ≤ ε / 8 := by
      refine (norm_inner_le_norm _ _).trans ((mul_le_mul k6 k2 (norm_nonneg _)
        (by positivity)).trans (le_of_eq ?_))
      field_simp
    have k10 : dist ⟪y i, y' i⟫_ℂ ⟪v i X, v i X'⟫_ℂ ≤ ε / 4 := by
      rw [dist_eq_norm, k7]
      exact (norm_add_le _ _).trans (by linarith)
    linarith [dist_triangle ⟪y i, y' i⟫_ℂ ⟪v i X, v i X'⟫_ℂ z]
  refine ⟨{x | dist x z < ε / 2}, h1, ?_⟩
  intro x hx x' hx'
  have h2 : dist x z < ε / 2 := hx
  have h3 : dist x' z < ε / 2 := hx'
  linarith [dist_triangle_right x x' z]

end IsAsymptoticallyLocal

/-! ### Spectral projections as limits of polynomials -/

section SmoothStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The iterated polynomials `s ↦ 3 s² - 2 s³`. -/
def smoothStep (s : E →L[ℂ] E) : ℕ → E →L[ℂ] E
  | 0 => s
  | n + 1 => (3 : ℂ) • (smoothStep s n * smoothStep s n) -
      (2 : ℂ) • (smoothStep s n * smoothStep s n * smoothStep s n)

/-- **A spectral projection as a limit of polynomials.** Let `s` preserve two subspaces, with
`‖s w‖ ≤ ‖w‖ / 4` on `W'` and `‖s w - w‖ ≤ ‖w‖ / 4` on `W`. Then the polynomials
`LGT.smoothStep s n` converge to the projection on `W` along `W'`, on the sum of the two subspaces,
like `(7/8)^n`. -/
theorem norm_smoothStep_sub_le {s : E →L[ℂ] E} {W W' : Submodule ℂ E} (hW : ∀ w ∈ W, s w ∈ W)
    (hW' : ∀ w ∈ W', s w ∈ W') (h : ∀ w ∈ W, ‖s w - w‖ ≤ 1 / 4 * ‖w‖)
    (h' : ∀ w ∈ W', ‖s w‖ ≤ 1 / 4 * ‖w‖) (n : ℕ) {w w' : E} (hw : w ∈ W) (hw' : w' ∈ W') :
    ‖smoothStep s n (w + w') - w‖ ≤ (7 / 8) ^ n * (1 / 4) * (‖w‖ + ‖w'‖) := by
  have key : ∀ n : ℕ, (∀ w ∈ W, smoothStep s n w ∈ W) ∧ (∀ w ∈ W', smoothStep s n w ∈ W') ∧
      (∀ w ∈ W, ‖smoothStep s n w - w‖ ≤ (7 / 8) ^ n * (1 / 4) * ‖w‖) ∧
      ∀ w ∈ W', ‖smoothStep s n w‖ ≤ (7 / 8) ^ n * (1 / 4) * ‖w‖ := fun n ↦ by
    induction n with
    | zero =>
      rw [pow_zero, one_mul]
      exact ⟨hW, hW', h, h'⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      set t := smoothStep s n with ht
      set e : ℝ := (7 / 8) ^ n * (1 / 4) with he
      have he0 : 0 ≤ e := by positivity
      have he1 : e ≤ 1 / 4 := by
        rw [he]
        exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
      have hstep : ∀ w, smoothStep s (n + 1) w = (3 : ℂ) • t (t w) - (2 : ℂ) • t (t (t w)) :=
        fun w ↦ rfl
      have hn3 : ‖(3 : ℂ)‖ = 3 := by norm_num
      have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
      · rw [hstep]
        exact W.sub_mem (W.smul_mem _ (h1 _ (h1 _ hw))) (W.smul_mem _ (h1 _ (h1 _ (h1 _ hw))))
      · rw [hstep]
        exact W'.sub_mem (W'.smul_mem _ (h2 _ (h2 _ hw))) (W'.smul_mem _ (h2 _ (h2 _ (h2 _ hw))))
      · -- `1 - p(t) = (1 - t)² (1 + 2 t)`
        set x := t w - w with hx
        have hxW : x ∈ W := W.sub_mem (h1 _ hw) hw
        set x' := t x - x with hx'
        have hxW' : x' ∈ W := W.sub_mem (h1 _ hxW) hxW
        have h5 : smoothStep s (n + 1) w - w = -((3 : ℂ) • x' + (2 : ℂ) • (t x' - x')) := by
          rw [hstep, hx', hx]
          simp only [map_sub]
          module
        have h6 : ‖x‖ ≤ e * ‖w‖ := h3 w hw
        have h7 : ‖x'‖ ≤ e * ‖x‖ := h3 x hxW
        have h8 : ‖t x' - x'‖ ≤ e * ‖x'‖ := h3 x' hxW'
        have h9 : ‖x'‖ ≤ e * (e * ‖w‖) := h7.trans (mul_le_mul_of_nonneg_left h6 he0)
        rw [h5, norm_neg]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, hn3, hn2]
        have h10 : e * ‖x'‖ ≤ 1 / 4 * ‖x'‖ := mul_le_mul_of_nonneg_right he1 (norm_nonneg _)
        have h11 : e * (e * ‖w‖) ≤ 1 / 4 * (e * ‖w‖) :=
          mul_le_mul_of_nonneg_right he1 (by positivity)
        rw [pow_succ]
        have h12 : (7 / 8 : ℝ) ^ n * (7 / 8) * (1 / 4) * ‖w‖ = 7 / 8 * (e * ‖w‖) := by
          rw [he]
          ring
        rw [h12]
        linarith
      · have h6 : ‖t w‖ ≤ e * ‖w‖ := h4 w hw
        have h7 : ‖t (t w)‖ ≤ e * ‖t w‖ := h4 _ (h2 _ hw)
        have h8 : ‖t (t (t w))‖ ≤ e * ‖t (t w)‖ := h4 _ (h2 _ (h2 _ hw))
        have h9 : ‖t (t w)‖ ≤ e * (e * ‖w‖) := h7.trans (mul_le_mul_of_nonneg_left h6 he0)
        rw [hstep]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, hn3, hn2]
        have h10 : e * ‖t (t w)‖ ≤ 1 / 4 * ‖t (t w)‖ :=
          mul_le_mul_of_nonneg_right he1 (norm_nonneg _)
        have h11 : e * (e * ‖w‖) ≤ 1 / 4 * (e * ‖w‖) :=
          mul_le_mul_of_nonneg_right he1 (by positivity)
        rw [pow_succ]
        have h12 : (7 / 8 : ℝ) ^ n * (7 / 8) * (1 / 4) * ‖w‖ = 7 / 8 * (e * ‖w‖) := by
          rw [he]
          ring
        rw [h12]
        linarith
  obtain ⟨-, -, h3, h4⟩ := key n
  rw [map_add, add_sub_right_comm, mul_add]
  exact (norm_add_le _ _).trans (add_le_add (h3 w hw) (h4 w' hw'))

end SmoothStep

/-- **The polynomials preserve the asymptotically local families.** -/
theorem IsAsymptoticallyLocal.smoothStep {s : ∀ i, H i →L[ℂ] H i}
    (hs : ∀ y, IsAsymptoticallyLocal l v y → IsAsymptoticallyLocal l v fun i ↦ s i (y i)) (n : ℕ) :
    ∀ y, IsAsymptoticallyLocal l v y →
      IsAsymptoticallyLocal l v fun i ↦ LGT.smoothStep (s i) n (y i) := by
  induction n with
  | zero => exact hs
  | succ n ih => exact fun y hy ↦ ((ih _ (ih _ hy)).smul 3).sub ((ih _ (ih _ (ih _ hy))).smul 2)

/-- **The projection on an isolated part of the spectrum preserves the asymptotically local
families.** Let `s_i` preserve these families, let `W_i`, `W'_i` be subspaces as in
`LGT.norm_smoothStep_sub_le`, and let `y_i = w_i + w'_i` with orthogonal `w_i ∈ W_i` and
`w'_i ∈ W'_i`. Then `w_i` is asymptotically local. -/
theorem IsAsymptoticallyLocal.of_smoothStep {s : ∀ i, H i →L[ℂ] H i}
    (hs : ∀ y, IsAsymptoticallyLocal l v y → IsAsymptoticallyLocal l v fun i ↦ s i (y i))
    {W W' : ∀ i, Submodule ℂ (H i)} (hW : ∀ᶠ i in l, (∀ w ∈ W i, s i w ∈ W i) ∧
      (∀ w ∈ W' i, s i w ∈ W' i) ∧ (∀ w ∈ W i, ‖s i w - w‖ ≤ 1 / 4 * ‖w‖) ∧
      ∀ w ∈ W' i, ‖s i w‖ ≤ 1 / 4 * ‖w‖) {w w' : ∀ i, H i} (hw : ∀ i, w i ∈ W i)
    (hw' : ∀ i, w' i ∈ W' i) {C : ℝ} (hC : ∀ᶠ i in l, ‖w i‖ + ‖w' i‖ ≤ C)
    (h : IsAsymptoticallyLocal l v fun i ↦ w i + w' i) : IsAsymptoticallyLocal l v w :=
  of_forall_le fun ε hε ↦ by
    have h1 : Tendsto (fun n : ℕ ↦ (7 / 8 : ℝ) ^ n * (1 / 4) * C) atTop (𝓝 0) := by
      have h2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 7 / 8)
        (by norm_num)).mul_const (1 / 4 : ℝ)).mul_const C
      simpa using h2
    obtain ⟨n, hn⟩ := (h1.eventually_le_const hε).exists
    refine ⟨_, smoothStep hs n _ h, (hW.and hC).mono fun i hi ↦ ?_⟩
    obtain ⟨⟨k1, k2, k3, k4⟩, k5⟩ := hi
    rw [norm_sub_rev]
    exact (norm_smoothStep_sub_le k1 k2 k3 k4 n (hw i) (hw' i)).trans
      ((mul_le_mul_of_nonneg_left k5 (by positivity)).trans hn)

end LGT

end
