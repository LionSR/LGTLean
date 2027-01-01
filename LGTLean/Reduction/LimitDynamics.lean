/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ImplicitEuler
import LGTLean.Reduction.LocalLimits

/-!
# Resolvents and dynamics in varying Hilbert spaces

Suppose that the norms of the local test vectors converge, and that
each resolvent at a nonzero imaginary parameter preserves local convergence.
Then the unitary groups also preserve it, including along converging time
sequences.

The proof smooths the initial vectors twice by the resolvent and applies
the implicit Euler estimate. The two derivatives of the smoothed vectors
have bounded norm along the limit. No uniform bound on the Hamiltonians
is needed.
-/

open Filter Topology ManyBody

noncomputable section

namespace LGT.TendstoLocally

variable {I : Type*} {l : Filter I} {H : I → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜]
  {v : ∀ i, 𝒜 →ₗ[ℂ] H i} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {u : 𝒜 →ₗ[ℂ] K} {y : ∀ i, H i} {x : K}

/-- Uniform approximation by converging families. -/
theorem of_approx (h : ∀ ε > 0, ∃ (y' : ∀ i, H i) (x' : K),
    TendstoLocally l v u y' x' ∧ ‖x - x'‖ ≤ ε ∧ ∀ᶠ i in l, ‖y i - y' i‖ ≤ ε) :
    TendstoLocally l v u y x := by
  intro ε hε
  obtain ⟨y', x', h', hx, hy⟩ := h (ε / 2) (by positivity)
  obtain ⟨X, hX, hY⟩ := h' (ε / 2) (by positivity)
  refine ⟨X, ?_, ?_⟩
  · rw [← sub_add_sub_cancel _ x']
    exact (norm_add_le _ _).trans (by linarith)
  · filter_upwards [hy, hY] with i hi hi'
    rw [← sub_add_sub_cancel _ (y' i)]
    exact (norm_add_le _ _).trans (by linarith)

variable [∀ i, CompleteSpace (H i)] [CompleteSpace K]
  {U : ∀ i, UnitaryFlow (H i)} {V : UnitaryFlow K}
  (hu : ∀ X, Tendsto (fun i ↦ ‖v i X‖) l (𝓝 ‖u X‖))
  (hr : ∀ (r : ℝ) (hr : r ≠ 0) {y : ∀ i, H i} {x : K}, TendstoLocally l v u y x →
    TendstoLocally l v u (fun i ↦ (U i).isSelfAdjoint_generator.resolventI hr (y i))
      (V.isSelfAdjoint_generator.resolventI hr x))

include hr in
private theorem step {s : ℝ} (hs : s ≠ 0) (h : TendstoLocally l v u y x) (n : ℕ) :
    TendstoLocally l v u (fun i ↦ ((U i).implicitStep hs)^[n] (y i))
      ((V.implicitStep hs)^[n] x) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact (hr _ (neg_ne_zero.mpr (inv_ne_zero hs)) ih).smul _

include hu hr

private theorem of_smooth {z w : ∀ i, H i} {a b : K}
    (h : TendstoLocally l v u y x) (hw : TendstoLocally l v u w b)
    (hy : ∀ i, (y i, z i) ∈ (U i).generatorGraph)
    (hz : ∀ i, (z i, w i) ∈ (U i).generatorGraph)
    (hx : (x, a) ∈ V.generatorGraph) (ha : (a, b) ∈ V.generatorGraph) (t : ℝ) :
    TendstoLocally l v u (fun i ↦ U i t (y i)) (V t x) := by
  by_cases ht : t = 0
  · simp only [ht, UnitaryFlow.map_zero]
    exact h
  apply of_approx
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (t ^ 2 * (‖b‖ + 1) / ε)
  have hn' : 0 < n := Nat.cast_pos (α := ℝ) |>.mp (lt_of_le_of_lt (by positivity) hn)
  have he : t ^ 2 * (‖b‖ + 1) / n ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hn
    linarith
  refine ⟨_, _, step hr (div_ne_zero ht (Nat.cast_ne_zero.mpr hn'.ne')) h n, ?_, ?_⟩
  · rw [norm_sub_rev]
    exact (UnitaryFlow.norm_implicitEuler_sub_le ht hn' hx ha).trans
      ((by gcongr; linarith : t ^ 2 * ‖b‖ / n ≤ t ^ 2 * (‖b‖ + 1) / n).trans he)
  · filter_upwards [(hw.tendsto_norm hu).eventually_le_const (lt_add_one ‖b‖)] with i hi
    rw [norm_sub_rev]
    exact (UnitaryFlow.norm_implicitEuler_sub_le ht hn' (hy i) (hz i)).trans
      ((by gcongr : t ^ 2 * ‖w i‖ / n ≤ t ^ 2 * (‖b‖ + 1) / n).trans he)

omit hr hu [∀ i, CompleteSpace (H i)] [CompleteSpace K] in
private theorem of_small_difference {y' : ∀ i, H i} (h : TendstoLocally l v u y x)
    (he : Tendsto (fun i ↦ ‖y' i - y i‖) l (𝓝 0)) : TendstoLocally l v u y' x :=
  of_approx fun ε hε ↦ ⟨y, x, h, by simpa using hε.le, he.eventually_le_const hε⟩

private theorem remove_resolvent (h : TendstoLocally l v u y x) {s : I → ℝ} {t : ℝ}
    (hs : ∀ (r : ℝ) (hr : r ≠ 0),
      TendstoLocally l v u (fun i ↦ U i (s i) ((U i).isSelfAdjoint_generator.resolventI hr (y i)))
        (V t (V.isSelfAdjoint_generator.resolventI hr x))) :
    TendstoLocally l v u (fun i ↦ U i (s i) (y i)) (V t x) := by
  apply of_approx
  intro ε hε
  have hm : ∀ n : ℕ, (n + 1 : ℝ) ≠ 0 := fun n ↦ by positivity
  have hlim : Tendsto (fun n : ℕ ↦ |(n + 1 : ℝ)|) atTop atTop :=
    tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp
    (V.isSelfAdjoint_generator.tendsto_smul_resolventI hm hlim x) ε hε).exists
  rw [dist_comm, dist_eq_norm] at hn
  let c := (((n + 1 : ℝ) : ℂ) * Complex.I)
  refine ⟨_, _, (hs _ (hm n)).smul c, ?_, ?_⟩
  · rw [← map_smul, ← map_sub, (V t).norm_map]
    exact hn.le
  · filter_upwards [((h.sub ((hr _ (hm n) h).smul c)).tendsto_norm hu).eventually_le_const hn]
      with i hi
    rw [← map_smul, ← map_sub, (U i _).norm_map]
    exact hi

omit hr hu in
private theorem twice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (W : UnitaryFlow E) (x : E) {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    let a := W.isSelfAdjoint_generator.resolventI hr x
    let b := W.isSelfAdjoint_generator.resolventI hs a
    let c := a - (s * Complex.I) • b
    (b, -Complex.I • c) ∈ W.generatorGraph ∧
      (-Complex.I • c, -Complex.I • (-Complex.I •
        (x - (r * Complex.I) • a - (s * Complex.I) • c))) ∈ W.generatorGraph := by
  intro a b c
  have h : (b, c) ∈ W.generator.graph := W.isSelfAdjoint_generator.resolventI_mem_graph hs a
  refine ⟨W.mem_graph_generator.mp h, ?_⟩
  have h' := W.generator.graph.sub_mem (W.isSelfAdjoint_generator.resolventI_mem_graph hr x)
    (W.generator.graph.smul_mem ((s : ℂ) * Complex.I) h)
  exact W.generatorGraph.smul_mem (-Complex.I) (W.mem_graph_generator.mp h')

/-- **Local convergence under time evolution** in varying Hilbert spaces.
It suffices that the resolvents preserve local convergence. The times may
vary with the volume. -/
theorem unitaryFlow (h : TendstoLocally l v u y x) {s : I → ℝ} {t : ℝ} (ht : Tendsto s l (𝓝 t)) :
    TendstoLocally l v u (fun i ↦ U i (s i) (y i)) (V t x) := by
  apply remove_resolvent hu hr h
  intro r hr'
  have ha := hr r hr' h
  apply remove_resolvent hu hr ha
  intro q hq
  have hb := hr q hq ha
  have hc := ha.sub (hb.smul ((q : ℂ) * Complex.I))
  have hd := ((h.sub (ha.smul ((r : ℂ) * Complex.I))).sub
    (hc.smul ((q : ℂ) * Complex.I))).smul (-Complex.I)
  have he := twice V x hr' hq
  have hf := fun i ↦ twice (U i) (y i) hr' hq
  refine of_small_difference (of_smooth hu hr hb (hd.smul (-Complex.I))
    (fun i ↦ (hf i).1) (fun i ↦ (hf i).2) he.1 he.2 t) ?_
  have h₁ := ((hc.smul (-Complex.I)).tendsto_norm hu).mul (ht.sub_const t).abs
  rw [sub_self, abs_zero, mul_zero] at h₁
  exact squeeze_zero (fun i ↦ norm_nonneg _)
    (fun i ↦ UnitaryFlow.norm_apply_sub_apply_le (hf i).1 t (s i)) h₁

omit hr in
/-- It suffices to approximate the resolvent equation on the local core. -/
theorem unitaryFlow_of_core
    (hc : ∀ r : ℝ, r ≠ 0 → ∀ Y : 𝒜, ∀ ε > 0, ∃ O C : 𝒜, (u O, u C) ∈ V.generator.graph ∧
      ‖u C + (r * Complex.I) • u O - u Y‖ ≤ ε ∧ ∀ᶠ i in l,
        (v i O, v i C) ∈ (U i).generator.graph ∧ ‖v i C + (r * Complex.I) • v i O - v i Y‖ ≤ ε)
    (h : TendstoLocally l v u y x) {s : I → ℝ} {t : ℝ} (ht : Tendsto s l (𝓝 t)) :
    TendstoLocally l v u (fun i ↦ U i (s i) (y i)) (V t x) :=
  h.unitaryFlow hu (fun r hr {_ _} hz ↦ hz.resolventI (fun i ↦ (U i).isSelfAdjoint_generator)
    V.isSelfAdjoint_generator hr (hc r hr)) ht

end LGT.TendstoLocally
