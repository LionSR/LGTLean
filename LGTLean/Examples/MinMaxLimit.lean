/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ZNLimitSpectrum

/-!
# Convergence of min–max values for a confining diagonal term plus bounded terms

Let `T_n = D_n + V_n` and `T = D + V` be operators on the finitely supported wave functions on a set
`X` of basis states, `D_n` and `D` diagonal and real, and let `S_n ⊆ S` be sets of basis states that
exhaust `S`. If

* the diagonal terms converge at every basis state and are at least a function `L ≥ 0` with finitely
  many values below every level, for all `n` with the same `L`,
* the matrix elements of `V_n` converge to those of `V`,
* the `V_n` are bounded in the `ℓ²` norm by a constant that does not depend on `n`,

then for every `k` the `k`-th min–max value of `T_n` on `S_n` tends to that of `T` on `S`
(`LGT.Compression.IsConfiningLimit.tendsto_minMaxValue`). For finite `S_n` the former is the `k`-th
eigenvalue of the finite matrix (`LGT.Compression.minMaxValue_eq_eigenvalues`).

*Proof.* A trial space of `T` is supported on finitely many basis states, where `T_n → T` uniformly.
Conversely, a unit vector `x` with `⟨x, T_n x⟩ ≤ e` has at most the weight `(e + C) / R` outside the
finite set `L ≤ R`. The projection onto that set changes its energy by a small amount: the diagonal
term decreases and `V_n` is bounded, and on the finite set `T_n → T` again. This is the argument of
`LGTLean/Examples/ZNLimitSpectrum.lean` without the special form of the `ℤ_N` Hamiltonian.

This file mentions no gauge theory and moves with the section `LGT.Compression` of
`LGTLean/Examples/ZNLimitSpectrum.lean`.
-/

open Filter Topology
open scoped InnerProductSpace

namespace LGT.Compression

variable {X : Type*} [DecidableEq X]

/-- The compression is additive in the operator. -/
theorem compress_add_apply (s : Finset X) (A B : Module.End ℂ (X →₀ ℂ))
    (x : EuclideanSpace ℂ s) : compress s (A + B) x = compress s A x + compress s B x := by
  ext c
  simp [compress_apply, add_mul, Finset.sum_add_distrib]

/-- The quadratic form of a compression in terms of the matrix elements. -/
theorem inner_compress_eq_sum (s : Finset X) (A : Module.End ℂ (X →₀ ℂ))
    (x : EuclideanSpace ℂ s) : ⟪x, compress s A x⟫_ℂ =
      ∑ c : s, ∑ c' : s, A (Finsupp.single (c' : X) 1) c * x c' * star (x c) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [RCLike.inner_apply, compress_apply, Finset.sum_mul]
  rfl

/-- **Uniform convergence of the quadratic forms on a finite set of basis states** from the
convergence of the matrix elements. -/
theorem eventually_abs_re_inner_compress_sub_le {T : ℕ → Module.End ℂ (X →₀ ℂ)}
    {T' : Module.End ℂ (X →₀ ℂ)} (s : Finset X)
    (h : ∀ c ∈ s, ∀ c' ∈ s, Tendsto (fun n ↦ T n (Finsupp.single c 1) c') atTop
      (𝓝 (T' (Finsupp.single c 1) c'))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : EuclideanSpace ℂ s,
      |RCLike.re ⟪x, compress s (T n) x⟫_ℂ - RCLike.re ⟪x, compress s T' x⟫_ℂ| ≤ ε * ‖x‖ ^ 2 := by
  have hlim : Tendsto (fun n ↦ ∑ c : s, ∑ c' : s,
      ‖T n (Finsupp.single (c' : X) 1) c - T' (Finsupp.single (c' : X) 1) c‖) atTop (𝓝 0) := by
    have h0 := tendsto_finsetSum Finset.univ fun (c : s) _ ↦
      tendsto_finsetSum Finset.univ fun (c' : s) _ ↦
        ((h c' c'.2 c c.2).sub_const (T' (Finsupp.single (c' : X) 1) c)).norm
    simpa using h0
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn x
  rw [← map_sub, inner_compress_eq_sum, inner_compress_eq_sum, ← Finset.sum_sub_distrib]
  refine (RCLike.abs_re_le_norm _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn.le (sq_nonneg _))
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c' _ ↦ ?_)
  rw [mul_assoc, mul_assoc, ← sub_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_mul, norm_star, pow_two]
  exact mul_le_mul (PiLp.norm_apply_le x c') (PiLp.norm_apply_le x c) (norm_nonneg _)
    (norm_nonneg _)

/-- The operators `T n = D_n + V_n` on the basis states `S n` tend to `T' = D + V` on `S`, with
diagonal terms that confine uniformly in `n` and terms `V_n` bounded uniformly in `n`. -/
structure IsConfiningLimit (T : ℕ → Module.End ℂ (X →₀ ℂ)) (T' : Module.End ℂ (X →₀ ℂ))
    (S : ℕ → Set X) (S' : Set X) (ω : ℕ → X → ℝ) (V : ℕ → Module.End ℂ (X →₀ ℂ)) (L : X → ℝ)
    (C : ℝ) : Prop where
  /-- Every operator is a real diagonal operator plus `V n`. -/
  eq_add : ∀ n, T n = diagEnd (fun c ↦ (ω n c : ℂ)) + V n
  /-- The matrix elements converge. -/
  tendsto_apply : ∀ c ∈ S', ∀ c' ∈ S',
    Tendsto (fun n ↦ T n (Finsupp.single c 1) c') atTop (𝓝 (T' (Finsupp.single c 1) c'))
  /-- The common lower bound of the diagonal terms is nonnegative. -/
  nonneg : ∀ c, 0 ≤ L c
  /-- The diagonal terms are bounded below by `L`. -/
  le_diag : ∀ n, ∀ c ∈ S n, L c ≤ ω n c
  /-- Finitely many basis states lie below every level. -/
  finite : ∀ R, {c ∈ S' | L c ≤ R}.Finite
  /-- The bound of the remaining terms. -/
  bound_nonneg : 0 ≤ C
  /-- The remaining terms are bounded uniformly in `n`. -/
  bound : ∀ n (s : Finset X), ↑s ⊆ S' → ∀ x y : EuclideanSpace ℂ s,
    ‖⟪x, compress s (V n) y⟫_ℂ‖ ≤ C * ‖x‖ * ‖y‖
  /-- The basis states of `T n` are among those of the limit. -/
  subset : ∀ n, S n ⊆ S'
  /-- Every basis state of the limit occurs for large `n`. -/
  eventually_mem : ∀ c ∈ S', ∀ᶠ n in atTop, c ∈ S n

namespace IsConfiningLimit

variable {T : ℕ → Module.End ℂ (X →₀ ℂ)} {T' : Module.End ℂ (X →₀ ℂ)} {S : ℕ → Set X} {S' : Set X}
  {ω : ℕ → X → ℝ} {V : ℕ → Module.End ℂ (X →₀ ℂ)} {L : X → ℝ} {C : ℝ}

/-- The quadratic form of `T n`: the diagonal term and the bounded term. -/
theorem re_inner_eq (h : IsConfiningLimit T T' S S' ω V L C) (n : ℕ) {s : Finset X}
    (x : EuclideanSpace ℂ s) : RCLike.re ⟪x, compress s (T n) x⟫_ℂ =
      ∑ c : s, ω n c * ‖x c‖ ^ 2 + RCLike.re ⟪x, compress s (V n) x⟫_ℂ := by
  rw [h.eq_add n, compress_add_apply, inner_add_right, map_add,
    re_inner_compress_diagEnd_ofReal]

/-- **The projection of a vector of low energy onto a finite set of basis states.** Let `z` be
supported on `S n` with `⟨z, T_n z⟩ ≤ e ‖z‖²`, let `y` be the part of `z` on a set `t` that contains
the basis states of the support of `z` with `L ≤ R`, and let `(e + C) / R ≤ τ² ≤ 1/2`. Then
`‖z‖² ≤ 2 ‖y‖²` and `⟨y, T_n y⟩ ≤ (e + 2 |e| τ² + 4 C τ) ‖y‖²`. -/
theorem re_inner_proj_le (h : IsConfiningLimit T T' S S' ω V L C) {n : ℕ} {u : Finset X}
    (hu : ↑u ⊆ S') {t : Finset X} {R e τ : ℝ} (hR : 0 < R) (hτ : 0 ≤ τ) (hτ2 : τ ^ 2 ≤ 1 / 2)
    (heR : e + C ≤ τ ^ 2 * R) {z y : EuclideanSpace ℂ u}
    (hz : ∀ c : u, z c ≠ 0 → (c : X) ∈ S n) (ht : ∀ c : u, z c ≠ 0 → L c ≤ R → (c : X) ∈ t)
    (hy : ∀ c : u, y c = if (c : X) ∈ t then z c else 0)
    (hez : RCLike.re ⟪z, compress u (T n) z⟫_ℂ ≤ e * ‖z‖ ^ 2) :
    ‖z - y‖ ≤ τ * ‖z‖ ∧ ‖z‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 ∧ RCLike.re ⟪y, compress u (T n) y⟫_ℂ ≤
      (e + 2 * |e| * τ ^ 2 + 4 * C * τ) * ‖y‖ ^ 2 := by
  have hC := h.bound_nonneg
  have hzy (c : u) : (z - y) c = if (c : X) ∈ t then 0 else z c := by
    rw [PiLp.sub_apply, hy]; split_ifs <;> simp
  have hpyth : ‖z‖ ^ 2 = ‖y‖ ^ 2 + ‖z - y‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib, hzy, hy]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp
  have hωz (c : u) : L c * ‖z c‖ ^ 2 ≤ ω n c * ‖z c‖ ^ 2 := by
    by_cases h0 : z c = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right (h.le_diag n c (hz c h0)) (sq_nonneg _)
  have hVz : -(C * ‖z‖ ^ 2) ≤ RCLike.re ⟪z, compress u (V n) z⟫_ℂ := by
    have h1 := (RCLike.abs_re_le_norm _).trans (h.bound n u hu z z)
    have h2 := (abs_le.mp h1).1
    nlinarith
  rw [h.re_inner_eq] at hez ⊢
  have hout : R * ‖z - y‖ ^ 2 ≤ ∑ c : u, ω n c * ‖z c‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ le_trans ?_ (hωz c)
    rw [hzy]
    split_ifs with hc
    · simpa using mul_nonneg (h.nonneg c) (sq_nonneg _)
    · by_cases h0 : z c = 0
      · simp [h0]
      · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        by_contra hlt
        exact hc (ht c h0 (not_le.mp hlt).le)
  have hsq : ‖z - y‖ ^ 2 ≤ τ ^ 2 * ‖z‖ ^ 2 := by
    have h1 : R * ‖z - y‖ ^ 2 ≤ R * (τ ^ 2 * ‖z‖ ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_right heR (sq_nonneg ‖z‖)]
    exact le_of_mul_le_mul_left h1 hR
  have hdist : ‖z - y‖ ≤ τ * ‖z‖ := by
    rw [← mul_pow] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hdouble : ‖z‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
  refine ⟨hdist, hdouble, ?_⟩
  have hyz : ‖y‖ ≤ ‖z‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    nlinarith [sq_nonneg ‖z - y‖]
  have hdiag : ∑ c : u, ω n c * ‖y c‖ ^ 2 ≤ ∑ c : u, ω n c * ‖z c‖ ^ 2 := by
    refine Finset.sum_le_sum fun c _ ↦ ?_
    rw [hy]
    split_ifs
    · exact le_rfl
    · simpa using (mul_nonneg (h.nonneg c) (sq_nonneg _)).trans (hωz c)
  have hcross : ⟪y, compress u (V n) y⟫_ℂ - ⟪z, compress u (V n) z⟫_ℂ =
      -(⟪z - y, compress u (V n) z⟫_ℂ + ⟪y, compress u (V n) (z - y)⟫_ℂ) := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring
  have hVdiff : RCLike.re ⟪y, compress u (V n) y⟫_ℂ - RCLike.re ⟪z, compress u (V n) z⟫_ℂ ≤
      2 * C * τ * ‖z‖ ^ 2 := by
    rw [← map_sub, hcross]
    refine (RCLike.re_le_norm _).trans ?_
    rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    have h1 := h.bound n u hu (z - y) z
    have h2 := h.bound n u hu y (z - y)
    have h3 : C * ‖z - y‖ * ‖z‖ ≤ C * (τ * ‖z‖) * ‖z‖ := by gcongr
    have h4 : C * ‖y‖ * ‖z - y‖ ≤ C * ‖z‖ * (τ * ‖z‖) := by gcongr
    nlinarith
  have he : e * ‖z‖ ^ 2 ≤ e * ‖y‖ ^ 2 + |e| * (τ ^ 2 * ‖z‖ ^ 2) := by
    rw [hpyth, mul_add]
    have := mul_le_mul_of_nonneg_right (le_abs_self e) (sq_nonneg ‖z - y‖)
    have := mul_le_mul_of_nonneg_left hsq (abs_nonneg e)
    rw [hpyth] at this
    linarith
  have h5 : (|e| * τ ^ 2 + 2 * C * τ) * ‖z‖ ^ 2 ≤ (|e| * τ ^ 2 + 2 * C * τ) * (2 * ‖y‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hdouble (by positivity)
  nlinarith

/-- A Rayleigh bound of `T n` is at least `-C`. -/
theorem neg_le_of_mem (h : IsConfiningLimit T T' S S' ω V L C) {n k : ℕ} {e : ℝ}
    (he : e ∈ minMaxBounds (T n) (S n) k) : -C ≤ e := by
  obtain ⟨s, W, hs, hW, hb⟩ := he
  have hne : W ≠ ⊥ := by rintro rfl; simp at hW
  obtain ⟨x, hx, hx0⟩ := W.exists_mem_ne_zero_of_ne_bot hne
  have h1 := hb x hx
  rw [h.re_inner_eq] at h1
  have h2 : 0 ≤ ∑ c : s, ω n c * ‖x c‖ ^ 2 := Finset.sum_nonneg fun c _ ↦
    mul_nonneg ((h.nonneg c).trans (h.le_diag n c (hs c.2))) (sq_nonneg _)
  have h3 := (abs_le.mp ((RCLike.abs_re_le_norm _).trans
    (h.bound n s (hs.trans (h.subset n)) x x))).1
  have h4 : 0 < ‖x‖ ^ 2 := by positivity
  by_contra hlt
  push Not at hlt
  nlinarith

/-- **A Rayleigh bound of the limit is one of `T n` for large `n`, up to `ε`.** -/
theorem eventually_exists_le (h : IsConfiningLimit T T' S S' ω V L C) {k : ℕ} {e : ℝ}
    (he : e ∈ minMaxBounds T' S' k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ e' ∈ minMaxBounds (T n) (S n) k, e' ≤ e + ε := by
  obtain ⟨s, W, hs, hW, hb⟩ := he
  have h1 : ∀ᶠ n in atTop, ∀ c ∈ s, c ∈ S n :=
    (Finset.eventually_all s).mpr fun c hc ↦ h.eventually_mem c (hs hc)
  filter_upwards [h1, eventually_abs_re_inner_compress_sub_le s
    (fun c hc c' hc' ↦ h.tendsto_apply c (hs hc) c' (hs hc')) hε] with n hn1 hn2
  refine ⟨e + ε, ⟨s, W, fun c hc ↦ hn1 c hc, hW, fun x hx ↦ ?_⟩, le_rfl⟩
  have := (abs_le.mp (hn2 x)).2
  linarith [hb x hx]

/-- **Vectors of bounded energy are almost supported on a fixed finite set.** For every level `e₀`
and every `ε` there is a finite set `t` of basis states such that, for all large `n` and all `x` on
`S n` with `⟨x, T_n x⟩ ≤ e ‖x‖²`, `-C ≤ e ≤ e₀`, the part `w` of `x` on `t` satisfies
`‖x‖² ≤ 2 ‖w‖²`, `⟨w, T w⟩ ≤ (e + ε) ‖w‖²` and `‖x - w‖ ≤ ε ‖x‖`. -/
theorem exists_window (h : IsConfiningLimit T T' S S' ω V L C) (e₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : Finset X, ↑t ⊆ S' ∧ ∀ᶠ n in atTop, ∀ e, -C ≤ e → e ≤ e₀ → ∀ s : Finset X, ↑s ⊆ S n →
      ∀ x : EuclideanSpace ℂ s, RCLike.re ⟪x, compress s (T n) x⟫_ℂ ≤ e * ‖x‖ ^ 2 →
        ‖x‖ ^ 2 ≤ 2 * ‖restrictAlong id t (s ∪ t) (embedAlong id s (s ∪ t) x)‖ ^ 2 ∧
        RCLike.re ⟪restrictAlong id t (s ∪ t) (embedAlong id s (s ∪ t) x),
          compress t T' (restrictAlong id t (s ∪ t) (embedAlong id s (s ∪ t) x))⟫_ℂ ≤
          (e + ε) * ‖restrictAlong id t (s ∪ t) (embedAlong id s (s ∪ t) x)‖ ^ 2 ∧
        ‖embedAlong id s (s ∪ t) x - embedAlong id t (s ∪ t)
          (restrictAlong id t (s ∪ t) (embedAlong id s (s ∪ t) x))‖ ≤ ε * ‖x‖ := by
  have hC := h.bound_nonneg
  set M := max C |e₀| with hM
  have hM0 : 0 ≤ M := hC.trans (le_max_left _ _)
  -- the accuracy of the projection
  obtain ⟨τ, hτ0, hτ2, hτε, hτε'⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ^ 2 ≤ 1 / 2 ∧
      2 * M * τ ^ 2 + 4 * C * τ ≤ ε / 2 ∧ τ ≤ ε := by
    have hc : ContinuousAt (fun τ : ℝ ↦ 2 * M * τ ^ 2 + 4 * C * τ) 0 := by fun_prop
    have h1 : ∀ᶠ τ in 𝓝 (0 : ℝ), 2 * M * τ ^ 2 + 4 * C * τ < ε / 2 :=
      hc.eventually (gt_mem_nhds (by simpa using half_pos hε))
    have h2 : ∀ᶠ τ in 𝓝 (0 : ℝ), τ ^ 2 < 1 / 2 :=
      (by fun_prop : ContinuousAt (fun τ : ℝ ↦ τ ^ 2) 0).eventually (gt_mem_nhds (by norm_num))
    obtain ⟨τ, ⟨⟨h3, h4⟩, h6⟩, h5⟩ := ((((h1.and h2).and (gt_mem_nhds hε)).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    exact ⟨τ, h5, h4.le, h3.le, h6.le⟩
  set R := (|e₀| + C) / τ ^ 2 + 1 with hR
  have hR0 : 0 < R := by positivity
  have hRτ : |e₀| + C ≤ τ ^ 2 * R := by
    rw [hR, mul_add, mul_div_cancel₀ _ (by positivity)]
    nlinarith [sq_nonneg τ]
  set t := (h.finite R).toFinset with ht
  have htS : (t : Set X) ⊆ S' := fun c hc ↦ ((Set.Finite.mem_toFinset _).mp hc).1
  refine ⟨t, htS, ?_⟩
  filter_upwards [eventually_abs_re_inner_compress_sub_le t
    (fun c hc c' hc' ↦ h.tendsto_apply c (htS hc) c' (htS hc')) (half_pos hε)]
    with n hn e heC hee₀ s hs x hx
  have heM : |e| ≤ M := by
    rw [abs_le]
    exact ⟨by linarith [le_max_left C |e₀|], by linarith [le_max_right C |e₀|, le_abs_self e₀]⟩
  set u := s ∪ t with hu
  have huS : (u : Set X) ⊆ S' := by
    rw [hu, Finset.coe_union]
    exact Set.union_subset (hs.trans (h.subset n)) htS
  have hsu : ∀ c ∈ s, id c ∈ u := fun c hc ↦ Finset.mem_union_left _ hc
  have htu : ∀ c ∈ t, id c ∈ u := fun c hc ↦ Finset.mem_union_right _ hc
  have hinj (v : Finset X) : Set.InjOn (id : X → X) v := Set.injOn_id _
  set z := embedAlong id s u x with hz
  set w := restrictAlong id t u z with hw
  have hzsupp (c : u) (hc : z c ≠ 0) : (c : X) ∈ s := by
    by_contra hcs
    refine hc ?_
    rw [hz, embedAlong_apply]
    refine Finset.sum_eq_zero fun c' _ ↦ ite_eq_right_iff.mpr fun h' ↦ absurd ?_ hcs
    rw [← h']; exact c'.2
  have hez : RCLike.re ⟪z, compress u (T n) z⟫_ℂ ≤ e * ‖z‖ ^ 2 := by
    rw [hz, inner_embedAlong_compress hsu, norm_embedAlong hsu (hinj s),
      ← compress_eq_compressAlong]
    exact hx
  obtain ⟨h1, h2, h3⟩ := h.re_inner_proj_le huS (t := t) (y := embedAlong id t u w) hR0 hτ0.le hτ2
    (by linarith [le_abs_self e₀]) (fun c hc ↦ hs (hzsupp c hc))
    (fun c hc hL ↦ (Set.Finite.mem_toFinset _).mpr ⟨huS c.2, hL⟩)
    (fun c ↦ by rw [hw, embedAlong_restrictAlong_apply htu (hinj t), Finset.image_id]) hez
  rw [inner_embedAlong_compress htu, norm_embedAlong htu (hinj t),
    ← compress_eq_compressAlong] at h3
  have hzx : ‖z‖ = ‖x‖ := by rw [hz, norm_embedAlong hsu (hinj s)]
  rw [norm_embedAlong htu (hinj t), hzx] at h2
  rw [hzx] at h1
  refine ⟨h2, ?_, h1.trans (mul_le_mul_of_nonneg_right hτε' (norm_nonneg _))⟩
  have h4 := (abs_le.mp (hn w)).1
  have h5 := mul_le_mul_of_nonneg_right heM (sq_nonneg τ)
  have h6 : (e + 2 * |e| * τ ^ 2 + 4 * C * τ) * ‖w‖ ^ 2 ≤ (e + ε / 2) * ‖w‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-- **A Rayleigh bound of `T n` below a fixed level is one of the limit for large `n`, up to `ε`.**
-/
theorem eventually_forall_exists_le (h : IsConfiningLimit T T' S S' ω V L C) (k : ℕ) (e₀ : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ e ∈ minMaxBounds (T n) (S n) k, e ≤ e₀ →
      ∃ e' ∈ minMaxBounds T' S' k, e' ≤ e + ε := by
  obtain ⟨t, htS, hev⟩ := h.exists_window e₀ hε
  filter_upwards [hev] with n hn e he hee₀
  have heC := h.neg_le_of_mem he
  obtain ⟨s, W, hs, hW, hb⟩ := he
  have key (x : EuclideanSpace ℂ s) (hx : x ∈ W) := hn e heC hee₀ s hs x (hb x hx)
  set Φ : EuclideanSpace ℂ s →ₗ[ℂ] EuclideanSpace ℂ t :=
    restrictAlong id t (s ∪ t) ∘ₗ embedAlong id s (s ∪ t) with hΦ
  have hΦinj : Function.Injective (Φ.domRestrict W) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, hx⟩ h0
    have h1 := (key x hx).1
    rw [show restrictAlong id t (s ∪ t) (embedAlong id s (s ∪ t) x) = 0 from h0, norm_zero] at h1
    have : ‖x‖ = 0 := by nlinarith [norm_nonneg x]
    exact Subtype.ext (norm_eq_zero.mp this)
  refine ⟨e + ε, ⟨t, W.map Φ, htS, ?_, ?_⟩, le_rfl⟩
  · rw [← hW, ← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj hΦinj
  · rintro _ ⟨x, hx, rfl⟩
    exact (key x hx).2.1

/-- A Rayleigh bound of the limit is at least `-C`. -/
theorem neg_le_of_mem_limit (h : IsConfiningLimit T T' S S' ω V L C) {k : ℕ} {e : ℝ}
    (he : e ∈ minMaxBounds T' S' k) : -C ≤ e := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, e', he', hle⟩ := (h.eventually_exists_le he hε).exists
  exact (h.neg_le_of_mem he').trans hle

/-- **Convergence of the min–max values.** -/
theorem tendsto_minMaxValue (h : IsConfiningLimit T T' S S' ω V L C) (k : ℕ) :
    Tendsto (fun n ↦ minMaxValue (T n) (S n) k) atTop (𝓝 (minMaxValue T' S' k)) := by
  refine tendsto_sInf_of_approx (b := C) (.of_forall fun n e he ↦ h.neg_le_of_mem he)
    (fun e he ε hε ↦ h.eventually_exists_le he hε)
    (fun c ε hε ↦ h.eventually_forall_exists_le k c hε) fun hS ↦ .of_forall fun n ↦ ?_
  rw [Set.eq_empty_iff_forall_notMem]
  intro e he
  obtain ⟨s, hs, hcard⟩ := exists_card_of_mem_minMaxBounds he
  exact (minMaxBounds_nonempty T' (hs.trans (h.subset n)) hcard).ne_empty hS

end IsConfiningLimit

end LGT.Compression
