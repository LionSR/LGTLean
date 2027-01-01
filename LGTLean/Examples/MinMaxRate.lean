/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MinMaxLimit

/-!
# The rate of convergence of min–max values

Let `T_n = D + V_n` on the basis states `S_n` tend to `T = D + V` on `S` as in
`LGTLean/Examples/MinMaxLimit.lean`, with the same diagonal operator `D ≥ 0` for all `n`. Suppose
that for a sequence `δ_n → 0`

* `|⟨x, (V_n - V) x⟩| ≤ δ_n ‖(1 + D) x‖²` for finitely supported `x`,
* `1 ≤ δ_n D(c)` for the basis states `c` of `S` that are missing in `S_n`,

and that the matrices are Hermitian and the `S_n` finite. Then for every `k` there is a constant `A`
such that the `k`-th min–max values of `T_n` and `T` differ by at most `A δ_n` for all large `n`
(`LGT.Compression.IsConfiningLimit.exists_abs_minMaxValue_sub_le`).

*Proof.* If `x` is a combination of eigenvectors of `T_n` on `S_n` with eigenvalues between `-C` and
`e`, then `‖T_n x‖ ≤ max C |e| ‖x‖` and therefore `‖D x‖ ≤ (max C |e| + C) ‖x‖`. On the span of
the lowest `k + 1` eigenvectors the forms of `T_n` and `T` thus differ by `O(δ_n)`, which gives the
upper bound for `T`. For the converse, take the lowest eigenvectors of the compression of `T` to a
finite set of basis states; the estimate of `‖D x‖` does not depend on this set. The part of `x`
outside `S_n` has norm at most `δ_n ‖D x‖`.

This file mentions no gauge theory and moves together with `LGTLean/Examples/MinMaxLimit.lean`.
-/

open Filter Topology
open scoped InnerProductSpace

namespace LGT.Compression

variable {X : Type*} [DecidableEq X]

/-- A bounded bilinear form bounds the operator. -/
theorem norm_compress_le_of_bound {A : Module.End ℂ (X →₀ ℂ)} {s : Finset X} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x y : EuclideanSpace ℂ s, ‖⟪x, compress s A y⟫_ℂ‖ ≤ C * ‖x‖ * ‖y‖)
    (x : EuclideanSpace ℂ s) : ‖compress s A x‖ ≤ C * ‖x‖ := by
  have h1 := h (compress s A x) x
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two] at h1
  rcases (norm_nonneg (compress s A x)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_left (by linarith) h0

/-- **The lowest eigenvectors as a trial space**: for a Hermitian matrix on a finite set `t` whose
eigenvalues are at least `-C`, there is a `(k + 1)`-dimensional space on which the form is at most
`e`, the `k`-th min–max value, and the operator has norm at most `max C |e|`. -/
theorem exists_eigenspace {A : Module.End ℂ (X →₀ ℂ)} (hA : IsHermitianKernel A) {t : Finset X}
    {k : ℕ} (hk : k < t.card) {C : ℝ}
    (hlow : ∀ x : EuclideanSpace ℂ t, -C * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, compress t A x⟫_ℂ) :
    ∃ W : Submodule ℂ (EuclideanSpace ℂ t), Module.finrank ℂ W = k + 1 ∧ ∀ x ∈ W,
      RCLike.re ⟪x, compress t A x⟫_ℂ ≤ minMaxValue A t k * ‖x‖ ^ 2 ∧
      ‖compress t A x‖ ≤ max C |minMaxValue A t k| * ‖x‖ := by
  have hsymm : (compressAlong id t A).IsSymmetric := isSymmetric_compressAlong id hA
  have hn : Module.finrank ℂ (EuclideanSpace ℂ t) = t.card := by
    rw [finrank_euclideanSpace, Fintype.card_coe]
  rw [minMaxValue_eq_eigenvalues hsymm hn hk]
  set i : Fin t.card := ⟨t.card - 1 - k, by omega⟩ with hi
  set b := hsymm.eigenvectorBasis hn with hb
  set e := hsymm.eigenvalues hn i with he
  refine ⟨Submodule.span ℂ (b '' Set.Ici i), ?_, fun x hx ↦
    ⟨Feshbach.re_inner_apply_le_of_mem_span_Ici hsymm hn i hx, ?_⟩⟩
  · rw [Feshbach.finrank_span_eigenvectorBasis_Ici]
    simp only [hi]; omega
  have hzero (j : Fin t.card) (hj : ¬ i ≤ j) : b.repr x j = 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      rw [b.repr_self]
      have hne : j ≠ l := by rintro rfl; exact hj hl
      simp [hne]
    | zero => simp
    | add x y _ _ h1 h2 => rw [map_add, PiLp.add_apply, h1, h2, add_zero]
    | smul a x _ h1 => rw [map_smul, PiLp.smul_apply, h1, smul_zero]
  have hbound (j : Fin t.card) (hj : i ≤ j) : |hsymm.eigenvalues hn j| ≤ max C |e| := by
    have h1 : hsymm.eigenvalues hn j ≤ e := hsymm.eigenvalues_antitone hn hj
    have h2 := hlow (b j)
    rw [b.norm_eq_one, one_pow, mul_one, compress_eq_compressAlong,
      hsymm.apply_eigenvectorBasis hn j, inner_smul_right, inner_self_eq_norm_sq_to_K,
      b.norm_eq_one] at h2
    have h3 : -C ≤ hsymm.eigenvalues hn j := by simpa using h2
    rw [abs_le]
    exact ⟨by linarith [le_max_left C |e|], by linarith [le_max_right C |e|, le_abs_self e]⟩
  have hM : 0 ≤ max C |e| := (abs_nonneg e).trans (le_max_right _ _)
  rw [← b.repr.norm_map (compress t A x), ← b.repr.norm_map x]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [compress_eq_compressAlong, hsymm.eigenvectorBasis_apply_self_apply hn x j, norm_mul, mul_pow]
  by_cases hj : i ≤ j
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [RCLike.norm_ofReal]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbound j hj) 2
  · rw [← hb, hzero j hj]; simp

/-- Min–max values decrease when basis states are added. -/
theorem minMaxValue_anti {A : Module.End ℂ (X →₀ ℂ)} {S S' : Set X} (hS : S ⊆ S') {k : ℕ}
    (hb : BddBelow (minMaxBounds A S' k)) (hne : (minMaxBounds A S k).Nonempty) :
    minMaxValue A S' k ≤ minMaxValue A S k :=
  csInf_le_csInf hb hne fun _ ⟨s, W, hs, h⟩ ↦ ⟨s, W, hs.trans hS, h⟩

/-- The square of the norm of `(1 + D) x`. -/
noncomputable def energyNormSq (ω : X → ℝ) {s : Finset X} (x : EuclideanSpace ℂ s) : ℝ :=
  ∑ c : s, (1 + ω c) ^ 2 * ‖x c‖ ^ 2

/-- For `T = D + V` with `‖V‖ ≤ C` and `‖T x‖ ≤ M ‖x‖`: `‖D x‖ ≤ (M + C) ‖x‖`. -/
theorem sum_sq_le_of_norm_le {T V : Module.End ℂ (X →₀ ℂ)} {ω : X → ℝ} {C M : ℝ} {s : Finset X}
    (hT : T = diagEnd (fun c ↦ (ω c : ℂ)) + V) (hC : 0 ≤ C)
    (hV : ∀ x y : EuclideanSpace ℂ s, ‖⟪x, compress s V y⟫_ℂ‖ ≤ C * ‖x‖ * ‖y‖)
    {x : EuclideanSpace ℂ s} (hx : ‖compress s T x‖ ≤ M * ‖x‖) :
    ∑ c : s, ω c ^ 2 * ‖x c‖ ^ 2 ≤ (M + C) ^ 2 * ‖x‖ ^ 2 := by
  have h1 : ∑ c : s, ω c ^ 2 * ‖x c‖ ^ 2 =
      ‖compress s (diagEnd fun c ↦ (ω c : ℂ)) x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [compress_diagEnd_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : compress s (diagEnd fun c ↦ (ω c : ℂ)) x = compress s T x - compress s V x := by
    rw [hT, compress_add_apply, add_sub_cancel_right]
  rw [h1, h2, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
  linarith [norm_compress_le_of_bound hC hV x]

omit [DecidableEq X] in
/-- The norm of `(1 + D) x` for a vector with a bounded `‖D x‖`. -/
theorem energyNormSq_le {ω : X → ℝ} {s : Finset X} {x : EuclideanSpace ℂ s} {Γ : ℝ}
    (h : ∑ c : s, ω c ^ 2 * ‖x c‖ ^ 2 ≤ Γ ^ 2 * ‖x‖ ^ 2) :
    energyNormSq ω x ≤ 2 * (1 + Γ ^ 2) * ‖x‖ ^ 2 := by
  have h1 : energyNormSq ω x ≤ 2 * ‖x‖ ^ 2 + 2 * ∑ c : s, ω c ^ 2 * ‖x c‖ ^ 2 := by
    rw [energyNormSq, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    nlinarith [mul_nonneg (sq_nonneg (1 - ω c)) (sq_nonneg ‖x c‖)]
  linarith

open Classical in
/-- **The truncation of a vector of low energy.** Let `T = D + V` on a finite set `t`, `D ≥ 0`,
`‖V‖ ≤ C`, let the form of `T₁` differ from that of `T` by at most `d ‖(1 + D) x‖²`, and let
`1 ≤ d D(c)` for `c` outside `S₁`. If `⟨x, T x⟩ ≤ e ‖x‖²`, `‖D x‖ ≤ Γ ‖x‖`, `|e| ≤ M` and
`d Γ ≤ 1/2`, then the part `w` of `x` on `S₁` satisfies `‖x‖² ≤ 2 ‖w‖²` and
`⟨w, T₁ w⟩ ≤ (e + 2 (M Γ + 2 C Γ + 2 (1 + Γ²)) d) ‖w‖²`. -/
theorem re_inner_restrictAlong_le {T₁ T' V' : Module.End ℂ (X →₀ ℂ)} {ω : X → ℝ}
    {C M Γ d e : ℝ} {t : Finset X} {S₁ : Set X} (hT' : T' = diagEnd (fun c ↦ (ω c : ℂ)) + V')
    (hω : ∀ c, 0 ≤ ω c) (hC : 0 ≤ C)
    (hV' : ∀ x y : EuclideanSpace ℂ t, ‖⟪x, compress t V' y⟫_ℂ‖ ≤ C * ‖x‖ * ‖y‖)
    (hM0 : 0 ≤ M) (hΓ0 : 0 ≤ Γ) (hd : 0 ≤ d) (hdΓ : d * Γ ≤ 1 / 2)
    (hforms : ∀ x : EuclideanSpace ℂ t, |RCLike.re ⟪x, compress t T₁ x⟫_ℂ -
      RCLike.re ⟪x, compress t T' x⟫_ℂ| ≤ d * energyNormSq ω x)
    (heM : |e| ≤ M) (hout : ∀ c : t, (c : X) ∉ S₁ → 1 ≤ d * ω c) {x : EuclideanSpace ℂ t}
    (h1 : RCLike.re ⟪x, compress t T' x⟫_ℂ ≤ e * ‖x‖ ^ 2)
    (h3 : ∑ c : t, ω c ^ 2 * ‖x c‖ ^ 2 ≤ Γ ^ 2 * ‖x‖ ^ 2) :
    ‖x‖ ^ 2 ≤ 2 * ‖restrictAlong id (t.filter (· ∈ S₁)) t x‖ ^ 2 ∧
      RCLike.re ⟪restrictAlong id (t.filter (· ∈ S₁)) t x, compress (t.filter (· ∈ S₁)) T₁
        (restrictAlong id (t.filter (· ∈ S₁)) t x)⟫_ℂ ≤
        (e + 2 * (M * Γ + 2 * C * Γ + 2 * (1 + Γ ^ 2)) * d) *
          ‖restrictAlong id (t.filter (· ∈ S₁)) t x‖ ^ 2 := by
  set r := t.filter (· ∈ S₁) with hr
  have hrt : ∀ c ∈ r, id c ∈ t := fun c hc ↦ (Finset.mem_filter.mp hc).1
  have hinj : Set.InjOn (id : X → X) r := Set.injOn_id _
  set w := restrictAlong id r t x with hw
  obtain ⟨y, hy⟩ : ∃ y, y = embedAlong id r t w := ⟨_, rfl⟩
  have hyc (c : t) : y c = if (c : X) ∈ S₁ then x c else 0 := by
    rw [hy, hw, embedAlong_restrictAlong_apply hrt hinj, Finset.image_id]
    simp [hr]
  have hyn : ‖y‖ = ‖w‖ := hy ▸ norm_embedAlong hrt hinj w
  have hyq : RCLike.re ⟪w, compress r T₁ w⟫_ℂ = RCLike.re ⟪y, compress t T₁ y⟫_ℂ := by
    rw [hy, inner_embedAlong_compress hrt, ← compress_eq_compressAlong]
  rw [hyq, ← hyn]
  clear hyq hyn hy
  clear_value w r
  have hpyth : ‖x‖ ^ 2 = ‖y‖ ^ 2 + ‖x - y‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib, PiLp.sub_apply, hyc]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    split_ifs <;> simp
  have hsq : ‖x - y‖ ^ 2 ≤ (d * Γ) ^ 2 * ‖x‖ ^ 2 := by
    calc ‖x - y‖ ^ 2 ≤ d ^ 2 * ∑ c : t, ω c ^ 2 * ‖x c‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
          refine Finset.sum_le_sum fun c _ ↦ ?_
          rw [PiLp.sub_apply, hyc]
          split_ifs with hc
          · rw [sub_self, norm_zero, zero_pow two_ne_zero]; positivity
          · rw [sub_zero, ← mul_assoc, ← mul_pow]
            exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (hout c hc))
      _ ≤ d ^ 2 * (Γ ^ 2 * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = _ := by ring
  have hτ0 : 0 ≤ d * Γ := mul_nonneg hd hΓ0
  have hdist : ‖x - y‖ ≤ d * Γ * ‖x‖ := by
    rw [← mul_pow] at hsq
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hτ2 : (d * Γ) ^ 2 ≤ d * Γ := by nlinarith
  have hsq' : ‖x - y‖ ^ 2 ≤ d * Γ * ‖x‖ ^ 2 :=
    hsq.trans (mul_le_mul_of_nonneg_right hτ2 (sq_nonneg _))
  have hdouble : ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hdΓ (sq_nonneg ‖x‖)
    linarith
  refine ⟨hdouble, ?_⟩
  have hyx : ‖y‖ ≤ ‖x‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    linarith [sq_nonneg ‖x - y‖]
  have hle (c : t) : ‖y c‖ ^ 2 ≤ ‖x c‖ ^ 2 := by
    rw [hyc]; split_ifs
    · exact le_rfl
    · simp
  have hdiag : ∑ c : t, ω c * ‖y c‖ ^ 2 ≤ ∑ c : t, ω c * ‖x c‖ ^ 2 :=
    Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hle c) (hω c)
  have hen : energyNormSq ω y ≤ 2 * (1 + Γ ^ 2) * ‖x‖ ^ 2 := by
    refine le_trans ?_ (energyNormSq_le h3)
    exact Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hle c) (sq_nonneg _)
  have hcross : ⟪y, compress t V' y⟫_ℂ - ⟪x, compress t V' x⟫_ℂ =
      -(⟪x - y, compress t V' x⟫_ℂ + ⟪y, compress t V' (x - y)⟫_ℂ) := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring
  have hVdiff : RCLike.re ⟪y, compress t V' y⟫_ℂ - RCLike.re ⟪x, compress t V' x⟫_ℂ ≤
      2 * C * (d * Γ) * ‖x‖ ^ 2 := by
    rw [← map_sub, hcross]
    refine (RCLike.re_le_norm _).trans ?_
    rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    have h5 := hV' (x - y) x
    have h6 := hV' y (x - y)
    have h7 : C * ‖x - y‖ * ‖x‖ ≤ C * (d * Γ * ‖x‖) * ‖x‖ := by gcongr
    have h8 : C * ‖y‖ * ‖x - y‖ ≤ C * ‖x‖ * (d * Γ * ‖x‖) := by gcongr
    linarith
  have hq : RCLike.re ⟪y, compress t T' y⟫_ℂ ≤
      RCLike.re ⟪x, compress t T' x⟫_ℂ + 2 * C * (d * Γ) * ‖x‖ ^ 2 := by
    rw [hT', compress_add_apply, compress_add_apply, inner_add_right, inner_add_right, map_add,
      map_add, re_inner_compress_diagEnd_ofReal, re_inner_compress_diagEnd_ofReal]
    linarith
  have h4 := (abs_le.mp (hforms y)).2
  have h5 := mul_le_mul_of_nonneg_left hen hd
  have h6 : e * ‖x‖ ^ 2 ≤ e * ‖y‖ ^ 2 + M * (d * Γ * ‖x‖ ^ 2) := by
    have h7 : e * ‖x - y‖ ^ 2 ≤ M * (d * Γ * ‖x‖ ^ 2) :=
      mul_le_mul ((le_abs_self e).trans heM) hsq' (sq_nonneg _) hM0
    have h8 : e * ‖x‖ ^ 2 = e * ‖y‖ ^ 2 + e * ‖x - y‖ ^ 2 := by rw [hpyth]; ring
    linarith
  have h8 : (M * (d * Γ) + 2 * C * (d * Γ) + d * (2 * (1 + Γ ^ 2))) * ‖x‖ ^ 2 ≤
      (M * (d * Γ) + 2 * C * (d * Γ) + d * (2 * (1 + Γ ^ 2))) * (2 * ‖y‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hdouble (by positivity)
  linarith

/-- **The rate of convergence of the min–max values.** -/
theorem IsConfiningLimit.exists_abs_minMaxValue_sub_le {T : ℕ → Module.End ℂ (X →₀ ℂ)}
    {T' : Module.End ℂ (X →₀ ℂ)} {S : ℕ → Set X} {S' : Set X} {ω : X → ℝ}
    {V : ℕ → Module.End ℂ (X →₀ ℂ)} {V' : Module.End ℂ (X →₀ ℂ)} {C : ℝ}
    (h : IsConfiningLimit T T' S S' (fun _ ↦ ω) V ω C)
    (hT' : T' = diagEnd (fun c ↦ (ω c : ℂ)) + V')
    (hV' : ∀ s : Finset X, ↑s ⊆ S' → ∀ x y : EuclideanSpace ℂ s,
      ‖⟪x, compress s V' y⟫_ℂ‖ ≤ C * ‖x‖ * ‖y‖)
    (hTs : ∀ n, IsHermitianKernel (T n)) (hTs' : IsHermitianKernel T') (hfin : ∀ n, (S n).Finite)
    {δ : ℕ → ℝ} (hδ0 : ∀ n, 0 ≤ δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (hdiff : ∀ n (s : Finset X), ↑s ⊆ S' → ∀ x : EuclideanSpace ℂ s,
      |RCLike.re ⟪x, compress s (V n) x⟫_ℂ - RCLike.re ⟪x, compress s V' x⟫_ℂ| ≤
        δ n * energyNormSq ω x)
    (hout : ∀ n, ∀ c ∈ S', c ∉ S n → 1 ≤ δ n * ω c) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ᶠ n in atTop, |minMaxValue (T n) (S n) k - minMaxValue T' S' k| ≤ A * δ n := by
  have hC := h.bound_nonneg
  -- too few basis states
  by_cases hcard : (minMaxBounds T' S' k).Nonempty
  swap
  · refine ⟨0, le_rfl, .of_forall fun n ↦ ?_⟩
    have h1 : minMaxBounds (T n) (S n) k = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨s, hs, hc⟩ := exists_card_of_mem_minMaxBounds he
      exact hcard (minMaxBounds_nonempty T' (hs.trans (h.subset n)) hc)
    rw [minMaxValue, minMaxValue, h1, Set.not_nonempty_iff_eq_empty.mp hcard]
    simp
  set μ := minMaxValue T' S' k with hμ
  have hbdd : BddBelow (minMaxBounds T' S' k) := ⟨-C, fun _ he ↦ h.neg_le_of_mem_limit he⟩
  have hμC : -C ≤ μ := le_csInf hcard fun e he ↦ h.neg_le_of_mem_limit he
  set M := max C (|μ| + 1) with hM
  have hM0 : 0 ≤ M := hC.trans (le_max_left _ _)
  set Γ := M + C with hΓ
  have hΓ0 : 0 ≤ Γ := add_nonneg hM0 hC
  set G := 2 * (1 + Γ ^ 2) with hG
  have hG0 : 0 ≤ G := by positivity
  set A := 2 * (M * Γ + 2 * C * Γ + G) with hA
  have hA0 : 0 ≤ A := by positivity
  have hGA : G ≤ A := by
    have : 0 ≤ M * Γ + 2 * C * Γ := by positivity
    rw [hA]; linarith
  -- the quadratic forms are at least `-C`
  have hlow' (s : Finset X) (hs : ↑s ⊆ S') (x : EuclideanSpace ℂ s) :
      -C * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, compress s T' x⟫_ℂ := by
    rw [hT', compress_add_apply, inner_add_right, map_add, re_inner_compress_diagEnd_ofReal]
    have h1 := (abs_le.mp ((RCLike.abs_re_le_norm _).trans (hV' s hs x x))).1
    have h2 : 0 ≤ ∑ c : s, ω c * ‖x c‖ ^ 2 := Finset.sum_nonneg fun c _ ↦
      mul_nonneg (h.nonneg c) (sq_nonneg _)
    linarith
  have hlow (n : ℕ) (s : Finset X) (hs : ↑s ⊆ S') (x : EuclideanSpace ℂ s) :
      -C * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, compress s (T n) x⟫_ℂ := by
    rw [h.re_inner_eq]
    have h1 := (abs_le.mp ((RCLike.abs_re_le_norm _).trans (h.bound n s hs x x))).1
    have h2 : 0 ≤ ∑ c : s, ω c * ‖x c‖ ^ 2 := Finset.sum_nonneg fun c _ ↦
      mul_nonneg (h.nonneg c) (sq_nonneg _)
    linarith
  -- the difference of the forms
  have hforms (n : ℕ) (s : Finset X) (hs : ↑s ⊆ S') (x : EuclideanSpace ℂ s) :
      |RCLike.re ⟪x, compress s (T n) x⟫_ℂ - RCLike.re ⟪x, compress s T' x⟫_ℂ| ≤
        δ n * energyNormSq ω x := by
    rw [h.re_inner_eq, hT', compress_add_apply, inner_add_right, map_add,
      re_inner_compress_diagEnd_ofReal, add_sub_add_left_eq_sub]
    exact hdiff n s hs x
  refine ⟨A, hA0, ?_⟩
  obtain ⟨s₀, hs₀, hk₀⟩ := exists_card_of_mem_minMaxBounds hcard.some_mem
  filter_upwards [(Finset.eventually_all s₀).mpr fun c hc ↦ h.eventually_mem c (hs₀ hc),
    hδ.eventually (gt_mem_nhds (show 0 < 1 / (2 * (Γ + 1)) by positivity)),
    (h.tendsto_minMaxValue k).eventually (gt_mem_nhds (lt_add_one μ))] with n hn1 hn2 hn3
  have hδΓ : δ n * Γ ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hn2
    nlinarith [hδ0 n]
  have hbddn : BddBelow (minMaxBounds (T n) (S n) k) := ⟨-C, fun _ he ↦ h.neg_le_of_mem he⟩
  rw [abs_le]
  constructor
  · -- the eigenvectors of `T n` as trial vectors for the limit
    set t := (hfin n).toFinset with ht
    have htS : (t : Set X) = S n := (hfin n).coe_toFinset
    have htS' : (t : Set X) ⊆ S' := htS ▸ h.subset n
    have hkt : k < t.card := by
      have hsub : s₀ ⊆ t := fun c hc ↦ ((hfin n).mem_toFinset).mpr (hn1 c hc)
      have := Finset.card_le_card hsub
      omega
    obtain ⟨W, hW, hb⟩ := exists_eigenspace (hTs n) hkt (hlow n t htS')
    rw [htS] at hb
    set e := minMaxValue (T n) (S n) k with he
    have hne : (minMaxBounds (T n) (S n) k).Nonempty :=
      minMaxBounds_nonempty _ htS.subset hkt
    have heC : -C ≤ e := le_csInf hne fun e he ↦ h.neg_le_of_mem he
    have heM : max C |e| ≤ M := by
      refine max_le (le_max_left _ _) (abs_le.mpr ⟨?_, ?_⟩)
      · linarith [le_max_left C (|μ| + 1)]
      · linarith [le_max_right C (|μ| + 1), le_abs_self μ]
    have hmem : e + G * δ n ∈ minMaxBounds T' S' k := by
      refine ⟨t, W, htS', hW, fun x hx ↦ ?_⟩
      obtain ⟨h1, h2⟩ := hb x hx
      have h3 := energyNormSq_le (sum_sq_le_of_norm_le (h.eq_add n) hC (h.bound n t htS')
        (h2.trans (mul_le_mul_of_nonneg_right heM (norm_nonneg _))))
      have h4 := (abs_le.mp (hforms n t htS' x)).1
      have h5 := mul_le_mul_of_nonneg_left h3 (hδ0 n)
      nlinarith
    have h1 := csInf_le hbdd hmem
    have h2 := mul_le_mul_of_nonneg_right hGA (hδ0 n)
    change μ ≤ _ at h1
    linarith
  · -- the eigenvectors of the limit on a finite set as trial vectors for `T n`
    suffices ∀ η > 0, minMaxValue (T n) (S n) k ≤ μ + A * δ n + η by
      linarith [le_of_forall_pos_le_add this]
    intro η hη
    obtain ⟨e₀, ⟨t, W₀, htS', hW₀, hb₀⟩, hlt⟩ := exists_lt_of_csInf_lt hcard
      (show sInf (minMaxBounds T' S' k) < μ + min η 1 from
        lt_add_of_pos_right _ (lt_min hη one_pos))
    have hmem₀ : e₀ ∈ minMaxBounds T' (t : Set X) k := ⟨t, W₀, subset_rfl, hW₀, hb₀⟩
    have hkt : k < t.card := by
      have := Submodule.finrank_le W₀
      rw [hW₀, finrank_euclideanSpace, Fintype.card_coe] at this
      omega
    obtain ⟨W, hW, hb⟩ := exists_eigenspace hTs' hkt (hlow' t htS')
    set e := minMaxValue T' (t : Set X) k with he
    have he1 : μ ≤ e := minMaxValue_anti htS' hbdd ⟨_, hmem₀⟩
    have hbddt : BddBelow (minMaxBounds T' (t : Set X) k) := by
      refine hbdd.mono ?_
      rintro _ ⟨s, W, hs, h⟩
      exact ⟨s, W, hs.trans htS', h⟩
    have he2 : e ≤ μ + min η 1 := (csInf_le hbddt hmem₀).trans hlt.le
    have heM : |e| ≤ M := by
      refine (abs_le.mpr ⟨?_, ?_⟩ : |e| ≤ |μ| + 1).trans (le_max_right _ _)
      · linarith [neg_abs_le μ]
      · linarith [le_abs_self μ, min_le_right η 1]
    classical
    set r := t.filter (· ∈ S n) with hr
    have key (x : EuclideanSpace ℂ t) (hx : x ∈ W) :
        ‖x‖ ^ 2 ≤ 2 * ‖restrictAlong id r t x‖ ^ 2 ∧
          RCLike.re ⟪restrictAlong id r t x, compress r (T n) (restrictAlong id r t x)⟫_ℂ ≤
            (e + A * δ n) * ‖restrictAlong id r t x‖ ^ 2 := by
      obtain ⟨h1, h2⟩ := hb x hx
      have h3 := sum_sq_le_of_norm_le hT' hC (hV' t htS')
        (h2.trans (mul_le_mul_of_nonneg_right (max_le (le_max_left _ _) heM) (norm_nonneg _)))
      exact re_inner_restrictAlong_le hT' h.nonneg hC (hV' t htS') hM0 hΓ0 (hδ0 n) hδΓ
        (hforms n t htS') heM (fun c hc ↦ hout n c (htS' c.2) hc) h1 h3
    have hinjW : Function.Injective ((restrictAlong id r t).domRestrict W) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨x, hx⟩ h0
      have h1 := (key x hx).1
      rw [show restrictAlong id r t x = 0 from h0, norm_zero] at h1
      have : ‖x‖ = 0 := by nlinarith [norm_nonneg x]
      exact Subtype.ext (norm_eq_zero.mp this)
    have hmem : e + A * δ n ∈ minMaxBounds (T n) (S n) k := by
      refine ⟨r, W.map (restrictAlong id r t), fun c hc ↦ (Finset.mem_filter.mp hc).2, ?_, ?_⟩
      · rw [← hW, ← LinearMap.range_domRestrict]
        exact LinearMap.finrank_range_of_inj hinjW
      · rintro _ ⟨x, hx, rfl⟩
        exact (key x hx).2
    have h1 : minMaxValue (T n) (S n) k ≤ e + A * δ n := csInf_le hbddn hmem
    linarith [min_le_left η 1]

end LGT.Compression
