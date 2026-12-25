/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MinMaxLimit
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Convergence of ground states for a confining diagonal term plus bounded terms

In the situation of `LGTLean/Examples/MinMaxLimit.lean`, let the lowest min–max value `μ₀` of the
limit `T` be smaller than the next one, `μ₁`. Then there is a unit vector `ψ` of `ℓ²(X)`, unique up
to a phase, to which all vectors of almost lowest energy are close:

* `exists_groundState`: for every `ε` there is a `δ` such that every finitely supported unit vector
  `x` with `⟨x, T x⟩ ≤ μ₀ + δ` satisfies `‖θ x - ψ‖ ≤ ε` for some phase `θ`;
* `IsConfiningLimit.eventually_groundState`: the same holds for `T_n` in place of `T` for all large
  `n`, so that the ground states of `T_n` converge to `ψ` up to phases.

*Proof.* If unit vectors `x` and `y` have energies at most `μ₀ + δ` and the phase of `y` is chosen
with `⟨x, y⟩ ≥ 0`, then `x + y` and `x - y` are orthogonal, and the energy on their span is at most
`μ₀ + 8 δ / ‖x - y‖²`, so `‖x - y‖² ≤ 8 δ / (μ₁ - μ₀)`. A minimizing sequence is therefore a Cauchy
sequence up to phases.

This file mentions no gauge theory and moves together with `LGTLean/Examples/MinMaxLimit.lean`.
-/

open Filter Topology
open scoped InnerProductSpace ENNReal

namespace LGT.Compression

/-! ### Sequences that are Cauchy up to phases -/

section Phase

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- If two unit vectors have inner products at least `1/2` with a third one, and agree up to a phase
and an error `ε`, then they agree up to `5 ε`. -/
theorem norm_sub_le_of_inner {z x y : H} (hz : ‖z‖ = 1) (hy : ‖y‖ = 1) {r r' ε : ℝ}
    (hx' : ⟪z, x⟫_ℂ = r) (hy' : ⟪z, y⟫_ℂ = r') (hr : 0 ≤ r) (hr' : 1 / 2 ≤ r') {θ : ℂ}
    (hθ : ‖θ‖ = 1) (h : ‖x - θ • y‖ ≤ ε) : ‖x - y‖ ≤ 5 * ε := by
  have h1 : ‖(r : ℂ) - θ * r'‖ ≤ ε := by
    rw [← hx', ← hy', ← inner_smul_right, ← inner_sub_right]
    refine (norm_inner_le_norm _ _).trans ?_
    rwa [hz, one_mul]
  have h2 : |r - r'| ≤ ε := by
    refine le_trans ?_ h1
    have h3 := abs_norm_sub_norm_le (r : ℂ) (θ * r')
    rwa [norm_mul, hθ, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg (a := r') (by linarith)] at h3
  have h4 : ‖θ - 1‖ * r' ≤ 2 * ε := by
    have hnr : ‖(r' : ℂ)‖ = r' := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc ‖θ - 1‖ * r' = ‖((r : ℂ) - r') - (r - θ * r')‖ := by
          conv_lhs => rw [← hnr, ← norm_mul]
          congr 1
          ring
      _ ≤ ‖(r : ℂ) - r'‖ + ‖(r : ℂ) - θ * r'‖ := norm_sub_le _ _
      _ ≤ 2 * ε := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          linarith
  have h5 : ‖θ - 1‖ ≤ 4 * ε := by nlinarith [norm_nonneg (θ - 1)]
  calc ‖x - y‖ = ‖(x - θ • y) + (θ - 1) • y‖ := by congr 1; rw [sub_smul, one_smul]; abel
    _ ≤ ‖x - θ • y‖ + ‖(θ - 1) • y‖ := norm_add_le _ _
    _ ≤ 5 * ε := by rw [norm_smul, hy, mul_one]; linarith

/-- For two vectors there is a phase that makes their inner product nonnegative. -/
theorem exists_phase_inner (x y : H) : ∃ θ : ℂ, ‖θ‖ = 1 ∧ ⟪x, θ • y⟫_ℂ = (‖⟪x, y⟫_ℂ‖ : ℝ) := by
  obtain ⟨θ, h1, h2⟩ := RCLike.exists_norm_eq_mul_self ⟪x, y⟫_ℂ
  exact ⟨θ, h1, by rw [inner_smul_right]; exact h2.symm⟩

/-- **Unit vectors that form a Cauchy sequence up to phases converge up to phases.** -/
theorem exists_limit_of_cauchy_phase [CompleteSpace H] {w : ℕ → H} (hw : ∀ m, ‖w m‖ = 1)
    (hc : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∃ θ : ℂ, ‖θ‖ = 1 ∧ ‖w m - θ • w n‖ ≤ ε) :
    ∃ ψ : H, ‖ψ‖ = 1 ∧ ∃ θ : ℕ → ℂ, (∀ m, ‖θ m‖ = 1) ∧
      Tendsto (fun m ↦ θ m • w m) atTop (𝓝 ψ) := by
  obtain ⟨M, hM⟩ := hc (1 / 2) (by norm_num)
  choose θ h1 h2 using fun m ↦ exists_phase_inner (w M) (w m)
  have hunit (m) : ‖θ m • w m‖ = 1 := by rw [norm_smul, h1, hw, one_mul]
  have hhalf (m) (hm : m ≥ M) : 1 / 2 ≤ ‖⟪w M, w m⟫_ℂ‖ := by
    obtain ⟨η, hη, hle⟩ := hM M le_rfl m hm
    have h3 : ‖⟪w M, w M - η • w m⟫_ℂ‖ ≤ 1 / 2 := by
      refine (norm_inner_le_norm _ _).trans ?_
      rwa [hw, one_mul]
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hw] at h3
    have h4 := norm_sub_norm_le (1 : ℂ) (η * ⟪w M, w m⟫_ℂ)
    rw [norm_one, norm_mul, hη, one_mul] at h4
    have h5 : ‖(1 : ℂ) - η * ⟪w M, w m⟫_ℂ‖ ≤ 1 / 2 := by simpa using h3
    linarith
  have hcau : CauchySeq fun m ↦ θ m • w m := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hc (ε / 10) (by positivity)
    refine ⟨max N M, fun m hm n hn ↦ ?_⟩
    obtain ⟨η, hη, hle⟩ := hN m (le_of_max_le_left hm) n (le_of_max_le_left hn)
    have hθn : θ n ≠ 0 := fun h ↦ by have := h1 n; rw [h, norm_zero] at this; norm_num at this
    have h3 : ‖θ m • w m - (θ m * η * (θ n)⁻¹) • (θ n • w n)‖ ≤ ε / 10 := by
      rw [smul_smul, mul_assoc, mul_assoc, inv_mul_cancel₀ hθn, mul_one, mul_smul, ← smul_sub,
        norm_smul, h1, one_mul]
      exact hle
    have h4 := norm_sub_le_of_inner (hw M) (hunit n) (h2 m) (h2 n) (norm_nonneg _)
      (hhalf n (le_of_max_le_right hn))
      (show ‖θ m * η * (θ n)⁻¹‖ = 1 by rw [norm_mul, norm_mul, norm_inv, h1, h1, hη]; norm_num) h3
    rw [dist_eq_norm]
    linarith
  obtain ⟨ψ, hψ⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨ψ, tendsto_nhds_unique hψ.norm ?_, θ, h1, hψ⟩
  simp only [hunit]
  exact tendsto_const_nhds

end Phase

/-! ### Two vectors of almost lowest energy -/

section Gap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Two unit vectors with energies at most `μ₀ + δ` agree up to a phase and an error of order
`√δ`**, if the energy is at least `μ₀` and no two-dimensional space has all energies below `μ₁`. -/
theorem exists_phase_norm_sub_sq_le (A : Module.End ℂ H) {μ₀ μ₁ δ : ℝ} (hμ : μ₀ < μ₁)
    (h0 : ∀ w, μ₀ * ‖w‖ ^ 2 ≤ RCLike.re ⟪w, A w⟫_ℂ)
    (h1 : ∀ (W : Submodule ℂ H) (e : ℝ), Module.finrank ℂ W = 2 →
      (∀ w ∈ W, RCLike.re ⟪w, A w⟫_ℂ ≤ e * ‖w‖ ^ 2) → μ₁ ≤ e)
    {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxe : RCLike.re ⟪x, A x⟫_ℂ ≤ μ₀ + δ)
    (hye : RCLike.re ⟪y, A y⟫_ℂ ≤ μ₀ + δ) :
    ∃ θ : ℂ, ‖θ‖ = 1 ∧ ‖x - θ • y‖ ^ 2 ≤ 8 * δ / (μ₁ - μ₀) := by
  have hδ : 0 ≤ δ := by have := h0 x; rw [hx] at this; linarith
  obtain ⟨θ, hθ, hinner⟩ := exists_phase_inner x y
  refine ⟨θ, hθ, ?_⟩
  set r := ‖⟪x, y⟫_ℂ‖
  have hr : 0 ≤ r := norm_nonneg _
  set y' := θ • y with hy'
  have hy1 : ‖y'‖ = 1 := by rw [hy', norm_smul, hθ, hy, one_mul]
  -- the energy above `μ₀`
  let q : H → ℝ := fun w ↦ RCLike.re ⟪w, A w⟫_ℂ - μ₀ * ‖w‖ ^ 2
  have hq0 (w) : 0 ≤ q w := sub_nonneg.mpr (h0 w)
  have hqs (c : ℂ) (w : H) : q (c • w) = ‖c‖ ^ 2 * q w := by
    simp only [q]
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', norm_smul,
      ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.re_ofReal_mul, RCLike.re_to_complex]
    ring
  have hqp (v w : H) : q (v + w) + q (v - w) = 2 * q v + 2 * q w := by
    have hn := parallelogram_law_with_norm ℂ v w
    simp only [q, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right]
    linear_combination (-μ₀) * hn
  have hqx : q x ≤ δ := by simp only [q]; rw [hx]; linarith
  have hqy : q y' ≤ δ := by
    rw [hy', hqs, hθ]; simp only [q]; rw [hy]; linarith
  by_cases hv : x - y' = 0
  · rw [hv, norm_zero]
    rw [zero_pow two_ne_zero]
    exact div_nonneg (by positivity) (sub_pos.mpr hμ).le
  have hsum := hqp x y'
  have hu4 : q (x + y') ≤ 4 * δ := by linarith [hq0 (x - y')]
  have hv4 : q (x - y') ≤ 4 * δ := by linarith [hq0 (x + y')]
  have hyx : ⟪y', x⟫_ℂ = (r : ℂ) := by
    rw [← inner_conj_symm, hinner, Complex.conj_ofReal]
  have hxx : ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx]; simp
  have hyy : ⟪y', y'⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hy1]; simp
  have horth : ⟪x + y', x - y'⟫_ℂ = 0 := by
    rw [inner_add_left, inner_sub_right, inner_sub_right, hxx, hyy, hyx, hinner]
    ring
  have hnu : ‖x + y'‖ ^ 2 = 2 + 2 * r := by
    rw [@norm_add_sq ℂ, hx, hy1, hinner, RCLike.re_to_complex, Complex.ofReal_re]; ring
  have hnv : ‖x - y'‖ ^ 2 = 2 - 2 * r := by
    rw [@norm_sub_sq ℂ, hx, hy1, hinner, RCLike.re_to_complex, Complex.ofReal_re]; ring
  have hu : x + y' ≠ 0 := fun h ↦ by rw [h, norm_zero] at hnu; linarith
  have hvpos : 0 < ‖x - y'‖ ^ 2 := by positivity
  have hli : LinearIndependent ℂ ![x + y', x - y'] := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℂ) ?_ ?_
    · intro i; fin_cases i
      · exact hu
      · exact hv
    · intro i i' hii
      fin_cases i <;> fin_cases i'
      · exact absurd rfl hii
      · exact horth
      · exact inner_eq_zero_symm.mp horth
      · exact absurd rfl hii
  have hfin : Module.finrank ℂ (Submodule.span ℂ {x + y', x - y'}) = 2 := by
    have := finrank_span_eq_card hli
    rwa [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, Fintype.card_fin] at this
  have hbound := h1 _ (μ₀ + 8 * δ / ‖x - y'‖ ^ 2) hfin fun w hw ↦ by
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw
    have h2 := hqp (a • (x + y')) (b • (x - y'))
    have h3 := hq0 (a • (x + y') - b • (x - y'))
    rw [hqs, hqs] at h2
    have h4 : ‖a • (x + y') + b • (x - y')‖ ^ 2 =
        ‖a‖ ^ 2 * ‖x + y'‖ ^ 2 + ‖b‖ ^ 2 * ‖x - y'‖ ^ 2 := by
      rw [@norm_add_sq ℂ, inner_smul_left, inner_smul_right, horth, norm_smul, norm_smul]
      simp [mul_pow]
    have h5 : ‖a‖ ^ 2 * ‖x - y'‖ ^ 2 ≤ ‖a‖ ^ 2 * ‖x + y'‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h6 : q (a • (x + y') + b • (x - y')) ≤ 8 * δ * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hu4 (sq_nonneg ‖a‖),
        mul_le_mul_of_nonneg_left hv4 (sq_nonneg ‖b‖)]
    have h7 : 8 * δ * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤
        8 * δ / ‖x - y'‖ ^ 2 * ‖a • (x + y') + b • (x - y')‖ ^ 2 := by
      rw [h4, div_mul_eq_mul_div, le_div_iff₀ hvpos, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    have h8 := h6.trans h7
    simp only [q] at h8
    linarith
  rw [le_div_iff₀ (sub_pos.mpr hμ)]
  have : μ₁ - μ₀ ≤ 8 * δ / ‖x - y'‖ ^ 2 := by linarith
  rwa [le_div_iff₀ hvpos, mul_comm] at this

end Gap

/-! ### Vectors on finite sets of basis states as vectors of `ℓ²(X)` -/

section L2

variable {X : Type*} [DecidableEq X]

/-- The wave function on all basis states that agrees with `x` on `s` and vanishes elsewhere. -/
noncomputable def toL2 (s : Finset X) : EuclideanSpace ℂ s →ₗ[ℂ] lp (fun _ : X ↦ ℂ) 2 where
  toFun x := ∑ c : s, lp.single 2 (c : X) (x c)
  map_add' x y := by simp [← Finset.sum_add_distrib]
  map_smul' a x := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [show (a • x) c = a • x c from rfl]
    exact lp.single_smul _ _ _ _

theorem toL2_apply (s : Finset X) (x : EuclideanSpace ℂ s) (c : X) :
    toL2 s x c = if h : c ∈ s then x ⟨c, h⟩ else 0 := by
  change (∑ c' : s, lp.single 2 (c' : X) (x c') : lp (fun _ : X ↦ ℂ) 2) c = _
  rw [lp.coeFn_sum, Finset.sum_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨c, h⟩]
    · simp
    · intro c' _ hc'
      rw [lp.single_apply_ne]
      exact fun h' ↦ hc' (Subtype.ext h'.symm)
    · simp
  · refine Finset.sum_eq_zero fun c' _ ↦ ?_
    rw [lp.single_apply_ne]
    rintro rfl
    exact h c'.2

theorem norm_toL2 (s : Finset X) (x : EuclideanSpace ℂ s) : ‖toL2 s x‖ = ‖x‖ := by
  have h := lp.norm_sum_single (E := fun _ : X ↦ ℂ) (p := 2) (by norm_num)
    (fun c ↦ if h : c ∈ s then x ⟨c, h⟩ else 0) s
  have h1 : ∑ i ∈ s, lp.single (E := fun _ : X ↦ ℂ) 2 i (if h : i ∈ s then x ⟨i, h⟩ else 0) =
      toL2 s x := by
    rw [← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [dite_eq_left c.2]
  rw [h1] at h
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [h, EuclideanSpace.norm_sq_eq, ← Finset.sum_coe_sort s]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [dite_eq_left c.2]

/-- Enlarging the set of basis states does not change the wave function. -/
theorem toL2_embedAlong {s u : Finset X} (h : ∀ c ∈ s, id c ∈ u) (x : EuclideanSpace ℂ s) :
    toL2 u (embedAlong id s u x) = toL2 s x := by
  ext c
  rw [toL2_apply, toL2_apply]
  by_cases hu : c ∈ u
  · rw [dite_eq_left hu, embedAlong_apply]
    split_ifs with hs
    · rw [Finset.sum_eq_single ⟨c, hs⟩]
      · simp
      · intro c' _ hc'
        exact ite_eq_right fun h' ↦ hc' (Subtype.ext h')
      · simp
    · refine Finset.sum_eq_zero fun c' _ ↦ ite_eq_right ?_
      rintro rfl
      exact hs c'.2
  · rw [dite_eq_right hu, dite_eq_right fun hs ↦ hu (h c hs)]

end L2

/-! ### The ground state of the limit -/

section GroundState

variable {X : Type*} [DecidableEq X] {T : ℕ → Module.End ℂ (X →₀ ℂ)} {T' : Module.End ℂ (X →₀ ℂ)}
  {S : ℕ → Set X} {S' : Set X} {ω : ℕ → X → ℝ} {V : ℕ → Module.End ℂ (X →₀ ℂ)} {L : X → ℝ} {C : ℝ}

/-- **`ψ` is the ground state of `T` on `S`, unique up to a phase**: a unit vector of `ℓ²(X)` to
which all finitely supported unit vectors on `S` of almost lowest energy are close, up to a
phase. -/
def IsUniqueGroundState (T : Module.End ℂ (X →₀ ℂ)) (S : Set X) (ψ : lp (fun _ : X ↦ ℂ) 2) :
    Prop :=
  ‖ψ‖ = 1 ∧ ∀ ε > 0, ∃ δ > 0, ∀ s : Finset X, ↑s ⊆ S → ∀ x : EuclideanSpace ℂ s, ‖x‖ = 1 →
    RCLike.re ⟪x, compress s T x⟫_ℂ ≤ minMaxValue T S 0 + δ →
      ∃ θ : ℂ, ‖θ‖ = 1 ∧ ‖θ • toL2 s x - ψ‖ ≤ ε

/-- The lowest min–max value bounds the quadratic form from below. -/
theorem minMaxValue_zero_mul_le {S : Set X} (hb : BddBelow (minMaxBounds T' S 0)) {s : Finset X}
    (hs : ↑s ⊆ S) (x : EuclideanSpace ℂ s) :
    minMaxValue T' S 0 * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, compress s T' x⟫_ℂ := by
  by_cases hx : x = 0
  · simp [hx]
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  rw [← le_div_iff₀ hpos]
  refine csInf_le hb ⟨s, Submodule.span ℂ {x}, hs, finrank_span_singleton hx, fun w hw ↦ ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
  rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', norm_smul,
    ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.re_ofReal_mul, RCLike.re_to_complex]
  refine le_of_eq ?_
  field_simp

/-- A quadratic form does not change when the set of basis states is enlarged. -/
theorem inner_compress_embedAlong {s u : Finset X} (h : ∀ c ∈ s, id c ∈ u)
    (A : Module.End ℂ (X →₀ ℂ)) (x : EuclideanSpace ℂ s) :
    ⟪embedAlong id s u x, compress u A (embedAlong id s u x)⟫_ℂ = ⟪x, compress s A x⟫_ℂ := by
  rw [inner_embedAlong_compress h, ← compress_eq_compressAlong]

/-- Two finitely supported unit vectors of almost lowest energy agree up to a phase. -/
theorem exists_phase_toL2 {S : Set X} (hb : BddBelow (minMaxBounds T' S 0))
    (hb1 : BddBelow (minMaxBounds T' S 1)) (hgap : minMaxValue T' S 0 < minMaxValue T' S 1) {δ : ℝ}
    {s r : Finset X} (hs : ↑s ⊆ S) (hr : ↑r ⊆ S) {x : EuclideanSpace ℂ s} {y : EuclideanSpace ℂ r}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxe : RCLike.re ⟪x, compress s T' x⟫_ℂ ≤ minMaxValue T' S 0 + δ)
    (hye : RCLike.re ⟪y, compress r T' y⟫_ℂ ≤ minMaxValue T' S 0 + δ) :
    ∃ θ : ℂ, ‖θ‖ = 1 ∧ ‖toL2 s x - θ • toL2 r y‖ ^ 2 ≤
      8 * δ / (minMaxValue T' S 1 - minMaxValue T' S 0) := by
  have hsu : ∀ c ∈ s, id c ∈ s ∪ r := fun c hc ↦ Finset.mem_union_left _ hc
  have hru : ∀ c ∈ r, id c ∈ s ∪ r := fun c hc ↦ Finset.mem_union_right _ hc
  have hu : ((s ∪ r : Finset X) : Set X) ⊆ S := by
    rw [Finset.coe_union]; exact Set.union_subset hs hr
  obtain ⟨θ, hθ, hle⟩ := exists_phase_norm_sub_sq_le (compress (s ∪ r) T') hgap
    (minMaxValue_zero_mul_le hb hu)
    (fun W e hW he ↦ csInf_le hb1 ⟨s ∪ r, W, hu, hW, he⟩)
    (x := embedAlong id s _ x) (y := embedAlong id r _ y)
    (by rw [norm_embedAlong hsu (Set.injOn_id _), hx])
    (by rw [norm_embedAlong hru (Set.injOn_id _), hy])
    (by rwa [inner_compress_embedAlong hsu]) (by rwa [inner_compress_embedAlong hru])
  refine ⟨θ, hθ, ?_⟩
  rwa [← toL2_embedAlong hsu, ← toL2_embedAlong hru, ← map_smul, ← map_sub, norm_toL2]

/-- If the two lowest min–max values differ, there are Rayleigh bounds. -/
theorem minMaxBounds_zero_nonempty_of_lt {S : Set X}
    (hgap : minMaxValue T' S 0 < minMaxValue T' S 1) : (minMaxBounds T' S 0).Nonempty := by
  by_contra h0
  have h1 : minMaxBounds T' S 1 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro e he
    obtain ⟨s, hs, hcard⟩ := exists_card_of_mem_minMaxBounds he
    exact h0 (minMaxBounds_nonempty T' hs (by omega))
  rw [minMaxValue, minMaxValue, Set.not_nonempty_iff_eq_empty.mp h0, h1] at hgap
  exact lt_irrefl _ hgap

/-- There are finitely supported unit vectors of almost lowest energy. -/
theorem exists_unit_le {S : Set X} (hne : (minMaxBounds T' S 0).Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (s : Finset X) (x : EuclideanSpace ℂ s), ↑s ⊆ S ∧ ‖x‖ = 1 ∧
      RCLike.re ⟪x, compress s T' x⟫_ℂ ≤ minMaxValue T' S 0 + δ := by
  obtain ⟨e, ⟨s, W, hs, hW, he⟩, hlt⟩ := exists_lt_of_csInf_lt hne
    (show sInf (minMaxBounds T' S 0) < minMaxValue T' S 0 + δ from lt_add_of_pos_right _ hδ)
  have hW0 : W ≠ ⊥ := by rintro rfl; simp at hW
  obtain ⟨x, hx, hx0⟩ := W.exists_mem_ne_zero_of_ne_bot hW0
  have hn : ‖((‖x‖⁻¹ : ℝ) : ℂ) • x‖ = 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
  refine ⟨s, _, hs, hn, ?_⟩
  have := he _ (W.smul_mem ((‖x‖⁻¹ : ℝ) : ℂ) hx)
  rw [hn] at this
  linarith

/-- **Existence of the ground state** of an operator with bounded below quadratic form whose lowest
min–max value is isolated. -/
theorem exists_isUniqueGroundState {S : Set X} (hb : BddBelow (minMaxBounds T' S 0))
    (hb1 : BddBelow (minMaxBounds T' S 1)) (hgap : minMaxValue T' S 0 < minMaxValue T' S 1) :
    ∃ ψ, IsUniqueGroundState T' S ψ := by
  set μ := minMaxValue T' S 0 with hμ
  set γ := minMaxValue T' S 1 - μ with hγ
  have hγ0 : 0 < γ := sub_pos.mpr hgap
  have hne := minMaxBounds_zero_nonempty_of_lt hgap
  -- a minimizing sequence
  have hmin (m : ℕ) := exists_unit_le hne (show 0 < 1 / ((m : ℝ) + 1) by positivity)
  choose s x hs hx hxe using hmin
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ m ≥ N, 1 / ((m : ℝ) + 1) ≤ γ * ε ^ 2 / 8 := by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show 0 < γ * ε ^ 2 / 8 by positivity)
    refine ⟨N, fun m hm ↦ le_trans ?_ hN.le⟩
    have : (N : ℝ) ≤ m := by exact_mod_cast hm
    gcongr
  have hclose {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ≤ γ * ε ^ 2 / 8) {a : ℝ} (ha : a ^ 2 ≤ 8 * δ / γ)
      (ha0 : 0 ≤ a) : a ≤ ε := by
    refine (sq_le_sq₀ ha0 hε.le).mp (ha.trans ?_)
    rw [div_le_iff₀ hγ0]
    linarith
  obtain ⟨ψ, hψ, θ, hθ, hlim⟩ := exists_limit_of_cauchy_phase
    (w := fun m ↦ toL2 (s m) (x m)) (fun m ↦ by rw [norm_toL2, hx]) fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hsmall ε hε
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      obtain ⟨η, hη, hle⟩ := exists_phase_toL2 (δ := γ * ε ^ 2 / 8) hb hb1 hgap (hs m) (hs n)
        (hx m) (hx n) ((hxe m).trans (by linarith [hN m hm]))
        ((hxe n).trans (by linarith [hN n hn]))
      exact ⟨η, hη, hclose hε le_rfl hle (norm_nonneg _)⟩
  refine ⟨ψ, hψ, fun ε hε ↦ ⟨γ * (ε / 2) ^ 2 / 8, by positivity, fun r hr y hy hye ↦ ?_⟩⟩
  obtain ⟨N, hN⟩ := hsmall (ε / 2) (half_pos hε)
  obtain ⟨m, hm, hmN⟩ := (((Metric.tendsto_nhds.mp hlim) (ε / 2) (half_pos hε)).and
    (eventually_ge_atTop N)).exists
  obtain ⟨η, hη, hle⟩ := exists_phase_toL2 hb hb1 hgap (hs m) hr (hx m) hy
    ((hxe m).trans (by linarith [hN m hmN])) hye
  have h1 := hclose (half_pos hε) le_rfl hle (norm_nonneg _)
  refine ⟨θ m * η, by rw [norm_mul, hθ, hη, one_mul], ?_⟩
  rw [dist_eq_norm] at hm
  calc ‖(θ m * η) • toL2 r y - ψ‖
      = ‖(θ m • toL2 (s m) (x m) - ψ) - θ m • (toL2 (s m) (x m) - η • toL2 r y)‖ := by
        rw [smul_sub, smul_smul]; congr 1; abel
    _ ≤ ‖θ m • toL2 (s m) (x m) - ψ‖ + ‖θ m • (toL2 (s m) (x m) - η • toL2 r y)‖ :=
        norm_sub_le _ _
    _ ≤ ε := by rw [norm_smul, hθ, one_mul]; linarith

/-- **The ground states of `T_n` converge to the ground state of the limit**, up to phases: for
every `ε` there is a `δ` such that for all large `n` every finitely supported unit vector on `S n`
whose energy exceeds the lowest min–max value of `T_n` by at most `δ` is within `ε` of `ψ` after
multiplication by a phase. -/
theorem IsConfiningLimit.eventually_groundState (h : IsConfiningLimit T T' S S' ω V L C)
    {ψ : lp (fun _ : X ↦ ℂ) 2} (hψ : IsUniqueGroundState T' S' ψ)
    (hne : (minMaxBounds T' S' 0).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ s : Finset X, ↑s ⊆ S n → ∀ x : EuclideanSpace ℂ s, ‖x‖ = 1 →
      RCLike.re ⟪x, compress s (T n) x⟫_ℂ ≤ minMaxValue (T n) (S n) 0 + δ →
        ∃ θ : ℂ, ‖θ‖ = 1 ∧ ‖θ • toL2 s x - ψ‖ ≤ ε := by
  set μ := minMaxValue T' S' 0 with hμ
  have hμC : -C ≤ μ := le_csInf hne fun e he ↦ h.neg_le_of_mem_limit he
  obtain ⟨δ, hδ, hclose⟩ := hψ.2 (ε / 2) (half_pos hε)
  set ε' := min (δ / 2) (ε / 4) with hε'
  have hε'0 : 0 < ε' := lt_min (half_pos hδ) (by positivity)
  obtain ⟨t, htS, hev⟩ := h.exists_window (μ + δ / 2) hε'0
  refine ⟨δ / 4, by positivity, ?_⟩
  filter_upwards [hev, (h.tendsto_minMaxValue 0).eventually
    (gt_mem_nhds (show μ < μ + δ / 4 by linarith))] with n hn hμn s hs x hx hxe
  obtain ⟨h1, h2, h3⟩ := hn (μ + δ / 2) (by linarith) le_rfl s hs x (by rw [hx]; linarith)
  have hsu : ∀ c ∈ s, id c ∈ s ∪ t := fun c hc ↦ Finset.mem_union_left _ hc
  have htu : ∀ c ∈ t, id c ∈ s ∪ t := fun c hc ↦ Finset.mem_union_right _ hc
  set w := restrictAlong id t (s ∪ t) (embedAlong id s (s ∪ t) x)
  rw [hx] at h1 h3
  have hw0 : 0 < ‖w‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    rw [h0, norm_zero] at h1
    norm_num at h1
  have h4 : ‖toL2 s x - toL2 t w‖ ≤ ε' := by
    rw [← toL2_embedAlong hsu, ← toL2_embedAlong htu, ← map_sub, norm_toL2]
    linarith
  -- the normalized window part
  set v := ((‖w‖⁻¹ : ℝ) : ℂ) • w with hv
  have hv1 : ‖v‖ = 1 := by
    rw [hv, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
  have hve : RCLike.re ⟪v, compress t T' v⟫_ℂ ≤ μ + δ := by
    rw [hv, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul',
      ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.norm_real,
      norm_inv, norm_norm, inv_pow, inv_mul_le_iff₀ (by positivity)]
    refine h2.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (mul_comm _ _))
    linarith [min_le_left (δ / 2) (ε / 4)]
  have h5 : ‖toL2 t w - toL2 t v‖ ≤ ε' := by
    have h6 : w - v = ((1 - ‖w‖⁻¹ : ℝ) : ℂ) • w := by
      rw [hv]; push_cast; rw [sub_smul, one_smul]
    have h9 : |1 - ‖w‖⁻¹| * ‖w‖ = |‖w‖ - 1| := by
      calc |1 - ‖w‖⁻¹| * ‖w‖ = |1 - ‖w‖⁻¹| * |‖w‖| := by rw [abs_of_pos hw0]
        _ = |‖w‖ - 1| := by rw [← abs_mul, sub_mul, one_mul, inv_mul_cancel₀ hw0.ne']
    rw [← map_sub, norm_toL2, h6, norm_smul, Complex.norm_real, Real.norm_eq_abs, h9]
    have h7 := abs_norm_sub_norm_le (toL2 s x) (toL2 t w)
    rw [norm_toL2, norm_toL2, hx, abs_sub_comm] at h7
    exact h7.trans h4
  obtain ⟨θ, hθ, h8⟩ := hclose t htS v hv1 hve
  refine ⟨θ, hθ, ?_⟩
  calc ‖θ • toL2 s x - ψ‖ = ‖θ • (toL2 s x - toL2 t w) + θ • (toL2 t w - toL2 t v) +
        (θ • toL2 t v - ψ)‖ := by rw [smul_sub, smul_sub]; congr 1; abel
    _ ≤ ‖θ • (toL2 s x - toL2 t w)‖ + ‖θ • (toL2 t w - toL2 t v)‖ + ‖θ • toL2 t v - ψ‖ :=
        norm_add₃_le
    _ ≤ ε := by
        rw [norm_smul, norm_smul, hθ, one_mul, one_mul]
        linarith [min_le_right (δ / 2) (ε / 4)]

/-! ### The eigenvalue equation -/

/-- For a symmetric operator with energies at least `μ`, a vector `z` of energy at most
`μ ‖z‖² + t²` is an approximate eigenvector. -/
theorem norm_inner_sub_le_of_energy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : Module.End ℂ H} (hA : A.IsSymmetric) {μ t : ℝ} (ht : 0 < t)
    (h0 : ∀ w, μ * ‖w‖ ^ 2 ≤ RCLike.re ⟪w, A w⟫_ℂ) {z : H}
    (hz : RCLike.re ⟪z, A z⟫_ℂ ≤ μ * ‖z‖ ^ 2 + t ^ 2) (f : H) :
    ‖⟪z, A f⟫_ℂ - μ * ⟪z, f⟫_ℂ‖ ≤ t * (1 + (RCLike.re ⟪f, A f⟫_ℂ - μ * ‖f‖ ^ 2)) := by
  obtain ⟨θ, hθ, hβ⟩ := RCLike.exists_norm_eq_mul_self (⟪z, A f⟫_ℂ - μ * ⟪z, f⟫_ℂ)
  set β := ⟪z, A f⟫_ℂ - μ * ⟪z, f⟫_ℂ with hβd
  set c : ℂ := (t : ℂ) * θ with hc
  have hcn : ‖c‖ ^ 2 = t ^ 2 := by
    rw [hc, norm_mul, hθ, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h1 := h0 (z - c • f)
  have hre : RCLike.re (c * β) = t * ‖β‖ := by
    rw [hc, mul_assoc, ← hβ]
    simp
  have hconj (a b : H) : RCLike.re ((starRingEnd ℂ) c * ⟪b, a⟫_ℂ) = RCLike.re (c * ⟪a, b⟫_ℂ) := by
    rw [← inner_conj_symm, ← map_mul, RCLike.conj_re]
  have hE : RCLike.re ⟪z - c • f, A (z - c • f)⟫_ℂ = RCLike.re ⟪z, A z⟫_ℂ -
      2 * RCLike.re (c * ⟪z, A f⟫_ℂ) + ‖c‖ ^ 2 * RCLike.re ⟪f, A f⟫_ℂ := by
    have h2 : RCLike.re ((starRingEnd ℂ) c * ⟪f, A z⟫_ℂ) = RCLike.re (c * ⟪z, A f⟫_ℂ) := by
      rw [← hA f z, hconj]
    have h3 : RCLike.re ((starRingEnd ℂ) c * (c * ⟪f, A f⟫_ℂ)) =
        ‖c‖ ^ 2 * RCLike.re ⟪f, A f⟫_ℂ := by
      rw [← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex,
        Complex.re_ofReal_mul, RCLike.re_to_complex]
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_smul_right, map_sub, map_sub, map_sub, h2, h3]
    ring
  have hN : ‖z - c • f‖ ^ 2 = ‖z‖ ^ 2 - 2 * RCLike.re (c * ⟪z, f⟫_ℂ) + ‖c‖ ^ 2 * ‖f‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, mul_pow]
  have hβre : RCLike.re (c * β) = RCLike.re (c * ⟪z, A f⟫_ℂ) - μ * RCLike.re (c * ⟪z, f⟫_ℂ) := by
    rw [hβd, mul_sub, map_sub, show c * ((μ : ℂ) * ⟪z, f⟫_ℂ) = (μ : ℂ) * (c * ⟪z, f⟫_ℂ) by ring]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  rw [hE, hN, hcn] at h1
  have h4 : 2 * (t * ‖β‖) ≤ t ^ 2 * (1 + (RCLike.re ⟪f, A f⟫_ℂ - μ * ‖f‖ ^ 2)) := by
    rw [← hre, hβre]
    linarith
  have h5 : t * ‖β‖ ≤ t * (t * (1 + (RCLike.re ⟪f, A f⟫_ℂ - μ * ‖f‖ ^ 2))) := by
    have : 0 ≤ t * ‖β‖ := by positivity
    nlinarith
  exact le_of_mul_le_mul_left h5 ht

/-- The ground state vanishes outside the given set of basis states. -/
theorem IsUniqueGroundState.apply_eq_zero {S : Set X} {ψ : lp (fun _ : X ↦ ℂ) 2}
    (hψ : IsUniqueGroundState T' S ψ) (hne : (minMaxBounds T' S 0).Nonempty) {c : X} (hc : c ∉ S) :
    ψ c = 0 := by
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, h⟩ := hψ.2 ε hε
  obtain ⟨s, x, hs, hx, hxe⟩ := exists_unit_le hne hδ
  obtain ⟨θ, -, hle⟩ := h s hs x hx hxe
  have h1 := (lp.norm_apply_le_norm two_ne_zero (θ • toL2 s x - ψ) c).trans hle
  have h0 : toL2 s x c = 0 := by
    rw [toL2_apply]
    exact dite_eq_right fun h ↦ hc (hs h)
  have h2 : (θ • toL2 s x - ψ) c = -ψ c := by
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, h0, smul_zero, zero_sub]
  rw [h2, norm_neg] at h1
  linarith

/-- **The ground state satisfies the eigenvalue equation** of the compression of `T` to `S`: for
every basis state `c` of `S`, `⟨ψ, T c⟩ = μ₀ ⟨ψ, c⟩`, where only the finitely many components of
`T c` in `S` occur. -/
theorem IsUniqueGroundState.sum_eq {S : Set X} {ψ : lp (fun _ : X ↦ ℂ) 2}
    (hψ : IsUniqueGroundState T' S ψ) (hb : BddBelow (minMaxBounds T' S 0))
    (hne : (minMaxBounds T' S 0).Nonempty) (hT : IsHermitianKernel T') {c : X} (hc : c ∈ S)
    {F : Finset X} (hF : ↑F ⊆ S) (hcF : ∀ c' ∈ S, T' (Finsupp.single c 1) c' ≠ 0 → c' ∈ F) :
    ∑ c' ∈ F, star (ψ c') * T' (Finsupp.single c 1) c' = minMaxValue T' S 0 * star (ψ c) := by
  set μ := minMaxValue T' S 0 with hμ
  let Λ : lp (fun _ : X ↦ ℂ) 2 → ℂ := fun φ ↦
    ∑ c' ∈ F, star (φ c') * T' (Finsupp.single c 1) c' - μ * star (φ c)
  set K := ∑ c' ∈ F, ‖T' (Finsupp.single c 1) c'‖ + |μ| with hK
  have hK0 : 0 ≤ K := by positivity
  have hsub (φ χ : lp (fun _ : X ↦ ℂ) 2) : Λ (φ - χ) = Λ φ - Λ χ := by
    simp only [Λ, lp.coeFn_sub, Pi.sub_apply, star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  have hsmul (θ : ℂ) (φ : lp (fun _ : X ↦ ℂ) 2) : Λ (θ • φ) = star θ * Λ φ := by
    simp only [Λ, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, star_mul', mul_sub, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · ring
  have hΛ (φ : lp (fun _ : X ↦ ℂ) 2) : ‖Λ φ‖ ≤ K * ‖φ‖ := by
    have hφ (c' : X) : ‖φ c'‖ ≤ ‖φ‖ := lp.norm_apply_le_norm two_ne_zero φ c'
    refine (norm_sub_le _ _).trans ?_
    rw [hK, add_mul, Finset.sum_mul]
    refine add_le_add ((norm_sum_le _ _).trans (Finset.sum_le_sum fun c' _ ↦ ?_)) ?_
    · rw [norm_mul, norm_star, mul_comm]
      exact mul_le_mul_of_nonneg_left (hφ c') (norm_nonneg _)
    · rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hφ c) (abs_nonneg _)
  -- the energy of the basis state `c`
  set κ := 1 + |RCLike.re (T' (Finsupp.single c 1) c) - μ| with hκ
  have hκ0 : 0 < κ := by positivity
  have hsmall (s : Finset X) (hs : ↑s ⊆ S) (x : EuclideanSpace ℂ s) (hx : ‖x‖ = 1) {t : ℝ}
      (ht : 0 < t) (hxe : RCLike.re ⟪x, compress s T' x⟫_ℂ ≤ μ + t ^ 2) :
      ‖Λ (toL2 s x)‖ ≤ t * κ := by
    set u := s ∪ insert c F with hu
    have huS : (u : Set X) ⊆ S := by
      rw [hu, Finset.coe_union, Finset.coe_insert]
      exact Set.union_subset hs (Set.insert_subset hc hF)
    have hsu : ∀ c ∈ s, id c ∈ u := fun c hc ↦ Finset.mem_union_left _ hc
    have hcu : c ∈ u := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
    have hFu : F ⊆ u := fun c' h ↦ Finset.mem_union_right _ (Finset.mem_insert_of_mem h)
    set z := embedAlong id s u x with hz
    set f : EuclideanSpace ℂ u := EuclideanSpace.single ⟨c, hcu⟩ 1 with hf
    have hz1 : ‖z‖ = 1 := by rw [hz, norm_embedAlong hsu (Set.injOn_id _), hx]
    have hcomp (c' : u) : compress u T' f c' = T' (Finsupp.single c 1) c' := by
      rw [compress_apply, Finset.sum_eq_single ⟨c, hcu⟩]
      · simp [hf]
      · intro b _ hb; simp [hf, hb]
      · simp
    have hzc (c' : X) (h : c' ∈ u) : toL2 s x c' = z ⟨c', h⟩ := by
      rw [← toL2_embedAlong hsu, toL2_apply, dite_eq_left h]
    have h1 := norm_inner_sub_le_of_energy (A := compress u T') (μ := μ) (t := t) (z := z)
      (by rw [compress_eq_compressAlong]; exact isSymmetric_compressAlong id hT) ht
      (minMaxValue_zero_mul_le hb huS)
      (by rw [hz1, hz, inner_compress_embedAlong hsu]; linarith) f
    have h2 : ⟪z, compress u T' f⟫_ℂ - μ * ⟪z, f⟫_ℂ = Λ (toL2 s x) := by
      simp only [Λ]
      congr 1
      · rw [PiLp.inner_apply]
        simp only [hcomp, RCLike.inner_apply]
        rw [Finset.sum_subset hFu fun c' hc' hcF' ↦ by
          rw [not_not.mp (mt (hcF c' (huS hc')) hcF'), mul_zero], ← Finset.sum_coe_sort u]
        refine Finset.sum_congr rfl fun c' _ ↦ ?_
        rw [hzc c' c'.2, mul_comm]
        rfl
      · rw [hf, EuclideanSpace.inner_single_right, one_mul, hzc c hcu]
        rfl
    have h3 : RCLike.re ⟪f, compress u T' f⟫_ℂ - μ * ‖f‖ ^ 2 =
        RCLike.re (T' (Finsupp.single c 1) c) - μ := by
      have hf1 : ‖f‖ = 1 := by simp [hf]
      have hf2 : ⟪f, compress u T' f⟫_ℂ = T' (Finsupp.single c 1) c := by
        rw [← hcomp ⟨c, hcu⟩]
        conv_lhs => rw [hf]
        rw [EuclideanSpace.inner_single_left, map_one, one_mul]
      rw [hf1, hf2, one_pow, mul_one]
    rw [h2, h3] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ ht.le)
    rw [hκ]
    linarith [le_abs_self (RCLike.re (T' (Finsupp.single c 1) c) - μ)]
  have hzero : Λ ψ = 0 := by
    rw [← norm_le_zero_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, h⟩ := hψ.2 (ε / (2 * (K + 1))) (by positivity)
    set t := min (√δ) (ε / (2 * κ)) with ht
    have ht0 : 0 < t := lt_min (Real.sqrt_pos.mpr hδ) (by positivity)
    have htδ : t ^ 2 ≤ δ := by
      calc t ^ 2 ≤ √δ ^ 2 := pow_le_pow_left₀ ht0.le (min_le_left _ _) 2
        _ = δ := Real.sq_sqrt hδ.le
    obtain ⟨s, x, hs, hx, hxe⟩ := exists_unit_le hne (show 0 < t ^ 2 by positivity)
    obtain ⟨θ, hθ, hle⟩ := h s hs x hx (hxe.trans (by linarith))
    have h1 := hsmall s hs x hx ht0 hxe
    have h2 : t * κ ≤ ε / 2 := by
      have := mul_le_mul_of_nonneg_right (min_le_right (√δ) (ε / (2 * κ))) hκ0.le
      refine this.trans (le_of_eq ?_)
      field_simp
    have h3 : K * ‖θ • toL2 s x - ψ‖ ≤ ε / 2 := by
      calc K * ‖θ • toL2 s x - ψ‖ ≤ (K + 1) * (ε / (2 * (K + 1))) :=
            mul_le_mul (by linarith) hle (norm_nonneg _) (by linarith)
        _ = ε / 2 := by field_simp
    have h4 : Λ ψ = star θ * Λ (toL2 s x) - Λ (θ • toL2 s x - ψ) := by
      rw [hsub, hsmul]; ring
    rw [h4]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_star, hθ, one_mul]
    linarith [hΛ (θ • toL2 s x - ψ)]
  exact sub_eq_zero.mp hzero

/-- **Convergence of ground states as a sequence**: finitely supported unit vectors `x n` on `S n`
whose energy is the lowest min–max value of `T n` converge to the ground state of the limit after
multiplication by phases. -/
theorem IsConfiningLimit.exists_phase_tendsto (h : IsConfiningLimit T T' S S' ω V L C)
    {ψ : lp (fun _ : X ↦ ℂ) 2} (hψ : IsUniqueGroundState T' S' ψ)
    (hne : (minMaxBounds T' S' 0).Nonempty) {s : ℕ → Finset X} (hs : ∀ n, ↑(s n) ⊆ S n)
    {x : ∀ n, EuclideanSpace ℂ (s n)} (hx : ∀ᶠ n in atTop, ‖x n‖ = 1)
    (hxe : ∀ᶠ n in atTop,
      RCLike.re ⟪x n, compress (s n) (T n) (x n)⟫_ℂ ≤ minMaxValue (T n) (S n) 0) :
    ∃ θ : ℕ → ℂ, (∀ n, ‖θ n‖ = 1) ∧ Tendsto (fun n ↦ θ n • toL2 (s n) (x n)) atTop (𝓝 ψ) := by
  choose θ hθ hinner using fun n ↦ exists_phase_inner ψ (toL2 (s n) (x n))
  refine ⟨θ, hθ, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hev⟩ := h.eventually_groundState hψ hne (half_pos hε)
  filter_upwards [hev, hx, hxe] with n hn hx1 hxe1
  obtain ⟨η, hη, hle⟩ := hn (s n) (hs n) (x n) hx1 (by linarith)
  have hnorm (a : ℂ) (ha : ‖a‖ = 1) : ‖a • toL2 (s n) (x n) - ψ‖ ^ 2 =
      2 - 2 * RCLike.re ⟪ψ, a • toL2 (s n) (x n)⟫_ℂ := by
    rw [norm_sub_rev, @norm_sub_sq ℂ, hψ.1, norm_smul, ha, norm_toL2, hx1]
    ring
  have h1 : RCLike.re ⟪ψ, η • toL2 (s n) (x n)⟫_ℂ ≤ ‖⟪ψ, toL2 (s n) (x n)⟫_ℂ‖ := by
    refine (RCLike.re_le_norm _).trans ?_
    rw [inner_smul_right, norm_mul, hη, one_mul]
  have h2 : ‖θ n • toL2 (s n) (x n) - ψ‖ ≤ ‖η • toL2 (s n) (x n) - ψ‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [hnorm _ (hθ n), hnorm _ hη, hinner, RCLike.re_to_complex, Complex.ofReal_re]
    linarith
  rw [dist_eq_norm]
  linarith

end GroundState

end LGT.Compression
