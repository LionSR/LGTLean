/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Moments

/-!
# Eigenvectors from pairs of vectors stable under small steps

Let `M = ∑_i w_i G_i`, with `w_i ≥ 0`, be a symmetric operator on real functions on a finite set.
Let `S` be a nonempty set of pairs `(x, y)` of vectors whose closure is compact and contains no pair
with a zero component. Suppose that for every `i`, every `0 < s < 1` and every `(x, y) ∈ S` the
vectors `x + s G_i x` and `y + s G_i y` are multiples of the two components of an element of `S`.
Then the closure of `S` contains a pair of eigenvectors of `M`, in general with different
eigenvalues.

To see this, maximize the sum of the Rayleigh quotients of `x` and `y` over the closure of `S`. At a
maximizer the derivatives in the directions `(G_i x, G_i y)` are nonpositive. Their sum with the
coefficients `w_i` is the sum of the two energy variances, up to positive factors, so both variances
vanish.

## Main results

* `LGT.Ising.Boundary.exists_joint_stationary`: the existence of a pair of eigenvectors.
-/

open Filter Finset Topology

noncomputable section

namespace LGT.Ising.Boundary

variable {α I : Type*} [Fintype α] [Fintype I]

local notation "𝕏" => α → ℝ

private def excess (M : Module.End ℝ (𝕏)) (r : ℝ) (x : 𝕏) : ℝ :=
  x ⬝ᵥ M x - r * (x ⬝ᵥ x)

private theorem excess_add (M : Module.End ℝ (𝕏)) (x u : 𝕏) (r s : ℝ)
    (hs : ∀ x y, x ⬝ᵥ M y = M x ⬝ᵥ y) (hx : x ⬝ᵥ M x = r * (x ⬝ᵥ x)) :
    excess M r (x + s • u) =
      s * (2 * ((M x - r • x) ⬝ᵥ u) + s * excess M r u) := by
  simp only [excess, map_add, map_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, sub_dotProduct, smul_eq_mul, hx, hs x u, dotProduct_comm u (M x),
    dotProduct_comm u x]
  ring

private theorem directional_sum (M : Module.End ℝ (𝕏)) (x y u v : 𝕏) (r t : ℝ)
    (hs : ∀ x y, x ⬝ᵥ M y = M x ⬝ᵥ y) (hx : x ⬝ᵥ M x = r * (x ⬝ᵥ x))
    (hy : y ⬝ᵥ M y = t * (y ⬝ᵥ y))
    (hm : ∀ s : ℝ, 0 < s → s < 1 →
      excess M r (x + s • u) * ((y + s • v) ⬝ᵥ (y + s • v)) +
      excess M t (y + s • v) * ((x + s • u) ⬝ᵥ (x + s • u)) ≤ 0) :
    (M x - r • x) ⬝ᵥ u * (y ⬝ᵥ y) + (M y - t • y) ⬝ᵥ v * (x ⬝ᵥ x) ≤ 0 := by
  let D (s : ℝ) :=
    (2 * ((M x - r • x) ⬝ᵥ u) + s * excess M r u) * ((y + s • v) ⬝ᵥ (y + s • v)) +
    (2 * ((M y - t • y) ⬝ᵥ v) + s * excess M t v) * ((x + s • u) ⬝ᵥ (x + s • u))
  have hc : Continuous D := by
    have hu : Continuous (fun s : ℝ ↦ x + s • u) := by fun_prop
    have hv : Continuous (fun s : ℝ ↦ y + s • v) := by fun_prop
    exact ((continuous_const.add (continuous_id.mul continuous_const)).mul
      (hv.dotProduct hv)).add ((continuous_const.add (continuous_id.mul continuous_const)).mul
      (hu.dotProduct hu))
  have he : ∀ᶠ s in 𝓝[>] (0 : ℝ), D s ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s h
    apply nonpos_of_mul_nonpos_right _ h.1
    have hc' := hm s h.1 h.2
    rw [excess_add _ _ _ _ _ hs hx, excess_add _ _ _ _ _ hs hy] at hc'
    unfold D
    linarith only [hc']
  have hd : D 0 ≤ 0 := le_of_tendsto hc.continuousWithinAt he
  simp only [D, zero_mul, zero_smul, add_zero] at hd
  linarith only [hd]

private theorem extend_joint (S : Set ((𝕏) × (𝕏))) (M G : Module.End ℝ (𝕏))
    (s r t : ℝ) (hg : ∀ z ∈ S, ∃ w ∈ S, ∃ c d : ℝ, z.1 + s • G z.1 = c • w.1 ∧
      z.2 + s • G z.2 = d • w.2)
    (hm : ∀ z ∈ S, excess M r z.1 * (z.2 ⬝ᵥ z.2) + excess M t z.2 * (z.1 ⬝ᵥ z.1) ≤ 0)
    (z : (𝕏) × (𝕏)) (hz : z ∈ closure S) :
    let A (x) := x + s • G x
    excess M r (A z.1) * (A z.2 ⬝ᵥ A z.2) + excess M t (A z.2) * (A z.1 ⬝ᵥ A z.1) ≤ 0 := by
  let A (x) := x + s • G x
  let F (z : (𝕏) × (𝕏)) :=
    excess M r (A z.1) * (A z.2 ⬝ᵥ A z.2) + excess M t (A z.2) * (A z.1 ⬝ᵥ A z.1)
  have hc : Continuous A :=
    continuous_id.add (G.continuous_of_finiteDimensional.const_smul s)
  have ce (r : ℝ) : Continuous (excess M r) :=
    (continuous_id.dotProduct M.continuous_of_finiteDimensional).sub
      (continuous_const.mul (continuous_id.dotProduct continuous_id))
  have cu : Continuous (fun z : (𝕏) × (𝕏) ↦ A z.1) := hc.comp continuous_fst
  have cv : Continuous (fun z : (𝕏) × (𝕏) ↦ A z.2) := hc.comp continuous_snd
  have hf : Continuous F :=
    (((ce r).comp cu).mul (cv.dotProduct cv)).add (((ce t).comp cv).mul (cu.dotProduct cu))
  refine closure_minimal ?_ (isClosed_le hf (continuous_const (y := 0))) hz
  intro u hu
  obtain ⟨w, hw, c, d, hc, hd⟩ := hg u hu
  change F u ≤ 0
  unfold F A
  rw [hc, hd]
  have hle := mul_le_mul_of_nonneg_left (hm w hw) (sq_nonneg (c * d))
  simp only [excess, map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hle ⊢
  linarith only [hle]

private theorem residual (M : Module.End ℝ (𝕏)) (G : I → Module.End ℝ (𝕏)) (w : I → ℝ)
    (he : ∀ z, M z = ∑ i, w i • G i z) (x : 𝕏) (r : ℝ) (hx : x ⬝ᵥ M x = r * (x ⬝ᵥ x)) :
    let d := M x - r • x
    d ⬝ᵥ d = ∑ i, w i * (d ⬝ᵥ G i x) := by
  let d := M x - r • x
  have hz : d ⬝ᵥ x = 0 := by
    rw [dotProduct_comm]
    unfold d
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hx, sub_self]
  change d ⬝ᵥ (M x - r • x) = ∑ i, w i * (d ⬝ᵥ G i x)
  rw [dotProduct_sub, dotProduct_smul, hz, smul_zero, sub_zero, he, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]

private theorem clear_fraction {a b c d r t : ℝ} (hb : 0 < b) (hd : 0 < d)
    (h : a / b + c / d ≤ r + t) : (a - r * b) * d + (c - t * d) * b ≤ 0 := by
  field_simp at h
  linarith only [h]

private theorem pos_dot {x : 𝕏} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  refine lt_of_le_of_ne (sum_nonneg fun _ _ ↦ mul_self_nonneg _) ?_
  exact Ne.symm (mt dotProduct_self_eq_zero.mp hx)

/-- Let `M = ∑_i w_i G_i` be symmetric with `w_i ≥ 0`, and let `S` be a nonempty set of pairs of
vectors with compact closure, no component of a pair in the closure being zero. Suppose that for
`(x, y) ∈ S` and `0 < s < 1` there is `(x', y') ∈ S` such that `x + s G_i x` is a multiple of `x'`
and `y + s G_i y` is a multiple of `y'`, for every `i`. Then the closure of `S` contains a pair
`(x, y)` with `M x = r x` and `M y = t y` for some real `r` and `t`. -/
theorem exists_joint_stationary (S : Set ((𝕏) × (𝕏))) (hS : IsCompact (closure S))
    (hne : S.Nonempty) (h₀ : ∀ z ∈ closure S, z.1 ≠ 0 ∧ z.2 ≠ 0)
    (M : Module.End ℝ (𝕏)) (hs : ∀ x y, x ⬝ᵥ M y = M x ⬝ᵥ y)
    (G : I → Module.End ℝ (𝕏)) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (he : ∀ x, M x = ∑ i, w i • G i x)
    (hg : ∀ i z, z ∈ S → ∀ s : ℝ, 0 < s → s < 1 →
      ∃ v ∈ S, ∃ c d : ℝ, z.1 + s • G i z.1 = c • v.1 ∧ z.2 + s • G i z.2 = d • v.2) :
    ∃ z ∈ closure S, ∃ r t : ℝ, M z.1 = r • z.1 ∧ M z.2 = t • z.2 := by
  let R (x) := (x ⬝ᵥ M x) / (x ⬝ᵥ x)
  let F (z : (𝕏) × (𝕏)) := R z.1 + R z.2
  have hc (P : (𝕏) × (𝕏) → (𝕏)) (hp : Continuous P)
      (hp' : ∀ z ∈ closure S, P z ≠ 0) : ContinuousOn (fun z ↦ R (P z)) (closure S) :=
    (hp.dotProduct (M.continuous_of_finiteDimensional.comp hp)).continuousOn.div
      (hp.dotProduct hp).continuousOn fun z hz ↦ (pos_dot (hp' z hz)).ne'
  have hf : ContinuousOn F (closure S) :=
    (hc Prod.fst continuous_fst fun z hz ↦ (h₀ z hz).1).add
      (hc Prod.snd continuous_snd fun z hz ↦ (h₀ z hz).2)
  obtain ⟨⟨x, y⟩, hz, hm⟩ := hS.exists_isMaxOn (hne.mono subset_closure) hf
  refine ⟨(x, y), hz, R x, R y, ?_⟩
  have hx : 0 < x ⬝ᵥ x := pos_dot (h₀ _ hz).1
  have hy : 0 < y ⬝ᵥ y := pos_dot (h₀ _ hz).2
  have h₁ : x ⬝ᵥ M x = R x * (x ⬝ᵥ x) := (div_mul_cancel₀ _ hx.ne').symm
  have h₂ : y ⬝ᵥ M y = R y * (y ⬝ᵥ y) := (div_mul_cancel₀ _ hy.ne').symm
  have hm' (z) (hz : z ∈ S) :
      excess M (R x) z.1 * (z.2 ⬝ᵥ z.2) + excess M (R y) z.2 * (z.1 ⬝ᵥ z.1) ≤ 0 :=
    clear_fraction (pos_dot (h₀ _ (subset_closure hz)).1)
      (pos_dot (h₀ _ (subset_closure hz)).2) (hm (subset_closure hz))
  let p := M x - R x • x
  let q := M y - R y • y
  have hj (i) : p ⬝ᵥ G i x * (y ⬝ᵥ y) + q ⬝ᵥ G i y * (x ⬝ᵥ x) ≤ 0 :=
    directional_sum M x y (G i x) (G i y) (R x) (R y) hs h₁ h₂ fun s h₃ h₄ ↦
      extend_joint S M (G i) s (R x) (R y) (fun u hu ↦ hg i u hu s h₃ h₄) hm' (x, y) hz
  have hle : (p ⬝ᵥ p) * (y ⬝ᵥ y) + (q ⬝ᵥ q) * (x ⬝ᵥ x) ≤ 0 := by
    rw [residual M G w he x (R x) h₁, residual M G w he y (R y) h₂, sum_mul, sum_mul,
      ← sum_add_distrib]
    refine sum_nonpos fun i _ ↦ ?_
    rw [mul_assoc, mul_assoc, ← mul_add]
    exact mul_nonpos_of_nonneg_of_nonpos (hw i) (hj i)
  have hp : 0 ≤ p ⬝ᵥ p := sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hq : 0 ≤ q ⬝ᵥ q := sum_nonneg fun _ _ ↦ mul_self_nonneg _
  constructor
  · apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    refine le_antisymm ?_ hp
    apply nonpos_of_mul_nonpos_left _ hy
    linarith only [hle, mul_nonneg hq hx.le]
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  refine le_antisymm ?_ hq
  apply nonpos_of_mul_nonpos_left _ hx
  linarith only [hle, mul_nonneg hp hy.le]

end LGT.Ising.Boundary
