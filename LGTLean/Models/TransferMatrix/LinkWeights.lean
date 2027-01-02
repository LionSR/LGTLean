/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.LocalMeasure
import LGTLean.Models.TransferMatrix.GroupRoots
import LGTLean.Models.TransferMatrix.TemporalWeight
import LGTLean.Models.TransferMatrix.TranslationModulus

/-!
# The kinetic form of the transfer matrix

Setting: a finite set `L` of links with variables in `SU(N)` and the Haar probability measure `ν`.
In the transfer matrix of a lattice gauge theory with the time step `τ` the variables of a link at
consecutive times have the weight `w τ (U' U⁻¹)`. A *temporal weight* (`IsTemporalWeight`) is a
family of continuous, central, inversion-invariant probability densities `w τ` on `SU(N)`, `τ > 0`,
with the following properties as `τ → 0`: the second moment in the direction `X` of the Lie algebra
is `τ ‖X‖² (1 + o(1))`, the fourth moment `∫ w τ(u) ‖u - 1‖⁴ du` is `O(τ²)`, and
`w τ(u) ν(‖v - 1‖ ≤ √τ) ≥ c > 0` for `‖u - 1‖ ≤ 2 √τ`.

For the product `W_τ(V) = ∏_l w τ (V_l)` the kinetic form of a function `f` on `SU(N)^L` is

`Q_τ(f) = (1 / 2τ) ∫ W_τ(V) ∫ (f(V U) - f(U))² dU dV`.

The file computes the moments of `W_τ` and proves that `Q_τ` bounds the modulus of continuity of
`f` in `L²`, uniformly in `τ`: there is `K > 0` such that for all small `τ > 0`, all `δ ≥ 0` with
`N δ < 4` and all `V` with `‖V_l - 1‖ ≤ δ` on every link,

`∫ (f(V U) - f(U))² dU ≤ K (δ + √τ)² Q_τ(f)`.

*Idea of the proof.* Every link variable `V_l` is the `m`-th power of an element at distance
`O(δ/m)` from the identity (`exists_pow_eq`). For `m` of the order `1 + δ/√τ` this root lies in
the region where `w τ` is bounded below.

## Main definitions

* `LGT.TransferMatrix.linkWeights`, `LGT.TransferMatrix.linkBall`,
  `LGT.TransferMatrix.kineticForm`

## Main results

* `LGT.TransferMatrix.IsTemporalWeight.moment_two_links`,
  `LGT.TransferMatrix.IsTemporalWeight.exists_shiftSq_le`
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.TransferMatrix

open Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [Fintype L] [DecidableEq L]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν]
  {w : ℝ → specialUnitaryGroup n ℂ → ℝ}

/-- The product `∏_l w τ (V_l)` of the weights of the links. -/
def linkWeights (w : ℝ → specialUnitaryGroup n ℂ → ℝ) (τ : ℝ) (V : L → specialUnitaryGroup n ℂ) :
    ℝ := ∏ l, w τ (V l)

/-- The families `V` of group elements with `‖V_l - 1‖ ≤ r` on every link, in the Frobenius norm.
-/
def linkBall (L : Type*) (r : ℝ) : Set (L → specialUnitaryGroup n ℂ) := {V | ∀ l, dist1 (V l) ≤ r}

theorem linkBall_eq (r : ℝ) :
    linkBall (n := n) L r = Set.pi univ fun _ ↦ groupBall r := by
  ext V; simp [linkBall, groupBall]

theorem measurableSet_linkBall (r : ℝ) : MeasurableSet (linkBall (n := n) L r) := by
  rw [linkBall_eq]
  exact MeasurableSet.univ_pi fun _ ↦ (isClosed_groupBall r).measurableSet

theorem measureReal_linkBall (r : ℝ) :
    (haarLinks ν L).real (linkBall (n := n) L r) = ν.real (groupBall r) ^ Fintype.card L := by
  rw [linkBall_eq, Measure.real, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
    ENNReal.toReal_pow, Measure.real]

theorem integrable_links {g : (L → specialUnitaryGroup n ℂ) → ℝ} (hg : Continuous g) :
    Integrable g (haarLinks ν L) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

namespace IsTemporalWeight

variable {ν} (hw : IsTemporalWeight ν w)
include hw

theorem continuous_links {τ : ℝ} (hτ : 0 < τ) : Continuous (linkWeights (L := L) w τ) :=
  continuous_finsetProd _ fun l _ ↦ (hw.continuous τ hτ).comp (continuous_apply l)

theorem links_nonneg {τ : ℝ} (hτ : 0 < τ) (V : L → specialUnitaryGroup n ℂ) :
    0 ≤ linkWeights w τ V := Finset.prod_nonneg fun l _ ↦ hw.nonneg τ hτ _

/-- The product of the weights of the links is a probability density, for `τ > 0`. -/
theorem integral_links {τ : ℝ} (hτ : 0 < τ) :
    ∫ V, linkWeights (L := L) w τ V ∂(haarLinks ν L) = 1 := by
  simp only [linkWeights]
  rw [integral_fintype_prod_eq_prod]
  simp only [hw.integral_eq_one τ hτ, Finset.prod_const_one]

theorem links_inv {τ : ℝ} (hτ : 0 < τ) (V : L → specialUnitaryGroup n ℂ) :
    linkWeights w τ V⁻¹ = linkWeights w τ V :=
  Finset.prod_congr rfl fun l _ ↦ hw.inv τ hτ (V l)

/-- The product of the weights is invariant under conjugation by a group element on every link. -/
theorem links_conj {τ : ℝ} (hτ : 0 < τ) (g V : L → specialUnitaryGroup n ℂ) :
    linkWeights w τ (g * V * g⁻¹) = linkWeights w τ V :=
  Finset.prod_congr rfl fun l _ ↦ hw.conj τ hτ (g l) (V l)

/-- `∫ W_τ(V) ∏_l g_l(V_l) dV = ∏_l ∫ w_τ(u) g_l(u) du`: the variables of the links are
independent under `W_τ`. -/
theorem integral_links_mul_prod (τ : ℝ) (g : L → specialUnitaryGroup n ℂ → ℝ) :
    ∫ V, linkWeights (L := L) w τ V * ∏ l, g l (V l) ∂(haarLinks ν L) =
      ∏ l, ∫ u, w τ u * g l u ∂ν := by
  simp only [linkWeights, ← Finset.prod_mul_distrib]
  exact integral_fintype_prod_eq_prod fun l u ↦ w τ u * g l u

/-- The mean of a function of one link is its mean with the weight of this link. -/
theorem integral_links_mul {τ : ℝ} (hτ : 0 < τ) (l : L) (g : specialUnitaryGroup n ℂ → ℝ) :
    ∫ V, linkWeights (L := L) w τ V * g (V l) ∂(haarLinks ν L) = ∫ u, w τ u * g u ∂ν := by
  have h := hw.integral_links_mul_prod (L := L) τ fun k ↦ if k = l then g else fun _ ↦ 1
  have e1 : ∀ V : L → specialUnitaryGroup n ℂ,
      ∏ k, (if k = l then g else fun _ ↦ 1) (V k) = g (V l) := fun V ↦ by
    rw [Finset.prod_eq_single l (fun k _ hk ↦ by simp [hk]) (by simp)]
    simp
  simp only [e1] at h
  rw [h, Finset.prod_eq_single l (fun k _ hk ↦ by
    simp only [hk, ite_false, mul_one, hw.integral_eq_one τ hτ]) (by simp)]
  simp

/-- The mean of a product of functions of two different links is the product of the means. -/
theorem integral_links_mul_mul {τ : ℝ} (hτ : 0 < τ) {l m : L} (hlm : l ≠ m)
    (g h : specialUnitaryGroup n ℂ → ℝ) :
    ∫ V, linkWeights (L := L) w τ V * (g (V l) * h (V m)) ∂(haarLinks ν L) =
      (∫ u, w τ u * g u ∂ν) * ∫ u, w τ u * h u ∂ν := by
  have h0 := hw.integral_links_mul_prod (L := L) τ
    fun k ↦ if k = l then g else if k = m then h else fun _ ↦ 1
  have e1 : ∀ V : L → specialUnitaryGroup n ℂ,
      ∏ k, (if k = l then g else if k = m then h else fun _ ↦ 1) (V k) = g (V l) * h (V m) :=
    fun V ↦ by
      rw [Finset.prod_eq_mul l m hlm (fun k _ hk ↦ by simp [hk.1, hk.2]) (by simp) (by simp)]
      simp [hlm.symm]
  simp only [e1] at h0
  rw [h0, Finset.prod_eq_mul l m hlm (fun k _ hk ↦ by
    simp only [hk.1, hk.2, ite_false, mul_one, hw.integral_eq_one τ hτ]) (by simp) (by simp)]
  simp [hlm.symm]

/-- `∫ w_τ(u) Re tr(X† u) du = 0` for a skew-Hermitian matrix `X`, since `w_τ(u⁻¹) = w_τ(u)`. -/
theorem integral_mul_inn_eq_zero [ν.IsHaarMeasure] {τ : ℝ} (hτ : 0 < τ) {X : Matrix n n ℂ}
    (hX : Xᴴ = -X) : ∫ u : specialUnitaryGroup n ℂ, w τ u * inn X u ∂ν = 0 := by
  have : ν.IsInvInvariant := isInvInvariant_of_compactSpace _
  have h := integral_inv_eq_self (fun u : specialUnitaryGroup n ℂ ↦ w τ u * inn X u) ν
  have e : ∀ u : specialUnitaryGroup n ℂ, w τ u⁻¹ *
      inn X ((u⁻¹ : specialUnitaryGroup n ℂ) : Matrix n n ℂ) = -(w τ u * inn X u) := fun u ↦ by
    have e1 : inn X ((u⁻¹ : specialUnitaryGroup n ℂ) : Matrix n n ℂ) = -inn X u := by
      change (trace (Xᴴ * (u : Matrix n n ℂ)ᴴ)).re = -(trace (Xᴴ * (u : Matrix n n ℂ))).re
      rw [← conjTranspose_mul, trace_conjTranspose, Complex.star_def, Complex.conj_re,
        trace_mul_comm, hX, Matrix.neg_mul, trace_neg, Complex.neg_re, neg_neg]
    rw [hw.inv τ hτ, e1, mul_neg]
  simp only [e] at h
  rw [integral_neg] at h
  linarith

/-- **The second moments on all links**: for every `ω > 0` and all small `τ > 0`, the integral
`τ⁻¹ ∫ W_τ(V) (∑_l Re tr(X_l† V_l))² dV` differs from `∑_l ‖X_l‖²` by at most `ω ∑_l ‖X_l‖²`, for
all families `X` of traceless skew-Hermitian matrices. -/
theorem moment_two_links [ν.IsHaarMeasure] {ω : ℝ} (hω : 0 < ω) :
    ∀ᶠ τ in 𝓝[>] 0, ∀ X : L → Matrix n n ℂ, (∀ l, (X l)ᴴ = -X l ∧ trace (X l) = 0) →
      |τ⁻¹ * ∫ V, linkWeights w τ V * innF X (coeLinks V) ^ 2 ∂(haarLinks ν L) - sqF X| ≤
        ω * sqF X := by
  filter_upwards [self_mem_nhdsWithin, hw.moment_two ω hω] with τ (hτ : 0 < τ) h X hX
  have hc : ∀ l, Continuous fun V : L → specialUnitaryGroup n ℂ ↦ inn (X l) (V l) := fun l ↦
    (contDiff_inn (m := 0) contDiff_const contDiff_id).continuous.comp
      (continuous_subtypeVal.comp (continuous_apply l))
  have e1 : ∀ V : L → specialUnitaryGroup n ℂ, linkWeights w τ V * innF X (coeLinks V) ^ 2 =
      ∑ l, ∑ m, linkWeights w τ V * (inn (X l) (V l) * inn (X m) (V m)) := fun V ↦ by
    rw [innF, sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.mul_sum _ _ _
  have hi : ∀ l m, Integrable (fun V : L → specialUnitaryGroup n ℂ ↦
      linkWeights w τ V * (inn (X l) (V l) * inn (X m) (V m))) (haarLinks ν L) := fun l m ↦
    integrable_links ν ((hw.continuous_links hτ).mul ((hc l).mul (hc m)))
  have e2 : ∫ V, linkWeights w τ V * innF X (coeLinks V) ^ 2 ∂(haarLinks ν L) =
      ∑ l, ∫ u : specialUnitaryGroup n ℂ, w τ u * inn (X l) u ^ 2 ∂ν := by
    simp only [e1]
    rw [integral_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun m _ ↦ hi l m]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [integral_finsetSum _ fun m _ ↦ hi l m, Finset.sum_eq_single l]
    · have := hw.integral_links_mul (L := L) hτ l fun u ↦ inn (X l) (u : Matrix n n ℂ) ^ 2
      simpa only [sq] using this
    · intro m _ hm
      rw [hw.integral_links_mul_mul hτ hm.symm (fun u ↦ inn (X l) (u : Matrix n n ℂ))
        fun u ↦ inn (X m) (u : Matrix n n ℂ), hw.integral_mul_inn_eq_zero hτ (hX l).1, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ l) h
  rw [e2, Finset.mul_sum, sqF, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun l _ ↦ h (X l) (hX l).1 (hX l).2)

/-- The fourth moments on all links: `∫ W_τ(V) ∑_l ‖V_l - 1‖⁴ dV ≤ C τ²` for all small `τ > 0`. -/
theorem moment_four_links [ν.IsHaarMeasure] : ∃ C : ℝ, 0 < C ∧ ∀ᶠ τ in 𝓝[>] 0,
    ∫ V, linkWeights w τ V * ∑ l, dist1 (V l) ^ 4 ∂(haarLinks ν L) ≤ C * τ ^ 2 := by
  obtain ⟨C, hC, h⟩ := hw.moment_four
  refine ⟨(Fintype.card L + 1) * C, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, h] with τ (hτ : 0 < τ) h
  have hi : ∀ l, Integrable (fun V : L → specialUnitaryGroup n ℂ ↦
      linkWeights w τ V * dist1 (V l) ^ 4) (haarLinks ν L) := fun l ↦
    integrable_links ν ((hw.continuous_links hτ).mul
      ((continuous_dist1.comp (continuous_apply l)).pow 4))
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun l _ ↦ hi l]
  calc _ ≤ ∑ _l : L, C * τ ^ 2 := Finset.sum_le_sum fun l _ ↦ by
        rw [hw.integral_links_mul hτ l fun u ↦ dist1 u ^ 4]; exact h
    _ = Fintype.card L * (C * τ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := by
        have : 0 ≤ C * τ ^ 2 := by positivity
        rw [add_mul, add_mul, mul_assoc]; linarith

end IsTemporalWeight

/-- **The kinetic form** of the transfer matrix with the time step `τ`:
`Q_τ(f) = (1 / 2τ) ∫ W_τ(V) ∫ (f(V U) - f(U))² dU dV`. -/
def kineticForm (w : ℝ → specialUnitaryGroup n ℂ → ℝ) (τ : ℝ)
    (f : (L → specialUnitaryGroup n ℂ) → ℝ) : ℝ :=
  (2 * τ)⁻¹ * ∫ V, linkWeights w τ V * shiftSq (haarLinks ν L) f V ∂(haarLinks ν L)

variable {ν}

/-- The kinetic form is nonnegative, for `τ > 0`. -/
theorem IsTemporalWeight.kineticForm_nonneg (hw : IsTemporalWeight ν w) {τ : ℝ} (hτ : 0 < τ)
    (f : (L → specialUnitaryGroup n ℂ) → ℝ) : 0 ≤ kineticForm ν w τ f :=
  mul_nonneg (by positivity) (integral_nonneg fun V ↦
    mul_nonneg (hw.links_nonneg hτ V) (integral_nonneg fun _ ↦ sq_nonneg _))

/-- **The kinetic form bounds the modulus of continuity in `L²`**, uniformly in the time step:
there is `K > 0`, depending on `L` and the weights only, such that for all small `τ > 0`, all
measurable square-integrable `f`, all `δ ≥ 0` with `N δ < 4` and all `V` in `linkBall L δ`,
`∫ (f(V U) - f(U))² dU ≤ K (δ + √τ)² Q_τ(f)`. -/
theorem IsTemporalWeight.exists_shiftSq_le (hw : IsTemporalWeight ν w) [ν.IsHaarMeasure]
    (L : Type*) [Fintype L] [DecidableEq L] :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ τ in 𝓝[>] 0, ∀ f : (L → specialUnitaryGroup n ℂ) → ℝ, Measurable f →
      Integrable (fun U ↦ f U ^ 2) (haarLinks ν L) → ∀ δ : ℝ, 0 ≤ δ → Fintype.card n * δ < 4 →
        ∀ V ∈ linkBall L δ,
          shiftSq (haarLinks ν L) f V ≤ K * (δ + √τ) ^ 2 * kineticForm ν w τ f := by
  obtain ⟨c, hc, h⟩ := hw.ball
  set c' := c ^ Fintype.card L with hc'
  have hc0 : 0 < c' := pow_pos hc _
  refine ⟨32 / c', by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, h] with τ (hτ : 0 < τ) h f hf hf2 δ hδ hδ4 V hV
  have hs : 0 < √τ := Real.sqrt_pos.2 hτ
  have hsq : √τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have hB0 : 0 < (haarLinks ν L).real (linkBall (n := n) L (√τ)) := by
    rw [measureReal_linkBall]; exact pow_pos (groupBall_pos ν hs) _
  have hlow : ∀ W : L → specialUnitaryGroup n ℂ, (∀ l, dist1 (W l) ≤ 2 * √τ) →
      c' ≤ linkWeights w τ W * (haarLinks ν L).real (linkBall (n := n) L (√τ)) := fun W hW ↦ by
    rw [measureReal_linkBall, linkWeights, ← Finset.card_univ, ← Finset.prod_const,
      ← Finset.prod_mul_distrib, hc', ← Finset.card_univ, ← Finset.prod_const]
    gcongr with l
    exact h (W l) (hW l)
  -- near the identity
  have hnear : ∀ W ∈ linkBall L (√τ),
      shiftSq (haarLinks ν L) f W ≤ 8 * τ / c' * kineticForm ν w τ f := fun W hW ↦ by
    have h1 := shiftSq_le_of_mean (μ := haarLinks ν L) hf hf2
      (integrable_links ν (hw.continuous_links hτ)) (hw.links_nonneg hτ)
      (measurableSet_linkBall (√τ)) hc0 hB0
      (fun V hV ↦ hlow V fun l ↦ (hV l).trans (by linarith))
      (fun V hV W hW ↦ hlow _ fun l ↦ (dist1_mul_le _ _).trans (by
        have := hV l; have := hW l; linarith)) hW
    refine h1.trans_eq ?_
    rw [kineticForm]; field_simp; ring
  -- a root of `V` near the identity
  set m : ℕ := ⌈Real.pi / 2 * δ / √τ⌉₊ + 1 with hm
  have hm0 : 0 < m := Nat.succ_pos _
  have hm0' : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  have hroot : ∀ l, ∃ W : specialUnitaryGroup n ℂ, W ^ m = V l ∧ dist1 W ≤ √τ := fun l ↦ by
    have hl : dist1 (V l) ≤ δ := hV l
    obtain ⟨W, h1, h2⟩ := exists_pow_eq (V l)
      ((mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans_lt hδ4) hm0
    refine ⟨W, h1, h2.trans ?_⟩
    rw [div_le_iff₀ hm0']
    have h3 : Real.pi / 2 * δ / √τ ≤ m := by
      rw [hm]; push_cast
      exact (Nat.le_ceil _).trans (by linarith)
    rw [div_le_iff₀ hs] at h3
    calc _ ≤ Real.pi / 2 * δ := mul_le_mul_of_nonneg_left hl (by positivity)
      _ ≤ _ := h3
      _ = _ := mul_comm _ _
  choose W hW1 hW2 using hroot
  have hWV : W ^ m = V := funext hW1
  have hD := hw.kineticForm_nonneg hτ f
  have hmle : (m : ℝ) * √τ ≤ 2 * (δ + √τ) := by
    have h1 : (m : ℝ) ≤ Real.pi / 2 * δ / √τ + 2 := by
      rw [hm]; push_cast
      have := (Nat.ceil_lt_add_one (show 0 ≤ Real.pi / 2 * δ / √τ by positivity)).le
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hs.le
    rw [add_mul, div_mul_cancel₀ _ hs.ne'] at h2
    have h3 : Real.pi / 2 * δ ≤ 2 * δ := mul_le_mul_of_nonneg_right
      (by linarith [Real.pi_le_four]) hδ
    linarith
  have hsqle : (m : ℝ) ^ 2 * τ ≤ 4 * (δ + √τ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hmle 2
    rw [mul_pow, hsq] at this
    linarith
  calc shiftSq (haarLinks ν L) f V = shiftSq (haarLinks ν L) f (W ^ m) := by rw [hWV]
    _ ≤ (m : ℝ) ^ 2 * shiftSq (haarLinks ν L) f W := shiftSq_pow_le hf hf2 W m
    _ ≤ (m : ℝ) ^ 2 * (8 * τ / c' * kineticForm ν w τ f) :=
        mul_le_mul_of_nonneg_left (hnear W hW2) (sq_nonneg _)
    _ = 8 / c' * ((m : ℝ) ^ 2 * τ) * kineticForm ν w τ f := by ring
    _ ≤ 8 / c' * (4 * (δ + √τ) ^ 2) * kineticForm ν w τ f := by gcongr
    _ = _ := by ring

end LGT.TransferMatrix
