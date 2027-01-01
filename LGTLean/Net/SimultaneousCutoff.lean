/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HeightRecursion

/-!
# The error of a simultaneous cutoff of many sites

Let `f i` be finitely many heights of the basis vectors, one for every site, such that the tails of
`H` in each of them have the energies `Λ n` and the coupling `χ` (`ManyBody.HasTailEnergy`). Let `P`
be the projection onto the basis vectors with `f i ≤ n` for all `i`, and `N` the number of sites.

* `‖Ψ - P Ψ‖² ≤ ∑_i ‖Ψ - P_i Ψ‖²` (`ManyBody.norm_sub_starProjection_forall_sq_le`), so for an
  eigenvector `Ψ` the weight outside the cutoff is at most `N θ_n²` with the bound `θ_n` on the tail
  of one site (`ManyBody.HasTailEnergy.norm_sub_starProjection_forall_sq_le`).
* The `k`-th eigenvalue of the truncated operator exceeds the `k`-th eigenvalue `μ` by at most
  `N ((μ - E₀) θ_n² + 2 χ θ_{n-1} θ_n) / (1 - N θ_n²)`, for a lower bound `E₀` of `H`
  (`ManyBody.HasTailEnergy.minMaxValueOn_cutoff_forall_le`).
* The expectation value of a bounded operator changes by at most `2 ‖A‖ √|R| θ_n` when only the
  sites of a region `R` are cut off
  (`ManyBody.HasTailEnergy.norm_inner_sub_inner_starProjection_le`).

If `Λ`, `χ` and `μ - E₀` do not grow with the system, the error is proportional to the number of
sites, with a factor that decays faster than every exponential in the cutoff.

*Proof of the second bound.* For `x` in the span of the lowest eigenvectors let `y = P x` and
`z = x - y`. Then `⟨y, H y⟩ = ⟨x, H x⟩ - 2 Re ⟨z, H y⟩ - ⟨z, H z⟩`. The part of `z` whose first
violated cutoff is that of the site `i` is coupled to `y` only through the part of `y` with height
`n` at `i`, so `|Re ⟨z, H y⟩| ≤ ∑_i χ ‖Q_i x‖ ‖P_{i, = n} x‖`: the terms of `H` are not summed.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology LGT
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

variable {κ M ι : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {H : Module.End ℂ M} {L : Submodule ℂ M} {k : ℕ}

/-- A lower bound of an operator on all vectors is a lower bound of its Rayleigh bounds. -/
theorem le_of_mem_minMaxBoundsOn_of_forall {E₀ : ℝ}
    (hE₀ : ∀ x, E₀ * ‖toL2 b x‖ ^ 2 ≤ (basisInner b x (H x)).re) {e : ℝ}
    (he : e ∈ minMaxBoundsOn b H L k) : E₀ ≤ e :=
  le_of_mem_minMaxBoundsOn (fun x _ ↦ (re_basisInner_self (b := b) x).symm ▸ hE₀ x) he

/-- The eigenvalue of a nonzero eigenvector is at least every lower bound of the operator. -/
theorem le_of_mem_closure_graph {E₀ : ℝ}
    (hE₀ : ∀ x, E₀ * ‖toL2 b x‖ ^ 2 ≤ (basisInner b x (H x)).re) {hH : ∀ x ∈ L, H x ∈ L}
    {Ψ : L2Closure b L} {μ : ℝ} (hΨ : (Ψ, (μ : ℂ) • Ψ) ∈
      (operatorOn (M := L) (toL2Closure b L) (H.restrict hH)).closure.graph) (h0 : Ψ ≠ 0) :
    E₀ ≤ μ := by
  have hK : IsClosed {p : ℓ²(κ, ℂ) × ℓ²(κ, ℂ) | E₀ * ‖p.1‖ ^ 2 ≤ (⟪p.1, p.2⟫_ℂ).re} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h1 := mem_of_mem_closure_graph (hH := hH) hK (fun x _ ↦ by
    simpa only [Set.mem_ofPred_eq, inner_toL2] using hE₀ x) hΨ
  have h2 : (⟪(Ψ : ℓ²(κ, ℂ)), (Ψ : ℓ²(κ, ℂ))⟫_ℂ).re = ‖(Ψ : ℓ²(κ, ℂ))‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [Set.mem_ofPred_eq, Submodule.coe_smul, inner_smul_right, Complex.re_ofReal_mul, h2] at h1
  exact le_of_mul_le_mul_right h1 (pow_pos (norm_pos_iff.2 fun h ↦ h0 (Subtype.ext h)) 2)

/-! ### The weight outside a simultaneous cutoff -/

theorem norm_toL2_cutoffEnd_mono {p q : κ → Prop} [DecidablePred p] [DecidablePred q]
    (hpq : ∀ k, p k → q k) (x : M) :
    ‖toL2 b (cutoffEnd b p x)‖ ≤ ‖toL2 b (cutoffEnd b q x)‖ := by
  have h : cutoffEnd b p x = cutoffEnd b p (cutoffEnd b q x) := b.ext_elem fun k ↦ by
    simp only [repr_cutoffEnd]
    split_ifs with h1 h2
    · rfl
    · exact absurd (hpq k h1) h2
    · rfl
  rw [h]
  exact norm_toL2_cutoffEnd_le _

theorem sub_cutoffEnd_eq (p : κ → Prop) [DecidablePred p] (x : M) :
    x - cutoffEnd b p x = cutoffEnd b (fun k ↦ ¬p k) x := b.ext_elem fun k ↦ by
  rw [map_sub, Finsupp.sub_apply, repr_cutoffEnd, repr_cutoffEnd]
  by_cases h : p k <;> simp [h]

theorem norm_sub_cutoffEnd_forall_sq_le {p : ι → κ → Prop} [∀ i, DecidablePred (p i)]
    [DecidablePred fun k ↦ ∀ i, p i k] (x : M) :
    ‖toL2 b (x - cutoffEnd b (fun k ↦ ∀ i, p i k) x)‖ ^ 2 ≤
      ∑ i, ‖toL2 b (x - cutoffEnd b (p i) x)‖ ^ 2 := by
  have hsupp : ∀ (q : κ → Prop) [DecidablePred q],
      (b.repr (x - cutoffEnd b q x)).support ⊆ (b.repr x).support := fun q _ k hk ↦ by
    rw [Finsupp.mem_support_iff, sub_cutoffEnd_eq, repr_cutoffEnd] at hk
    exact Finsupp.mem_support_iff.2 fun h ↦ hk (by rw [h, ite_self])
  rw [norm_toL2_sq _ _ (hsupp _)]
  simp only [norm_toL2_sq _ _ (hsupp (p _))]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [sub_cutoffEnd_eq, repr_cutoffEnd]
  by_cases hk : ∀ i, p i k
  · simp [hk]
  · obtain ⟨i, hi⟩ := not_forall.1 hk
    refine le_trans ?_ (Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i))
    simp [hk, hi]

/-- **The weight outside a simultaneous cutoff** is at most the sum of the weights outside the
single ones. -/
theorem norm_sub_starProjection_forall_sq_le (p : ι → κ → Prop) (Ψ : ℓ²(κ, ℂ)) :
    ‖Ψ - (cutoffSpace fun k ↦ ∀ i, p i k).starProjection Ψ‖ ^ 2 ≤
      ∑ i, ‖Ψ - (cutoffSpace (p i)).starProjection Ψ‖ ^ 2 := by
  classical
  let b : Module.Basis κ ℂ (κ →₀ ℂ) := Finsupp.basisSingleOne
  refine (denseRange_toL2 b).induction_on (p := fun Ψ ↦
    ‖Ψ - (cutoffSpace fun k ↦ ∀ i, p i k).starProjection Ψ‖ ^ 2 ≤
      ∑ i, ‖Ψ - (cutoffSpace (p i)).starProjection Ψ‖ ^ 2) Ψ
    (isClosed_le (by fun_prop) (by fun_prop)) fun x ↦ ?_
  have h := norm_sub_cutoffEnd_forall_sq_le (b := b) (p := p) x
  simpa only [map_sub, toL2_cutoffEnd] using h

/-- **The expectation value of a bounded operator in a truncated vector.** -/
theorem norm_inner_sub_inner_starProjection_le {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] (K : Submodule ℂ 𝓗) [K.HasOrthogonalProjection] (A : 𝓗 →L[ℂ] 𝓗)
    (Ψ : 𝓗) : ‖⟪Ψ, A Ψ⟫_ℂ - ⟪K.starProjection Ψ, A (K.starProjection Ψ)⟫_ℂ‖ ≤
      2 * ‖A‖ * ‖Ψ‖ * ‖Ψ - K.starProjection Ψ‖ := by
  set Φ := K.starProjection Ψ
  have h1 : ⟪Ψ, A Ψ⟫_ℂ - ⟪Φ, A Φ⟫_ℂ = ⟪Ψ - Φ, A Ψ⟫_ℂ + ⟪Φ, A (Ψ - Φ)⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring
  have h2 : ‖Φ‖ ≤ ‖Ψ‖ := K.norm_starProjection_apply_le Ψ
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  have h3 : ‖⟪Ψ - Φ, A Ψ⟫_ℂ‖ ≤ ‖Ψ - Φ‖ * (‖A‖ * ‖Ψ‖) :=
    (norm_inner_le_norm _ _).trans (by gcongr; exact A.le_opNorm _)
  have h4 : ‖⟪Φ, A (Ψ - Φ)⟫_ℂ‖ ≤ ‖Ψ‖ * (‖A‖ * ‖Ψ - Φ‖) :=
    (norm_inner_le_norm _ _).trans (by gcongr; exact A.le_opNorm _)
  linarith

namespace HasTailEnergy

variable {f : ι → κ → ℕ} {χ : ℝ} {Λ : ℕ → ℝ} (h : ∀ i, HasTailEnergy b H (f i) χ Λ)

include h

/-- **The weight of an eigenvector outside a simultaneous cutoff** of `N` sites is at most `N` times
the square of the bound on the tail of one site. -/
theorem norm_sub_starProjection_forall_sq_le {hH : ∀ x ∈ L, H x ∈ L} {Ψ : L2Closure b L} {μ : ℝ}
    (hΨ : (Ψ, (μ : ℂ) • Ψ) ∈
      (operatorOn (M := L) (toL2Closure b L) (H.restrict hH)).closure.graph) {m : ℕ} (n : ℕ)
    (hd : ∀ j ∈ Finset.Ico m (n + 1), μ < Λ j) :
    ‖(Ψ : ℓ²(κ, ℂ)) - (cutoffSpace fun k ↦ ∀ i, f i k ≤ n).starProjection (Ψ : ℓ²(κ, ℂ))‖ ^ 2 ≤
      Fintype.card ι * ((∏ j ∈ Finset.Ico m (n + 1), χ / (Λ j - μ)) * ‖Ψ‖) ^ 2 := by
  refine (ManyBody.norm_sub_starProjection_forall_sq_le (fun i k ↦ f i k ≤ n) _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
    ((h i).norm_sub_starProjection_le hΨ n hd) 2

omit [Fintype ι] in
/-- **Local observables in an eigenvector with a cutoff of the sites of a region.** Let `R` be a
finite set of sites and `P_R` the projection onto `f i ≤ n` for `i ∈ R`. The expectation value of a
bounded operator `A` changes by at most `2 ‖A‖ √|R| θ_n ‖Ψ‖²` when `Ψ` is replaced by `P_R Ψ`: the
number of all sites does not enter. -/
theorem norm_inner_sub_inner_starProjection_le {hH : ∀ x ∈ L, H x ∈ L} {Ψ : L2Closure b L} {μ : ℝ}
    (hΨ : (Ψ, (μ : ℂ) • Ψ) ∈
      (operatorOn (M := L) (toL2Closure b L) (H.restrict hH)).closure.graph) {m : ℕ} (n : ℕ)
    (hd : ∀ j ∈ Finset.Ico m (n + 1), μ < Λ j) (R : Finset ι) (A : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) :
    let Φ := (cutoffSpace fun k ↦ ∀ i : R, f i k ≤ n).starProjection (Ψ : ℓ²(κ, ℂ))
    ‖⟪(Ψ : ℓ²(κ, ℂ)), A Ψ⟫_ℂ - ⟪Φ, A Φ⟫_ℂ‖ ≤
      2 * ‖A‖ * √R.card * (∏ j ∈ Finset.Ico m (n + 1), χ / (Λ j - μ)) * ‖Ψ‖ ^ 2 := by
  intro Φ
  refine (ManyBody.norm_inner_sub_inner_starProjection_le _ A _).trans ?_
  rcases R.eq_empty_or_nonempty with rfl | ⟨i₀, -⟩
  · have h1 := norm_sub_starProjection_forall_sq_le (ι := (∅ : Finset ι))
      (f := fun i ↦ f i) (fun i ↦ h i) hΨ n hd
    have h2 : ‖(Ψ : ℓ²(κ, ℂ)) - Φ‖ = 0 := by
      refine (pow_eq_zero_iff two_ne_zero).1 (le_antisymm (h1.trans ?_) (sq_nonneg _))
      simp
    rw [h2]
    simp
  have hθ : 0 ≤ ∏ j ∈ Finset.Ico m (n + 1), χ / (Λ j - μ) := Finset.prod_nonneg fun j hj ↦
    div_nonneg (h i₀).nonneg (sub_nonneg.2 (hd j hj).le)
  have h1 := norm_sub_starProjection_forall_sq_le (ι := R) (f := fun i ↦ f i) (fun i ↦ h i) hΨ n hd
  have h2 : ‖(Ψ : ℓ²(κ, ℂ)) - Φ‖ ≤
      √R.card * ((∏ j ∈ Finset.Ico m (n + 1), χ / (Λ j - μ)) * ‖Ψ‖) := by
    refine le_of_sq_le_sq (h1.trans (le_of_eq ?_)) (by positivity)
    rw [mul_pow √_, Real.sq_sqrt (Nat.cast_nonneg _), Fintype.card_coe]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  change 2 * ‖A‖ * ‖Ψ‖ * _ = _
  ring

/-- **The coupling across a simultaneous cutoff** is the sum over the sites of the couplings across
the single cutoffs. -/
theorem abs_re_basisInner_forall_le (n : ℕ) (x : M) :
    |(basisInner b (x - cutoffEnd b (fun k ↦ ∀ i, f i k ≤ n) x)
        (H (cutoffEnd b (fun k ↦ ∀ i, f i k ≤ n) x))).re| ≤
      ∑ i, χ * ‖toL2 b (x - cutoffEnd b (fun k ↦ f i k ≤ n) x)‖ *
        ‖toL2 b (cutoffEnd b (fun k ↦ f i k = n) x)‖ := by
  classical
  set y := cutoffEnd b (fun k ↦ ∀ i, f i k ≤ n) x with hy
  -- a site at which the cutoff is violated
  have hex : ∀ k, ∃ i : Option ι, ¬(∀ i, f i k ≤ n) → ∃ j, i = some j ∧ n < f j k := fun k ↦ by
    by_cases hk : ∀ i, f i k ≤ n
    · exact ⟨none, fun h ↦ absurd hk h⟩
    · obtain ⟨j, hj⟩ := not_forall.1 hk
      exact ⟨some j, fun _ ↦ ⟨j, rfl, not_le.1 hj⟩⟩
  choose c hc using hex
  let z : ι → M := fun i ↦ cutoffEnd b (fun k ↦ (¬∀ i, f i k ≤ n) ∧ c k = some i) x
  have hz : x - y = ∑ i, z i := b.ext_elem fun k ↦ by
    simp only [hy, z, sub_cutoffEnd_eq, repr_cutoffEnd, map_sum, Finsupp.finsetSum_apply]
    by_cases hk : ∀ i, f i k ≤ n
    · simp [hk]
    · obtain ⟨j, hj, -⟩ := hc k hk
      simp [hk, hj]
  rw [hz, map_sum, LinearMap.sum_apply, Complex.re_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have h1 : ∀ k, (¬∀ i, f i k ≤ n) ∧ c k = some i → n < f i k := fun k hk ↦ by
    obtain ⟨j, hj, hjn⟩ := hc k hk.1
    rw [hk.2, Option.some_inj] at hj
    exact hj ▸ hjn
  have h2 : cutoffEnd b (fun k ↦ f i k ≤ n) (z i + y) = y := b.ext_elem fun k ↦ by
    simp only [hy, z, repr_cutoffEnd, map_add, Finsupp.add_apply]
    by_cases hk : ∀ i, f i k ≤ n
    · simp [hk]
    · by_cases hki : c k = some i
      · simp [hk, hki, h1 k ⟨hk, hki⟩]
      · simp [hk, hki]
  have h3 := (h i).coupling n (z i + y)
  rw [h2, add_sub_cancel_right] at h3
  refine h3.trans (mul_le_mul (mul_le_mul_of_nonneg_left ?_ (h i).nonneg) ?_ (norm_nonneg _)
    (mul_nonneg (h i).nonneg (norm_nonneg _)))
  · rw [sub_cutoffEnd_eq]
    exact norm_toL2_cutoffEnd_mono (fun k hk ↦ not_le.2 (h1 k hk)) x
  · have h4 : cutoffEnd b (fun k ↦ f i k = n) (z i + y) =
        cutoffEnd b (fun k ↦ f i k = n ∧ ∀ i, f i k ≤ n) x := b.ext_elem fun k ↦ by
      simp only [hy, z, repr_cutoffEnd, map_add, Finsupp.add_apply]
      by_cases hk : ∀ i, f i k ≤ n
      · simp [hk]
      · by_cases hki : c k = some i
        · simp [hk, (h1 k ⟨hk, hki⟩).ne']
        · simp [hk, hki]
    rw [h4]
    exact norm_toL2_cutoffEnd_mono (fun _ hk ↦ hk.1) x

variable {E₀ : ℝ} (hE₀ : ∀ x, E₀ * ‖toL2 b x‖ ^ 2 ≤ (basisInner b x (H x)).re)
  (hH : ∀ x ∈ L, H x ∈ L)
  (hq : ∀ s : Finset κ, ∃ q : κ → Prop, {k | q k}.Finite ∧ (∀ k ∈ s, q k) ∧
    ∀ [DecidablePred q], ∀ x ∈ L, cutoffEnd b q x ∈ L)

include hE₀ hH hq

/-- **A Rayleigh bound of the operator with a simultaneous cutoff** from one of the operator. -/
theorem mem_minMaxBoundsOn_cutoff_forall {m n : ℕ}
    (hPL : ∀ x ∈ L, cutoffEnd b (fun k ↦ ∀ i, f i k ≤ n) x ∈ L) {e : ℝ}
    (hd : ∀ j ∈ Finset.Ico m (n + 1), e < Λ j)
    (hN : Fintype.card ι * (∏ j ∈ Finset.Ico m (n + 1), χ / (Λ j - e)) ^ 2 < 1)
    (he : e ∈ minMaxBoundsOn b H L k) :
    e + Fintype.card ι * ((e - E₀) * (∏ j ∈ Finset.Ico m (n + 1), χ / (Λ j - e)) ^ 2 +
        2 * χ * (∏ j ∈ Finset.Ico m n, χ / (Λ j - e)) *
          ∏ j ∈ Finset.Ico m (n + 1), χ / (Λ j - e)) /
        (1 - Fintype.card ι * (∏ j ∈ Finset.Ico m (n + 1), χ / (Λ j - e)) ^ 2) ∈
      minMaxBoundsOn b H (L ⊓ cutoffSpan b fun k ↦ ∀ i, f i k ≤ n) k := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · have h1 : L ⊓ cutoffSpan b (fun k ↦ ∀ i, f i k ≤ n) = L :=
      inf_eq_left.2 fun x _ ↦ mem_cutoffSpan.2 fun k _ i ↦ hι.elim i
    rw [h1]
    simpa using he
  have hsymm : IsAdjoint b H H := (h i₀).symm
  have hχ0 : 0 ≤ χ := (h i₀).nonneg
  obtain ⟨t, ht⟩ := exists_finset_mem_minMaxBoundsOn he
  obtain ⟨q, hqfin, hqt, hqL⟩ := hq t
  have heq := ht q hqt
  have hXfin : FiniteDimensional ℂ (cutoffSpan b q) := finiteDimensional_cutoffSpan hqfin
  have : FiniteDimensional ℂ (L ⊓ cutoffSpan b q : Submodule ℂ M) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have hform : ∀ x ∈ cutoffSpan b q, ∀ y, basisInner b x (cutoffEnd b q (H y)) =
      basisInner b x (H y) := fun x hx y ↦ by rw [← isAdjoint_cutoffEnd, cutoffEnd_eq_self hx]
  have heq' : e ∈ minMaxBoundsOn b (cutoffEnd b q * H) (L ⊓ cutoffSpan b q) k := by
    rwa [minMaxBoundsOn_congr (H := H) (H' := cutoffEnd b q * H) (L := L ⊓ cutoffSpan b q)
      fun x hx ↦ hform x hx.2 x]
  obtain ⟨S, hSX, hSk, hSinv, hSe⟩ := exists_invariant_of_mem_minMaxBoundsOn
    (cutoffEnd_mul_mem hH hqL) (fun x hx y hy ↦ by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hform x hx.2, ← star_basisInner, hform y hy.2,
        star_basisInner, hsymm]) heq'
  have hSe' : ∀ x ∈ S, (basisInner b x (H x)).re ≤ e * (basisInner b x x).re := fun x hx ↦ by
    have := hSe x hx
    rwa [mul_apply_eq_comp, hform x (hSX hx).2] at this
  have htail := fun i ↦ (h i).norm_sub_cutoffEnd_le hE₀ (fun x hx ↦ (hSX hx).2) hSinv hSe' (m := m)
    n hd
  set θ := ∏ j ∈ Finset.Ico m (n + 1), χ / (Λ j - e) with hθ
  set θ' := ∏ j ∈ Finset.Ico m n, χ / (Λ j - e) with hθ'
  set N : ℝ := (Fintype.card ι : ℝ)
  have hpos : ∀ j ∈ Finset.Ico m (n + 1), 0 ≤ χ / (Λ j - e) := fun j hj ↦
    div_nonneg hχ0 (sub_nonneg.2 (hd j hj).le)
  have hθ0 : 0 ≤ θ := Finset.prod_nonneg hpos
  have hθ'0 : 0 ≤ θ' := Finset.prod_nonneg fun j hj ↦
    hpos j (Finset.mem_Ico.2 (by rw [Finset.mem_Ico] at hj; omega))
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hden : 0 < 1 - N * θ ^ 2 := sub_pos.2 hN
  set p : κ → Prop := fun k ↦ ∀ i, f i k ≤ n with hp
  have hz : ∀ x ∈ S, ‖toL2 b (x - cutoffEnd b p x)‖ ^ 2 ≤ N * θ ^ 2 * ‖toL2 b x‖ ^ 2 := by
    intro x hx
    refine (norm_sub_cutoffEnd_forall_sq_le (p := fun i k ↦ f i k ≤ n) x).trans ?_
    rw [mul_assoc, ← mul_pow, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) ((htail i).2 x hx) 2
  have hcoup : ∀ x ∈ S, |(basisInner b (x - cutoffEnd b p x) (H (cutoffEnd b p x))).re| ≤
      N * (χ * θ * θ') * ‖toL2 b x‖ ^ 2 := by
    intro x hx
    refine (abs_re_basisInner_forall_le h n x).trans ?_
    rw [mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : ‖toL2 b (cutoffEnd b (fun k ↦ f i k = n) x)‖ ≤ θ' * ‖toL2 b x‖ := by
      refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) ((htail i).1 x hx)
      rw [norm_sq_tail_eq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left ((htail i).2 x hx) hχ0) h1 (norm_nonneg _)
      (by positivity)).trans (le_of_eq (by ring))
  have hY : ∀ x ∈ S, (1 - N * θ ^ 2) * ‖toL2 b x‖ ^ 2 ≤ ‖toL2 b (cutoffEnd b p x)‖ ^ 2 :=
    fun x hx ↦ by
      have h1 := hz x hx
      rw [norm_toL2_sq_eq_add (p := p) x] at h1 ⊢
      linarith
  have hinj : ∀ x ∈ S, cutoffEnd b p x = 0 → x = 0 := fun x hx h0 ↦ by
    have h1 := hY x hx
    rw [h0, map_zero, norm_zero, zero_pow two_ne_zero] at h1
    have h2 : ‖toL2 b x‖ ^ 2 = 0 := le_antisymm
      (nonpos_of_mul_nonpos_right h1 hden) (sq_nonneg _)
    exact toL2_injective (b := b) (by
      rw [map_zero]; exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2))
  refine ⟨S.map (cutoffEnd b p), le_inf ?_ ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hPL x (hSX hx).1
  · rintro _ ⟨x, -, rfl⟩
    exact cutoffEnd_mem x
  · have h1 : Function.Injective ((cutoffEnd b p).domRestrict S) := by
      refine (injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext (hinj x x.property hx)
    rw [← hSk, ← LinearMap.finrank_range_of_inj h1, LinearMap.range_domRestrict]
  · rintro _ ⟨x, hx, rfl⟩
    have h1 := hSe' x hx
    have h2 := (abs_le.1 (hcoup x hx)).1
    have h3 := hE₀ (x - cutoffEnd b p x)
    have h4 := hz x hx
    have h5 := hY x hx
    have h6 := norm_toL2_sq_eq_add (b := b) (p := p) x
    have h7 := hE₀ x
    have h8 : (basisInner b x (H x)).re =
        (basisInner b (cutoffEnd b p x) (H (cutoffEnd b p x))).re +
          2 * (basisInner b (x - cutoffEnd b p x) (H (cutoffEnd b p x))).re +
          (basisInner b (x - cutoffEnd b p x) (H (x - cutoffEnd b p x))).re := by
      generalize hyd : cutoffEnd b p x = y
      generalize hzd : x - y = z
      have h9 : (basisInner b y (H z)).re = (basisInner b z (H y)).re := by
        rw [← hsymm y z, ← star_basisInner]
        rfl
      rw [show x = y + z by rw [← hzd, add_sub_cancel]]
      simp only [map_add, LinearMap.add_apply, Complex.add_re, h9]
      ring
    rw [re_basisInner_self] at h1 ⊢
    set X := ‖toL2 b x‖ ^ 2 with hX
    set Y := ‖toL2 b (cutoffEnd b p x)‖ ^ 2
    set Z := ‖toL2 b (x - cutoffEnd b p x)‖ ^ 2
    have hX0 : 0 ≤ X := sq_nonneg _
    have h9 : 0 ≤ (e - E₀) * X := by linarith
    have h10 : (e - E₀) * Z ≤ N * θ ^ 2 * ((e - E₀) * X) := by
      rcases hX0.eq_or_lt with h0 | h0
      · have : Z = 0 := le_antisymm (by rw [← h0, mul_zero] at h4; exact h4) (sq_nonneg _)
        rw [this, ← h0]; simp
      · have h11 : 0 ≤ e - E₀ := nonneg_of_mul_nonneg_left h9 h0
        nlinarith [mul_le_mul_of_nonneg_left h4 h11]
    set A := N * ((e - E₀) * θ ^ 2 + 2 * χ * θ' * θ)
    have h11 : (basisInner b (cutoffEnd b p x) (H (cutoffEnd b p x))).re ≤ e * Y + A * X := by
      have h12 : e * X = e * Y + e * Z := by rw [h6]; ring
      simp only [A]
      linarith
    have h12 : 0 ≤ A * X := by
      have : A * X = N * θ ^ 2 * ((e - E₀) * X) + N * (2 * χ * θ' * θ) * X := by
        simp only [A]; ring
      rw [this]; positivity
    have h13 : A * X ≤ A / (1 - N * θ ^ 2) * Y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hden]
      rcases hX0.eq_or_lt with h0 | h0
      · have h14 : 0 ≤ Y := sq_nonneg _
        have : Y = 0 := by
          have : Z = 0 := le_antisymm (by rw [← h0, mul_zero] at h4; exact h4) (sq_nonneg _)
          linarith
        rw [this, ← h0]; simp
      · have h14 : 0 ≤ A := nonneg_of_mul_nonneg_left h12 h0
        nlinarith [mul_le_mul_of_nonneg_left h5 h14]
    linarith

/-- The trial space for level `k` survives the simultaneous cutoff. This gives
both bounds on the restricted min–max value, including the lower bound for
which nonemptiness at the cutoff is essential. -/
theorem minMaxValueOn_cutoff_forall_mem {m n : ℕ}
    (hPL : ∀ x ∈ L, cutoffEnd b (fun k ↦ ∀ i, f i k ≤ n) x ∈ L)
    (hne : (minMaxBoundsOn b H L k).Nonempty)
    (hd : ∀ j ∈ Finset.Ico m (n + 1), minMaxValueOn b H L k < Λ j) :
    let μ := minMaxValueOn b H L k
    let θ := fun n : ℕ ↦ ∏ j ∈ Finset.Ico m n, χ / (Λ j - μ)
    Fintype.card ι * θ (n + 1) ^ 2 < 1 →
    (minMaxBoundsOn b H (L ⊓ cutoffSpan b fun k ↦ ∀ i, f i k ≤ n) k).Nonempty ∧
      minMaxValueOn b H (L ⊓ cutoffSpan b fun k ↦ ∀ i, f i k ≤ n) k ∈
        Set.Icc μ (μ + Fintype.card ι * ((μ - E₀) * θ (n + 1) ^ 2 + 2 * χ * θ n * θ (n + 1)) /
        (1 - Fintype.card ι * θ (n + 1) ^ 2)) := by
  intro μ θ hN
  have hb : ∀ L' : Submodule ℂ M, BddBelow (minMaxBoundsOn b H L' k) := fun L' ↦
    ⟨E₀, fun _ ↦ le_of_mem_minMaxBoundsOn_of_forall hE₀⟩
  have hcont : ∀ n' ≤ n + 1,
      ContinuousAt (fun e : ℝ ↦ ∏ j ∈ Finset.Ico m n', χ / (Λ j - e)) μ := fun n' hn' ↦
    tendsto_finsetProd _ fun j hj ↦ continuousAt_const.div (continuousAt_const.sub continuousAt_id)
      (sub_pos.2 (hd j (Finset.mem_Ico.2 (by rw [Finset.mem_Ico] at hj; omega)))).ne'
  have h1 := hcont (n + 1) le_rfl
  have h2 := hcont n (Nat.le_succ n)
  have h3 : ContinuousAt (fun e : ℝ ↦
      1 - Fintype.card ι * (∏ j ∈ Finset.Ico m (n + 1), χ / (Λ j - e)) ^ 2) μ :=
    continuousAt_const.sub (continuousAt_const.mul (h1.pow 2))
  have hevent : ∀ᶠ e in 𝓝 μ, (∀ j ∈ Finset.Ico m (n + 1), e < Λ j) ∧
      Fintype.card ι * (∏ j ∈ Finset.Ico m (n + 1), χ / (Λ j - e)) ^ 2 < 1 :=
    ((eventually_all_finset (Finset.Ico m (n + 1))).2 fun j hj ↦ gt_mem_nhds (hd j hj)).and
      ((h3.eventually (lt_mem_nhds (sub_pos.2 hN))).mono fun _ he ↦ sub_pos.1 he)
  have hcut : (minMaxBoundsOn b H (L ⊓ cutoffSpan b fun k ↦ ∀ i, f i k ≤ n) k).Nonempty := by
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hevent
    obtain ⟨e, he, hee⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hδ)
    obtain ⟨he₁, he₂⟩ := hδ' (y := e) (by
      have hμ : μ ≤ e := csInf_le (hb L) he
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hμ)]
      exact sub_lt_iff_lt_add'.2 hee)
    exact ⟨_, mem_minMaxBoundsOn_cutoff_forall h hE₀ hH hq hPL he₁ he₂ he⟩
  refine ⟨hcut, minMaxValueOn_le_cutoff (hb L) hcut, ?_⟩
  refine minMaxValueOn_le_of_forall (r := fun e ↦ e + Fintype.card ι *
    ((e - E₀) * (∏ j ∈ Finset.Ico m (n + 1), χ / (Λ j - e)) ^ 2 +
        2 * χ * (∏ j ∈ Finset.Ico m n, χ / (Λ j - e)) *
          ∏ j ∈ Finset.Ico m (n + 1), χ / (Λ j - e)) /
        (1 - Fintype.card ι * (∏ j ∈ Finset.Ico m (n + 1), χ / (Λ j - e)) ^ 2))
    hne (hb L) (hb _) ?_ ?_
  · exact continuousAt_id.add ((continuousAt_const.mul
      (((continuousAt_id.sub continuousAt_const).mul (h1.pow 2)).add
        ((continuousAt_const.mul h2).mul h1))).div h3 (sub_pos.2 hN).ne')
  · filter_upwards [hevent] with e hevent' he
    exact mem_minMaxBoundsOn_cutoff_forall h hE₀ hH hq hPL hevent'.1 hevent'.2 he

/-- **The error of a simultaneous cutoff is proportional to the number of sites**: with
`θ_n = ∏_{j = m}^{n} χ / (Λ j - μ)`, for a lower bound `E₀` of `H` and if `N θ_n² < 1`, the `k`-th
eigenvalue of the truncated operator is at most
`μ + N ((μ - E₀) θ_n² + 2 χ θ_{n-1} θ_n) / (1 - N θ_n²)`, where `μ` is the `k`-th eigenvalue. -/
theorem minMaxValueOn_cutoff_forall_le {m n : ℕ}
    (hPL : ∀ x ∈ L, cutoffEnd b (fun k ↦ ∀ i, f i k ≤ n) x ∈ L)
    (hne : (minMaxBoundsOn b H L k).Nonempty)
    (hd : ∀ j ∈ Finset.Ico m (n + 1), minMaxValueOn b H L k < Λ j) :
    let μ := minMaxValueOn b H L k
    let θ := fun n : ℕ ↦ ∏ j ∈ Finset.Ico m n, χ / (Λ j - μ)
    Fintype.card ι * θ (n + 1) ^ 2 < 1 →
    minMaxValueOn b H (L ⊓ cutoffSpan b fun k ↦ ∀ i, f i k ≤ n) k ≤
      μ + Fintype.card ι * ((μ - E₀) * θ (n + 1) ^ 2 + 2 * χ * θ n * θ (n + 1)) /
        (1 - Fintype.card ι * θ (n + 1) ^ 2) := by
  intro μ θ hN
  exact (minMaxValueOn_cutoff_forall_mem h hE₀ hH hq hPL hne hd hN).2.2

end HasTailEnergy

/-! ### The hypotheses for diagonal operators with bounded terms -/

/-- The energy of a vector of `L` is at least the lowest min–max value on `L`. -/
theorem minMaxValueOn_mul_le {L : Submodule ℂ M} (hb : BddBelow (minMaxBoundsOn b H L 0)) {x : M}
    (hxL : x ∈ L) : minMaxValueOn b H L 0 * ‖toL2 b x‖ ^ 2 ≤ (basisInner b x (H x)).re := by
  by_cases hx : x = 0
  · simp [hx]
  have h0 : 0 < ‖toL2 b x‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 ((map_ne_zero_iff _ (toL2_injective b)).2 hx)) 2
  rw [← le_div_iff₀ h0]
  refine csInf_le hb ⟨Submodule.span ℂ {x}, (Submodule.span_singleton_le_iff_mem _ _).2 hxL,
    finrank_span_singleton hx, fun y hy ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have h1 : (basisInner b (c • x) (H (c • x))).re = ‖c‖ ^ 2 * (basisInner b x (H x)).re := by
    simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← Complex.re_ofReal_mul]
    congr 2
    rw [mul_comm]
    push_cast
    exact Complex.conj_mul' c
  rw [h1, re_basisInner_self, map_smul, norm_smul, mul_pow]
  rw [mul_left_comm, div_mul_cancel₀ _ h0.ne']

/-- The energy of a vector is at least the lowest min–max value on all vectors. -/
theorem minMaxValueOn_top_mul_le (hb : BddBelow (minMaxBoundsOn b H ⊤ 0)) (x : M) :
    minMaxValueOn b H ⊤ 0 * ‖toL2 b x‖ ^ 2 ≤ (basisInner b x (H x)).re :=
  minMaxValueOn_mul_le hb Submodule.mem_top

/-- Every finite set of basis vectors lies in a finite cutoff that preserves a space of vectors
preserved by the diagonal part. -/
theorem IsDiagonalAddTerms.exists_finite_cutoff {τ : Type*} [Fintype τ] {ω : κ → ℝ}
    {T : τ → Module.End ℂ M} {c : τ → ℝ} (h : IsDiagonalAddTerms b H ω T c)
    (hfin : ∀ r, {k | ω k ≤ r}.Finite) (hH : ∀ x ∈ L, H x ∈ L)
    (hTL : ∀ x ∈ L, (∑ a, T a) x ∈ L) (s : Finset κ) :
    ∃ q : κ → Prop, {k | q k}.Finite ∧ (∀ k ∈ s, q k) ∧
      ∀ [DecidablePred q], ∀ x ∈ L, cutoffEnd b q x ∈ L := by
  obtain ⟨r, hr⟩ := (s.finite_toSet.image ω).bddAbove
  refine ⟨fun k ↦ ω k ≤ r, hfin r, fun k hk ↦ hr ⟨k, hk, rfl⟩, fun {_} ↦ ?_⟩
  refine cutoffEnd_mem_of_diagonal (D := H - ∑ a, T a) (fun k ↦ ?_)
    (fun x hx ↦ L.sub_mem (hH x hx) (hTL x hx)) (· ≤ r)
  rw [LinearMap.sub_apply, h.apply_basis, LinearMap.sum_apply, add_sub_cancel_right]

end ManyBody

end
