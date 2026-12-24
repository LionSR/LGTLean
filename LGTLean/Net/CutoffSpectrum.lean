/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MinMaxEigenvalues
import LGTLean.Net.Leakage.Adjoint

/-!
# The spectrum as the limit of the truncated spectra

Let `M` have a basis `b` and let `H = D + V` act on `M`, with `D` diagonal with real entries `ω` and
`V` a finite sum of symmetric terms of total norm at most `v` (`ManyBody.IsDiagonalAddTerms`). Let
`L` be a subspace of `M`, for instance the gauge-invariant states. A cutoff is a property `p` of the
basis vectors, with the projection `P` (`ManyBody.cutoffEnd`) onto their span
(`ManyBody.cutoffSpan`). The truncated operator is `P H P` on `L ∩ P M`. Its quadratic form is that
of `H`, so its `k`-th min–max value is `minMaxValueOn b H (L ⊓ cutoffSpan b p) k`, which we denote
by `μ_k(p)`, while `μ_k` is the `k`-th min–max value of `H` on `L`.

* The values `μ_k(p)` are the eigenvalues of the truncated operator
  (`ManyBody.IsDiagonalAddTerms.isGroundEnergy_cutoffOperator`,
  `ManyBody.IsDiagonalAddTerms.isGappedOperator_cutoffOperator`).
* They decrease when the cutoff is raised and are at least `μ_k`
  (`ManyBody.minMaxValueOn_cutoff_anti`, `ManyBody.minMaxValueOn_le_cutoff`).
* They tend to `μ_k` along every family of cutoffs that eventually contains each basis vector
  (`ManyBody.tendsto_minMaxValueOn_cutoff`). This uses only that the quadratic form is bounded
  below: neither the diagonal form of `H` nor a compatibility of `L` with the cutoff.
* If `P L ⊆ L` and `ω ≥ Λ` outside the cutoff, with `Λ > v + μ_k`, then
  `μ_k ≤ μ_k(p) ≤ μ_k + v² / (Λ - v - μ_k)`
  (`ManyBody.IsDiagonalAddTerms.minMaxValueOn_cutoff_le`). Only the part of `V` between the cutoff
  and its complement enters the numerator
  (`ManyBody.IsDiagonalAddTerms.mem_minMaxBoundsOn_cutoff_of_coupling`), which is used in
  `LGTLean/Net/CutoffDecay.lean` to improve the error to one decaying faster than every
  exponential.
* Hence the difference of two eigenvalues, in particular the gap, converges with an explicit error
  (`ManyBody.IsDiagonalAddTerms.abs_gap_cutoff_sub_le`), at every size of `V`.

*Proof of the error bound.* Let `W` be a trial space for `H` with Rayleigh bound `e`, and for
`x ∈ W` let `y = P x`, `z = x - y`. As `D` commutes with `P`,
`⟨y, H y⟩ = ⟨x, H x⟩ - 2 Re ⟨z, V y⟩ - ⟨z, H z⟩ ≤ e ‖y‖² + 2 v ‖y‖ ‖z‖ - (Λ - v - e) ‖z‖²`,
which is at most `(e + v² / (Λ - v - e)) ‖y‖²`. The same inequality shows that `P` is injective on
`W`, so `P W` is a trial space for the truncated operator.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology LGT
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M]

/-! ### The span of the basis vectors of a cutoff -/

section Span

variable (b : Module.Basis κ ℂ M)

/-- The span of the basis vectors with the property `p`. -/
def cutoffSpan (p : κ → Prop) : Submodule ℂ M :=
  (Finsupp.supported ℂ ℂ {k | p k}).comap b.repr.toLinearMap

variable {b} {p q : κ → Prop}

theorem mem_cutoffSpan {x : M} : x ∈ cutoffSpan b p ↔ ∀ k, b.repr x k ≠ 0 → p k := by
  rw [cutoffSpan, Submodule.mem_comap, Finsupp.mem_supported]
  exact ⟨fun h k hk ↦ h (Finsupp.mem_support_iff.2 hk),
    fun h k hk ↦ h k (Finsupp.mem_support_iff.1 hk)⟩

theorem cutoffSpan_mono (h : ∀ k, p k → q k) : cutoffSpan b p ≤ cutoffSpan b q := fun _ hx ↦
  mem_cutoffSpan.2 fun k hk ↦ h k (mem_cutoffSpan.1 hx k hk)

theorem repr_cutoffEnd [DecidablePred p] (x : M) (k : κ) :
    b.repr (cutoffEnd b p x) k = if p k then b.repr x k else 0 :=
  repr_map_apply_of_basis b (cutoffEnd_basis p) x k

theorem cutoffEnd_mem [DecidablePred p] (x : M) : cutoffEnd b p x ∈ cutoffSpan b p :=
  mem_cutoffSpan.2 fun k hk ↦ by
    rw [repr_cutoffEnd] at hk
    by_contra h
    simp [h] at hk

theorem cutoffEnd_eq_self [DecidablePred p] {x : M} (hx : x ∈ cutoffSpan b p) :
    cutoffEnd b p x = x := b.ext_elem fun k ↦ by
  rw [repr_cutoffEnd]
  split_ifs with h
  · rfl
  · by_contra h1
    exact h (mem_cutoffSpan.1 hx k (Ne.symm h1))

theorem isAdjoint_cutoffEnd [DecidablePred p] : IsAdjoint b (cutoffEnd b p) (cutoffEnd b p) :=
  basisInner_map_left b (cutoffEnd_basis p)

theorem norm_toL2_cutoffEnd_le [DecidablePred p] (x : M) :
    ‖toL2 b (cutoffEnd b p x)‖ ≤ ‖toL2 b x‖ := by
  rw [toL2_cutoffEnd]
  exact (cutoffSpace p).norm_starProjection_apply_le _

/-- The part outside the cutoff is orthogonal to the cutoff. -/
theorem basisInner_sub_cutoffEnd [DecidablePred p] (x : M) {y : M} (hy : y ∈ cutoffSpan b p) :
    basisInner b (x - cutoffEnd b p x) y = 0 := by
  rw [map_sub, LinearMap.sub_apply, isAdjoint_cutoffEnd x y, cutoffEnd_eq_self hy, sub_self]

theorem re_basisInner_self (x : M) : (basisInner b x x).re = ‖toL2 b x‖ ^ 2 := by
  rw [← ofReal_norm_toL2_sq, Complex.ofReal_re]

/-- Pythagoras for the parts inside and outside the cutoff. -/
theorem norm_toL2_sq_eq_add [DecidablePred p] (x : M) :
    ‖toL2 b x‖ ^ 2 = ‖toL2 b (cutoffEnd b p x)‖ ^ 2 + ‖toL2 b (x - cutoffEnd b p x)‖ ^ 2 := by
  have h := basisInner_sub_cutoffEnd x (cutoffEnd_mem (b := b) (p := p) x)
  have h' : basisInner b (cutoffEnd b p x) (x - cutoffEnd b p x) = 0 := by
    rw [← star_basisInner, h, star_zero]
  rw [← re_basisInner_self, ← re_basisInner_self, ← re_basisInner_self, ← Complex.add_re]
  congr 1
  conv_lhs => rw [← add_sub_cancel (cutoffEnd b p x) x]
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h, h', zero_add, add_zero]

theorem abs_re_basisInner_le (x y : M) :
    |(basisInner b x y).re| ≤ ‖toL2 b x‖ * ‖toL2 b y‖ := by
  rw [← inner_toL2]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

end Span

variable {b : Module.Basis κ ℂ M} {H : Module.End ℂ M} {L : Submodule ℂ M} {k : ℕ}

/-! ### Monotonicity and convergence -/

/-- The levels without a trial space have no trial space in a smaller subspace. -/
theorem minMaxValueOn_anti {L L' : Submodule ℂ M} (hL : L ≤ L')
    (hb : BddBelow (minMaxBoundsOn b H L' k)) (hne : (minMaxBoundsOn b H L k).Nonempty) :
    minMaxValueOn b H L' k ≤ minMaxValueOn b H L k :=
  csInf_le_csInf hb hne (minMaxBoundsOn_mono hL)

/-- **The truncated eigenvalues are at least the eigenvalues.** -/
theorem minMaxValueOn_le_cutoff (hb : BddBelow (minMaxBoundsOn b H L k)) {p : κ → Prop}
    (hne : (minMaxBoundsOn b H (L ⊓ cutoffSpan b p) k).Nonempty) :
    minMaxValueOn b H L k ≤ minMaxValueOn b H (L ⊓ cutoffSpan b p) k :=
  minMaxValueOn_anti inf_le_left hb hne

/-- **The truncated eigenvalues decrease when the cutoff is raised.** -/
theorem minMaxValueOn_cutoff_anti (hb : BddBelow (minMaxBoundsOn b H L k)) {p q : κ → Prop}
    (hpq : ∀ k, p k → q k) (hne : (minMaxBoundsOn b H (L ⊓ cutoffSpan b p) k).Nonempty) :
    minMaxValueOn b H (L ⊓ cutoffSpan b q) k ≤ minMaxValueOn b H (L ⊓ cutoffSpan b p) k :=
  minMaxValueOn_anti (inf_le_inf_left _ (cutoffSpan_mono hpq))
    (hb.mono (minMaxBoundsOn_mono inf_le_left)) hne

/-- A Rayleigh bound is one of the truncated operator as soon as the cutoff contains finitely many
basis vectors. -/
theorem exists_finset_mem_minMaxBoundsOn {e : ℝ} (he : e ∈ minMaxBoundsOn b H L k) :
    ∃ s : Finset κ, ∀ p : κ → Prop, (∀ k ∈ s, p k) →
      e ∈ minMaxBoundsOn b H (L ⊓ cutoffSpan b p) k := by
  obtain ⟨W, hW, hk, hWe⟩ := he
  have : Module.Finite ℂ W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨s, hs⟩ := exists_support_repr_subset b W
  exact ⟨s, fun p hp ↦ ⟨W, le_inf hW fun x hx ↦ mem_cutoffSpan.2 fun k hk ↦
    hp k (hs x hx (Finsupp.mem_support_iff.2 hk)), hk, hWe⟩⟩

/-- **The truncated eigenvalues converge to the eigenvalues**: for an operator whose quadratic form
is bounded below, a subspace `L` and a family of cutoffs that eventually contains every basis
vector, the `k`-th min–max value on the truncation of `L` tends to the `k`-th min–max value on
`L`. -/
theorem tendsto_minMaxValueOn_cutoff (hb : BddBelow (minMaxBoundsOn b H L k)) {ι : Type*}
    {l : Filter ι} {p : ι → κ → Prop} (hp : ∀ k, ∀ᶠ i in l, p i k) :
    Tendsto (fun i ↦ minMaxValueOn b H (L ⊓ cutoffSpan b (p i)) k) l
      (𝓝 (minMaxValueOn b H L k)) := by
  rcases (minMaxBoundsOn b H L k).eq_empty_or_nonempty with h0 | hne
  · have h1 : ∀ i, minMaxValueOn b H (L ⊓ cutoffSpan b (p i)) k = minMaxValueOn b H L k :=
      fun i ↦ by
        have h2 := Set.subset_empty_iff.1 (h0 ▸ minMaxBoundsOn_mono (b := b) (T := H) (k := k)
          (inf_le_left : L ⊓ cutoffSpan b (p i) ≤ L))
        rw [minMaxValueOn, minMaxValueOn, h0, h2]
    simp only [h1]
    exact tendsto_const_nhds
  have hev : ∀ e ∈ minMaxBoundsOn b H L k, ∀ᶠ i in l,
      e ∈ minMaxBoundsOn b H (L ⊓ cutoffSpan b (p i)) k := fun e he ↦ by
    obtain ⟨s, hs⟩ := exists_finset_mem_minMaxBoundsOn he
    filter_upwards [(eventually_all_finset s).2 fun k _ ↦ hp k] with i hi
    exact hs _ hi
  obtain ⟨e₀, he₀⟩ := hne
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [hev e₀ he₀] with i hi
    exact ha.trans_le (minMaxValueOn_le_cutoff hb ⟨_, hi⟩)
  · obtain ⟨e, he, hea⟩ := exists_lt_of_csInf_lt ⟨e₀, he₀⟩ ha
    filter_upwards [hev e he] with i hi
    exact (csInf_le (hb.mono (minMaxBoundsOn_mono inf_le_left)) hi).trans_lt hea

/-- **The differences of the truncated eigenvalues converge**, in particular the gap. -/
theorem tendsto_gap_cutoff {j : ℕ} (hb : BddBelow (minMaxBoundsOn b H L k))
    (hb' : BddBelow (minMaxBoundsOn b H L j)) {ι : Type*} {l : Filter ι} {p : ι → κ → Prop}
    (hp : ∀ k, ∀ᶠ i in l, p i k) :
    Tendsto (fun i ↦ minMaxValueOn b H (L ⊓ cutoffSpan b (p i)) j -
      minMaxValueOn b H (L ⊓ cutoffSpan b (p i)) k) l
      (𝓝 (minMaxValueOn b H L j - minMaxValueOn b H L k)) :=
  (tendsto_minMaxValueOn_cutoff hb' hp).sub (tendsto_minMaxValueOn_cutoff hb hp)

/-- Rayleigh bounds with an error that depends continuously on the energy give the same error for
the min–max value. -/
theorem minMaxValueOn_le_of_forall {L' : Submodule ℂ M} {r : ℝ → ℝ}
    (hne : (minMaxBoundsOn b H L k).Nonempty) (hb : BddBelow (minMaxBoundsOn b H L k))
    (hb' : BddBelow (minMaxBoundsOn b H L' k)) (hr : ContinuousAt r (minMaxValueOn b H L k))
    (hr' : ∀ᶠ e in 𝓝 (minMaxValueOn b H L k), e ∈ minMaxBoundsOn b H L k →
      r e ∈ minMaxBoundsOn b H L' k) :
    minMaxValueOn b H L' k ≤ r (minMaxValueOn b H L k) := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have h1 := (hr.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).and hr'
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨e, he, hee⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hδ)
  obtain ⟨h2, h3⟩ := hδ' (y := e) (by
    have h4 : minMaxValueOn b H L k ≤ e := csInf_le hb he
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 h4)]
    exact sub_lt_iff_lt_add'.2 hee)
  exact (csInf_le hb' (h3 he)).trans_lt h2

/-- A function with finitely many values below every level is bounded below. -/
theorem exists_le_of_finite {ω : κ → ℝ} (hfin : ∀ e, {k | ω k ≤ e}.Finite) :
    ∃ m, ∀ k, m ≤ ω k := by
  obtain ⟨m, hm⟩ := ((hfin 0).image ω).bddBelow
  refine ⟨min m 0, fun k ↦ ?_⟩
  by_cases hk : ω k ≤ 0
  · exact (min_le_left _ _).trans (hm ⟨k, hk, rfl⟩)
  · exact (min_le_right _ _).trans (not_le.1 hk).le

namespace IsDiagonalAddTerms

variable {τ : Type*} [Fintype τ] {ω : κ → ℝ} {T : τ → Module.End ℂ M} {c : τ → ℝ}
  (h : IsDiagonalAddTerms b H ω T c)

include h

/-! ### The quadratic form -/

theorem repr_apply (x : M) (k : κ) :
    b.repr (H x) k = (ω k : ℂ) * b.repr x k + b.repr ((∑ a, T a) x) k := by
  classical
  have h1 : Finsupp.lapply k ∘ₗ b.repr.toLinearMap ∘ₗ H =
      (ω k : ℂ) • (Finsupp.lapply k ∘ₗ b.repr.toLinearMap) +
        Finsupp.lapply k ∘ₗ b.repr.toLinearMap ∘ₗ (∑ a, T a) := b.ext fun j ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.add_apply,
      LinearMap.smul_apply, h.apply_basis', map_add, map_smul, Finsupp.lapply_apply, b.repr_self,
      smul_eq_mul]
    by_cases hj : j = k
    · rw [hj]
    · simp [hj]
  exact LinearMap.congr_fun h1 x

theorem isAdjoint_sum : IsAdjoint b (∑ a, T a) (∑ a, T a) := .sum _ fun a _ x y ↦ h.symm a x y

/-- The operator is symmetric. -/
theorem isAdjoint : IsAdjoint b H H := isAdjoint_iff.2 fun k l ↦ by
  classical
  have h1 := isAdjoint_iff.1 h.isAdjoint_sum k l
  rw [h.repr_apply, h.repr_apply, star_add, h1, b.repr_self, b.repr_self]
  by_cases hkl : k = l
  · subst hkl; simp
  · simp [hkl, Ne.symm hkl]

/-- The quadratic form is bounded below by the least entry of the diagonal on the support, up to
the norm of the terms. -/
theorem mul_norm_sq_le {Λ : ℝ} {x : M} (hx : ∀ k, b.repr x k ≠ 0 → Λ ≤ ω k) :
    (Λ - ∑ a, c a) * ‖toL2 b x‖ ^ 2 ≤ (basisInner b x (H x)).re := by
  have h1 : (basisInner b x ((∑ a, T a) x)).re + Λ * ‖toL2 b x‖ ^ 2 ≤
      (basisInner b x (H x)).re := by
    rw [norm_toL2_sq x _ subset_rfl, basisInner_eq_sum b subset_rfl, basisInner_eq_sum b subset_rfl,
      Complex.re_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [h.repr_apply, mul_add, Complex.add_re, add_comm]
    refine add_le_add ?_ le_rfl
    have h2 : star (b.repr x k) * ((ω k : ℂ) * b.repr x k) =
        ((ω k * ‖b.repr x k‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_left_comm, Complex.star_def, Complex.conj_mul']
      push_cast; ring
    rw [h2, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_right (hx k (Finsupp.mem_support_iff.1 hk)) (sq_nonneg _)
  have h2 := (abs_le.1 (abs_re_basisInner_le (b := b) x ((∑ a, T a) x))).1
  have h3 := mul_le_mul_of_nonneg_left (h.isL2Bounded_sum Finset.univ x) (norm_nonneg (toL2 b x))
  nlinarith

/-- Only the terms couple the parts inside and outside a cutoff. -/
theorem basisInner_sub_cutoffEnd_apply {p : κ → Prop} [DecidablePred p] (x : M) :
    basisInner b (x - cutoffEnd b p x) (H (cutoffEnd b p x)) =
      basisInner b (x - cutoffEnd b p x) ((∑ a, T a) (cutoffEnd b p x)) := by
  have h2 : H (cutoffEnd b p x) - (∑ a, T a) (cutoffEnd b p x) ∈ cutoffSpan b p :=
    mem_cutoffSpan.2 fun k hk ↦ by
      rw [map_sub, Finsupp.sub_apply, h.repr_apply, add_sub_cancel_right] at hk
      exact mem_cutoffSpan.1 (cutoffEnd_mem x) k (right_ne_zero_of_mul hk)
  have h3 := basisInner_sub_cutoffEnd x h2
  rwa [map_sub, sub_eq_zero] at h3

/-- **The energies of the parts inside and outside a cutoff.** -/
theorem re_basisInner_eq_add {p : κ → Prop} [DecidablePred p] (x : M) :
    (basisInner b x (H x)).re =
      (basisInner b (cutoffEnd b p x) (H (cutoffEnd b p x))).re +
        2 * (basisInner b (x - cutoffEnd b p x) ((∑ a, T a) (cutoffEnd b p x))).re +
        (basisInner b (x - cutoffEnd b p x) (H (x - cutoffEnd b p x))).re := by
  set y := cutoffEnd b p x with hy
  set z := x - y with hz
  have h1 : basisInner b z (H y) = basisInner b z ((∑ a, T a) y) :=
    h.basisInner_sub_cutoffEnd_apply x
  have h2 : (basisInner b y (H z)).re = (basisInner b z (H y)).re := by
    rw [← h.isAdjoint y z, ← star_basisInner]
    rfl
  have h3 : x = y + z := (add_sub_cancel y x).symm
  conv_lhs => rw [h3]
  simp only [map_add, LinearMap.add_apply, Complex.add_re, h2, h1]
  ring

/-! ### The error of a cutoff -/

/-- **The error of a cutoff, from the coupling across it.** Let the diagonal be at least `Λ` outside
the cutoff, let `W ≤ L` be a trial space of dimension `k + 1` with Rayleigh bound `e`, and let
`-Re ⟨z, V y⟩ ≤ a ‖z‖ ‖y‖` for the parts `y` and `z` of the vectors of `W` inside and outside the
cutoff. If `v + e < Λ`, then `e + a² / (Λ - v - e)` is a Rayleigh bound of the truncated
operator. -/
theorem mem_minMaxBoundsOn_cutoff_of_coupling {p : κ → Prop} [DecidablePred p] {Λ e a : ℝ}
    (hp : ∀ k, ¬p k → Λ ≤ ω k) (hPL : ∀ x ∈ L, cutoffEnd b p x ∈ L) (hΛ : ∑ a, c a + e < Λ)
    {W : Submodule ℂ M} (hWL : W ≤ L) (hk : Module.finrank ℂ W = k + 1)
    (he : ∀ x ∈ W, (basisInner b x (H x)).re ≤ e * (basisInner b x x).re)
    (ha : ∀ x ∈ W, -(basisInner b (x - cutoffEnd b p x) ((∑ a, T a) (cutoffEnd b p x))).re ≤
      a * ‖toL2 b (x - cutoffEnd b p x)‖ * ‖toL2 b (cutoffEnd b p x)‖) :
    e + a ^ 2 / (Λ - ∑ a, c a - e) ∈ minMaxBoundsOn b H (L ⊓ cutoffSpan b p) k := by
  set m := Λ - ∑ a, c a - e with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  have key : ∀ x ∈ W, (basisInner b (cutoffEnd b p x) (H (cutoffEnd b p x))).re ≤
      e * ‖toL2 b (cutoffEnd b p x)‖ ^ 2 +
        2 * (a * ‖toL2 b (x - cutoffEnd b p x)‖ * ‖toL2 b (cutoffEnd b p x)‖) -
        m * ‖toL2 b (x - cutoffEnd b p x)‖ ^ 2 := fun x hx ↦ by
    have h1 := he x hx
    rw [h.re_basisInner_eq_add (p := p) x, re_basisInner_self,
      norm_toL2_sq_eq_add (p := p) x] at h1
    have h2 := h.mul_norm_sq_le (Λ := Λ) (x := x - cutoffEnd b p x) fun k hk ↦
      hp k fun hpk ↦ hk (by
      rw [map_sub, Finsupp.sub_apply, repr_cutoffEnd, ite_eq_left hpk, sub_self])
    have h3 := ha x hx
    rw [hm]
    linarith
  have hinj : Set.InjOn (cutoffEnd b p) W := by
    refine fun x hx x' hx' hxx ↦ ?_
    have h1 : cutoffEnd b p (x - x') = 0 := by rw [map_sub, sub_eq_zero]; exact hxx
    have h2 := key _ (W.sub_mem hx hx')
    simp only [h1, map_zero, norm_zero, sub_zero, mul_zero, Complex.zero_re, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h2
    have h3 : ‖toL2 b (x - x')‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    exact sub_eq_zero.1 (toL2_injective (b := b) (by
      rw [map_zero]; exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)))
  refine ⟨W.map (cutoffEnd b p), le_inf ?_ ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hPL x (hWL hx)
  · rintro _ ⟨x, -, rfl⟩
    exact cutoffEnd_mem x
  · have h1 : Function.Injective ((cutoffEnd b p).domRestrict W) := fun x y hxy ↦
      Subtype.ext (hinj x.property y.property hxy)
    rw [← hk, ← LinearMap.finrank_range_of_inj h1, LinearMap.range_domRestrict]
  · rintro _ ⟨x, hx, rfl⟩
    refine (key x hx).trans ?_
    rw [re_basisInner_self]
    set Y := ‖toL2 b (cutoffEnd b p x)‖
    set Z := ‖toL2 b (x - cutoffEnd b p x)‖
    have h1 : a ^ 2 / m * Y ^ 2 - (2 * (a * Z * Y) - m * Z ^ 2) = (a * Y - m * Z) ^ 2 / m := by
      field_simp; ring
    have h2 : 0 ≤ (a * Y - m * Z) ^ 2 / m := by positivity
    linarith

/-- **A Rayleigh bound of the truncated operator from one of the operator.** -/
theorem mem_minMaxBoundsOn_cutoff {p : κ → Prop} [DecidablePred p] {Λ e : ℝ}
    (hp : ∀ k, ¬p k → Λ ≤ ω k) (hPL : ∀ x ∈ L, cutoffEnd b p x ∈ L) (hΛ : ∑ a, c a + e < Λ)
    (he : e ∈ minMaxBoundsOn b H L k) :
    e + (∑ a, c a) ^ 2 / (Λ - ∑ a, c a - e) ∈ minMaxBoundsOn b H (L ⊓ cutoffSpan b p) k := by
  obtain ⟨W, hW, hk, hWe⟩ := he
  refine h.mem_minMaxBoundsOn_cutoff_of_coupling hp hPL hΛ hW hk hWe fun x _ ↦ ?_
  refine (neg_le_abs _).trans ((abs_re_basisInner_le _ _).trans ?_)
  rw [mul_comm (∑ a, c a), mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.isL2Bounded_sum Finset.univ _) (norm_nonneg _)

/-- The Rayleigh bounds are bounded below. -/
theorem bddBelow_minMaxBoundsOn {m : ℝ} (hm : ∀ k, m ≤ ω k) (L : Submodule ℂ M) (k : ℕ) :
    BddBelow (minMaxBoundsOn b H L k) := by
  refine ⟨m - ∑ a, c a, ?_⟩
  rintro e ⟨W, -, hW, he⟩
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff W).1 (by
    rintro rfl
    simp at hW)
  have h1 := (h.mul_norm_sq_le (x := x) fun k _ ↦ hm k).trans (he x hx)
  rw [re_basisInner_self] at h1
  have h2 : 0 < ‖toL2 b x‖ := norm_pos_iff.2 ((map_ne_zero_iff _ (toL2_injective b)).2 hx0)
  exact le_of_mul_le_mul_right h1 (by positivity)

theorem bddBelow_of_finite (hfin : ∀ e, {k | ω k ≤ e}.Finite) (L : Submodule ℂ M) (k : ℕ) :
    BddBelow (minMaxBoundsOn b H L k) :=
  let ⟨_, hm⟩ := exists_le_of_finite hfin
  h.bddBelow_minMaxBoundsOn hm L k

section Error

variable {m : ℝ} (hm : ∀ k, m ≤ ω k) {p : κ → Prop} [DecidablePred p] {Λ : ℝ}
  (hp : ∀ k, ¬p k → Λ ≤ ω k) (hPL : ∀ x ∈ L, cutoffEnd b p x ∈ L)

include hm hp hPL

/-- **The error of a cutoff**: if the diagonal is at least `Λ > v + μ_k` outside the cutoff, the
`k`-th eigenvalue of the truncated operator is at most `μ_k + v² / (Λ - v - μ_k)`. With
`ManyBody.minMaxValueOn_le_cutoff` it lies between `μ_k` and this value. -/
theorem minMaxValueOn_cutoff_le (hne : (minMaxBoundsOn b H L k).Nonempty)
    (hΛ : ∑ a, c a + minMaxValueOn b H L k < Λ) :
    minMaxValueOn b H (L ⊓ cutoffSpan b p) k ≤ minMaxValueOn b H L k +
      (∑ a, c a) ^ 2 / (Λ - ∑ a, c a - minMaxValueOn b H L k) := by
  refine minMaxValueOn_le_of_forall
    (r := fun e ↦ e + (∑ a, c a) ^ 2 / (Λ - ∑ a, c a - e)) hne
    (h.bddBelow_minMaxBoundsOn hm L k) (h.bddBelow_minMaxBoundsOn hm _ k) ?_ ?_
  swap
  · filter_upwards [gt_mem_nhds (lt_sub_iff_add_lt'.2 hΛ)] with e hee he
    exact h.mem_minMaxBoundsOn_cutoff hp hPL (by linarith) he
  exact continuousAt_id.add (continuousAt_const.div (continuousAt_const.sub continuousAt_id)
    (by change Λ - ∑ a, c a - minMaxValueOn b H L k ≠ 0; linarith))

omit hm in
/-- There are Rayleigh bounds of the truncated operator. -/
theorem minMaxBoundsOn_cutoff_nonempty (hne : (minMaxBoundsOn b H L k).Nonempty)
    (hΛ : ∑ a, c a + minMaxValueOn b H L k < Λ) :
    (minMaxBoundsOn b H (L ⊓ cutoffSpan b p) k).Nonempty := by
  obtain ⟨e, he, hee⟩ := exists_lt_of_csInf_lt hne (lt_sub_iff_add_lt'.2 hΛ)
  exact ⟨_, h.mem_minMaxBoundsOn_cutoff hp hPL (by linarith) he⟩

/-- **The error of the gap**: the difference of the eigenvalues at the levels `j` and `k` of the
truncated operator differs from that of the operator by at most the larger of the two errors
`v² / (Λ - v - μ_k)` and `v² / (Λ - v - μ_j)`. -/
theorem abs_gap_cutoff_sub_le {j : ℕ} (hne : (minMaxBoundsOn b H L k).Nonempty)
    (hne' : (minMaxBoundsOn b H L j).Nonempty) (hΛ : ∑ a, c a + minMaxValueOn b H L k < Λ)
    (hΛ' : ∑ a, c a + minMaxValueOn b H L j < Λ) :
    |(minMaxValueOn b H (L ⊓ cutoffSpan b p) j - minMaxValueOn b H (L ⊓ cutoffSpan b p) k) -
        (minMaxValueOn b H L j - minMaxValueOn b H L k)| ≤
      max ((∑ a, c a) ^ 2 / (Λ - ∑ a, c a - minMaxValueOn b H L k))
        ((∑ a, c a) ^ 2 / (Λ - ∑ a, c a - minMaxValueOn b H L j)) := by
  have h1 := h.minMaxValueOn_cutoff_le hm hp hPL hne hΛ
  have h2 := h.minMaxValueOn_cutoff_le hm hp hPL hne' hΛ'
  have h3 := minMaxValueOn_le_cutoff (h.bddBelow_minMaxBoundsOn hm L k)
    (h.minMaxBoundsOn_cutoff_nonempty hp hPL hne hΛ)
  have h4 := minMaxValueOn_le_cutoff (h.bddBelow_minMaxBoundsOn hm L j)
    (h.minMaxBoundsOn_cutoff_nonempty hp hPL hne' hΛ')
  rw [abs_le]
  constructor
  · linarith [le_max_left ((∑ a, c a) ^ 2 / (Λ - ∑ a, c a - minMaxValueOn b H L k))
      ((∑ a, c a) ^ 2 / (Λ - ∑ a, c a - minMaxValueOn b H L j))]
  · linarith [le_max_right ((∑ a, c a) ^ 2 / (Λ - ∑ a, c a - minMaxValueOn b H L k))
      ((∑ a, c a) ^ 2 / (Λ - ∑ a, c a - minMaxValueOn b H L j))]

end Error

end IsDiagonalAddTerms

/-! ### The truncated operator -/

section Operator

variable {p : κ → Prop} [DecidablePred p]

theorem cutoffEnd_mul_mem (hH : ∀ x ∈ L, H x ∈ L) (hPL : ∀ x ∈ L, cutoffEnd b p x ∈ L) :
    ∀ x ∈ L ⊓ cutoffSpan b p, (cutoffEnd b p * H) x ∈ L ⊓ cutoffSpan b p := fun x hx ↦
  ⟨hPL _ (hH x hx.1), cutoffEnd_mem _⟩

/-- **The truncated operator** `P H P` on the closure of `L ∩ P M`: the closure of the restriction
of `P H`. For a cutoff with finitely many basis vectors it is a Hermitian matrix. -/
def cutoffOperator (hH : ∀ x ∈ L, H x ∈ L) (hPL : ∀ x ∈ L, cutoffEnd b p x ∈ L) :
    L2Closure b (L ⊓ cutoffSpan b p) →ₗ.[ℂ] L2Closure b (L ⊓ cutoffSpan b p) :=
  (operatorOn (M := ↥(L ⊓ cutoffSpan b p)) (toL2Closure b (L ⊓ cutoffSpan b p))
    ((cutoffEnd b p * H).restrict (cutoffEnd_mul_mem hH hPL))).closure

theorem minMaxBoundsOn_congr {H' : Module.End ℂ M}
    (hf : ∀ x ∈ L, basisInner b x (H' x) = basisInner b x (H x)) (k : ℕ) :
    minMaxBoundsOn b H' L k = minMaxBoundsOn b H L k := by
  ext e
  exact exists_congr fun W ↦ and_congr_right fun hW ↦ and_congr_right fun _ ↦
    forall₂_congr fun x hx ↦ by rw [hf x (hW hx)]

namespace IsDiagonalAddTerms

variable {τ : Type*} [Fintype τ] {ω : κ → ℝ} {T : τ → Module.End ℂ M} {c : τ → ℝ}
  (h : IsDiagonalAddTerms b H ω T c)

include h

theorem sub_sum_basis (k : κ) : (H - ∑ a, T a) (b k) = (ω k : ℂ) • b k := by
  rw [LinearMap.sub_apply, h.apply_basis', add_sub_cancel_right]

/-- Truncating the terms and not the diagonal gives an operator of the same form with the same
diagonal (`ManyBody.IsDiagonalAddTerms.cutoffTerms`), which agrees with the truncated operator on
the cutoff. The entries of its diagonal still tend to infinity, unlike those of `P H P`. -/
theorem cutoff_apply {x : M} (hx : x ∈ cutoffSpan b p) :
    (H - ∑ a, T a + ∑ a, cutoffEnd b p * T a * cutoffEnd b p) x = (cutoffEnd b p * H) x := by
  refine b.ext_elem fun k ↦ ?_
  rw [mul_apply_eq_comp, repr_cutoffEnd, ← Finset.sum_mul, ← Finset.mul_sum, LinearMap.add_apply,
    mul_apply_eq_comp, mul_apply_eq_comp, cutoffEnd_eq_self hx, map_add, Finsupp.add_apply,
    repr_cutoffEnd, LinearMap.sub_apply, map_sub, Finsupp.sub_apply, h.repr_apply,
    add_sub_cancel_right]
  split_ifs with hk
  · rfl
  · by_contra h1
    exact hk (mem_cutoffSpan.1 hx k fun h2 ↦ h1 (by rw [h2]; simp))

variable (hfin : ∀ e, {k | ω k ≤ e}.Finite) (hH : ∀ x ∈ L, H x ∈ L)
  (hT : ∀ x ∈ L, (∑ a, T a) x ∈ L) (hPL : ∀ x ∈ L, cutoffEnd b p x ∈ L)

omit h in
theorem sum_cutoff_mem (hT : ∀ x ∈ L, (∑ a, T a) x ∈ L) (hPL : ∀ x ∈ L, cutoffEnd b p x ∈ L) :
    ∀ x ∈ L ⊓ cutoffSpan b p,
      (∑ a, cutoffEnd b p * T a * cutoffEnd b p) x ∈ L ⊓ cutoffSpan b p := fun x hx ↦ by
  rw [← Finset.sum_mul, ← Finset.mul_sum, mul_apply_eq_comp, mul_apply_eq_comp,
    cutoffEnd_eq_self hx.2]
  exact ⟨hPL _ (hT x hx.1), cutoffEnd_mem _⟩

include hH hPL in
theorem cutoff_mem : ∀ x ∈ L ⊓ cutoffSpan b p,
    (H - ∑ a, T a + ∑ a, cutoffEnd b p * T a * cutoffEnd b p) x ∈ L ⊓ cutoffSpan b p :=
  fun x hx ↦ by
    rw [h.cutoff_apply hx.2]
    exact cutoffEnd_mul_mem hH hPL x hx

theorem cutoffOperator_eq : cutoffOperator hH hPL =
    (operatorOn (M := ↥(L ⊓ cutoffSpan b p)) (toL2Closure b (L ⊓ cutoffSpan b p))
      ((H - ∑ a, T a + ∑ a, cutoffEnd b p * T a * cutoffEnd b p).restrict
        (h.cutoff_mem hH hPL))).closure := by
  rw [cutoffOperator]
  congr 2
  exact LinearMap.ext fun x ↦ Subtype.ext (h.cutoff_apply x.property.2).symm

theorem minMaxBoundsOn_cutoff_eq (k : ℕ) :
    minMaxBoundsOn b (H - ∑ a, T a + ∑ a, cutoffEnd b p * T a * cutoffEnd b p)
      (L ⊓ cutoffSpan b p) k = minMaxBoundsOn b H (L ⊓ cutoffSpan b p) k :=
  minMaxBoundsOn_congr (fun x hx ↦ by
    rw [h.cutoff_apply hx.2, mul_apply_eq_comp, ← isAdjoint_cutoffEnd, cutoffEnd_eq_self hx.2]) k

include hfin hT

/-- **The min–max values of the operator on the truncated space are the eigenvalues of the truncated
operator.** The cutoff may contain infinitely many basis vectors. -/
theorem exists_hilbertBasis_cutoffOperator :
    ∃ v : HilbertBasis {k | (minMaxBoundsOn b H (L ⊓ cutoffSpan b p) k).Nonempty} ℂ
        (L2Closure b (L ⊓ cutoffSpan b p)),
      (∀ k, (v k, (minMaxValueOn b H (L ⊓ cutoffSpan b p) k : ℂ) • v k) ∈
        (cutoffOperator hH hPL).graph) ∧
      ∀ e, {k : {k | (minMaxBoundsOn b H (L ⊓ cutoffSpan b p) k).Nonempty} |
        minMaxValueOn b H (L ⊓ cutoffSpan b p) k ≤ e}.Finite := by
  have key := (cutoffTerms h.sub_sum_basis h fun _ ↦ p)
    |>.exists_hilbertBasis_minMaxValueOn hfin (h.cutoff_mem hH hPL)
    (sum_cutoff_mem hT hPL)
  simp only [minMaxValueOn, ← h.cutoffOperator_eq hH hPL] at key
  rw [funext (h.minMaxBoundsOn_cutoff_eq (L := L) (p := p))] at key
  exact key

/-- **The least point of the spectrum of the truncated operator.** -/
theorem isGroundEnergy_cutoffOperator (hL : L ⊓ cutoffSpan b p ≠ ⊥) :
    IsGroundEnergy (cutoffOperator hH hPL) (minMaxValueOn b H (L ⊓ cutoffSpan b p) 0) := by
  have key := (cutoffTerms h.sub_sum_basis h fun _ ↦ p)
    |>.isGroundEnergy_minMaxValueOn hfin (h.cutoff_mem hH hPL)
    (sum_cutoff_mem hT hPL) hL
  rwa [← h.cutoffOperator_eq hH hPL, minMaxValueOn, h.minMaxBoundsOn_cutoff_eq] at key

/-- **The gap of the truncated operator.** -/
theorem isGappedOperator_cutoffOperator (hL : L ⊓ cutoffSpan b p ≠ ⊥) {Δ : ℝ} (hΔ : 0 < Δ)
    (h1 : minMaxValueOn b H (L ⊓ cutoffSpan b p) 0 + Δ ≤
      minMaxValueOn b H (L ⊓ cutoffSpan b p) 1) :
    IsGappedOperator (cutoffOperator hH hPL) (minMaxValueOn b H (L ⊓ cutoffSpan b p) 0) Δ := by
  have key := (cutoffTerms h.sub_sum_basis h fun _ ↦ p)
    |>.isGappedOperator_minMaxValueOn hfin (h.cutoff_mem hH hPL)
    (sum_cutoff_mem hT hPL) hL hΔ
  simp only [← h.cutoffOperator_eq hH hPL, minMaxValueOn, h.minMaxBoundsOn_cutoff_eq] at key
  exact key h1

/-- **A gap of the operator is one of the truncated operators, up to the error of the lowest
eigenvalue**: if `μ_0 + Δ ≤ μ_1` and the diagonal is at least `Λ` outside the cutoff, the truncated
operator has the gap `Δ - v² / (Λ - v - μ_0)`, provided this is positive. -/
theorem isGappedOperator_cutoffOperator_of_gap (hL : L ≠ ⊥) {Λ Δ : ℝ} (hp : ∀ k, ¬p k → Λ ≤ ω k)
    (hΛ : ∑ a, c a + minMaxValueOn b H L 0 < Λ)
    (hΔ : (∑ a, c a) ^ 2 / (Λ - ∑ a, c a - minMaxValueOn b H L 0) < Δ)
    (h1 : minMaxValueOn b H L 0 + Δ ≤ minMaxValueOn b H L 1)
    (hne : (minMaxBoundsOn b H (L ⊓ cutoffSpan b p) 1).Nonempty) :
    IsGappedOperator (cutoffOperator hH hPL) (minMaxValueOn b H (L ⊓ cutoffSpan b p) 0)
      (Δ - (∑ a, c a) ^ 2 / (Λ - ∑ a, c a - minMaxValueOn b H L 0)) := by
  obtain ⟨m, hm⟩ := exists_le_of_finite hfin
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hL
  have hne0 : (minMaxBoundsOn b H L 0).Nonempty := minMaxBoundsOn_nonempty
    ((Submodule.span_singleton_le_iff_mem _ _).2 hx) (finrank_span_singleton hx0)
  have h2 := h.minMaxValueOn_cutoff_le hm hp hPL hne0 hΛ
  have h3 := minMaxValueOn_le_cutoff (h.bddBelow_minMaxBoundsOn hm L 1) hne
  refine h.isGappedOperator_cutoffOperator hfin hH hT hPL ?_ (sub_pos.2 hΔ) (by linarith)
  rintro h4
  obtain ⟨_, W, hW, hk, -⟩ := hne
  rw [h4, le_bot_iff] at hW
  rw [hW] at hk
  simp at hk

end IsDiagonalAddTerms

end Operator

end ManyBody

end
