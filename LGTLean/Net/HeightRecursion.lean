/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CutoffDecay

/-!
# Decay of eigenvectors in a height from the energy of its tails

Let `H` be a symmetric operator with a basis `b` of its core, and let `f` be a function of the basis
vectors with values in the natural numbers, the height. Suppose that (`ManyBody.HasTailEnergy`)

* `⟨x, H x⟩ ≥ Λ n ‖x‖²` for the vectors `x` on heights above `n`;
* `H` couples the heights above `n` to the heights at most `n` only through the height `n`, with
  strength `χ`: `|Re ⟨Q_n x, H P_n x⟩| ≤ χ ‖Q_n x‖ ‖P_{=n} x‖`.

Then an eigenvector with eigenvalue `μ` has a part on heights above `n` of norm at most
`∏_{j = m}^{n} χ / (Λ j - μ)` (`ManyBody.HasTailEnergy.norm_sub_starProjection_le`), and the same
bound holds uniformly on the span of the lowest eigenvectors of a truncated operator
(`ManyBody.HasTailEnergy.norm_sub_cutoffEnd_le`).

In `LGTLean/Net/CutoffDecay.lean` the energy of the tails is bounded by the diagonal of `H` minus
the norm of *all* other terms. This is too weak for a system of many sites, where the total norm is
extensive. Here only the energy of the tails enters, and `LGTLean/Net/SiteTail.lean` bounds it from
below by the ground energy of `H` plus the energy of one site minus a local constant.

**Comparison.** The theorem of Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, lines
1693–1705, bounds the tail of an eigenvector for a simple eigenvalue isolated by a gap `δ`, in terms
of `δ` and of the mean of the height (in this library `LGTLean/Net/Leakage/Eigenstate.lean`). The
couplings may there grow with the height, and no growth of the diagonal is used. Here no gap, no
isolation and no mean are assumed; the hypothesis is instead that the energy `Λ n` of the tails
passes `μ`, and the bound decreases faster than exponentially when `Λ` grows without bound.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology LGT
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {H : Module.End ℂ M} {L : Submodule ℂ M}

/-- **The energy of the tails and their coupling**: on heights above `n` the quadratic form of `H`
is at least `Λ n`, and only the part with height `n` is coupled to larger heights, with strength
`χ`. -/
structure HasTailEnergy (b : Module.Basis κ ℂ M) (H : Module.End ℂ M) (f : κ → ℕ) (χ : ℝ)
    (Λ : ℕ → ℝ) : Prop where
  /-- The operator is symmetric. -/
  symm : IsAdjoint b H H
  /-- The coupling is nonnegative. -/
  nonneg : 0 ≤ χ
  /-- The energy of the vectors with heights above `n`. -/
  le_form : ∀ n x, (∀ k, b.repr x k ≠ 0 → n < f k) →
    Λ n * ‖toL2 b x‖ ^ 2 ≤ (basisInner b x (H x)).re
  /-- The coupling of the heights above `n` to the others. -/
  coupling : ∀ n x, |(basisInner b (x - cutoffEnd b (fun k ↦ f k ≤ n) x)
      (H (cutoffEnd b (fun k ↦ f k ≤ n) x))).re| ≤
    χ * ‖toL2 b (x - cutoffEnd b (fun k ↦ f k ≤ n) x)‖ *
      ‖toL2 b (cutoffEnd b (fun k ↦ f k = n) x)‖

theorem lt_of_repr_sub_cutoffEnd_ne_zero {f : κ → ℕ} {n : ℕ} {x : M} {k : κ}
    (hk : b.repr (x - cutoffEnd b (fun k ↦ f k ≤ n) x) k ≠ 0) : n < f k := by
  by_contra h2
  exact hk (by rw [map_sub, Finsupp.sub_apply, repr_cutoffEnd, ite_eq_left (not_lt.1 h2), sub_self])

/-- Diagonal operators with bounded hopping terms have tails of energy at least the diagonal minus
the norm of all terms. -/
theorem IsDiagonalAddTerms.hasTailEnergy {τ : Type*} [Fintype τ] {ω : κ → ℝ}
    {T : τ → Module.End ℂ M} {c : τ → ℝ} (h : IsDiagonalAddTerms b H ω T c) {f : κ → ℕ}
    {s : Finset τ} (hf : IsHeight b T f s) {Λ : ℕ → ℝ} (hΛ : ∀ n k, n < f k → Λ n ≤ ω k) :
    HasTailEnergy b H f (∑ a ∈ s, c a) fun n ↦ Λ n - ∑ a, c a where
  symm := h.isAdjoint
  nonneg := h.sum_nonneg s
  le_form n _ hx := h.mul_norm_sq_le fun k hk ↦ hΛ n k (hx k hk)
  coupling n x := by
    rw [h.basisInner_sub_cutoffEnd_apply]
    exact h.abs_re_basisInner_tail_le hf n x

namespace HasTailEnergy

variable {f : κ → ℕ} {χ : ℝ} {Λ : ℕ → ℝ} (h : HasTailEnergy b H f χ Λ)

include h

omit h in
theorem mono (h : HasTailEnergy b H f χ Λ) {χ' : ℝ} {Λ' : ℕ → ℝ} (hχ : χ ≤ χ')
    (hΛ : ∀ n, Λ' n ≤ Λ n) : HasTailEnergy b H f χ' Λ' where
  symm := h.symm
  nonneg := h.nonneg.trans hχ
  le_form n x hx := (mul_le_mul_of_nonneg_right (hΛ n) (sq_nonneg _)).trans (h.le_form n x hx)
  coupling n x := (h.coupling n x).trans (by gcongr)

/-- **The inequality behind the recursion**, for an arbitrary vector. -/
theorem mul_norm_sq_tail_le (n : ℕ) (x : M) :
    Λ n * ‖toL2 b (x - cutoffEnd b (fun k ↦ f k ≤ n) x)‖ ^ 2 ≤
      (basisInner b (x - cutoffEnd b (fun k ↦ f k ≤ n) x) (H x)).re +
        χ * ‖toL2 b (x - cutoffEnd b (fun k ↦ f k ≤ n) x)‖ *
          ‖toL2 b (cutoffEnd b (fun k ↦ f k = n) x)‖ := by
  have h1 := h.le_form n _ fun k hk ↦ lt_of_repr_sub_cutoffEnd_ne_zero (b := b) (x := x) hk
  have h2 := (abs_le.1 (h.coupling n x)).1
  have h4 : H x = H (cutoffEnd b (fun k ↦ f k ≤ n) x) +
      H (x - cutoffEnd b (fun k ↦ f k ≤ n) x) := by rw [← map_add, add_sub_cancel]
  conv_rhs => rw [h4, map_add, Complex.add_re]
  linarith

/-- **The tails of the lowest eigenvectors of a truncated operator, uniformly on their span.** Let
`q` be a cutoff, with projection `P`, and `S` a space of vectors in the cutoff that `P H` preserves
and on which `⟨x, H x⟩ ≤ e ‖x‖²`. If `Λ j > e` for `m ≤ j ≤ n`, the part of `x ∈ S` with height
above `n` has norm at most `∏_{j = m}^{n} χ / (Λ j - e) ‖x‖`. -/
theorem norm_sub_cutoffEnd_le {E₀ : ℝ}
    (hE₀ : ∀ x, E₀ * ‖toL2 b x‖ ^ 2 ≤ (basisInner b x (H x)).re) {q : κ → Prop} [DecidablePred q]
    {S : Submodule ℂ M} (hSq : S ≤ cutoffSpan b q) (hS : ∀ x ∈ S, cutoffEnd b q (H x) ∈ S) {e : ℝ}
    (he : ∀ x ∈ S, (basisInner b x (H x)).re ≤ e * (basisInner b x x).re) {m : ℕ} (n : ℕ)
    (hd : ∀ j ∈ Finset.Ico m (n + 1), e < Λ j) :
    (∀ x ∈ S, ‖toL2 b (x - cutoffEnd b (fun k ↦ f k < n) x)‖ ≤
      (∏ j ∈ Finset.Ico m n, χ / (Λ j - e)) * ‖toL2 b x‖) ∧
    ∀ x ∈ S, ‖toL2 b (x - cutoffEnd b (fun k ↦ f k ≤ n) x)‖ ≤
      (∏ j ∈ Finset.Ico m (n + 1), χ / (Λ j - e)) * ‖toL2 b x‖ := by
  have hχ0 := h.nonneg
  by_cases hS0 : ∀ x ∈ S, x = 0
  · constructor <;> intro x hx <;> simp [hS0 x hx]
  push Not at hS0
  obtain ⟨x₀, hx₀, hx₀0⟩ := hS0
  -- the operator on `S`, shifted to be positive
  let B : Module.End ℂ S := (cutoffEnd b q * H).restrict (fun x hx ↦ hS x hx) - (E₀ : ℂ) • 1
  let J : S →ₗ[ℂ] ℓ²(κ, ℂ) := (toL2 b).domRestrict S
  have hform : ∀ (x : S) (z : M), z ∈ cutoffSpan b q →
      basisInner b z (B x : S) = basisInner b z (H x) - E₀ * basisInner b z (x : M) :=
    fun x z hz ↦ by
      have hBapp : ((B x : S) : M) = cutoffEnd b q (H x) - (E₀ : ℂ) • (x : M) := rfl
      rw [hBapp, map_sub, map_smul, smul_eq_mul, ← isAdjoint_cutoffEnd, cutoffEnd_eq_self hz]
  have hJn : ∀ x : S, ‖J x‖ = ‖toL2 b (x : M)‖ := fun _ ↦ rfl
  have hre : ∀ (x : S) (z : M), z ∈ cutoffSpan b q → (basisInner b z (B x : S)).re =
      (basisInner b z (H x)).re - E₀ * (basisInner b z (x : M)).re := fun x z hz ↦ by
    rw [hform x z hz, Complex.sub_re, Complex.re_ofReal_mul]
  have hBs : ∀ x y : S, ⟪J (B x), J y⟫_ℂ = ⟪J x, J (B y)⟫_ℂ := fun x y ↦ by
    change ⟪toL2 b (B x : S), toL2 b y⟫_ℂ = ⟪toL2 b x, toL2 b (B y : S)⟫_ℂ
    rw [inner_toL2, inner_toL2, hform y x (hSq x.property), ← star_basisInner,
      hform x y (hSq y.property), star_sub, star_mul', star_basisInner, star_basisInner,
      h.symm, Complex.star_def, Complex.conj_ofReal]
  have hBre : ∀ x : S, (⟪J x, J (B x)⟫_ℂ).re =
      (basisInner b (x : M) (H x)).re - E₀ * ‖J x‖ ^ 2 := fun x ↦ by
    change (⟪toL2 b x, toL2 b (B x : S)⟫_ℂ).re = _
    rw [inner_toL2, hre x x (hSq x.property), re_basisInner_self, hJn]
  have hB0 : ∀ x : S, 0 ≤ (⟪J x, J (B x)⟫_ℂ).re := fun x ↦ by
    rw [hBre, hJn]
    exact sub_nonneg.2 (hE₀ x)
  have hBC : ∀ x : S, (⟪J x, J (B x)⟫_ℂ).re ≤ (e - E₀) * ‖J x‖ ^ 2 := fun x ↦ by
    have h1 := he x x.property
    rw [re_basisInner_self] at h1
    rw [hBre, hJn]
    linarith
  have hC0 : 0 ≤ e - E₀ := by
    have h1 := (hB0 ⟨x₀, hx₀⟩).trans (hBC ⟨x₀, hx₀⟩)
    have h2 : 0 < ‖J ⟨x₀, hx₀⟩‖ ^ 2 :=
      pow_pos (norm_pos_iff.2 ((map_ne_zero_iff _ (toL2_injective b)).2 hx₀0)) 2
    exact nonneg_of_mul_nonneg_left h1 h2
  let Q : ℕ → S →ₗ[ℂ] ℓ²(κ, ℂ) := fun n ↦
    (toL2 b ∘ₗ (LinearMap.id - cutoffEnd b fun k ↦ f k ≤ n)).domRestrict S
  have hQn : ∀ n (x : S), ‖Q n x‖ = ‖toL2 b ((x : M) - cutoffEnd b (fun k ↦ f k ≤ n) (x : M))‖ :=
    fun _ _ ↦ rfl
  have key := tail_le_prod (F := S) (t := fun n x ↦ ‖Q n x‖)
    (s := fun n x ↦ ‖toL2 b ((x : M) - cutoffEnd b (fun k ↦ f k < n) (x : M))‖)
    (N := fun x ↦ ‖toL2 b (x : M)‖) (d := fun j ↦ Λ j - e) hχ0
    (fun n x ↦ norm_toL2_sub_cutoffEnd_le _ _) (fun n x ↦ norm_toL2_sub_cutoffEnd_le _ _)
    (fun n x ↦ by rw [cutoffEnd_lt_succ]; exact (hQn n x).ge) (m := m) n
    (fun j hj ↦ by have := hd j hj; linarith) ?_
  · exact ⟨fun x hx ↦ key.1 ⟨x, hx⟩, fun x hx ↦ key.2 ⟨x, hx⟩⟩
  intro j hj θ hθ hprev x
  have hdj := hd j hj
  have h1 := norm_le_of_invariant (Q := Q j) (l := Λ j - E₀) (d := χ * θ) hBs hB0 hBC hC0
    (fun x ↦ norm_toL2_sub_cutoffEnd_le _ _) (by linarith) (fun x ↦ ?_) x
  · change (Λ j - e) * ‖Q j x‖ ≤ χ * θ * ‖J x‖
    linarith
  set z := (x : M) - cutoffEnd b (fun k ↦ f k ≤ j) (x : M) with hz
  have hzq : z ∈ cutoffSpan b q := mem_cutoffSpan.2 fun k hk ↦
    mem_cutoffSpan.1 (hSq x.property) k fun h0 ↦ hk (by
      rw [hz, map_sub, Finsupp.sub_apply, repr_cutoffEnd, h0, ite_self, sub_self])
  have hself : ∀ y : M, basisInner b z y =
      basisInner b z (y - cutoffEnd b (fun k ↦ f k ≤ j) y) := fun y ↦ by
    have h0 : basisInner b z _ = 0 := basisInner_sub_cutoffEnd (x : M) (cutoffEnd_mem y)
    rw [(basisInner b z).map_sub, h0, sub_zero]
  have h2 := h.mul_norm_sq_tail_le j (x : M)
  have h3 := hre x z hzq
  rw [hself (x : M), re_basisInner_self, hself] at h3
  have h4 := (le_abs_self _).trans (abs_re_basisInner_le (b := b) z
    ((B x : S) - cutoffEnd b (fun k ↦ f k ≤ j) (B x : S)))
  have h5 : ‖toL2 b (cutoffEnd b (fun k ↦ f k = j) (x : M))‖ ≤ θ * ‖J x‖ := by
    refine le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) (hprev x)
    rw [norm_sq_tail_eq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [← hz] at h2
  change (Λ j - E₀) * ‖toL2 b z‖ ≤
    ‖toL2 b ((B x : S) - cutoffEnd b (fun k ↦ f k ≤ j) (B x : S))‖ + χ * θ * ‖J x‖
  rcases (norm_nonneg (toL2 b z)).eq_or_lt with h6 | h6
  · rw [← h6, mul_zero]
    positivity
  · refine le_of_mul_le_mul_left ?_ h6
    have h7 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hχ0 h6.le)
    nlinarith

/-- **Eigenvectors decay with the height.** Let `Ψ` be an eigenvector of the closure of `H` on `L`
with eigenvalue `μ`. If `Λ j > μ` for `m ≤ j ≤ n`, the part of `Ψ` with height above `n` has norm at
most `∏_{j = m}^{n} χ / (Λ j - μ) ‖Ψ‖`. The eigenvalue may be degenerate and need not be
isolated. -/
theorem norm_sub_starProjection_le {hH : ∀ x ∈ L, H x ∈ L} {Ψ : L2Closure b L} {μ : ℝ}
    (hΨ : (Ψ, (μ : ℂ) • Ψ) ∈
      (operatorOn (M := L) (toL2Closure b L) (H.restrict hH)).closure.graph) {m : ℕ} (n : ℕ)
    (hd : ∀ j ∈ Finset.Ico m (n + 1), μ < Λ j) :
    ‖(Ψ : ℓ²(κ, ℂ)) - (cutoffSpace fun k ↦ f k ≤ n).starProjection (Ψ : ℓ²(κ, ℂ))‖ ≤
      (∏ j ∈ Finset.Ico m (n + 1), χ / (Λ j - μ)) * ‖Ψ‖ := by
  have hproj : ∀ (p : κ → Prop) (u : ℓ²(κ, ℂ)), ‖u - (cutoffSpace p).starProjection u‖ ≤ ‖u‖ :=
    fun p u ↦ by
      have := (cutoffSpace p)ᗮ.norm_starProjection_apply_le u
      rwa [Submodule.starProjection_orthogonal_val] at this
  have key := tail_le_prod (F := Unit)
    (t := fun n _ ↦ ‖(Ψ : ℓ²(κ, ℂ)) - (cutoffSpace fun k ↦ f k ≤ n).starProjection
      (Ψ : ℓ²(κ, ℂ))‖)
    (s := fun n _ ↦ ‖(cutoffSpace fun k ↦ f k = n).starProjection (Ψ : ℓ²(κ, ℂ))‖)
    (N := fun _ ↦ ‖Ψ‖) (d := fun j ↦ Λ j - μ) h.nonneg
    (fun n _ ↦ hproj _ _) (fun n _ ↦ (cutoffSpace _).norm_starProjection_apply_le _)
    (fun n _ ↦ ?_) (m := m) n (fun j hj ↦ by have := hd j hj; linarith) fun j hj θ hθ hprev _ ↦ ?_
  · exact key.2 ()
  · classical
    have h1 : (cutoffSpace fun k ↦ f k = n + 1).starProjection (Ψ : ℓ²(κ, ℂ)) =
        (cutoffSpace fun k ↦ f k = n + 1).starProjection ((Ψ : ℓ²(κ, ℂ)) -
          (cutoffSpace fun k ↦ f k ≤ n).starProjection (Ψ : ℓ²(κ, ℂ))) := by
      refine lp.ext (funext fun k ↦ ?_)
      rw [starProjection_cutoffSpace_apply, starProjection_cutoffSpace_apply, lp.coeFn_sub,
        Pi.sub_apply, starProjection_cutoffSpace_apply]
      split_ifs <;> first | omega | simp
    rw [h1]
    exact (cutoffSpace _).norm_starProjection_apply_le _
  · set Q : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := 1 - (cutoffSpace fun k ↦ f k ≤ j).starProjection
    set S : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := (cutoffSpace fun k ↦ f k = j).starProjection
    let K : Set (ℓ²(κ, ℂ) × ℓ²(κ, ℂ)) := {p | Λ j * ‖Q p.1‖ ^ 2 ≤
      (⟪Q p.1, p.2⟫_ℂ).re + χ * ‖Q p.1‖ * ‖S p.1‖}
    have hK : IsClosed K := isClosed_le (by fun_prop) (by fun_prop)
    have hHK : ∀ x ∈ L, (toL2 b x, toL2 b (H x)) ∈ K := fun x _ ↦ by
      classical
      have h1 := h.mul_norm_sq_tail_le j x
      rw [← inner_toL2, map_sub, toL2_cutoffEnd, toL2_cutoffEnd] at h1
      exact h1
    have h1 : Λ j * ‖Q (Ψ : ℓ²(κ, ℂ))‖ ^ 2 ≤
        (⟪Q (Ψ : ℓ²(κ, ℂ)), (μ : ℂ) • (Ψ : ℓ²(κ, ℂ))⟫_ℂ).re +
          χ * ‖Q (Ψ : ℓ²(κ, ℂ))‖ * ‖S (Ψ : ℓ²(κ, ℂ))‖ := by
      have h0 : ((Ψ : ℓ²(κ, ℂ)), (((μ : ℂ) • Ψ : L2Closure b L) : ℓ²(κ, ℂ))) ∈ K :=
        mem_of_mem_closure_graph (hH := hH) hK hHK (u := Ψ) (w := (μ : ℂ) • Ψ) hΨ
      rw [Submodule.coe_smul] at h0
      exact h0
    have h2 : (⟪Q (Ψ : ℓ²(κ, ℂ)), (Ψ : ℓ²(κ, ℂ))⟫_ℂ).re = ‖Q (Ψ : ℓ²(κ, ℂ))‖ ^ 2 :=
      re_inner_sub_starProjection _ _
    rw [inner_smul_right, Complex.re_ofReal_mul, h2] at h1
    change (Λ j - μ) * ‖Q (Ψ : ℓ²(κ, ℂ))‖ ≤ _
    have h5 := h.nonneg
    have h6 : ‖S (Ψ : ℓ²(κ, ℂ))‖ ≤ θ * ‖Ψ‖ := hprev ()
    rcases (norm_nonneg (Q (Ψ : ℓ²(κ, ℂ)))).eq_or_lt with h7 | h7
    · rw [← h7, mul_zero]
      positivity
    · refine le_of_mul_le_mul_left ?_ h7
      have h8 := mul_le_mul_of_nonneg_left h6 (mul_nonneg h5 h7.le)
      nlinarith

end HasTailEnergy

end ManyBody

end
