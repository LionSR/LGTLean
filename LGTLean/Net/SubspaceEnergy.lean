/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CutoffDecay

/-!
# The least energy on an invariant subspace

Let `H` be symmetric for the inner product in which `b` is orthonormal, and let `L` be a subspace of
the states that `H` and arbitrarily large finite cutoffs preserve, for example the gauge-invariant
states. If there are states `f` with energy arbitrarily close to the least energy `E₀` of `H` on all
states and with `|⟨v, f⟩| ≥ c > 0` for a fixed `v ∈ L`, then the least energy on `L` is `E₀`
(`ManyBody.le_of_forall_exists_overlap`). In fact

  `(E_L - E₀) |⟨v, f⟩|² ≤ ‖v‖² (⟨f, H f⟩ - E₀ ‖f‖²)`

for every state `f` (`ManyBody.sub_mul_sq_norm_basisInner_le`). The projection of `f` onto `L` is
algebraic, because it is a projection onto a finite-dimensional space
(`ManyBody.exists_mem_forall_basisInner_sub_eq_zero`).

No statement here mentions gauge theory; the file belongs with `LGTLean/Net/CutoffSpectrum.lean`.
-/

open LGT
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M} {H : Module.End ℂ M}
  {L : Submodule ℂ M}

/-- **The orthogonal projection of a state onto a subspace that finite cutoffs preserve** is a
state. -/
theorem exists_mem_forall_basisInner_sub_eq_zero
    (hq : ∀ s : Finset κ, ∃ q : κ → Prop, {k | q k}.Finite ∧ (∀ k ∈ s, q k) ∧
      ∀ [DecidablePred q], ∀ x ∈ L, cutoffEnd b q x ∈ L) (f : M) :
    ∃ y ∈ L, ∀ w ∈ L, basisInner b (f - y) w = 0 := by
  classical
  obtain ⟨q, hqf, hqs, hqL⟩ := hq (b.repr f).support
  have hf : f ∈ cutoffSpan b q := mem_cutoffSpan.2 fun k hk ↦ hqs k (Finsupp.mem_support_iff.2 hk)
  have : FiniteDimensional ℂ (cutoffSpan b q) := finiteDimensional_cutoffSpan hqf
  set W : Submodule ℂ M := L ⊓ cutoffSpan b q
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le (inf_le_right : W ≤ _)
  set K : Submodule ℂ ℓ²(κ, ℂ) := W.map (toL2 b)
  obtain ⟨y, hy, hyf⟩ := Submodule.mem_map.1 (K.starProjection_apply_mem (toL2 b f))
  refine ⟨y, hy.1, fun w hw ↦ ?_⟩
  have h1 : basisInner b (f - y) (cutoffEnd b q w) = 0 := by
    rw [← inner_toL2, map_sub, hyf]
    have h3 : toL2 b (cutoffEnd b q w) ∈ K :=
      Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨hqL w hw, cutoffEnd_mem w⟩)
    exact Submodule.inner_left_of_mem_orthogonal h3 (K.sub_starProjection_mem_orthogonal _)
  have h2 := basisInner_sub_cutoffEnd (b := b) (p := q) w (sub_mem hf hy.2)
  have h3 : basisInner b (f - y) (w - cutoffEnd b q w) = 0 := by
    rw [← star_basisInner, h2, star_zero]
  rw [map_sub, h1, sub_zero] at h3
  exact h3

/-- **The part of bounded diagonal energy** of a normalized vector whose energy is at most `r` has
norm at least `1/√2`, when the bound is `2 (|r| + 2 Σ_a c_a + 1)`. -/
theorem IsDiagonalAddTerms.half_le_sq_norm_cutoffEnd {τ : Type*} [Fintype τ] {ω : κ → ℝ}
    {T : τ → Module.End ℂ M} {c : τ → ℝ} (h : IsDiagonalAddTerms b H ω T c) (hω : ∀ k, 0 ≤ ω k)
    {r : ℝ} {x : M} (hx : ‖toL2 b x‖ = 1) (hr : (basisInner b x (H x)).re ≤ r) {R : ℝ}
    (hR : R = 2 * (|r| + 2 * ∑ a, c a + 1)) [DecidablePred fun k ↦ ω k ≤ R] :
    1 / 2 ≤ ‖toL2 b (cutoffEnd b (fun k ↦ ω k ≤ R) x)‖ ^ 2 := by
  have h1 := h.re_basisInner_eq_add (p := fun k ↦ ω k ≤ R) x
  have h6 := norm_toL2_sq_eq_add (b := b) (p := fun k ↦ ω k ≤ R) x
  have h3 := h.mul_norm_sq_le (Λ := R) (x := x - cutoffEnd b (fun k ↦ ω k ≤ R) x) fun k hk ↦ by
    by_contra! h4
    rw [map_sub, Finsupp.sub_apply, repr_cutoffEnd, ite_eq_left h4.le, sub_self] at hk
    exact hk rfl
  set y := cutoffEnd b (fun k ↦ ω k ≤ R) x
  have h2 := h.mul_norm_sq_le (Λ := 0) (x := y) fun k _ ↦ hω k
  have h4 := (abs_le.1 (abs_re_basisInner_le (b := b) (x - y) ((∑ a, T a) y))).1
  have h7 := mul_le_mul_of_nonneg_left (h.isL2Bounded_sum Finset.univ y)
    (norm_nonneg (toL2 b (x - y)))
  have hK0 : 0 ≤ ∑ a, c a := h.sum_nonneg Finset.univ
  rw [hx, one_pow] at h6
  have h8 : R * ‖toL2 b (x - y)‖ ^ 2 ≤ |r| + 2 * ∑ a, c a := by
    nlinarith [mul_nonneg hK0 (sq_nonneg (‖toL2 b y‖ - ‖toL2 b (x - y)‖)), le_abs_self r]
  have h9 : ‖toL2 b (x - y)‖ ^ 2 ≤ 1 / 2 := by
    by_contra! h10
    nlinarith [abs_nonneg r]
  linarith

/-- There are normalized vectors with energy close to the lowest min–max value. -/
theorem exists_norm_eq_one_re_basisInner_le (hne : (minMaxBoundsOn b H L 0).Nonempty) {η : ℝ}
    (hη : 0 < η) :
    ∃ x ∈ L, ‖toL2 b x‖ = 1 ∧ (basisInner b x (H x)).re ≤ minMaxValueOn b H L 0 + η := by
  obtain ⟨e, ⟨W, hWL, hW, he⟩, hee⟩ := exists_lt_of_csInf_lt hne
    (show sInf (minMaxBoundsOn b H L 0) < minMaxValueOn b H L 0 + η by
      rw [minMaxValueOn]; linarith)
  obtain ⟨x, hxW, hx0⟩ := (Submodule.ne_bot_iff W).1 fun h0 ↦ by
    rw [h0, finrank_bot] at hW
    exact absurd hW (by norm_num)
  have hx1 : ‖toL2 b x‖ ≠ 0 := norm_ne_zero_iff.2 ((map_ne_zero_iff _ (toL2_injective b)).2 hx0)
  have hψW : ((‖toL2 b x‖⁻¹ : ℝ) : ℂ) • x ∈ W := W.smul_mem _ hxW
  have hψ1 : ‖toL2 b (((‖toL2 b x‖⁻¹ : ℝ) : ℂ) • x)‖ = 1 := by
    rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hx1]
  have h := he _ hψW
  rw [re_basisInner_self, hψ1, one_pow, mul_one] at h
  exact ⟨_, hWL hψW, hψ1, h.trans hee.le⟩

/-- A symmetric operator has a Rayleigh bound on every space with a nonzero vector. -/
theorem minMaxBoundsOn_zero_nonempty (hH : IsAdjoint b H H) {x : M} (hx : x ∈ L) (h0 : x ≠ 0) :
    (minMaxBoundsOn b H L 0).Nonempty := by
  refine ⟨(basisInner b x (H x)).re / ‖toL2 b x‖ ^ 2, mem_minMaxBoundsOn_zero hx h0 ?_⟩
  have h1 : ‖toL2 b x‖ ≠ 0 := norm_ne_zero_iff.2 ((map_ne_zero_iff _ (toL2_injective b)).2 h0)
  have h2 : star (basisInner b x (H x)) = basisInner b x (H x) := by
    rw [star_basisInner]
    exact hH _ _
  rw [← ofReal_norm_toL2_sq, ← Complex.ofReal_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h1)]
  exact (Complex.conj_eq_iff_re.1 h2).symm

variable {E₀ E₁ : ℝ} (hE₀ : ∀ x, E₀ * ‖toL2 b x‖ ^ 2 ≤ (basisInner b x (H x)).re)
  (hsymm : ∀ x y, basisInner b (H x) y = basisInner b x (H y)) (hL : ∀ x ∈ L, H x ∈ L)
  (hq : ∀ s : Finset κ, ∃ q : κ → Prop, {k | q k}.Finite ∧ (∀ k ∈ s, q k) ∧
    ∀ [DecidablePred q], ∀ x ∈ L, cutoffEnd b q x ∈ L)
  (hE₁ : ∀ x ∈ L, E₁ * ‖toL2 b x‖ ^ 2 ≤ (basisInner b x (H x)).re) {v : M} (hv : v ∈ L)

include hE₀ hsymm hL hq hE₁ hv

/-- **The least energies on a subspace and on all states**:
`(E₁ - E₀) |⟨v, f⟩|² ≤ ‖v‖² (⟨f, H f⟩ - E₀ ‖f‖²)` for every `v ∈ L` and every state `f`, when
`E₀ ≤ H` on all states and `E₀ ≤ E₁ ≤ H` on `L`. -/
theorem sub_mul_sq_norm_basisInner_le (h01 : E₀ ≤ E₁) (f : M) :
    (E₁ - E₀) * ‖basisInner b v f‖ ^ 2 ≤
      ‖toL2 b v‖ ^ 2 * ((basisInner b f (H f)).re - E₀ * ‖toL2 b f‖ ^ 2) := by
  obtain ⟨y, hy, hz⟩ := exists_mem_forall_basisInner_sub_eq_zero hq f
  set z := f - y with hzdef
  have hf : f = y + z := by rw [hzdef]; abel
  have hz' : ∀ w ∈ L, basisInner b w z = 0 := fun w hw ↦ by
    rw [← star_basisInner, hz w hw, star_zero]
  have h1 : basisInner b v f = basisInner b v y := by rw [hf, map_add, hz' v hv, add_zero]
  have h2 : basisInner b f (H f) = basisInner b y (H y) + basisInner b z (H z) := by
    rw [hf]
    simp only [map_add, LinearMap.add_apply]
    rw [hz _ (hL y hy), ← hsymm y z, hz' _ (hL y hy)]
    ring
  have h3 : ‖toL2 b f‖ ^ 2 = ‖toL2 b y‖ ^ 2 + ‖toL2 b z‖ ^ 2 := by
    rw [← re_basisInner_self, ← re_basisInner_self, ← re_basisInner_self, ← Complex.add_re, hf]
    simp only [map_add, LinearMap.add_apply]
    rw [hz _ hy, hz' _ hy]
    ring_nf
  have h4 : ‖basisInner b v y‖ ^ 2 ≤ ‖toL2 b v‖ ^ 2 * ‖toL2 b y‖ ^ 2 := by
    rw [← inner_toL2, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
  rw [h1, h2, h3, Complex.add_re]
  calc (E₁ - E₀) * ‖basisInner b v y‖ ^ 2
      ≤ (E₁ - E₀) * (‖toL2 b v‖ ^ 2 * ‖toL2 b y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 h01)
    _ = ‖toL2 b v‖ ^ 2 * ((E₁ - E₀) * ‖toL2 b y‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hE₁ y hy, hE₀ z]) (sq_nonneg _)

/-- **The least energy on a subspace is that on all states**, if states with energy close to the
least energy have an overlap with a vector of the subspace that is bounded from below. -/
theorem le_of_forall_exists_overlap {c : ℝ} (hc : 0 < c)
    (h : ∀ η > 0, ∃ f, (basisInner b f (H f)).re ≤ E₀ * ‖toL2 b f‖ ^ 2 + η ∧
      c ≤ ‖basisInner b v f‖) : E₁ ≤ E₀ := by
  by_contra! h01
  have hd : 0 < (E₁ - E₀) * c ^ 2 := mul_pos (sub_pos.2 h01) (by positivity)
  obtain ⟨f, hf, hfc⟩ := h ((E₁ - E₀) * c ^ 2 / (2 * (‖toL2 b v‖ ^ 2 + 1))) (by positivity)
  have h1 := sub_mul_sq_norm_basisInner_le hE₀ hsymm hL hq hE₁ hv h01.le f
  have h2 : (E₁ - E₀) * c ^ 2 ≤ (E₁ - E₀) * ‖basisInner b v f‖ ^ 2 := by
    have := sub_pos.2 h01
    gcongr
  have h3 : ‖toL2 b v‖ ^ 2 * ((basisInner b f (H f)).re - E₀ * ‖toL2 b f‖ ^ 2) ≤
      (‖toL2 b v‖ ^ 2 + 1) * ((E₁ - E₀) * c ^ 2 / (2 * (‖toL2 b v‖ ^ 2 + 1))) := by
    have h4 : (0 : ℝ) < ‖toL2 b v‖ ^ 2 + 1 := by positivity
    calc _ ≤ ‖toL2 b v‖ ^ 2 * ((E₁ - E₀) * c ^ 2 / (2 * (‖toL2 b v‖ ^ 2 + 1))) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h5 : (‖toL2 b v‖ ^ 2 + 1) * ((E₁ - E₀) * c ^ 2 / (2 * (‖toL2 b v‖ ^ 2 + 1))) =
      (E₁ - E₀) * c ^ 2 / 2 := by
    have : (‖toL2 b v‖ ^ 2 + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  linarith

end ManyBody

end
