/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.NearlyOrthogonal

/-!
# Densities of excitations for families of nearly orthogonal subspaces

Let `K i`, `i ∈ ι`, be subspaces of a Hilbert space with orthogonal projections `P i`. The energy
`Σ_i ‖f - P i f‖²` counts the excitations of `f` (`LGT.excitedForm`), and `LGT.excitedMean` is its
mean for one `i` and a vector of norm one, a number in `[0, 1]`.

* `LGT.sq_norm_projection_le`: if `|⟨x, y⟩|² ≤ θ ‖x‖² ‖y‖²` for `x ∈ K`, `y ∈ M`, then
  `‖P_K P_M f‖² ≤ θ ‖f‖²`.
* `LGT.one_sub_sqrt_le_excitedMean`: let `M p`, `p ∈ κ`, be a second family, and let every `p` be
  next to `r > 0` of the `i`, and every `i` next to the same number of `p`. **If `K i` and `M p` are
  nearly orthogonal whenever `i` is next to `p`, then the sum of the two means is at least
  `1 - √θ`.**
  With `LGT.le_chain` this gives lower bounds of energies.

* `LGT.lowestValue`: the infimum of a quadratic form on a subspace.

The space may have infinite dimension. The file mentions no gauge theory.
-/

open Finset
open scoped InnerProductSpace

noncomputable section

namespace LGT

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The projections on two nearly orthogonal subspaces. -/
theorem sq_norm_projection_le {K M : Submodule ℂ H} [K.HasOrthogonalProjection]
    [M.HasOrthogonalProjection] {θ : ℝ} (hθ : 0 ≤ θ)
    (h : ∀ x ∈ K, ∀ y ∈ M, ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ θ * ‖x‖ ^ 2 * ‖y‖ ^ 2) (f : H) :
    ‖K.starProjection (M.starProjection f)‖ ^ 2 ≤ θ * ‖f‖ ^ 2 := by
  set y := M.starProjection f with hy
  set x := K.starProjection y with hx
  have h1 : ⟪x, y⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [hx, ← K.starProjection_eq_self_iff.2 (K.starProjection_apply_mem y),
      Submodule.inner_starProjection_left_eq_right, inner_self_eq_norm_sq_to_K,
      K.starProjection_eq_self_iff.2 (K.starProjection_apply_mem y)]
    norm_cast
  have h2 := h x (K.starProjection_apply_mem y) y (M.starProjection_apply_mem f)
  rw [h1, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h2
  have h3 : ‖y‖ ≤ ‖f‖ := M.norm_starProjection_apply_le f
  have h4 : ‖x‖ ^ 2 ≤ θ * ‖y‖ ^ 2 := by
    rcases (sq_nonneg ‖x‖).eq_or_lt with h5 | h5
    · rw [← h5]
      positivity
    · refine le_of_mul_le_mul_right ?_ h5
      linarith
  exact h4.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3 2) hθ)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (K : ι → Submodule ℂ H)
  [∀ i, (K i).HasOrthogonalProjection] (M : κ → Submodule ℂ H) [∀ p, (M p).HasOrthogonalProjection]

/-- **The energy of the excitations** `Σ_i ‖f - P i f‖²`, `P i` the projection on `K i`. -/
def excitedForm (f : H) : ℝ := ∑ i, ‖f - (K i).starProjection f‖ ^ 2

/-- The mean number of excitations for one `i`. -/
def excitedMean (f : H) : ℝ := excitedForm K f / (Fintype.card ι * ‖f‖ ^ 2)

variable {K M} {f : H}

theorem sq_norm_sub_projection (N : Submodule ℂ H) [N.HasOrthogonalProjection] (f : H) :
    ‖f - N.starProjection f‖ ^ 2 = ‖f‖ ^ 2 - ‖N.starProjection f‖ ^ 2 := by
  have h1 := N.norm_sq_eq_add_norm_sq_starProjection f
  rw [Submodule.starProjection_orthogonal_val] at h1
  linarith

theorem excitedForm_nonneg (f : H) : 0 ≤ excitedForm K f := sum_nonneg fun _ _ ↦ sq_nonneg _

theorem excitedForm_le (f : H) : excitedForm K f ≤ Fintype.card ι * ‖f‖ ^ 2 := by
  refine (sum_le_card_nsmul _ _ (‖f‖ ^ 2) fun i _ ↦ ?_).trans_eq (by rw [card_univ, nsmul_eq_mul])
  rw [sq_norm_sub_projection]
  linarith [sq_nonneg ‖(K i).starProjection f‖]

theorem mul_excitedForm_le (K : ι → Submodule ℂ H) [∀ i, (K i).HasOrthogonalProjection] {c : ℝ}
    (hc : 0 ≤ c) (f : H) : c * excitedForm K f ≤ c * Fintype.card ι * ‖f‖ ^ 2 := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (excitedForm_le f) hc

theorem excitedForm_eq_zero (h : ∀ i, f ∈ K i) : excitedForm K f = 0 := sum_eq_zero fun i _ ↦ by
  rw [(K i).starProjection_eq_self_iff.2 (h i), sub_self, norm_zero, sq, mul_zero]

theorem excitedMean_nonneg (f : H) : 0 ≤ excitedMean K f :=
  div_nonneg (excitedForm_nonneg f) (by positivity)

theorem excitedForm_eq_mul (f : H) :
    excitedForm K f = Fintype.card ι * excitedMean K f * ‖f‖ ^ 2 := by
  by_cases h : (Fintype.card ι : ℝ) * ‖f‖ ^ 2 = 0
  · have h1 := excitedForm_le (K := K) f
    rw [h] at h1
    rw [le_antisymm h1 (excitedForm_nonneg f), mul_right_comm, h, zero_mul]
  · rw [excitedMean, mul_right_comm, mul_div_cancel₀ _ h]

open scoped Classical in
/-- **Two families of nearly orthogonal subspaces**: the mean numbers of their excitations have at
least the sum `1 - √θ`. -/
theorem one_sub_sqrt_le_excitedMean [Nonempty κ] {S : κ → Finset ι} {r k : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (hr : 0 < r) (hS : ∀ p, #(S p) = r) (hk : ∀ i, #{p | i ∈ S p} = k)
    (h : ∀ p, ∀ i ∈ S p, ∀ x ∈ K i, ∀ y ∈ M p, ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ θ * ‖x‖ ^ 2 * ‖y‖ ^ 2)
    (hf : f ≠ 0) : 1 - √θ ≤ excitedMean K f + excitedMean M f := by
  have hn : 0 < ‖f‖ ^ 2 := by positivity
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hsum : ∀ (A : κ → ℝ) (B : ι → ℝ),
      ∑ p, ∑ i ∈ S p, (A p + B i) = r * ∑ p, A p + k * ∑ i, B i := fun A B ↦ by
    simp only [sum_add_distrib, sum_const, hS, nsmul_eq_mul]
    rw [← mul_sum]
    congr 1
    have h1 : ∀ p, ∑ i ∈ S p, B i = ∑ i, if i ∈ S p then B i else 0 := fun p ↦ by
      rw [sum_ite_mem, univ_inter]
    simp only [h1]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_filter, sum_const, hk, nsmul_eq_mul]
  have hcard : (r * Fintype.card κ : ℝ) = k * Fintype.card ι := by
    have h1 := hsum (fun _ ↦ 1) fun _ ↦ 0
    have h2 := hsum (fun _ ↦ 0) fun _ ↦ 1
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    linarith
  have hκ : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.2 Fintype.card_pos
  have hkι : (0 : ℝ) < k * Fintype.card ι := by rw [← hcard]; positivity
  have hk' : (0 : ℝ) < k := (pos_iff_pos_of_mul_pos hkι).2 (pos_of_mul_pos_right hkι
    (Nat.cast_nonneg _))
  have hι : (0 : ℝ) < Fintype.card ι := pos_of_mul_pos_right hkι hk'.le
  -- one pair
  have h1 : ∀ p, ∀ i ∈ S p, (1 - √θ) * ‖f‖ ^ 2 ≤
      ‖f - (M p).starProjection f‖ ^ 2 + ‖f - (K i).starProjection f‖ ^ 2 := fun p i hi ↦ by
    have h2 := norm_sq_add_norm_sq_le (Q := (M p).starProjection.toLinearMap)
      (P := (K i).starProjection.toLinearMap) (q := θ⁻¹)
      (fun x y ↦ (M p).inner_starProjection_left_eq_right x y)
      (fun x ↦ (M p).starProjection_eq_self_iff.2 ((M p).starProjection_apply_mem x))
      (fun x y ↦ (K i).inner_starProjection_left_eq_right x y)
      (fun x ↦ (K i).starProjection_eq_self_iff.2 ((K i).starProjection_apply_mem x))
      (inv_pos.2 hθ) (fun x ↦ (sq_norm_projection_le hθ.le (h p i hi) x).trans_eq (by
        rw [div_inv_eq_mul, mul_comm])) f
    rw [Real.sqrt_inv, one_div, inv_inv] at h2
    rw [sq_norm_sub_projection, sq_norm_sub_projection]
    change ‖(M p).starProjection f‖ ^ 2 + ‖(K i).starProjection f‖ ^ 2 ≤ _ at h2
    linarith
  have h2 := sum_le_sum fun p (_ : p ∈ (univ : Finset κ)) ↦ sum_le_sum (h1 p)
  rw [hsum] at h2
  simp only [sum_const, hS, card_univ, nsmul_eq_mul] at h2
  change _ ≤ r * excitedForm M f + k * excitedForm K f at h2
  rw [excitedForm_eq_mul, excitedForm_eq_mul] at h2
  have h3 : (k * (Fintype.card ι * excitedMean K f * ‖f‖ ^ 2) : ℝ) =
      r * Fintype.card κ * (excitedMean K f * ‖f‖ ^ 2) := by rw [hcard]; ring
  rw [h3] at h2
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < r * Fintype.card κ * ‖f‖ ^ 2)
  linarith

/-! ### The infimum of an energy -/

/-- **The lowest value of a quadratic form** `q` on a subspace `W`: the infimum of `q f / ‖f‖²` over
the `f ≠ 0` in `W`. It need not be attained. -/
def lowestValue (W : Submodule ℂ H) (q : H → ℝ) : ℝ :=
  ⨅ f : {f : H // f ∈ W ∧ f ≠ 0}, q f / ‖f.val‖ ^ 2

variable {W : Submodule ℂ H} {q : H → ℝ} {m : ℝ}

/-- A vector bounds the lowest value from above. -/
theorem lowestValue_le (hq : ∀ f, 0 ≤ q f) (H : ∃ f ∈ W, f ≠ 0 ∧ q f ≤ m * ‖f‖ ^ 2) :
    lowestValue W q ≤ m := by
  obtain ⟨f, hfW, hf, h1⟩ := H
  have hn : 0 < ‖f‖ ^ 2 := by positivity
  refine (ciInf_le ⟨0, ?_⟩ (⟨f, hfW, hf⟩ : {f // f ∈ W ∧ f ≠ 0})).trans ((div_le_iff₀ hn).2 h1)
  rintro _ ⟨f, rfl⟩
  exact div_nonneg (hq _) (sq_nonneg _)

theorem le_lowestValue (hW : ∃ f ∈ W, f ≠ 0) (H : ∀ f ∈ W, m * ‖f‖ ^ 2 ≤ q f) :
    m ≤ lowestValue W q := by
  obtain ⟨f, hfW, hf⟩ := hW
  have : Nonempty {f // f ∈ W ∧ f ≠ 0} := ⟨⟨f, hfW, hf⟩⟩
  refine le_ciInf fun f ↦ ?_
  have hn : 0 < ‖f.val‖ ^ 2 := by have := f.property.2; positivity
  exact (le_div_iff₀ hn).2 (H _ f.property.1)

/-- Every vector has at least the lowest value. -/
theorem lowestValue_mul_le (hq : ∀ f, 0 ≤ q f) {f : H} (hf : f ∈ W) :
    lowestValue W q * ‖f‖ ^ 2 ≤ q f := by
  by_cases h0 : f = 0
  · rw [h0, norm_zero, sq, mul_zero, mul_zero]
    exact hq 0
  · have h4 : 0 < ‖f‖ ^ 2 := by positivity
    rw [← le_div_iff₀ h4]
    refine lowestValue_le hq ⟨f, hf, h0, ?_⟩
    rw [div_mul_cancel₀ _ h4.ne']

theorem lowestValue_nonneg (hq : ∀ f, 0 ≤ q f) : 0 ≤ lowestValue W q :=
  Real.iInf_nonneg fun _ ↦ div_nonneg (hq _) (sq_nonneg _)

/-- A vector near the lowest value. -/
theorem exists_lt_of_lowestValue_lt (hW : ∃ f ∈ W, f ≠ 0) (h : lowestValue W q < m) :
    ∃ f ∈ W, f ≠ 0 ∧ q f < m * ‖f‖ ^ 2 := by
  obtain ⟨f, hfW, hf⟩ := hW
  have : Nonempty {f // f ∈ W ∧ f ≠ 0} := ⟨⟨f, hfW, hf⟩⟩
  obtain ⟨f, hf⟩ := exists_lt_of_ciInf_lt h
  have hn : 0 < ‖f.val‖ ^ 2 := by have := f.property.2; positivity
  exact ⟨f.val, f.property.1, f.property.2, (div_lt_iff₀ hn).1 hf⟩

/-- Comparison of the lowest values of two forms. -/
theorem lowestValue_le_add {q' : H → ℝ} {c : ℝ} (hW : ∃ f ∈ W, f ≠ 0) (hq : ∀ f, 0 ≤ q f)
    (H : ∀ f ∈ W, q f ≤ q' f + c * ‖f‖ ^ 2) : lowestValue W q ≤ lowestValue W q' + c := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨f, hfW, hf, h1⟩ := exists_lt_of_lowestValue_lt hW (lt_add_of_pos_right _ hε)
  refine lowestValue_le hq ⟨f, hfW, hf, (H f hfW).trans ?_⟩
  rw [add_right_comm, add_mul]
  exact add_le_add_left h1.le _

end LGT

end
