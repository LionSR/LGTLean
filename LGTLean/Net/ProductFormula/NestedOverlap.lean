/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.TrotterLocal

/-!
# Overlapping triples in the nested commutators of the second-order product formula

For terms `f a` that commute unless they are related, the nested commutators of the second-order
product formula are sums over triples of terms that overlap (`ProductFormula.norm_lie_lie_sum_le`),
and with terms of norm at most `ω`, each related to at most `Δ` terms, the weighted count of these
triples is at most `8 ω³ Δ²` for each term (`ProductFormula.nestedOverlapSum_le`). The nested
commutators are those of arXiv:1804.02082, `Secondorder`, lines 549–555.

This file mentions no gauge theory and belongs in QICLean.

## Main definitions

* `ProductFormula.nestedOverlapSum` — the weighted count of overlapping triples.
-/

namespace ProductFormula

section Count

variable {T : Type*} [Fintype T] {p : ℕ}

/-- **The weighted count of the overlapping triples of the second-order formula.** For terms
grouped into the parts `k` by `grp`, a relation `r` (the terms that need not commute) and weights
`w`, the sum over the parts `k` of
`∑_{a ∈ k} ∑_{b > k, r a b} (∑_{c > k, r a c ∨ r b c} 4 w_a w_b w_c +
½ ∑_{c ∈ k, r a c ∨ r b c} 4 w_a w_b w_c)`, where `b > k` means that `b` lies in a later part.
It bounds the sum of arXiv:1804.02082, `Secondorder` (lines 549–555). -/
noncomputable def nestedOverlapSum (grp : T → Fin p) (r : T → T → Prop) [DecidableRel r]
    (w : T → ℝ) : ℝ :=
  ∑ k, (∑ a with grp a = k, ∑ b with k < grp b ∧ r a b,
      ∑ c with k < grp c ∧ (r a c ∨ r b c), 4 * w a * w b * w c +
    (∑ a with grp a = k, ∑ b with k < grp b ∧ r a b,
      ∑ c with grp c = k ∧ (r a c ∨ r b c), 4 * w a * w b * w c) / 2)

/-- **The overlap count with a uniform weight and degree**: if every weight lies in `[0, ω]` and
every term is related to at most `Δ` terms, the count is at most `8 ω³ Δ² #T`. -/
theorem nestedOverlapSum_le (grp : T → Fin p) (r : T → T → Prop) [DecidableRel r] {w : T → ℝ}
    {ω : ℝ} {Δ : ℕ} (hw0 : ∀ a, 0 ≤ w a) (hw : ∀ a, w a ≤ ω)
    (hΔ : ∀ a, (Finset.univ.filter (r a)).card ≤ Δ) :
    nestedOverlapSum grp r w ≤ 8 * ω ^ 3 * Δ ^ 2 * Fintype.card T := by
  classical
  rcases isEmpty_or_nonempty T with hT | ⟨⟨a₀⟩⟩
  · simp [nestedOverlapSum]
  have hω : 0 ≤ ω := (hw0 a₀).trans (hw a₀)
  have hwww : ∀ a b c, 4 * w a * w b * w c ≤ 4 * ω ^ 3 := fun a b c ↦ by
    have := mul_le_mul (mul_le_mul (hw a) (hw b) (hw0 b) hω) (hw c) (hw0 c) (by positivity)
    nlinarith
  -- the inner sums over `c`
  have hC : ∀ k a b, ∑ c with k < grp c ∧ (r a c ∨ r b c), 4 * w a * w b * w c +
      (∑ c with grp c = k ∧ (r a c ∨ r b c), 4 * w a * w b * w c) / 2 ≤
        8 * ω ^ 3 * Δ := by
    intro k a b
    set C₁ := Finset.univ.filter fun c ↦ k < grp c ∧ (r a c ∨ r b c)
    set C₂ := Finset.univ.filter fun c ↦ grp c = k ∧ (r a c ∨ r b c)
    have h₁ : ∑ c ∈ C₁, 4 * w a * w b * w c ≤ C₁.card * (4 * ω ^ 3) := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun c _ ↦ hwww a b c
    have h₂ : ∑ c ∈ C₂, 4 * w a * w b * w c ≤ C₂.card * (4 * ω ^ 3) := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun c _ ↦ hwww a b c
    have h₂' : 0 ≤ ∑ c ∈ C₂, 4 * w a * w b * w c := Finset.sum_nonneg fun c _ ↦ by
      have := hw0 a; have := hw0 b; have := hw0 c; positivity
    have hcard : C₁.card + C₂.card ≤ 2 * Δ := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun c _ h h' ↦
        (ne_of_gt h.1) h'.1)]
      calc (C₁ ∪ C₂).card ≤ (Finset.univ.filter (r a) ∪ Finset.univ.filter (r b)).card :=
            Finset.card_le_card fun c hc ↦ by
              simp only [C₁, C₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                true_and] at hc ⊢
              tauto
        _ ≤ (Finset.univ.filter (r a)).card + (Finset.univ.filter (r b)).card :=
            Finset.card_union_le _ _
        _ ≤ 2 * Δ := by have := hΔ a; have := hΔ b; omega
    have hcard' : (C₁.card : ℝ) + C₂.card ≤ 2 * Δ := by exact_mod_cast hcard
    have h4 : (0 : ℝ) ≤ 4 * ω ^ 3 := by positivity
    nlinarith
  have hB : ∀ k a, ∑ b with k < grp b ∧ r a b, (∑ c with k < grp c ∧ (r a c ∨ r b c),
      4 * w a * w b * w c + (∑ c with grp c = k ∧ (r a c ∨ r b c), 4 * w a * w b * w c) / 2) ≤
        8 * ω ^ 3 * Δ ^ 2 := by
    intro k a
    calc _ ≤ ∑ b with k < grp b ∧ r a b, 8 * ω ^ 3 * Δ := Finset.sum_le_sum fun b _ ↦ hC k a b
      _ = (Finset.univ.filter fun b ↦ k < grp b ∧ r a b).card * (8 * ω ^ 3 * Δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Δ * (8 * ω ^ 3 * Δ) := by
          gcongr
          have hcard : (Finset.univ.filter fun b ↦ k < grp b ∧ r a b).card ≤ Δ :=
            (Finset.card_le_card fun b hb ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              exact hb.2).trans (hΔ a)
          exact_mod_cast hcard
      _ = 8 * ω ^ 3 * Δ ^ 2 := by ring
  unfold nestedOverlapSum
  calc _ = ∑ k, ∑ a with grp a = k, ∑ b with k < grp b ∧ r a b,
        (∑ c with k < grp c ∧ (r a c ∨ r b c), 4 * w a * w b * w c +
          (∑ c with grp c = k ∧ (r a c ∨ r b c), 4 * w a * w b * w c) / 2) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Finset.sum_div, ← Finset.sum_add_distrib]
    _ ≤ ∑ k, ∑ a with grp a = k, 8 * ω ^ 3 * Δ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun a _ ↦ hB k a
    _ = 8 * ω ^ 3 * Δ ^ 2 * Fintype.card T := by
        rw [Finset.sum_fiberwise Finset.univ grp fun _ ↦ 8 * ω ^ 3 * Δ ^ 2, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_comm]

end Count

end ProductFormula
