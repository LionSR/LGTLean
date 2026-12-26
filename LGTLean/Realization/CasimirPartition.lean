/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CasimirCounting

/-!
# The partition function of a link grows like a power of the temperature

If at most `K max(r, 1)^d` states have an energy at most `r`, for every `r`, then
`∑_k e^{-b f(k)} ≤ Z (1 + 1/b)^d` for all `b > 0`, with `Z` depending only on `K` and `d`
(`LGT.exists_sum_exp_le_pow`). For the electric energy of a link of a compact gauge group of
`N × N` matrices the number of states is bounded in this way with `d = 2 N²`, so

`tr e^{-b E²} ≤ Z (1 + 1/b)^{2 N²}`

for all `b > 0`, with `Z` depending only on the group
(`LGT.RepFunctions.exists_sum_exp_casimir_le_pow`). The exponent is not sharp.

*Proof.* The states with an energy between `j r` and `(j + 1) r`, `r = 1 + 1/b`, contribute at most
`K ((j + 1) r)^d e^{-j}`.
-/

open ManyBody MeasureTheory

noncomputable section

namespace LGT

/-- **A polynomial number of states gives a partition function that is bounded by a power of the
temperature.** -/
theorem exists_sum_exp_le_pow {K : ℝ} (hK : 0 ≤ K) (d : ℕ) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ {κ : Type*} {f : κ → ℝ}, (∀ k, 0 ≤ f k) →
      (∀ (r : ℝ) (s : Finset κ), (∀ k ∈ s, f k ≤ r) → (s.card : ℝ) ≤ K * max r 1 ^ d) →
      ∀ {b : ℝ}, 0 < b → ∀ s : Finset κ,
        ∑ k ∈ s, Real.exp (-(b * f k)) ≤ Z * (1 + 1 / b) ^ d := by
  have hsum : Summable fun j : ℕ ↦ ((j : ℝ) + 1) ^ d * Real.exp (-(j : ℝ)) := by
    have h1 := ((summable_nat_add_iff 1).2
      (Real.summable_pow_mul_exp_neg_nat_mul d one_pos)).mul_left (Real.exp 1)
    refine h1.congr fun j ↦ ?_
    push_cast
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  set W := ∑' j : ℕ, ((j : ℝ) + 1) ^ d * Real.exp (-(j : ℝ)) with hW
  refine ⟨max 1 (K * W), le_max_left _ _, fun {κ f} hf hcard {b} hb s ↦ ?_⟩
  classical
  set r := 1 + 1 / b with hr
  have hbi : 0 < 1 / b := by positivity
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hbr : 1 ≤ b * r := by
    rw [hr, mul_add, mul_one_div_cancel hb.ne']
    linarith
  set g : κ → ℕ := fun k ↦ ⌊f k / r⌋₊ with hg
  have h1 : ∀ k, Real.exp (-(b * f k)) ≤ Real.exp (-(g k : ℝ)) := fun k ↦ by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have h2 : (g k : ℝ) * r ≤ f k := by
      rw [← le_div_iff₀ hr0]
      exact Nat.floor_le (div_nonneg (hf k) hr0.le)
    calc (g k : ℝ) ≤ g k * (b * r) := le_mul_of_one_le_right (Nat.cast_nonneg _) hbr
      _ = b * (g k * r) := by ring
      _ ≤ b * f k := by gcongr
  have h2 : ∀ j : ℕ, ((s.filter fun k ↦ g k = j).card : ℝ) ≤ K * (((j : ℝ) + 1) * r) ^ d := by
    intro j
    have hjr : 1 ≤ ((j : ℝ) + 1) * r :=
      one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) j]) hr1
    refine (hcard (((j : ℝ) + 1) * r) _ fun k hk ↦ ?_).trans_eq (by rw [max_eq_left hjr])
    have h3 := Nat.lt_floor_add_one (f k / r)
    rw [div_lt_iff₀ hr0] at h3
    rw [← (Finset.mem_filter.1 hk).2]
    exact h3.le
  calc ∑ k ∈ s, Real.exp (-(b * f k)) ≤ ∑ k ∈ s, Real.exp (-(g k : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ h1 k
    _ = ∑ j ∈ s.image g, ∑ k ∈ s with g k = j, Real.exp (-(g k : ℝ)) :=
        (Finset.sum_fiberwise_of_maps_to (fun k hk ↦ Finset.mem_image_of_mem g hk) _).symm
    _ ≤ ∑ j ∈ s.image g, K * r ^ d * (((j : ℝ) + 1) ^ d * Real.exp (-(j : ℝ))) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.1 hk).2], Finset.sum_const,
          nsmul_eq_mul]
        calc _ ≤ K * (((j : ℝ) + 1) * r) ^ d * Real.exp (-(j : ℝ)) := by
              gcongr
              exact h2 j
          _ = _ := by rw [mul_pow]; ring
    _ ≤ K * r ^ d * W := by
        rw [← Finset.mul_sum]
        gcongr
        exact hsum.sum_le_tsum _ fun j _ ↦ by positivity
    _ = K * W * r ^ d := by ring
    _ ≤ _ := by
        gcongr
        exact le_max_right _ _

namespace RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} [TopologicalSpace G]
  [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  (hD : Continuous D) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)

/-- **The partition function of a link is bounded by a power of the temperature**, for every compact
gauge group. -/
theorem exists_sum_exp_casimir_le_pow (hT : IsColourBasis T) :
    ∃ Z : ℝ, 1 ≤ Z ∧ ∀ {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ},
      (∀ f f', haarInner μ hD hU f f' = basisInner b f f') →
      (∀ k, casimir T (b k) = (ev k : ℂ) • b k) → (∀ k, 0 ≤ ev k) →
      ∀ {β : ℝ}, 0 < β → ∀ s : Finset κ,
        ∑ k ∈ s, Real.exp (-(β * ev k)) ≤ Z * (1 + 1 / β) ^ (2 * Fintype.card n ^ 2) := by
  obtain ⟨K, hK, hcard⟩ := exists_card_casimir_le μ hD hU hT
  obtain ⟨Z, hZ, h⟩ := exists_sum_exp_le_pow hK.le (2 * Fintype.card n ^ 2)
  exact ⟨Z, hZ, fun hb hev hev0 β hβ s ↦ h hev0 (hcard hb hev) hβ s⟩

end RepFunctions

end LGT

end
