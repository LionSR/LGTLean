/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThreeRegions.Witness

/-!
# Choosing the farthest remaining test

Remove a test with small commutator at each step. In a two-dimensional packing
the available distance grows as the square root of the number left.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix ManyBody.SpectralFlow ManyBody.Crossing
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.ThreeRegions

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {K S T M N : Finset V}
  {a : Config X} {A A' B C : Matrix (Config X) (Config X) ℂ}
  {z y : EuclideanSpace ℂ (Config X)} {s ε : ℝ}

local notation "𝓧" => Config X
local notation "ℋ" => EuclideanSpace ℂ (Config X)

variable {I : Type*} {D : I → Finset V} {i : I} {R H : Finset I} {ρ : ℝ}

/-- Every nonempty subfamily of other tests contains a test with
commutator decaying exponentially in the size of the subfamily.
The constant `1/4` only requires a survival rate at least `1/2`. -/
def Remote (D : I → Finset V) (a : 𝓧) (i : I) (ε : ℝ) (A : Matrix 𝓧 𝓧 ℂ) :=
  ∀ H : Finset I, i ∉ H → H.Nonempty → ∃ j ∈ H,
    ‖pin a (D j) * A - A * pin a (D j)‖ ≤ ε * (1 / 4 : ℝ) ^ H.card

theorem Remote.of_support (hA : A ∈ supportedOperators X S)
    (hd : ∀ j, i ≠ j → Disjoint S (D j)) (a : 𝓧) : Remote D a i 0 A := by
  rintro H hi ⟨j, hj⟩
  have he := commute_of_mem_supportedOperators_of_disjoint hA (pin_mem a (D j))
    (hd j (fun h ↦ hi (h.symm ▸ hj)))
  exact ⟨j, hj, by rw [he.eq, sub_self, norm_zero, zero_mul]⟩

theorem pin_commutator (a : 𝓧) (hC : C ∈ supportedOperators X S)
    (hd : Disjoint S K) : ‖pin a K * A - A * pin a K‖ ≤ 2 * ‖A - C‖ := by
  let P := pin a K
  have hh : P * A - A * P = P * (A - C) - (A - C) * P := by
    have he : Commute C P := commute_of_mem_supportedOperators_of_disjoint hC (pin_mem ..) hd
    rw [Matrix.mul_sub, Matrix.sub_mul, he.eq]
    abel
  have hp : ‖P‖ ≤ 1 := (projection ..).norm_le
  rw [hh, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hp))
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hp)))

theorem Remote.of_near (a : 𝓧)
    (h : ∀ H : Finset I, i ∉ H → H.Nonempty → ∃ j ∈ H, ∃ S,
      Disjoint S (D j) ∧ Near X S A (ε / 2 * (1 / 4) ^ H.card)) :
    Remote D a i ε A := by
  intro H hi hn
  obtain ⟨j, hj, S, hd, C, hC, he⟩ := h H hi hn
  refine ⟨j, hj, (pin_commutator a hC hd).trans ?_⟩
  linarith only [he]

theorem scale_error {n m : ℕ} (hε : 0 ≤ ε) (hρ : 1 / 2 ≤ ρ) :
    ε * (1 / 4 : ℝ) ^ n * ρ ^ m ≤ ε * (1 / 2 : ℝ) ^ n * ρ ^ (n + m) := by
  rw [pow_add, ← mul_assoc _ (ρ ^ n), mul_assoc ε _ (ρ ^ n), ← mul_pow]
  have : 0 ≤ ρ := by linarith
  gcongr
  linarith

end ManyBody.ThreeRegions

end
