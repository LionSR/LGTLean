/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Diagonalization
import LGTLean.Examples.AbelianFlow.NeutralCounting

/-!
# Traces and excitation patterns without Hilbert space sums

Compute any spectral sum using only the sets of excited vertices and
plaquettes. In the uniform case, only their cardinalities matter. The two
global factors from neutrality cancel the logical multiplicity.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields.FourierTree

open AbelianDuality AbelianPotts GroupElement QuantumDouble QuantumDouble.TreeRegisters
open QuantumDouble.TreeRegisters.Seam ManyBody.Reversible
variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => TorusLink L L
local notation "𝒲" => TorusLink L L → G

theorem cost_eq {I A : Type} [Fintype I] [CommGroup A] (b : I → ℝ) (s : I → A) :
    cost b s = ∑ i ∈ excited s, b i := by
  classical
  rw [cost, excited, sum_filter]
  exact sum_congr rfl fun i _ ↦ by by_cases h : s i = 1 <;> simp [h]

open scoped Classical in
theorem neutral_cost {I A : Type} [Fintype I] [CommGroup A] [Fintype A]
    [DecidableEq I] [DecidableEq A] (b : I → ℝ) (F : ℝ → ℂ) :
    (Fintype.card A : ℂ) * ∑ s : Neutral I A, F (cost b s.val) =
      ∑ S : Finset I, patternCount (Fintype.card A) S.card * F (∑ i ∈ S, b i) := by
  simp_rw [cost_eq]
  exact neutral_sum (fun S ↦ F (∑ i ∈ S, b i))

omit [DecidableEq G] in
theorem sum_support (b J : 𝒱 → ℝ) (F : ℝ → ℂ) :
    ∑ z : 𝒲, F (energy b J z) =
      ∑ S : Finset 𝒱, ∑ T : Finset 𝒱, patternCount (Fintype.card G) S.card *
        patternCount (Fintype.card G) T.card * F ((∑ i ∈ S, b i) + ∑ j ∈ T, J j) := by
  classical
  rw [sum_labels, sq, mul_assoc]
  have hi (s : Neutral 𝒱 G) : (Fintype.card G : ℂ) *
      ∑ q : Neutral 𝒱 (Dual G), F (cost b s.val + cost J q.val) =
      ∑ T : Finset 𝒱, patternCount (Fintype.card G) T.card * F (cost b s.val + ∑ j ∈ T, J j) := by
    simpa only [card_dual] using
      neutral_cost (A := Dual G) J (fun x ↦ F (cost b s.val + x))
  conv_lhs => arg 2; rw [Finset.mul_sum]; simp only [hi]
  refine (neutral_cost (A := G) b (fun x ↦ ∑ T : Finset 𝒱,
    patternCount (Fintype.card G) T.card * F (x + ∑ j ∈ T, J j))).trans ?_
  simp only [Finset.mul_sum, mul_assoc]

/-- Multiplicity weight for one type of excitation, including one logical
register. A signed formula avoids any division and is valid at `q = 1`. -/
def count (q n k : ℕ) : ℂ := (n.choose k : ℂ) * patternCount q k

theorem sum_pattern_card {I : Type} [Fintype I] (q : ℕ) (F : ℕ → ℂ) :
    ∑ S : Finset I, patternCount q S.card * F S.card =
      ∑ k ∈ range (Fintype.card I + 1), count q (Fintype.card I) k * F k := by
  have h := Finset.sum_powerset_apply_card (x := (univ : Finset I))
    (fun k ↦ patternCount q k * F k)
  simpa only [powerset_univ, card_univ, nsmul_eq_mul, count, mul_assoc] using h

omit [DecidableEq G] in
theorem sum_counts (b J : ℝ) (F : ℝ → ℂ) :
    ∑ z : 𝒲, F (energy (fun _ ↦ b) (fun _ ↦ J) z) =
      ∑ k ∈ range (L ^ 2 + 1), ∑ l ∈ range (L ^ 2 + 1),
        count (Fintype.card G) (L ^ 2) k * count (Fintype.card G) (L ^ 2) l *
          F (k * b + l * J) := by
  let q := Fintype.card G
  have hL : Fintype.card (𝒱) = L ^ 2 := by rw [Fintype.card_prod, ZMod.card, sq]
  let g := fun (k l : ℕ) ↦ F (k * b + l * J)
  have hi (k) := sum_pattern_card (I := 𝒱) q (g k)
  have ho := sum_pattern_card (I := 𝒱) q (fun k ↦
    ∑ l ∈ range (Fintype.card (𝒱) + 1), count q (Fintype.card (𝒱)) l * g k l)
  have ht := congrArg (fun f : ℕ → ℂ ↦ ∑ S : Finset 𝒱, patternCount q S.card * f S.card)
    (funext hi)
  rw [sum_support]
  simp only [sum_const, nsmul_eq_mul]
  simpa only [q, g, hL, Finset.mul_sum, mul_assoc] using ht.trans ho

end LGT.AbelianFields.FourierTree

end
