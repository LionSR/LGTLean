/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Stark.NoResonance

/-!
# Two sequences of weights without resonances of second order

The condition `LGT.Z2Stark.IsNonresonant` on three neighbouring weights is satisfied by

* the weights `c_j = j² + 1`, on the ring and on the open chain with any number `L ≥ 3` of sites
  (`LGT.Z2Stark.isNonresonant_quadraticWeight`),
* the periodic weights `1, -2, 3, 1, -2, 3, …`, on the ring if `3` divides `L`, and on the open
  chain for every `L ≥ 3` (`LGT.Z2Stark.isNonresonant_periodicWeight`).

So with these weights in place of the weights `j` of the Stark gauge protection of
arXiv:2203.01338v3 the leaving probability of every state is at most `C (1 / V + |t| / V²)²`
(`LGT.Z2Stark.exists_leaving_le`). The second sequence is bounded: the strength of the protection
does not grow with the length of the chain.

A period of three sites is the smallest possible. For weights with `c_{j+2} = c_j` the change
`(2, 0, -2)` of the pseudogenerators on three neighbouring sites costs nothing. This is the
resonance of `LGTLean/Models/Z2Pseudogenerator/Violation.lean` for the alternating sequence.

arXiv:2110.08041v1 (`LPGthermodynamic.tex`, Appendix on the sequence `c_j`) uses the sequence
`(-1, 3, -7, 17) / 17` and states that it suppresses the processes up to second order. This holds
from the target sector. From other sectors the change `(2, -4, -2)` costs `-2 - 12 + 14 = 0`
(`LGT.Z2Stark.localChanges` contains `(1, -2, -1)`), so that this sequence is not nonresonant in
the sense used here.

## Main definitions

* `LGT.Z2Stark.quadraticWeight`, `LGT.Z2Stark.periodicWeight`.

## Main results

* `LGT.Z2Stark.isNonresonant_quadraticWeight`, `LGT.Z2Stark.isNonresonant_periodicWeight`.
* `LGT.Z2Stark.exists_leaving_le_periodicWeight`.
-/

open Finset ManyBody WithLp

noncomputable section

namespace LGT

namespace Z2Stark

open QuantumLinkRing

variable {L : ℕ}

/-- The weights `c_j = j² + 1`, `j = 1, …, L`. -/
def quadraticWeight (j : Fin L) : ℝ := ((j : ℕ) + 1 : ℝ) ^ 2 + 1

/-- The weights `1, -2, 3, 1, -2, 3, …`. -/
def periodicWeight (j : Fin L) : ℝ :=
  if (j : ℕ) % 3 = 0 then 1 else if (j : ℕ) % 3 = 1 then -2 else 3

variable [NeZero L]

private theorem val_succ' (hL : 3 ≤ L) (l : Fin L) :
    ((l + 1 : Fin L) : ℕ) = if (l : ℕ) + 1 = L then 0 else (l : ℕ) + 1 := by
  have hl := l.isLt
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L)]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- **The weights `j² + 1` have no resonance of second order**, for every set of bonds. -/
theorem isNonresonant_quadraticWeight (hL : 3 ≤ L) (B : Finset (Fin L)) :
    IsNonresonant B quadraticWeight := by
  intro l _ d hd _
  have hl := l.isLt
  have h1 := val_succ' hL l
  have h2 := val_succ' hL (l + 1)
  have hq : (0 : ℝ) ≤ (l : ℕ) := Nat.cast_nonneg _
  simp only [quadraticWeight, h2, h1]
  by_cases e1 : (l : ℕ) + 1 = L
  · -- the weights of the sites `L`, `1`, `2`
    have e3 : (0 : ℕ) + 1 ≠ L := by omega
    have hq2 : ((l : ℕ) : ℝ) = 2 ∨ (3 : ℝ) ≤ (l : ℕ) := by
      rcases (by omega : (l : ℕ) = 2 ∨ 3 ≤ (l : ℕ)) with h | h
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by exact_mod_cast h)
    rw [ite_eq_left e1, ite_eq_right e3]
    generalize ((l : ℕ) : ℝ) = q at hq hq2
    simp only [localChanges, mem_insert, mem_singleton] at hd
    rcases hq2 with rfl | hq2
    · rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h <;>
        rw [h] <;> norm_num
    · rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h <;>
        rw [h] <;> push_cast <;> intro e <;> nlinarith
  by_cases e2 : (l : ℕ) + 1 + 1 = L
  · -- the weights of the sites `L - 1`, `L`, `1`
    have hq2 : ((l : ℕ) : ℝ) = 1 ∨ (2 : ℝ) ≤ (l : ℕ) := by
      rcases (by omega : (l : ℕ) = 1 ∨ 2 ≤ (l : ℕ)) with h | h
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by exact_mod_cast h)
    rw [ite_eq_right e1, ite_eq_left e2]
    push_cast
    generalize ((l : ℕ) : ℝ) = q at hq hq2
    simp only [localChanges, mem_insert, mem_singleton] at hd
    rcases hq2 with rfl | hq2
    · rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h <;>
        rw [h] <;> norm_num
    · rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h <;>
        rw [h] <;> push_cast <;> intro e <;> nlinarith
  · have hq2 : ((l : ℕ) : ℝ) = 0 ∨ (1 : ℝ) ≤ (l : ℕ) := by
      rcases (by omega : (l : ℕ) = 0 ∨ 1 ≤ (l : ℕ)) with h | h
      · exact Or.inl (by exact_mod_cast h)
      · exact Or.inr (by exact_mod_cast h)
    rw [ite_eq_right e1, ite_eq_right e2]
    push_cast
    generalize ((l : ℕ) : ℝ) = q at hq hq2
    simp only [localChanges, mem_insert, mem_singleton] at hd
    rcases hq2 with rfl | hq2
    · rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h <;>
        rw [h] <;> norm_num
    · rcases hd with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
        h | h <;>
        rw [h] <;> push_cast <;> intro e <;> nlinarith

private theorem periodic_changes : ∀ d ∈ localChanges,
    d.1 * 1 + d.2.1 * (-2) + d.2.2 * 3 ≠ 0 ∧ d.1 * (-2) + d.2.1 * 3 + d.2.2 * 1 ≠ 0 ∧
      d.1 * 3 + d.2.1 * 1 + d.2.2 * (-2) ≠ 0 := by
  decide

/-- **The weights `1, -2, 3` with the period three have no resonance of second order**, on the ring
if `3` divides `L`, and on every open chain with `L ≥ 3`. -/
theorem isNonresonant_periodicWeight (hL : 3 ≤ L) {B : Finset (Fin L)}
    (hB : 3 ∣ L ∨ B = openBonds L) : IsNonresonant B periodicWeight := by
  intro l hlB d hd hd'
  have hl := l.isLt
  have h1 := val_succ' hL l
  have h2 := val_succ' hL (l + 1)
  obtain ⟨p0, p1, p2⟩ := periodic_changes d hd
  -- the last weight may be replaced if it does not matter
  have key : ∀ w : ℝ, (d.2.2 = 0 ∨ periodicWeight (l + 1 + 1) = w) →
      ((d.1 : ℝ) * periodicWeight l + d.2.1 * periodicWeight (l + 1) + d.2.2 * w ≠ 0) →
        (d.1 : ℝ) * periodicWeight l + d.2.1 * periodicWeight (l + 1) +
          d.2.2 * periodicWeight (l + 1 + 1) ≠ 0 := fun w h h' ↦ by
    rcases h with h | h
    · rw [h] at h' ⊢
      simpa using h'
    · rwa [h]
  have hv1 : ((l + 1 : Fin L) : ℕ) % 3 = ((l : ℕ) + 1) % 3 := by
    rw [h1]
    split_ifs with e
    · rcases hB with ⟨k, hk⟩ | rfl
      · omega
      · have := (mem_filter.mp hlB).2
        omega
    · rfl
  have hv2 : d.2.2 = 0 ∨ ((l + 1 + 1 : Fin L) : ℕ) % 3 = ((l : ℕ) + 2) % 3 := by
    rcases hB with ⟨k, hk⟩ | rfl
    · refine Or.inr ?_
      rw [h2]
      split_ifs with e <;> omega
    · refine hd'.imp_right fun h ↦ ?_
      have h3 := (mem_filter.mp hlB).2
      have h4 := (mem_filter.mp h).2
      rw [h2, ite_eq_right (by omega), h1, ite_eq_right (by omega)]
  have hr : (l : ℕ) % 3 = 0 ∨ (l : ℕ) % 3 = 1 ∨ (l : ℕ) % 3 = 2 := by omega
  rcases hr with r | r | r
  · refine key 3 (hv2.imp_right fun h ↦ ?_) ?_
    · rw [periodicWeight, h, Nat.add_mod, r]
      norm_num
    · rw [periodicWeight, periodicWeight, hv1, Nat.add_mod, r]
      norm_num
      intro e
      refine p0 (Int.cast_injective (α := ℝ) ?_)
      push_cast
      linarith
  · refine key 1 (hv2.imp_right fun h ↦ ?_) ?_
    · rw [periodicWeight, h, Nat.add_mod, r]
      norm_num
    · rw [periodicWeight, periodicWeight, hv1, Nat.add_mod, r]
      norm_num
      intro e
      refine p1 (Int.cast_injective (α := ℝ) ?_)
      push_cast
      linarith
  · refine key (-2) (hv2.imp_right fun h ↦ ?_) ?_
    · rw [periodicWeight, h, Nat.add_mod, r]
      norm_num
    · rw [periodicWeight, periodicWeight, hv1, Nat.add_mod, r]
      norm_num
      intro e
      refine p2 (Int.cast_injective (α := ℝ) ?_)
      push_cast
      linarith

/-- **Bounded periodic weights protect every sector for times that are small against `V²`.** For the
faulty theory with the protection `V Σ_j c_j (W_j - 1)`, `c = (1, -2, 3, 1, -2, 3, …)`, on the ring
with `L` sites, `3 ∣ L`, or on the open chain with `L ≥ 3` sites, there are `C` and `V₀` such that
for all `V ≥ V₀`, every state `ψ` and every time `t` the leaving probability is at most
`C (1 / V + |t| / V²)² ‖ψ‖²`. -/
theorem exists_leaving_le_periodicWeight (hL : 3 ≤ L) {B : Finset (Fin L)}
    (hB : 3 ∣ L ∨ B = openBonds L) (p : Couplings) :
    ∃ C V₀ : ℝ, 0 ≤ C ∧ 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V → ∀ (ψ : Config L → ℂ) (t : ℝ),
      leaving (faulty B periodicWeight p V) ψ t ≤
        C * (1 / V + |t| / V ^ 2) ^ 2 * ‖toLp 2 ψ‖ ^ 2 :=
  exists_leaving_le hL (isNonresonant_periodicWeight hL hB) p

end Z2Stark

end LGT

end
