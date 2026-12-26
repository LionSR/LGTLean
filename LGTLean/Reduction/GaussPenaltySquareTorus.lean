/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorus
import LGTLean.Reduction.GaussPenaltyPlaquettes
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The plaquettes of the square torus for the Gauss-law penalty

On the square torus `ℤ_L × ℤ_L` with `L ≥ 3` the elementary squares are a family of plaquettes in
the sense of `LGT.PenaltyLinks.IsPlaquettes`: an ordered pair of opposite corners determines the
square, and there are no loops and no parallel links. On sides of length two the diagonals of
different squares coincide, and the second-order term has further contributions.

Source: the lattice of Zohar, Cirac and Reznik, arXiv:1204.6574 and arXiv:1208.4299.

## Main results

* `LGT.PenaltyLinks.ends_injective_iff` — no parallel links.
* `LGT.PenaltyLinks.isPlaquettes_squareTorus`, `LGT.PenaltyLinks.ends_squareTorus_injective`,
  `LGT.PenaltyLinks.src_ne_dst_squareTorus`.
-/

namespace LGT

namespace PenaltyLinks

/-- The changes of the generators determine the links exactly when no two links have the same
ends. -/
theorem ends_injective_iff {V E : Type*} [DecidableEq V] {Λ : Lattice V E} :
    Function.Injective (ends Λ) ↔
      ∀ e f, s(Λ.src e, Λ.dst e) = s(Λ.src f, Λ.dst f) → e = f := by
  refine forall₂_congr fun e f ↦ ?_
  have h1 : (1 : ℂ) ≠ 0 := one_ne_zero
  have h2 : ¬(1 + 1 : ℂ) = 0 := by norm_num
  rw [ends, ends, Pi.single_add_single_eq_single_add_single h1 h1, Sym2.eq_iff]
  simp only [h2, false_and, or_false, true_and]

variable {L : ℕ}

/-- The links of the square at `v`, in cyclic order. -/
def squareLink (v : ZMod L × ZMod L) : Fin 4 → (ZMod L × ZMod L) × Bool :=
  ![(v, false), ((v.1 + 1, v.2), true), ((v.1, v.2 + 1), false), (v, true)]

/-- The corners of the square at `v`, in cyclic order. -/
def squareVert (v : ZMod L × ZMod L) : Fin 4 → ZMod L × ZMod L :=
  ![v, (v.1 + 1, v.2), (v.1 + 1, v.2 + 1), (v.1, v.2 + 1)]

theorem two_ne_zero_of_three_le (hL : 3 ≤ L) : (1 + 1 : ZMod L) ≠ 0 := by
  intro h
  have h1 : ((2 : ℕ) : ZMod L) = 0 := by
    push_cast
    rw [← one_add_one_eq_two, h]
  have h2 := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 L).mp h1)
  omega

theorem one_ne_zero_of_three_le (hL : 3 ≤ L) : (1 : ZMod L) ≠ 0 := fun h ↦
  two_ne_zero_of_three_le hL (by rw [h, add_zero])

/-- **The squares of the torus with sides at least three are a family of plaquettes.** -/
theorem isPlaquettes_squareTorus (hL : 3 ≤ L) :
    IsPlaquettes (squareTorus L) squareLink squareVert := by
  have h1 := one_ne_zero_of_three_le hL
  have h2 := two_ne_zero_of_three_le hL
  refine ⟨fun v i ↦ ?_, fun v i j h ↦ ?_, fun a b h ↦ ?_⟩
  · fin_cases i
    · rfl
    · rfl
    · exact add_comm _ _
    · exact add_comm _ _
  · obtain ⟨x, y⟩ := v
    fin_cases i <;> fin_cases j <;> simp [squareLink, h1] at h ⊢
  · obtain ⟨⟨x, y⟩, i⟩ := a
    obtain ⟨⟨x', y'⟩, j⟩ := b
    have key : ∀ {p q r s p' q' r' s' : ZMod L},
        ((p, q), (r, s)) = ((p', q'), (r', s')) → p = p' ∧ q = q' ∧ r = r' ∧ s = s' := by
      intro _ _ _ _ _ _ _ _ h
      simpa only [Prod.mk.injEq, and_assoc] using h
    fin_cases i <;> fin_cases j <;> obtain ⟨p, q, r, s⟩ := key h <;>
      first
      | exact Prod.ext (Prod.ext (by linear_combination p) (by linear_combination q)) rfl
      | exact absurd (by linear_combination r - p) h2
      | exact absurd (by linear_combination p - r) h2
      | exact absurd (by linear_combination s - q) h2
      | exact absurd (by linear_combination q - s) h2

/-- **No two links of the torus with sides at least three have the same ends.** -/
theorem ends_squareTorus_injective (hL : 3 ≤ L) : Function.Injective (ends (squareTorus L)) := by
  have h1 := one_ne_zero_of_three_le hL
  have h2 := two_ne_zero_of_three_le hL
  rw [ends_injective_iff]
  rintro ⟨⟨x, y⟩, a⟩ ⟨⟨x', y'⟩, b⟩ h
  cases a <;> cases b <;>
    simp only [Sym2.eq_iff, Prod.mk.injEq] at h <;>
    rcases h with ⟨⟨p, q⟩, ⟨r, s⟩⟩ | ⟨⟨p, q⟩, ⟨r, s⟩⟩ <;>
    first
    | exact Prod.ext (Prod.ext p q) rfl
    | exact absurd (by linear_combination r - p) h1
    | exact absurd (by linear_combination p - r) h1
    | exact absurd (by linear_combination r - p) h2
    | exact absurd (by linear_combination s - q) h2

/-- The torus with sides at least three has no loops. -/
theorem src_ne_dst_squareTorus (hL : 3 ≤ L) (e : (ZMod L × ZMod L) × Bool) :
    (squareTorus L).src e ≠ (squareTorus L).dst e := by
  have h1 := one_ne_zero_of_three_le hL
  obtain ⟨⟨x, y⟩, a⟩ := e
  cases a <;> simp [h1]

end PenaltyLinks

end LGT
