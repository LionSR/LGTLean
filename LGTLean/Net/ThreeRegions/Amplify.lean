/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThreeRegions.Defect

/-!
# Multiplicative obstruction from separated paths

All subfamilies obey the same rate. This gives exponential suppression
even for substantially imperfect support. The defect enters the base
of the power, so small survival probabilities still give useful bounds.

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

/-- A family of path identities at a given input, with the local
separation and remote commutator estimates used for amplification. -/
def Packing (D : I → Finset V) (a : 𝓧) (z : ℋ) (ε : ℝ) : Prop :=
  ∀ i, ∃ p : Paths 𝓧, p.Valid z ∧ Compatible X p (D i) (2 * ε) ∧
    p.Controls (Remote D a i ε)

theorem Packing.amplify (h : Packing D a z ε) (hz : ‖z‖ ≤ 1)
    (hε : 0 ≤ ε) (hρ : 1 / 2 ≤ ρ) (hb : 2 / 3 + 12 * ε ≤ ρ ^ 2) (R : Finset I) :
    ‖toEuclideanLin (pin a (tested D R)) z‖ ≤ ρ ^ R.card := by
  classical
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · have he : toEuclideanLin (1 : Matrix 𝓧 𝓧 ℂ) z = z :=
        WithLp.ofLp_injective 2 (one_mulVec _)
      rwa [show tested D ∅ = ∅ by simp [tested], pin_empty, he, card_empty, pow_zero]
    obtain ⟨p, hv, hc, hr⟩ := h i
    have hp : Passed D a z ρ (R.erase i) :=
      fun _ hH ↦ ih _ (Finset.ssubset_of_subset_of_ssubset hH (erase_ssubset hi))
    have hh := additional p hv hc hr hε hρ hb (notMem_erase _ _) hp
    rwa [← toEuclideanLin_mul_apply, ← tested_insert, insert_erase hi,
      card_erase_add_one hi] at hh

/-- Squared overlap with a reference product vector. -/
theorem Packing.bound [Fintype I] (h : Packing D a z ε) (hz : ‖z‖ ≤ 1)
    (hε : 0 ≤ ε) :
    ‖z a‖ ^ 2 ≤ (2 / 3 + 12 * ε) ^ Fintype.card I := by
  let b := 2 / 3 + 12 * ε
  have hb : 0 ≤ b := by unfold b; positivity
  have hs : 1 / 2 ≤ Real.sqrt b := by
    apply Real.le_sqrt (by norm_num) hb |>.mpr
    unfold b
    linarith
  have ha := (coordinate a _ z).trans
    (h.amplify hz hε hs (Real.sq_sqrt hb).symm.le univ)
  refine (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans_eq ?_
  rw [card_univ, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hb]

end ManyBody.ThreeRegions

end
