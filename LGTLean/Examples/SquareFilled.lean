/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.SignStates
import LGTLean.States.PEPS.SquareClosedLinks

/-!
# The plaquettes of the square fill every closed set of links

On the square lattice every closed set of links, modulo two, is a sum of plaquettes
(`LGT.YangMills.MatterSites.isFilledBy_squareLinks`). This is
`LGT.PlanarLinks.mem_span_plaquetteVector` for the field with two elements. So an auxiliary `ℤ₂`
gauge field without flux through the plaquettes has no degree of freedom besides those that the
Gauss law fixes (`LGTLean/Models/YangMills/SignStates.lean`). On a torus this fails.
-/

open LGT.PlanarLinks

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

variable {L : ℕ}

/-- A set of links as a function with values in the field with two elements. -/
def bitVector (ε : Link L → Bool) : Link L → ZMod 2 := fun e ↦ if ε e then 1 else 0

/-- The set of links of a function with values in the field with two elements. -/
def vectorBits (v : Link L → ZMod 2) : Link L → Bool := fun e ↦ decide (v e = 1)

theorem vectorBits_bitVector (ε : Link L → Bool) : vectorBits (bitVector ε) = ε :=
  funext fun e ↦ by cases h : ε e <;> simp [vectorBits, bitVector, h]

theorem bitVector_addBits (ε δ : Link L → Bool) :
    bitVector (addBits ε δ) = bitVector ε + bitVector δ :=
  funext fun e ↦ by
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    cases h : ε e <;> cases h' : δ e <;> simp [bitVector, addBits, h, h', h2]

theorem vectorBits_add (v w : Link L → ZMod 2) :
    vectorBits (v + w) = addBits (vectorBits v) (vectorBits w) :=
  funext fun e ↦ by
    have h : ∀ x y : ZMod 2, decide (x + y = 1) = xor (decide (x = 1)) (decide (y = 1)) := by decide
    exact h _ _

theorem bitVector_oneBit (e : Link L) : bitVector (oneBit e) = Pi.single e 1 :=
  funext fun e' ↦ by
    by_cases h : e' = e
    · subst h; simp [bitVector, oneBit]
    · simp [bitVector, oneBit, h]

/-- The sign `(-1)^z` of an element of the field with two elements. -/
def zmodSign (z : ZMod 2) : ℂ := if z = 0 then 1 else -1

theorem zmodSign_add (z z' : ZMod 2) : zmodSign (z + z') = zmodSign z * zmodSign z' := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  have h2 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h z with rfl | rfl <;> rcases h z' with rfl | rfl <;> simp [zmodSign, h1, h2]

theorem zmodSign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    zmodSign (∑ i ∈ s, f i) = ∏ i ∈ s, zmodSign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zmodSign]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zmodSign_add, ih]

theorem eq_zero_of_zmodSign {z : ZMod 2} (h : zmodSign z = 1) : z = 0 := by
  by_contra h0
  rw [zmodSign, ite_eq_right h0] at h
  norm_num at h

theorem vertexSign_eq_zmodSign (ε : Link L → Bool) (x : Fin (L + 1) × Fin (L + 1)) :
    vertexSign (squareLinks L) ε x =
      zmodSign (∑ e, (if (squareLinks L).src e = x then bitVector ε e else 0) +
        ∑ e, if (squareLinks L).dst e = x then bitVector ε e else 0) := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  rw [← Finset.sum_add_distrib, zmodSign_sum, vertexSign]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [zmodSign_add]
  congr 1 <;> split_ifs <;> cases h : ε e <;> simp [bitSign, zmodSign, bitVector, h]

theorem pathBits_cast {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {x y x' y' : V}
    (h : x = x') (h' : y = y') (p : Λ.Path x y) : pathBits (p.cast h h') = pathBits p := by
  subst h h'
  rfl

/-- The links of a plaquette. -/
theorem bitVector_plaquette (p : Corner L) :
    bitVector (pathBits (plaquette p)) = plaquetteVector (ZMod 2) p := by
  have h1 : ∀ x y : ZMod 2, x - y = x + y := by decide
  have h2 : ∀ v w : Link L → ZMod 2, v - w = v + w := fun v w ↦ funext fun e ↦ h1 _ _
  rw [plaquette]
  simp only [pathBits, pathBits_cast, bitVector_addBits, bitVector_oneBit]
  have h3 : bitVector (fun _ : Link L ↦ false) = 0 := funext fun e ↦ by simp [bitVector]
  rw [plaquetteVector, h2, h2, h3]
  abel

/-- **Every closed set of links of the square is a sum of plaquettes.** -/
theorem isFilledBy_squareLinks :
    IsFilledBy (squareLinks L) fun p : Corner L ↦ ⟨_, plaquette p⟩ := by
  intro φ hφ ε ζ hζ
  have h1 : bitVector ζ ∈ Submodule.span (ZMod 2) (Set.range (plaquetteVector (L := L) (ZMod 2))) :=
    mem_span_plaquetteVector fun x ↦ by
      have h2 := hζ x
      rw [vertexSign_eq_zmodSign] at h2
      have h3 := eq_zero_of_zmodSign h2
      have h4 : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
      exact h4 _ _ h3
  have key : ∀ v ∈ Submodule.span (ZMod 2) (Set.range (plaquetteVector (L := L) (ZMod 2))),
      ∀ ε, φ (addBits ε (vectorBits v)) = φ ε := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨p, rfl⟩ := hv
      intro ε
      rw [← bitVector_plaquette, vectorBits_bitVector]
      exact hφ p ε
    | zero =>
      intro ε
      have h2 : vectorBits (0 : Link L → ZMod 2) = fun _ ↦ false := funext fun e ↦ by
        simp [vectorBits]
      rw [h2, addBits_zero]
    | add v w _ _ hv hw =>
      intro ε
      rw [vectorBits_add, ← addBits_assoc', hw, hv]
    | smul a v _ hv =>
      intro ε
      have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases h2 a with rfl | rfl
      · have h3 : vectorBits ((0 : ZMod 2) • v) = fun _ ↦ false := funext fun e ↦ by
          simp [vectorBits]
        rw [h3, addBits_zero]
      · rw [one_smul, hv]
  have h5 := key _ h1 ε
  rwa [vectorBits_bitVector] at h5

end MatterSites

end YangMills

end LGT

end
