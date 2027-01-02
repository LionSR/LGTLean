/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.KetLoops
import LGTLean.Models.SU3Vertex.LoopFactors

/-!
# The two short-chain factors in loop coordinates

At excess `t` the first factor acts on the chain with one circuit
removed. The second acts on the same chain with excess raised to
`t+1`. The coordinates identify the two spaces.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

/-- Excess for the two inputs. -/
def height (s : Bool) (t : ℕ) := if s then t + 1 else t

/-- Annihilation after creation in one species. -/
def block (s : Bool) := tripleAnnihilate s ∘ₗ tripleCreate s

section Coefficients

variable {R : Type*} [CommRing R] (s : Bool) (x y : Fin 3 → ℕ) (t : ℕ)

/-- The three leg factors for the chosen block. -/
def rates : Fin 3 → R :=
  factors (counts x) (counts y) ((t : R) + if s then 2 else 1)

theorem rates_symm : rates s x y t = (rates s y x t : Fin 3 → R) := factors_symm _ _ _

/-- The scalar clearing the denominator of the whole column. -/
def denominator : R := volume (rates s x y t)

/-- The central entry, with denominator cleared. -/
def center : R :=
  if s then passiveCenter (rates s x y t) (counts x) (counts y)
  else activeCenter (rates s x y t) (counts x) (counts y) ((t : R) + 1)

/-- The nearest entry, before multiplying by the three link counts. -/
def adjacent : R :=
  if s then passiveNear (rates s x y t) (counts x) (counts y)
  else activeNear (rates s x y t) (counts x) (counts y) ((t : R) + 1)

def firstEntry : R := adjacent s x y t * volume (counts x)

def secondSize (x : Fin 3 → ℕ) : R := volume (counts x) * volume (counts (x - 1))

end Coefficients

variable (x y : Fin 3 → ℕ)
variable (t : ℕ)

theorem active_ket :
    C (denominator false x y t) *
        chart (block false (ket (triangle x y) false t)) =
      five (center false x y t) (adjacent false x y t) (adjacent false y x t) (word x y) := by
  obtain ⟨F, h, hF, hw⟩ := harmonic_word x y (t + 1)
  have g := word_powers x y
  rw [← hw] at g
  have he := h.active_value g
  rw [hF, hw, H, legFactor_eq, Nat.cast_succ] at he
  rw [block, LinearMap.comp_apply, create_same, tripleAnnihilate_eq _ (ket_mem_harmonic _ _ _),
    denominator, volume, center, adjacent, adjacent, rates_symm false y]
  simp only [rates, Bool.false_eq_true, ite_false]
  exact he

theorem passive_ket_leg :
    C (volume (factors (counts x) (counts y) (t : ℂ))) *
        chart (tripleAnnihilate true (ket (triangle x y) false t)) =
      descent false (factors (counts x) (counts y) (t : ℂ)) (counts x) (counts y) (word x y) +
      descent true (factors (counts x) (counts y) (t : ℂ)) (counts y) (counts x) (word x y) := by
  obtain ⟨F, h, hF, hw⟩ := harmonic_word x y t
  have g := word_powers x y
  rw [← hw] at g
  have he := h.passive_value g
  rw [hF, hw, H, legFactor_eq] at he
  rw [volume, tripleAnnihilate_eq _ (ket_mem_harmonic _ _ _)]
  exact he

theorem passive_ket :
    C (denominator true x y t) *
        chart (block true (ket (triangle x y) false (t + 1))) =
      five (center true x y t) (adjacent true x y t) (adjacent true y x t) (word x y) := by
  have hx := passive_ket_leg (x + 1) y t
  have hy := passive_ket_leg x (y + 1) t
  simp only [word_add_left, counts_add_one, factors_left] at hx
  simp only [word_add_right, counts_add_one, factors_right] at hy
  rw [block, LinearMap.comp_apply, create_other, map_add, map_add, mul_add,
    center, adjacent, adjacent, rates_symm true y]
  simp only [denominator, rates, ite_true]
  rw [hx, hy]
  exact (word_powers x y).passive_pair _

theorem block_chart (s : Bool) :
    C (denominator s x y t) *
        chart (block s (ket (triangle x y) false (height s t))) =
      five (center s x y t) (adjacent s x y t) (adjacent s y x t) (word x y) := by
  cases s <;> simp only [height, Bool.false_eq_true, ite_true, ite_false]
  · exact active_ket x y t
  · exact passive_ket x y t

end LGT.SU3Vertex.LoopChart

end
