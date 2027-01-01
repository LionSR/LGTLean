/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.BilayerDimer.FluxFreeFamily
import LGTLean.Net.PingPongCount

/-!
# Exchanging closed pieces of the bilayer dimer model reaches few times the same word

A first step towards the size of the fragments of the bilayer dimer model without flux. Let
`x = a_{φ+1} a_φ⁻¹` and `y = a_{φ-1} a_φ⁻¹`, with the letters `a_φ` of the ordered word of
`LGTLean/Models/BilayerDimer/OrderedWord.lean`. On the cylinder of circumference 4 there are closed
pieces of the state with the eight words `x^{±1} y^{±1} x^{±1} y^{±1} x^{±1} y^{±1}` in which the
first three and the last three exponents agree. If `k` pieces of a state are replaced by such pieces
in all `8 ^ k` ways, and the rest of the word is `u₀, u₁, …`, then **at most `32 ^ (k / 2)` of the
results have a given word** (`windowCount_sq_le`), the part `2 ^ (-k / 2)`.

The chirality `φ` may be a different one at every piece. This is why the letters are taken in the
group `ℤ → FreeGroup Bool`, with one copy of the free group for every `φ` (`allLetters`).

This file has Lemmas 1 and 2 of `docs/conjectures/bilayer_dimer_flux_free.md`. The bound on the size
of the fragments is in `LGTLean/Models/BilayerDimer/LargestFragment.lean`, for every even
circumference; it uses similar words without inverses, and the norm instead of the number of
choices.
-/

namespace LGT.BilayerDimer

/-- The letter `a_ψ`. In the copy with the number `φ` of the free group the letters `a_{φ+1}` and
`a_{φ-1}` are the generators and all others are `1`. -/
def allLetters (ψ : ℤ) : ℤ → FreeGroup Bool := fun φ ↦ freeLetter (ψ - φ)

/-- The letters fulfil the condition of `Connected.word_eq` for the circumference 4. -/
theorem commute_allLetters (φ ψ : ℤ) (h : |φ - ψ| < (2 : ℕ)) :
    Commute (allLetters φ) (allLetters ψ) :=
  funext fun χ ↦ commute_freeLetter (φ - χ) (ψ - χ) (by rwa [sub_sub_sub_cancel_right])

/-- The element `g` or its inverse. -/
def signed {G : Type*} [Group G] (g : G) (b : Bool) : G := if b then g else g⁻¹

/-- The word `x^{b₁} y^{b₂} x^{b₃} y^{b₁} x^{b₂} y^{b₃}`. -/
def signedWord {G : Type*} [Group G] (x y : G) (b : Bool × Bool × Bool) : G :=
  signed x b.1 * (signed y b.2.1 * (signed x b.2.2 *
    (signed y b.1 * (signed x b.2.1 * signed y b.2.2))))

/-- The word of a piece with the chirality `φ` at its ends: `x = a_{φ+1} a_φ⁻¹` and
`y = a_{φ-1} a_φ⁻¹`. -/
def windowWord (φ : ℤ) : Bool × Bool × Bool → ℤ → FreeGroup Bool :=
  signedWord (allLetters (φ + 1) * (allLetters φ)⁻¹) (allLetters (φ - 1) * (allLetters φ)⁻¹)

theorem windowWord_apply (φ : ℤ) (b : Bool × Bool × Bool) : windowWord φ b φ = eightWord b := by
  have hx : (allLetters (φ + 1) * (allLetters φ)⁻¹) φ = FreeGroup.of false := by
    simp [allLetters, freeLetter]
  have hy : (allLetters (φ - 1) * (allLetters φ)⁻¹) φ = FreeGroup.of true := by
    simp [allLetters, freeLetter]
  have hs (g h : ℤ → FreeGroup Bool) : signedWord g h b φ = signedWord (g φ) (h φ) b := by
    obtain ⟨a, b, c⟩ := b
    cases a <;> cases b <;> cases c <;> rfl
  rw [windowWord, hs, hx, hy]
  obtain ⟨a, b, c⟩ := b
  cases a <;> cases b <;> cases c <;> rfl

theorem pingPong_windowWord (φ : ℤ) : PingPong (windowWord φ) := by
  refine PingPong.of_map (Pi.evalMonoidHom _ φ) ?_
  simp only [Pi.evalMonoidHom_apply, windowWord_apply]
  exact pingPong_eightWord

/-- **Few choices of the pieces give the same word**: at most `32 ^ (k / 2)` of `8 ^ k`, for any
chiralities `φ` at the pieces and any words `u`, `v` of the rest. -/
theorem windowCount_sq_le {k : ℕ} (φ : Fin k → ℤ) (u : Fin k → ℤ → FreeGroup Bool)
    (v g : ℤ → FreeGroup Bool) :
    productCount u (fun i ↦ windowWord (φ i)) v g ^ 2 ≤ 32 ^ k := by
  have := productCount_sq_le u (fun i ↦ windowWord (φ i)) v g fun i ↦ pingPong_windowWord _
  simpa using this

end LGT.BilayerDimer
