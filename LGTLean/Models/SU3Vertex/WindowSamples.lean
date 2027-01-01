/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.CasimirSample
import LGTLean.Models.SU3Vertex.NineDiagonals

/-!
# From the Fock evaluations to samples of a degree-eight polynomial

The window is of length nine. After multiplying by the fourth power of the
sample point and removing the common monomial, the remaining exponents run
from zero to eight. The same evaluation points apply to every column.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- Powers of the ket at position `i` on the chain. -/
def columnPowers (t a b c d e f i : ℕ) : KetPowers :=
  ![a + i, b + i, c + i, d - i, e - i, f - i, t]

theorem columnPowers_ket (s : Bool) (t a b c d e f i : ℕ) :
    ket (links (columnPowers t a b c d e f i)) s (columnPowers t a b c d e f i 6) =
      chainKet s t a b c d e f i := rfl

theorem legSize_column (t a b c d e f : ℕ) (i : Fin (chainLength d e f + 1)) :
    legSize (columnPowers t a b c d e f i) = legSize (columnPowers t a b c d e f 0) := by
  have hi := i.isLt
  unfold chainLength at hi
  funext I
  fin_cases I <;> simp [legSize, columnPowers] <;> omega

theorem ketDenom_column (t a b c d e f : ℕ) (i : Fin (chainLength d e f + 1)) :
    ketDenom (columnPowers t a b c d e f i) = ketDenom (columnPowers t a b c d e f 0) := by
  rw [ketDenom, ketDenom, legSize_column]

theorem legSize_pos_of_chain (t a b c : ℕ) {d e f : ℕ} (h : 0 < chainLength d e f)
    (i : Fin (chainLength d e f + 1)) (I : Fin 3) :
    0 < legSize (columnPowers t a b c d e f i) I := by
  rw [legSize_column]
  unfold chainLength at h
  fin_cases I <;> simp [legSize, columnPowers] <;> omega

/-- Offset in the nine-entry window, starting at the left edge. -/
def bandOffset {n : ℕ} (i l : Fin n) : Fin 9 := ⟨(l.val + 4 - i.val) % 9, Nat.mod_lt _ (by decide)⟩

theorem bandOffset_add {n : ℕ} {i l : Fin n} (h : l ∈ casimirWindow i) :
    i.val + (bandOffset i l).val = l.val + 4 := by
  rw [mem_casimirWindow] at h
  unfold bandOffset
  dsimp only
  omega

theorem bandOffset_injOn {n : ℕ} (i : Fin n) : Set.InjOn (bandOffset i) (casimirWindow i) := by
  intro l hl k hk he
  have h1 := bandOffset_add hl
  have h2 := bandOffset_add hk
  rw [he] at h1
  omega

/-- The scalar Fock evaluation yields a rational sample of a degree-eight
polynomial, with coefficients the nine local entries times a common denominator. -/
theorem IsSample.window {s : Bool} {t a b c d e f : ℕ} {A}
    (hA : IsCasimirBand s t a b c d e f A) {r : ℚ} (hr : r ≠ 0) {P : KetPolynomial}
    (hp : IsSample s r P) (i : Fin (chainLength d e f + 1))
    (hu : ∀ I, 0 < legSize (columnPowers t a b c d e f i) I) :
    r ^ 4 * atPowers (columnPowers t a b c d e f i) P =
      ∑ l ∈ casimirWindow i, r ^ (bandOffset i l).val *
        ((ketDenom (columnPowers t a b c d e f i) : ℚ) * A l i) := by
  let u := columnPowers t a b c d e f i
  have h := hp.2 u hu
  rw [columnPowers_ket, hA.apply, map_sum] at h
  simp only [map_smul, chainKet, evalChain_ket, smul_eq_mul] at h
  have he : (ketDenom u : ℚ) * ∑ l ∈ casimirWindow i, A l i * r ^ (a + l.val) =
      r ^ (a + i.val) * atPowers u P := by
    exact_mod_cast h
  apply mul_left_cancel₀ (pow_ne_zero (a + i.val) hr)
  rw [mul_left_comm, ← he, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [← mul_assoc (r ^ (a + i.val)), ← pow_add,
    show a + i.val + (bandOffset i l).val = a + l.val + 4 by have := bandOffset_add hl; omega,
    pow_add r (a + l.val) 4]
  dsimp only [u]
  ring

end LGT.SU3Vertex

end
