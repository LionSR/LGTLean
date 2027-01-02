/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.CasimirSample
import LGTLean.Models.SU3Vertex.NineDiagonals

/-!
# The entries of the seventh Casimir matrix as coefficients of a polynomial of degree eight

The kets `chainKet s t a b c d e f i`, `0 ≤ i ≤ min d (min e f)`, of a sector of a trivalent `SU(3)`
vertex have the powers `a + i, b + i, c + i` of the links `L†₀₁, L†₁₂, L†₂₀`, the powers
`d - i, e - i, f - i` of `L†₁₀, L†₂₁, L†₀₂`, and `t` unpaired determinants of the species `s`
(`false` for `T_A†`, `true` for `T_B†`), where `a b c = 0`. We write `u_i` (`columnPowers`) for
these seven numbers. The sector has dimension `n = min d (min e f) + 1`.

The seventh Casimir operator `C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`) acts by a rational matrix
`A`, `C_T ket_i = ∑ l, A_{li} ket_l`, with `A_{li} = 0` for `|l - i| > 4` and `A_{li} ≠ 0` for
`|l - i| = 4` (`IsCasimirBand`).

Let `m_I(u)` be the number of bosons on leg `I`, and `D(u) = ∏ I, m_I (m_I + 1)` (`ketDenom`). The
`m_I` and `D` are the same for all kets of a sector.

For a number `r` let `ev_r` (`evalChain s r`) be the evaluation at a point where the species `s` is
the identity matrix and `a(I)·b(J)` is `0` for `I = J`, `r` for the link `L†₀₁`, and `1` for the
other five links. It maps a naive ket with the power `u 0` of `L†₀₁` to `r^(u 0)`. For rational
`r ≠ 0` there is a polynomial `P` in seven variables over `ℚ`, of total degree at most `12`, with
`D(u) ev_r(C_T ket_u) = r^(u 0) P(u)` for all kets with a boson on each leg (`IsSample s r P`).

For such a polynomial `P` and the column `i` of the matrix `A` the definitions give

  `r⁴ P(u_i) = ∑ l, |l - i| ≤ 4, r^(l - i + 4) D A_{li}`.

The right-hand side is a polynomial in `r` of degree at most eight, whose coefficients are the
nine entries of column `i`. So they can be recovered from nine values of `r`
(`InterpolateBand.lean`).

## Main definitions

* `LGT.SU3Vertex.columnPowers` — the seven numbers `u_i`.
* `LGT.SU3Vertex.bandOffset` — the exponent `l - i + 4` as an element of `{0, …, 8}`.

## Main results

* `LGT.SU3Vertex.IsSample.window` — the formula.
* `LGT.SU3Vertex.ketDenom_column` — `D` is constant along the chain.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- The seven numbers of ket `i` of the chain: the powers
`a + i, b + i, c + i, d - i, e - i, f - i` of the links and the number `t` of determinants. -/
def columnPowers (t a b c d e f i : ℕ) : KetPowers :=
  ![a + i, b + i, c + i, d - i, e - i, f - i, t]

/-- The ket with the powers `columnPowers t a b c d e f i` is ket `i` of the chain. -/
theorem columnPowers_ket (s : Bool) (t a b c d e f i : ℕ) :
    ket (links (columnPowers t a b c d e f i)) s (columnPowers t a b c d e f i 6) =
      chainKet s t a b c d e f i := rfl

/-- The number of bosons on each leg is the same for all kets of the chain. -/
theorem legSize_column (t a b c d e f : ℕ) (i : Fin (chainLength d e f + 1)) :
    legSize (columnPowers t a b c d e f i) = legSize (columnPowers t a b c d e f 0) := by
  have hi := i.isLt
  unfold chainLength at hi
  funext I
  fin_cases I <;> simp [legSize, columnPowers] <;> omega

/-- The number `D` is the same for all kets of the chain. -/
theorem ketDenom_column (t a b c d e f : ℕ) (i : Fin (chainLength d e f + 1)) :
    ketDenom (columnPowers t a b c d e f i) = ketDenom (columnPowers t a b c d e f 0) := by
  rw [ketDenom, ketDenom, legSize_column]

/-- In a sector of dimension at least two every leg carries a boson. -/
theorem legSize_pos_of_chain (t a b c : ℕ) {d e f : ℕ} (h : 0 < chainLength d e f)
    (i : Fin (chainLength d e f + 1)) (I : Fin 3) :
    0 < legSize (columnPowers t a b c d e f i) I := by
  rw [legSize_column]
  unfold chainLength at h
  fin_cases I <;> simp [legSize, columnPowers] <;> omega

/-- The number `l - i + 4` for `|l - i| ≤ 4`, the position of the entry `(l, i)` in the window of
nine entries of column `i`. -/
def bandOffset {n : ℕ} (i l : Fin n) : Fin 9 := ⟨(l.val + 4 - i.val) % 9, Nat.mod_lt _ (by decide)⟩

/-- For `|l - i| ≤ 4` the offset is `l - i + 4`. -/
theorem bandOffset_add {n : ℕ} {i l : Fin n} (h : l ∈ casimirWindow i) :
    i.val + (bandOffset i l).val = l.val + 4 := by
  rw [mem_casimirWindow] at h
  unfold bandOffset
  dsimp only
  omega

/-- Different rows in the window of column `i` have different offsets. -/
theorem bandOffset_injOn {n : ℕ} (i : Fin n) : Set.InjOn (bandOffset i) (casimirWindow i) := by
  intro l hl k hk he
  have h1 := bandOffset_add hl
  have h2 := bandOffset_add hk
  rw [he] at h1
  omega

/-- For rational `r ≠ 0`, a polynomial `P` with `IsSample s r P` and a column `i`, `r⁴ P(u_i)` is
the sum of the `r^(l - i + 4) D A_{li}` over the rows `l` with `|l - i| ≤ 4`, if every leg of ket
`i` carries a boson. -/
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
