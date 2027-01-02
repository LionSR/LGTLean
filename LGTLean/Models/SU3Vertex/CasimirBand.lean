/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.CasimirMultiplicity
import LGTLean.Models.SU3Vertex.SwapSpecies

/-!
# The seventh Casimir operator has nine diagonals in the naive kets

## Setting

Let `C_T = (T_A T_B)† T_A T_B` be the seventh Casimir operator (`seventhCasimir`) of a trivalent
`SU(3)` vertex. The chain of naive kets `k_i` (`chainKet`), `0 ≤ i ≤ N = min(d, e, f)`, has
`a + i, b + i, c + i` quanta on the links `01, 12, 20`, `d - i, e - i, f - i` on `10, 21, 02`, and
`t` factors `T_A†` or `T_B†`. Let `C_T k_i = Σ_l g_l k_l` be an expansion in the kets of the chain.

## Main results

* `LGT.SU3Vertex.casimir_column_right`: `g_l = 0` for `l > i + 4`, and `g_{i+4} ≠ 0`.
* `LGT.SU3Vertex.casimir_column_left`: `g_l = 0` for `l < i - 4`, and `g_{i-4} ≠ 0`.

The coefficients outside the chain are not considered, so the statement on `g_{i±4}` applies when
this index belongs to the chain. For the first statement, count the quanta on the links
`10, 21, 02`: each ket of the chain has three less than the one before, each of `T_A` and `T_B`
lowers this number by at most six, and the coefficient of the lowest term is not zero. The second
is obtained from it by the exchange of the bosons `A` and `B`, which reverses the order of the
kets.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

variable {s : Bool} {t a b c d e f : ℕ}
  {i : Fin (chainLength d e f + 1)} {g : Fin (chainLength d e f + 1) → ℂ}

/-- If `C_T k_i = Σ_l g_l k_l`, then `g_l = 0` for `l > i + 4`, and `g_{i+4} ≠ 0` if
`i + 4 ≤ N`. -/
theorem casimir_column_right
    (hg : seventhCasimir (chainKet s t a b c d e f i) =
      ∑ l, g l • chainKet s t a b c d e f l) (l : Fin (chainLength d e f + 1)) :
    (g l ≠ 0 → l.val ≤ i.val + 4) ∧ (l.val = i.val + 4 → g l ≠ 0) := by
  have hl := l.isLt
  by_cases hi : i.val + 4 ≤ chainLength d e f
  · let k : Fin (chainLength d e f + 1) := ⟨i.val + 4, by omega⟩
    have hk : k.val = i.val + 4 := rfl
    have hx (j : Fin (chainLength d e f + 1)) :
        HasReverseTerm (d - j.val) (e - j.val) (f - j.val) (chainKet s t a b c d e f j) :=
      hasReverseTerm_ket _ _ _ _ _ _ _ _
    have hinj : Function.Injective fun j : Fin (chainLength d e f + 1) ↦
        (d - j.val) + (e - j.val) + (f - j.val) := by
      intro j r he
      have hj := j.isLt
      have hr := r.isLt
      unfold chainLength at hj hr
      dsimp only at he
      omega
    unfold chainLength at hi hl
    have he : HasReverseTerm (d - k.val) (e - k.val) (f - k.val)
        (∑ j, g j • chainKet s t a b c d e f j) := by
      rw [← hg, chainKet, show d - i.val = d - k.val + 4 by omega,
        show e - i.val = e - k.val + 4 by omega, show f - i.val = f - k.val + 4 by omega]
      exact seventhCasimir_ket_reverseTerm _ _ _ _ _ _ _ _
    refine ⟨fun hn ↦ ?_, fun h ↦ ?_⟩
    · have := HasReverseTerm.degree_le hx hinj he.mem l hn
      omega
    · rw [show l = k from Fin.ext h]
      exact HasReverseTerm.coeff_ne_zero hx hinj k he
  · omega

/-- If `C_T k_i = Σ_l g_l k_l`, then `g_l = 0` for `l < i - 4`, and `g_{i-4} ≠ 0` if `i ≥ 4`. -/
theorem casimir_column_left
    (hg : seventhCasimir (chainKet s t a b c d e f i) =
      ∑ l, g l • chainKet s t a b c d e f l) (l : Fin (chainLength d e f + 1)) :
    (g l ≠ 0 → i.val ≤ l.val + 4) ∧ (i.val = l.val + 4 → g l ≠ 0) := by
  by_cases hi : 4 ≤ i.val
  · let k : Fin (chainLength d e f + 1) := ⟨i.val - 4, by omega⟩
    have hk : i.val = k.val + 4 := by dsimp [k]; omega
    have hx (j : Fin (chainLength d e f + 1)) :
        HasReverseTerm (a + j.val) (b + j.val) (c + j.val)
          (swapSpecies (chainKet s t a b c d e f j)) := by
      rw [chainKet, swapSpecies_ket]
      exact hasReverseTerm_ket _ _ _ _ _ _ _ _
    have hinj : Function.Injective fun j : Fin (chainLength d e f + 1) ↦
        (a + j.val) + (b + j.val) + (c + j.val) := by
      intro j r he
      dsimp only at he
      omega
    have he : HasReverseTerm (a + k.val) (b + k.val) (c + k.val)
        (∑ j, g j • swapSpecies (chainKet s t a b c d e f j)) := by
      simp only [← map_smul, ← map_sum, ← hg, seventhCasimir, mul_apply_eq_comp,
        swapSpecies_tripleCreate, swapSpecies_tripleAnnihilate]
      apply HasReverseTerm.create
      apply HasReverseTerm.create
      apply HasReverseTerm.lower
      apply HasReverseTerm.lower
      convert hx i using 1 <;> omega
    refine ⟨fun hn ↦ ?_, fun h ↦ ?_⟩
    · have := HasReverseTerm.degree_le hx hinj he.mem l hn
      omega
    · rw [show l = k from Fin.ext (by omega)]
      exact HasReverseTerm.coeff_ne_zero hx hinj k he
  · omega

end LGT.SU3Vertex

end
