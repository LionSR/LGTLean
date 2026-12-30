/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.CasimirMultiplicity
import LGTLean.Models.SU3Vertex.SwapSpecies

/-!
# Exact nine-diagonal structure of the seventh Casimir

In the original nonorthogonal ket basis, the fourth diagonals on both sides
are everywhere nonzero, and everything farther away vanishes. To treat the
two extremes with a single filtration we exchange the two species. The order
of annihilation after the exchange is immaterial for the leading term.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

variable {s : Bool} {t a b c d e f : ℕ}
  {i : Fin (chainLength d e f + 1)} {g : Fin (chainLength d e f + 1) → ℂ}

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
