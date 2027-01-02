/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.CasimirMultiplicity

/-!
# A basis of powers of the seventh Casimir operator on four kets

The naive ket `ket k s t` is the harmonic polynomial that agrees modulo `traceIdeal` with
`∏_{I ≠ J} N_IJ ^ k_IJ * T_s ^ t`. It has `k_IJ` directed links `I → J` and `t` unpaired
determinants of species `s`. The sector `sector w` is the span of the kets with `w (false, I)`
bosons `a` and `w (true, I)` bosons `b` on each leg `I`. The seventh Casimir operator of
arXiv:2407.19181v2, Eq. (67), is `C_T = (T_A T_B)† T_A T_B` (`seventhCasimir`).

Let `ψ_0, …, ψ_{n-1}` be the chain of the kets of a sector of dimension `n` (`chainKet`), in the
order of decreasing numbers of the links `N_10`, `N_21`, `N_02`. This file proves that the vectors

  `C_T ^ (i / 4) ψ_{i % 4}`, `0 ≤ i < n`,

form a basis of the sector, in every sector (`i / 4` is rounded down). In this basis `C_T` maps the
vector `i` to the vector `i + 4`, so that at most four columns of its matrix, the last ones, are not
unit vectors.

The proof uses the filtration by the number of the links `N_10`, `N_21`, `N_02`: `C_T` lowers the
three exponents of the lowest term of a vector by four (`HasReverseTerm`), so that the vector `i`
has the same lowest exponents as the ket `ψ_i`, and vectors with lowest terms of distinct orders are
independent.

## Main definitions

* `LGT.SU3Vertex.casimirKrylov`: the vectors above.

## Main results

* `LGT.SU3Vertex.linearIndependent_casimirKrylov`, `LGT.SU3Vertex.span_casimirKrylov`: they form a
  basis of the sector.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- The seventh Casimir operator lowers the three exponents of the lowest term by four, if they are
at least four. -/
theorem HasReverseTerm.casimir {d e f : ℕ} {x : Fock}
    (h : HasReverseTerm (d + 4) (e + 4) (f + 4) x) :
    HasReverseTerm d e f (seventhCasimir x) := by
  simpa only [zero_smul, sub_zero] using h.casimir_sub 0

/-- The power `m` of the seventh Casimir operator lowers the three exponents of the lowest term by
`4 m`. -/
theorem HasReverseTerm.pow {d e f : ℕ} {x : Fock} (m : ℕ)
    (h : HasReverseTerm (d + 4 * m) (e + 4 * m) (f + 4 * m) x) :
    HasReverseTerm d e f ((seventhCasimir ^ m) x) := by
  induction m generalizing d e f with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    apply HasReverseTerm.casimir
    apply ih
    simpa only [Nat.mul_succ, ← add_assoc, add_right_comm _ 4] using h

/-- The vector `C_T ^ (i / 4) ψ_{i % 4}`, with `ψ_j` the `j`-th ket of the chain that starts at the
link numbers `a, b, c, d, e, f`. -/
def casimirKrylov (s : Bool) (t a b c d e f i : ℕ) : Fock :=
  (seventhCasimir ^ (i / 4)) (chainKet s t a b c d e f (i % 4))

/-- The seventh Casimir operator maps the vector with index `i` to the one with index `i + 4`. -/
theorem casimirKrylov_add_four (s : Bool) (t a b c d e f i : ℕ) :
    casimirKrylov s t a b c d e f (i + 4) = seventhCasimir (casimirKrylov s t a b c d e f i) := by
  rw [casimirKrylov, casimirKrylov, show (i + 4) / 4 = i / 4 + 1 by omega,
    show (i + 4) % 4 = i % 4 by omega, pow_succ', mul_apply_eq_comp]

/-- The vectors with index at most `min(d, e, f)` lie in the sector. -/
theorem casimirKrylov_mem_sector (s : Bool) (t a b c d e f : ℕ) {i : ℕ}
    (hi : i ≤ chainLength d e f) :
    casimirKrylov s t a b c d e f i ∈ sector (label (quanta a b c d e f) s t) :=
  Module.End.pow_apply_mem_of_forall_mem _ (fun _ hx ↦ seventhCasimir_mem_sector hx) _
    (chainKet_mem_sector _ _ _ _ _ _ _ _ ((Nat.mod_le _ _).trans hi))

/-- The vector with index `i` has the same exponents in its lowest term as the `i`-th ket of the
chain. -/
theorem casimirKrylov_reverseTerm (s : Bool) (t a b c d e f : ℕ) {i : ℕ}
    (hi : i ≤ chainLength d e f) :
    HasReverseTerm (d - i) (e - i) (f - i) (casimirKrylov s t a b c d e f i) := by
  unfold chainLength at hi
  apply HasReverseTerm.pow
  rw [show d - i + 4 * (i / 4) = d - i % 4 by omega,
    show e - i + 4 * (i / 4) = e - i % 4 by omega,
    show f - i + 4 * (i / 4) = f - i % 4 by omega]
  exact hasReverseTerm_ket _ _ _ _ _ _ _ _

/-- The vectors `C_T ^ (i / 4) ψ_{i % 4}`, `0 ≤ i ≤ min(d, e, f)`, are linearly independent. -/
theorem linearIndependent_casimirKrylov (s : Bool) (t a b c d e f : ℕ) :
    LinearIndependent ℂ (fun i : Fin (chainLength d e f + 1) ↦
      casimirKrylov s t a b c d e f i) := by
  refine HasReverseTerm.independent
    (fun i ↦ casimirKrylov_reverseTerm s t a b c d e f (Nat.le_of_lt_succ i.isLt)) ?_
  intro i j hij
  have hj := j.isLt
  unfold chainLength at hj
  dsimp only
  omega

/-- **The vectors `C_T ^ (i / 4) ψ_{i % 4}` span the sector**, for `0 ≤ i ≤ min(d, e, f)` and
`a * b * c = 0`, which says that the chain starts at its first ket. -/
theorem span_casimirKrylov (s : Bool) (t : ℕ) {a b c : ℕ} (d e f : ℕ) (h0 : a * b * c = 0) :
    Submodule.span ℂ (Set.range fun i : Fin (chainLength d e f + 1) ↦
      casimirKrylov s t a b c d e f i) = sector (label (quanta a b c d e f) s t) := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact casimirKrylov_mem_sector _ _ _ _ _ _ _ _ (Nat.le_of_lt_succ i.isLt)
  · rw [finrank_span_eq_card (linearIndependent_casimirKrylov _ _ _ _ _ _ _ _),
      Fintype.card_fin, finrank_sector s t d e f h0]
    rfl

end LGT.SU3Vertex

end
