/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.CasimirMultiplicity

/-!
# Four starting kets suffice for the seventh Casimir

For `C_T` of arXiv:2407.19181v2, Eq. (67), take the first four available kets
of the chain and all successive powers of `C_T` until the dimension is reached.
This gives a block Krylov basis in every sector. In this basis there are only
four columns at most that require a calculation. All others are unit shifts.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

theorem HasReverseTerm.casimir {d e f : ℕ} {x : Fock}
    (h : HasReverseTerm (d + 4) (e + 4) (f + 4) x) :
    HasReverseTerm d e f (seventhCasimir x) := by
  simpa only [zero_smul, sub_zero] using h.casimir_sub 0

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

/-- The i-th vector of the block Krylov basis. -/
def casimirKrylov (s : Bool) (t a b c d e f i : ℕ) : Fock :=
  (seventhCasimir ^ (i / 4)) (chainKet s t a b c d e f (i % 4))

theorem casimirKrylov_add_four (s : Bool) (t a b c d e f i : ℕ) :
    casimirKrylov s t a b c d e f (i + 4) = seventhCasimir (casimirKrylov s t a b c d e f i) := by
  rw [casimirKrylov, casimirKrylov, show (i + 4) / 4 = i / 4 + 1 by omega,
    show (i + 4) % 4 = i % 4 by omega, pow_succ', mul_apply_eq_comp]

theorem casimirKrylov_mem_sector (s : Bool) (t a b c d e f : ℕ) {i : ℕ}
    (hi : i ≤ chainLength d e f) :
    casimirKrylov s t a b c d e f i ∈ sector (label (quanta a b c d e f) s t) :=
  Module.End.pow_apply_mem_of_forall_mem _ (fun _ hx ↦ seventhCasimir_mem_sector hx) _
    (chainKet_mem_sector _ _ _ _ _ _ _ _ ((Nat.mod_le _ _).trans hi))

theorem casimirKrylov_reverseTerm (s : Bool) (t a b c d e f : ℕ) {i : ℕ}
    (hi : i ≤ chainLength d e f) :
    HasReverseTerm (d - i) (e - i) (f - i) (casimirKrylov s t a b c d e f i) := by
  unfold chainLength at hi
  apply HasReverseTerm.pow
  rw [show d - i + 4 * (i / 4) = d - i % 4 by omega,
    show e - i + 4 * (i / 4) = e - i % 4 by omega,
    show f - i + 4 * (i / 4) = f - i % 4 by omega]
  exact hasReverseTerm_ket _ _ _ _ _ _ _ _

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

/-- **An exact four-vector Krylov construction in all sectors.** The shifts end
only at the last available ket in each of the four residue classes. -/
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
