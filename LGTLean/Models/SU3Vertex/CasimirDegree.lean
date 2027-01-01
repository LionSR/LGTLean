/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.ReverseEvaluation

/-!
# Sharp bandwidth for the seventh Casimir

The operator `C_T` of arXiv:2407.19181v2, Eq. (67), lowers total reverse degree
by at most twelve. On any ket with four available reverse cycles, it lowers
the degree by *exactly* twelve, with no cancellation even after quotienting by
traces. Since one step of the sector chain removes three reverse links, this
detects an outer diagonal four steps away in every dimension.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- A leading product with nonzero coefficient and common denominators.
The three exponents are recorded separately to iterate the lowering rule. -/
def HasReverseTerm (d e f : ℕ) (x : Fock) : Prop :=
  ∃ (a : ℂ) (p : Fock), a ≠ 0 ∧ CommonScale (fun _ : Equiv.Perm (Fin 3) ↦ p) ∧
    (reverseEval p).eval 0 ≠ 0 ∧ x - a • revProduct d e f p ∈ reverseDegree (d + e + f + 1)

variable {d e f : ℕ} {x : Fock}

theorem HasReverseTerm.mem (h : HasReverseTerm d e f x) : x ∈ reverseDegree (d + e + f) := by
  obtain ⟨a, p, -, -, -, hp⟩ := h
  rw [← sub_add_cancel x (a • revProduct d e f p)]
  exact add_mem (reverseDegree_anti (Nat.le_succ _) hp)
    (Submodule.smul_of_tower_mem _ _ (reverseIdeal_pow_le _ (revProduct_mem d e f p)))

theorem HasReverseTerm.notMem (h : HasReverseTerm d e f x) :
    x ∉ reverseDegree (d + e + f + 1) := by
  obtain ⟨a, p, ha, -, h0, hp⟩ := h
  intro hx
  exact smul_notMem_ideal (revProduct_notMem d e f h0) ha
    (by simpa only [sub_sub_cancel] using sub_mem hx hp)

/-- Each determinant of annihilations consumes precisely two reverse cycles,
provided two are available. -/
theorem HasReverseTerm.lower (h : HasReverseTerm (d + 2) (e + 2) (f + 2) x) (s : Bool) :
    HasReverseTerm d e f (tripleAnnihilate s x) := by
  obtain ⟨a, p, ha, hs, h0, hp⟩ := h
  obtain ⟨b, hb, he⟩ := tripleAnnihilate_lead s d e f p hs
  refine ⟨a * b, _, mul_ne_zero ha hb, hs.cycle_mul.triple_mul (!s), ?_, ?_⟩
  · simpa only [map_mul, reverseEval_forwardCycle, one_mul, Polynomial.eval_mul,
      reverseEval_triple] using h0
  · rw [show d + 2 + (e + 2) + (f + 2) + 1 = d + e + f + 1 + 6 by omega] at hp
    have ht := tripleAnnihilate_mem_reverseDegree s hp
    rw [map_sub, map_smul] at ht
    have hm := add_mem ht (Submodule.smul_of_tower_mem _ a he)
    rwa [smul_sub, sub_add_sub_cancel, smul_smul] at hm

theorem HasReverseTerm.create (h : HasReverseTerm d e f x) (s : Bool) :
    HasReverseTerm d e f (tripleCreate s x) := by
  obtain ⟨a, p, ha, hs, h0, hp⟩ := h
  refine ⟨a, _, ha, hs.triple_mul s, ?_, ?_⟩
  · simpa only [map_mul, Polynomial.eval_mul, reverseEval_triple, one_mul] using h0
  · have ht := add_mem (traceIdeal_le_reverseDegree (d + e + f + 1) (tripleCreate_sub_mem s x))
      (Ideal.mul_mem_left _ (triple s) hp)
    have hx : triple s * revProduct d e f p = revProduct d e f (triple s * p) := by
      unfold revProduct
      ac_rfl
    rwa [mul_sub, sub_add_sub_cancel, mul_smul_comm, hx] at ht

/-- A naive ket has exactly the reverse degree of its defining monomial. -/
theorem hasReverseTerm_ket (s : Bool) (t a b c d e f : ℕ) :
    HasReverseTerm d e f (ket (quanta a b c d e f) s t) := by
  have hs := (((CommonScale.one (α := Equiv.Perm (Fin 3))).triple_pow_mul s t).pair_pow_mul
    2 0 c).pair_pow_mul 1 2 b
  refine ⟨1, _, one_ne_zero, hs.pair_pow_mul 0 1 a, ?_, ?_⟩
  · have hf (i : Fin 3) : reverseEval (pair false i (i + 1)) = 1 := by
      rw [reverseEval_pair, ite_eq_right (by fin_cases i <;> decide),
        ite_eq_right (by fin_cases i <;> decide)]
    have h1 : reverseEval (pair false 0 1) = 1 := hf 0
    have h2 : reverseEval (pair false 1 2) = 1 := hf 1
    have h3 : reverseEval (pair false 2 0) = 1 := hf 2
    simp [h1, h2, h3, reverseEval_triple]
  · rw [one_smul]
    apply traceIdeal_le_reverseDegree
    have he : ketProduct (quanta a b c d e f) s t =
        revProduct d e f (pair false 0 1 ^ a * (pair false 1 2 ^ b *
          (pair false 2 0 ^ c * (triple s ^ t * 1)))) := by
      change pair false 0 1 ^ a * (pair false 1 2 ^ b * (pair false 2 0 ^ c *
        revProduct d e f (triple s ^ t * 1))) = _
      unfold revProduct
      ac_rfl
    rw [← he]
    exact ket_sub_mem _ _ _

/-- **The exact extreme term of the seventh Casimir.** Four complete reverse cycles
suffice, irrespective of the remaining labels or the dimension of the sector. -/
theorem seventhCasimir_ket_reverseTerm (s : Bool) (t a b c d e f : ℕ) :
    HasReverseTerm d e f
      (seventhCasimir (ket (quanta a b c (d + 4) (e + 4) (f + 4)) s t)) := by
  simp only [seventhCasimir, mul_apply_eq_comp]
  apply HasReverseTerm.create
  apply HasReverseTerm.create
  apply HasReverseTerm.lower
  apply HasReverseTerm.lower
  exact hasReverseTerm_ket s t a b c (d + 4) (e + 4) (f + 4)

end LGT.SU3Vertex

end
