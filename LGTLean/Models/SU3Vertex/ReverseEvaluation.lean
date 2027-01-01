/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.LeadingTriple

/-!
# Detecting the order of a loop polynomial modulo traces

Set the three forward links to one, the reverse links to the same variable,
and all on-site traces to zero. Both determinants have constant coefficient one.
This detects the extreme term of the action of the seventh Casimir
(arXiv:2407.19181v2, Eq. (67)) on a naive ket of either sign.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- A polynomial family of configurations with zero traces. -/
def reverseEval : Fock →ₐ[ℂ] Polynomial ℂ :=
  aeval fun m ↦ if m.1 then
    if m.2.1 = m.2.2 then 0 else if m.2.1 + 1 = m.2.2 then Polynomial.X else 1
    else if m.2.1 = m.2.2 then 1 else 0

theorem reverseEval_pair (i j : Fin 3) :
    reverseEval (pair false i j) =
      if j = i then 0 else if j + 1 = i then Polynomial.X else 1 := by
  rw [pair, map_sum, Finset.sum_eq_single i]
  · simp [reverseEval]
  · intro j _ h
    simp [reverseEval, Ne.symm h]
  · simp

theorem reverseEval_link (i : Fin 3) : reverseEval (reverseLink i) = Polynomial.X := by
  rw [reverseLink, reverseEval_pair, ite_eq_right (by fin_cases i <;> decide), ite_eq_left rfl]

theorem reverseEval_triple (s : Bool) : (reverseEval (triple s)).eval 0 = 1 := by
  rw [triple_eq]
  cases s <;> norm_num [reverseEval, show (2 : Fin 3) + 1 = 0 by decide,
    show (1 : Fin 3) + 1 = 2 by decide]

theorem reverseEval_forwardCycle : reverseEval forwardCycle = 1 := by
  norm_num [forwardCycle, reverseEval_pair, show (2 : Fin 3) + 1 = 0 by decide,
    show (1 : Fin 3) + 1 = 2 by decide]

theorem reverseEval_dvd {p : Fock} {k : ℕ} (hp : p ∈ reverseDegree k) :
    Polynomial.X ^ k ∣ reverseEval p := by
  have h0 : traceIdeal ≤ RingHom.ker reverseEval.toRingHom := Ideal.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    change reverseEval (pair false i i) = 0
    rw [reverseEval_pair, ite_eq_left rfl])
  have h1 : Ideal.map reverseEval.toRingHom reverseIdeal ≤ Ideal.span {Polynomial.X} := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change reverseEval (reverseLink i) ∈ Ideal.span {Polynomial.X}
    rw [reverseEval_link]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hp
  have hzero : reverseEval x = 0 := h0 hx
  rw [map_add, hzero, zero_add, ← Ideal.mem_span_singleton,
    ← Ideal.span_singleton_pow]
  have hm := Ideal.mem_map_of_mem reverseEval.toRingHom hy
  rw [Ideal.map_pow] at hm
  exact (pow_le_pow_left' h1 k) hm

/-- The bound is sharp on a prescribed product if its remaining factor does not
vanish at the oriented cycle. -/
theorem revProduct_notMem (d e f : ℕ) {p : Fock} (hp : (reverseEval p).eval 0 ≠ 0) :
    revProduct d e f p ∉ reverseDegree (d + e + f + 1) := by
  intro h
  obtain ⟨q, he⟩ := reverseEval_dvd h
  simp only [revProduct, map_mul, map_pow, reverseEval_link, ← mul_assoc,
    ← pow_add] at he
  rw [pow_succ, mul_assoc] at he
  have he' := mul_left_cancel₀ (pow_ne_zero _ (Polynomial.X_ne_zero (R := ℂ))) he
  apply hp
  rw [he']
  simp

/-- Scaling by a nonzero coefficient does not affect membership in an ideal. -/
theorem smul_notMem_ideal {p : Fock} {I : Ideal Fock} (hp : p ∉ I) {z : ℂ} (hz : z ≠ 0) :
    z • p ∉ I := by
  intro h
  exact hp (by simpa [inv_smul_smul₀ hz] using Submodule.smul_of_tower_mem I z⁻¹ h)

end LGT.SU3Vertex

end
