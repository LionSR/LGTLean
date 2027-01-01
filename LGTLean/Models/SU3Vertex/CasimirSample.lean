/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.NumeratorJet

/-!
# One scalar sample of the full seventh Casimir

An evaluation kills the trace ideal. Thus both the initial harmonic projection
and the final pair of determinants of creations can be eliminated. This step
passes from a degree estimate on the differential numerator to an equality
for the actual projected operator.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

theorem tripleAnnihilate_mem_traceIdeal (s : Bool) {p : Fock} (hp : p ∈ traceIdeal) :
    tripleAnnihilate s p ∈ traceIdeal := by
  simp only [tripleAnnihilate, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  exact sum_mem fun _ _ ↦ Submodule.smul_of_tower_mem _ _
    (annihilate_mem_traceIdeal _ _ _ (annihilate_mem_traceIdeal _ _ _
      (annihilate_mem_traceIdeal _ _ _ hp)))

theorem casimir_bareKet_sub_mem (s : Bool) (u : KetPowers) :
    seventhCasimir (ket (links u) s (u 6)) -
      triple true * (triple false * tripleAnnihilate false
        (tripleAnnihilate true (bareKet s u))) ∈ traceIdeal := by
  simp only [seventhCasimir, mul_apply_eq_comp]
  apply tripleCreate_sub_mem_of_sub_mem
  apply tripleCreate_sub_mem_of_sub_mem
  rw [← map_sub, ← map_sub]
  exact tripleAnnihilate_mem_traceIdeal _ (tripleAnnihilate_mem_traceIdeal _ (ket_sub_mem _ _ _))

theorem evalChain_seventhCasimir (s : Bool) (r : ℂ) {u : KetPowers}
    (hu : ∀ I, 0 < legSize u I) :
    (ketDenom u : ℂ) * evalChain s r (seventhCasimir (ket (links u) s (u 6))) =
      evalChain s r (triple true * (triple false * ketNumerator s u)) := by
  have he := evalChain_eq_zero_of_mem s r (casimir_bareKet_sub_mem s u)
  rw [map_sub, sub_eq_zero] at he
  rw [he, ketNumerator_eq s hu, mul_smul_comm, mul_smul_comm, map_smul, smul_eq_mul]

/-- **One universal polynomial of degree at most twelve per nonzero
rational sample.** It works for arbitrarily large exponents. -/
theorem exists_samplePolynomial (s : Bool) {r : ℚ} (hr : r ≠ 0) :
    ∃ P : KetPolynomial, P.totalDegree ≤ 12 ∧
      ∀ u : KetPowers, (∀ I, 0 < legSize u I) →
        (ketDenom u : ℂ) * evalChain s r (seventhCasimir (ket (links u) s (u 6))) =
          (r : ℂ) ^ u 0 * (atPowers u P : ℂ) := by
  have h := (jet_constant (triple_mem_ratPoly true) s r).mul
    ((jet_constant (triple_mem_ratPoly false) s r).mul (jet_ketNumerator s hr))
  obtain ⟨P, hd, hp⟩ := h.value
  refine ⟨P, hd, fun u hu ↦ ?_⟩
  rw [evalChain_seventhCasimir s r hu]
  simpa only [one_mul] using hp u

/-- The sample property, with no matrices in its specification. -/
def IsSample (s : Bool) (r : ℚ) (P : KetPolynomial) : Prop :=
  P.totalDegree ≤ 12 ∧ ∀ u : KetPowers, (∀ I, 0 < legSize u I) →
    (ketDenom u : ℂ) * evalChain s r (seventhCasimir (ket (links u) s (u 6))) =
      ((r ^ u 0 * atPowers u P : ℚ) : ℂ)

theorem exists_ratSample (s : Bool) {r : ℚ} (hr : r ≠ 0) :
    ∃ P, IsSample s r P := by
  obtain ⟨P, hd, hp⟩ := exists_samplePolynomial s hr
  refine ⟨P, hd, fun u hu ↦ ?_⟩
  rw [hp u hu, Rat.cast_mul, Rat.cast_pow]

end LGT.SU3Vertex

end
