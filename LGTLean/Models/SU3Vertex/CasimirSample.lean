/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.NumeratorJet

/-!
# Values of the seventh Casimir operator at a point are polynomials in the exponents

## Setting

The naive ket `ket (links u) s (u 6)` of the trivalent `SU(3)` vertex is the harmonic projection of
the product `m(u)` of powers of the pairings `N_{01}, N_{12}, N_{20}, N_{10}, N_{21}, N_{02}` and
of the determinant of species `s`, with the exponents `u : Fin 7 → ℕ`. Let
`C_T = (T_A T_B)† T_A T_B` be the seventh Casimir operator and `ℓ_I(u)` (`legSize u I`) the number
of bosons on leg `I`. Let `E = evalChain s r` be the evaluation at the point at which the bosons of
species `s` form the identity matrix, `N_{01} = r`, the other pairings of different legs are one,
and the traces `N_{II}` vanish.

## Main result

`LGT.SU3Vertex.exists_samplePolynomial`: for every rational `r ≠ 0` there is one polynomial `P` in
seven variables with rational coefficients and total degree at most `12` such that

    ∏_I ℓ_I(u) (ℓ_I(u) + 1) · E (C_T ket(u)) = r^{u₀} P(u)

for all exponents `u` with `ℓ_I(u) > 0` for `I = 0, 1, 2`.

Harmonic projection changes a polynomial by an element of the ideal of the traces, on which `E`
vanishes. So both the projection in the ket and those in the two creators can be omitted, and the
left-hand side is the value of a product of two determinants and `ketNumerator s u`, whose degree
in `u` is bounded in `NumeratorJet.lean`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- The determinants of annihilators map the ideal of the traces into itself. -/
theorem tripleAnnihilate_mem_traceIdeal (s : Bool) {p : Fock} (hp : p ∈ traceIdeal) :
    tripleAnnihilate s p ∈ traceIdeal := by
  simp only [tripleAnnihilate, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  exact sum_mem fun _ _ ↦ Submodule.smul_of_tower_mem _ _
    (annihilate_mem_traceIdeal _ _ _ (annihilate_mem_traceIdeal _ _ _
      (annihilate_mem_traceIdeal _ _ _ hp)))

/-- `C_T ket(u)` and `T_B T_A · (T_A T_B m(u))`, with the determinants as factors and as
annihilators respectively, differ by an element of the ideal of the traces. -/
theorem casimir_bareKet_sub_mem (s : Bool) (u : KetPowers) :
    seventhCasimir (ket (links u) s (u 6)) -
      triple true * (triple false * tripleAnnihilate false
        (tripleAnnihilate true (bareKet s u))) ∈ traceIdeal := by
  simp only [seventhCasimir, mul_apply_eq_comp]
  apply tripleCreate_sub_mem_of_sub_mem
  apply tripleCreate_sub_mem_of_sub_mem
  rw [← map_sub, ← map_sub]
  exact tripleAnnihilate_mem_traceIdeal _ (tripleAnnihilate_mem_traceIdeal _ (ket_sub_mem _ _ _))

/-- `∏_I ℓ_I(u) (ℓ_I(u) + 1) · E (C_T ket(u))` is the value at the point of the product of the two
determinants and `ketNumerator s u`, if all `ℓ_I(u) > 0`. -/
theorem evalChain_seventhCasimir (s : Bool) (r : ℂ) {u : KetPowers}
    (hu : ∀ I, 0 < legSize u I) :
    (ketDenom u : ℂ) * evalChain s r (seventhCasimir (ket (links u) s (u 6))) =
      evalChain s r (triple true * (triple false * ketNumerator s u)) := by
  have he := evalChain_eq_zero_of_mem s r (casimir_bareKet_sub_mem s u)
  rw [map_sub, sub_eq_zero] at he
  rw [he, ketNumerator_eq s hu, mul_smul_comm, mul_smul_comm, map_smul, smul_eq_mul]

/-- **Polynomial dependence on the exponents.** For rational `r ≠ 0` there is one polynomial `P`
with rational coefficients of total degree at most twelve with
`∏_I ℓ_I(u) (ℓ_I(u) + 1) · E (C_T ket(u)) = r^{u₀} P(u)` for all `u` with `ℓ_I(u) > 0`. -/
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

/-- The polynomial `P` has total degree at most twelve, and
`∏_I ℓ_I(u) (ℓ_I(u) + 1) · E (C_T ket(u)) = r^{u₀} P(u)` for all `u` with `ℓ_I(u) > 0`, where `E`
is the evaluation at the point with parameter `r`. -/
def IsSample (s : Bool) (r : ℚ) (P : KetPolynomial) : Prop :=
  P.totalDegree ≤ 12 ∧ ∀ u : KetPowers, (∀ I, 0 < legSize u I) →
    (ketDenom u : ℂ) * evalChain s r (seventhCasimir (ket (links u) s (u 6))) =
      ((r ^ u 0 * atPowers u P : ℚ) : ℂ)

/-- For every rational `r ≠ 0` a polynomial with the property `IsSample` exists. -/
theorem exists_ratSample (s : Bool) {r : ℚ} (hr : r ≠ 0) :
    ∃ P, IsSample s r P := by
  obtain ⟨P, hd, hp⟩ := exists_samplePolynomial s hr
  refine ⟨P, hd, fun u hu ↦ ?_⟩
  rw [hp u hu, Rat.cast_mul, Rat.cast_pow]

end LGT.SU3Vertex

end
