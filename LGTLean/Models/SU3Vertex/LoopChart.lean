/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicAction

/-!
# A six-variable chart for harmonic vertex polynomials

Set the first species to the identity, so that the link variables
become literal coordinates. A harmonic polynomial of fixed triple
number, expressed in pairings, is determined by its restriction to
the six off-diagonal variables. This is the chart used below for the
operators in arXiv:2407.19181v2, Eq. (67).
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

/-- Set the first species to the identity and keep the pair matrix. -/
def coordinates : Fock →ₐ[ℂ] PairPoly :=
  aeval fun m ↦ if m.1 then X (m.2.2, m.2.1) else if m.2.1 = m.2.2 then 1 else 0

@[simp] theorem coordinates_pair (i j : Fin 3) :
    coordinates (pair false i j) = X (i, j) := by simp [coordinates, pair, ite_mul]

@[simp] theorem coordinates_triple : coordinates (triple false) = 1 := by
  simp [coordinates, triple_eq]

@[simp] theorem coordinates_pairFun (t : ℕ) (F : PairPoly) :
    coordinates (pairFun false t F) = F := by
  have he : coordinates.comp (pairEval false) = AlgHom.id ℂ PairPoly := by
    ext ⟨i, j⟩
    simp [pairEval]
  rw [pairFun_apply, map_mul, map_pow, coordinates_triple, one_pow, one_mul,
    ← AlgHom.comp_apply, he]
  rfl

/-- Suppress self-contractions. -/
def off : PairPoly →ₐ[ℂ] PairPoly := aeval fun m ↦ if m.1 = m.2 then 0 else X m

@[simp] theorem off_X (i j : Fin 3) :
    off (X (i, j)) = if i = j then 0 else X (i, j) := aeval_X _ _

/-- The coordinate ring homomorphism from oscillator polynomials. -/
def chart := off.comp coordinates

@[simp] theorem chart_pair (i j : Fin 3) :
    chart (pair false i j) = if i = j then 0 else X (i, j) := by simp [chart]

@[simp] theorem chart_triple : chart (triple false) = 1 := by simp [chart]

@[simp] theorem chart_pairFun (t : ℕ) (F : PairPoly) :
    chart (pairFun false t F) = off F := by simp [chart]

theorem chart_zero {p : Fock} (hp : p ∈ traceIdeal) : chart p = 0 := by
  change p ∈ RingHom.ker chart.toRingHom
  refine (Ideal.span_le.mpr ?_ : traceIdeal ≤ RingHom.ker chart.toRingHom) hp
  rintro _ ⟨i, rfl⟩
  exact (chart_pair i i).trans (ite_eq_left rfl)

theorem chart_ket (n : Fin 3 → Fin 3 → ℕ) (t : ℕ) :
    chart (ket n false t) = chart (ketProduct n false t) :=
  sub_eq_zero.mp (by rw [← map_sub]; exact chart_zero (ket_sub_mem _ _ _))

theorem d_off {i j : Fin 3} (h : i ≠ j) (p : PairPoly) :
    pderiv (i, j) (off p) = off (pderiv (i, j) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [off]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m ih =>
    have he : pderiv (i, j) (off (X m)) = off (pderiv (i, j) (X m)) := by
      obtain ⟨k, l⟩ := m
      by_cases hk : k = l
      · subst k
        have hn : (l, l) ≠ (i, j) := by grind
        simp [hn]
      · simp [hk, Pi.single_apply, apply_ite]
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, ih, he]

theorem eval_off {v : Fin 3 × Fin 3 → ℂ} (hv : ∀ x, v x = 0 ↔ x.1 = x.2)
    (F : PairPoly) : eval v (off F) = eval v F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [off]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m ih =>
    obtain ⟨i, j⟩ := m
    rw [map_mul, off_X, map_mul, map_mul, ih]
    split
    next h => rw [map_zero, eval_X, (hv _).mpr h]
    next => rfl

theorem sub_mem_of_chart_eq {p q : Fock} {t : ℕ} (hp : p ∈ pairFunctions false t)
    (hq : q ∈ pairFunctions false t) (he : chart p = chart q) : p - q ∈ traceIdeal := by
  obtain ⟨P, hP⟩ := mem_pairFunctions.mp (sub_mem hp hq)
  change pairFun false t P = p - q at hP
  rw [← hP]
  apply pairFun_mem_traceIdeal
  intro v hv
  rw [← eval_off hv, ← chart_pairFun t, hP, map_sub, he, sub_self, map_zero]

theorem chart_injective {p q : Fock} {t : ℕ} (hp : p ∈ pairFunctions false t)
    (hq : q ∈ pairFunctions false t) (hp' : p ∈ harmonic) (hq' : q ∈ harmonic)
    (he : chart p = chart q) : p = q :=
  eq_of_sub_mem hp' hq' (sub_mem_of_chart_eq hp hq he)

end LGT.SU3Vertex.LoopChart

end
