/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.KetNumbers

/-!
# Polynomial dependence on all seven ket powers

We keep a common exponential factor outside a polynomial of bounded total
degree. All polynomial coefficients live in ℚ, even for complex evaluations
of the Fock polynomials.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

/-- A rational polynomial in the seven exponents. -/
abbrev KetPolynomial := MvPolynomial (Fin 7) ℚ

/-- Evaluation of a label polynomial. -/
def atPowers (u : KetPowers) : KetPolynomial →+* ℚ := eval fun i ↦ (u i : ℚ)

/-- The dependence on the powers, after extracting a fixed factor, is given
by one polynomial over ℚ of bounded total degree. -/
def HasParam (v : KetPowers → ℂ) (d : ℕ) (x : KetPowers → ℂ) : Prop :=
  ∃ P : KetPolynomial, P.totalDegree ≤ d ∧ ∀ u, x u = v u * (atPowers u P : ℂ)

namespace HasParam

variable {v w x y : KetPowers → ℂ} {d e : ℕ}

theorem mono (h : HasParam v d x) (hle : d ≤ e) : HasParam v e x := by
  obtain ⟨p, hp, he⟩ := h
  exact ⟨p, hp.trans hle, he⟩

theorem const (v : KetPowers → ℂ) (c : ℚ) : HasParam v 0 (fun u ↦ v u * (c : ℂ)) :=
  ⟨C c, (totalDegree_C c).le, fun u ↦ by simp [atPowers]⟩

theorem constant (c : ℚ) : HasParam (fun _ ↦ 1) 0 (fun _ ↦ (c : ℂ)) := by
  simpa using const (fun _ ↦ 1) c

theorem variableParam (i : Fin 7) : HasParam (fun _ ↦ 1) 1 (fun u ↦ (u i : ℂ)) :=
  ⟨X i, (totalDegree_X i).le, fun u ↦ by simp [atPowers]⟩

theorem add (hx : HasParam v d x) (hy : HasParam v d y) :
    HasParam v d (fun u ↦ x u + y u) := by
  obtain ⟨p, hp, he⟩ := hx
  obtain ⟨q, hq, hf⟩ := hy
  refine ⟨p + q, (totalDegree_add _ _).trans (max_le hp hq), fun u ↦ ?_⟩
  rw [map_add, Rat.cast_add, mul_add, ← he, ← hf]

theorem mul (hx : HasParam v d x) (hy : HasParam w e y) :
    HasParam (fun u ↦ v u * w u) (d + e) (fun u ↦ x u * y u) := by
  obtain ⟨p, hp, he⟩ := hx
  obtain ⟨q, hq, hf⟩ := hy
  refine ⟨p * q, (totalDegree_mul _ _).trans (Nat.add_le_add hp hq), fun u ↦ ?_⟩
  dsimp only
  rw [map_mul, Rat.cast_mul, he, hf, mul_mul_mul_comm]

theorem scale (hx : HasParam v d x) (a : ℚ) :
    HasParam v d (fun u ↦ (a : ℂ) * x u) := by
  simpa only [one_mul, zero_add] using (constant a).mul hx

theorem sub (hx : HasParam v d x) (hy : HasParam v d y) :
    HasParam v d (fun u ↦ x u - y u) := by
  simpa [sub_eq_add_neg] using hx.add (hy.scale (-1))

theorem sum {ι : Type*} (S : Finset ι) {f : ι → KetPowers → ℂ}
    (h : ∀ i, HasParam v d (f i)) : HasParam v d (fun u ↦ ∑ i ∈ S, f i u) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using (const v 0).mono (Nat.zero_le d)
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem leg (I : Fin 3) : HasParam (fun _ ↦ 1) 1 (fun u ↦ (legSize u I : ℂ)) := by
  have h (i j k l : Fin 7) : HasParam (fun _ ↦ 1) 1
      (fun u ↦ ((u i + u j + u k + u l + u 6 : ℕ) : ℂ)) := by
    simp only [Nat.cast_add]
    exact ((((variableParam i).add (variableParam j)).add (variableParam k)).add
      (variableParam l)).add (variableParam 6)
  fin_cases I
  · exact h 0 2 3 5
  · exact h 0 1 3 4
  · exact h 1 2 4 5

theorem leg_succ (I : Fin 3) :
    HasParam (fun _ ↦ 1) 1 (fun u ↦ (legSize u I : ℂ) + 1) := by
  simpa using (leg I).add ((constant 1).mono (by decide : 0 ≤ 1))

end HasParam

end LGT.SU3Vertex

end
