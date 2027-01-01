/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.OddRotation
import LGTLean.Rep.SignDegree

/-!
# The first degree at which one loop carries a vector of SO(2m+1)

For the question in arXiv:1701.06941, §4.2, lines 1757–1768, this gives a local mechanism. A
polynomial in the defining entries of one holonomy can carry one vector index at its base
point if and only if the permitted degree is at least `m`. We work with real rotations
and complex wave functions. A reverse traversal gives a transposed entry and has the
same cost in degree.

The proof treats the representation at a single site. An energy comparison with the
vacuum of an interacting lattice also requires a variational argument.
-/

open Matrix Matrix.OddDeterminant

noncomputable section

namespace LGT.RepFunctions

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem exists_corrected_signs (hn : Odd (Fintype.card n)) :
    ∃ z : (n → Bool) → specialOrthogonalGroup n ℝ,
      ∀ w, specialOrthogonalHom n (z w) = diagonal (LoopSign.entry w) := by
  refine Classical.axiomOfChoice (r := fun (w : n → Bool) (x : specialOrthogonalGroup n ℝ) ↦
    specialOrthogonalHom n x = diagonal (LoopSign.entry w)) ?_
  intro w
  let b := fun i ↦ if w i then (-1 : ℝ) else 1
  let d := ∏ i, b i
  have hb (i : n) : b i * b i = 1 := by cases h : w i <;> simp [b, h]
  have hd : d * d = 1 := by simp [d, ← Finset.prod_mul_distrib, hb]
  have h : diagonal (fun i ↦ d * b i) ∈ specialOrthogonalGroup n ℝ := by
    refine mem_specialOrthogonal_iff_transpose.mpr ⟨?_, ?_⟩
    · rw [diagonal_transpose, diagonal_mul_diagonal]
      have h' (i : n) : d * b i * (d * b i) = 1 := by
        rw [mul_mul_mul_comm, hb, hd, one_mul]
      simp [h']
    · rw [det_diagonal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      obtain ⟨m, hm⟩ := hn
      change d ^ Fintype.card n * d = 1
      rw [hm, pow_succ, pow_mul, sq, hd, one_pow, one_mul, hd]
  refine ⟨⟨_, h⟩, ?_⟩
  ext i j
  simp [specialOrthogonalHom_apply, Matrix.diagonal_apply, d, b, LoopSign.entry, LoopSign.bit,
    apply_ite Complex.ofReal]

/-- The diagonal signs give the lower bound. -/
theorem card_le_of_hasLoopVector_specialOrthogonal (hn : Odd (Fintype.card n)) {r : ℕ}
    (h : HasLoopVector (specialOrthogonalHom n) r) :
    Fintype.card n ≤ r + r + 1 := by
  obtain ⟨z, hz⟩ := exists_corrected_signs hn
  exact LoopSign.card_le_of_hasLoopVector z hz h

/-- **Least degree of a vector charge carried by one loop in odd dimension.**
This is the single-loop question suggested by arXiv:1701.06941, §4.2, lines 1757–1768.
The degree is taken in the entries of the holonomy on the full group. -/
theorem hasLoopVector_specialOrthogonal_iff (hn : Odd (Fintype.card n)) (r : ℕ) :
    HasLoopVector (specialOrthogonalHom n) r ↔ Fintype.card n / 2 ≤ r := by
  refine ⟨fun hf ↦ ?_, fun hr ↦ ?_⟩
  · have := card_le_of_hasLoopVector_specialOrthogonal hn hf
    omega
  · obtain ⟨m, hm⟩ := hn
    have hc : Fintype.card (Positions m) = Fintype.card n := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
        Fintype.card_unit]
      omega
    let e := Fintype.equivOfCardEq hc
    refine hasLoopVector_of_detTensor e specialOrthogonalHom_mul_transpose (fun g ↦ ?_)
      (h := quarterTurn e) (i := e (.inl ())) ?_ (by omega)
    · have h := congrArg Complex.ofRealHom (mem_specialOrthogonal_iff_transpose.mp g.property).2
      rw [RingHom.map_det, map_one] at h
      exact h
    · intro he
      have h := vector_quarterTurn_pos e
      rw [he, Complex.zero_re] at h
      exact lt_irrefl _ h

end LGT.RepFunctions
