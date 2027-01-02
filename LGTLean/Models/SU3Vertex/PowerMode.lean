/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicAction

/-!
# Number operators for the six directed links

The same equations hold for an absent link. In particular, after a
derivative has killed a monomial there is no need for a special convention
on negative powers.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

/-- Oriented edge, with `true` for the reverse orientation. -/
def arrow (s : Bool) (i j : Fin 3) := if s then (j, i) else (i, j)

/-- Euler operator on a single link. -/
def number (m : Fin 3 × Fin 3) (F : PairPoly) := X m * pderiv m F

def Counts (m : Fin 3 × Fin 3) (z : ℂ) (F : PairPoly) := number m F = C z * F

variable {m n : Fin 3 × Fin 3} {z : ℂ} {F G : PairPoly}

theorem number_C (m : Fin 3 × Fin 3) (z : ℂ) (F : PairPoly) :
    number m (C z * F) = C z * number m F := by
  simp only [number, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero]
  exact mul_left_comm _ _ _

theorem number_add (m : Fin 3 × Fin 3) (F G : PairPoly) :
    number m (F + G) = number m F + number m G := by
  rw [number, map_add, mul_add]
  rfl

theorem Counts.self (h : Counts m z F) : Counts m (z - 1) (pderiv m F) := by
  have hd := congrArg (pderiv m) h
  simp only [number, Derivation.leibniz, pderiv_C, pderiv_X_self, smul_eq_mul] at hd
  rw [Counts, number, map_sub, map_one]
  linear_combination hd

theorem Counts.other (h : Counts m z F) (hmn : m ≠ n) : Counts m z (pderiv n F) := by
  have hd := congrArg (pderiv n) h
  simpa only [number, Derivation.leibniz, pderiv_C, pderiv_X_of_ne hmn, smul_eq_mul, add_zero,
    mul_zero, pderiv_comm n m, Counts] using hd

theorem counts_monomial (m : Fin 3 × Fin 3) (e : Fin 3 × Fin 3 →₀ ℕ) :
    Counts m (e m) (monomial e 1) := by
  rw [Counts, number, X_mul_pderiv_monomial, nsmul_eq_mul, map_natCast]

/-- Simultaneous number eigenvector, indexed by the vertices opposite
each edge, in a chosen cyclic order `i,j,k`. -/
structure Powers (s : Bool) (i j k : Fin 3) (x y : Fin 3 → ℂ) (F : PairPoly) : Prop where
  a : Counts (arrow s j k) (x i) F
  b : Counts (arrow s k i) (x j) F
  c : Counts (arrow s i j) (x k) F
  u : Counts (arrow (!s) j k) (y i) F
  v : Counts (arrow (!s) k i) (y j) F
  w : Counts (arrow (!s) i j) (y k) F

variable {s : Bool} {i j k : Fin 3} {x y : Fin 3 → ℂ}

theorem Powers.rot (h : Powers s i j k x y F) : Powers s j k i x y F :=
  ⟨h.b, h.c, h.a, h.v, h.w, h.u⟩

theorem Powers.flip (h : Powers s i j k x y F) : Powers (!s) i j k y x F := by
  refine ⟨h.u, h.v, h.w, ?_, ?_, ?_⟩ <;> rw [Bool.not_not]
  · exact h.a
  · exact h.b
  · exact h.c

/-- Remove the three links in one orientation. -/
def cut (s : Bool) (i j k : Fin 3) (F : PairPoly) :=
  pderiv (arrow s j k) (pderiv (arrow s k i) (pderiv (arrow s i j) F))

/-- The product that creates a full cycle. -/
def loop (s : Bool) (i j k : Fin 3) : PairPoly :=
  X (arrow s j k) * X (arrow s k i) * X (arrow s i j)

theorem cut_rot (s : Bool) (i j k : Fin 3) (F : PairPoly) :
    cut s j k i F = cut s i j k F := by simp only [cut, pderiv_comm]

theorem loop_rot (s : Bool) (i j k : Fin 3) : loop s j k i = loop s i j k := by
  unfold loop
  ring

theorem Powers.after_cut (h : Powers s i j k x y F) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Powers s i j k (x - 1) y (cut s i j k F) := by
  have ne (m n p q : Fin 3) (hn : (m, p) ≠ (n, q)) : arrow s m p ≠ arrow s n q := by
    cases s <;> simpa [arrow, and_comm] using hn
  have hab := ne j k k i (by simp [hjk])
  have hac := ne j i k j (by simp [hij.symm])
  have hbc := ne k i i j (by simp [hik.symm])
  refine ⟨((h.a.other hac).other hab).self, ((h.b.other hbc).self).other hab.symm,
    (h.c.self.other hbc.symm).other hac.symm, ?_, ?_, ?_⟩
  · apply ((h.u.other ?_).other ?_).other <;> cases s <;>
      simp [arrow, hjk, hjk.symm, hij.symm, hik.symm]
  · apply ((h.v.other ?_).other ?_).other <;> cases s <;>
      simp [arrow, hjk.symm, hij, hik, hik.symm]
  · apply ((h.w.other ?_).other ?_).other <;> cases s <;>
      simp [arrow, hjk, hij, hij.symm, hik]

end LGT.SU3Vertex.LoopChart

end
