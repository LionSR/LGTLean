/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicAction

/-!
# Number operators for the six directed links

In the polynomial ring in nine variables `X_IJ`, `I, J : Fin 3` (`PairPoly`), the variable `X_IJ`
with `I ≠ J` stands for a directed link from the leg `I` to the leg `J` of a trivalent vertex. The
number operator of a link `m` is `X_m ∂_m` (`number m`), and `Counts m z F` says that `F` is an
eigenvector with eigenvalue `z`. For a monomial `F` the eigenvalue is the exponent of `X_m`. The
case `F = 0` is not excluded, so that the rules below need no assumption that the exponents are
positive.

The six links between distinct legs `i, j, k` form two circuits. For an orientation `s`,
`arrow s i j` is the link `(i, j)` or `(j, i)`. The predicate `Powers s i j k x y F` says that `F`
is an eigenvector, or zero, of the number operators `X_m ∂_m` of the six directed links, with the
eigenvalue `x l` on the link of orientation `s` opposite the vertex `l` and `y l` on the reversed
link. The orientation `false` is the circuit `i → j → k → i`. For an orientation `s`, `loop s i j k`
is the product of the three link variables of the circuit and `cut s i j k` the product of the three
corresponding derivatives.

The main rule is that, for distinct `i, j, k`, `cut s i j k` lowers the three eigenvalues `x` by one
and keeps `y`.

## Main definitions

* `LGT.SU3Vertex.LoopChart.Counts`, `LGT.SU3Vertex.LoopChart.Powers`: eigenvectors of one and of all
  six number operators.
* `LGT.SU3Vertex.LoopChart.cut`, `LGT.SU3Vertex.LoopChart.loop`: the derivatives and the product
  along a circuit.

## Main results

* `LGT.SU3Vertex.LoopChart.Powers.after_cut`: the eigenvalues after removing a circuit.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

/-- The link `(i, j)` for `s = false`, and the reversed link `(j, i)` for `s = true`. -/
def arrow (s : Bool) (i j : Fin 3) := if s then (j, i) else (i, j)

/-- The number operator `X_m ∂_m` of the link `m`. -/
def number (m : Fin 3 × Fin 3) (F : PairPoly) := X m * pderiv m F

/-- The polynomial `F` is an eigenvector, or zero, of the number operator of the link `m` with the
eigenvalue `z`: `X_m ∂_m F = z F`. -/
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

/-- The derivative `∂_m` lowers the eigenvalue of the number operator of the link `m` by one. -/
theorem Counts.self (h : Counts m z F) : Counts m (z - 1) (pderiv m F) := by
  have hd := congrArg (pderiv m) h
  simp only [number, Derivation.leibniz, pderiv_C, pderiv_X_self, smul_eq_mul] at hd
  rw [Counts, number, map_sub, map_one]
  linear_combination hd

/-- The derivative `∂_n` of another link keeps the eigenvalue of the number operator of `m`. -/
theorem Counts.other (h : Counts m z F) (hmn : m ≠ n) : Counts m z (pderiv n F) := by
  have hd := congrArg (pderiv n) h
  simpa only [number, Derivation.leibniz, pderiv_C, pderiv_X_of_ne hmn, smul_eq_mul, add_zero,
    mul_zero, pderiv_comm n m, Counts] using hd

/-- A monomial is an eigenvector of each number operator, with its exponent as the eigenvalue. -/
theorem counts_monomial (m : Fin 3 × Fin 3) (e : Fin 3 × Fin 3 →₀ ℕ) :
    Counts m (e m) (monomial e 1) := by
  rw [Counts, number, X_mul_pderiv_monomial, nsmul_eq_mul, map_natCast]

/-- The polynomial `F` is a simultaneous eigenvector, or zero, of the number operators of the six
links between `i, j, k`. The eigenvalue is `x l` on the link of orientation `s` opposite the vertex
`l`, and `y l` on the reversed link. The circuit of orientation `false` is `i → j → k → i`. -/
structure Powers (s : Bool) (i j k : Fin 3) (x y : Fin 3 → ℂ) (F : PairPoly) : Prop where
  /-- The link between `j` and `k` of orientation `s` has the eigenvalue `x i`. -/
  a : Counts (arrow s j k) (x i) F
  /-- The link between `k` and `i` of orientation `s` has the eigenvalue `x j`. -/
  b : Counts (arrow s k i) (x j) F
  /-- The link between `i` and `j` of orientation `s` has the eigenvalue `x k`. -/
  c : Counts (arrow s i j) (x k) F
  /-- The link between `j` and `k` of the reverse orientation has the eigenvalue `y i`. -/
  u : Counts (arrow (!s) j k) (y i) F
  /-- The link between `k` and `i` of the reverse orientation has the eigenvalue `y j`. -/
  v : Counts (arrow (!s) k i) (y j) F
  /-- The link between `i` and `j` of the reverse orientation has the eigenvalue `y k`. -/
  w : Counts (arrow (!s) i j) (y k) F

variable {s : Bool} {i j k : Fin 3} {x y : Fin 3 → ℂ}

/-- The eigenvalue equations are invariant under cyclic permutations of `i, j, k`. -/
theorem Powers.rot (h : Powers s i j k x y F) : Powers s j k i x y F :=
  ⟨h.b, h.c, h.a, h.v, h.w, h.u⟩

/-- Reversing the orientation exchanges the eigenvalues `x` and `y`. -/
theorem Powers.flip (h : Powers s i j k x y F) : Powers (!s) i j k y x F := by
  refine ⟨h.u, h.v, h.w, ?_, ?_, ?_⟩ <;> rw [Bool.not_not]
  · exact h.a
  · exact h.b
  · exact h.c

/-- The product of the derivatives in the three links of orientation `s`, which removes a circuit.
-/
def cut (s : Bool) (i j k : Fin 3) (F : PairPoly) :=
  pderiv (arrow s j k) (pderiv (arrow s k i) (pderiv (arrow s i j) F))

/-- The product of the variables of the three links of orientation `s`: a complete circuit. -/
def loop (s : Bool) (i j k : Fin 3) : PairPoly :=
  X (arrow s j k) * X (arrow s k i) * X (arrow s i j)

theorem cut_rot (s : Bool) (i j k : Fin 3) (F : PairPoly) :
    cut s j k i F = cut s i j k F := by simp only [cut, pderiv_comm]

theorem loop_rot (s : Bool) (i j k : Fin 3) : loop s j k i = loop s i j k := by
  unfold loop
  ring

/-- Removing a circuit of orientation `s` through distinct `i, j, k` lowers the three eigenvalues
`x` by one and keeps `y`. -/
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
