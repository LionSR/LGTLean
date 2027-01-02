/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.Turn

/-!
# Products of reroutings on an eigenvector of the link numbers

In the polynomial ring in nine variables `X_IJ`, `I, J : Fin 3`, the variable `X_IJ` stands for a
directed link `I → J` between two legs of a vertex. The operator `turn s i j k` removes the two
links of orientation `s` at the vertex `i` and adds the link between `j` and `k` that joins the same
end points; `contract j k` is `∂_jk ∂_kj`, and `cut s i j k` is the product of the derivatives in
the three links of orientation `s`.

The predicate `Powers s i j k x y F` says that `F` is an eigenvector, or zero, of the number
operators `X_m ∂_m` of the six directed links, with the eigenvalue `x l` on the link of orientation
`s` opposite the vertex `l` and `y l` on the reversed link. The orientation `false` is the circuit
`i → j → k → i`.

On such an eigenvector `F`, for distinct `i, j, k`, the products with one turn and a contraction,
and those of three turns of which exactly two have the orientation `s`, are scalar multiples of
`cut s i j k F`. This file computes the scalars, for example

  `contract j k (turn s i j k F) = (y i + 1) cut s i j k F`,
  `turn (!s) i j k (turn s j k i (turn s k i j F)) = (x i - 1) (y j + 1) (y k + 1) cut s i j k F`.

## Main results

* `LGT.SU3Vertex.LoopChart.Powers.contract_turn_eq`,
  `LGT.SU3Vertex.LoopChart.Powers.turn_contract_eq`: one turn and a contraction.
* `LGT.SU3Vertex.LoopChart.Powers.turn_first_eq`, `LGT.SU3Vertex.LoopChart.Powers.turn_second_eq`,
  `LGT.SU3Vertex.LoopChart.Powers.turn_third_eq`: three turns with mixed orientations.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable {s : Bool} {i j k : Fin 3} {x y : Fin 3 → ℂ} {F : PairPoly}

namespace Powers

variable (h : Powers s i j k x y F) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)

include h hij hik hjk

/-- A contraction of the edge `jk` after a turn at `i` gives `(y i + 1) cut s F`. -/
theorem contract_turn_eq :
    contract j k (turn s i j k F) =
      C (y i + 1) * cut s i j k F := by
  rw [contract_turn hjk]
  have g := h.after_cut hij hik hjk
  have hu := g.u
  unfold Counts at hu
  rw [hu, map_add, map_one, add_mul, one_mul]

/-- A turn at `i` after a contraction of the edge `jk` gives `y i cut s F`. -/
theorem turn_contract_eq :
    turn s i j k (contract j k F) =
      C (y i) * cut s i j k F := by
  rw [turn_contract]
  have g := h.after_cut hij hik hjk
  have hu := g.u
  unfold Counts at hu
  exact hu

/-- Three turns with the reverse orientation at `i` give `(x i - 1) (y j + 1) (y k + 1) cut s F`. -/
theorem turn_first_eq :
    turn (!s) i j k (turn s j k i (turn s k i j F)) =
      C ((x i - 1) * (y j + 1) * (y k + 1)) * cut s i j k F := by
  rw [turn_first hij hik]
  have g := h.after_cut hij hik hjk
  have ha := g.a
  have hv := g.v
  have hw := g.w
  simp only [Counts, Pi.sub_apply, Pi.one_apply] at ha hv hw
  simp only [number_add, number_C, ha, hv, hw]
  simp only [map_add, map_one, map_mul, map_sub]
  ring

/-- Three turns with the reverse orientation at `j` give `y i * x j * (y k + 1) cut s F`. -/
theorem turn_second_eq :
    turn s i j k (turn (!s) j k i (turn s k i j F)) =
      C (y i * x j * (y k + 1)) * cut s i j k F := by
  rw [turn_second hij hik hjk]
  have g := h.after_cut hij hik hjk
  have hb := g.b
  have hu := g.u
  have hw := g.w
  simp only [Counts, Pi.sub_apply, Pi.one_apply] at hb hu hw
  simp only [number_add, number_C, hb, hu, hw]
  simp only [map_add, map_one, map_mul, map_sub]
  ring

/-- Three turns with the reverse orientation at `k` give `y i * y j * (x k + 1) cut s F`. -/
theorem turn_third_eq :
    turn s i j k (turn s j k i (turn (!s) k i j F)) =
      C (y i * y j * (x k + 1)) * cut s i j k F := by
  rw [turn_third hij hik hjk]
  have g := h.after_cut hij hik hjk
  have hc := g.c
  have hu := g.u
  have hv := g.v
  simp only [Counts, Pi.sub_apply, Pi.one_apply] at hc hu hv
  simp only [number_add, number_C, hc, hu, hv]
  simp only [map_add, map_one, map_mul, map_sub]
  ring

end Powers

end LGT.SU3Vertex.LoopChart

end
