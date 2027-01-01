/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.Turn

/-!
# Mixed and parallel contributions to a triple

Reading off the three Euler operators after a single circuit gives
the coefficients as products of three shifted counts.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

variable {s : Bool} {i j k : Fin 3} {x y : Fin 3 → ℂ} {F : PairPoly}

namespace Powers

variable (h : Powers s i j k x y F) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)

include h hij hik hjk

theorem contract_turn_eq :
    contract j k (turn s i j k F) =
      C (y i + 1) * cut s i j k F := by
  rw [contract_turn hjk]
  have g := h.after_cut hij hik hjk
  have hu := g.u
  unfold Counts at hu
  rw [hu, map_add, map_one, add_mul, one_mul]

theorem turn_contract_eq :
    turn s i j k (contract j k F) =
      C (y i) * cut s i j k F := by
  rw [turn_contract]
  have g := h.after_cut hij hik hjk
  have hu := g.u
  unfold Counts at hu
  exact hu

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
