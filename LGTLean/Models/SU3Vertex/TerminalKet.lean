/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.BorderFactors

/-!
# Annihilation of the last signed ket of a chain

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. Together with the length `n` and the excess `t` it describes a sector of the trivalent
`SU(3)` vertex (a space with fixed irreducible representations on the three legs) of dimension
`n + 1`. A basis consists of the naive kets `k_j = Q.state n t j`, `0 ≤ j ≤ n`: the links
`12, 20, 01` between the legs `0, 1, 2` carry `x_i + j` quanta, the links `21, 02, 10` carry
`y_i + n - j` quanta (`i = 0, 1, 2`), and the determinant creator `T_A†` occurs `t` times. So `j`
counts the closed circuits in one orientation and `n - j` those in the other. The signed kets are
`e_j = (-1)^j k_j`. The Boolean `s` selects the species with the excess: for `s = true` the map
`exchange s` interchanges the bosons `A` and `B`, and the sector has the excess in `T_B†`.

`Q.synth n t v = Σ_j v_j e_j` is the state with coordinates `v` in the signed kets, and
`V(X) = X₀ X₁ X₂`. On the chain with `n + 2` kets the last signed ket is `e_{n+1}` (`Q.tip n t`);
its links `21, 02, 10` carry the quanta `y` only, and one of these is zero.

## Main result

With `X = x + n`, the signed kets `e'_i` of the chain with `n + 1` kets and excess `t + 1`, the
number `H = Q.scale true n t` that clears denominators, and `q = edgeNear X y t`,

    H · T_B e_{n+1} = -V(X + 1) (q e'_n + V(X) e'_{n-1}).

The two coefficients are the nonzero entries of `Q.edgeColumn n t`. For `n = 0` the second one
vanishes, since an entry of `x` is zero, so the formula holds without an exception. It is the last
column of the matrix of `T_B`; the others follow in `SingleAnnihilation.lean`.

* `LGT.SU3Vertex.LoopChart.LoopChain.tip_edge`: the formula.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- The vector `terminal n p q = (0, …, 0, q, p)` of length `n + 1` represents the state
`p e_n + q e_{n-1}`, provided that `q = 0` if `n = 0`. -/
theorem synth_terminal (p q : ℂ) (h : n < 1 → q = 0) :
    Q.synth n t (terminal n p q) =
      p • alt ℂ (Q.state n t) n + q • alt ℂ (Q.state n t) (n - 1) := by
  let v := alt ℂ (Q.state n t)
  have h₀ := sum_left v (Fin.last n) 0 p (by omega)
  have h₁ := sum_left v (Fin.last n) 1 q h
  simp only [Fin.val_last, Nat.add_zero, Nat.sub_zero] at h₀ h₁
  rw [synth_apply, ← h₀, ← h₁, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← add_smul]
  congr 1
  unfold terminal
  split_ifs <;> first | omega | simp

/-- The last signed ket `(-1)^{n+1} k_{n+1}` of the chain with `n + 2` kets, with the excess on the
species `A`. -/
def tip := alt ℂ (Q.state (n + 1) t) (n + 1)

/-- The last signed ket, after the exchange of species for `s = true`, lies in the sector of the
chain. -/
theorem tip_mem : exchange s (Q.tip n t) ∈ sector (Q.weight (n + 1) t s) := by
  rw [tip, alt, map_smul]
  exact Submodule.smul_mem _ _ (Q.exchange_mem s (n + 1) t le_rfl)

/-- **Annihilation of the last signed ket.** `H T_B e_{n+1} = Σ_i c_i e'_i`, where `c` is
`Q.edgeColumn n t`, the `e'_i` are the signed kets of the chain with `n + 1` kets and excess
`t + 1`, and `H = Q.scale true n t`. -/
theorem tip_edge : Q.synth n (t + 1) (Q.edgeColumn n t) =
    (Q.scale true n t : ℂ) • tripleAnnihilate true (Q.tip n t) := by
  let x := rise Q.x n
  let u := (volume (counts (x + 1)) : ℂ)
  have hq (h : n < 1) : (volume (counts x) : ℂ) = 0 := by
    obtain ⟨i, hi⟩ := Q.hx
    exact volume_zero x (show x i = 0 by simp [x, show n = 0 by omega, hi])
  have h₁ : (-(u * volume (counts x))) • alt ℂ (Q.state n (t + 1)) (n - 1) =
      (-1 : ℂ) ^ n • u • (volume (counts x) : ℂ) •
        ket (triangle (x - 1) (Q.y + 1)) false (t + 1) := by
    by_cases h : n < 1
    · simp [hq h]
    have hp : (-1 : ℂ) ^ n = (-1) ^ (n - 1) * (-1) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [alt, state, hp, show x - 1 = rise Q.x (n - 1) from rise_pred _ (by omega : 0 < n),
      show n - (n - 1) = 1 by omega, show rise Q.y 1 = Q.y + 1 by rw [← Nat.zero_add 1,
        rise_succ, rise_zero]]
    simp only [smul_smul]
    congr 1
    ring
  rw [edgeColumn, synth_terminal _ _ _ _ _ (fun h ↦ by rw [hq h, mul_zero, neg_zero]), h₁,
    scale_eq Q true n t le_rfl, tip, alt, state, Nat.sub_self, rise_zero,
    alt, state,
    Nat.sub_self, rise_zero, rise_succ, map_smul,
    smul_comm (denominator true _ _ t : ℂ), edge_descent _ _ _ Q.hy]
  rw [pow_succ]
  dsimp only [u, x]
  module

end LGT.SU3Vertex.LoopChart.LoopChain

end
