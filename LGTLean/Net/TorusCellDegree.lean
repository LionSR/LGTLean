/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CellDegree

/-!
# Degree bound for the vertices of a square lattice on a torus

On the `a × b` torus with `a, b ≥ 3` let every edge carry a variable. A nonzero polynomial that
vanishes whenever the four variables at some vertex are equal, for every vertex, has degree at least
`a b - 1` (`ManyBody.degreeBound_torus`).

The rows are removed one at a time. In a row, the vertices are eliminated from the left to the
right, joining the two vertical edges at each vertex, and joining the two horizontal ones to an edge
that ends at a vertex of the first row; every vertex costs one degree
(`ManyBody.degreeBound_torus_succ`). This needs at least three remaining rows, so that no two
edges get the same ends. After the same reduction of the columns, the `3 × 3` torus is left. For it
the bound `8` is proved by a certificate, which was found by a computer search and is verified by
the kernel (`ManyBody.degreeBound_torus_three`).

## Main results

* `ManyBody.degreeBound_torus`.
-/

namespace ManyBody

/-! ### The certificate for the `3 × 3` torus -/

private def c1 : DegreeCert := .vert 3 6 .done
private def c2 : DegreeCert := .vert 1 3 c1
private def c3 : DegreeCert := .forced 0 1 0 c2 c2
private def c4 : DegreeCert := .forced 2 2 4 c3 c3
private def c5 : DegreeCert := .forced 4 6 8 .done .done
private def c6 : DegreeCert := .vert 1 3 c5
private def c7 : DegreeCert := .forced 0 1 0 c6 c6
private def c8 : DegreeCert := .forced 2 2 4 c7 c7
private def c9 : DegreeCert := .forced 5 8 5 c8 c8
private def c10 : DegreeCert := .pair 8 10 c4 c9
private def c11 : DegreeCert := .forced 6 7 13 c10 c10
private def c12 : DegreeCert := .forced 4 6 12 .done .done
private def c13 : DegreeCert := .vert 1 3 c12
private def c14 : DegreeCert := .forced 0 1 0 c13 c13
private def c15 : DegreeCert := .forced 2 2 4 c14 c14
private def c16 : DegreeCert := .pair 6 8 .done c12
private def c17 : DegreeCert := .vert 1 3 c16
private def c18 : DegreeCert := .forced 0 1 0 c17 c17
private def c19 : DegreeCert := .forced 2 2 4 c18 c18
private def c20 : DegreeCert := .forced 5 8 5 c19 c19
private def c21 : DegreeCert := .pair 8 10 c15 c20
private def c22 : DegreeCert := .forced 6 12 13 c21 c21
private def c23 : DegreeCert := .pair 12 7 c10 c22
private def c24 : DegreeCert := .forced 7 12 15 c23 c23
private def c25 : DegreeCert := .pair 12 9 c11 c24
private def c26 : DegreeCert := .vert 4 0 .done
private def c27 : DegreeCert := .forced 3 7 6 c26 c26
private def c28 : DegreeCert := .forced 0 13 1 c27 c27
private def c29 : DegreeCert := .forced 1 3 0 c28 c28
private def c30 : DegreeCert := .vert 4 12 .done
private def c31 : DegreeCert := .forced 3 7 6 c30 c30
private def c32 : DegreeCert := .forced 0 13 1 c31 c31
private def c33 : DegreeCert := .forced 1 3 0 c32 c32
private def c34 : DegreeCert := .vert 4 0 .done
private def c35 : DegreeCert := .vert 3 6 c34
private def c36 : DegreeCert := .vert 1 3 c35
private def c37 : DegreeCert := .forced 0 1 0 c36 c36
private def c38 : DegreeCert := .vert 6 12 c12
private def c39 : DegreeCert := .forced 0 13 1 c38 c38
private def c40 : DegreeCert := .vert 3 0 .done
private def c41 : DegreeCert := .forced 6 12 14 c40 c12
private def c42 : DegreeCert := .forced 0 13 1 c41 c41
private def c43 : DegreeCert := .forced 1 14 0 c42 c42
private def c44 : DegreeCert := .pair 14 3 c39 c43
private def c45 : DegreeCert := .pair 12 7 c3 c44
private def c46 : DegreeCert := .forced 7 12 14 c37 c45
private def c47 : DegreeCert := .pair 14 15 c33 c46
private def c48 : DegreeCert := .pair 12 9 c29 c47
private def c49 : DegreeCert := .forced 2 2 4 c48 c48
private def c50 : DegreeCert := .forced 8 14 17 c49 c49
private def c51 : DegreeCert := .forced 8 14 11 c48 c48
private def c52 : DegreeCert := .forced 5 11 10 c51 c51
private def c53 : DegreeCert := .forced 2 17 4 c3 c3
private def c54 : DegreeCert := .forced 4 6 11 .done .done
private def c55 : DegreeCert := .vert 1 3 c54
private def c56 : DegreeCert := .forced 0 1 0 c55 c55
private def c57 : DegreeCert := .forced 2 17 4 c56 c56
private def c58 : DegreeCert := .forced 5 11 5 c57 c57
private def c59 : DegreeCert := .pair 11 10 c53 c58
private def c60 : DegreeCert := .forced 8 11 17 c59 c59
private def c61 : DegreeCert := .vert 5 11 .done
private def c62 : DegreeCert := .vert 4 11 c61
private def c63 : DegreeCert := .forced 2 17 5 c62 c62
private def c64 : DegreeCert := .forced 1 17 3 c63 c63
private def c65 : DegreeCert := .forced 0 4 0 c64 c64
private def c66 : DegreeCert := .forced 8 11 14 .done .done
private def c67 : DegreeCert := .vert 4 11 c66
private def c68 : DegreeCert := .forced 3 14 6 c67 c67
private def c69 : DegreeCert := .forced 1 17 3 c68 c68
private def c70 : DegreeCert := .forced 0 1 0 c69 c69
private def c71 : DegreeCert := .forced 0 5 1 c68 c68
private def c72 : DegreeCert := .forced 8 11 17 .done .done
private def c73 : DegreeCert := .forced 5 11 14 c34 c72
private def c74 : DegreeCert := .forced 3 14 6 c73 c73
private def c75 : DegreeCert := .forced 0 5 1 c74 c74
private def c76 : DegreeCert := .forced 1 17 0 c75 c75
private def c77 : DegreeCert := .pair 17 3 c71 c76
private def c78 : DegreeCert := .forced 2 17 5 c77 c77
private def c79 : DegreeCert := .pair 5 4 c70 c78
private def c80 : DegreeCert := .pair 14 10 c65 c79
private def c81 : DegreeCert := .forced 6 14 13 c80 c80
private def c82 : DegreeCert := .pair 14 7 c60 c81
private def c83 : DegreeCert := .vert 8 0 .done
private def c84 : DegreeCert := .vert 5 11 c83
private def c85 : DegreeCert := .vert 4 11 c84
private def c86 : DegreeCert := .forced 3 10 6 c85 c85
private def c87 : DegreeCert := .forced 2 17 5 c86 c86
private def c88 : DegreeCert := .forced 0 1 4 c87 c87
private def c89 : DegreeCert := .forced 5 11 10 c31 c31
private def c90 : DegreeCert := .forced 0 13 1 c89 c89
private def c91 : DegreeCert := .forced 2 5 4 c90 c90
private def c92 : DegreeCert := .vert 4 11 .done
private def c93 : DegreeCert := .forced 3 10 6 c92 c92
private def c94 : DegreeCert := .vert 2 5 c93
private def c95 : DegreeCert := .forced 0 1 4 c94 c94
private def c96 : DegreeCert := .forced 5 11 10 c38 c38
private def c97 : DegreeCert := .forced 0 13 1 c96 c96
private def c98 : DegreeCert := .forced 5 11 10 c12 c12
private def c99 : DegreeCert := .forced 6 14 12 c98 c98
private def c100 : DegreeCert := .forced 0 13 1 c99 c99
private def c101 : DegreeCert := .forced 2 14 4 c100 c100
private def c102 : DegreeCert := .pair 14 5 c97 c101
private def c103 : DegreeCert := .pair 12 7 c95 c102
private def c104 : DegreeCert := .forced 8 14 11 c103 c103
private def c105 : DegreeCert := .pair 14 17 c91 c104
private def c106 : DegreeCert := .forced 7 14 12 c88 c105
private def c107 : DegreeCert := .forced 7 12 15 .done .done
private def c108 : DegreeCert := .forced 6 12 14 c34 c107
private def c109 : DegreeCert := .forced 8 14 11 c108 c108
private def c110 : DegreeCert := .forced 1 17 15 c109 c109
private def c111 : DegreeCert := .forced 0 13 0 c110 c110
private def c112 : DegreeCert := .forced 2 17 4 c111 c111
private def c113 : DegreeCert := .forced 5 11 5 c112 c112
private def c114 : DegreeCert := .forced 5 11 7 c109 c109
private def c115 : DegreeCert := .forced 3 7 6 c114 c114
private def c116 : DegreeCert := .forced 2 17 5 c115 c115
private def c117 : DegreeCert := .forced 1 17 15 c116 c116
private def c118 : DegreeCert := .vert 4 11 c83
private def c119 : DegreeCert := .forced 1 17 15 c118 c118
private def c120 : DegreeCert := .vert 7 0 .done
private def c121 : DegreeCert := .forced 7 14 15 .done .done
private def c122 : DegreeCert := .forced 8 14 11 c120 c121
private def c123 : DegreeCert := .forced 1 17 15 c122 c122
private def c124 : DegreeCert := .forced 6 14 13 c123 c123
private def c125 : DegreeCert := .pair 14 12 c119 c124
private def c126 : DegreeCert := .forced 5 11 7 c125 c125
private def c127 : DegreeCert := .forced 3 7 6 c126 c126
private def c128 : DegreeCert := .forced 0 13 1 c127 c127
private def c129 : DegreeCert := .forced 0 13 5 c126 c126
private def c130 : DegreeCert := .forced 0 6 13 c119 c119
private def c131 : DegreeCert := .forced 5 11 5 c130 c130
private def c132 : DegreeCert := .vert 6 14 c83
private def c133 : DegreeCert := .forced 5 11 7 c132 c132
private def c134 : DegreeCert := .forced 1 17 13 c133 c133
private def c135 : DegreeCert := .forced 0 13 5 c134 c134
private def c136 : DegreeCert := .vert 6 0 .done
private def c137 : DegreeCert := .vert 5 7 c136
private def c138 : DegreeCert := .forced 0 13 5 c137 c137
private def c139 : DegreeCert := .forced 0 5 6 c92 c92
private def c140 : DegreeCert := .forced 5 7 11 .done .done
private def c141 : DegreeCert := .forced 0 5 6 c140 c140
private def c142 : DegreeCert := .forced 6 7 13 c141 c141
private def c143 : DegreeCert := .pair 7 14 c139 c142
private def c144 : DegreeCert := .forced 8 14 11 c138 c143
private def c145 : DegreeCert := .pair 11 14 .done c72
private def c146 : DegreeCert := .vert 6 14 c145
private def c147 : DegreeCert := .forced 5 11 7 c146 c146
private def c148 : DegreeCert := .forced 6 14 13 c83 c145
private def c149 : DegreeCert := .forced 5 11 7 c148 c148
private def c150 : DegreeCert := .forced 0 13 5 c149 c149
private def c151 : DegreeCert := .pair 13 6 c147 c150
private def c152 : DegreeCert := .forced 1 17 13 c151 c151
private def c153 : DegreeCert := .pair 17 15 c144 c152
private def c154 : DegreeCert := .forced 7 14 15 c135 c153
private def c155 : DegreeCert := .pair 14 12 c131 c154
private def c156 : DegreeCert := .forced 3 7 6 c155 c155
private def c157 : DegreeCert := .pair 6 1 c129 c156
private def c158 : DegreeCert := .forced 2 17 5 c157 c157
private def c159 : DegreeCert := .pair 5 4 c128 c158
private def c160 : DegreeCert := .pair 13 0 c117 c159
private def c161 : DegreeCert := .pair 7 10 c113 c160
private def c162 : DegreeCert := .pair 15 3 c106 c161
private def c163 : DegreeCert := .pair 12 9 c82 c162
private def c164 : DegreeCert := .pair 17 2 c52 c163
private def c165 : DegreeCert := .pair 11 8 c50 c164
private def c166 : DegreeCert := .pair 14 16 c25 c165

/-- The edges of the `3 × 3` torus as sets of vertices, the vertex `(i, j)` being the binary digit
`3 j + i`. -/
private def torusThree : List ℕ :=
  [3, 9, 6, 18, 5, 36, 24, 72, 48, 144, 40, 288, 192, 65, 384, 130, 320, 260]

private theorem check_torusThree : c166.check 511 torusThree 8 = true := by
  decide +kernel

/-! ### The torus -/

/-- **The ends of an edge of the `a × b` torus**: the edge `(i, j, false)` joins `(i, j)` and
`(i + 1, j)`, the edge `(i, j, true)` joins `(i, j)` and `(i, j + 1)`. The edges are indexed by a
larger set, which does not change when rows are removed. -/
def torusEnds (a B b : ℕ) (e : Fin a × Fin B × Bool) : Set (ℕ × ℕ) :=
  {v | (e.2.1 : ℕ) < b ∧ ((v.1 = e.1 ∧ v.2 = e.2.1) ∨
    if e.2.2 then v.1 = e.1 ∧ ((v.2 = e.2.1 + 1 ∧ v.2 < b) ∨ (v.2 = 0 ∧ (e.2.1 : ℕ) + 1 = b))
      else v.2 = e.2.1 ∧ ((v.1 = e.1 + 1 ∧ v.1 < a) ∨ (v.1 = 0 ∧ (e.1 : ℕ) + 1 = a)))}

/-- The vertices of the `a × b` torus. -/
def torusVertices (a b : ℕ) : Set (ℕ × ℕ) :=
  {v | v.1 < a ∧ v.2 < b}

/-- The edges after the vertices `(0, r), …, (i, r)` of the last row `r` have been eliminated. -/
private def rowEnds (a B r i : ℕ) (e : Fin a × Fin B × Bool) : Set (ℕ × ℕ) :=
  {v | if (e.2.1 : ℕ) < r then
      (v.1 = e.1 ∧ v.2 = e.2.1) ∨ (if e.2.2 then
        if (e.2.1 : ℕ) + 1 < r then v.1 = e.1 ∧ v.2 = e.2.1 + 1
          else if (e.1 : ℕ) = 0 then v.1 + 1 = a ∧ v.2 = r
            else if (e.1 : ℕ) ≤ i then v.1 = e.1 ∧ v.2 = 0
              else v.1 = e.1 ∧ v.2 = r
        else v.2 = e.2.1 ∧ ((v.1 = e.1 + 1 ∧ v.1 < a) ∨ (v.1 = 0 ∧ (e.1 : ℕ) + 1 = a)))
    else (e.2.1 : ℕ) = r ∧ if e.2.2 then i < e.1 ∧ v.1 = e.1 ∧ (v.2 = r ∨ v.2 = 0)
      else ((e.1 : ℕ) = i ∧ ((v.1 = i + 1 ∧ v.2 = r) ∨ (v.1 = 0 ∧ v.2 = 0))) ∨
        (i < e.1 ∧ (e.1 : ℕ) + 1 < a ∧ v.2 = r ∧ (v.1 = e.1 ∨ v.1 = e.1 + 1))}

private def rowVertices (a r i : ℕ) : Set (ℕ × ℕ) :=
  {v | v.1 < a ∧ (v.2 < r ∨ (v.2 = r ∧ i < v.1))}

/-- `omega` after the trivial propositions have been removed. -/
local macro "row_omega" : tactic => `(tactic| first
  | omega
  | (simp only [true_and, and_true, false_and, and_false, or_false, false_or, or_true, true_or,
      not_true_eq_false, not_false_eq_true, false_implies, true_implies, implies_true] at *
     try omega))

section Row

variable {a B r : ℕ} {D : ℕ}

/-- The elimination of the first vertex of the last row. -/
private theorem row_first (ha : 3 ≤ a) (hr : 3 ≤ r) (hrB : r < B)
    (h : DegreeBound (rowEnds a B r 0) (rowVertices a r 0) D) :
    DegreeBound (torusEnds a B (r + 1)) (torusVertices a (r + 1)) (D + 1) := by
  have hS : torusVertices a (r + 1) \ {(0, r)} = rowVertices a r 0 := by
    ext ⟨x, y⟩
    simp only [torusVertices, rowVertices, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Prod.mk.injEq]
    row_omega
  refine DegreeBound.elim (E' := rowEnds a B r 0) (v := (0, r))
    (a := (⟨0, by omega⟩, ⟨r, hrB⟩, false)) (b := (⟨0, by omega⟩, ⟨r, hrB⟩, true))
    (c := (⟨0, by omega⟩, ⟨r - 1, by omega⟩, true)) (d := (⟨a - 1, by omega⟩, ⟨r, hrB⟩, false))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hS ▸ h) ?_ ?_ ?_
  · simp only [torusVertices, Set.mem_ofPred_eq]
    row_omega
  · simp
  · simp only [ne_eq, Prod.mk.injEq, Fin.mk.injEq, not_and]
    row_omega
  · simp only [ne_eq, Prod.mk.injEq, Fin.mk.injEq, not_and]
    row_omega
  · simp only [ne_eq, Prod.mk.injEq, Fin.mk.injEq, not_and]
    row_omega
  · simp only [ne_eq, Prod.mk.injEq, Fin.mk.injEq, not_and]
    row_omega
  · simp only [ne_eq, Prod.mk.injEq, Fin.mk.injEq, not_and]
    row_omega
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, _ | _⟩ hi <;>
      simp only [torusEnds, Set.mem_ofPred_eq, Prod.mk.injEq, Fin.mk.injEq, ite_true,
        Bool.false_eq_true, ite_false, and_true, and_false, reduceCtorEq] at hi ⊢ <;> row_omega
  · rintro ⟨u, w⟩ hw hne
    simp only [torusVertices, torusEnds, Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq, ite_true,
      Bool.false_eq_true, ite_false] at hw hne ⊢
    row_omega
  · rintro ⟨u, w⟩ hw hne
    simp only [torusVertices, torusEnds, rowEnds, Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq, ite_true,
      Bool.false_eq_true, ite_false, lt_irrefl] at hw hne ⊢
    row_omega
  · rintro ⟨u, w⟩ hw hne
    have h1 : r - 1 < r := by omega
    have h2 : ¬r - 1 + 1 < r := by omega
    simp only [torusVertices, torusEnds, rowEnds, Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq, ite_true,
      Bool.false_eq_true, ite_false, h1, h2] at hw hne ⊢
    row_omega
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, _ | _⟩ h1 h2 h3 h4 ⟨u, w⟩ hw hne hi <;>
      simp only [torusVertices, torusEnds, rowEnds, Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq,
        Fin.mk.injEq, ite_true, Bool.false_eq_true, ite_false, and_true, and_false,
        reduceCtorEq, not_false_eq_true] at h1 h2 h3 h4 hw hne hi ⊢ <;>
      split_ifs <;> row_omega

/-- The elimination of a vertex in the middle of the last row. -/
private theorem row_middle (hr : 3 ≤ r) (hrB : r < B) {i : ℕ} (hi : i + 2 < a)
    (h : DegreeBound (rowEnds a B r (i + 1)) (rowVertices a r (i + 1)) D) :
    DegreeBound (rowEnds a B r i) (rowVertices a r i) (D + 1) := by
  have hS : rowVertices a r i \ {(i + 1, r)} = rowVertices a r (i + 1) := by
    ext ⟨x, y⟩
    simp only [rowVertices, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      Prod.mk.injEq]
    row_omega
  have h1 : r - 1 < r := by omega
  have h2 : ¬r - 1 + 1 < r := by omega
  refine DegreeBound.elim (E' := rowEnds a B r (i + 1)) (v := (i + 1, r))
    (a := (⟨i + 1, by omega⟩, ⟨r, hrB⟩, false)) (b := (⟨i, by omega⟩, ⟨r, hrB⟩, false))
    (c := (⟨i + 1, by omega⟩, ⟨r - 1, by omega⟩, true)) (d := (⟨i + 1, by omega⟩, ⟨r, hrB⟩, true))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hS ▸ h) ?_ ?_ ?_
  · simp only [rowVertices, Set.mem_ofPred_eq]
    row_omega
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp only [ne_eq, Prod.mk.injEq, Fin.mk.injEq, not_and]
    row_omega
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, _ | _⟩ hi <;>
      simp only [rowEnds, Set.mem_ofPred_eq, Prod.mk.injEq, Fin.mk.injEq, ite_true,
        Bool.false_eq_true, ite_false, and_true, and_false, reduceCtorEq] at hi ⊢ <;>
      split_ifs at hi <;> row_omega
  · rintro ⟨u, w⟩ hw hne
    simp only [rowVertices, rowEnds, Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq, ite_true,
      Bool.false_eq_true, ite_false, h1, h2, lt_irrefl] at hw hne ⊢
    split_ifs <;> row_omega
  · rintro ⟨u, w⟩ hw hne
    simp only [rowVertices, rowEnds, Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq,
      Bool.false_eq_true, ite_false, lt_irrefl] at hw hne ⊢
    row_omega
  · rintro ⟨u, w⟩ hw hne
    simp only [rowVertices, rowEnds, Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq, ite_true,
      ite_false, h1, h2, lt_irrefl] at hw hne ⊢
    split_ifs <;> row_omega
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, _ | _⟩ h3 h4 h5 h6 ⟨u, w⟩ hw hne hi <;>
      simp only [rowVertices, rowEnds, Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq,
        Fin.mk.injEq, ite_true, Bool.false_eq_true, ite_false, and_true, and_false,
        reduceCtorEq, not_false_eq_true] at h3 h4 h5 h6 hw hne hi ⊢ <;>
      split_ifs at hi ⊢ <;> row_omega

/-- The elimination of the last vertex of the last row. -/
private theorem row_last (ha : 3 ≤ a) (hr : 3 ≤ r) (hrB : r < B)
    (h : DegreeBound (torusEnds a B r) (torusVertices a r) D) :
    DegreeBound (rowEnds a B r (a - 2)) (rowVertices a r (a - 2)) (D + 1) := by
  have hS : rowVertices a r (a - 2) \ {(a - 1, r)} = torusVertices a r := by
    ext ⟨x, y⟩
    simp only [rowVertices, torusVertices, Set.mem_sdiff, Set.mem_ofPred_eq,
      Set.mem_singleton_iff, Prod.mk.injEq]
    row_omega
  have h1 : r - 1 < r := by omega
  have h2 : ¬r - 1 + 1 < r := by omega
  refine DegreeBound.elim (E' := torusEnds a B r) (v := (a - 1, r))
    (a := (⟨0, by omega⟩, ⟨r - 1, by omega⟩, true)) (b := (⟨a - 2, by omega⟩, ⟨r, hrB⟩, false))
    (c := (⟨a - 1, by omega⟩, ⟨r - 1, by omega⟩, true)) (d := (⟨a - 1, by omega⟩, ⟨r, hrB⟩, true))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hS ▸ h) ?_ ?_ ?_
  · simp only [rowVertices, Set.mem_ofPred_eq]
    row_omega
  · simp
  · simp only [ne_eq, Prod.mk.injEq, Fin.mk.injEq, not_and]
    row_omega
  · simp only [ne_eq, Prod.mk.injEq, Fin.mk.injEq, not_and]
    row_omega
  · simp
  · simp
  · simp only [ne_eq, Prod.mk.injEq, Fin.mk.injEq, not_and]
    row_omega
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, _ | _⟩ hi <;>
      simp only [rowEnds, Set.mem_ofPred_eq, Prod.mk.injEq, Fin.mk.injEq, ite_true,
        Bool.false_eq_true, ite_false, and_true, and_false, reduceCtorEq] at hi ⊢ <;>
      split_ifs at hi <;> row_omega
  · rintro ⟨u, w⟩ hw hne
    simp only [rowVertices, rowEnds, Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq, ite_true,
      Bool.false_eq_true, ite_false, h1, h2, lt_irrefl] at hw hne ⊢
    split_ifs <;> row_omega
  · rintro ⟨u, w⟩ hw hne
    simp only [rowVertices, rowEnds, torusEnds, Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq, ite_true,
      Bool.false_eq_true, ite_false, h1, h2, lt_irrefl] at hw hne ⊢
    row_omega
  · rintro ⟨u, w⟩ hw hne
    simp only [rowVertices, rowEnds, torusEnds, Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq, ite_true,
      ite_false, h1, h2, lt_irrefl] at hw hne ⊢
    split_ifs <;> row_omega
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, _ | _⟩ h3 h4 h5 h6 ⟨u, w⟩ hw hne hi <;>
      simp only [rowVertices, rowEnds, torusEnds, Set.mem_ofPred_eq, ne_eq, Prod.mk.injEq,
        Fin.mk.injEq, ite_true, Bool.false_eq_true, ite_false, and_true, and_false,
        reduceCtorEq, not_false_eq_true] at h3 h4 h5 h6 hw hne hi ⊢ <;>
      split_ifs at hi <;> row_omega

/-- **The elimination of a row of the torus** costs one degree for every vertex. -/
theorem degreeBound_torus_succ (ha : 3 ≤ a) (hr : 3 ≤ r) (hrB : r < B)
    (h : DegreeBound (torusEnds a B r) (torusVertices a r) D) :
    DegreeBound (torusEnds a B (r + 1)) (torusVertices a (r + 1)) (D + a) := by
  have h1 (k : ℕ) : ∀ i, i + k + 2 = a →
      DegreeBound (rowEnds a B r i) (rowVertices a r i) (D + 1 + k) := by
    induction k with
    | zero =>
      intro i hi
      rw [show i = a - 2 by omega]
      exact row_last ha hr hrB h
    | succ k ih =>
      intro i hi
      exact row_middle hr hrB (by omega) (ih (i + 1) (by omega))
  have h2 := row_first ha hr hrB (h1 (a - 2) 0 (by omega))
  rwa [show D + 1 + (a - 2) + 1 = D + a by omega] at h2

end Row

/-- **The bound for the `3 × 3` torus**, by the certificate. -/
theorem degreeBound_torus_three (B : ℕ) :
    DegreeBound (torusEnds 3 B 3) (torusVertices 3 3) 8 := by
  have h := DegreeCert.degreeBound_of_check c166 511 torusThree 8 check_torusThree
  refine h.transport (fun v ↦ 3 * v.2 + v.1)
    (fun e ↦ if (e.2.1 : ℕ) < 3 then
      some (2 * (3 * (e.2.1 : ℕ) + e.1) + if e.2.2 then 1 else 0) else none) ?_ ?_ ?_ ?_
  · rintro ⟨x, y, d⟩ ⟨x', y', d'⟩ k h1 h2
    dsimp only at h1 h2
    split_ifs at h1 h2 <;> simp only [Option.some.injEq] at h1 h2 <;>
      simp only [Prod.mk.injEq, Fin.ext_iff] <;> simp_all <;> omega
  · intro v hv
    have hv : v < 9 := by
      by_contra hc
      have h1 : Nat.testBit 511 v = true := hv
      have h2 : 511 < 2 ^ v := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right two_pos
        (not_lt.mp hc))
      rw [Nat.testBit_lt_two_pow h2] at h1
      exact Bool.false_ne_true h1
    refine ⟨(v % 3, v / 3), ?_, ?_⟩
    · simp only [torusVertices, Set.mem_ofPred_eq]
      omega
    · dsimp only
      omega
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, d⟩ k hk ⟨u, w⟩ ⟨hu, hw⟩ he
    dsimp only at hk hu hw
    have h1 : y < 3 := he.1
    rw [ite_eq_left h1] at hk
    obtain rfl := Option.some.inj hk
    -- a finite verification
    have key : ∀ (x y : Fin 3) (d : Bool) (u w : Fin 3), ((u.val = x ∧ w.val = y) ∨
        if d then u.val = x ∧ ((w.val = y + 1 ∧ w.val < 3) ∨ (w.val = 0 ∧ (y : ℕ) + 1 = 3))
          else w.val = y ∧ ((u.val = x + 1 ∧ u.val < 3) ∨ (u.val = 0 ∧ (x : ℕ) + 1 = 3))) →
        (torusThree.getD (2 * (3 * (y : ℕ) + x) + if d then 1 else 0) 0).testBit
          (3 * (w : ℕ) + u) = true := by
      decide
    exact key ⟨x, hx⟩ ⟨y, h1⟩ d ⟨u, hu⟩ ⟨w, hw⟩ he.2
  · rintro ⟨x, y, d⟩ hk
    dsimp only at hk
    split_ifs at hk with h1
    rintro v ⟨hv, -⟩
    exact absurd hv.1 h1

/-- **The degree bound for the `a × b` torus** with `a, b ≥ 3`: a nonzero polynomial in the
variables of the edges that vanishes whenever the four variables at a vertex are equal, for every
vertex, has degree at least `a b - 1`. -/
theorem degreeBound_torus {a b B : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (hB : b ≤ B) :
    DegreeBound (torusEnds a B b) (torusVertices a b) (a * b - 1) := by
  -- it is enough to consider three rows
  have key {a B : ℕ} (ha : 3 ≤ a) (h3 : DegreeBound (torusEnds a B 3) (torusVertices a 3)
      (a * 3 - 1)) (k : ℕ) (hk : k + 3 ≤ B) :
      DegreeBound (torusEnds a B (k + 3)) (torusVertices a (k + 3)) (a * (k + 3) - 1) := by
    induction k with
    | zero => exact h3
    | succ k ih =>
      have h1 := degreeBound_torus_succ ha (by omega) (by omega) (ih (by omega))
      have h2 : a * (k + 3) - 1 + a = a * (k + 1 + 3) - 1 := by
        have : 1 ≤ a * (k + 3) := Nat.one_le_iff_ne_zero.mpr (by positivity)
        rw [show a * (k + 1 + 3) = a * (k + 3) + a by ring]
        omega
      rw [h2] at h1
      exact h1
  have h3 : DegreeBound (torusEnds a B 3) (torusVertices a 3) (a * 3 - 1) := by
    -- exchange the two directions
    have h1 := key (a := 3) (B := a) le_rfl (degreeBound_torus_three a) (a - 3) (by omega)
    rw [show a - 3 + 3 = a by omega, mul_comm] at h1
    refine h1.transport Prod.swap (fun e ↦ if h : (e.2.1 : ℕ) < 3 then
      some (⟨e.2.1, h⟩, e.1, !e.2.2) else none) ?_ ?_ ?_ ?_
    · rintro ⟨x, y, d⟩ ⟨x', y', d'⟩ k h1 h2
      dsimp only at h1 h2
      split_ifs at h1 h2
      have h3 := h1.trans h2.symm
      simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq] at h3
      simp only [Prod.mk.injEq, Fin.ext_iff]
      exact ⟨congrArg Fin.val h3.2.1, h3.1, by simpa using h3.2.2⟩
    · rintro ⟨u, w⟩ ⟨hu, hw⟩
      exact ⟨(w, u), ⟨hw, hu⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, d⟩ k hk ⟨u, w⟩ hv he
      dsimp only at hk
      split_ifs at hk with h1
      obtain rfl := Option.some.inj hk
      cases d <;> simp only [torusEnds, torusVertices, Set.mem_ofPred_eq, Prod.swap, ite_true,
        Bool.false_eq_true, ite_false, Bool.not_true, Bool.not_false] at he hv ⊢ <;> omega
    · rintro ⟨x, y, d⟩ hk
      dsimp only at hk
      split_ifs at hk with h1
      rintro v ⟨hv, -⟩
      exact absurd hv.1 h1
  have h4 := key ha h3 (b - 3) (by omega)
  rwa [show b - 3 + 3 = b by omega] at h4

end ManyBody
