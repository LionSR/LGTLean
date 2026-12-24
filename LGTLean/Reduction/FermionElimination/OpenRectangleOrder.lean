/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.OpenRectangleLinks
import LGTLean.Reduction.FermionElimination.Z2Gauss

/-!
# Elimination of fermionic matter: the order of the links of the open rectangle

The open lattice of Zohar and Cirac (arXiv:1805.05347, Fig. 3a, lines 373–380) ends in dangling
links: links leave the right column and the top row, and links enter the left column and the
bottom row. Its plaquettes are of three kinds (lines 399–405): the bulk plaquettes of four links,
the boundary plaquettes of three links, two of them dangling, and the corner plaquettes of two
dangling links. In the library the dangling links end at an outside vertex
(`LGT.openRectangle m n`), and the boundary and corner plaquettes are closed paths through it
(`LGT.openRectanglePlaquette`).

This file constructs an order of the links at every vertex of the open rectangle
(`LGT.FermionElimination.openOrder`), computes the coefficients and the sign factors of all the
plaquette paths for this order, and states the dual Gauss law `Gauss3` in its transformed form
(lines 407–411: "and similarly at the other ones (the boundary and the corners)") at every
plaquette, in the explicit form of Pauli operators.

* **At the vertices of the rectangle** the order is `h, v, h', v'` (right, up, left, down) of
  `Ulocdef` (lines 222–236, Fig. 2a); every vertex has its four links, the dangling links in the
  directions where the rectangle has none.
* **At the outside vertex** the order is counterclockwise around the rectangle starting at its
  top right corner (`LGT.outsideLinks`): the links leaving the top row from right to left, the
  links entering the left column from top to bottom, the links entering the bottom row from left
  to right and the links leaving the right column from bottom to top.

With this order every bulk plaquette has the law of the source, `Y_a Y_b Z_c Z_d X_e X_f = -1`
(with `e`, `f` dangling at the upper and left boundary), and the boundary and corner plaquettes
have the laws, on `Ψ̃ = 𝒰 Ψ`,

| plaquette | transformed law |
|---|---|
| bottom, links `l`, `a`, `r` (`l`, `r` dangling) | `Y_l Z_a Z_r X_e X_f = 1` |
| top, links `a`, `t`, `t'` | `Y_a Z_t Z_{t'} = 1` |
| left, links `l`, `a`, `l'` | `Z_l Y_a Z_{l'} = 1` |
| right, links `a`, `r`, `r'` | `Z_a Y_r Z_{r'} X_e X_f = 1` |
| corner `(0, 0)` | `Z_l Z_d = 1` |
| corner `(m, 0)` | `Y_d Y_r X_e X_f = -1` |
| corner `(0, n)` | `Z_l Z_t = -1` |
| corner `(m, n)` | `(∏_ℓ X_ℓ) Z_r Z_t = -1`, the product over all the dangling links |

The law at the top right corner is the only nonlocal one; it follows from the others, since the
product of all the plaquette paths is trivial (`LGT.holonomy_eq_of_openRectanglePlaquette`).

## Main definitions

* `LGT.outsideLinks` — the order of the dangling links at the outside vertex.
* `LGT.FermionElimination.openOrder` — the order of the links of the open rectangle.

## Main results

* `LGT.FermionElimination.openOrder_pathCoeff_bulk`,
  `LGT.FermionElimination.Setup.pathXi_openBulk` and the analogues for the other kinds of
  plaquettes — the coefficients and the sign factors of the plaquette paths.
* `LGT.GaugeSystem.z2Extension_gauss3_iff_of_pathXi` — the transformed dual Gauss law along a
  closed path with a sign factor of operators `P`, in terms of one operator of the qubits.
* `LGT.GaugeSystem.z2Extension_gauss3_openBulk_iff`,
  `LGT.GaugeSystem.z2Extension_gauss3_openBottom_iff`,
  `LGT.GaugeSystem.z2Extension_gauss3_openTop_iff`,
  `LGT.GaugeSystem.z2Extension_gauss3_openLeft_iff`,
  `LGT.GaugeSystem.z2Extension_gauss3_openRight_iff`,
  `LGT.GaugeSystem.z2Extension_gauss3_openBottomLeft_iff`,
  `LGT.GaugeSystem.z2Extension_gauss3_openBottomRight_iff`,
  `LGT.GaugeSystem.z2Extension_gauss3_openTopLeft_iff`,
  `LGT.GaugeSystem.z2Extension_gauss3_openTopRight_iff` — the transformed dual Gauss law at the
  bulk, boundary and corner plaquettes.

## Deviations from the source

Recorded in `docs/paper-gaps/zc18_bulk_sign_factors.tex`, paragraph "The open rectangle". The
source has no outside vertex and orders only the links at the vertices of its lattice; the order
of the dangling links at the outside vertex is a choice, and the signs and the factors `X` of the
boundary and corner laws depend on it. No order at the outside vertex makes every boundary and
corner law local: a plaquette path through the outside vertex picks up there the operators `P` of
the links between its two dangling links in the order, the consecutive dangling links around the
rectangle form a cycle, and a linear order makes all but one pair of consecutive links adjacent.
The order here breaks the cycle at the top right corner, whose law is redundant.

**Local fix (line 404):** the source calls the dual Gauss law at the bulk, boundary and corner
plaquettes a product of "four, three, and two `X` operators"; the law `Gauss3` is a product of
`Z` operators (`docs/paper-gaps/zc18_bulk_sign_factors.tex`, paragraph "Local fix (line 404)").
-/

open Matrix
open scoped TensorProduct

noncomputable section

namespace LGT

variable {m n : ℕ}

/-! ### The dangling links at the outside vertex -/

variable (m n) in
/-- **The order of the dangling links at the outside vertex**: counterclockwise around the
rectangle, starting at its top right corner, the links leaving the top row from right to left,
the links entering the left column from top to bottom, the links entering the bottom row from
left to right and the links leaving the right column from bottom to top. The source has no
outside vertex (Fig. 3a, lines 373–380), and this order is a choice; see the module docstring. -/
def outsideLinks : List (OpenRectangleLink m n) :=
  (List.ofFn fun i : Fin (m + 1) ↦ (.inr (.inl (.inr i)) : OpenRectangleLink m n)).reverse ++
    (List.ofFn fun j : Fin (n + 1) ↦ (.inr (.inr (.inl j)) : OpenRectangleLink m n)).reverse ++
    List.ofFn (fun i : Fin (m + 1) ↦ (.inr (.inr (.inr i)) : OpenRectangleLink m n)) ++
    List.ofFn (fun j : Fin (n + 1) ↦ (.inr (.inl (.inl j)) : OpenRectangleLink m n))

/-- The links of `LGT.outsideLinks` are the links at the outside vertex. -/
theorem mem_outsideLinks_iff (ℓ : OpenRectangleLink m n) :
    ℓ ∈ outsideLinks m n ↔ (openRectangle m n).src ℓ = none ∨ (openRectangle m n).dst ℓ = none := by
  rcases ℓ with e | (y | x) | (y | x) <;>
    simp [outsideLinks, Lattice.withOutside, or_comm, em]

/-- The links of `LGT.outsideLinks` are distinct. -/
theorem nodup_outsideLinks : (outsideLinks m n).Nodup := by
  simp [outsideLinks, List.nodup_append, List.nodup_ofFn, Function.Injective]

private theorem List.exists_ofFn_eq_append_cons_cons {α : Type*} {k : ℕ} (f : Fin (k + 1) → α)
    (i : Fin k) : ∃ B A, List.ofFn f = B ++ f i.castSucc :: f i.succ :: A := by
  have h1 : (i : ℕ) < (List.ofFn f).length := by simp only [List.length_ofFn]; omega
  have h2 : (i : ℕ) + 1 < (List.ofFn f).length := by simp
  refine ⟨(List.ofFn f).take i, (List.ofFn f).drop (i + 2), ?_⟩
  conv_lhs => rw [← List.take_append_drop i (List.ofFn f), List.drop_eq_getElem_cons h1,
    List.drop_eq_getElem_cons h2]
  simp only [List.getElem_ofFn]
  rfl

private theorem List.exists_append_left {α : Type*} {l : List α} {a b : α}
    (h : ∃ B A, l = B ++ a :: b :: A) (l₂ : List α) : ∃ B A, l ++ l₂ = B ++ a :: b :: A := by
  obtain ⟨B, A, rfl⟩ := h
  exact ⟨B, A ++ l₂, by simp⟩

private theorem List.exists_append_right {α : Type*} {l : List α} {a b : α}
    (h : ∃ B A, l = B ++ a :: b :: A) (l₁ : List α) : ∃ B A, l₁ ++ l = B ++ a :: b :: A := by
  obtain ⟨B, A, rfl⟩ := h
  exact ⟨l₁ ++ B, A, by simp⟩

private theorem List.exists_reverse {α : Type*} {l : List α} {a b : α}
    (h : ∃ B A, l = B ++ a :: b :: A) : ∃ B A, l.reverse = B ++ b :: a :: A := by
  obtain ⟨B, A, rfl⟩ := h
  exact ⟨A.reverse, B.reverse, by simp⟩

/-- `LGT.outsideLinks` with its four blocks associated to the right. -/
theorem outsideLinks_eq : outsideLinks m n =
    (List.ofFn fun i : Fin (m + 1) ↦ (.inr (.inl (.inr i)) : OpenRectangleLink m n)).reverse ++
      ((List.ofFn fun j : Fin (n + 1) ↦ (.inr (.inr (.inl j)) : OpenRectangleLink m n)).reverse ++
      (List.ofFn (fun i : Fin (m + 1) ↦ (.inr (.inr (.inr i)) : OpenRectangleLink m n)) ++
      List.ofFn (fun j : Fin (n + 1) ↦ (.inr (.inl (.inl j)) : OpenRectangleLink m n)))) := by
  simp only [outsideLinks, List.append_assoc]

/-- The links entering the bottom row at `i` and `i + 1` are adjacent in `LGT.outsideLinks`. -/
theorem outsideLinks_bottom (i : Fin m) : ∃ B A, outsideLinks m n =
    B ++ (.inr (.inr (.inr i.castSucc)) : OpenRectangleLink m n) ::
      .inr (.inr (.inr i.succ)) :: A := by
  rw [outsideLinks_eq]
  exact List.exists_append_right (List.exists_append_right (List.exists_append_left
    (List.exists_ofFn_eq_append_cons_cons _ i) _) _) _

/-- The links leaving the right column at `j` and `j + 1` are adjacent in `LGT.outsideLinks`. -/
theorem outsideLinks_right (j : Fin n) : ∃ B A, outsideLinks m n =
    B ++ (.inr (.inl (.inl j.castSucc)) : OpenRectangleLink m n) ::
      .inr (.inl (.inl j.succ)) :: A := by
  rw [outsideLinks_eq]
  exact List.exists_append_right (List.exists_append_right (List.exists_append_right
    (List.exists_ofFn_eq_append_cons_cons _ j) _) _) _

/-- The links leaving the top row at `i + 1` and `i` are adjacent in `LGT.outsideLinks`. -/
theorem outsideLinks_top (i : Fin m) : ∃ B A, outsideLinks m n =
    B ++ (.inr (.inl (.inr i.succ)) : OpenRectangleLink m n) ::
      .inr (.inl (.inr i.castSucc)) :: A := by
  rw [outsideLinks_eq]
  exact List.exists_append_left (List.exists_reverse
    (List.exists_ofFn_eq_append_cons_cons _ i)) _

/-- The links entering the left column at `j + 1` and `j` are adjacent in `LGT.outsideLinks`. -/
theorem outsideLinks_left (j : Fin n) : ∃ B A, outsideLinks m n =
    B ++ (.inr (.inr (.inl j.succ)) : OpenRectangleLink m n) ::
      .inr (.inr (.inl j.castSucc)) :: A := by
  rw [outsideLinks_eq]
  exact List.exists_append_right (List.exists_append_left (List.exists_reverse
    (List.exists_ofFn_eq_append_cons_cons _ j)) _) _

private theorem List.reverse_cons_append_cons {α : Type*} (l₁ l₂ : List α) (a b : α) :
    (a :: l₁).reverse ++ b :: l₂ = l₁.reverse ++ a :: b :: l₂ := by
  simp

private theorem List.concat_append_cons {α : Type*} (l₁ l₂ : List α) (a b : α) :
    l₁.concat a ++ b :: l₂ = l₁ ++ a :: b :: l₂ := by
  simp

/-- The links entering `(0, 0)` from the left and from below are adjacent in
`LGT.outsideLinks`. -/
theorem outsideLinks_bottomLeft : ∃ B A, outsideLinks m n =
    B ++ (.inr (.inr (.inl 0)) : OpenRectangleLink m n) :: .inr (.inr (.inr 0)) :: A := by
  rw [outsideLinks_eq, List.ofFn_succ (f := fun j : Fin (n + 1) ↦ (.inr (.inr (.inl j)) :
      OpenRectangleLink m n)),
    List.ofFn_succ (f := fun i : Fin (m + 1) ↦ (.inr (.inr (.inr i)) : OpenRectangleLink m n)),
    List.cons_append, List.reverse_cons_append_cons]
  exact List.exists_append_right ⟨_, _, rfl⟩ _

/-- The link entering `(m, 0)` from below and the link leaving it to the right are adjacent
in `LGT.outsideLinks`. -/
theorem outsideLinks_bottomRight : ∃ B A, outsideLinks m n =
    B ++ (.inr (.inr (.inr (Fin.last m))) : OpenRectangleLink m n) :: .inr (.inl (.inl 0)) ::
      A := by
  rw [outsideLinks_eq, List.ofFn_succ' (f := fun i : Fin (m + 1) ↦ (.inr (.inr (.inr i)) :
      OpenRectangleLink m n)),
    List.ofFn_succ (f := fun j : Fin (n + 1) ↦ (.inr (.inl (.inl j)) : OpenRectangleLink m n)),
    List.concat_append_cons]
  exact List.exists_append_right (List.exists_append_right ⟨_, _, rfl⟩ _) _

/-- The link leaving `(0, n)` upwards and the link entering it from the left are adjacent in
`LGT.outsideLinks`. -/
theorem outsideLinks_topLeft : ∃ B A, outsideLinks m n =
    B ++ (.inr (.inl (.inr 0)) : OpenRectangleLink m n) :: .inr (.inr (.inl (Fin.last n))) ::
      A := by
  rw [outsideLinks_eq, List.ofFn_succ (f := fun i : Fin (m + 1) ↦ (.inr (.inl (.inr i)) :
      OpenRectangleLink m n)),
    List.ofFn_succ' (f := fun j : Fin (n + 1) ↦ (.inr (.inr (.inl j)) : OpenRectangleLink m n)),
    List.concat_eq_append, List.reverse_concat, List.cons_append, List.reverse_cons_append_cons]
  exact ⟨_, _, rfl⟩

/-- The link leaving `(m, n)` upwards comes first in `LGT.outsideLinks`. -/
theorem outsideLinks_topRight : ∃ A, outsideLinks m n =
    (.inr (.inl (.inr (Fin.last m))) : OpenRectangleLink m n) :: A := by
  rw [outsideLinks_eq, List.ofFn_succ' (f := fun i : Fin (m + 1) ↦ (.inr (.inl (.inr i)) :
      OpenRectangleLink m n)), List.concat_eq_append, List.reverse_concat, List.cons_append]
  exact ⟨_, rfl⟩

/-- The link leaving `(m, n)` to the right comes last in `LGT.outsideLinks`. -/
theorem outsideLinks_last : ∃ B, outsideLinks m n =
    B ++ [(.inr (.inl (.inl (Fin.last n))) : OpenRectangleLink m n)] := by
  rw [outsideLinks_eq, List.ofFn_succ' (f := fun j : Fin (n + 1) ↦ (.inr (.inl (.inl j)) :
      OpenRectangleLink m n)), List.concat_eq_append, ← List.append_assoc, ← List.append_assoc,
    ← List.append_assoc]
  exact ⟨_, rfl⟩

namespace FermionElimination

variable (m n) in
/-- **The order of the links on the open rectangle**: at every vertex of the rectangle the order
`h, v, h', v'` of the source (right, up, left, down; `Ulocdef` and `VVdef`, lines 222–236,
Fig. 2a), the dangling links of Fig. 3a taking the place of the missing links of the rectangle,
and at the outside vertex the order `LGT.outsideLinks`. -/
def openOrder : LinkOrder (openRectangle m n) where
  links
    | none => outsideLinks m n
    | some x => [openRight x, openUp x, openLeft x, openDown x]
  mem_links_iff
    | none, ℓ => mem_outsideLinks_iff ℓ
    | some x, ℓ => openLinks_iff x ℓ
  nodup_links
    | none => nodup_outsideLinks
    | some x => nodup_openLinks x
  src_ne_dst := openRectangle_src_ne_dst

/-- The order at the outside vertex. -/
@[simp] theorem openOrder_links_none : (openOrder m n).links none = outsideLinks m n :=
  rfl

/-- The order at a vertex of the rectangle. -/
@[simp] theorem openOrder_links_some (x : Fin (m + 1) × Fin (n + 1)) :
    (openOrder m n).links (some x) = [openRight x, openUp x, openLeft x, openDown x] :=
  rfl

/-- The links of the sign factor of `ℓ` from the orders at its ends. -/
theorem LinkOrder.xiLinks_eq_of {V E : Type*} {Λ : Lattice V E} (O : LinkOrder Λ)
    [DecidableEq E] {ℓ : E} {x y : V} (hs : Λ.src ℓ = x) (hd : Λ.dst ℓ = y)
    {Bx Ax By Ay : List E} (hx : O.links x = Bx ++ ℓ :: Ax) (hy : O.links y = By ++ ℓ :: Ay) :
    O.xiLinks ℓ = Ax ++ Ay := by
  rw [LinkOrder.xiLinks, hs, hd, O.after_eq hx, O.after_eq hy]

/-- The crossings of a path of two links. -/
theorem listCrossings_two {ι : Type*} [DecidableEq ι] (L : ι → List ι) (a b : ι) :
    listCrossings L [a, b] = (L b).count a := by
  simp [listCrossings]

/-- The crossings of a path of three links. -/
theorem listCrossings_three {ι : Type*} [DecidableEq ι] (L : ι → List ι) (a b c : ι) :
    listCrossings L [a, b, c] = (L b ++ L c).count a + (L c).count b := by
  simp [listCrossings]

/-- The links of the sign factors at the bottom boundary plaquette `i` (`sgnfactors`, lines
244–255). -/
theorem openOrder_bottom_data (i : Fin m) : ∃ A : List (OpenRectangleLink m n),
    (openOrder m n).xiLinks (.inr (.inr (.inr i.castSucc))) = .inr (.inr (.inr i.succ)) :: A ∧
    (openOrder m n).xiLinks (.inl (.inl (i, 0))) = [openUp (i.castSucc, 0),
      openLeft (i.castSucc, 0), .inr (.inr (.inr i.castSucc)), .inr (.inr (.inr i.succ))] ∧
    (openOrder m n).xiLinks (.inr (.inr (.inr i.succ))) = A ∧
    (.inr (.inr (.inr i.castSucc)) : OpenRectangleLink m n) ∉ A ∧
    (.inl (.inl (i, 0)) : OpenRectangleLink m n) ∉ A ∧
    [.inl (.inl (i, 0)), openUp (i.castSucc, 0), openLeft (i.castSucc, 0),
      (.inr (.inr (.inr i.castSucc)) : OpenRectangleLink m n)].Nodup ∧
    (.inr (.inr (.inr i.succ)) : OpenRectangleLink m n) ∉ [openUp (i.castSucc, 0),
      openLeft (i.castSucc, 0), .inr (.inr (.inr i.castSucc))] := by
  obtain ⟨B, A, hn⟩ := outsideLinks_bottom (m := m) (n := n) i
  have nd := nodup_outsideLinks (m := m) (n := n)
  rw [hn] at nd
  have nd0 := nodup_openLinks (m := m) (n := n) (i.castSucc, 0)
  simp only [openRight_castSucc, openDown_zero] at nd0
  have hx0 := (openOrder m n).notMem_links (z := some (i.castSucc, 0))
    (ℓ := .inr (.inr (.inr i.succ))) (by simp [Lattice.withOutside])
    (by simp [Lattice.withOutside, Fin.ext_iff])
  simp only [openOrder_links_some, openRight_castSucc, openDown_zero] at hx0
  have hA : ∀ ℓ ∈ A, ℓ ∈ outsideLinks m n := fun ℓ h ↦ by rw [hn]; simp [h]
  have h0 : (openOrder m n).links (some (i.castSucc, 0)) = [.inl (.inl (i, 0)),
      openUp (i.castSucc, 0), openLeft (i.castSucc, 0), .inr (.inr (.inr i.castSucc))] := by
    simp
  have h1 : (openOrder m n).links (some (i.succ, 0)) = [openRight (i.succ, 0),
      openUp (i.succ, 0), .inl (.inl (i, 0)), .inr (.inr (.inr i.succ))] := by
    simp
  refine ⟨A, ?_, ?_, ?_, ?_, fun h ↦ ?_, nd0, fun h ↦ hx0 (List.mem_cons_of_mem _ h)⟩
  · rw [(openOrder m n).xiLinks_eq_of (x := none) (y := some (i.castSucc, 0)) rfl rfl
      (Bx := B) (by simpa using hn) (By := [_, _, _]) (Ay := []) (by rw [h0]; rfl)]
    simp
  · rw [(openOrder m n).xiLinks_eq_of (x := some (i.castSucc, 0)) (y := some (i.succ, 0))
      rfl rfl (Bx := []) (by rw [h0]; rfl) (By := [_, _]) (by rw [h1]; rfl)]
    rfl
  · rw [(openOrder m n).xiLinks_eq_of (x := none) (y := some (i.succ, 0)) rfl rfl
      (Bx := B ++ [_]) (by simpa using hn) (By := [_, _, _]) (Ay := []) (by rw [h1]; rfl)]
    simp
  · simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at nd
    tauto
  · simpa [mem_outsideLinks_iff, Lattice.withOutside] using hA _ h

/-- The links of the sign factors at the top boundary plaquette `i` (`sgnfactors`, lines
244–255). -/
theorem openOrder_top_data (i : Fin m) : ∃ A : List (OpenRectangleLink m n),
    (openOrder m n).xiLinks (.inl (.inl (i, Fin.last n))) = [.inr (.inl (.inr i.castSucc)),
      openLeft (i.castSucc, Fin.last n), openDown (i.castSucc, Fin.last n),
      openDown (i.succ, Fin.last n)] ∧
    (openOrder m n).xiLinks (.inr (.inl (.inr i.succ))) = .inl (.inl (i, Fin.last n)) ::
      openDown (i.succ, Fin.last n) :: .inr (.inl (.inr i.castSucc)) :: A ∧
    (openOrder m n).xiLinks (.inr (.inl (.inr i.castSucc))) =
      openLeft (i.castSucc, Fin.last n) :: openDown (i.castSucc, Fin.last n) :: A ∧
    (.inr (.inl (.inr i.succ)) : OpenRectangleLink m n) ∉ A ∧
    (.inl (.inl (i, Fin.last n)) : OpenRectangleLink m n) ∉ A ∧
    [.inl (.inl (i, Fin.last n)), .inr (.inl (.inr i.castSucc)),
      openLeft (i.castSucc, Fin.last n),
      (openDown (i.castSucc, Fin.last n) : OpenRectangleLink m n)].Nodup ∧
    [openRight (i.succ, Fin.last n), .inr (.inl (.inr i.succ)), .inl (.inl (i, Fin.last n)),
      (openDown (i.succ, Fin.last n) : OpenRectangleLink m n)].Nodup ∧
    (.inr (.inl (.inr i.succ)) : OpenRectangleLink m n) ∉
      [openLeft (i.castSucc, Fin.last n), openDown (i.castSucc, Fin.last n)] := by
  obtain ⟨B, A, hn⟩ := outsideLinks_top (m := m) (n := n) i
  have nd := nodup_outsideLinks (m := m) (n := n)
  rw [hn] at nd
  have h0 : (openOrder m n).links (some (i.castSucc, Fin.last n)) = [.inl (.inl (i, Fin.last n)),
      .inr (.inl (.inr i.castSucc)), openLeft (i.castSucc, Fin.last n),
      openDown (i.castSucc, Fin.last n)] := by
    simp
  have h1 : (openOrder m n).links (some (i.succ, Fin.last n)) = [openRight (i.succ, Fin.last n),
      .inr (.inl (.inr i.succ)), .inl (.inl (i, Fin.last n)), openDown (i.succ, Fin.last n)] := by
    simp
  have nd0 := (openOrder m n).nodup_links (some (i.castSucc, Fin.last n))
  have nd1 := (openOrder m n).nodup_links (some (i.succ, Fin.last n))
  have hx0 := (openOrder m n).notMem_links (z := some (i.castSucc, Fin.last n))
    (ℓ := .inr (.inl (.inr i.succ))) (by simp [Lattice.withOutside, Fin.ext_iff])
    (by simp [Lattice.withOutside])
  rw [h0] at nd0 hx0
  rw [h1] at nd1
  have hA : ∀ ℓ ∈ A, ℓ ∈ outsideLinks m n := fun ℓ h ↦ by rw [hn]; simp [h]
  refine ⟨A, ?_, ?_, ?_, ?_, fun h ↦ ?_, nd0, nd1,
    fun h ↦ hx0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))⟩
  · rw [(openOrder m n).xiLinks_eq_of (x := some (i.castSucc, Fin.last n))
      (y := some (i.succ, Fin.last n)) rfl rfl (Bx := []) (by rw [h0]; rfl) (By := [_, _])
      (by rw [h1]; rfl)]
    rfl
  · rw [(openOrder m n).xiLinks_eq_of (x := some (i.succ, Fin.last n)) (y := none) rfl rfl
      (Bx := [_]) (by rw [h1]; rfl) (By := B) (by simpa using hn)]
    rfl
  · rw [(openOrder m n).xiLinks_eq_of (x := some (i.castSucc, Fin.last n)) (y := none) rfl rfl
      (Bx := [_]) (by rw [h0]; rfl) (By := B ++ [_]) (by simpa using hn)]
    rfl
  · simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at nd
    tauto
  · simpa [mem_outsideLinks_iff, Lattice.withOutside] using hA _ h

/-- The links of the sign factors at the left boundary plaquette `j` (`sgnfactors`, lines
244–255). -/
theorem openOrder_left_data (j : Fin n) : ∃ A : List (OpenRectangleLink m n),
    (openOrder m n).xiLinks (.inr (.inr (.inl j.castSucc))) = A ++ [openDown (0, j.castSucc)] ∧
    (openOrder m n).xiLinks (.inl (.inr (0, j))) =
      [.inr (.inr (.inl j.castSucc)), openDown (0, j.castSucc)] ∧
    (openOrder m n).xiLinks (.inr (.inr (.inl j.succ))) =
      .inr (.inr (.inl j.castSucc)) :: (A ++ [.inl (.inr (0, j))]) ∧
    (.inr (.inr (.inl j.castSucc)) : OpenRectangleLink m n) ∉ A ∧
    (.inl (.inr (0, j)) : OpenRectangleLink m n) ∉ A ∧
    (.inr (.inr (.inl j.castSucc)) : OpenRectangleLink m n) ≠ openDown (0, j.castSucc) := by
  obtain ⟨B, A, hn⟩ := outsideLinks_left (m := m) (n := n) j
  have nd := nodup_outsideLinks (m := m) (n := n)
  rw [hn] at nd
  have h0 : (openOrder m n).links (some (0, j.castSucc)) = [openRight (0, j.castSucc),
      .inl (.inr (0, j)), .inr (.inr (.inl j.castSucc)), openDown (0, j.castSucc)] := by
    simp
  have h1 : (openOrder m n).links (some (0, j.succ)) = [openRight (0, j.succ),
      openUp (0, j.succ), .inr (.inr (.inl j.succ)), .inl (.inr (0, j))] := by
    simp
  have nd0 := (openOrder m n).nodup_links (some (0, j.castSucc))
  rw [h0] at nd0
  have hA : ∀ ℓ ∈ A, ℓ ∈ outsideLinks m n := fun ℓ h ↦ by rw [hn]; simp [h]
  refine ⟨A, ?_, ?_, ?_, ?_, fun h ↦ ?_, ?_⟩
  · rw [(openOrder m n).xiLinks_eq_of (x := none) (y := some (0, j.castSucc)) rfl rfl
      (Bx := B ++ [_]) (by simpa using hn) (By := [_, _]) (by rw [h0]; rfl)]
  · rw [(openOrder m n).xiLinks_eq_of (x := some (0, j.castSucc)) (y := some (0, j.succ))
      rfl rfl (Bx := [_]) (by rw [h0]; rfl) (By := [_, _, _]) (Ay := []) (by rw [h1]; rfl)]
    rfl
  · rw [(openOrder m n).xiLinks_eq_of (x := none) (y := some (0, j.succ)) rfl rfl
      (Bx := B) (by simpa using hn) (By := [_, _]) (by rw [h1]; rfl)]
    rfl
  · simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at nd
    tauto
  · simpa [mem_outsideLinks_iff, Lattice.withOutside] using hA _ h
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at nd0
    exact nd0.2.2.1

/-- The links of the sign factors at the right boundary plaquette `j` (`sgnfactors`, lines
244–255). -/
theorem openOrder_right_data (j : Fin n) : ∃ A : List (OpenRectangleLink m n),
    (openOrder m n).xiLinks (.inl (.inr (Fin.last m, j))) =
      [openLeft (Fin.last m, j.castSucc), openDown (Fin.last m, j.castSucc)] ∧
    (openOrder m n).xiLinks (.inr (.inl (.inl j.succ))) = openUp (Fin.last m, j.succ) ::
      openLeft (Fin.last m, j.succ) :: .inl (.inr (Fin.last m, j)) :: A ∧
    (openOrder m n).xiLinks (.inr (.inl (.inl j.castSucc))) = .inl (.inr (Fin.last m, j)) ::
      openLeft (Fin.last m, j.castSucc) :: openDown (Fin.last m, j.castSucc) ::
        .inr (.inl (.inl j.succ)) :: A ∧
    (.inr (.inl (.inl j.succ)) : OpenRectangleLink m n) ∉ A ∧
    (.inl (.inr (Fin.last m, j)) : OpenRectangleLink m n) ∉ A ∧
    [.inr (.inl (.inl j.castSucc)), .inl (.inr (Fin.last m, j)),
      openLeft (Fin.last m, j.castSucc),
      (openDown (Fin.last m, j.castSucc) : OpenRectangleLink m n)].Nodup ∧
    [.inr (.inl (.inl j.succ)), openUp (Fin.last m, j.succ), openLeft (Fin.last m, j.succ),
      (.inl (.inr (Fin.last m, j)) : OpenRectangleLink m n)].Nodup ∧
    (.inr (.inl (.inl j.succ)) : OpenRectangleLink m n) ∉
      [openLeft (Fin.last m, j.castSucc), openDown (Fin.last m, j.castSucc)] ∧
    (.inr (.inl (.inl j.castSucc)) : OpenRectangleLink m n) ∉
      [openUp (Fin.last m, j.succ), openLeft (Fin.last m, j.succ)] := by
  obtain ⟨B, A, hn⟩ := outsideLinks_right (m := m) (n := n) j
  have nd := nodup_outsideLinks (m := m) (n := n)
  rw [hn] at nd
  have h0 : (openOrder m n).links (some (Fin.last m, j.castSucc)) = [.inr (.inl (.inl j.castSucc)),
      .inl (.inr (Fin.last m, j)), openLeft (Fin.last m, j.castSucc),
      openDown (Fin.last m, j.castSucc)] := by
    simp
  have h1 : (openOrder m n).links (some (Fin.last m, j.succ)) = [.inr (.inl (.inl j.succ)),
      openUp (Fin.last m, j.succ), openLeft (Fin.last m, j.succ), .inl (.inr (Fin.last m, j))] := by
    simp
  have nd0 := (openOrder m n).nodup_links (some (Fin.last m, j.castSucc))
  have nd1 := (openOrder m n).nodup_links (some (Fin.last m, j.succ))
  have hx0 := (openOrder m n).notMem_links (z := some (Fin.last m, j.castSucc))
    (ℓ := .inr (.inl (.inl j.succ))) (by simp [Lattice.withOutside, Fin.ext_iff])
    (by simp [Lattice.withOutside])
  have hx1 := (openOrder m n).notMem_links (z := some (Fin.last m, j.succ))
    (ℓ := .inr (.inl (.inl j.castSucc))) (by simp [Lattice.withOutside, Fin.ext_iff])
    (by simp [Lattice.withOutside])
  rw [h0] at nd0 hx0
  rw [h1] at nd1 hx1
  have hA : ∀ ℓ ∈ A, ℓ ∈ outsideLinks m n := fun ℓ h ↦ by rw [hn]; simp [h]
  refine ⟨A, ?_, ?_, ?_, ?_, fun h ↦ ?_, nd0, nd1,
    fun h ↦ hx0 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)), fun h ↦ hx1 ?_⟩
  · rw [(openOrder m n).xiLinks_eq_of (x := some (Fin.last m, j.castSucc))
      (y := some (Fin.last m, j.succ)) rfl rfl (Bx := [_]) (by rw [h0]; rfl)
      (By := [_, _, _]) (Ay := []) (by rw [h1]; rfl)]
    rfl
  · rw [(openOrder m n).xiLinks_eq_of (x := some (Fin.last m, j.succ)) (y := none) rfl rfl
      (Bx := []) (by rw [h1]; rfl) (By := B ++ [_]) (by simpa using hn)]
    rfl
  · rw [(openOrder m n).xiLinks_eq_of (x := some (Fin.last m, j.castSucc)) (y := none) rfl rfl
      (Bx := []) (by rw [h0]; rfl) (By := B) (by simpa using hn)]
    rfl
  · simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at nd
    tauto
  · simpa [mem_outsideLinks_iff, Lattice.withOutside] using hA _ h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    tauto

/-- The links of the sign factors at the corner plaquette at `(0, 0)` (`sgnfactors`,
lines 244–255). -/
theorem openOrder_bottomLeft_data : ∃ A : List (OpenRectangleLink m n),
    (openOrder m n).xiLinks (.inr (.inr (.inl 0))) = .inr (.inr (.inr 0)) ::
      (A ++ [.inr (.inr (.inr 0))]) ∧
    (openOrder m n).xiLinks (.inr (.inr (.inr 0))) = A ∧
    (.inr (.inr (.inl 0)) : OpenRectangleLink m n) ∉ A := by
  obtain ⟨B, A, hn⟩ := outsideLinks_bottomLeft (m := m) (n := n)
  have nd := nodup_outsideLinks (m := m) (n := n)
  rw [hn] at nd
  have h0 : (openOrder m n).links (some (0, 0)) = [openRight (0, 0), openUp (0, 0),
      .inr (.inr (.inl 0)), .inr (.inr (.inr 0))] := by
    simp
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [(openOrder m n).xiLinks_eq_of (x := none) (y := some (0, 0)) rfl rfl
      (Bx := B) (by simpa using hn) (By := [_, _]) (by rw [h0]; rfl)]
    rfl
  · rw [(openOrder m n).xiLinks_eq_of (x := none) (y := some (0, 0)) rfl rfl
      (Bx := B ++ [_]) (by simpa using hn) (By := [_, _, _]) (Ay := []) (by rw [h0]; rfl)]
    simp
  · simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at nd
    tauto

/-- The links of the sign factors at the corner plaquette at `(m, 0)` (`sgnfactors`,
lines 244–255). -/
theorem openOrder_bottomRight_data : ∃ A : List (OpenRectangleLink m n),
    (openOrder m n).xiLinks (.inr (.inr (.inr (Fin.last m)))) = .inr (.inl (.inl 0)) :: A ∧
    (openOrder m n).xiLinks (.inr (.inl (.inl 0))) = openUp (Fin.last m, 0) ::
      openLeft (Fin.last m, 0) :: .inr (.inr (.inr (Fin.last m))) :: A ∧
    (.inr (.inr (.inr (Fin.last m))) : OpenRectangleLink m n) ∉ A ∧
    [.inr (.inl (.inl 0)), openUp (Fin.last m, 0), openLeft (Fin.last m, 0),
      (.inr (.inr (.inr (Fin.last m))) : OpenRectangleLink m n)].Nodup := by
  obtain ⟨B, A, hn⟩ := outsideLinks_bottomRight (m := m) (n := n)
  have nd := nodup_outsideLinks (m := m) (n := n)
  rw [hn] at nd
  have h0 : (openOrder m n).links (some (Fin.last m, 0)) = [.inr (.inl (.inl 0)),
      openUp (Fin.last m, 0), openLeft (Fin.last m, 0), .inr (.inr (.inr (Fin.last m)))] := by
    simp
  have nd0 := (openOrder m n).nodup_links (some (Fin.last m, 0))
  rw [h0] at nd0
  refine ⟨A, ?_, ?_, ?_, nd0⟩
  · rw [(openOrder m n).xiLinks_eq_of (x := none) (y := some (Fin.last m, 0)) rfl rfl
      (Bx := B) (by simpa using hn) (By := [_, _, _]) (Ay := []) (by rw [h0]; rfl)]
    simp
  · rw [(openOrder m n).xiLinks_eq_of (x := some (Fin.last m, 0)) (y := none) rfl rfl
      (Bx := []) (by rw [h0]; rfl) (By := B ++ [_]) (by simpa using hn)]
    rfl
  · simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at nd
    tauto

/-- The links of the sign factors at the corner plaquette at `(0, n)` (`sgnfactors`,
lines 244–255). -/
theorem openOrder_topLeft_data : ∃ A : List (OpenRectangleLink m n),
    (openOrder m n).xiLinks (.inr (.inr (.inl (Fin.last n)))) =
      A ++ [openDown (0, Fin.last n)] ∧
    (openOrder m n).xiLinks (.inr (.inl (.inr 0))) = .inr (.inr (.inl (Fin.last n))) ::
      openDown (0, Fin.last n) :: .inr (.inr (.inl (Fin.last n))) :: A ∧
    (.inr (.inr (.inl (Fin.last n))) : OpenRectangleLink m n) ∉ A ∧
    (.inr (.inr (.inl (Fin.last n))) : OpenRectangleLink m n) ≠ openDown (0, Fin.last n) := by
  obtain ⟨B, A, hn⟩ := outsideLinks_topLeft (m := m) (n := n)
  have nd := nodup_outsideLinks (m := m) (n := n)
  rw [hn] at nd
  have h0 : (openOrder m n).links (some (0, Fin.last n)) = [openRight (0, Fin.last n),
      .inr (.inl (.inr 0)), .inr (.inr (.inl (Fin.last n))), openDown (0, Fin.last n)] := by
    simp
  have nd0 := (openOrder m n).nodup_links (some (0, Fin.last n))
  rw [h0] at nd0
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · rw [(openOrder m n).xiLinks_eq_of (x := none) (y := some (0, Fin.last n)) rfl rfl
      (Bx := B ++ [_]) (by simpa using hn) (By := [_, _]) (by rw [h0]; rfl)]
  · rw [(openOrder m n).xiLinks_eq_of (x := some (0, Fin.last n)) (y := none) rfl rfl
      (Bx := [_]) (by rw [h0]; rfl) (By := B) (by simpa using hn)]
    rfl
  · simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at nd
    tauto
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at nd0
    exact nd0.2.2.1

/-- The links of the sign factors at the corner plaquette at `(m, n)` (`sgnfactors`,
lines 244–255). -/
theorem openOrder_topRight_data : ∃ A : List (OpenRectangleLink m n),
    outsideLinks m n = .inr (.inl (.inr (Fin.last m))) :: A ∧
    (openOrder m n).xiLinks (.inr (.inl (.inl (Fin.last n)))) = [.inr (.inl (.inr (Fin.last m))),
      openLeft (Fin.last m, Fin.last n), openDown (Fin.last m, Fin.last n)] ∧
    (openOrder m n).xiLinks (.inr (.inl (.inr (Fin.last m)))) =
      openLeft (Fin.last m, Fin.last n) :: openDown (Fin.last m, Fin.last n) :: A ∧
    A.Nodup ∧ (.inr (.inl (.inl (Fin.last n))) : OpenRectangleLink m n) ∈ A ∧
    (.inr (.inl (.inl (Fin.last n))) : OpenRectangleLink m n) ∉
      [openLeft (Fin.last m, Fin.last n), openDown (Fin.last m, Fin.last n)] := by
  obtain ⟨A, hn⟩ := outsideLinks_topRight (m := m) (n := n)
  obtain ⟨B, hl⟩ := outsideLinks_last (m := m) (n := n)
  have nd := nodup_outsideLinks (m := m) (n := n)
  have h0 : (openOrder m n).links (some (Fin.last m, Fin.last n)) =
      [.inr (.inl (.inl (Fin.last n))), .inr (.inl (.inr (Fin.last m))),
        openLeft (Fin.last m, Fin.last n), openDown (Fin.last m, Fin.last n)] := by
    simp
  have nd0 := (openOrder m n).nodup_links (some (Fin.last m, Fin.last n))
  rw [h0] at nd0
  have hmem : (.inr (.inl (.inl (Fin.last n))) : OpenRectangleLink m n) ∈ A := by
    have h : (.inr (.inl (.inl (Fin.last n))) : OpenRectangleLink m n) ∈ outsideLinks m n := by
      rw [hl]; simp
    rw [hn] at h
    simpa using h
  refine ⟨A, hn, ?_, ?_, ?_, hmem, ?_⟩
  · rw [(openOrder m n).xiLinks_eq_of (x := some (Fin.last m, Fin.last n)) (y := none) rfl rfl
      (Bx := []) (by rw [h0]; rfl) (By := B) (Ay := []) (by simpa using hl)]
    simp
  · rw [(openOrder m n).xiLinks_eq_of (x := some (Fin.last m, Fin.last n)) (y := none) rfl rfl
      (Bx := [_]) (by rw [h0]; rfl) (By := []) (by simpa using hn)]
    rfl
  · rw [hn] at nd
    exact (List.nodup_cons.1 nd).2
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at nd0 ⊢
    exact ⟨nd0.1.2.1, nd0.1.2.2⟩

/-- **The coefficient of the bottom boundary plaquette** `i`, the path from the outside vertex
along the links entering `(i, 0)` and `(i + 1, 0)` from below, is `i`: one crossing of sign
factors, `(-i)^3` and one link followed backwards. Source: arXiv:1805.05347, `Urtrans`
(lines 244–255) and appendix B (lines 584–615). -/
theorem openOrder_pathCoeff_bottom (i : Fin m) :
    (openOrder m n).pathCoeff (openRectanglePlaquette (.bottom i)).2 = Complex.I := by
  obtain ⟨A, -, h2, h3, hA1, hAa, nd0, hx⟩ := openOrder_bottom_data (m := m) (n := n) i
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at nd0 hx
  rw [LinkOrder.pathCoeff]
  change (-1 : ℂ) ^ listCrossings _ [_, _, _] * (-Complex.I) ^ 3 * (-1) ^ 1 = _
  rw [listCrossings_three, h2, h3]
  simp [List.count_eq_zero_of_not_mem, hA1, hAa, nd0, hx]
  linear_combination (-Complex.I) * Complex.I_sq

/-- **The coefficient of the top boundary plaquette** `i`, the path from `(i, n)` to the right
and back along the links leaving the top row at `i + 1` and `i`, is `i`. -/
theorem openOrder_pathCoeff_top (i : Fin m) :
    (openOrder m n).pathCoeff (openRectanglePlaquette (.top i)).2 = Complex.I := by
  obtain ⟨A, -, h2, h3, hA1, hAa, nd0, nd1, hx⟩ := openOrder_top_data (m := m) (n := n) i
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at nd0 nd1 hx
  rw [LinkOrder.pathCoeff, show listCrossings (openOrder m n).xiLinks
      (openRectanglePlaquette (.top i)).2.linkList = 1 by
    change listCrossings _ [_, _, _] = 1
    rw [listCrossings_three, h2, h3]
    simp [List.count_eq_zero_of_not_mem, hA1, hAa, nd0, nd1, hx]]
  change (-1 : ℂ) ^ 1 * (-Complex.I) ^ 3 * (-1) ^ 1 = _
  linear_combination (-Complex.I) * Complex.I_sq

/-- **The coefficient of the left boundary plaquette** `j`, the path from the outside vertex
along the links entering `(0, j)` and `(0, j + 1)` from the left, is `i`. -/
theorem openOrder_pathCoeff_left (j : Fin n) :
    (openOrder m n).pathCoeff (openRectanglePlaquette (.left j)).2 = Complex.I := by
  obtain ⟨A, -, h2, h3, hA1, hAa, hne⟩ := openOrder_left_data (m := m) (n := n) j
  rw [LinkOrder.pathCoeff, show listCrossings (openOrder m n).xiLinks
      (openRectanglePlaquette (.left j)).2.linkList = 3 by
    change listCrossings _ [_, _, _] = 3
    rw [listCrossings_three, h2, h3]
    simp [List.count_eq_zero_of_not_mem, hA1, hAa, Ne.symm hne]]
  change (-1 : ℂ) ^ 3 * (-Complex.I) ^ 3 * (-1) ^ 1 = _
  linear_combination (-Complex.I) * Complex.I_sq

/-- **The coefficient of the right boundary plaquette** `j`, the path from `(m, j)` up and back
along the links leaving the right column at `j + 1` and `j`, is `i`. -/
theorem openOrder_pathCoeff_right (j : Fin n) :
    (openOrder m n).pathCoeff (openRectanglePlaquette (.right j)).2 = Complex.I := by
  obtain ⟨A, -, h2, h3, hA1, hAa, nd0, nd1, hx, -⟩ := openOrder_right_data (m := m) (n := n) j
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at nd0 nd1 hx
  rw [LinkOrder.pathCoeff, show listCrossings (openOrder m n).xiLinks
      (openRectanglePlaquette (.right j)).2.linkList = 3 by
    change listCrossings _ [_, _, _] = 3
    rw [listCrossings_three, h2, h3]
    simp [List.count_eq_zero_of_not_mem, hA1, hAa, nd0, nd1, Ne.symm hx.1, Ne.symm hx.2]]
  change (-1 : ℂ) ^ 3 * (-Complex.I) ^ 3 * (-1) ^ 1 = _
  linear_combination (-Complex.I) * Complex.I_sq

/-- **The coefficient of the corner plaquette at `(0, 0)`** is `1`. -/
theorem openOrder_pathCoeff_bottomLeft :
    (openOrder m n).pathCoeff (openRectanglePlaquette .bottomLeft).2 = 1 := by
  obtain ⟨A, -, h2, hA⟩ := openOrder_bottomLeft_data (m := m) (n := n)
  rw [LinkOrder.pathCoeff, show listCrossings (openOrder m n).xiLinks
      (openRectanglePlaquette .bottomLeft).2.linkList = 0 by
    change listCrossings _ [_, _] = 0
    rw [listCrossings_two, h2]
    simp [List.count_eq_zero_of_not_mem, hA]]
  change (-1 : ℂ) ^ 0 * (-Complex.I) ^ 2 * (-1) ^ 1 = _
  linear_combination (-1 : ℂ) * Complex.I_sq

/-- **The coefficient of the corner plaquette at `(m, 0)`** is `1`. -/
theorem openOrder_pathCoeff_bottomRight :
    (openOrder m n).pathCoeff (openRectanglePlaquette .bottomRight).2 = 1 := by
  obtain ⟨A, -, h2, hA, nd0⟩ := openOrder_bottomRight_data (m := m) (n := n)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or, or_false] at nd0
  rw [LinkOrder.pathCoeff, show listCrossings (openOrder m n).xiLinks
      (openRectanglePlaquette .bottomRight).2.linkList = 1 by
    change listCrossings _ [_, _] = 1
    rw [listCrossings_two, h2]
    simp [List.count_eq_zero_of_not_mem, hA, nd0]]
  change (-1 : ℂ) ^ 1 * (-Complex.I) ^ 2 * (-1) ^ 0 = _
  linear_combination (-1 : ℂ) * Complex.I_sq

/-- **The coefficient of the corner plaquette at `(0, n)`** is `-1`. -/
theorem openOrder_pathCoeff_topLeft :
    (openOrder m n).pathCoeff (openRectanglePlaquette .topLeft).2 = -1 := by
  obtain ⟨A, -, h2, hA, hne⟩ := openOrder_topLeft_data (m := m) (n := n)
  rw [LinkOrder.pathCoeff, show listCrossings (openOrder m n).xiLinks
      (openRectanglePlaquette .topLeft).2.linkList = 2 by
    change listCrossings _ [_, _] = 2
    rw [listCrossings_two, h2]
    simp [List.count_eq_zero_of_not_mem, hA, Ne.symm hne]]
  change (-1 : ℂ) ^ 2 * (-Complex.I) ^ 2 * (-1) ^ 0 = _
  linear_combination Complex.I_sq

/-- **The coefficient of the corner plaquette at `(m, n)`** is `-1`. -/
theorem openOrder_pathCoeff_topRight :
    (openOrder m n).pathCoeff (openRectanglePlaquette .topRight).2 = -1 := by
  obtain ⟨A, -, -, h2, hnd, hA, hx⟩ := openOrder_topRight_data (m := m) (n := n)
  simp only [List.mem_cons, List.not_mem_nil, not_or, or_false] at hx
  rw [LinkOrder.pathCoeff, show listCrossings (openOrder m n).xiLinks
      (openRectanglePlaquette .topRight).2.linkList = 1 by
    change listCrossings _ [_, _] = 1
    rw [listCrossings_two, h2]
    simp only [List.count_cons, beq_iff_eq, Ne.symm hx.1, Ne.symm hx.2, ite_false, add_zero]
    exact @List.count_eq_one_of_mem _ instBEqOfDecidableEq _ _ _ hnd hA]
  change (-1 : ℂ) ^ 1 * (-Complex.I) ^ 2 * (-1) ^ 1 = _
  linear_combination Complex.I_sq

/-- The order at the four corners of a plaquette of the rectangle, in the form of
`LGT.FermionElimination.LinkOrder.plaquette_xiLinks`. -/
theorem openOrder_links_bulk (p : Fin m × Fin n) :
    (openOrder m n).links (some (p.1.castSucc, p.2.castSucc)) =
        .inl (.inl (p.1, p.2.castSucc)) :: .inl (.inr (p.1.castSucc, p.2)) ::
          [openLeft (p.1.castSucc, p.2.castSucc), openDown (p.1.castSucc, p.2.castSucc)] ∧
      (openOrder m n).links (some (p.1.succ, p.2.castSucc)) =
        [openRight (p.1.succ, p.2.castSucc)] ++ .inl (.inr (p.1.succ, p.2)) ::
          .inl (.inl (p.1, p.2.castSucc)) :: [openDown (p.1.succ, p.2.castSucc)] ∧
      (openOrder m n).links (some (p.1.succ, p.2.succ)) =
        [openRight (p.1.succ, p.2.succ), openUp (p.1.succ, p.2.succ)] ++
          [.inl (.inl (p.1, p.2.succ)), .inl (.inr (p.1.succ, p.2))] ∧
      (openOrder m n).links (some (p.1.castSucc, p.2.succ)) =
        .inl (.inl (p.1, p.2.succ)) :: ([openUp (p.1.castSucc, p.2.succ),
          openLeft (p.1.castSucc, p.2.succ)] ++ [.inl (.inr (p.1.castSucc, p.2))]) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- Opposite corners of a plaquette of the rectangle are distinct. -/
theorem openPlaquette_corners_ne (p : Fin m × Fin n) :
    (some (p.1.castSucc, p.2.castSucc) : Option (Fin (m + 1) × Fin (n + 1))) ≠
        some (p.1.succ, p.2.succ) ∧
      (some (p.1.succ, p.2.castSucc) : Option (Fin (m + 1) × Fin (n + 1))) ≠
        some (p.1.castSucc, p.2.succ) := by
  constructor <;> simp [Prod.ext_iff, Fin.ext_iff]

/-- **The coefficient of a bulk plaquette of the open rectangle is `1`**: two crossings, `(-i)^4`
and two links followed backwards, as for the plaquettes of the closed rectangle. -/
theorem openOrder_pathCoeff_bulk (p : Fin m × Fin n) :
    (openOrder m n).pathCoeff (openRectanglePlaquette (.bulk p)).2 = 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := openOrder_links_bulk p
  obtain ⟨h₀₂, h₁₃⟩ := openPlaquette_corners_ne p
  have hk := (openOrder m n).listCrossings_plaquette
    (a := .inl (.inl (p.1, p.2.castSucc))) (b := .inl (.inr (p.1.succ, p.2)))
    (c := .inl (.inl (p.1, p.2.succ))) (d := .inl (.inr (p.1.castSucc, p.2)))
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ h₀₂ h₁₃ h₀ h₁ h₂ h₃
  rw [LinkOrder.pathCoeff]
  change (-1 : ℂ) ^ listCrossings _ [_, _, _, _] * (-Complex.I) ^ 4 * (-1) ^ 2 = 1
  rw [hk, neg_pow Complex.I, Complex.I_pow_four]
  norm_num

namespace Setup

variable {R : Type*} [Ring R] (S : Setup (openOrder m n) R)

/-- **The sign factor of the bottom boundary plaquette** `i` is `ξ = P_{v'} P_e P_f`, with `v'` the
link entering `(i, 0)` from below and `e`, `f` the links up from and into `(i, 0)` from the left.
Source: arXiv:1805.05347, `sgnfactors` (lines 244–255). -/
theorem pathXi_openBottom (i : Fin m) :
    S.pathXi (openRectanglePlaquette (.bottom i)).2 =
      S.P (.inr (.inr (.inr i.castSucc))) * S.P (openUp (i.castSucc, 0)) *
        S.P (openLeft (i.castSucc, 0)) := by
  obtain ⟨A, h1, h2, h3, -⟩ := openOrder_bottom_data (m := m) (n := n) i
  rw [Setup.pathXi]
  change (([_, _, _].flatMap _).map _).prod = _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h1, h2, h3]
  rw [show S.P (.inr (.inr (.inr i.castSucc))) * S.P (openUp (i.castSucc, 0)) *
      S.P (openLeft (i.castSucc, 0)) = ([.inr (.inr (.inr i.castSucc)), openUp (i.castSucc, 0),
        openLeft (i.castSucc, 0)].map S.P).prod by simp [mul_assoc]]
  refine S.parity.prod_map_eq_of_perm (D := .inr (.inr (.inr i.succ)) :: A) ?_
  rw [← Multiset.coe_eq_coe]
  simp only [List.cons_append, ← Multiset.coe_add, ← Multiset.cons_coe,
    ← Multiset.singleton_add]
  abel

/-- **The sign factor of the top boundary plaquette** `i` is `P_a`, with `a` the link from `(i, n)`
to `(i + 1, n)`. Source: arXiv:1805.05347, `sgnfactors` (lines 244–255). -/
theorem pathXi_openTop (i : Fin m) :
    S.pathXi (openRectanglePlaquette (.top i)).2 = S.P (.inl (.inl (i, Fin.last n))) := by
  obtain ⟨A, h1, h2, h3, -⟩ := openOrder_top_data (m := m) (n := n) i
  rw [Setup.pathXi]
  change (([_, _, _].flatMap _).map _).prod = _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h1, h2, h3]
  rw [show S.P (.inl (.inl (i, Fin.last n))) = ([.inl (.inl (i, Fin.last n))].map S.P).prod by
    simp]
  refine S.parity.prod_map_eq_of_perm (D := .inr (.inl (.inr i.castSucc)) ::
    openLeft (i.castSucc, Fin.last n) :: openDown (i.castSucc, Fin.last n) ::
      openDown (i.succ, Fin.last n) :: A) ?_
  rw [← Multiset.coe_eq_coe]
  simp only [List.cons_append, List.nil_append, ← Multiset.coe_add, ← Multiset.cons_coe,
    ← Multiset.singleton_add]
  abel

/-- **The sign factor of the left boundary plaquette** `j` is `P_a`, with `a` the link from `(0, j)`
to `(0, j + 1)`. Source: arXiv:1805.05347, `sgnfactors` (lines 244–255). -/
theorem pathXi_openLeft (j : Fin n) :
    S.pathXi (openRectanglePlaquette (.left j)).2 = S.P (.inl (.inr (0, j))) := by
  obtain ⟨A, h1, h2, h3, -⟩ := openOrder_left_data (m := m) (n := n) j
  rw [Setup.pathXi]
  change (([_, _, _].flatMap _).map _).prod = _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h1, h2, h3]
  rw [show S.P (.inl (.inr (0, j))) = ([.inl (.inr (0, j))].map S.P).prod by simp]
  refine S.parity.prod_map_eq_of_perm
    (D := openDown (0, j.castSucc) :: .inr (.inr (.inl j.castSucc)) :: A) ?_
  rw [← Multiset.coe_eq_coe]
  simp only [List.cons_append, List.nil_append, ← Multiset.coe_add, ← Multiset.cons_coe,
    ← Multiset.singleton_add]
  abel

/-- **The sign factor of the right boundary plaquette** `j` is `P_r P_e P_f`, with `r` the link
leaving `(m, j + 1)` to the right and `e`, `f` the links up from and into `(m, j + 1)` from the
left. Source: arXiv:1805.05347, `sgnfactors` (lines 244–255). -/
theorem pathXi_openRight (j : Fin n) :
    S.pathXi (openRectanglePlaquette (.right j)).2 =
      S.P (.inr (.inl (.inl j.succ))) * S.P (openUp (Fin.last m, j.succ)) *
        S.P (openLeft (Fin.last m, j.succ)) := by
  obtain ⟨A, h1, h2, h3, -⟩ := openOrder_right_data (m := m) (n := n) j
  rw [Setup.pathXi]
  change (([_, _, _].flatMap _).map _).prod = _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h1, h2, h3]
  rw [show S.P (.inr (.inl (.inl j.succ))) * S.P (openUp (Fin.last m, j.succ)) *
      S.P (openLeft (Fin.last m, j.succ)) = ([.inr (.inl (.inl j.succ)),
        openUp (Fin.last m, j.succ), openLeft (Fin.last m, j.succ)].map S.P).prod by
    simp [mul_assoc]]
  refine S.parity.prod_map_eq_of_perm (D := .inl (.inr (Fin.last m, j)) ::
    openLeft (Fin.last m, j.castSucc) :: openDown (Fin.last m, j.castSucc) :: A) ?_
  rw [← Multiset.coe_eq_coe]
  simp only [List.cons_append, List.nil_append, ← Multiset.coe_add, ← Multiset.cons_coe,
    ← Multiset.singleton_add]
  abel

/-- **The sign factor of the corner plaquette at `(0, 0)`** is `1`. Source: arXiv:1805.05347,
`sgnfactors` (lines 244–255). -/
theorem pathXi_openBottomLeft : S.pathXi (openRectanglePlaquette .bottomLeft).2 = 1 := by
  obtain ⟨A, h1, h2, -⟩ := openOrder_bottomLeft_data (m := m) (n := n)
  rw [Setup.pathXi]
  change (([_, _].flatMap _).map _).prod = _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h1, h2]
  refine (S.parity.prod_map_eq_of_perm (l' := []) (D := .inr (.inr (.inr 0)) :: A) ?_).trans
    (by simp)
  rw [← Multiset.coe_eq_coe]
  simp only [List.cons_append, List.nil_append, ← Multiset.coe_add, ← Multiset.cons_coe,
    ← Multiset.singleton_add]
  abel

/-- **The sign factor of the corner plaquette at `(m, 0)`** is `P_a P_b P_e P_f`, with `a` the link
entering `(m, 0)` from below, `b` the link leaving it to the right and `e`, `f` the links up from
and into `(m, 0)` from the left. Source: arXiv:1805.05347, `sgnfactors` (lines 244–255). -/
theorem pathXi_openBottomRight :
    S.pathXi (openRectanglePlaquette .bottomRight).2 =
      S.P (.inr (.inr (.inr (Fin.last m)))) * S.P (.inr (.inl (.inl 0))) *
        S.P (openUp (Fin.last m, 0)) * S.P (openLeft (Fin.last m, 0)) := by
  obtain ⟨A, h1, h2, -⟩ := openOrder_bottomRight_data (m := m) (n := n)
  rw [Setup.pathXi]
  change (([_, _].flatMap _).map _).prod = _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h1, h2]
  rw [show S.P (.inr (.inr (.inr (Fin.last m)))) * S.P (.inr (.inl (.inl 0))) *
      S.P (openUp (Fin.last m, 0)) * S.P (openLeft (Fin.last m, 0)) =
        ([.inr (.inr (.inr (Fin.last m))), .inr (.inl (.inl 0)), openUp (Fin.last m, 0),
          openLeft (Fin.last m, 0)].map S.P).prod by
    simp [mul_assoc]]
  refine S.parity.prod_map_eq_of_perm (D := A) ?_
  rw [← Multiset.coe_eq_coe]
  simp only [List.cons_append, List.nil_append, ← Multiset.coe_add, ← Multiset.cons_coe,
    ← Multiset.singleton_add]
  abel

/-- **The sign factor of the corner plaquette at `(0, n)`** is `1`. Source: arXiv:1805.05347,
`sgnfactors` (lines 244–255). -/
theorem pathXi_openTopLeft : S.pathXi (openRectanglePlaquette .topLeft).2 = 1 := by
  obtain ⟨A, h1, h2, -⟩ := openOrder_topLeft_data (m := m) (n := n)
  rw [Setup.pathXi]
  change (([_, _].flatMap _).map _).prod = _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h1, h2]
  refine (S.parity.prod_map_eq_of_perm (l' := [])
    (D := openDown (0, Fin.last n) :: .inr (.inr (.inl (Fin.last n))) :: A) ?_).trans (by simp)
  rw [← Multiset.coe_eq_coe]
  simp only [List.cons_append, List.nil_append, ← Multiset.coe_add, ← Multiset.cons_coe,
    ← Multiset.singleton_add]
  abel

/-- **The sign factor of the corner plaquette at `(m, n)`** is the product of the operators `P` of
all the dangling links. Source: arXiv:1805.05347, `sgnfactors` (lines 244–255). -/
theorem pathXi_openTopRight :
    S.pathXi (openRectanglePlaquette .topRight).2 = ((outsideLinks m n).map S.P).prod := by
  obtain ⟨A, hn, h1, h2, -⟩ := openOrder_topRight_data (m := m) (n := n)
  rw [Setup.pathXi, hn]
  change (([_, _].flatMap _).map _).prod = _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h1, h2]
  refine S.parity.prod_map_eq_of_perm
    (D := [openLeft (Fin.last m, Fin.last n), openDown (Fin.last m, Fin.last n)]) ?_
  rw [← Multiset.coe_eq_coe]
  simp only [List.cons_append, List.nil_append, ← Multiset.coe_add, ← Multiset.cons_coe,
    ← Multiset.singleton_add]
  abel

/-- **The sign factor of a bulk plaquette of the open rectangle** is `ξ_p = P_a P_b P_e P_f`, with
the labels of Fig. 2d, at every plaquette of the rectangle: at the upper and left boundary `e`
and `f` are dangling links. Source: arXiv:1805.05347, `HBtr` (lines 294–301) and Fig. 2d. -/
theorem pathXi_openBulk (p : Fin m × Fin n) :
    S.pathXi (openRectanglePlaquette (.bulk p)).2 =
      S.P (.inl (.inl (p.1, p.2.castSucc))) * S.P (.inl (.inr (p.1.succ, p.2))) *
        S.P (openUp (p.1.castSucc, p.2.succ)) * S.P (openLeft (p.1.castSucc, p.2.succ)) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := openOrder_links_bulk p
  obtain ⟨h₀₂, h₁₃⟩ := openPlaquette_corners_ne p
  rw [Setup.pathXi]
  change (([_, _, _, _].flatMap _).map _).prod = _
  rw [(openOrder m n).prod_xiLinks_plaquette S.parity
    (a := .inl (.inl (p.1, p.2.castSucc))) (b := .inl (.inr (p.1.succ, p.2)))
    (c := .inl (.inl (p.1, p.2.succ))) (d := .inl (.inr (p.1.castSucc, p.2)))
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ h₀₂ h₁₃ h₀ h₁ h₂ h₃]
  simp [mul_assoc]

end Setup

end FermionElimination

/-! ### The transformed dual Gauss law on the open rectangle -/

namespace Z2Extension

variable {E Q : Type*} [Ring Q] [Algebra ℂ Q] (q : E → Qubit →ₐ[ℂ] Q)
  (hq : Pairwise fun e e' ↦ ∀ a b, Commute (q e a) (q e' b))

/-- `i X_e (∏_M X) A Z_e W = A Y_e W ∏_M X` when `∏_M X` commutes with `A`, `Z_e` and `W`, and
`X_e` commutes with `A`. -/
theorem smul_pauliX_mul_mul_pauliZ (e : E) {XM A W : Q} (hXA : Commute (q e pauliX) A)
    (hMA : Commute XM A) (hMZ : Commute XM (q e pauliZ)) (hMW : Commute XM W) :
    Complex.I • (q e pauliX * XM * (A * (q e pauliZ * W))) = A * (q e pauliY * W * XM) := by
  rw [pauliY_eq, map_smul, map_mul]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  congr 1
  rw [← mul_assoc XM A, hMA.eq, mul_assoc A, ← mul_assoc (q e pauliX) A, hXA.eq, mul_assoc A,
    ← mul_assoc XM, hMZ.eq, mul_assoc, hMW.eq]

/-- `i X_e (∏_M X) Z_e W = Y_e W ∏_M X` when `∏_M X` commutes with `Z_e` and `W`. -/
theorem smul_pauliX_mul_pauliZ (e : E) {XM W : Q} (hMZ : Commute XM (q e pauliZ))
    (hMW : Commute XM W) :
    Complex.I • (q e pauliX * XM * (q e pauliZ * W)) = q e pauliY * W * XM := by
  simpa using smul_pauliX_mul_mul_pauliZ q e (Commute.one_right _) (Commute.one_right _) hMZ hMW

include hq in
/-- `∏_M X` commutes with `Z_e` for `e ∉ M`. -/
theorem commute_prod_pauliX {M : List E} {e : E} (he : e ∉ M) :
    Commute (M.map fun e' ↦ q e' pauliX).prod (q e pauliZ) :=
  Commute.list_prod_left _ _ fun y hy ↦ by
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 hy
    exact hq (fun h ↦ he (by subst h; exact he')) _ _

include hq in
/-- `X_a X_b (∏_M X) Z_a Z_b = -Y_a Y_b ∏_M X` for distinct `a`, `b` and `∏_M X` commuting
with `Z_a`, `Z_b`. -/
theorem pauliX_pauliZ_pair {a b : E} {XM : Q} (hab : a ≠ b) (hMa : Commute XM (q a pauliZ))
    (hMb : Commute XM (q b pauliZ)) :
    q a pauliX * (q b pauliX * XM) * (q a pauliZ * q b pauliZ) =
      -(q a pauliY * q b pauliY * XM) := by
  have hba : q b pauliX * q a pauliZ = q a pauliZ * q b pauliX := hq (Ne.symm hab) _ _
  rw [pauliY_eq, map_smul, map_smul, map_mul, map_mul]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I, neg_one_smul, mul_assoc]
  rw [(hMa.mul_right hMb).eq]
  simp only [mul_assoc]
  rw [← mul_assoc (q b pauliX), hba]
  simp only [neg_mul, neg_neg, mul_assoc]

end Z2Extension

namespace GaugeSystem

open FermionElimination Z2Extension

section General

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (GS : GaugeSystem Λ D AL AM 𝒜) {τ : ∀ v, AM v}
  (hJW : ∀ v, (GS.matter v).IsJWString (τ v)) {Q : Type*} [Ring Q] [Algebra ℂ Q]
  (q : E → Qubit →ₐ[ℂ] Q) (hq : Pairwise fun e e' ↦ ∀ a b, Commute (q e a) (q e' b))
  [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The transformed dual Gauss law along a closed path whose sign factor is `ξ_p = ∏_M P`,
written with one operator `Op = c_p (∏_M X) ∏_{ℓ ∈ p} Z_ℓ` of the qubits. -/
theorem z2Extension_gauss3_iff_of_pathXi (O : LinkOrder Λ) {x : V} (p : Λ.Path x x)
    {M : List E} (hξ : (GS.z2EliminationSetup hJW q hq O).pathXi p =
      (M.map (GS.z2EliminationSetup hJW q hq O).P).prod)
    {Op : Q} (hOp : O.pathCoeff p • ((M.map fun e ↦ q e pauliX).prod * zString q p) = Op)
    {Ψ : AuxAlgebra (𝒜 ⊗[ℂ] Q) V E}
    (hΨ : ∀ ℓ, (GS.z2EliminationSetup hJW q hq O).ffDag ℓ * Ψ = Ψ) :
    physEmb (𝒜 ⊗[ℂ] Q) V E (1 ⊗ₜ Op) *
        (↑(GS.z2EliminationSetup hJW q hq O).globalUnit * Ψ) =
        ↑(GS.z2EliminationSetup hJW q hq O).globalUnit * Ψ ↔
      physEmb (𝒜 ⊗[ℂ] Q) V E (1 ⊗ₜ zString q p) * Ψ = Ψ := by
  have hmul : ∀ a b : Q, physEmb (𝒜 ⊗[ℂ] Q) V E (1 ⊗ₜ (a * b)) =
      physEmb (𝒜 ⊗[ℂ] Q) V E (1 ⊗ₜ a) * physEmb (𝒜 ⊗[ℂ] Q) V E (1 ⊗ₜ b) := fun a b ↦ by
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hM : ∀ M : List E, (M.map (GS.z2EliminationSetup hJW q hq O).P).prod =
      physEmb (𝒜 ⊗[ℂ] Q) V E (1 ⊗ₜ (M.map fun e ↦ q e pauliX).prod) := by
    intro M
    induction M with
    | nil => rw [List.map_nil, List.prod_nil, List.map_nil, List.prod_nil,
        ← Algebra.TensorProduct.one_def, map_one]
    | cons e M ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, hmul,
        z2EliminationSetup_P]
  rw [← GS.z2Extension_gauss3_transformed_iff hJW q hq O p hΨ, hξ, hM, ← hOp,
    TensorProduct.tmul_smul, map_smul, smul_mul_assoc, hmul]

/-- The transformed dual Gauss law along a closed path, as in
`LGT.GaugeSystem.z2Extension_gauss3_iff_of_pathXi`, when `c_p (∏_M X) ∏_{ℓ ∈ p} Z_ℓ = -Op`. -/
theorem z2Extension_gauss3_neg_iff_of_pathXi (O : LinkOrder Λ) {x : V} (p : Λ.Path x x)
    {M : List E} (hξ : (GS.z2EliminationSetup hJW q hq O).pathXi p =
      (M.map (GS.z2EliminationSetup hJW q hq O).P).prod)
    {Op : Q} (hOp : O.pathCoeff p • ((M.map fun e ↦ q e pauliX).prod * zString q p) = -Op)
    {Ψ : AuxAlgebra (𝒜 ⊗[ℂ] Q) V E}
    (hΨ : ∀ ℓ, (GS.z2EliminationSetup hJW q hq O).ffDag ℓ * Ψ = Ψ) :
    physEmb (𝒜 ⊗[ℂ] Q) V E (1 ⊗ₜ Op) *
        (↑(GS.z2EliminationSetup hJW q hq O).globalUnit * Ψ) =
        -(↑(GS.z2EliminationSetup hJW q hq O).globalUnit * Ψ) ↔
      physEmb (𝒜 ⊗[ℂ] Q) V E (1 ⊗ₜ zString q p) * Ψ = Ψ := by
  rw [← GS.z2Extension_gauss3_iff_of_pathXi hJW q hq O p hξ hOp hΨ, TensorProduct.tmul_neg,
    map_neg, neg_mul, neg_eq_iff_eq_neg]

end General

section OpenRectangle

variable {G : Type*} [Group G] {N : Type*} [Fintype N] [DecidableEq N] {D : G →* Matrix N N ℂ}
  {m k : ℕ} {AL : OpenRectangleLink m k → Type*} {AM : Option (Fin (m + 1) × Fin (k + 1)) → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (GS : GaugeSystem (openRectangle m k) D AL AM 𝒜)
  {τ : ∀ v, AM v} (hJW : ∀ v, (GS.matter v).IsJWString (τ v)) {Q : Type*} [Ring Q]
  [Algebra ℂ Q] (q : OpenRectangleLink m k → Qubit →ₐ[ℂ] Q)
  (hq : Pairwise fun e e' ↦ ∀ a b, Commute (q e a) (q e' b))
  {Ψ : AuxAlgebra (𝒜 ⊗[ℂ] Q) (Option (Fin (m + 1) × Fin (k + 1))) (OpenRectangleLink m k)}

/-- **The transformed dual Gauss law at the bottom boundary plaquette** `i` of the open rectangle:
with `l`, `r` the links entering `(i, 0)` and `(i + 1, 0)` from below, `a` the link from `(i, 0)` to
`(i + 1, 0)` and `e`, `f` the links up from and into `(i, 0)` from the left, for `Ψ` in the vacuum
of the modes of type II and `Ψ̃ = 𝒰 Ψ`, `Z_l Z_a Z_r Ψ = Ψ` holds if and only if `Y_l Z_a Z_r X_e
X_f Ψ̃ = Ψ̃`. Source: arXiv:1805.05347, `Gauss3` (lines 399–405) and lines 407–411, "similarly at
the other ones". -/
theorem z2Extension_gauss3_openBottom_iff (i : Fin m)
    (hΨ : ∀ ℓ, (GS.z2EliminationSetup hJW q hq (openOrder m k)).ffDag ℓ * Ψ = Ψ) :
    physEmb (𝒜 ⊗[ℂ] Q) (Option (Fin (m + 1) × Fin (k + 1))) (OpenRectangleLink m k)
        (1 ⊗ₜ (q (.inr (.inr (.inr i.castSucc))) pauliY *
        q (.inl (.inl (i, 0))) pauliZ * q (.inr (.inr (.inr i.succ))) pauliZ *
        q (openUp (i.castSucc, 0)) pauliX * q (openLeft (i.castSucc, 0)) pauliX)) *
        (↑(GS.z2EliminationSetup hJW q hq (openOrder m k)).globalUnit * Ψ) =
        ↑(GS.z2EliminationSetup hJW q hq (openOrder m k)).globalUnit * Ψ ↔
      physEmb (𝒜 ⊗[ℂ] Q) (Option (Fin (m + 1) × Fin (k + 1))) (OpenRectangleLink m k)
        (1 ⊗ₜ zString q (openRectanglePlaquette (.bottom i)).2) * Ψ = Ψ := by
  obtain ⟨A, -, -, -, -, -, nd0, hx⟩ := openOrder_bottom_data (m := m) (n := k) i
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd0 hx
  refine GS.z2Extension_gauss3_iff_of_pathXi hJW q hq (openOrder m k) _
    (M := [.inr (.inr (.inr i.castSucc)), openUp (i.castSucc, 0), openLeft (i.castSucc, 0)])
    (by rw [Setup.pathXi_openBottom]; simp [mul_assoc]) ?_ hΨ
  rw [openOrder_pathCoeff_bottom]
  change Complex.I • (q _ pauliX * ([openUp (i.castSucc, 0), openLeft (i.castSucc, 0)].map
    fun e ↦ q e pauliX).prod * (q _ pauliZ * (q _ pauliZ * (q _ pauliZ * 1)))) = _
  refine (smul_pauliX_mul_pauliZ q _ ?_ ?_).trans ?_
  · exact commute_prod_pauliX q hq (by grind)
  · exact (commute_prod_pauliX q hq (by grind)).mul_right
      ((commute_prod_pauliX q hq (by grind)).mul_right
        (Commute.one_right _))
  · simp [mul_assoc]

/-- **The transformed dual Gauss law at the top boundary plaquette** `i` of the open rectangle: with
`a` the link from `(i, n)` to `(i + 1, n)` and `t`, `t'` the links leaving `(i + 1, n)` and `(i, n)`
upwards, for `Ψ` in the vacuum of the modes of type II and `Ψ̃ = 𝒰 Ψ`, `Z_a Z_t Z_{t'} Ψ = Ψ` holds
if and only if `Y_a Z_t Z_{t'} Ψ̃ = Ψ̃`. Source: arXiv:1805.05347, `Gauss3` (lines 399–405) and
lines 407–411. -/
theorem z2Extension_gauss3_openTop_iff (i : Fin m)
    (hΨ : ∀ ℓ, (GS.z2EliminationSetup hJW q hq (openOrder m k)).ffDag ℓ * Ψ = Ψ) :
    physEmb (𝒜 ⊗[ℂ] Q) (Option (Fin (m + 1) × Fin (k + 1))) (OpenRectangleLink m k)
        (1 ⊗ₜ (q (.inl (.inl (i, Fin.last k))) pauliY *
        q (.inr (.inl (.inr i.succ))) pauliZ * q (.inr (.inl (.inr i.castSucc))) pauliZ)) *
        (↑(GS.z2EliminationSetup hJW q hq (openOrder m k)).globalUnit * Ψ) =
        ↑(GS.z2EliminationSetup hJW q hq (openOrder m k)).globalUnit * Ψ ↔
      physEmb (𝒜 ⊗[ℂ] Q) (Option (Fin (m + 1) × Fin (k + 1))) (OpenRectangleLink m k)
        (1 ⊗ₜ zString q (openRectanglePlaquette (.top i)).2) * Ψ = Ψ := by
  refine GS.z2Extension_gauss3_iff_of_pathXi hJW q hq (openOrder m k) _
    (M := [.inl (.inl (i, Fin.last k))]) (by rw [Setup.pathXi_openTop]; simp) ?_ hΨ
  rw [openOrder_pathCoeff_top]
  change Complex.I • (q _ pauliX * 1 * (q _ pauliZ * (q _ pauliZ * (q _ pauliZ * 1)))) = _
  rw [smul_pauliX_mul_pauliZ q _ (Commute.one_left _) (Commute.one_left _)]
  simp [mul_assoc]

/-- **The transformed dual Gauss law at the left boundary plaquette** `j` of the open rectangle:
with `l`, `l'` the links entering `(0, j)` and `(0, j + 1)` from the left and `a` the link from `(0,
j)` to `(0, j + 1)`, for `Ψ` in the vacuum of the modes of type II and `Ψ̃ = 𝒰 Ψ`, `Z_l Z_a Z_{l'} Ψ
= Ψ` holds if and only if `Z_l Y_a Z_{l'} Ψ̃ = Ψ̃`. Source: arXiv:1805.05347, `Gauss3` (lines
399–405) and lines 407–411. -/
theorem z2Extension_gauss3_openLeft_iff (j : Fin k)
    (hΨ : ∀ ℓ, (GS.z2EliminationSetup hJW q hq (openOrder m k)).ffDag ℓ * Ψ = Ψ) :
    physEmb (𝒜 ⊗[ℂ] Q) (Option (Fin (m + 1) × Fin (k + 1))) (OpenRectangleLink m k)
        (1 ⊗ₜ (q (.inr (.inr (.inl j.castSucc))) pauliZ *
        q (.inl (.inr (0, j))) pauliY * q (.inr (.inr (.inl j.succ))) pauliZ)) *
        (↑(GS.z2EliminationSetup hJW q hq (openOrder m k)).globalUnit * Ψ) =
        ↑(GS.z2EliminationSetup hJW q hq (openOrder m k)).globalUnit * Ψ ↔
      physEmb (𝒜 ⊗[ℂ] Q) (Option (Fin (m + 1) × Fin (k + 1))) (OpenRectangleLink m k)
        (1 ⊗ₜ zString q (openRectanglePlaquette (.left j)).2) * Ψ = Ψ := by
  refine GS.z2Extension_gauss3_iff_of_pathXi hJW q hq (openOrder m k) _
    (M := [.inl (.inr (0, j))]) (by rw [Setup.pathXi_openLeft]; simp) ?_ hΨ
  rw [openOrder_pathCoeff_left]
  change Complex.I • (q _ pauliX * 1 * (q _ pauliZ * (q _ pauliZ * (q _ pauliZ * 1)))) = _
  refine (smul_pauliX_mul_mul_pauliZ q _ (hq (by simp) _ _) (Commute.one_left _)
    (Commute.one_left _) (Commute.one_left _)).trans ?_
  simp [mul_assoc]

/-- **The transformed dual Gauss law at the right boundary plaquette** `j` of the open rectangle:
with `a` the link from `(m, j)` to `(m, j + 1)`, `r`, `r'` the links leaving `(m, j + 1)` and `(m,
j)` to the right and `e`, `f` the links up from and into `(m, j + 1)` from the left, for `Ψ` in the
vacuum of the modes of type II and `Ψ̃ = 𝒰 Ψ`, `Z_a Z_r Z_{r'} Ψ = Ψ` holds if and only if `Z_a Y_r
Z_{r'} X_e X_f Ψ̃ = Ψ̃`. Source: arXiv:1805.05347, `Gauss3` (lines 399–405) and lines 407–411. -/
theorem z2Extension_gauss3_openRight_iff (j : Fin k)
    (hΨ : ∀ ℓ, (GS.z2EliminationSetup hJW q hq (openOrder m k)).ffDag ℓ * Ψ = Ψ) :
    physEmb (𝒜 ⊗[ℂ] Q) (Option (Fin (m + 1) × Fin (k + 1))) (OpenRectangleLink m k)
        (1 ⊗ₜ (q (.inl (.inr (Fin.last m, j))) pauliZ *
        q (.inr (.inl (.inl j.succ))) pauliY * q (.inr (.inl (.inl j.castSucc))) pauliZ *
        q (openUp (Fin.last m, j.succ)) pauliX * q (openLeft (Fin.last m, j.succ)) pauliX)) *
        (↑(GS.z2EliminationSetup hJW q hq (openOrder m k)).globalUnit * Ψ) =
        ↑(GS.z2EliminationSetup hJW q hq (openOrder m k)).globalUnit * Ψ ↔
      physEmb (𝒜 ⊗[ℂ] Q) (Option (Fin (m + 1) × Fin (k + 1))) (OpenRectangleLink m k)
        (1 ⊗ₜ zString q (openRectanglePlaquette (.right j)).2) * Ψ = Ψ := by
  obtain ⟨A, -, -, -, -, -, -, nd1, -, hx⟩ := openOrder_right_data (m := m) (n := k) j
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd1 hx
  refine GS.z2Extension_gauss3_iff_of_pathXi hJW q hq (openOrder m k) _
    (M := [.inr (.inl (.inl j.succ)), openUp (Fin.last m, j.succ), openLeft (Fin.last m, j.succ)])
    (by rw [Setup.pathXi_openRight]; simp [mul_assoc]) ?_ hΨ
  rw [openOrder_pathCoeff_right]
  change Complex.I • (q _ pauliX * ([openUp (Fin.last m, j.succ),
    openLeft (Fin.last m, j.succ)].map fun e ↦ q e pauliX).prod *
      (q _ pauliZ * (q _ pauliZ * (q _ pauliZ * 1)))) = _
  refine (smul_pauliX_mul_mul_pauliZ q _ (hq (by simp) _ _) ?_ ?_ ?_).trans ?_
  · exact commute_prod_pauliX q hq (by grind)
  · exact commute_prod_pauliX q hq (by grind)
  · exact (commute_prod_pauliX q hq (by grind)).mul_right
      (Commute.one_right _)
  · simp [mul_assoc]

/-- **The transformed dual Gauss law at the corner plaquette at `(0, 0)`**: with `l`, `d` the links
entering `(0, 0)` from the left and from below, for `Ψ` in the vacuum of the modes of type II and
`Ψ̃ = 𝒰 Ψ`, `Z_l Z_d Ψ = Ψ` holds if and only if `Z_l Z_d Ψ̃ = Ψ̃`. Source: arXiv:1805.05347,
`Gauss3` (lines 399–405) and lines 407–411. -/
theorem z2Extension_gauss3_openBottomLeft_iff
    (hΨ : ∀ ℓ, (GS.z2EliminationSetup hJW q hq (openOrder m k)).ffDag ℓ * Ψ = Ψ) :
    physEmb (𝒜 ⊗[ℂ] Q) (Option (Fin (m + 1) × Fin (k + 1))) (OpenRectangleLink m k)
        (1 ⊗ₜ (q (.inr (.inr (.inl 0))) pauliZ * q (.inr (.inr (.inr 0))) pauliZ)) *
        (↑(GS.z2EliminationSetup hJW q hq (openOrder m k)).globalUnit * Ψ) =
        ↑(GS.z2EliminationSetup hJW q hq (openOrder m k)).globalUnit * Ψ ↔
      physEmb (𝒜 ⊗[ℂ] Q) (Option (Fin (m + 1) × Fin (k + 1))) (OpenRectangleLink m k)
        (1 ⊗ₜ zString q (openRectanglePlaquette .bottomLeft).2) * Ψ = Ψ := by
  refine GS.z2Extension_gauss3_iff_of_pathXi hJW q hq (openOrder m k) _ (M := [])
    (by rw [Setup.pathXi_openBottomLeft]; simp) ?_ hΨ
  rw [openOrder_pathCoeff_bottomLeft]
  change (1 : ℂ) • (1 * (q _ pauliZ * (q _ pauliZ * 1))) = _
  simp

/-- **The transformed dual Gauss law at the corner plaquette at `(m, 0)`**: with `d` the link
entering `(m, 0)` from below, `r` the link leaving it to the right and `e`, `f` the links up from
and into `(m, 0)` from the left, for `Ψ` in the vacuum of the modes of type II and `Ψ̃ = 𝒰 Ψ`, `Z_d
Z_r Ψ = Ψ` holds if and only if `Y_d Y_r X_e X_f Ψ̃ = -Ψ̃`. Source: arXiv:1805.05347, `Gauss3`
(lines 399–405) and lines 407–411. -/
theorem z2Extension_gauss3_openBottomRight_iff
    (hΨ : ∀ ℓ, (GS.z2EliminationSetup hJW q hq (openOrder m k)).ffDag ℓ * Ψ = Ψ) :
    physEmb (𝒜 ⊗[ℂ] Q) (Option (Fin (m + 1) × Fin (k + 1))) (OpenRectangleLink m k)
        (1 ⊗ₜ (q (.inr (.inr (.inr (Fin.last m)))) pauliY *
        q (.inr (.inl (.inl 0))) pauliY * q (openUp (Fin.last m, 0)) pauliX *
        q (openLeft (Fin.last m, 0)) pauliX)) *
        (↑(GS.z2EliminationSetup hJW q hq (openOrder m k)).globalUnit * Ψ) =
        -(↑(GS.z2EliminationSetup hJW q hq (openOrder m k)).globalUnit * Ψ) ↔
      physEmb (𝒜 ⊗[ℂ] Q) (Option (Fin (m + 1) × Fin (k + 1))) (OpenRectangleLink m k)
        (1 ⊗ₜ zString q (openRectanglePlaquette .bottomRight).2) * Ψ = Ψ := by
  obtain ⟨A, -, -, -, nd0⟩ := openOrder_bottomRight_data (m := m) (n := k)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd0
  refine GS.z2Extension_gauss3_neg_iff_of_pathXi hJW q hq (openOrder m k) _
    (M := [.inr (.inr (.inr (Fin.last m))), .inr (.inl (.inl 0)), openUp (Fin.last m, 0),
      openLeft (Fin.last m, 0)])
    (by rw [Setup.pathXi_openBottomRight]; simp [mul_assoc]) ?_ hΨ
  rw [openOrder_pathCoeff_bottomRight]
  change (1 : ℂ) • (q _ pauliX * (q _ pauliX * ([openUp (Fin.last m, 0),
    openLeft (Fin.last m, 0)].map fun e ↦ q e pauliX).prod) * (q _ pauliZ * (q _ pauliZ * 1))) = _
  rw [one_smul, mul_one]
  refine (pauliX_pauliZ_pair q hq (by simp) ?_ ?_).trans ?_
  · exact commute_prod_pauliX q hq (by grind)
  · exact commute_prod_pauliX q hq (by grind)
  · simp [mul_assoc]

/-- **The transformed dual Gauss law at the corner plaquette at `(0, n)`**: with `l` the link
entering `(0, n)` from the left and `t` the link leaving it upwards, for `Ψ` in the vacuum of the
modes of type II and `Ψ̃ = 𝒰 Ψ`, `Z_l Z_t Ψ = Ψ` holds if and only if `Z_l Z_t Ψ̃ = -Ψ̃`. Source:
arXiv:1805.05347, `Gauss3` (lines 399–405) and lines 407–411. -/
theorem z2Extension_gauss3_openTopLeft_iff
    (hΨ : ∀ ℓ, (GS.z2EliminationSetup hJW q hq (openOrder m k)).ffDag ℓ * Ψ = Ψ) :
    physEmb (𝒜 ⊗[ℂ] Q) (Option (Fin (m + 1) × Fin (k + 1))) (OpenRectangleLink m k)
        (1 ⊗ₜ (q (.inr (.inr (.inl (Fin.last k)))) pauliZ * q (.inr (.inl (.inr 0))) pauliZ)) *
        (↑(GS.z2EliminationSetup hJW q hq (openOrder m k)).globalUnit * Ψ) =
        -(↑(GS.z2EliminationSetup hJW q hq (openOrder m k)).globalUnit * Ψ) ↔
      physEmb (𝒜 ⊗[ℂ] Q) (Option (Fin (m + 1) × Fin (k + 1))) (OpenRectangleLink m k)
        (1 ⊗ₜ zString q (openRectanglePlaquette .topLeft).2) * Ψ = Ψ := by
  refine GS.z2Extension_gauss3_neg_iff_of_pathXi hJW q hq (openOrder m k) _ (M := [])
    (by rw [Setup.pathXi_openTopLeft]; simp) ?_ hΨ
  rw [openOrder_pathCoeff_topLeft]
  change (-1 : ℂ) • (1 * (q _ pauliZ * (q _ pauliZ * 1))) = _
  simp

/-- **The transformed dual Gauss law at the corner plaquette at `(m, n)`**: with `r` the link
leaving `(m, n)` to the right and `t` the link leaving it upwards, for `Ψ` in the vacuum of the
modes of type II and `Ψ̃ = 𝒰 Ψ`, `Z_r Z_t Ψ = Ψ` holds if and only if `(∏_ℓ X_ℓ) Z_r Z_t Ψ̃ = -Ψ̃`,
the product over all the dangling links. This law is not local: the order at the outside vertex is
broken at this corner (see the module docstring). It follows from the others, since the product of
all the plaquette paths is trivial. Source: arXiv:1805.05347, `Gauss3` (lines 399–405) and lines
407–411. -/
theorem z2Extension_gauss3_openTopRight_iff
    (hΨ : ∀ ℓ, (GS.z2EliminationSetup hJW q hq (openOrder m k)).ffDag ℓ * Ψ = Ψ) :
    physEmb (𝒜 ⊗[ℂ] Q) (Option (Fin (m + 1) × Fin (k + 1))) (OpenRectangleLink m k)
        (1 ⊗ₜ (((outsideLinks m k).map fun e ↦ q e pauliX).prod *
        q (.inr (.inl (.inl (Fin.last k)))) pauliZ * q (.inr (.inl (.inr (Fin.last m)))) pauliZ)) *
        (↑(GS.z2EliminationSetup hJW q hq (openOrder m k)).globalUnit * Ψ) =
        -(↑(GS.z2EliminationSetup hJW q hq (openOrder m k)).globalUnit * Ψ) ↔
      physEmb (𝒜 ⊗[ℂ] Q) (Option (Fin (m + 1) × Fin (k + 1))) (OpenRectangleLink m k)
        (1 ⊗ₜ zString q (openRectanglePlaquette .topRight).2) * Ψ = Ψ := by
  refine GS.z2Extension_gauss3_neg_iff_of_pathXi hJW q hq (openOrder m k) _
    (M := outsideLinks m k) (Setup.pathXi_openTopRight _) ?_ hΨ
  rw [openOrder_pathCoeff_topRight]
  change (-1 : ℂ) • (((outsideLinks m k).map fun e ↦ q e pauliX).prod *
    (q _ pauliZ * (q _ pauliZ * 1))) = _
  simp [mul_assoc]

/-- **`Y_a Y_b Z_c Z_d X_e X_f Ψ̃ = -Ψ̃` at every plaquette of the rectangle**: for the plaquette
with lower left corner `(i, j)`, with the labels of Fig. 2d (`a` from `(i, j)` to `(i + 1, j)`, `b`
from `(i + 1, j)` to `(i + 1, j + 1)`, `c` from `(i, j + 1)` to `(i + 1, j + 1)`, `d` from `(i, j)`
to `(i, j + 1)`, and `e`, `f` the links up from and into `(i, j + 1)` from the left, dangling links
at the upper and left boundary), for `Ψ` in the vacuum of the modes of type II and `Ψ̃ = 𝒰 Ψ`, `Z_a
Z_b Z_c Z_d Ψ = Ψ` holds if and only if `Y_a Y_b Z_c Z_d X_e X_f Ψ̃ = -Ψ̃`. Source:
arXiv:1805.05347, lines 407–411. -/
theorem z2Extension_gauss3_openBulk_iff (p : Fin m × Fin k)
    (hΨ : ∀ ℓ, (GS.z2EliminationSetup hJW q hq (openOrder m k)).ffDag ℓ * Ψ = Ψ) :
    physEmb (𝒜 ⊗[ℂ] Q) (Option (Fin (m + 1) × Fin (k + 1))) (OpenRectangleLink m k)
        (1 ⊗ₜ (q (.inl (.inl (p.1, p.2.castSucc))) pauliY *
        q (.inl (.inr (p.1.succ, p.2))) pauliY * q (.inl (.inl (p.1, p.2.succ))) pauliZ *
        q (.inl (.inr (p.1.castSucc, p.2))) pauliZ * q (openUp (p.1.castSucc, p.2.succ)) pauliX *
        q (openLeft (p.1.castSucc, p.2.succ)) pauliX)) *
        (↑(GS.z2EliminationSetup hJW q hq (openOrder m k)).globalUnit * Ψ) =
        -(↑(GS.z2EliminationSetup hJW q hq (openOrder m k)).globalUnit * Ψ) ↔
      physEmb (𝒜 ⊗[ℂ] Q) (Option (Fin (m + 1) × Fin (k + 1))) (OpenRectangleLink m k)
        (1 ⊗ₜ zString q (openRectanglePlaquette (.bulk p)).2) * Ψ = Ψ := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := openOrder_links_bulk (m := m) (n := k) p
  obtain ⟨h₀₂, h₁₃⟩ := openPlaquette_corners_ne (m := m) (n := k) p
  obtain ⟨hab, ha, hb, hc, hd⟩ := (openOrder m k).plaquette_notMem
    (a := .inl (.inl (p.1, p.2.castSucc))) (b := .inl (.inr (p.1.succ, p.2)))
    (c := .inl (.inl (p.1, p.2.succ))) (d := .inl (.inr (p.1.castSucc, p.2)))
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ h₀₂ h₁₃ h₀ h₁ h₂ h₃
  refine GS.z2Extension_gauss3_neg_iff_of_pathXi hJW q hq (openOrder m k) _
    (M := [.inl (.inl (p.1, p.2.castSucc)), .inl (.inr (p.1.succ, p.2)),
      openUp (p.1.castSucc, p.2.succ), openLeft (p.1.castSucc, p.2.succ)])
    (by rw [Setup.pathXi_openBulk]; simp [mul_assoc]) ?_ hΨ
  rw [openOrder_pathCoeff_bulk]
  change (1 : ℂ) • (q _ pauliX * (q _ pauliX * ([openUp (p.1.castSucc, p.2.succ),
    openLeft (p.1.castSucc, p.2.succ)].map fun e ↦ q e pauliX).prod) *
      (q _ pauliZ * (q _ pauliZ * (q _ pauliZ * (q _ pauliZ * 1))))) = _
  rw [one_smul, mul_one, ← mul_assoc (q _ pauliX), pauliX_pauliZ_plaquette q hq hab ha hb hc hd]
  simp [mul_assoc]

end OpenRectangle

end GaugeSystem

end LGT
