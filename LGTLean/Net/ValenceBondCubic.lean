/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ValenceBondIndependence
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Tactic.FinCases

/-!
# Valence bond states of graphs of degree at most three

Let `G` be a finite graph in which every site has at most three neighbours. If `G` contains neither
the complete graph `K₄` nor the complete bipartite graph `K₃,₃`, the valence bond states of its
dimer coverings are linearly independent
(`ManyBody.ValenceBond.linearIndependent_ket_of_degree_le_three`). In a graph of degree at most
three a copy of `K₄` or `K₃,₃` is a connected component, so for connected graphs these are the only
two exceptions. The states of both are linearly dependent
(`ManyBody.ValenceBond.not_linearIndependent_ket_top`,
`ManyBody.ValenceBond.not_linearIndependent_ket_bipartite`): for `K₄` this is the Plücker relation,
and for `K₃,₃` it says that the `3 × 3` matrix of the brackets has determinant zero, since it has
rank two.

The theorem contains the pieces and the tori of the honeycomb lattice without double edges, except
the torus with six sites, which is `K₃,₃`, and the fullerenes and the star lattice. These lattices
are treated one at a time in arXiv:1101.1621v4.

## Proof

Let a relation be given, and let `A` be a set of sites on which all coverings in the relation agree.
Consider the graph `H` on the other sites.

* If the removal of any edge of `H` disconnects its ends, there is one covering only, by the parity
  of the number of sites on one side of the edge.
* Otherwise `H` has a cycle. Take a shortest one. It has no chord. If two of its sites have a common
  outer neighbour, it has three or four sites, since otherwise there is a shorter cycle.
  It is a cell in the sense of `ManyBody.ValenceBond.Cell`, except in two cases: three sites with
  one common neighbour, which form a `K₄`, and four sites where both pairs of opposite sites have a
  common neighbour. In the second case these six sites form a `K₃,₃` without an edge, and another
  cycle of four sites in it is a cell. By `ManyBody.ValenceBond.Cell.sum_filter_eq_zero` the
  relation holds separately for the coverings that agree on the cell, and `A` can be enlarged.

The file mentions no gauge theory and is to be moved to QICLean.

## Main results

* `ManyBody.ValenceBond.exists_cell`: a graph of this kind with a cycle has a cell.
* `ManyBody.ValenceBond.linearIndependent_ket_of_degree_le_three`.
* `ManyBody.ValenceBond.linearIndependent_ket_of_five_le_egirth`: the special case without cycles of
  three or four sites.
* `ManyBody.ValenceBond.not_linearIndependent_ket_top`,
  `ManyBody.ValenceBond.not_linearIndependent_ket_bipartite`: the two exceptions.
-/

open Finset

noncomputable section

namespace ManyBody.ValenceBond

variable {V : Type*} {H : SimpleGraph V}

/-! ### Edges that disconnect their ends -/

/-- A finite set with an involution without fixed points has an even number of elements. -/
theorem even_card_of_involution {A : Finset V} (f : V → V) (h1 : ∀ v ∈ A, f v ∈ A)
    (h2 : ∀ v, f (f v) = v) (h3 : ∀ v, f v ≠ v) : Even #A := by
  classical
  have h : ∑ _v ∈ A, (1 : ZMod 2) = 0 :=
    sum_involution (fun v _ ↦ f v) (fun _ _ ↦ by decide) (fun v _ _ ↦ h3 v) h1 fun v _ ↦ h2 v
  rw [sum_const, nsmul_eq_mul, mul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).mp h

/-- **An edge whose removal disconnects its ends** is contained in all coverings if it is contained
in one. The coverings need to use edges of `H` only at the sites that have an edge of `H`. -/
theorem partner_eq_of_not_reachable [Finite V] {G : SimpleGraph V} {u v : V} (huv : H.Adj u v)
    (h : ¬ (H.deleteEdges {s(u, v)}).Reachable u v) (D D' : Covering G)
    (hH : ∀ x y, H.Adj x y → H.Adj x (D.partner x))
    (hH' : ∀ x y, H.Adj x y → H.Adj x (D'.partner x)) (hD : D.partner u = v) :
    D'.partner u = v := by
  classical
  have := Fintype.ofFinite V
  by_contra hD'
  set A : Finset V := univ.filter fun x ↦ (H.deleteEdges {s(u, v)}).Reachable u x with hA
  have hadj (x : V) (hx : x ∈ A) : ∃ y, H.Adj x y := by
    obtain ⟨p⟩ := ((mem_filter.mp hx).2).symm
    cases p with
    | nil => exact ⟨v, huv⟩
    | cons h1 _ => exact ⟨_, (H.deleteEdges_adj.mp h1).1⟩
  have step (E : Covering G) (hE : ∀ x y, H.Adj x y → H.Adj x (E.partner x)) (x : V) (hx : x ∈ A)
      (h1 : s(x, E.partner x) ≠ s(u, v)) : E.partner x ∈ A := by
    obtain ⟨y, hy⟩ := hadj x hx
    rw [hA, mem_filter] at hx ⊢
    refine ⟨mem_univ _, hx.2.trans (SimpleGraph.Adj.reachable ?_)⟩
    rw [SimpleGraph.deleteEdges_adj]
    exact ⟨hE x y hy, h1⟩
  have huA : u ∈ A := by simp [hA]
  have hvA : v ∉ A := by simpa [hA] using h
  have e1 : Even #A := by
    refine even_card_of_involution D'.partner (fun x hx ↦ step D' hH' x hx fun hs ↦ ?_)
      D'.partner_partner fun x ↦ (D'.adj x).ne'
    rcases Sym2.eq_iff.mp hs with ⟨rfl, h2⟩ | ⟨rfl, -⟩
    · exact hD' h2
    · exact hvA hx
  have e2 : Even #(A.erase u) := by
    refine even_card_of_involution D.partner (fun x hx ↦ ?_) D.partner_partner
      fun x ↦ (D.adj x).ne'
    obtain ⟨hxu, hx⟩ := mem_erase.mp hx
    refine mem_erase.mpr ⟨fun h2 ↦ hvA ?_, step D hH x hx fun hs ↦ ?_⟩
    · rwa [← hD, ← h2, D.partner_partner]
    · rcases Sym2.eq_iff.mp hs with ⟨h2, -⟩ | ⟨rfl, -⟩
      · exact hxu h2
      · exact hvA hx
  have h3 := card_erase_add_one huA
  rw [← h3] at e1
  exact (Nat.not_even_iff_odd.mpr e2.add_one) e1

/-! ### Cells from cycles -/

section Cycle

variable {n : ℕ} [NeZero n] {f : ZMod n → V}

/-- The outer sites of a cycle without chords. -/
theorem exists_outer (hdeg : ∀ v (S : Finset V), (∀ w ∈ S, H.Adj v w) → #S ≤ 3) (hn : 3 ≤ n)
    (finj : Function.Injective f) (fadj : ∀ i, H.Adj (f i) (f (i + 1)))
    (chord : ∀ i j, H.Adj (f i) (f j) → j = i + 1 ∨ j = i - 1) :
    ∃ o : ZMod n → V,
      (∀ i w, H.Adj (f i) w → w = f (i + 1) ∨ w = f (i - 1) ∨ w = o i ∧ ∀ j, w ≠ f j) ∧
      (∀ i, H.Adj (f i) (o i) ∧ (∀ j, o i ≠ f j) ∨ o i = f i) ∧
      ∀ i j, i ≠ j → o i = o j → H.Adj (f i) (o i) ∧ H.Adj (f j) (o i) ∧ ∀ k, o i ≠ f k := by
  classical
  have fadj' (i : ZMod n) : H.Adj (f i) (f (i - 1)) := by simpa using (fadj (i - 1)).symm
  set P : ZMod n → V → Prop := fun i w ↦ H.Adj (f i) w ∧ ∀ j, w ≠ f j with hP
  have Puniq {i : ZMod n} {w w' : V} (hw : P i w) (hw' : P i w') : w = w' := by
    by_contra h1
    have h2 : f (i + 1) ≠ f (i - 1) := fun h2 ↦ PolygonCell.add_one_add_one_ne hn (i - 1) (by
      rw [sub_add_cancel]
      exact finj h2)
    have h4 := hdeg (f i) {w, w', f (i + 1), f (i - 1)} (by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [hw.1, hw'.1, fadj i, fadj' i])
    rw [card_insert_of_notMem (by simp [h1, hw.2]), card_insert_of_notMem (by simp [hw'.2]),
      card_pair h2] at h4
    omega
  have hex (i : ZMod n) : ∃ w, (P i w ∨ w = f i) ∧ ∀ w', P i w' → w' = w := by
    by_cases h : ∃ w, P i w
    · obtain ⟨w, hw⟩ := h
      exact ⟨w, Or.inl hw, fun w' hw' ↦ Puniq hw' hw⟩
    · exact ⟨f i, Or.inr rfl, fun w' hw' ↦ absurd ⟨w', hw'⟩ h⟩
  choose o ho1 ho2 using hex
  refine ⟨o, fun i w hw ↦ ?_, ho1, fun i j hij h ↦ ?_⟩
  · by_cases h1 : ∃ j, w = f j
    · obtain ⟨j, rfl⟩ := h1
      rcases chord i j hw with rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
    · push Not at h1
      exact Or.inr (Or.inr ⟨ho2 i w ⟨hw, h1⟩, h1⟩)
  · rcases ho1 i with h1 | h1
    · rcases ho1 j with h2 | h2
      · exact ⟨h1.1, h ▸ h2.1, h1.2⟩
      · exact absurd (h.trans h2) (h1.2 j)
    · rcases ho1 j with h2 | h2
      · exact absurd (h.symm.trans h1) (h2.2 i)
      · exact absurd (finj (h1.symm.trans (h.trans h2))) hij

theorem eq_add_two (hn : n = 3) {i p : ZMod n} (h1 : i ≠ p) (h2 : i ≠ p + 1) : i = p + 2 := by
  subst hn
  revert i p
  decide

theorem eq_add_two_or (hn : n = 4) {i p : ZMod n} (h1 : i ≠ p) (h2 : i ≠ p + 1) :
    i = p + 2 ∨ i + 1 = p := by
  subst hn
  revert i p
  decide

/-- On four sites the outer sites are separated enough, unless both pairs of opposite sites share
their outer sites. -/
theorem separated_or (hn : n = 4) {o : ZMod n → V} (ho : ∀ i, o i ≠ o (i + 1)) :
    (∀ p, (∀ i, i ≠ p → i ≠ p + 1 → o i ≠ o p) ∨ ∀ i, i ≠ p → i ≠ p + 1 → o i ≠ o (p + 1)) ∨
      ∃ p, o p = o (p + 2) ∧ o (p + 1) = o (p + 3) := by
  by_contra h
  push Not at h
  obtain ⟨⟨p, ⟨i, hi1, hi2, hi⟩, ⟨j, hj1, hj2, hj⟩⟩, h⟩ := h
  have h1 : i = p + 2 := by
    rcases eq_add_two_or hn hi1 hi2 with h1 | h1
    · exact h1
    · exact absurd (h1 ▸ hi) (ho i)
  have h2 : j = p + 3 := by
    rcases eq_add_two_or hn hj1 hj2 with h2 | h2
    · refine absurd ?_ (ho (p + 1))
      rw [← hj, h2]
      congr 1
      ring
    · subst hn
      revert h2
      clear * -
      revert j p
      decide
  exact h p (by rw [← hi, h1]) (by rw [← hj, h2])

end Cycle

/-- A site has at most three neighbours. -/
theorem eq_of_four {v a b c d : V} (hdeg : ∀ v (S : Finset V), (∀ w ∈ S, H.Adj v w) → #S ≤ 3)
    (ha : H.Adj v a) (hb : H.Adj v b) (hc : H.Adj v c) (hd : H.Adj v d) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hda : d ≠ a) (hdb : d ≠ b) : d = c := by
  classical
  by_contra hdc
  have h := hdeg v {d, a, b, c} (by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption)
  rw [card_insert_of_notMem (by simp [hda, hdb, hdc]), card_insert_of_notMem (by simp [hab, hac]),
    card_pair hbc] at h
  omega

/-- **The complete bipartite graph `K₃,₃` without an edge contains a cell**, in a graph without
triangles. -/
theorem nonempty_cell_of_square (hdeg : ∀ v (S : Finset V), (∀ w ∈ S, H.Adj v w) → #S ≤ 3)
    (h3 : ∀ a b c, H.Adj a b → H.Adj b c → H.Adj c a → False)
    (hK : ∀ a b : Fin 3 → V, Function.Injective a → Function.Injective b →
      (∀ i j, H.Adj (a i) (b j)) → False)
    {a b c d x z : V} (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d) (hda : H.Adj d a)
    (hax : H.Adj a x) (hcx : H.Adj c x) (hbz : H.Adj b z) (hdz : H.Adj d z) (hac : a ≠ c)
    (hbd : b ≠ d) (hxb : x ≠ b) (hxd : x ≠ d) (hza : z ≠ a) (hzc : z ≠ c) : Nonempty (Cell H) := by
  set f : ZMod 4 → V := ![a, b, c, x] with hf
  have finj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (revert hij
         simp [hf, hab.ne, hab.ne', hbc.ne, hbc.ne', hax.ne, hax.ne', hcx.ne, hcx.ne',
           hac, hac.symm,
          hxb, hxb.symm])
  have fadj : ∀ i, H.Adj (f i) (f (i + 1)) := by
    intro i
    fin_cases i
    exacts [hab, hbc, hcx, hax.symm]
  have chord : ∀ i j, H.Adj (f i) (f j) → j = i + 1 ∨ j = i - 1 := by
    have h1 : ¬ H.Adj a c := fun h ↦ h3 a b c hab hbc h.symm
    have h2 : ¬ H.Adj b x := fun h ↦ h3 a b x hab h hax.symm
    intro i j hij
    by_contra h
    have h4 : j = i ∨ j = i + 2 := by
      revert h
      clear * -
      revert i j
      decide
    rcases h4 with rfl | rfl
    · exact hij.ne rfl
    · fin_cases i
      exacts [h1 hij, h2 hij, h1 hij.symm, h2 hij.symm]
  obtain ⟨o, ho1, -, ho2⟩ := exists_outer hdeg (by norm_num) finj fadj chord
  have ho : ∀ i, o i ≠ o (i + 1) := by
    intro i h
    obtain ⟨h1, h2, -⟩ := ho2 i (i + 1) (PolygonCell.add_one_ne (by norm_num) i).symm h
    exact h3 _ _ _ (fadj i) h2 h1.symm
  rcases separated_or rfl ho with h | ⟨p, hp, hp'⟩
  · exact ⟨⟨4, by norm_num, f, o, finj, fadj, h, ho1⟩⟩
  · exfalso
    have h1 : o 1 = o 3 := by
      clear * - hp hp'
      fin_cases p
      exacts [hp', hp, hp'.symm, hp.symm]
    obtain ⟨h4, h5, h6⟩ := ho2 1 3 (by decide) h1
    have h7 : o 1 = z :=
      eq_of_four hdeg hab.symm hbc hbz h4 hac hza.symm hzc.symm (h6 0) (h6 2)
    rw [h7] at h5
    refine hK ![a, c, z] ![b, d, x] ?_ ?_ ?_
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | (revert hij; simp [hac, hac.symm, hza, hza.symm, hzc, hzc.symm])
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | (revert hij; simp [hbd, hbd.symm, hxb, hxb.symm, hxd, hxd.symm])
    · intro i j
      fin_cases i <;> fin_cases j
      exacts [hab, hda.symm, hax, hbc.symm, hcd, hcx, hbz.symm, hdz.symm, h5.symm]

/-- **A graph with a cycle has a cell**, if every site has at most three neighbours and there is
neither a `K₄` nor a `K₃,₃`. That there is a cycle is expressed by an edge whose ends are still
connected after its removal. -/
theorem exists_cell (hdeg : ∀ v (S : Finset V), (∀ w ∈ S, H.Adj v w) → #S ≤ 3)
    (hK4 : ∀ a b c d, H.Adj a b → H.Adj a c → H.Adj a d → H.Adj b c → H.Adj b d → H.Adj c d →
      False)
    (hK : ∀ a b : Fin 3 → V, Function.Injective a → Function.Injective b →
      (∀ i j, H.Adj (a i) (b j)) → False)
    (h : ∃ u v, H.Adj u v ∧ (H.deleteEdges {s(u, v)}).Reachable u v) : Nonempty (Cell H) := by
  classical
  -- a shortest cycle, as a path and an edge
  have hex : ∃ L u v, H.Adj u v ∧ ∃ p : (H.deleteEdges {s(u, v)}).Walk u v, p.length = L := by
    obtain ⟨u, v, huv, ⟨p⟩⟩ := h
    exact ⟨_, u, v, huv, p, rfl⟩
  obtain ⟨u, v, huv, p, hp⟩ := Nat.find_spec hex
  have hmin (L : ℕ) (u v : V) (huv : H.Adj u v) (p : (H.deleteEdges {s(u, v)}).Walk u v)
      (hL : p.length = L) : Nat.find hex ≤ L := Nat.find_min' hex ⟨u, v, huv, p, hL⟩
  set L := Nat.find hex with hLdef
  have hdel {u v x y : V} (hxy : H.Adj x y) (h1 : ¬ (x = u ∧ y = v)) (h2 : ¬ (x = v ∧ y = u)) :
      (H.deleteEdges {s(u, v)}).Adj x y := by
    refine H.deleteEdges_adj.mpr ⟨hxy, fun h3 ↦ ?_⟩
    rcases Sym2.eq_iff.mp h3 with h4 | h4
    exacts [h1 h4, h2 h4]
  have triangle {a b c : V} (h1 : H.Adj a b) (h2 : H.Adj b c) (h3 : H.Adj c a) : L ≤ 2 :=
    hmin 2 a b h1 (.cons (hdel h3.symm (fun h ↦ h2.ne h.2.symm) fun h ↦ h1.ne h.1)
      (.cons (hdel h2.symm (fun h ↦ h3.ne h.1) fun h ↦ h1.ne h.2.symm) .nil)) rfl
  have square {a b c d : V} (h1 : H.Adj a b) (h2 : H.Adj b c) (h3 : H.Adj c d) (h4 : H.Adj d a)
      (h5 : a ≠ c) (h6 : b ≠ d) : L ≤ 3 :=
    hmin 3 a b h1 (.cons (hdel h4.symm (fun h ↦ h6 h.2.symm) fun h ↦ h1.ne h.1)
      (.cons (hdel h3.symm (fun h ↦ h4.ne h.1) fun h ↦ h6 h.1.symm)
        (.cons (hdel h2.symm (fun h ↦ h5 h.1.symm) fun h ↦ h1.ne h.2.symm) .nil))) rfl
  set c : ℕ → V := p.getVert with hc
  have hc0 : c 0 = u := p.getVert_zero
  have hcL : c L = v := by rw [← hp]; exact p.getVert_length
  have geo {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L) (q : (H.deleteEdges {s(u, v)}).Walk (c i) (c j)) :
      j ≤ i + q.length := by
    have h1 := hmin _ u v huv ((p.take i).append (q.append (p.drop j))) rfl
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append,
      SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length, hp,
      min_eq_left (hij.trans hj)] at h1
    omega
  have inj {i j : ℕ} (hi : i ≤ L) (hj : j ≤ L) (hij : c i = c j) : i = j := by
    rcases le_total i j with h1 | h1
    · have := geo h1 hj (SimpleGraph.Walk.nil.copy rfl hij)
      simp at this
      omega
    · have := geo h1 hi (SimpleGraph.Walk.nil.copy rfl hij.symm)
      simp at this
      omega
  have hstep {i : ℕ} (hi : i < L) : (H.deleteEdges {s(u, v)}).Adj (c i) (c (i + 1)) :=
    p.adj_getVert_succ (hp ▸ hi)
  have hsub {x y : V} (hxy : (H.deleteEdges {s(u, v)}).Adj x y) : H.Adj x y :=
    (H.deleteEdges_adj.mp hxy).1
  have hL2 : 2 ≤ L := by
    by_contra h1
    have h2 : L ≠ 0 := fun h0 ↦ huv.ne (by rw [← hc0, ← hcL, h0])
    have h3 : L = 1 := by omega
    have h4 := hstep (i := 0) (by omega)
    rw [zero_add, hc0, ← h3, hcL] at h4
    exact (H.deleteEdges_adj.mp h4).2 rfl
  have : NeZero (L + 1) := ⟨by omega⟩
  have hn : 3 ≤ L + 1 := by omega
  set f : ZMod (L + 1) → V := fun i ↦ c i.val with hf
  have hval (i : ZMod (L + 1)) : i.val ≤ L := Nat.lt_succ_iff.mp (ZMod.val_lt i)
  have hsucc (i : ZMod (L + 1)) : (i + 1).val = i.val + 1 ∨ i.val = L ∧ (i + 1).val = 0 := by
    have h1 : i + 1 = ((i.val + 1 : ℕ) : ZMod (L + 1)) := by simp
    rcases lt_or_ge (i.val + 1) (L + 1) with h2 | h2
    · left
      rw [h1, ZMod.val_cast_of_lt h2]
    · right
      have h3 : i.val = L := by have := hval i; omega
      exact ⟨h3, by rw [h1, h3, ZMod.natCast_self, ZMod.val_zero]⟩
  have finj : Function.Injective f := fun i j hij ↦
    ZMod.val_injective _ (inj (hval i) (hval j) hij)
  have fadj (i : ZMod (L + 1)) : H.Adj (f i) (f (i + 1)) := by
    rcases hsucc i with h1 | ⟨h1, h2⟩
    · simp only [hf, h1]
      exact hsub (hstep (by have := hval (i + 1); omega))
    · simp only [hf, h1, h2, hc0, hcL]
      exact huv.symm
  have succ_eq {i j : ZMod (L + 1)} (hij : j.val = i.val + 1) : j = i + 1 := by
    apply ZMod.val_injective
    rcases hsucc i with h1 | ⟨h1, h2⟩
    · omega
    · have := hval j
      omega
  have wrap {i j : ZMod (L + 1)} (hi : i.val = L) (hj : j.val = 0) : j = i + 1 := by
    apply ZMod.val_injective
    rcases hsucc i with h1 | ⟨h1, h2⟩
    · have := hval (i + 1)
      omega
    · omega
  have chord' {i j : ZMod (L + 1)} (hij : H.Adj (f i) (f j)) (hlt : i.val < j.val) :
      j = i + 1 ∨ i = j + 1 := by
    by_cases h1 : i.val = 0 ∧ j.val = L
    · exact Or.inr (wrap h1.2 h1.1)
    · left
      have h2 : (H.deleteEdges {s(u, v)}).Adj (c i.val) (c j.val) := by
        refine hdel hij (fun h3 ↦ h1 ⟨?_, ?_⟩) fun h3 ↦ ?_
        · exact inj (hval i) (Nat.zero_le _) (h3.1.trans hc0.symm)
        · exact inj (hval j) le_rfl (h3.2.trans hcL.symm)
        · have := inj (hval j) (Nat.zero_le _) (h3.2.trans hc0.symm)
          omega
      have h3 := geo hlt.le (hval j) h2.toWalk
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h3
      exact succ_eq (by omega)
  have chord (i j : ZMod (L + 1)) (hij : H.Adj (f i) (f j)) : j = i + 1 ∨ j = i - 1 := by
    rcases lt_trichotomy i.val j.val with h1 | h1 | h1
    · rcases chord' hij h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (by rw [h2, add_sub_cancel_right])
    · exact absurd (congrArg f (ZMod.val_injective _ h1)) hij.ne
    · rcases chord' hij.symm h1 with h2 | h2
      · exact Or.inr (by rw [h2, add_sub_cancel_right])
      · exact Or.inl h2
  obtain ⟨o, ho1, -, ho2⟩ := exists_outer hdeg hn finj fadj chord
  -- common outer sites give short cycles
  have share' {i j : ZMod (L + 1)} (hlt : i.val < j.val) (hij : o i = o j) : L ≤ 3 := by
    obtain ⟨h1, h2, h3⟩ := ho2 i j (fun h ↦ hlt.ne (by rw [h])) hij
    have hw1 : o i ≠ u := by simpa [hf, hc0] using h3 0
    have hw2 : o i ≠ v := by
      have h1 := h3 (L : ZMod (L + 1))
      simpa [hf, ZMod.val_cast_of_lt (Nat.lt_succ_self L), hcL] using h1
    have a1 : (H.deleteEdges {s(u, v)}).Adj (c i.val) (o i) :=
      hdel h1 (fun h ↦ hw2 h.2) fun h ↦ hw1 h.2
    have a2 : (H.deleteEdges {s(u, v)}).Adj (o i) (c j.val) :=
      (hdel h2 (fun h ↦ hw2 h.2) fun h ↦ hw1 h.2).symm
    have h4 := geo hlt.le (hval j) (.cons a1 (.cons a2 .nil))
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h4
    have h5 := hval j
    rcases (by omega : j.val = i.val + 1 ∨ j.val = i.val + 2) with h6 | h6
    · refine (triangle h1 h2.symm ?_).trans (by norm_num)
      simp only [hf, h6]
      exact (hsub (hstep (by omega))).symm
    · refine square h1 h2.symm (c := f j) (d := c (i.val + 1)) ?_ ?_ ?_ ?_
      · simp only [hf, h6]
        exact (hsub (hstep (by omega))).symm
      · exact (hsub (hstep (by omega))).symm
      · exact fun h ↦ hlt.ne (inj (hval i) (hval j) h)
      · have h6 := h3 ((i.val + 1 : ℕ) : ZMod (L + 1))
        simpa only [hf, ZMod.val_cast_of_lt (by omega : i.val + 1 < L + 1)] using h6
  have share {i j : ZMod (L + 1)} (hne : i ≠ j) (hij : o i = o j) : L ≤ 3 := by
    rcases lt_trichotomy i.val j.val with h1 | h1 | h1
    · exact share' h1 hij
    · exact absurd (ZMod.val_injective _ h1) hne
    · exact share' h1 hij.symm
  by_cases hs : ∀ p, (∀ i, i ≠ p → i ≠ p + 1 → o i ≠ o p) ∨
      ∀ i, i ≠ p → i ≠ p + 1 → o i ≠ o (p + 1)
  · exact ⟨⟨L + 1, hn, f, o, finj, fadj, hs, ho1⟩⟩
  have hL3 : L ≤ 3 := by
    push Not at hs
    obtain ⟨p, ⟨i, hi, -, h1⟩, -⟩ := hs
    exact share hi h1
  rcases (by omega : L = 2 ∨ L = 3) with hL | hL
  · -- three sites with a common neighbour
    exfalso
    push Not at hs
    obtain ⟨p, ⟨i, hi1, hi2, hi⟩, ⟨j, hj1, hj2, hj⟩⟩ := hs
    have h1 : j = i := by
      rw [eq_add_two (by omega) hi1 hi2, eq_add_two (by omega) hj1 hj2]
    subst h1
    obtain ⟨a1, a2, -⟩ := ho2 j p hi1 hi
    obtain ⟨-, a3, -⟩ := ho2 j (p + 1) hi2 hj
    have h2 : j = p + 1 + 1 := by
      rw [eq_add_two (by omega) hi1 hi2]
      ring
    have h3 : p = j + 1 := by
      have : ∀ m, m = 3 → ∀ q : ZMod m, q = q + 1 + 1 + 1 := by
        rintro _ rfl
        decide
      rw [h2]
      exact this _ (by omega) p
    refine hK4 (f p) (f (p + 1)) (f j) (o j) (fadj p) ?_ a2 ?_ a3 a1
    · have := fadj j
      rw [← h3] at this
      exact this.symm
    · rw [h2]
      exact fadj (p + 1)
  · -- four sites
    have h3 (a b c : V) (h1 : H.Adj a b) (h2 : H.Adj b c) (h4 : H.Adj c a) : False := by
      have := triangle h1 h2 h4
      omega
    have ho (i : ZMod (L + 1)) : o i ≠ o (i + 1) := by
      intro h
      obtain ⟨h1, h2, -⟩ := ho2 i (i + 1) (PolygonCell.add_one_ne hn i).symm h
      exact h3 _ _ _ (fadj i) h2 h1.symm
    obtain ⟨q, hq, hq'⟩ := (separated_or (by omega) ho).resolve_left hs
    have e1 : ∀ m, m = 4 → ∀ q : ZMod m, q + 1 + 1 = q + 2 ∧ q + 2 + 1 = q + 3 ∧ q + 3 + 1 = q ∧
        q ≠ q + 2 ∧ q + 1 ≠ q + 3 := by
      rintro _ rfl
      decide
    obtain ⟨e2, e3, e4, e5, e6⟩ := e1 (L + 1) (by omega) q
    obtain ⟨a1, a2, a3⟩ := ho2 q (q + 2) e5 hq
    obtain ⟨b1, b2, b3⟩ := ho2 (q + 1) (q + 3) e6 hq'
    have f1 := fadj (q + 1)
    have f2 := fadj (q + 2)
    have f3 := fadj (q + 3)
    rw [e2] at f1
    rw [e3] at f2
    rw [e4] at f3
    exact nonempty_cell_of_square hdeg h3 hK (fadj q) f1 f2 f3 a1 a2 b1 b2 (finj.ne e5)
      (finj.ne e6) (a3 _) (a3 _) (b3 _) (b3 _)

/-! ### The theorem -/

/-- The part of a graph outside of a set of sites. -/
def away (G : SimpleGraph V) (A : Finset V) : SimpleGraph V where
  Adj v w := G.Adj v w ∧ v ∉ A ∧ w ∉ A
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

variable {G : SimpleGraph V}

/-- The induction: a relation between coverings that agree on `A` is trivial. -/
theorem coeff_eq_zero [Fintype V] [LinearOrder V]
    (hdeg : ∀ v (S : Finset V), (∀ w ∈ S, G.Adj v w) → #S ≤ 3)
    (hK4 : ∀ a b c d, G.Adj a b → G.Adj a c → G.Adj a d → G.Adj b c → G.Adj b d → G.Adj c d →
      False)
    (hK : ∀ a b : Fin 3 → V, Function.Injective a → Function.Injective b →
      (∀ i j, G.Adj (a i) (b j)) → False) (D₀ : Covering G) (k : ℕ) :
    ∀ A : Finset V, #Aᶜ = k → (∀ v ∈ A, D₀.partner v ∈ A) → ∀ c : Covering G → ℂ,
      ∑ D, c D • ket D = 0 → (∀ D, c D ≠ 0 → ∀ v ∈ A, D.partner v = D₀.partner v) → c D₀ = 0 := by
  classical
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro A hk hA c hc hcA
  -- the coverings in the relation stay outside of `A`
  have hout (D : Covering G) (hD : ∀ v ∈ A, D.partner v = D₀.partner v) (v : V) (hv : v ∉ A) :
      (away G A).Adj v (D.partner v) := by
    refine ⟨D.adj v, hv, fun h ↦ hv ?_⟩
    have := hA _ h
    rwa [← hD _ h, D.partner_partner] at this
  by_cases h : ∃ u v, (away G A).Adj u v ∧ ((away G A).deleteEdges {s(u, v)}).Reachable u v
  · obtain ⟨C⟩ := exists_cell (H := away G A) (fun v S hS ↦ hdeg v S fun w hw ↦ (hS w hw).1)
      (fun a b c d h1 h2 h3 h4 h5 h6 ↦ hK4 a b c d h1.1 h2.1 h3.1 h4.1 h5.1 h6.1)
      (fun a b ha hb hab ↦ hK a b ha hb fun i j ↦ (hab i j).1) h
    have hin (i : ZMod C.n) : C.inner i ∉ A := (C.adj_succ i).2.1
    have hcomp (D : Covering G) (hD : ∀ v ∈ A, D.partner v = D₀.partner v) : C.IsCompatible D :=
      fun i ↦ hout D hD _ (hin i)
    have hD₀ := hcomp D₀ fun _ _ ↦ rfl
    set B : Finset V := A ∪ univ.image C.inner ∪ univ.image fun i ↦ D₀.partner (C.inner i) with hB
    have hlt : #Bᶜ < k := by
      rw [← hk]
      refine card_lt_card (compl_ssubset_compl.mpr ⟨fun v hv ↦ ?_, fun h' ↦ hin 0 (h' ?_)⟩)
      · exact mem_union_left _ (mem_union_left _ hv)
      · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
    have h1 := ih _ hlt B rfl (fun v hv ↦ ?_)
      (fun D ↦ if C.matching D = C.matching D₀ then c D else 0) ?_ fun D hD v hv ↦ ?_
    · simpa using h1
    · rcases mem_union.mp hv with hv | hv
      · rcases mem_union.mp hv with hv | hv
        · exact mem_union_left _ (mem_union_left _ (hA v hv))
        · obtain ⟨i, _, rfl⟩ := mem_image.mp hv
          exact mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, rfl⟩)
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hv
        rw [D₀.partner_partner]
        exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
    · rw [← C.sum_filter_eq_zero c (fun D hD ↦ hcomp D (hcA D hD)) hc _
        (Cell.isMatching_matching (D := D₀)), sum_filter]
      refine sum_congr rfl fun D _ ↦ ?_
      by_cases h4 : C.matching D = C.matching D₀ <;> simp [h4]
    · have h4 : C.matching D = C.matching D₀ := by
        by_contra h4
        simp [h4] at hD
      simp only [h4, ite_true] at hD
      have h5 := Cell.partner_eq_of_matching_eq (hcomp D (hcA D hD)) hD₀ h4
      rcases mem_union.mp hv with hv | hv
      · rcases mem_union.mp hv with hv | hv
        · exact hcA D hD v hv
        · obtain ⟨i, _, rfl⟩ := mem_image.mp hv
          exact h5 i
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hv
        rw [D₀.partner_partner, ← h5 i, D.partner_partner]
  · have h4 (D : Covering G) (hD : c D ≠ 0) : D = D₀ := by
      refine Covering.ext' fun v ↦ ?_
      by_cases hv : v ∈ A
      · exact hcA D hD v hv
      · have h5 := hout D (hcA D hD) v hv
        exact (partner_eq_of_not_reachable h5 (fun h6 ↦ h ⟨_, _, h5, h6⟩) D D₀
          (fun x y hx ↦ hout D (hcA D hD) x hx.2.1)
          (fun x y hx ↦ hout D₀ (fun _ _ ↦ rfl) x hx.2.1) rfl).symm
    rw [sum_eq_single D₀ (fun D _ hD ↦ by
      rw [not_not.mp fun h ↦ hD (h4 D h), zero_smul]) (by simp)] at hc
    exact (smul_eq_zero.mp hc).resolve_right (ket_ne_zero D₀)

/-- **Linear independence of the valence bond states** of the dimer coverings of a finite graph in
which every site has at most three neighbours and that contains neither the complete graph `K₄` nor
the complete bipartite graph `K₃,₃`. -/
theorem linearIndependent_ket_of_degree_le_three [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3) (hK4 : G.CliqueFree 4)
    (hK : (completeBipartiteGraph (Fin 3) (Fin 3)).Free G) :
    LinearIndependent ℂ (ket (G := G)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc D₀
  refine coeff_eq_zero (fun v S hS ↦ ?_) (fun a b c d h1 h2 h3 h4 h5 h6 ↦ ?_)
    (fun a b ha hb hab ↦ ?_) D₀ _ ∅ rfl (by simp) c hc (by simp)
  · refine (card_le_card fun w hw ↦ ?_).trans (hdeg v)
    exact (G.mem_neighborFinset v w).mpr (hS w hw)
  · refine hK4 _ ((SimpleGraph.is3Clique_iff.mpr ⟨b, c, d, h4, h5, h6, rfl⟩).insert (a := a) ?_)
    simp [h1, h2, h3]
  · refine hK ⟨⟨⟨Sum.elim a b, ?_⟩, ?_⟩⟩
    · rintro (i | i) (j | j) h
      · simp at h
      · exact hab i j
      · exact (hab j i).symm
      · simp at h
    · rintro (i | i) (j | j) h
      · exact congrArg _ (ha h)
      · exact absurd h (hab i j).ne
      · exact absurd h (hab j i).ne'
      · exact congrArg _ (hb h)

/-- **Linear independence of the valence bond states** of the dimer coverings of a finite graph in
which every site has at most three neighbours and every cycle has at least five sites. -/
theorem linearIndependent_ket_of_five_le_egirth [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3) (hG : 5 ≤ G.egirth) : LinearIndependent ℂ (ket (G := G)) := by
  refine linearIndependent_ket_of_degree_le_three hdeg (fun s hs ↦ ?_) fun ⟨φ⟩ ↦ ?_
  · obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (s := s) (n := 3) (by rw [hs.card_eq]; norm_num)
    have ht' : G.IsNClique 3 t := ⟨hs.isClique.subset (by exact_mod_cast hts), ht⟩
    obtain ⟨a, b, c, h1, h2, h3, -⟩ := SimpleGraph.is3Clique_iff.mp ht'
    have h := SimpleGraph.le_egirth.mp hG a (.cons h1 (.cons h3 (.cons h2.symm .nil))) (by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      simp [h1.ne, h1.ne', h2.ne, h2.ne', h3.ne])
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h
    exact absurd h (by decide)
  · have hadj (i j : Fin 3) : G.Adj (φ (Sum.inl i)) (φ (Sum.inr j)) :=
      φ.toHom.map_adj (by simp)
    have h1 : φ (Sum.inl 0) ≠ φ (Sum.inl 1) := φ.injective.ne (by simp)
    have h2 : φ (Sum.inr 0) ≠ φ (Sum.inr 1) := φ.injective.ne (by simp)
    have a1 := hadj 0 0
    have a2 := (hadj 1 0).symm
    have a3 := hadj 1 1
    have a4 := (hadj 0 1).symm
    have h := SimpleGraph.le_egirth.mp hG _ (.cons a1 (.cons a2 (.cons a3 (.cons a4 .nil)))) (by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      simp [a1.ne, a1.ne', a2.ne, a3.ne, a4.ne, a4.ne', h1, h1.symm, h2])
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h
    exact absurd h (by decide)

/-! ### The two exceptions -/

/-- **The valence bond states of the complete graph `K₄` are linearly dependent.** -/
theorem not_linearIndependent_ket_top :
    ¬ LinearIndependent ℂ (ket (G := (⊤ : SimpleGraph (Fin 4)))) := by
  intro h
  set P : Fin 3 → Fin 4 → Fin 4 := ![![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] with hP
  set e : Fin 3 → Covering (⊤ : SimpleGraph (Fin 4)) := fun k ↦
    ⟨P k, by revert k; decide, by simp only [SimpleGraph.top_adj]; revert k; decide⟩ with he
  have hinj : Function.Injective e := fun i j hij ↦ by
    have h1 : P i = P j := congrArg Covering.partner hij
    clear hij
    revert i j
    decide
  have h1 := Fintype.linearIndependent_iff.mp (h.comp e hinj) ![1, -1, 1] (by
    funext σ
    simp only [Fin.sum_univ_three, Function.comp_apply, Pi.add_apply, Pi.smul_apply, ket,
      prod_filter, Fin.prod_univ_four, he, hP]
    cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;> cases h3 : σ 3 <;>
      simp [PolygonCell.singlet, h1, h2, h3]) 0
  simp at h1

/-- The complete bipartite graph `K₃,₃` on the sites `0, …, 5`, with parts `{0, 1, 2}` and
`{3, 4, 5}`. -/
def bipartite : SimpleGraph (Fin 6) where
  Adj i j := i < 3 ∧ 3 ≤ j ∨ j < 3 ∧ 3 ≤ i
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- **The valence bond states of the complete bipartite graph `K₃,₃` are linearly dependent.** -/
theorem not_linearIndependent_ket_bipartite : ¬ LinearIndependent ℂ (ket (G := bipartite)) := by
  intro h
  set P : Fin 6 → Fin 6 → Fin 6 := ![![3, 4, 5, 0, 1, 2], ![4, 5, 3, 2, 0, 1], ![5, 3, 4, 1, 2, 0],
    ![3, 5, 4, 0, 2, 1], ![4, 3, 5, 1, 0, 2], ![5, 4, 3, 2, 1, 0]] with hP
  set e : Fin 6 → Covering bipartite := fun k ↦
    ⟨P k, by revert k; decide, by simp only [bipartite]; revert k; decide⟩ with he
  have hinj : Function.Injective e := fun i j hij ↦ by
    have h1 : P i = P j := congrArg Covering.partner hij
    clear hij
    revert i j
    decide
  have h1 := Fintype.linearIndependent_iff.mp (h.comp e hinj) ![1, 1, 1, -1, -1, -1] (by
    funext σ
    simp only [Fin.sum_univ_six, Function.comp_apply, Pi.add_apply, Pi.smul_apply, ket,
      prod_filter, Fin.prod_univ_six, he, hP]
    cases h0 : σ 0 <;> cases h1 : σ 1 <;> cases h2 : σ 2 <;> cases h3 : σ 3 <;>
      cases h4 : σ 4 <;> cases h5 : σ 5 <;> simp [PolygonCell.singlet, h3, h4, h5]) 0
  simp at h1

end ManyBody.ValenceBond
