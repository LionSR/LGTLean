/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairCounts

/-!
# Counting points by their position relative to an ordered pair

Fix an ordered pair `p` of distinct elements of `I` and a colouring `f : I → C`. A point `i ∈ I` is
the source of `p`, its target, or neither of them; this is its role `ArrowPair.role p i`. For a
second ordered pair `q` the roles of its source and target form one of seven patterns: of the nine
pairs of roles, the two in which both points are the source of `p`, or both its target, cannot occur
because the points of `q` are distinct.

The number of points with a given colour and role depends only on the number of points of each
colour (`vertexCount f`) and on the two colours of `p`. These counts are used to evaluate sums over
the pairs `q` of functions that depend only on colours and roles.

## Main definitions

* `ManyBody.ArrowPair.role`, `ManyBody.ArrowPair.patterns`: the roles and the seven patterns.
* `ManyBody.ArrowPair.roleCount`: the number of points with a colour and a role.

## Main results

* `ManyBody.ArrowPair.mem_patterns`: the roles of a second pair form one of the seven patterns.
* `ManyBody.ArrowPair.vertexCount_role`: the formula for the counts.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I C : Type*} [LinearOrder I]

namespace ArrowPair

/-- The role of the point `i` relative to the ordered pair `p`: `some false` for the source,
`some true` for the target, and `none` for any other point. -/
def role (p : ArrowPair I) (i : I) : Option Bool :=
  if i = src p then some false else if i = dst p then some true else none

@[simp] theorem role_source (p : ArrowPair I) (i : I) :
    role p i = some false ↔ i = src p := by simp [role]

@[simp] theorem role_dest (p : ArrowPair I) (i : I) :
    role p i = some true ↔ i = dst p := by
  simp [role]
  grind [src_ne_dst]

@[simp] theorem role_fresh (p : ArrowPair I) (i : I) :
    role p i = none ↔ i ≠ src p ∧ i ≠ dst p := by
  unfold role
  split_ifs <;> simp_all

/-- The pairs of roles that the source and the target of an ordered pair can have: all pairs except
`(some false, some false)` and `(some true, some true)`. -/
def patterns : Finset (Option Bool × Option Bool) :=
  univ.filter fun x ↦ x.1 = none ∨ x.1 ≠ x.2

/-- There are seven patterns. -/
theorem card_patterns : #patterns = 7 := by decide

/-- The roles relative to `p` of the source and the target of any ordered pair `q` form one of the
seven patterns. -/
theorem mem_patterns (p q : ArrowPair I) : colors (role p) q ∈ patterns := by
  simp only [patterns, mem_filter, mem_univ, true_and, colors]
  by_cases h : role p (src q) = none
  · exact .inl h
  refine .inr fun e ↦ ?_
  cases he : role p (src q) with
  | none => contradiction
  | some b =>
    have hd := e.symm.trans he
    cases b <;> simp only [role_source, role_dest] at he hd <;>
      exact src_ne_dst q (he.trans hd.symm)

variable [DecidableEq C]

/-- The number of points with the colour and role `a`, as a function of the number `n` of points of
each colour and of the colours `k` of the source and the target. -/
def roleCount (n : C → ℕ) (k : C × C) (a : C × Option Bool) : ℕ :=
  match a.2 with
  | some false => if k.1 = a.1 then 1 else 0
  | some true => if k.2 = a.1 then 1 else 0
  | none => n a.1 - (if k.1 = a.1 then 1 else 0) - (if k.2 = a.1 then 1 else 0)

private theorem erase_count (s : Finset I) (x : I) :
    #(s.erase x) = #s - if x ∈ s then 1 else 0 := by
  split
  next h => exact card_erase_of_mem h
  next h => rw [erase_eq_of_notMem h, Nat.sub_zero]

/-- For a colouring `f` and an ordered pair `p`, the number of points with each colour and role is
`roleCount` of the numbers of points of each colour and the colours of `p`. -/
theorem vertexCount_role [Fintype I] (f : I → C) (p : ArrowPair I) :
    vertexCount (fun i ↦ (f i, role p i)) =
      roleCount (vertexCount f) (colors f p) := by
  funext ⟨a, t⟩
  let s := univ.filter (fun i ↦ f i = a)
  cases t with
  | none =>
    have he : univ.filter (fun i ↦ (f i, role p i) = (a, none)) =
        (s.erase (src p)).erase (dst p) := by
      ext
      simp [s]
      tauto
    simp only [vertexCount, he, erase_count, mem_erase, (src_ne_dst p).symm,
      ne_eq, not_false_eq_true, true_and, roleCount, colors]
    simp [s]
    rfl
  | some b =>
    have he (x : I) : #{i | f i = a ∧ i = x} = if f x = a then 1 else 0 := by
      rw [← filter_filter]
      simp [filter_eq', mem_filter]
      split <;> simp
    cases b <;> simp [vertexCount, roleCount, colors, he] <;> rfl

end ArrowPair

end ManyBody

end
