/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.Linarith
import Mathlib.Data.ZMod.Basic

/-!
# Lattices of a gauge theory

A lattice is a set of vertices and a set of oriented links, each with a source and a target.
Several links may join the same two vertices and a link may be a loop, so that small tori, on
which a simple graph would identify distinct links, are lattices.

A path follows links forwards or backwards. Plaquettes of a model are closed paths, chosen by
the model.

## Main definitions

* `LGT.Lattice` — vertices and oriented links.
* `LGT.Lattice.Path` — paths along links, in either direction.
* `LGT.Lattice.Path.links` — the links a path uses.
* `LGT.Lattice.Path.append` — concatenation of paths.
* `LGT.Lattice.Path.reverse` — a path followed backwards.
* `LGT.Lattice.Path.cast` — a path transported along equalities of its endpoints.
* `LGT.Lattice.Path.flow` — the signed number of times a path follows each link.
* `LGT.Lattice.Path.holonomy` — the ordered product of group elements along a path.

## Main results

* `LGT.Lattice.Path.reverse_reverse` — reversing a path twice gives the path back.
* `LGT.Lattice.Path.holonomy_append`, `LGT.Lattice.Path.holonomy_reverse` — the holonomy of a
  concatenation is the product of the holonomies, and that of the reversed path is the inverse.
* `LGT.Lattice.Path.holonomy_cast` — transporting a path does not change its holonomy.
* `LGT.Lattice.Path.holonomy_one` — the holonomy in the trivial configuration is trivial.
* `LGT.Lattice.Path.holonomy_map` — holonomies commute with group homomorphisms.
* `LGT.Lattice.Path.holonomy_mulSingle` — the holonomy of a configuration trivial off one link.
* `LGT.Lattice.Path.div_flow_loop` — the flow of a closed path has no divergence.
-/

namespace LGT

/-- A lattice with vertices `V` and oriented links `E`: every link has a source and a target. -/
structure Lattice (V E : Type*) where
  /-- The vertex a link leaves. -/
  src : E → V
  /-- The vertex a link enters. -/
  dst : E → V

theorem val_add_one_of_ne_zero {L : ℕ} [NeZero L] {x : ZMod L} (h : x + 1 ≠ 0) : (x + 1).val = x.val
    + 1 := by
  have hc : ((x.val + 1 : ℕ) : ZMod L) = x + 1 := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hlt : x.val + 1 < L := by
    refine lt_of_le_of_ne (ZMod.val_lt x) fun hL ↦ h ?_
    rw [← hc, hL, ZMod.natCast_self]
  rw [← hc, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

namespace Lattice

variable {V E : Type*}

/-- A path in a lattice from one vertex to another: a sequence of links, each followed from its
source to its target or backwards. -/
inductive Path (Λ : Lattice V E) : V → V → Type _
  /-- The path of no links at a vertex. -/
  | nil (v : V) : Path Λ v v
  /-- Follow the link `e` from its source to its target, then the path `p`. -/
  | forward (e : E) {w : V} (p : Path Λ (Λ.dst e) w) : Path Λ (Λ.src e) w
  /-- Follow the link `e` from its target to its source, then the path `p`. -/
  | backward (e : E) {w : V} (p : Path Λ (Λ.src e) w) : Path Λ (Λ.dst e) w

/-- The vertex of an end of a link: `false` is its source, `true` its target. -/
def endVertex (Λ : Lattice V E) (a : E × Bool) : V :=
  if a.2 then Λ.dst a.1 else Λ.src a.1

/-- The lattice with one vertex and one link. -/
def loop : Lattice Unit Unit := ⟨fun _ ↦ (), fun _ ↦ ()⟩

namespace Path

variable {Λ : Lattice V E}

/-- The links used by a path. -/
def links [DecidableEq E] : ∀ {x y : V}, Λ.Path x y → Finset E
  | _, _, nil _ => ∅
  | _, _, forward e p => insert e p.links
  | _, _, backward e p => insert e p.links

/-- The number of links of a path, counted with repetition. -/
def length : ∀ {x y : V}, Λ.Path x y → ℕ
  | _, _, nil _ => 0
  | _, _, forward _ p => p.length + 1
  | _, _, backward _ p => p.length + 1

/-- Concatenation of paths. -/
def append : ∀ {x y z : V}, Λ.Path x y → Λ.Path y z → Λ.Path x z
  | _, _, _, nil _, q => q
  | _, _, _, forward e p, q => forward e (p.append q)
  | _, _, _, backward e p, q => backward e (p.append q)

/-- The holonomy of a path in a configuration `g` of group elements on the links: the ordered
product of `g e` along the links followed forwards and of `(g e)⁻¹` along the links followed
backwards. -/
def holonomy {G : Type*} [Group G] (g : E → G) : ∀ {x y : V}, Λ.Path x y → G
  | _, _, nil _ => 1
  | _, _, forward e p => g e * p.holonomy g
  | _, _, backward e p => (g e)⁻¹ * p.holonomy g

@[simp]
theorem append_nil : ∀ {x y : V} (p : Λ.Path x y), p.append (nil y) = p
  | _, _, nil _ => rfl
  | _, _, forward e p => by rw [append, append_nil p]
  | _, _, backward e p => by rw [append, append_nil p]

theorem append_assoc : ∀ {x y z w : V} (p : Λ.Path x y) (q : Λ.Path y z) (r : Λ.Path z w),
    (p.append q).append r = p.append (q.append r)
  | _, _, _, _, nil _, _, _ => rfl
  | _, _, _, _, forward e p, q, r => by simp only [append, append_assoc p q r]
  | _, _, _, _, backward e p, q, r => by simp only [append, append_assoc p q r]

/-- A path followed backwards: its links in the opposite order, each in the opposite
direction. -/
def reverse : ∀ {x y : V}, Λ.Path x y → Λ.Path y x
  | _, _, nil v => nil v
  | _, _, forward e p => p.reverse.append (backward e (nil _))
  | _, _, backward e p => p.reverse.append (forward e (nil _))

@[simp]
theorem reverse_nil (v : V) : (nil v : Λ.Path v v).reverse = nil v :=
  rfl

/-- The reverse of a concatenation is the concatenation of the reverses, in the opposite
order. -/
theorem reverse_append : ∀ {x y z : V} (p : Λ.Path x y) (q : Λ.Path y z),
    (p.append q).reverse = q.reverse.append p.reverse
  | _, _, _, nil _, q => by rw [append, reverse_nil, append_nil]
  | _, _, _, forward e p, q => by rw [append, reverse, reverse, reverse_append p q, append_assoc]
  | _, _, _, backward e p, q => by rw [append, reverse, reverse, reverse_append p q, append_assoc]

/-- **Reversing a path twice gives the path back.** -/
@[simp]
theorem reverse_reverse : ∀ {x y : V} (p : Λ.Path x y), p.reverse.reverse = p
  | _, _, nil _ => rfl
  | _, _, forward e p => by
    rw [reverse, reverse_append, reverse_reverse p, reverse, reverse_nil]
    rfl
  | _, _, backward e p => by
    rw [reverse, reverse_append, reverse_reverse p, reverse, reverse_nil]
    rfl

/-- A path transported along equalities of its endpoints. Consecutive links of a plaquette or a
loop often meet at vertices that are equal but not definitionally so, such as `x + 1 - 1` and
`x` in `ZMod L`; the path is assembled with `cast` at these vertices. -/
def cast {x x' y y' : V} (hx : x = x') (hy : y = y') (p : Λ.Path x y) : Λ.Path x' y' :=
  hx ▸ hy ▸ p

@[simp]
theorem cast_rfl_rfl {x y : V} (p : Λ.Path x y) : p.cast rfl rfl = p :=
  rfl

/-- Transporting a path along equalities of its endpoints keeps its length. -/
@[simp]
theorem length_cast {x x' y y' : V} (hx : x = x') (hy : y = y') (p : Λ.Path x y) :
    (p.cast hx hy).length = p.length := by
  subst hx hy
  rfl

/-- A path transported along equalities of its endpoints has the same links. -/
@[simp]
theorem links_cast [DecidableEq E] {x x' y y' : V} (hx : x = x') (hy : y = y')
    (p : Λ.Path x y) : (p.cast hx hy).links = p.links := by
  subst hx hy
  rfl

/-- The length of a concatenation is the sum of the lengths. -/
theorem length_append : ∀ {x y z : V} (p : Λ.Path x y) (q : Λ.Path y z),
    (p.append q).length = p.length + q.length
  | _, _, _, nil _, q => by simp [append, length]
  | _, _, _, forward e p, q => by simp [append, length, length_append p q]; omega
  | _, _, _, backward e p, q => by simp [append, length, length_append p q]; omega

section Holonomy

variable {G : Type*} [Group G]

/-- The holonomy of a concatenation is the product of the holonomies. -/
theorem holonomy_append (g : E → G) : ∀ {x y z : V} (p : Λ.Path x y) (q : Λ.Path y z),
    (p.append q).holonomy g = p.holonomy g * q.holonomy g
  | _, _, _, nil _, q => by simp [append, holonomy]
  | _, _, _, forward e p, q => by
    simp only [append, holonomy, holonomy_append g p q, mul_assoc]
  | _, _, _, backward e p, q => by
    simp only [append, holonomy, holonomy_append g p q, mul_assoc]

/-- **The holonomy of the reversed path is the inverse of the holonomy.** -/
theorem holonomy_reverse (g : E → G) : ∀ {x y : V} (p : Λ.Path x y),
    p.reverse.holonomy g = (p.holonomy g)⁻¹
  | _, _, nil _ => by simp [reverse, holonomy]
  | _, _, forward e p => by
    simp [reverse, holonomy_append, holonomy_reverse g p, holonomy]
  | _, _, backward e p => by
    simp [reverse, holonomy_append, holonomy_reverse g p, holonomy]

/-- Transporting a path along equalities of its endpoints does not change its holonomy. -/
@[simp]
theorem holonomy_cast (g : E → G) {x x' y y' : V} (hx : x = x') (hy : y = y')
    (p : Λ.Path x y) : (p.cast hx hy).holonomy g = p.holonomy g := by
  subst hx hy
  rfl

/-- The holonomy of every path in the trivial configuration is trivial. -/
theorem holonomy_one : ∀ {x y : V} (q : Λ.Path x y), q.holonomy (1 : E → G) = 1
  | _, _, nil _ => rfl
  | _, _, forward _ q => by simp [holonomy, holonomy_one q]
  | _, _, backward _ q => by simp [holonomy, holonomy_one q]

/-- The holonomy of the image of a configuration under a group homomorphism is the image of the
holonomy. -/
theorem holonomy_map {H : Type*} [Group H] (φ : G →* H) (g : E → G) :
    ∀ {x y : V} (q : Λ.Path x y), q.holonomy (φ ∘ g) = φ (q.holonomy g)
  | _, _, nil _ => by simp [holonomy]
  | _, _, forward _ q => by simp [holonomy, holonomy_map φ g q]
  | _, _, backward _ q => by simp [holonomy, holonomy_map φ g q]

end Holonomy

/-- The flow of a path: the number of times it follows each link forwards, minus the number of
times it follows it backwards. -/
def flow [DecidableEq E] : ∀ {x y : V}, Λ.Path x y → E → ℤ
  | _, _, nil _ => 0
  | _, _, forward e p => Pi.single e 1 + p.flow
  | _, _, backward e p => -Pi.single e 1 + p.flow

/-- **The holonomy of a configuration that is trivial off one link** is the power of the element
of this link by the flow. -/
theorem holonomy_mulSingle [DecidableEq E] {G : Type*} [Group G] (e : E) (h : G) :
    ∀ {x y : V} (p : Λ.Path x y), p.holonomy (Pi.mulSingle e h) = h ^ p.flow e
  | _, _, nil _ => by simp [holonomy, flow]
  | _, _, forward e' p => by
    rw [holonomy, holonomy_mulSingle e h p, flow, Pi.add_apply, zpow_add]
    by_cases he : e' = e
    · subst he
      simp
    · simp [he, Ne.symm he]
  | _, _, backward e' p => by
    rw [holonomy, holonomy_mulSingle e h p, flow, Pi.add_apply, zpow_add]
    by_cases he : e' = e
    · subst he
      simp
    · simp [he, Ne.symm he]

/-- Transporting a path along equalities of its endpoints does not change its flow. -/
theorem flow_cast [DecidableEq E] {x x' y y' : V} (hx : x = x') (hy : y = y') (p : Λ.Path x y) :
    (p.cast hx hy).flow = p.flow := by
  subst hx hy
  rfl

/-- The flow of a concatenation is the sum of the flows. -/
theorem flow_append [DecidableEq E] : ∀ {x y z : V} (p : Λ.Path x y) (q : Λ.Path y z),
    (p.append q).flow = p.flow + q.flow
  | _, _, _, .nil _, q => by simp [append, flow]
  | _, _, _, .forward e p, q => by
    simp only [append, flow, flow_append p q, add_assoc]
  | _, _, _, .backward e p, q => by
    simp only [append, flow, flow_append p q, add_assoc]

/-- **The flow of the reversed path is the opposite flow.** -/
theorem flow_reverse [DecidableEq E] : ∀ {x y : V} (p : Λ.Path x y), p.reverse.flow = -p.flow
  | _, _, .nil _ => by simp [flow]
  | _, _, .forward e p => by
    simp only [reverse, flow_append, flow_reverse p, flow, add_zero, neg_add_rev]
  | _, _, .backward e p => by
    simp only [reverse, flow_append, flow_reverse p, flow, add_zero, neg_add_rev, neg_neg]

theorem sum_ite_single [DecidableEq E] [Fintype E] (P : E → Prop) [DecidablePred P] (e : E)
    (a : ℤ) : ∑ e', (if P e' then (Pi.single e a : E → ℤ) e' else 0) = if P e then a else 0 := by
  rw [Finset.sum_eq_single e (fun e' _ he' ↦ by simp [he'])
    (fun h ↦ absurd (Finset.mem_univ e) h)]
  simp

/-- The divergence of the flow of a path at a vertex: one at its start, minus one at its end. -/
theorem div_flow [DecidableEq V] [DecidableEq E] [Fintype E] :
    ∀ {x y : V} (p : Λ.Path x y) (v : V),
      ∑ e, (if Λ.src e = v then p.flow e else 0) - ∑ e, (if Λ.dst e = v then p.flow e else 0) =
        (if x = v then 1 else 0) - if y = v then 1 else 0
  | _, _, nil _, v => by simp [flow]
  | _, _, forward e p, v => by
    have ih := div_flow p v
    have hs : ∀ (P : E → Prop) [DecidablePred P],
        ∑ e', (if P e' then ((Pi.single e 1 : E → ℤ) + p.flow) e' else 0) =
          (if P e then 1 else 0) + ∑ e', (if P e' then p.flow e' else 0) := by
      intro P _
      rw [← sum_ite_single P e 1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e' _ ↦ by split_ifs <;> simp
    simp only [flow, hs]
    linarith
  | _, _, backward e p, v => by
    have ih := div_flow p v
    have hs : ∀ (P : E → Prop) [DecidablePred P],
        ∑ e', (if P e' then (-(Pi.single e 1 : E → ℤ) + p.flow) e' else 0) =
          -(if P e then 1 else 0) + ∑ e', (if P e' then p.flow e' else 0) := by
      intro P _
      rw [← sum_ite_single P e 1, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e' _ ↦ by split_ifs <;> simp
    simp only [flow, hs]
    linarith

/-- The flow of a closed path has no divergence. -/
theorem div_flow_loop [DecidableEq V] [DecidableEq E] [Fintype E] {x : V} (p : Λ.Path x x)
    (v : V) :
    ∑ e, (if Λ.src e = v then p.flow e else 0) - ∑ e, (if Λ.dst e = v then p.flow e else 0) =
      0 := by
  rw [div_flow, sub_self]

end Path

end Lattice

namespace Lattice

variable {V E : Type*}

/-- The links that have the vertex `v` as an end. -/
def linksAt [Fintype E] [DecidableEq V] (Λ : Lattice V E) (v : V) : Finset E :=
  Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v

end Lattice

end LGT
