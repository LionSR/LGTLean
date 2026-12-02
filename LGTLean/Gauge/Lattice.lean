/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.Linarith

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
* `LGT.Lattice.Path.flow` — the signed number of times a path follows each link.
* `LGT.Lattice.Path.holonomy` — the ordered product of group elements along a path.

## Main results

* `LGT.Lattice.Path.div_flow_loop` — the flow of a closed path has no divergence.
-/

namespace LGT

/-- A lattice with vertices `V` and oriented links `E`: every link has a source and a target. -/
structure Lattice (V E : Type*) where
  /-- The vertex a link leaves. -/
  src : E → V
  /-- The vertex a link enters. -/
  dst : E → V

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

/-- The flow of a path: the number of times it follows each link forwards, minus the number of
times it follows it backwards. -/
def flow [DecidableEq E] : ∀ {x y : V}, Λ.Path x y → E → ℤ
  | _, _, nil _ => 0
  | _, _, forward e p => Pi.single e 1 + p.flow
  | _, _, backward e p => -Pi.single e 1 + p.flow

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

end LGT
