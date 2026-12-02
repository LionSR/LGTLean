/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Data.Finset.Insert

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

end Path

end Lattice

end LGT
