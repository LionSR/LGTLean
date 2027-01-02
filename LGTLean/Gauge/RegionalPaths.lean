/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.WilsonAdjoint

/-!
# Paths in a set of links, and a path that leaves a region at two places

A lattice `Λ` has oriented links `e` with the ends `Λ.src e`, `Λ.dst e`. `Λ.Linked S a b` says that
a path with links in the set `S` connects `a` and `b`. A configuration `x : E → G` is a pure gauge
on `S` if `x e = k (src e) (k (dst e))⁻¹` for the links of `S` and a function `k` on the vertices.

This file defines the geometry used to show that a configuration which is a pure gauge on `S` can be
told from others by the links near the boundary of a region `D` of vertices: a set `C` of links
inside `D` connects a base vertex `o` with the inner end of every link that crosses the boundary of
`D`, and a set `K` contains these crossing links and `C` (`Collar`). A `Detour` adds two sets `M`,
`N` of links of `S`, each of which connects a vertex `a` of `D` with a vertex `b` outside `D`.

## Main definitions

* `LGT.Lattice.PotentialOn`, `LGT.Lattice.Collar`, `LGT.Lattice.Detour`.

## Main results

* `LGT.Lattice.Linked.chain`.
-/

open Finset

noncomputable section

namespace LGT.Lattice

variable {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {S M N C K : Finset E}
  {a b c o : V} {D : Finset V} {G : Type*} [Group G] {x y : E → G} {k : V → G}

/-- If `f n` and `f (n + 1)` are connected in `S` for `i ≤ n < j`, then `f i` and `f j` are
connected in `S`. -/
theorem Linked.chain (f : ℕ → V) {i j : ℕ} (h : i ≤ j)
    (he : ∀ n, i ≤ n → n < j → Λ.Linked S (f n) (f (n + 1))) :
    Λ.Linked S (f i) (f j) := by
  induction j, h using Nat.le_induction with
  | base => exact .refl _ _ _
  | succ j hj ih =>
    exact (ih (fun n hi hn ↦ he n hi (Nat.lt_succ_of_lt hn))).trans
      (he j hj (Nat.lt_succ_self _))

/-- The configuration `x` is the pure gauge of `k` on `S`: `x e = k (src e) (k (dst e))⁻¹` for
`e ∈ S`. Nothing is required of the links outside `S`. -/
def PotentialOn (Λ : Lattice V E) (S : Finset E) (x : E → G) (k : V → G) :=
  ∀ e ∈ S, x e = k (Λ.src e) * (k (Λ.dst e))⁻¹

omit [DecidableEq E] in
theorem PotentialOn.mono (h : Λ.PotentialOn S x k) (h' : M ⊆ S) : Λ.PotentialOn M x k :=
  fun e he ↦ h e (h' he)

/-- The links near the boundary of the region `D` of vertices. The set `C ⊆ K` consists of links
inside `D`; every link with one end in `D` and the other outside belongs to `K`, and its end in `D`
is connected with the base vertex `o` by a path in `C`. -/
structure Collar (Λ : Lattice V E) (D : Finset V) (C K : Finset E) (o : V) : Prop where
  /-- `K` contains `C`. -/
  subset : C ⊆ K
  /-- The links of `C` have both ends in `D`. -/
  inside : ∀ e ∈ C, Λ.src e ∈ D ∧ Λ.dst e ∈ D
  /-- The links that leave `D` are in `K`, and their sources are connected with `o` in `C`. -/
  outward : ∀ e, Λ.src e ∈ D → Λ.dst e ∉ D → e ∈ K ∧ Λ.Linked C o (Λ.src e)
  /-- The links that enter `D` are in `K`, and their targets are connected with `o` in `C`. -/
  inward : ∀ e, Λ.dst e ∈ D → Λ.src e ∉ D → e ∈ K ∧ Λ.Linked C o (Λ.dst e)

/-- A `Collar` of the region `D` with two connections from `a ∈ D` to `b ∉ D`, one by links of `M`
and one by links of `N`. The set `S` contains `M`, `N` and all links inside `D`; it need not contain
the other links that cross the boundary of `D`. -/
structure Detour (Λ : Lattice V E) (D : Finset V) (S M N C K : Finset E)
    (o a b : V) : Prop extends Λ.Collar D C K o where
  /-- The first vertex lies in the region. -/
  inner : a ∈ D
  /-- The second vertex lies outside. -/
  outer : b ∉ D
  /-- A connection in `M`. -/
  route : Λ.Linked M a b
  /-- A connection in `N`. -/
  alternative : Λ.Linked N a b
  /-- `S` contains `M`. -/
  first : M ⊆ S
  /-- `S` contains `N`. -/
  second : N ⊆ S
  /-- `S` contains all links with both ends in `D`. -/
  interior : ∀ e, Λ.src e ∈ D → Λ.dst e ∈ D → e ∈ S

end LGT.Lattice

end
