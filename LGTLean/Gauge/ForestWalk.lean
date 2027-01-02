/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ForestSchedule

/-!
# Computing a gauge transformation on a forest in one pass

Let `w` be a list of the links of `D` in which each link has a free end, an end that belongs to no
later link (`Peels D S w`, `LGTLean/Gauge/ForestSchedule.lean`), and let `x, y : E → G` be two
configurations. Starting with `k = 1` and going through the list from its end to its beginning, one
sets `k` at the free end of each link to the value for which `k (src e) x e (k (dst e))⁻¹ = y e`.
The result `Λ.walk x y w` satisfies this equation for all links of `D` and is `1` at all vertices
that are no free ends. The list does not depend on the group or the configurations.

## Main definitions

* `LGT.Lattice.leafValue`, `LGT.Lattice.walk`.

## Main results

* `LGT.Lattice.Peels.walk_solves`, `LGT.Lattice.Peels.walk_outside`.
-/

open Finset

namespace LGT.Lattice

variable {V E : Type*} [DecidableEq V] [DecidableEq E]
  {Λ : Lattice V E} {D : Finset E} {S : Finset V} {w : List (E × Bool)}
  {G : Type*} [Group G]

/-- The value at the end `Λ.tip e s` of the link `e` that solves
`k (src e) x e (k (dst e))⁻¹ = y e`, for given `k` at the other end. -/
def leafValue (Λ : Lattice V E) (x y : E → G) (e : E) (s : Bool) (k : V → G) : G :=
  if s then y e * k (Λ.dst e) * (x e)⁻¹ else (y e)⁻¹ * k (Λ.src e) * x e

/-- The function on the vertices that is obtained from the constant `1` by setting the values at the
free ends of the links of the list, from the last link to the first. -/
def walk (Λ : Lattice V E) (x y : E → G) (w : List (E × Bool)) : V → G :=
  w.foldr (fun p k ↦ Function.update k (Λ.tip p.1 p.2) (Λ.leafValue x y p.1 p.2 k)) 1

omit [DecidableEq E] in
theorem walk_cons (x y : E → G) (e : E) (s : Bool) :
    Λ.walk x y ((e, s) :: w) = Function.update (Λ.walk x y w) (Λ.tip e s)
      (Λ.leafValue x y e s (Λ.walk x y w)) := rfl

/-- The function is `1` at the vertices that are not free ends. -/
theorem Peels.walk_outside (h : Λ.Peels D S w) (x y : E → G) {v : V} (hv : v ∉ S) :
    Λ.walk x y w v = 1 := by
  induction h with
  | nil => rfl
  | cons he hd hn t ih =>
    rw [walk_cons, Function.update_of_ne (fun h ↦ hv (mem_insert.2 (Or.inl h)))]
    exact ih fun h ↦ hv (mem_insert_of_mem h)

/-- The gauge transformation `k = Λ.walk x y w` transforms `x` into `y` on `D`:
`k (src e) x e (k (dst e))⁻¹ = y e` for every `e ∈ D`. -/
theorem Peels.walk_solves (h : Λ.Peels D S w) (x y : E → G) :
    ∀ e ∈ D, Λ.walk x y w (Λ.src e) * x e * (Λ.walk x y w (Λ.dst e))⁻¹ = y e := by
  induction h with
  | nil => simp
  | @cons e s D S w he hd hv t ih =>
    intro a ha
    rw [walk_cons]
    rcases mem_insert.1 ha with rfl | hm
    · cases s <;> simp [tip, leafValue, hd, Ne.symm hd, mul_assoc]
    rw [Function.update_of_ne (show Λ.src a ≠ Λ.tip e s from
        fun h ↦ hv (h ▸ src_mem_endpoints hm)),
      Function.update_of_ne (show Λ.dst a ≠ Λ.tip e s from
        fun h ↦ hv (h ▸ dst_mem_endpoints hm))]
    exact ih _ hm

end LGT.Lattice
