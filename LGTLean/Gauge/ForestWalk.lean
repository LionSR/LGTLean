/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ForestSchedule

/-!
# Transport by one reverse pass over a forest

The schedule depends only on incidence, even the choice of group
is free after fixing it. Each entry reads one current vertex value
and writes another using two multiplications and an inversion.
-/

open Finset

namespace LGT.Lattice

variable {V E : Type*} [DecidableEq V] [DecidableEq E]
  {Λ : Lattice V E} {D : Finset E} {S : Finset V} {w : List (E × Bool)}
  {G : Type*} [Group G]

/-- The new gauge value at one leaf. -/
def leafValue (Λ : Lattice V E) (x y : E → G) (e : E) (s : Bool) (k : V → G) : G :=
  if s then y e * k (Λ.dst e) * (x e)⁻¹ else (y e)⁻¹ * k (Λ.src e) * x e

/-- Compute a transporting gauge by one backwards sweep, starting at identity. -/
def walk (Λ : Lattice V E) (x y : E → G) (w : List (E × Bool)) : V → G :=
  w.foldr (fun p k ↦ Function.update k (Λ.tip p.1 p.2) (Λ.leafValue x y p.1 p.2 k)) 1

omit [DecidableEq E] in
theorem walk_cons (x y : E → G) (e : E) (s : Bool) :
    Λ.walk x y ((e, s) :: w) = Function.update (Λ.walk x y w) (Λ.tip e s)
      (Λ.leafValue x y e s (Λ.walk x y w)) := rfl

theorem Peels.walk_outside (h : Λ.Peels D S w) (x y : E → G) {v : V} (hv : v ∉ S) :
    Λ.walk x y w v = 1 := by
  induction h with
  | nil => rfl
  | cons he hd hn t ih =>
    rw [walk_cons, Function.update_of_ne (fun h ↦ hv (mem_insert.2 (Or.inl h)))]
    exact ih fun h ↦ hv (mem_insert_of_mem h)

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
