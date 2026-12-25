/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Divergence

/-!
# The lattice of finitely many links

For a finite set `Y` of links of a lattice, possibly infinite, and a map `κ : V → V'` of the
vertices, `LGT.Lattice.sublattice` is the lattice with the links of `Y` and the vertices `V'`. The
map `κ` serves to replace the infinitely many vertices away from `Y` by one
(`LGT.Lattice.keepVertices`), so that the sublattice has finitely many vertices as well. A path that
uses only links of `Y` is a path in the sublattice (`LGT.Lattice.Path.toSublattice`) with the same
flow (`LGT.Lattice.Path.flow_toSublattice`).

If a configuration of fluxes on `Y` has no divergence at the vertices of the sublattice, then the
pairing `Σ_e (α(src e) - α(dst e)) l_e` with the gradient of a function `α` on the vertices of the
whole lattice is zero (`LGT.Lattice.sum_sub_mul_eq_zero_of_divergence_sublattice`), so that the
configuration obeys Gauss' law in the whole lattice.

## Main definitions

* `LGT.Lattice.sublattice` — the lattice of the links of a finite set.
* `LGT.Lattice.keepVertices` — the vertices of finitely many links and one vertex for all others.
* `LGT.Lattice.Path.toSublattice` — a path in the sublattice.

## Main results

* `LGT.Lattice.Path.flow_toSublattice` — the flow in the sublattice.
* `LGT.Lattice.sum_sub_mul_eq_zero_of_divergence_sublattice` — Gauss' law in the whole lattice.
-/

namespace LGT

namespace Lattice

variable {V E V' : Type*} (Λ : Lattice V E) (Y : Finset E) (κ : V → V')

/-- **The lattice with the links of `Y`**, the vertices renamed by the map `κ`, which may identify
some of them. -/
def sublattice : Lattice V' Y where
  src e := κ (Λ.src e)
  dst e := κ (Λ.dst e)

variable {Λ} in
/-- **A path with links in `Y` as a path in the sublattice.** -/
def Path.toSublattice [DecidableEq E] :
    ∀ {x y : V} (p : Λ.Path x y), p.links ⊆ Y → (Λ.sublattice Y κ).Path (κ x) (κ y)
  | _, _, .nil v, _ => .nil (κ v)
  | _, _, .forward e p, h =>
    .forward (Λ := Λ.sublattice Y κ) ⟨e, h (Finset.mem_insert_self _ _)⟩
      (p.toSublattice ((Finset.subset_insert _ _).trans h))
  | _, _, .backward e p, h =>
    .backward (Λ := Λ.sublattice Y κ) ⟨e, h (Finset.mem_insert_self _ _)⟩
      (p.toSublattice ((Finset.subset_insert _ _).trans h))

variable {Λ} in
/-- **The flow of a path in the sublattice** is that in the whole lattice. -/
theorem Path.flow_toSublattice [DecidableEq E] :
    ∀ {x y : V} (p : Λ.Path x y) (h : p.links ⊆ Y) (e : Y),
      (p.toSublattice Y κ h).flow e = p.flow e
  | _, _, .nil v, _, _ => rfl
  | _, _, .forward e' p, h, e => by
    change (Pi.single (⟨e', _⟩ : Y) 1 + (p.toSublattice Y κ _).flow : Y → ℤ) e =
      (Pi.single e' 1 + p.flow : E → ℤ) e
    rw [Pi.add_apply, Pi.add_apply, p.flow_toSublattice ((Finset.subset_insert _ _).trans h) e]
    simp only [Pi.single_apply, Subtype.ext_iff]
  | _, _, .backward e' p, h, e => by
    change (-Pi.single (⟨e', _⟩ : Y) 1 + (p.toSublattice Y κ _).flow : Y → ℤ) e =
      (-Pi.single e' 1 + p.flow : E → ℤ) e
    rw [Pi.add_apply, Pi.add_apply, p.flow_toSublattice ((Finset.subset_insert _ _).trans h) e,
      Pi.neg_apply, Pi.neg_apply]
    simp only [Pi.single_apply, Subtype.ext_iff]

variable [DecidableEq V]

/-- The vertices of the links of `Y`. -/
def endpoints : Finset V :=
  Y.image Λ.src ∪ Y.image Λ.dst

/-- **The vertices of the links of `Y` are kept, all others become one vertex.** -/
def keepVertices (v : V) : Option (Λ.endpoints Y) :=
  if h : v ∈ Λ.endpoints Y then some ⟨v, h⟩ else none

theorem keepVertices_of_mem {v : V} (h : v ∈ Λ.endpoints Y) :
    Λ.keepVertices Y v = some ⟨v, h⟩ :=
  dite_eq_left h

/-- **Gauss' law in the whole lattice.** If the fluxes `l` on the links of `Y` have no divergence in
the sublattice, then `Σ_e (α(src e) - α(dst e)) l_e = 0` for every function `α` on the vertices of
the whole lattice. -/
theorem sum_sub_mul_eq_zero_of_divergence_sublattice {R : Type*} [Ring R] {l : Y → ℤ}
    (h : ∀ v, (Λ.sublattice Y (Λ.keepVertices Y)).divergence l v = 0) (α : V → R) :
    ∑ e : Y, (α (Λ.src e) - α (Λ.dst e)) * (l e : R) = 0 := by
  have h1 := sum_mul_divergence (Λ := Λ.sublattice Y (Λ.keepVertices Y)) l
    fun v ↦ v.elim (0 : R) fun v ↦ α v
  simp only [h, Int.cast_zero, mul_zero, Finset.sum_const_zero] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h2 : (Λ.sublattice Y (Λ.keepVertices Y)).src e =
      some ⟨Λ.src e, Finset.mem_union_left _ (Finset.mem_image_of_mem _ e.2)⟩ :=
    Λ.keepVertices_of_mem Y _
  have h3 : (Λ.sublattice Y (Λ.keepVertices Y)).dst e =
      some ⟨Λ.dst e, Finset.mem_union_right _ (Finset.mem_image_of_mem _ e.2)⟩ :=
    Λ.keepVertices_of_mem Y _
  rw [h2, h3]
  rfl

end Lattice

end LGT
