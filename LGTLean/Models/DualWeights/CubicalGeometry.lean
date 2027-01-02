/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.CubicalStar

/-!
# The boundary surface of a set of cubes in the three-dimensional torus

Setting: choose a subset `h` of the unit cubes of the torus `(ℤ/L)³` (`Region L`). A plaquette is
*active* if exactly one of the two cubes next to it is chosen; the active plaquettes, oriented
from the chosen to the other cube, form the boundary surface of `h`. Here the cube at `v` is the
one with the corners `v` and `v + (1, 1, 1)`.

Two sets of incidences are described by explicit bijections, which hold for every `L ≥ 1`:

* the pairs (plaquette, side) correspond to the pairs (link, `i`), `i = 0, …, 3`: four plaquettes
  meet at a link, numbered cyclically around it (`address`);
* the pairs (plaquette, corner) correspond to the pairs (site, slot): twelve plaquette corners
  meet at a site, and a *slot* is the plane of the plaquette, given by the normal axis, with the
  number of its corner (`corner`).

The eight cubes at a site determine the surface near it (`atSite`), and the four cubes around a
link determine which of the four plaquettes at the link are active: the plaquette number `i` is
active if the cubes `i - 1` and `i` differ. The orientation then decides whether the link variable
or its conjugate occurs in the trace.

## Main definitions

* `LGT.DualWeights.Cubical.Region`, `LGT.DualWeights.Cubical.active`,
  `LGT.DualWeights.Cubical.boundary`, `LGT.DualWeights.Cubical.atSite`,
  `LGT.DualWeights.Cubical.ringColors`

## Main results

* `LGT.DualWeights.Cubical.address_orientation`, `LGT.DualWeights.Cubical.corner_address`
-/

namespace LGT.DualWeights.Cubical

variable {L : ℕ}

/-- A set of unit cubes of the three-dimensional torus: `h v = true` if the cube with lowest
corner `v` is chosen. -/
abbrev Region (L : ℕ) := TorusSite 3 L → Bool

/-- The three planes, indexed by the omitted axis. -/
def axes : Fin 3 ≃ {p : Fin 3 × Fin 3 // p.1 < p.2} where
  toFun := ![⟨(1, 2), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 1), by decide⟩]
  invFun := fun p ↦ Fin.ofNat 3 (3 - p.val.1.val - p.val.2.val)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- Whether the plaquette `p` lies on the surface: exactly one of the two cubes next to it is
chosen. -/
def active (h : Region L) (p : Plaquette 3 L) : Bool :=
  h p.1 != h (p.1 - torusUnit (axes.symm p.2))

/-- Whether the usual orientation of an active plaquette points from the chosen to the other cube.
With the directions of a plaquette in increasing order its normal is the positive axis, except for
the plane `(0, 2)`, where it is the negative one. -/
def outward (h : Region L) (p : Plaquette 3 L) : Bool :=
  if axes.symm p.2 = 1 then h p.1 else h (p.1 - torusUnit (axes.symm p.2))

/-- The occupation numbers of the surface: `boundary h true p = 1` if `p` is active with its usual
orientation outward, `boundary h false p = 1` if it is active with the opposite one, and `0`
otherwise. -/
def boundary (h : Region L) (b : Bool) (p : Plaquette 3 L) : ℕ :=
  if active h p && (outward h p == b) then 1 else 0

/-- The eight cubes that meet at the site `v`, each marked as chosen or not. The entry with the
index `∑ b_a 2^a` is the cube at `v - ∑ b_a e_a`. -/
def atSite (h : Region L) (v : TorusSite 3 L) : Star :=
  ![h v, h (v - torusUnit 0), h (v - torusUnit 1), h (v - torusUnit 0 - torusUnit 1),
    h (v - torusUnit 2), h (v - torusUnit 0 - torusUnit 2), h (v - torusUnit 1 - torusUnit 2),
    h (v - torusUnit 0 - torusUnit 1 - torusUnit 2)]

/-- The four cubes around a link, in cyclic order, each marked as chosen or not. -/
def ringColors (h : Region L) (e : Link 3 L) : Fin 4 → Bool :=
  sectors (atSite h e.1) (e.2, false)

/-- The four cubes around the link that ends at `v` in the direction `a`, read off from the eight
cubes at `v`. -/
theorem ringColors_column (h : Region L) (v : TorusSite 3 L) (a : Fin 3) :
    ringColors h (v - torusUnit a, a) = sectors (atSite h v) (a, true) := by
  funext i
  fin_cases a <;> fin_cases i <;>
    simp [ringColors, sectors, atSite] <;> congr 1 <;> abel

/-- Site of the link relative to the base of its plaquette. -/
def sideOffset (j : Slot) : TorusSite 3 L :=
  ![0, torusUnit (axes j.1).val.1, torusUnit (axes j.1).val.2, 0] j.2

/-- Site of the corner relative to the base of its plaquette. -/
def cornerOffset (j : Slot) : TorusSite 3 L :=
  let u : TorusSite 3 L := torusUnit (axes j.1).val.1
  let v : TorusSite 3 L := torusUnit (axes j.1).val.2
  ![0, u, u + v, v] j.2

/-- The bijection between the pairs (axis of a link, number of a plaquette around it) and the
pairs (normal of the plaquette, number of the side). -/
def slotEquiv : Slot ≃ Slot where
  toFun := Function.uncurry sideSlot
  invFun := Function.uncurry ![![(1, 1), (2, 3), (1, 3), (2, 1)],
    ![(0, 1), (2, 2), (0, 3), (2, 0)], ![(0, 0), (1, 2), (0, 2), (1, 0)]]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The plaquette with the number `i` around the link `e`, and the number of the side of this
plaquette that is `e`. -/
def address (e : Link 3 L) (i : Fin 4) : Plaquette 3 L × Fin 4 :=
  let j := sideSlot e.2 i
  ((e.1 - sideOffset j, axes j.1), j.2)

/-- The bijection between the pairs (link, number of a plaquette around it) and the pairs
(plaquette, number of a side). -/
def addressEquiv (L : ℕ) : (Link 3 L × Fin 4) ≃ (Plaquette 3 L × Fin 4) where
  toFun := Function.uncurry address
  invFun := fun z ↦
    let j := (axes.symm z.1.2, z.2)
    ((z.1.1 + sideOffset j, (slotEquiv.symm j).1), (slotEquiv.symm j).2)
  left_inv := by
    rintro ⟨⟨v, a⟩, i⟩
    have h : slotEquiv.symm (sideSlot a i) = (a, i) := slotEquiv.symm_apply_apply (a, i)
    simp [address, h]
  right_inv := by
    rintro ⟨⟨v, p⟩, i⟩
    have h (j) : sideSlot (slotEquiv.symm j).1 (slotEquiv.symm j).2 = j :=
      slotEquiv.apply_symm_apply j
    simp [address, h]

/-- The side of the plaquette given by `address e i` is the link `e`. -/
theorem side_address (e : Link 3 L) (i : Fin 4) :
    side (address e i).1 (address e i).2 = e := by
  obtain ⟨v, a⟩ := e
  fin_cases a <;> fin_cases i <;>
    simp [address, sideSlot, sideOffset, axes, side, torusUnit]

/-- The site and local slot of a plaquette corner. -/
def corner (p : Plaquette 3 L) (k : Fin 4) : TorusSite 3 L × Slot :=
  let j := (axes.symm p.2, k)
  (p.1 + cornerOffset j, j)

/-- The bijection between the pairs (plaquette, number of a corner) and the pairs (site, slot). -/
def cornerEquiv (L : ℕ) : (Plaquette 3 L × Fin 4) ≃ (TorusSite 3 L × Slot) where
  toFun := Function.uncurry corner
  invFun := fun z ↦ ((z.1 - cornerOffset z.2, axes z.2.1), z.2.2)
  left_inv := by rintro ⟨⟨v, p⟩, i⟩; simp [corner]
  right_inv := by rintro ⟨v, a, i⟩; simp [corner]

/-- The corners of the plaquette `address e i` at the two ends of `e`, as slots at the sites `e.1`
and `e.1 + e_a`. -/
theorem corner_address (e : Link 3 L) (i : Fin 4) (t : Bool) :
    corner (address e i).1 ((if t then colCorner else rowCorner) (address e i).2) =
      (if t then e.1 + torusUnit e.2 else e.1, cornerSlot (e.2, t) i) := by
  obtain ⟨v, a⟩ := e
  simp only [corner, address, Equiv.symm_apply_apply, cornerSlot]
  refine Prod.ext ?_ rfl
  cases t <;> fin_cases a <;> fin_cases i <;>
    simp [sideSlot, sideOffset, cornerOffset, axes, rowCorner, colCorner] <;> abel

/-- **The surface around a link.** The plaquette number `i` around the link `e` is active if and
only if the cubes `i` and `i - 1` around `e` differ. If it is active, the trace contains the
variable of `e`, and not its conjugate, exactly when the mark of the cube `i` equals the truth
value of `e.2 = 1`. -/
theorem address_orientation (h : Region L) (e : Link 3 L) (i : Fin 4) :
    let p := (address e i).1
    let k := (address e i).2
    let r := ringColors h e
    active h p = (r i != r (i - 1)) ∧
    (active h p → isForward (outward h p) k = (r i == (e.2 == 1))) := by
  obtain ⟨v, a⟩ := e
  have h10 : v - torusUnit 1 - torusUnit 0 = v - torusUnit 0 - torusUnit 1 := by abel
  have h20 : v - torusUnit 2 - torusUnit 0 = v - torusUnit 0 - torusUnit 2 := by abel
  have h21 : v - torusUnit 2 - torusUnit 1 = v - torusUnit 1 - torusUnit 2 := by abel
  have hflip : ∀ b c : Bool, (b != c) = (c != b) := by decide
  have hneq : ∀ b c : Bool, ((¬b = c) → c = !b) ↔ True := by decide
  have hneq' : ∀ b c : Bool, ((¬b = c) → b = !c) ↔ True := by decide
  simp only [active, outward, address, Equiv.symm_apply_apply]
  fin_cases a <;> fin_cases i <;>
    simp [sideSlot, sideOffset, axes, isForward, ringColors, sectors, hflip, hneq, hneq',
      atSite, show (0 : Fin 4) - 1 = 3 by rfl, show (2 : Fin 4) - 1 = 1 by rfl,
      show (3 : Fin 4) - 1 = 2 by rfl, h10, h20, h21]

end LGT.DualWeights.Cubical
