/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.CubicalStar

/-!
# The boundary of a subset of cubes in the three-torus

A bit at `v` labels the cube based at `v`. A plaquette is occupied just when the
two bits across it differ. Orient it from the chosen cube to the unchosen one.

We record two changes of variables. The plaquette sides become four strands per
link. The plaquette corners become twelve color slots per site, including the
unused ones. These are bijections of *incidences*, also for small periodic extents.
-/

namespace LGT.DualWeights.Cubical

variable {L : ℕ}

/-- A choice of a subset of elementary cubes. -/
abbrev Region (L : ℕ) := TorusSite 3 L → Bool

/-- The three planes, indexed by the omitted axis. -/
def axes : Fin 3 ≃ {p : Fin 3 × Fin 3 // p.1 < p.2} where
  toFun := ![⟨(1, 2), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 1), by decide⟩]
  invFun := fun p ↦ Fin.ofNat 3 (3 - p.val.1.val - p.val.2.val)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The plaquettes on the interface of the two colors. -/
def active (h : Region L) (p : Plaquette 3 L) : Bool :=
  h p.1 != h (p.1 - torusUnit (axes.symm p.2))

/-- With increasing plaquette axes the positive normal points backwards only for
the `(0,2)` plane. -/
def outward (h : Region L) (p : Plaquette 3 L) : Bool :=
  if axes.symm p.2 = 1 then h p.1 else h (p.1 - torusUnit (axes.symm p.2))

/-- The occupation function of the oriented interface. -/
def boundary (h : Region L) (b : Bool) (p : Plaquette 3 L) : ℕ :=
  if active h p && (outward h p == b) then 1 else 0

/-- The color at each of the eight incident cubes. -/
def atSite (h : Region L) (v : TorusSite 3 L) : Star :=
  ![h v, h (v - torusUnit 0), h (v - torusUnit 1), h (v - torusUnit 0 - torusUnit 1),
    h (v - torusUnit 2), h (v - torusUnit 0 - torusUnit 2), h (v - torusUnit 1 - torusUnit 2),
    h (v - torusUnit 0 - torusUnit 1 - torusUnit 2)]

/-- Cube colors around a link in transverse cyclic order. -/
def ringColors (h : Region L) (e : Link 3 L) : Fin 4 → Bool :=
  sectors (atSite h e.1) (e.2, false)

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

def slotEquiv : Slot ≃ Slot where
  toFun := Function.uncurry sideSlot
  invFun := Function.uncurry ![![(1, 1), (2, 3), (1, 3), (2, 1)],
    ![(0, 1), (2, 2), (0, 3), (2, 0)], ![(0, 0), (1, 2), (0, 2), (1, 0)]]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

/-- The plaquette and side carrying a specified strand of a link. -/
def address (e : Link 3 L) (i : Fin 4) : Plaquette 3 L × Fin 4 :=
  let j := sideSlot e.2 i
  ((e.1 - sideOffset j, axes j.1), j.2)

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

theorem side_address (e : Link 3 L) (i : Fin 4) :
    side (address e i).1 (address e i).2 = e := by
  obtain ⟨v, a⟩ := e
  fin_cases a <;> fin_cases i <;>
    simp [address, sideSlot, sideOffset, axes, side, torusUnit]

/-- The site and local slot of a plaquette corner. -/
def corner (p : Plaquette 3 L) (k : Fin 4) : TorusSite 3 L × Slot :=
  let j := (axes.symm p.2, k)
  (p.1 + cornerOffset j, j)

def cornerEquiv (L : ℕ) : (Plaquette 3 L × Fin 4) ≃ (TorusSite 3 L × Slot) where
  toFun := Function.uncurry corner
  invFun := fun z ↦ ((z.1 - cornerOffset z.2, axes z.2.1), z.2.2)
  left_inv := by rintro ⟨⟨v, p⟩, i⟩; simp [corner]
  right_inv := by rintro ⟨v, a, i⟩; simp [corner]

theorem corner_address (e : Link 3 L) (i : Fin 4) (t : Bool) :
    corner (address e i).1 ((if t then colCorner else rowCorner) (address e i).2) =
      (if t then e.1 + torusUnit e.2 else e.1, cornerSlot (e.2, t) i) := by
  obtain ⟨v, a⟩ := e
  simp only [corner, address, Equiv.symm_apply_apply, cornerSlot]
  refine Prod.ext ?_ rfl
  cases t <;> fin_cases a <;> fin_cases i <;>
    simp [sideSlot, sideOffset, cornerOffset, axes, rowCorner, colCorner] <;> abel

/-- In a transverse section the occupied plaquettes are the transitions.
The order of the two transverse directions reverses the forward convention
exactly for axis 1. -/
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
