/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Intervals
import LGTLean.Models.PureGauge.Double.Endpoints

/-!
# A forest on the torus with one root in every rectangle

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. Let `r ≥ 1`. The coordinates `0, …, L - 1` are cut into intervals of `r` points,
the last one possibly shorter. Products of two intervals are rectangles, and the root of a rectangle
is its last vertex in both directions.

Each vertex `v` that is not a root has one outgoing link in the forest `forest L r`: the horizontal
one if `v` is not in the last column of its rectangle, and the vertical one if it is (`reg r v`). So
a path in the forest goes to the right until the last column and then up to the root. The sum of the
coordinates increases along every link of the forest. There are `chunks L r ^ 2` roots, and `L²`
minus this number forest links.

In the following files a configuration is used as a set of coordinates in which the register of the
link `reg r v` holds the gauge at `v`.

## Main definitions

* `LGT.QuantumDouble.Forest.roots`, `LGT.QuantumDouble.Forest.reg`,
  `LGT.QuantumDouble.Forest.forest`.

## Main results

* `LGT.QuantumDouble.Forest.roots_card`, `LGT.QuantumDouble.Forest.forest_card`,
  `LGT.QuantumDouble.Forest.forest_compl`: the numbers of roots, of forest links and of other links.
* `LGT.QuantumDouble.Forest.level_inc`: the sum of the coordinates increases along the links of the
  forest.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic

noncomputable section

namespace LGT.QuantumDouble.Forest

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

/-- Whether a residue is the last point of its interval is decidable. -/
instance (r : ℕ) (x : ZMod L) : Decidable (tip r x) := by unfold tip; infer_instance

/-- The vertices whose two coordinates are the last points of their intervals, one for each
rectangle. -/
def roots (L r : ℕ) [NeZero L] : Finset (ZMod L × ZMod L) :=
  univ.filter fun v ↦ tip r v.1 ∧ tip r v.2

@[simp] theorem mem_roots {v : 𝒱} : v ∈ roots L r ↔ tip r v.1 ∧ tip r v.2 := by
  simp [roots]

/-- For `r ≥ 1` there are `chunks L r ^ 2` roots. -/
theorem roots_card (hr : 0 < r) : (roots L r).card = chunks L r ^ 2 := by
  let f (i : Fin (chunks L r) × Fin (chunks L r)) :=
    (point L r i.1 0, point L r i.2 0)
  have hi : Function.LeftInverse (fun v ↦ (bucket r v.1, bucket r v.2)) f := by
    intro i
    simp [f, bucket_point hr]
  have he : roots L r = univ.image f := by
    ext v
    rw [mem_roots, mem_image]
    constructor
    · exact fun h ↦ ⟨_, mem_univ (bucket r v.1, bucket r v.2), Prod.ext h.1.symm h.2.symm⟩
    rintro ⟨i, -, rfl⟩
    exact ⟨(tip_point hr (Nat.zero_le _)).2 rfl, (tip_point hr (Nat.zero_le _)).2 rfl⟩
  rw [he, card_image_of_injective _ hi.injective]
  simp [sq]

/-- The outgoing link of the vertex `v` in the forest: vertical if `v` lies in the last column
of its rectangle, and horizontal otherwise. For a root this link does not belong to the
forest. -/
def reg (r : ℕ) (v : 𝒱) : ℰ := (v, decide (tip r v.1))

/-- Different vertices have different outgoing links. -/
theorem reg_inj : Function.Injective (reg (L := L) r) := fun _ _ h ↦ congrArg Prod.fst h

/-- The links of the forest: the outgoing links `reg r v` of the vertices that are not roots. -/
def forest (L r : ℕ) [NeZero L] : Finset ((ZMod L × ZMod L) × Bool) :=
  (roots L r)ᶜ.image (reg r)

/-- A link belongs to the forest if and only if its source `v` is not a root and it is the link
`reg r v`. -/
theorem mem_forest {e : ℰ} : e ∈ forest L r ↔ e.1 ∉ roots L r ∧ reg r e.1 = e := by
  rw [forest, mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨mem_compl.1 hv, rfl⟩
  exact fun h ↦ ⟨_, mem_compl.2 h.1, h.2⟩

@[simp] theorem reg_mem {v : 𝒱} : reg r v ∈ forest L r ↔ v ∉ roots L r := by
  rw [mem_forest]
  exact and_iff_left rfl

/-- The number of forest links and the number of roots add up to `L²`. -/
theorem forest_card (L r : ℕ) [NeZero L] :
    (forest L r).card + (roots L r).card = L ^ 2 := by
  rw [forest, card_image_of_injective _ reg_inj, card_compl_add_card]
  simp [sq]

/-- The number of links outside the forest is `L²` plus the number of roots. -/
theorem forest_compl (L r : ℕ) [NeZero L] :
    (forest L r)ᶜ.card = L ^ 2 + (roots L r).card := by
  have := forest_card L r
  rw [card_compl]
  simp only [Fintype.card_prod, Fintype.card_bool, ZMod.card, ← sq]
  omega

/-- The horizontal link at `(x, y)` belongs to the forest if and only if `x` is not the last
point of its interval. -/
theorem horizontal {x y : ZMod L} :
    ((x, y), false) ∈ forest L r ↔ ¬ tip r x := by
  simp only [mem_forest, mem_roots, reg, Prod.mk.injEq, decide_eq_false_iff_not]
  tauto

/-- The vertical link at `(x, y)` belongs to the forest if and only if `x` is the last point of its
interval and `y` is not. -/
theorem vertical {x y : ZMod L} :
    ((x, y), true) ∈ forest L r ↔ tip r x ∧ ¬ tip r y := by
  simp only [mem_forest, mem_roots, reg, Prod.mk.injEq, decide_eq_true_eq]
  tauto

/-- For `r ≥ 1` the sum of the coordinates, with representatives `0, …, L - 1`, increases along
every link of the forest. -/
theorem level_inc (hr : 0 < r) {e : ℰ} (he : e ∈ forest L r) :
    level e.1 < level ((squareTorus L).dst e) := by
  rcases e with ⟨⟨x, y⟩, b⟩
  cases b
  · simp [level, (interior hr (horizontal.1 he)).1]
  · simp [level, (interior hr (vertical.1 he).2).1]

end LGT.QuantumDouble.Forest

end
