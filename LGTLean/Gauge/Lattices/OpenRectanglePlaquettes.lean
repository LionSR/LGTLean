/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FundamentalGroup
import LGTLean.Gauge.Lattices.OutsideVertex
import LGTLean.Gauge.Lattices.SquareTorusWindings
import Mathlib.Tactic.Group

/-!
# The plaquettes of the open rectangle

The open rectangle of arXiv:1805.05347, Fig. 3a (lines 373–378 and 399–405), has three kinds of
plaquettes: the `m × n` unit squares of the bulk, with four links; the plaquettes at the
boundary, between two neighbouring dangling links and the link of the rectangle joining their
ends, with three links; and the plaquettes at the four corners, between the two dangling links of
a corner vertex, with two links. In `LGT.openRectangle m n` the dangling links end at the outside
vertex, and the boundary and corner plaquettes are closed paths through it
(`LGT.openRectanglePlaquette`). With the outside vertex as a point at infinity the rectangle is a
cell decomposition of the sphere whose faces are these plaquettes.

The plaquettes generate the closed paths: a configuration of elements of any group `G` on the
links with trivial holonomy around every plaquette is a coboundary, `g_ℓ = K(src ℓ)⁻¹ K(dst ℓ)`,
and so has trivial holonomy around every closed path
(`LGT.holonomy_eq_one_of_openRectanglePlaquette`). The function `K` is the holonomy along the
tree of the dangling links entering the left column and the horizontal links: from the outside
vertex into the left end of a row and along the row (`LGT.openRectanglePotential`). The tree
links satisfy `K(src ℓ) g_ℓ = K(dst ℓ)` by definition, and the other links by induction: the
vertical links from the left boundary plaquettes and the bulk plaquettes, the dangling links
entering the bottom row from the bottom left corner and the bottom boundary plaquettes, those
leaving the top row from the top left corner and the top boundary plaquettes, and those leaving
the right column from the bottom right corner and the right boundary plaquettes. The top right
corner is not needed: the product of all the plaquettes is trivial, as on the sphere. For an
abelian group the holonomies around the plaquettes therefore determine the holonomy around every
closed path (`LGT.holonomy_eq_of_openRectanglePlaquette`), the hypothesis of
`LGT.GaugeSystem.tmul_zString_mul_of_generates`.

The statements mention no gauge theory; they belong with `LGT.Lattice.FundamentalGroup` in
QICLean or Mathlib once the interface of lattices with plaquettes is settled there.

## Main definitions

* `LGT.OpenRectanglePlaquette` — the bulk, boundary and corner plaquettes of Fig. 3a.
* `LGT.openRectanglePlaquette` — each of them as a closed path of the open rectangle.
* `LGT.openRectanglePotential` — the holonomy from the outside vertex along the tree.

## Main results

* `LGT.Lattice.Path.holonomy_eq_inv_mul_of_potential` — the holonomy of a coboundary along a
  path from `x` to `y` is `K(x)⁻¹ K(y)`.
* `LGT.Lattice.Path.holonomy_mul_eq_of_forall_holonomy_eq_one` — conversely, a configuration
  with trivial holonomy around every closed path is the coboundary of its holonomy from a
  vertex.
* `LGT.holonomy_openRectanglePlaquette_bulk`, `LGT.holonomy_openRectanglePlaquette_bottom` and
  the others — the holonomies around the plaquettes, of four, three and two links.
* `LGT.openRectanglePotential_mul` — a flat configuration is the coboundary of the potential.
* `LGT.holonomy_eq_one_of_openRectanglePlaquette` — a configuration flat at the plaquettes has
  trivial holonomy around every closed path.
* `LGT.Lattice.Path.exists_potential_iff_forall_holonomy_eq_one` — on every lattice the
  coboundaries are the configurations with trivial holonomy around every closed path.
* `LGT.holonomy_eq_of_openRectanglePlaquette` — in an abelian group, the holonomies around the
  plaquettes determine those around every closed path.
-/

namespace LGT

namespace Lattice.Path

variable {V E : Type*} {Λ : Lattice V E} {G : Type*} [Group G]

/-- **The holonomy of a coboundary**: if `K(src ℓ) g_ℓ = K(dst ℓ)` for every link, the holonomy
of `g` along a path from `x` to `y` is `K(x)⁻¹ K(y)`, and it is trivial around every closed
path. -/
theorem holonomy_eq_inv_mul_of_potential (g : E → G) (K : V → G)
    (hK : ∀ e, K (Λ.src e) * g e = K (Λ.dst e)) :
    ∀ {x y : V} (p : Λ.Path x y), p.holonomy g = (K x)⁻¹ * K y
  | _, _, .nil _ => by simp
  | _, _, .forward e p => by
    rw [holonomy_forward, holonomy_eq_inv_mul_of_potential g K hK p, ← hK e]
    group
  | _, _, .backward e p => by
    rw [holonomy_backward, holonomy_eq_inv_mul_of_potential g K hK p, ← hK e]
    group

/-- **A configuration with trivial holonomy around every closed path is a coboundary**: with paths
`π_v` from a vertex `o` to every vertex and `K(v)` the holonomy along `π_v`, every link satisfies
`K(src ℓ) g_ℓ = K(dst ℓ)`, from the closed path `π_{src ℓ} ℓ π_{dst ℓ}⁻¹`. -/
theorem holonomy_mul_eq_of_forall_holonomy_eq_one {o : V} (π : ∀ v, Λ.Path o v) (g : E → G)
    (hg : ∀ p : Λ.Path o o, p.holonomy g = 1) (e : E) :
    (π (Λ.src e)).holonomy g * g e = (π (Λ.dst e)).holonomy g := by
  have h := hg ((π (Λ.src e)).append (.forward e (π (Λ.dst e)).reverse))
  rwa [holonomy_append, holonomy_forward, holonomy_reverse, ← mul_assoc, mul_inv_eq_one] at h

/-- **A configuration is a coboundary exactly when its holonomy around every closed path is
trivial**, on every lattice, connected or not: `K(v)` is the holonomy along a path to `v` from a
chosen vertex of its connected component. -/
theorem exists_potential_iff_forall_holonomy_eq_one (g : E → G) :
    (∃ K : V → G, ∀ e, K (Λ.src e) * g e = K (Λ.dst e)) ↔
      ∀ (x : V) (p : Λ.Path x x), p.holonomy g = 1 := by
  refine ⟨fun ⟨K, hK⟩ x p ↦ by simp [holonomy_eq_inv_mul_of_potential g K hK p], fun h ↦ ?_⟩
  let r : Setoid V := ⟨fun x y ↦ Nonempty (Λ.Path x y),
    ⟨fun x ↦ ⟨.nil x⟩, fun ⟨p⟩ ↦ ⟨p.reverse⟩, fun ⟨p⟩ ⟨q⟩ ↦ ⟨p.append q⟩⟩⟩
  let o : V → V := fun v ↦ (Quotient.mk r v).out
  have π : ∀ v, Λ.Path (o v) v := fun v ↦ (Quotient.exact (Quotient.out_eq (Quotient.mk r v))).some
  refine ⟨fun v ↦ (π v).holonomy g, fun e ↦ ?_⟩
  have ho : o (Λ.src e) = o (Λ.dst e) :=
    congrArg Quotient.out (Quotient.sound (s := r) ⟨.forward e (.nil _)⟩)
  have key : ∀ {a b : V} (_ : a = b) (p : Λ.Path a (Λ.src e)) (q : Λ.Path b (Λ.dst e)),
      p.holonomy g * g e = q.holonomy g := by
    rintro a _ rfl p q
    have h := h a (p.append (.forward e q.reverse))
    rwa [holonomy_append, holonomy_forward, holonomy_reverse, ← mul_assoc, mul_inv_eq_one] at h
  exact key ho _ _

end Lattice.Path

variable {m n : ℕ}

variable (m n) in
/-- The links of the open rectangle `LGT.openRectangle m n`: the horizontal and vertical links
of the rectangle, the dangling links leaving the right column and the top row, and those entering
the left column and the bottom row (arXiv:1805.05347, Fig. 3a, lines 373–378). -/
abbrev OpenRectangleLink : Type :=
  ((Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)) ⊕
    (Fin (n + 1) ⊕ Fin (m + 1)) ⊕ (Fin (n + 1) ⊕ Fin (m + 1))

/-- **The plaquettes of the open rectangle**, arXiv:1805.05347, Fig. 3a (lines 373–378 and
399–405): the bulk plaquettes, the boundary plaquettes of the bottom and top rows and of the left
and right columns, and the four corner plaquettes. -/
inductive OpenRectanglePlaquette (m n : ℕ) : Type
  /-- The unit square with lower left corner `(i, j)`, of four links. -/
  | bulk (p : Fin m × Fin n)
  /-- Below the horizontal link from `(i, 0)` to `(i + 1, 0)`, between the dangling links
  entering these vertices from below; three links. -/
  | bottom (i : Fin m)
  /-- Above the horizontal link from `(i, n)` to `(i + 1, n)`; three links. -/
  | top (i : Fin m)
  /-- Left of the vertical link from `(0, j)` to `(0, j + 1)`; three links. -/
  | left (j : Fin n)
  /-- Right of the vertical link from `(m, j)` to `(m, j + 1)`; three links. -/
  | right (j : Fin n)
  /-- The corner at `(0, 0)`, between the dangling links entering from the left and from
  below; two links. -/
  | bottomLeft
  /-- The corner at `(m, 0)`; two links. -/
  | bottomRight
  /-- The corner at `(0, n)`; two links. -/
  | topLeft
  /-- The corner at `(m, n)`; two links. -/
  | topRight

/-- **The plaquettes of the open rectangle as closed paths**, arXiv:1805.05347, Fig. 3a (lines
373–378 and 399–405). A bulk plaquette is the unit square `LGT.rectanglePlaquette`; a boundary
plaquette follows the link of the rectangle and closes through the outside vertex along the two
dangling links at its ends; a corner plaquette goes out along one dangling link of the corner
vertex and back along the other. The dangling links are `inr (inl (inl y))` leaving `(m, y)`,
`inr (inl (inr x))` leaving `(x, n)`, `inr (inr (inl y))` entering `(0, y)` and
`inr (inr (inr x))` entering `(x, 0)`. -/
def openRectanglePlaquette :
    OpenRectanglePlaquette m n → Σ x : Option (Fin (m + 1) × Fin (n + 1)),
      (openRectangle m n).Path x x
  | .bulk p => ⟨some (p.1.castSucc, p.2.castSucc), (rectanglePlaquette p).liftOutside⟩
  | .bottom i => ⟨none,
      .forward (.inr (.inr (.inr i.castSucc)) : OpenRectangleLink m n) <|
        .forward (.inl (.inl (i, 0)) : OpenRectangleLink m n) <|
          .backward (.inr (.inr (.inr i.succ)) : OpenRectangleLink m n) <| .nil none⟩
  | .top i => ⟨some (i.castSucc, Fin.last n),
      .forward (.inl (.inl (i, Fin.last n)) : OpenRectangleLink m n) <|
        .forward (.inr (.inl (.inr i.succ)) : OpenRectangleLink m n) <|
          .backward (.inr (.inl (.inr i.castSucc)) : OpenRectangleLink m n) <| .nil _⟩
  | .left j => ⟨none,
      .forward (.inr (.inr (.inl j.castSucc)) : OpenRectangleLink m n) <|
        .forward (.inl (.inr (0, j)) : OpenRectangleLink m n) <|
          .backward (.inr (.inr (.inl j.succ)) : OpenRectangleLink m n) <| .nil none⟩
  | .right j => ⟨some (Fin.last m, j.castSucc),
      .forward (.inl (.inr (Fin.last m, j)) : OpenRectangleLink m n) <|
        .forward (.inr (.inl (.inl j.succ)) : OpenRectangleLink m n) <|
          .backward (.inr (.inl (.inl j.castSucc)) : OpenRectangleLink m n) <| .nil _⟩
  | .bottomLeft => ⟨none,
      .forward (.inr (.inr (.inl 0)) : OpenRectangleLink m n) <|
        .backward (.inr (.inr (.inr 0)) : OpenRectangleLink m n) <| .nil none⟩
  | .bottomRight => ⟨none,
      .forward (.inr (.inr (.inr (Fin.last m))) : OpenRectangleLink m n) <|
        .forward (.inr (.inl (.inl 0)) : OpenRectangleLink m n) <| .nil none⟩
  | .topLeft => ⟨none,
      .forward (.inr (.inr (.inl (Fin.last n))) : OpenRectangleLink m n) <|
        .forward (.inr (.inl (.inr 0)) : OpenRectangleLink m n) <| .nil none⟩
  | .topRight => ⟨some (Fin.last m, Fin.last n),
      .forward (.inr (.inl (.inl (Fin.last n))) : OpenRectangleLink m n) <|
        .backward (.inr (.inl (.inr (Fin.last m))) : OpenRectangleLink m n) <| .nil _⟩

section Potential

variable {G : Type*} [Group G]
  (g : OpenRectangleLink m n → G)

/-- **The potential of a configuration on the open rectangle**: `1` at the outside vertex, and at
`(a, b)` the holonomy from the outside vertex along the dangling link entering `(0, b)` and the
horizontal links of the row `b` up to `(a, b)`, the tree of the proof that the plaquettes of
arXiv:1805.05347, Fig. 3a, generate the closed paths. -/
def openRectanglePotential : Option (Fin (m + 1) × Fin (n + 1)) → G
  | none => 1
  | some (a, b) => Fin.induction (motive := fun _ ↦ G) (g (.inr (.inr (.inl b))))
      (fun i k ↦ k * g (.inl (.inl (i, b)))) a

@[simp]
theorem openRectanglePotential_none : openRectanglePotential g none = 1 :=
  rfl

@[simp]
theorem openRectanglePotential_zero (b : Fin (n + 1)) :
    openRectanglePotential g (some (0, b)) = g (.inr (.inr (.inl b))) := by
  simp [openRectanglePotential]

@[simp]
theorem openRectanglePotential_succ (i : Fin m) (b : Fin (n + 1)) :
    openRectanglePotential g (some (i.succ, b)) =
      openRectanglePotential g (some (i.castSucc, b)) * g (.inl (.inl (i, b))) := by
  simp [openRectanglePotential]

/-! ### The holonomies around the plaquettes -/

/-- A bulk plaquette has the holonomy `g₁ g₂ g₃⁻¹ g₄⁻¹` of the unit square (arXiv:1805.05347,
Fig. 3a). -/
theorem holonomy_openRectanglePlaquette_bulk (p : Fin m × Fin n) :
    (openRectanglePlaquette (.bulk p)).2.holonomy g =
      g (.inl (.inl (p.1, p.2.castSucc))) * g (.inl (.inr (p.1.succ, p.2))) *
        (g (.inl (.inl (p.1, p.2.succ))))⁻¹ * (g (.inl (.inr (p.1.castSucc, p.2))))⁻¹ := by
  simp only [openRectanglePlaquette, Lattice.Path.holonomy_liftOutside,
    holonomy_rectanglePlaquette, Function.comp_apply]

/-- A boundary plaquette of the bottom row has three links (arXiv:1805.05347, Fig. 3a). -/
theorem holonomy_openRectanglePlaquette_bottom (i : Fin m) :
    (openRectanglePlaquette (.bottom i)).2.holonomy g =
      g (.inr (.inr (.inr i.castSucc))) * g (.inl (.inl (i, 0))) *
        (g (.inr (.inr (.inr i.succ))))⁻¹ := by
  change g _ * (g _ * ((g _)⁻¹ * 1)) = _
  rw [mul_one, mul_assoc]

/-- A boundary plaquette of the top row has three links (arXiv:1805.05347, Fig. 3a). -/
theorem holonomy_openRectanglePlaquette_top (i : Fin m) :
    (openRectanglePlaquette (.top i)).2.holonomy g =
      g (.inl (.inl (i, Fin.last n))) * g (.inr (.inl (.inr i.succ))) *
        (g (.inr (.inl (.inr i.castSucc))))⁻¹ := by
  change g _ * (g _ * ((g _)⁻¹ * 1)) = _
  rw [mul_one, mul_assoc]

/-- A boundary plaquette of the left column has three links (arXiv:1805.05347, Fig. 3a). -/
theorem holonomy_openRectanglePlaquette_left (j : Fin n) :
    (openRectanglePlaquette (.left j)).2.holonomy g =
      g (.inr (.inr (.inl j.castSucc))) * g (.inl (.inr (0, j))) *
        (g (.inr (.inr (.inl j.succ))))⁻¹ := by
  change g _ * (g _ * ((g _)⁻¹ * 1)) = _
  rw [mul_one, mul_assoc]

/-- A boundary plaquette of the right column has three links (arXiv:1805.05347, Fig. 3a). -/
theorem holonomy_openRectanglePlaquette_right (j : Fin n) :
    (openRectanglePlaquette (.right j)).2.holonomy g =
      g (.inl (.inr (Fin.last m, j))) * g (.inr (.inl (.inl j.succ))) *
        (g (.inr (.inl (.inl j.castSucc))))⁻¹ := by
  change g _ * (g _ * ((g _)⁻¹ * 1)) = _
  rw [mul_one, mul_assoc]

/-- The corner plaquette at `(0, 0)` has two links (arXiv:1805.05347, Fig. 3a). -/
theorem holonomy_openRectanglePlaquette_bottomLeft :
    (openRectanglePlaquette (m := m) (n := n) .bottomLeft).2.holonomy g =
      g (.inr (.inr (.inl 0))) * (g (.inr (.inr (.inr 0))))⁻¹ := by
  change g _ * ((g _)⁻¹ * 1) = _
  rw [mul_one]

/-- The corner plaquette at `(m, 0)` has two links (arXiv:1805.05347, Fig. 3a). -/
theorem holonomy_openRectanglePlaquette_bottomRight :
    (openRectanglePlaquette (m := m) (n := n) .bottomRight).2.holonomy g =
      g (.inr (.inr (.inr (Fin.last m)))) * g (.inr (.inl (.inl 0))) := by
  change g _ * (g _ * 1) = _
  rw [mul_one]

/-- The corner plaquette at `(0, n)` has two links (arXiv:1805.05347, Fig. 3a). -/
theorem holonomy_openRectanglePlaquette_topLeft :
    (openRectanglePlaquette (m := m) (n := n) .topLeft).2.holonomy g =
      g (.inr (.inr (.inl (Fin.last n)))) * g (.inr (.inl (.inr 0))) := by
  change g _ * (g _ * 1) = _
  rw [mul_one]

/-- The corner plaquette at `(m, n)` has two links (arXiv:1805.05347, Fig. 3a). -/
theorem holonomy_openRectanglePlaquette_topRight :
    (openRectanglePlaquette (m := m) (n := n) .topRight).2.holonomy g =
      g (.inr (.inl (.inl (Fin.last n)))) * (g (.inr (.inl (.inr (Fin.last m)))))⁻¹ := by
  change g _ * ((g _)⁻¹ * 1) = _
  rw [mul_one]

/-! ### The coboundary of a flat configuration -/

variable {g}

variable (hflat : ∀ i, (openRectanglePlaquette (m := m) (n := n) i).2.holonomy g = 1)
include hflat

/-- The vertical links obey `K(a, j) g = K(a, j + 1)`, from the left boundary plaquettes and the
bulk plaquettes (arXiv:1805.05347, Fig. 3a). -/
theorem openRectanglePotential_mul_vertical (a : Fin (m + 1)) (j : Fin n) :
    openRectanglePotential g (some (a, j.castSucc)) * g (.inl (.inr (a, j))) =
      openRectanglePotential g (some (a, j.succ)) := by
  induction a using Fin.induction with
  | zero =>
    have h := hflat (.left j)
    rw [holonomy_openRectanglePlaquette_left, mul_inv_eq_one] at h
    rw [openRectanglePotential_zero, openRectanglePotential_zero, h]
  | succ i ih =>
    have h := hflat (.bulk (i, j))
    rw [holonomy_openRectanglePlaquette_bulk, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
    rw [openRectanglePotential_succ, openRectanglePotential_succ, ← ih, mul_assoc, h, mul_assoc]

/-- The dangling links entering the bottom row obey `g = K(x, 0)`, from the bottom left corner
and the bottom boundary plaquettes (arXiv:1805.05347, Fig. 3a). -/
theorem openRectanglePotential_bottom (x : Fin (m + 1)) :
    g (.inr (.inr (.inr x))) = openRectanglePotential g (some (x, 0)) := by
  induction x using Fin.induction with
  | zero =>
    have h := hflat .bottomLeft
    rw [holonomy_openRectanglePlaquette_bottomLeft, mul_inv_eq_one] at h
    rw [openRectanglePotential_zero, h]
  | succ i ih =>
    have h := hflat (.bottom i)
    rw [holonomy_openRectanglePlaquette_bottom, mul_inv_eq_one] at h
    rw [openRectanglePotential_succ, ← ih, h]

/-- The dangling links leaving the top row obey `K(x, n) g = 1`, from the top left corner and the
top boundary plaquettes (arXiv:1805.05347, Fig. 3a). -/
theorem openRectanglePotential_top (x : Fin (m + 1)) :
    openRectanglePotential g (some (x, Fin.last n)) * g (.inr (.inl (.inr x))) = 1 := by
  induction x using Fin.induction with
  | zero =>
    rw [openRectanglePotential_zero, ← holonomy_openRectanglePlaquette_topLeft, hflat]
  | succ i ih =>
    have h := hflat (.top i)
    rw [holonomy_openRectanglePlaquette_top, mul_inv_eq_one] at h
    rw [openRectanglePotential_succ, mul_assoc, h, ih]

/-- The dangling links leaving the right column obey `K(m, y) g = 1`, from the bottom right
corner and the right boundary plaquettes (arXiv:1805.05347, Fig. 3a). -/
theorem openRectanglePotential_right (y : Fin (n + 1)) :
    openRectanglePotential g (some (Fin.last m, y)) * g (.inr (.inl (.inl y))) = 1 := by
  induction y using Fin.induction with
  | zero =>
    rw [← openRectanglePotential_bottom hflat, ← holonomy_openRectanglePlaquette_bottomRight,
      hflat]
  | succ j ih =>
    have h := hflat (.right j)
    rw [holonomy_openRectanglePlaquette_right, mul_inv_eq_one] at h
    rw [← openRectanglePotential_mul_vertical hflat, mul_assoc, h, ih]

/-- **A configuration flat at the plaquettes of the open rectangle is a coboundary**: with trivial
holonomy around the bulk, boundary and corner plaquettes of arXiv:1805.05347, Fig. 3a, every
link `ℓ` satisfies `K(src ℓ) g_ℓ = K(dst ℓ)` for the potential `K`. -/
theorem openRectanglePotential_mul (e) :
    openRectanglePotential g ((openRectangle m n).src e) * g e =
      openRectanglePotential g ((openRectangle m n).dst e) := by
  rcases e with ((⟨i, b⟩ | ⟨a, j⟩) | (y | x) | (y | x))
  · exact (openRectanglePotential_succ g i b).symm
  · exact openRectanglePotential_mul_vertical hflat a j
  · exact openRectanglePotential_right hflat y
  · exact openRectanglePotential_top hflat x
  · exact (one_mul _).trans (openRectanglePotential_zero g y).symm
  · exact (one_mul _).trans (openRectanglePotential_bottom hflat x)

/-- **The plaquettes of the open rectangle generate its closed paths**: a configuration of
elements of any group with trivial holonomy around the bulk, boundary and corner plaquettes of
arXiv:1805.05347, Fig. 3a (lines 399–405), has trivial holonomy around every closed path of the
open rectangle, including those through the outside vertex. -/
theorem holonomy_eq_one_of_openRectanglePlaquette {x : Option (Fin (m + 1) × Fin (n + 1))}
    (p : (openRectangle m n).Path x x) : p.holonomy g = 1 := by
  rw [Lattice.Path.holonomy_eq_inv_mul_of_potential g _ (openRectanglePotential_mul hflat) p,
    inv_mul_cancel]

end Potential

/-- **The holonomies around the plaquettes of the open rectangle determine the holonomy around
every closed path**, for configurations of an abelian group: two configurations with the same
holonomy around the bulk, boundary and corner plaquettes of arXiv:1805.05347, Fig. 3a (lines
399–405), have the same holonomy around every closed path. -/
theorem holonomy_eq_of_openRectanglePlaquette {A : Type*} [CommGroup A]
    {g g' : OpenRectangleLink m n → A}
    (h : ∀ i, (openRectanglePlaquette i).2.holonomy g = (openRectanglePlaquette i).2.holonomy g')
    {x : Option (Fin (m + 1) × Fin (n + 1))} (p : (openRectangle m n).Path x x) :
    p.holonomy g = p.holonomy g' := by
  have hinv : ∀ {y z : Option (Fin (m + 1) × Fin (n + 1))} (r : (openRectangle m n).Path y z),
      r.holonomy g'⁻¹ = (r.holonomy g')⁻¹ := fun r ↦
    Lattice.Path.holonomy_map (invMonoidHom (α := A)) g' r
  have hflat : ∀ i, (openRectanglePlaquette i).2.holonomy (g * g'⁻¹) = 1 := fun i ↦ by
    rw [Lattice.Path.holonomy_mul, hinv, h, mul_inv_cancel]
  have hp := holonomy_eq_one_of_openRectanglePlaquette hflat p
  rwa [Lattice.Path.holonomy_mul, hinv, mul_inv_eq_one] at hp

end LGT
