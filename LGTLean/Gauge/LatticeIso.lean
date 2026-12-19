/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import Mathlib.Logic.Equiv.Defs

/-!
# Isomorphisms of lattices

An isomorphism of lattices is a bijection of the vertices and a bijection of the links such that
the image of a link joins the images of its ends. The orientation of a link is a convention of
the lattice (`docs/plan.md`, section 2.4), so the isomorphism may reverse some links: where
`rev` holds, the image of a link runs from the image of its target to the image of its source.
The reversed lattice, with the source and the target of every link exchanged, is the target of
the isomorphism that is the identity on vertices and links and reverses every link. In
arXiv:2410.18947 the gauge-invariant projected entangled pair states live on an oriented graph
(Definition (gPEPS), lines 755–776), and `thm:1` (lines 853–870) concerns both ends of a link;
the reversal exchanges the two ends.

The objects here are the vertices and the oriented links only; the transport of the states and
operators of a model along an isomorphism is stated where those objects are defined
(`LGTLean.States.PEPS.Transport` for gauge-invariant projected entangled pair states).

## Main definitions

* `LGT.Lattice.reverse` — the lattice with every link reversed.
* `LGT.Lattice.Iso` — an isomorphism of lattices reversing the links where `rev` holds.
* `LGT.Lattice.Iso.toReverse` — the isomorphism from a lattice to its reverse.
-/

namespace LGT

namespace Lattice

variable {V E V' E' : Type*}

/-- The **reversed lattice**: the same vertices and links, the source and the target of every link
exchanged. The orientation of the graph on which a gauge-invariant projected entangled pair
state is defined (arXiv:2410.18947, Definition (gPEPS), lines 755–776) is a convention, which
the reversal changes. -/
def reverse (Λ : Lattice V E) : Lattice V E :=
  ⟨Λ.dst, Λ.src⟩

/-- The sources of the reversed lattice are the targets (arXiv:2410.18947, lines 755–764). -/
@[simp]
theorem reverse_src (Λ : Lattice V E) : Λ.reverse.src = Λ.dst :=
  rfl

/-- The targets of the reversed lattice are the sources (arXiv:2410.18947, lines 755–764). -/
@[simp]
theorem reverse_dst (Λ : Lattice V E) : Λ.reverse.dst = Λ.src :=
  rfl

/-- Reversing the links twice gives the lattice back (arXiv:2410.18947, lines 755–764). -/
@[simp]
theorem reverse_reverse (Λ : Lattice V E) : Λ.reverse.reverse = Λ :=
  rfl

/-- An **isomorphism of lattices** `Λ ≅ Λ'` that reverses the links where `rev` holds: bijections
of the vertices and of the links such that the image of a link `e` runs from the image of the
source of `e` to the image of its target, or, where `rev e` holds, from the image of its target to
the image of its source. The two halves of `thm:1` of arXiv:2410.18947 (lines 853–870) are
exchanged by the isomorphism onto the reversed lattice. -/
structure Iso (Λ : Lattice V E) (Λ' : Lattice V' E') where
  /-- The bijection of the vertices. -/
  vertex : V ≃ V'
  /-- The bijection of the links. -/
  link : E ≃ E'
  /-- The links whose orientation the isomorphism reverses. -/
  rev : E → Bool
  /-- The source of the image of a link is the image of its source, or of its target where the
  link is reversed. -/
  src_link : ∀ e, Λ'.src (link e) = vertex (if rev e then Λ.dst e else Λ.src e)
  /-- The target of the image of a link is the image of its target, or of its source where the
  link is reversed. -/
  dst_link : ∀ e, Λ'.dst (link e) = vertex (if rev e then Λ.src e else Λ.dst e)

namespace Iso

/-- The identity isomorphism of a lattice, which reverses no link (arXiv:2410.18947, lines
755–764). -/
def refl (Λ : Lattice V E) : Λ.Iso Λ :=
  ⟨Equiv.refl V, Equiv.refl E, fun _ ↦ false, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The isomorphism from a lattice to its reverse: the identity on vertices and links, reversing
every link (arXiv:2410.18947, lines 755–764). -/
def toReverse (Λ : Lattice V E) : Λ.Iso Λ.reverse :=
  ⟨Equiv.refl V, Equiv.refl E, fun _ ↦ true, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The isomorphism onto the reversed lattice reverses every link (arXiv:2410.18947, lines
755–764). -/
@[simp]
theorem toReverse_rev (Λ : Lattice V E) (e : E) : (toReverse Λ).rev e = true :=
  rfl

end Iso

end Lattice

end LGT
