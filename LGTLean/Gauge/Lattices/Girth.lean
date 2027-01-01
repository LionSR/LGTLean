/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.LinkSupport
import LGTLean.Gauge.Lattices.HypercubicOpen
import LGTLean.Gauge.Lattices.HypercubicTorus
import LGTLean.Gauge.Lattices.SquareTorusLinks

/-!
# The girth of the square and hypercubic lattices is four

The shortest cycles of the square and hypercubic lattices are the plaquettes. The sum of the
coordinates of a vertex increases by one along every link, which excludes loops and triangles
(`LGT.Lattice.IsTriangleFree.of_potential`); on the tori this needs a period `L ≥ 4`, since a line
of links around a torus of period `L` is a cycle of length `L`. Hence a nonempty set of links in
which no vertex has degree one has at least four links
(`LGT.Lattice.IsTriangleFree.four_le_card`).

## Main results

* `LGT.isTriangleFree_squareTorus`, `LGT.girth_squareTorus` — the square torus, `L ≥ 4`.
* `LGT.isTriangleFree_hypercubicTorus`, `LGT.girth_hypercubicTorus` — the hypercubic torus in
  every dimension, `L ≥ 4`.
* `LGT.isTriangleFree_hypercubicOpen`, `LGT.girth_hypercubicOpen` — the open hypercubic lattice in
  every dimension, for every `L`.
-/

namespace LGT

variable {L d : ℕ}

/-- **The square torus of period `L ≥ 4` has no loops, double links or triangles.** -/
theorem isTriangleFree_squareTorus (hL : 4 ≤ L) : (squareTorus L).IsTriangleFree := by
  obtain ⟨h1, h2⟩ := one_ne_zero_two_ne_zero_of_two_lt (L := L) (by omega)
  refine .of_potential (n := L) (by omega) (by omega) (fun v ↦ v.1 + v.2) ?_ ?_
  · rintro ⟨⟨a, b⟩, _ | _⟩ <;> simp only <;> ring
  · rintro ⟨⟨a, b⟩, s⟩ ⟨⟨a', b'⟩, s'⟩ h
    rw [Set.pair_eq_pair_iff] at h
    have h2' : ∀ x : ZMod L, x + 1 + 1 ≠ x := fun x hx ↦ h2 (by linear_combination hx)
    rcases s with _ | _ <;> rcases s' with _ | _ <;>
      simp only [Prod.mk.injEq] at h ⊢ <;>
      rcases h with ⟨⟨h₁, h₂⟩, h₃, h₄⟩ | ⟨⟨h₁, h₂⟩, h₃, h₄⟩ <;> subst h₁ h₂ <;>
      simp_all

/-- **The girth of the square torus** of period `L ≥ 4` is four. -/
theorem girth_squareTorus (hL : 4 ≤ L) : (squareTorus L).girth = 4 := by
  have : Fact (1 < L) := ⟨by omega⟩
  exact (isTriangleFree_squareTorus hL).girth_eq_four (p := squarePlaquette (0, 0)) rfl
    (by simp [squarePlaquette, rectangularPlaquette, Lattice.Path.links])

/-- The sum of the coordinates increases by one along every link of the hypercubic torus. -/
theorem sum_hypercubicTorus_dst (e : (Fin d → ZMod L) × Fin d) :
    ∑ i, (hypercubicTorus L d).dst e i = ∑ i, (hypercubicTorus L d).src e i + 1 := by
  simp [Finset.sum_add_distrib]

/-- **The hypercubic torus of period `L ≥ 4` has no loops, double links or triangles**, in every
dimension. -/
theorem isTriangleFree_hypercubicTorus (hL : 4 ≤ L) : (hypercubicTorus L d).IsTriangleFree :=
  .of_potential (n := L) (by omega) (by omega) (fun v ↦ ∑ i, v i) sum_hypercubicTorus_dst
    fun _ _ h ↦ eq_of_hypercubic_pair_eq (by omega) h

/-- **The girth of the hypercubic torus** of period `L ≥ 4` in dimension `d ≥ 2` is four. -/
theorem girth_hypercubicTorus (hL : 4 ≤ L) (hd : 2 ≤ d) : (hypercubicTorus L d).girth = 4 := by
  have : Fact (1 < L) := ⟨by omega⟩
  refine (isTriangleFree_hypercubicTorus hL).girth_eq_four
    (p := hypercubicPlaquette 0 ⟨0, by omega⟩ ⟨1, by omega⟩) ?_
    (card_links_hypercubicPlaquette 0 (by simp))
  simp [hypercubicPlaquette, Lattice.Path.length]

/-- **The open hypercubic lattice has no loops, double links or triangles**, in every dimension
and for every `L`. -/
theorem isTriangleFree_hypercubicOpen : (hypercubicOpen L d).IsTriangleFree :=
  .of_potential (n := 2) (by omega) (by omega) hypercubicOpenParity hypercubicOpenParity_dst
    fun _ _ h ↦ eq_of_hypercubicOpen_pair_eq h

/-- **The girth of the open hypercubic lattice** `{0, …, L - 1}^d` with `L ≥ 2`, `d ≥ 2` is
four. -/
theorem girth_hypercubicOpen (hL : 2 ≤ L) (hd : 2 ≤ d) : (hypercubicOpen L d).girth = 4 := by
  let p : HypercubicOpenPlaquetteIndex L d :=
    ⟨(fun _ ↦ ⟨0, by omega⟩, ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩), by simp; omega⟩
  refine isTriangleFree_hypercubicOpen.girth_eq_four (p := hypercubicOpenPlaquette p) ?_
    (card_links_hypercubicOpenPlaquette p)
  simp [hypercubicOpenPlaquette, Lattice.Path.length]

end LGT
