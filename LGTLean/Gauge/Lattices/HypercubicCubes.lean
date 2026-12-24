/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorus

/-!
# The even and the odd cubes of the hypercubic torus

On the periodic hypercubic lattice `(ℤ_L)^d` with `L` even, a cube is named by its vertex `x`, the
cube spanned by the unit vectors from `x`, and it is even or odd with the parity `Σ_i x_i mod 2`.
The digital scheme of arXiv:1804.02082 puts one auxiliary system in the centre of every even cube
and moves all of them by one unit vector `κ̂` onto the odd cubes (lines 239 and 391).
`LGT.cubeSite hL κ a j` is the cube of parity `a` that holds the auxiliary system `j`, and
`LGT.cubeSiteEquiv` says that the auxiliary systems visit every cube of either parity once.

One auxiliary system for every second cube is enough because of two facts about a fixed plane of
two directions `μ ≠ ν`:

* the plaquettes of that plane at different cubes of the same parity have no link in common
  (`LGT.disjoint_links_hypercubicPlaquette`), so that a link interacts with at most one auxiliary
  system at a time;
* every link in the direction `μ` or `ν` belongs to exactly one plaquette of the plane at a cube
  of each parity (`LGT.existsUnique_mem_links_hypercubicPlaquette`).

For the gauge–matter terms the two facts are that the links of one direction starting at vertices
of one parity start at different vertices and none of them ends where another starts
(`LGT.src_link_injective`, `LGT.src_link_ne_dst_link`; lines 244 and 428).

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`, lines 239, 244, 253–267
and 381–435, where `d = 3`. For `d = 2` these are the statements on the plaquettes of the square
torus in `LGTLean.Reduction.Digital.SquareSplittings`.

## Main definitions

* `LGT.Plane` — a pair of directions `μ < ν`.
* `LGT.EvenCube` — the even cubes, which index the auxiliary systems.
* `LGT.cubeSite`, `LGT.cubeSiteEquiv` — the cube of parity `a` that holds an auxiliary system.

## Main results

* `LGT.sum_cubeSite`, `LGT.sum_parity_cubeSite` — sums over the cubes of one or both parities.
* `LGT.sum_ne_directions` — a sum over ordered pairs of directions, by planes.
* `LGT.disjoint_links_hypercubicPlaquette`,
  `LGT.existsUnique_mem_links_hypercubicPlaquette`.
* `LGT.src_link_injective`, `LGT.src_link_ne_dst_link`.
-/

open Finset

namespace LGT

variable {L d : ℕ}

/-! ### Planes -/

/-- **A plane of the hypercubic lattice**, a pair of directions `μ < ν`: the `d(d-1)/2` types of
plaquettes, three for `d = 3` (arXiv:1804.02082, lines 253–267). -/
abbrev Plane (d : ℕ) : Type :=
  {μν : Fin d × Fin d // μν.1 < μν.2}

namespace Plane

/-- The plane with its orientation `(μ, ν)`, `μ < ν`. -/
def forward (π : Plane d) : {μν : Fin d × Fin d // μν.1 ≠ μν.2} :=
  ⟨π.val, π.property.ne⟩

/-- The plane with the opposite orientation `(ν, μ)`. -/
def backward (π : Plane d) : {μν : Fin d × Fin d // μν.1 ≠ μν.2} :=
  ⟨π.val.swap, π.property.ne'⟩

end Plane

/-- **A sum over the ordered pairs of different directions** is a sum over the planes of the two
orientations. -/
theorem sum_ne_directions {A : Type*} [AddCommMonoid A]
    (f : {μν : Fin d × Fin d // μν.1 ≠ μν.2} → A) :
    ∑ q, f q = ∑ π : Plane d, (f π.forward + f π.backward) := by
  have h₁ : ∑ q with q.val.1 < q.val.2, f q = ∑ π : Plane d, f π.forward :=
    (Finset.sum_bij' (fun (π : Plane d) _ ↦ π.forward)
      (fun q hq ↦ ⟨q.val, (Finset.mem_filter.mp hq).2⟩)
      (fun π _ ↦ by simp [Plane.forward, π.property])
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl).symm
  have h₂ : ∑ q with ¬q.val.1 < q.val.2, f q = ∑ π : Plane d, f π.backward :=
    (Finset.sum_bij' (fun (π : Plane d) _ ↦ π.backward)
      (fun q hq ↦ ⟨q.val.swap, lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hq).2)
        (Ne.symm q.property)⟩)
      (fun π _ ↦ by simp [Plane.backward, π.property.le]) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl).symm
  rw [Finset.sum_add_distrib, ← h₁, ← h₂, Finset.sum_filter_add_sum_filter_not]

/-! ### Cubes -/

/-- **The even cubes** `x` with `Σ_i x_i` even, on the torus with `L` even. They index the
auxiliary systems, "in the middle of every second cube" (arXiv:1804.02082, line 239). -/
abbrev EvenCube (hL : 2 ∣ L) : Type :=
  {x : Fin d → ZMod L // hypercubicParity hL x = 0}

variable (hL : 2 ∣ L)

/-- **The cube of parity `a` that holds the auxiliary system `j`**: the even cube `j` itself, or
the odd cube `j + κ̂` after all auxiliary systems have been moved by the unit vector `κ̂`.
arXiv:1804.02082, line 391. -/
def cubeSite (κ : Fin d) (a : ZMod 2) (j : EvenCube (d := d) hL) : Fin d → ZMod L :=
  if a = 0 then j.val else j.val + Pi.single κ 1

@[simp]
theorem cubeSite_zero (κ : Fin d) (j : EvenCube hL) : cubeSite hL κ 0 j = j.val :=
  ite_eq_left rfl

@[simp]
theorem cubeSite_one (κ : Fin d) (j : EvenCube hL) :
    cubeSite hL κ 1 j = j.val + Pi.single κ 1 :=
  ite_eq_right one_ne_zero

/-- The auxiliary systems sit in cubes of the given parity. -/
theorem hypercubicParity_cubeSite (κ : Fin d) (a : ZMod 2) (j : EvenCube hL) :
    hypercubicParity hL (cubeSite hL κ a j) = a := by
  obtain rfl | rfl : a = 0 ∨ a = 1 := by
    revert a
    decide
  · rw [cubeSite_zero, j.property]
  · rw [cubeSite_one, hypercubicParity_add, hypercubicParity_single, j.property, zero_add]

/-- **The auxiliary systems visit every cube of parity `a` once.** arXiv:1804.02082,
lines 239 and 391. -/
def cubeSiteEquiv (κ : Fin d) (a : ZMod 2) :
    EvenCube (d := d) hL ≃ {x : Fin d → ZMod L // hypercubicParity hL x = a} where
  toFun j := ⟨cubeSite hL κ a j, hypercubicParity_cubeSite hL κ a j⟩
  invFun x := ⟨if a = 0 then x.val else x.val - Pi.single κ 1, by
    obtain ⟨x, rfl⟩ := x
    split_ifs with h
    · exact h
    · have hx := hypercubicParity_add hL (x - Pi.single κ 1) (Pi.single κ 1)
      rw [sub_add_cancel, hypercubicParity_single] at hx
      dsimp only at h ⊢
      revert hx h
      generalize hypercubicParity hL x = b
      generalize hypercubicParity hL (x - Pi.single κ 1) = b'
      revert b b'
      decide⟩
  left_inv j := by
    refine Subtype.ext ?_
    by_cases h : a = 0 <;> simp [cubeSite, h]
  right_inv x := by
    refine Subtype.ext ?_
    by_cases h : a = 0 <;> simp [cubeSite, h]

theorem cubeSite_injective (κ : Fin d) (a : ZMod 2) :
    Function.Injective (cubeSite (d := d) hL κ a) :=
  Subtype.val_injective.comp (cubeSiteEquiv hL κ a).injective

/-- A sum over the auxiliary systems is a sum over the cubes of one parity. -/
theorem sum_cubeSite [NeZero L] {A : Type*} [AddCommMonoid A] (κ : Fin d) (a : ZMod 2)
    (f : (Fin d → ZMod L) → A) :
    ∑ j, f (cubeSite hL κ a j) = ∑ x with hypercubicParity hL x = a, f x := by
  rw [Finset.sum_subtype _ (p := fun x ↦ hypercubicParity hL x = a) (by simp)]
  exact Fintype.sum_equiv (cubeSiteEquiv hL κ a) _ _ fun _ ↦ rfl

/-- **The even and the odd cubes together are all cubes.** arXiv:1804.02082, line 262. -/
theorem sum_parity_cubeSite [NeZero L] {A : Type*} [AddCommMonoid A] (κ : Fin d)
    (f : (Fin d → ZMod L) → A) : ∑ a, ∑ j, f (cubeSite hL κ a j) = ∑ x, f x := by
  simp only [sum_cubeSite]
  exact Finset.sum_fiberwise _ (hypercubicParity hL) f

/-! ### The plaquettes of one plane -/

/-- Exchanging the two directions of a plaquette does not change its links. -/
theorem links_hypercubicPlaquette_swap (x : Fin d → ZMod L) (μ ν : Fin d) :
    (hypercubicPlaquette x ν μ).links = (hypercubicPlaquette x μ ν).links := by
  ext e
  simp only [links_hypercubicPlaquette, mem_insert, mem_singleton]
  tauto

/-- **A link lies in two plaquettes of each plane through its direction**: `(y, μ)` is a link of
the plaquettes of the plane `(μ, ν)` at `y` and at `y - ν̂`. -/
theorem mem_links_hypercubicPlaquette {μ ν : Fin d} (h : μ ≠ ν) {x y : Fin d → ZMod L} :
    (y, μ) ∈ (hypercubicPlaquette x μ ν).links ↔ x = y ∨ x = y - Pi.single ν 1 := by
  simp only [links_hypercubicPlaquette, mem_insert, mem_singleton, Prod.mk.injEq, h, and_true,
    and_false, or_false, false_or, eq_sub_iff_add_eq]
  exact or_congr eq_comm eq_comm

private theorem hypercubicParity_sub_single (x : Fin d → ZMod L) (ν : Fin d) :
    hypercubicParity hL (x - Pi.single ν 1) = hypercubicParity hL x + 1 := by
  have hx := hypercubicParity_add hL (x - Pi.single ν 1) (Pi.single ν 1)
  rw [sub_add_cancel, hypercubicParity_single] at hx
  revert hx
  generalize hypercubicParity hL x = b
  generalize hypercubicParity hL (x - Pi.single ν 1) = b'
  revert b b'
  decide

private theorem existsUnique_aux {μ ν : Fin d} (h : μ ≠ ν) (a : ZMod 2) (y : Fin d → ZMod L) :
    ∃! x, hypercubicParity hL x = a ∧ (y, μ) ∈ (hypercubicPlaquette x μ ν).links := by
  have hp := hypercubicParity_sub_single hL y ν
  have hne : ∀ b : ZMod 2, b + 1 ≠ b := by decide
  simp only [mem_links_hypercubicPlaquette h]
  by_cases hy : hypercubicParity hL y = a
  · refine ⟨y, ⟨hy, Or.inl rfl⟩, ?_⟩
    rintro x ⟨hx, rfl | rfl⟩
    · rfl
    · rw [hp, hy] at hx
      exact absurd hx (hne a)
  · refine ⟨y - Pi.single ν 1, ⟨?_, Or.inr rfl⟩, ?_⟩
    · rw [hp]
      revert hy
      generalize hypercubicParity hL y = b
      revert a b
      decide
    · rintro x ⟨hx, rfl | rfl⟩
      · exact absurd hx hy
      · rfl

/-- **Every link belongs to exactly one plaquette of each parity** in every plane through its
direction, so that it takes part once in the even and once in the odd step of that plane.
arXiv:1804.02082, lines 381–391. -/
theorem existsUnique_mem_links_hypercubicPlaquette {μ ν : Fin d} (h : μ ≠ ν) (a : ZMod 2)
    {e : (Fin d → ZMod L) × Fin d} (he : e.2 = μ ∨ e.2 = ν) :
    ∃! x, hypercubicParity hL x = a ∧ e ∈ (hypercubicPlaquette x μ ν).links := by
  obtain ⟨y, κ⟩ := e
  rcases he with rfl | rfl
  · exact existsUnique_aux hL h a y
  · simp only [links_hypercubicPlaquette_swap (μ := κ) (ν := μ)]
    exact existsUnique_aux hL h.symm a y

/-- **The plaquettes of one plane at different cubes of the same parity share no link**, so that
all their isometries can be created at once, each link interacting with one auxiliary system.
arXiv:1804.02082, lines 239 and 381–386. -/
theorem disjoint_links_hypercubicPlaquette {μ ν : Fin d} (h : μ ≠ ν) {x x' : Fin d → ZMod L}
    (hx : x ≠ x') (hp : hypercubicParity hL x = hypercubicParity hL x') :
    Disjoint (hypercubicPlaquette x μ ν).links (hypercubicPlaquette x' μ ν).links := by
  rw [Finset.disjoint_left]
  intro e he he'
  have hdir : e.2 = μ ∨ e.2 = ν := by
    simp only [links_hypercubicPlaquette, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp
  exact hx ((existsUnique_mem_links_hypercubicPlaquette hL h _ hdir).unique ⟨rfl, he⟩
    ⟨hp.symm, he'⟩)

/-! ### The links of one direction -/

/-- The links of the direction `μ` at the cubes of parity `a` start at different vertices.
arXiv:1804.02082, lines 428–433. -/
theorem src_link_injective (κ μ : Fin d) (a : ZMod 2) :
    Function.Injective fun j : EvenCube hL ↦
      (hypercubicTorus L d).src (cubeSite hL κ a j, μ) :=
  cubeSite_injective hL κ a

/-- **No link of the direction `μ` at a cube of parity `a` ends where another starts**: the
interaction of a link with the matter at its source leaves the other ends alone.
arXiv:1804.02082, lines 244 and 428–433. -/
theorem src_link_ne_dst_link (κ μ : Fin d) (a : ZMod 2) (j j' : EvenCube hL) :
    (hypercubicTorus L d).src (cubeSite hL κ a j, μ) ≠
      (hypercubicTorus L d).dst (cubeSite hL κ a j', μ) := by
  intro h
  have h' := congrArg (hypercubicParity hL) h
  rw [hypercubicParity_dst] at h'
  simp only [hypercubicParity_cubeSite] at h'
  clear h
  revert h'
  generalize a = b
  revert b
  decide

end LGT
