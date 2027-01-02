/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# The hypercubic lattice on a torus

The vertices are the `d`-tuples of residues modulo `L`; every vertex `x` has a link `(x, μ)` to
`x + μ̂` in each direction `μ`, with `μ̂ = Pi.single μ 1`. The plaquette `(x, μ, ν)` is the closed
path along the links `(x, μ)`, `(x + μ̂, ν)`, back along `(x + ν̂, μ)` and back along `(x, ν)`, the
plaquette `Tr U(x, k) U(x + k, l) U†(x + l, k) U†(x, l)` of arXiv:1804.02082, `H_B`
(line 155). The plaquette `(x, ν, μ)` is the same square traversed the other way, so the
plaquettes with `μ ≠ ν` are the squares of the lattice in both orientations.

On the periodic lattice of side `L` there are `d L^d` links and `L^d` vertices
(`𝒩_links = d L^d`; the `d (L - 1) L^{d-1}` of arXiv:1804.02082, line 587, counts the links with
open boundary conditions). For `L > 1` every link joins two different vertices and every
plaquette has four links; every link lies in `4 (d - 1)` plaquettes with orientation
(`card_filter_mem_links_hypercubicPlaquette`), the `2(d - 1)` of arXiv:1804.02082, line 1146, and
every vertex is an end point of `2d` links. For `L > 2` a link is determined by its end points.
For even `L` the parity `Σ_i x_i mod 2` of the vertices colours the lattice: every link joins
vertices of different parity.

For `d = 2` this is the lattice `LGT.squareTorus L` of `LGTLean.Gauge.Lattices.SquareTorus`, with
`Fin 2 → ZMod L` in place of `ZMod L × ZMod L` and `Fin 2` in place of `Bool`.

## Main definitions

* `LGT.hypercubicTorus` — the periodic hypercubic lattice `(ℤ_L)^d`.
* `LGT.hypercubicPlaquette` — the plaquette at a vertex in the plane of two directions.
* `LGT.hypercubicParity` — the parity `Σ_i x_i mod 2` of a vertex, for even `L`.

## Main results

* `LGT.links_hypercubicPlaquette`, `LGT.card_links_hypercubicPlaquette` — the four links of a
  plaquette.
* `LGT.holonomy_hypercubicPlaquette_swap` — exchanging the two directions reverses the plaquette.
* `LGT.card_filter_mem_links_hypercubicPlaquette` — every link lies in `4 (d - 1)` plaquettes.
* `LGT.card_ne_directions` — there are `d (d - 1)` ordered pairs of different directions.
* `LGT.card_filter_hypercubic_ends` — every vertex is an end point of `2d` links.
* `LGT.eq_of_hypercubic_pair_eq` — for `L > 2` a link is determined by its end points.
* `LGT.hypercubicParity_dst` — every link joins vertices of different parity.
-/

open Finset

namespace LGT

/-- **The hypercubic lattice on the torus `(ℤ_L)^d`**: the link `(x, μ)` goes from `x` to
`x + μ̂`, `μ̂ = Pi.single μ 1`. The lattice of arXiv:1804.02082 (lines 150–188; `electricZN`,
lines 607–613) with periodic boundary conditions. -/
abbrev hypercubicTorus (L d : ℕ) : Lattice (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d) where
  src e := e.1
  dst e := e.1 + Pi.single e.2 1

variable {L d : ℕ}

/-- **The plaquette at `x` in the directions `μ`, `ν`**: along `(x, μ)` and `(x + μ̂, ν)`, back
along `(x + ν̂, μ)` and `(x, ν)`, the plaquette `Tr U(x, k) U(x + k, l) U†(x + l, k) U†(x, l)` of
arXiv:1804.02082, `H_B` (line 155). -/
def hypercubicPlaquette (x : Fin d → ZMod L) (μ ν : Fin d) : (hypercubicTorus L d).Path x x :=
  .forward (x, μ) <|
    .forward (x + Pi.single μ 1, ν) <|
      (Lattice.Path.backward (Λ := hypercubicTorus L d) (x + Pi.single ν 1, μ) <|
        .backward (x, ν) <| .nil x).cast
        (add_right_comm x (Pi.single ν 1) (Pi.single μ 1)) rfl

/-- The holonomy of a plaquette: `g(x, μ) g(x + μ̂, ν) g(x + ν̂, μ)⁻¹ g(x, ν)⁻¹`, as in
arXiv:1804.02082, `H_B` (line 155). -/
theorem holonomy_hypercubicPlaquette {G : Type*} [Group G]
    (g : (Fin d → ZMod L) × Fin d → G) (x : Fin d → ZMod L) (μ ν : Fin d) :
    (hypercubicPlaquette x μ ν).holonomy g =
      g (x, μ) * g (x + Pi.single μ 1, ν) * (g (x + Pi.single ν 1, μ))⁻¹ * (g (x, ν))⁻¹ := by
  simp [hypercubicPlaquette, Lattice.Path.holonomy, mul_assoc]

/-- **Exchanging the two directions reverses the plaquette**: the holonomy of `(x, ν, μ)` is the
inverse of that of `(x, μ, ν)`, so the two are the orientations of one square, the plaquette and
its Hermitian conjugate in `H_B` of arXiv:1804.02082, `H_B` (line 155). -/
theorem holonomy_hypercubicPlaquette_swap {G : Type*} [Group G]
    (g : (Fin d → ZMod L) × Fin d → G) (x : Fin d → ZMod L) (μ ν : Fin d) :
    (hypercubicPlaquette x ν μ).holonomy g = ((hypercubicPlaquette x μ ν).holonomy g)⁻¹ := by
  simp only [holonomy_hypercubicPlaquette, mul_inv_rev, inv_inv, mul_assoc]

/-- The flow of a plaquette: one on `(x, μ)` and `(x + μ̂, ν)`, minus one on `(x + ν̂, μ)` and
`(x, ν)`. -/
theorem flow_hypercubicPlaquette (x : Fin d → ZMod L) (μ ν : Fin d) :
    (hypercubicPlaquette x μ ν).flow =
      Pi.single (x, μ) 1 + Pi.single (x + Pi.single μ 1, ν) 1 -
        Pi.single (x + Pi.single ν 1, μ) 1 - Pi.single (x, ν) 1 := by
  simp only [hypercubicPlaquette, Lattice.Path.flow, Lattice.Path.flow_cast]
  abel

/-- The links of a plaquette. arXiv:1804.02082, `H_B` (line 155). -/
theorem links_hypercubicPlaquette (x : Fin d → ZMod L) (μ ν : Fin d) :
    (hypercubicPlaquette x μ ν).links =
      {(x, μ), (x + Pi.single μ 1, ν), (x + Pi.single ν 1, μ), (x, ν)} := by
  simp [hypercubicPlaquette, Lattice.Path.links, Lattice.Path.links_cast]

/-- The unit vector of a direction is not zero for `L > 1`. -/
theorem single_one_ne_zero [Fact (1 < L)] (μ : Fin d) :
    (Pi.single μ (1 : ZMod L) : Fin d → ZMod L) ≠ 0 := fun h ↦
  one_ne_zero (α := ZMod L) (by simpa using congrFun h μ)

/-- A link of the hypercubic torus joins two different vertices for `L > 1`. -/
theorem hypercubic_src_ne_dst [Fact (1 < L)] (e : (Fin d → ZMod L) × Fin d) :
    (hypercubicTorus L d).src e ≠ (hypercubicTorus L d).dst e := by
  simp [single_one_ne_zero e.2]

/-- **A plaquette has four links** for `L > 1` and two different directions. -/
theorem card_links_hypercubicPlaquette [Fact (1 < L)] (x : Fin d → ZMod L) {μ ν : Fin d}
    (h : μ ≠ ν) : (hypercubicPlaquette x μ ν).links.card = 4 := by
  have hs := single_one_ne_zero (L := L) (d := d)
  rw [links_hypercubicPlaquette]
  repeat rw [Finset.card_insert_of_notMem (by simp [Prod.ext_iff, h, Ne.symm h, hs])]
  rfl

/-- **Every link lies in `4 (d - 1)` plaquettes with orientation**: a link `(y, κ)` lies in the
plaquettes `(x, κ, ν)` and `(x, ν, κ)` with `ν ≠ κ` and `x = y` or `x = y - ν̂`, for `L > 1`. These
are the `2(d - 1)` plaquettes through a link of arXiv:1804.02082, line 1146, traversed both ways. -/
theorem card_filter_mem_links_hypercubicPlaquette [NeZero L] [Fact (1 < L)]
    (e : (Fin d → ZMod L) × Fin d) :
    (univ.filter fun p : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 ≠ μν.2} ↦
      e ∈ (hypercubicPlaquette p.1 p.2.val.1 p.2.val.2).links).card = 4 * (d - 1) := by
  obtain ⟨y, κ⟩ := e
  have hs := single_one_ne_zero (L := L) (d := d)
  set f : {ν : Fin d // ν ≠ κ} × Bool × Bool →
      (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 ≠ μν.2} := fun a ↦
    (cond a.2.2 y (y - Pi.single a.1.val 1),
      cond a.2.1 ⟨(κ, a.1.val), Ne.symm a.1.property⟩ ⟨(a.1.val, κ), a.1.property⟩) with hf
  have hinj : Function.Injective f := by
    rintro ⟨⟨ν, hν⟩, a, b⟩ ⟨⟨ν', hν'⟩, a', b'⟩ h
    revert h
    cases a <;> cases a' <;> cases b <;> cases b' <;>
      simp only [hf, Bool.cond_true, Bool.cond_false, Prod.mk.injEq, Subtype.mk.injEq] <;>
      intro h <;> clear hf <;> simp_all [eq_comm (a := y)]
  have himage : (univ.filter fun p : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 ≠ μν.2} ↦
      (y, κ) ∈ (hypercubicPlaquette p.1 p.2.val.1 p.2.val.2).links) = univ.image f := by
    ext ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩
    simp only [mem_filter, mem_univ, true_and, links_hypercubicPlaquette, mem_insert,
      mem_singleton, Prod.mk.injEq, mem_image]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨(⟨ν, Ne.symm hμν⟩, true, true), rfl⟩
      · refine ⟨(⟨μ, hμν⟩, false, false), ?_⟩
        simp [hf, h]
      · refine ⟨(⟨ν, Ne.symm hμν⟩, true, false), ?_⟩
        simp [hf, h]
      · exact ⟨(⟨μ, hμν⟩, false, true), rfl⟩
    · rintro ⟨⟨⟨ν', hν'⟩, a, b⟩, h⟩
      revert h
      cases a <;> cases b <;> intro h <;>
        simp only [hf, Bool.cond_true, Bool.cond_false, Prod.mk.injEq, Subtype.mk.injEq] at h <;>
        obtain ⟨rfl, rfl, rfl⟩ := h <;> simp
  rw [himage, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_subtype_eq]
  omega

/-- **There are `d (d - 1)` ordered pairs of different directions**, so that the hypercubic torus
has `d (d - 1) L^d` plaquettes with orientation, `(d - 1) 𝒩_links` with `𝒩_links = d L^d`, the
plaquettes `k < l` of arXiv:1804.02082, `H_B` (line 155), in both orientations. -/
theorem card_ne_directions : Fintype.card {μν : Fin d × Fin d // μν.1 ≠ μν.2} = d * d - d := by
  rw [Fintype.card_subtype, show (univ.filter fun μν : Fin d × Fin d ↦ μν.1 ≠ μν.2) =
      (univ : Finset (Fin d)).offDiag from by ext; simp [Finset.mem_offDiag],
    Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]

/-- **Every vertex is an end point of `2d` links**: the links `(v, μ)` and `(v - μ̂, μ)`, for
`L > 1`. arXiv:1804.02082, line 428. -/
theorem card_filter_hypercubic_ends [NeZero L] [Fact (1 < L)] (v : Fin d → ZMod L) :
    (univ.filter fun l ↦ (hypercubicTorus L d).src l = v ∨
      (hypercubicTorus L d).dst l = v).card = 2 * d := by
  have hs := single_one_ne_zero (L := L) (d := d)
  set f : Fin d × Bool → (Fin d → ZMod L) × Fin d := fun a ↦
    (cond a.2 (v - Pi.single a.1 1) v, a.1) with hf
  have hinj : Function.Injective f := by
    rintro ⟨μ, a⟩ ⟨μ', a'⟩ h
    simp only [hf, Prod.mk.injEq] at h
    obtain ⟨h₁, rfl⟩ := h
    cases a <;> cases a' <;> simp_all [sub_eq_self, eq_sub_iff_add_eq]
  have himage : (univ.filter fun l ↦ (hypercubicTorus L d).src l = v ∨
      (hypercubicTorus L d).dst l = v) = univ.image f := by
    ext ⟨x, μ⟩
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro (rfl | h)
      · exact ⟨(μ, false), rfl⟩
      · refine ⟨(μ, true), ?_⟩
        subst h
        simp [hf]
    · rintro ⟨⟨μ', a⟩, h⟩
      simp only [hf, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases a <;> simp
  rw [himage, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_bool, Fintype.card_fin, mul_comm]

/-- `1 ≠ 0` and `2 ≠ 0` in `ZMod L` for `L > 2`. -/
theorem one_ne_zero_two_ne_zero_of_two_lt (hL2 : 2 < L) :
    (1 : ZMod L) ≠ 0 ∧ (2 : ZMod L) ≠ 0 := by
  constructor
  · intro h0
    have := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 L).mp (by exact_mod_cast h0))
    omega
  · intro h0
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 L).mp (by exact_mod_cast h0))
    omega

/-- **A link of the hypercubic torus is determined by its end points** when `L > 2`: for `L = 2`
the links `(0, μ)` and `(μ̂, μ)` join the same vertices. -/
theorem eq_of_hypercubic_pair_eq (hL2 : 2 < L) {e e' : (Fin d → ZMod L) × Fin d}
    (h : ({(hypercubicTorus L d).src e, (hypercubicTorus L d).dst e} : Set (Fin d → ZMod L)) =
      {(hypercubicTorus L d).src e', (hypercubicTorus L d).dst e'}) : e = e' := by
  obtain ⟨h1, h2⟩ := one_ne_zero_two_ne_zero_of_two_lt hL2
  obtain ⟨x, μ⟩ := e
  obtain ⟨x', ν⟩ := e'
  rw [Set.pair_eq_pair_iff] at h
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have h' := congrFun (add_left_cancel h) μ
    by_cases hμν : μ = ν
    · rw [hμν]
    · exact absurd (by simpa [hμν] using h') h1
  · have h0 : x' + (Pi.single ν 1 + Pi.single μ 1) = x' := by
      rw [← add_assoc]
      exact h
    have h' := congrFun (add_eq_left.mp h0) μ
    by_cases hμν : μ = ν
    · subst hμν
      simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at h'
      exact absurd (by linear_combination h') h2
    · exact absurd (by simpa [Ne.symm hμν] using h') h1

/-- **The parity of a vertex** `Σ_i x_i mod 2`, defined on the torus when `L` is even: the
staggering `(-1)^𝐱` of arXiv:1804.02082, `H_M` (line 179). -/
def hypercubicParity (hL : 2 ∣ L) (x : Fin d → ZMod L) : ZMod 2 :=
  ∑ i, ZMod.castHom hL (ZMod 2) (x i)

/-- The parity is additive. -/
theorem hypercubicParity_add (hL : 2 ∣ L) (x y : Fin d → ZMod L) :
    hypercubicParity hL (x + y) = hypercubicParity hL x + hypercubicParity hL y := by
  simp only [hypercubicParity, Pi.add_apply, map_add, Finset.sum_add_distrib]

/-- A unit vector is odd. -/
theorem hypercubicParity_single (hL : 2 ∣ L) (μ : Fin d) :
    hypercubicParity hL (Pi.single μ 1) = 1 := by
  rw [hypercubicParity, Finset.sum_eq_single μ (fun i _ hi ↦ by simp [hi]) (by simp)]
  simp only [Pi.single_eq_same, map_one]

/-- **Every link joins vertices of different parity**: the parity of `x + μ̂` is that of `x`
plus one. -/
theorem hypercubicParity_dst (hL : 2 ∣ L) (e : (Fin d → ZMod L) × Fin d) :
    hypercubicParity hL ((hypercubicTorus L d).dst e) =
      hypercubicParity hL ((hypercubicTorus L d).src e) + 1 := by
  simp [hypercubicParity_add, hypercubicParity_single]

/-- Every link joins vertices of different parity. -/
theorem hypercubicParity_src_ne_dst (hL : 2 ∣ L) (e : (Fin d → ZMod L) × Fin d) :
    hypercubicParity hL ((hypercubicTorus L d).src e) ≠
      hypercubicParity hL ((hypercubicTorus L d).dst e) := by
  rw [hypercubicParity_dst]
  generalize hypercubicParity hL ((hypercubicTorus L d).src e) = a
  revert a
  decide

/-- **Two links at a vertex in the same direction starting at vertices of the same parity are
equal**: the links at `v` in the direction `μ` are `(v, μ)` and `(v - μ̂, μ)`, whose sources have
different parities. The classes of arXiv:1804.02082, line 401, meet every vertex at most once. -/
theorem eq_of_hypercubicParity_eq (hL : 2 ∣ L) {v : Fin d → ZMod L}
    {l l' : (Fin d → ZMod L) × Fin d}
    (hl : (hypercubicTorus L d).src l = v ∨ (hypercubicTorus L d).dst l = v)
    (hl' : (hypercubicTorus L d).src l' = v ∨ (hypercubicTorus L d).dst l' = v)
    (hdir : l.2 = l'.2) (hpar : hypercubicParity hL l.1 = hypercubicParity hL l'.1) :
    l = l' := by
  obtain ⟨x, μ⟩ := l
  obtain ⟨x', μ'⟩ := l'
  simp only at hdir
  subst hdir
  dsimp only at hl hl' hpar
  have hne : ∀ a : ZMod 2, a + 1 ≠ a := by decide
  rcases hl with rfl | rfl <;> rcases hl' with h' | h'
  · rw [h']
  · rw [← h', hypercubicParity_add, hypercubicParity_single] at hpar
    exact absurd hpar (hne _)
  · rw [h', hypercubicParity_add, hypercubicParity_single] at hpar
    exact absurd hpar.symm (hne _)
  · rw [add_right_cancel h']

/-- The translation of the links of the hypercubic torus by `v`. -/
def torusLinkShift {L d : ℕ} (v : Fin d → ZMod L) :
    Equiv.Perm ((Fin d → ZMod L) × Fin d) :=
  Equiv.prodCongr (Equiv.addRight v) (Equiv.refl _)

/-- **A plane of the hypercubic lattice**, a pair of directions `μ < ν`: the `d(d-1)/2` types of
plaquettes, three for `d = 3` (arXiv:1804.02082, lines 253–267). -/
abbrev Plane (d : ℕ) : Type :=
  {μν : Fin d × Fin d // μν.1 < μν.2}

/-- A vector of integers, as a displacement on the torus of side `L`. -/
def torusDisplacement {D : ℕ} (L : ℕ) (z : Fin D → ℤ) : Fin D → ZMod L := fun j ↦ z j

end LGT
