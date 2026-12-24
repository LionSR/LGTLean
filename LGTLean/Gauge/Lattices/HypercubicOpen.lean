/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring

/-!
# The hypercubic lattice with open boundary conditions

The vertices are the `d`-tuples `x : Fin d → Fin L`, the points of `{0, …, L - 1}^d`; the link
`(x, μ)` goes from `x` to `x + μ̂` (`LGT.hypercubicOpenStep`) and exists when `x_μ < L - 1`. The
plaquette `(x, μ, ν)`, for `μ ≠ ν` with `x_μ, x_ν < L - 1`, is the closed path along `(x, μ)` and
`(x + μ̂, ν)`, back along `(x + ν̂, μ)` and `(x, ν)`, the plaquette
`Tr U(x, k) U(x + k, l) U†(x + l, k) U†(x, l)` of arXiv:1804.02082, `H_B` (line 155); the
plaquette `(x, ν, μ)` is the same square traversed the other way.

This is the lattice of arXiv:1804.02082 with `𝒩_links = d (L - 1) L^{d-1}` links (line 587,
`LGT.card_hypercubicOpenLink`) and `L^d` vertices. Every link joins two different vertices and
is determined by them, every plaquette has four links, every link lies in at most `4 (d - 1)`
plaquettes with orientation (`LGT.card_filter_mem_links_hypercubicOpenPlaquette_le`), and the
parity `Σ_i x_i mod 2` colours the lattice for every `L`. The links of one direction starting
at vertices of one parity, the classes of arXiv:1804.02082 (line 401), meet every vertex at most
once (`LGT.eq_of_hypercubicOpenParity_eq`), and for `d ≥ 2` or `L` odd the two classes of a
direction have the same number `(L - 1) L^{d-1}/2` of links
(`LGT.two_mul_card_hypercubicOpenLink_dir_parity`). For `d = 1` and `L` even the links
`(x, 0)` with `x` even outnumber those with `x` odd by one.

The periodic lattice is `LGT.hypercubicTorus` of `LGTLean.Gauge.Lattices.HypercubicTorus`.

## Main definitions

* `LGT.hypercubicOpen` — the hypercubic lattice `{0, …, L - 1}^d` with open boundary conditions.
* `LGT.hypercubicOpenPlaquette` — the plaquette at a vertex in the plane of two directions.
* `LGT.hypercubicOpenSquares` — the plaquettes with directions in increasing order.
* `LGT.hypercubicOpenParity` — the parity `Σ_i x_i mod 2` of a vertex.

## Main results

* `LGT.card_hypercubicOpenLink` — there are `d (L - 1) L^{d-1}` links.
* `LGT.card_links_hypercubicOpenPlaquette` — a plaquette has four links.
* `LGT.holonomy_hypercubicOpenPlaquette_swap` — exchanging the directions reverses a plaquette.
* `LGT.card_filter_mem_links_hypercubicOpenPlaquette_le` — a link lies in at most `4 (d - 1)`
  plaquettes.
* `LGT.eq_of_hypercubicOpen_pair_eq` — a link is determined by its end points.
* `LGT.hypercubicOpenParity_dst` — every link joins vertices of different parity.
* `LGT.two_mul_card_hypercubicOpenLink_dir_parity` — the classes of a direction have equal size.
-/

open Finset

namespace LGT

variable {L d : ℕ}

/-! ### Steps and links -/

/-- **The neighbour `x + μ̂`** of a vertex `x` with `x_μ < L - 1`, in the lattice
`{0, …, L - 1}^d` of arXiv:1804.02082 (lines 150–188, line 587). -/
def hypercubicOpenStep (x : Fin d → Fin L) (μ : Fin d) (h : (x μ : ℕ) + 1 < L) :
    Fin d → Fin L :=
  Function.update x μ ⟨x μ + 1, h⟩

/-- The coordinate `μ` of `x + μ̂` is `x_μ + 1`. -/
@[simp]
theorem hypercubicOpenStep_self (x : Fin d → Fin L) (μ : Fin d) (h : (x μ : ℕ) + 1 < L) :
    ((hypercubicOpenStep x μ h μ : Fin L) : ℕ) = x μ + 1 := by
  simp [hypercubicOpenStep]

/-- The other coordinates of `x + μ̂` are those of `x`. -/
@[simp]
theorem hypercubicOpenStep_of_ne (x : Fin d → Fin L) {μ ν : Fin d} (h : (x μ : ℕ) + 1 < L)
    (hνμ : ν ≠ μ) : hypercubicOpenStep x μ h ν = x ν := by
  simp [hypercubicOpenStep, hνμ]

/-- Steps in two directions commute: `x + μ̂ + ν̂ = x + ν̂ + μ̂`. -/
theorem hypercubicOpenStep_comm (x : Fin d → Fin L) {μ ν : Fin d} (hμν : μ ≠ ν)
    (hμ : (x μ : ℕ) + 1 < L) (hν : (x ν : ℕ) + 1 < L)
    (hμ' : (hypercubicOpenStep x ν hν μ : ℕ) + 1 < L)
    (hν' : (hypercubicOpenStep x μ hμ ν : ℕ) + 1 < L) :
    hypercubicOpenStep (hypercubicOpenStep x μ hμ) ν hν' =
      hypercubicOpenStep (hypercubicOpenStep x ν hν) μ hμ' := by
  funext i
  by_cases hiμ : i = μ
  · subst hiμ
    ext
    simp [hypercubicOpenStep_of_ne _ _ hμν]
  · by_cases hiν : i = ν
    · subst hiν
      ext
      simp [hypercubicOpenStep_of_ne _ _ hiμ]
    · simp [hypercubicOpenStep_of_ne _ _ hiμ, hypercubicOpenStep_of_ne _ _ hiν]

/-- A step does not decrease any coordinate. -/
theorem le_hypercubicOpenStep (x : Fin d → Fin L) (μ : Fin d) (h : (x μ : ℕ) + 1 < L)
    (i : Fin d) : (x i : ℕ) ≤ hypercubicOpenStep x μ h i := by
  by_cases hi : i = μ
  · subst hi; simp
  · simp [hypercubicOpenStep_of_ne _ _ hi]

/-- A step in a given direction determines its start. -/
theorem hypercubicOpenStep_injective {x x' : Fin d → Fin L} {μ : Fin d}
    {h : (x μ : ℕ) + 1 < L} {h' : (x' μ : ℕ) + 1 < L}
    (he : hypercubicOpenStep x μ h = hypercubicOpenStep x' μ h') : x = x' := by
  funext i
  by_cases hiμ : i = μ
  · subst hiμ
    have := congrArg (fun y ↦ ((y i : Fin L) : ℕ)) he
    simp only [hypercubicOpenStep_self] at this
    exact Fin.ext (by omega)
  · simpa [hypercubicOpenStep_of_ne _ _ hiμ] using congrFun he i

variable (L d) in
/-- **The links of the open hypercubic lattice**: the pairs `(x, μ)` with `x_μ < L - 1`, the link
from `x` to `x + μ̂`. arXiv:1804.02082, lines 150–188 and line 587. -/
abbrev HypercubicOpenLink : Type :=
  {e : (Fin d → Fin L) × Fin d // (e.1 e.2 : ℕ) + 1 < L}

variable (L d) in
/-- **The hypercubic lattice `{0, …, L - 1}^d` with open boundary conditions**: the link `(x, μ)`
goes from `x` to `x + μ̂`. The lattice of arXiv:1804.02082 (lines 150–188), with
`𝒩_links = d (L - 1) L^{d-1}` links (line 587). -/
abbrev hypercubicOpen : Lattice (Fin d → Fin L) (HypercubicOpenLink L d) where
  src e := e.val.1
  dst e := hypercubicOpenStep e.val.1 e.val.2 e.property

/-- A link of the open hypercubic lattice joins two different vertices. -/
theorem hypercubicOpen_src_ne_dst (e : HypercubicOpenLink L d) :
    (hypercubicOpen L d).src e ≠ (hypercubicOpen L d).dst e := fun h ↦ by
  have := congrArg (fun y ↦ ((y e.val.2 : Fin L) : ℕ)) h
  simp at this

/-! ### Parity -/

/-- **The parity of a vertex** `Σ_i x_i mod 2`: the staggering `(-1)^𝐱` of arXiv:1804.02082,
`H_M` (line 179). With open boundary conditions it is defined for every `L`. -/
def hypercubicOpenParity (x : Fin d → Fin L) : ZMod 2 :=
  ∑ i, ((x i : ℕ) : ZMod 2)

/-- Changing one coordinate changes the parity by the difference of the coordinates. -/
theorem hypercubicOpenParity_update (x : Fin d → Fin L) (ν : Fin d) (b : Fin L) :
    hypercubicOpenParity (Function.update x ν b) =
      hypercubicOpenParity x + ((b : ℕ) : ZMod 2) - ((x ν : ℕ) : ZMod 2) := by
  have h : (fun i ↦ (((Function.update x ν b i : Fin L) : ℕ) : ZMod 2)) =
      Function.update (fun i ↦ ((x i : ℕ) : ZMod 2)) ν ((b : ℕ) : ZMod 2) := by
    funext i
    by_cases hi : i = ν
    · subst hi; simp
    · simp [hi]
  rw [hypercubicOpenParity, h, Finset.sum_update_of_mem (Finset.mem_univ ν),
    hypercubicOpenParity, Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ ν)]
  ring

/-- A step changes the parity: the parity of `x + μ̂` is that of `x` plus one. -/
theorem hypercubicOpenParity_step (x : Fin d → Fin L) (μ : Fin d) (h : (x μ : ℕ) + 1 < L) :
    hypercubicOpenParity (hypercubicOpenStep x μ h) = hypercubicOpenParity x + 1 := by
  rw [hypercubicOpenStep, hypercubicOpenParity_update]
  push_cast
  ring

/-- **Every link joins vertices of different parity**: the parity of `x + μ̂` is that of `x`
plus one. -/
theorem hypercubicOpenParity_dst (e : HypercubicOpenLink L d) :
    hypercubicOpenParity ((hypercubicOpen L d).dst e) =
      hypercubicOpenParity ((hypercubicOpen L d).src e) + 1 :=
  hypercubicOpenParity_step _ _ _

/-- Every link joins vertices of different parity. -/
theorem hypercubicOpenParity_src_ne_dst (e : HypercubicOpenLink L d) :
    hypercubicOpenParity ((hypercubicOpen L d).src e) ≠
      hypercubicOpenParity ((hypercubicOpen L d).dst e) := by
  rw [hypercubicOpenParity_dst]
  generalize hypercubicOpenParity ((hypercubicOpen L d).src e) = a
  revert a
  decide

/-- **A link of the open hypercubic lattice is determined by its end points**, for every `L`. -/
theorem eq_of_hypercubicOpen_pair_eq {e e' : HypercubicOpenLink L d}
    (h : ({(hypercubicOpen L d).src e, (hypercubicOpen L d).dst e} : Set (Fin d → Fin L)) =
      {(hypercubicOpen L d).src e', (hypercubicOpen L d).dst e'}) : e = e' := by
  obtain ⟨⟨x, μ⟩, hx⟩ := e
  obtain ⟨⟨x', ν⟩, hx'⟩ := e'
  rw [Set.pair_eq_pair_iff] at h
  dsimp only at h
  rcases h with ⟨rfl, h⟩ | ⟨h₁, h₂⟩
  · by_cases hμν : μ = ν
    · subst hμν
      rfl
    · exfalso
      have := congrArg (fun y ↦ ((y μ : Fin L) : ℕ)) h
      simp [hypercubicOpenStep_of_ne _ _ hμν] at this
  · exfalso
    have h₃ := le_hypercubicOpenStep x' ν hx' μ
    rw [← h₁] at h₃
    have h₄ := congrArg (fun y ↦ ((y μ : Fin L) : ℕ)) h₂
    simp only [hypercubicOpenStep_self] at h₄
    omega

/-- **Two links at a vertex in the same direction starting at vertices of the same parity are
equal**: the links at `v` in the direction `μ` are `(v, μ)` and `(v - μ̂, μ)`, whose sources have
different parities. The classes of arXiv:1804.02082, line 401, meet every vertex at most once. -/
theorem eq_of_hypercubicOpenParity_eq {v : Fin d → Fin L} {l l' : HypercubicOpenLink L d}
    (hl : (hypercubicOpen L d).src l = v ∨ (hypercubicOpen L d).dst l = v)
    (hl' : (hypercubicOpen L d).src l' = v ∨ (hypercubicOpen L d).dst l' = v)
    (hdir : l.val.2 = l'.val.2)
    (hpar : hypercubicOpenParity l.val.1 = hypercubicOpenParity l'.val.1) : l = l' := by
  obtain ⟨⟨x, μ⟩, hx⟩ := l
  obtain ⟨⟨x', μ'⟩, hx'⟩ := l'
  dsimp only at hdir hl hl' hpar
  subst hdir
  have hne : ∀ a : ZMod 2, a + 1 ≠ a := by decide
  refine Subtype.ext (Prod.ext ?_ rfl)
  dsimp only
  rcases hl with rfl | rfl <;> rcases hl' with h' | h'
  · exact h'.symm
  · rw [← h', hypercubicOpenParity_step] at hpar
    exact absurd hpar (hne _)
  · rw [h', hypercubicOpenParity_step] at hpar
    exact absurd hpar.symm (hne _)
  · exact (hypercubicOpenStep_injective h').symm

/-! ### Plaquettes -/

variable (L d) in
/-- **The plaquettes with orientation**: a vertex `x` and an ordered pair `μ ≠ ν` of directions
with `x_μ, x_ν < L - 1`, the plaquettes `k < l` of arXiv:1804.02082, `H_B` (line 155), in both
orientations. -/
abbrev HypercubicOpenPlaquetteIndex : Type :=
  {p : (Fin d → Fin L) × {μν : Fin d × Fin d // μν.1 ≠ μν.2} //
    (p.1 p.2.val.1 : ℕ) + 1 < L ∧ (p.1 p.2.val.2 : ℕ) + 1 < L}

/-- A plaquette is determined by its vertex and its two directions. -/
theorem HypercubicOpenPlaquetteIndex.ext {p p' : HypercubicOpenPlaquetteIndex L d}
    (hx : p.val.1 = p'.val.1) (hμ : p.val.2.val.1 = p'.val.2.val.1)
    (hν : p.val.2.val.2 = p'.val.2.val.2) : p = p' :=
  Subtype.ext (Prod.ext hx (Subtype.ext (Prod.ext hμ hν)))

/-- The first link `(x, μ)` of a plaquette. -/
abbrev HypercubicOpenPlaquetteIndex.link₁ (p : HypercubicOpenPlaquetteIndex L d) :
    HypercubicOpenLink L d :=
  ⟨(p.val.1, p.val.2.val.1), p.property.1⟩

/-- The second link `(x + μ̂, ν)` of a plaquette. -/
abbrev HypercubicOpenPlaquetteIndex.link₂ (p : HypercubicOpenPlaquetteIndex L d) :
    HypercubicOpenLink L d :=
  ⟨(hypercubicOpenStep p.val.1 p.val.2.val.1 p.property.1, p.val.2.val.2), by
    dsimp only; rw [hypercubicOpenStep_of_ne _ _ (Ne.symm p.val.2.property)]; exact p.property.2⟩

/-- The third link `(x + ν̂, μ)` of a plaquette, followed backwards. -/
abbrev HypercubicOpenPlaquetteIndex.link₃ (p : HypercubicOpenPlaquetteIndex L d) :
    HypercubicOpenLink L d :=
  ⟨(hypercubicOpenStep p.val.1 p.val.2.val.2 p.property.2, p.val.2.val.1), by
    dsimp only; rw [hypercubicOpenStep_of_ne _ _ p.val.2.property]; exact p.property.1⟩

/-- The fourth link `(x, ν)` of a plaquette, followed backwards. -/
abbrev HypercubicOpenPlaquetteIndex.link₄ (p : HypercubicOpenPlaquetteIndex L d) :
    HypercubicOpenLink L d :=
  ⟨(p.val.1, p.val.2.val.2), p.property.2⟩

/-- **The plaquette `(x, μ, ν)`**: along `(x, μ)` and `(x + μ̂, ν)`, back along `(x + ν̂, μ)` and
`(x, ν)`, the plaquette `Tr U(x, k) U(x + k, l) U†(x + l, k) U†(x, l)` of arXiv:1804.02082, `H_B`
(line 155). -/
def hypercubicOpenPlaquette (p : HypercubicOpenPlaquetteIndex L d) :
    (hypercubicOpen L d).Path p.val.1 p.val.1 :=
  .forward p.link₁ <|
    .forward p.link₂ <|
      (Lattice.Path.backward (Λ := hypercubicOpen L d) p.link₃ <|
        .backward p.link₄ <| .nil p.val.1).cast
        (hypercubicOpenStep_comm _ p.val.2.property _ _ _ _).symm rfl

/-- The holonomy of a plaquette: `g(x, μ) g(x + μ̂, ν) g(x + ν̂, μ)⁻¹ g(x, ν)⁻¹`, as in
arXiv:1804.02082, `H_B` (line 155). -/
theorem holonomy_hypercubicOpenPlaquette {G : Type*} [Group G] (g : HypercubicOpenLink L d → G)
    (p : HypercubicOpenPlaquetteIndex L d) :
    (hypercubicOpenPlaquette p).holonomy g =
      g p.link₁ * g p.link₂ * (g p.link₃)⁻¹ * (g p.link₄)⁻¹ := by
  simp [hypercubicOpenPlaquette, Lattice.Path.holonomy, Lattice.Path.holonomy_cast, mul_assoc]

/-- The reversal of the orientation of a plaquette, exchanging its two directions. -/
def hypercubicOpenPlaquetteSwap (p : HypercubicOpenPlaquetteIndex L d) :
    HypercubicOpenPlaquetteIndex L d :=
  ⟨(p.val.1, ⟨p.val.2.val.swap, p.val.2.property.symm⟩), p.property.2, p.property.1⟩

/-- The reversal of the orientation is an involution. -/
theorem involutive_hypercubicOpenPlaquetteSwap :
    Function.Involutive (hypercubicOpenPlaquetteSwap (L := L) (d := d)) := fun _ ↦ rfl

/-- **Exchanging the two directions reverses the plaquette**: the holonomy of `(x, ν, μ)` is the
inverse of that of `(x, μ, ν)`, so the two are the orientations of one square, the plaquette and
its Hermitian conjugate in `H_B` of arXiv:1804.02082 (line 155). -/
theorem holonomy_hypercubicOpenPlaquette_swap {G : Type*} [Group G]
    (g : HypercubicOpenLink L d → G) (p : HypercubicOpenPlaquetteIndex L d) :
    (hypercubicOpenPlaquette (hypercubicOpenPlaquetteSwap p)).holonomy g =
      ((hypercubicOpenPlaquette p).holonomy g)⁻¹ := by
  simp only [holonomy_hypercubicOpenPlaquette, mul_inv_rev, inv_inv, mul_assoc]
  rfl

/-- The links of a plaquette. arXiv:1804.02082, `H_B` (line 155). -/
theorem links_hypercubicOpenPlaquette (p : HypercubicOpenPlaquetteIndex L d) :
    (hypercubicOpenPlaquette p).links = {p.link₁, p.link₂, p.link₃, p.link₄} := by
  simp [hypercubicOpenPlaquette, Lattice.Path.links, Lattice.Path.links_cast]

/-- A step changes the vertex. -/
theorem hypercubicOpenStep_ne (x : Fin d → Fin L) (μ : Fin d) (h : (x μ : ℕ) + 1 < L) :
    hypercubicOpenStep x μ h ≠ x := fun he ↦ by
  have := congrArg (fun y ↦ ((y μ : Fin L) : ℕ)) he
  simp at this

/-- **A plaquette has four links.** -/
theorem card_links_hypercubicOpenPlaquette (p : HypercubicOpenPlaquetteIndex L d) :
    (hypercubicOpenPlaquette p).links.card = 4 := by
  have h := p.val.2.property
  have hs := hypercubicOpenStep_ne (L := L) (d := d)
  rw [links_hypercubicOpenPlaquette]
  repeat rw [Finset.card_insert_of_notMem (by
    simp [HypercubicOpenPlaquetteIndex.link₁, HypercubicOpenPlaquetteIndex.link₂,
      HypercubicOpenPlaquetteIndex.link₃, HypercubicOpenPlaquetteIndex.link₄, Subtype.ext_iff,
      Prod.ext_iff, h, Ne.symm h, hs, (hs _ _ _).symm])]
  rfl

/-- At most `d - 1` members of a finite set are sent to directions other than `κ` injectively. -/
theorem card_le_sub_one_of_injOn {α : Type*} {s : Finset α} (f : α → Fin d) (κ : Fin d)
    (hf : ∀ a ∈ s, f a ≠ κ) (hinj : Set.InjOn f s) : s.card ≤ d - 1 :=
  (Finset.card_le_card_of_injOn f (t := univ.erase κ) (fun a ha ↦ by simpa using hf a ha)
    hinj).trans (by simp)

/-- **Every link lies in at most `4 (d - 1)` plaquettes with orientation**: a link `(y, κ)` lies
in the plaquettes `(x, κ, ν)` and `(x, ν, κ)` with `ν ≠ κ` and `x = y` or `x = y - ν̂`, when they
exist. The `4(d - 1)` plaquette terms through a link of arXiv:1804.02082, line 1150, are fewer
at the boundary. -/
theorem card_filter_mem_links_hypercubicOpenPlaquette_le (e : HypercubicOpenLink L d) :
    (univ.filter fun p ↦ e ∈ (hypercubicOpenPlaquette p).links).card ≤ 4 * (d - 1) := by
  classical
  obtain ⟨⟨y, κ⟩, hy⟩ := e
  set A₁ := univ.filter fun p : HypercubicOpenPlaquetteIndex L d ↦ p.link₁ = ⟨(y, κ), hy⟩
  set A₂ := univ.filter fun p : HypercubicOpenPlaquetteIndex L d ↦ p.link₂ = ⟨(y, κ), hy⟩
  set A₃ := univ.filter fun p : HypercubicOpenPlaquetteIndex L d ↦ p.link₃ = ⟨(y, κ), hy⟩
  set A₄ := univ.filter fun p : HypercubicOpenPlaquetteIndex L d ↦ p.link₄ = ⟨(y, κ), hy⟩
  have hsub : (univ.filter fun p ↦ ⟨(y, κ), hy⟩ ∈ (hypercubicOpenPlaquette p).links) ⊆
      A₁ ∪ A₂ ∪ A₃ ∪ A₄ := fun p hp ↦ by
    simp only [mem_filter, mem_univ, true_and, links_hypercubicOpenPlaquette, mem_insert,
      mem_singleton] at hp
    simp only [mem_union, mem_filter, mem_univ, true_and, A₁, A₂, A₃, A₄]
    rcases hp with h | h | h | h <;> simp [h]
  have hval : ∀ {l : HypercubicOpenLink L d},
      l = ⟨(y, κ), hy⟩ → l.val.1 = y ∧ l.val.2 = κ := fun h ↦ by subst h; exact ⟨rfl, rfl⟩
  have h₁ : A₁.card ≤ d - 1 := card_le_sub_one_of_injOn (fun p ↦ p.val.2.val.2) κ
    (fun p hp ↦ by
      obtain ⟨-, rfl⟩ := hval (mem_filter.mp hp).2
      exact (p.val.2.property).symm)
    fun p hp p' hp' h ↦ by
      obtain ⟨hx, hμ⟩ := hval (mem_filter.mp hp).2
      obtain ⟨hx', hμ'⟩ := hval (mem_filter.mp hp').2
      exact HypercubicOpenPlaquetteIndex.ext (hx.trans hx'.symm) (hμ.trans hμ'.symm) h
  have h₂ : A₂.card ≤ d - 1 := card_le_sub_one_of_injOn (fun p ↦ p.val.2.val.1) κ
    (fun p hp ↦ by
      obtain ⟨-, rfl⟩ := hval (mem_filter.mp hp).2
      exact p.val.2.property)
    fun p hp p' hp' h ↦ by
      obtain ⟨hx, hν⟩ := hval (mem_filter.mp hp).2
      obtain ⟨hx', hν'⟩ := hval (mem_filter.mp hp').2
      have hμ : p.val.2.val.1 = p'.val.2.val.1 := h
      refine HypercubicOpenPlaquetteIndex.ext ?_ hμ (hν.trans hν'.symm)
      obtain ⟨⟨x, ⟨⟨μ, ν⟩, _⟩⟩, _⟩ := p
      obtain ⟨⟨x', ⟨⟨μ', ν'⟩, _⟩⟩, _⟩ := p'
      dsimp only at hμ hx hx' ⊢
      subst hμ
      exact hypercubicOpenStep_injective (hx.trans hx'.symm)
  have h₃ : A₃.card ≤ d - 1 := card_le_sub_one_of_injOn (fun p ↦ p.val.2.val.2) κ
    (fun p hp ↦ by
      obtain ⟨-, rfl⟩ := hval (mem_filter.mp hp).2
      exact (p.val.2.property).symm)
    fun p hp p' hp' h ↦ by
      obtain ⟨hx, hμ⟩ := hval (mem_filter.mp hp).2
      obtain ⟨hx', hμ'⟩ := hval (mem_filter.mp hp').2
      have hν : p.val.2.val.2 = p'.val.2.val.2 := h
      refine HypercubicOpenPlaquetteIndex.ext ?_ (hμ.trans hμ'.symm) hν
      obtain ⟨⟨x, ⟨⟨μ, ν⟩, _⟩⟩, _⟩ := p
      obtain ⟨⟨x', ⟨⟨μ', ν'⟩, _⟩⟩, _⟩ := p'
      dsimp only at hν hx hx' ⊢
      subst hν
      exact hypercubicOpenStep_injective (hx.trans hx'.symm)
  have h₄ : A₄.card ≤ d - 1 := card_le_sub_one_of_injOn (fun p ↦ p.val.2.val.1) κ
    (fun p hp ↦ by
      obtain ⟨-, rfl⟩ := hval (mem_filter.mp hp).2
      exact p.val.2.property)
    fun p hp p' hp' h ↦ by
      obtain ⟨hx, hν⟩ := hval (mem_filter.mp hp).2
      obtain ⟨hx', hν'⟩ := hval (mem_filter.mp hp').2
      exact HypercubicOpenPlaquetteIndex.ext (hx.trans hx'.symm) h (hν.trans hν'.symm)
  calc _ ≤ (A₁ ∪ A₂ ∪ A₃ ∪ A₄).card := Finset.card_le_card hsub
    _ ≤ A₁.card + A₂.card + A₃.card + A₄.card := by
        refine (Finset.card_union_le _ _).trans ?_
        gcongr
        refine (Finset.card_union_le _ _).trans ?_
        gcongr
        exact Finset.card_union_le _ _
    _ ≤ 4 * (d - 1) := by omega

variable (L d) in
/-- **The plaquettes of the open hypercubic lattice**, every square once: the closed paths
`LGT.hypercubicOpenPlaquette` with directions `μ < ν`. -/
def hypercubicOpenSquares :
    {p : HypercubicOpenPlaquetteIndex L d // p.val.2.val.1 < p.val.2.val.2} →
      Σ x : Fin d → Fin L, (hypercubicOpen L d).Path x x :=
  fun p ↦ ⟨p.val.val.1, hypercubicOpenPlaquette p.val⟩

/-- **Every link lies in at most `2 (d - 1)` plaquettes**, every square being counted once. -/
theorem card_filter_mem_links_hypercubicOpenSquares_le (e : HypercubicOpenLink L d) :
    (univ.filter fun p ↦ e ∈ (hypercubicOpenSquares L d p).2.links).card ≤ 2 * (d - 1) := by
  set A := univ.filter fun p ↦ e ∈ (hypercubicOpenSquares L d p).2.links with hA
  -- Both orders of the directions give the same links, so the squares are counted twice below.
  let f : {p : HypercubicOpenPlaquetteIndex L d // p.val.2.val.1 < p.val.2.val.2} × Bool →
      HypercubicOpenPlaquetteIndex L d := fun a ↦
    cond a.2 a.1.val (hypercubicOpenPlaquetteSwap a.1.val)
  have h : A.card * 2 ≤ 4 * (d - 1) := by
    refine le_trans ?_ (card_filter_mem_links_hypercubicOpenPlaquette_le e)
    rw [← Fintype.card_bool, ← Finset.card_univ (α := Bool), ← Finset.card_product]
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · rintro ⟨p, b⟩ h
      have h1 : e ∈ (hypercubicOpenPlaquette p.val).links :=
        (mem_filter.1 (mem_product.1 h).1).2
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      cases b
      · rw [links_hypercubicOpenPlaquette] at h1
        change e ∈ (hypercubicOpenPlaquette (hypercubicOpenPlaquetteSwap p.val)).links
        rw [links_hypercubicOpenPlaquette]
        simp only [mem_insert, mem_singleton] at h1 ⊢
        rcases h1 with h1 | h1 | h1 | h1
        · exact Or.inr (Or.inr (Or.inr h1))
        · exact Or.inr (Or.inr (Or.inl h1))
        · exact Or.inr (Or.inl h1)
        · exact Or.inl h1
      · exact h1
    · rintro ⟨p, b⟩ - ⟨p', b'⟩ - h
      have hp := p.property
      have hp' := p'.property
      cases b <;> cases b'
      · exact Prod.ext (Subtype.ext (involutive_hypercubicOpenPlaquetteSwap.injective h)) rfl
      · have h' : hypercubicOpenPlaquetteSwap p.val = p'.val := h
        rw [← h'] at hp'
        exact absurd hp' hp.not_gt
      · have h' : p.val = hypercubicOpenPlaquetteSwap p'.val := h
        rw [h'] at hp
        exact absurd hp' hp.not_gt
      · exact Prod.ext (Subtype.ext h) rfl
  omega

/-! ### Counting -/

/-- `#{a : Fin L | a < L - 1} = L - 1`. -/
theorem card_filter_succ_lt : (univ.filter fun a : Fin L ↦ (a : ℕ) + 1 < L).card = L - 1 := by
  rw [Finset.filter_congr (q := fun a : Fin L ↦ (a : ℕ) < L - 1) fun a _ ↦ by omega,
    Fin.card_filter_val_lt]
  omega

/-- **The sources of the links of one direction**: there are `(L - 1) L^{d-1}` vertices with
`x_μ < L - 1`. arXiv:1804.02082, line 587. -/
theorem card_filter_succ_lt_dir (μ : Fin d) :
    (univ.filter fun x : Fin d → Fin L ↦ (x μ : ℕ) + 1 < L).card = (L - 1) * L ^ (d - 1) := by
  classical
  have h : (univ.filter fun x : Fin d → Fin L ↦ (x μ : ℕ) + 1 < L) =
      Fintype.piFinset (Function.update (fun _ ↦ univ) μ
        (univ.filter fun a : Fin L ↦ (a : ℕ) + 1 < L)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hx i
      by_cases hi : i = μ
      · subst hi; simpa using hx
      · simp [hi]
    · intro hx
      simpa using hx μ
  rw [h, Fintype.card_piFinset, Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ μ),
    Function.update_self, card_filter_succ_lt]
  congr 1
  rw [Finset.prod_congr rfl fun i hi ↦ by
    rw [Function.update_of_ne (by simpa using hi), Finset.card_univ, Fintype.card_fin],
    Finset.prod_const, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin]
  simp

/-- **There are `𝒩_links = d (L - 1) L^{d-1}` links**, the number of links of arXiv:1804.02082,
line 587. -/
theorem card_hypercubicOpenLink :
    Fintype.card (HypercubicOpenLink L d) = d * ((L - 1) * L ^ (d - 1)) := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [← Finset.card_filter, card_filter_succ_lt_dir, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- **The links of one direction starting at vertices of one parity** are in bijection with
their sources. arXiv:1804.02082, line 401. -/
theorem card_hypercubicOpenLink_dir_parity (μ : Fin d) (π : ZMod 2) :
    (univ.filter fun l : HypercubicOpenLink L d ↦
      l.val.2 = μ ∧ hypercubicOpenParity l.val.1 = π).card =
      (univ.filter fun x : Fin d → Fin L ↦
        (x μ : ℕ) + 1 < L ∧ hypercubicOpenParity x = π).card := by
  refine Finset.card_bij (fun l _ ↦ l.val.1) (fun l hl ↦ ?_) (fun l hl l' hl' h ↦ ?_)
    (fun x hx ↦ ?_)
  · obtain ⟨hμ, hπ⟩ := (mem_filter.mp hl).2
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨hμ ▸ l.property, hπ⟩
  · obtain ⟨hμ, -⟩ := (mem_filter.mp hl).2
    obtain ⟨hμ', -⟩ := (mem_filter.mp hl').2
    exact Subtype.ext (Prod.ext h (hμ.trans hμ'.symm))
  · obtain ⟨hx, hπ⟩ := (mem_filter.mp hx).2
    exact ⟨⟨(x, μ), hx⟩, by simp [hπ], rfl⟩

/-- **The reflection `x_ν ↦ c - x_ν`** of one coordinate, for `c < L`. -/
def hypercubicOpenReflect (ν : Fin d) {c : ℕ} (hc : c < L) (x : Fin d → Fin L) :
    Fin d → Fin L :=
  Function.update x ν ⟨c - x ν, by omega⟩

/-- **A reflection by an odd `c` changes the parity** of the vertices with `x_ν ≤ c`. -/
theorem hypercubicOpenParity_reflect (ν : Fin d) {c : ℕ} (hc : c < L) (hodd : Odd c)
    {x : Fin d → Fin L} (hx : (x ν : ℕ) ≤ c) :
    hypercubicOpenParity (hypercubicOpenReflect ν hc x) = hypercubicOpenParity x + 1 := by
  rw [hypercubicOpenReflect, hypercubicOpenParity_update]
  have hc1 : ((c : ℕ) : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr hodd
  rw [Fin.val_mk, Nat.cast_sub hx, hc1]
  generalize ((x ν : ℕ) : ZMod 2) = a
  generalize hypercubicOpenParity x = b
  revert a b
  decide

/-- The reflection is an involution on the vertices with `x_ν ≤ c`. -/
theorem hypercubicOpenReflect_reflect (ν : Fin d) {c : ℕ} (hc : c < L) {x : Fin d → Fin L}
    (hx : (x ν : ℕ) ≤ c) :
    hypercubicOpenReflect ν hc (hypercubicOpenReflect ν hc x) = x := by
  funext i
  by_cases hi : i = ν
  · subst hi
    ext
    simp only [hypercubicOpenReflect, Function.update_self]
    omega
  · simp [hypercubicOpenReflect, hi]

/-- **A parity-changing reflection balances the parities**: if a reflection by an odd `c` maps a
set of vertices with `x_ν ≤ c` into itself, the set has as many vertices of one parity as of the
other. -/
theorem card_filter_parity_eq_of_reflect (ν : Fin d) {c : ℕ} (hc : c < L) (hodd : Odd c)
    (s : Finset (Fin d → Fin L)) (hs : ∀ x ∈ s, (x ν : ℕ) ≤ c)
    (hrefl : ∀ x ∈ s, hypercubicOpenReflect ν hc x ∈ s) (π : ZMod 2) :
    (s.filter fun x ↦ hypercubicOpenParity x = π).card =
      (s.filter fun x ↦ hypercubicOpenParity x = π + 1).card := by
  have hmem : ∀ π' x, x ∈ s.filter (fun x ↦ hypercubicOpenParity x = π') →
      hypercubicOpenReflect ν hc x ∈ s.filter (fun x ↦ hypercubicOpenParity x = π' + 1) :=
    fun π' x hx ↦ by
      obtain ⟨hxs, hxπ⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hrefl x hxs, by rw [hypercubicOpenParity_reflect ν hc hodd
        (hs x hxs), hxπ]⟩
  refine Finset.card_bij' (fun x _ ↦ hypercubicOpenReflect ν hc x)
    (fun x _ ↦ hypercubicOpenReflect ν hc x) (fun x hx ↦ hmem π x hx) (fun x hx ↦ ?_)
    (fun x hx ↦ hypercubicOpenReflect_reflect ν hc (hs x (mem_filter.mp hx).1))
    (fun x hx ↦ hypercubicOpenReflect_reflect ν hc (hs x (mem_filter.mp hx).1))
  have := hmem (π + 1) x hx
  rwa [add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero] at this

/-- **The links of one direction split evenly by parity** for `d ≥ 2` or `L` odd: the sources of
the links in the direction `μ` with a given parity number `(L - 1) L^{d-1}/2`, a reflection of
one coordinate exchanging the two parities (the coordinate `x_μ ↦ L - 2 - x_μ` for `L` odd,
another coordinate `x_ν ↦ L - 1 - x_ν` for `L` even). The `2d` classes of arXiv:1804.02082
(line 401) have `𝒩_links/(2d)` links each. For `d = 1` and `L` even the claim fails: the even
sources outnumber the odd ones by one. -/
theorem two_mul_card_filter_parity (hdL : 2 ≤ d ∨ Odd L) (μ : Fin d) (π : ZMod 2) :
    2 * (univ.filter fun x : Fin d → Fin L ↦
        (x μ : ℕ) + 1 < L ∧ hypercubicOpenParity x = π).card = (L - 1) * L ^ (d - 1) := by
  classical
  set s := univ.filter fun x : Fin d → Fin L ↦ (x μ : ℕ) + 1 < L
  have hfilter : ∀ π', (univ.filter fun x : Fin d → Fin L ↦
      (x μ : ℕ) + 1 < L ∧ hypercubicOpenParity x = π') =
      s.filter fun x ↦ hypercubicOpenParity x = π' := fun π' ↦ by
    rw [Finset.filter_filter]
  have hbal : (s.filter fun x ↦ hypercubicOpenParity x = π).card =
      (s.filter fun x ↦ hypercubicOpenParity x = π + 1).card := by
    by_cases hL : L ≤ 1
    · have hs : s = ∅ := Finset.filter_eq_empty_iff.mpr fun x _ ↦ by omega
      simp [hs]
    rcases hdL with hd | hodd
    · by_cases hLo : Odd L
      · exact card_filter_parity_eq_of_reflect μ (c := L - 2) (by omega)
          (by obtain ⟨k, hk⟩ := hLo; exact ⟨k - 1, by omega⟩) s
          (fun x hx ↦ by have := (mem_filter.mp hx).2; omega)
          (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, by
            simp only [hypercubicOpenReflect, Function.update_self]; omega⟩) π
      · obtain ⟨ν, hν⟩ : ∃ ν : Fin d, ν ≠ μ := by
          by_contra! h
          have := Fintype.card_le_one_iff.mpr fun a b ↦ (h a).trans (h b).symm
          rw [Fintype.card_fin] at this
          omega
        have hLe : Even L := Nat.not_odd_iff_even.mp hLo
        exact card_filter_parity_eq_of_reflect ν (c := L - 1) (by omega)
          (by obtain ⟨k, hk⟩ := hLe; exact ⟨k - 1, by omega⟩) s
          (fun x _ ↦ by have := (x ν).isLt; omega)
          (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, by
            simp only [hypercubicOpenReflect, Function.update_of_ne hν.symm]
            exact (mem_filter.mp hx).2⟩) π
    · exact card_filter_parity_eq_of_reflect μ (c := L - 2) (by omega)
        (by obtain ⟨k, hk⟩ := hodd; exact ⟨k - 1, by omega⟩) s
        (fun x hx ↦ by have := (mem_filter.mp hx).2; omega)
        (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, by
          simp only [hypercubicOpenReflect, Function.update_self]; omega⟩) π
  have hsum := Finset.card_filter_add_card_filter_not
    (s := s) (fun x ↦ hypercubicOpenParity x = π)
  have hneg : (s.filter fun x ↦ ¬hypercubicOpenParity x = π) =
      s.filter fun x ↦ hypercubicOpenParity x = π + 1 := by
    have key : ∀ a b : ZMod 2, ¬a = b ↔ a = b + 1 := by decide
    exact Finset.filter_congr fun x _ ↦ key _ _
  rw [hneg, ← hbal, card_filter_succ_lt_dir] at hsum
  rw [hfilter]
  omega

/-- **The classes of a direction have equal size**: for `d ≥ 2` or `L` odd, twice the number of
links in the direction `μ` starting at vertices of parity `π` is `(L - 1) L^{d-1}`, so each of
the `2d` classes of arXiv:1804.02082 (line 401) has `𝒩_links/(2d)` links. -/
theorem two_mul_card_hypercubicOpenLink_dir_parity (hdL : 2 ≤ d ∨ Odd L) (μ : Fin d)
    (π : ZMod 2) :
    2 * (univ.filter fun l : HypercubicOpenLink L d ↦
      l.val.2 = μ ∧ hypercubicOpenParity l.val.1 = π).card = (L - 1) * L ^ (d - 1) := by
  rw [card_hypercubicOpenLink_dir_parity, two_mul_card_filter_parity hdL]

end LGT
