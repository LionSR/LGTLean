/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.LinkSubdivision
import LGTLean.Gauge.SpanningTree
import LGTLean.Models.PureGauge.QuantumDoubleSurface

/-!
# The ground-space degeneracy of the quantum double on a connected lattice

The pure gauge theory of a finite group `G` on a lattice `Λ` with plaquettes, in its magnetic
limit: by `LGT.GroupElement.finrank_quantumDoubleGroundSpace` the dimension of the gauge-invariant
ground space of the quantum double is the number of gauge orbits of flat configurations. Here,
for a connected lattice with a rooted spanning tree `T`, these orbits are identified with the
homomorphisms from the fundamental group `π₁(Λ, T)` of the lattice with its plaquettes as faces
(`LGT.Lattice.FundamentalGroup`) to `G` up to conjugation, `Hom(π₁, G) / G`.

The proof is the gauge fixing along the tree. The tree gauge transformation of a configuration
`g` takes at every vertex `v` the holonomy of `g` along the tree path from the root to `v`; it
brings `g` to a configuration that is trivial on the tree links, and flat when `g` is. A flat
configuration trivial on the tree is a homomorphism from `π₁`
(`LGT.Lattice.FundamentalGroup.homEquiv`). A gauge transformation `k` conjugates the tree-fixed
configuration by `k` at the root, so gauge orbits go to conjugacy classes of homomorphisms;
conversely a homomorphism `φ` gives the flat configuration `e ↦ φ(e)`, already trivial on the
tree, and conjugation is a constant gauge transformation.

The two known cases are instances. On the one-vertex cellulation of the surface of genus `n` the
tree is empty and the fundamental group is the surface group
(`LGT.QuantumDouble.surfaceFundamentalGroupEquiv`). On the `L × L` square torus, with the tree
of the column `x = 0` and the rows, the classes of homomorphisms are the commuting pairs up to
conjugation (`LGT.QuantumDouble.squareTorusHomConjClassEquiv`), and the fundamental group is
isomorphic to that of the one-vertex torus (`LGT.QuantumDouble.squareTorusFundamentalGroupEquiv`):
in genus one the refinement of the cellulation from one square to `L × L` squares leaves the
fundamental group, and hence the degeneracy, unchanged. In any genus, subdividing a plaquette by
a diagonal (`LGT.Lattice.FundamentalGroup.diagonalEquiv`) or a link by a new vertex
(`LGT.Lattice.FundamentalGroup.subdivideEquiv`) leaves the fundamental group, and hence the
degeneracy, unchanged.

A spanning tree exists on every connected lattice (`LGT.Lattice.SpanningTree.ofReachable`), and
the fundamental group does not depend on it (`LGT.Lattice.FundamentalGroup.treeEquiv`), so the
degeneracy is `|Hom(π₁, G) / G|` from connectivity alone.

The spanning tree of the square torus is built here from the row and column holonomies of
`LGTLean/Models/PureGauge/QuantumDoubleTorus.lean`; it mentions no gauge theory and moves to
`LGTLean/Gauge/Lattices/` together with those holonomies.

The classification of flat configurations up to gauge mentions only groups and graphs with
faces; it belongs in QICLean or Mathlib, together with `LGT.Lattice.FundamentalGroup`, once the
interface of lattices with plaquettes is settled there.

Sources: Zohar and Burrello, arXiv:1409.3085v2, `mag` (lines 387–390), `discmag` (lines
586–601), and lines 603–605: the ground state of the magnetic Hamiltonian of a finite group in
the gauge-invariant sector is that of Kitaev's quantum double model. The degeneracy is not stated
there; the classical reference is A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*,
Ann. Phys. 303 (2003) 2, Sections 4–5, where the ground space on a closed surface is described by
flat connections up to gauge, that is `Hom(π₁, G) / G`. Here it is proved for every connected
lattice with plaquettes.

## Main definitions

* `LGT.QuantumDouble.treeGaugeOf` — the tree gauge transformation of a configuration.
* `LGT.QuantumDouble.treeFix` — a configuration in the tree gauge.
* `LGT.QuantumDouble.flatHom` — the homomorphism from `π₁` of a flat configuration.
* `LGT.QuantumDouble.flatOrbitEquivHomConjClass` — gauge orbits of flat configurations are the
  homomorphisms from `π₁` up to conjugation.
* `LGT.QuantumDouble.homConjClassCongr` — classes of homomorphisms from isomorphic groups.
* `LGT.QuantumDouble.surfaceTree`, `LGT.QuantumDouble.squareTorusTree` — the spanning trees of
  the one-vertex surface and of the square torus.

## Main results

* `LGT.QuantumDouble.treeFix_of_mem` — the tree-fixed configuration is trivial on the tree.
* `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_eq_card_homConjClass` — the dimension of
  the ground space of the quantum double on a connected lattice is `|Hom(π₁, G) / G|`.
* `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_eq_card_homConjClass_ofReachable` — the
  same, from connectivity alone, with the breadth-first spanning tree.
* `LGT.QuantumDouble.card_homConjClass_fundamentalGroup_congr` — the count does not depend on
  the spanning tree.
* `LGT.QuantumDouble.surfaceFundamentalGroupEquiv` — on the one-vertex surface, `π₁` is the
  surface group.
* `LGT.QuantumDouble.squareTorusHomConjClassEquiv` — on the square torus, the classes of
  homomorphisms are the commuting pairs up to conjugation.
* `LGT.QuantumDouble.squareTorusFundamentalGroupEquiv` — `π₁` of the `L × L` square torus is the
  fundamental group `⟨a, b | [a, b]⟩` of the one-vertex torus.
* `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_squareTorus_eq_card_homConjClass` — the
  degeneracy on the square torus is `|Hom(⟨a, b | [a, b]⟩, G) / G|`.
* `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_diagonalPlaquettes` — the degeneracy does
  not change when a plaquette is subdivided by a diagonal.
* `LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_subdividePlaquettes` — the degeneracy does
  not change when a link is subdivided.
-/

open LGT.GroupElement LGT.Lattice
open scoped commutatorElement

noncomputable section

namespace LGT

namespace QuantumDouble

/-! ### Homomorphisms up to conjugation from isomorphic groups -/

section HomConj

variable {G : Type*} [Group G] {Γ Γ' : Type*} [Group Γ] [Group Γ']

variable (G) in
/-- Isomorphic groups have the same homomorphisms to `G` up to conjugation. -/
def homConjClassCongr (e : Γ ≃* Γ') : HomConjClass G Γ ≃ HomConjClass G Γ' :=
  Quotient.congr (MulEquiv.monoidHomCongrLeftEquiv e) fun φ ψ ↦
    exists_congr fun k ↦ ⟨fun h ↦ by rw [← h]; rfl, fun h ↦ by
      ext x
      simpa using DFunLike.congr_fun h (e x)⟩

/-- Presented groups with equal sets of relators are isomorphic, by the identity on the
generators. -/
def presentedGroupEquivOfEq {α : Type*} {r r' : Set (FreeGroup α)} (h : r = r') :
    PresentedGroup r ≃* PresentedGroup r' := by
  subst h
  exact MulEquiv.refl _

@[simp]
theorem presentedGroupEquivOfEq_of {α : Type*} {r r' : Set (FreeGroup α)} (h : r = r') (a : α) :
    presentedGroupEquivOfEq h (PresentedGroup.of a) = PresentedGroup.of a := by
  subst h
  rfl

end HomConj

/-! ### Gauge fixing along a spanning tree -/

section Tree

variable {G : Type*} [Group G] {V E P : Type*} {Λ : Lattice V E} (T : Λ.SpanningTree)
  (plaq : P → Σ x : V, Λ.Path x x)

/-- **The tree gauge transformation** of a configuration: at every vertex, the holonomy along the
tree path from the root. -/
def treeGaugeOf (g : E → G) (v : V) : G :=
  (T.path v).holonomy g

/-- **A configuration in the tree gauge**: the configuration `g` transformed by its tree gauge
transformation, `e ↦ hol(q_x) g_e hol(q_y)⁻¹` for a link `e` from `x` to `y` and the tree paths
`q_x`, `q_y`. -/
def treeFix (g : E → G) : E → G :=
  gaugeAct (Λ := Λ) (treeGaugeOf T g) g

theorem treeFix_apply (g : E → G) (e : E) :
    treeFix T g e =
      (T.path (Λ.src e)).holonomy g * g e * ((T.path (Λ.dst e)).holonomy g)⁻¹ :=
  rfl

/-- **The tree-fixed configuration is trivial on the tree links.** -/
theorem treeFix_of_mem (g : E → G) {e : E} (he : e ∈ T.links) : treeFix T g e = 1 := by
  have h := congrArg (FreeGroup.lift g) (T.word_path_mul e he)
  rw [map_mul, FreeGroup.lift_apply_of, ← Path.holonomy_eq_lift_word,
    ← Path.holonomy_eq_lift_word] at h
  rw [treeFix_apply, h, mul_inv_cancel]

/-- **A gauge transformation conjugates the tree-fixed configuration** by its value at the
root. -/
theorem treeFix_gaugeAct (k : V → G) (g : E → G) (e : E) :
    treeFix T (gaugeAct (Λ := Λ) k g) e = k T.root * treeFix T g e * (k T.root)⁻¹ := by
  simp only [treeFix_apply, holonomy_gaugeAct, gaugeAct]
  group

/-- The homomorphism from the fundamental group of a flat configuration: the tree-fixed
configuration, which is trivial on the tree and flat. -/
def flatHom (g : E → G) (hg : IsFlat plaq g) : FundamentalGroup T plaq →* G :=
  (FundamentalGroup.homEquiv T plaq).symm
    ⟨treeFix T g, fun _ he ↦ treeFix_of_mem T g he, (isFlat_gaugeAct_iff plaq _ g).2 hg⟩

@[simp]
theorem flatHom_of (g : E → G) (hg : IsFlat plaq g) (e : E) :
    flatHom T plaq g hg (PresentedGroup.of e) = treeFix T g e :=
  FundamentalGroup.homEquiv_symm_apply_of T plaq _ e

/-- The flat configuration of a homomorphism from the fundamental group gives back the
homomorphism: it is trivial on the tree, so the tree gauge transformation is trivial. -/
theorem flatHom_homEquiv (φ : FundamentalGroup T plaq →* G)
    (hφ : IsFlat plaq (FundamentalGroup.homEquiv T plaq φ).val) :
    flatHom T plaq (FundamentalGroup.homEquiv T plaq φ).val hφ = φ := by
  refine PresentedGroup.ext fun e ↦ ?_
  rw [flatHom_of, treeFix_apply, FundamentalGroup.homEquiv_coe,
    FundamentalGroup.holonomy_comp_of, FundamentalGroup.holonomy_comp_of,
    FundamentalGroup.mk_word_path, FundamentalGroup.mk_word_path]
  simp

variable (G) in
/-- **The gauge orbits of flat configurations on a connected lattice are the homomorphisms from
its fundamental group up to conjugation**, `Hom(π₁, G) / G`: a flat configuration goes to its
tree-fixed configuration, and a homomorphism to its values on the links. -/
def flatOrbitEquivHomConjClass :
    FlatOrbit G Λ plaq ≃ HomConjClass G (FundamentalGroup T plaq) where
  toFun := Quotient.lift (fun g ↦ ⟦flatHom T plaq g.val g.property⟧) (by
    rintro g g' ⟨k, hk⟩
    refine Quotient.sound ⟨k T.root, PresentedGroup.ext fun e ↦ ?_⟩
    simp [← hk, treeFix_gaugeAct])
  invFun := Quotient.lift
    (fun φ ↦ ⟦⟨(FundamentalGroup.homEquiv T plaq φ).val,
      (FundamentalGroup.homEquiv T plaq φ).property.2⟩⟧)
    (by
      rintro φ _ ⟨k, rfl⟩
      exact Quotient.sound ⟨fun _ ↦ k, funext fun e ↦ by simp [gaugeAct]⟩)
  left_inv := Quotient.ind fun g ↦ Quotient.sound ⟨(treeGaugeOf T g.val)⁻¹, by
    change gaugeAct _ (FundamentalGroup.homEquiv T plaq (flatHom T plaq g.val g.property)).val =
      g.val
    simp only [flatHom, Equiv.apply_symm_apply]
    rw [treeFix, gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]⟩
  right_inv := Quotient.ind fun φ ↦ congrArg _ (flatHom_homEquiv T plaq φ _)

variable (G) in
/-- **The number of classes of homomorphisms does not depend on the spanning tree**: the
fundamental groups from two spanning trees are isomorphic
(`LGT.Lattice.FundamentalGroup.treeEquiv`). -/
theorem card_homConjClass_fundamentalGroup_congr (T' : Λ.SpanningTree) :
    Nat.card (HomConjClass G (FundamentalGroup T plaq)) =
      Nat.card (HomConjClass G (FundamentalGroup T' plaq)) :=
  Nat.card_congr (homConjClassCongr G (FundamentalGroup.treeEquiv T T' plaq))

variable (𝕜 : Type*) [CommRing 𝕜] [Nontrivial 𝕜] [Finite G] [DecidableEq G] [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E]

variable (G) in
/-- **The ground-space degeneracy of the quantum double on a connected lattice**: for a lattice
with a rooted spanning tree `T` and any family of plaquettes, the gauge-invariant ground space of
the magnetic limit of the pure gauge theory of a finite group `G` has dimension
`|Hom(π₁, G) / G|`, the number of homomorphisms from the fundamental group of the lattice with
its plaquettes as faces to `G` up to conjugation. Source: arXiv:1409.3085v2, lines 603–605, for
the identification with the quantum double; the degeneracy is Kitaev, Ann. Phys. 303 (2003) 2,
Sections 4–5, and is proved here. -/
theorem finrank_quantumDoubleGroundSpace_eq_card_homConjClass :
    Module.finrank 𝕜 (quantumDoubleGroundSpace 𝕜 G Λ plaq) =
      Nat.card (HomConjClass G (FundamentalGroup T plaq)) := by
  rw [GroupElement.finrank_quantumDoubleGroundSpace,
    Nat.card_congr (flatOrbitEquivHomConjClass G T plaq)]

include T in
variable (G) in
/-- **The degeneracy does not change when a plaquette is subdivided by a diagonal**: on the
lattice with one more link `d` from `x` to `y`, with the face `α β` replaced by `α d⁻¹` and
`d β`, the ground space of the quantum double has the dimension it has on `Λ`, since the
fundamental groups are isomorphic (`LGT.Lattice.FundamentalGroup.diagonalEquiv`). -/
theorem finrank_quantumDoubleGroundSpace_diagonalPlaquettes {x y : V} (α : Λ.Path x y)
    (β : Λ.Path y x) :
    Module.finrank 𝕜 (quantumDoubleGroundSpace 𝕜 G (Λ.addLink x y)
        (diagonalPlaquettes plaq α β)) =
      Module.finrank 𝕜 (quantumDoubleGroundSpace 𝕜 G Λ (facePlaquettes plaq α β)) := by
  rw [finrank_quantumDoubleGroundSpace_eq_card_homConjClass G (T.addLink x y) _ 𝕜,
    finrank_quantumDoubleGroundSpace_eq_card_homConjClass G T _ 𝕜,
    Nat.card_congr (homConjClassCongr G (FundamentalGroup.diagonalEquiv plaq α β T))]

include T in
variable (G) in
/-- **The degeneracy does not change when a link is subdivided**: on the lattice with a new
vertex in the middle of the link `e₀`, which becomes `e₁ e₂` in the plaquettes, the ground space
of the quantum double has the dimension it has on `Λ`, since the fundamental groups are
isomorphic (`LGT.Lattice.FundamentalGroup.subdivideEquiv`). -/
theorem finrank_quantumDoubleGroundSpace_subdividePlaquettes (e₀ : E) :
    Module.finrank 𝕜 (quantumDoubleGroundSpace 𝕜 G (Λ.subdivideLink e₀)
        (subdividePlaquettes e₀ plaq)) =
      Module.finrank 𝕜 (quantumDoubleGroundSpace 𝕜 G Λ plaq) := by
  rw [finrank_quantumDoubleGroundSpace_eq_card_homConjClass G (T.subdivideLink e₀) _ 𝕜,
    finrank_quantumDoubleGroundSpace_eq_card_homConjClass G T _ 𝕜,
    Nat.card_congr (homConjClassCongr G (FundamentalGroup.subdivideEquiv e₀ plaq T))]

end Tree

/-! ### Connected lattices -/

section Connected

variable {G : Type*} [Group G] {V E P : Type*} {Λ : Lattice V E}
  (plaq : P → Σ x : V, Λ.Path x x) (𝕜 : Type*) [CommRing 𝕜] [Nontrivial 𝕜] [Finite G]
  [DecidableEq G] [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

variable (G) in
/-- **The ground-space degeneracy of the quantum double on a connected lattice, from
connectivity alone**: when every vertex is reachable by a path from a root `r`, the
gauge-invariant ground space has dimension `|Hom(π₁, G) / G|`, for the fundamental group
presented from the breadth-first spanning tree (`LGT.Lattice.SpanningTree.ofReachable`); by
`LGT.QuantumDouble.card_homConjClass_fundamentalGroup_congr` any other spanning tree gives the
same number. -/
theorem finrank_quantumDoubleGroundSpace_eq_card_homConjClass_ofReachable {r : V}
    (h : ∀ v, Nonempty (Λ.Path r v)) :
    Module.finrank 𝕜 (quantumDoubleGroundSpace 𝕜 G Λ plaq) =
      Nat.card (HomConjClass G (FundamentalGroup (SpanningTree.ofReachable h) plaq)) :=
  finrank_quantumDoubleGroundSpace_eq_card_homConjClass G _ plaq 𝕜

variable (G) in
/-- On a connected lattice the degeneracy is that of some spanning tree. -/
theorem exists_finrank_quantumDoubleGroundSpace_eq_card_homConjClass {r : V}
    (h : ∀ v, Nonempty (Λ.Path r v)) :
    ∃ T : Λ.SpanningTree, Module.finrank 𝕜 (quantumDoubleGroundSpace 𝕜 G Λ plaq) =
      Nat.card (HomConjClass G (FundamentalGroup T plaq)) :=
  ⟨_, finrank_quantumDoubleGroundSpace_eq_card_homConjClass_ofReachable G plaq 𝕜 h⟩

end Connected

/-! ### The one-vertex surface -/

section Surface

variable {n : ℕ}

variable (n) in
/-- The spanning tree of the one-vertex cellulation of the surface of genus `n`: the vertex and
no links. -/
def surfaceTree : (surfacePolygon n).SpanningTree where
  root := ()
  links := ∅
  path _ := .nil ()
  word_path_mem _ := one_mem _
  word_path_mul _ he := absurd he (Set.notMem_empty _)

theorem word_surfacePlaquette : (surfacePlaquette n).word = surfaceWord n := by
  rw [Path.word, holonomy_surfacePlaquette]
  rfl

theorem relators_surfaceTree :
    (surfaceTree n).relators (surfacePlaquettes n) = {surfaceWord n} := by
  simp [SpanningTree.relators, surfaceTree, word_surfacePlaquette]

variable (n) in
/-- **The fundamental group of the one-vertex cellulation of the surface of genus `n` is the
surface group** `⟨a₁, b₁, …, a_n, b_n | ∏ᵢ [aᵢ, bᵢ]⟩`: the tree is empty and the only relator
is the boundary of the `4n`-gon. -/
def surfaceFundamentalGroupEquiv :
    FundamentalGroup (surfaceTree n) (surfacePlaquettes n) ≃* SurfaceGroup n :=
  presentedGroupEquivOfEq relators_surfaceTree

variable {G : Type*} [Group G]

variable (G n) in
/-- On the one-vertex surface the general degeneracy
`LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_eq_card_homConjClass` is that of
`LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_surface_eq_card_homConjClass`. -/
theorem card_homConjClass_surfaceTree :
    Nat.card (HomConjClass G (FundamentalGroup (surfaceTree n) (surfacePlaquettes n))) =
      Nat.card (HomConjClass G (SurfaceGroup n)) :=
  Nat.card_congr (homConjClassCongr G (surfaceFundamentalGroupEquiv n))

end Surface

/-! ### The square torus -/

section Torus

variable {L : ℕ}

/-- The path up the column `x = 0` from the origin to the height `n`. -/
def colPath : (n : ℕ) → (squareTorus L).Path (0, 0) (0, (n : ZMod L))
  | 0 => (Path.nil _).cast rfl (by simp)
  | n + 1 => ((colPath n).append (.forward ((0, (n : ZMod L)), true) (.nil _))).cast rfl
      (by simp)

/-- The path along the row at height `y` from `(0, y)` to `(n, y)`. -/
def rowPath (y : ZMod L) : (n : ℕ) → (squareTorus L).Path (0, y) ((n : ZMod L), y)
  | 0 => (Path.nil _).cast rfl (by simp)
  | n + 1 => ((rowPath y n).append (.forward (((n : ZMod L), y), false) (.nil _))).cast rfl
      (by simp)

theorem holonomy_colPath {G : Type*} [Group G] (g : (ZMod L × ZMod L) × Bool → G) :
    ∀ n, (colPath n).holonomy g = colHol g n
  | 0 => by simp [colPath, Path.holonomy]
  | n + 1 => by
    simp [colPath, Path.holonomy_append, Path.holonomy, holonomy_colPath g n, colHol_succ]

theorem holonomy_rowPath {G : Type*} [Group G] (g : (ZMod L × ZMod L) × Bool → G)
    (y : ZMod L) : ∀ n, (rowPath y n).holonomy g = rowHol g y n
  | 0 => by simp [rowPath, Path.holonomy]
  | n + 1 => by
    simp [rowPath, Path.holonomy_append, Path.holonomy, holonomy_rowPath g y n, rowHol_succ]

/-- The links of the tree of the square torus: the horizontal links off the column `x = L - 1`
and the vertical links of the column `x = 0` off the row `y = L - 1`. -/
def squareTorusTreeLinks : Set ((ZMod L × ZMod L) × Bool) :=
  {e | (e.2 = false ∧ e.1.1 + 1 ≠ 0) ∨ (e.2 = true ∧ e.1.1 = 0 ∧ e.1.2 + 1 ≠ 0)}

theorem colHol_of_mem_closure : ∀ n < L,
    colHol FreeGroup.of n ∈ Subgroup.closure (FreeGroup.of '' squareTorusTreeLinks (L := L))
  | 0, _ => one_mem _
  | n + 1, h => mul_mem (colHol_of_mem_closure n (by omega))
      (Subgroup.subset_closure ⟨_, Or.inr ⟨rfl, rfl, natCast_add_one_ne_zero h⟩, rfl⟩)

theorem rowHol_of_mem_closure (y : ZMod L) : ∀ n < L,
    rowHol FreeGroup.of y n ∈ Subgroup.closure (FreeGroup.of '' squareTorusTreeLinks (L := L))
  | 0, _ => one_mem _
  | n + 1, h => mul_mem (rowHol_of_mem_closure y n (by omega))
      (Subgroup.subset_closure ⟨_, Or.inl ⟨rfl, natCast_add_one_ne_zero h⟩, rfl⟩)

theorem map_rowHol {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (g : (ZMod L × ZMod L) × Bool → G) (y : ZMod L) :
    ∀ n, φ (rowHol g y n) = rowHol (fun e ↦ φ (g e)) y n
  | 0 => by simp
  | n + 1 => by rw [rowHol_succ, rowHol_succ, map_mul, map_rowHol φ g y n]

theorem map_colHol {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (g : (ZMod L × ZMod L) × Bool → G) :
    ∀ n, φ (colHol g n) = colHol (fun e ↦ φ (g e)) n
  | 0 => by simp
  | n + 1 => by rw [colHol_succ, colHol_succ, map_mul, map_colHol φ g n]

theorem map_windingConfig {G H : Type*} [Group G] [Group H] (φ : G →* H) (a b : G)
    (e : (ZMod L × ZMod L) × Bool) :
    φ (windingConfig a b e) = windingConfig (φ a) (φ b) e := by
  unfold windingConfig
  split_ifs <;> simp

variable [NeZero L]

/-- The tree path of the square torus: up the column `x = 0` to the height `y`, then along the
row to `x`. -/
def squareTorusTreePath (v : ZMod L × ZMod L) : (squareTorus L).Path (0, 0) v :=
  (((colPath v.2.val).cast rfl (by rw [ZMod.natCast_zmod_val])).append
    (rowPath v.2 v.1.val)).cast rfl (by rw [ZMod.natCast_zmod_val])

/-- The holonomy along the tree path is the tree gauge transformation of the torus,
`LGT.QuantumDouble.treeGauge`. -/
theorem holonomy_squareTorusTreePath {G : Type*} [Group G] (g : (ZMod L × ZMod L) × Bool → G)
    (v : ZMod L × ZMod L) : (squareTorusTreePath v).holonomy g = treeGauge g v := by
  simp [squareTorusTreePath, Path.holonomy_append, holonomy_colPath, holonomy_rowPath,
    treeGauge]

variable (L) in
/-- **The spanning tree of the square torus**, rooted at the origin: the column `x = 0` and the
rows, without the links of the column `x = L - 1` and of the row `y = L - 1` that close them. -/
def squareTorusTree : (squareTorus L).SpanningTree where
  root := (0, 0)
  links := squareTorusTreeLinks
  path := squareTorusTreePath
  word_path_mem v := by
    rw [Path.word, holonomy_squareTorusTreePath]
    exact mul_mem (colHol_of_mem_closure _ (ZMod.val_lt _))
      (rowHol_of_mem_closure _ _ (ZMod.val_lt _))
  word_path_mul := by
    rintro ⟨⟨x, y⟩, d⟩ he
    simp only [Path.word, holonomy_squareTorusTreePath]
    rcases he with ⟨rfl, hx⟩ | ⟨rfl, rfl, hy⟩
    · change colHol _ y.val * rowHol _ y x.val * _ = colHol _ y.val * rowHol _ y (x + 1).val
      rw [val_add_one_of_ne_zero hx, rowHol_succ, ZMod.natCast_zmod_val, mul_assoc]
    · change colHol _ y.val * rowHol _ y (0 : ZMod L).val * _ =
        colHol _ (y + 1).val * rowHol _ (y + 1) (0 : ZMod L).val
      rw [ZMod.val_zero, rowHol_zero, rowHol_zero, mul_one, mul_one, val_add_one_of_ne_zero hy,
        colHol_succ, ZMod.natCast_zmod_val]

variable (G : Type*) [Group G]

/-- **On the square torus the homomorphisms from the fundamental group up to conjugation are the
commuting pairs up to conjugation**: both are the gauge orbits of flat configurations. -/
def squareTorusHomConjClassEquiv :
    HomConjClass G (FundamentalGroup (squareTorusTree L) (squareTorusPlaquettes L)) ≃
      CommutingPairClass G :=
  (flatOrbitEquivHomConjClass G (squareTorusTree L) (squareTorusPlaquettes L)).symm.trans
    (flatOrbitEquiv G L)

variable {G} in
/-- **The degeneracy on the square torus from the general count**: the gauge-invariant ground
space of the quantum double on the `L × L` square torus has dimension `|Hom(π₁, G) / G|`, the
number of commuting pairs up to conjugation, as in
`LGT.QuantumDouble.finrank_quantumDoubleGroundSpace`. -/
theorem card_homConjClass_squareTorusTree :
    Nat.card (HomConjClass G (FundamentalGroup (squareTorusTree L) (squareTorusPlaquettes L))) =
      Nat.card (CommutingPairClass G) :=
  Nat.card_congr (squareTorusHomConjClassEquiv G)

/-! #### The fundamental group of the square torus -/

/-- The generators of the fundamental group of the square torus, a flat configuration. -/
def squareTorusGens (e : (ZMod L × ZMod L) × Bool) :
    FundamentalGroup (squareTorusTree L) (squareTorusPlaquettes L) :=
  PresentedGroup.of e

theorem isFlat_squareTorusGens : IsFlat (squareTorusPlaquettes L) (squareTorusGens (L := L)) :=
  (FundamentalGroup.homEquiv _ _ (MonoidHom.id _)).property.2

theorem treeGauge_squareTorusGens : treeGauge (squareTorusGens (L := L)) = 1 := by
  funext v
  rw [← holonomy_squareTorusTreePath]
  exact (FundamentalGroup.holonomy_comp_of _ _ (MonoidHom.id _) _).trans
    (FundamentalGroup.mk_word_path _ _ v)

/-- The generators of the fundamental group of the square torus are the configuration of their
windings. -/
theorem windingConfig_winding_squareTorusGens :
    windingConfig (winding (squareTorusGens (L := L))).1 (winding squareTorusGens).2 =
      squareTorusGens := by
  rw [← gaugeAct_treeGauge isFlat_squareTorusGens, treeGauge_squareTorusGens, gaugeAct_one]

theorem commute_surfaceGroup_one :
    Commute (PresentedGroup.of (0, false) : SurfaceGroup 1) (PresentedGroup.of (0, true)) := by
  have h := surfaceRelator_toTuple_comp_of (MonoidHom.id (SurfaceGroup 1))
  rwa [surfaceRelator_one, commutatorElement_eq_one_iff_commute] at h

variable (L) in
/-- The homomorphism from the fundamental group of the square torus to that of the one-vertex
torus: the configuration of the pair of generators `(a, b)`. -/
def squareTorusToSurface :
    FundamentalGroup (squareTorusTree L) (squareTorusPlaquettes L) →* SurfaceGroup 1 :=
  (FundamentalGroup.homEquiv _ _).symm
    ⟨windingConfig (PresentedGroup.of (0, false)) (PresentedGroup.of (0, true)), by
      rintro ⟨⟨x, y⟩, d⟩ he
      rcases he with ⟨rfl, hx⟩ | ⟨rfl, rfl, hy⟩ <;> simp [windingConfig, *],
      isFlat_windingConfig commute_surfaceGroup_one⟩

variable (L) in
/-- The homomorphism from the fundamental group of the one-vertex torus to that of the square
torus: the windings of the generators. -/
def surfaceToSquareTorus :
    SurfaceGroup 1 →* FundamentalGroup (squareTorusTree L) (squareTorusPlaquettes L) :=
  surfaceTupleEquivHom _ 1 ⟨fun _ ↦ winding squareTorusGens, by
    rw [surfaceRelator_one, commutatorElement_eq_one_iff_commute]
    exact commute_winding isFlat_squareTorusGens⟩

variable (L) in
/-- **The fundamental group of the `L × L` square torus is that of the one-vertex torus**,
`⟨a, b | [a, b]⟩`: the generators `a` and `b` go to the windings around the row `y = 0` and the
column `x = 0`, and a link goes to its value in the configuration of `(a, b)`. In genus one the
fundamental group does not change under this refinement of the cellulation. -/
def squareTorusFundamentalGroupEquiv :
    FundamentalGroup (squareTorusTree L) (squareTorusPlaquettes L) ≃* SurfaceGroup 1 :=
  (squareTorusToSurface L).toMulEquiv (surfaceToSquareTorus L)
    (PresentedGroup.ext fun e ↦ by
      have h := congrFun (windingConfig_winding_squareTorusGens (L := L)) e
      simp only [squareTorusToSurface, MonoidHom.comp_apply, MonoidHom.id_apply,
        FundamentalGroup.homEquiv_symm_apply_of, map_windingConfig]
      simpa [surfaceTupleEquivHom, surfaceToSquareTorus, ofTuple, squareTorusGens] using h)
    (PresentedGroup.ext fun ⟨i, b⟩ ↦ by
      obtain rfl := Subsingleton.elim i 0
      have h := winding_windingConfig (L := L) (PresentedGroup.of ((0 : Fin 1), false) :
        SurfaceGroup 1) (PresentedGroup.of (0, true))
      simp only [winding, Prod.ext_iff] at h
      have hcfg : (fun e ↦ squareTorusToSurface L (PresentedGroup.of e)) =
          windingConfig (PresentedGroup.of ((0 : Fin 1), false) : SurfaceGroup 1)
            (PresentedGroup.of (0, true)) :=
        funext fun e ↦ FundamentalGroup.homEquiv_symm_apply_of _ _ _ e
      cases b <;>
        simp [surfaceToSquareTorus, surfaceTupleEquivHom, ofTuple, winding, map_rowHol,
          map_colHol, squareTorusGens, hcfg, h.1, h.2])

variable (L) in
/-- **Refinement in genus one**: the fundamental groups of the `L × L` square torus and of the
one-vertex torus, each by its presentation from its spanning tree, are isomorphic. -/
def squareTorusFundamentalGroupEquivSurface :
    FundamentalGroup (squareTorusTree L) (squareTorusPlaquettes L) ≃*
      FundamentalGroup (surfaceTree 1) (surfacePlaquettes 1) :=
  (squareTorusFundamentalGroupEquiv L).trans (surfaceFundamentalGroupEquiv 1).symm

variable (𝕜 : Type*) [CommRing 𝕜] [Nontrivial 𝕜] [Finite G] [DecidableEq G]

variable (L) in
/-- **The degeneracy on the square torus is `|Hom(π₁(T²), G) / G|`** for the fundamental group
`⟨a, b | [a, b]⟩` of the torus, the degeneracy on the one-vertex torus
(`LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_surface_eq_card_homConjClass`). -/
theorem finrank_quantumDoubleGroundSpace_squareTorus_eq_card_homConjClass :
    Module.finrank 𝕜
        (quantumDoubleGroundSpace 𝕜 G (squareTorus L) (squareTorusPlaquettes L)) =
      Nat.card (HomConjClass G (SurfaceGroup 1)) := by
  rw [finrank_quantumDoubleGroundSpace_eq_card_homConjClass G (squareTorusTree L) _ 𝕜,
    Nat.card_congr (homConjClassCongr G (squareTorusFundamentalGroupEquiv L))]

end Torus

end QuantumDouble

end LGT

end
