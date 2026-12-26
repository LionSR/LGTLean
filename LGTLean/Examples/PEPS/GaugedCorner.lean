/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.GaugedRegionMap

/-!
# Corners of a gauged product state

The product state `⊗_v |+⟩` with `|+⟩ = Σ_g |g⟩` is a projected entangled pair state with trivial
virtual spaces, injective on every region, and symmetric under the regular representation of a
finite group `G` at every vertex. Gauging it for `G = ℤ₂` gives the smallest regions on which
`G`-injectivity on the boundary legs fails because of corners:

* one vertex of the square lattice, with its four legs: the blocked tensor has rank `1`, and the
  invariant boundary vectors have dimension `8` (`LGT.GaugedCorner.vertex`);
* one vertex of a trivalent graph: rank `1` against `4` (`LGT.GaugedCorner.trivalentVertex`);
* a plaquette of the square lattice, four vertices with two boundary legs each: the rank is `8`,
  and the invariant boundary vectors have dimension `128` (`LGT.GaugedCorner.plaquette`).

For a `G`-injective map the two numbers are equal. The map used here is the blocked tensor of the
gauged state by `LGT.PEPS.curryPhys_comp_blockedMap`. The source, arXiv:1407.1025v2, excludes these
regions in a footnote (line 193).
-/

open TNLean.PEPS Representation

namespace LGT

namespace GaugedCorner

open PEPS

variable {G : Type*} [Group G] {V : Type*}

/-- The gauge group acting on the matter `⊗_v ℂ[G]`, as functions of the matter labels, by the
regular representation at every vertex. -/
def regularMatter : (V → G) →* Module.End ℂ ((V → G) → ℂ) where
  toFun k := LinearMap.funLeft ℂ ℂ fun σ ↦ k⁻¹ * σ
  map_one' := by ext; simp [LinearMap.funLeft_apply]
  map_mul' k k' := by
    refine LinearMap.ext fun f ↦ funext fun σ ↦ ?_
    simp [LinearMap.funLeft_apply, mul_assoc]

variable (G V) in
/-- The blocked tensor of the product state: the virtual space is `ℂ`, and `1` goes to
`⊗_v Σ_g |g⟩`. -/
def plus : ℂ →ₗ[ℂ] ((V → G) → ℂ) :=
  LinearMap.toSpanSingleton ℂ _ 1

theorem regularMatter_plus (k : V → G) (w : ℂ) : regularMatter k (plus G V w) = plus G V w := by
  funext σ
  simp [regularMatter, plus, LinearMap.funLeft_apply]

omit [Group G] in
theorem plus_injective [Nonempty G] : Function.Injective (plus G V) := by
  intro a b h
  simpa [plus] using congrFun h fun _ ↦ Classical.arbitrary G

/-- The gauge group `ℤ₂`. -/
abbrev Z2 := Multiplicative (ZMod 2)

/-- The region of one vertex, without links. -/
def vertexLattice : Lattice Unit Empty := ⟨Empty.elim, Empty.elim⟩

/-- **One vertex with three legs**, a region of a trivalent graph: rank `1`, invariant boundary
vectors of dimension `4`, not `G`-injective on the legs. This contradicts the claim of
arXiv:1412.5604v3, lines 1350–1352, for a region without its boundary edges (line 1341), the
trivalent graphs being those of its line 186. -/
theorem trivalentVertex :
    let B := gaugedRegionMap vertexLattice regularMatter (plus Z2 Unit) fun _ : Fin 3 ↦ ()
    let ρ : Representation ℂ Z2 ((Fin 3 → Z2) → ℂ) := boundaryRep (Fin 3) (trivial ℂ Z2 ℂ)
    Module.finrank ℂ (LinearMap.range B) = 1 ∧ Module.finrank ℂ ρ.invariants = 4 ∧
      ¬ IsGInjective ρ B := by
  have hΛ : ∀ x y : Unit, Nonempty (vertexLattice.Path x y) := fun x _ ↦ ⟨.nil x⟩
  have hU : ∀ (g : Z2) (w : ℂ), regularMatter (fun _ ↦ g) (plus Z2 Unit w) =
      plus Z2 Unit (trivial ℂ Z2 ℂ g w) := fun g w ↦ regularMatter_plus _ w
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_range_gaugedRegionMap hΛ hU plus_injective, Set.range_const]
    simp
  · rw [finrank_invariants_boundaryRep]
    simp
  · rw [isGInjective_gaugedRegionMap_iff hΛ hU plus_injective]
    exact fun h ↦ absurd (@h 0 1 rfl) (by decide)

/-- **One vertex with four legs**: the blocked tensor of the gauged `ℤ₂` product state has rank
`1`, the invariant boundary vectors have dimension `8`, and it is not `G`-injective on the legs. -/
theorem vertex :
    let B := gaugedRegionMap vertexLattice regularMatter (plus Z2 Unit) fun _ : Fin 4 ↦ ()
    let ρ : Representation ℂ Z2 ((Fin 4 → Z2) → ℂ) := boundaryRep (Fin 4) (trivial ℂ Z2 ℂ)
    Module.finrank ℂ (LinearMap.range B) = 1 ∧ Module.finrank ℂ ρ.invariants = 8 ∧
      ¬ IsGInjective ρ B := by
  have hΛ : ∀ x y : Unit, Nonempty (vertexLattice.Path x y) := fun x _ ↦ ⟨.nil x⟩
  have hU : ∀ (g : Z2) (w : ℂ), regularMatter (fun _ ↦ g) (plus Z2 Unit w) =
      plus Z2 Unit (trivial ℂ Z2 ℂ g w) := fun g w ↦ regularMatter_plus _ w
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_range_gaugedRegionMap hΛ hU plus_injective, Set.range_const]
    simp
  · rw [finrank_invariants_boundaryRep]
    simp
  · rw [isGInjective_gaugedRegionMap_iff hΛ hU plus_injective]
    exact fun h ↦ absurd (@h 0 1 rfl) (by decide)

/-- The four vertices and four links of a plaquette. -/
def plaquetteLattice : Lattice (Fin 4) (Fin 4) := ⟨id, (· + 1)⟩

theorem plaquetteLattice_path (x y : Fin 4) : Nonempty (plaquetteLattice.Path x y) := by
  have step : ∀ (n : ℕ) (x : Fin 4), Nonempty (plaquetteLattice.Path x (x + Fin.ofNat 4 n)) := by
    intro n
    induction n with
    | zero =>
      intro x
      rw [show x + Fin.ofNat 4 0 = x by simp]
      exact ⟨.nil x⟩
    | succ n ih =>
      intro x
      obtain ⟨p⟩ := ih (x + 1)
      have : x + 1 + Fin.ofNat 4 n = x + Fin.ofNat 4 (n + 1) := by
        ext; simp [Fin.val_add]; omega
      rw [← this]
      exact ⟨.forward (Λ := plaquetteLattice) x p⟩
  have h := step (y - x).val x
  simpa using h

/-- **A plaquette with two boundary legs at every vertex**: the blocked tensor of the gauged `ℤ₂`
product state has rank `8`, the invariant boundary vectors have dimension `128`, and it is not
`G`-injective on the legs. -/
theorem plaquette :
    let B := gaugedRegionMap plaquetteLattice regularMatter (plus Z2 (Fin 4))
      (Prod.fst : Fin 4 × Fin 2 → Fin 4)
    let ρ : Representation ℂ Z2 ((Fin 4 × Fin 2 → Z2) → ℂ) :=
      boundaryRep (Fin 4 × Fin 2) (trivial ℂ Z2 ℂ)
    Module.finrank ℂ (LinearMap.range B) = 8 ∧ Module.finrank ℂ ρ.invariants = 128 ∧
      ¬ IsGInjective ρ B := by
  have hU : ∀ (g : Z2) (w : ℂ), regularMatter (fun _ ↦ g) (plus Z2 (Fin 4) w) =
      plus Z2 (Fin 4) (trivial ℂ Z2 ℂ g w) := fun g w ↦ regularMatter_plus _ w
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_range_gaugedRegionMap plaquetteLattice_path hU plus_injective,
      Prod.fst_surjective.range_eq]
    simp [Set.ncard_univ]
  · rw [finrank_invariants_boundaryRep]
    simp
  · rw [isGInjective_gaugedRegionMap_iff plaquetteLattice_path hU plus_injective]
    exact fun h ↦ absurd (@h (0, 0) (0, 1) rfl) (by decide)

end GaugedCorner

end LGT
