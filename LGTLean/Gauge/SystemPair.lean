/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.JordanWigner
import LGTLean.Gauge.SystemMap

/-!
# Pairs of gauge systems with the same links and matter

A gauge system `S` on a lattice `Λ` embeds the algebras of the links and of the matter sites into an
algebra `𝒜` of observables (`LGT.GaugeSystem`, `LGTLean/Gauge/System.lean`). A homomorphism
`φ : 𝒜 → ℬ` gives the system `S.map φ`, whose Wilson loops and hopping terms are the images of those
of `S`.

Let `S` and `S'` have the same links and the same matter, in the algebras `𝒜` and `ℬ`, and let `R`
be a subalgebra of `𝒜 × ℬ`. If `R` contains the pairs of the operators of every link and of every
vertex, it contains the pairs of the hopping terms, of the Wilson loops and of the gauge
transformations of the two systems. An example of `R` is the set of the pairs of operators that a
linear map between two spaces of states intertwines. The proof considers the gauge system
`pair S S'` in `R`, whose images under the two projections are `S` and `S'`.

## Main definitions

* `LGT.GaugeSystem.pair`.

## Main results

* `LGT.GaugeSystem.map_wilsonLoop`, `LGT.GaugeSystem.map_fermionHopping`.
* `LGT.GaugeSystem.wilsonLoop_mem_of_pair`, `LGT.GaugeSystem.fermionHopping_mem_of_pair`,
  `LGT.GaugeSystem.gauge_mem_of_pair`.
-/

open Matrix

noncomputable section

namespace LGT

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 ℬ : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] [Ring ℬ] [Algebra 𝕜 ℬ]

variable (S : GaugeSystem Λ D AL AM 𝒜) (φ : 𝒜 →ₐ[𝕜] ℬ)

/-- The Wilson loops of a transported system are the images of the original ones. -/
theorem map_wilsonLoop {x : V} (p : Λ.Path x x) : (S.map φ).wilsonLoop p = φ (S.wilsonLoop p) := by
  simp only [wilsonLoop, Matrix.trace, Matrix.diag_apply, map_sum, map_wilsonLine,
    AlgHom.mapMatrix_apply, Matrix.map_apply]

/-- The Jordan–Wigner strings of the image system are the images of the original ones. -/
theorem map_jwStringOn (τ : ∀ v, AM v) (s : Finset V) :
    (S.map φ).jwStringOn τ s = φ (S.jwStringOn τ s) :=
  (Finset.map_noncommProd s _ _ φ).symm

/-- The fermionic hopping terms of the image system are the images of the original ones. -/
theorem map_fermionHopping [LinearOrder V] [Fintype V] (τ : ∀ v, AM v) {x y : V}
    (p : Λ.Path x y) : (S.map φ).fermionHopping τ p = φ (S.fermionHopping τ p) := by
  simp only [fermionHopping, dotProduct, Matrix.mulVec, jwCreation, jwAnnihilation, jwString,
    map_sum, map_mul, map_wilsonLine, map_jwStringOn, AlgHom.mapMatrix_apply, Matrix.map_apply]
  rfl

/-! ### Pairs of gauge systems -/

section Pair

variable (S : GaugeSystem Λ D AL AM 𝒜) (S' : GaugeSystem Λ D AL AM ℬ) {R : Subalgebra 𝕜 (𝒜 × ℬ)}
  (hR₁ : ∀ e a, (S.linkEmb e a, S'.linkEmb e a) ∈ R)
  (hR₂ : ∀ v a, (S.matterEmb v a, S'.matterEmb v a) ∈ R)

/-- The gauge system of the pairs of operators in `R`. -/
def pair : GaugeSystem Λ D AL AM R where
  linkEmb e := ((S.linkEmb e).prod (S'.linkEmb e)).codRestrict R (hR₁ e)
  matterEmb v := ((S.matterEmb v).prod (S'.matterEmb v)).codRestrict R (hR₂ v)
  link := S.link
  matter := S.matter
  link_commute _ _ h a b := Subtype.ext (Prod.ext (S.link_commute h a b) (S'.link_commute h a b))
  matter_commute _ _ h a b :=
    Subtype.ext (Prod.ext (S.matter_commute h a b) (S'.matter_commute h a b))
  link_matter_commute e v a b :=
    Subtype.ext (Prod.ext (S.link_matter_commute e v a b) (S'.link_matter_commute e v a b))

theorem pair_map_fst : (pair S S' hR₁ hR₂).map ((AlgHom.fst 𝕜 𝒜 ℬ).comp R.val) = S := rfl

theorem pair_map_snd (hl : S'.link = S.link) (hm : S'.matter = S.matter) :
    (pair S S' hR₁ hR₂).map ((AlgHom.snd 𝕜 𝒜 ℬ).comp R.val) = S' := by
  obtain ⟨_, _, link, matter, _, _, _⟩ := S'
  subst hl hm
  rfl

variable {S S'} (hl : S'.link = S.link) (hm : S'.matter = S.matter)

include hR₁ hR₂ hl hm

/-- If `R` contains the pairs of the link and matter operators of two systems, it contains the pairs
of their Wilson loops. -/
theorem wilsonLoop_mem_of_pair {x : V} (p : Λ.Path x x) :
    (S.wilsonLoop p, S'.wilsonLoop p) ∈ R := by
  have h1 := map_wilsonLoop (pair S S' hR₁ hR₂) ((AlgHom.fst 𝕜 𝒜 ℬ).comp R.val) p
  have h2 := map_wilsonLoop (pair S S' hR₁ hR₂) ((AlgHom.snd 𝕜 𝒜 ℬ).comp R.val) p
  rw [pair_map_fst] at h1
  rw [pair_map_snd S S' hR₁ hR₂ hl hm] at h2
  rw [h1, h2]
  exact Subtype.property _

/-- If `R` contains the pairs of the link and matter operators of two systems, it contains the pairs
of their fermionic hopping terms along every path. -/
theorem fermionHopping_mem_of_pair [LinearOrder V] [Fintype V] (τ : ∀ v, AM v) {x y : V}
    (p : Λ.Path x y) :
    (S.fermionHopping τ p, S'.fermionHopping τ p) ∈ R := by
  have h1 := map_fermionHopping (pair S S' hR₁ hR₂) ((AlgHom.fst 𝕜 𝒜 ℬ).comp R.val) τ p
  have h2 := map_fermionHopping (pair S S' hR₁ hR₂) ((AlgHom.snd 𝕜 𝒜 ℬ).comp R.val) τ p
  rw [pair_map_fst] at h1
  rw [pair_map_snd S S' hR₁ hR₂ hl hm] at h2
  rw [h1, h2]
  exact Subtype.property _

/-- If `R` contains the pairs of the link and matter operators of two systems, it contains the pairs
of their gauge transformations. -/
theorem gauge_mem_of_pair [Fintype V] [Fintype E] (g : V → G) :
    ((S.gauge g : 𝒜), (S'.gauge g : ℬ)) ∈ R := by
  have h1 := coe_map_gauge (pair S S' hR₁ hR₂) ((AlgHom.fst 𝕜 𝒜 ℬ).comp R.val) g
  have h2 := coe_map_gauge (pair S S' hR₁ hR₂) ((AlgHom.snd 𝕜 𝒜 ℬ).comp R.val) g
  rw [pair_map_fst] at h1
  rw [pair_map_snd S S' hR₁ hR₂ hl hm] at h2
  rw [h1, h2]
  exact ((pair S S' hR₁ hR₂).gauge g : R).property

end Pair

end GaugeSystem

end LGT

end
