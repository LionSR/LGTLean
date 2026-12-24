/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.LinkSupport
import LGTLean.Rep.VertexRepresentation
import Mathlib.RepresentationTheory.Irreducible

/-!
# The excited links of a gauge-invariant sector have no loose end

Let the labels `ι` of the representations on the links contain a label `o` of the trivial
representation, and let no other `D_J` have a nonzero invariant vector or covector
(`LGT.IsTrivialLabel`); for irreducible representations this says that only `D_o` is trivial
(`LGT.IsTrivialLabel.of_isIrreducible`), one-dimensional representations included. In the sector of
a labelling `j : E → ι` the **excited links** are those with `j_e ≠ o` (`LGT.excitedLinks`).

At a vertex with exactly one excited link end the representation
`⊗_{e out} V^*_{j_e} ⊗ ⊗_{e in} V_{j_e}` is the representation of that link end alone, or its dual,
tensored with a trivial one, so it has no invariant tensor
(`LGT.intertwiners_eq_bot_of_linkDegree_eq_one`). Hence a sector that contains a nonzero
gauge-invariant coefficient array has excited links with **no vertex of degree one**
(`LGT.isLeafless_excitedLinks`), and, unless no link is excited, at least as many of them as the
girth of the lattice (`LGT.girth_le_card_excitedLinks`). A loop has both of its ends at one
vertex and may be excited alone.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1131–1137: "in order to respect
Gauss's law", the excited links of the strong-coupling states form flux lines. The statement for
representations, and the argument, are ours. The representation at a vertex is that of
arXiv:1409.3085v2, lines 356–370.

## Main definitions

* `LGT.IsTrivialLabel` — `o` labels the trivial representation, and no other representation of the
  family has invariant vectors or covectors.
* `LGT.excitedLinks` — the links of a labelling with a label other than `o`.
-/

open Matrix

noncomputable section

namespace LGT

variable {G : Type*} [Group G] {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
  [∀ J, DecidableEq (d J)]

/-! ### The trivial label -/

/-- **The label of the trivial representation** in a family `D_J`: `D_o` is trivial, and no
other `D_J` has a nonzero invariant vector or a nonzero invariant covector. -/
structure IsTrivialLabel (D : ∀ J, G →* Matrix (d J) (d J) ℂ) (o : ι) : Prop where
  /-- The representation labelled by `o` is trivial. -/
  trivial : ∀ g, D o g = 1
  /-- The other representations have no invariant vectors. -/
  invariants : ∀ J, J ≠ o → (mulVecRepresentation (D J)).invariants = ⊥
  /-- The contragredients of the other representations have no invariant vectors. -/
  invariants_dual : ∀ J, J ≠ o → (mulVecRepresentation (dualHom (D J))).invariants = ⊥

section Irreducible

variable {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}

/-- An irreducible representation fixes no nonzero vector unless it is trivial: the line of an
invariant vector is everything. -/
theorem invariants_eq_bot_of_isIrreducible (hD : (mulVecRepresentation D).IsIrreducible)
    (hne : ∃ g, D g ≠ 1) : (mulVecRepresentation D).invariants = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun w hw ↦ ?_
  let W : Subrepresentation (mulVecRepresentation D) :=
    { toSubmodule := (mulVecRepresentation D).invariants
      apply_mem_toSubmodule := fun g v hv ↦ by rwa [hv g] }
  rcases hD.eq_bot_or_eq_top W with h | h
  · have h' : W.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule h
    exact (Submodule.mem_bot ℂ).mp (h' ▸ hw)
  · obtain ⟨g, hg⟩ := hne
    refine absurd (Matrix.ext_of_mulVec_single fun i ↦ ?_) hg
    have h' : W.toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule h
    have hi : Pi.single i 1 ∈ W.toSubmodule := h' ▸ Submodule.mem_top
    rw [one_mulVec]
    exact hi g

/-- An irreducible representation fixes no nonzero covector unless it is trivial: the kernel of
an invariant covector `w` contains every `D(g) v - v` and is not everything, so it is zero. -/
theorem invariants_dualHom_eq_bot_of_isIrreducible
    (hD : (mulVecRepresentation D).IsIrreducible) (hne : ∃ g, D g ≠ 1) :
    (mulVecRepresentation (dualHom D)).invariants = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun w hw ↦ ?_
  have hw' : ∀ g v, w ⬝ᵥ D g *ᵥ v = w ⬝ᵥ v := fun g v ↦ by
    have h := hw g⁻¹
    rw [mulVecRepresentation_apply, dualHom_apply, inv_inv, mulVec_transpose] at h
    rw [dotProduct_mulVec, h]
  let W : Subrepresentation (mulVecRepresentation D) :=
    { toSubmodule := LinearMap.ker (dotProductBilin ℂ ℂ w)
      apply_mem_toSubmodule := fun g v hv ↦ (hw' g v).trans hv }
  rcases hD.eq_bot_or_eq_top W with h | h
  · obtain ⟨g, hg⟩ := hne
    refine absurd (Matrix.ext_of_mulVec_single fun i ↦ ?_) hg
    have h' : W.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule h
    have hi : D g *ᵥ Pi.single i 1 - Pi.single i 1 ∈ W.toSubmodule := by
      change w ⬝ᵥ (_ - _) = 0
      rw [dotProduct_sub, hw', sub_self]
    rw [h', Submodule.mem_bot, sub_eq_zero] at hi
    rw [hi, one_mulVec]
  · have h' : W.toSubmodule = ⊤ := congrArg Subrepresentation.toSubmodule h
    funext i
    have hi : Pi.single i 1 ∈ W.toSubmodule := h' ▸ Submodule.mem_top
    simpa using (show w ⬝ᵥ Pi.single i 1 = 0 from hi)

end Irreducible

/-- **A family of irreducible representations with one trivial member**: `o` is a trivial label
when every `D_J` is irreducible and only `D_o` is trivial. No unitarity or finiteness of the group
is needed, and nontrivial one-dimensional representations are allowed. -/
theorem IsTrivialLabel.of_isIrreducible {D : ∀ J, G →* Matrix (d J) (d J) ℂ} {o : ι}
    (ho : ∀ g, D o g = 1) (hirr : ∀ J, J ≠ o → (mulVecRepresentation (D J)).IsIrreducible)
    (hne : ∀ J, J ≠ o → ∃ g, D J g ≠ 1) : IsTrivialLabel D o where
  trivial := ho
  invariants J hJ := invariants_eq_bot_of_isIrreducible (hirr J hJ) (hne J hJ)
  invariants_dual J hJ := invariants_dualHom_eq_bot_of_isIrreducible (hirr J hJ) (hne J hJ)

/-! ### Excited links -/

variable {V E : Type*} [Fintype E]

/-- **The excited links** of a labelling `j`: those not labelled by the trivial representation
`o`. -/
def excitedLinks [DecidableEq ι] (o : ι) (j : E → ι) : Finset E :=
  Finset.univ.filter fun e ↦ j e ≠ o

@[simp]
theorem mem_excitedLinks [DecidableEq ι] {o : ι} {j : E → ι} {e : E} :
    e ∈ excitedLinks o j ↔ j e ≠ o := by
  simp [excitedLinks]

theorem excitedLinks_eq_empty_iff [DecidableEq ι] {o : ι} {j : E → ι} :
    excitedLinks o j = ∅ ↔ j = fun _ ↦ o := by
  simp [Finset.eq_empty_iff_forall_notMem, funext_iff]

variable [DecidableEq E] [DecidableEq V] (Λ : Lattice V E) {D : ∀ J, G →* Matrix (d J) (d J) ℂ}
  {o : ι}

/-- An excited link end that is the only one at its vertex leaves no invariant tensor. -/
theorem intertwiners_eq_bot_of_unique_leg (hD : IsTrivialLabel D o) {j : E → ι} {v : V}
    (x : Leg Λ v) (hx : j (legLink Λ x) ≠ o)
    (hx' : ∀ x' : Leg Λ v, x' ≠ x → j (legLink Λ x') = o) :
    intertwiners Λ D j v = ⊥ := by
  have hrep : ∀ x' : Leg Λ v, x' ≠ x → ∀ g, legRep Λ D j x' g = 1 := by
    have h1 : ∀ J, J = o → ∀ g, D J g = 1 := by rintro _ rfl; exact hD.trivial
    rintro (e | e) he g
    · change (D (j e.val) g⁻¹)ᵀ = 1
      rw [h1 (j e.val) (hx' _ he) g⁻¹, transpose_one]
    · exact h1 _ (hx' _ he) g
  have hbot : (mulVecRepresentation (legRep Λ D j x)).invariants = ⊥ := by
    rcases x with e | e
    · exact hD.invariants_dual _ hx
    · exact hD.invariants _ hx
  refine (Submodule.eq_bot_iff _).mpr fun T hT ↦ ?_
  -- `T` is invariant under independent transformations of the link ends
  have hT' : T ∈ (mulVecRepresentation (piKroneckerHom (legRep Λ D j))).invariants := fun k ↦ by
    rw [mulVecRepresentation_apply, piKroneckerHom_apply]
    have h : (fun x' ↦ legRep Λ D j x' (k x')) = fun x' ↦ legRep Λ D j x' (k x) := by
      funext x'
      by_cases h : x' = x
      · rw [h]
      · rw [hrep x' h, hrep x' h]
    rw [h]
    exact hT (k x)
  funext a
  have h := slice_mem_invariants hT' x a
  rw [hbot, Submodule.mem_bot] at h
  simpa using congrFun h (a x)

variable [DecidableEq ι]

/-- **There is no intertwiner at a vertex with exactly one excited link end**, for every group
and every family of representations with a trivial label. -/
theorem intertwiners_eq_bot_of_linkDegree_eq_one (hD : IsTrivialLabel D o) {j : E → ι} {v : V}
    (h : Λ.linkDegree (excitedLinks o j) v = 1) : intertwiners Λ D j v = ⊥ := by
  rw [Lattice.linkDegree, Nat.add_eq_one_iff] at h
  rcases h with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩ <;> rw [Finset.card_eq_zero] at h₀ <;>
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp h₁ <;>
    have hmem := Finset.ext_iff.mp he <;> have hempty := Finset.ext_iff.mp h₀ <;>
    simp only [Finset.mem_filter, mem_excitedLinks, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and'] at hmem hempty <;>
    obtain ⟨hj, hv⟩ := (hmem e).mpr rfl
  · refine intertwiners_eq_bot_of_unique_leg Λ hD (.inr ⟨e, hv⟩) hj ?_
    rintro (⟨e', he'⟩ | ⟨e', he'⟩) hne
    · exact not_not.mp (hempty e' he')
    · by_contra hj'
      exact hne (by simp [(hmem e').mp ⟨hj', he'⟩])
  · refine intertwiners_eq_bot_of_unique_leg Λ hD (.inl ⟨e, hv⟩) hj ?_
    rintro (⟨e', he'⟩ | ⟨e', he'⟩) hne
    · by_contra hj'
      exact hne (by simp [(hmem e').mp ⟨hj', he'⟩])
    · exact not_not.mp (hempty e' he')

/-- A labelling with intertwiners at every vertex has leafless excited links. -/
theorem isLeafless_excitedLinks_of_intertwiners_ne_bot (hD : IsTrivialLabel D o) {j : E → ι}
    (hj : ∀ v, intertwiners Λ D j v ≠ ⊥) : Λ.IsLeafless (· ∈ excitedLinks o j) :=
  Lattice.isLeafless_iff_linkDegree_ne_one.mpr fun v h ↦
    hj v (intertwiners_eq_bot_of_linkDegree_eq_one Λ hD h)

variable [Finite V]

omit [DecidableEq ι] in
/-- A sector has a nonzero gauge-invariant coefficient array exactly when there are nonzero
intertwiners at every vertex. -/
theorem invariants_sectorGauge_ne_bot_iff {j : E → ι} :
    (mulVecRepresentation (sectorGauge D Λ j)).invariants ≠ ⊥ ↔
      ∀ v, intertwiners Λ D j v ≠ ⊥ := by
  have := Fintype.ofFinite V
  simp only [ne_eq, ← Submodule.finrank_eq_zero (R := ℂ), finrank_invariants_sectorGauge,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, not_exists]

omit [DecidableEq V] in
/-- **The excited links of a gauge-invariant state have no loose end**: if the sector of the
labelling `j` contains a nonzero gauge-invariant coefficient array, no vertex has exactly one end
of an excited link. Source: arXiv:1503.02312v2, lines 1131–1137. -/
theorem isLeafless_excitedLinks (hD : IsTrivialLabel D o) {j : E → ι}
    (hj : (mulVecRepresentation (sectorGauge D Λ j)).invariants ≠ ⊥) :
    Λ.IsLeafless (· ∈ excitedLinks o j) := by
  classical
  exact isLeafless_excitedLinks_of_intertwiners_ne_bot Λ hD
    ((invariants_sectorGauge_ne_bot_iff Λ).mp hj)

omit [DecidableEq V] in
/-- **A gauge-invariant sector with an excited link has at least as many excited links as the
girth of the lattice.** -/
theorem girth_le_card_excitedLinks (hD : IsTrivialLabel D o) {j : E → ι}
    (hj : (mulVecRepresentation (sectorGauge D Λ j)).invariants ≠ ⊥) (hne : j ≠ fun _ ↦ o) :
    Λ.girth ≤ (excitedLinks o j).card := by
  classical
  exact (isLeafless_excitedLinks Λ hD hj).girth_le_card
    (Finset.ne_empty_iff_nonempty.mp fun h ↦ hne (excitedLinks_eq_empty_iff.mp h))

end LGT

end
