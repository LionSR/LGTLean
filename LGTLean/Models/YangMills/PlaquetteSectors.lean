/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.LinkSectors
import LGTLean.Models.YangMills.TwoLegs
import LGTLean.Models.YangMills.VertexLabels

/-!
# The gauge-invariant states with flux on one plaquette

Let four links form a square, `v₀ → v₁ → v₂` and `v₀ → v₃ → v₂`, and let a labelling `j` of the
links by irreducible representations be trivial on all other links and nontrivial on these four. The
space of the invariant coefficients of the sector `j` has the dimension one if

`j(e₂) = j(e₁)`, `j(e₃) = j(e₄)` and `j(e₄)` is the complex conjugate of `j(e₁)`,

and zero otherwise (`LGT.YangMills.IsSquare.finrank_invariants_eq_one`,
`LGT.YangMills.IsSquare.labels_of_ne_bot`): flux in one representation runs around the square.
-/

open Matrix LGT.CompactGroup
open scoped Kronecker

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

/-- **Four links that form a square**, `v₀ → v₁ → v₂` and `v₀ → v₃ → v₂`. -/
structure IsSquare {V E : Type*} (Λ : Lattice V E) (e₁ e₂ e₃ e₄ : E) (v₀ v₁ v₂ v₃ : V) : Prop where
  src₁ : Λ.src e₁ = v₀
  dst₁ : Λ.dst e₁ = v₁
  src₂ : Λ.src e₂ = v₁
  dst₂ : Λ.dst e₂ = v₂
  src₃ : Λ.src e₃ = v₃
  dst₃ : Λ.dst e₃ = v₂
  src₄ : Λ.src e₄ = v₀
  dst₄ : Λ.dst e₄ = v₃
  ne₀₁ : v₀ ≠ v₁
  ne₀₂ : v₀ ≠ v₂
  ne₀₃ : v₀ ≠ v₃
  ne₁₂ : v₁ ≠ v₂
  ne₁₃ : v₁ ≠ v₃
  ne₂₃ : v₂ ≠ v₃

variable {G : Type*} [Group G] [TopologicalSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {V E : Type*} {Λ : Lattice V E} {j : E → ι} {O : ι}

variable (R) in
/-- `K` is the complex conjugate of `J`. -/
def IsConjugate (J K : ι) : Prop :=
  Nonempty ((mulVecRepresentation (conjRep (R.rep J))).Equiv (mulVecRepresentation (R.rep K)))

theorem nonempty_index (R : IrrepFamily G d) (J : ι) : Nonempty (d J) :=
  nonempty_of_isIrreducible _ (R.irreducible J)

/-- The conjugate of the conjugate is the representation. -/
theorem IsConjugate.symm {J K : ι} (h : IsConjugate R J K) : IsConjugate R K J := by
  have := nonempty_index R J
  have := nonempty_index R K
  have h1 := nonempty_equiv_conjRep (conjRep_mem_unitaryGroup (R.unitary J)) (R.unitary K)
    (isIrreducible_conjRep (R.unitary J) (R.irreducible J)) (R.irreducible K) h
  rw [conjRep_conjRep] at h1
  exact h1.map fun φ ↦ φ.symm

/-- The conjugate is unique. -/
theorem IsConjugate.unique {J K K' : ι} (h : IsConjugate R J K) (h' : IsConjugate R J K') :
    K = K' := by
  obtain ⟨φ⟩ := h
  obtain ⟨φ'⟩ := h'
  exact R.eq_of_equiv ⟨φ.symm.trans φ'⟩

/-- The representation of a leg: `R_J` at the source of a link and its conjugate at the end. -/
theorem legRep_inl (j : E → ι) {v : V} (e : {e // Λ.src e = v}) :
    legRep Λ (conjFamily R) j (.inl e) = R.rep (j e.val) := MonoidHom.ext fun g ↦ by
  ext a a'
  change star (R.rep (j e.val) g⁻¹ a' a) = R.rep (j e.val) g a a'
  exact R.star_rep_inv (j e.val) _ _ _

theorem legRep_inr (j : E → ι) {v : V} (e : {e // Λ.dst e = v}) :
    legRep Λ (conjFamily R) j (.inr e) = conjRep (R.rep (j e.val)) := rfl

theorem legRep_mem_unitary (j : E → ι) {v : V} (y : Leg Λ v) (h : G) :
    legRep Λ (conjFamily R) j y h ∈ unitaryGroup (d (j (legLink Λ y))) ℂ := by
  rcases y with e | e
  · rw [legRep_inl]; exact R.unitary _ h
  · rw [legRep_inr]; exact conjRep_mem_unitaryGroup (R.unitary _) h

theorem isIrreducible_legRep (j : E → ι) {v : V} (y : Leg Λ v) :
    (mulVecRepresentation (legRep Λ (conjFamily R) j y)).IsIrreducible := by
  rcases y with e | e
  · rw [legRep_inl]; exact R.irreducible _
  · rw [legRep_inr]; exact isIrreducible_conjRep (R.unitary _) (R.irreducible _)

variable (hO : IsTrivialIrrep R O)

include hO in
theorem legRep_eq_one {v : V} (y : Leg Λ v) (hy : j (legLink Λ y) = O) (h : G) :
    legRep Λ (conjFamily R) j y h = 1 := by
  have h1 : ∀ J, J = O → R.rep J h = 1 := by rintro _ rfl; exact hO.rep_eq h
  rcases y with e | e
  · rw [legRep_inl]; exact h1 _ hy
  · have h2 : ∀ J, J = O → conjRep (R.rep J) h = 1 := fun J hJ ↦ by
      ext a a'
      rw [conjRep_apply, h1 J hJ, Matrix.one_apply]
      split_ifs <;> simp
    exact h2 _ hy

include hO in
theorem subsingleton_leg {v : V} (y : Leg Λ v) (hy : j (legLink Λ y) = O) :
    Subsingleton (d (j (legLink Λ y))) := by
  rw [hy]; exact hO.subsingleton

variable [DecidableEq V] [Fintype E] [DecidableEq E]

include hO in
/-- A vertex without flux has one intertwiner. -/
theorem finrank_intertwiners_noFlux {v : V} (hv : ∀ y : Leg Λ v, j (legLink Λ y) = O) :
    Module.finrank ℂ (intertwiners Λ (conjFamily R) j v) = 1 := by
  have h1 := fun y : Leg Λ v ↦ subsingleton_leg hO y (hv y)
  have h2 := fun y : Leg Λ v ↦ nonempty_index R (j (legLink Λ y))
  let _ : ∀ y : Leg Λ v, Unique (d (j (legLink Λ y))) := fun y ↦
    @Unique.mk' _ (Classical.inhabited_of_nonempty (h2 y)) (h1 y)
  exact finrank_invariants_noLegs (ρ := legRep Λ (conjFamily R) j)
    fun y h ↦ legRep_eq_one hO y (hv y) h

open Classical in
include hO in
/-- **A vertex with two legs with flux** has one intertwiner, if one representation is the conjugate
of the other, and none otherwise. -/
theorem finrank_intertwiners_twoLegs {v : V} {y z : Leg Λ v} (hyz : y ≠ z)
    (hv : ∀ x : Leg Λ v, x ≠ y → x ≠ z → j (legLink Λ x) = O) :
    Module.finrank ℂ (intertwiners Λ (conjFamily R) j v) =
      if Nonempty ((mulVecRepresentation (conjRep (legRep Λ (conjFamily R) j z))).Equiv
        (mulVecRepresentation (legRep Λ (conjFamily R) j y))) then 1 else 0 := by
  have := fun y : Leg Λ v ↦ nonempty_index R (j (legLink Λ y))
  exact finrank_invariants_twoLegs (ρ := legRep Λ (conjFamily R) j) hyz
    (fun x hx hx' ↦ subsingleton_leg hO x (hv x hx hx'))
    (fun x hx hx' h ↦ legRep_eq_one hO x (hv x hx hx') h) (legRep_mem_unitary j y)
    (legRep_mem_unitary j z) (isIrreducible_legRep j y) (isIrreducible_legRep j z)

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Two conjugate representations are equivalent if and only if the representations are equal. -/
theorem nonempty_equiv_conjRep_iff {J K : ι} :
    Nonempty ((mulVecRepresentation (conjRep (R.rep J))).Equiv
      (mulVecRepresentation (conjRep (R.rep K)))) ↔ J = K := by
  have := nonempty_index R J
  have := nonempty_index R K
  constructor
  · intro h
    have h1 := nonempty_equiv_conjRep (conjRep_mem_unitaryGroup (R.unitary J))
      (conjRep_mem_unitaryGroup (R.unitary K))
      (isIrreducible_conjRep (R.unitary J) (R.irreducible J))
      (isIrreducible_conjRep (R.unitary K) (R.irreducible K)) h
    rw [conjRep_conjRep, conjRep_conjRep] at h1
    exact R.eq_of_equiv h1
  · rintro rfl
    exact ⟨.refl _⟩

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem nonempty_equiv_conjRep_conjRep_iff {J K : ι} :
    Nonempty ((mulVecRepresentation (conjRep (conjRep (R.rep J)))).Equiv
      (mulVecRepresentation (conjRep (R.rep K)))) ↔ IsConjugate R K J := by
  rw [conjRep_conjRep]
  exact ⟨fun h ↦ h.map fun φ ↦ φ.symm, fun h ↦ h.map fun φ ↦ φ.symm⟩

namespace IsSquare

variable {e₁ e₂ e₃ e₄ : E} {v₀ v₁ v₂ v₃ : V} (h : IsSquare Λ e₁ e₂ e₃ e₄ v₀ v₁ v₂ v₃)
  (hj : ∀ e, e ≠ e₁ → e ≠ e₂ → e ≠ e₃ → e ≠ e₄ → j e = O)

include h hj hO

open Classical in
/-- The first corner, where two links begin. -/
private theorem finrank₀ : Module.finrank ℂ (intertwiners Λ (conjFamily R) j v₀) =
    if IsConjugate R (j e₄) (j e₁) then 1 else 0 := by
  have h1 := finrank_intertwiners_twoLegs (Λ := Λ) hO (v := v₀) (y := .inl ⟨e₁, h.src₁⟩)
    (z := .inl ⟨e₄, h.src₄⟩) (j := j) (fun h0 ↦ ?_) ?_
  · rw [legRep_inl, legRep_inl] at h1
    exact h1
  · have h2 : e₁ = e₄ := congrArg Subtype.val (Sum.inl.inj h0)
    exact h.ne₁₃ (by rw [← h.dst₁, h2, h.dst₄])
  · rintro (⟨e, he⟩ | ⟨e, he⟩) hx hx'
    · refine hj e (fun h2 ↦ hx (by subst h2; rfl)) ?_ ?_ (fun h2 ↦ hx' (by subst h2; rfl))
      · rintro rfl; exact h.ne₀₁ (he.symm.trans h.src₂)
      · rintro rfl; exact h.ne₀₃ (he.symm.trans h.src₃)
    · refine hj e ?_ ?_ ?_ ?_ <;> rintro rfl
      · exact h.ne₀₁ (he.symm.trans h.dst₁)
      · exact h.ne₀₂ (he.symm.trans h.dst₂)
      · exact h.ne₀₂ (he.symm.trans h.dst₃)
      · exact h.ne₀₃ (he.symm.trans h.dst₄)

open Classical in
private theorem finrank₁ : Module.finrank ℂ (intertwiners Λ (conjFamily R) j v₁) =
    if j e₂ = j e₁ then 1 else 0 := by
  have h1 := finrank_intertwiners_twoLegs (Λ := Λ) hO (v := v₁) (y := .inr ⟨e₁, h.dst₁⟩)
    (z := .inl ⟨e₂, h.src₂⟩) (j := j) (fun h0 ↦ by cases h0) ?_
  · rw [legRep_inl, legRep_inr] at h1
    exact h1.trans (if_congr nonempty_equiv_conjRep_iff rfl rfl)
  · rintro (⟨e, he⟩ | ⟨e, he⟩) hx hx'
    · refine hj e ?_ (fun h2 ↦ hx' (by subst h2; rfl)) ?_ ?_
      · rintro rfl; exact h.ne₀₁ (h.src₁.symm.trans he)
      · rintro rfl; exact h.ne₁₃ (he.symm.trans h.src₃)
      · rintro rfl; exact h.ne₀₁ (h.src₄.symm.trans he)
    · refine hj e (fun h2 ↦ hx (by subst h2; rfl)) ?_ ?_ ?_ <;> rintro rfl
      · exact h.ne₁₂ (he.symm.trans h.dst₂)
      · exact h.ne₁₂ (he.symm.trans h.dst₃)
      · exact h.ne₁₃ (he.symm.trans h.dst₄)

open Classical in
private theorem finrank₂ : Module.finrank ℂ (intertwiners Λ (conjFamily R) j v₂) =
    if IsConjugate R (j e₂) (j e₃) then 1 else 0 := by
  have h1 := finrank_intertwiners_twoLegs (Λ := Λ) hO (v := v₂) (y := .inr ⟨e₂, h.dst₂⟩)
    (z := .inr ⟨e₃, h.dst₃⟩) (j := j) (fun h0 ↦ ?_) ?_
  · exact h1.trans (if_congr nonempty_equiv_conjRep_conjRep_iff rfl rfl)
  · have h2 : e₂ = e₃ := congrArg Subtype.val (Sum.inr.inj h0)
    exact h.ne₁₃ (by rw [← h.src₂, h2, h.src₃])
  · rintro (⟨e, he⟩ | ⟨e, he⟩) hx hx'
    · refine hj e ?_ ?_ ?_ ?_ <;> rintro rfl
      · exact h.ne₀₂ (h.src₁.symm.trans he)
      · exact h.ne₁₂ (h.src₂.symm.trans he)
      · exact h.ne₂₃ (he.symm.trans h.src₃)
      · exact h.ne₀₂ (h.src₄.symm.trans he)
    · refine hj e ?_ (fun h2 ↦ hx (by subst h2; rfl)) (fun h2 ↦ hx' (by subst h2; rfl)) ?_ <;>
        rintro rfl
      · exact h.ne₁₂ (h.dst₁.symm.trans he)
      · exact h.ne₂₃ (he.symm.trans h.dst₄)

open Classical in
private theorem finrank₃ : Module.finrank ℂ (intertwiners Λ (conjFamily R) j v₃) =
    if j e₃ = j e₄ then 1 else 0 := by
  have h1 := finrank_intertwiners_twoLegs (Λ := Λ) hO (v := v₃) (y := .inr ⟨e₄, h.dst₄⟩)
    (z := .inl ⟨e₃, h.src₃⟩) (j := j) (fun h0 ↦ by cases h0) ?_
  · rw [legRep_inl, legRep_inr] at h1
    exact h1.trans (if_congr nonempty_equiv_conjRep_iff rfl rfl)
  · rintro (⟨e, he⟩ | ⟨e, he⟩) hx hx'
    · refine hj e ?_ ?_ (fun h2 ↦ hx' (by subst h2; rfl)) ?_ <;> rintro rfl
      · exact h.ne₀₃ (h.src₁.symm.trans he)
      · exact h.ne₁₃ (h.src₂.symm.trans he)
      · exact h.ne₀₃ (h.src₄.symm.trans he)
    · refine hj e ?_ ?_ ?_ (fun h2 ↦ hx (by subst h2; rfl)) <;> rintro rfl
      · exact h.ne₁₃ (h.dst₁.symm.trans he)
      · exact h.ne₂₃ (h.dst₂.symm.trans he)
      · exact h.ne₂₃ (h.dst₃.symm.trans he)

/-- **The labels of an invariant state with flux on a square**: flux in one representation runs
around it. -/
theorem labels_of_ne_bot [Finite V]
    (hne : (mulVecRepresentation (sectorGauge (conjFamily R) Λ j)).invariants ≠ ⊥) :
    IsConjugate R (j e₁) (j e₄) ∧ j e₂ = j e₁ ∧ j e₃ = j e₄ := by
  classical
  have h1 := fun v ↦ Submodule.finrank_eq_zero (R := ℂ).not.2
    ((invariants_sectorGauge_ne_bot_iff Λ).1 hne v)
  refine ⟨IsConjugate.symm (by_contra fun h0 ↦ h1 v₀ ?_), by_contra fun h0 ↦ h1 v₁ ?_,
    by_contra fun h0 ↦ h1 v₃ ?_⟩
  · rw [h.finrank₀ hO hj, ite_eq_right h0]
  · rw [h.finrank₁ hO hj, ite_eq_right h0]
  · rw [h.finrank₃ hO hj, ite_eq_right h0]

/-- **There is one invariant state** with flux in a given representation around a square. -/
theorem finrank_invariants_eq_one [Fintype V] (h1 : IsConjugate R (j e₁) (j e₄))
    (h2 : j e₂ = j e₁) (h3 : j e₃ = j e₄) :
    Module.finrank ℂ (mulVecRepresentation (sectorGauge (conjFamily R) Λ j)).invariants = 1 := by
  classical
  rw [finrank_invariants_sectorGauge]
  refine Finset.prod_eq_one fun v _ ↦ ?_
  by_cases hv₀ : v = v₀
  · rw [hv₀, h.finrank₀ hO hj, ite_eq_left h1.symm]
  by_cases hv₁ : v = v₁
  · rw [hv₁, h.finrank₁ hO hj, ite_eq_left h2]
  by_cases hv₂ : v = v₂
  · rw [hv₂, h.finrank₂ hO hj, ite_eq_left (by rw [h2, h3]; exact h1)]
  by_cases hv₃ : v = v₃
  · rw [hv₃, h.finrank₃ hO hj, ite_eq_left h3]
  refine finrank_intertwiners_noFlux hO ?_
  rintro (⟨e, he⟩ | ⟨e, he⟩)
  · refine hj e ?_ ?_ ?_ ?_ <;> rintro rfl
    · exact hv₀ (he.symm.trans h.src₁)
    · exact hv₁ (he.symm.trans h.src₂)
    · exact hv₃ (he.symm.trans h.src₃)
    · exact hv₀ (he.symm.trans h.src₄)
  · refine hj e ?_ ?_ ?_ ?_ <;> rintro rfl
    · exact hv₁ (he.symm.trans h.dst₁)
    · exact hv₂ (he.symm.trans h.dst₂)
    · exact hv₂ (he.symm.trans h.dst₃)
    · exact hv₃ (he.symm.trans h.dst₄)

end IsSquare

end YangMills

end LGT

end
