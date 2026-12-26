/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GaugeThermal
import LGTLean.Net.FixedProjection

/-!
# The projections onto the gauge-invariant states as products of local projections

The physical states of a gauge theory with matter are the functions fixed by the gauge
transformations at every vertex and by the signs of the idle factors. For every vertex and every
site let `P_i` be the projection onto the functions fixed by the symmetries at this place
(`LGT.YangMills.MatterSites.localProjection`). It is an operator on the vertex and its links, or on
the site; the `P_i` commute; a function is physical if and only if all `P_i` fix it. An operator
that commutes with the symmetries commutes with the `P_i`, and the `P_i` do not change the energies
of the sites.

No mean over the gauge group is used, and no topology of the group.
-/

open Finset ManyBody Matrix
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace ManyBody

/-- The projection onto the fixed vectors does not change a function of the basis states that the
operators do not change. -/
theorem fixedProjection_conserve {Z : Type*} {𝒰 : Set (ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ))}
    (h𝒰 : ∀ U ∈ 𝒰, star U ∈ 𝒰) {w : Z → ℝ}
    (hw : ∀ U ∈ 𝒰, ∀ x y, w x ≠ w y → U (ketL2 y) x = 0) {x y : Z}
    (h : fixedProjection 𝒰 (ketL2 y) x ≠ 0) : w x = w y := by
  classical
  by_contra hne
  set g : Z → ℝ := fun x ↦ if w x = w y then 1 else 0 with hg
  have hgC : ∀ x, |g x| ≤ 1 := fun x ↦ by
    simp only [hg]
    split_ifs <;> simp
  set O := LGT.FluxTail.mulOp g 1 hgC with hO
  have hOk : ∀ a, O (ketL2 a) = (g a : ℂ) • ketL2 a := fun a ↦ by
    ext x
    rw [hO, LGT.FluxTail.mulOp_apply, lp.coeFn_smul, Pi.smul_apply, ketL2_apply, smul_eq_mul]
    by_cases hx : x = a <;> simp [hx]
  have hcomm : ∀ U ∈ 𝒰, Commute O U := fun U hU ↦ by
    refine ext_ketL2 fun a ↦ ?_
    ext x
    change O (U (ketL2 a)) x = U (O (ketL2 a)) x
    rw [hOk, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hO, LGT.FluxTail.mulOp_apply]
    by_cases hxa : w x = w a
    · simp only [hg, hxa]
    · rw [hw U hU x a hxa, mul_zero, mul_zero]
  have h1 := congrArg (fun X : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ) ↦ X (ketL2 y) x)
    (commute_fixedProjection h𝒰 hcomm).eq
  change O (fixedProjection 𝒰 (ketL2 y)) x = fixedProjection 𝒰 (O (ketL2 y)) x at h1
  rw [hOk, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hO, LGT.FluxTail.mulOp_apply] at h1
  simp only [hg, ite_eq_right hne, ite_eq_left (rfl : w y = w y), Complex.ofReal_zero, zero_mul,
    Complex.ofReal_one, one_mul] at h1
  exact h h1.symm

end ManyBody

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

variable (b bm Λ matter) in
/-- **The symmetries at one place**: the gauge transformations at a vertex, or the sign of the idle
factor of a site. -/
def localSymmetries (o : κ) (μ₀ : m) :
    V ⊕ (E ⊕ V) → Set (ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)) :=
  Sum.elim (fun v ↦ Set.range fun g ↦ gaugeL2 b bm Λ matter (Pi.mulSingle v g))
    fun s ↦ {extendL2 𝐁 (idleSign b bm o μ₀ s)}

variable (b bm Λ matter) in
/-- **The projection onto the functions fixed by the symmetries at one place.** -/
def localProjection (o : κ) (μ₀ : m) (i : V ⊕ (E ⊕ V)) :
    ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  fixedProjection (localSymmetries b bm Λ matter o μ₀ i)

theorem mem_physicalSymmetries_iff {o : κ} {μ₀ : m}
    {U : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)} :
    U ∈ physicalSymmetries b bm Λ matter o μ₀ ↔ ∃ i, U ∈ localSymmetries b bm Λ matter o μ₀ i := by
  constructor
  · rintro (⟨v, g, rfl⟩ | ⟨s, rfl⟩)
    exacts [⟨.inl v, g, rfl⟩, ⟨.inr s, rfl⟩]
  · rintro ⟨v | s, h⟩
    · obtain ⟨g, rfl⟩ := h
      exact .inl ⟨v, g, rfl⟩
    · exact .inr ⟨s, h⟩

theorem isStarProjection_localProjection (o : κ) (μ₀ : m) (i : V ⊕ (E ⊕ V)) :
    IsStarProjection (localProjection b bm Λ matter o μ₀ i) :=
  isStarProjection_fixedProjection _

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))

include hl hr hM

theorem star_mem_localSymmetries (o : κ) (μ₀ : m) (i : V ⊕ (E ⊕ V)) :
    ∀ U ∈ localSymmetries b bm Λ matter o μ₀ i, star U ∈ localSymmetries b bm Λ matter o μ₀ i := by
  rcases i with v | s
  · rintro _ ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    simp only
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_gaugeL2 hl hr hM, ← Pi.mulSingle_inv]
  · rintro _ rfl
    exact (isAdjoint_idleSign o μ₀ s).1.star_extendL2 (isL2Bounded_idleSign o μ₀ s)
      (isL2Bounded_idleSign o μ₀ s)

/-- A function is physical if and only if all local projections fix it. -/
theorem mem_physicalSubspace_iff_localProjection (o : κ) (μ₀ : m)
    {ψ : ConfigL2 (E ⊕ V) (κ × m)} :
    ψ ∈ physicalSubspace b bm Λ matter o μ₀ ↔ ∀ i, localProjection b bm Λ matter o μ₀ i ψ = ψ := by
  rw [mem_physicalSubspace_iff_symmetries hl hr hM]
  constructor
  · exact fun h i ↦ fixedProjection_apply_eq_self_iff.2 fun U hU ↦
      h U (mem_physicalSymmetries_iff.2 ⟨i, hU⟩)
  · intro h U hU
    obtain ⟨i, hi⟩ := mem_physicalSymmetries_iff.1 hU
    exact fixedProjection_apply_eq_self_iff.1 (h i) U hi

/-- An operator that commutes with the symmetries commutes with the local projections. -/
theorem commute_localProjection {o : κ} {μ₀ : m} (i : V ⊕ (E ⊕ V))
    {X : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
    (hX : ∀ U ∈ localSymmetries b bm Λ matter o μ₀ i, Commute X U) :
    Commute (localProjection b bm Λ matter o μ₀ i) X :=
  (commute_fixedProjection (star_mem_localSymmetries hl hr hM o μ₀ i) hX).symm

/-- **A local projection acts on the sites of its symmetries.** -/
theorem localProjection_mem (o : κ) (μ₀ : m) (i : V ⊕ (E ⊕ V)) :
    localProjection b bm Λ matter o μ₀ i ∈
      (configNet (E ⊕ V) (κ × m)).region (symmetrySites Λ i) := by
  have h1 : ∀ U ∈ localSymmetries b bm Λ matter o μ₀ i,
      U ∈ (configNet (E ⊕ V) (κ × m)).region (symmetrySites Λ i) := by
    rcases i with v | s
    · rintro _ ⟨g, rfl⟩
      exact vertexGaugeL2_mem hl hr hM v g
    · rintro _ rfl
      exact extendL2_siteAction_mem _ (isL2Bounded_idleSign o μ₀ s)
  refine Subalgebra.mem_centralizer_iff ℂ |>.2 fun X hX ↦ ?_
  exact (commute_localProjection hl hr hM i fun U hU ↦
    (Subalgebra.mem_centralizer_iff ℂ).1 (h1 U hU) X hX).eq.symm

omit hl hr hM in
/-- The symmetries at different places commute. -/
theorem commute_gaugeL2_idleSign (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hM : ∀ v, IsUnitaryMatter bm (matter v)) (o : κ) (μ₀ : m) (g : V → G) (s : E ⊕ V) :
    Commute (gaugeL2 b bm Λ matter g) (extendL2 𝐁 (idleSign b bm o μ₀ s)) := by
  obtain ⟨h1, h2⟩ := commute_idleSign (V := V) (E := E) (b := b) (bm := bm) o μ₀ s
  have h5 := gauge_mem_submonoid (Λ := Λ) (matter := matter)
    (Submonoid.centralizer {idleSign b bm o μ₀ s})
    (fun e g h ↦ Submonoid.mem_centralizer_iff.2 (by rintro _ rfl; exact (h1 e _).eq))
    (fun v g ↦ Submonoid.mem_centralizer_iff.2 (by rintro _ rfl; exact (h2 v _).eq)) g
  exact commute_extendL2 (isL2Bounded_gauge hl hr hM g) (isL2Bounded_idleSign o μ₀ s)
    (Submonoid.mem_centralizer_iff.1 h5 _ rfl).symm

theorem commute_localProjection_localProjection (o : κ) (μ₀ : m) (i i' : V ⊕ (E ⊕ V)) :
    Commute (localProjection b bm Λ matter o μ₀ i) (localProjection b bm Λ matter o μ₀ i') := by
  by_cases hii : i = i'
  · rw [hii]
  refine commute_fixedProjection_fixedProjection (star_mem_localSymmetries hl hr hM o μ₀ i)
    (star_mem_localSymmetries hl hr hM o μ₀ i') ?_
  rcases i with v | s <;> rcases i' with v' | s'
  · rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩
    exact commute_vertexGaugeL2 hl hr hM (fun h ↦ hii (by rw [h])) g g'
  · rintro _ ⟨g, rfl⟩ _ rfl
    exact commute_gaugeL2_idleSign hl hr hM o μ₀ _ s'
  · rintro _ rfl _ ⟨g, rfl⟩
    exact (commute_gaugeL2_idleSign hl hr hM o μ₀ _ s).symm
  · rintro _ rfl _ rfl
    refine ext_ketL2 fun y ↦ ?_
    ext x
    change extendL2 𝐁 _ (extendL2 𝐁 _ (ketL2 y)) x = extendL2 𝐁 _ (extendL2 𝐁 _ (ketL2 y)) x
    simp only [extendL2_idleSign_apply]
    ring

/-- **The local projections do not change the energies of the sites**, if the gauge transformations
do not. -/
theorem localProjection_conserve (o : κ) (μ₀ : m) {u : E ⊕ V → κ × m → ℝ}
    (hu : ∀ g s x y, gaugeMatrices b bm Λ matter g s x y ≠ 0 → u s x = u s y) (i : V ⊕ (E ⊕ V))
    {x y : E ⊕ V → κ × m} (h : localProjection b bm Λ matter o μ₀ i (ketL2 y) x ≠ 0)
    (s : E ⊕ V) : u s (x s) = u s (y s) :=
  fixedProjection_conserve (star_mem_localSymmetries hl hr hM o μ₀ i)
    (w := fun x : E ⊕ V → κ × m ↦ u s (x s))
    (fun U hU x y hxy ↦ physicalSymmetries_conserve hl hr hM o μ₀ hu U
      (mem_physicalSymmetries_iff.2 ⟨i, hU⟩) x y s hxy) h

end MatterSites

end YangMills

end LGT

end
