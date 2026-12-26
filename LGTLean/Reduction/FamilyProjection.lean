/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FixedProjection
import LGTLean.Reduction.EdgeDressing
import LGTLean.Reduction.SiteProductSymmetry

/-!
# The projections onto the functions that a family of local symmetries fixes

Let `𝒜_w` be sets of products of unitary operators of single sites, with members of different sets
commuting (`LGT.LocalCutoff.IsUnitaryProductFamily`). For every `w` let `P_w` be the projection onto
the functions that all members of `𝒜_w` fix (`LGT.LocalCutoff.familyProjection`). It is an operator
on the sites of `𝒜_w`, the `P_w` commute with each other and with the terms of the Hamiltonian, and
they do not change the energies of the sites. No mean over a group is used.
-/

open Finset ManyBody
open scoped InnerProductSpace lp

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

namespace LocalCutoff

variable {𝔼 κ M W P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [AddCommGroup M] [Module ℂ M]
  {B : Module.Basis κ ℂ M} [Fintype W]

/-- The bounded operators of a set of a family. -/
def familyOperators (𝒜 : W → Set (Module.End ℂ ((𝔼 → κ) →₀ ℂ) × (𝔼 → Module.End ℂ M))) (w : W) :
    Set (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :=
  (fun a ↦ extendL2 (configBasisL2 𝔼 κ) a.1) '' 𝒜 w

/-- **The projection onto the functions fixed by one set of a family.** -/
def familyProjection (𝒜 : W → Set (Module.End ℂ ((𝔼 → κ) →₀ ℂ) × (𝔼 → Module.End ℂ M)))
    (w : W) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  fixedProjection (familyOperators 𝒜 w)

omit [Fintype 𝔼] [DecidableEq 𝔼] [Fintype W] in
theorem isStarProjection_familyProjection
    (𝒜 : W → Set (Module.End ℂ ((𝔼 → κ) →₀ ℂ) × (𝔼 → Module.End ℂ M))) (w : W) :
    IsStarProjection (familyProjection 𝒜 w) :=
  isStarProjection_fixedProjection _

omit [Fintype 𝔼] [DecidableEq 𝔼] [Fintype W] in
/-- A function is fixed by all projections if and only if the family fixes it. -/
theorem familyProjection_apply_eq_self_iff
    {𝒜 : W → Set (Module.End ℂ ((𝔼 → κ) →₀ ℂ) × (𝔼 → Module.End ℂ M))} {w : W}
    {ψ : ConfigL2 𝔼 κ} :
    familyProjection 𝒜 w ψ = ψ ↔ ∀ a ∈ 𝒜 w, extendL2 (configBasisL2 𝔼 κ) a.1 ψ = ψ :=
  fixedProjection_apply_eq_self_iff.trans Set.forall_mem_image

namespace IsUnitaryProductFamily

variable {D : PlanarBounds} {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ}
  {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {f : κ → ℕ} {u : 𝔼 → κ → ℝ}
  {𝒜 : W → Set (Module.End ℂ ((𝔼 → κ) →₀ ℂ) × (𝔼 → Module.End ℂ M))} {Sg : W → Finset 𝔼}
  (h : IsUnitaryProductFamily B D pos T f u 𝒜 Sg)

include h

theorem isL2Bounded {w : W} {a : Module.End ℂ ((𝔼 → κ) →₀ ℂ) × (𝔼 → Module.End ℂ M)}
    (ha : a ∈ 𝒜 w) : IsL2Bounded (configBasisL2 𝔼 κ) a.1 1 := by
  obtain ⟨a', ha', h1⟩ := h.adjoint w a ha
  exact (h.product w a ha).isL2Bounded (h.product w a' ha') (fun s ↦ (h1 s).1) fun s ↦ (h1 s).2.1

theorem star_mem_familyOperators (w : W) :
    ∀ U ∈ familyOperators 𝒜 w, star U ∈ familyOperators 𝒜 w := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨a', ha', h1⟩ := h.adjoint w a ha
  exact ⟨a', ha', (((h.product w a ha).isAdjoint (h.product w a' ha')
    fun s ↦ (h1 s).1).star_extendL2 (h.isL2Bounded ha) (h.isL2Bounded ha')).symm⟩

/-- The operators of a set act on its sites. -/
theorem familyOperators_mem (w : W) :
    ∀ U ∈ familyOperators 𝒜 w, U ∈ (configNet 𝔼 κ).region (Sg w) := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨a', ha', h1⟩ := h.adjoint w a ha
  exact ((h.product w a ha).isProductSum zero_le_one (h.isL2Bounded ha) (fun s ↦
    isL2Bounded_of_mem_isometrySubmonoid ((h1 s).1.mem_isometrySubmonoid (h1 s).2.1))
      (h.eq_one w a ha)).2.mem_region

/-- An operator that commutes with a set commutes with its projection. -/
theorem commute_familyProjection {w : W} {X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hX : ∀ U ∈ familyOperators 𝒜 w, Commute X U) : Commute (familyProjection 𝒜 w) X :=
  (commute_fixedProjection (h.star_mem_familyOperators w) hX).symm

/-- **The projection acts on the sites of its symmetries.** -/
theorem familyProjection_mem (w : W) :
    familyProjection 𝒜 w ∈ (configNet 𝔼 κ).region (Sg w) :=
  Subalgebra.mem_centralizer_iff ℂ |>.2 fun X hX ↦
    (h.commute_familyProjection fun U hU ↦
      (Subalgebra.mem_centralizer_iff ℂ).1 (h.familyOperators_mem w U hU) X hX).eq.symm

/-- The projections commute with the terms of the Hamiltonian. -/
theorem commute_familyProjection_term (w : W) (p : P) :
    Commute (familyProjection 𝒜 w) (T p) :=
  h.commute_familyProjection (by
    rintro _ ⟨a, ha, rfl⟩
    exact (h.commute_term w a ha p).symm)

/-- The projections commute with each other. -/
theorem commute_familyProjection_familyProjection (w w' : W) :
    Commute (familyProjection 𝒜 w) (familyProjection 𝒜 w') := by
  by_cases hw : w = w'
  · rw [hw]
  refine commute_fixedProjection_fixedProjection (h.star_mem_familyOperators w)
    (h.star_mem_familyOperators w') ?_
  rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
  exact commute_extendL2 (h.isL2Bounded ha) (h.isL2Bounded ha') (h.commute w w' hw a ha a' ha')

/-- The operators of a set do not change the energies of the sites. -/
theorem familyOperators_conserve {w : W} {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hU : U ∈ familyOperators 𝒜 w) (s : 𝔼) (x y : 𝔼 → κ) (hxy : u s (x s) ≠ u s (y s)) :
    U (ketL2 y) x = 0 := by
  obtain ⟨a, ha, rfl⟩ := hU
  dsimp only
  rw [← toL2_configBasisL2, extendL2_toL2 (h.isL2Bounded ha), toL2_apply, h.product w a ha]
  refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
  by_contra h0
  exact hxy (h.eq_of_ne_zero w a ha s _ _ h0).2

/-- **The projections do not change the energies of the sites.** -/
theorem familyProjection_conserve (w : W) {x y : 𝔼 → κ}
    (hxy : familyProjection 𝒜 w (ketL2 y) x ≠ 0) (s : 𝔼) : u s (x s) = u s (y s) :=
  fixedProjection_conserve (h.star_mem_familyOperators w) (w := fun x : 𝔼 → κ ↦ u s (x s))
    (fun _ hU x y ↦ h.familyOperators_conserve hU s x y) hxy

end IsUnitaryProductFamily

end LocalCutoff

end LGT

end
