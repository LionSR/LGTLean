/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FundamentalUniqueness

/-!
# From the electric generators to the gauge action

An endomorphism commuting with all the left electric fields commutes with the
left representation. For an exponential group this follows by differentiating
the conjugated endomorphism along one-parameter subgroups. The algebraic space
of representative functions does not have to be completed. With the convention
of arXiv:1409.3085v2, line 112, this gives a useful separation of the isotypic
spaces of the link.
-/

open Matrix Finset ManyBody LGT.CompactGroup

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT.RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}

/-- Commutation with the infinitesimal left generators implies commutation with
left translations when the group is exponential. -/
theorem IsExponential.commute_leftHom (hD : IsExponential D) {P : Module.End ℂ (Space D)}
    (hP : ∀ X, Commute P (leftGen D X)) (g : G) : Commute P (leftHom D g) := by
  obtain ⟨T, γ, -, h, hg⟩ := hD g
  let X : lieAlgebra D := ⟨T, h.mem_lieAlgebra⟩
  let A := fun t ↦ leftHom D (γ t)
  let B := fun t ↦ leftHom D (γ t)⁻¹
  let E := Complex.I • leftGen D X
  have ha : IsFlowGenerator A E := h.isFlowGenerator_leftHom h.mem_lieAlgebra
  have hi : IsOneParameter D (-T) (fun t ↦ (γ t)⁻¹) :=
    ⟨by rw [h.map_zero, inv_one], fun t ↦ h.apply_inv t⟩
  have hb : IsFlowGenerator B (-E) := by
    have hu : IsFlowGenerator B (Complex.I • leftGen D (-X)) :=
      hi.isFlowGenerator_leftHom (-X).property
    rw [← leftGenₗ_apply, map_neg, smul_neg, leftGenₗ_apply] at hu
    exact hu
  have hcp : IsFlowGenerator (fun _ ↦ P) 0 := fun f ↦ by
    simpa using HasCurveDeriv.const (P f)
  have hc : ∀ t, Commute E (A t) := by
    intro t
    have he : Commute T (D (γ t)) := by
      rw [h.apply]
      open scoped Matrix.Norms.Operator in
        exact ((Commute.refl T).smul_right _).exp_right
    have ht : Ad D (γ t) X = X := by
      refine Subtype.ext ?_
      rw [coe_Ad]
      change D (γ t) * T * D (γ t)⁻¹ = T
      rw [← he.eq, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
    have hc' : Commute (leftGen D X) (A t) := by
      have hh := leftGen_Ad (γ t) X
      rw [ht] at hh
      exact hh
    exact hc'.smul_left _
  have hPA := hcp.mul ha fun _ ↦ Commute.zero_left _
  have hprod := hb.mul hPA fun t ↦
    (((hP X).symm.smul_left Complex.I).mul_right (hc t)).neg_left
  simp only [zero_add, neg_add_cancel] at hprod
  have hid : B 1 * (P * A 1) = P := by
    refine LinearMap.ext fun f ↦ ?_
    have he := hprod f
    simp only [LinearMap.zero_apply, map_zero] at he
    simpa only [B, A, h.map_zero, inv_one, map_one, mul_one, one_mul] using
      he.eq_of_deriv_eq_zero 1 0
  have hh := congrArg (fun Q ↦ leftHom D g * Q) hid
  simp only [A, B, hg, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] at hh
  exact hh

/-- Traceless matrix units suffice to test infinitesimal commutation. -/
theorem commute_tracelessUnits {P : Module.End ℂ (Space (specialUnitaryHom n))}
    (hP : ∀ i j, Commute P (leftGen _ (tracelessUnit i j))) (g : specialUnitaryGroup n ℂ) :
    Commute P (leftHom _ g) := by
  refine isExponential_specialUnitary.commute_leftHom (fun X ↦ ?_) g
  have h0 := (mem_lieAlgebra_specialUnitary X.val).mp X.property
  have hx : X = ∑ i, ∑ j, X.val i j • tracelessUnit i j := by
    refine Subtype.ext ?_
    let F := (lieAlgebra (specialUnitaryHom n)).toSubmodule.subtype
    change X.val = F (∑ i, ∑ j, X.val i j • tracelessUnit i j)
    simp only [map_sum, map_smul]
    have hu (i j : n) : F (tracelessUnit i j) =
        single i j 1 - (if i = j then (Fintype.card n : ℂ)⁻¹ else 0) • 1 := rfl
    simp only [hu, smul_sub, smul_single, smul_eq_mul, mul_one, smul_smul,
      sum_sub_distrib, mul_ite, mul_zero, ← sum_smul, sum_ite_eq, mem_univ, ↓reduceIte]
    have hz : ∑ i, X.val i i = 0 := h0
    rw [← Finset.sum_mul, hz, zero_mul, zero_smul, sub_zero]
    ext a b
    simp [Matrix.sum_apply, single_apply, ite_and]
  rw [← leftGenₗ_apply]
  conv_rhs => rw [hx, map_sum]
  refine Commute.sum_right _ _ _ fun i _ ↦ ?_
  rw [map_sum]
  refine Commute.sum_right _ _ _ fun j _ ↦ ?_
  rw [map_smul, leftGenₗ_apply]
  exact (hP i j).smul_right _

section Blocks

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {ι : Type*} {d : ι → Type*}
  [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)}

/-- The coordinates of a left translate, in one column of a Peter–Weyl block. -/
theorem IsIrrepBasis.repr_leftHom (hb : IsIrrepBasis R b) (g : G) (f : Space D)
    (J : ι) (a c : d J) :
    b.repr (leftHom D g f) ⟨J, a, c⟩ =
      ∑ u, R.rep J g a u * b.repr f ⟨J, u, c⟩ := by
  classical
  let ℓ := fun a' : d J ↦
    Finsupp.lapply ⟨J, a', c⟩ ∘ₗ b.repr.toLinearMap
  have he : ℓ a ∘ₗ leftHom D g = ∑ u, R.rep J g a u • ℓ u := by
    refine b.ext fun ⟨K, x, y⟩ ↦ ?_
    simp only [ℓ, LinearMap.comp_apply, hb.leftHom_apply, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.lapply_apply, LinearEquiv.coe_toLinearMap,
      smul_eq_mul, Module.Basis.repr_self]
    by_cases h : K = J
    · subst K
      by_cases hy : y = c
      · subst y
        simp [Finsupp.single_apply, eq_comm]
      · simp [Ne.symm hy]
    · simp [Ne.symm h]
  simpa only [ℓ, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Finsupp.lapply_apply, LinearEquiv.coe_toLinearMap, smul_eq_mul] using LinearMap.congr_fun he f

/-- A left-equivariant operator preserves each isotypic space even when a label
occurs with multiplicity. -/
theorem IsIrrepBasis.mem_of_commute_leftHom (hb : IsIrrepBasis R b)
    {P : Module.End ℂ (Space D)} (hP : ∀ g, Commute P (leftHom D g))
    {J : ι} {f : Space D} (hf : f ∈ isotypic b J) : P f ∈ isotypic b J := by
  classical
  suffices hh : isotypic b J ≤ (isotypic b J).comap P from hh hf
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨J', a, c⟩, h, rfl⟩
  obtain rfl : J' = J := h
  change P (b ⟨J', a, c⟩) ∈ isotypic b J'
  rw [mem_isotypic_iff]
  rintro ⟨K, x, y⟩ hxy
  change K = J'
  by_contra hK
  let S : Matrix (d K) (d J') ℂ := Matrix.of fun r s ↦ b.repr (P (b ⟨J', s, c⟩)) ⟨K, r, y⟩
  have hs : S = 0 := R.eq_zero_of_intertwine (J := J') (K := K) (Ne.symm hK) fun g ↦ by
    ext r s
    have hc := congrArg (fun v ↦ b.repr v ⟨K, r, y⟩)
      (LinearMap.congr_fun (hP g).eq (b ⟨J', s, c⟩))
    let ℓ : Space D →ₗ[ℂ] ℂ := Finsupp.lapply ⟨K, r, y⟩ ∘ₗ b.repr.toLinearMap
    change ℓ (P (leftHom D g (b ⟨J', s, c⟩))) =
      b.repr (leftHom D g (P (b ⟨J', s, c⟩))) ⟨K, r, y⟩ at hc
    rw [hb.repr_leftHom, hb.leftHom_apply, map_sum, map_sum] at hc
    simp only [map_smul, smul_eq_mul] at hc
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine hc.symm.trans (sum_congr rfl fun u _ ↦ mul_comm _ _)
  exact hxy (congrArg (fun F ↦ F x a) hs)

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- Blocks of distinct labels have zero intersection. -/
theorem disjoint_isotypic {J K : ι} (h : J ≠ K) : Disjoint (isotypic b J) (isotypic b K) := by
  refine Submodule.disjoint_def.mpr fun f hf hg ↦ b.repr.map_eq_zero_iff.mp ?_
  ext l
  by_contra hl
  have hl' : b.repr f l ≠ 0 := hl
  rw [isotypic, Module.Basis.mem_span_image] at hf hg
  have ha : l.1 = J := hf (Finsupp.mem_support_iff.mpr hl')
  have hb : l.1 = K := hg (Finsupp.mem_support_iff.mpr hl')
  exact h (ha.symm.trans hb)

end Blocks

end LGT.RepFunctions

end
