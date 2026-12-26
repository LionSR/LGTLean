/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ChargedVertex
import LGTLean.Models.YangMills.IrrepLinkBasis
import LGTLean.Models.YangMills.PlaquetteVariance
import LGTLean.Realization.CompactFourier

/-!
# The trivial and the fundamental representation in the representation basis

* `LGT.YangMills.isTrivialIrrep_of_eq_algebraMap`: the state of a link without flux has the trivial
  representation;
* `LGT.YangMills.exists_fundamental_irrep`: the defining representation of `SU(N)`, `N ≥ 2`, is
  irreducible, so every complete family contains it, and its electric energy is
  `C_F = (N² - 1) / (2 N)`.
-/

open Matrix ManyBody MeasureTheory Module LGT.CompactGroup

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {o : Σ J, d J × d J}

/-- **The state without flux has the trivial representation.** -/
theorem isTrivialIrrep_of_eq_algebraMap (hb : IsIrrepBasis R b)
    (ho : ∃ r, b o = algebraMap ℂ (Space D) r) : MatterSites.IsTrivialIrrep R o.1 := by
  obtain ⟨O, a, c⟩ := o
  obtain ⟨r, hr⟩ := ho
  have h1 : ∀ g, sqrtDim d O * star (R.rep O g a c) = r := fun g ↦ by
    rw [← hb.val_eq O a c g, hr]
    rfl
  have hs := R.sqrtDim_ne_zero O
  have h2 : ∀ g, R.rep O g a c = R.rep O 1 a c := fun g ↦
    star_injective (mul_left_cancel₀ hs ((h1 g).trans (h1 1).symm))
  have hac : a = c := by
    by_contra hne
    refine b.ne_zero ⟨O, a, c⟩ (ext fun g ↦ ?_)
    rw [hb.val_eq, h2, map_one, Matrix.one_apply_ne hne, star_zero, mul_zero]
    rfl
  subst hac
  exact MatterSites.isTrivialIrrep_of_apply_self (a := a) fun g ↦ by
    rw [h2, map_one, Matrix.one_apply_eq]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- The electric energy of a representation equivalent to the defining one. -/
theorem casimir_eq_of_equiv {κ : Type*} [Fintype κ] {T : κ → lieAlgebra D} {C : ℂ}
    (hC : ∑ e, (T e).val * (T e).val = C • 1) (hb : IsIrrepBasis R b) {A : ι}
    (φ : (mulVecRepresentation D).Equiv (mulVecRepresentation (R.rep A))) (a c : d A) :
    casimir T (b ⟨A, a, c⟩) = C • b ⟨A, a, c⟩ := by
  set w := φ.toLinearEquiv.symm (Pi.single a 1) with hw
  have h1 : b ⟨A, a, c⟩ = ∑ i, ∑ j,
      (sqrtDim d A * φ.toLinearEquiv (Pi.single i 1) c * w j) • coeffInv D i j := by
    refine ext fun g ↦ ?_
    have h2 : star (R.rep A g a c) = R.rep A g⁻¹ c a := by
      rw [← R.star_rep_inv A g⁻¹ a c, inv_inv]
      rfl
    have h3 : R.rep A g⁻¹ c a = φ.toLinearEquiv (D g⁻¹ *ᵥ w) c := by
      have h4 := LinearMap.congr_fun (φ.toIntertwiningMap.isIntertwining' g⁻¹) w
      change φ.toLinearEquiv (D g⁻¹ *ᵥ w) = R.rep A g⁻¹ *ᵥ φ.toLinearEquiv w at h4
      rw [h4, hw, LinearEquiv.apply_symm_apply, Matrix.mulVec_single_one]
      rfl
    have h5 : D g⁻¹ *ᵥ w = ∑ i, (D g⁻¹ *ᵥ w) i • Pi.single i 1 := by
      simpa using (pi_eq_sum_univ' (D g⁻¹ *ᵥ w))
    rw [hb.val_eq, h2, h3, h5, map_sum, Finset.sum_apply, Finset.mul_sum, RepFunctions.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, sum_smul_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeffInv_apply]
    ring
  rw [h1]
  simp only [map_sum, map_smul, casimir_coeffInv_of_eq_smul hC, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _

/-- **The defining representation of `SU(N)` is irreducible.** -/
theorem isIrreducible_specialUnitaryHom {N : ℕ} [NeZero N] :
    (mulVecRepresentation (specialUnitaryHom (Fin N))).IsIrreducible :=
  isIrreducible_of_forall_commute _ specialUnitaryHom_mem_unitaryGroup
    fun _ hX ↦ mem_range_scalar_of_commute_specialUnitary hX

/-- **The fundamental representation** in a complete family of irreducible representations of
`SU(N)`, and its electric energy. -/
theorem exists_fundamental_irrep {N : ℕ} [NeZero N]
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d)
    {b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))}
    (hb : IsIrrepBasis R b) {κ : Type*} [Fintype κ]
    [DecidableEq κ] {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T)
    {C : ι → ℝ} (hC : ∀ k, casimir T (b k) = (C k.1 : ℂ) • b k) :
    ∃ A, Nonempty ((mulVecRepresentation (specialUnitaryHom (Fin N))).Equiv
      (mulVecRepresentation (R.rep A))) ∧ C A = fundamentalCasimir (Fin N) := by
  obtain ⟨A, ⟨φ⟩⟩ := R.complete N _ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
    isIrreducible_specialUnitaryHom
  refine ⟨A, ⟨φ⟩, ?_⟩
  obtain ⟨a⟩ := nonempty_of_isIrreducible _ (R.irreducible A)
  have h1 := casimir_eq_of_equiv hT.sum_mul_self_eq_fundamentalCasimir hb φ a a
  rw [hC] at h1
  exact_mod_cast smul_left_injective ℂ (b.ne_zero ⟨A, a, a⟩) h1

end YangMills

end LGT

end
