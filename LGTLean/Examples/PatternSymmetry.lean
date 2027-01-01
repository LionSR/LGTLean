/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ChargeConjugation
import LGTLean.Models.YangMills.PatternEnergy

/-!
# The gauge transformations as symmetries of the energies of the two patterns

The energies `LGT.YangMills.MatterSites.patternEnergy` of massless staggered quarks at strong
coupling are preserved by the gauge transformations and by the signs of the idle factors
(`LGT.YangMills.MatterSites.isEnergySymmetry_gaugeL2`,
`LGT.YangMills.MatterSites.isEnergySymmetry_idleOp`), if the electric energies of a link are
functions of its state that commute with the left and right translations, such as the quadratic
Casimir operator or any function of the representation. So the local operators may be required to
commute with these symmetries and with a charge conjugation
(`LGT.YangMills.MatterSites.energySymmetries`), and then they preserve the gauge-invariant states
(`LGT.YangMills.MatterSites.apply_mem_physicalSubspace`).
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {o : κ} {u : Bool → E → κ → ℝ}
  (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × Finset n)

local notation "𝐔" => gaugeL2 b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D

variable (b Λ) in
/-- The sign of the idle factor of the site `s`, as a bounded operator. -/
def idleOp (o : κ) (s : E ⊕ V) :
    ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
  extendL2 𝐁 (idleSign b (FermionFock.basis n) o ∅ s)

/-- An operator that commutes with a diagonal operator preserves its eigenvalue. -/
private theorem eq_of_gaugeL2_ne_zero (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {Q : Module.End ℂ ((E ⊕ V → κ × Finset n) →₀ ℂ)}
    {q : (E ⊕ V → κ × Finset n) → ℂ} (hQ : ∀ x, Q (𝐁 x) = q x • 𝐁 x)
    (h1 : ∀ e g h, Commute Q (linkAlg V b (FermionFock.basis n) e (leftHom D g * rightHom D h)))
    (h2 : ∀ v g, Commute Q (matterAlg E b (FermionFock.basis n) v
      ((FermionFock.matter D).charge g).val)) (g : V → G) {x y : E ⊕ V → κ × Finset n}
    (hxy : 𝐔 g (ketL2 y) x ≠ 0) : q x = q y := by
  have h3 : ((siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D).gauge g).val ∈
      Submonoid.centralizer {Q} :=
    gauge_mem_submonoid _ (fun e g h ↦ Submonoid.mem_centralizer_iff.2
      (by rintro _ rfl; exact (h1 e g h).eq)) (fun v g ↦ Submonoid.mem_centralizer_iff.2
        (by rintro _ rfl; exact (h2 v g).eq)) g
  set A := ((siteSystem b (FermionFock.basis n) Λ fun _ : V ↦ FermionFock.matter D).gauge g).val
    with hAdef
  have h4 : Q * A = (1 : ℂ) • (A * Q) := by
    rw [one_smul]
    exact Submonoid.mem_centralizer_iff.1 h3 _ rfl
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary
  have h5 : (𝐁).repr (A (𝐁 y)) x ≠ 0 := by
    rw [repr_eq_extendL2_ketL2 (isL2Bounded_gauge hl hr hM g)]
    exact hxy
  exact (elementsIn_of_diagonal hQ h4 x y h5).trans (one_mul _)

include hl hr hU in
/-- The gauge transformations do not change the numbers of fermions. -/
theorem card_eq_of_gaugeL2_ne_zero (g : V → G) {x y : E ⊕ V → κ × Finset n}
    (hxy : 𝐔 g (ketL2 y) x ≠ 0) (v : V) : (x (.inr v)).2.card = (y (.inr v)).2.card := by
  have h1 : ∀ k, matterAlg E b (FermionFock.basis n) v (FermionFock.totalNumber n) (𝐁 k) =
      ((k (.inr v)).2.card : ℂ) • 𝐁 k := fun k ↦ by
    refine (isFactorAction_siteAction (b.tensorProduct (FermionFock.basis n))
      (Sum.inr v)).apply_of_eigen (A := (FermionFock.totalNumber n).lTensor _)
      (a := fun x ↦ (x.2.card : ℂ)) (fun x ↦ ?_) k
    rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul, FermionFock.totalNumber_basis,
      TensorProduct.tmul_smul]
  have h2 := eq_of_gaugeL2_ne_zero hl hr hU h1
    (fun e g h ↦ (commute_linkAlg_matterAlg _ _ e v _ _).symm) (fun v' g ↦ ?_) g hxy
  · exact_mod_cast h2
  · by_cases hv : v = v'
    · subst hv
      exact (FermionFock.commute_totalNumber_secondQ (D g)).map
        (matterAlg E b (FermionFock.basis n) v)
    · exact commute_matterAlg _ _ hv _ _

include hl hr hU in
/-- **The gauge transformations are symmetries of the energies.** -/
theorem isEnergySymmetry_gaugeL2
    (hu : ∀ f e g, Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (leftHom D g) ∧
      Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (rightHom D g)) (g : V → G) :
    IsEnergySymmetry o u (𝐔 g) := by
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary
  have hone : 𝐔 1 = 1 := by
    rw [gaugeL2, map_one, Units.val_one]
    exact extendL2_eq_of_toL2 (T := 1) .one fun _ ↦ rfl
  have hstar : star (𝐔 g) = 𝐔 g⁻¹ := adjoint_gaugeL2 hl hr hM g
  refine
    { mem_unitary := Unitary.mem_iff.2 ⟨?_, ?_⟩
      electric := fun x y hxy f e ↦ ?_
      card_eq_or := fun x y hxy ↦ .inl fun v ↦ ?_
      idle := fun x y hxy s ↦ idleValue_eq_of_gaugeL2_ne_zero hl hr hM o ∅ g hxy s }
  · rw [hstar, ← gaugeL2_mul hl hr hM, inv_mul_cancel, hone]
  · rw [hstar, ← gaugeL2_mul hl hr hM, mul_inv_cancel, hone]
  · have h1 : ∀ k, linkAlg V b (FermionFock.basis n) e (diagonalEnd b fun k ↦ (u f e k : ℂ)) (𝐁 k) =
        (u f e (k (.inl e)).1 : ℂ) • 𝐁 k := fun k ↦ by
      refine (isFactorAction_siteAction (b.tensorProduct (FermionFock.basis n))
        (Sum.inl e)).apply_of_eigen (A := (diagonalEnd b fun k ↦ (u f e k : ℂ)).rTensor _)
        (a := fun x ↦ (u f e x.1 : ℂ)) (fun x ↦ ?_) k
      rw [Module.Basis.tensorProduct_apply, LinearMap.rTensor_tmul, diagonalEnd_basis,
        TensorProduct.smul_tmul']
    have h2 := eq_of_gaugeL2_ne_zero hl hr hU h1 (fun e' g h ↦ ?_)
      (fun v g ↦ commute_linkAlg_matterAlg _ _ e v _ _) g hxy
    · exact_mod_cast h2
    · by_cases he : e = e'
      · subst he
        exact ((hu f e g).1.mul_right (hu f e h).2).map (linkAlg V b (FermionFock.basis n) e)
      · exact commute_linkAlg _ _ he _ _
  · exact card_eq_of_gaugeL2_ne_zero hl hr hU g hxy v

omit [Fintype V] [Fintype E] in
/-- The sign of an idle factor on a configuration. -/
theorem idleOp_ketL2 (s : E ⊕ V) (y : E ⊕ V → κ × Finset n) :
    idleOp b o s (ketL2 y) = idleValue o ∅ s y • ketL2 y := by
  obtain ⟨h1, h2⟩ := isAdjoint_idleSign (b := b) (bm := FermionFock.basis n) (V := V) (E := E) o ∅ s
  have h3 := isL2Bounded_of_mem_isometrySubmonoid (h1.mem_isometrySubmonoid h2)
  rw [idleOp, ← toL2_configBasisL2, extendL2_toL2 h3, idleSign_basis, map_smul]

omit [Fintype V] [Fintype E] in
/-- **The signs of the idle factors are symmetries of the energies.** -/
theorem isEnergySymmetry_idleOp (s : E ⊕ V) :
    IsEnergySymmetry o u (idleOp (n := n) b o s) := by
  have hel {x y : E ⊕ V → κ × Finset n} (hxy : idleOp b o s (ketL2 y) x ≠ 0) : x = y := by
    by_contra h0
    refine hxy ?_
    rw [idleOp_ketL2]
    change _ * ketL2 y x = 0
    rw [ketL2_apply, ite_eq_right h0, mul_zero]
  have hsq : idleOp (n := n) b o s * idleOp b o s = 1 := ext_ketL2 fun y ↦ by
    change idleOp b o s (idleOp b o s (ketL2 y)) = ketL2 y
    rw [idleOp_ketL2, map_smul, idleOp_ketL2, smul_smul]
    rcases idleValue_cases o ∅ s y with h | h <;> rw [h] <;> simp
  have hstar : star (idleOp (n := n) b o s) = idleOp b o s := ext_ketL2_apply fun x y ↦ by
    rw [star_ketL2_apply, idleOp_ketL2, idleOp_ketL2]
    change star (_ * ketL2 x y) = _ * ketL2 y x
    rw [ketL2_apply, ketL2_apply]
    by_cases h0 : x = y
    · subst h0
      rcases idleValue_cases o ∅ s x with h | h <;> rw [h] <;> simp
    · rw [ite_eq_right h0, ite_eq_right (Ne.symm h0), mul_zero, mul_zero, star_zero]
  exact
    { mem_unitary := Unitary.mem_iff.2 ⟨by rw [hstar, hsq], by rw [hstar, hsq]⟩
      electric := fun x y hxy _ _ ↦ by rw [hel hxy]
      card_eq_or := fun x y hxy ↦ .inl fun _ ↦ by rw [hel hxy]
      idle := fun x y hxy _ ↦ by rw [hel hxy] }

variable (b Λ) in
/-- **The symmetries that the local operators commute with**: a charge conjugation `C`, the gauge
transformations and the signs of the idle factors. -/
def energySymmetries (o : κ)
    (C : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) :
    Set (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) :=
  insert C (Set.range (𝐔) ∪ Set.range (idleOp b o))

include hl hr hU in
/-- They are symmetries of the energies. -/
theorem isEnergySymmetry_of_mem
    (hu : ∀ f e g, Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (leftHom D g) ∧
      Commute (diagonalEnd b fun k ↦ (u f e k : ℂ)) (rightHom D g))
    {C : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hC : IsConjugationOp o u C) : ∀ U ∈ energySymmetries b Λ o C, IsEnergySymmetry o u U := by
  rintro _ (rfl | ⟨g, rfl⟩ | ⟨s, rfl⟩)
  exacts [hC.toIsEnergySymmetry, isEnergySymmetry_gaugeL2 hl hr hU hu g, isEnergySymmetry_idleOp s]

include hl hr hU in
/-- **The operators that commute with these symmetries preserve the physical states.** -/
theorem apply_mem_physicalSubspace
    {C A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hA : ∀ U ∈ energySymmetries b Λ o C, Commute U A)
    {ψ : ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hψ : ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅) :
    A ψ ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D) o ∅ := by
  have hM := (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary
  rw [mem_physicalSubspace_iff hl hr hM] at hψ ⊢
  intro w a ha
  have h1 : Commute (extendL2 𝐁 a.1) A := by
    rcases w with v | s
    · obtain ⟨g, rfl⟩ := ha
      exact hA _ (.inr (.inl ⟨Pi.mulSingle v g, rfl⟩))
    · obtain rfl := ha
      exact hA _ (.inr (.inr ⟨s, rfl⟩))
  have h2 := DFunLike.congr_fun h1.eq ψ
  change extendL2 𝐁 a.1 (A ψ) = A (extendL2 𝐁 a.1 ψ) at h2
  rw [h2, hψ w a ha]

end MatterSites

end YangMills

end LGT

end
