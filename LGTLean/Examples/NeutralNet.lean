/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.BoxSector
import LGTLean.Examples.SiteProducts
import LGTLean.Reduction.LocalVacuumLimit
import LGTLean.Reduction.ProductVacuum.StringNetPart

/-!
# The net of the gauge-invariant operators that conserve the number of quarks

Let `Λ` be a lattice with quarks at the vertices, finite or infinite, and let the string of every
vertex pass through finitely many vertices. The even local operators form a net of local algebras
(`LGT.ProductVacuum.stringNet`). This file treats the operators in it that commute with

* the gauge transformations with values `g_v ≠ 1` at finitely many vertices, the products over the
  links of `L(g_x) R(g_y)` and over the vertices of the charge of `g_v`
  (`LGT.YangMills.MatterSites.siteGauge`),
* the number of quarks, relative to one configuration of every class of configurations that differ
  on finitely many sites, and
* the signs of the idle factors of the sites.

They form a net of commutants, `LGT.YangMills.MatterSites.neutralNet`, and generate a C*-algebra,
**the algebra of the gauge-invariant local observables without a net number of quarks**. The
energies of the sites are on-site for it (`LGT.YangMills.MatterSites.hasLocalParts_neutralNet`).

The statements hold for every lattice; nothing is assumed on the couplings.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

/-- A function of the configurations whose value an operator preserves. -/
theorem commute_mulOp_of_eq {X : Type*} {f : X → ℝ} {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (h : ∀ x y, A (ketL2 y) x ≠ 0 → f x = f y) (θ : ℝ → ℝ) (hθ : ∀ a, |θ a| ≤ 1) :
    Commute (mulOp (fun x ↦ θ (f x)) 1 (fun _ ↦ hθ _)) A := by
  classical
  refine ext_ketL2_apply fun x y ↦ ?_
  have h1 : mulOp (fun x ↦ θ (f x)) 1 (fun _ ↦ hθ _) (ketL2 y) = (θ (f y) : ℂ) • ketL2 y := by
    refine lp.ext (funext fun z ↦ ?_)
    rw [mulOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
    split_ifs with hz
    · rw [hz]
    · rw [mul_zero, mul_zero]
  change mulOp (fun x ↦ θ (f x)) 1 (fun _ ↦ hθ _) (A (ketL2 y)) x =
    A (mulOp (fun x ↦ θ (f x)) 1 (fun _ ↦ hθ _) (ketL2 y)) x
  rw [h1, mulOp_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h0 : A (ketL2 y) x = 0
  · rw [h0, mul_zero, mul_zero]
  · rw [h x y h0]

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem FermionFock

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ V E V' E' : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq V'] [DecidableEq E']
  {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E} {Λ' : Lattice V' E'} {o : κ}

local notation "𝐁" => b.tensorProduct (FermionFock.basis n)

local notation "𝐅" => gaugeFactor Λ fun _ : V ↦ FermionFock.matter D

/-! ### The symmetries -/

variable (b Λ) in
/-- **The product of the factors of the gauge transformation `g` over the sites of `Z`.** If the
factors at the other sites are `1` it is the gauge transformation. -/
def siteGauge (Z : Finset (E ⊕ V)) (g : V → G) :
    ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
  extendL2 (configBasisL2 (E ⊕ V) (κ × Finset n)) (siteProduct (𝐁) Z (𝐅 g))

/-- The number of the quarks at a site. -/
def siteQuarks : E ⊕ V → κ × Finset n → ℝ := Sum.elim (fun _ _ ↦ 0) fun _ a ↦ a.2.card

/-- The label of the idle factor of the site `c`: zero in the idle state. -/
def idleLabel (o : κ) (c : E ⊕ V) (x : E ⊕ V → κ × Finset n) : ℝ := by
  classical exact if idleValue o ∅ c x = 1 then 0 else 1

variable (E V κ n) in
/-- The functions of the configurations that the operators of the net conserve. -/
def conservedLabels (o : κ) : Set ((E ⊕ V → κ × Finset n) → ℝ) :=
  insert (tailEnergy siteQuarks) (Set.range (idleLabel o))

variable (b Λ) in
/-- **The symmetries**: the gauge transformations with finitely many factors, and the bounded
functions of the number of quarks and of the idle factors. -/
def neutralSymmetries (o : κ) :
    Set (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) :=
  {W | ∃ Z g, (∀ c ∉ Z, 𝐅 g c = 1) ∧ W = siteGauge b Λ Z g} ∪
    {W | ∃ f ∈ conservedLabels n κ V E o, ∃ (θ : ℝ → ℝ) (hθ : ∀ a, |θ a| ≤ 1),
      W = mulOp (fun x ↦ θ (f x)) 1 fun _ ↦ hθ _}

section Factors

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)

omit [DecidableEq V] [DecidableEq E] in
theorem gaugeFactor_inv_mul (g : V → G) (c : E ⊕ V) : 𝐅 g⁻¹ c * 𝐅 g c = 1 := by
  have h1 := gaugeFactor_mul (Λ := Λ) (matter := fun _ : V ↦ FermionFock.matter D) g⁻¹ g
  rw [inv_mul_cancel, gaugeFactor_one] at h1
  exact (congrFun h1 c).symm

omit [DecidableEq V] [DecidableEq E] in
theorem gaugeFactor_mul_inv (g : V → G) (c : E ⊕ V) : 𝐅 g c * 𝐅 g⁻¹ c = 1 := by
  have h1 := gaugeFactor_mul (Λ := Λ) (matter := fun _ : V ↦ FermionFock.matter D) g g⁻¹
  rw [mul_inv_cancel, gaugeFactor_one] at h1
  exact (congrFun h1 c).symm

include hl hr hU

theorem star_siteGauge (Z : Finset (E ⊕ V)) (g : V → G) :
    star (siteGauge b Λ Z g) = siteGauge b Λ Z g⁻¹ :=
  star_extendL2_siteProduct (isAdjoint_gaugeFactor hl hr
    (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary g) (gaugeFactor_inv_mul g) Z

omit hl hr hU in
theorem siteGauge_def (Z : Finset (E ⊕ V)) (g : V → G) : siteGauge b Λ Z g =
    extendL2 (configBasisL2 (E ⊕ V) (κ × Finset n)) (siteProduct (𝐁) Z (𝐅 g)) := rfl

/-- The symmetries are closed under the adjoint. -/
theorem star_mem_neutralSymmetries {W : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ]
    ConfigL2 (E ⊕ V) (κ × Finset n)} (hW : W ∈ neutralSymmetries b Λ o) :
    star W ∈ neutralSymmetries b Λ o := by
  rcases hW with ⟨Z, g, hg, rfl⟩ | ⟨f, hf, θ, hθ, rfl⟩
  · refine .inl ⟨Z, g⁻¹, fun c hc ↦ ?_, star_siteGauge hl hr hU Z g⟩
    have h1 := gaugeFactor_mul_inv (Λ := Λ) (D := D) g c
    rwa [hg c hc, one_mul] at h1
  · exact .inr ⟨f, hf, θ, hθ, (isSelfAdjoint_mulOp _ _ _).star_eq⟩

end Factors

/-! ### The net -/

variable {N : V → Finset V} (hN : ∀ v w, v ≠ w → (w ∈ N v ↔ v ∉ N w))

variable (b Λ) in
/-- **The net of the gauge-invariant even operators that conserve the number of quarks**, on a
finite or infinite lattice. -/
def neutralNet (o : κ) : LocalNet ℂ (E ⊕ V)
    (ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) :=
  (stringNet (isOddOrder_vertexStrings (E := E) (κ := κ) hN (fockSign V n) ∅)).invariantNet
    (neutralSymmetries b Λ o)

theorem isCommutantNet_neutralNet (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) : (neutralNet b Λ hN o).IsCommutantNet :=
  (isCommutantNet_stringNet _).invariantNet fun _ ↦ star_mem_neutralSymmetries hl hr hU

/-- **The operators of the net.** -/
theorem mem_neutralNet {Y : Finset (E ⊕ V)} {A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ]
    ConfigL2 (E ⊕ V) (κ × Finset n)} : A ∈ (neutralNet b Λ hN o).region Y ↔
      A ∈ stringRegion (vertexParity (E := E) (κ := κ) (fockSign V n) ∅) (vertexStrings E N) Y ∧
        (∀ Z g, (∀ c ∉ Z, 𝐅 g c = 1) → Commute (siteGauge b Λ Z g) A) ∧
          ∀ f ∈ conservedLabels n κ V E o, ∀ x y, A (ketL2 y) x ≠ 0 → f x = f y := by
  refine LocalNet.mem_invariantNet_region.trans (and_congr_right fun _ ↦ ⟨fun h ↦ ⟨?_, ?_⟩, ?_⟩)
  · exact fun Z g hg ↦ h _ (.inl ⟨Z, g, hg, rfl⟩)
  · exact fun f hf x y hxy ↦ eq_of_commute_mulOp
      (fun θ hθ ↦ h _ (.inr ⟨f, hf, θ, hθ, rfl⟩)) hxy
  · rintro ⟨h1, h2⟩ _ (⟨Z, g, hg, rfl⟩ | ⟨f, hf, θ, hθ, rfl⟩)
    · exact h1 Z g hg
    · exact commute_mulOp_of_eq (h2 f hf) θ hθ

/-- The sites on which an even operator on `Y` acts: those of `Y` and of their strings. -/
def actionSites (N : V → Finset V) (Y : Finset (E ⊕ V)) : Finset (E ⊕ V) :=
  Y.biUnion (vertexStrings E N) ∪ Y

theorem mem_configNet_of_mem_neutralNet {Y : Finset (E ⊕ V)} {A : ConfigL2 (E ⊕ V)
    (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)}
    (hA : A ∈ (neutralNet b Λ hN o).region Y) :
    A ∈ (configNet (E ⊕ V) (κ × Finset n)).region (actionSites N Y) :=
  stringRegion_le_configNet Y ((mem_neutralNet hN).1 hA).1

/-- **The bounded functions of the energies of the sites of a region** are in the net, if the gauge
transformations conserve these energies. -/
theorem mulOp_sum_mem_neutralNet {u : E ⊕ V → κ × Finset n → ℝ}
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hu : ∀ g c a a', (𝐁).repr (𝐅 g c ((𝐁) a)) a' ≠ 0 → u c a' = u c a) (Y : Finset (E ⊕ V))
    (θ : ℝ → ℝ) (hθ : ∀ a, |θ a| ≤ 1) :
    mulOp (fun k : E ⊕ V → κ × Finset n ↦ θ (∑ c ∈ Y, u c (k c))) 1 (fun _ ↦ hθ _) ∈
      (neutralNet b Λ hN o).region Y := by
  refine (mem_neutralNet hN).2 ⟨mulOp_sum_mem_stringRegion u Y θ hθ, fun Z g _ ↦ ?_,
    fun f _ x y hxy ↦ ?_⟩
  · refine (commute_mulOp_of_eq (f := fun k : E ⊕ V → κ × Finset n ↦ ∑ c ∈ Y, u c (k c))
      (fun x y hxy ↦ ?_) θ hθ).symm
    rw [siteGauge, extendL2_ketL2_apply (isL2Bounded_siteProduct
      (isAdjoint_gaugeFactor hl hr
    (MatterLattice.isFermionMatter_fock_lattice (V := V) hU).unitary g)
        (gaugeFactor_inv_mul g) Z)] at hxy
    exact Finset.sum_congr rfl fun c _ ↦ eq_of_siteProduct_ne_zero (f := u) (hu g) hxy c
  · have h1 : x = y := by
      classical
      rw [mulOp_apply, ketL2_apply] at hxy
      exact by_contra fun hne ↦ hxy (by rw [ite_eq_right hne, mul_zero])
    rw [h1]

/-- **The energies of the sites are on-site** for the net, if the gauge transformations conserve
them. -/
theorem hasLocalParts_neutralNet {u : E ⊕ V → κ × Finset n → ℝ}
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hu : ∀ g c a a', (𝐁).repr (𝐅 g c ((𝐁) a)) a' ≠ 0 → u c a' = u c a) :
    HasLocalParts (neutralNet b Λ hN o) (tailEnergy u) := fun Y ↦
  ⟨fun k ↦ ∑ c ∈ Y, u c (k c), fun k ↦ tailEnergy u k - ∑ c ∈ Y, u c (k c),
    fun _ ↦ (add_sub_cancel _ _).symm, mulOp_sum_mem_neutralNet hN hl hr hU hu Y,
    fun θ hθ _ hA ↦ commute_mulOp_tailEnergy_sub u Y θ hθ ((mem_neutralNet hN).1 hA).1⟩

end MatterSites

end YangMills

end LGT

end
