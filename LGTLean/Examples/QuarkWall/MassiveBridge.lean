/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PatternTerms
import LGTLean.Models.YangMills.BrokenString
import LGTLean.Models.YangMills.SiteBridge
import LGTLean.Reduction.GroundStateGap
import LGTLean.Reduction.SiteVacuumEnergy

/-!
# The Hamiltonian of massive fermions in the two models

`LGTLean/Models/YangMills/SiteBridge.lean` maps the tensor product of the matter and the links to
the functions of the configurations of the sites. Here the gauge transformations, the plaquettes and
the hopping terms are transferred to the square-summable functions
(`LGT.YangMills.MatterSites.gaugeL2_modelL2`,
`LGT.YangMills.MatterSites.fermionCoupling_modelL2`), and the Hamiltonian of fermions with masses
of either sign has the same energies in the two models
(`LGT.YangMills.MatterSites.energyForm_modelL2_massive`). A lower bound of the energies in the
tensor product is one in the other model
(`LGT.YangMills.MatterSites.isFormBound_of_modelL2`).
-/

open Matrix ManyBody LGT.FluxTail LGT.LocalCutoff
open scoped TensorProduct InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem Schwinger

section Terms

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {o : κ} {μ₀ : m}
  {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm}
  {q : V → m → ℂ} {f : κ → ℕ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}

/-- **The gauge transformations correspond**, for the square-summable functions. -/
theorem gaugeL2_modelL2 (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hM : ∀ v, IsUnitaryMatter bm (matter v)) (g : V → G)
    (x : (⨂[ℂ] _ : V, Mm) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    gaugeL2 b bm Λ matter g (modelL2 b bm o μ₀ x) =
      modelL2 b bm o μ₀ (((system Λ matter).gauge g).val x) := by
  rw [modelL2, LinearMap.comp_apply, LinearMap.comp_apply, modelMap_gauge b bm o μ₀ Λ matter]
  exact extendL2_toL2 (isL2Bounded_gauge hl hr hM g) _

variable (Λ matter τ plaq β t) in
/-- The plaquettes and the hopping terms in the tensor product. -/
def tensorCoupling (r : V ↪ ℕ) :
    P ⊕ E → Module.End ℂ ((⨂[ℂ] _ : V, Mm) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  letI := rankOrder r
  Sum.elim (fun p ↦ β p • (system Λ matter).wilsonLoop (plaq p).2 +
      star (β p) • (system Λ matter).wilsonLoop (plaq p).2.reverse)
    fun e ↦ t e • (system Λ matter).fermionHopping τ (.forward e (.nil _)) +
      star (t e) • (system Λ matter).fermionHopping τ (.backward e (.nil _))

/-- **The plaquettes and the hopping terms correspond.** -/
theorem fermionCoupling_modelL2 (hF : IsFermionMatter bm matter τ q)
    (hU : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ) (p : P ⊕ E)
    (x : (⨂[ℂ] _ : V, Mm) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    fermionCoupling b bm Λ matter τ r plaq β t p (modelL2 b bm o μ₀ x) =
      modelL2 b bm o μ₀ (tensorCoupling Λ matter τ plaq β t r p x) := by
  rw [modelL2, LinearMap.comp_apply, LinearMap.comp_apply]
  refine (extendL2_toL2 (hF.isL2Bounded_smul_add hU r _ p) _).trans (congrArg _ ?_)
  rcases p with p | e
  · simp only [tensorCoupling, Sum.elim_inl, LinearMap.add_apply, LinearMap.smul_apply, map_add,
      map_smul, modelMap_wilsonLoop]
    rfl
  · simp only [tensorCoupling, Sum.elim_inr, LinearMap.add_apply, LinearMap.smul_apply, map_add,
      map_smul, modelMap_fermionHopping]
    rfl

/-- **A lower bound of the energy of the vectors of the tensor product** is one for all
square-summable functions with the idle factors in their idle states and a finite energy. -/
theorem isFormBound_of_modelL2 {d : (E ⊕ V → κ × m) → ℝ}
    {A : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ}
    (h : ∀ x : (⨂[ℂ] _ : V, Mm) ⊗[ℂ] (⨂[ℂ] _ : E, Space D),
      E₀ * ‖modelL2 b bm o μ₀ x‖ ^ 2 ≤ energyForm d A (modelL2 b bm o μ₀ x)) :
    SiteVacuum.IsFormBound {y | ∀ k, y k ≠ 0 → k ∈ Set.range (modelConfig (V := V) (E := E) o μ₀)}
      d A E₀ := fun y hy hyd ↦ by
  classical
  have h1 : ∀ F : Finset (E ⊕ V → κ × m), ∃ x : (⨂[ℂ] _ : V, Mm) ⊗[ℂ] (⨂[ℂ] _ : E, Space D),
      modelL2 b bm o μ₀ x = cut (F : Set (E ⊕ V → κ × m)) y := fun F ↦ by
    let B := productBasis (fun _ : V ↦ bm) fun _ : E ↦ b
    let G := F.preimage (modelConfig o μ₀) (modelConfig_injective o μ₀).injOn
    refine ⟨B.repr.symm (Finsupp.onFinset G (fun q ↦ if q ∈ G then y (modelConfig o μ₀ q) else 0)
      fun q hq ↦ by by_contra h; exact hq (ite_eq_right h)), lp.ext (funext fun k ↦ ?_)⟩
    by_cases hk : k ∈ Set.range (modelConfig (V := V) (E := E) o μ₀)
    · obtain ⟨q, rfl⟩ := hk
      rw [modelL2_apply_modelConfig, LinearEquiv.apply_symm_apply, Finsupp.onFinset_apply]
      by_cases hq : modelConfig o μ₀ q ∈ F
      · rw [ite_eq_left (Finset.mem_preimage.2 hq), cut_apply_of_mem (by simpa using hq)]
      · rw [ite_eq_right fun h ↦ hq (Finset.mem_preimage.1 h),
          cut_apply_of_notMem (by simpa using hq)]
    · rw [modelL2_apply_of_notMem b bm o μ₀ _ hk]
      by_cases hkF : k ∈ F
      · rw [cut_apply_of_mem (by simpa using hkF)]
        exact (by_contra fun h0 ↦ hk (hy k fun h2 ↦ h0 h2.symm))
      · rw [cut_apply_of_notMem (by simpa using hkF)]
  have h2 : Filter.Tendsto (fun F : Finset (E ⊕ V → κ × m) ↦
      energyForm d A (cut (F : Set (E ⊕ V → κ × m)) y)) Filter.atTop (nhds (energyForm d A y)) :=
    tendsto_energy_cut hyd
  refine le_of_tendsto_of_tendsto' (((tendsto_cut y).norm.pow 2).const_mul E₀) h2 fun F ↦ ?_
  obtain ⟨x, hx⟩ := h1 F
  rw [← hx]
  exact h x

end Terms

section Massive

open FermionFock

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  {b : Module.Basis κ ℂ (Space D)} {o : κ} {Λ : Lattice V E} {f : κ → ℕ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D} {ev : κ → ℝ} {a : E → ℝ} {m : V → ℝ}

/-- The Hamiltonian of the tensor product as the energies of the links and vertices and the
plaquettes and hopping terms. -/
theorem massiveHamiltonian_eq_add (hT : IsColourBasis T) (hdet : ∀ g, (D g).det = 1) (r : V ↪ ℕ) :
    letI := rankOrder r
    massiveHamiltonian hT β plaq t a m =
      (∑ e, (system Λ fun _ : V ↦ FermionFock.matter D).linkEmb e ((a e : ℂ) • casimir T) +
        ∑ v, (system Λ fun _ : V ↦ FermionFock.matter D).matterEmb v ((m v : ℂ) • oneBody 1)) +
          ∑ i, tensorCoupling Λ (fun _ ↦ FermionFock.matter D) (fun _ ↦ parity) plaq β t r i := by
  let _ := rankOrder r
  have hm : (fun v ↦ massiveMatter D (m v)) = fun _ : V ↦ FermionFock.matter D :=
    funext fun v ↦ massiveMatter_eq_matter D hdet (m v)
  rw [massiveHamiltonian, KogutSusskind.fermionicHamiltonian_eq, ← hm]
  simp only [massiveCouplings, tensorCoupling, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    PureFlux.withReverse, Finset.sum_add_distrib]
  rw [← add_assoc]
  rfl

/-- **The energies of the two models agree.** -/
theorem energyForm_modelL2_massive (hT : IsColourBasis T) (hdet : ∀ g, (D g).det = 1)
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (r : V ↪ ℕ)
    (x : (⨂[ℂ] _ : V, Fock n) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    letI := rankOrder r
    energyForm (MatterLattice.latticeEnergy ev a fun v ν ↦ m v * ν.card)
        (∑ i, quarkTerm b Λ plaq β t r i) (modelL2 b (basis n) o ∅ x) =
      (basisInner (productBasis (fun _ : V ↦ basis n) fun _ : E ↦ b) x
        (massiveHamiltonian hT β plaq t a m x)).re := by
  let _ := rankOrder r
  rw [massiveHamiltonian_eq_add hT hdet r]
  refine energyForm_modelL2 b (basis n) o ∅ (fun q ↦ ?_) (fun x ↦ ?_) x
  · exact sum_linkEmb_add_sum_matterEmb_apply Λ (fun _ ↦ gaugeLink D)
      (fun _ : V ↦ FermionFock.matter D) (fun _ : V ↦ basis n) (fun _ : E ↦ b)
      (a := fun e k ↦ a e * ev k) (c := fun v ν ↦ m v * ν.card)
      (fun e k ↦ by rw [LinearMap.smul_apply, hev, smul_smul, Complex.ofReal_mul])
      (fun v ν ↦ by
        have h1 : totalNumber n = oneBody 1 := by
          simp [totalNumber, oneBody_apply, Matrix.one_apply, number]
        rw [LinearMap.smul_apply, ← h1, totalNumber_basis, smul_smul]
        push_cast
        rfl) q
  · rw [_root_.sum_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ fermionCoupling_modelL2
      (MatterLattice.isFermionMatter_fock_lattice (V := V) hU) hUl r i x

end Massive

end MatterSites

end YangMills

end LGT

end
