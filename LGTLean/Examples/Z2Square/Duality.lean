/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.ToricCode
import LGTLean.Gauge.Lattices.SquareRectangle

/-!
# Wegner duality of the `ℤ₂` gauge theory

The pure `ℤ₂` gauge theory with a family of plaquettes is dual to the transverse-field Ising
model on the plaquettes. The duality map sends the configuration `μ` of dual spins to the sum of
all link configurations with plaquette fluxes `μ`,
`W |μ⟩ = Σ_{g : Φ(g) = μ} |g⟩`, with `Φ(g)_p` the holonomy of the plaquette `p`. Its image is
gauge invariant, and it intertwines

* the plaquette operator `W_p` with the dual field `σ^z_p`,
* the flip `X_e` of a link with the flip of the dual spins of the plaquettes it bounds,

so that `κ Σ_e (1 - X_e) - β Σ_p W_p` corresponds to
`κ Σ_e (1 - Π_{p ∋ e} σ^x_p) - β Σ_p σ^z_p`. When every flux configuration occurs and every flat
configuration is a pure gauge, the map is an isomorphism onto the gauge-invariant subspace, and
the gauge-invariant spectrum is the spectrum of the dual model. Both hypotheses hold on the open
square lattice of a rectangle, whose dual is the `m × n` Ising model with fields on the boundary
plaquettes: an inner link is the coupling `σ^x σ^x` of the two plaquettes it separates.

Wegner's duality is not stated in the sources of this library. ArXiv:1503.02312v2, lines
1043–1054, mentions the self-duality of the `ℤ_N` theory in `3 + 1` dimensions only, which is
proved in `LGTLean/Examples/CubicSelfDuality.lean`. The classical references are F. J. Wegner,
*Duality in generalized Ising models and phase transitions without local order parameters*,
J. Math. Phys. 12 (1971) 2259, and J. B. Kogut, *An introduction to lattice gauge theory and spin
systems*, Rev. Mod. Phys. 51 (1979) 659.
Here the duality is proved, not cited.

**Scope restriction (open rectangle):** the isomorphism is proved under the two hypotheses on
the plaquettes, verified for the open square lattice of a rectangle. On the torus the flux map
is not onto (the product of all plaquette fluxes is `1`) and not every flat configuration is a
pure gauge (the two holonomies around the torus), so the duality holds sector by sector; that is
proved in `LGTLean/Examples/Z2Square/TorusDuality.lean`. See `docs/paper-gaps/z2_square_scope.tex`.

## Main definitions

* `LGT.Z2.fluxMap` — the plaquette fluxes of a configuration of signs.
* `LGT.Z2.dualityMap` — the duality map from the dual spins to the gauge theory.
* `LGT.Z2.dualZ`, `LGT.Z2.dualBond`, `LGT.Z2.dualHamiltonian` — the dual Ising model.
* `LGT.Z2.dualityEquiv`, `LGT.Z2.rectangleDualityEquiv` — the duality as an isomorphism onto the
  gauge-invariant subspace.

## Main results

* `LGT.Z2.dualityMap_mem_physical` — the image of the duality map is gauge invariant.
* `LGT.Z2.wilsonLoop_comp_dualityMap`, `LGT.Z2.linkEmb_flip_comp_dualityMap`,
  `LGT.Z2.hamiltonian_comp_dualityMap` — the duality map intertwines the Hamiltonians.
* `LGT.Z2.dualityMap_injective`, `LGT.Z2.range_dualityMap` — under the two hypotheses the map is
  injective onto the gauge-invariant subspace.
* `LGT.Z2.exists_physical_eigenvector_iff_dual` — the gauge-invariant eigenvalues are those of
  the dual Ising model.
* `LGT.Z2.fluxMap_rectangle_surjective`, `LGT.Z2.exists_gaugeAct_of_fluxMap_rectangle_eq_one` —
  the hypotheses on the rectangle.
* `LGT.Z2.dualBond_rectangle_inl`, `LGT.Z2.dualBond_rectangle_inr` — inner links are Ising
  couplings.
* `LGT.Z2.rectangle_exists_physical_eigenvector_iff` — Wegner duality of the spectra on the
  rectangle.
-/

open scoped TensorProduct
open ManyBody Finset

noncomputable section

namespace LGT

namespace Z2

section Holonomy

variable {V E : Type*} {Λ : Lattice V E}

theorem holonomy_mul (g g' : E → ℤˣ) : ∀ {x y : V} (q : Λ.Path x y),
    q.holonomy (g * g') = q.holonomy g * q.holonomy g'
  | _, _, .nil _ => by simp [Lattice.Path.holonomy]
  | _, _, .forward e q => by
    simp only [Lattice.Path.holonomy, holonomy_mul g g' q, Pi.mul_apply]
    exact mul_mul_mul_comm _ _ _ _
  | _, _, .backward e q => by
    simp only [Lattice.Path.holonomy, holonomy_mul g g' q, Pi.mul_apply, mul_inv]
    exact mul_mul_mul_comm _ _ _ _

/-- Flipping the link `e` multiplies the holonomy of a path by `-1` exactly when the path follows
`e` an odd number of times. -/
theorem holonomy_mulSingle [DecidableEq E] (e : E) : ∀ {x y : V} (q : Λ.Path x y),
    q.holonomy (Pi.mulSingle e (-1)) = if pathFlux Λ q e then (-1 : ℤˣ) else 1
  | _, _, .nil _ => by simp [Lattice.Path.holonomy, pathFlux, Lattice.Path.flow]
  | _, _, .forward e' q => by
    rw [Lattice.Path.holonomy, holonomy_mulSingle e q, pathFlux_forward]
    by_cases h : e = e'
    · subst h
      cases pathFlux Λ q e <;> simp
    · simp [h]
  | _, _, .backward e' q => by
    rw [Lattice.Path.holonomy, holonomy_mulSingle e q, pathFlux_backward]
    by_cases h : e = e'
    · subst h
      cases pathFlux Λ q e <;> simp
    · simp [h]

/-- A gauge transformation does not change the holonomy of a closed path in the abelian group
`ℤ₂`. -/
theorem holonomy_gaugeAct_loop (k : V → ℤˣ) (g : E → ℤˣ) {x : V} (q : Λ.Path x x) :
    q.holonomy (GroupElement.gaugeAct (Λ := Λ) k g) = q.holonomy g := by
  rw [GroupElement.holonomy_gaugeAct, mul_inv_cancel_comm]

end Holonomy

section Duality

variable {V E P : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq P] [Fintype V] [Fintype E]
  [Fintype P] (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x)

/-- The flux map: the holonomies of the plaquettes in a configuration of signs on the links. -/
def fluxMap (g : E → ℤˣ) : P → ℤˣ :=
  fun p ↦ (plaq p).2.holonomy g

omit [DecidableEq V] [DecidableEq E] [DecidableEq P] [Fintype V] [Fintype E] [Fintype P] in
theorem fluxMap_mul (g g' : E → ℤˣ) :
    fluxMap Λ plaq (g * g') = fluxMap Λ plaq g * fluxMap Λ plaq g' :=
  funext fun p ↦ holonomy_mul g g' (plaq p).2

omit [DecidableEq V] [DecidableEq E] [DecidableEq P] [Fintype V] [Fintype E] [Fintype P] in
theorem fluxMap_gaugeAct (k : V → ℤˣ) (g : E → ℤˣ) :
    fluxMap Λ plaq (GroupElement.gaugeAct (Λ := Λ) k g) = fluxMap Λ plaq g :=
  funext fun p ↦ holonomy_gaugeAct_loop k g (plaq p).2

/-- The plaquettes bounded by the link `e`, as signs: `-1` on the plaquettes whose loop follows
`e` an odd number of times. -/
def bondSign (e : E) : P → ℤˣ :=
  fun p ↦ if pathFlux Λ (plaq p).2 e then -1 else 1

omit [DecidableEq V] [DecidableEq P] [Fintype V] [Fintype E] [Fintype P] in
/-- Flipping the link `e` flips the fluxes of the plaquettes that it bounds. -/
theorem fluxMap_mul_mulSingle (g : E → ℤˣ) (e : E) :
    fluxMap Λ plaq (g * Pi.mulSingle e (-1)) = fluxMap Λ plaq g * bondSign Λ plaq e := by
  rw [fluxMap_mul]
  congr 1
  funext p
  exact holonomy_mulSingle e (plaq p).2

omit [DecidableEq V] [DecidableEq P] [Fintype V] [Fintype E] [Fintype P] in
theorem bondSign_inv (e : E) : (bondSign Λ plaq e)⁻¹ = bondSign Λ plaq e :=
  funext fun _ ↦ Int.units_inv_eq_self _

variable (P) in
/-- The states of the dual Ising model: a spin on every plaquette, in the basis `|±1⟩`. -/
abbrev DualSpace := ⨂[ℂ] _ : P, (ℤˣ →₀ ℂ)

variable (P) in
/-- The basis of configurations of the dual spins. -/
abbrev dualBasis : Module.Basis (P → ℤˣ) ℂ (DualSpace P) :=
  basisVecBasis ℂ fun _ : P ↦ ℤˣ

/-- **The duality map**: the dual configuration `μ` of plaquette fluxes goes to the sum of all
configurations of the links with these fluxes, `|μ⟩ ↦ Σ_{g : Φ(g) = μ} |g⟩`. -/
def dualityMap : DualSpace P →ₗ[ℂ] StateSpace V E :=
  (dualBasis P).constr ℂ fun μ ↦
    ∑ g ∈ ({g | fluxMap Λ plaq g = μ} : Finset (E → ℤˣ)), tensorBasis ℂ (fun _ ↦ ()) g

omit [DecidableEq V] [DecidableEq P] in
/-- **The coefficients of the image of the duality map**: the coefficient of `W x` on `|g⟩` is the
coefficient of `x` on the fluxes of `g`. -/
theorem configBasis_repr_dualityMap (x : DualSpace P) (q : (V → Unit) × (E → ℤˣ)) :
    (configBasis V E).repr (dualityMap Λ plaq x) q = (dualBasis P).repr x (fluxMap Λ plaq q.2) := by
  have h : Finsupp.lapply q ∘ₗ (configBasis V E).repr.toLinearMap ∘ₗ dualityMap Λ plaq =
      Finsupp.lapply (fluxMap Λ plaq q.2) ∘ₗ (dualBasis P).repr.toLinearMap :=
    (dualBasis P).ext fun μ ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap, dualityMap,
        Module.Basis.constr_basis, map_sum, Finsupp.lapply_apply, Module.Basis.repr_self]
      have hr : ∀ g, (configBasis V E).repr (tensorBasis ℂ (fun _ ↦ ()) g) q =
          if q.2 = g then 1 else 0 := fun g ↦ by
        rw [← tensorBasisBasis_apply (𝕜 := ℂ) (XM := fun _ : V ↦ Unit) (XL := fun _ : E ↦ ℤˣ)
          ((fun _ ↦ ()), g), Module.Basis.repr_self, Finsupp.single_apply]
        simp [Prod.ext_iff, eq_comm]
      rw [Finset.sum_congr rfl fun g _ ↦ hr g, Finset.sum_ite_eq, Finsupp.single_apply]
      simp [eq_comm]
  simpa using congrArg (· x) h

/-- The dual field `τ_p`: the sign of the dual spin at the plaquette `p`. -/
def dualZ (p : P) : Module.End ℂ (DualSpace P) :=
  siteEnd p (diagEnd fun u : ℤˣ ↦ ((u : ℤ) : ℂ))

/-- The dual bond operator of the link `e`: the flip of the dual spins of the plaquettes that `e`
bounds. On a planar lattice an inner link bounds two plaquettes `p, q` and this is the Ising
coupling `σ_p σ_q`; a boundary link bounds one plaquette and this is a boundary field. -/
def dualBond (e : E) : Module.End ℂ (DualSpace P) :=
  PiTensorProduct.map fun p ↦ if pathFlux Λ (plaq p).2 e then flip else 1

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem dualZ_dualBasis (p : P) (μ : P → ℤˣ) :
    dualZ p (dualBasis P μ) = ((μ p : ℤ) : ℂ) • dualBasis P μ := by
  rw [basisVecBasis_apply, dualZ, siteEnd_basisVec p _ μ (μ p) ((μ p : ℤ) : ℂ)
    (by rw [diagEnd_single, mul_one]), Function.update_eq_self]

omit [DecidableEq V] [DecidableEq P] [Fintype V] [Fintype E] in
theorem dualBond_dualBasis (e : E) (μ : P → ℤˣ) :
    dualBond Λ plaq e (dualBasis P μ) = dualBasis P (μ * bondSign Λ plaq e) := by
  rw [basisVecBasis_apply, basisVecBasis_apply, basisVec, basisVec, dualBond,
    PiTensorProduct.map_tprod]
  congr 1
  funext p
  simp only [bondSign, Pi.mul_apply]
  split_ifs <;> simp [flip]

omit [Fintype V] [Fintype E] in
theorem wilsonLoop_tensorBasis' {x : V} (q : Λ.Path x x) (g : E → ℤˣ) :
    (latticeSystem Λ).wilsonLoop q (tensorBasis ℂ (fun _ ↦ ()) g) =
      (((q.holonomy g : ℤˣ) : ℤ) : ℂ) • tensorBasis ℂ (fun _ ↦ ()) g := by
  rw [GroupElement.wilsonLoop_tensorBasis]
  simp [Matrix.trace]
  rfl

omit [Fintype V] [Fintype E] in
theorem linkEmb_flip_tensorBasis (e : E) (g : E → ℤˣ) :
    (latticeSystem Λ).linkEmb e flip (tensorBasis ℂ (fun _ ↦ ()) g) =
      tensorBasis ℂ (fun _ ↦ ()) (g * Pi.mulSingle e (-1)) := by
  rw [GaugeSystem.tensor_linkEmb_tensorBasis Λ _ _ e flip _ g (-1 * g e) 1
    (by rw [GroupElement.leftHom_single]), one_smul]
  congr 1
  funext e'
  by_cases h : e' = e
  · subst h
    simp [mul_comm]
  · simp [h]

omit [DecidableEq P] in
/-- **The duality map is gauge invariant**: its image lies in the physical subspace. -/
theorem dualityMap_mem_physical (x : DualSpace P) :
    dualityMap Λ plaq x ∈ (latticeSystem Λ).physical := by
  rw [GaugeSystem.mem_physical_iff, GroupElement.gauge_invariant_iff]
  intro k q
  rw [configBasis_repr_dualityMap, configBasis_repr_dualityMap, fluxMap_gaugeAct]

omit [Fintype V] in
/-- **Wegner duality, magnetic term**: the plaquette operator `W_p` corresponds to the dual field
`τ_p`. -/
theorem wilsonLoop_comp_dualityMap [Finite V] (p : P) :
    (latticeSystem Λ).wilsonLoop (plaq p).2 ∘ₗ dualityMap Λ plaq =
      dualityMap Λ plaq ∘ₗ dualZ p := by
  have := Fintype.ofFinite V
  refine LinearMap.ext fun x ↦ (configBasis V E).ext_elem fun q ↦ ?_
  have h1 := (configBasis V E).repr_apply_eq_mul_of_apply_eq_smul
    ((latticeSystem Λ).wilsonLoop (plaq p).2) (fun q ↦ ((((plaq p).2.holonomy q.2 : ℤˣ) : ℤ) : ℂ))
    (fun q ↦ by
      rw [tensorBasisBasis_apply]
      exact wilsonLoop_tensorBasis' Λ (plaq p).2 q.2) (dualityMap Λ plaq x) q
  have h2 := (dualBasis P).repr_apply_eq_mul_of_apply_eq_smul (dualZ p)
    (fun μ ↦ ((μ p : ℤ) : ℂ)) (dualZ_dualBasis p) x (fluxMap Λ plaq q.2)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, configBasis_repr_dualityMap,
    configBasis_repr_dualityMap, h2]
  rfl

omit [DecidableEq P] [Fintype V] in
/-- **Wegner duality, electric term**: the flip `X_e` of a link corresponds to the flip of the
dual spins of the plaquettes it bounds. -/
theorem linkEmb_flip_comp_dualityMap [Finite V] (e : E) :
    (latticeSystem Λ).linkEmb e flip ∘ₗ dualityMap Λ plaq =
      dualityMap Λ plaq ∘ₗ dualBond Λ plaq e := by
  have := Fintype.ofFinite V
  refine LinearMap.ext fun x ↦ (configBasis V E).ext_elem fun q ↦ ?_
  let σ : (V → Unit) × (E → ℤˣ) ≃ (V → Unit) × (E → ℤˣ) :=
    (Equiv.refl _).prodCongr (Equiv.mulRight (Pi.mulSingle e (-1)))
  let τ : (P → ℤˣ) ≃ (P → ℤˣ) := Equiv.mulRight (bondSign Λ plaq e)
  have h1 := (configBasis V E).repr_apply_eq_of_apply_eq_basis
    ((latticeSystem Λ).linkEmb e flip) σ (fun q ↦ by
      rw [tensorBasisBasis_apply, tensorBasisBasis_apply]
      exact linkEmb_flip_tensorBasis Λ e q.2) (dualityMap Λ plaq x) (σ.symm q)
  have h2 := (dualBasis P).repr_apply_eq_of_apply_eq_basis (dualBond Λ plaq e) τ
    (dualBond_dualBasis Λ plaq e) x (τ.symm (fluxMap Λ plaq q.2))
  rw [Equiv.apply_symm_apply] at h1 h2
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, configBasis_repr_dualityMap,
    configBasis_repr_dualityMap, h2]
  congr 1
  change fluxMap Λ plaq (q.2 * (Pi.mulSingle e (-1))⁻¹) = fluxMap Λ plaq q.2 *
    (bondSign Λ plaq e)⁻¹
  rw [← Pi.mulSingle_inv, Int.units_inv_eq_self, fluxMap_mul_mulSingle, bondSign_inv]

/-- **The dual transverse-field Ising Hamiltonian** `κ Σ_e (1 - Π_{p ∋ e} σ^x_p) - β Σ_p σ^z_p`
on the plaquettes. -/
def dualHamiltonian (κ β : ℂ) : Module.End ℂ (DualSpace P) :=
  κ • ∑ e, (1 - dualBond Λ plaq e) - β • ∑ p, dualZ p

omit [Fintype V] in
/-- **Wegner duality**: the duality map intertwines the Hamiltonian
`κ Σ_e (1 - X_e) - β Σ_p W_p` of the `ℤ₂` gauge theory with the dual Ising Hamiltonian. -/
theorem hamiltonian_comp_dualityMap [Finite V] (κ β : ℂ) :
    (κ • electricHamiltonian Λ - β • magneticHamiltonian Λ plaq) ∘ₗ dualityMap Λ plaq =
      dualityMap Λ plaq ∘ₗ dualHamiltonian Λ plaq κ β := by
  have := Fintype.ofFinite V
  refine LinearMap.ext fun x ↦ ?_
  have h1 := fun e ↦ LinearMap.congr_fun (linkEmb_flip_comp_dualityMap Λ plaq e) x
  have h2 := fun p ↦ LinearMap.congr_fun (wilsonLoop_comp_dualityMap Λ plaq p) x
  simp only [LinearMap.comp_apply] at h1 h2
  simp only [electricHamiltonian, magneticHamiltonian, dualHamiltonian, electric_eq, map_sub,
    map_one, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, one_apply_eq_self, map_sum, map_smul, h1, h2]

omit [DecidableEq V] [DecidableEq E] [DecidableEq P] [Fintype V] [Fintype E] [Fintype P] in
theorem gaugeAct_eq_mul (k : V → ℤˣ) (g : E → ℤˣ) :
    GroupElement.gaugeAct (Λ := Λ) k g = GroupElement.gaugeAct (Λ := Λ) k 1 * g :=
  funext fun e ↦ by
    simp only [GroupElement.gaugeAct, Pi.mul_apply, Pi.one_apply, mul_one]
    exact mul_right_comm _ _ _

omit [DecidableEq V] [DecidableEq P] [Fintype V] in
/-- **The duality map is injective** when every configuration of plaquette fluxes occurs. -/
theorem dualityMap_injective [Finite V] (hsurj : Function.Surjective (fluxMap Λ plaq)) :
    Function.Injective (dualityMap Λ plaq) := by
  have := Fintype.ofFinite V
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine (dualBasis P).ext_elem fun μ ↦ ?_
  obtain ⟨g, rfl⟩ := hsurj μ
  have := configBasis_repr_dualityMap Λ plaq x ((fun _ ↦ ()), g)
  rw [hx, map_zero] at this
  simpa using this.symm

omit [DecidableEq P] in
/-- **The image of the duality map is the gauge-invariant subspace** when every configuration of
plaquette fluxes occurs and every flat configuration of the links is a pure gauge. -/
theorem range_dualityMap (hsurj : Function.Surjective (fluxMap Λ plaq))
    (hexact : ∀ g, fluxMap Λ plaq g = 1 → ∃ k, g = GroupElement.gaugeAct (Λ := Λ) k 1) :
    LinearMap.range (dualityMap Λ plaq) = (latticeSystem Λ).physical := by
  refine le_antisymm (LinearMap.range_le_iff_comap.mpr (eq_top_iff.mpr fun x _ ↦
    dualityMap_mem_physical Λ plaq x)) fun ψ hψ ↦ ?_
  classical
  rw [GaugeSystem.mem_physical_iff, GroupElement.gauge_invariant_iff] at hψ
  let s := Function.surjInv hsurj
  refine ⟨(dualBasis P).equivFun.symm fun μ ↦ (configBasis V E).repr ψ ((fun _ ↦ ()), s μ),
    (configBasis V E).ext_elem fun q ↦ ?_⟩
  rw [configBasis_repr_dualityMap, Module.Basis.equivFun_symm_apply, map_sum]
  simp only [map_smul, Finset.sum_apply', Module.Basis.repr_self, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  obtain ⟨k, hk⟩ := hexact (s (fluxMap Λ plaq q.2) * q.2⁻¹) (by
    rw [fluxMap_mul, Function.surjInv_eq hsurj, ← fluxMap_mul, mul_inv_cancel]
    exact funext fun p ↦ by simpa [fluxMap] using holonomy_mul (Λ := Λ) (1 : E → ℤˣ) 1 (plaq p).2)
  have hq : s (fluxMap Λ plaq q.2) = GroupElement.gaugeAct (Λ := Λ) k q.2 := by
    rw [gaugeAct_eq_mul, ← hk, inv_mul_cancel_right]
  rw [hq, ← hψ k q]

/-- **Wegner duality, spectrum**: when every configuration of plaquette fluxes occurs and every
flat configuration is a pure gauge, the gauge-invariant eigenvalues of
`κ Σ_e (1 - X_e) - β Σ_p W_p` are exactly the eigenvalues of the dual Ising Hamiltonian. -/
theorem exists_physical_eigenvector_iff_dual (hsurj : Function.Surjective (fluxMap Λ plaq))
    (hexact : ∀ g, fluxMap Λ plaq g = 1 → ∃ k, g = GroupElement.gaugeAct (Λ := Λ) k 1)
    (κ β μ : ℂ) :
    (∃ ψ ∈ (latticeSystem Λ).physical, ψ ≠ 0 ∧
        (κ • electricHamiltonian Λ - β • magneticHamiltonian Λ plaq) ψ = μ • ψ) ↔
      ∃ x, x ≠ 0 ∧ dualHamiltonian Λ plaq κ β x = μ • x := by
  have hinj := dualityMap_injective Λ plaq hsurj
  have h := fun x ↦ LinearMap.congr_fun (hamiltonian_comp_dualityMap Λ plaq κ β) x
  simp only [LinearMap.comp_apply] at h
  constructor
  · rintro ⟨ψ, hψ, hne, hH⟩
    rw [← range_dualityMap Λ plaq hsurj hexact] at hψ
    obtain ⟨x, rfl⟩ := hψ
    refine ⟨x, fun hx ↦ hne (by rw [hx, map_zero]), hinj ?_⟩
    rw [← h, hH, map_smul]
  · rintro ⟨x, hne, hx⟩
    refine ⟨dualityMap Λ plaq x, dualityMap_mem_physical Λ plaq x,
      fun h0 ↦ hne (hinj (by rw [h0, map_zero])), ?_⟩
    rw [h, hx, map_smul]

omit [DecidableEq P] in
/-- **The duality as a linear equivalence** of the dual Ising space with the gauge-invariant
subspace. -/
def dualityEquiv (hsurj : Function.Surjective (fluxMap Λ plaq))
    (hexact : ∀ g, fluxMap Λ plaq g = 1 → ∃ k, g = GroupElement.gaugeAct (Λ := Λ) k 1) :
    DualSpace P ≃ₗ[ℂ] (latticeSystem Λ).physical :=
  (LinearEquiv.ofInjective _ (dualityMap_injective Λ plaq hsurj)).trans
    (LinearEquiv.ofEq _ _ (range_dualityMap Λ plaq hsurj hexact))

omit [DecidableEq P] in
@[simp]
theorem dualityEquiv_apply (hsurj : Function.Surjective (fluxMap Λ plaq))
    (hexact : ∀ g, fluxMap Λ plaq g = 1 → ∃ k, g = GroupElement.gaugeAct (Λ := Λ) k 1)
    (x : DualSpace P) :
    (dualityEquiv Λ plaq hsurj hexact x : StateSpace V E) = dualityMap Λ plaq x :=
  rfl

end Duality

section PrefixProd

variable {M : Type*} [CommMonoid M] {m : ℕ}

/-- The product of the first `a` members of a family indexed by `Fin m`. -/
def prefixProd (f : Fin m → M) (a : ℕ) : M :=
  ∏ i : Fin m, if (i : ℕ) < a then f i else 1

@[simp]
theorem prefixProd_zero (f : Fin m → M) : prefixProd f 0 = 1 := by
  simp [prefixProd]

theorem prefixProd_succ (f : Fin m → M) (i : Fin m) :
    prefixProd f (i + 1) = prefixProd f i * f i := by
  rw [prefixProd, prefixProd, ← Fintype.prod_ite_eq' i f, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i' _ ↦ ?_
  rcases lt_trichotomy (i' : ℕ) i with h | h | h
  · simp [h, h.trans (Nat.lt_succ_self _), Fin.ne_of_lt h]
  · simp [h, Fin.ext_iff]
  · simp [h.not_gt, show ¬ (i' : ℕ) < i + 1 by omega, Fin.ext_iff, h.ne']

end PrefixProd

section Rectangle

variable {m n : ℕ}

/-- The plaquettes of the rectangle, as closed paths at their lower left corners. -/
abbrev rectanglePlaquettes (m n : ℕ) :
    Fin m × Fin n → Σ x : Fin (m + 1) × Fin (n + 1), (squareRectangle m n).Path x x :=
  fun p ↦ ⟨_, rectanglePlaquette p⟩

theorem fluxMap_rectangle (g : (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n) → ℤˣ)
    (p : Fin m × Fin n) :
    fluxMap (squareRectangle m n) (rectanglePlaquettes m n) g p =
      g (Sum.inl (p.1, p.2.castSucc)) * g (Sum.inr (p.1.succ, p.2)) *
        g (Sum.inl (p.1, p.2.succ)) * g (Sum.inr (p.1.castSucc, p.2)) := by
  simp only [fluxMap, holonomy_rectanglePlaquette, Int.units_inv_eq_self]

/-- **Every configuration of plaquette fluxes occurs on the rectangle**: flip the vertical links
below the frustrated plaquettes of each column. -/
theorem fluxMap_rectangle_surjective :
    Function.Surjective (fluxMap (squareRectangle m n) (rectanglePlaquettes m n)) := by
  intro μ
  refine ⟨Sum.elim 1 fun e ↦ prefixProd (fun i ↦ μ (i, e.2)) e.1, funext fun p ↦ ?_⟩
  simp only [fluxMap, holonomy_rectanglePlaquette, Sum.elim_inl, Sum.elim_inr, Pi.one_apply,
    one_mul, inv_one, mul_one, Fin.val_succ, Fin.val_castSucc, prefixProd_succ]
  exact mul_inv_cancel_comm _ _

/-- **Every flat configuration on the rectangle is a pure gauge**: a configuration of signs with
trivial holonomy around every plaquette is the gauge transform of the trivial configuration by
the product of the signs along a path from the corner `(0, 0)`, up the first column and then
along a row. -/
theorem exists_gaugeAct_of_fluxMap_rectangle_eq_one
    (g : (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n) → ℤˣ)
    (hg : fluxMap (squareRectangle m n) (rectanglePlaquettes m n) g = 1) :
    ∃ k, g = GroupElement.gaugeAct (Λ := squareRectangle m n) k 1 := by
  let row : Fin (n + 1) → Fin m → ℤˣ := fun b i ↦ g (Sum.inl (i, b))
  let col : Fin n → ℤˣ := fun j ↦ g (Sum.inr (0, j))
  have hv : ∀ (j : Fin n) (a : Fin (m + 1)), g (Sum.inr (a, j)) =
      col j * prefixProd (row j.castSucc) a * prefixProd (row j.succ) a := by
    intro j a
    induction a using Fin.induction with
    | zero => simp [col]
    | succ i ih =>
      have h := congrFun hg (i, j)
      rw [fluxMap_rectangle, Pi.one_apply] at h
      have : g (Sum.inr (i.succ, j)) = row j.castSucc i * row j.succ i *
          g (Sum.inr (i.castSucc, j)) := by
        have key : ∀ a b c d : ℤˣ, a * b * c * d = 1 → b = a * c * d := fun a b c d h ↦
          calc b = b * (a * b * c * d) := by rw [h, mul_one]
            _ = (b * b) * (a * c * d) := by ac_rfl
            _ = a * c * d := by rw [Int.units_mul_self, one_mul]
        exact key _ _ _ _ h
      rw [this, ih, Fin.val_succ, prefixProd_succ, prefixProd_succ, Fin.val_castSucc]
      ac_rfl
  refine ⟨fun x ↦ prefixProd col x.2 * prefixProd (row x.2) x.1, funext fun e ↦ ?_⟩
  simp only [GroupElement.gaugeAct, Pi.one_apply, mul_one, Int.units_inv_eq_self]
  rcases e with ⟨i, b⟩ | ⟨a, j⟩
  · change g (Sum.inl (i, b)) = prefixProd col b * prefixProd (row b) i.castSucc *
      (prefixProd col b * prefixProd (row b) i.succ)
    rw [Fin.val_succ, prefixProd_succ, Fin.val_castSucc,
      show ∀ x y z : ℤˣ, x * y * (x * (y * z)) = (x * x) * (y * y) * z by
        intro x y z; ac_rfl, Int.units_mul_self, Int.units_mul_self, one_mul, one_mul]
  · change g (Sum.inr (a, j)) = prefixProd col j.castSucc * prefixProd (row j.castSucc) a *
      (prefixProd col j.succ * prefixProd (row j.succ) a)
    rw [hv, Fin.val_succ, prefixProd_succ, Fin.val_castSucc,
      show ∀ x y z w : ℤˣ, x * y * (x * z * w) = (x * x) * (z * y * w) by
        intro x y z w; ac_rfl, Int.units_mul_self, one_mul]

/-- The links bounding a plaquette of the rectangle are its four sides. -/
theorem pathFlux_rectanglePlaquette (p : Fin m × Fin n)
    (e : (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)) :
    pathFlux (squareRectangle m n) (rectanglePlaquette p) e =
      decide (e = Sum.inl (p.1, p.2.castSucc) ∨ e = Sum.inr (p.1.succ, p.2) ∨
        e = Sum.inl (p.1, p.2.succ) ∨ e = Sum.inr (p.1.castSucc, p.2)) := by
  have h1 : (p.2.castSucc : Fin (n + 1)) ≠ p.2.succ := Fin.castSucc_lt_succ.ne
  have h2 : (p.1.succ : Fin (m + 1)) ≠ p.1.castSucc := Fin.castSucc_lt_succ.ne'
  simp only [pathFlux, rectanglePlaquette, Lattice.Path.flow, Pi.add_apply, Pi.neg_apply,
    Pi.single_apply, Pi.zero_apply]
  by_cases ha : e = Sum.inl (p.1, p.2.castSucc)
  · subst ha
    simp [h1]
  by_cases hb : e = Sum.inr (p.1.succ, p.2)
  · subst hb
    simp [h2]
  by_cases hc : e = Sum.inl (p.1, p.2.succ)
  · subst hc
    simp [h1.symm]
  by_cases hd : e = Sum.inr (p.1.castSucc, p.2)
  · subst hd
    simp [h2.symm]
  simp [ha, hb, hc, hd]

/-- **An inner horizontal link is the Ising coupling of the two plaquettes it separates**: the
dual bond operator of the link between the plaquettes `(i, j₁)` below and `(i, j₂)` above is
`σ^x σ^x` on them. -/
theorem dualBond_rectangle_inl (i : Fin m) (j₁ j₂ : Fin n) (h : j₁.succ = j₂.castSucc) :
    dualBond (squareRectangle m n) (rectanglePlaquettes m n) (Sum.inl (i, j₂.castSucc)) =
      siteEnd (i, j₁) flip * siteEnd (i, j₂) flip := by
  rw [siteEnd_apply, siteEnd_apply, ← PiTensorProduct.map_mul, dualBond]
  congr 1
  funext p
  have hne : (i, j₁) ≠ (i, j₂) := fun h' ↦ by
    have := congrArg Fin.val h
    simp only [Prod.mk.injEq, true_and] at h'
    simp [h'] at this
  simp only [pathFlux_rectanglePlaquette, Pi.mulSingle_apply]
  by_cases h₁ : p = (i, j₁)
  · subst h₁
    simp [hne, h, Fin.castSucc_inj]
  by_cases h₂ : p = (i, j₂)
  · subst h₂
    simp [Ne.symm hne]
  simp only [h₁, h₂, ↓reduceIte, mul_one, ite_eq_right_iff, decide_eq_true_eq, Sum.inl.injEq,
    Prod.mk.injEq, Fin.castSucc_inj, reduceCtorEq, or_false, false_or]
  rintro (⟨rfl, rfl⟩ | ⟨rfl, h'⟩)
  · exact (h₂ rfl).elim
  · rw [← h, Fin.succ_inj] at h'
    exact (h₁ (by rw [h'])).elim

/-- **An inner vertical link is the Ising coupling of the two plaquettes it separates**: the dual
bond operator of the link between the plaquettes `(i₁, j)` on the left and `(i₂, j)` on the right
is `σ^x σ^x` on them. -/
theorem dualBond_rectangle_inr (i₁ i₂ : Fin m) (j : Fin n) (h : i₁.succ = i₂.castSucc) :
    dualBond (squareRectangle m n) (rectanglePlaquettes m n) (Sum.inr (i₂.castSucc, j)) =
      siteEnd (i₁, j) flip * siteEnd (i₂, j) flip := by
  rw [siteEnd_apply, siteEnd_apply, ← PiTensorProduct.map_mul, dualBond]
  congr 1
  funext p
  have hne : (i₁, j) ≠ (i₂, j) := fun h' ↦ by
    have := congrArg Fin.val h
    simp only [Prod.mk.injEq, and_true] at h'
    simp [h'] at this
  simp only [pathFlux_rectanglePlaquette, Pi.mulSingle_apply]
  by_cases h₁ : p = (i₁, j)
  · subst h₁
    simp [hne, h]
  by_cases h₂ : p = (i₂, j)
  · subst h₂
    simp [Ne.symm hne]
  simp only [h₁, h₂, ↓reduceIte, mul_one, ite_eq_right_iff, decide_eq_true_eq, Sum.inr.injEq,
    Prod.mk.injEq, Fin.castSucc_inj, reduceCtorEq, false_or]
  rintro (⟨h', rfl⟩ | ⟨rfl, rfl⟩)
  · rw [← h, Fin.succ_inj] at h'
    exact (h₁ (by rw [h'])).elim
  · exact (h₂ rfl).elim

/-- **Wegner duality on the rectangle**: the gauge-invariant subspace of the `ℤ₂` gauge theory on
the open `(m + 1) × (n + 1)` square lattice is linearly equivalent to the space of Ising spins on
the `m × n` plaquettes. -/
def rectangleDualityEquiv (m n : ℕ) :
    DualSpace (Fin m × Fin n) ≃ₗ[ℂ] (latticeSystem (squareRectangle m n)).physical :=
  dualityEquiv _ _ fluxMap_rectangle_surjective exists_gaugeAct_of_fluxMap_rectangle_eq_one

/-- **Wegner duality on the rectangle, spectrum**: the gauge-invariant eigenvalues of
`κ Σ_e (1 - X_e) - β Σ_p W_p` on the open square lattice are exactly the eigenvalues of the
transverse-field Ising Hamiltonian `κ Σ_e (1 - Π_{p ∋ e} σ^x_p) - β Σ_p σ^z_p` on its plaquettes. -/
theorem rectangle_exists_physical_eigenvector_iff (κ β μ : ℂ) :
    (∃ ψ ∈ (latticeSystem (squareRectangle m n)).physical, ψ ≠ 0 ∧
        (κ • electricHamiltonian (squareRectangle m n) -
          β • magneticHamiltonian (squareRectangle m n) (rectanglePlaquettes m n)) ψ = μ • ψ) ↔
      ∃ x, x ≠ 0 ∧ dualHamiltonian (squareRectangle m n) (rectanglePlaquettes m n) κ β x =
        μ • x :=
  exists_physical_eigenvector_iff_dual _ _ fluxMap_rectangle_surjective
    exists_gaugeAct_of_fluxMap_rectangle_eq_one κ β μ

end Rectangle

end Z2

end LGT

end
