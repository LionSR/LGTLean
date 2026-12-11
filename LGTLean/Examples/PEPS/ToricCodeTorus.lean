/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.Duality
import TNLean.PEPS.Examples.ToricCode.ToricCodeFluxBasis

/-!
# TNLean's toric code as the `ℤ₂` gauge theory of the checkerboard lattice

TNLean's toric code on the `w × h` torus (`TNLean.PEPS.toricCodeTorusState`) is a projected
entangled pair state whose site `v` carries four edge spins `(g₁, g₂, g₃, g₄)` in
`ToricCodeGroup = Multiplicative (ZMod 2)`; its primal tensor (arXiv:2011.12127, Appendix A, as
cited in TNLean) puts the labels `(g₁ g₂, g₂⁻¹ g₃, g₄ g₃, g₁ g₄⁻¹)` on the four virtual legs, and
the contraction is supported on the configurations whose labels agree across every bond
(`TNLean.PEPS.IsToricCodeBondCompatible`). Fourier transforming the closures along the two seams
gives four states `TNLean.PEPS.toricCodeFluxState q`, the indicators of the compatible
configurations of seam flux `q`.

This file reads these states in the `ℤ₂` gauge theory of LGTLean. The lattice
`LGT.Z2.checkerboardTorus w h` has a black vertex `(v, false)` for each site `v` of TNLean's
torus and a white vertex `(u, true)` for each `u`; the link `(v, i)` carries the spin `g_{i+1}`
of the site `v` and goes from `(v, false)` to `(v - o_i, true)` with
`o = ((1, 0), (0, 0), (0, 1), (1, 1))`. Placing the black vertex `v` at
`(v₁ + v₂, v₂ - v₁) ∈ ℤ²` and the white vertex `u` one step to its right, the links are the unit
steps: this is the square lattice of the torus `ℤ² / ⟨(w, -w), (h, h)⟩`, whose periods are
diagonal. Its plaquettes `LGT.Z2.checkerboardPlaquette` are the bonds of TNLean's tensor
network, and the results are:

* the bond constraints of the primal tensor are the flatness of the plaquettes
  (`LGT.Z2.isToricCodeBondCompatible_checkerboardConfig_iff`);
* the seam fluxes are gauge invariant (`LGT.Z2.checkerboardSeam_gaugeAct`);
* the transport `Σ_g f(σ(g)) |g⟩` of TNLean's flux states and of its four closures lies in the
  gauge-invariant ground space of the toric code, the gauge-invariant states fixed by every
  plaquette operator, and the four transported closures are linearly independent, so this
  ground space has dimension at least four.

The checkerboard lattice is a different lattice from the `L × L` square torus
`LGT.squareTorus L` of `LGTLean/Examples/Z2Square/TorusGroundSpace.lean`, whose periods are
axis-parallel. The identification is therefore made with the gauge theory on the checkerboard
lattice, through the general description of the flat gauge-invariant states
`LGT.Z2.mem_physical_inf_iInf_ker_iff`.

The identification of the weak-coupling `ℤ₂` gauge theory with the toric code is that of
arXiv:1407.1025, `gauge_manualbib.tex` lines 249–283, which also records that the toric-code
state is a projected entangled pair state of bond dimension 2 (line 283); the plaquette
operator is that of arXiv:1409.3085v2, `mag` (lines 387–390) and `discmag` (lines 588–601).
Neither source writes the checkerboard lattice or the dictionary between seam fluxes and
windings; Kitaev's toric code, A. Yu. Kitaev, Ann. Phys. 303 (2003) 2, is not among the sources
of this library. Here the identification is proved, not cited.

**Scope restriction (`ℤ₂`, square torus):** the identification is proved for the group `ℤ₂` on
the square lattice of the checkerboard torus. See `docs/paper-gaps/z2_square_scope.tex`.

## Main definitions

* `LGT.Z2.checkerboardTorus`, `LGT.Z2.checkerboardPlaquette` — the lattice of TNLean's primal
  toric-code tensor and its plaquettes.
* `LGT.Z2.unitsMulEquiv`, `LGT.Z2.checkerboardConfigEquiv` — the identification of the
  configurations of the gauge field with TNLean's edge-spin configurations.
* `LGT.Z2.checkerboardSeam` — TNLean's seam fluxes on the gauge field.
* `LGT.Z2.checkerboardState` — the transport of TNLean's wave functions.
* `LGT.Z2.checkerboardGroundSpace` — the gauge-invariant ground space of the toric code on the
  checkerboard lattice.

## Main results

* `LGT.Z2.isToricCodeBondCompatible_checkerboardConfig_iff` — bond compatibility is flatness.
* `LGT.Z2.toricCodeSeamFlux_checkerboardConfig`, `LGT.Z2.checkerboardSeam_gaugeAct` — the seam
  fluxes, and their gauge invariance.
* `LGT.Z2.mem_physical_inf_iInf_ker_iff` — the coefficients of the flat gauge-invariant states
  of any lattice.
* `LGT.Z2.checkerboardState_toricCodeFluxState_mem`,
  `LGT.Z2.checkerboardState_toricCodeTorusState_mem` — TNLean's toric-code states are ground
  states of the gauge theory.
* `LGT.Z2.four_le_finrank_checkerboardGroundSpace` — the ground space has dimension at least
  four.

## Not yet formalized

The converse inclusion, that the four transported states span the ground space (dimension
exactly four), needs the pure-gauge argument of `LGT.Z2.exists_gaugeAct_of_flat` on the
checkerboard lattice: a flat configuration with trivial seam fluxes is a gauge transformation of
the trivial one. With it, the transported flux state of trivial flux would also be the gauge
average `LGT.Z2.gaugeSum` of the trivial configuration, up to normalization.
-/

open scoped TensorProduct
open ManyBody Finset TNLean.PEPS

noncomputable section

namespace LGT

namespace Z2

/-- A path transported along equalities of its endpoints. -/
def castPath {V E : Type*} {Λ : Lattice V E} {x x' y y' : V} (hx : x = x') (hy : y = y')
    (p : Λ.Path x y) : Λ.Path x' y' :=
  hx ▸ hy ▸ p

theorem holonomy_castPath {V E G : Type*} [Group G] {Λ : Lattice V E} {x x' y y' : V}
    (hx : x = x') (hy : y = y') (p : Λ.Path x y) (g : E → G) :
    (castPath hx hy p).holonomy g = p.holonomy g := by
  subst hx hy
  rfl

section Checkerboard

variable {w h : ℕ}

/-- The position of the white vertex at the end of the link `i` of a black vertex, relative to
the black vertex. -/
def checkerboardOffset : Fin 4 → ZMod w × ZMod h
  | 0 => (1, 0)
  | 1 => (0, 0)
  | 2 => (0, 1)
  | 3 => (1, 1)

variable (w h) in
/-- **The lattice of the primal toric-code tensor.** -/
abbrev checkerboardTorus : Lattice (TorusVertex w h × Bool) (TorusVertex w h × Fin 4) where
  src e := (e.1, false)
  dst e := (e.1 - checkerboardOffset e.2, true)

/-- The plaquette of the vertical bond above the site `v`. -/
def upPlaquette (v : TorusVertex w h) : (checkerboardTorus w h).Path (v, false) (v, false) :=
  .forward (v, 0) <| castPath (by simp [checkerboardOffset, Prod.ext_iff]) rfl <|
    .backward ((v.1, v.2 + 1), 3) <| .forward ((v.1, v.2 + 1), 2) <|
      castPath (by simp [checkerboardOffset, Prod.ext_iff]) rfl <|
        .backward (v, 1) <| .nil (v, false)

/-- The plaquette of the horizontal bond to the right of the site `v`. -/
def rightPlaquette (v : TorusVertex w h) : (checkerboardTorus w h).Path (v, false) (v, false) :=
  .forward (v, 1) <| castPath (by simp [checkerboardOffset, Prod.ext_iff]) rfl <|
    .backward ((v.1 + 1, v.2), 0) <| .forward ((v.1 + 1, v.2), 3) <|
      castPath (by simp [checkerboardOffset, Prod.ext_iff]) rfl <|
        .backward (v, 2) <| .nil (v, false)

theorem holonomy_upPlaquette {G : Type*} [Group G] (g : TorusVertex w h × Fin 4 → G)
    (v : TorusVertex w h) :
    (upPlaquette v).holonomy g =
      g (v, 0) * (g ((v.1, v.2 + 1), 3))⁻¹ * g ((v.1, v.2 + 1), 2) * (g (v, 1))⁻¹ := by
  erw [upPlaquette, Lattice.Path.holonomy, holonomy_castPath, Lattice.Path.holonomy,
    Lattice.Path.holonomy, holonomy_castPath, Lattice.Path.holonomy, Lattice.Path.holonomy]
  simp [mul_assoc]

theorem holonomy_rightPlaquette {G : Type*} [Group G] (g : TorusVertex w h × Fin 4 → G)
    (v : TorusVertex w h) :
    (rightPlaquette v).holonomy g =
      g (v, 1) * (g ((v.1 + 1, v.2), 0))⁻¹ * g ((v.1 + 1, v.2), 3) * (g (v, 2))⁻¹ := by
  erw [rightPlaquette, Lattice.Path.holonomy, holonomy_castPath, Lattice.Path.holonomy,
    Lattice.Path.holonomy, holonomy_castPath, Lattice.Path.holonomy, Lattice.Path.holonomy]
  simp [mul_assoc]

/-- The plaquettes of the checkerboard lattice: `(v, false)` is the plaquette of the vertical
bond above `v`, `(v, true)` that of the horizontal bond to its right. -/
def checkerboardPlaquette (p : TorusVertex w h × Bool) :
    Σ x : TorusVertex w h × Bool, (checkerboardTorus w h).Path x x :=
  match p with
  | (v, false) => ⟨(v, false), upPlaquette v⟩
  | (v, true) => ⟨(v, false), rightPlaquette v⟩

/-! ### Configurations -/

/-- The identification of `ℤˣ = {±1}` with the group `ToricCodeGroup = Multiplicative (ZMod 2)`
of TNLean. -/
def unitsMulEquiv : ℤˣ ≃* ToricCodeGroup where
  toFun u := if u = 1 then 1 else Multiplicative.ofAdd 1
  invFun a := if a = 1 then 1 else -1
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-- The configuration of the edge spins of TNLean's toric code attached to a configuration of
the checkerboard lattice: the spins `(g₁, g₂, g₃, g₄)` at the site `v` are the links
`(v, 0), …, (v, 3)`. -/
def checkerboardConfig (g : TorusVertex w h × Fin 4 → ℤˣ) :
    TorusVertex w h → ToricCodeGroup × ToricCodeGroup × ToricCodeGroup × ToricCodeGroup :=
  fun v ↦ (unitsMulEquiv (g (v, 0)), unitsMulEquiv (g (v, 1)), unitsMulEquiv (g (v, 2)),
    unitsMulEquiv (g (v, 3)))

/-- The configurations of the checkerboard lattice are the configurations of TNLean's toric
code. -/
def checkerboardConfigEquiv : (TorusVertex w h × Fin 4 → ℤˣ) ≃
    (TorusVertex w h → ToricCodeGroup × ToricCodeGroup × ToricCodeGroup × ToricCodeGroup) where
  toFun := checkerboardConfig
  invFun σ e := unitsMulEquiv.symm (![(σ e.1).1, (σ e.1).2.1, (σ e.1).2.2.1, (σ e.1).2.2.2] e.2)
  left_inv g := funext fun e ↦ by
    obtain ⟨v, i⟩ := e
    fin_cases i <;> simp [checkerboardConfig]
  right_inv σ := funext fun v ↦ by simp [checkerboardConfig]

/-! ### Bond compatibility is flatness -/

private theorem units_up_iff : ∀ a b c d : ℤˣ, (d * c = a * b ↔ a * d⁻¹ * c * b⁻¹ = 1) := by
  decide

private theorem units_inv_iff : ∀ a b c d : ℤˣ,
    (a⁻¹ * b⁻¹ * c⁻¹ * d⁻¹ = 1 ↔ a * b⁻¹ * c * d⁻¹ = 1) := by
  decide

/-- **The bond constraints of TNLean's primal toric-code tensor are the flatness of the
checkerboard lattice**: a configuration of edge spins is compatible on every bond exactly when
the holonomy of every plaquette is trivial. -/
theorem isToricCodeBondCompatible_checkerboardConfig_iff (g : TorusVertex w h × Fin 4 → ℤˣ) :
    IsToricCodeBondCompatible (checkerboardConfig g) ↔
      ∀ p, fluxMap (checkerboardTorus w h) checkerboardPlaquette g p = 1 := by
  simp only [IsToricCodeBondCompatible, quantumDoublePrimalLabels, checkerboardConfig,
    fluxMap, Prod.forall, Bool.forall_bool, checkerboardPlaquette, holonomy_upPlaquette,
    holonomy_rightPlaquette, ← map_mul, ← map_inv, unitsMulEquiv.injective.eq_iff,
    units_up_iff]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ by rw [and_comm, units_inv_iff]

/-! ### The seam fluxes are windings -/

private theorem toricCodeGroup_inv : ∀ x : ToricCodeGroup, x⁻¹ = x := by
  decide

variable [NeZero w] [NeZero h]

/-- The seam fluxes of TNLean's toric code, read on the checkerboard lattice: the product of
`g₁ g₂` over the sites of the row `y = -1` and of `g₂⁻¹ g₃` over the sites of the column
`x = -1`. -/
def checkerboardSeam (g : TorusVertex w h × Fin 4 → ℤˣ) : ℤˣ × ℤˣ :=
  (∏ v : TorusVertex w h, if v.2 + 1 = 0 then g (v, 0) * g (v, 1) else 1,
    ∏ v : TorusVertex w h, if v.1 + 1 = 0 then (g (v, 1))⁻¹ * g (v, 2) else 1)

theorem toricCodeSeamFlux_checkerboardConfig (g : TorusVertex w h × Fin 4 → ℤˣ) :
    toricCodeSeamFlux (checkerboardConfig g) =
      Prod.map unitsMulEquiv unitsMulEquiv (checkerboardSeam g) := by
  simp only [toricCodeSeamFlux, checkerboardSeam, Prod.map, map_prod]
  refine Prod.ext (prod_congr rfl fun v _ ↦ ?_) (prod_congr rfl fun v _ ↦ ?_) <;>
    split_ifs <;> simp [quantumDoublePrimalLabels, checkerboardConfig, Int.units_inv_eq_self,
      toricCodeGroup_inv]

theorem checkerboardSeam_mul (g g' : TorusVertex w h × Fin 4 → ℤˣ) :
    checkerboardSeam (g * g') = checkerboardSeam g * checkerboardSeam g' := by
  refine Prod.ext ?_ ?_ <;>
    simp only [checkerboardSeam, Prod.fst_mul, Prod.snd_mul, ← prod_mul_distrib, Pi.mul_apply] <;>
    refine prod_congr rfl fun v _ ↦ ?_ <;> split_ifs
  · exact mul_mul_mul_comm _ _ _ _
  · exact (mul_one 1).symm
  · rw [mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  · exact (mul_one 1).symm

private theorem units_gauge₁ : ∀ a b c : ℤˣ, a * b⁻¹ * (a * c⁻¹) = b * c := by
  decide

private theorem units_gauge₂ : ∀ a b c : ℤˣ, (a * b⁻¹)⁻¹ * (a * c⁻¹) = c * b := by
  decide

/-- A product `Π_{P v} F (σ v) F v` over a set preserved by a permutation `σ` is trivial. -/
private theorem prod_ite_mul_self {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (F : ι → ℤˣ) (σ : ι ≃ ι) (hσ : ∀ v, P (σ v) ↔ P v) :
    ∏ v, (if P v then F (σ v) * F v else 1) = 1 := by
  rw [← prod_filter, prod_mul_distrib, prod_equiv σ (t := univ.filter P) (g := F)
    (fun v ↦ by simp [hσ]) (fun _ _ ↦ rfl), Int.units_mul_self]

/-- **The seam fluxes are gauge invariant.** -/
theorem checkerboardSeam_gaugeAct (k : TorusVertex w h × Bool → ℤˣ)
    (g : TorusVertex w h × Fin 4 → ℤˣ) :
    checkerboardSeam (GroupElement.gaugeAct (Λ := checkerboardTorus w h) k g) =
      checkerboardSeam g := by
  rw [gaugeAct_eq_mul (checkerboardTorus w h) k g, checkerboardSeam_mul, mul_eq_right]
  refine Prod.ext ?_ ?_
  · refine (prod_congr rfl fun v _ ↦ ?_).trans (prod_ite_mul_self (fun v ↦ v.2 + 1 = 0)
      (fun v ↦ k (v, true)) (Equiv.subRight ((1, 0) : TorusVertex w h)) fun v ↦ by simp)
    split_ifs
    · simp only [GroupElement.gaugeAct, checkerboardOffset, Pi.one_apply, mul_one]
      rw [units_gauge₁, Prod.mk_zero_zero, sub_zero]
      rfl
    · rfl
  · refine (prod_congr rfl fun v _ ↦ ?_).trans (prod_ite_mul_self (fun v ↦ v.1 + 1 = 0)
      (fun v ↦ k (v, true)) (Equiv.subRight ((0, 1) : TorusVertex w h)) fun v ↦ by simp)
    split_ifs
    · simp only [GroupElement.gaugeAct, checkerboardOffset, Pi.one_apply, mul_one]
      rw [units_gauge₂, Prod.mk_zero_zero, sub_zero]
      rfl
    · rfl

end Checkerboard

/-! ### The flat gauge-invariant states of a lattice -/

section Flat

variable {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x)

/-- **The coefficients of the gauge-invariant states fixed by every plaquette operator**: the
wave function vanishes off the configurations of trivial plaquette fluxes and is constant on
gauge orbits. On the square torus this is `LGT.Z2.mem_toricCodeGroundSpace_iff`. -/
theorem mem_physical_inf_iInf_ker_iff (ψ : StateSpace V E) :
    ψ ∈ (latticeSystem Λ).physical ⊓
        ⨅ p, LinearMap.ker ((latticeSystem Λ).wilsonLoop (plaq p).2 - 1) ↔
      (∀ c, (configBasis V E).repr ψ c ≠ 0 → ∀ p, fluxMap Λ plaq c.2 p = 1) ∧
        ∀ (k : V → ℤˣ) c, (configBasis V E).repr ψ
            (c.1, GroupElement.gaugeAct (Λ := Λ) k c.2) = (configBasis V E).repr ψ c := by
  simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    Module.End.one_apply, sub_eq_zero]
  rw [GaugeSystem.mem_physical_iff, GroupElement.gauge_invariant_iff, and_comm]
  refine and_congr_left' ?_
  have hW : ∀ p, (latticeSystem Λ).wilsonLoop (plaq p).2 ψ = ψ ↔
      ∀ c, (configBasis V E).repr ψ c ≠ 0 → fluxMap Λ plaq c.2 p = 1 := fun p ↦ by
    have := apply_eq_smul_iff_of_diag (configBasis V E)
      ((latticeSystem Λ).wilsonLoop (plaq p).2)
      (fun c ↦ ((((plaq p).2.holonomy c.2 : ℤˣ) : ℤ) : ℂ)) (fun c ↦ by
        obtain ⟨m, g⟩ := c
        obtain rfl : m = fun _ ↦ () := Subsingleton.elim _ _
        rw [tensorBasisBasis_apply]
        exact wilsonLoop_tensorBasis' Λ _ g) ψ 1
    rw [one_smul] at this
    rw [this]
    refine forall₂_congr fun c _ ↦ ?_
    rw [Int.cast_eq_one, Units.val_eq_one]
    rfl
  simp_rw [hW]
  exact forall_comm.trans (forall_congr' fun _ ↦ forall_comm)

end Flat

/-! ### TNLean's toric-code states in the gauge theory -/

section Transport

variable {w h : ℕ} [NeZero w] [NeZero h]

local notation "𝓢" => StateSpace (TorusVertex w h × Bool) (TorusVertex w h × Fin 4)

local notation "𝓒" =>
  TorusVertex w h → ToricCodeGroup × ToricCodeGroup × ToricCodeGroup × ToricCodeGroup

variable (w h) in
/-- **The transport of TNLean's wave functions to the gauge theory**: a function `f` of the
edge spins of TNLean's toric code gives the state `Σ_g f(σ(g)) |g⟩` of the `ℤ₂` gauge theory on
the checkerboard lattice, where `σ(g)` is `LGT.Z2.checkerboardConfig g`. -/
def checkerboardState : (𝓒 → ℂ) →ₗ[ℂ] 𝓢 :=
  (configBasis _ _).equivFun.symm.toLinearMap ∘ₗ
    LinearMap.funLeft ℂ ℂ (checkerboardConfig ∘ Prod.snd)

theorem configBasis_repr_checkerboardState (f : 𝓒 → ℂ)
    (c : (TorusVertex w h × Bool → Unit) × (TorusVertex w h × Fin 4 → ℤˣ)) :
    (configBasis _ _).repr (checkerboardState w h f) c = f (checkerboardConfig c.2) := by
  rw [checkerboardState, LinearMap.comp_apply, LinearEquiv.coe_coe, ← Module.Basis.coord_apply,
    Module.Basis.coord_equivFun_symm]
  rfl

/-- The transport is injective: every configuration of TNLean's edge spins comes from a
configuration of the gauge field. -/
theorem checkerboardState_injective : Function.Injective (checkerboardState w h) :=
  (configBasis _ _).equivFun.symm.injective.comp
    (LinearMap.funLeft_injective_of_surjective _ _ _ fun σ ↦
      ⟨(fun _ ↦ (), checkerboardConfigEquiv.symm σ), checkerboardConfigEquiv.apply_symm_apply σ⟩)

variable (w h) in
/-- **The gauge-invariant ground space of the toric code on the checkerboard lattice**: the
gauge-invariant states fixed by the Wilson loop of every plaquette. -/
abbrev checkerboardGroundSpace : Submodule ℂ 𝓢 :=
  (latticeSystem (checkerboardTorus w h)).physical ⊓ ⨅ p, LinearMap.ker
    ((latticeSystem (checkerboardTorus w h)).wilsonLoop (checkerboardPlaquette p).2 - 1)

/-- **TNLean's flux states are ground states of the gauge theory**: the transport of the
flux-resolved state `toricCodeFluxState q`, the indicator of the compatible edge-spin
configurations of seam flux `q`, is gauge invariant and fixed by every plaquette operator. -/
theorem checkerboardState_toricCodeFluxState_mem (q : ToricCodeGroup × ToricCodeGroup) :
    checkerboardState w h (toricCodeFluxState q) ∈ checkerboardGroundSpace w h := by
  classical
  rw [mem_physical_inf_iInf_ker_iff]
  simp only [configBasis_repr_checkerboardState, toricCodeFluxState_apply,
    isToricCodeBondCompatible_checkerboardConfig_iff, toricCodeSeamFlux_checkerboardConfig,
    fluxMap_gaugeAct, checkerboardSeam_gaugeAct]
  refine ⟨fun c hc ↦ ?_, fun _ _ ↦ trivial⟩
  by_contra hn
  exact hc (ite_eq_right_iff.mpr fun h ↦ (hn h.1).elim)

/-- **TNLean's primal toric-code states are ground states of the gauge theory**: the transport
of each of the four closures `toricCodeTorusState a b` of the primal tensor lies in the
gauge-invariant ground space of the checkerboard lattice. -/
theorem checkerboardState_toricCodeTorusState_mem (a b : ToricCodeGroup) :
    checkerboardState w h (toricCodeTorusState a b) ∈ checkerboardGroundSpace w h := by
  rw [show toricCodeTorusState a b = ∑ q : ToricCodeGroup × ToricCodeGroup,
      (toricCodeSeamCharacter a q.1 * toricCodeSeamCharacter b q.2) • toricCodeFluxState q from
    funext fun σ ↦ by simp [toricCodeTorusState_eq_sum_flux, Finset.sum_apply], map_sum]
  exact Submodule.sum_mem _ fun q _ ↦ by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (checkerboardState_toricCodeFluxState_mem q)

/-- The transported closures are linearly independent. -/
theorem linearIndependent_checkerboardState_toricCodeTorusState :
    LinearIndependent ℂ (fun p : ToricCodeGroup × ToricCodeGroup ↦
      checkerboardState w h (toricCodeTorusState p.1 p.2)) :=
  linearIndependent_toricCodeTorusState.map' _
    (LinearMap.ker_eq_bot.mpr checkerboardState_injective)

/-- **The topological degeneracy, from TNLean**: the gauge-invariant ground space of the toric
code on the checkerboard lattice has dimension at least four, the four transported closures of
TNLean's primal tensor being linearly independent ground states. -/
theorem four_le_finrank_checkerboardGroundSpace :
    4 ≤ Module.finrank ℂ (checkerboardGroundSpace w h) := by
  have : Module.Finite ℂ 𝓢 := Module.Finite.of_basis (configBasis _ _)
  have hli : LinearIndependent ℂ (fun p : ToricCodeGroup × ToricCodeGroup ↦
      (⟨_, checkerboardState_toricCodeTorusState_mem (w := w) (h := h) p.1 p.2⟩ :
        checkerboardGroundSpace w h)) :=
    LinearIndependent.of_comp (checkerboardGroundSpace w h).subtype
      linearIndependent_checkerboardState_toricCodeTorusState
  have := hli.fintype_card_le_finrank
  simpa using this

end Transport

end Z2

end LGT

end
