/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Orbits
import LGTLean.Rep.Basic

/-!
# The magnetic limit of a pure gauge theory: the quantum double

For a finite gauge group `G`, links in the group-element basis and a family of plaquettes
(closed paths `ℓ_p`), every function `f` of the plaquette holonomy gives an operator diagonal in
the group-element basis, `|g⟩ ↦ f(hol_{ℓ_p} g) |g⟩`. For a class function this is the form
`Σ_C f(C) Π_{C,p}` of the magnetic term `discmag`, with `Π_{C,p}` the projection onto the states
whose plaquette holonomy lies in the conjugacy class `C`; the Wilson loop in a representation `D`
is the case `f = χ_D`. The case of the delta function at the identity is the flatness projector
`Π_{1,p}`, the plaquette term of Kitaev's quantum double model; it is `1/|G|` times the Wilson
loop in the regular representation, whose character is `|G|` at the identity and `0` elsewhere.

The ground space of the quantum double in the gauge-invariant sector consists of the
gauge-invariant states fixed by every `Π_{1,p}`. Its states are exactly the wave functions that
vanish off the flat configurations (trivial holonomy around every plaquette) and are constant on
gauge orbits; hence the ground space is the space of functions on the gauge orbits of flat
configurations, and its dimension is the number of these orbits. On the square torus that number
is computed in `LGTLean/Models/PureGauge/QuantumDoubleTorus.lean`.

Sources: Zohar and Burrello, arXiv:1409.3085v2, `mag` (lines 387–390), the character of the
regular representation (line 584), `HB` and `discmag` (lines 586–601), and lines 603–605:
for a finite group the ground state of the magnetic Hamiltonian in the gauge-invariant sector
without matter is that of Kitaev's quantum double model, whose plaquette term is the projector
`Π_{1,p}` onto the identity. The description of the ground space by flat configurations modulo
gauge is not stated there; it is the standard description of the ground space of the quantum
double (A. Yu. Kitaev, Ann. Phys. 303 (2003) 2, Section 4), proved here. The identification of
this space with the gauge-invariant ground space of the Kogut–Susskind magnetic term `H_B`
itself, for a representation whose character attains its dimension only at the identity
(line 601), is in `LGTLean/Models/PureGauge/MagneticGroundSpace.lean`.

## Main definitions

* `LGT.GroupElement.holonomyOp` — the operator `|g⟩ ↦ f(hol_ℓ g) |g⟩` of a function of the
  holonomy of a closed path.
* `LGT.GroupElement.classProjector` — the projection `Π_{C,p}` onto a conjugacy class.
* `LGT.GroupElement.flatProjector` — the projection `Π_{1,p}` onto trivial holonomy.
* `LGT.GroupElement.regularRep` — the regular representation by permutation matrices.
* `LGT.GroupElement.quantumDoubleGroundSpace` — the gauge-invariant states fixed by every
  `Π_{1,p}`.
* `LGT.GroupElement.IsFlat` — trivial holonomy around every plaquette.
* `LGT.GroupElement.FlatOrbit` — the gauge orbits of flat configurations.
* `LGT.GroupElement.quantumDoubleGroundEquiv` — the ground space as the functions on these
  orbits.

## Main results

* `LGT.GroupElement.holonomyOp_eq_sum_classProjector` — `Σ_C f(C) Π_{C,p}` (`discmag`).
* `LGT.GroupElement.holonomyOp_reverse` — reversing the path inverts the holonomy.
* `LGT.GroupElement.wilsonLoop_eq_holonomyOp` — a Wilson loop is the operator of the character.
* `LGT.GroupElement.card_smul_flatProjector` — `|G| Π_{1,p}` is the Wilson loop in the regular
  representation.
* `LGT.GroupElement.mem_quantumDoubleGroundSpace_iff` — the ground states are the wave functions
  supported on flat configurations and constant on gauge orbits.
* `LGT.GroupElement.finrank_quantumDoubleGroundSpace` — the dimension of the ground space is the
  number of gauge orbits of flat configurations.
* `LGT.GroupElement.quantumDoubleGroundSpace_eq_eigenspace` — the ground space is the
  gauge-invariant eigenspace of `Σ_p Π_{1,p}` at its largest eigenvalue, the number of
  plaquettes.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace GroupElement

section Operators

variable (𝕜 : Type*) [CommRing 𝕜] (G : Type*) [Group G] (V E : Type*) [Finite V] [Finite E]

/-- The state space of a pure gauge theory with links in the group-element basis. -/
abbrev PureState : Type _ :=
  (⨂[𝕜] _ : V, (Unit →₀ 𝕜)) ⊗[𝕜] (⨂[𝕜] _ : E, (G →₀ 𝕜))

/-- The group-element basis of the pure gauge theory, indexed by the trivial matter
configuration and a configuration of group elements on the links. -/
abbrev pureBasis : Module.Basis ((V → Unit) × (E → G)) 𝕜 (PureState 𝕜 G V E) :=
  tensorBasisBasis 𝕜 (fun _ : V ↦ Unit) (fun _ : E ↦ G)

variable {𝕜 G V E} {Λ : Lattice V E}

/-- The operator of a function `f` of the holonomy of a closed path `ℓ`, diagonal in the
group-element basis: `|g⟩ ↦ f(hol_ℓ g) |g⟩`. For a class function `f` this is
`Σ_C f(C) Π_{C,p}` (`LGT.GroupElement.holonomyOp_eq_sum_classProjector`), the form of the
magnetic term in arXiv:1409.3085v2, `discmag`, lines 594–599. -/
def holonomyOp {x : V} (ℓ : Λ.Path x x) (f : G → 𝕜) : Module.End 𝕜 (PureState 𝕜 G V E) :=
  (pureBasis 𝕜 G V E).constr 𝕜 fun p ↦ f (ℓ.holonomy p.2) • pureBasis 𝕜 G V E p

theorem holonomyOp_pureBasis {x : V} (ℓ : Λ.Path x x) (f : G → 𝕜)
    (p : (V → Unit) × (E → G)) :
    holonomyOp ℓ f (pureBasis 𝕜 G V E p) = f (ℓ.holonomy p.2) • pureBasis 𝕜 G V E p :=
  Module.Basis.constr_basis _ _ _ _

theorem holonomyOp_tensorBasis {x : V} (ℓ : Λ.Path x x) (f : G → 𝕜) (m : V → Unit)
    (g : E → G) :
    holonomyOp ℓ f (tensorBasis 𝕜 m g) = f (ℓ.holonomy g) • tensorBasis 𝕜 m g := by
  simpa using holonomyOp_pureBasis ℓ f (m, g)

theorem repr_holonomyOp {x : V} (ℓ : Λ.Path x x) (f : G → 𝕜) (ψ : PureState 𝕜 G V E)
    (p : (V → Unit) × (E → G)) :
    (pureBasis 𝕜 G V E).repr (holonomyOp ℓ f ψ) p =
      f (ℓ.holonomy p.2) * (pureBasis 𝕜 G V E).repr ψ p :=
  Module.Basis.repr_apply_eq_mul_of_apply_eq_smul _ _ _ (holonomyOp_pureBasis ℓ f) ψ p

/-- The operator of a function `f` of the holonomy of the reversed path is the operator of
`h ↦ f(h⁻¹)`. -/
theorem holonomyOp_reverse {x : V} (ℓ : Λ.Path x x) (f : G → 𝕜) :
    holonomyOp ℓ.reverse f = holonomyOp ℓ fun h ↦ f h⁻¹ :=
  (pureBasis 𝕜 G V E).ext fun p ↦ by
    rw [holonomyOp_pureBasis, holonomyOp_pureBasis, Lattice.Path.holonomy_reverse]

omit [Group G] in
variable [Finite G] in
theorem pureBasis_repr_equivFun_symm (c : (V → Unit) × (E → G) → 𝕜)
    (p : (V → Unit) × (E → G)) :
    (pureBasis 𝕜 G V E).repr ((pureBasis 𝕜 G V E).equivFun.symm c) p = c p := by
  rw [← Module.Basis.coord_apply, Module.Basis.coord_equivFun_symm]

/-- The projection `Π_{C,p}` onto the states whose holonomy around `ℓ` lies in the conjugacy
class `C`. Source: arXiv:1409.3085v2, `discmag`, with the definition in
lines 598–599. -/
def classProjector {x : V} (ℓ : Λ.Path x x) (C : ConjClasses G) :
    Module.End 𝕜 (PureState 𝕜 G V E) :=
  holonomyOp ℓ fun h ↦ by classical exact if ConjClasses.mk h = C then 1 else 0

/-- **The magnetic term in the form `discmag`**: the operator of a class function of the
plaquette holonomy is `Σ_C f(C) Π_{C,p}`. Source: arXiv:1409.3085v2, `discmag`, lines
594–599. -/
theorem holonomyOp_eq_sum_classProjector [Fintype (ConjClasses G)] {x : V} (ℓ : Λ.Path x x)
    (f : ConjClasses G → 𝕜) :
    holonomyOp ℓ (f ∘ ConjClasses.mk) = ∑ C, f C • classProjector ℓ C := by
  classical
  refine (pureBasis 𝕜 G V E).ext fun p ↦ ?_
  simp only [holonomyOp_pureBasis, LinearMap.sum_apply, LinearMap.smul_apply, classProjector,
    smul_smul, Function.comp_apply, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq]

variable [DecidableEq G]

/-- **The flatness projector** `Π_{1,p}` onto the states with trivial holonomy around `ℓ`, the
plaquette term of the quantum double model. Source: arXiv:1409.3085v2, lines 603–605. -/
def flatProjector {x : V} (ℓ : Λ.Path x x) : Module.End 𝕜 (PureState 𝕜 G V E) :=
  holonomyOp ℓ fun h : G ↦ if h = 1 then 1 else 0

theorem flatProjector_tensorBasis {x : V} (ℓ : Λ.Path x x) (m : V → Unit) (g : E → G) :
    flatProjector ℓ (tensorBasis 𝕜 m g) =
      (if ℓ.holonomy g = 1 then 1 else 0 : 𝕜) • tensorBasis 𝕜 m g :=
  holonomyOp_tensorBasis ℓ _ m g

/-- The flatness projector is the projection onto the conjugacy class of the identity, whose
only element is the identity. -/
theorem flatProjector_eq_classProjector {x : V} (ℓ : Λ.Path x x) :
    flatProjector (𝕜 := 𝕜) (G := G) ℓ = classProjector ℓ (ConjClasses.mk 1) := by
  refine congrArg (holonomyOp ℓ) (funext fun h ↦ ?_)
  by_cases hh : h = 1 <;> simp [hh, ConjClasses.mk_eq_mk_iff_isConj]

/-- `Π_{1,p}` is idempotent. -/
theorem flatProjector_mul_self {x : V} (ℓ : Λ.Path x x) :
    flatProjector (𝕜 := 𝕜) (G := G) ℓ * flatProjector ℓ = flatProjector ℓ := by
  refine (pureBasis 𝕜 G V E).ext fun p ↦ ?_
  rw [mul_apply_eq_comp]
  simp only [flatProjector, holonomyOp_pureBasis, map_smul, smul_smul]
  split_ifs <;> simp

/-- A vector is fixed by `Π_{1,p}` exactly when its wave function vanishes on every
configuration whose holonomy around `ℓ` is not trivial. -/
theorem flatProjector_apply_eq_self_iff {x : V} (ℓ : Λ.Path x x) (ψ : PureState 𝕜 G V E) :
    flatProjector ℓ ψ = ψ ↔
      ∀ p, (pureBasis 𝕜 G V E).repr ψ p ≠ 0 → ℓ.holonomy p.2 = 1 := by
  rw [← (pureBasis 𝕜 G V E).repr.injective.eq_iff, Finsupp.ext_iff]
  refine forall_congr' fun p ↦ ?_
  rw [flatProjector, repr_holonomyOp]
  by_cases h : ℓ.holonomy p.2 = 1
  · simp [h]
  · simp only [h, ite_false, zero_mul, imp_false, not_not]
    exact eq_comm

end Operators

section Wilson

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Finite V] [Finite E] {Λ : Lattice V E}

/-- **A Wilson loop is the operator of the character of the holonomy**: in the representation
`D`, `W_ℓ = Σ_C χ_D(C) Π_{C,p}`. Source: arXiv:1409.3085v2, `HB` and `discmag`, lines
586–601. -/
theorem wilsonLoop_eq_holonomyOp (D : G →* Matrix n n 𝕜) {x : V} (ℓ : Λ.Path x x) :
    (pureSystem (𝕜 := 𝕜) D Λ).wilsonLoop ℓ = holonomyOp ℓ fun h ↦ (D h).trace :=
  (pureBasis 𝕜 G V E).ext fun p ↦ by
    rw [holonomyOp_pureBasis, tensorBasisBasis_apply]
    exact wilsonLoop_tensorBasis Λ _ ℓ p.1 p.2

variable (𝕜 G) [Fintype G] [DecidableEq G]

/-- The regular representation of a finite group by permutation matrices: `g` sends the basis
vector `b` to `g b`. -/
def regularRep : G →* Matrix G G 𝕜 where
  toFun g := Matrix.of fun a b ↦ if a = g * b then 1 else 0
  map_one' := by
    ext a b
    simp [Matrix.one_apply]
  map_mul' g h := by
    ext a c
    simp only [Matrix.of_apply, Matrix.mul_apply, mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq', mul_assoc]

/-- **The character of the regular representation** is `|G|` at the identity and `0` elsewhere.
Source: arXiv:1409.3085v2, line 584. -/
theorem trace_regularRep (g : G) :
    (regularRep 𝕜 G g).trace = if g = 1 then (Fintype.card G : 𝕜) else 0 := by
  simp only [Matrix.trace, Matrix.diag, regularRep, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.of_apply, right_eq_mul]
  split_ifs <;> simp

variable {𝕜 G}

/-- **The flatness projector is `1/|G|` times the Wilson loop in the regular representation**,
`Π_{1,p} = (1/|G|) Σ_J d_J W_p^J`, since the regular representation contains every irreducible
representation `J` with multiplicity `d_J`. Source: arXiv:1409.3085v2, line 584 and
lines 603–605. -/
theorem card_smul_flatProjector {x : V} (ℓ : Λ.Path x x) :
    (Fintype.card G : 𝕜) • flatProjector ℓ =
      (pureSystem (𝕜 := 𝕜) (regularRep 𝕜 G) Λ).wilsonLoop ℓ := by
  rw [wilsonLoop_eq_holonomyOp]
  refine (pureBasis 𝕜 G V E).ext fun p ↦ ?_
  rw [LinearMap.smul_apply, flatProjector, holonomyOp_pureBasis, holonomyOp_pureBasis,
    trace_regularRep, smul_smul]
  split_ifs <;> simp

end Wilson

section GroundSpace

variable (𝕜 : Type*) [CommRing 𝕜] {G : Type*} [Group G] {V E : Type*} (Λ : Lattice V E)

/-- Gauge equivalence of configurations of group elements on the links. -/
def gaugeSetoid : Setoid (E → G) where
  r g g' := ∃ k : V → G, gaugeAct (Λ := Λ) k g = g'
  iseqv :=
    { refl g := ⟨1, gaugeAct_one g⟩
      symm := by
        rintro g _ ⟨k, rfl⟩
        exact ⟨k⁻¹, by rw [gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]⟩
      trans := by
        rintro g _ _ ⟨k, rfl⟩ ⟨k', rfl⟩
        exact ⟨k' * k, by rw [gaugeAct_gaugeAct]⟩ }

variable {Λ} {P : Type*} (plaq : P → Σ x : V, Λ.Path x x)

/-- A configuration is flat when its holonomy around every plaquette is trivial. -/
def IsFlat (g : E → G) : Prop :=
  ∀ i, (plaq i).2.holonomy g = 1

/-- Flatness is gauge invariant. -/
theorem isFlat_gaugeAct_iff (k : V → G) (g : E → G) :
    IsFlat plaq (gaugeAct (Λ := Λ) k g) ↔ IsFlat plaq g := by
  refine forall_congr' fun i ↦ ?_
  rw [holonomy_gaugeAct, mul_inv_eq_one, mul_eq_left]

variable (G Λ) in
/-- The gauge orbits of flat configurations. -/
abbrev FlatOrbit : Type _ :=
  Quotient ((gaugeSetoid (G := G) Λ).comap (Subtype.val : {g : E → G // IsFlat plaq g} → _))

variable [DecidableEq G] [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]

variable (G Λ) in
/-- **The ground space of the quantum double in the gauge-invariant sector**: the gauge-invariant
states fixed by the flatness projector `Π_{1,p}` of every plaquette. The gauge-invariant subspace
does not depend on the representation of the link variables
(`LGT.GroupElement.physical_pureSystem`); it is taken here for the trivial one. Source:
arXiv:1409.3085v2, lines 603–605. -/
def quantumDoubleGroundSpace : Submodule 𝕜 (PureState 𝕜 G V E) :=
  (pureSystem (𝕜 := 𝕜) (1 : G →* Matrix Unit Unit 𝕜) Λ).physical ⊓
    ⨅ i, LinearMap.ker (flatProjector (plaq i).2 - 1)

omit [DecidableEq G] in
/-- The gauge-invariant subspace of the pure gauge theory does not depend on the representation
of the link variables. -/
theorem physical_pureSystem {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] (D : G →* Matrix n n 𝕜) (D' : G →* Matrix n' n' 𝕜) :
    (pureSystem (𝕜 := 𝕜) D Λ).physical = (pureSystem (𝕜 := 𝕜) D' Λ).physical := by
  ext ψ
  rw [GaugeSystem.mem_physical_iff, GaugeSystem.mem_physical_iff, gauge_invariant_iff,
    gauge_invariant_iff]

theorem quantumDoubleGroundSpace_eq {n : Type*} [Fintype n] [DecidableEq n]
    (D : G →* Matrix n n 𝕜) :
    quantumDoubleGroundSpace 𝕜 G Λ plaq = (pureSystem (𝕜 := 𝕜) D Λ).physical ⊓
      ⨅ i, LinearMap.ker (flatProjector (plaq i).2 - 1) := by
  rw [quantumDoubleGroundSpace, physical_pureSystem 𝕜 _ D]

/-- **The coefficients of the ground states of the quantum double**: a state lies in the
gauge-invariant ground space exactly when its wave function vanishes off the flat
configurations and is constant on gauge orbits. -/
theorem mem_quantumDoubleGroundSpace_iff (ψ : PureState 𝕜 G V E) :
    ψ ∈ quantumDoubleGroundSpace 𝕜 G Λ plaq ↔
      (∀ p, (pureBasis 𝕜 G V E).repr ψ p ≠ 0 → IsFlat plaq p.2) ∧
        ∀ (k : V → G) p, (pureBasis 𝕜 G V E).repr ψ (p.1, gaugeAct (Λ := Λ) k p.2) =
          (pureBasis 𝕜 G V E).repr ψ p := by
  simp only [quantumDoubleGroundSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero, flatProjector_apply_eq_self_iff,
    GaugeSystem.mem_physical_iff, gauge_invariant_iff]
  rw [and_comm]
  refine and_congr_left' ⟨fun h p hp i ↦ h i p hp, fun h i p hp ↦ h p hp i⟩

/-- The coefficients `Σ_{g flat} f([g]) |g⟩` of the ground state attached to a function `f` on
the gauge orbits of flat configurations. -/
def groundCoeff (f : FlatOrbit G Λ plaq → 𝕜) (p : (V → Unit) × (E → G)) : 𝕜 :=
  by classical exact if h : IsFlat plaq p.2 then f ⟦⟨p.2, h⟩⟧ else 0

variable [Finite G]

theorem equivFun_symm_groundCoeff_mem (f : FlatOrbit G Λ plaq → 𝕜) :
    (pureBasis 𝕜 G V E).equivFun.symm (groundCoeff 𝕜 plaq f) ∈
      quantumDoubleGroundSpace 𝕜 G Λ plaq := by
  classical
  rw [mem_quantumDoubleGroundSpace_iff]
  simp only [pureBasis_repr_equivFun_symm]
  refine ⟨fun p hp ↦ ?_, fun k p ↦ ?_⟩
  · by_contra h
    exact hp (by simp [groundCoeff, h])
  · simp only [groundCoeff]
    by_cases h : IsFlat plaq p.2
    · simp only [h, (isFlat_gaugeAct_iff plaq k p.2).mpr h, dite_true]
      exact congrArg f (Quotient.sound ⟨k⁻¹, by
        change gaugeAct k⁻¹ (gaugeAct k p.2) = p.2
        rw [gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]⟩)
    · simp [h, isFlat_gaugeAct_iff plaq k p.2]

variable (G Λ) in
/-- **The gauge-invariant ground space of the quantum double is the space of functions on the
gauge orbits of flat configurations**: a ground state is determined by its coefficients on one
representative of every orbit. -/
def quantumDoubleGroundEquiv : quantumDoubleGroundSpace 𝕜 G Λ plaq ≃ₗ[𝕜] (FlatOrbit G Λ plaq → 𝕜)
    where
  toFun ψ o := (pureBasis 𝕜 G V E).repr ψ (fun _ ↦ (), o.out.val)
  map_add' _ _ := by
    ext
    simp
  map_smul' _ _ := by
    ext
    simp
  invFun f := ⟨(pureBasis 𝕜 G V E).equivFun.symm (groundCoeff 𝕜 plaq f),
    equivFun_symm_groundCoeff_mem 𝕜 plaq f⟩
  left_inv ψ := by
    classical
    obtain ⟨hflat, hgauge⟩ := (mem_quantumDoubleGroundSpace_iff 𝕜 plaq ψ.val).mp ψ.property
    refine Subtype.ext ((pureBasis 𝕜 G V E).ext_elem fun p ↦ ?_)
    simp only [pureBasis_repr_equivFun_symm, groundCoeff]
    split_ifs with h
    · obtain ⟨m, g⟩ := p
      obtain rfl : m = fun _ ↦ () := Subsingleton.elim _ _
      obtain ⟨k, hk⟩ : (gaugeSetoid Λ).r (Quotient.out (⟦⟨g, h⟩⟧ : FlatOrbit G Λ plaq)).val g :=
        Quotient.mk_out (s := (gaugeSetoid (G := G) Λ).comap Subtype.val) ⟨g, h⟩
      dsimp only
      refine (hgauge k (fun _ ↦ (), _)).symm.trans ?_
      rw [hk]
    · by_contra hne
      exact h (hflat p (Ne.symm hne))
  right_inv f := by
    classical
    funext o
    change (pureBasis 𝕜 G V E).repr ((pureBasis 𝕜 G V E).equivFun.symm
      (groundCoeff 𝕜 plaq f)) _ = _
    simp only [pureBasis_repr_equivFun_symm, groundCoeff, o.out.property, dite_true]
    exact congrArg f (Quotient.out_eq o)

variable (G Λ) in
/-- **The dimension of the gauge-invariant ground space of the quantum double is the number of
gauge orbits of flat configurations.** Source: arXiv:1409.3085v2, lines 603–605, for the
identification of the ground space with that of the quantum double. -/
theorem finrank_quantumDoubleGroundSpace [Nontrivial 𝕜] :
    Module.finrank 𝕜 (quantumDoubleGroundSpace 𝕜 G Λ plaq) = Nat.card (FlatOrbit G Λ plaq) := by
  have : Fintype (FlatOrbit G Λ plaq) := Fintype.ofFinite _
  rw [(quantumDoubleGroundEquiv 𝕜 G Λ plaq).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

omit [Finite G] in
/-- **The ground space of the quantum double Hamiltonian** `-Σ_p Π_{1,p}` in the gauge-invariant
sector: the gauge-invariant eigenspace of `Σ_p Π_{1,p}` at its largest eigenvalue, the number of
plaquettes, is `LGT.GroupElement.quantumDoubleGroundSpace`. Source: arXiv:1409.3085v2, lines
603–605. -/
theorem quantumDoubleGroundSpace_eq_eigenspace [Fintype P] [IsDomain 𝕜] [CharZero 𝕜] :
    quantumDoubleGroundSpace 𝕜 G Λ plaq =
      (pureSystem (𝕜 := 𝕜) (1 : G →* Matrix Unit Unit 𝕜) Λ).physical ⊓
        Module.End.eigenspace (∑ i, flatProjector (plaq i).2) (Fintype.card P : 𝕜) := by
  classical
  ext ψ
  simp only [quantumDoubleGroundSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero, flatProjector_apply_eq_self_iff,
    Module.End.mem_eigenspace_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [← (pureBasis 𝕜 G V E).repr.injective.eq_iff, Finsupp.ext_iff]
  simp only [LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply, flatProjector,
    repr_holonomyOp, map_smul, Finsupp.smul_apply, smul_eq_mul, ← Finset.sum_mul,
    Finset.sum_boole]
  refine ⟨fun h p ↦ ?_, fun h i p hp ↦ ?_⟩
  · by_cases hp : (pureBasis 𝕜 G V E).repr ψ p = 0
    · simp [hp]
    · rw [Finset.filter_true_of_mem fun i _ ↦ h i p hp, Finset.card_univ]
  · have := mul_right_cancel₀ hp (h p)
    rw [Nat.cast_inj, ← Finset.card_univ, Finset.card_filter_eq_iff] at this
    exact this i (Finset.mem_univ _)

end GroundSpace

end GroupElement

end LGT

end
