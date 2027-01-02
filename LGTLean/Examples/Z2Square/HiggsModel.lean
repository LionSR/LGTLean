/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.WilsonLoops
import LGTLean.Realization.GroupElementMatter

/-!
# The `ℤ₂` gauge theory with Higgs matter in the unitary gauge

On a finite graph with a family of closed paths `p`, a qubit `σ` at every vertex and a qubit
`(X, Z)` on every link. The Hamiltonian

`H_H = κ Σ_e (1 - X_e) - β Σ_p W_p - J Σ_v σ^x_v - h Σ_e σ^z_{src e} Z_e σ^z_{dst e}`

is a Kogut–Susskind Hamiltonian with matter: electric terms, magnetic terms, a mass term for the
charges, and the hopping of the charges along the links. The states of the theory are the
gauge-invariant ones, `σ^x_v A_v Ψ = Ψ` for every vertex `v`, with `A_v` the product of the `X_e` at
`v`. Here `ℤ₂` is written as `{±1}`, as in the other files on the pure theory in this directory; the
same matter with `ℤ₂` written additively is that of `LGTLean/Examples/Z2GaugeHiggs.lean`.

* `LGT.Z2.higgsSystem`, `LGT.Z2.higgsCouplings` — the gauge system and the couplings.
* `LGT.Z2.higgsFun_hamiltonian` — the Hamiltonian on the wave functions `Ψ(m, g)`.
* `LGT.Z2.unitaryGauge` — the map `(U φ)(m, g) = φ(m · g)` from all states of the links to the
  states of the theory with matter, `m · g` the gauge transformation of `g` by `m`.
* `LGT.Z2.range_unitaryGauge` — **its image is the space of the gauge-invariant states**;
  `LGT.Z2.sum_norm_sq_unitaryGauge` — it is an isometry up to the factor `2^{|V|/2}`.
* `LGT.Z2.hamiltonian_unitaryGauge` — **it carries `H_H` to**
  `κ Σ_e (1 - X_e) - β Σ_p W_p - J Σ_v A_v - h Σ_e Z_e` (`LGT.Z2.linkFieldHamiltonian`) **on all
  states of the links**: the charge at `v` is `A_v`, and the hopping is `Z_e`.

So a theorem on the second Hamiltonian, without a Gauss law, is a theorem on the gauge theory with
dynamical charges.
-/

open Matrix (signOn)
open scoped TensorProduct
open ManyBody Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement ProductVacuum

variable {V E P : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)

/-! ### The gauge system and the couplings -/

/-- **The `ℤ₂` gauge theory with Higgs matter** on a graph: a qubit at every vertex, on which the
gauge group acts by the flip, and links in the basis of the group elements. -/
abbrev higgsSystem := GroupElement.system (𝕜 := ℂ) (XM := fun _ : V ↦ ℤˣ) Λ
  fun _ ↦ higgsMatter sign ()

variable (V E) in
/-- The states of the matter and the links. -/
abbrev HiggsSpace := (⨂[ℂ] _ : V, (ℤˣ →₀ ℂ)) ⊗[ℂ] (⨂[ℂ] _ : E, (ℤˣ →₀ ℂ))

/-- **The couplings of the `ℤ₂` theory with Higgs matter**: `κ (1 - X)` on every link, `-β W_p` for
every plaquette, the mass term `-J σ^x` at every vertex, and the hopping `-h σ^z Z σ^z` along every
link. -/
def higgsCouplings (plaq : P → Σ x : V, Λ.Path x x) (κ β J h : ℂ) :
    (higgsSystem Λ).KogutSusskind P E where
  electric _ := κ • GroupElement.electric ℂ electricFunction
  electric_mem _ := Subalgebra.smul_mem _
    (GroupElement.electric_mem_invariants sign _ fun g k ↦ by rw [mul_inv_cancel_comm]) _
  mass _ := -J • flip
  mass_mem _ := Subalgebra.smul_mem _ ((Matter.mem_invariants_iff _).2 fun g ↦ by
    change leftHom ℂ ℤˣ g * leftHom ℂ ℤˣ (-1) = leftHom ℂ ℤˣ (-1) * leftHom ℂ ℤˣ g
    rw [← map_mul, ← map_mul, mul_comm]) _
  plaquette := plaq
  plaquetteCoupling _ := -β
  hop e := ⟨Λ.src e, Λ.dst e, .forward e (.nil _)⟩
  hopCoupling _ := -h

/-! ### The wave functions -/

variable [Fintype V] [Fintype E]

variable (V E) in
/-- The basis of the configurations of matter and links. -/
abbrev higgsBasis : Module.Basis ((V → ℤˣ) × (E → ℤˣ)) ℂ (HiggsSpace V E) :=
  tensorBasisBasis ℂ (fun _ : V ↦ ℤˣ) (fun _ : E ↦ ℤˣ)

/-- The flip of a link on a basis state of matter and links. -/
theorem higgs_flip_link (e : E) (m : V → ℤˣ) (g : E → ℤˣ) :
    (higgsSystem Λ).linkEmb e flip (tensorBasis ℂ m g) =
      tensorBasis ℂ m (g * Pi.mulSingle e (-1)) := by
  rw [GaugeSystem.tensor_linkEmb_tensorBasis Λ _ _ e flip m g (-1 * g e) 1
    (by rw [GroupElement.leftHom_single]), one_smul]
  congr 1
  funext e'
  by_cases h : e' = e
  · subst h
    simp [mul_comm]
  · simp [h]

/-- The flip of the matter at a vertex on a basis state. -/
theorem higgs_flip_matter (v : V) (m : V → ℤˣ) (g : E → ℤˣ) :
    (higgsSystem Λ).matterEmb v flip (tensorBasis ℂ m g) =
      tensorBasis ℂ (m * Pi.mulSingle v (-1)) g := by
  rw [GaugeSystem.tensor_matterEmb_tensorBasis Λ _ _ v flip m g (-1 * m v) 1
    (by rw [GroupElement.leftHom_single]), one_smul]
  congr 1
  funext v'
  by_cases h : v' = v
  · subst h
    simp [mul_comm]
  · simp [h]

/-- The Wilson loop of `q` multiplies a basis state by the holonomy of `q`. -/
theorem higgs_wilsonLoop {x : V} (q : Λ.Path x x) (m : V → ℤˣ) (g : E → ℤˣ) :
    (higgsSystem Λ).wilsonLoop q (tensorBasis ℂ m g) =
      (((q.holonomy g : ℤˣ) : ℤ) : ℂ) • tensorBasis ℂ m g := by
  rw [GroupElement.wilsonLoop_tensorBasis, trace_sign]

theorem higgs_diag_matter (v : V) (f : ℤˣ → ℂ) (m : V → ℤˣ) (g : E → ℤˣ) :
    (higgsSystem Λ).matterEmb v (diagEnd f) (tensorBasis ℂ m g) =
      f (m v) • tensorBasis ℂ m g := by
  have h := GaugeSystem.tensor_matterEmb_tensorBasis (XM := fun _ : V ↦ ℤˣ) Λ
    (fun _ ↦ gaugeLink sign) (fun _ ↦ higgsMatter sign ()) v (diagEnd f) m g (m v) (f (m v))
    (by rw [diagEnd_single, mul_one])
  rwa [Function.update_eq_self] at h

/-- **The hopping along a link** is `σ^z Z σ^z`. -/
theorem higgs_hopping (e : E) (m : V → ℤˣ) (g : E → ℤˣ) :
    (higgsSystem Λ).hopping (.forward e (.nil _)) (tensorBasis ℂ m g) =
      (((m (Λ.src e) * g e * m (Λ.dst e) : ℤˣ) : ℤ) : ℂ) • tensorBasis ℂ m g := by
  have h1 : (higgsSystem Λ).creation (Λ.src e) () (tensorBasis ℂ m g) =
      (((m (Λ.src e) : ℤˣ) : ℤ) : ℂ) • tensorBasis ℂ m g := by
    refine (higgs_diag_matter Λ (Λ.src e) (fun x ↦ sign x⁻¹ () ()) m g).trans ?_
    rw [sign_apply, Int.units_inv_eq_self]
  have h2 : (higgsSystem Λ).annihilation (Λ.dst e) () (tensorBasis ℂ m g) =
      (((m (Λ.dst e) : ℤˣ) : ℤ) : ℂ) • tensorBasis ℂ m g :=
    higgs_diag_matter Λ (Λ.dst e) (fun x ↦ sign x () ()) m g
  have h3 := GroupElement.wilsonLine_apply_tensorBasis (𝕜 := ℂ) (D := sign) Λ
    (fun _ : V ↦ higgsMatter sign ()) (.forward e (.nil (Λ.dst e))) () () m g
  simp only [GaugeSystem.hopping, dotProduct, Matrix.mulVec, univ_unique, sum_singleton,
    PUnit.default_eq_unit]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h2, map_smul, h3, map_smul, map_smul, h1, smul_smul,
    smul_smul]
  congr 1
  simp only [Lattice.Path.holonomy, sign_apply]
  push_cast
  ring

/-- The wave function of a state. -/
def higgsFun (Ψ : HiggsSpace V E) (m : V → ℤˣ) (g : E → ℤˣ) : ℂ := (higgsBasis V E).repr Ψ (m, g)

theorem higgsFun_injective {Ψ Φ : HiggsSpace V E} (h : ∀ m g, higgsFun Ψ m g = higgsFun Φ m g) :
    Ψ = Φ := (higgsBasis V E).ext_elem fun q ↦ h q.1 q.2

variable [Fintype P] (plaq : P → Σ x : V, Λ.Path x x)

/-- **The Hamiltonian on the wave functions.** -/
theorem higgsFun_hamiltonian (κ β J h : ℂ) (Ψ : HiggsSpace V E) (m : V → ℤˣ) (g : E → ℤˣ) :
    higgsFun ((higgsCouplings Λ plaq κ β J h).interaction.hamiltonian Ψ) m g =
      κ * ∑ e, (higgsFun Ψ m g - higgsFun Ψ m (g * Pi.mulSingle e (-1))) -
        β * ∑ p, ((((plaq p).2.holonomy g : ℤˣ) : ℤ) : ℂ) * higgsFun Ψ m g -
          J * ∑ v, higgsFun Ψ (m * Pi.mulSingle v (-1)) g -
            h * ∑ e, (((m (Λ.src e) * g e * m (Λ.dst e) : ℤˣ) : ℤ) : ℂ) * higgsFun Ψ m g := by
  have h1 : ∀ e, higgsFun ((higgsSystem Λ).linkEmb e flip Ψ) m g =
      higgsFun Ψ m (g * Pi.mulSingle e (-1)) := fun e ↦ by
    have h2 := (higgsBasis V E).repr_apply_eq_of_apply_eq_basis ((higgsSystem Λ).linkEmb e flip)
      ((Equiv.refl _).prodCongr (Equiv.mulRight (Pi.mulSingle e (-1)))) (fun q ↦ by
        rw [tensorBasisBasis_apply, tensorBasisBasis_apply]
        exact higgs_flip_link Λ e q.1 q.2) Ψ (m, g * Pi.mulSingle e (-1))
    have h3 : ((Equiv.refl (V → ℤˣ)).prodCongr (Equiv.mulRight (Pi.mulSingle e (-1))))
        (m, g * Pi.mulSingle e (-1)) = (m, g) := Prod.ext rfl (by
      change g * Pi.mulSingle e (-1) * Pi.mulSingle e (-1) = g
      rw [mul_assoc, ← Pi.mulSingle_mul]
      simp)
    rw [h3] at h2
    exact h2
  have h2 : ∀ v, higgsFun ((higgsSystem Λ).matterEmb v flip Ψ) m g =
      higgsFun Ψ (m * Pi.mulSingle v (-1)) g := fun v ↦ by
    have h2 := (higgsBasis V E).repr_apply_eq_of_apply_eq_basis ((higgsSystem Λ).matterEmb v flip)
      ((Equiv.mulRight (Pi.mulSingle v (-1))).prodCongr (Equiv.refl _)) (fun q ↦ by
        rw [tensorBasisBasis_apply, tensorBasisBasis_apply]
        exact higgs_flip_matter Λ v q.1 q.2) Ψ (m * Pi.mulSingle v (-1), g)
    have h3 : ((Equiv.mulRight (Pi.mulSingle v (-1))).prodCongr (Equiv.refl (E → ℤˣ)))
        (m * Pi.mulSingle v (-1), g) = (m, g) := Prod.ext (by
      change m * Pi.mulSingle v (-1) * Pi.mulSingle v (-1) = m
      rw [mul_assoc, ← Pi.mulSingle_mul]
      simp) rfl
    rw [h3] at h2
    exact h2
  have h3 : ∀ p, higgsFun ((higgsSystem Λ).wilsonLoop (plaq p).2 Ψ) m g =
      ((((plaq p).2.holonomy g : ℤˣ) : ℤ) : ℂ) * higgsFun Ψ m g := fun p ↦
    (higgsBasis V E).repr_apply_eq_mul_of_apply_eq_smul _
      (fun q ↦ ((((plaq p).2.holonomy q.2 : ℤˣ) : ℤ) : ℂ)) (fun q ↦ by
        rw [tensorBasisBasis_apply]
        exact higgs_wilsonLoop Λ _ q.1 q.2) Ψ (m, g)
  have h4 : ∀ e, higgsFun ((higgsSystem Λ).hopping (.forward e (.nil _)) Ψ) m g =
      (((m (Λ.src e) * g e * m (Λ.dst e) : ℤˣ) : ℤ) : ℂ) * higgsFun Ψ m g := fun e ↦
    (higgsBasis V E).repr_apply_eq_mul_of_apply_eq_smul _
      (fun q ↦ (((q.1 (Λ.src e) * q.2 e * q.1 (Λ.dst e) : ℤˣ) : ℤ) : ℂ)) (fun q ↦ by
        rw [tensorBasisBasis_apply]
        exact higgs_hopping Λ e q.1 q.2) Ψ (m, g)
  have h5 : (higgsCouplings Λ plaq κ β J h).interaction.hamiltonian Ψ =
      κ • ∑ e, (Ψ - (higgsSystem Λ).linkEmb e flip Ψ) -
        β • ∑ p, (higgsSystem Λ).wilsonLoop (plaq p).2 Ψ -
          J • ∑ v, (higgsSystem Λ).matterEmb v flip Ψ -
            h • ∑ e, (higgsSystem Λ).hopping (.forward e (.nil _)) Ψ := by
    simp only [LocalNet.Interaction.hamiltonian, GaugeSystem.KogutSusskind.interaction,
      Fintype.sum_sum_type, GaugeSystem.KogutSusskind.term, higgsCouplings, map_smul,
      electric_eq, map_sub, map_one, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self, ← smul_sum]
    module
  rw [h5]
  simp only [← h1, ← h2, ← h3, ← h4]
  simp only [higgsFun, map_sub, map_smul, map_sum, Finsupp.sub_apply, Finsupp.smul_apply,
    Finsupp.finsetSum_apply, smul_eq_mul]

/-! ### The unitary gauge -/

/-- **The Hamiltonian on the links alone**,
`κ Σ_e (1 - X_e) - β Σ_p W_p - J Σ_v A_v - h Σ_e Z_e`. -/
def linkFieldHamiltonian (κ β J h : ℝ) : Module.End ℂ (StateSpace V E) :=
  gaugeHam Λ plaq κ β -
    (J : ℂ) • ∑ v, ((latticeSystem Λ).gauge (Pi.mulSingle v (-1)) : Module.End ℂ (StateSpace V E)) -
      (h : ℂ) • ∑ e, (latticeSystem Λ).linkEmb e (diagEnd fun u : ℤˣ ↦ ((u : ℤ) : ℂ))

/-- A gauge transformation acts on the wave functions of the links by composition with the action
on the configurations. -/
theorem linkFun_gauge (k : V → ℤˣ) (φ : StateSpace V E) (g : E → ℤˣ) :
    linkFun (((latticeSystem Λ).gauge k : Module.End ℂ (StateSpace V E)) φ) g =
      linkFun φ (gaugeAct (Λ := Λ) k g) := by
  have h1 := (configBasis V E).repr_apply_eq_of_apply_eq_basis
    ((latticeSystem Λ).gauge k : Module.End ℂ (StateSpace V E)) (gaugePerm (Λ := Λ) k) (fun q ↦ by
      rw [tensorBasisBasis_apply, tensorBasisBasis_apply]
      exact gauge_tensorBasis sign k q.1 q.2) φ (fun _ ↦ (), gaugeAct (Λ := Λ) k g)
  have hkk : k * k = 1 := funext fun _ ↦ Int.units_mul_self _
  have h2 : gaugePerm (Λ := Λ) k ((fun _ ↦ (), gaugeAct (Λ := Λ) k g) : (V → Unit) × (E → ℤˣ)) =
      (fun _ ↦ (), g) := Prod.ext rfl (by
    change gaugeAct (Λ := Λ) k (gaugeAct (Λ := Λ) k g) = g
    rw [gaugeAct_gaugeAct, hkk, gaugeAct_one])
  rw [h2] at h1
  exact h1

/-- The operator `Z_e` is multiplication by the sign of the link `e`. -/
theorem linkFun_diag (e : E) (φ : StateSpace V E) (g : E → ℤˣ) :
    linkFun ((latticeSystem Λ).linkEmb e (diagEnd fun u : ℤˣ ↦ ((u : ℤ) : ℂ)) φ) g =
      ((g e : ℤ) : ℂ) * linkFun φ g :=
  (configBasis V E).repr_apply_eq_mul_of_apply_eq_smul _ (fun q ↦ ((q.2 e : ℤ) : ℂ)) (fun q ↦ by
    rw [tensorBasisBasis_apply]
    exact diagLink_tensorBasis Λ _ e _ q.1 q.2) φ (fun _ ↦ (), g)

/-- The Hamiltonian `κ Σ_e (1 - X_e) - β Σ_p W_p - J Σ_v A_v - h Σ_e Z_e` on the wave functions of
the links. -/
theorem linkFun_linkFieldHamiltonian [DecidableEq P] (κ β J h : ℝ) (φ : StateSpace V E)
    (g : E → ℤˣ) :
    linkFun (linkFieldHamiltonian Λ plaq κ β J h φ) g =
      κ * ∑ e, (linkFun φ g - linkFun φ (g * Pi.mulSingle e (-1))) -
        β * ∑ p, ((((plaq p).2.holonomy g : ℤˣ) : ℤ) : ℂ) * linkFun φ g -
          J * ∑ v, linkFun φ (gaugeAct (Λ := Λ) (Pi.mulSingle v (-1)) g) -
            h * ∑ e, ((g e : ℤ) : ℂ) * linkFun φ g := by
  have h0 : ∀ e, (signOn {e} : E → ℤˣ) = Pi.mulSingle e (-1) := fun e ↦ funext fun e' ↦ by
    by_cases h : e' = e
    · subst h
      simp [signOn]
    · simp [signOn, h]
  have h1 := linkFun_gaugeHam Λ plaq κ β φ g
  simp only [h0, plaqLinks, ← holonomy_eq_signs] at h1
  have h2 : ∀ e, ((g e : ℤ) : ℂ) * linkFun φ g =
      linkFun ((latticeSystem Λ).linkEmb e (diagEnd fun u : ℤˣ ↦ ((u : ℤ) : ℂ)) φ) g :=
    fun e ↦ (linkFun_diag Λ e φ g).symm
  rw [← h1]
  simp only [← linkFun_gauge, h2]
  simp only [linkFieldHamiltonian, linkFun, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, map_sub, map_smul, map_sum, Finsupp.sub_apply, Finsupp.smul_apply,
    Finsupp.finsetSum_apply, smul_eq_mul]

/-- **The unitary gauge**: the state `Ψ(m, g) = φ(m · g)` of the matter and the links, for a state
`φ` of the links. -/
def unitaryGauge : StateSpace V E →ₗ[ℂ] HiggsSpace V E where
  toFun φ := (higgsBasis V E).equivFun.symm fun q ↦ linkFun φ (gaugeAct (Λ := Λ) q.1 q.2)
  map_add' φ ψ := by
    rw [← map_add]
    congr 1
    funext q
    simp [linkFun]
  map_smul' z φ := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    funext q
    rw [linkFun_smul]
    rfl

/-- The defining formula `(U φ)(m, g) = φ(m · g)`. -/
theorem higgsFun_unitaryGauge (φ : StateSpace V E) (m : V → ℤˣ) (g : E → ℤˣ) :
    higgsFun (unitaryGauge Λ φ) m g = linkFun φ (gaugeAct (Λ := Λ) m g) :=
  congrFun ((higgsBasis V E).equivFun.apply_symm_apply
    fun q ↦ linkFun φ (gaugeAct (Λ := Λ) q.1 q.2)) (m, g)

/-- The map from the states of the links to the states with matter is injective. -/
theorem unitaryGauge_injective : Function.Injective (unitaryGauge (V := V) (E := E) Λ) :=
  fun φ ψ h ↦ linkFun_injective (funext fun g ↦ by
    have h1 := congrArg (fun Ψ ↦ higgsFun Ψ 1 g) h
    simpa only [higgsFun_unitaryGauge, gaugeAct_one] using h1)

/-- The gauge-invariant states: `Ψ(k m, k · g) = Ψ(m, g)`. -/
theorem mem_physical_iff_higgsFun {Ψ : HiggsSpace V E} : Ψ ∈ (higgsSystem Λ).physical ↔
    ∀ k m g, higgsFun Ψ (k * m) (gaugeAct (Λ := Λ) k g) = higgsFun Ψ m g := by
  have key : ∀ (k : V → ℤˣ) (Ψ : HiggsSpace V E) m g,
      higgsFun (((higgsSystem Λ).gauge k : Module.End ℂ (HiggsSpace V E)) Ψ) (k * m)
        (gaugeAct (Λ := Λ) k g) = higgsFun Ψ m g := fun k Ψ m g ↦
    (higgsBasis V E).repr_apply_eq_of_apply_eq_basis
      ((higgsSystem Λ).gauge k : Module.End ℂ (HiggsSpace V E))
      ((Equiv.mulLeft k).prodCongr (configurationPerm Λ k)) (fun q ↦ by
        rw [tensorBasisBasis_apply, tensorBasisBasis_apply]
        exact gauge_tensorBasis_higgsMatter sign Λ () k q.1 q.2) Ψ (m, g)
  rw [GaugeSystem.mem_physical_iff]
  refine ⟨fun h k m g ↦ by conv_lhs => rw [← h k, key], fun h k ↦ higgsFun_injective fun m g ↦ ?_⟩
  have hkk : k * k = 1 := funext fun _ ↦ Int.units_mul_self _
  have h1 := key k Ψ (k * m) (gaugeAct (Λ := Λ) k g)
  rw [← mul_assoc, hkk, one_mul, gaugeAct_gaugeAct, hkk, gaugeAct_one, h] at h1
  exact h1

/-- **The unitary gauge gives all gauge-invariant states**, and only these. -/
theorem range_unitaryGauge :
    LinearMap.range (unitaryGauge (V := V) (E := E) Λ) = (higgsSystem Λ).physical := by
  ext Ψ
  rw [mem_physical_iff_higgsFun]
  constructor
  · rintro ⟨φ, rfl⟩ k m g
    have hkk : k * m * k = m := funext fun v ↦ by
      rw [Pi.mul_apply, Pi.mul_apply, mul_right_comm, Int.units_mul_self, one_mul]
    rw [higgsFun_unitaryGauge, higgsFun_unitaryGauge, gaugeAct_gaugeAct, hkk]
  · intro h
    obtain ⟨φ, hφ⟩ := linkFun_surjective (V := V) (fun g ↦ higgsFun Ψ 1 g)
    refine ⟨φ, higgsFun_injective fun m g ↦ ?_⟩
    have hmm : m * m = 1 := funext fun _ ↦ Int.units_mul_self _
    rw [higgsFun_unitaryGauge, hφ, ← h m m g, hmm]

/-- **The unitary gauge is an isometry**, up to the factor `2^{|V|}` for the squares of the norms.
-/
theorem sum_norm_sq_unitaryGauge (φ : StateSpace V E) :
    ∑ m, ∑ g, ‖higgsFun (unitaryGauge Λ φ) m g‖ ^ 2 =
      2 ^ Fintype.card V * ∑ g, ‖linkFun φ g‖ ^ 2 := by
  have h1 : ∀ m : V → ℤˣ, ∑ g, ‖higgsFun (unitaryGauge Λ φ) m g‖ ^ 2 =
      ∑ g, ‖linkFun φ g‖ ^ 2 := fun m ↦ by
    simp only [higgsFun_unitaryGauge]
    exact Equiv.sum_comp (configurationPerm Λ m) fun g ↦ ‖linkFun φ g‖ ^ 2
  simp only [h1, sum_const, card_univ, Fintype.card_pi, prod_const, nsmul_eq_mul]
  rw [show Fintype.card ℤˣ = 2 from rfl]
  push_cast
  rfl

/-- **The Hamiltonian with matter in the unitary gauge**: on the gauge-invariant states it is the
Hamiltonian `κ Σ_e (1 - X_e) - β Σ_p W_p - J Σ_v A_v - h Σ_e Z_e` on all states of the links. -/
theorem hamiltonian_unitaryGauge [DecidableEq P] (κ β J h : ℝ) (φ : StateSpace V E) :
    (higgsCouplings Λ plaq κ β J h).interaction.hamiltonian (unitaryGauge Λ φ) =
      unitaryGauge Λ (linkFieldHamiltonian Λ plaq κ β J h φ) := by
  refine higgsFun_injective fun m g ↦ ?_
  have hcomm : ∀ e, gaugeAct (Λ := Λ) m (g * Pi.mulSingle e (-1)) =
      gaugeAct (Λ := Λ) m g * Pi.mulSingle e (-1) := fun e ↦ funext fun e' ↦ by
    simp only [gaugeAct, Pi.mul_apply]
    rw [← mul_assoc (m _), mul_right_comm]
  have hhol : ∀ p, (plaq p).2.holonomy (gaugeAct (Λ := Λ) m g) = (plaq p).2.holonomy g := fun p ↦ by
    rw [holonomy_gaugeAct, mul_inv_cancel_comm]
  have hstar : ∀ v, gaugeAct (Λ := Λ) (m * Pi.mulSingle v (-1)) g =
      gaugeAct (Λ := Λ) (Pi.mulSingle v (-1)) (gaugeAct (Λ := Λ) m g) := fun v ↦ by
    rw [gaugeAct_gaugeAct, mul_comm]
  have hhop : ∀ e, m (Λ.src e) * g e * m (Λ.dst e) = gaugeAct (Λ := Λ) m g e := fun e ↦ by
    rw [gaugeAct, Int.units_inv_eq_self]
  rw [higgsFun_hamiltonian]
  simp only [higgsFun_unitaryGauge, linkFun_linkFieldHamiltonian, hcomm, hhol, hstar, hhop]

end LGT.Z2

end
