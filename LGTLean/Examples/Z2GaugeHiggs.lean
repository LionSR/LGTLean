/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.AbelianFlux
import LGTLean.Realization.GroupElementGauging
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import QICLean.Algebra.Combinatorics.BinaryCharacterSum
import Mathlib.Algebra.Module.ZMod

/-!
# Example: the `ℤ₂` gauge–Higgs model and the toric code

The `ℤ₂` gauge theory with Higgs matter: a qubit on every vertex (matter) and on every link
(gauge field), in the basis `|1⟩, |-1⟩` of `σ^z` and `τ^z`, written here additively as
configurations `s : V → ℤ₂` and `t : E → ℤ₂`. The Gauss operator at `v` is
`σ^x_v ∏_{e ∋ v} τ^x_e`, and `P_v = (1 + σ^x_v ∏_{e ∋ v} τ^x_e)/2`.

The source disentangles the matter by a CNOT gate for every pair of a vertex and an incident
link, with the matter as control and the gauge field as target. These gates commute, and
together they send `|s, t⟩` to `|s, t + ∂s⟩`, where `(∂s)_e = s_{e⁻} + s_{e⁺}` is the coboundary.
This file proves, on any finite graph:

* the CNOT circuit `C` is an involution that conjugates the Gauss operator into `σ^x_v`, so the
  Gauss law becomes `σ^x_v = 1`: the gauge-invariant states are `|+⟩^{⊗V} ⊗ φ` for an arbitrary
  state `φ` of the links;
* `C` conjugates `σ^z_{e⁻} σ^z_{e⁺} τ^z_e` into `τ^z_e` and commutes with every `τ^x_e`;
* the gauged product state, `∏_v P_v (|+⟩^{⊗V} ⊗ |1⟩^{⊗E})`, is sent by `C` to
  `|+⟩^{⊗V} ⊗ Ψ_TC`, with `Ψ_TC = Σ_s |∂s⟩` the toric code state, invariant under the star
  operators `∏_{e ∋ v} τ^x_e` and the loop operators `∏_{e ∈ ℓ} τ^z_e`;
* with the filters of the source: `C` sends `F_x ∏_v P_v F_z (|+⟩^{⊗V} ⊗ |1⟩^{⊗E})` to
  `F_x F'_z (|+⟩^{⊗V} ⊗ Ψ_TC)`, where `F_z` is a function of the `σ^z_{e⁻} σ^z_{e⁺}`, `F'_z` the
  same function of the `τ^z_e`, and `F_x` any operator built from the `τ^x_e`. The filters
  `∏_e e^{β_z σ^z σ^z / 4}` and `∏_e e^{β_x τ^x_e / 4}` of the source are of this form.

States are functions on configurations; the normalizations are kept explicit. The model is an
instance of the general theory: `LGT.Z2GaugeHiggs.system` is the gauge system
`LGT.GroupElement.system` of `ℤ₂ = Multiplicative (ZMod 2)` with Higgs matter
(`LGT.GroupElement.higgsMatter`) and group-element links, transported to the functions on
configurations along the coordinates in the product basis. The Gauss operator, `P_v` and
`∏_v P_v` are its gauge transformation at `v` by `-1`, its local projector
`LGT.GaugeSystem.gaussProjector` and its projector `LGT.GaugeSystem.gaugeProjector`, and the
gauged state `∏_v P_v (φ ⊗ |1⟩^{⊗E})` of a matter state `φ` is the gauging map
`LGT.GroupElement.gaugingMap` of `φ`, read in the same coordinates.

Source: Haegeman, Van Acoleyen, Schuch, Cirac and Verstraete, arXiv:1407.1025v2, lines 249–265
(the `ℤ₂` gauge–Higgs example: `P_v`, the gauging `|Ψ_{β_z, 0}⟩ = G |ψ_{β_z}⟩`, the CNOT
disentangler, the transformed Gauss law `P̃_v = (1 + σ^x_v)/2`, and
`Ψ̃_{β_z, β_x} = ∏_e e^{β_x τ^x_e/4} e^{β_z τ^z_e/4} Ψ_TC ⊗ |+⟩^{⊗V}`); the gauging map
`G ψ = P (ψ ⊗ ⊗_e |1⟩_e)`, lines 111–112.

## Main definitions

* `LGT.Z2GaugeHiggs.system` — the model as a gauge system.
* `LGT.Z2GaugeHiggs.grad` — the coboundary `(∂s)_e = s_{e⁻} - s_{e⁺}` (equal to the sum in `ℤ₂`).
* `LGT.Z2GaugeHiggs.gaussFlip`, `LGT.Z2GaugeHiggs.gaussProjector` — the Gauss operator and `P_v`.
* `LGT.Z2GaugeHiggs.gaugeAverage` — the average over all gauge transformations, `∏_v P_v`.
* `LGT.Z2GaugeHiggs.cnot` — the CNOT circuit.
* `LGT.Z2GaugeHiggs.toricCode` — the toric code state `Σ_s |∂s⟩`.
* `LGT.Z2GaugeHiggs.matterBasis` — the product basis of the matter qubits.

## Main results

* `LGT.Z2GaugeHiggs.gauge_apply`, `LGT.Z2GaugeHiggs.gaussProjector_eq`,
  `LGT.Z2GaugeHiggs.gaugeAverage_apply` — the gauge transformation `r` sends `|s, t⟩` to
  `|s + r, t + ∂r⟩`, `P_v = (1 + G_v)/2`, and `∏_v P_v` is the average over `r`.
* `LGT.Z2GaugeHiggs.cnot_mul_gaussFlip`, `LGT.Z2GaugeHiggs.cnot_mul_gaussProjector` — the Gauss
  law becomes `σ^x_v = 1`.
* `LGT.Z2GaugeHiggs.gaussLaw_iff` — the gauge-invariant states are `C (|+⟩^{⊗V} ⊗ φ)`.
* `LGT.Z2GaugeHiggs.cnot_gaugeAverage_vacuum` — the gauged product state is the toric code.
* `LGT.Z2GaugeHiggs.equivFun_gaugingMap`, `LGT.Z2GaugeHiggs.gaugeAverage_eq_gaugingMap` — the
  gauging map of `ℤ₂` with Higgs matter is the average over gauge transformations of
  `φ ⊗ |1⟩^{⊗E}`.
* `LGT.Z2GaugeHiggs.gaugeAverage_vacuum_eq_gaugingMap`, `LGT.Z2GaugeHiggs.cnot_gaugingMap_plus` —
  the gauged product state is `G |+⟩^{⊗V}`, and `C G |+⟩^{⊗V}` is the toric code.
* `LGT.Z2GaugeHiggs.cnot_filtered` — the filtered states of the source.
* `LGT.Z2GaugeHiggs.toricCode_add_grad`,
  `LGT.Z2GaugeHiggs.sum_flow_mul_eq_zero_of_toricCode_ne_zero` — the star and loop operators
  fix the toric code state.
-/

open Finset
open scoped TensorProduct

noncomputable section

namespace LGT

namespace Z2GaugeHiggs

variable {V E : Type*} (Λ : Lattice V E)

theorem eq_add_iff (a b c : E → ZMod 2) : a = b + c ↔ a + c = b := by
  constructor
  · rintro rfl
    rw [add_assoc, ZModModule.add_self, add_zero]
  · rintro rfl
    rw [add_assoc, ZModModule.add_self, add_zero]

theorem add_eq_zero_iff (a b : E → ZMod 2) : a + b = 0 ↔ b = a := by
  have hneg : -a = a := by
    ext e
    exact ZMod.neg_eq_self_mod_two (a e)
  rw [add_eq_zero_iff_neg_eq, hneg, eq_comm]

/-- The coboundary of a matter configuration, `(∂s)_e = s_{e⁻} - s_{e⁺}`. Over `ℤ₂` this is the
sum `s_{e⁻} + s_{e⁺}` added to the link by the CNOT gates of the source. -/
def grad : (V → ZMod 2) →+ (E → ZMod 2) where
  toFun s e := s (Λ.src e) - s (Λ.dst e)
  map_zero' := by
    ext
    simp
  map_add' s r := by
    ext
    simp only [Pi.add_apply]
    ring

@[simp]
theorem grad_apply (s : V → ZMod 2) (e : E) : grad Λ s e = s (Λ.src e) - s (Λ.dst e) :=
  rfl

theorem add_grad_add_grad (t : E → ZMod 2) (s r : V → ZMod 2) :
    t + grad Λ r + (grad Λ s + grad Λ r) = t + grad Λ s := by
  rw [show t + grad Λ r + (grad Λ s + grad Λ r) = t + grad Λ s + (grad Λ r + grad Λ r) by abel,
    ZModModule.add_self, add_zero]

section Circuit

variable (V E) in
/-- Configurations of the matter and the gauge field. -/
abbrev Config := (V → ZMod 2) × (E → ZMod 2)

variable (V E) in
/-- States: functions on configurations. -/
abbrev State := Config V E → ℂ

/-- Multiplication by a function of the configuration, an operator diagonal in the `σ^z`, `τ^z`
basis. -/
def diag (F : Config V E → ℂ) : Module.End ℂ (State V E) where
  toFun ψ x := F x * ψ x
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' r ψ := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
theorem diag_apply (F : Config V E → ℂ) (ψ : State V E) (x : Config V E) :
    diag F ψ x = F x * ψ x :=
  rfl

/-- The CNOT circuit: one CNOT gate for every pair of a vertex and an incident link, with the
matter as control and the gauge field as target, `|s, t⟩ ↦ |s, t + ∂s⟩`.
Source: arXiv:1407.1025v2, line 261. -/
def cnot : Module.End ℂ (State V E) :=
  LinearMap.funLeft ℂ ℂ fun x ↦ (x.1, x.2 + grad Λ x.1)

@[simp]
theorem cnot_apply (ψ : State V E) (x : Config V E) :
    cnot Λ ψ x = ψ (x.1, x.2 + grad Λ x.1) :=
  rfl

/-- The CNOT circuit is an involution. -/
theorem cnot_mul_cnot : cnot Λ * cnot Λ = (1 : Module.End ℂ (State V E)) := by
  refine LinearMap.ext fun ψ ↦ funext fun x ↦ ?_
  simp [add_assoc, ZModModule.add_self]

/-- **`C` turns `σ^z_{e⁻} σ^z_{e⁺} τ^z_e` into `τ^z_e`**: `C` intertwines multiplication by a
function `F` of `t + ∂s` with multiplication by the same function of `t`. -/
theorem cnot_mul_diag (F : (E → ZMod 2) → ℂ) :
    cnot Λ * diag (fun x ↦ F (x.2 + grad Λ x.1)) = diag (fun x ↦ F x.2) * cnot Λ := by
  refine LinearMap.ext fun ψ ↦ funext fun x ↦ ?_
  simp [add_assoc, ZModModule.add_self]

end Circuit

section System

/-! ### The gauge system

The model is the instance of `LGT.GroupElement.system` with gauge group
`ℤ₂ = Multiplicative (ZMod 2)`, Higgs matter `LGT.GroupElement.higgsMatter` at every vertex and
the sign representation for the link variable `τ^z`, transported to the functions on
configurations along the coordinates in the product basis. Its gauge transformations, local
projectors and projector onto the gauge-invariant subspace are the Gauss operator, `P_v` and
`∏_v P_v` of the source. -/

/-- The sign character `x ↦ (-1)^x` of `ℤ₂`. -/
def signChar : Multiplicative (ZMod 2) →* ℂˣ where
  toFun x := (-1) ^ x.toAdd.val
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul]
    exact ZMod.neg_one_pow_val_add _ _

/-- The sign representation of `ℤ₂` on a one-dimensional space, for which the link variable of a
group-element link is `τ^z`. -/
abbrev signRep : Multiplicative (ZMod 2) →* Matrix Unit Unit ℂ :=
  AbelianFlux.charRep signChar

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The order of `ℤ₂` is invertible in `ℂ`. -/
instance : Invertible (Fintype.card (Multiplicative (ZMod 2)) : ℂ) :=
  invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

variable (V E) in
/-- The product basis of the matter and link qubits, indexed by the configurations. -/
abbrev stateBasis :
    Module.Basis (Config V E) ℂ ((⨂[ℂ] _ : V, (Multiplicative (ZMod 2) →₀ ℂ)) ⊗[ℂ]
      (⨂[ℂ] _ : E, (Multiplicative (ZMod 2) →₀ ℂ))) :=
  tensorBasisBasis ℂ (fun _ : V ↦ Multiplicative (ZMod 2)) (fun _ : E ↦ Multiplicative (ZMod 2))

/-- **The `ℤ₂` gauge–Higgs model as a gauge system** on the states: the gauge system
`LGT.GroupElement.system` of Higgs matter and group-element links of `ℤ₂`, transported along the
coordinates in the product basis. Source: arXiv:1407.1025v2, line 249 (`L_e(-1) = R_e(-1) = τ^x`
and `U_v(-1) = σ^x` on the bases `|1⟩, |-1⟩`). -/
def system :
    GaugeSystem Λ signRep (fun _ : E ↦ Module.End ℂ (Multiplicative (ZMod 2) →₀ ℂ))
      (fun _ : V ↦ Module.End ℂ (Multiplicative (ZMod 2) →₀ ℂ)) (Module.End ℂ (State V E)) :=
  (GroupElement.system (𝕜 := ℂ) Λ fun _ ↦ GroupElement.higgsMatter signRep ()).map
    ((stateBasis V E).equivFun.conjAlgEquiv ℂ).toAlgHom

/-- **The gauge transformations on configurations**: the gauge transformation `r` adds `r` to
the matter and its coboundary `∂r` to the links. -/
theorem gauge_apply (r : V → ZMod 2) (ψ : State V E) (x : Config V E) :
    ((system Λ).gauge (fun v ↦ Multiplicative.ofAdd (r v)) : Module.End ℂ (State V E)) ψ x =
      ψ (x.1 + r, x.2 + grad Λ r) := by
  set b := stateBasis V E
  let σ : Config V E ≃ Config V E :=
    { toFun p := (p.1 + r, p.2 + grad Λ r)
      invFun p := (p.1 + r, p.2 + grad Λ r)
      left_inv p := by simp [add_assoc, ZModModule.add_self]
      right_inv p := by simp [add_assoc, ZModModule.add_self] }
  have hb : ∀ p, ((GroupElement.system (𝕜 := ℂ) Λ fun _ ↦
      GroupElement.higgsMatter signRep ()).gauge (fun v ↦ Multiplicative.ofAdd (r v)) :
        Module.End ℂ _) (b p) = b (σ p) := fun p ↦ by
    simp only [b, stateBasis]
    erw [tensorBasisBasis_apply, tensorBasisBasis_apply,
      GroupElement.gauge_tensorBasis_higgsMatter]
    congr 1
    · funext v
      exact add_comm (r v) (p.1 v)
    · funext e
      change r (Λ.src e) + p.2 e + -r (Λ.dst e) = p.2 e + (r (Λ.src e) - r (Λ.dst e))
      ring
  rw [system, GaugeSystem.coe_map_gauge, AlgEquiv.coe_toAlgHom, LinearEquiv.conjAlgEquiv_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap]
  have hx : x = σ (x.1 + r, x.2 + grad Λ r) := by
    simp [σ, add_assoc, ZModModule.add_self]
  rw [Module.Basis.equivFun_apply, hx, Module.Basis.repr_apply_eq_of_apply_eq_basis _ _ σ hb,
    ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply, ← hx]

end System

section MatterFlips

variable [DecidableEq V]

/-- `σ^x_v`. -/
def sigmaX (v : V) : Module.End ℂ (State V E) :=
  LinearMap.funLeft ℂ ℂ fun x ↦ (x.1 + Pi.single v 1, x.2)

@[simp]
theorem sigmaX_apply (v : V) (ψ : State V E) (x : Config V E) :
    sigmaX v ψ x = ψ (x.1 + Pi.single v 1, x.2) :=
  rfl

/-- `P̃_v = (1 + σ^x_v)/2`. Source: arXiv:1407.1025v2, line 261. -/
def matterProjector (v : V) : Module.End ℂ (State V E) :=
  (1 / 2 : ℂ) • (1 + sigmaX v)

end MatterFlips

section GaussOperators

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The Gauss operator `σ^x_v ∏_{e ∋ v} τ^x_e`, the gauge transformation at `v` by `-1`. -/
def gaussFlip (v : V) : Module.End ℂ (State V E) :=
  (system Λ).gauge (Pi.mulSingle v (Multiplicative.ofAdd 1))

@[simp]
theorem gaussFlip_apply (v : V) (ψ : State V E) (x : Config V E) :
    gaussFlip Λ v ψ x = ψ (x.1 + Pi.single v 1, x.2 + grad Λ (Pi.single v 1)) := by
  have h : Pi.mulSingle v (Multiplicative.ofAdd (1 : ZMod 2)) =
      fun w ↦ Multiplicative.ofAdd ((Pi.single v 1 : V → ZMod 2) w) := by
    funext w
    by_cases hw : w = v
    · subst hw
      simp
    · simp [hw]
  rw [gaussFlip, h, gauge_apply]

/-- `P_v = (1 + σ^x_v ∏_{e ∋ v} τ^x_e)/2`, the local projector `LGT.GaugeSystem.gaussProjector`
of the gauge system. Source: arXiv:1407.1025v2, line 261. -/
def gaussProjector (v : V) : Module.End ℂ (State V E) :=
  (system Λ).gaussProjector v

/-- `P_v = (1 + σ^x_v ∏_{e ∋ v} τ^x_e)/2`. Source: arXiv:1407.1025v2, line 261. -/
theorem gaussProjector_eq (v : V) : gaussProjector Λ v = (1 / 2 : ℂ) • (1 + gaussFlip Λ v) := by
  have huniv : (Finset.univ : Finset (Multiplicative (ZMod 2))) =
      {1, Multiplicative.ofAdd 1} := by decide
  rw [gaussProjector, GaugeSystem.gaussProjector, huniv, Finset.sum_pair (by decide),
    Pi.mulSingle_one, map_one, Units.val_one, invOf_eq_inv, gaussFlip]
  simp

/-- **The CNOT circuit turns the Gauss operator into `σ^x_v`**: `C G_v = σ^x_v C`.
Source: arXiv:1407.1025v2, line 261. -/
theorem cnot_mul_gaussFlip (v : V) : cnot Λ * gaussFlip Λ v = sigmaX v * cnot Λ := by
  refine LinearMap.ext fun ψ ↦ funext fun x ↦ ?_
  simp [map_add, add_assoc]

/-- `C P_v = P̃_v C`. Source: arXiv:1407.1025v2, line 261. -/
theorem cnot_mul_gaussProjector (v : V) :
    cnot Λ * gaussProjector Λ v = matterProjector v * cnot Λ := by
  rw [gaussProjector_eq, matterProjector, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
    cnot_mul_gaussFlip, mul_one, one_mul]

end GaussOperators

section LinkFlips

variable [DecidableEq E]

/-- `τ^x_e`. -/
def tauX (e : E) : Module.End ℂ (State V E) :=
  LinearMap.funLeft ℂ ℂ fun x ↦ (x.1, x.2 + Pi.single e 1)

@[simp]
theorem tauX_apply (e : E) (ψ : State V E) (x : Config V E) :
    tauX e ψ x = ψ (x.1, x.2 + Pi.single e 1) :=
  rfl

/-- `C` commutes with `τ^x_e`. -/
theorem cnot_mul_tauX (e : E) : cnot Λ * tauX e = tauX e * cnot Λ := by
  refine LinearMap.ext fun ψ ↦ funext fun x ↦ ?_
  simp [add_right_comm]

/-- `C` commutes with every operator built from the `τ^x_e`, such as the filter
`∏_e e^{β_x τ^x_e / 4} = ∏_e (cosh (β_x/4) + sinh (β_x/4) τ^x_e)` of the source. -/
theorem commute_cnot_of_mem_adjoin {F : Module.End ℂ (State V E)}
    (hF : F ∈ Algebra.adjoin ℂ (Set.range tauX)) : Commute (cnot Λ) F :=
  Algebra.commute_of_mem_adjoin_of_forall_mem_commute hF fun _ ⟨e, he⟩ ↦
    he ▸ cnot_mul_tauX Λ e

end LinkFlips

section Averages

variable [Fintype V] [DecidableEq V]

/-- The average over all flips of the matter, `∏_v P̃_v`. -/
def matterAverage : Module.End ℂ (State V E) where
  toFun ψ x := ((2 : ℂ) ^ Fintype.card V)⁻¹ * ∑ r, ψ (x.1 + r, x.2)
  map_add' ψ φ := by
    ext x
    simp [Finset.sum_add_distrib, mul_add]
  map_smul' r ψ := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
theorem matterAverage_apply (ψ : State V E) (x : Config V E) :
    matterAverage ψ x = ((2 : ℂ) ^ Fintype.card V)⁻¹ * ∑ r, ψ (x.1 + r, x.2) :=
  rfl

variable [Fintype E] [DecidableEq E]

/-- The average over all gauge transformations, `∏_v P_v`: the projector
`LGT.GaugeSystem.gaugeProjector` onto the Gauss-law subspace of the gauge system
(`gaugeAverage_eq_self_iff`). Source: arXiv:1407.1025v2, line 261. -/
def gaugeAverage : Module.End ℂ (State V E) :=
  (system Λ).gaugeProjector

@[simp]
theorem gaugeAverage_apply (ψ : State V E) (x : Config V E) :
    gaugeAverage Λ ψ x = ((2 : ℂ) ^ Fintype.card V)⁻¹ * ∑ r, ψ (x.1 + r, x.2 + grad Λ r) := by
  rw [gaugeAverage, GaugeSystem.gaugeProjector_eq_sum, LinearMap.smul_apply, LinearMap.sum_apply,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, invOf_eq_inv, Fintype.card_multiplicative,
    ZMod.card, Nat.cast_ofNat, inv_pow]
  congr 1
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ : V ↦ Multiplicative.toAdd) _ _ fun k ↦ ?_
  exact gauge_apply Λ (fun v ↦ Multiplicative.toAdd (k v)) ψ x

/-- `∏_v P_v` is the product of the local projectors `P_v`. Source: arXiv:1407.1025v2,
line 261. -/
theorem gaugeAverage_eq_noncommProd :
    gaugeAverage Λ = Finset.univ.noncommProd (gaussProjector Λ)
      ((system Λ).pairwise_commute_gaussProjector _) :=
  rfl

/-- `C` turns the average over gauge transformations into the average over flips of the
matter. -/
theorem cnot_mul_gaugeAverage : cnot Λ * gaugeAverage Λ = matterAverage * cnot Λ := by
  refine LinearMap.ext fun ψ ↦ funext fun x ↦ ?_
  simp [map_add, add_assoc]

/-- A gauge-invariant multiplication operator commutes with the average over gauge
transformations. -/
theorem gaugeAverage_mul_diag (F : (E → ZMod 2) → ℂ) :
    gaugeAverage Λ * diag (fun x ↦ F (x.2 + grad Λ x.1)) =
      diag (fun x ↦ F (x.2 + grad Λ x.1)) * gaugeAverage Λ := by
  refine LinearMap.ext fun ψ ↦ funext fun x ↦ ?_
  simp only [mul_apply_eq_comp, gaugeAverage_apply, diag_apply, map_add,
    add_grad_add_grad, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end Averages

section GaussLaw

variable [DecidableEq V]

/-- A function invariant under adding each `Pi.single v 1` is invariant under adding anything. -/
theorem apply_add_eq_of_forall_single [Finite V] {α : Type*} (φ : (V → ZMod 2) → α)
    (h : ∀ v r, φ (r + Pi.single v 1) = φ r) (r s : V → ZMod 2) : φ (r + s) = φ r := by
  have := Fintype.ofFinite V
  have h' : ∀ v a r, φ (r + Pi.single v a) = φ r := by
    intro v a r
    have ha : a = 0 ∨ a = 1 := by
      fin_cases a
      exacts [Or.inl rfl, Or.inr rfl]
    rcases ha with rfl | rfl
    · simp
    · exact h v r
  have key : ∀ S : Finset V, φ (r + ∑ v ∈ S, Pi.single v (s v)) = φ r := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => rw [Finset.sum_insert ha, ← add_assoc, add_right_comm, h', ih]
  simpa [Finset.univ_sum_single] using key Finset.univ

variable [Fintype V] [Fintype E] [DecidableEq E]

/-- The average over gauge transformations is the projector onto the Gauss-law subspace: it
fixes exactly the states with `G_v ψ = ψ` for every `v`. -/
theorem gaugeAverage_eq_self_iff (ψ : State V E) :
    gaugeAverage Λ ψ = ψ ↔ ∀ v, gaussFlip Λ v ψ = ψ := by
  constructor
  · intro h v
    rw [← h]
    refine funext fun x ↦ ?_
    simp only [gaussFlip_apply, gaugeAverage_apply]
    congr 1
    refine Fintype.sum_equiv (Equiv.addLeft (Pi.single v 1)) _ _ fun r ↦ ?_
    simp only [Equiv.coe_addLeft, map_add]
    congr 2 <;> abel
  · intro h
    have hinv : ∀ x r, ψ (x.1 + r, x.2 + grad Λ r) = ψ x := by
      intro x r
      have := apply_add_eq_of_forall_single (fun r ↦ ψ (x.1 + r, x.2 + grad Λ r)) (fun v r ↦ ?_)
        0 r
      · simpa using this
      have hv := congrFun (h v) (x.1 + r, x.2 + grad Λ r)
      simpa [map_add, add_assoc] using hv
    refine funext fun x ↦ ?_
    simp only [gaugeAverage_apply, hinv, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      ZMod.card, Finset.prod_const, nsmul_eq_mul]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]

/-- **The Gauss law in the transformed frame**: `ψ` satisfies the Gauss law at every vertex if
and only if `C ψ` is independent of the matter configuration, that is
`C ψ = |+⟩^{⊗V} ⊗ φ` for a state `φ` of the links. Source: arXiv:1407.1025v2, line 261. -/
theorem gaussLaw_iff (ψ : State V E) :
    (∀ v, gaussFlip Λ v ψ = ψ) ↔ ∀ s t, cnot Λ ψ (s, t) = cnot Λ ψ (0, t) := by
  have hC : ∀ v, gaussFlip Λ v ψ = ψ ↔ sigmaX v (cnot Λ ψ) = cnot Λ ψ := by
    intro v
    constructor
    · intro h
      rw [← mul_apply_eq_comp, ← cnot_mul_gaussFlip, mul_apply_eq_comp, h]
    · intro h
      calc gaussFlip Λ v ψ = (cnot Λ * cnot Λ) (gaussFlip Λ v ψ) := by
            rw [cnot_mul_cnot, one_apply_eq_self]
        _ = cnot Λ ((cnot Λ * gaussFlip Λ v) ψ) := rfl
        _ = cnot Λ (sigmaX v (cnot Λ ψ)) := by rw [cnot_mul_gaussFlip]; rfl
        _ = ψ := by rw [h, ← mul_apply_eq_comp, cnot_mul_cnot, one_apply_eq_self]
  simp only [hC]
  constructor
  · intro h s t
    have := apply_add_eq_of_forall_single (fun r ↦ cnot Λ ψ (r, t))
      (fun v r ↦ congrFun (h v) (r, t)) 0 s
    simpa using this
  · intro h v
    refine funext fun x ↦ ?_
    rw [sigmaX_apply, h, h x.1]

end GaussLaw

section Flow

variable [Fintype E] [DecidableEq E]

/-- The pairing of the flow of a path from `x` to `y` with a coboundary is `s_x - s_y`. -/
theorem sum_flow_mul_grad : ∀ {x y : V} (p : Λ.Path x y) (s : V → ZMod 2),
    ∑ e, ((p.flow e : ℤ) : ZMod 2) * grad Λ s e = s x - s y
  | _, _, .nil _, s => by simp [Lattice.Path.flow]
  | _, _, .forward e p, s => by
    have ih := sum_flow_mul_grad p s
    simp only [Lattice.Path.flow, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
      ih]
    simp [Pi.single_apply]
  | _, _, .backward e p, s => by
    have ih := sum_flow_mul_grad p s
    simp only [Lattice.Path.flow, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
      ih]
    simp [Pi.single_apply]
    have h2 : (2 : ZMod 2) = 0 := rfl
    linear_combination (s (Λ.src e) - s (Λ.dst e)) * h2

end Flow

section ToricCode

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- The toric code state `Ψ_TC = Σ_s |∂s⟩` of the links, the uniform superposition of the
coboundaries (unnormalized; on a connected graph each coboundary occurs twice). -/
def toricCode (t : E → ZMod 2) : ℂ :=
  ∑ s, if grad Λ s = t then 1 else 0

theorem toricCode_ne_zero_iff (t : E → ZMod 2) : toricCode Λ t ≠ 0 ↔ ∃ s, grad Λ s = t := by
  rw [toricCode, Finset.sum_boole, Nat.cast_ne_zero, Finset.card_ne_zero,
    Finset.filter_nonempty_iff]
  simp

/-- **The star operators fix the toric code state**: `Ψ_TC (t + ∂r) = Ψ_TC t`; for
`r = δ_v` this is invariance under `∏_{e ∋ v} τ^x_e`. -/
theorem toricCode_add_grad (t : E → ZMod 2) (r : V → ZMod 2) :
    toricCode Λ (t + grad Λ r) = toricCode Λ t := by
  refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun s ↦ ?_
  simp only [Equiv.coe_addRight, map_add]
  exact if_congr (eq_add_iff _ _ _) rfl rfl

variable (V E) in
/-- The product state `|+⟩^{⊗V} ⊗ |1⟩^{⊗E}` (unnormalized): every matter configuration with
weight one, every link in `|1⟩`. -/
def vacuum : State V E :=
  fun x ↦ if x.2 = 0 then 1 else 0

variable [DecidableEq E] in
/-- **The gauged product state is the toric code**: `C ∏_v P_v (|+⟩^{⊗V} ⊗ |1⟩^{⊗E})` is
`|+⟩^{⊗V} ⊗ Ψ_TC`, up to the factor `2^{-|V|}`. Source: arXiv:1407.1025v2, lines 261–265 at
`β_z = β_x = 0`. -/
theorem cnot_gaugeAverage_vacuum (x : Config V E) :
    cnot Λ (gaugeAverage Λ (vacuum V E)) x =
      ((2 : ℂ) ^ Fintype.card V)⁻¹ * toricCode Λ x.2 := by
  simp only [cnot_apply, gaugeAverage_apply, vacuum, toricCode]
  congr 1
  refine Fintype.sum_equiv (Equiv.addLeft x.1) _ _ fun r ↦ ?_
  simp only [Equiv.coe_addLeft, map_add, add_eq_zero_iff]
  exact if_congr ((eq_add_iff _ _ _).trans (by rw [add_comm])) rfl rfl

end ToricCode

section Gauging

/-! ### The gauging map

The gauged states of the example are those of the gauging map `LGT.GroupElement.gaugingMap` of
`ℤ₂` with Higgs matter, `G φ = P (φ ⊗ ⊗_e |1⟩_e)`, read in the coordinates of the product
basis. -/

open ManyBody

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (V) in
/-- The product basis of the matter qubits, indexed by the matter configurations. -/
abbrev matterBasis :
    Module.Basis (V → ZMod 2) ℂ (⨂[ℂ] _ : V, (Multiplicative (ZMod 2) →₀ ℂ)) :=
  basisVecBasis ℂ fun _ : V ↦ Multiplicative (ZMod 2)

omit [DecidableEq V] [DecidableEq E] in
/-- The coordinates of `φ ⊗ ⊗_e |1⟩_e`: those of `φ` on the configurations with every link in
`|1⟩`, and zero elsewhere. -/
theorem stateBasis_equivFun_tmul_vacuum (φ : ⨂[ℂ] _ : V, (Multiplicative (ZMod 2) →₀ ℂ))
    (x : Config V E) :
    (stateBasis V E).equivFun (φ ⊗ₜ basisVec ℂ (1 : E → Multiplicative (ZMod 2))) x =
      if x.2 = 0 then (matterBasis V).equivFun φ x.1 else 0 := by
  classical
  obtain ⟨s, t⟩ := x
  refine (Module.Basis.tensorProduct_repr_tmul_apply
    (basisVecBasis ℂ fun _ : V ↦ Multiplicative (ZMod 2))
    (basisVecBasis ℂ fun _ : E ↦ Multiplicative (ZMod 2)) φ _ s t).trans ?_
  rw [← basisVecBasis_apply, Module.Basis.repr_self]
  erw [Finsupp.single_apply]
  by_cases ht : t = 0
  · subst ht
    exact (congrArg (· • _) (ite_eq_left rfl)).trans
      ((one_smul ℂ _).trans (ite_eq_left rfl).symm)
  · exact (congrArg (· • _) (ite_eq_right fun h ↦ ht h.symm)).trans
      ((zero_smul ℂ _).trans (ite_eq_right ht).symm)

/-- **The gauging map of the example**: the gauging map of `ℤ₂` with Higgs matter sends a matter
state `φ` to the average over gauge transformations of `φ ⊗ |1⟩^{⊗E}`, in the coordinates of the
product basis. Source: arXiv:1407.1025v2, lines 111–112 (`G ψ = P (ψ ⊗ ⊗_e |1⟩_e)`) and
line 257 (`|Ψ_{β_z, 0}⟩ = G |ψ_{β_z}⟩`). -/
theorem equivFun_gaugingMap (φ : ⨂[ℂ] _ : V, (Multiplicative (ZMod 2) →₀ ℂ)) :
    (stateBasis V E).equivFun
        (GroupElement.gaugingMap (fun _ ↦ GroupElement.higgsMatter signRep ()) Λ φ) =
      gaugeAverage Λ (fun x ↦ if x.2 = 0 then (matterBasis V).equivFun φ x.1 else 0) := by
  have h : (fun x : Config V E ↦ if x.2 = 0 then (matterBasis V).equivFun φ x.1 else 0) =
      (stateBasis V E).equivFun (φ ⊗ₜ basisVec ℂ (1 : E → Multiplicative (ZMod 2))) :=
    funext fun x ↦ (stateBasis_equivFun_tmul_vacuum φ x).symm
  rw [h, GroupElement.gaugingMap_apply, gaugeAverage, system, GaugeSystem.map_gaugeProjector,
    AlgEquiv.coe_toAlgHom, LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]

/-- **The example's gauging of a matter state is the gauging map**: for a matter wave function
`χ`, the average over gauge transformations of `χ ⊗ |1⟩^{⊗E}` is the gauging map of the matter
state with coordinates `χ`. Source: arXiv:1407.1025v2, lines 111–112 and 257. -/
theorem gaugeAverage_eq_gaugingMap (χ : (V → ZMod 2) → ℂ) :
    gaugeAverage Λ (fun x ↦ if x.2 = 0 then χ x.1 else (0 : ℂ)) =
      (stateBasis V E).equivFun (GroupElement.gaugingMap
        (fun _ ↦ GroupElement.higgsMatter signRep ()) Λ ((matterBasis V).equivFun.symm χ)) := by
  rw [equivFun_gaugingMap, LinearEquiv.apply_symm_apply]

/-- **The gauged product state is the gauging map of `|+⟩^{⊗V}`**: `∏_v P_v (|+⟩^{⊗V} ⊗
|1⟩^{⊗E}) = G |+⟩^{⊗V}`, with `|+⟩^{⊗V} = Σ_s |s⟩` unnormalized. Source: arXiv:1407.1025v2,
lines 251–257 at `β_z = 0`. -/
theorem gaugeAverage_vacuum_eq_gaugingMap :
    gaugeAverage Λ (vacuum V E) =
      (stateBasis V E).equivFun (GroupElement.gaugingMap
        (fun _ ↦ GroupElement.higgsMatter signRep ()) Λ
        (∑ s : V → Multiplicative (ZMod 2), basisVec ℂ s)) := by
  have h : (∑ s : V → Multiplicative (ZMod 2), basisVec ℂ s) =
      (matterBasis V).equivFun.symm 1 := by
    rw [Module.Basis.equivFun_symm_apply]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [← basisVecBasis_apply]
      exact (one_smul ℂ _).symm
  rw [h, ← gaugeAverage_eq_gaugingMap]
  rfl

/-- **The gauging map of `|+⟩^{⊗V}` is the toric code**: `C G |+⟩^{⊗V} = |+⟩^{⊗V} ⊗ Ψ_TC`, up to
the factor `2^{-|V|}`. Source: arXiv:1407.1025v2, lines 261–265 at `β_z = β_x = 0`. -/
theorem cnot_gaugingMap_plus (x : Config V E) :
    cnot Λ ((stateBasis V E).equivFun (GroupElement.gaugingMap
        (fun _ ↦ GroupElement.higgsMatter signRep ()) Λ
        (∑ s : V → Multiplicative (ZMod 2), basisVec ℂ s))) x =
      ((2 : ℂ) ^ Fintype.card V)⁻¹ * toricCode Λ x.2 := by
  rw [← gaugeAverage_vacuum_eq_gaugingMap, cnot_gaugeAverage_vacuum]

end Gauging

section Filtered

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **The loop operators fix the toric code state**: on the configurations where `Ψ_TC` is
nonzero, the parity of the flux `Σ_{e ∈ ℓ} t_e` through any closed path `ℓ` vanishes, so
`∏_{e ∈ ℓ} τ^z_e Ψ_TC = Ψ_TC`. -/
theorem sum_flow_mul_eq_zero_of_toricCode_ne_zero {x : V} (p : Λ.Path x x) {t : E → ZMod 2}
    (ht : toricCode Λ t ≠ 0) : ∑ e, ((p.flow e : ℤ) : ZMod 2) * t e = 0 := by
  obtain ⟨s, rfl⟩ := (toricCode_ne_zero_iff Λ t).mp ht
  rw [sum_flow_mul_grad, sub_self]

/-- **The filtered gauged states of the source.** Let `F_z` multiply by a function `F` of the
`σ^z_{e⁻} σ^z_{e⁺}`, and let `F_x` be built from the `τ^x_e`. Then the CNOT circuit sends
`F_x ∏_v P_v F_z (|+⟩^{⊗V} ⊗ |1⟩^{⊗E})` to `F_x F'_z (|+⟩^{⊗V} ⊗ Ψ_TC)`, up to `2^{-|V|}`, where
`F'_z` multiplies by the same function of the `τ^z_e`. With `F t = ∏_e e^{β_z (-1)^{t_e}/4}`
and `F_x = ∏_e e^{β_x τ^x_e/4}` this is `Ψ̃_{β_z, β_x} = ∏_e e^{β_x τ^x_e/4} e^{β_z τ^z_e/4}
Ψ_TC ⊗ |+⟩^{⊗V}`. Source: arXiv:1407.1025v2, lines 261–265. -/
theorem cnot_filtered (F : (E → ZMod 2) → ℂ) {Fx : Module.End ℂ (State V E)}
    (hFx : Fx ∈ Algebra.adjoin ℂ (Set.range tauX)) :
    cnot Λ (Fx (gaugeAverage Λ (diag (fun x ↦ F (grad Λ x.1)) (vacuum V E)))) =
      Fx (diag (fun x ↦ F x.2)
        (fun x ↦ ((2 : ℂ) ^ Fintype.card V)⁻¹ * toricCode Λ x.2)) := by
  have hvac : diag (fun x ↦ F (grad Λ x.1)) (vacuum V E) =
      diag (fun x ↦ F (x.2 + grad Λ x.1)) (vacuum V E) := by
    refine funext fun x ↦ ?_
    by_cases hx : x.2 = 0 <;> simp [vacuum, hx]
  have hC : cnot Λ (gaugeAverage Λ (vacuum V E)) =
      fun x ↦ ((2 : ℂ) ^ Fintype.card V)⁻¹ * toricCode Λ x.2 :=
    funext (cnot_gaugeAverage_vacuum Λ)
  rw [hvac, ← mul_apply_eq_comp (cnot Λ), (commute_cnot_of_mem_adjoin Λ hFx).eq,
    mul_apply_eq_comp, ← mul_apply_eq_comp (gaugeAverage Λ), gaugeAverage_mul_diag,
    mul_apply_eq_comp, ← mul_apply_eq_comp (cnot Λ), cnot_mul_diag, mul_apply_eq_comp,
    hC]

end Filtered

end Z2GaugeHiggs

end LGT

end
