/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.CharP.Two
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic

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

States are functions on configurations; the normalizations are kept explicit.

Source: Haegeman, Van Acoleyen, Schuch, Cirac and Verstraete, arXiv:1407.1025v2, lines 249–265
(the `ℤ₂` gauge–Higgs example: `P_v`, the CNOT disentangler, the transformed Gauss law
`P̃_v = (1 + σ^x_v)/2`, and `Ψ̃_{β_z, β_x} = ∏_e e^{β_x τ^x_e/4} e^{β_z τ^z_e/4} Ψ_TC ⊗ |+⟩^{⊗V}`).

## Main definitions

* `LGT.Z2GaugeHiggs.grad` — the coboundary `(∂s)_e = s_{e⁻} - s_{e⁺}` (equal to the sum in `ℤ₂`).
* `LGT.Z2GaugeHiggs.gaussFlip`, `LGT.Z2GaugeHiggs.gaussProjector` — the Gauss operator and `P_v`.
* `LGT.Z2GaugeHiggs.gaugeAverage` — the average over all gauge transformations, `∏_v P_v`.
* `LGT.Z2GaugeHiggs.cnot` — the CNOT circuit.
* `LGT.Z2GaugeHiggs.toricCode` — the toric code state `Σ_s |∂s⟩`.

## Main results

* `LGT.Z2GaugeHiggs.cnot_mul_gaussFlip`, `LGT.Z2GaugeHiggs.cnot_mul_gaussProjector` — the Gauss
  law becomes `σ^x_v = 1`.
* `LGT.Z2GaugeHiggs.gaussLaw_iff` — the gauge-invariant states are `C (|+⟩^{⊗V} ⊗ φ)`.
* `LGT.Z2GaugeHiggs.cnot_gaugeAverage_vacuum` — the gauged product state is the toric code.
* `LGT.Z2GaugeHiggs.cnot_filtered` — the filtered states of the source.
* `LGT.Z2GaugeHiggs.toricCode_add_grad`,
  `LGT.Z2GaugeHiggs.sum_flow_mul_eq_zero_of_toricCode_ne_zero` — the star and loop operators
  fix the toric code state.
-/

open Finset

noncomputable section

namespace LGT

namespace Z2GaugeHiggs

variable {V E : Type*} (Λ : Lattice V E)

theorem add_self (x : E → ZMod 2) : x + x = 0 := by
  ext e
  exact CharTwo.add_self_eq_zero (x e)

theorem eq_add_iff (a b c : E → ZMod 2) : a = b + c ↔ a + c = b := by
  constructor
  · rintro rfl
    rw [add_assoc, add_self, add_zero]
  · rintro rfl
    rw [add_assoc, add_self, add_zero]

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
    add_self, add_zero]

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
Source: arXiv:1407.1025v2, lines 257–259. -/
def cnot : Module.End ℂ (State V E) :=
  LinearMap.funLeft ℂ ℂ fun x ↦ (x.1, x.2 + grad Λ x.1)

@[simp]
theorem cnot_apply (ψ : State V E) (x : Config V E) :
    cnot Λ ψ x = ψ (x.1, x.2 + grad Λ x.1) :=
  rfl

/-- The CNOT circuit is an involution. -/
theorem cnot_mul_cnot : cnot Λ * cnot Λ = (1 : Module.End ℂ (State V E)) := by
  refine LinearMap.ext fun ψ ↦ funext fun x ↦ ?_
  simp [add_assoc, add_self]

/-- **`C` turns `σ^z_{e⁻} σ^z_{e⁺} τ^z_e` into `τ^z_e`**: `C` intertwines multiplication by a
function `F` of `t + ∂s` with multiplication by the same function of `t`. -/
theorem cnot_mul_diag (F : (E → ZMod 2) → ℂ) :
    cnot Λ * diag (fun x ↦ F (x.2 + grad Λ x.1)) = diag (fun x ↦ F x.2) * cnot Λ := by
  refine LinearMap.ext fun ψ ↦ funext fun x ↦ ?_
  simp [add_assoc, add_self]

end Circuit

section MatterFlips

variable [DecidableEq V]

/-- `σ^x_v`. -/
def sigmaX (v : V) : Module.End ℂ (State V E) :=
  LinearMap.funLeft ℂ ℂ fun x ↦ (x.1 + Pi.single v 1, x.2)

@[simp]
theorem sigmaX_apply (v : V) (ψ : State V E) (x : Config V E) :
    sigmaX v ψ x = ψ (x.1 + Pi.single v 1, x.2) :=
  rfl

/-- The Gauss operator `σ^x_v ∏_{e ∋ v} τ^x_e`, the gauge transformation at `v` by `-1`. -/
def gaussFlip (v : V) : Module.End ℂ (State V E) :=
  LinearMap.funLeft ℂ ℂ fun x ↦ (x.1 + Pi.single v 1, x.2 + grad Λ (Pi.single v 1))

@[simp]
theorem gaussFlip_apply (v : V) (ψ : State V E) (x : Config V E) :
    gaussFlip Λ v ψ x = ψ (x.1 + Pi.single v 1, x.2 + grad Λ (Pi.single v 1)) :=
  rfl

/-- `P_v = (1 + σ^x_v ∏_{e ∋ v} τ^x_e)/2`. Source: arXiv:1407.1025v2, line 257. -/
def gaussProjector (v : V) : Module.End ℂ (State V E) :=
  (1 / 2 : ℂ) • (1 + gaussFlip Λ v)

/-- `P̃_v = (1 + σ^x_v)/2`. Source: arXiv:1407.1025v2, line 257. -/
def matterProjector (v : V) : Module.End ℂ (State V E) :=
  (1 / 2 : ℂ) • (1 + sigmaX v)

/-- **The CNOT circuit turns the Gauss operator into `σ^x_v`**: `C G_v = σ^x_v C`.
Source: arXiv:1407.1025v2, line 257. -/
theorem cnot_mul_gaussFlip (v : V) : cnot Λ * gaussFlip Λ v = sigmaX v * cnot Λ := by
  refine LinearMap.ext fun ψ ↦ funext fun x ↦ ?_
  simp [map_add, add_assoc]

/-- `C P_v = P̃_v C`. Source: arXiv:1407.1025v2, line 257. -/
theorem cnot_mul_gaussProjector (v : V) :
    cnot Λ * gaussProjector Λ v = matterProjector v * cnot Λ := by
  rw [gaussProjector, matterProjector, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
    cnot_mul_gaussFlip, mul_one, one_mul]

end MatterFlips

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

/-- The average over all gauge transformations, `∏_v P_v`: the projector onto the Gauss-law
subspace (`gaugeAverage_eq_self_iff`). -/
def gaugeAverage : Module.End ℂ (State V E) where
  toFun ψ x := ((2 : ℂ) ^ Fintype.card V)⁻¹ * ∑ r, ψ (x.1 + r, x.2 + grad Λ r)
  map_add' ψ φ := by
    ext x
    simp [Finset.sum_add_distrib, mul_add]
  map_smul' r ψ := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
theorem gaugeAverage_apply (ψ : State V E) (x : Config V E) :
    gaugeAverage Λ ψ x = ((2 : ℂ) ^ Fintype.card V)⁻¹ * ∑ r, ψ (x.1 + r, x.2 + grad Λ r) :=
  rfl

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
  simp only [Module.End.mul_apply, gaugeAverage_apply, diag_apply, map_add,
    add_grad_add_grad, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end Averages

section GaussLaw

variable [Finite V] [DecidableEq V]

/-- A function invariant under adding each `Pi.single v 1` is invariant under adding anything. -/
theorem apply_add_eq_of_forall_single {α : Type*} (φ : (V → ZMod 2) → α)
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

omit [Finite V] in
variable [Fintype V] in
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
`C ψ = |+⟩^{⊗V} ⊗ φ` for a state `φ` of the links. Source: arXiv:1407.1025v2, lines 257–259. -/
theorem gaussLaw_iff (ψ : State V E) :
    (∀ v, gaussFlip Λ v ψ = ψ) ↔ ∀ s t, cnot Λ ψ (s, t) = cnot Λ ψ (0, t) := by
  have hC : ∀ v, gaussFlip Λ v ψ = ψ ↔ sigmaX v (cnot Λ ψ) = cnot Λ ψ := by
    intro v
    constructor
    · intro h
      rw [← Module.End.mul_apply, ← cnot_mul_gaussFlip, Module.End.mul_apply, h]
    · intro h
      calc gaussFlip Λ v ψ = (cnot Λ * cnot Λ) (gaussFlip Λ v ψ) := by
            rw [cnot_mul_cnot, Module.End.one_apply]
        _ = cnot Λ ((cnot Λ * gaussFlip Λ v) ψ) := rfl
        _ = cnot Λ (sigmaX v (cnot Λ ψ)) := by rw [cnot_mul_gaussFlip]; rfl
        _ = ψ := by rw [h, ← Module.End.mul_apply, cnot_mul_cnot, Module.End.one_apply]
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

/-- **The gauged product state is the toric code**: `C ∏_v P_v (|+⟩^{⊗V} ⊗ |1⟩^{⊗E})` is
`|+⟩^{⊗V} ⊗ Ψ_TC`, up to the factor `2^{-|V|}`. Source: arXiv:1407.1025v2, lines 259–261 at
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
Ψ_TC ⊗ |+⟩^{⊗V}`. Source: arXiv:1407.1025v2, lines 253–261. -/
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
  rw [hvac, ← Module.End.mul_apply (cnot Λ), (commute_cnot_of_mem_adjoin Λ hFx).eq,
    Module.End.mul_apply, ← Module.End.mul_apply (gaugeAverage Λ), gaugeAverage_mul_diag,
    Module.End.mul_apply, ← Module.End.mul_apply (cnot Λ), cnot_mul_diag, Module.End.mul_apply,
    hC]

end Filtered

end Z2GaugeHiggs

end LGT

end
