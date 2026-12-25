/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.RectangularTorus
import LGTLean.Models.PureFlux.Defs
import LGTLean.Realization.FluxLink

/-!
# The `U(1)` quantum link model with spin `1/2` on the rectangular torus

Every link of the square lattice with periodic boundary conditions carries a spin `1/2`. The
electric field is `E = S³` and the link variable is `U = S⁺`. A basis state is a configuration
`s : links → Bool`, with `true` for the electric field `1/2`. The model is the gauge system of the
library with the link `LGT.QuantumLink.spinHalf`, which has integer flux `0` or `1`, that is, the
electric field plus `1/2`, and without matter; the plaquette operator
```
U_□ = U_{r,x} U_{r+x,y} U†_{r+y,x} U†_{r,y}
```
is its Wilson line along `LGT.rectangularPlaquette`. The Hamiltonian is `O_kin + λ O_pot` with
```
O_kin = -Σ_□ (U_□ + U_□†) ,   O_pot = Σ_□ (U_□ + U_□†)² .
```
On the basis, `U_□ + U_□†` reverses the four links of a flippable plaquette, one around which the
electric field circulates, and annihilates the configurations in which the plaquette is not
flippable; `(U_□ + U_□†)²` is the projection on the configurations in which it is flippable.

Source: Sau, Stornati, Banerjee and Sen, arXiv:2311.06773v1, lines 168–204 and `eq:H1`;
Biswas, Banerjee and Sen, arXiv:2202.03451v3, lines 316–425.

## Main definitions

* `LGT.QuantumLink.system` — the gauge system, on any finite lattice.
* `LGT.QuantumLink.plaquetteOp`, `LGT.QuantumLink.plaquetteOpRev` — `U_□` and `U_□†`.
* `LGT.QuantumLink.kinPlaquette`, `LGT.QuantumLink.potPlaquette`, `LGT.QuantumLink.kinetic`,
  `LGT.QuantumLink.potential`.
* `LGT.QuantumLink.electricField`, `LGT.QuantumLink.gauss`, `LGT.QuantumLink.winding`,
  `LGT.QuantumLink.chargeConj`.

## Main results

* `LGT.QuantumLink.kinPlaquette_apply`, `LGT.QuantumLink.potPlaquette_apply`,
  `LGT.QuantumLink.kinetic_apply` — the operators on wave functions.
-/

open scoped TensorProduct
open Finset ManyBody

noncomputable section

namespace LGT

namespace QuantumLink

/-- **The link of the quantum link model with spin `1/2`**: the flux `0` for spin down and `1` for
spin up, the electric field `S³` plus `1/2`, and the link variable `S⁺`. This is the link
`LGT.FluxLink.weighted` on the fluxes `0` and `1` with weight one, on the basis `Bool`. Source:
arXiv:2311.06773v1, lines 172–174. -/
def spinHalf (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜] : FluxLink 𝕜 Bool where
  flux x := if x then 1 else 0
  raise := Finsupp.linearCombination 𝕜 fun x ↦ if x then 0 else Finsupp.single true 1
  lower := Finsupp.linearCombination 𝕜 fun x ↦ if x then Finsupp.single false 1 else 0
  flux_raise x y h := by
    cases x <;> cases y <;> simp_all
  lower_eq_star x y := by
    cases x <;> cases y <;> simp

variable {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]

theorem spinHalf_raise_single (x : Bool) :
    (spinHalf 𝕜).raise (Finsupp.single x 1) = Finsupp.single true (if x then 0 else 1) := by
  cases x <;> simp [spinHalf]

theorem spinHalf_lower_single (x : Bool) :
    (spinHalf 𝕜).lower (Finsupp.single x 1) = Finsupp.single false (if x then 1 else 0) := by
  cases x <;> simp [spinHalf]

/-! ### The gauge system -/

section System

variable {G : Type*} [Group G] (c : G →* 𝕜ˣ) {V E : Type*} [Finite V] [Finite E] [DecidableEq V]
  [DecidableEq E] (Λ : Lattice V E)

/-- **The gauge system of the quantum link model** on a finite lattice: the links
`LGT.QuantumLink.spinHalf` and no matter, on the functions of the link configuration. The group
enters only through the character `c`; for `U(1)` it is the inclusion. -/
def system : GaugeSystem Λ (AbelianFlux.charRep c) (fun _ : E ↦ Module.End 𝕜 (Bool →₀ 𝕜))
    (fun _ : V ↦ Module.End 𝕜 (Unit →₀ 𝕜)) (Module.End 𝕜 ((E → Bool) →₀ 𝕜)) :=
  (GaugeSystem.tensor (ML := fun _ ↦ Bool →₀ 𝕜) (MM := fun _ ↦ Unit →₀ 𝕜) Λ
    (fun _ ↦ (spinHalf 𝕜).gaugeLink c) (fun _ ↦ Matter.trivial (AbelianFlux.charRep c) _)).map
      ((PureFlux.fluxEquiv 𝕜 Bool V E).conjAlgEquiv 𝕜).toAlgHom

/-- A link operator sending `|s e⟩` to `a |y⟩` sends `|s⟩` to `a |s'⟩`, with `s'` equal to `s`
except for the value `y` on `e`. -/
theorem linkEmb_single (e : E) (K : Module.End 𝕜 (Bool →₀ 𝕜)) (s : E → Bool) (y : Bool) (a : 𝕜)
    (hK : K (Finsupp.single (s e) 1) = Finsupp.single y a) :
    (system c Λ).linkEmb e K (Finsupp.single s 1) =
      Finsupp.single (Function.update s e y) a := by
  change PureFlux.fluxEquiv 𝕜 Bool V E (GaugeSystem.tensor (ML := fun _ ↦ Bool →₀ 𝕜)
    (MM := fun _ ↦ Unit →₀ 𝕜) Λ (fun _ ↦ (spinHalf 𝕜).gaugeLink c)
      (fun _ ↦ Matter.trivial (AbelianFlux.charRep c) _) |>.linkEmb e K
        ((PureFlux.fluxEquiv 𝕜 Bool V E).symm (Finsupp.single s 1))) = _
  rw [PureFlux.fluxEquiv_symm_single, one_smul,
    GaugeSystem.tensor_linkEmb_tensorBasis (XL := fun _ ↦ Bool) (XM := fun _ ↦ Unit) _ _ _ e K _ s y
      a hK, map_smul, PureFlux.fluxEquiv_tensorBasis, Finsupp.smul_single_one]

/-- The link variable raises the electric field of a link. -/
theorem U_single (e : E) (s : E → Bool) (a : 𝕜) :
    (system c Λ).U e () () (Finsupp.single s a) =
      Finsupp.single (Function.update s e true) (if s e then 0 else a) := by
  rw [← Finsupp.smul_single_one s a, map_smul]
  change a • (system c Λ).linkEmb e (spinHalf 𝕜).raise (Finsupp.single s 1) = _
  rw [linkEmb_single c Λ e _ s _ _ (spinHalf_raise_single _)]
  cases s e <;> simp

/-- The adjoint link variable lowers the electric field of a link. -/
theorem Urev_single (e : E) (s : E → Bool) (a : 𝕜) :
    (system c Λ).Urev e () () (Finsupp.single s a) =
      Finsupp.single (Function.update s e false) (if s e then a else 0) := by
  rw [← Finsupp.smul_single_one s a, map_smul]
  change a • (system c Λ).linkEmb e (spinHalf 𝕜).lower (Finsupp.single s 1) = _
  rw [linkEmb_single c Λ e _ s _ _ (spinHalf_lower_single _)]
  cases s e <;> simp

end System

/-! ### The torus -/

variable {M N : ℕ}

/-- **The links of the torus** of dimensions `M × N`: `(r, false)` from `r` to `r + x` and
`(r, true)` from `r` to `r + y`. -/
abbrev Link (M N : ℕ) : Type :=
  (ZMod M × ZMod N) × Bool

/-- **The states of the model**: the functions of the link configuration. -/
abbrev State (M N : ℕ) : Type :=
  (Link M N → Bool) →₀ ℂ

/-- **The electric field circulates counterclockwise** around the plaquette with lower left corner
`r`. -/
def IsCounterclockwise (r : ZMod M × ZMod N) (s : Link M N → Bool) : Prop :=
  s (r, false) = true ∧ s ((r.1 + 1, r.2), true) = true ∧
    s ((r.1, r.2 + 1), false) = false ∧ s (r, true) = false

/-- **The electric field circulates clockwise** around the plaquette with lower left corner
`r`. -/
def IsClockwise (r : ZMod M × ZMod N) (s : Link M N → Bool) : Prop :=
  s (r, false) = false ∧ s ((r.1 + 1, r.2), true) = false ∧
    s ((r.1, r.2 + 1), false) = true ∧ s (r, true) = true

instance (r : ZMod M × ZMod N) (s : Link M N → Bool) : Decidable (IsCounterclockwise r s) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (r : ZMod M × ZMod N) (s : Link M N → Bool) : Decidable (IsClockwise r s) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **A plaquette is flippable** if the electric field circulates around it. Source:
arXiv:2202.03451v3, `fig:plaq`. -/
def IsFlippable (r : ZMod M × ZMod N) (s : Link M N → Bool) : Prop :=
  IsCounterclockwise r s ∨ IsClockwise r s

instance (r : ZMod M × ZMod N) (s : Link M N → Bool) : Decidable (IsFlippable r s) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem IsCounterclockwise.not_isClockwise {r : ZMod M × ZMod N} {s : Link M N → Bool}
    (h : IsCounterclockwise r s) : ¬IsClockwise r s := fun h' ↦ by
  simp [IsClockwise, h.1] at h'

/-- **The reversal of the four links of a plaquette.** -/
def flip (r : ZMod M × ZMod N) (s : Link M N → Bool) : Link M N → Bool := fun e ↦
  if e = (r, false) ∨ e = ((r.1 + 1, r.2), true) ∨ e = ((r.1, r.2 + 1), false) ∨ e = (r, true)
    then !s e else s e

theorem flip_flip (r : ZMod M × ZMod N) (s : Link M N → Bool) : flip r (flip r s) = s := by
  funext e
  simp only [flip]
  split_ifs <;> simp

theorem isClockwise_flip {r : ZMod M × ZMod N} {s : Link M N → Bool} :
    IsClockwise r (flip r s) ↔ IsCounterclockwise r s := by
  simp [IsClockwise, IsCounterclockwise, flip]

theorem isCounterclockwise_flip {r : ZMod M × ZMod N} {s : Link M N → Bool} :
    IsCounterclockwise r (flip r s) ↔ IsClockwise r s := by
  simp [IsClockwise, IsCounterclockwise, flip]

theorem isFlippable_flip {r : ZMod M × ZMod N} {s : Link M N → Bool} :
    IsFlippable r (flip r s) ↔ IsFlippable r s := by
  rw [IsFlippable, isCounterclockwise_flip, isClockwise_flip, IsFlippable, or_comm]

variable [NeZero M] [NeZero N]

variable (M N) in
/-- The gauge system of the model on the torus, with the gauge group `ℂˣ`, which contains
`U(1)`. -/
abbrev torusSystem := system (MonoidHom.id ℂˣ) (rectangularTorus M N)

/-- **The plaquette operator** `U_□ = U_{r,x} U_{r+x,y} U†_{r+y,x} U†_{r,y}`, the Wilson line of the
plaquette with lower left corner `r`. Source: arXiv:2311.06773v1, line 176. -/
def plaquetteOp (r : ZMod M × ZMod N) : Module.End ℂ (State M N) :=
  (torusSystem M N).wilsonLine (rectangularPlaquette r) () ()

/-- **The adjoint plaquette operator** `U_□†`, the Wilson line of the reversed plaquette. -/
def plaquetteOpRev (r : ZMod M × ZMod N) : Module.End ℂ (State M N) :=
  (torusSystem M N).wilsonLine (rectangularPlaquette r).reverse () ()

/-- **The kinetic operator of a plaquette**, `U_□ + U_□†`. Source: arXiv:2311.06773v1, lines
174–178. -/
def kinPlaquette (r : ZMod M × ZMod N) : Module.End ℂ (State M N) :=
  plaquetteOp r + plaquetteOpRev r

/-- **The potential operator of a plaquette**, `(U_□ + U_□†)²`. Source: arXiv:2311.06773v1,
`eq:H1` and line 192. -/
def potPlaquette (r : ZMod M × ZMod N) : Module.End ℂ (State M N) :=
  kinPlaquette r ^ 2

variable (M N) in
/-- **The kinetic operator** `O_kin = -Σ_□ (U_□ + U_□†)`. Source: arXiv:2311.06773v1, `eq:H1`. -/
def kinetic : Module.End ℂ (State M N) :=
  -∑ r, kinPlaquette r

variable (M N) in
/-- **The potential operator** `O_pot = Σ_□ (U_□ + U_□†)²`. Source: arXiv:2311.06773v1,
`eq:H1`. -/
def potential : Module.End ℂ (State M N) :=
  ∑ r, potPlaquette r

/-- **The electric field** `E = S³` of a link. Source: arXiv:2311.06773v1, line 173. -/
def electricField (e : Link M N) : Module.End ℂ (State M N) :=
  diagEnd fun s ↦ if s e then 1 / 2 else -1 / 2

/-- **The Gauss law operator** `G_r = Σ_μ (E_{r,μ} - E_{r-μ,μ})`. Source: arXiv:2311.06773v1,
`eq:GL`. -/
def gauss (r : ZMod M × ZMod N) : Module.End ℂ (State M N) :=
  ∑ μ, (electricField (r, μ) - electricField (if μ then rectDown r else rectLeft r))

/-- **The winding number** `W_μ = L_μ⁻¹ Σ_r E_{r,μ}`, with `μ = false` for the first direction.
Source: arXiv:2311.06773v1, lines 233–235. -/
def winding (μ : Bool) : Module.End ℂ (State M N) :=
  ((if μ then N else M : ℕ) : ℂ)⁻¹ • ∑ r, electricField (r, μ)

omit [NeZero M] [NeZero N] in
/-- The reversal of all links. -/
def reverseAll : (Link M N → Bool) ≃ (Link M N → Bool) :=
  Equiv.piCongrRight fun _ ↦ Bool.involutive_not.toPerm

/-- **The charge conjugation**, which reverses the electric field of every link. Source:
arXiv:2311.06773v1, lines 230–233. -/
def chargeConj : Module.End ℂ (State M N) :=
  (Finsupp.domLCongr reverseAll).toLinearMap

/-! ### The operators on wave functions -/

section Fact

variable [Fact (1 < M)] [Fact (1 < N)]

theorem plaquetteOp_single (r : ZMod M × ZMod N) (s : Link M N → Bool) (a : ℂ) :
    plaquetteOp r (Finsupp.single s a) =
      Finsupp.single (flip r s) (if IsClockwise r s then a else 0) := by
  have h : plaquetteOp r (Finsupp.single s a) =
      (torusSystem M N).U (r, false) () () ((torusSystem M N).U ((r.1 + 1, r.2), true) () ()
        ((torusSystem M N).Urev ((r.1, r.2 + 1), false) () ()
          ((torusSystem M N).Urev (r, true) () () (Finsupp.single s a)))) := by
    simp only [plaquetteOp, rectangularPlaquette, GaugeSystem.wilsonLine_forward,
      GaugeSystem.wilsonLine_backward, GaugeSystem.wilsonLine_nil, Matrix.mul_apply, univ_unique,
      sum_singleton, PUnit.default_eq_unit, mul_one, mul_apply_eq_comp]
  rw [h, Urev_single, Urev_single, U_single, U_single]
  obtain ⟨x, y⟩ := r
  have h1 : x + 1 ≠ x := by simp
  have h2 : y + 1 ≠ y := by simp
  simp only [Function.update_apply, Prod.mk.injEq, h1, h1.symm, h2.symm, reduceCtorEq, and_false,
    and_true, ite_false]
  by_cases hc : IsClockwise (x, y) s
  · obtain ⟨h3, h4, h5, h6⟩ := hc
    rw [ite_eq_left (show IsClockwise (x, y) s from ⟨h3, h4, h5, h6⟩)]
    dsimp only at h3 h4 h5 h6
    simp only [h3, h4, h5, h6, Bool.false_eq_true, ite_false, ite_true]
    congr 1
    funext e
    simp only [Function.update_apply, flip]
    split_ifs <;> simp_all
  · rw [ite_eq_right hc, Finsupp.single_zero]
    convert Finsupp.single_zero _
    simp only [IsClockwise] at hc
    split_ifs <;> simp_all

theorem plaquetteOpRev_single (r : ZMod M × ZMod N) (s : Link M N → Bool) (a : ℂ) :
    plaquetteOpRev r (Finsupp.single s a) =
      Finsupp.single (flip r s) (if IsCounterclockwise r s then a else 0) := by
  have h : plaquetteOpRev r (Finsupp.single s a) =
      (torusSystem M N).U (r, true) () () ((torusSystem M N).U ((r.1, r.2 + 1), false) () ()
        ((torusSystem M N).Urev ((r.1 + 1, r.2), true) () ()
          ((torusSystem M N).Urev (r, false) () () (Finsupp.single s a)))) := by
    simp only [plaquetteOpRev, rectangularPlaquette, Lattice.Path.reverse, Lattice.Path.append,
      GaugeSystem.wilsonLine_forward,
      GaugeSystem.wilsonLine_backward, GaugeSystem.wilsonLine_nil, Matrix.mul_apply, univ_unique,
      sum_singleton, PUnit.default_eq_unit, mul_one, mul_apply_eq_comp]
  rw [h, Urev_single, Urev_single, U_single, U_single]
  obtain ⟨x, y⟩ := r
  have h1 : x + 1 ≠ x := by simp
  have h2 : y + 1 ≠ y := by simp
  simp only [Function.update_apply, Prod.mk.injEq, h1, h1.symm, h2, reduceCtorEq, and_false,
    and_true, ite_false]
  by_cases hc : IsCounterclockwise (x, y) s
  · obtain ⟨h3, h4, h5, h6⟩ := hc
    rw [ite_eq_left (show IsCounterclockwise (x, y) s from ⟨h3, h4, h5, h6⟩)]
    dsimp only at h3 h4 h5 h6
    simp only [h3, h4, h5, h6, Bool.false_eq_true, ite_false, ite_true]
    congr 1
    funext e
    simp only [Function.update_apply, flip]
    split_ifs <;> simp_all
  · rw [ite_eq_right hc, Finsupp.single_zero]
    convert Finsupp.single_zero _
    simp only [IsCounterclockwise] at hc
    split_ifs <;> simp_all

/-- **The kinetic operator of a plaquette** reverses its links if it is flippable and annihilates
the other configurations. Source: arXiv:2202.03451v3, `fig:plaq`. -/
theorem kinPlaquette_single (r : ZMod M × ZMod N) (s : Link M N → Bool) (a : ℂ) :
    kinPlaquette r (Finsupp.single s a) =
      Finsupp.single (flip r s) (if IsFlippable r s then a else 0) := by
  rw [kinPlaquette, LinearMap.add_apply, plaquetteOp_single, plaquetteOpRev_single,
    ← Finsupp.single_add]
  congr 1
  by_cases h : IsCounterclockwise r s
  · simp [IsFlippable, h, h.not_isClockwise]
  · simp [IsFlippable, h]

/-- The kinetic operator of a plaquette on a wave function. -/
theorem kinPlaquette_apply (r : ZMod M × ZMod N) (ψ : State M N) (s : Link M N → Bool) :
    kinPlaquette r ψ s = if IsFlippable r s then ψ (flip r s) else 0 := by
  induction ψ using Finsupp.induction_linear with
  | zero => simp
  | add ψ φ h1 h2 =>
    rw [map_add, Finsupp.add_apply, h1, h2, Finsupp.add_apply]
    split_ifs <;> simp
  | single t a =>
    rw [kinPlaquette_single]
    by_cases h : flip r t = s
    · subst h
      simp [isFlippable_flip, flip_flip]
    · have h1 : t ≠ flip r s := fun h2 ↦ h (by rw [h2, flip_flip])
      simp [Finsupp.single_eq_of_ne' h, Finsupp.single_eq_of_ne' h1]

/-- **The potential operator of a plaquette** is the projection on the configurations in which it
is flippable. Source: arXiv:2311.06773v1, lines 180–185. -/
theorem potPlaquette_apply (r : ZMod M × ZMod N) (ψ : State M N) (s : Link M N → Bool) :
    potPlaquette r ψ s = if IsFlippable r s then ψ s else 0 := by
  rw [potPlaquette, pow_two, mul_apply_eq_comp, kinPlaquette_apply, kinPlaquette_apply]
  simp only [isFlippable_flip, flip_flip]
  split_ifs <;> rfl

/-- The kinetic operator on a wave function. -/
theorem kinetic_apply (ψ : State M N) (s : Link M N → Bool) :
    kinetic M N ψ s = -∑ r, if IsFlippable r s then ψ (flip r s) else 0 := by
  simp only [kinetic, LinearMap.neg_apply, LinearMap.sum_apply, Finsupp.neg_apply,
    Finsupp.finsetSum_apply, kinPlaquette_apply]

end Fact

omit [NeZero M] [NeZero N] in
/-- The charge conjugation on a wave function. -/
theorem chargeConj_apply (ψ : State M N) (s : Link M N → Bool) :
    chargeConj ψ s = ψ fun e ↦ !s e :=
  rfl

omit [NeZero M] [NeZero N] in
theorem electricField_apply (e : Link M N) (ψ : State M N) (s : Link M N → Bool) :
    electricField e ψ s = (if s e then 1 / 2 else -1 / 2) * ψ s :=
  diagEnd_apply _ _ _

end QuantumLink

end LGT

end
