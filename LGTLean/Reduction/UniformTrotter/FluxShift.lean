/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.UniformTrotter.CommutingUnitaries
import LGTLean.Reduction.UniformTrotter.StrangStep

/-!
# Electric and magnetic energy on the integer fluxes

On `ℓ²(E → ℤ)`, `E` the links of a finite lattice, let

`A = (g²/2) Σ_e x_e²`, `B = (1/(2g²)) Σ_p (2 - T_p - T_p†)`, `(T_p ψ)(x) = ψ(x + w_p)`,

`w_p` the flow of the loop `p`; `A + B` is the Kogut–Susskind Hamiltonian of compact QED plus the
constant `|P|/g²`, which makes both terms nonnegative. The flux `x_e` has the bounded commutator
`J_e = [x_e, B]`, and all the `J_e` commute with `B`. So

* `e^{i s B} x_e e^{-i s B} = x_e - i s J_e`, and
  `e^{i s B} A e^{-i s B} = A - i s [A, B] - (s²/2) g² Σ_e J_e²`
  (`LGT.UniformTrotter.IsFlux.expI_apply`).

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.UniformTrotter.shift` — the translation of the fluxes.
* `LGT.UniformTrotter.electricEnergy`, `LGT.UniformTrotter.magneticEnergy` — `A` and `B`.
* `LGT.UniformTrotter.fluxCurrent`, `LGT.UniformTrotter.fluxCurvature` — `J_e = [x_e, B]` and
  `K_e = [x_e, J_e]`.
* `LGT.UniformTrotter.IsFlux` — the vectors `x_e ψ` and `x_e² ψ`.
-/

open scoped ENNReal ComplexConjugate lp
open Filter Topology

noncomputable section

namespace LGT

namespace UniformTrotter

open FluxTail

variable {E P : Type*} [Fintype E] [Fintype P]

/-! ### Translations of the fluxes -/

/-- **The translation of the fluxes**, `(T_v ψ)(x) = ψ(x + v)`. -/
def shift (v : E → ℤ) : ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ) :=
  hopOp (fun _ ↦ 1) (C := 1) (fun _ ↦ by simp) (Equiv.addRight v)

omit [Fintype E] in
theorem shift_apply (v : E → ℤ) (ψ : ℓ²(E → ℤ, ℂ)) (x : E → ℤ) : shift v ψ x = ψ (x + v) :=
  one_mul _

omit [Fintype E] in
theorem star_shift (v : E → ℤ) : star (shift v) = shift (-v) := by
  rw [ContinuousLinearMap.star_eq_adjoint, shift, adjoint_hopOp]
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ ?_
  rw [hopOp_apply, shift_apply, map_one, one_mul, Equiv.addRight_symm, Equiv.coe_addRight]

omit [Fintype E] in
theorem shift_mul_shift (v v' : E → ℤ) : shift v * shift v' = shift (v + v') :=
  ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ by
    rw [mul_apply_eq_comp, shift_apply, shift_apply, shift_apply, add_assoc]

omit [Fintype E] in
theorem shift_zero : shift (0 : E → ℤ) = 1 :=
  ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ by
    rw [shift_apply, add_zero]
    rfl

omit [Fintype E] [Fintype P] in
/-- The translations are commuting unitary operators. -/
theorem isCommutingUnitary_shift (w : P → E → ℤ) : IsCommutingUnitary fun p ↦ shift (w p) where
  star_mul_self p := by rw [star_shift, shift_mul_shift, neg_add_cancel, shift_zero]
  mul_star_self p := by rw [star_shift, shift_mul_shift, add_neg_cancel, shift_zero]
  comm p p' := by rw [commute_iff_eq, shift_mul_shift, shift_mul_shift, add_comm]
  comm_star p p' := by
    rw [commute_iff_eq, star_shift, shift_mul_shift, shift_mul_shift, add_comm]

/-! ### The energies and their commutators -/

variable (w : P → E → ℤ) (g : ℝ)

/-- **The electric energy** `(g²/2) Σ_e x_e²`. -/
def electricEnergy (x : E → ℤ) : ℝ :=
  g ^ 2 / 2 * ∑ e, (x e : ℝ) ^ 2

/-- **The magnetic energy** `(1/(2g²)) Σ_p (2 - T_p - T_p†)`. -/
def magneticEnergy : ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ) :=
  magnetic (fun p ↦ shift (w p)) (g ^ 2)⁻¹

/-- **The current of a link**, `J_e = [x_e, B] = (1/(2g²)) Σ_p w_p(e) (T_p - T_p†)`. -/
def fluxCurrent (e : E) : ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ) :=
  current (fun p ↦ shift (w p)) (g ^ 2)⁻¹ w e

/-- **The curvature of a link**, `K_e = [x_e, J_e] = -(1/(2g²)) Σ_p w_p(e)² (T_p + T_p†)`. -/
def fluxCurvature (e : E) : ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ) :=
  (((g ^ 2)⁻¹ / 2 : ℝ) : ℂ) •
    ∑ p, (-(w p e : ℂ) ^ 2) • (shift (w p) + star (shift (w p)))

omit [Fintype E] in
private theorem isMul_shift (v : E → ℤ) (e : E) {ψ φ : ℓ²(E → ℤ, ℂ)}
    (h : IsMul (fun x : E → ℤ ↦ (x e : ℝ)) ψ φ) :
    IsMul (fun x : E → ℤ ↦ (x e : ℝ)) (shift v ψ) (shift v φ - (v e : ℂ) • shift v ψ) :=
  fun x ↦ by
    rw [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, shift_apply, shift_apply, h]
    simp only [Pi.add_apply, smul_eq_mul]
    push_cast
    ring

omit [Fintype E] in
/-- `[x_e, B] = J_e`. -/
theorem isMul_magneticEnergy (e : E) (ψ φ : ℓ²(E → ℤ, ℂ))
    (h : IsMul (fun x : E → ℤ ↦ (x e : ℝ)) ψ φ) :
    IsMul (fun x : E → ℤ ↦ (x e : ℝ)) (magneticEnergy w g ψ)
      (magneticEnergy w g φ + fluxCurrent w g e ψ) := by
  have key := (IsMul.sum Finset.univ fun p (_ : p ∈ Finset.univ) ↦
    ((h.smul 2).add ((isMul_shift (w p) e h).smul (-1))).add
      ((isMul_shift (-w p) e h).smul (-1))).smul (((g ^ 2)⁻¹ / 2 : ℝ) : ℂ)
  convert key using 1
  · rw [magneticEnergy, magnetic, smul_apply, sum_apply]
    refine congrArg _ (Finset.sum_congr rfl fun p _ ↦ ?_)
    rw [sub_apply, sub_apply, two_apply, star_shift]
    module
  · rw [magneticEnergy, magnetic, fluxCurrent, current, smul_apply, smul_apply, sum_apply,
      sum_apply, ← smul_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun p _ ↦ ?_)
    rw [sub_apply, sub_apply, two_apply, star_shift, smul_apply, sub_apply, Pi.neg_apply]
    push_cast
    module

omit [Fintype E] in
/-- `[x_e, J_e] = K_e`. -/
theorem isMul_fluxCurrent (e : E) (ψ φ : ℓ²(E → ℤ, ℂ))
    (h : IsMul (fun x : E → ℤ ↦ (x e : ℝ)) ψ φ) :
    IsMul (fun x : E → ℤ ↦ (x e : ℝ)) (fluxCurrent w g e ψ)
      (fluxCurrent w g e φ + fluxCurvature w g e ψ) := by
  have key := (IsMul.sum Finset.univ fun p (_ : p ∈ Finset.univ) ↦
    ((isMul_shift (w p) e h).smul (w p e : ℂ)).add
      ((isMul_shift (-w p) e h).smul (-(w p e : ℂ)))).smul (((g ^ 2)⁻¹ / 2 : ℝ) : ℂ)
  convert key using 1
  · rw [fluxCurrent, current, smul_apply, sum_apply]
    refine congrArg _ (Finset.sum_congr rfl fun p _ ↦ ?_)
    rw [smul_apply, sub_apply, star_shift]
    module
  · rw [fluxCurrent, current, fluxCurvature, smul_apply, smul_apply, sum_apply, sum_apply,
      ← smul_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun p _ ↦ ?_)
    rw [smul_apply, sub_apply, star_shift, smul_apply, add_apply, Pi.neg_apply]
    push_cast
    module

/-! ### The vectors `x_e ψ` and `x_e² ψ` -/

/-- **The fluxes of a state in the domain of the electric energy**: `η e = x_e ψ`,
`ζ e = x_e² ψ`. -/
structure IsFlux (ψ : ℓ²(E → ℤ, ℂ)) (η ζ : E → ℓ²(E → ℤ, ℂ)) : Prop where
  first : ∀ e, IsMul (fun x : E → ℤ ↦ (x e : ℝ)) ψ (η e)
  second : ∀ e, IsMul (fun x : E → ℤ ↦ (x e : ℝ)) (η e) (ζ e)

/-- **The commutator** `[A, B] ψ = g² Σ_e J_e x_e ψ + (g²/2) Σ_e K_e ψ`. -/
def commutator (ψ : ℓ²(E → ℤ, ℂ)) (η : E → ℓ²(E → ℤ, ℂ)) : ℓ²(E → ℤ, ℂ) :=
  ((g ^ 2 : ℝ) : ℂ) • ∑ e, fluxCurrent w g e (η e) +
    ((g ^ 2 / 2 : ℝ) : ℂ) • ∑ e, fluxCurvature w g e ψ

variable {w g} {ψ : ℓ²(E → ℤ, ℂ)} {η ζ : E → ℓ²(E → ℤ, ℂ)}

namespace IsFlux

/-- The electric energy from the squares of the fluxes. -/
theorem isMul_electricEnergy (h : IsFlux ψ η ζ) :
    IsMul (electricEnergy g) ψ (((g ^ 2 / 2 : ℝ) : ℂ) • ∑ e, ζ e) := fun x ↦ by
  rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum, Finset.sum_apply, electricEnergy, smul_eq_mul]
  simp only [h.second _ x, h.first _ x]
  push_cast
  rw [mul_assoc, Finset.sum_mul]
  exact congrArg _ (Finset.sum_congr rfl fun e _ ↦ by ring)

omit [Fintype E] in
theorem phase_apply (h : IsFlux ψ η ζ) (f : (E → ℤ) → ℝ) (s : ℝ) :
    IsFlux (phase f s ψ) (fun e ↦ phase f s (η e)) (fun e ↦ phase f s (ζ e)) :=
  ⟨fun e ↦ (h.first e).phase_apply f s, fun e ↦ (h.second e).phase_apply f s⟩

/-- The commutator with the magnetic energy, `A B ψ = B A ψ + [A, B] ψ`. -/
theorem isMul_magneticEnergy (h : IsFlux ψ η ζ) :
    IsMul (electricEnergy g) (magneticEnergy w g ψ)
      (magneticEnergy w g (((g ^ 2 / 2 : ℝ) : ℂ) • ∑ e, ζ e) + commutator w g ψ η) := by
  have h' : IsFlux (magneticEnergy w g ψ)
      (fun e ↦ magneticEnergy w g (η e) + fluxCurrent w g e ψ)
      (fun e ↦ magneticEnergy w g (ζ e) + fluxCurrent w g e (η e) +
        (fluxCurrent w g e (η e) + fluxCurvature w g e ψ)) :=
    ⟨fun e ↦ UniformTrotter.isMul_magneticEnergy w g e _ _ (h.first e), fun e ↦
      (UniformTrotter.isMul_magneticEnergy w g e _ _ (h.second e)).add
        (isMul_fluxCurrent w g e _ _ (h.first e))⟩
  convert h'.isMul_electricEnergy (g := g) using 1
  rw [commutator, map_smul, map_sum]
  simp only [Finset.sum_add_distrib]
  push_cast
  module

/-- **The translation of the electric energy by the magnetic evolution**:
`A e^{-i s B} ψ = e^{-i s B} (A ψ - i s [A, B] ψ - (s²/2) g² Σ_e J_e² ψ)`. -/
theorem expI_apply (h : IsFlux ψ η ζ) (s : ℝ) :
    IsMul (electricEnergy g) (expI (magneticEnergy w g) s ψ)
      (expI (magneticEnergy w g) s (((g ^ 2 / 2 : ℝ) : ℂ) • ∑ e, ζ e +
        (-(Complex.I * s) • commutator w g ψ η -
          ((s ^ 2 / 2 : ℝ) : ℂ) • ((g ^ 2 : ℝ) : ℂ) •
            ∑ e, fluxCurrent w g e (fluxCurrent w g e ψ)))) := by
  have hc : ∀ e, Commute (fluxCurrent w g e) (magneticEnergy w g) := fun e ↦
    (commute_magnetic_current (isCommutingUnitary_shift w) e).symm
  have h1 := fun e ↦ (h.first e).expI_apply (UniformTrotter.isMul_magneticEnergy w g e) (hc e) s
  have h2 := fun e ↦ (h.second e).add
    ((isMul_fluxCurrent w g e _ _ (h.first e)).smul (-(Complex.I * s)))
  have h3 := fun e ↦ (h2 e).expI_apply (UniformTrotter.isMul_magneticEnergy w g e) (hc e) s
  have h' : IsFlux (expI (magneticEnergy w g) s ψ)
      (fun e ↦ expI (magneticEnergy w g) s (η e + (-(Complex.I * s)) • fluxCurrent w g e ψ)) _ :=
    ⟨fun e ↦ by simpa only [neg_smul, ← sub_eq_add_neg] using h1 e, h3⟩
  convert h'.isMul_electricEnergy (g := g) using 1
  rw [← map_sum, ← map_smul]
  congr 1
  rw [commutator]
  simp only [map_add, map_smul, smul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.smul_sum]
  have hI : (Complex.I * s) * (Complex.I * s) = -(s : ℂ) ^ 2 := by
    linear_combination (s : ℂ) ^ 2 * Complex.I_mul_I
  simp only [smul_smul, mul_neg, hI]
  push_cast
  module

end IsFlux

end UniformTrotter

end LGT
