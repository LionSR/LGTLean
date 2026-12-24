/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.UniformTrotter.CommutingUnitaries
import LGTLean.Reduction.UniformTrotter.StrangStep

/-!
# Electric and magnetic energy on the integer fluxes

Let `X` be a set of configurations that carry an integer flux `x_e` on every link `e ∈ E` of a
finite lattice, and on which the fluxes can be translated by every `v : E → ℤ`, `x ↦ x + v`
(`LGT.UniformTrotter.FluxSpace`). The two examples are the fluxes alone, `X = E → ℤ`, and the
fluxes together with the configurations `Y` of a matter field, `X = Y × (E → ℤ)`. On `ℓ²(X)` let

`A = (g²/2) Σ_e x_e²`, `B = (1/(2g²)) Σ_p (2 - T_p - T_p†)`, `(T_p ψ)(x) = ψ(x + w_p)`,

`w_p` the flow of the loop `p`; `A + B` is the Kogut–Susskind Hamiltonian of compact QED plus the
constant `|P|/g²`, which makes both terms nonnegative. The flux `x_e` has the bounded commutator
`J_e = [x_e, B]`, all the `J_e` commute with `B`, and
`[A, B] = g² Σ_e J_e x_e + (g²/2) Σ_e [x_e, J_e]`
(`LGT.UniformTrotter.IsFlux.isMul_magneticEnergy`).

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.UniformTrotter.FluxSpace` — configurations with integer fluxes and their translations.
* `LGT.UniformTrotter.shift` — the translation of the fluxes.
* `LGT.UniformTrotter.cellEnergy`, `LGT.UniformTrotter.cellGate` — the magnetic energy of one loop
  and its gate.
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

/-! ### Configurations with fluxes -/

/-- **Configurations with integer fluxes.** Every `x ∈ X` has a flux `x_e ∈ ℤ` on every link
`e ∈ E`, and the group `ℤ^E` acts on `X` by translations of the fluxes. -/
class FluxSpace (E : outParam Type*) (X : Type*) where
  /-- the fluxes of a configuration -/
  flux : X → E → ℤ
  /-- the translation of the fluxes, `x ↦ x + v` -/
  translate : (E → ℤ) → Equiv.Perm X
  translate_zero (x : X) : translate 0 x = x
  translate_add (v v' : E → ℤ) (x : X) : translate (v + v') x = translate v' (translate v x)
  flux_translate (v : E → ℤ) (x : X) : flux (translate v x) = flux x + v

export FluxSpace (flux translate translate_zero translate_add flux_translate)

/-- The fluxes alone. -/
instance (E : Type*) : FluxSpace E (E → ℤ) where
  flux x := x
  translate v := Equiv.addRight v
  translate_zero x := add_zero x
  translate_add v v' x := (add_assoc x v v').symm
  flux_translate _ _ := rfl

theorem translate_eq_add {E : Type*} (v x : E → ℤ) : translate v x = x + v :=
  rfl

/-- The fluxes together with the configurations of a matter field. -/
instance (Y E : Type*) : FluxSpace E (Y × (E → ℤ)) where
  flux x := x.2
  translate v := (Equiv.refl Y).prodCongr (Equiv.addRight v)
  translate_zero x := Prod.ext rfl (add_zero x.2)
  translate_add v v' x := Prod.ext rfl (add_assoc x.2 v v').symm
  flux_translate _ _ := rfl

variable {E P X : Type*} [Fintype E] [Fintype P] [FluxSpace E X]

omit [Fintype E] in
theorem translate_neg_translate (v : E → ℤ) (x : X) : translate (-v) (translate v x) = x := by
  rw [← translate_add, add_neg_cancel, translate_zero]

omit [Fintype E] in
theorem translate_symm_apply (v : E → ℤ) (x : X) : (translate v).symm x = translate (-v) x := by
  rw [Equiv.symm_apply_eq, ← translate_add, neg_add_cancel, translate_zero]

/-! ### Translations of the fluxes -/

/-- **The translation of the fluxes**, `(T_v ψ)(x) = ψ(x + v)`. -/
def shift (v : E → ℤ) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  hopOp (fun _ ↦ 1) (C := 1) (fun _ ↦ by simp) (translate v)

omit [Fintype E] in
theorem shift_apply (v : E → ℤ) (ψ : ℓ²(X, ℂ)) (x : X) :
    shift v ψ x = ψ (translate v x) :=
  one_mul _

omit [Fintype E] in
theorem star_shift (v : E → ℤ) :
    star (shift v : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) = shift (-v) := by
  rw [ContinuousLinearMap.star_eq_adjoint, shift, adjoint_hopOp]
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ ?_
  rw [hopOp_apply, shift_apply, map_one, one_mul, translate_symm_apply]

omit [Fintype E] in
theorem shift_mul_shift (v v' : E → ℤ) :
    (shift v * shift v' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) = shift (v + v') :=
  ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ by
    rw [mul_apply_eq_comp, shift_apply, shift_apply, shift_apply, translate_add]

omit [Fintype E] in
theorem shift_zero : (shift (0 : E → ℤ) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) = 1 :=
  ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ by
    rw [shift_apply, translate_zero]
    rfl

omit [Fintype E] in
theorem commute_shift_shift (v v' : E → ℤ) :
    Commute (shift v : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (shift v') := by
  rw [commute_iff_eq, shift_mul_shift, shift_mul_shift, add_comm]

/-! ### The energy of one loop -/

/-- The magnetic energy of one loop, `h = -(1/(2g²)) (T_v + T_v†)`, `T_v` the translation of the
fluxes by its flow `v`. -/
def cellEnergy (g : ℝ) (v : E → ℤ) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) • (shift v + star (shift v))

/-- The gate of one loop, `e^{-i s h}`. -/
def cellGate (g : ℝ) (v : E → ℤ) (s : ℝ) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  expI (cellEnergy g v) s

omit [Fintype E] in
theorem cellEnergy_apply (g : ℝ) (v : E → ℤ) (ψ : ℓ²(X, ℂ)) (x : X) :
    cellEnergy g v ψ x =
      ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ) * (ψ (translate v x) + ψ (translate (-v) x)) := by
  rw [cellEnergy, star_shift, smul_apply, add_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add,
    Pi.add_apply, shift_apply, shift_apply, smul_eq_mul]

omit [Fintype E] in
theorem isSelfAdjoint_cellEnergy (g : ℝ) (v : E → ℤ) :
    IsSelfAdjoint (cellEnergy g v : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) := by
  rw [cellEnergy, isSelfAdjoint_iff, star_smul, star_add, star_star, Complex.star_def,
    Complex.conj_ofReal, add_comm (star _)]

omit [Fintype E] in
theorem commute_cellEnergy (g : ℝ) (v v' : E → ℤ) :
    Commute (cellEnergy g v : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (cellEnergy g v') := by
  rw [cellEnergy, cellEnergy, star_shift, star_shift]
  exact ((((commute_shift_shift _ _).add_right (commute_shift_shift _ _)).add_left
    ((commute_shift_shift _ _).add_right (commute_shift_shift _ _))).smul_left _).smul_right _

omit [Fintype E] in
/-- An operator that commutes with the translations commutes with the energy of a loop. -/
theorem commute_cellEnergy_of_shift {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (h : ∀ v, Commute A (shift v))
    (g : ℝ) (v : E → ℤ) : Commute A (cellEnergy g v) := by
  rw [cellEnergy, star_shift]
  exact ((h v).add_right (h (-v))).smul_right _

omit [Fintype E] in
theorem norm_shift_apply (v : E → ℤ) (ψ : ℓ²(X, ℂ)) : ‖shift v ψ‖ = ‖ψ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← tsum_norm_sq, ← tsum_norm_sq, ← (translate v).tsum_eq (fun x ↦ ‖ψ x‖ ^ 2)]
  exact tsum_congr fun x ↦ by rw [shift_apply]

omit [Fintype E] in
/-- The energy of one loop has norm at most `1/g²`. -/
theorem norm_cellEnergy_le (g : ℝ) (v : E → ℤ) :
    ‖(cellEnergy g v : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))‖ ≤ (g ^ 2)⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ ↦ ?_
  rw [cellEnergy, smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (by positivity), star_shift, add_apply]
  have h := norm_add_le (shift v ψ) (shift (-v) ψ)
  rw [norm_shift_apply, norm_shift_apply] at h
  calc (g ^ 2)⁻¹ / 2 * ‖shift v ψ + shift (-v) ψ‖ ≤ (g ^ 2)⁻¹ / 2 * (‖ψ‖ + ‖ψ‖) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

omit [Fintype E] [Fintype P] in
/-- The translations are commuting unitary operators. -/
theorem isCommutingUnitary_shift (w : P → E → ℤ) :
    IsCommutingUnitary fun p ↦ (shift (w p) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) where
  star_mul_self p := by rw [star_shift, shift_mul_shift, neg_add_cancel, shift_zero]
  mul_star_self p := by rw [star_shift, shift_mul_shift, add_neg_cancel, shift_zero]
  comm p p' := by rw [commute_iff_eq, shift_mul_shift, shift_mul_shift, add_comm]
  comm_star p p' := by
    rw [commute_iff_eq, star_shift, shift_mul_shift, shift_mul_shift, add_comm]

/-! ### The energies and their commutators -/

variable (w : P → E → ℤ) (g : ℝ)

/-- **The electric energy** `(g²/2) Σ_e x_e²`. -/
def electricEnergy (x : X) : ℝ :=
  g ^ 2 / 2 * ∑ e, (flux x e : ℝ) ^ 2

/-- **The magnetic energy** `(1/(2g²)) Σ_p (2 - T_p - T_p†)`. -/
def magneticEnergy : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  magnetic (fun p ↦ shift (w p)) (g ^ 2)⁻¹

omit [Fintype E] in
/-- The magnetic energy is the sum of the energies of the loops plus the constant `|P|/g²`. -/
theorem sum_cellEnergy_add : ∑ p, cellEnergy g (w p) + ((Fintype.card P / g ^ 2 : ℝ) : ℂ) • 1 =
    (magneticEnergy w g : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) := by
  simp only [magneticEnergy, magnetic, cellEnergy, ← Finset.smul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ((Fintype.card P : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) * 2) =
      ((2 * Fintype.card P : ℝ) : ℂ) • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast, map_mul, map_natCast, map_ofNat]
    exact (Nat.cast_commute _ _).eq
  rw [h2]
  push_cast
  module

/-- **The current of a link**, `J_e = [x_e, B] = (1/(2g²)) Σ_p w_p(e) (T_p - T_p†)`. -/
def fluxCurrent (e : E) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  current (fun p ↦ shift (w p)) (g ^ 2)⁻¹ w e

/-- **The curvature of a link**, `K_e = [x_e, J_e] = -(1/(2g²)) Σ_p w_p(e)² (T_p + T_p†)`. -/
def fluxCurvature (e : E) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  (((g ^ 2)⁻¹ / 2 : ℝ) : ℂ) •
    ∑ p, (-(w p e : ℂ) ^ 2) • (shift (w p) + star (shift (w p)))

omit [Fintype E] in
private theorem isMul_shift (v : E → ℤ) (e : E) {ψ φ : ℓ²(X, ℂ)}
    (h : IsMul (fun x : X ↦ (flux x e : ℝ)) ψ φ) :
    IsMul (fun x : X ↦ (flux x e : ℝ)) (shift v ψ) (shift v φ - (v e : ℂ) • shift v ψ) :=
  fun x ↦ by
    rw [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, shift_apply, shift_apply, h]
    simp only [flux_translate, Pi.add_apply, smul_eq_mul]
    push_cast
    ring

omit [Fintype E] in
/-- `[x_e, B] = J_e`. -/
theorem isMul_magneticEnergy (e : E) (ψ φ : ℓ²(X, ℂ))
    (h : IsMul (fun x : X ↦ (flux x e : ℝ)) ψ φ) :
    IsMul (fun x : X ↦ (flux x e : ℝ)) (magneticEnergy w g ψ)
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
theorem isMul_fluxCurrent (e : E) (ψ φ : ℓ²(X, ℂ))
    (h : IsMul (fun x : X ↦ (flux x e : ℝ)) ψ φ) :
    IsMul (fun x : X ↦ (flux x e : ℝ)) (fluxCurrent w g e ψ)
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
structure IsFlux (ψ : ℓ²(X, ℂ)) (η ζ : E → ℓ²(X, ℂ)) : Prop where
  first : ∀ e, IsMul (fun x : X ↦ (flux x e : ℝ)) ψ (η e)
  second : ∀ e, IsMul (fun x : X ↦ (flux x e : ℝ)) (η e) (ζ e)

/-- **The commutator** `[A, B] ψ = g² Σ_e J_e x_e ψ + (g²/2) Σ_e K_e ψ`. -/
def commutator (ψ : ℓ²(X, ℂ)) (η : E → ℓ²(X, ℂ)) : ℓ²(X, ℂ) :=
  ((g ^ 2 : ℝ) : ℂ) • ∑ e, fluxCurrent w g e (η e) +
    ((g ^ 2 / 2 : ℝ) : ℂ) • ∑ e, fluxCurvature w g e ψ

variable {w g} {ψ : ℓ²(X, ℂ)} {η ζ : E → ℓ²(X, ℂ)}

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
theorem phase_apply (h : IsFlux ψ η ζ) (f : X → ℝ) (s : ℝ) :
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

end IsFlux

end UniformTrotter

end LGT
