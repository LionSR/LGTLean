/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleHeatBathMixing
import LGTLean.Net.AngularGradient
import LGTLean.Realization.GroupElementGauge

/-!
# Low-temperature relaxation of the two-dimensional U(1) angular-gradient form

The Wilson law conditional on one link is a first harmonic in the exponent.
The one-site comparison from `Net/AngularGradient` therefore preserves the
exponential scale of the heat-bath lower bound. For the other direction,
differentiate the regularized charge. Only links touching a plaquette in
the cutoff region contribute.

The normalization is the Dirichlet form with one squared angular derivative
per link, without a factor of `1/β`. All statements concern this variational
problem on functions with continuous angular partial derivatives.
-/

noncomputable section

open Finset MeasureTheory Real Topology Filter

namespace LGT.CircleHeatBath

open HeatBath AngleModel

variable {β b : ℝ} {M N : ℕ} [NeZero M] [NeZero N]

private theorem central_circle (f : Circle → ℝ) (g h : Circle) :
    f (h * g * h⁻¹) = f g := by rw [mul_comm h, mul_inv_cancel_right]

omit [NeZero M] [NeZero N] in
private theorem agrees (x : (ZMod M × ZMod N) × Bool → Circle) (e) (t : Circle) :
    AgreeOff {e} x (Function.update x e t) := by
  intro r hr
  exact (Function.update_of_ne (show r ≠ e by simpa using hr) _ _).symm

/-- The local field is a linear combination of two staples. Its amplitude
may vanish, which gives a uniform conditional distribution. -/
theorem exists_mode (hβ : 0 ≤ β) (hM : 2 ≤ M) (hN : 2 ≤ N)
    (e : (ZMod M × ZMod N) × Bool) (x : (ZMod M × ZMod N) × Bool → Circle) :
    ∃ z, UnimodalAt (fun t ↦ ((wilson hβ).torus M N).val (Function.update x e t)) z := by
  obtain ⟨v, he⟩ := exists_chart_of_link (w := fun z : Circle ↦ Real.exp (β * (z : ℂ).re))
    (wilson hβ).central e
  let C := (wilson hβ).chart v
  obtain ⟨D, _, _, _, p, q, hp⟩ := C.link_faces hM hN he
  let a : ℂ := (p x : ℂ) + (↑((q x)⁻¹) : ℂ)
  have h (t : Circle) : C.total action (Function.update x e t) - C.total action x =
      (2 - (a * t).re) - C.faceSum action x D := by
    obtain ⟨h₁, h₂⟩ := hp x _ (agrees x e t) action (central_circle _)
    rw [h₁, h₂, Function.update_self]
    simp only [action, a, Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im]
    ring
  refine ⟨_, unimodal_of_harmonic a ?_⟩
  intro t s hs
  rw [wilson_eq_total hβ v, wilson_eq_total hβ v, Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ hβ
  change _ - C.total action (Function.update x e t) ≤
    _ - C.total action (Function.update x e s)
  linarith only [hs, h t, h s]

variable (ν : Measure Circle) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

/-- Volume-independent Poincaré inequality in the gradient normalization. -/
theorem gradient_poincare (hβ : 0 ≤ β) (hM : 2 ≤ M) (hN : 2 ≤ N)
    {f : C((ZMod M × ZMod N) × Bool → Circle, ℝ)}
    {D : (ZMod M × ZMod N) × Bool → C((ZMod M × ZMod N) × Bool → Circle, ℝ)}
    (h : HasAngularGradient f D) :
    ((wilson hβ).torus M N).energy (fun _ ↦ ν) univ f ≤
      (2 * π ^ 2 * 10 ^ 8 * (β + 1) * Real.exp (2 * β)) *
        ∑ e, ((wilson hβ).torus M N).sq (fun _ ↦ ν) (D e) := by
  let W := (wilson hβ).torus M N
  refine (poincare ν hβ hM hN f).trans (le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (fun e _ ↦ W.energy_le_of_unimodal ν e (exists_mode hβ hM hN e) h))
    (by positivity)) ?_)
  rw [← mul_sum]
  exact le_of_eq (by ring)

/-- The trial observable is invariant under the full vertex gauge group. -/
theorem totalCharge_gauge (hb : b < 2) (k : ZMod M × ZMod N → Circle)
    (x : (ZMod M × ZMod N) × Bool → Circle) :
    totalCharge M N hb (GroupElement.gaugeAct (Λ := rectangularTorus M N) k x) =
      totalCharge M N hb x := by
  change torusSum (charge b) _ = torusSum (charge b) x
  apply sum_congr rfl
  intro v _
  rw [GroupElement.holonomy_gaugeAct, mul_comm (k v), mul_inv_cancel_right]

end LGT.CircleHeatBath
