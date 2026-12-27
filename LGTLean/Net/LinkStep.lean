/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LinkPotential
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Short steps in time

For the configurations `h : E → G` and the operator `K = a Σ_e P_e + U` of
`LGTLean/Net/LinkPotential.lean`, a step of the length `s` is

`(T_s f)(h) = e^{s U(h)} Σ_{h'} ∏_e (s a / |G| + [h'_e = h_e]) f(h')`.

* `LGT.LinkStep.hasDerivAt_step`: the derivative of `T_s f` at `s = 0` is `K f`.
* `LGT.LinkStep.eventually_step`: if `K φ = l φ` with `φ > 0`, then for every `ε > 0` and all small
  `s > 0`, `e^{s (l - ε)} φ ≤ T_s φ ≤ e^{s (l + ε)} φ`.

The file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Function Filter Topology

noncomputable section

namespace LGT.LinkStep

open LinkPotential

variable {G E : Type*} [Fintype G] [DecidableEq G] [Fintype E] [DecidableEq E]

/-- A step in time. -/
def step (a : ℝ) (U : (E → G) → ℝ) (s : ℝ) (f : (E → G) → ℝ) (h : E → G) : ℝ :=
  Real.exp (s * U h) *
    ∑ h', (∏ e, (s * (a / Fintype.card G) + if h' e = h e then 1 else 0)) * f h'

theorem step_zero (a : ℝ) (U f : (E → G) → ℝ) : step a U 0 f = f := by
  funext h
  have h1 : ∀ h' : E → G, (∏ e, ((0 : ℝ) * (a / Fintype.card G) + if h' e = h e then 1 else 0)) =
      if h' = h then 1 else 0 := fun h' ↦ by
    simp only [zero_mul, zero_add, Finset.prod_ite_zero, prod_const_one, mem_univ, true_imp_iff,
      funext_iff]
  simp only [step, h1]
  simp

/-- The configurations that differ from `h` only at one link. -/
theorem sum_erase (e : E) (f : (E → G) → ℝ) (h : E → G) :
    ∑ h', (∏ e' ∈ univ.erase e, if h' e' = h e' then (1 : ℝ) else 0) * f h' =
      ∑ g, f (update h e g) := by
  have h1 : ∀ h' : E → G, (∏ e' ∈ univ.erase e, if h' e' = h e' then (1 : ℝ) else 0) * f h' =
      if ∀ e', e' ≠ e → h' e' = h e' then f h' else 0 := fun h' ↦ by
    simp only [Finset.prod_ite_zero, prod_const_one, mem_erase, mem_univ, and_true, ite_mul,
      one_mul, zero_mul]
  rw [sum_congr rfl fun h' _ ↦ h1 h', ← sum_filter]
  refine sum_bij' (fun h' _ ↦ h' e) (fun g _ ↦ update h e g) (fun _ _ ↦ mem_univ _)
    (fun g _ ↦ mem_filter.2 ⟨mem_univ _, fun e' he ↦ update_of_ne he _ _⟩) (fun h' hh ↦ ?_)
    (fun g _ ↦ update_self _ _ _) fun h' hh ↦ ?_ <;>
  · have h2 : update h e (h' e) = h' := by
      funext e'
      by_cases he : e' = e
      · subst he; simp
      · rw [update_of_ne he, (mem_filter.1 hh).2 e' he]
    first | exact h2 | rw [h2]

/-- **The derivative of a step.** -/
theorem hasDerivAt_step (a : ℝ) (U f : (E → G) → ℝ) (h : E → G) :
    HasDerivAt (fun s ↦ step a U s f h) (op a U f h) 0 := by
  set c := a / (Fintype.card G : ℝ) with hc
  have h1 : ∀ h' : E → G, HasDerivAt
      (fun s : ℝ ↦ (∏ e, (s * c + if h' e = h e then 1 else 0)) * f h')
      ((∑ e, (∏ e' ∈ univ.erase e, ((0 : ℝ) * c + if h' e' = h e' then 1 else 0)) • c) * f h') 0 :=
    fun h' ↦ (HasDerivAt.fun_finsetProd fun e _ ↦
      ((hasDerivAt_mul_const c).add_const _)).mul_const _
  have h2 := HasDerivAt.fun_sum fun h' (_ : h' ∈ (univ : Finset (E → G))) ↦ h1 h'
  have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp (s * U h)) (Real.exp (0 * U h) * U h) 0 :=
    (hasDerivAt_mul_const (U h)).exp
  refine (h3.mul h2).congr_deriv ?_
  have h4 : ∑ h', (∏ e, ((0 : ℝ) * c + if h' e = h e then 1 else 0)) * f h' = f h := by
    have := congrFun (step_zero a U f) h
    rwa [step, zero_mul, Real.exp_zero, one_mul] at this
  have h5 : ∑ h' : E → G, (∑ e, (∏ e' ∈ univ.erase e, ((0 : ℝ) * c +
      if h' e' = h e' then 1 else 0)) • c) * f h' = a * ∑ e, mean e f h := by
    simp only [zero_mul, zero_add, smul_eq_mul, sum_mul]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [mean, ← sum_erase, mul_sum, mul_sum]
    refine sum_congr rfl fun h' _ ↦ ?_
    rw [hc]
    ring
  rw [h4, h5, op]
  simp
  ring

/-- A function with a positive derivative at a zero is positive after it. -/
theorem eventually_pos {f : ℝ → ℝ} {d : ℝ} (hf : HasDerivAt f d 0) (h0 : f 0 = 0) (hd : 0 < d) :
    ∀ᶠ s in 𝓝[>] 0, 0 < f s := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
    (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hx ↦ (Set.mem_Ioi.1 hx).ne'))
  filter_upwards [h1.eventually (lt_mem_nhds hd), self_mem_nhdsWithin] with s hs hs0
  rw [slope_def_field, h0, sub_zero, sub_zero] at hs
  exact (div_pos_iff_of_pos_right hs0).1 hs

/-- **Short steps act on the positive eigenvector nearly as exponentials.** -/
theorem eventually_step {a l ε : ℝ} {U φ : (E → G) → ℝ} (hφ : IsTop a U l φ) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ h, Real.exp (s * (l - ε)) * φ h ≤ step a U s φ h ∧
      step a U s φ h ≤ Real.exp (s * (l + ε)) * φ h := by
  refine eventually_all.2 fun h ↦ ?_
  have h1 := hasDerivAt_step a U φ h
  rw [hφ.op_eq] at h1
  have h2 : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (s * x) * φ h) (x * φ h) 0 := fun x ↦ by
    simpa using ((hasDerivAt_mul_const (x := (0 : ℝ)) x).exp).mul_const (φ h)
  have h3 := hφ.pos h
  have h0 : step a U 0 φ h = φ h := congrFun (step_zero a U φ) h
  have h4 := eventually_pos (h1.sub (h2 (l - ε))) (by simp [h0]) (by nlinarith)
  have h5 := eventually_pos ((h2 (l + ε)).sub h1) (by simp [h0]) (by nlinarith)
  filter_upwards [h4, h5] with s hs hs'
  exact ⟨(sub_pos.1 hs).le, (sub_pos.1 hs').le⟩

end LGT.LinkStep

end
