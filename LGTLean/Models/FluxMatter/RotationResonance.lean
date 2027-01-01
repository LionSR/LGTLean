/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.GaussProtectionResonance
import LGTLean.Models.FluxMatter.RotatedSimulation
import LGTLean.Net.Leakage.KickedResonance

/-!
# No protection of `U(1)` by one repeated gauge transformation, uniformly in the flux

Let one gauge transformation `R = e^{iφ Σ_v a_v Q_v}` follow every step `e^{-iτH}` of a simulation
of the `U(1)` theory. For links with a cutoff of the flux the Gauss law is protected as the time
step `τ` tends to zero (`LGTLean.Models.FluxMatter.RotatedSimulation`). This file shows that there
is no such bound that is uniform in the flux. Let the perturbation be the transition
`δ (|l⟩⟨l + 1| + |l + 1⟩⟨l|)` of the flux of a link `e` from `x` to `y`, a symmetric term of norm
`δ`, and let the energy differences `f_e(l + 1) - f_e(l)` be unbounded, for example
`f_e(l) = (g²/2) l²`. If `R` distinguishes the two states, `sin (φ (a_x - a_y) / 2) ≠ 0`, then for
every `τ₀ > 0` there is a flux `l` with the following property: a state of flux `l` on `e`, in which
the Gauss law holds, is mapped by `k` steps of a length `τ < τ₀`, with the total time
```
k τ ≤ π² / (4 δ |sin (φ (a_x - a_y) / 2)|) + τ₀,
```
to a state whose part that violates the Gauss law at `x` has norm at least `1 / √2`
(`LGT.FluxMatter.exists_rotation_resonance`). The bound of the time does not depend on `τ₀`. So no
bound of the violation that tends to zero with the time step for a fixed time, and none that is
exponentially small in `1 / τ`, holds uniformly in the flux.

The resonance is a genuine one: in the interaction picture of the electric energy the perturbation
depends on the time with the frequency `f_e(l + 1) - f_e(l)`, in addition to that of the rotations,
and for some `l` these compensate each other. For a drive of period `T` with a bounded or a slow
undriven part the primitive of the drive is bounded by `T` times its norm; here no such bound holds.
Angles that grow linearly from step to step avoid the resonances:
`LGTLean.Models.FluxMatter.ChirpedProtection`.

*Source.* One gauge transformation `C_0` repeated between the steps: Tran, Su, Carney and Taylor,
arXiv:2006.16248 (`main-arxiv.tex`), lines 338–345. The statement is not taken from a source.
-/

open Finset ManyBody
open scoped TensorProduct lp

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson GaugeSystem

variable {G : Type*} [Group G] (c : G →* ℂˣ) {V E : Type*} [LinearOrder V] [DecidableEq E]
  (Λ : Lattice V E) (s : V → ℤ) [Fintype V] [Fintype E]

/-- **One repeated gauge transformation does not protect the Gauss law uniformly in the flux.** Let
the differences `f_e(l + 1) - f_e(l)` of the electric energy of the link `e` from `x` to `y` be
unbounded, let `δ > 0`, and let `sin (φ (a_x - a_y) / 2) ≠ 0`. For every `τ₀ > 0` there is a flux
`l` such that for the Hamiltonian
`Σ_e f_e(E_e) + Σ_v m_v n_v + δ (|l⟩⟨l + 1| + h.c.)_e` and every configuration `q` with the flux `l`
on `e` there are a time step `0 < τ < τ₀` and a number `k` of steps with
`k τ ≤ π² / (4 δ |sin (φ (a_x - a_y) / 2)|) + τ₀` for which the part of
`(e^{iφ Σ_v a_v Q_v} e^{-iτH})^k q` that violates the Gauss law of `q` at `x` has norm at least
`√2 / 2`. -/
theorem exists_rotation_resonance {e : E} {a : V → ℤ} {δ φ : ℝ} (hδ : 0 < δ) {P : Type*}
    [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (f : E → ℤ → ℝ) (m : V → ℝ)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (hf : ∀ B : ℝ, ∃ l : ℤ, B < |f e (l + 1) - f e l|)
    (hφ : Real.sin (φ * (a (Λ.src e) - a (Λ.dst e)) / 2) ≠ 0) {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ l : ℤ, ∀ q : Config ℤ V E, q.2 e = l → ∀ {U : UnitaryFlow ℓ²(Config ℤ V E, ℂ)},
      IsGeneratedBy (configBasis ℤ V E) U
        (hermitianFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s
          plaq 0 f m 0 + fluxTransition c Λ s e l δ) →
      ∃ τ : ℝ, 0 < τ ∧ τ < τ₀ ∧ ∃ k : ℕ,
        k * τ ≤ Real.pi ^ 2 / (4 * δ * |Real.sin (φ * (a (Λ.src e) - a (Λ.dst e)) / 2)|) + τ₀ ∧
        ∀ y, y = ((((unitaryRotation φ fun q ↦ ∑ v, a v * gaussValue Λ s v q :
            unitary (ℓ²(Config ℤ V E, ℂ) →L[ℂ] ℓ²(Config ℤ V E, ℂ))) :
              ℓ²(Config ℤ V E, ℂ) →L[ℂ] ℓ²(Config ℤ V E, ℂ)) * U.toCLM τ) ^ k)
            (toL2 (configBasis ℤ V E) (configBasis ℤ V E q)) →
          √2 / 2 ≤ ‖y - (cutoffSpace fun q' ↦
            gaussValue Λ s (Λ.src e) q' = gaussValue Λ s (Λ.src e) q).starProjection y‖ := by
  classical
  obtain ⟨l, hl⟩ := hf (2 * Real.pi / τ₀)
  refine ⟨l, fun q hq U hU ↦ ?_⟩
  have hπ := Real.pi_pos
  let q' : Config ℤ V E := (q.1, Function.update q.2 e (l + 1))
  have hg : ∀ v, gaussValue Λ s v q' = gaussValue Λ s v q +
      ((if Λ.src e = v then 1 else 0) - if Λ.dst e = v then 1 else 0) := fun v ↦ by
    change gaussCharge Λ s (Function.update q.2 e (l + 1)) v - _ = _
    rw [← hq, gaussCharge_update, gaussValue]
    ring
  set Δ : ℝ := f e (l + 1) - f e l with hΔ
  set ω : Config ℤ V E → ℝ := diagEnergy f m with hωdef
  have hω : ω q' = ω q + Δ := by
    have h3 : ∑ e', f e' (Function.update q.2 e (l + 1) e') = ∑ e', f e' (q.2 e') + Δ := by
      rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single e (fun e' _ he' ↦ by
        rw [Function.update_of_ne he', sub_self]) (fun h ↦ absurd (mem_univ _) h),
        Function.update_self, hq]
    change ∑ e', f e' (Function.update q.2 e (l + 1) e') + _ = _
    rw [h3, hωdef, diagEnergy]
    ring
  -- the action of the Hamiltonian
  have hH : ∀ q₀ : Config ℤ V E, (hermitianFermionicHamiltonian (integerPairing c) 1
      (integerPairing_one c) Λ s plaq 0 f m 0 + fluxTransition c Λ s e l δ)
        (configBasis ℤ V E q₀) = (ω q₀ : ℂ) • configBasis ℤ V E q₀ +
        fluxTransition c Λ s e l δ (configBasis ℤ V E q₀) := fun q₀ ↦ by
    have h3 := (isDiagonalAddTerms_fermionicHamiltonian (integerPairing c) 1 (integerPairing_one c)
      Λ s plaq 0 f m 0 hloop).apply_basis q₀
    have h4 : ∀ i, flowTerms (integerPairing c) 1 (integerPairing_one c) Λ s plaq 0 0
        (fermionHops (integerPairing c) 1 (integerPairing_one c) Λ s).1
        (fermionHops (integerPairing c) 1 (integerPairing_one c) Λ s).2 i = 0 := by
      rintro (i | i) <;> simp [flowTerms]
    simp only [h4, LinearMap.zero_apply, sum_const_zero, add_zero] at h3
    rw [LinearMap.add_apply, h3]
  have hW := isAdjointPair_fluxTransition c Λ s e l δ
  have hne : gaussValue Λ s (Λ.src e) q' ≠ gaussValue Λ s (Λ.src e) q := by
    rw [hg, ite_eq_left rfl, ite_eq_right (hloop e).symm]
    lia
  have hqq : q ≠ q' := fun h ↦ hne (by rw [← h])
  -- the phases of the rotation
  set N : Config ℤ V E → ℤ := fun q ↦ ∑ v, a v * gaussValue Λ s v q with hN
  have hN' : N q' = N q + (a (Λ.src e) - a (Λ.dst e)) := by
    simp only [hN, hg, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, mul_ite, mul_one,
      mul_zero, sum_ite_eq, mem_univ, ite_true]
  have hR : ∀ q₀, (unitaryRotation φ N : ℓ²(Config ℤ V E, ℂ) →L[ℂ] ℓ²(Config ℤ V E, ℂ))
      (toL2 (configBasis ℤ V E) (configBasis ℤ V E q₀)) =
      Complex.exp ((φ * N q₀ : ℝ) * Complex.I) • toL2 (configBasis ℤ V E) (configBasis ℤ V E q₀) :=
    fun q₀ ↦ phaseIsometry_toL2_basis _ (fun _ ↦ Complex.norm_exp_ofReal_mul_I _) q₀
  obtain ⟨τ, hτ0, hτ1, k, hk, hv⟩ := hU.exists_kicked_resonance (i := q) (j := q') hqq
    (ω := ω q + Δ / 2) (s := Δ / 2) (δ := δ) hδ
    (by
      rw [hH, hW.left, show ω q + Δ / 2 - Δ / 2 = ω q by ring]
      simp only [hq, true_or, ite_true, mul_one, Equiv.swap_apply_left, q'])
    (by
      rw [hH, hω, hW.left, show ω q + Δ / 2 + Δ / 2 = ω q + Δ by ring]
      simp only [q', Function.update_self, or_true, ite_true, mul_one, Equiv.swap_apply_right,
        Function.update_idem]
      rw [← hq, Function.update_eq_self])
    (R := (unitaryRotation φ N : ℓ²(Config ℤ V E, ℂ) →L[ℂ] ℓ²(Config ℤ V E, ℂ)))
    (α := φ * N q + φ * (a (Λ.src e) - a (Λ.dst e)) / 2) hφ
    (by rw [hR]; congr 4; ring)
    (by rw [hR, hN']; congr 4; push_cast; ring)
  have h1 : τ < τ₀ := by
    refine hτ1.trans_le ((div_le_iff₀ (Real.sqrt_pos.2 (by positivity))).2 ?_)
    have h2 : |Δ / 2| ≤ √(δ ^ 2 + (Δ / 2) ^ 2) :=
      Real.abs_le_sqrt (by nlinarith [sq_nonneg δ])
    rw [abs_div, abs_two] at h2
    rw [div_lt_iff₀ hτ₀] at hl
    nlinarith
  refine ⟨τ, hτ0, h1, k, hk.trans (by gcongr), ?_⟩
  rintro y rfl
  refine hv.trans ?_
  set y := ((((unitaryRotation φ N : unitary (ℓ²(Config ℤ V E, ℂ) →L[ℂ] ℓ²(Config ℤ V E, ℂ))) :
    ℓ²(Config ℤ V E, ℂ) →L[ℂ] ℓ²(Config ℤ V E, ℂ)) * U.toCLM τ) ^ k)
      (toL2 (configBasis ℤ V E) (configBasis ℤ V E q)) with hy
  rw [sub_starProjection_cutoffSpace]
  refine le_trans (le_of_eq ?_) (lp.norm_apply_le_norm two_ne_zero _ q')
  rw [diagonalL2_apply (C := 1) (fun q ↦ by split_ifs <;> simp), ite_eq_right hne, one_mul]

omit [LinearOrder V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- The energy differences of `(g²/2) l²` are unbounded. -/
theorem exists_lt_abs_electric_sub {g : ℝ} (hg : g ≠ 0) (B : ℝ) :
    ∃ l : ℤ, B < |g ^ 2 / 2 * ((l + 1 : ℤ) : ℝ) ^ 2 - g ^ 2 / 2 * (l : ℝ) ^ 2| := by
  have hg2 : 0 < g ^ 2 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (B / g ^ 2)
  refine ⟨n, lt_of_lt_of_le ?_ (le_abs_self _)⟩
  rw [div_lt_iff₀ hg2] at hn
  push_cast
  nlinarith

end FluxMatter

end LGT

end
