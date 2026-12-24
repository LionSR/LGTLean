/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.DrivenDynamics
import LGTLean.Net.LocalSchriefferWolff.InfiniteVolume

/-!
# Prethermalization of a driven infinite system

Let `H(t)` be a local potential that depends on time, with a finite norm `‖H‖_{κ₀}`, over an
arbitrary set of sites. The recursion of `LGTLean.Net.LocalSchriefferWolff.Iteration` with a
primitive in time (`ManyBody.LocalSplitting.IsTimePrimitive`) gives for every finite region `Λ`
unitaries `Y_Λ(t)`, and effective potentials `D_n(t)`, `V_n(t)` that do not depend on `Λ`. Here `Λ`
increases to the whole system. The unitaries have no limit, but the conjugations with `Y_Λ(t)`
converge to automorphisms `η_t` of the quasi-local algebra
(`ManyBody.LocalSplitting.Schedule.conjConverges_eval_rotationOn`). Let `α_{s,t}` be the dynamics of
`H(t)` and `β_{s,t}` that of `D_n(t) + V_n(t)`, both from
`ManyBody.IsDynamicalDrive.hasPropagator`. Then
(`ManyBody.LocalSplitting.IsTimePrimitive.exists_propagator_dressing`)
```
η_s ∘ α_{s,t} = β_{s,t} ∘ η_t,    ‖η_t(X) - X‖ ≤ (λ₀ / ν) e^{(κ₀ - κ') |S|} ‖X‖,  X ∈ 𝔄(S).
```
This holds for any primitive, and for any C*-algebra of functions of time: periodic drives, and
quasiperiodic ones.

**Periodic drives.** Let `H(t)` have the period `T`, let `D` be its time average, `V = H - D`,
`ν = 2 π / T`, and take the primitive that vanishes at the times `t ∈ T ℤ`. Then `D_n = D̂` does not
depend on time, `η_t` has the period `T` and `η_{kT} = 1`, so that `α_{jT,kT} = β_{jT,kT}`: at the
stroboscopic times the two dynamics are the same. For `ν ≥ n ν₀`,
`ν₀ = 40 π e^{-κ'} (‖D‖_{κ₀} + ‖V‖_{κ₀}) / (κ₀ - κ')`, one has `‖V̂‖_{κ'} ≤ 2^{-n} ‖V‖_{κ₀}` and
`‖D̂ - D‖_{κ'} ≤ ν₀ / (2 ν) ‖V‖_{κ₀}` (`ManyBody.PeriodicDrive.exists_propagator_dressing`). On a
graph with balls of polynomial growth the driven dynamics of a local observable agrees with the
dynamics of the time-independent `D̂` up to times that are exponentially long in the frequency
(`ManyBody.PeriodicDrive.exists_propagator_approx`).

The constants are those of a finite system: the bounds in the finite regions do not depend on `Λ`
and pass to the limit. What the infinite system adds is the existence of the dynamics and of `η`.
The slow heating of arXiv:1509.05386, `prop: slow heating`, line 722, is a statement on the energy
of finite regions with constants independent of `Λ`, which is
`ManyBody.PeriodicDrive.exists_slow_heating`; in infinite volume the statement on local observables
takes its place.

This file mentions no gauge theory and belongs in QICLean.

Source: arXiv:1509.05386, `thm: main`, lines 686–707, and `prop: local approx`, line 736, for finite
systems; the infinite system is not treated there. The difference in the constants is explained in
`LGTLean.Net.LocalSchriefferWolff.Driven`.

## Main results

* `ManyBody.LocalSplitting.Schedule.conjConverges_eval_rotationOn` — convergence of the dressing.
* `ManyBody.LocalSplitting.IsTimePrimitive.exists_propagator_dressing` — the transformation, for any
  primitive in time.
* `ManyBody.PeriodicDrive.exists_propagator_dressing` — the transformation of a periodic drive.
* `ManyBody.PeriodicDrive.exists_propagator_approx` — local observables at long times.
-/

open Finset Filter Topology NormedSpace MeasureTheory LGT.PeriodicAverage

namespace ManyBody

open Potential

variable {V : Type*} [DecidableEq V] {A : Type*} [CStarAlgebra A] {𝔄 : LocalNet ℂ V A}

/-! ### An arbitrary primitive in time -/

section Primitive

variable {B : Type*} [CStarAlgebra B] {𝔅 : LocalNet ℂ V B} {ev : ℝ → B →⋆ₐ[ℂ] A}

/-- The values of a potential in the algebra of the functions of time form a drive. -/
theorem isDynamicalDrive_eval {H : Finset V → B} {κ : ℝ} (hκ : 0 < κ) (hHf : HasFiniteNorm κ H)
    (hev : ∀ X, AEStronglyMeasurable (fun t ↦ ev t X) volume)
    (hloc : ∀ Z, ∀ X ∈ 𝔅.region Z, ∀ t, ev t X ∈ 𝔄.region Z) (hH : IsLocal 𝔅 H)
    (hHs : star H = H) : IsDynamicalDrive 𝔄 fun Z t ↦ ev t (H Z) where
  aestronglyMeasurable Z := hev (H Z)
  isLocal Z := hloc Z _ (hH Z)
  isSelfAdjoint Z t := (show IsSelfAdjoint (H Z) from congrFun hHs Z).map (ev t)
  finite := by
    obtain ⟨C, hC⟩ := hHf
    exact ⟨κ, hκ, fun Z ↦ ‖H Z‖, ⟨C, fun x Λ ↦ by simpa only [norm_norm] using hC x Λ⟩,
      fun Z t ↦ NonUnitalStarAlgHom.norm_apply_le (ev t) (H Z)⟩

namespace LocalSplitting

variable {c M : ℝ} {C : LocalSplitting 𝔅 c M} {H : Finset V → B} {ν : ℝ} {n : ℕ}

omit [DecidableEq V] in
private theorem eval_exp_totalOn (Q : Finset V → B) (Λ : Finset V) (t : ℝ) :
    ev t (exp (totalOn Λ Q)) = exp (totalOn Λ fun Z ↦ ev t (Q Z)) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  have hc : Continuous (ev t) := AddMonoidHomClass.continuous_of_bound (ev t) 1 fun X ↦
    (NonUnitalStarAlgHom.norm_apply_le (ev t) X).trans_eq (one_mul _).symm
  rw [map_exp (ev t) hc, totalOn, map_sum]
  rfl

/-- **The conjugations with the values `Y_Λ(t)` of the dressing, and with their inverses, converge**
on the quasi-local algebra, at every time `t`. -/
theorem Schedule.conjConverges_eval_rotationOn {κ : ℕ → ℝ} {ρ E : ℝ} {u : Finset V → ℝ}
    (hS : C.Schedule H ν κ ρ E n u) (hC : C.IsStar) (hcl : ∀ Z, IsClosed (𝔅.region Z : Set B))
    (hloc : ∀ Z, ∀ X ∈ 𝔅.region Z, ∀ t, ev t X ∈ 𝔄.region Z) (hH : IsLocal 𝔅 H)
    (hHs : star H = H) (t : ℝ) :
    ConjConverges 𝔄.quasiLocal (fun Λ ↦ ev t (C.rotationOn ν H Λ n)) atTop ∧
      ConjConverges 𝔄.quasiLocal (fun Λ ↦ star (ev t (C.rotationOn ν H Λ n))) atTop := by
  have h : ∀ j ≤ n, ConjConverges 𝔄.quasiLocal (fun Λ ↦ ev t (C.rotationOn ν H Λ j)) atTop ∧
      ConjConverges 𝔄.quasiLocal (fun Λ ↦ star (ev t (C.rotationOn ν H Λ j))) atTop := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [rotationOn, map_one, star_one]
      exact ⟨.one, .one⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hj)
      set Q : Finset V → A := fun Z ↦ ev t (C.genPot ν H j Z) with hQ
      have hκ : 0 < κ j := (hS.rate_nonneg j hj).trans_lt (hS.rate_lt j hj)
      have hu := hS.weight
      have hQn : HasFiniteNorm (κ j) Q := (((C.normLE_gen hS.lam_pos
        ((hS.finite_offDiagPot (Nat.le_of_succ_le hj)).normLE hu) hu).one_weight hu).eval .one
          t).hasFiniteNorm
      have hQl : IsLocal 𝔄 Q := fun Z ↦ hloc Z _ (C.isLocal_genPot (lam := ν) hcl hH j Z) t
      have hQs : star Q = -Q := funext fun Z ↦ by
        have h3 := congrFun (hC.star_genPot (lam := ν) hHs j) Z
        change star (ev t _) = -ev t _
        rw [← map_star, ← map_neg]
        exact congrArg (ev t) h3
      have h3 := conjConverges_exp_totalOn hκ hQl hQs hQn
      have h4 := conjConverges_exp_totalOn hκ (Q := -Q) (fun Z ↦ neg_mem (hQl Z))
        (by rw [star_neg, hQs]) hQn.normLE.neg.hasFiniteNorm
      have h5 : ∀ Λ, ev t (C.rotationOn ν H Λ (j + 1)) =
          exp (totalOn Λ Q) * ev t (C.rotationOn ν H Λ j) := fun Λ ↦ by
        rw [rotationOn, map_mul, eval_exp_totalOn]
      simp only [h5, star_mul, star_exp_totalOn hQs]
      exact ⟨h1.mul h3 (exp_totalOn_mem_unitary hQs), h4.mul h2 fun Λ ↦ Unitary.star_mem
        (Unitary.map_mem (ev t) (hC.rotationOn_mem_unitary hHs Λ j))⟩
  exact h n le_rfl

/-- **The transformation of a driven infinite system, for any primitive in time.** Let the functions
of time be the elements of a C*-algebra `B` with the values `ev t`, measurable in `t`, with a net
`𝔅` of closed algebras of local functions. Let `𝒮` be a primitive in time for `𝒟`, compatible with
the adjoint, `H` a local self-adjoint potential with `‖H‖_{κ₀} < ∞`, `0 < κ' < κ₀`, `n ≥ 1` and
`ν ≥ n λ₀`. Then there are evolutions `W_Λ` of `D_n(t) + V_n(t)` in the finite regions, and
isometric automorphisms `η_t` of the quasi-local algebra, the limits of the conjugations with
`Y_Λ(t)`, compatible with the adjoint, with `η_s ∘ α_{s,t} = β_{s,t} ∘ η_t` for the dynamics `α` of
`H(t)` and `β` of `D_n(t) + V_n(t)`, and `‖η_t(X) - X‖ ≤ (λ₀ / ν) e^{(κ₀ - κ') |S|} ‖k‖` if `X` is
the value at the time `t` of an element `k` of `𝔅(S)`, such as the constant function. The bounds of
`D_n` and `V_n` are those of a finite system (`ManyBody.LocalSplitting.normLE_offDiagPot_half_pow`,
`ManyBody.LocalSplitting.normLE_diagPot_sub_scale`). -/
theorem IsTimePrimitive.exists_propagator_dressing (hCt : C.IsTimePrimitive ev ν) (hC : C.IsStar)
    (hν : 0 < ν) (hev : ∀ X, AEStronglyMeasurable (fun t ↦ ev t X) volume)
    (hcl : ∀ Z, IsClosed (𝔅.region Z : Set B))
    (hloc : ∀ Z, ∀ X ∈ 𝔅.region Z, ∀ t, ev t X ∈ 𝔄.region Z) (hH : IsLocal 𝔅 H)
    (hHs : star H = H) {κ₀ κ' : ℝ} (hκ' : 0 < κ') (h : κ' < κ₀) (hn : 0 < n)
    (hlam : n * C.scale H κ₀ κ' ≤ ν) (hHf : HasFiniteNorm κ₀ H) {U : Finset V → ℝ → A}
    (hU : ∀ Λ, IsEvolution (fun t ↦ ∑ Z ∈ Λ.powerset, ev t (H Z)) (U Λ)) :
    ∃ (W : Finset V → ℝ → A)
      (hD : IsDynamicalDrive 𝔄 fun Z t ↦ ev t ((C.diagPot ν H n + C.offDiagPot ν H n) Z))
      (hW : ∀ Λ, IsEvolution
        (fun t ↦ ∑ Z ∈ Λ.powerset, ev t ((C.diagPot ν H n + C.offDiagPot ν H n) Z)) (W Λ))
      (η : ℝ → 𝔄.quasiLocal ≃ₐ[ℂ] 𝔄.quasiLocal),
      (∀ t (X : 𝔄.quasiLocal), Tendsto (fun Λ ↦ ev t (C.rotationOn ν H Λ n) * (X : A) *
        star (ev t (C.rotationOn ν H Λ n))) atTop (𝓝 (η t X : A))) ∧
      (∀ t X, ‖(η t X : A)‖ = ‖(X : A)‖) ∧
      (∀ t, ∀ X X' : 𝔄.quasiLocal, (X' : A) = star (X : A) → (η t X' : A) = star (η t X : A)) ∧
      (∀ s t X, η s (((isDynamicalDrive_eval (hκ'.trans h) hHf hev hloc hH hHs).hasPropagator
        hU).propagator s t X) = (hD.hasPropagator hW).propagator s t (η t X)) ∧
      ∀ (S : Finset V) (t : ℝ) (X : 𝔄.quasiLocal), S.Nonempty → ∀ k ∈ 𝔅.region S,
        ev t k = X →
        ‖(η t X : A) - X‖ ≤ C.scale H κ₀ κ' / ν * (Real.exp ((κ₀ - κ') * #S) * ‖k‖) := by
  have hS := C.schedule_half hν hκ'.le h hn hlam .one hHf
  have hf := C.hasFiniteNorm_pairPot hν hκ'.le h hn hlam .one hHf
  have g := (isDynamicalDrive_eval (hκ'.trans h) hHf hev hloc hH hHs).hasPropagator hU
  have hD := isDynamicalDrive_eval (𝔄 := 𝔄) hκ' (hf.1.normLE.add hf.2.normLE .one).hasFiniteNorm
    hev hloc
    ((C.isLocal_diagPot (lam := ν) hcl hH n).add (C.isLocal_offDiagPot (lam := ν) hcl hH n))
    (by rw [star_add, hC.star_diagPot hHs, hC.star_offDiagPot hHs])
  set Y : ℝ → Finset V → A := fun t Λ ↦ ev t (C.rotationOn ν H Λ n) with hYdef
  have hY : ∀ t Λ, Y t Λ ∈ unitary A := fun t Λ ↦
    Unitary.map_mem (ev t) (hC.rotationOn_mem_unitary hHs Λ n)
  have hW : ∀ Λ, IsEvolution
      (fun t ↦ ∑ Z ∈ Λ.powerset, ev t ((C.diagPot ν H n + C.offDiagPot ν H n) Z))
      (fun t ↦ Y t Λ * U Λ t * star (Y 0 Λ)) := fun Λ ↦ by
    have h1 := hCt.isEvolution_rotationOn Λ n hν.ne' hev hcl hH (U := U Λ)
      (by simpa only [totalOn, map_sum] using hU Λ)
    rw [← hC.star_rotationOn hHs, map_star] at h1
    have h2 : ∀ t, ∑ Z ∈ Λ.powerset, ev t ((C.diagPot ν H n + C.offDiagPot ν H n) Z) =
        ev t (totalOn Λ (C.diagPot ν H n) + totalOn Λ (C.offDiagPot ν H n)) := fun t ↦ by
      rw [← totalOn_add, totalOn, map_sum]
    simp only [h2]
    exact h1
  have hc := hS.conjConverges_eval_rotationOn hC hcl hloc hH hHs
  refine ⟨_, hD, hW, fun t ↦ (hc t).1.algEquiv (hY t) (hc t).2,
    fun t ↦ (hc t).1.tendsto_algEquiv (hY t) (hc t).2,
    fun t ↦ (hc t).1.norm_algEquiv (hY t) (hc t).2,
    fun t X X' ↦ (hc t).1.algEquiv_star (hY t) (hc t).2, fun s t X ↦
      g.algEquiv_propagator (hD.hasPropagator hW) (hY s) (hY t) (hc s).1 (hc s).2 (hc t).1 (hc t).2
        (fun Λ ↦ ?_) X, fun S t X hSn k hk hkX ↦ ?_⟩
  · have h0 := (Unitary.mem_iff.mp (hY 0 Λ)).1
    have ht := (Unitary.mem_iff.mp (hY t Λ)).1
    calc _ = Y s Λ * U Λ s * (star (Y 0 Λ) * Y 0 Λ) * star (U Λ t) * (star (Y t Λ) * Y t Λ) := by
          simp only [star_mul, star_star, mul_assoc]
      _ = _ := by
          rw [h0, ht, mul_one, mul_one]
          simp only [mul_assoc]
  · refine le_of_tendsto (((hc t).1.tendsto_algEquiv (hY t) (hc t).2 X).sub_const _).norm ?_
    filter_upwards [eventually_ge_atTop S] with Λ hΛ
    have h1 := norm_conj_rotation_sub_le hC hcl hH hHs hν hκ'.le h hn hlam hHf hSn hΛ hk
    rw [← hkX, ← map_star, ← map_mul, ← map_mul, ← map_sub]
    exact (NonUnitalStarAlgHom.norm_apply_le (ev t) _).trans h1

end LocalSplitting

end Primitive

/-! ### Periodic drives -/

namespace PeriodicDrive

open PeriodicFunction LocalSplitting

variable {T : ℝ}
  {H : Finset V → PeriodicFunction T A} {κ₀ κ' : ℝ}

/-- **A periodic drive of finite norm has a dynamics in infinite volume.** -/
theorem isDynamicalDrive (hκ : 0 < κ₀) (hHf : HasFiniteNorm κ₀ H)
    (hH : ∀ Z (t : ℝ), H Z t ∈ 𝔄.region Z) (hHs : ∀ Z (t : ℝ), IsSelfAdjoint (H Z t)) :
    IsDynamicalDrive 𝔄 fun Z t ↦ H Z t :=
  isDynamicalDrive_eval (𝔅 := 𝔄.periodic T) (ev := eval) hκ hHf (fun X ↦ X.aestronglyMeasurable)
    (fun _ _ hX ↦ hX) hH (star_eq_self_of_apply hHs)

variable (hT : 0 < T) (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) (hκ' : 0 < κ') (h : κ' < κ₀)
  (hHf : HasFiniteNorm κ₀ H) (hH : ∀ Z (t : ℝ), H Z t ∈ 𝔄.region Z)
  (hHs : ∀ Z (t : ℝ), IsSelfAdjoint (H Z t))
include hT hcl hκ' h hHf hH hHs

/-- **The transformation of a periodically driven infinite system at order `n`.** Let `H(t)` be a
local, self-adjoint, bounded measurable potential of period `T` and finite norm `‖H‖_{κ₀}` with
values in a C*-algebra with a net of closed local algebras over an arbitrary set of sites, `D` its
time average, `V = H - D`, `ν = 2 π / T`, `0 < κ' < κ₀`, `n ≥ 1` and `ν ≥ n ν₀`. Then there are a
time-independent potential `D̂` with a dynamics, a local self-adjoint `V̂(t)` of period `T` and time
average zero, evolutions `W_Λ` of `D̂ + V̂(t)` in the finite regions, and isometric automorphisms
`η_t` of the quasi-local algebra, compatible with the adjoint and of period `T` in `t`, with
`‖V̂‖_{κ'} ≤ 2^{-n} ‖V‖_{κ₀}`, `‖D̂ - D‖_{κ'} ≤ ν₀ / (2 ν) ‖V‖_{κ₀}`, `η_{kT} = 1`,
`η_s ∘ α_{s,t} = β_{s,t} ∘ η_t` for the dynamics `α` of `H(t)` and `β` of `D̂ + V̂(t)`, and
`‖η_t(X) - X‖ ≤ (ν₀ / ν) e^{(κ₀ - κ') |S|} ‖X‖` for `X ∈ 𝔄(S)`.
Source, for finite systems and with other constants: arXiv:1509.05386, `thm: main`,
lines 686–707. -/
theorem exists_propagator_dressing {n : ℕ} (hn : 0 < n)
    (hν : n * scale H κ₀ κ' ≤ 2 * Real.pi / T) {U : Finset V → ℝ → A}
    (hU : ∀ Λ, IsEvolution (fun t ↦ ∑ Z ∈ Λ.powerset, H Z t) (U Λ)) :
    ∃ (D' : Finset V → A) (V' : Finset V → PeriodicFunction T A) (W : Finset V → ℝ → A)
      (hD' : IsDynamicalDrive 𝔄 fun Z t ↦ D' Z + V' Z t)
      (hW : ∀ Λ, IsEvolution (fun t ↦ ∑ Z ∈ Λ.powerset, (D' Z + V' Z t)) (W Λ))
      (η : ℝ → 𝔄.quasiLocal ≃ₐ[ℂ] 𝔄.quasiLocal),
      IsDynamicalPotential 𝔄 D' ∧ (∀ Z, mean (V' Z) = 0) ∧
      NormLE κ' V' ((1 / 2) ^ n * localNorm κ₀ (oscillatingPot H)) ∧
      NormLE κ' (D' - meanPot H)
        (scale H κ₀ κ' / (2 * (2 * Real.pi / T)) * localNorm κ₀ (oscillatingPot H)) ∧
      (∀ t X, ‖(η t X : A)‖ = ‖(X : A)‖) ∧
      (∀ t, ∀ X X' : 𝔄.quasiLocal, (X' : A) = star (X : A) → (η t X' : A) = star (η t X : A)) ∧
      (∀ t, η (t + T) = η t) ∧ (∀ (k : ℤ) X, η (k * T) X = X) ∧
      (∀ s t X, η s (((isDynamicalDrive (hκ'.trans h) hHf hH hHs).hasPropagator hU).propagator
        s t X) = (hD'.hasPropagator hW).propagator s t (η t X)) ∧
      ∀ (S : Finset V) (t : ℝ) (X : 𝔄.quasiLocal), S.Nonempty → (X : A) ∈ 𝔄.region S →
        ‖(η t X : A) - X‖ ≤
          scale H κ₀ κ' / (2 * Real.pi / T) * (Real.exp ((κ₀ - κ') * #S) * ‖(X : A)‖) := by
  have hν' : 0 < 2 * Real.pi / T := by
    have := Real.pi_pos
    positivity
  obtain ⟨hDf, hVf⟩ := hasFiniteNorm_pots hT hcl hκ'.le h hn hν hHf
  obtain ⟨W, hD', hW, η, h1, h2, h3, h4, h5⟩ :=
    (isTimePrimitive_splitting hT hcl).exists_propagator_dressing (𝔄 := 𝔄) (n := n)
      (isStar_splitting hT hcl) hν' (fun X ↦ X.aestronglyMeasurable)
      (fun Z ↦ LocalNet.isClosed_periodic (hcl Z)) (fun _ _ hX ↦ hX) hH (star_eq_self_of_apply hHs)
      hκ' h hn (by rwa [splitting_scale]) hHf hU
  have h6 : ∀ Z (t : ℝ), eval t (((splitting 𝔄 hT hcl).diagPot (2 * Real.pi / T) H n +
      (splitting 𝔄 hT hcl).offDiagPot (2 * Real.pi / T) H n) Z) =
        effectivePot hT hcl H n Z + remainderPot hT hcl H n Z t := fun Z t ↦ by
    rw [Pi.add_apply, map_add, ← const_effectivePot]
    rfl
  simp only [h6] at hD' hW h4
  refine ⟨effectivePot hT hcl H n, remainderPot hT hcl H n, W, hD', hW, η,
    ⟨isLocal_effectivePot hT hcl hH n, star_effectivePot hT hcl hHs n, κ', hκ', hDf⟩,
    mean_remainderPot hT hcl n,
    hVf.normLE.mono (localNorm_remainderPot_le hT hcl hκ'.le h hn hν hHf),
    normLE_effectivePot_sub hT hcl hκ'.le h hn hν hHf, h2, h3,
    fun t ↦ AlgEquiv.ext fun X ↦ Subtype.ext ?_, fun k X ↦ Subtype.ext ?_, h4,
    fun S t X hS hX ↦ ?_⟩
  · refine tendsto_nhds_unique (h1 (t + T) X) ((h1 t X).congr fun Λ ↦ ?_)
    rw [eval_apply, eval_apply, periodic]
  · refine tendsto_nhds_unique (h1 (k * T) X) (tendsto_const_nhds.congr fun Λ ↦ ?_)
    have h7 : eval (k * T) ((splitting 𝔄 hT hcl).rotationOn (2 * Real.pi / T) H Λ n) = 1 :=
      dressing_apply_int_mul hT hcl Λ n k
    rw [h7, one_mul, star_one, mul_one]
  · have h7 := h5 S t X hS (const (X : A)) (LocalNet.const_mem hX) (const_apply _ _)
    rwa [splitting_scale, norm_const] at h7

/-- **The dynamics of local observables of a periodically driven infinite system, up to
exponentially long times.** On a graph let the drive consist of terms on connected regions, and let
`ν ≥ ν₀ > 0` and `0 < μ < κ' < κ₀`. Then there is a time-independent potential `D̂` with a dynamics
`τ` and `‖D̂ - D‖_{κ'} ≤ ν₀ / (2 ν) ‖V‖_{κ₀}`, such that for every region `S₀` whose balls of radius
`r` have at most `b (1 + r)^d` sites, the dynamics `α` of the drive and `B ∈ 𝔄(S₀)`, with
`L(t) = |S₀| C (2 + v |t|)^d`,
`‖α_{0,t}(B) - τ_t(B)‖ ≤ 4 |t| ‖B‖ ‖V‖_{κ₀} e^{-(ln 2) ν / ν₀} L(t)` for `t ∈ T ℤ`, and
`‖α_{0,t}(B) - τ_t(B)‖ ≤ 2 ‖B‖ ‖V‖_{κ₀} (T |S₀| + 2 |t| e^{-(ln 2) ν / ν₀} L(t))` for every `t`.
This is `ManyBody.PeriodicDrive.exists_local_approx` in infinite volume. Source, for finite systems
and with unspecified constants: arXiv:1509.05386, `prop: local approx`, line 736. -/
theorem exists_propagator_approx {Γ : SimpleGraph V} (hP : SupportedOn (IsConnectedIn Γ) H) {μ : ℝ}
    (hμ0 : 0 < μ) (hμ : μ < κ') (h0 : 0 < scale H κ₀ κ')
    (hν : scale H κ₀ κ' ≤ 2 * Real.pi / T) {U : Finset V → ℝ → A}
    (hU : ∀ Λ, IsEvolution (fun t ↦ ∑ Z ∈ Λ.powerset, H Z t) (U Λ)) :
    ∃ (D' : Finset V → A) (hD : IsDynamicalPotential 𝔄 D'), SupportedOn (IsConnectedIn Γ) D' ∧
      localNorm κ' (D' - meanPot H) ≤
        scale H κ₀ κ' / (2 * (2 * Real.pi / T)) * localNorm κ₀ (oscillatingPot H) ∧
      ∀ {S₀ : Finset V} {b : ℝ} {d : ℕ}, HasBallGrowth Γ S₀ b d →
        ∀ B : 𝔄.quasiLocal, (B : A) ∈ 𝔄.region S₀ →
          (∀ k : ℤ, ‖(((isDynamicalDrive (hκ'.trans h) hHf hH hHs).hasPropagator hU).propagator
              0 (k * T) B : A) - hD.hasDynamics.dynamics (k * T) B‖ ≤
            4 * |k * T| * ‖(B : A)‖ * localNorm κ₀ (oscillatingPot H) *
              Real.exp (-(Real.log 2 * (2 * Real.pi / T / scale H κ₀ κ'))) *
              (#S₀ * coneVolume b μ d (lrVelocity
                (localNorm κ₀ (meanPot H) + localNorm κ₀ (oscillatingPot H)) κ' μ * |k * T|))) ∧
          ∀ t, ‖(((isDynamicalDrive (hκ'.trans h) hHf hH hHs).hasPropagator hU).propagator
              0 t B : A) - hD.hasDynamics.dynamics t B‖ ≤
            2 * ‖(B : A)‖ * localNorm κ₀ (oscillatingPot H) * (T * #S₀ + 2 * |t| *
              Real.exp (-(Real.log 2 * (2 * Real.pi / T / scale H κ₀ κ'))) *
              (#S₀ * coneVolume b μ d (lrVelocity
                (localNorm κ₀ (meanPot H) + localNorm κ₀ (oscillatingPot H)) κ' μ * |t|))) := by
  obtain ⟨D', h1, h2, h3, h4, h5, h6⟩ :=
    exists_local_approx hT hcl hP hμ0 hμ h h0 hν hH hHs hHf
  refine ⟨D', ⟨h1, h2, κ', hκ', h4⟩, h3, h5, fun {S₀ b d} hball B hB ↦ ⟨fun k ↦ ?_, fun t ↦ ?_⟩⟩
  · exact HasPropagator.norm_propagator_sub_dynamics_le _ _ (fun Λ ↦ (hU Λ).zero)
      (.of_forall fun Λ ↦ (h6 hball Λ (U Λ) (hU Λ) B hB).1 k)
  · exact HasPropagator.norm_propagator_sub_dynamics_le _ _ (fun Λ ↦ (hU Λ).zero)
      (.of_forall fun Λ ↦ (h6 hball Λ (U Λ) (hU Λ) B hB).2 t)

end PeriodicDrive

end ManyBody
