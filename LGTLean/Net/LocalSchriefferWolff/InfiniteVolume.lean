/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.InfiniteDynamics

/-!
# The local Schrieffer–Wolff transformation of an infinite system

In `LGTLean.Net.LocalSchriefferWolff.Theorem` the transformation is a unitary `Y_Λ` for every finite
region `Λ` of an arbitrary set of sites, with effective potentials `D̂`, `V̂` that do not depend on
`Λ`. Here `Λ` increases to the whole system. The unitaries have no limit, but the conjugations with
them converge to an automorphism `α` of the quasi-local algebra, and with `τ` the dynamics of
`λ N + H` and `τ'` the dynamics of `λ N + D̂ + V̂`:

* `τ'_t ∘ α = α ∘ τ_t`;
* `‖α(X) - X‖ ≤ (λ₀ / λ) e^{(κ₀ - κ') |S|} ‖X‖` for `X ∈ 𝔄(S)`;
* `[D̂, N] = 0`, `‖V̂‖_{κ'} ≤ 2^{-n} ‖V‖_{κ₀}` and `‖D̂ - D‖_{κ'} ≤ λ₀ / (2 λ) ‖V‖_{κ₀}`.

On a graph with balls of polynomial growth the dynamics `τ` of a local operator agrees with that of
`λ N + D̂` up to an error of order `1 / λ` times the volume of the light cone, for times that are
exponentially long in `λ` (`ManyBody.CommutatorSolution.exists_dynamics_approx`).

The constants are those of a finite system, and nothing new has to be estimated: the bounds in
finite regions are uniform and pass to the limit. For a finite set of sites `α` is the conjugation
with `Y`.

This file mentions no gauge theory and belongs in QICLean.

Source: arXiv:1509.05386, `thm: mainstatic`, lines 795–811, for finite systems; the infinite system
is not treated there.

## Main definitions

* `ManyBody.LocalSplitting.Schedule.automorphism` — the automorphism `α`.

## Main results

* `ManyBody.LocalSplitting.Schedule.conjConverges_rotationOn` — convergence of the conjugations.
* `ManyBody.LocalBlockSplitting.exists_automorphism` — the transformation of an infinite system.
* `ManyBody.CommutatorSolution.exists_dynamics_approx` — local observables.
* `ManyBody.LocalBlockSplitting.norm_dynamics_local_charge_sub_le` — conservation of a local charge.
-/

open Finset Filter Topology NormedSpace LGT.PeriodicAverage

namespace ManyBody

open Potential

variable {V : Type*} [DecidableEq V] {A : Type*} [CStarAlgebra A] {𝔄 : LocalNet ℂ V A} {c M : ℝ}

namespace LocalSplitting

variable {C : LocalSplitting 𝔄 c M} {H : Finset V → A} {lam ρ E : ℝ} {κ : ℕ → ℝ} {n : ℕ}
  {u : Finset V → ℝ}

namespace Schedule

variable (hS : C.Schedule H lam κ ρ E n u) (hC : C.IsStar)
  (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) (hH : IsLocal 𝔄 H) (hHs : star H = H)
include hS hC hcl hH hHs

/-- The conjugations with `e^{S_j}` and with its inverse converge. -/
private theorem conjConverges_exp_genPot {j : ℕ} (hj : j < n) :
    ConjConverges 𝔄.quasiLocal (fun Λ ↦ exp (totalOn Λ (C.genPot lam H j))) atTop ∧
      ConjConverges 𝔄.quasiLocal (fun Λ ↦ exp (-totalOn Λ (C.genPot lam H j))) atTop := by
  have hκ : 0 < κ j := (hS.rate_nonneg j hj).trans_lt (hS.rate_lt j hj)
  have hu := hS.weight
  have h1 : NormLE (κ j) (C.genPot lam H j) _ :=
    (C.normLE_gen hS.lam_pos ((hS.finite_offDiagPot hj.le).normLE hu) hu).one_weight hu
  have h2 := C.isLocal_genPot (lam := lam) hcl hH j
  have h3 := hC.star_genPot (lam := lam) hHs j
  refine ⟨conjConverges_exp_totalOn hκ h2 h3 h1.hasFiniteNorm, ?_⟩
  simpa only [totalOn_neg] using conjConverges_exp_totalOn hκ (Q := -C.genPot lam H j)
    (fun Z ↦ neg_mem (h2 Z)) (by rw [star_neg, h3]) h1.neg.hasFiniteNorm

/-- **The conjugations with `Y_Λ` and with `Y_Λ*` converge** on the quasi-local algebra. -/
theorem conjConverges_rotationOn :
    ConjConverges 𝔄.quasiLocal (fun Λ ↦ C.rotationOn lam H Λ n) atTop ∧
      ConjConverges 𝔄.quasiLocal (fun Λ ↦ star (C.rotationOn lam H Λ n)) atTop := by
  simp only [hC.star_rotationOn hHs]
  have h : ∀ j ≤ n, ConjConverges 𝔄.quasiLocal (fun Λ ↦ C.rotationOn lam H Λ j) atTop ∧
      ConjConverges 𝔄.quasiLocal (fun Λ ↦ C.rotationInvOn lam H Λ j) atTop := by
    intro j
    induction j with
    | zero => exact fun _ ↦ ⟨.one, .one⟩
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨h3, h4⟩ := hS.conjConverges_exp_genPot hC hcl hH hHs hj
      refine ⟨h1.mul h3 fun Λ ↦ exp_totalOn_mem_unitary (hC.star_genPot hHs j) Λ,
        h4.mul h2 fun Λ ↦ ?_⟩
      rw [← hC.star_rotationOn hHs]
      exact Unitary.star_mem (hC.rotationOn_mem_unitary hHs Λ j)
  exact h n le_rfl

/-- **The transformation of an infinite system**: the automorphism
`α(X) = lim_Λ Y_Λ X Y_Λ*` of the quasi-local algebra. -/
noncomputable def automorphism : 𝔄.quasiLocal ≃ₐ[ℂ] 𝔄.quasiLocal :=
  (hS.conjConverges_rotationOn hC hcl hH hHs).1.algEquiv
    (fun Λ ↦ hC.rotationOn_mem_unitary hHs Λ n) (hS.conjConverges_rotationOn hC hcl hH hHs).2

theorem tendsto_automorphism (X : 𝔄.quasiLocal) :
    Tendsto (fun Λ ↦ C.rotationOn lam H Λ n * (X : A) * star (C.rotationOn lam H Λ n)) atTop
      (𝓝 (hS.automorphism hC hcl hH hHs X : A)) :=
  (hS.conjConverges_rotationOn hC hcl hH hHs).1.tendsto_algEquiv _ _ X

/-- The transformation is isometric. -/
theorem norm_automorphism (X : 𝔄.quasiLocal) :
    ‖(hS.automorphism hC hcl hH hHs X : A)‖ = ‖(X : A)‖ :=
  (hS.conjConverges_rotationOn hC hcl hH hHs).1.norm_algEquiv _ _ X

/-- The transformation is compatible with the adjoint. -/
theorem automorphism_star {X X' : 𝔄.quasiLocal} (hX : (X' : A) = star (X : A)) :
    (hS.automorphism hC hcl hH hHs X' : A) = star (hS.automorphism hC hcl hH hHs X : A) :=
  (hS.conjConverges_rotationOn hC hcl hH hHs).1.algEquiv_star _ _ hX

/-- **Finite systems**: on a finite set of sites `α` is the conjugation with `Y`. -/
theorem automorphism_eq [Fintype V] (X : 𝔄.quasiLocal) : (hS.automorphism hC hcl hH hHs X : A) =
      C.rotation lam H n * (X : A) * star (C.rotation lam H n) := by
  refine tendsto_nhds_unique (hS.tendsto_automorphism hC hcl hH hHs X)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop univ] with Λ hΛ
  rw [univ_subset_iff.mp hΛ]

end Schedule

/-- The energy scale does not decrease with the weight. -/
theorem scale_one_le_scale {κ₀ κ' : ℝ} (hu : IsWeight u) (hHf : HasFiniteNorm κ₀ H u)
    (h : κ' < κ₀) : C.scale H κ₀ κ' ≤ C.scale H κ₀ κ' u := by
  have h1 := (((C.hasFiniteNorm_diag hu hHf).normLE hu).one_weight hu).localNorm_le
    (localNorm_nonneg _ _ hu)
  have h2 := (((C.hasFiniteNorm_offDiag hu hHf).normLE hu).one_weight hu).localNorm_le
    (localNorm_nonneg _ _ hu)
  have h3 := C.bound_nonneg
  have h4 : 0 < κ₀ - κ' := sub_pos.mpr h
  unfold scale
  gcongr

end LocalSplitting

namespace LocalBlockSplitting

open LocalSplitting

variable {N : Finset V → A} {C : LocalBlockSplitting 𝔄 N c M} (hC : C.IsStar)
  (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) {H : Finset V → A} (hH : IsLocal 𝔄 H)
  (hHs : star H = H) {κ₀ κ' lam : ℝ}
include hC hcl hH hHs

/-- **The local Schrieffer–Wolff transformation of an infinite system at order `n`.** Let the
commutator equation of `N`, given by its operators `N_Λ` in the finite regions, be solved locally
with the constant `c`, compatibly with the adjoint; let `H` be a local self-adjoint potential with a
finite norm, `D = 𝒟(H)`, `V = H - D`, `0 ≤ κ' < κ₀`, `n ≥ 1` and `λ ≥ n λ₀`, and let `λ N_Λ + H_Λ`
have a dynamics `τ` in infinite volume. Then there are local self-adjoint potentials `D̂`, `V̂` with
`𝒟(D̂) = D̂` term by term, `‖V̂‖_{κ'} ≤ 2^{-n} ‖V‖_{κ₀}`, `‖D̂ - D‖_{κ'} ≤ λ₀ / (2 λ) ‖V‖_{κ₀}`,
such that
`λ N_Λ + D̂_Λ + V̂_Λ` has a dynamics `τ'`, and an isometric automorphism `α` of the quasi-local
algebra, compatible with the adjoint, with `τ'_t ∘ α = α ∘ τ_t` and
`‖α(X) - X‖ ≤ (λ₀ / λ) e^{(κ₀ - κ') |S|} ‖X‖` for `X ∈ 𝔄(S)`. Source, for finite systems and with
other constants: arXiv:1509.05386, `thm: mainstatic`, lines 795–811. -/
theorem exists_automorphism {n : ℕ} {u : Finset V → ℝ} (hu : IsWeight u)
    (hHf : HasFiniteNorm κ₀ H u) (hl : 0 < lam) (hκ' : 0 ≤ κ') (h : κ' < κ₀) (hn : 0 < n)
    (hlam : n * C.scale H κ₀ κ' u ≤ lam)
    (hG : HasDynamics 𝔄 fun Λ ↦ lam • N Λ + totalOn Λ H) :
    ∃ (α : 𝔄.quasiLocal ≃ₐ[ℂ] 𝔄.quasiLocal) (D' V' : Finset V → A)
      (hG' : HasDynamics 𝔄 fun Λ ↦ lam • N Λ + totalOn Λ D' + totalOn Λ V'),
      IsLocal 𝔄 D' ∧ IsLocal 𝔄 V' ∧ star D' = D' ∧ star V' = V' ∧
      (∀ Z, C.diag Z (D' Z) = D' Z) ∧
      NormLE κ' V' ((1 / 2) ^ n * localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) u) u ∧
      NormLE κ' (D' - fun Z ↦ C.diag Z (H Z))
        (C.scale H κ₀ κ' u / (2 * lam) * localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) u) u ∧
      (∀ X, ‖(α X : A)‖ = ‖(X : A)‖) ∧
      (∀ X X' : 𝔄.quasiLocal, (X' : A) = star (X : A) → (α X' : A) = star (α X : A)) ∧
      (∀ t X, hG'.dynamics t (α X) = α (hG.dynamics t X)) ∧
      ∀ (S : Finset V) (X : 𝔄.quasiLocal), S.Nonempty → (X : A) ∈ 𝔄.region S →
        ‖(α X : A) - X‖ ≤ C.scale H κ₀ κ' / lam * (Real.exp ((κ₀ - κ') * #S) * ‖(X : A)‖) := by
  have hS := C.schedule_half hl hκ' h hn hlam hu hHf
  have hconv := hS.conjConverges_rotationOn hC hcl hH hHs
  have hU := fun Λ ↦ hC.rotationOn_mem_unitary (lam := lam) hHs Λ n
  have hconj : ∀ Λ, C.rotationOn lam H Λ n * (lam • N Λ + totalOn Λ H) *
      star (C.rotationOn lam H Λ n) =
        lam • N Λ + totalOn Λ (C.diagPot lam H n) + totalOn Λ (C.offDiagPot lam H n) := fun Λ ↦ by
    rw [hC.star_rotationOn hHs, C.rotationOn_conj hcl hH hl.ne']
  have hG' := hG.conj hU hconv.1 hconv.2
  simp only [hconj] at hG'
  have hlam1 : n * C.scale H κ₀ κ' ≤ lam := le_trans (by
    gcongr
    exact scale_one_le_scale hu hHf h) hlam
  have hHf1 : HasFiniteNorm κ₀ H := ((hHf.normLE hu).one_weight hu).hasFiniteNorm
  refine ⟨hS.automorphism hC hcl hH hHs, C.diagPot lam H n, C.offDiagPot lam H n, hG',
    C.isLocal_diagPot hcl hH n, C.isLocal_offDiagPot hcl hH n, hC.star_diagPot hHs n,
    hC.star_offDiagPot hHs n, C.diag_diagPot n,
    C.normLE_offDiagPot_half_pow hl hκ' h hn hlam hu hHf,
    C.normLE_diagPot_sub_scale hl hκ' h hn hlam hu hHf,
    hS.norm_automorphism hC hcl hH hHs, fun X X' ↦ hS.automorphism_star hC hcl hH hHs,
    hG.dynamics_conj hU hconv.1 hconv.2 hG' hconj, fun S X hSn hX ↦ ?_⟩
  refine le_of_tendsto ((hS.tendsto_automorphism hC hcl hH hHs X).sub_const _).norm ?_
  filter_upwards [eventually_ge_atTop S] with Λ hΛ
  exact norm_conj_rotation_sub_le hC hcl hH hHs hl hκ' h hn hlam1 hHf1 hSn hΛ hX

/-- **Conservation of a local charge in an infinite system.** Let `K ∈ 𝔄(S₀)` commute with `N` and
with every operator that is kept by `𝒟` on a region with at most `R` sites that supports `H` and
meets `S₀`. Then
`‖τ_t(K) - K‖ ≤ 2 (λ₀ / λ) e^{(κ₀ - κ') |S₀|} ‖K‖ +
  2 |t| |S₀| ‖K‖ (2^{-n} ‖V‖_{κ₀} + e^{-κ' (R + 1)} (‖D‖_{κ₀} + ‖V‖_{κ₀}))`
for the dynamics `τ` of `λ N + H` in infinite volume. This is
`ManyBody.LocalBlockSplitting.norm_flow_local_charge_sub_le` in infinite volume. -/
theorem norm_dynamics_local_charge_sub_le {n : ℕ} (hN : ∀ Λ, IsSelfAdjoint (N Λ))
    (hHf : HasFiniteNorm κ₀ H) (hl : 0 < lam) (hκ' : 0 ≤ κ') (h : κ' < κ₀) (hn : 0 < n)
    (hlam : n * C.scale H κ₀ κ' ≤ lam) {P : Finset V → Prop} (hP : SupportedOn P H)
    (hPu : ∀ Z₁ Z₂, P Z₁ → P Z₂ → ¬Disjoint Z₁ Z₂ → P (Z₁ ∪ Z₂)) {S₀ : Finset V}
    (hS : S₀.Nonempty) {K : 𝔄.quasiLocal} (hK : (K : A) ∈ 𝔄.region S₀)
    (hKN : ∀ᶠ Λ in atTop, Commute (N Λ) (K : A)) {R : ℕ}
    (hsep : ∀ Z, P Z → ¬Disjoint Z S₀ → #Z ≤ R →
      ∀ X ∈ 𝔄.region Z, C.diag Z X = X → Commute X (K : A))
    (hG : HasDynamics 𝔄 fun Λ ↦ lam • N Λ + totalOn Λ H) (t : ℝ) :
    ‖(hG.dynamics t K : A) - K‖ ≤
      2 * (C.scale H κ₀ κ' / lam) * Real.exp ((κ₀ - κ') * #S₀) * ‖(K : A)‖ +
      2 * |t| * #S₀ * ‖(K : A)‖ * ((1 / 2) ^ n * localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) +
        Real.exp (-(κ' * (R + 1))) * (localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) +
          localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)))) := by
  refine hG.norm_dynamics_sub_le ?_
  filter_upwards [hKN, eventually_ge_atTop S₀] with Λ h1 h3
  exact norm_flow_local_charge_sub_le hC (hN Λ) hcl hH hHs hl hκ' h hn hlam hHf hP hPu hS h3 hK h1
    (fun Z _ ↦ hsep Z) t

end LocalBlockSplitting

namespace CommutatorSolution

open LocalSplitting

variable {N : Finset V → A} {C : CommutatorSolution 𝔄 N c M} (hC : C.IsStar)
  (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) {H : Finset V → A} (hH : IsLocal 𝔄 H)
  (hHs : star H = H) {κ₀ κ' lam : ℝ}
include hC hcl hH hHs

/-- **The dynamics of local observables of an infinite system, up to exponentially long times.** On
a graph whose balls of radius `r` around the sites of `S₀` have at most `b (1 + r)^d` sites, let `H`
consist of terms on connected regions, and let `λ ≥ λ₀ > 0` and `0 < μ < κ' < κ₀`. Then there is a
local self-adjoint `D̂` whose terms commute with `N`, with `‖D̂ - D‖_{κ'} ≤ λ₀ / (2 λ) ‖V‖_{κ₀}`,
such that the dynamics `τ` of `λ N + H` and `τ^D` of `λ N + D̂` satisfy
`‖τ_t(B) - τ^D_t(B)‖ ≤ 4 ‖B‖ ‖V‖_{κ₀} (2 c / λ + |t| e^{-(ln 2) λ / λ₀}) |S₀| C (2 + v |t|)^d`
for every `B` whose orbit under `N_Λ` lies in `𝔄(S₀)` for all large `Λ`. This is
`ManyBody.CommutatorSolution.exists_local_approx` in infinite volume. -/
theorem exists_dynamics_approx (hN : ∀ Λ, IsSelfAdjoint (N Λ)) (hHf : HasFiniteNorm κ₀ H)
    {Γ : SimpleGraph V} (hP : SupportedOn (IsConnectedIn Γ) H) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ < κ')
    (h : κ' < κ₀) (h0 : 0 < C.scale H κ₀ κ') (hlam : C.scale H κ₀ κ' ≤ lam)
    (hG : HasDynamics 𝔄 fun Λ ↦ lam • N Λ + totalOn Λ H) :
    ∃ D' : Finset V → A, IsLocal 𝔄 D' ∧ star D' = D' ∧ SupportedOn (IsConnectedIn Γ) D' ∧
      (∀ Z Λ, Z ⊆ Λ → Commute (N Λ) (D' Z)) ∧
      localNorm κ' (D' - fun Z ↦ C.diag Z (H Z)) ≤
        C.scale H κ₀ κ' / (2 * lam) * localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) ∧
      ∀ (hD : HasDynamics 𝔄 fun Λ ↦ lam • N Λ + totalOn Λ D') {S₀ : Finset V} {b : ℝ} {d : ℕ},
        HasBallGrowth Γ S₀ b d → ∀ B : 𝔄.quasiLocal,
          (∀ᶠ Λ in atTop, ∀ s : ℝ, flow (N Λ) s (B : A) ∈ 𝔄.region S₀) → ∀ t,
          ‖(hG.dynamics t B : A) - hD.dynamics t B‖ ≤
            4 * ‖(B : A)‖ * localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) *
              (2 * c / lam + |t| * Real.exp (-(Real.log 2 * (lam / C.scale H κ₀ κ')))) *
              (#S₀ * coneVolume b μ d (lrVelocity (localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) +
                localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z))) κ' μ * |t|)) := by
  obtain ⟨D', h1, h2, h3, h4, h5, h6⟩ :=
    exists_local_approx hC hcl hH hHs hN hHf hP hμ0 hμ h h0 hlam
  exact ⟨D', h1, h2, h3, h4, h5, fun hD S₀ b d hball B hB t ↦
    hG.norm_dynamics_sub_dynamics_le hD (hB.mono fun Λ hΛ ↦ h6 hball Λ B hΛ t)⟩

end CommutatorSolution

/-- **The Hamiltonians `λ N + H` of an infinite system** have a dynamics if `N` and `H` are given by
potentials with a finite norm. -/
theorem IsDynamicalPotential.hasDynamics_smul_add {F H : Finset V → A}
    (hF : IsDynamicalPotential 𝔄 F) (hH : IsDynamicalPotential 𝔄 H) (lam : ℝ) :
    HasDynamics 𝔄 fun Λ ↦ lam • totalOn Λ F + totalOn Λ H := by
  have h := ((hF.smul lam).add hH).hasDynamics
  have h1 : ∀ Λ, totalOn Λ (lam • F + H) = lam • totalOn Λ F + totalOn Λ H := fun Λ ↦ by
    rw [totalOn_add]
    simp only [totalOn, Pi.smul_apply, smul_sum]
  simpa only [h1] using h

end ManyBody
