/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PenaltyStates
import LGTLean.Reduction.LinkNetDynamics
import LGTLean.Reduction.LocalTruncation

/-!
# A penalty that is a function of the fluxes

On `ℓ²` of the fluxes of a lattice let the penalty terms be bounded functions with integer values of
the fluxes on finitely many links. Then the sum has integer spectrum
(`LGT.FluxTail.exp_two_pi_sum_mulOp`), and with on-site terms that are functions of one flux and
local terms that commute with the penalty the assumptions of `LGTLean/Net/PenaltyDynamics.lean` hold
(`LGT.FluxTail.isPenaltySystem`). For a nonnegative penalty the states without violations are those
supported on the zeros of all penalty terms (`LGT.FluxTail.sum_penalty_apply_eq_zero_iff`).

In a lattice gauge theory the penalty is a function of the violations of Gauss' law, see
`LGTLean/Examples/EmergentGaugeInvariance.lean`. The statements here mention no gauge theory; the
file moves to QICLean with `LGTLean/Reduction/LinkNet.lean`.

## Main results

* `LGT.FluxTail.isPenaltySystem` — **the assumptions for a penalty that is a function of the
  fluxes**.
* `LGT.FluxTail.sum_penalty_apply_eq_zero_iff`, `LGT.FluxTail.inner_eq_zero_of_kernel` — the states
  without violations and the matrix elements between them.
-/

open Finset ManyBody
open scoped lp Real InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

variable {X : Type*}

/-! ### Diagonal operators with integer values -/

/-- The value of a finite sum of diagonal operators. -/
theorem sum_mulOp_apply {ι : Type*} (s : Finset ι) (G : ι → X → ℝ) {C : ι → ℝ}
    (hG : ∀ i x, |G i x| ≤ C i) (ψ : ℓ²(X, ℂ)) (x : X) :
    (∑ i ∈ s, mulOp (G i) (C i) (hG i)) ψ x = ((∑ i ∈ s, G i x : ℝ) : ℂ) * ψ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, add_apply, lp.coeFn_add, Pi.add_apply, ih, mulOp_apply]
    push_cast
    ring

/-- **A sum of diagonal operators with integer values has integer spectrum**: `e^{2 π i N} = 1`. -/
theorem exp_two_pi_sum_mulOp {ι : Type*} (s : Finset ι) (w : ι → X → ℤ) {C : ι → ℝ}
    (hw : ∀ i x, |(w i x : ℝ)| ≤ C i) :
    NormedSpace.exp ((2 * π) •
      (Complex.I • ∑ i ∈ s, mulOp (fun x ↦ (w i x : ℝ)) (C i) (hw i))) = 1 := by
  classical
  set N := ∑ i ∈ s, mulOp (fun x ↦ (w i x : ℝ)) (C i) (hw i) with hN
  refine ext_kernel fun x z ↦ ?_
  have h1 : N (lp.single 2 z 1) = ((∑ i ∈ s, w i z : ℤ) : ℂ) • lp.single 2 z (1 : ℂ) := by
    refine lp.ext <| funext fun y ↦ ?_
    rw [sum_mulOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hy : y = z
    · rw [hy]
      push_cast
      rfl
    · rw [lp.single_apply_ne _ _ _ hy, mul_zero, mul_zero]
  have h2 : NormedSpace.exp ((2 * π) • (Complex.I • N)) (lp.single 2 z 1) =
      lp.single 2 z (1 : ℂ) := by
    have h3 := stateEvolution_congr (H := N) (H' := ((∑ i ∈ s, w i z : ℤ) : ℂ) • 1)
      (P := Submodule.span ℂ {lp.single 2 z (1 : ℂ)}) (fun φ hφ ↦ ?_) (fun φ hφ ↦ ?_) (-(2 * π))
      (Submodule.mem_span_singleton_self _)
    · rw [stateEvolution, stateEvolution] at h3
      have h4 : (-((-(2 * π) : ℝ) : ℂ)) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
      rw [h4] at h3
      have h6 : (2 * π) • (Complex.I • N) = ((2 * π : ℝ) : ℂ) • (Complex.I • N) :=
        (Complex.coe_smul _ _).symm
      rw [h6, h3, smul_smul, smul_smul,
        ← Algebra.algebraMap_eq_smul_one,
        ← NormedSpace.algebraMap_exp_comm, Algebra.algebraMap_eq_smul_one, smul_apply,
        ← Complex.exp_eq_exp_ℂ]
      have h5 : ((2 * π : ℝ) : ℂ) * Complex.I * ((∑ i ∈ s, w i z : ℤ) : ℂ) =
          ((∑ i ∈ s, w i z : ℤ) : ℂ) * (2 * π * Complex.I) := by push_cast; ring
      rw [h5, Complex.exp_int_mul_two_pi_mul_I, one_smul]
      rfl
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hφ
      rw [map_smul, h1, smul_apply, smul_comm]
      rfl
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hφ
      rw [map_smul, h1]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  exact congrArg (fun φ : ℓ²(X, ℂ) ↦ φ x) h2

/-- The norm of a diagonal operator. -/
theorem norm_mulOp_le (G : X → ℝ) (C : ℝ) (hG : ∀ x, |G x| ≤ C) (hC : 0 ≤ C) :
    ‖mulOp G C hG‖ ≤ C :=
  (LinearMap.mkContinuous_norm_le _ (abs_nonneg C) _).trans_eq (abs_of_nonneg hC)

/-- An operator without matrix elements between the configurations in a set has no matrix elements
between the states that are supported in the set. -/
theorem inner_eq_zero_of_kernel [DecidableEq X] {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {B : Set X}
    (hA : ∀ x ∈ B, ∀ z ∈ B, kernel A x z = 0) {φ φ' : ℓ²(X, ℂ)} (hφ : ∀ x ∉ B, φ x = 0)
    (hφ' : ∀ x ∉ B, φ' x = 0) : ⟪φ', A φ⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun x ↦ ?_).trans tsum_zero
  by_cases hx : x ∈ B
  · have h1 : ∀ y, kernel A x y * φ y = 0 := fun y ↦ by
      by_cases hy : y ∈ B
      · rw [hA x hx y hy, zero_mul]
      · rw [hφ y hy, mul_zero]
    rw [apply_eq_of_kernel (y₀ := x) fun y _ ↦ h1 y, h1 x, inner_zero_right]
  · rw [hφ' x hx, inner_zero_left]

/-! ### The penalty system -/

section System

variable {E F K I : Type*} [AddCommGroup X] [AddCommGroup F] [Fintype E] [Fintype K] [Fintype I]
  {c : FluxConfig X E F} {S : K → Finset E} {D : E → X → ℝ} {CD : E → ℝ}
  {hD : ∀ e x, |D e x| ≤ CD e} {Φ Ψ : (fluxNet c).Interaction S} {w : I → X → ℤ} {CW : I → ℝ}
  {hw : ∀ i x, |(w i x : ℝ)| ≤ CW i} {T : I → Finset E} {S₀ : K → Finset E} {J ε δ : ℝ} {b : ℕ}

/-- **A penalty that is a function of the fluxes with integer values** satisfies the assumptions of
the theorem on strong penalties, for on-site terms that are functions of one flux and for bounded
local terms that commute with the penalty. -/
theorem isPenaltySystem (hD1 : ∀ e x y, c.flux x e = c.flux y e → D e x = D e y)
    (hw1 : ∀ i x y, (∀ e ∈ T i, c.flux x e = c.flux y e) → w i x = w i y)
    (hΦ : ∀ k, IsSelfAdjoint (Φ.term k)) (hΨ : ∀ k, IsSelfAdjoint (Ψ.term k))
    (hinv : ∀ k i, Commute (mulOp (fun x ↦ (w i x : ℝ)) (CW i) (hw i)) (Φ.term k))
    (hS₀ : ∀ k, Ψ.term k ∈ (fluxNet c).region (S₀ k)) (hS : ∀ k, S₀ k ⊆ S k)
    (hT : ∀ k i, ¬Disjoint (T i) (S₀ k) → T i ⊆ S k) (hJ : ∀ k, ‖Φ.term k‖ ≤ J)
    (hε : ∀ k, ‖Ψ.term k‖ ≤ ε) (hδ : ∀ k, ‖⁅∑ e, mulOp (D e) (CD e) (hD e), Ψ.term k⁆‖ ≤ δ)
    (hb : ∀ k, (near S k).card ≤ b) :
    LocalNet.IsPenaltySystem (fluxNet c) (fun e ↦ mulOp (D e) (CD e) (hD e)) Φ Ψ
      (fun i ↦ mulOp (fun x ↦ (w i x : ℝ)) (CW i) (hw i)) T S₀ J ε δ b where
  isClosed Y := by
    change IsClosed ((Subalgebra.centralizer ℂ (linkOutside c Y) :
      Subalgebra ℂ (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) : Set (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)))
    rw [Subalgebra.coe_centralizer]
    exact Set.isClosed_centralizer _
  onSite_mem e := mulOp_mem_linkRegion _ fun x y h ↦ hD1 e x y (h e (mem_singleton_self e))
  isSelfAdjoint_onSite e := isSelfAdjoint_mulOp _ _ _
  isSelfAdjoint_term := hΦ
  isSelfAdjoint_error := hΨ
  isSelfAdjoint_penalty i := isSelfAdjoint_mulOp _ _ _
  penalty_mem i := mulOp_mem_linkRegion _ fun x y h ↦ congrArg _ (hw1 i x y h)
  commute_penalty i j := commute_mulOp _ _ _ _
  exp_penalty := exp_two_pi_sum_mulOp _ w hw
  commute_onSite := Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun e _ ↦
    commute_mulOp _ _ _ _
  commute_term k := Commute.sum_left _ _ _ fun i _ ↦ hinv k i
  error_mem := hS₀
  subset := hS
  penalty_subset := hT
  norm_term_le := hJ
  norm_error_le := hε
  norm_lie_onSite_le := hδ
  card_near_le := hb

omit [AddCommGroup X] [Fintype I] in
/-- A state is annihilated by a diagonal operator if and only if it is supported on its zeros. -/
theorem mulOp_apply_eq_zero_iff {G : X → ℝ} {C : ℝ} (hG : ∀ x, |G x| ≤ C) {ψ : ℓ²(X, ℂ)} :
    mulOp G C hG ψ = 0 ↔ ∀ x, G x ≠ 0 → ψ x = 0 := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ lp.ext <| funext fun x ↦ ?_⟩
  · have h1 := congrArg (fun φ : ℓ²(X, ℂ) ↦ φ x) h
    exact (mul_eq_zero.1 (h1 : (G x : ℂ) * ψ x = 0)).resolve_left
      (Complex.ofReal_ne_zero.2 hx)
  · rw [mulOp_apply]
    by_cases hx : G x = 0
    · rw [hx, Complex.ofReal_zero, zero_mul]
      rfl
    · rw [h x hx, mul_zero]
      rfl

omit [AddCommGroup X] in
/-- The kernel of a sum of nonnegative diagonal operators: the states supported on the common
zeros. -/
theorem sum_penalty_apply_eq_zero_iff (h0 : ∀ i x, 0 ≤ w i x) {ψ : ℓ²(X, ℂ)} :
    (∑ i, mulOp (fun x ↦ (w i x : ℝ)) (CW i) (hw i)) ψ = 0 ↔
      ∀ x, (∃ i, w i x ≠ 0) → ψ x = 0 := by
  have h1 : ∀ x, (∑ i, (w i x : ℝ)) = 0 ↔ ∀ i, w i x = 0 := fun x ↦ by
    rw [sum_eq_zero_iff_of_nonneg fun i _ ↦ by exact_mod_cast h0 i x]
    simp
  refine ⟨fun h x ⟨i, hi⟩ ↦ ?_, fun h ↦ lp.ext <| funext fun x ↦ ?_⟩
  · have h2 := congrArg (fun φ : ℓ²(X, ℂ) ↦ φ x) h
    dsimp only at h2
    rw [sum_mulOp_apply] at h2
    refine (mul_eq_zero.1 h2).resolve_left fun h3 ↦ hi ?_
    exact (h1 x).1 (by exact_mod_cast h3) i
  · rw [sum_mulOp_apply]
    by_cases hx : ∃ i, w i x ≠ 0
    · rw [h x hx, mul_zero]
      rfl
    · push Not at hx
      rw [(h1 x).2 hx, Complex.ofReal_zero, zero_mul]
      rfl

end System

end FluxTail

end LGT
