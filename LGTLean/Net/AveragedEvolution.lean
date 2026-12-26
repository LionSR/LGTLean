/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalNetPropagation
import LGTLean.Net.LocalProductFormula

/-!
# A large term with integer spectrum and the dynamics of an observable

Let `N` be a self-adjoint element of a C*-algebra with integer spectrum, `e^{2πiN} = 1`, and let `h`
be an element. The average `𝒟(h)` over the evolution of `N` and the solution `𝒮(h)` of
`[N, 𝒮(h)] = h - 𝒟(h)` are those of `LGTLean/Net/PeriodicAverage.lean`. In a Hamiltonian that
contains `Γ N` with a large `Γ` the part `h - 𝒟(h)` is then the commutator of `𝒮(h)` with the
Hamiltonian, up to terms without the factor `Γ`, and by an integration by parts it changes the
evolution of an observable only by `O(1/Γ)` (`ManyBody.norm_flow_add_sub_le_of_lie`).

For a sum `N = Σ_x M_x` of commuting local terms the average and the solution of a local term are
local, whatever the number of the terms `M_x`: only those that meet the region of `h` contribute
(`ManyBody.LocalNet.flow_sum_mem`).

This is the first step of the renormalization in the theory of prethermalization, D. Abanin,
W. De Roeck, W. W. Ho and F. Huveneers, arXiv:1509.05386, for a part of the Hamiltonian with integer
spectrum. Only this step is carried out here.

The statements mention no gauge theory; the file moves to QICLean with `ManyBody.LocalNet`.

## Main results

* `ManyBody.norm_flow_add_sub_le_of_lie` — **the change of an evolution by a term that is a
  commutator with the Hamiltonian**.
* `ManyBody.lie_primitive_of_commute` — an element that commutes with `N` passes through `𝒮`.
* `ManyBody.LocalNet.flow_sum_mem` — the locality.
-/

open MeasureTheory Set LGT.PeriodicAverage
open scoped Real

noncomputable section

namespace ManyBody

variable {𝒜 : Type*} [CStarAlgebra 𝒜]

/-! ### A large term in the Hamiltonian -/

/-- **The dynamics with a large term.** Let `W` be a perturbation of `H₀` with
`[H₀, A] = Γ W + R`, `Γ > 0`. If `‖[R, B_u]‖ + ‖[W, [A, B_u]]‖ ≤ C` for
`B_u = e^{iuH₀} B e^{-iuH₀}`,
`0 ≤ u ≤ t`, then the evolutions of `B` under `H₀ + W` and under `H₀` differ after the time `t` by
at most `(‖[A, B]‖ + ‖[A, B_t]‖ + C t)/Γ`. -/
theorem norm_flow_add_sub_le_of_lie {H₀ W A R B : 𝒜} {Γ t C : ℝ} (hΓ : 0 < Γ)
    (hH : IsSelfAdjoint (H₀ + W)) (hA : ⁅H₀, A⁆ = (Γ : ℂ) • W + R) (ht : 0 ≤ t)
    (hC : ∀ u ∈ Icc 0 t, ‖⁅R, flow H₀ u B⁆‖ + ‖⁅W, ⁅A, flow H₀ u B⁆⁆‖ ≤ C) :
    ‖flow (H₀ + W) t B - flow H₀ t B‖ ≤
      (‖⁅A, B⁆‖ + ‖⁅A, flow H₀ t B⁆‖ + C * t) / Γ := by
  -- `X u = Γ B_u - [A, B_u]`
  set X : ℝ → 𝒜 := fun u ↦ (Γ : ℂ) • flow H₀ u B - ⁅A, flow H₀ u B⁆ with hX
  have hX' : ∀ u, HasDerivAt X ((Γ : ℂ) • (Complex.I • ⁅H₀, flow H₀ u B⁆) -
      ⁅A, Complex.I • ⁅H₀, flow H₀ u B⁆⁆) u := fun u ↦ by
    have h1 := hasDerivAt_flow_const H₀ B u
    refine (h1.const_smul (Γ : ℂ)).sub ?_
    simp only [Ring.lie_def] at h1 ⊢
    exact (h1.const_mul A).sub (h1.mul_const A)
  have hF : ∀ s, HasDerivAt (fun s ↦ flow (H₀ + W) s (X (t - s)))
      (flow (H₀ + W) s (-Complex.I • (⁅R, flow H₀ (t - s) B⁆ +
        ⁅W, ⁅A, flow H₀ (t - s) B⁆⁆))) s := fun s ↦ by
    have h1 := (hX' (t - s)).scomp s ((hasDerivAt_const s t).sub (hasDerivAt_id s))
    refine (hasDerivAt_flow_apply (H₀ + W) h1).congr_deriv ?_
    congr 1
    have hR : R = ⁅H₀, A⁆ - (Γ : ℂ) • W := by rw [hA, add_sub_cancel_left]
    simp only [hX, hR, Ring.lie_def, zero_sub, neg_smul, one_smul, Function.comp_apply]
    simp only [mul_sub, sub_mul, mul_add, add_mul, smul_sub, smul_add, mul_smul_comm,
      smul_mul_assoc, ← mul_assoc]
    simp only [smul_comm (Γ : ℂ) Complex.I]
    abel
  have h1 : ‖flow (H₀ + W) t (X (t - t)) - flow (H₀ + W) 0 (X (t - 0))‖ ≤
      C * (t - 0) := by
    refine norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := t)
      (f := fun s ↦ flow (H₀ + W) s (X (t - s))) (fun s _ ↦ (hF s).hasDerivWithinAt)
      (fun s hs ↦ ?_) t ⟨ht, le_rfl⟩
    rw [norm_flow_eq hH, neg_smul, norm_neg, norm_smul, Complex.norm_I, one_mul]
    exact (norm_add_le _ _).trans (hC _ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  rw [sub_self, sub_zero, flow_zero] at h1
  have h2 : (Γ : ℂ) • (flow (H₀ + W) t B - flow H₀ t B) =
      (flow (H₀ + W) t (X 0) - X t) +
        (flow (H₀ + W) t ⁅A, B⁆ - ⁅A, flow H₀ t B⁆) := by
    simp only [hX, flow_zero, flow_sub, flow_smul, smul_sub]
    abel
  rw [le_div_iff₀ hΓ, mul_comm, ← Real.norm_of_nonneg hΓ.le, ← Complex.norm_real, ← norm_smul, h2]
  refine (norm_add_le _ _).trans ?_
  have h3 := norm_sub_le (flow (H₀ + W) t ⁅A, B⁆) ⁅A, flow H₀ t B⁆
  rw [norm_flow_eq hH] at h3
  linarith

/-! ### The average -/

variable {N : 𝒜}

/-- **An operator is its average plus a commutator with `N`.** -/
theorem lie_primitive_eq (hN : NormedSpace.exp ((2 * π) • (Complex.I • N)) = 1) (h : 𝒜) :
    ⁅N, primitive N h⁆ = h - average N h := by
  rw [← neg_sub, ← lie_primitive h hN, Ring.lie_def, Ring.lie_def, neg_sub]

theorem norm_primitive_le' (hN : IsSelfAdjoint N) (h : 𝒜) : ‖primitive N h‖ ≤ π * ‖h‖ :=
  (norm_primitive_le h hN).trans
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos]) (norm_nonneg h))

theorem isSelfAdjoint_average (hN : IsSelfAdjoint N) {h : 𝒜} (hh : IsSelfAdjoint h) :
    IsSelfAdjoint (average N h) := by
  rw [IsSelfAdjoint, star_average h hN, hh.star_eq]

/-- An element that commutes with `N` does not see the evolution in a commutator. -/
theorem lie_primitive_of_commute {D : 𝒜} (hD : Commute D N) (h : 𝒜) :
    ⁅D, primitive N h⁆ = primitive N ⁅D, h⁆ := by
  rw [Ring.lie_def, Ring.lie_def, map_sub, primitive_mul_left h hD, primitive_mul_right h hD]

/-! ### Locality -/

theorem average_mem_of_flow {S : Subalgebra ℂ 𝒜} (hS : IsClosed (S : Set 𝒜)) {h : 𝒜}
    (hh : ∀ θ, flow N θ h ∈ S) : average N h ∈ S := by
  rw [average_apply, ← Complex.coe_smul]
  exact S.smul_mem (integral_mem hS (continuous_flow N h) hh _ _) _

theorem primitive_mem_of_flow {S : Subalgebra ℂ 𝒜} (hS : IsClosed (S : Set 𝒜)) {h : 𝒜}
    (hh : ∀ θ, flow N θ h ∈ S) : primitive N h ∈ S := by
  rw [primitive_apply, ← Complex.coe_smul]
  refine S.smul_mem (S.smul_mem (integral_mem hS ((continuous_id.sub continuous_const).smul
    (continuous_flow N h)) (fun t ↦ ?_) _ _) _) _
  change (t - π) • flow N t h ∈ S
  rw [← Complex.coe_smul]
  exact S.smul_mem (hh t) _

/-- **A sum of commuting local terms spreads an operator to the terms that meet its region only.**
Let the `N_x ∈ 𝔄.region (T x)` commute with one another and let `A ∈ 𝔄.region Y`. If the region `Z`
contains `Y` and all `T x` that meet `Y`, then `e^{iθN} A e^{-iθN}` is localized in `Z`,
`N = Γ Σ_x N_x`. -/
theorem LocalNet.flow_sum_mem {V I : Type*} [Fintype I] {𝔄 : LocalNet ℂ V 𝒜}
    {M : I → 𝒜} {T : I → Finset V} (hM : ∀ x, M x ∈ 𝔄.region (T x))
    (hc : ∀ x y, Commute (M x) (M y)) {Y Z : Finset V} (hZ : IsClosed (𝔄.region Z : Set 𝒜))
    (hYZ : Y ⊆ Z) (hT : ∀ x, ¬Disjoint (T x) Y → T x ⊆ Z) {A : 𝒜} (hA : A ∈ 𝔄.region Y) (z : ℂ)
    (θ : ℝ) : flow (z • ∑ x, M x) θ A ∈ 𝔄.region Z := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ ¬Disjoint (T x) Y) M, smul_add,
    flow_generator_add θ ?_ ?_]
  · refine flow_mem θ hZ ((𝔄.region Z).smul_mem (sum_mem fun x hx ↦ ?_) z)
      (𝔄.mem_region_of_subset hYZ hA)
    exact 𝔄.mem_region_of_subset (hT x (Finset.mem_filter.1 hx).2) (hM x)
  · exact ((Commute.sum_right _ _ _ fun x _ ↦ Commute.sum_left _ _ _ fun y _ ↦ hc y x).smul_right
      z).smul_left z
  · refine (Commute.sum_right _ _ _ fun x hx ↦ ?_).smul_right z
    exact (𝔄.commute_of_disjoint (not_not.1 (Finset.mem_filter.1 hx).2) (hM x) hA).symm

end ManyBody
