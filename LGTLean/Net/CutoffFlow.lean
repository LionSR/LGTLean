/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.DynamicsSymmetry
import LGTLean.Net.FlowConvergence
import LGTLean.Net.GeneratorClosure

/-!
# The dynamics of truncated Hamiltonians

Let `H` be a symmetric operator on the finite combinations of a basis of configurations, and let `p`
be a set of configurations. The *truncated* operator is `p H p`, with `p` also the projection onto
the configurations in the set.

* If `p H p` is bounded, for instance for a finite set `p`
  (`ManyBody.exists_isL2Bounded_cutoff`), its dynamics is `ManyBody.cutoffFlow`. It preserves the
  space of the states supported on `p` (`ManyBody.preserves_cutoffSpace_cutoffFlow`).
* If the closure of `H` is self-adjoint, and every configuration belongs to all but finitely many of
  the sets `p_n`, then `e^{-it p_n H p_n} ψ → e^{-itH} ψ` for every `ψ`, uniformly for `t` in
  bounded intervals (`ManyBody.tendstoUniformlyOn_cutoffFlow`). This holds also for truncations with
  unbounded `p_n H p_n` that have a dynamics (`ManyBody.tendstoUniformlyOn_cutoff`), such as a
  truncation of the fluxes alone. No rate of convergence is given.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology LGT
open scoped lp InnerProductSpace

noncomputable section

namespace ManyBody

variable {ν κ M : Type*} {l : Filter ν} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {H : Module.End ℂ M} {V : UnitaryFlow ℓ²(κ, ℂ)} {U : ν → UnitaryFlow ℓ²(κ, ℂ)}

/-- **Convergence of Hamiltonians that finally agree on every configuration**: let the closure of
`H` be self-adjoint, and for every configuration `k` let `H_n b_k = H b_k` for all but finitely many
`n`. Then `e^{-itH_n} ψ → e^{-itH} ψ` for every `ψ`, uniformly for `|t| ≤ T`. -/
theorem tendstoUniformlyOn_of_eventually_basis (h : IsSelfAdjoint (operatorOn (toL2 b) H).closure)
    (hV : IsGeneratedBy b V H) {Hn : ν → Module.End ℂ M} (hU : ∀ n, IsGeneratedBy b (U n) (Hn n))
    (hH : ∀ k, ∀ᶠ n in l, Hn n (b k) = H (b k)) (ψ : ℓ²(κ, ℂ)) (T : ℝ) :
    TendstoUniformlyOn (fun n t ↦ U n t ψ) (fun t ↦ V t ψ) l (Set.Icc (-T) T) := by
  have h1 : ∀ x, ∀ᶠ n in l, Hn n x = H x := fun x ↦ by
    induction b.mem_span x using Submodule.span_induction with
    | mem y hy => obtain ⟨k, rfl⟩ := hy; exact hH k
    | zero => simp
    | add y z _ _ hy hz => filter_upwards [hy, hz] with n h1 h2; rw [map_add, map_add, h1, h2]
    | smul a y _ hy => filter_upwards [hy] with n h1; rw [map_smul, map_smul, h1]
  exact tendstoUniformlyOn_of_operatorOn (y := fun n x ↦ toL2 b (Hn n x)) (denseRange_toL2 b) h hV
    (fun x ↦ .of_forall fun n ↦ hU n x)
    (fun x ↦ tendsto_const_nhds.congr' ((h1 x).mono fun _ hn ↦ congrArg (toL2 b) hn.symm)) ψ T

theorem cutoffEnd_apply_of_support {p : κ → Prop} [DecidablePred p] {x : M}
    (h : ∀ k ∈ (b.repr x).support, p k) : cutoffEnd b p x = x := by
  conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum]
  conv_rhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [map_smul, cutoffEnd_basis, ite_eq_left (h k hk)]

/-- **Removal of a truncation**: let the closure of `H` be self-adjoint, and let every configuration
belong to `p_n` for all but finitely many `n`. Then the evolutions of the truncated Hamiltonians
`p_n H p_n` converge to that of `H`, for every state, uniformly for `|t| ≤ T`. -/
theorem tendstoUniformlyOn_cutoff (h : IsSelfAdjoint (operatorOn (toL2 b) H).closure)
    (hV : IsGeneratedBy b V H) {p : ν → κ → Prop} [∀ n, DecidablePred (p n)]
    (hp : ∀ k, ∀ᶠ n in l, p n k)
    (hU : ∀ n, IsGeneratedBy b (U n) (cutoffEnd b (p n) * H * cutoffEnd b (p n)))
    (ψ : ℓ²(κ, ℂ)) (T : ℝ) :
    TendstoUniformlyOn (fun n t ↦ U n t ψ) (fun t ↦ V t ψ) l (Set.Icc (-T) T) := by
  refine tendstoUniformlyOn_of_eventually_basis h hV hU (fun k ↦ ?_) ψ T
  filter_upwards [hp k, (Finset.eventually_all (b.repr (H (b k))).support).mpr fun j _ ↦ hp j]
    with n h1 h2
  rw [mul_apply_eq_comp, mul_apply_eq_comp, cutoffEnd_basis, ite_eq_left h1,
    cutoffEnd_apply_of_support h2]

/-- An operator truncated to a finite set of configurations is bounded. -/
theorem exists_isL2Bounded_cutoff (A : Module.End ℂ M) {p : κ → Prop} [DecidablePred p]
    (hp : {k | p k}.Finite) :
    ∃ C, IsL2Bounded b (cutoffEnd b p * A * cutoffEnd b p) C := by
  have h1 : cutoffEnd b p = ∑ k ∈ hp.toFinset, (b.coord k).smulRight (b k) :=
    b.ext fun j ↦ by
      classical
      simp [cutoffEnd_basis, Finsupp.single_apply, ite_smul]
  refine ⟨∑ k ∈ hp.toFinset, ‖toL2 b (cutoffEnd b p (A (b k)))‖, fun x ↦ ?_⟩
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  nth_rewrite 2 [h1]
  rw [LinearMap.sum_apply, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [LinearMap.smulRight_apply, map_smul, map_smul, map_smul, norm_smul, mul_comm]
  gcongr
  exact lp.norm_apply_le_norm two_ne_zero (toL2 b x) k

section Flow

variable (b) (p : κ → Prop) [DecidablePred p]
  (hH : ∀ x y, basisInner b (H x) y = basisInner b x (H y))
  (hp : ∃ C, IsL2Bounded b (cutoffEnd b p * H * cutoffEnd b p) C)

include hH hp in
theorem isSelfAdjoint_extendL2_cutoff :
    IsSelfAdjoint (extendL2 b (cutoffEnd b p * H * cutoffEnd b p)) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (isSymmetric_extendL2 hp.choose_spec (basisInner_cutoff p hH))

/-- **The truncated dynamics** `e^{-it p H p}` of a symmetric operator `H`, for a set `p` of
configurations such that `p H p` is bounded. Every finite set has this property
(`ManyBody.exists_isL2Bounded_cutoff`). -/
def cutoffFlow : UnitaryFlow ℓ²(κ, ℂ) :=
  .ofBounded _ (isSelfAdjoint_extendL2_cutoff b p hH hp)

theorem cutoffFlow_apply (t : ℝ) (ψ : ℓ²(κ, ℂ)) :
    cutoffFlow b p hH hp t ψ = NormedSpace.exp ((-Complex.I * t) •
      extendL2 b (cutoffEnd b p * H * cutoffEnd b p)) ψ := rfl

/-- The truncated dynamics solves the Schrödinger equation of `p H p`. -/
theorem isGeneratedBy_cutoffFlow :
    IsGeneratedBy b (cutoffFlow b p hH hp) (cutoffEnd b p * H * cutoffEnd b p) := fun x ↦ by
  obtain ⟨C, hC⟩ := hp
  rw [← extendL2_toL2 hC]
  exact UnitaryFlow.mem_generatorGraph_ofBounded _ _ _

/-- The truncated dynamics preserves the space of the states supported on `p`. -/
theorem preserves_cutoffSpace_cutoffFlow : (cutoffFlow b p hH hp).Preserves (cutoffSpace p) := by
  have h1 : cutoffEnd b p * cutoffEnd b p = cutoffEnd b p :=
    b.ext fun k ↦ by
      rw [mul_apply_eq_comp, cutoffEnd_basis]
      split_ifs with hk
      · rw [cutoffEnd_basis, ite_eq_left hk]
      · rw [map_zero]
  refine (isGeneratedBy_cutoffFlow b p hH hp).preserves_cutoffSpace ?_ ?_
  · obtain ⟨C, hC⟩ := hp
    exact isSelfAdjoint_closure_diagonal_add (ω := 0) (fun k ↦ by simp) hC (basisInner_cutoff p hH)
  · change _ * _ = _ * _
    rw [← mul_assoc, ← mul_assoc, h1, mul_assoc (cutoffEnd b p * H), h1]

end Flow

/-- **Removal of a truncation, for bounded truncated operators**: let the closure of `H` be
self-adjoint, let every `p_n H p_n` be bounded, for instance `p_n` finite, and let every
configuration belong to `p_n` for all but finitely many `n`. Then `e^{-it p_n H p_n} ψ → e^{-itH} ψ`
for every `ψ`, uniformly for `|t| ≤ T`. -/
theorem tendstoUniformlyOn_cutoffFlow (h : IsSelfAdjoint (operatorOn (toL2 b) H).closure)
    (hV : IsGeneratedBy b V H) {p : ν → κ → Prop} [∀ n, DecidablePred (p n)]
    (hb : ∀ n, ∃ C, IsL2Bounded b (cutoffEnd b (p n) * H * cutoffEnd b (p n)) C)
    (hp : ∀ k, ∀ᶠ n in l, p n k) (ψ : ℓ²(κ, ℂ)) (T : ℝ) :
    TendstoUniformlyOn
      (fun n t ↦ cutoffFlow b (p n) (basisInner_symm_of_isSelfAdjoint h) (hb n) t ψ)
      (fun t ↦ V t ψ) l (Set.Icc (-T) T) :=
  tendstoUniformlyOn_cutoff h hV hp
    (fun n ↦ isGeneratedBy_cutoffFlow b (p n) (basisInner_symm_of_isSelfAdjoint h) (hb n)) ψ T

end ManyBody

end
