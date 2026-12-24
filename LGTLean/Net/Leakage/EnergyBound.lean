/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.WindowNet

/-!
# Conservation of energy and configurations of large energy

Let `H = D + ∑_a T_a` generate a unitary group `U` on the square-summable functions of the
configurations, with a multiplication `D` by a real function `ω`, which may be unbounded, and
symmetric terms with `‖T_a‖ ≤ c_a`. If `ω ≤ e₀` in the state `x`, then by the conservation of the
energy the expectation value of `D` in the state `U(t) x` is at most `e₀ + 2 ∑_a c_a` at all
times, and so is the expectation value of every bounded function `u ≤ ω`. In particular, let `p i`
be finitely many properties of the configurations and `P_i` their projections, and let
`ω ≥ Δ n - e₁`, where `n` is the number of the properties that a configuration violates. Then
```
Δ ∑_i ‖(1 - P_i) U(t) x‖² ≤ (e₀ + e₁ + 2 ∑_a c_a) ‖x‖²
```
for all times `t` (`IsGeneratedBy.mul_sum_norm_sq_sub_starProjection_le`). There is no condition on
the size of `ω` in the other configurations and no cutoff.

The energy of an unbounded operator is conserved in its form domain. The proof avoids this domain:
it truncates the theory to windows on which `ω` is bounded, where the conservation is an identity
of bounded operators, and uses the convergence of the truncated evolutions.

This file mentions no gauge theory and belongs in QICLean.

## Main results

* `ManyBody.inner_expFlow` — the energy of a bounded Hamiltonian is conserved.
* `ManyBody.IsGeneratedBy.re_inner_diagonalL2_le`,
  `ManyBody.IsGeneratedBy.mul_sum_norm_sq_sub_starProjection_le`.
-/

open Filter Topology LGT
open scoped lp InnerProductSpace

noncomputable section

namespace ManyBody

open LGT.PeriodicAverage

/-- **The energy is conserved** under the unitary group of a bounded self-adjoint operator. -/
theorem inner_expFlow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {B : E →L[ℂ] E} (hB : IsSelfAdjoint B) (t : ℝ) (x : E) :
    ⟪expFlow B hB t x, B (expFlow B hB t x)⟫_ℂ = ⟪x, B x⟫_ℂ := by
  have h := norm_expFlow_commutator_le hB B t x
  rw [flow_of_commute B B t (Commute.refl B), sub_self, norm_zero, zero_mul] at h
  rw [sub_eq_zero.mp (norm_le_zero_iff.mp h), LinearIsometry.inner_map_map]

section Diagonal

variable {κ : Type*}

/-- The expectation value of the multiplication by a bounded real function. -/
theorem hasSum_re_inner_diagonalL2 {g : κ → ℝ} {C : ℝ} (hg : ∀ k, |g k| ≤ C) (x : ℓ²(κ, ℂ)) :
    HasSum (fun k ↦ g k * ‖x k‖ ^ 2) (⟪x, diagonalL2 (fun k ↦ (g k : ℂ)) x⟫_ℂ).re := by
  have h1 := Complex.hasSum_re (lp.hasSum_inner x (diagonalL2 (fun k ↦ (g k : ℂ)) x))
  refine h1.congr_fun fun k ↦ ?_
  have h2 : diagonalL2 (fun k ↦ (g k : ℂ)) x k = (g k : ℂ) • x k :=
    diagonalL2_apply (C := C) (fun k ↦ by rw [Complex.norm_real]; exact hg k) x k
  have h3 : ∀ z : ℂ, g k * ‖z‖ ^ 2 = (⟪z, (g k : ℂ) • z⟫_ℂ).re := fun z ↦ by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
    norm_cast
  exact (h3 _).trans (congrArg (fun z : ℂ ↦ (⟪(x k : ℂ), z⟫_ℂ).re) h2.symm)

theorem hasSum_norm_sq (x : ℓ²(κ, ℂ)) : HasSum (fun k ↦ ‖x k‖ ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by simp) x
  simpa using h

/-- The weight of a state outside the set `p`. -/
theorem hasSum_norm_sq_diagonalL2 (p : κ → Prop) [DecidablePred p] (x : ℓ²(κ, ℂ)) :
    HasSum (fun k ↦ (if p k then 0 else 1) * ‖x k‖ ^ 2)
      (‖diagonalL2 (fun k ↦ if p k then 0 else 1) x‖ ^ 2) := by
  refine (hasSum_norm_sq _).congr_fun fun k ↦ ?_
  have h2 : diagonalL2 (fun k ↦ if p k then 0 else 1) x k = (if p k then 0 else 1 : ℂ) * x k :=
    diagonalL2_apply (C := 1) (fun k ↦ by split_ifs <;> simp) x k
  refine Eq.trans ?_ (congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) h2.symm)
  split_ifs <;> simp

end Diagonal

/-- The bound for a multiplication by a bounded function. -/
private theorem re_inner_le_of_bounded {κ τ : Type*} [Fintype τ] {H : Module.End ℂ (κ →₀ ℂ)}
    {ω : κ → ℝ} {T : τ → Module.End ℂ (κ →₀ ℂ)} {c : τ → ℝ}
    (h : IsDiagonalAddTerms Finsupp.basisSingleOne H ω T c) {W : ℝ} (hW : 0 ≤ W)
    (hω : ∀ k, |ω k| ≤ W) (hB : IsSelfAdjoint (extendL2 Finsupp.basisSingleOne H))
    {u : κ → ℝ} {C : ℝ} (hu : ∀ k, |u k| ≤ C) (huω : ∀ k, u k ≤ ω k) {e₀ : ℝ} {x : ℓ²(κ, ℂ)}
    (hx : x ∈ cutoffSpace fun k ↦ ω k ≤ e₀) (t : ℝ) :
    (⟪expFlow _ hB t x, diagonalL2 (fun k ↦ (u k : ℂ)) (expFlow _ hB t x)⟫_ℂ).re ≤
      (e₀ + 2 * ∑ a, c a) * ‖x‖ ^ 2 := by
  have hω' : ∀ k, ‖(ω k : ℂ)‖ ≤ W := fun k ↦ by rw [Complex.norm_real]; exact hω k
  have hT := h.isL2Bounded_sum Finset.univ
  have hc := h.sum_nonneg Finset.univ
  set S := extendL2 Finsupp.basisSingleOne (∑ a, T a) with hS
  have hsplit : extendL2 Finsupp.basisSingleOne H = diagonalL2 (fun k ↦ (ω k : ℂ)) + S := by
    conv_lhs => rw [h.eq_add]
    exact extendL2_add (isL2Bounded_diagonalEnd hW hω') hT
  have hSn : ∀ y, |(⟪y, S y⟫_ℂ).re| ≤ (∑ a, c a) * ‖y‖ ^ 2 := fun y ↦ by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have h1 := (S.le_opNorm y).trans (mul_le_mul_of_nonneg_right (norm_extendL2_le hc hT)
      (norm_nonneg y))
    calc _ ≤ ‖y‖ * ((∑ a, c a) * ‖y‖) := by gcongr
      _ = _ := by ring
  set z := expFlow _ hB t x with hz
  have hzn : ‖z‖ = ‖x‖ := (expFlow _ hB t).norm_map x
  have h2 := congrArg Complex.re (inner_expFlow hB t x)
  rw [← hz, hsplit, add_apply, add_apply, inner_add_right, inner_add_right, Complex.add_re,
    Complex.add_re] at h2
  have h3 := (abs_le.mp (hSn x)).2
  have h4 := (abs_le.mp (hSn z)).1
  have h5 : (⟪x, diagonalL2 (fun k ↦ (ω k : ℂ)) x⟫_ℂ).re ≤ e₀ * ‖x‖ ^ 2 :=
    hasSum_le (fun k ↦ by
      by_cases hk : ω k ≤ e₀
      · exact mul_le_mul_of_nonneg_right hk (sq_nonneg _)
      · have h6 : x k = 0 := hx k hk
        simp [h6]) (hasSum_re_inner_diagonalL2 hω x) ((hasSum_norm_sq x).mul_left e₀)
  have h6 := hasSum_le (fun k ↦ mul_le_mul_of_nonneg_right (huω k) (sq_nonneg ‖z k‖))
    (hasSum_re_inner_diagonalL2 hu z) (hasSum_re_inner_diagonalL2 hω z)
  rw [hzn] at h4
  linarith

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M} {τ : Type*}
  [Fintype τ] {H : Module.End ℂ M} {ω : κ → ℝ} {T : τ → Module.End ℂ M} {c : τ → ℝ}
  {U : UnitaryFlow ℓ²(κ, ℂ)}

/-- **The diagonal part of the energy stays bounded at all times.** Let `U` be generated by
`H = D + ∑_a T_a`, with the multiplication `D` by `ω` and symmetric terms with `‖T_a‖ ≤ c_a`. Let
there be finitely many functions `f i` of the configuration with values in `ℕ` that every term
raises at most by one, and let `ω` be bounded on the sets where all `f i ≤ m`. If `ω ≤ e₀` in the
state `x`, in which the `f i` are bounded, then for every bounded function `u ≤ ω` and all times
`⟨U(t) x, u U(t) x⟩ ≤ (e₀ + 2 ∑_a c_a) ‖x‖²`. -/
theorem IsGeneratedBy.re_inner_diagonalL2_le (hU : IsGeneratedBy b U H)
    (h : IsDiagonalAddTerms b H ω T c) {ι : Type*} [Finite ι] {f : ι → κ → ℕ}
    (hf : ∀ i, IsHeight b T (f i) Finset.univ)
    (hω : ∀ m, ∃ W, ∀ j, (∀ i, f i j ≤ m) → |ω j| ≤ W) {u : κ → ℝ} {C : ℝ}
    (hu : ∀ k, |u k| ≤ C) (huω : ∀ k, u k ≤ ω k) {e₀ : ℝ} {x : ℓ²(κ, ℂ)}
    (hx : x ∈ cutoffSpace fun k ↦ ω k ≤ e₀) {k : ℕ}
    (hxf : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ k) (t : ℝ) :
    (⟪U t x, diagonalL2 (fun k ↦ (u k : ℂ)) (U t x)⟫_ℂ).re ≤
      (e₀ + 2 * ∑ a, c a) * ‖x‖ ^ 2 := by
  classical
  let _ := Fintype.ofFinite ι
  set χ := ∑ a, c a with hχ
  have hχ0 : 0 ≤ χ := h.sum_nonneg Finset.univ
  have hu' : ∀ k, ‖(u k : ℂ)‖ ≤ C := fun k ↦ by rw [Complex.norm_real]; exact hu k
  let P : ℕ → κ → Prop := fun m j ↦ ∀ i, f i j ≤ k + m
  choose Ut hUt _ using fun m ↦ (h.cutoff (P m)).existsUnique_isGeneratedBy
  have hxP : ∀ m, x ∈ cutoffSpace (P m) := fun m ↦ by
    rw [← iInf_cutoffSpace fun i j ↦ f i j ≤ k + m, Submodule.mem_iInf]
    exact fun i ↦ monotone_cutoffSpace (f i) (Nat.le_add_right k m) (hxf i)
  -- the bound for the truncated theories
  have h2 : ∀ m, (⟪Ut m t x, diagonalL2 (fun k ↦ (u k : ℂ)) (Ut m t x)⟫_ℂ).re ≤
      (e₀ + 2 * χ) * ‖x‖ ^ 2 := fun m ↦ by
    obtain ⟨W, hW⟩ := hω (k + m)
    have hW' : ∀ j, P m j → |ω j| ≤ max W 0 := fun j hj ↦ (hW j hj).trans (le_max_left _ _)
    have h3 := re_inner_le_of_bounded (h.window (P m)) (le_max_right W 0)
      (fun q ↦ hW' q q.property) (h.isSelfAdjoint_window (P m) (le_max_right W 0) hW')
      (fun q ↦ hu q) (fun q ↦ huω q) (x := windowMap (P m) x) (e₀ := e₀)
      (fun q hq ↦ by rw [pullbackL2_apply]; exact hx q hq) t
    have h4 := (hUt m).mem_cutoffSpace_of_window h (hxP m) t
    rw [← (hUt m).pullback_eq_of_window h (le_max_right W 0) hW' (hxP m), norm_windowMap (hxP m)]
      at h3
    refine le_of_eq_of_le ?_ h3
    refine (hasSum_re_inner_diagonalL2 hu (Ut m t x)).unique ?_
    refine (Subtype.val_injective.hasSum_iff fun j hj ↦ ?_).mp
      (hasSum_re_inner_diagonalL2 (fun q : {j // P m j} ↦ hu q) (windowMap (P m) (Ut m t x)))
    have h5 : (Ut m t x) j = 0 := h4 j fun hj' ↦ hj ⟨⟨j, hj'⟩, rfl⟩
    simp [h5]
  -- the convergence of the truncated evolutions
  have h3 : Tendsto (fun m ↦ Ut m t x) atTop (𝓝 (U t x)) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have hη' : 0 < η / (2 * (‖x‖ + 1)) := by positivity
    obtain ⟨m₀, hm₀⟩ := exists_nat_ge (max (Real.exp 2 * (χ * |t|))
      (Real.log (2 * Fintype.card ι / (η / (2 * (‖x‖ + 1))))))
    refine ⟨m₀, fun m hm ↦ ?_⟩
    have h4 : (m₀ : ℝ) ≤ m := by exact_mod_cast hm
    have h5 := truncationError_le (N := Fintype.card ι) hχ0 hη' (m := m) (t := t)
      (by linarith [(le_max_left _ _).trans hm₀]) (by linarith [(le_max_right _ _).trans hm₀])
    have h6 := hU.truncation h hf hχ0 (fun _ ↦ le_rfl) (k := k) (m := m) (hUt m) hxf t
    change _ ≤ truncationError (Fintype.card ι) χ m t * _ at h6
    rw [dist_comm, dist_eq_norm]
    calc _ ≤ η / (2 * (‖x‖ + 1)) * ‖x‖ := h6.trans (by gcongr)
      _ ≤ η / (2 * (‖x‖ + 1)) * (‖x‖ + 1) := by gcongr; linarith
      _ = η / 2 := by field_simp
      _ < η := half_lt_self hη
  exact le_of_tendsto' ((Complex.continuous_re.tendsto _).comp
    (h3.inner (((diagonalL2 fun k ↦ (u k : ℂ)).continuous.tendsto _).comp h3))) h2

/-- **Configurations of large energy have small weight at all times.** In the setting of
`ManyBody.IsGeneratedBy.re_inner_diagonalL2_le` let `p i` be finitely many properties of the
configurations, and let `Δ n - e₁ ≤ ω` where `n` is the number of the properties that are violated.
Then `Δ ∑_i ‖(1 - P_i) U(t) x‖² ≤ (e₀ + e₁ + 2 ∑_a c_a) ‖x‖²` for all times `t`. -/
theorem IsGeneratedBy.mul_sum_norm_sq_sub_starProjection_le (hU : IsGeneratedBy b U H)
    (h : IsDiagonalAddTerms b H ω T c) {ι : Type*} [Finite ι] {f : ι → κ → ℕ}
    (hf : ∀ i, IsHeight b T (f i) Finset.univ)
    (hω : ∀ m, ∃ W, ∀ j, (∀ i, f i j ≤ m) → |ω j| ≤ W) {ν : Type*} [Fintype ν]
    {p : ν → κ → Prop} [∀ i, DecidablePred (p i)] {e₀ e₁ Δ : ℝ}
    (hp : ∀ k, Δ * Finset.card {i | ¬p i k} - e₁ ≤ ω k) {x : ℓ²(κ, ℂ)}
    (hx : x ∈ cutoffSpace fun k ↦ ω k ≤ e₀) {k : ℕ}
    (hxf : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ k) (t : ℝ) :
    Δ * ∑ i, ‖U t x - (cutoffSpace (p i)).starProjection (U t x)‖ ^ 2 ≤
      (e₀ + e₁ + 2 * ∑ a, c a) * ‖x‖ ^ 2 := by
  have hu : ∀ k, |Δ * (Finset.card {i | ¬p i k} : ℝ) - e₁| ≤ |Δ| * Fintype.card ν + |e₁| :=
    fun k ↦ by
      refine (abs_sub _ _).trans (add_le_add_left ?_ _)
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_univ _) (abs_nonneg _)
  have h1 := hU.re_inner_diagonalL2_le h hf hω hu hp hx hxf t
  have h2 := (((hasSum_sum fun i (_ : i ∈ Finset.univ) ↦
    hasSum_norm_sq_diagonalL2 (p i) (U t x)).mul_left Δ).sub
    ((hasSum_norm_sq (U t x)).mul_left e₁)).unique
    ((hasSum_re_inner_diagonalL2 hu (U t x)).congr_fun fun k ↦ by
      rw [← Finset.sum_mul, sub_mul, mul_assoc, Finset.card_filter]
      push_cast
      simp only [ite_not])
  rw [← h2, (U t).norm_map] at h1
  simp only [sub_starProjection_cutoffSpace]
  linarith

end ManyBody

end
