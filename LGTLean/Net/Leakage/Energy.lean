/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.LinearTruncation
import LGTLean.Net.QuadraticForm

/-!
# Leakage and truncation from the conservation of the energy

Let `H` be symmetric on the finite combinations of a basis of configurations, with a self-adjoint
closure, let `U(t) = e^{-itH}`, and let `H ≥ F - C` as forms on the finite combinations, with a
function `F ≥ 0` of the configurations. Since the energy is conserved, this holds in the state
`U(t) x` for all times:
```
Σ_k F_k |(U(t) x)_k|² ≤ B ,   B = ⟨x, H x⟩ + C ‖x‖² ,
```
for every state `x` in the domain of `H` (`ManyBody.IsGeneratedBy.sum_mul_norm_sq_le`). There is
no condition on the matrix elements of `H`: they may grow with any power of `F`.

*The leakage.* The weight of `U(t) x` on the configurations with `F ≥ Λ` is at most `B / Λ`, for
**all** times. If there are several conditions and `F ≥ Λ m` for a configuration that violates `m`
of them, then the sum of the weights over all conditions is at most `B / Λ`
(`ManyBody.IsGeneratedBy.leakage_of_form`). For a condition at every vertex of a lattice, `B` is
of the order of the volume, so that the *mean* leakage per vertex is bounded without the volume. If
`‖F y‖ ≤ a ‖H y‖ + c ‖y‖`, then the sum of the weights is at most `(a ‖H x‖ + c ‖x‖)² / Λ²`
(`ManyBody.IsGeneratedBy.leakage_of_norm`).

*The truncation.* The evolution `U'` with the truncated Hamiltonian `p H p` satisfies the same bound
(`ManyBody.IsGeneratedBy.sum_mul_norm_sq_cutoff_le`), and
`‖U(t) x - U'(t) x‖² = 2 Re i ∫₀ᵗ ⟨U'(s) x, p H (1 - p) U(s) x⟩ ds`
(`ManyBody.IsGeneratedBy.norm_sq_sub_cutoff_eq`). Only configurations at the boundary of `p`
contribute. Let the sums of the off-diagonal matrix elements be at most `c F`. For the cutoffs
`g ≤ n`, where `H` changes the function `g` at most by `d`, the state `U(s) x` contributes at a
configuration for at most `d` values of `n`, so that the mean over `N` successive cutoffs gives
```
‖U(t) x - V_n(t) x‖ ≤ ε   for some n in [L, L + N) ,   if N ≥ 4 d (c B t)² / ε⁴
```
(`ManyBody.IsGeneratedBy.exists_cutoff_norm_sub_le`,
`ManyBody.IsGeneratedBy.sum_norm_sq_sub_cutoff_le`). The theorem does not say which cutoff in the
interval is good; by the bound for the mean all but a small part of them are, for a larger `N`.

*Comparison with the bounds from rates* (`LGTLean/Net/Leakage/LinearTruncation.lean`). For matrix
elements that grow linearly with a function of the configuration these need no bound from below, and
their cutoff `~ e^{γ |t|} (ℓ + log (|V| / ε))` is logarithmic in `1/ε` and in the volume, but
exponential in the time. Here the cutoff is polynomial in all three, and the leakage does not
depend on the time at all. So the energy is better for long times, and the rate for small `ε` and
large lattices. The exponential growth is not an artefact: for `H = a† b† + b a`, which is not
bounded from below, the leakage does grow like this (`ManyBody.le_cutoff_of_pairVacuum`). For
matrix elements that grow faster than `F` the bound for the leakage still holds, but this file has
no rate for the error of the truncation.

For a Hamiltonian that is a multiplication plus finitely many bounded terms see
`LGTLean/Net/Leakage/EnergyBound.lean`. This file mentions no gauge theory and belongs in QICLean.
The statements are not taken from a source.
-/

open Filter Topology LGT MeasureTheory
open scoped lp InnerProductSpace

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {H : Module.End ℂ M} {U U' : UnitaryFlow ℓ²(κ, ℂ)} {F : κ → ℝ} {C : ℝ} {x w : ℓ²(κ, ℂ)}

theorem continuous_apply_ell2 (k : κ) : Continuous fun x : ℓ²(κ, ℂ) ↦ x k :=
  (lp.evalCLM ℂ (fun _ : κ ↦ ℂ) 2 k).continuous

/-! ### The leakage -/

/-- The orbit of a state in the domain of the closure of `H` stays there. -/
theorem IsGeneratedBy.apply_mem_graph (hU : IsGeneratedBy b U H)
    (hH : IsSelfAdjoint (operatorOn (toL2 b) H).closure)
    (hx : (x, w) ∈ (operatorOn (toL2 b) H).closure.graph) (t : ℝ) :
    (U t x, U t w) ∈ (operatorOn (toL2 b) H).closure.graph := by
  have h1 := U.apply_mem_generatorGraph
    ((mem_generatorGraph_iff_operatorOn (denseRange_toL2 b) hH hU x w).mpr hx) t
  rw [(U t).map_smul] at h1
  exact (mem_generatorGraph_iff_operatorOn (denseRange_toL2 b) hH hU _ _).mp h1

/-- **The bound for the energy on the domain of the closure**: if `H ≥ F - C` as forms on the finite
combinations, `F ≥ 0`, then `∑_k F_k |x_k|² ≤ ⟨x, H x⟩ + C ‖x‖²` for every `x` in the domain. -/
theorem sum_mul_norm_sq_le_of_mem_graph
    (hsymm : ∀ y z, ⟪toL2 b (H y), toL2 b z⟫_ℂ = ⟪toL2 b y, toL2 b (H z)⟫_ℂ) (hF : ∀ k, 0 ≤ F k)
    (hform : ∀ y, formValue b (diagonalEnd b fun k ↦ (F k : ℂ)) y ≤
      formValue b H y + C * ‖toL2 b y‖ ^ 2)
    (hx : (x, w) ∈ (operatorOn (toL2 b) H).closure.graph) (s : Finset κ) :
    ∑ k ∈ s, F k * ‖x k‖ ^ 2 ≤ (⟪x, w⟫_ℂ).re + C * ‖x‖ ^ 2 := by
  classical
  refine forall_mem_graph_closure_operatorOn (denseRange_toL2 b) hsymm
    (S := {q | ∑ k ∈ s, F k * ‖q.1 k‖ ^ 2 ≤ (⟪q.1, q.2⟫_ℂ).re + C * ‖q.1‖ ^ 2})
    (isClosed_le (continuous_finsetSum _ fun k _ ↦ ((continuous_apply_ell2 k).comp
      continuous_fst).norm.pow 2 |>.const_mul _) (by fun_prop)) (fun y ↦ ?_) hx
  refine le_trans ?_ (hform y)
  rw [formValue_diagonalEnd]
  simp only [toL2_apply]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left
    (s₂ := (b.repr y).support)) fun k _ _ ↦ mul_nonneg (hF k) (sq_nonneg _)).trans_eq ?_
  refine (Finset.sum_subset Finset.subset_union_right fun k _ hk ↦ ?_).symm
  rw [Finsupp.notMem_support_iff.mp hk, norm_zero, zero_pow two_ne_zero, mul_zero]

section Leakage

variable (hU : IsGeneratedBy b U H) (hH : IsSelfAdjoint (operatorOn (toL2 b) H).closure)
  (hx : (x, w) ∈ (operatorOn (toL2 b) H).closure.graph)
include hU hH hx

/-- **The conservation of the energy bounds `F` at all times.** Let the closure of `H` be
self-adjoint, let `U` be generated by `H`, and let `H ≥ F - C` as forms on the finite combinations,
with a function `F ≥ 0` of the configurations. Then
`∑_k F_k |(U(t) x)_k|² ≤ ⟨x, H x⟩ + C ‖x‖²` for every state `x` in the domain, every time `t` and
every finite set of configurations, and so for the sum over all of them. -/
theorem IsGeneratedBy.sum_mul_norm_sq_le (hF : ∀ k, 0 ≤ F k)
    (hform : ∀ y, formValue b (diagonalEnd b fun k ↦ (F k : ℂ)) y ≤
      formValue b H y + C * ‖toL2 b y‖ ^ 2) (t : ℝ) (s : Finset κ) :
    ∑ k ∈ s, F k * ‖U t x k‖ ^ 2 ≤ (⟪x, w⟫_ℂ).re + C * ‖x‖ ^ 2 := by
  have h1 := sum_mul_norm_sq_le_of_mem_graph (inner_symm_of_mem_generatorGraph hU) hF hform
    (hU.apply_mem_graph hH hx t) s
  rwa [(U t).inner_map_map, (U t).norm_map] at h1

omit hU hH hx in
/-- The sum of the weights outside several conditions. -/
private theorem mul_sum_norm_sq_sub_le {ι : Type*} [Fintype ι] {P : ι → κ → Prop}
    [∀ i, DecidablePred (P i)] {Λ B : ℝ} {G : κ → ℝ}
    (hP : ∀ k, Λ * (Finset.card {i | ¬P i k} : ℝ) ≤ G k) {y : ℓ²(κ, ℂ)}
    (hy : ∀ s : Finset κ, ∑ k ∈ s, G k * ‖y k‖ ^ 2 ≤ B) :
    Λ * ∑ i, ‖y - (cutoffSpace (P i)).starProjection y‖ ^ 2 ≤ B := by
  refine le_of_tendsto' ((hasSum_sum fun i (_ : i ∈ Finset.univ) ↦
    LGT.FluxTail.hasSum_norm_sq (y - (cutoffSpace (P i)).starProjection y)).mul_left Λ) fun s ↦
      (Finset.sum_le_sum fun k _ ↦ ?_).trans (hy s)
  have h1 : ∑ i, ‖(y - (cutoffSpace (P i)).starProjection y) k‖ ^ 2 =
      (Finset.card {i | ¬P i k} : ℝ) * ‖y k‖ ^ 2 := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lp.coeFn_sub, Pi.sub_apply, starProjection_cutoffSpace_apply]
    by_cases hk : P i k <;> simp [hk]
  rw [h1, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hP k) (sq_nonneg _)

/-- **The leakage at all times from the energy.** Let `H ≥ F - C` as forms, `F ≥ 0`, and let
`F_k ≥ Λ m` for every configuration `k` that violates `m` of finitely many conditions `P_i`. Then
`Λ ∑_i ‖(1 - P_i) U(t) x‖² ≤ ⟨x, H x⟩ + C ‖x‖²` for every state `x` in the domain and every
time `t`. -/
theorem IsGeneratedBy.leakage_of_form (hF : ∀ k, 0 ≤ F k)
    (hform : ∀ y, formValue b (diagonalEnd b fun k ↦ (F k : ℂ)) y ≤
      formValue b H y + C * ‖toL2 b y‖ ^ 2) {ι : Type*} [Fintype ι] {P : ι → κ → Prop}
    [∀ i, DecidablePred (P i)] {Λ : ℝ}
    (hP : ∀ k, Λ * (Finset.card {i | ¬P i k} : ℝ) ≤ F k) (t : ℝ) :
    Λ * ∑ i, ‖U t x - (cutoffSpace (P i)).starProjection (U t x)‖ ^ 2 ≤
      (⟪x, w⟫_ℂ).re + C * ‖x‖ ^ 2 :=
  mul_sum_norm_sq_sub_le hP (hU.sum_mul_norm_sq_le hH hx hF hform t)

/-- **The leakage at all times from a relative bound.** Let `‖F y‖ ≤ a ‖H y‖ + c ‖y‖` on the finite
combinations, and let `F_k ≥ Λ m ≥ 0` for every configuration `k` that violates `m` of finitely many
conditions `P_i`. Then `Λ² ∑_i ‖(1 - P_i) U(t) x‖² ≤ (a ‖H x‖ + c ‖x‖)²` for every state `x` in
the domain and every time `t`. -/
theorem IsGeneratedBy.leakage_of_norm {a c : ℝ}
    (hnorm : ∀ y, ‖toL2 b (diagonalEnd b (fun k ↦ (F k : ℂ)) y)‖ ≤
      a * ‖toL2 b (H y)‖ + c * ‖toL2 b y‖) {ι : Type*} [Fintype ι] {P : ι → κ → Prop}
    [∀ i, DecidablePred (P i)] {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hP : ∀ k, Λ * (Finset.card {i | ¬P i k} : ℝ) ≤ F k) (t : ℝ) :
    Λ ^ 2 * ∑ i, ‖U t x - (cutoffSpace (P i)).starProjection (U t x)‖ ^ 2 ≤
      (a * ‖w‖ + c * ‖x‖) ^ 2 := by
  classical
  refine mul_sum_norm_sq_sub_le (G := fun k ↦ F k ^ 2) (fun k ↦ ?_) fun s ↦ ?_
  · have h1 : ∀ m : ℕ, (m : ℝ) ≤ (m : ℝ) ^ 2 := fun m ↦ by
      exact_mod_cast Nat.le_self_pow two_ne_zero m
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (hP k) 2)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (h1 _) (sq_nonneg Λ)
  · have h1 := forall_mem_graph_closure_operatorOn (denseRange_toL2 b)
      (inner_symm_of_mem_generatorGraph hU)
      (S := {q | ∑ k ∈ s, F k ^ 2 * ‖q.1 k‖ ^ 2 ≤ (a * ‖q.2‖ + c * ‖q.1‖) ^ 2})
      (isClosed_le (continuous_finsetSum _ fun k _ ↦ ((continuous_apply_ell2 k).comp
        continuous_fst).norm.pow 2 |>.const_mul _) (by fun_prop)) (fun y ↦ ?_)
      (hU.apply_mem_graph hH hx t)
    · simpa only [Set.mem_ofPred_eq, (U t).norm_map] using h1
    · refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) (hnorm y) 2)
      refine le_trans (le_of_eq ?_) (sum_le_hasSum s (fun k _ ↦ sq_nonneg _)
        (LGT.FluxTail.hasSum_norm_sq (toL2 b (diagonalEnd b (fun k ↦ (F k : ℂ)) y))))
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [toL2_apply, toL2_apply, repr_diagonalEnd, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs]

end Leakage

/-! ### A bound for a form with few matrix elements -/

/-- **The form of a bounded operator between states with bounded weights**: if the absolute values
of the matrix elements of `T` have sums of at most `A_k` in the row `k` and `D_j` in the column `j`,
then `|⟨y, T z⟩|² ≤ (∑_k A_k |y_k|²) (∑_j D_j |z_j|²)`. -/
theorem norm_inner_extendL2_le {T : Module.End ℂ M} {R : ℝ} (hT : IsL2Bounded b T R)
    {A D : κ → ℝ} (hrow : ∀ k (s : Finset κ), ∑ j ∈ s, ‖b.repr (T (b j)) k‖ ≤ A k)
    (hcol : ∀ j (s : Finset κ), ∑ k ∈ s, ‖b.repr (T (b j)) k‖ ≤ D j) {y z : ℓ²(κ, ℂ)} {Y Z : ℝ}
    (hY : ∀ s : Finset κ, ∑ k ∈ s, A k * ‖y k‖ ^ 2 ≤ Y)
    (hZ : ∀ s : Finset κ, ∑ j ∈ s, D j * ‖z j‖ ^ 2 ≤ Z) :
    ‖⟪y, extendL2 b T z⟫_ℂ‖ ≤ √Y * √Z := by
  have h1 := (hasSum_smul_toL2_basis (b := b) y).inner
    ((hasSum_smul_toL2_basis (b := b) z).mapL (extendL2 b T)) (𝕜 := ℂ)
  refine le_of_tendsto' h1.norm fun s ↦ ?_
  have h2 : ⟪∑ k ∈ s, y k • toL2 b (b k), ∑ j ∈ s, extendL2 b T (z j • toL2 b (b j))⟫_ℂ =
      ∑ q ∈ s ×ˢ s, star (y q.1) * z q.2 * b.repr (T (b q.2)) q.1 := by
    rw [sum_inner, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, inner_smul_left, inner_smul_right, extendL2_toL2 hT, inner_toL2_basis,
      toL2_apply, mul_assoc]
    rfl
  rw [h2]
  have h3 : ∀ q : κ × κ, ‖star (y q.1) * z q.2 * b.repr (T (b q.2)) q.1‖ =
      √‖b.repr (T (b q.2)) q.1‖ * ‖y q.1‖ * (√‖b.repr (T (b q.2)) q.1‖ * ‖z q.2‖) := fun q ↦ by
    rw [norm_mul, norm_mul, norm_star]
    nth_rewrite 1 [← Real.mul_self_sqrt (norm_nonneg (b.repr (T (b q.2)) q.1))]
    ring
  refine (norm_sum_le _ _).trans ?_
  simp only [h3]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul (Real.sqrt_le_sqrt ?_)
    (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · simp only [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    rw [Finset.sum_product]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (hY s)
    refine (Finset.sum_mul s (fun j ↦ ‖b.repr (T (b j)) k‖) (‖y k‖ ^ 2)).symm.trans_le ?_
    exact mul_le_mul_of_nonneg_right (hrow k s) (sq_nonneg _)
  · simp only [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    rw [Finset.sum_product_right]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (hZ s)
    refine (Finset.sum_mul s (fun i ↦ ‖b.repr (T (b k)) i‖) (‖z k‖ ^ 2)).symm.trans_le ?_
    exact mul_le_mul_of_nonneg_right (hcol k s) (sq_nonneg _)

/-! ### The truncated evolution -/

section Cutoff

variable {p : κ → Prop} [DecidablePred p] (hU : IsGeneratedBy b U H)
  (hH : IsSelfAdjoint (operatorOn (toL2 b) H).closure)
  (hU' : IsGeneratedBy b U' (cutoffEnd b p * H * cutoffEnd b p))
  (hH' : IsSelfAdjoint (operatorOn (toL2 b) (cutoffEnd b p * H * cutoffEnd b p)).closure) {R : ℝ}
  (hR : IsL2Bounded b (cutoffEnd b p * H * cutoffEnd b fun k ↦ ¬p k) R)

theorem cutoffEnd_mul_self (p : κ → Prop) [DecidablePred p] :
    cutoffEnd b p * cutoffEnd b p = cutoffEnd b p := b.ext fun k ↦ by
  rw [mul_apply_eq_comp, cutoffEnd_basis]
  split_ifs with hk
  · rw [cutoffEnd_basis, ite_eq_left hk]
  · rw [map_zero]

include hU' hH' in
/-- The truncated evolution preserves the states supported on `p`. -/
theorem IsGeneratedBy.preserves_cutoffSpace_cutoff : U'.Preserves (cutoffSpace p) := by
  refine hU'.preserves_cutoffSpace hH' ?_
  change _ * _ = _ * _
  rw [← mul_assoc, ← mul_assoc, cutoffEnd_mul_self, mul_assoc (cutoffEnd b p * H),
    cutoffEnd_mul_self]

include hR in
/-- The steps from the complement of `p` do not see the states supported on `p`. -/
theorem extendL2_cross_eq_zero (hxp : x ∈ cutoffSpace p) :
    extendL2 b (cutoffEnd b p * H * cutoffEnd b fun k ↦ ¬p k) x = 0 := by
  have h1 : ∀ y : ℓ²(κ, ℂ), extendL2 b (cutoffEnd b p * H * cutoffEnd b fun k ↦ ¬p k)
      ((cutoffSpace p).starProjection y) = 0 := fun y ↦ by
    refine (denseRange_toL2 b).induction_on y (isClosed_eq (by fun_prop) continuous_const)
      fun y ↦ ?_
    have h2 : cutoffEnd b (fun k ↦ ¬p k) * cutoffEnd b p = 0 := b.ext fun k ↦ by
      rw [mul_apply_eq_comp, cutoffEnd_basis]
      split_ifs with hk <;> simp [cutoffEnd_basis, hk]
    rw [← toL2_cutoffEnd, extendL2_toL2 hR, ← mul_apply_eq_comp, mul_assoc, h2, mul_zero,
      LinearMap.zero_apply, map_zero]
  rw [← h1 x, Submodule.starProjection_eq_self_iff.mpr hxp]

include hU hH hU' hH' hR in
/-- **The error of the truncated evolution as an integral over the boundary of the cutoff**:
`‖U(t) x - U'(t) x‖² = 2 Re i ∫₀ᵗ ⟨U'(s) x, p H (1 - p) U(s) x⟩ ds` for every state `x` supported
on `p`. -/
theorem IsGeneratedBy.norm_sq_sub_cutoff_eq (hxp : x ∈ cutoffSpace p) (t : ℝ) :
    ‖U t x - U' t x‖ ^ 2 = 2 * (Complex.I * ∫ s in 0..t, ⟪U' s x,
      extendL2 b (cutoffEnd b p * H * cutoffEnd b fun k ↦ ¬p k) (U s x)⟫_ℂ).re := by
  set W := extendL2 b (cutoffEnd b p * H * cutoffEnd b fun k ↦ ¬p k) with hW
  have hpr := hU'.preserves_cutoffSpace_cutoff hH' t x hxp
  have h1 := UnitaryFlow.apply_sub_apply_eq_integral (hU.cutoff_mem_generatorGraph hH hU' hR) t x
  rw [Submodule.starProjection_eq_self_iff.mpr hxp, ← hW] at h1
  have hc : Continuous fun s ↦ U' (t - s) (-Complex.I • W (U s x)) :=
    U'.continuous_comp (continuous_const.sub continuous_id)
      (Continuous.const_smul (W.continuous.comp (U.continuous x)) (-Complex.I))
  have h2 : ⟪U' t x, U t x - U' t x⟫_ℂ = -Complex.I * ∫ s in 0..t, ⟪U' s x, W (U s x)⟫_ℂ := by
    have h3 : ⟪U' t x, U t x - U' t x⟫_ℂ =
        ⟪U' t x, (cutoffSpace p).starProjection (U t x) - U' t x⟫_ℂ := by
      rw [inner_sub_right, inner_sub_right]
      congr 1
      nth_rewrite 1 [← Submodule.starProjection_eq_self_iff.mpr hpr]
      exact Submodule.inner_starProjection_left_eq_right _ _ _
    rw [h3, h1]
    have h4 := (innerSL ℂ (U' t x)).intervalIntegral_comp_comm (hc.intervalIntegrable 0 t)
      (μ := volume)
    simp only [innerSL_apply_apply] at h4
    refine h4.symm.trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have h5 : U' t x = U' (t - s) (U' s x) := by rw [← U'.map_add, sub_add_cancel]
    rw [h5, (U' (t - s)).inner_map_map, inner_smul_right]
  have h3 := norm_sub_sq (𝕜 := ℂ) (U t x) (U' t x)
  have h4 : RCLike.re ⟪U t x, U' t x⟫_ℂ = ‖x‖ ^ 2 + (⟪U' t x, U t x - U' t x⟫_ℂ).re := by
    have h5 : (⟪U' t x, U' t x⟫_ℂ).re = ‖U' t x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [inner_sub_right, Complex.sub_re, h5, (U' t).norm_map, inner_re_symm]
    change (⟪U' t x, U t x⟫_ℂ).re = _
    ring
  rw [h3, h4, (U t).norm_map, (U' t).norm_map, h2, neg_mul, Complex.neg_re]
  ring

include hU hH hU' hH' hR in
/-- **The bound for the energy of the truncated evolution**: if `H ≥ F - C` as forms, `F ≥ 0` and
`C ≥ 0`, then `∑_k F_k |(U'(t) x)_k|² ≤ ⟨x, H x⟩ + C ‖x‖²` also for the evolution `U'` generated by
`p H p`, for every state `x` supported on `p` in the domain of the closure of `H`. -/
theorem IsGeneratedBy.sum_mul_norm_sq_cutoff_le (hF : ∀ k, 0 ≤ F k) (hC : 0 ≤ C)
    (hform : ∀ y, formValue b (diagonalEnd b fun k ↦ (F k : ℂ)) y ≤
      formValue b H y + C * ‖toL2 b y‖ ^ 2)
    (hx : (x, w) ∈ (operatorOn (toL2 b) H).closure.graph) (hxp : x ∈ cutoffSpace p) (t : ℝ)
    (s : Finset κ) : ∑ k ∈ s, F k * ‖U' t x k‖ ^ 2 ≤ (⟪x, w⟫_ℂ).re + C * ‖x‖ ^ 2 := by
  classical
  -- the initial state is in the domain of `p H p`
  have h1 := hU.cutoff_mem_generatorGraph hH hU' hR _
    ((mem_generatorGraph_iff_operatorOn (denseRange_toL2 b) hH hU x w).mpr hx)
  simp only [extendL2_cross_eq_zero hR hxp, smul_zero, add_zero, map_smul,
    Submodule.starProjection_eq_self_iff.mpr hxp] at h1
  have h2 := (mem_generatorGraph_iff_operatorOn (denseRange_toL2 b) hH' hU' _ _).mp h1
  -- the form of `p H p`
  have h3 : ∀ y, formValue b (cutoffEnd b p * H * cutoffEnd b p) y =
      formValue b H (cutoffEnd b p y) := fun y ↦ by
    rw [formValue, formValue, mul_apply_eq_comp, mul_apply_eq_comp, toL2_cutoffEnd,
      ← Submodule.inner_starProjection_left_eq_right, ← toL2_cutoffEnd]
  have h4 := hU'.sum_mul_norm_sq_le hH' h2 (F := fun k ↦ if p k then F k else 0) (C := C)
    (fun k ↦ by split_ifs; exacts [hF k, le_rfl]) (fun y ↦ ?_) t s
  · have h5 : ⟪x, (cutoffSpace p).starProjection w⟫_ℂ = ⟪x, w⟫_ℂ := by
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr hxp]
    rw [h5] at h4
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)) h4
    split_ifs with hk
    · rfl
    · rw [hU'.preserves_cutoffSpace_cutoff hH' t x hxp k hk, norm_zero, zero_pow two_ne_zero,
        mul_zero, mul_zero]
  · rw [h3]
    have h5 : formValue b (diagonalEnd b fun k ↦ ((if p k then F k else 0 : ℝ) : ℂ)) y =
        formValue b (diagonalEnd b fun k ↦ (F k : ℂ)) (cutoffEnd b p y) := by
      rw [formValue, formValue, toL2_cutoffEnd, Submodule.inner_starProjection_left_eq_right,
        ← toL2_cutoffEnd, ← mul_apply_eq_comp, ← mul_apply_eq_comp]
      congr 4
      refine b.ext fun k ↦ ?_
      rw [diagonalEnd_basis, mul_apply_eq_comp, mul_apply_eq_comp, cutoffEnd_basis]
      by_cases hk : p k
      · rw [ite_eq_left hk, ite_eq_left hk, diagonalEnd_basis, map_smul, cutoffEnd_basis,
          ite_eq_left hk]
      · rw [ite_eq_right hk, ite_eq_right hk, map_zero, map_zero, Complex.ofReal_zero, zero_smul]
    rw [h5]
    refine (hform _).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hC) _)
    rw [toL2_cutoffEnd]
    exact pow_le_pow_left₀ (norm_nonneg _) ((cutoffSpace p).norm_starProjection_apply_le _) 2

end Cutoff

/-! ### The mean over the cutoffs -/

section Mean

variable {g : κ → ℕ} {d : ℕ} {c : ℝ} {V : ℕ → UnitaryFlow ℓ²(κ, ℂ)}
  (hU : IsGeneratedBy b U H) (hH : IsSelfAdjoint (operatorOn (toL2 b) H).closure)
  (hV : ∀ n, IsGeneratedBy b (V n)
    (cutoffEnd b (fun k ↦ g k ≤ n) * H * cutoffEnd b fun k ↦ g k ≤ n))
  (hVs : ∀ n, IsSelfAdjoint (operatorOn (toL2 b)
    (cutoffEnd b (fun k ↦ g k ≤ n) * H * cutoffEnd b fun k ↦ g k ≤ n)).closure)
  (hR : ∀ n, ∃ R, IsL2Bounded b
    (cutoffEnd b (fun k ↦ g k ≤ n) * H * cutoffEnd b fun k ↦ ¬g k ≤ n) R)
  (hF : ∀ k, 0 ≤ F k) (hC : 0 ≤ C)
  (hform : ∀ y, formValue b (diagonalEnd b fun k ↦ (F k : ℂ)) y ≤
    formValue b H y + C * ‖toL2 b y‖ ^ 2)
  (hc : 0 ≤ c) (hsum : ∀ j (s : Finset κ), j ∉ s → ∑ k ∈ s, ‖b.repr (H (b j)) k‖ ≤ c * F j)
  (hg : ∀ j k, b.repr (H (b j)) k ≠ 0 → g j ≤ g k + d)
  (hx : (x, w) ∈ (operatorOn (toL2 b) H).closure.graph) {L : ℕ}
  (hxL : x ∈ cutoffSpace fun k ↦ g k ≤ L)
include hU hH hV hVs hR hF hC hform hc hsum hg hx hxL

/-- **The mean error over successive cutoffs.** Let the closure of `H` be self-adjoint, let
`H ≥ F - C` as forms with `F ≥ 0` and `C ≥ 0`, and let the absolute values of the off-diagonal
matrix elements of `H` have sums of at most `c F_j` in the column `j`. Let `V_n` be generated by
`p_n H p_n` for the cutoff `p_n = {g ≤ n}`, where `H` changes the function `g` at most by `d`. If
the state `x` is in the domain and supported on `g ≤ L`, then
`∑_{L ≤ n < L + N} ‖U(t) x - V_n(t) x‖² ≤ 2 c B |t| (d N)^(1/2)`, `B = ⟨x, H x⟩ + C ‖x‖²`. -/
theorem IsGeneratedBy.sum_norm_sq_sub_cutoff_le (N : ℕ) (t : ℝ) :
    ∑ n ∈ Finset.Ico L (L + N), ‖U t x - V n t x‖ ^ 2 ≤
      2 * (c * ((⟪x, w⟫_ℂ).re + C * ‖x‖ ^ 2) * √(d * N)) * |t| := by
  classical
  set B := (⟪x, w⟫_ℂ).re + C * ‖x‖ ^ 2 with hB
  have hE := hU.sum_mul_norm_sq_le hH hx hF hform
  have hB0 : 0 ≤ B := by simpa using hE 0 ∅
  have hsymm := basisInner_symm_of_isSelfAdjoint hH
  let W : ℕ → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := fun n ↦
    extendL2 b (cutoffEnd b (fun k ↦ g k ≤ n) * H * cutoffEnd b fun k ↦ ¬g k ≤ n)
  have hxn : ∀ n ∈ Finset.Ico L (L + N), x ∈ cutoffSpace fun k ↦ g k ≤ n := fun n hn k hk ↦
    hxL k fun h ↦ hk (h.trans (Finset.mem_Ico.mp hn).1)
  -- the weight of a state in the shell above the cutoff `n`
  let Z : ℕ → ℓ²(κ, ℂ) → ℝ := fun n z ↦
    ∑' j, if n < g j ∧ g j ≤ n + d then F j * ‖z j‖ ^ 2 else 0
  have hsummable : ∀ s, Summable fun j ↦ F j * ‖U s x j‖ ^ 2 := fun s ↦
    summable_of_sum_le (fun j ↦ mul_nonneg (hF j) (sq_nonneg _)) (hE s)
  have hZs : ∀ n s, Summable fun j ↦ if n < g j ∧ g j ≤ n + d then F j * ‖U s x j‖ ^ 2 else 0 :=
    fun n s ↦ (hsummable s).of_nonneg_of_le
      (fun j ↦ by split_ifs; exacts [mul_nonneg (hF j) (sq_nonneg _), le_rfl])
      fun j ↦ by split_ifs; exacts [le_rfl, mul_nonneg (hF j) (sq_nonneg _)]
  have hZ0 : ∀ n s, 0 ≤ Z n (U s x) := fun n s ↦ tsum_nonneg fun j ↦ by
    split_ifs; exacts [mul_nonneg (hF j) (sq_nonneg _), le_rfl]
  -- every configuration is in the shells of at most `d` cutoffs
  have hZ : ∀ s, ∑ n ∈ Finset.Ico L (L + N), Z n (U s x) ≤ d * B := fun s ↦ by
    have h1 := hasSum_sum fun n (_ : n ∈ Finset.Ico L (L + N)) ↦ (hZs n s).hasSum
    refine le_of_tendsto' h1 fun q ↦ ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hE s q) (Nat.cast_nonneg d))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hF j) (sq_nonneg _))
    have h2 : Finset.card {n ∈ Finset.Ico L (L + N) | n < g j ∧ g j ≤ n + d} ≤ d :=
      (Finset.card_le_card (t := Finset.Ico (g j - d) (g j)) fun n hn ↦ by
        simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
        omega).trans (by rw [Nat.card_Ico]; omega)
    exact_mod_cast h2
  -- the matrix elements of the steps into the cutoff
  have hrepr : ∀ n j k, b.repr ((cutoffEnd b (fun k ↦ g k ≤ n) * H *
      cutoffEnd b fun k ↦ ¬g k ≤ n) (b j)) k =
        if g k ≤ n ∧ ¬g j ≤ n then b.repr (H (b j)) k else 0 := fun n j k ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, repr_map_apply_of_basis b (cutoffEnd_basis _),
      cutoffEnd_basis]
    by_cases hj : g j ≤ n <;> by_cases hk : g k ≤ n <;> simp [hj, hk]
  have hnorm : ∀ j k, ‖b.repr (H (b j)) k‖ = ‖b.repr (H (b k)) j‖ := fun j k ↦
    norm_repr_comm hsymm k j
  have hsum' : ∀ n j (s : Finset κ), ∑ k ∈ s, ‖if g k ≤ n ∧ ¬g j ≤ n then b.repr (H (b j)) k
      else 0‖ ≤ c * F j := fun n j s ↦ by
    refine le_trans ?_ (hsum j (s.erase j) (Finset.notMem_erase j s))
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum (s := s.erase j) fun k _ ↦
      show ‖if g k ≤ n ∧ ¬g j ≤ n then b.repr (H (b j)) k else 0‖ ≤ ‖b.repr (H (b j)) k‖ by
        split_ifs <;> simp)
    refine (Finset.sum_erase s ?_).symm
    rw [ite_eq_right fun h ↦ h.2 h.1, norm_zero]
  -- the integrand for one cutoff
  have hone : ∀ n ∈ Finset.Ico L (L + N), ∀ s,
      ‖⟪V n s x, W n (U s x)⟫_ℂ‖ ≤ √(c * B) * √(c * Z n (U s x)) := fun n hn s ↦ by
    obtain ⟨R, hR'⟩ := hR n
    refine norm_inner_extendL2_le hR' (A := fun k ↦ c * F k)
      (D := fun j ↦ if n < g j ∧ g j ≤ n + d then c * F j else 0) (fun k s ↦ ?_) (fun j s ↦ ?_)
      (fun q ↦ ?_) fun q ↦ ?_
    · refine le_trans ?_ (hsum k (s.erase k) (Finset.notMem_erase k s))
      simp only [hrepr]
      refine le_trans (le_of_eq (Finset.sum_erase s ?_).symm) (Finset.sum_le_sum fun j _ ↦ ?_)
      · rw [ite_eq_right fun h ↦ h.2 h.1, norm_zero]
      · rw [hnorm k j]
        split_ifs <;> simp
    · simp only [hrepr]
      split_ifs with hj
      · exact hsum' n j s
      · refine le_of_eq (Finset.sum_eq_zero fun k _ ↦ ?_)
        rw [norm_eq_zero]
        by_contra h
        obtain ⟨⟨h1, h2⟩, h3⟩ := ite_ne_right_iff.mp h
        exact hj ⟨not_le.mp h2, (hg j k h3).trans (Nat.add_le_add_right h1 d)⟩
    · simp only [mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hU.sum_mul_norm_sq_cutoff_le hH (hV n) (hVs n) hR' hF hC
        hform hx (hxn n hn) s q) hc
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ((hZs n s).sum_le_tsum q
        fun j _ ↦ by split_ifs; exacts [mul_nonneg (hF j) (sq_nonneg _), le_rfl]) hc)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
  -- the integrand for the sum over the cutoffs
  have hall : ∀ s, ‖∑ n ∈ Finset.Ico L (L + N), ⟪V n s x, W n (U s x)⟫_ℂ‖ ≤
      c * B * √(d * N) := fun s ↦ by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn ↦ hone n hn s).trans ?_)
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.Ico L (L + N)) (fun _ ↦ √(c * B))
      fun n ↦ √(c * Z n (U s x))
    refine h1.trans ?_
    have h2 : ∑ n ∈ Finset.Ico L (L + N), √(c * Z n (U s x)) ^ 2 ≤ c * (d * B) := by
      rw [Finset.sum_congr rfl fun n _ ↦ Real.sq_sqrt (mul_nonneg hc (hZ0 n s)),
        ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hZ s) hc
    rw [Finset.sum_const, Nat.card_Ico, add_tsub_cancel_left, nsmul_eq_mul,
      Real.sq_sqrt (mul_nonneg hc hB0), ← Real.sqrt_mul (by positivity)]
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq ?_
    rw [show (N : ℝ) * (c * B) * (c * (d * B)) = (c * B) ^ 2 * (d * N) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hc hB0)]
  have hcont : ∀ n, Continuous fun s ↦ ⟪V n s x, W n (U s x)⟫_ℂ := fun n ↦
    ((V n).continuous x).inner ((W n).continuous.comp (U.continuous x))
  have h1 : ∑ n ∈ Finset.Ico L (L + N), ‖U t x - V n t x‖ ^ 2 = 2 * (Complex.I *
      ∫ s in 0..t, ∑ n ∈ Finset.Ico L (L + N), ⟪V n s x, W n (U s x)⟫_ℂ).re := by
    rw [intervalIntegral.integral_finsetSum fun n _ ↦ (hcont n).intervalIntegrable 0 t,
      Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨R, hR'⟩ := hR n
    exact hU.norm_sq_sub_cutoff_eq hH (hV n) (hVs n) hR' (hxn n hn) t
  rw [h1, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans ?_) two_pos.le
  rw [norm_mul, Complex.norm_I, one_mul]
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) fun s _ ↦ hall s
  rwa [sub_zero] at h2

/-- **A good cutoff in every interval.** In the setting of
`ManyBody.IsGeneratedBy.sum_norm_sq_sub_cutoff_le` let `N ≥ 1` and `N ε⁴ ≥ 4 d (c B t)²`,
`B = ⟨x, H x⟩ + C ‖x‖²`. Then `‖U(t) x - V_n(t) x‖ ≤ ε` for some `n` with `L ≤ n < L + N`. -/
theorem IsGeneratedBy.exists_cutoff_norm_sub_le {N : ℕ} (hN0 : 0 < N) {ε : ℝ} (hε : 0 < ε) {t : ℝ}
    (hN : 4 * d * (c * ((⟪x, w⟫_ℂ).re + C * ‖x‖ ^ 2) * t) ^ 2 ≤ ε ^ 4 * N) :
    ∃ n, L ≤ n ∧ n < L + N ∧ ‖U t x - V n t x‖ ≤ ε := by
  by_contra! h
  have h1 := hU.sum_norm_sq_sub_cutoff_le hH hV hVs hR hF hC hform hc hsum hg hx hxL N t
  set B := (⟪x, w⟫_ℂ).re + C * ‖x‖ ^ 2 with hB
  have hB0 : 0 ≤ B := by simpa using hU.sum_mul_norm_sq_le hH hx hF hform 0 ∅
  have h2 : (N : ℝ) * ε ^ 2 < ∑ n ∈ Finset.Ico L (L + N), ‖U t x - V n t x‖ ^ 2 := by
    have h3 := Finset.sum_lt_sum_of_nonempty (s := Finset.Ico L (L + N))
      (Finset.nonempty_Ico.mpr (Nat.lt_add_of_pos_right hN0)) fun n hn ↦
        pow_lt_pow_left₀ (h n (Finset.mem_Ico.mp hn).1 (Finset.mem_Ico.mp hn).2) hε.le two_ne_zero
    rwa [Finset.sum_const, Nat.card_Ico, add_tsub_cancel_left, nsmul_eq_mul] at h3
  have h3 : 2 * (c * B * √(d * N)) * |t| ≤ N * ε ^ 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h4 := mul_le_mul_of_nonneg_right hN (Nat.cast_nonneg (α := ℝ) N)
    have h5 : (2 * (c * B * √(d * N)) * |t|) ^ 2 = 4 * d * (c * B * t) ^ 2 * N := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs]
      ring
    rw [h5]
    exact h4.trans_eq (by ring)
  linarith

end Mean

end ManyBody

end
