/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Adjoint
import LGTLean.Net.EssentialSelfAdjoint
import LGTLean.Net.Leakage.DiagonalEnd
import LGTLean.Net.Leakage.Monomial

/-!
# Hermitian matrices with an unbounded diagonal are essentially self-adjoint

Let `b` be a basis, indexed by any set `κ`, of a complex vector space `M`, dense in `ℓ²(κ, ℂ)` by
the coefficients, and `H` a symmetric operator on `M`, that is, a Hermitian matrix with finitely
many entries in each column. The closure of `H` is self-adjoint under a condition on the
off-diagonal entries alone; the diagonal is arbitrary, in particular it need not be bounded from
below, and the off-diagonal entries need not be small compared to it.

* **A length function.** Let `ℓ : κ → ℝ` have finite level sets `{ℓ ≤ R}`, and let

  `Σ_j |H_jk| |ℓ_j - ℓ_k| ≤ c` for every `k`

  (`ManyBody.isSelfAdjoint_closure_of_length`).
* **Linear growth.** Let `K : κ → [1, ∞)` have finite level sets, let `|K_j - K_k| ≤ d` if
  `H_jk ≠ 0`, and `Σ_{j ≠ k} |H_jk| ≤ c K_k` (`ManyBody.isSelfAdjoint_closure_of_linear`). Then
  `ℓ = log K` is a length function. The versions for sums of operators that send basis vectors to
  multiples of basis vectors are `ManyBody.isSelfAdjoint_closure_of_monomials` and
  `ManyBody.isSelfAdjoint_closure_of_adjointPairs`.
* **Blocks.** Both hold for a matrix of operators between subspaces spanned by parts of the basis,
  with the norms of the blocks in place of `|H_jk|`
  (`ManyBody.isSelfAdjoint_closure_of_blockLength`,
  `ManyBody.isSelfAdjoint_closure_of_blockLinear`). The diagonal blocks are arbitrary.
* **Components.** If `H` does not connect parts of `κ`, the level sets have to be finite in each
  part only.

*Proof.* Let `χ_n` be `1` where `ℓ ≤ n`, `0` where `ℓ ≥ 2 n` and linear in `ℓ` between. The matrix
of the commutator of `H` and `χ_n` has the entries `H_jk (χ_n(k) - χ_n(j))`, so its norm is at most
`c / n` by the Schur test, and `LGTLean/Net/EssentialSelfAdjoint.lean` applies.

For a tridiagonal matrix with off-diagonal entries `a_n > 0`, the function
`ℓ(n) = Σ_{m < n} 1 / a_m` has the required bound with `c = 2`, and its level sets are finite if
`Σ 1 / a_n = ∞`.

For matrices that are bounded from below, `|ℓ_j - ℓ_k|²` can take the place of `|ℓ_j - ℓ_k|`, and a
quadratic growth is allowed: see `LGTLean/Net/SemiboundedSelfAdjoint.lean`. Without the bound from
below a quadratic growth is not sufficient: see `LGTLean/Net/JacobiCounterexample.lean`.

This file mentions no gauge theory and belongs in QICLean. The statements are not taken from a
source.

## Main definitions

* `ManyBody.blockPart` — the part of a vector in one block of the basis.
* `ManyBody.cutoffMap` — the product with a function of finite support, as a map from `ℓ²` to `M`.
-/

open Filter Topology LGT
open scoped lp InnerProductSpace

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

/-! ### Cutoffs that are functions of the configuration -/

section Cutoff

variable (b) in
/-- **The product with a function of finite support**, as a map from `ℓ²(κ, ℂ)` to the finite
combinations of the basis. -/
def cutoffMap (χ : κ → ℝ) (hχ : (Function.support χ).Finite) : ℓ²(κ, ℂ) →ₗ[ℂ] M where
  toFun ψ := ∑ k ∈ hχ.toFinset, ((χ k : ℂ) * ψ k) • b k
  map_add' φ ψ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [lp.coeFn_add, Pi.add_apply, mul_add, add_smul]
  map_smul' z ψ := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_smul, RingHom.id_apply]

variable {χ : κ → ℝ} (hχ : (Function.support χ).Finite)

theorem repr_cutoffMap (ψ : ℓ²(κ, ℂ)) (k : κ) :
    b.repr (cutoffMap b χ hχ ψ) k = χ k * ψ k := by
  classical
  change b.repr (∑ j ∈ hχ.toFinset, ((χ j : ℂ) * ψ j) • b j) k = _
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, b.repr_self,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  refine ite_eq_left_iff.mpr fun h ↦ ?_
  have h1 : χ k = 0 := by simpa using h
  rw [h1, Complex.ofReal_zero, zero_mul]

theorem cutoffMap_toL2 (x : M) :
    cutoffMap b χ hχ (toL2 b x) = diagonalEnd b (fun k ↦ (χ k : ℂ)) x :=
  b.repr.injective (Finsupp.ext fun k ↦ by rw [repr_cutoffMap, repr_diagonalEnd, toL2_apply])

theorem inner_cutoffMap (φ ψ : ℓ²(κ, ℂ)) :
    ⟪toL2 b (cutoffMap b χ hχ φ), ψ⟫_ℂ = ⟪φ, toL2 b (cutoffMap b χ hχ ψ)⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [toL2_apply, repr_cutoffMap, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem norm_toL2_cutoffMap_le (h1 : ∀ k, |χ k| ≤ 1) (ψ : ℓ²(κ, ℂ)) :
    ‖toL2 b (cutoffMap b χ hχ ψ)‖ ≤ ‖ψ‖ := by
  refine lp.norm_mono two_ne_zero fun k ↦ ?_
  rw [toL2_apply, repr_cutoffMap, norm_mul, Complex.norm_real]
  exact mul_le_of_le_one_left (norm_nonneg _) (h1 k)

omit hχ in
/-- Functions of finite support with values in `[-1, 1]` that tend to `1` pointwise tend to `1`
strongly. -/
theorem tendsto_toL2_cutoffMap {ι : Type*} {l : Filter ι} {χ : ι → κ → ℝ}
    (hχ : ∀ i, (Function.support (χ i)).Finite) (h1 : ∀ i k, |χ i k| ≤ 1)
    (hlim : ∀ k, Tendsto (fun i ↦ χ i k) l (𝓝 1)) (ψ : ℓ²(κ, ℂ)) :
    Tendsto (fun i ↦ toL2 b (cutoffMap b (χ i) (hχ i) ψ)) l (𝓝 ψ) := by
  have h2 : ∀ x : M, Tendsto (fun i ↦ toL2 b (cutoffMap b (χ i) (hχ i) (toL2 b x))) l
      (𝓝 (toL2 b x)) := fun x ↦ by
    simp only [cutoffMap_toL2]
    induction b.mem_span x using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      simp only [diagonalEnd_basis, map_smul]
      have h3 := ((Complex.continuous_ofReal.tendsto 1).comp (hlim k)).smul_const (toL2 b (b k))
      rwa [Complex.ofReal_one, one_smul] at h3
    | zero => simp [tendsto_const_nhds]
    | add y z _ _ hy hz => simpa only [map_add] using hy.add hz
    | smul a y _ hy => simpa only [map_smul] using hy.const_smul a
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨x, hx⟩ := (denseRange_toL2 b).exists_dist_lt ψ (show 0 < ε / 3 by positivity)
  filter_upwards [Metric.tendsto_nhds.mp (h2 x) (ε / 3) (by positivity)] with i hi
  have h3 : dist (toL2 b (cutoffMap b (χ i) (hχ i) ψ))
      (toL2 b (cutoffMap b (χ i) (hχ i) (toL2 b x))) ≤ dist ψ (toL2 b x) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
    exact norm_toL2_cutoffMap_le (hχ i) (h1 i) _
  have h4 := dist_triangle4 (toL2 b (cutoffMap b (χ i) (hχ i) ψ))
    (toL2 b (cutoffMap b (χ i) (hχ i) (toL2 b x))) (toL2 b x) ψ
  rw [dist_comm (toL2 b x) ψ] at h4
  linarith

/-- A linear map after the product with a function of finite support is continuous. -/
theorem continuous_map_cutoffMap {N : Type*} [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
    [ContinuousAdd N] [ContinuousSMul ℂ N] (L : M →ₗ[ℂ] N) :
    Continuous fun ψ ↦ L (cutoffMap b χ hχ ψ) := by
  have h : ∀ ψ : ℓ²(κ, ℂ), L (cutoffMap b χ hχ ψ) =
      ∑ k ∈ hχ.toFinset, ((χ k : ℂ) * lp.evalCLM ℂ (fun _ : κ ↦ ℂ) 2 k ψ) • L (b k) := fun ψ ↦ by
    change L (∑ k ∈ hχ.toFinset, ((χ k : ℂ) * ψ k) • b k) = _
    simp only [map_sum, map_smul]
    rfl
  simp only [h]
  fun_prop

/-- **Essential self-adjointness from cutoffs that are functions of the configuration.** Let `χ_i`
be functions of finite support with values in `[-1, 1]` that tend to `1` pointwise, and let the
commutators of `H` with them be bounded by `C_i → 0`. Then the closure of `H` is self-adjoint. -/
theorem isSelfAdjoint_closure_of_diagonal_cutoffs {H : Module.End ℂ M}
    (hH : ∀ x y, basisInner b (H x) y = basisInner b x (H y)) {ι : Type*} {l : Filter ι} [l.NeBot]
    {χ : ι → κ → ℝ} (hχ : ∀ i, (Function.support (χ i)).Finite) (h1 : ∀ i k, |χ i k| ≤ 1)
    (hlim : ∀ k, Tendsto (fun i ↦ χ i k) l (𝓝 1)) {C : ι → ℝ} (hC : Tendsto C l (𝓝 0))
    (hcomm : ∀ i, IsL2Bounded b ⁅H, diagonalEnd b fun k ↦ (χ i k : ℂ)⁆ (C i)) :
    IsSelfAdjoint (operatorOn (toL2 b) H).closure := by
  refine isSelfAdjoint_closure_of_cutoffs (denseRange_toL2 b)
    (fun x y ↦ by rw [inner_toL2, inner_toL2, hH]) (fun i ↦ cutoffMap b (χ i) (hχ i))
    (fun i ↦ inner_cutoffMap (hχ i)) (fun ψ ↦ ?_) hC fun i x ↦ ?_
  · exact tendsto_toL2_cutoffMap hχ h1 hlim ψ
  · rw [cutoffMap_toL2, cutoffMap_toL2, ← map_sub]
    exact hcomm i x

end Cutoff

/-! ### Blocks and the Schur test -/

section Blocks

variable {B : Type*} (π : κ → B)

variable (b) in
open Classical in
/-- **The part of a vector in the block `β`** of the basis: the coefficients at the `k` with
`π k = β`. -/
def blockPart (β : B) : Module.End ℂ M := diagonalEnd b fun k ↦ if π k = β then 1 else 0

open Classical in
theorem repr_blockPart (β : B) (x : M) (k : κ) :
    b.repr (blockPart b π β x) k = if π k = β then b.repr x k else 0 := by
  rw [blockPart, repr_diagonalEnd, ite_mul, one_mul, zero_mul]

theorem blockPart_diagonalEnd (f : B → ℂ) (β : B) (x : M) :
    blockPart b π β (diagonalEnd b (fun k ↦ f (π k)) x) = f β • blockPart b π β x := by
  classical
  refine b.repr.injective (Finsupp.ext fun k ↦ ?_)
  rw [repr_blockPart, repr_diagonalEnd, map_smul, Finsupp.smul_apply, repr_blockPart, smul_eq_mul]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

theorem diagonalEnd_blockPart (f : B → ℂ) (β : B) (x : M) :
    diagonalEnd b (fun k ↦ f (π k)) (blockPart b π β x) = f β • blockPart b π β x := by
  rw [← blockPart_diagonalEnd, blockPart, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    (commute_diagonalEnd _ _).eq]

theorem blockPart_blockPart (β : B) (x : M) :
    blockPart b π β (blockPart b π β x) = blockPart b π β x := by
  classical
  refine b.repr.injective (Finsupp.ext fun k ↦ ?_)
  simp only [repr_blockPart]
  split_ifs <;> rfl

open Classical in
/-- A vector is the sum of its blocks. -/
theorem sum_blockPart (x : M) {s : Finset B} (hs : (b.repr x).support.image π ⊆ s) :
    ∑ β ∈ s, blockPart b π β x = x := by
  refine b.repr.injective (Finsupp.ext fun k ↦ ?_)
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [repr_blockPart, Finset.sum_ite_eq]
  refine ite_eq_left_iff.mpr fun h ↦ ?_
  by_contra h1
  exact h (hs (Finset.mem_image_of_mem π (Finsupp.mem_support_iff.mpr (Ne.symm h1))))

open Classical in
/-- The squares of the norms of the blocks add up. -/
theorem sum_norm_blockPart_sq (x : M) {s : Finset B} (hs : (b.repr x).support.image π ⊆ s) :
    ∑ β ∈ s, ‖toL2 b (blockPart b π β x)‖ ^ 2 = ‖toL2 b x‖ ^ 2 := by
  have h1 : ∀ β, ‖toL2 b (blockPart b π β x)‖ ^ 2 =
      ∑ k ∈ (b.repr x).support, if π k = β then ‖b.repr x k‖ ^ 2 else 0 := fun β ↦ by
    rw [norm_toL2_sq _ (b.repr x).support fun k hk ↦ ?_]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [repr_blockPart]
      split_ifs <;> simp
    · rw [Finsupp.mem_support_iff, repr_blockPart] at hk
      exact Finsupp.mem_support_iff.mpr fun h ↦ hk (by rw [h, ite_self])
  simp only [h1]
  rw [Finset.sum_comm, norm_toL2_sq x _ subset_rfl]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.sum_ite_eq]
  exact ite_eq_left (hs (Finset.mem_image_of_mem π hk))

theorem norm_blockPart_le (β : B) (x : M) : ‖toL2 b (blockPart b π β x)‖ ≤ ‖toL2 b x‖ := by
  classical
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [← sum_norm_blockPart_sq π x (Finset.subset_insert β _)]
  exact Finset.single_le_sum (f := fun β ↦ ‖toL2 b (blockPart b π β x)‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_insert_self _ _)

/-- **The block Schur test on the finite combinations of a basis.** If the block of `A` from `β` to
`β'` has norm at most `w β' β`, and all finite sums of the rows and of the columns of `w` are at
most `C`, then `A` has norm at most `C`. For operators on a Hilbert space with projections in place
of the blocks see `ManyBody.IsProjectionFamily.exists_of_blocks`. -/
theorem isL2Bounded_of_blocks {A : Module.End ℂ M} {w : B → B → ℝ} (hw : ∀ β' β, 0 ≤ w β' β)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ β' β x, ‖toL2 b (blockPart b π β' (A (blockPart b π β x)))‖ ≤
      w β' β * ‖toL2 b (blockPart b π β x)‖)
    (hrow : ∀ β' (s : Finset B), ∑ β ∈ s, w β' β ≤ C)
    (hcol : ∀ β (s : Finset B), ∑ β' ∈ s, w β' β ≤ C) : IsL2Bounded b A C := fun x ↦ by
  classical
  set s := (b.repr x).support.image π with hs
  set s' := (b.repr (A x)).support.image π with hs'
  set v : B → ℝ := fun β ↦ ‖toL2 b (blockPart b π β x)‖ with hv
  have h1 : ∀ β', ‖toL2 b (blockPart b π β' (A x))‖ ^ 2 ≤ C * ∑ β ∈ s, w β' β * v β ^ 2 :=
    fun β' ↦ by
      have h2 : ‖toL2 b (blockPart b π β' (A x))‖ ≤ ∑ β ∈ s, w β' β * v β := by
        conv_lhs => rw [← sum_blockPart π x (s := s) subset_rfl, map_sum, map_sum, map_sum]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ h β' β x)
      refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
      refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (fun β _ ↦ hw β' β)
        (fun β _ ↦ mul_nonneg (hw β' β) (sq_nonneg (v β))) fun β _ ↦ le_of_eq (by ring)).trans ?_
      exact mul_le_mul_of_nonneg_right (hrow β' s)
        (Finset.sum_nonneg fun β _ ↦ mul_nonneg (hw β' β) (sq_nonneg _))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← sum_norm_blockPart_sq π (A x) (s := s') subset_rfl, mul_pow,
    ← sum_norm_blockPart_sq π x (s := s) subset_rfl]
  calc _ ≤ ∑ β' ∈ s', C * ∑ β ∈ s, w β' β * v β ^ 2 := Finset.sum_le_sum fun β' _ ↦ h1 β'
    _ = C * ∑ β ∈ s, (∑ β' ∈ s', w β' β) * v β ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ C * ∑ β ∈ s, C * v β ^ 2 := by
      gcongr with β _
      exact hcol β s'
    _ = _ := by rw [← Finset.mul_sum]; ring

/-! ### Length functions -/

/-- The function `1` for `t ≤ n`, `0` for `t ≥ 2 n`, and linear between. -/
private def ramp (n t : ℝ) : ℝ := max (min 1 (2 - t / n)) 0

private theorem abs_ramp_le (n t : ℝ) : |ramp n t| ≤ 1 := by
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (min_le_left _ _) zero_le_one

private theorem abs_ramp_sub_le {n : ℝ} (hn : 0 < n) (t t' : ℝ) :
    |ramp n t - ramp n t'| ≤ |t' - t| / n := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hn]
  exact max_le (div_nonneg (abs_nonneg _) hn.le) le_rfl

/-- **Cutoffs from a length function.** Let `ℓ` be a function of the blocks with finitely many
configurations below every level in each component. There are functions `χ_i` of the blocks with
values in `[-1, 1]` and finite support in the configurations that tend to `1` pointwise, with
`|χ_i β - χ_i β'| ≤ |ℓ β' - ℓ β| / (n + 1)` for blocks in the same component. Here `n` is the first
part of the index `i`, which tends to infinity. -/
theorem exists_cutoffs_of_length {Γ : Type*} (comp : B → Γ) (ℓ : B → ℝ)
    (hfin : ∀ γ R, {k | comp (π k) = γ ∧ ℓ (π k) ≤ R}.Finite) :
    ∃ χ : ℕ × Finset Γ → B → ℝ, (∀ i, (Function.support fun k ↦ χ i (π k)).Finite) ∧
      (∀ i β, |χ i β| ≤ 1) ∧ (∀ β, Tendsto (fun i ↦ χ i β) atTop (𝓝 1)) ∧
      ∀ i β' β, comp β' = comp β → |χ i β - χ i β'| ≤ |ℓ β' - ℓ β| / (i.1 + 1) := by
  classical
  have hn : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n ↦ by positivity
  refine ⟨fun i β ↦ if comp β ∈ i.2 then ramp (i.1 + 1) (ℓ β) else 0, fun i ↦ ?_, fun i β ↦ ?_,
    fun β ↦ ?_, fun i β' β h ↦ ?_⟩
  · refine (i.2.finite_toSet.biUnion fun γ _ ↦ hfin γ (2 * (i.1 + 1))).subset fun k hk ↦ ?_
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hk
    refine Set.mem_biUnion hk.1 ⟨rfl, ?_⟩
    by_contra! h1
    refine hk.2 (max_eq_right ((min_le_right _ _).trans ?_))
    rw [sub_nonpos, le_div_iff₀ (hn _)]
    exact h1.le
  · dsimp only
    split_ifs
    · exact abs_ramp_le _ _
    · simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (⌈ℓ β⌉₊, {comp β})] with i hi
    have h1 : ℓ β ≤ i.1 + 1 :=
      (Nat.le_ceil _).trans ((Nat.cast_le.mpr hi.1).trans (by linarith))
    rw [ite_eq_left (hi.2 (Finset.mem_singleton_self _)), ramp, min_eq_left,
      max_eq_left zero_le_one]
    have h2 : ℓ β / (i.1 + 1) ≤ 1 := (div_le_one (hn _)).mpr h1
    linarith
  · simp only [h]
    split_ifs
    · exact abs_ramp_sub_le (hn _) _ _
    · rw [sub_self, abs_zero]
      exact div_nonneg (abs_nonneg _) (hn _).le

theorem tendsto_div_fst_add_one {Γ : Type*} (c : ℝ) :
    Tendsto (fun i : ℕ × Finset Γ ↦ c / ((i.1 : ℝ) + 1)) atTop (𝓝 0) :=
  (tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).comp
      (tendsto_fst (g := (atTop : Filter (Finset Γ))) |>.mono_left prod_atTop_atTop_eq.ge)

variable {H : Module.End ℂ M} (hH : ∀ x y, basisInner b (H x) y = basisInner b x (H y))
  {Γ : Type*} (comp : B → Γ) {a : B → B → ℝ} (ha0 : ∀ β' β, 0 ≤ a β' β)
  (hsymm : ∀ β' β, a β' β = a β β')
  (ha : ∀ β' β, β' ≠ β → ∀ x, ‖toL2 b (blockPart b π β' (H (blockPart b π β x)))‖ ≤
    a β' β * ‖toL2 b x‖)
  (hcomp : ∀ β' β, a β' β ≠ 0 → comp β' = comp β)

include hH ha0 hsymm ha hcomp in
/-- **Essential self-adjointness from a length function, for blocks.** Let the block of the
symmetric operator `H` from `β` to `β' ≠ β` have norm at most `a β' β = a β β'`, and be zero if `β`
and `β'` are in different components. Let `ℓ` be a function of the blocks with finitely many
configurations below every level in each component, and `Σ_{β'} a β' β |ℓ β' - ℓ β| ≤ c` for every
`β`. Then the closure of `H` is self-adjoint. The diagonal blocks of `H` are arbitrary. -/
theorem isSelfAdjoint_closure_of_blockLength (ℓ : B → ℝ)
    (hfin : ∀ γ R, {k | comp (π k) = γ ∧ ℓ (π k) ≤ R}.Finite) {c : ℝ}
    (hsum : ∀ β (s : Finset B), ∑ β' ∈ s, a β' β * |ℓ β' - ℓ β| ≤ c) :
    IsSelfAdjoint (operatorOn (toL2 b) H).closure := by
  classical
  obtain ⟨χ, hsupp, h1, hlim, hlip⟩ := exists_cutoffs_of_length π comp ℓ hfin
  have hn : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n ↦ by positivity
  refine isSelfAdjoint_closure_of_diagonal_cutoffs hH (l := atTop) (χ := fun i k ↦ χ i (π k))
    hsupp (fun i k ↦ h1 i (π k)) (fun k ↦ hlim (π k)) (C := fun i ↦ max c 0 / ((i.1 : ℝ) + 1))
    (tendsto_div_fst_add_one _) fun i ↦ ?_
  · -- the Schur test for the commutator
    have hw : ∀ β (s : Finset B), ∑ β' ∈ s, a β' β * |ℓ β' - ℓ β| / (i.1 + 1) ≤
        max c 0 / (i.1 + 1) := fun β s ↦ by
      rw [← Finset.sum_div]
      gcongr
      exact (hsum β s).trans (le_max_left _ _)
    refine isL2Bounded_of_blocks π (w := fun β' β ↦ a β' β * |ℓ β' - ℓ β| / (i.1 + 1))
      (fun β' β ↦ div_nonneg (mul_nonneg (ha0 _ _) (abs_nonneg _)) (hn _).le)
      (div_nonneg (le_max_right _ _) (hn _).le) (fun β' β x ↦ ?_) (fun β' s ↦ ?_) hw
    · have h1 : blockPart b π β' (⁅H, diagonalEnd b fun k ↦ (χ i (π k) : ℂ)⁆
          (blockPart b π β x)) = ((χ i β - χ i β' : ℝ) : ℂ) •
            blockPart b π β' (H (blockPart b π β x)) := by
        rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
          diagonalEnd_blockPart π (fun β ↦ (χ i β : ℂ)), map_sub, map_smul, map_smul,
          blockPart_diagonalEnd π (fun β ↦ (χ i β : ℂ)), ← sub_smul, Complex.ofReal_sub]
      rw [h1, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      rcases eq_or_ne β' β with rfl | hne
      · simp
      have h2 := ha β' β hne (blockPart b π β x)
      rw [blockPart_blockPart] at h2
      rcases eq_or_ne (a β' β) 0 with h0 | h0
      · rw [h0, zero_mul] at h2
        rw [h0, zero_mul, zero_div, zero_mul]
        exact (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) h2)
      have h3 := hlip i β' β (hcomp β' β h0)
      calc _ ≤ |ℓ β' - ℓ β| / (i.1 + 1) * (a β' β * ‖toL2 b (blockPart b π β x)‖) := by gcongr
        _ = _ := by ring
    · refine le_of_eq_of_le (Finset.sum_congr rfl fun β _ ↦ ?_) (hw β' s)
      rw [hsymm, abs_sub_comm]

/-- The logarithm is a length function for a linear growth. -/
theorem abs_log_sub_log_le {x y d : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (h : |y - x| ≤ d) :
    |Real.log y - Real.log x| ≤ d * (1 + d) / x := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hd : 0 ≤ d := (abs_nonneg _).trans h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [abs_le]
  constructor
  · have h3 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    rw [Real.log_div hx0.ne' hy0.ne'] at h3
    have h4 : x / y - 1 ≤ d * (1 + d) / x := by
      rw [div_sub_one hy0.ne', div_le_div_iff₀ hy0 hx0]
      nlinarith [mul_nonneg hd (sub_nonneg.mpr hy), mul_nonneg hd hd]
    linarith
  · have h3 := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    rw [Real.log_div hy0.ne' hx0.ne'] at h3
    refine h3.trans ?_
    rw [div_sub_one hx0.ne']
    gcongr
    nlinarith

include hH ha0 hsymm ha hcomp in
/-- **Essential self-adjointness for blocks of linear growth.** Let `K ≥ 1` be a function of the
blocks with finitely many configurations below every level in each component. Let the block of the
symmetric operator `H` from `β` to `β' ≠ β` have norm at most `a β' β = a β β'`, let
`|K β' - K β| ≤ d` where `a β' β ≠ 0`, and `Σ_{β' ≠ β} a β' β ≤ c K β`. Then the closure of `H` is
self-adjoint. The diagonal blocks of `H` are arbitrary. -/
theorem isSelfAdjoint_closure_of_blockLinear (K : B → ℝ) (hK : ∀ β, 1 ≤ K β)
    (hfin : ∀ γ R, {k | comp (π k) = γ ∧ K (π k) ≤ R}.Finite) {c d : ℝ}
    (hd : ∀ β' β, a β' β ≠ 0 → |K β' - K β| ≤ d)
    (hsum : ∀ β (s : Finset B), β ∉ s → ∑ β' ∈ s, a β' β ≤ c * K β) :
    IsSelfAdjoint (operatorOn (toL2 b) H).closure := by
  classical
  have hK0 : ∀ β, 0 < K β := fun β ↦ zero_lt_one.trans_le (hK β)
  refine isSelfAdjoint_closure_of_blockLength π hH comp ha0 hsymm ha hcomp
    (fun β ↦ Real.log (K β)) (fun γ R ↦ (hfin γ (Real.exp R)).subset fun k hk ↦
      ⟨hk.1, (Real.log_le_iff_le_exp (hK0 _)).mp hk.2⟩) (c := c * (|d| * (1 + |d|)))
    fun β s ↦ ?_
  have h1 : ∀ β', a β' β * |Real.log (K β') - Real.log (K β)| ≤
      a β' β * (|d| * (1 + |d|) / K β) := fun β' ↦ by
    rcases eq_or_ne (a β' β) 0 with h0 | h0
    · rw [h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left
        (abs_log_sub_log_le (hK β) (hK β') ((hd β' β h0).trans (le_abs_self d))) (ha0 _ _)
  calc _ = ∑ β' ∈ s.erase β, a β' β * |Real.log (K β') - Real.log (K β)| := by
        refine (Finset.sum_subset (Finset.erase_subset _ _) fun β' h2 h3 ↦ ?_).symm
        have h4 : β' = β := by
          by_contra h
          exact h3 (Finset.mem_erase.mpr ⟨h, h2⟩)
        rw [h4, sub_self, abs_zero, mul_zero]
    _ ≤ (∑ β' ∈ s.erase β, a β' β) * (|d| * (1 + |d|) / K β) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun β' _ ↦ h1 β'
    _ ≤ c * K β * (|d| * (1 + |d|) / K β) :=
        mul_le_mul_of_nonneg_right (hsum β _ (Finset.notMem_erase _ _))
          (div_nonneg (by positivity) (hK0 β).le)
    _ = _ := by
        have := (hK0 β).ne'
        field_simp

end Blocks

/-! ### Matrix elements -/

section Entries

variable {H : Module.End ℂ M} (hH : ∀ x y, basisInner b (H x) y = basisInner b x (H y))

include hH in
/-- The matrix of a symmetric operator is Hermitian. -/
theorem norm_repr_comm (j k : κ) : ‖b.repr (H (b k)) j‖ = ‖b.repr (H (b j)) k‖ := by
  rw [← basisInner_basis_left (b := b), ← hH, basisInner_basis_right, norm_star]

theorem norm_blockPart_id_le (j k : κ) (x : M) :
    ‖toL2 b (blockPart b id j (H (blockPart b id k x)))‖ ≤
      ‖b.repr (H (b k)) j‖ * ‖toL2 b x‖ := by
  classical
  have h1 : ∀ (i : κ) (y : M), blockPart b id i y = b.repr y i • b i := fun i y ↦ by
    refine b.repr.injective (Finsupp.ext fun l ↦ ?_)
    rw [repr_blockPart, map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases h : l = i
    · simp [h]
    · simp [h, Ne.symm h]
  rw [h1 k, map_smul, map_smul, h1 j, map_smul, map_smul, norm_smul, norm_smul, norm_toL2_basis,
    mul_one, mul_comm]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm two_ne_zero (toL2 b x) k) (norm_nonneg _)

variable {Γ : Type*} (comp : κ → Γ) (hcomp : ∀ k j, b.repr (H (b k)) j ≠ 0 → comp j = comp k)

include hH hcomp in
/-- **Essential self-adjointness from a length function.** Let `ℓ` be a function of the
configurations with finite level sets in each component, and
`Σ_j |H_jk| |ℓ_j - ℓ_k| ≤ c` for every `k`. Then the closure of the symmetric operator `H` is
self-adjoint. The diagonal of `H` is arbitrary. -/
theorem isSelfAdjoint_closure_of_length (ℓ : κ → ℝ)
    (hfin : ∀ γ R, {k | comp k = γ ∧ ℓ k ≤ R}.Finite) {c : ℝ}
    (hsum : ∀ k, ∑ j ∈ (b.repr (H (b k))).support, ‖b.repr (H (b k)) j‖ * |ℓ j - ℓ k| ≤ c) :
    IsSelfAdjoint (operatorOn (toL2 b) H).closure := by
  classical
  refine isSelfAdjoint_closure_of_blockLength id hH comp (a := fun j k ↦ ‖b.repr (H (b k)) j‖)
    (fun _ _ ↦ norm_nonneg _) (norm_repr_comm hH) (fun j k _ ↦ norm_blockPart_id_le j k)
    (fun j k h ↦ hcomp k j (norm_ne_zero_iff.mp h)) ℓ hfin (c := c) fun k s ↦
      le_trans ?_ (hsum k)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left (s₂ :=
    (b.repr (H (b k))).support)) fun _ _ _ ↦ by positivity).trans_eq
      (Finset.sum_subset Finset.subset_union_right fun j _ h ↦ ?_).symm
  rw [Finsupp.notMem_support_iff.mp h, norm_zero, zero_mul]

include hH hcomp in
/-- **Essential self-adjointness for a linear growth of the off-diagonal entries.** Let `K ≥ 1` be a
function of the configurations with finite level sets in each component, `|K_j - K_k| ≤ d` if
`H_jk ≠ 0`, and `Σ_{j ≠ k} |H_jk| ≤ c K_k` for every `k`. Then the closure of the symmetric operator
`H` is self-adjoint. The diagonal of `H` is arbitrary. -/
theorem isSelfAdjoint_closure_of_linear (K : κ → ℝ) (hK : ∀ k, 1 ≤ K k)
    (hfin : ∀ γ R, {k | comp k = γ ∧ K k ≤ R}.Finite) {c d : ℝ}
    (hd : ∀ k j, b.repr (H (b k)) j ≠ 0 → |K j - K k| ≤ d)
    (hsum : ∀ k (s : Finset κ), k ∉ s → ∑ j ∈ s, ‖b.repr (H (b k)) j‖ ≤ c * K k) :
    IsSelfAdjoint (operatorOn (toL2 b) H).closure :=
  isSelfAdjoint_closure_of_blockLinear id hH comp (a := fun j k ↦ ‖b.repr (H (b k)) j‖)
    (fun _ _ ↦ norm_nonneg _) (norm_repr_comm hH) (fun j k _ ↦ norm_blockPart_id_le j k)
    (fun j k h ↦ hcomp k j (norm_ne_zero_iff.mp h)) K hK hfin
    (fun j k h ↦ hd k j (norm_ne_zero_iff.mp h)) hsum

omit hcomp in
/-- The matrix elements of a diagonal operator plus finitely many monomial operators. If
`a_j(k) ≠ 0` only for `σ_j k` in the component of `k` with `|K(σ_j k) - K(k)| ≤ d`, then all matrix
elements connect configurations with these properties, and the sum of the moduli of the off-diagonal
elements in a column is at most `Σ_j |a_j(k)|`. -/
theorem entries_of_monomials {ι : Type*} [Fintype ι] {ω : κ → ℂ} {a : ι → κ → ℂ}
    {σ : ι → κ → κ} (hHb : ∀ k, H (b k) = ω k • b k + ∑ i, a i k • b (σ i k))
    (hcomp : ∀ i k, a i k ≠ 0 → comp (σ i k) = comp k) {K : κ → ℝ} {d : ℝ}
    (hd : ∀ i k, a i k ≠ 0 → |K (σ i k) - K k| ≤ d) :
    (∀ k j, b.repr (H (b k)) j ≠ 0 → comp j = comp k) ∧
      (∀ k j, b.repr (H (b k)) j ≠ 0 → |K j - K k| ≤ |d|) ∧
      ∀ k (s : Finset κ), k ∉ s → ∑ j ∈ s, ‖b.repr (H (b k)) j‖ ≤ ∑ i, ‖a i k‖ := by
  classical
  have h1 : ∀ k j, j ≠ k → b.repr (H (b k)) j = ∑ i, if σ i k = j then a i k else 0 :=
    fun k j h ↦ by
      rw [hHb, map_add, map_smul, map_sum, Finsupp.add_apply, Finsupp.smul_apply, b.repr_self,
        Finsupp.single_eq_of_ne h, smul_zero, zero_add, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, eq_comm (a := j)]
  have h2 : ∀ k j, j ≠ k → b.repr (H (b k)) j ≠ 0 → ∃ i, a i k ≠ 0 ∧ σ i k = j :=
    fun k j h h0 ↦ by
      rw [h1 k j h] at h0
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
      rw [ne_eq, ite_eq_right_iff, Classical.not_imp] at hi
      exact ⟨i, hi.2, hi.1⟩
  refine ⟨fun k j h ↦ ?_, fun k j h ↦ ?_, fun k s hk ↦ ?_⟩
  · rcases eq_or_ne j k with rfl | hj
    · rfl
    · obtain ⟨i, hi, rfl⟩ := h2 k j hj h
      exact hcomp i k hi
  · rcases eq_or_ne j k with rfl | hj
    · simp
    · obtain ⟨i, hi, rfl⟩ := h2 k j hj h
      exact (hd i k hi).trans (le_abs_self d)
  · calc _ ≤ ∑ j ∈ s, ∑ i, if σ i k = j then ‖a i k‖ else 0 :=
          Finset.sum_le_sum fun j hj ↦ by
            rw [h1 k j fun h ↦ hk (h ▸ hj)]
            refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
            split_ifs <;> simp
      _ ≤ _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Finset.sum_ite_eq]
          split_ifs
          · rfl
          · exact norm_nonneg _

include hH in
omit hcomp in
/-- **A diagonal operator plus monomial operators of linear growth is essentially self-adjoint.**
Let `H b_k = ω_k b_k + Σ_j a_j(k) b_{σ_j k}` be symmetric, with finitely many `j`. Let `K ≥ 1` be a
function of the configurations with finite level sets in each component. If `a_j(k) ≠ 0` only for
`σ_j k` in the component of `k` with `|K(σ_j k) - K(k)| ≤ d`, and `Σ_j |a_j(k)| ≤ c K(k)`, then the
closure of `H` is self-adjoint. The function `ω` is arbitrary. -/
theorem isSelfAdjoint_closure_of_monomials {ι : Type*} [Fintype ι] {ω : κ → ℂ} {a : ι → κ → ℂ}
    {σ : ι → κ → κ} (hHb : ∀ k, H (b k) = ω k • b k + ∑ i, a i k • b (σ i k))
    (hcomp : ∀ i k, a i k ≠ 0 → comp (σ i k) = comp k) (K : κ → ℝ) (hK : ∀ k, 1 ≤ K k)
    (hfin : ∀ γ R, {k | comp k = γ ∧ K k ≤ R}.Finite) {c d : ℝ}
    (hd : ∀ i k, a i k ≠ 0 → |K (σ i k) - K k| ≤ d) (hsum : ∀ k, ∑ i, ‖a i k‖ ≤ c * K k) :
    IsSelfAdjoint (operatorOn (toL2 b) H).closure := by
  obtain ⟨h1, h2, h3⟩ := entries_of_monomials comp hHb hcomp hd
  exact isSelfAdjoint_closure_of_linear hH comp h1 K hK hfin h2 fun k s hk ↦
    (h3 k s hk).trans (hsum k)

/-- **A Hermitian matrix with off-diagonal entries of growth `K^m`**, for a function `K` of the
configurations: it connects only configurations in the same component, with bounded differences of
`K`, and the sum of the moduli of the off-diagonal elements in the column `k` is at most `C K(k)^m`.
There is no condition on the diagonal. -/
structure HasGrowth (b : Module.Basis κ ℂ M) (comp : κ → Γ) (K : κ → ℝ) (m : ℕ)
    (H : Module.End ℂ M) : Prop where
  symm : ∀ x y, basisInner b (H x) y = basisInner b x (H y)
  comp_eq : ∀ k j, b.repr (H (b k)) j ≠ 0 → comp j = comp k
  exists_bound : ∃ C D : ℝ, (∀ k j, b.repr (H (b k)) j ≠ 0 → |K j - K k| ≤ D) ∧
    ∀ k (s : Finset κ), k ∉ s → ∑ j ∈ s, ‖b.repr (H (b k)) j‖ ≤ C * K k ^ m

namespace HasGrowth

variable {comp} {K : κ → ℝ} {m n : ℕ} {H₁ H₂ : Module.End ℂ M}

omit hcomp in
theorem add (h₁ : HasGrowth b comp K m H₁) (h₂ : HasGrowth b comp K m H₂) :
    HasGrowth b comp K m (H₁ + H₂) := by
  have key : ∀ k j, b.repr ((H₁ + H₂) (b k)) j ≠ 0 →
      b.repr (H₁ (b k)) j ≠ 0 ∨ b.repr (H₂ (b k)) j ≠ 0 := fun k j h ↦ by
    by_contra! h0
    exact h (by rw [LinearMap.add_apply, map_add, Finsupp.add_apply, h0.1, h0.2, add_zero])
  obtain ⟨C₁, D₁, h3, h4⟩ := h₁.exists_bound
  obtain ⟨C₂, D₂, h5, h6⟩ := h₂.exists_bound
  refine ⟨(IsAdjoint.add h₁.symm h₂.symm :), fun k j h ↦ ?_, C₁ + C₂, max D₁ D₂, fun k j h ↦ ?_,
    fun k s hk ↦ ?_⟩
  · exact (key k j h).elim (h₁.comp_eq k j) (h₂.comp_eq k j)
  · exact (key k j h).elim (fun h ↦ (h3 k j h).trans (le_max_left _ _))
      fun h ↦ (h5 k j h).trans (le_max_right _ _)
  · rw [add_mul]
    refine le_trans ?_ (add_le_add (h4 k s hk) (h6 k s hk))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [LinearMap.add_apply, map_add, Finsupp.add_apply]
    exact norm_add_le _ _

omit hcomp in
theorem mono (hK : ∀ k, 1 ≤ K k) (hmn : m ≤ n) (h : HasGrowth b comp K m H₁) :
    HasGrowth b comp K n H₁ := by
  obtain ⟨C, D, h3, h4⟩ := h.exists_bound
  exact ⟨h.symm, h.comp_eq, |C|, D, h3, fun k s hk ↦ (h4 k s hk).trans (mul_le_mul (le_abs_self C)
    (pow_le_pow_right₀ (hK k) hmn) (pow_nonneg (zero_le_one.trans (hK k)) m) (abs_nonneg C))⟩

omit hcomp in
/-- **A real diagonal operator plus adjoint pairs of monomial operators**
`H = ω + Σ_j (A_j + A_j†)`, with `A_j b_k = a_j(k) b_{σ_j k}`, has the growth `K^m`, for a function
`K ≥ 1` of the configurations that `A_j` changes by at most `d_j`, and `|a_j(k)| ≤ c_j K(k)^m`. -/
theorem of_adjointPairs {ι : Type*} [Fintype ι] {ω : κ → ℝ}
    {A A' : ι → Module.End ℂ M} {a a' : ι → κ → ℂ} {σ σ' : ι → κ → κ}
    (h : ∀ i, IsAdjointPair b (A i) (A' i) (a i) (a' i) (σ i) (σ' i))
    (hcomp : ∀ i k, a i k ≠ 0 → comp (σ i k) = comp k) (hK : ∀ k, 1 ≤ K k)
    {c d : ι → ℝ} (hd : ∀ i k, a i k ≠ 0 → |K (σ i k) - K k| ≤ d i)
    (hc : ∀ i k, ‖a i k‖ ≤ c i * K k ^ m) :
    HasGrowth b comp K m (diagonalEnd b (fun k ↦ (ω k : ℂ)) + ∑ i, (A i + A' i)) := by
  set H : Module.End ℂ M := diagonalEnd b (fun k ↦ (ω k : ℂ)) + ∑ i, (A i + A' i) with hH
  have hD : IsAdjointPair b (diagonalEnd b fun k ↦ (ω k : ℂ)) (diagonalEnd b fun k ↦ (ω k : ℂ))
      (fun k ↦ (ω k : ℂ)) (fun k ↦ (ω k : ℂ)) id id :=
    ⟨diagonalEnd_basis _, diagonalEnd_basis _, fun k _ ↦ ⟨rfl, (Complex.conj_ofReal _).symm⟩,
      fun k _ ↦ ⟨rfl, (Complex.conj_ofReal _).symm⟩⟩
  have hK0 : ∀ k, 0 < K k := fun k ↦ zero_lt_one.trans_le (hK k)
  -- the adjoint terms satisfy the same conditions
  have h1 : ∀ i k, a' i k ≠ 0 → a i (σ' i k) ≠ 0 ∧ σ i (σ' i k) = k ∧ ‖a i (σ' i k)‖ = ‖a' i k‖ :=
    fun i k hk ↦ by
      obtain ⟨h2, h3⟩ := (h i).right_inv k hk
      exact ⟨h3 ▸ star_ne_zero.mpr hk, h2, by rw [h3, norm_star]⟩
  have h2 : ∀ i k, a' i k ≠ 0 → |K (σ' i k) - K k| ≤ d i := fun i k hk ↦ by
    obtain ⟨h3, h4, -⟩ := h1 i k hk
    have h5 := hd i _ h3
    rwa [h4, abs_sub_comm] at h5
  have hle : ∀ j : ι ⊕ ι, Sum.elim d d j ≤ ∑ i, |d i| := by
    rintro (i | i) <;>
      exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i ↦ |d i|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  have h3 := entries_of_monomials (H := H) (b := b) comp (ω := fun k ↦ (ω k : ℂ))
    (a := Sum.elim a a') (σ := Sum.elim σ σ') (fun k ↦ ?_) ?_ (K := K) (d := ∑ i, |d i|) ?_
  · refine ⟨fun x y ↦ ?_, h3.1, ∑ i, |c i| + ∑ i, |c i| * (1 + |d i|) ^ m, _, h3.2.1,
      fun k s hk ↦ (h3.2.2 k s hk).trans ?_⟩
    · rw [hH, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply,
        hD.basisInner_apply]
      simp only [LinearMap.sum_apply, map_sum]
      exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ (h i).basisInner_add_apply x y)
    · rw [Fintype.sum_sum_type, add_mul, Finset.sum_mul, Finset.sum_mul]
      refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (Finset.sum_le_sum fun i _ ↦ ?_)
      · exact (hc i k).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_pos (hK0 k) m).le)
      · change ‖a' i k‖ ≤ _
        by_cases hk : a' i k = 0
        · rw [hk, norm_zero]
          exact mul_nonneg (by positivity) (pow_pos (hK0 k) m).le
        have h3 : K (σ' i k) ≤ (1 + |d i|) * K k := by
          have h4 := (le_abs_self _).trans ((h2 i k hk).trans (le_abs_self _))
          nlinarith [mul_le_mul_of_nonneg_left (hK k) (abs_nonneg (d i))]
        rw [← (h1 i k hk).2.2, mul_assoc, ← mul_pow]
        exact (hc i _).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (hK0 _).le h3 m)
          (pow_pos (hK0 _) m).le (abs_nonneg _))
  · rw [hH, LinearMap.add_apply, diagonalEnd_basis, LinearMap.sum_apply, Fintype.sum_sum_type,
      ← Finset.sum_add_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦
      congrArg₂ (· + ·) ((h i).left k) ((h i).right k))
  · rintro (i | i) k hk
    · exact hcomp i k hk
    · obtain ⟨h3, h4, -⟩ := h1 i k hk
      exact (hcomp i _ h3).symm.trans (congrArg comp h4)
  · rintro (i | i) k hk
    · exact (hd i k hk).trans (hle (.inl i))
    · exact (h2 i k hk).trans (hle (.inr i))

/-- **A Hermitian matrix with off-diagonal entries of linear growth is essentially
self-adjoint.** -/
theorem isSelfAdjoint_closure (h : HasGrowth b comp K 1 H₁) (hK : ∀ k, 1 ≤ K k)
    (hfin : ∀ γ R, {k | comp k = γ ∧ K k ≤ R}.Finite) :
    IsSelfAdjoint (operatorOn (toL2 b) H₁).closure := by
  obtain ⟨C, D, h3, h4⟩ := h.exists_bound
  exact isSelfAdjoint_closure_of_linear h.symm comp h.comp_eq K hK hfin h3
    fun k s hk ↦ (h4 k s hk).trans_eq (by rw [pow_one])

end HasGrowth

/-- **A real diagonal operator plus adjoint pairs of monomial operators of linear growth is
essentially self-adjoint.** Let `H = ω + Σ_j (A_j + A_j†)` with finitely many `j`, `ω` any real
function of the configurations, and `A_j b_k = a_j(k) b_{σ_j k}`. Let `K ≥ 1` be a function of the
configurations with finite level sets in each component, and let, for every `j`, `A_j` preserve the
components, change `K` by at most `d_j`, and `|a_j(k)| ≤ c_j K(k)`. Then the closure of `H` is
self-adjoint. No condition relates `ω` to the other terms. -/
theorem isSelfAdjoint_closure_of_adjointPairs {ι : Type*} [Fintype ι] {ω : κ → ℝ}
    {A A' : ι → Module.End ℂ M} {a a' : ι → κ → ℂ} {σ σ' : ι → κ → κ}
    (h : ∀ i, IsAdjointPair b (A i) (A' i) (a i) (a' i) (σ i) (σ' i))
    (hcomp : ∀ i k, a i k ≠ 0 → comp (σ i k) = comp k) (K : κ → ℝ) (hK : ∀ k, 1 ≤ K k)
    (hfin : ∀ γ R, {k | comp k = γ ∧ K k ≤ R}.Finite) {c d : ι → ℝ}
    (hd : ∀ i k, a i k ≠ 0 → |K (σ i k) - K k| ≤ d i) (hc : ∀ i k, ‖a i k‖ ≤ c i * K k) :
    IsSelfAdjoint (operatorOn (toL2 b)
      (diagonalEnd b (fun k ↦ (ω k : ℂ)) + ∑ i, (A i + A' i))).closure := by
  exact (HasGrowth.of_adjointPairs h hcomp hK hd fun i k ↦ by
    rw [pow_one]; exact hc i k).isSelfAdjoint_closure hK hfin

end Entries

end ManyBody

end
