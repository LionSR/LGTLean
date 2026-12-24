/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MatrixSelfAdjoint
import LGTLean.Net.StoneTheorem

/-!
# Hermitian matrices bounded from below with off-diagonal entries of quadratic growth

`LGTLean/Net/MatrixSelfAdjoint.lean` shows that a Hermitian matrix `H` is essentially self-adjoint
on the finite combinations of the basis if its off-diagonal entries grow at most linearly. For a
matrix that is *bounded from below*, `⟨x, H x⟩ ≥ -a ‖x‖²` for the finite combinations `x`, a
quadratic growth is allowed.

* **A length function.** Let `ℓ` have finite level sets, and let

  `Σ_j |H_jk| |ℓ_j - ℓ_k|² ≤ c` for every `k`.

  Then the closure of `H` is self-adjoint (`ManyBody.isSelfAdjoint_closure_of_length_sq`).
* **Quadratic growth.** Let `K ≥ 1` have finite level sets, let `|K_j - K_k| ≤ d` if `H_jk ≠ 0`, and
  `Σ_{j ≠ k} |H_jk| ≤ c K_k²` (`ManyBody.isSelfAdjoint_closure_of_quadratic`). The version for sums
  of adjoint pairs of monomial operators is
  `ManyBody.isSelfAdjoint_closure_of_adjointPairs_quadratic`.

The diagonal of `H` is arbitrary apart from the bound from below. Level sets have to be finite in
each component of `H` only, and the first two statements hold for blocks as well. The bound from
below cannot be omitted: see `LGTLean/Net/JacobiCounterexample.lean`.

*Proof.* Add a constant to `H` so that `H ≥ 1`. For a function `χ` of finite support,
```
χ H χ = ½ (χ² H + H χ²) - ½ [χ, [χ, H]] ,
```
and the matrix of the double commutator has the entries `(χ_j - χ_k)² H_jk`. Let `ψ` in `ℓ²` be
orthogonal to the range of `H ± i`. Then the first term does not contribute to the real part of
`⟨ψ, χ H χ ψ⟩`, and so
`‖χ ψ‖² ≤ ⟨χ ψ, H χ ψ⟩ ≤ ½ ‖[χ, [χ, H]]‖ ‖ψ‖²`. For the functions `χ_n` of
`ManyBody.exists_cutoffs_of_length`, with differences at most `|ℓ_j - ℓ_k| / n`, the Schur test
gives at most `c / (2 n²)` for the last norm, and `χ_n ψ → ψ`. Hence `ψ = 0`.

For Schrödinger operators on graphs this method is in Milatovic, arXiv:1011.6072v2, `main.tex`:
Theorem `T:main-2` (lines 192–193) states essential self-adjointness for an operator that is bounded
from below, on a graph of bounded degree that is complete in a weighted metric. A metric `d` with
`Σ_j |H_jk| d(j, k)² ≤ 1` is called intrinsic in the later literature (Milatovic and Truc,
arXiv:1211.0407v2, `main.tex`, Definition `D:intrinsic`, lines 175–184). The theorems here have no
metric, but a function `ℓ`, no condition on the degree of the graph, and allow blocks. They are not
taken from these sources.

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology LGT
open scoped lp InnerProductSpace

noncomputable section

namespace ManyBody

/-! ### Operators on a dense range -/

section Range

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  {M : Type*} [AddCommGroup M] [Module ℂ M] {J : M →ₗ[ℂ] 𝓗} {T : Module.End ℂ M}
  (hJ : DenseRange J) (hT : ∀ x y, ⟪J (T x), J y⟫_ℂ = ⟪J x, J (T y)⟫_ℂ)
include hJ hT

/-- **The adjoint of an essentially self-adjoint operator is symmetric**: if the closure of `T` is
self-adjoint, `T* ψ = η` and `T* ψ' = η'`, then `⟨η, ψ'⟩ = ⟨ψ, η'⟩`. -/
theorem inner_symm_of_isSelfAdjoint_closure (h : IsSelfAdjoint (operatorOn J T).closure)
    {ψ η ψ' η' : 𝓗} (hψ : ∀ x, ⟪J (T x), ψ⟫_ℂ = ⟪J x, η⟫_ℂ)
    (hψ' : ∀ x, ⟪J (T x), ψ'⟫_ℂ = ⟪J x, η'⟫_ℂ) : ⟪η, ψ'⟫_ℂ = ⟪ψ, η'⟫_ℂ := by
  have key : ∀ {ψ η : 𝓗}, (∀ x, ⟪J (T x), ψ⟫_ℂ = ⟪J x, η⟫_ℂ) →
      (ψ, η) ∈ (operatorOn J T).closure.graph := fun {ψ η} hψ ↦
    h.mem_graph_iff_inner.mpr fun x y hxy ↦
      forall_mem_graph_closure_operatorOn hJ hT (S := {p | ⟪p.2, ψ⟫_ℂ = ⟪p.1, η⟫_ℂ})
        (isClosed_eq (by fun_prop) (by fun_prop)) hψ hxy
  exact h.mem_graph_iff_inner.mp (key hψ') _ _ (key hψ)

/-- **The criterion for essential self-adjointness, at the points `c ± i`**: the closure of a
symmetric operator `T` on a dense range is self-adjoint if, for a real number `c`, only `0` is
orthogonal to the range of `T + c + i`, and to that of `T + c - i`. -/
theorem isSelfAdjoint_closure_operatorOn_of_shift (c : ℝ)
    (h : ∀ μ : ℝ, |μ| = 1 → ∀ ψ : 𝓗,
      (∀ x, ⟪J (T x) + (c + μ * Complex.I) • J x, ψ⟫_ℂ = 0) → ψ = 0) :
    IsSelfAdjoint (operatorOn J T).closure := by
  set T' : Module.End ℂ M := T + (c : ℂ) • 1 with hT'
  have hap : ∀ x, J (T' x) = J (T x) + (c : ℂ) • J x := fun x ↦ by
    rw [hT', LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, map_add, map_smul]
  have hs : ∀ x y, ⟪J (T' x), J y⟫_ℂ = ⟪J x, J (T' y)⟫_ℂ := fun x y ↦ by
    rw [hap, hap, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hT,
      Complex.conj_ofReal]
  have hsa : IsSelfAdjoint (operatorOn J T').closure :=
    isSelfAdjoint_closure_operatorOn hJ hs fun μ hμ ψ hψ ↦ h μ hμ ψ fun x ↦ by
      rw [add_smul, ← add_assoc, ← hap]
      exact hψ x
  refine isSelfAdjoint_closure_operatorOn hJ hT fun μ hμ ψ hψ ↦ ?_
  -- `ψ` is an eigenvector of the adjoint of `T + c` with the eigenvalue `c + i μ`
  have h1 : ∀ x, ⟪J (T' x), ψ⟫_ℂ = ⟪J x, ((c : ℂ) + μ * Complex.I) • ψ⟫_ℂ := fun x ↦ by
    have h2 := hψ x
    rw [inner_add_left, inner_smul_left, map_mul, Complex.conj_ofReal, Complex.conj_I] at h2
    rw [hap, inner_add_left, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    linear_combination h2
  have h2 := inner_symm_of_isSelfAdjoint_closure hJ hs hsa h1 h1
  rw [inner_smul_left, inner_smul_right, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_I] at h2
  have h3 : ((μ : ℂ) * Complex.I) * ⟪ψ, ψ⟫_ℂ = 0 := by linear_combination -(1 / 2 : ℂ) * h2
  have hμ0 : (μ : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, ← abs_eq_zero, hμ]
    exact one_ne_zero
  exact inner_self_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (mul_ne_zero hμ0 Complex.I_ne_zero))

/-- **Essential self-adjointness from cutoffs of small energy.** Let `T ≥ -a` be symmetric, let
`X_i` be linear maps from the Hilbert space to `M` for which `J X_i` is symmetric and tends strongly
to `1`, and let

`⟨X_i x, T X_i x⟩ ≤ Re ⟨T X_i² x, x⟩ + C_i ‖x‖²` with `C_i → 0`

on the range of `J`. Then the closure of `T` is self-adjoint. -/
theorem isSelfAdjoint_closure_of_energy_cutoffs {a : ℝ}
    (ha : ∀ x, -a * ‖J x‖ ^ 2 ≤ (⟪J x, J (T x)⟫_ℂ).re) {ι : Type*} {l : Filter ι} [l.NeBot]
    (X : ι → 𝓗 →ₗ[ℂ] M) (hX : ∀ i φ ψ, ⟪J (X i φ), ψ⟫_ℂ = ⟪φ, J (X i ψ)⟫_ℂ)
    (hXc : ∀ i, Continuous fun ψ ↦ J (X i ψ)) (hTc : ∀ i, Continuous fun ψ ↦ J (T (X i ψ)))
    (hlim : ∀ ψ, Tendsto (fun i ↦ J (X i ψ)) l (𝓝 ψ)) {C : ι → ℝ} (hC : Tendsto C l (𝓝 0))
    (hE : ∀ i x, (⟪J (X i (J x)), J (T (X i (J x)))⟫_ℂ).re ≤
      (⟪J (T (X i (J (X i (J x))))), J x⟫_ℂ).re + C i * ‖J x‖ ^ 2) :
    IsSelfAdjoint (operatorOn J T).closure := by
  refine isSelfAdjoint_closure_operatorOn_of_shift hJ hT (a + 1) fun μ _ ψ hψ ↦ ?_
  have h1 : ∀ i, ‖J (X i ψ)‖ ^ 2 ≤ C i * ‖ψ‖ ^ 2 := fun i ↦ by
    have h2 : (⟪J (X i ψ), J (T (X i ψ))⟫_ℂ).re ≤
        (⟪J (T (X i (J (X i ψ)))), ψ⟫_ℂ).re + C i * ‖ψ‖ ^ 2 := by
      refine hJ.induction_on (p := fun ψ ↦ (⟪J (X i ψ), J (T (X i ψ))⟫_ℂ).re ≤
        (⟪J (T (X i (J (X i ψ)))), ψ⟫_ℂ).re + C i * ‖ψ‖ ^ 2) ψ (isClosed_le ?_ ?_) (hE i)
      · exact Complex.continuous_re.comp ((hXc i).inner (hTc i))
      · exact (Complex.continuous_re.comp (((hTc i).comp (hXc i)).inner continuous_id)).add
          (by fun_prop)
    have h3 := hψ (X i (J (X i ψ)))
    rw [inner_add_left, inner_smul_left, hX i (J (X i ψ)), inner_self_eq_norm_sq_to_K] at h3
    have h4 := congrArg Complex.re h3
    have h5 : ((starRingEnd ℂ) (((a + 1 : ℝ) : ℂ) + μ * Complex.I) *
        ((‖J (X i ψ)‖ : ℂ)) ^ 2).re = (a + 1) * ‖J (X i ψ)‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
      simp
    rw [Complex.add_re, Complex.zero_re] at h4
    erw [h5] at h4
    linarith [ha (X i ψ)]
  have h2 : Tendsto (fun i ↦ ‖J (X i ψ)‖ ^ 2) l (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) h1 (by simpa using hC.mul_const (‖ψ‖ ^ 2))
  have h3 := tendsto_nhds_unique h2 (((hlim ψ).norm).pow 2)
  exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3.symm)

end Range

/-! ### Cutoffs that are functions of the configuration -/

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {H : Module.End ℂ M} (hH : ∀ x y, basisInner b (H x) y = basisInner b x (H y)) {A : ℝ}
  (hA : ∀ x, -A * ‖toL2 b x‖ ^ 2 ≤ (⟪toL2 b x, toL2 b (H x)⟫_ℂ).re)

theorem inner_diagonalEnd_left (χ : κ → ℝ) (x y : M) :
    ⟪toL2 b (diagonalEnd b (fun k ↦ (χ k : ℂ)) x), toL2 b y⟫_ℂ =
      ⟪toL2 b x, toL2 b (diagonalEnd b (fun k ↦ (χ k : ℂ)) y)⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun k ↦ ?_
  simp only [toL2_apply, repr_diagonalEnd, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

include hH in
/-- **The energy of a cut-off vector**:
`⟨χ x, H χ x⟩ = Re ⟨H χ² x, x⟩ - ½ Re ⟨x, [χ, [χ, H]] x⟩`. -/
theorem re_inner_diagonalEnd_apply (χ : κ → ℝ) (x : M) :
    (⟪toL2 b (diagonalEnd b (fun k ↦ (χ k : ℂ)) x),
        toL2 b (H (diagonalEnd b (fun k ↦ (χ k : ℂ)) x))⟫_ℂ).re =
      (⟪toL2 b (H (diagonalEnd b (fun k ↦ (χ k : ℂ)) (diagonalEnd b (fun k ↦ (χ k : ℂ)) x))),
          toL2 b x⟫_ℂ).re -
        (⟪toL2 b x, toL2 b (⁅diagonalEnd b fun k ↦ (χ k : ℂ),
          ⁅diagonalEnd b fun k ↦ (χ k : ℂ), H⁆⁆ x)⟫_ℂ).re / 2 := by
  set D := diagonalEnd b fun k ↦ (χ k : ℂ) with hD
  have hs : ∀ x y, ⟪toL2 b (H x), toL2 b y⟫_ℂ = ⟪toL2 b x, toL2 b (H y)⟫_ℂ := fun x y ↦ by
    rw [inner_toL2, inner_toL2, hH]
  have h1 : ⟪toL2 b x, toL2 b (D (D (H x)))⟫_ℂ = ⟪toL2 b (H (D (D x))), toL2 b x⟫_ℂ := by
    rw [← inner_diagonalEnd_left, ← inner_diagonalEnd_left, ← hs]
  have h2 : ⟪toL2 b x, toL2 b (D (H (D x)))⟫_ℂ = ⟪toL2 b (D x), toL2 b (H (D x))⟫_ℂ := by
    rw [← inner_diagonalEnd_left]
  have h3 : (⟪toL2 b x, toL2 b (H (D (D x)))⟫_ℂ).re =
      (⟪toL2 b (H (D (D x))), toL2 b x⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  have h4 : ⁅D, ⁅D, H⁆⁆ x = D (D (H x)) - D (H (D x)) - (D (H (D x)) - H (D (D x))) := by
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, map_sub]
  rw [h4, map_sub, map_sub, map_sub, inner_sub_right, inner_sub_right, inner_sub_right, h1, h2]
  simp only [Complex.sub_re, h3]
  ring

include hH hA in
/-- **Essential self-adjointness from double commutators.** Let `H` be symmetric and bounded from
below, and let `χ_i` be functions of finite support with values in `[-1, 1]` that tend to `1`
pointwise, with `‖[χ_i, [χ_i, H]]‖ ≤ C_i → 0`. Then the closure of `H` is self-adjoint. -/
theorem isSelfAdjoint_closure_of_double_commutators {ι : Type*} {l : Filter ι} [l.NeBot]
    {χ : ι → κ → ℝ} (hχ : ∀ i, (Function.support (χ i)).Finite) (h1 : ∀ i k, |χ i k| ≤ 1)
    (hlim : ∀ k, Tendsto (fun i ↦ χ i k) l (𝓝 1)) {C : ι → ℝ} (hC : Tendsto C l (𝓝 0))
    (hcomm : ∀ i, IsL2Bounded b ⁅diagonalEnd b fun k ↦ (χ i k : ℂ),
      ⁅diagonalEnd b fun k ↦ (χ i k : ℂ), H⁆⁆ (C i)) :
    IsSelfAdjoint (operatorOn (toL2 b) H).closure := by
  refine isSelfAdjoint_closure_of_energy_cutoffs (denseRange_toL2 b)
    (fun x y ↦ by rw [inner_toL2, inner_toL2, hH]) hA (fun i ↦ cutoffMap b (χ i) (hχ i))
    (fun i ↦ inner_cutoffMap (hχ i)) (fun i ↦ continuous_map_cutoffMap (hχ i) (toL2 b))
    (fun i ↦ continuous_map_cutoffMap (hχ i) (toL2 b ∘ₗ H))
    (tendsto_toL2_cutoffMap hχ h1 hlim) (C := fun i ↦ C i / 2)
    (by simpa using hC.div_const 2) fun i x ↦ ?_
  rw [cutoffMap_toL2, cutoffMap_toL2, re_inner_diagonalEnd_apply hH]
  have h2 := (abs_le.mp ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) (toL2 b x)
    (toL2 b (⁅diagonalEnd b fun k ↦ (χ i k : ℂ), ⁅diagonalEnd b fun k ↦ (χ i k : ℂ), H⁆⁆ x))).trans
      (mul_le_mul_of_nonneg_left (hcomm i x) (norm_nonneg _))))).1
  nlinarith [h2]

/-! ### Length functions -/

section Blocks

variable {B : Type*} (π : κ → B) {Γ : Type*} (comp : B → Γ) {a : B → B → ℝ}
  (ha0 : ∀ β' β, 0 ≤ a β' β) (hsymm : ∀ β' β, a β' β = a β β')
  (ha : ∀ β' β, β' ≠ β → ∀ x, ‖toL2 b (blockPart b π β' (H (blockPart b π β x)))‖ ≤
    a β' β * ‖toL2 b x‖)
  (hcomp : ∀ β' β, a β' β ≠ 0 → comp β' = comp β)

include hH hA ha0 hsymm ha hcomp in
/-- **Essential self-adjointness of a matrix bounded from below, from a length function, for
blocks.** Let the block of the symmetric operator `H ≥ -A` from `β` to `β' ≠ β` have norm at most
`a β' β = a β β'`, and be zero if `β` and `β'` are in different components. Let `ℓ` be a function of
the blocks with finitely many configurations below every level in each component, and
`Σ_{β'} a β' β |ℓ β' - ℓ β|² ≤ c` for every `β`. Then the closure of `H` is self-adjoint. -/
theorem isSelfAdjoint_closure_of_blockLength_sq (ℓ : B → ℝ)
    (hfin : ∀ γ R, {k | comp (π k) = γ ∧ ℓ (π k) ≤ R}.Finite) {c : ℝ}
    (hsum : ∀ β (s : Finset B), ∑ β' ∈ s, a β' β * |ℓ β' - ℓ β| ^ 2 ≤ c) :
    IsSelfAdjoint (operatorOn (toL2 b) H).closure := by
  classical
  obtain ⟨χ, hsupp, h1, hlim, hlip⟩ := exists_cutoffs_of_length π comp ℓ hfin
  have hn : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n ↦ by positivity
  refine isSelfAdjoint_closure_of_double_commutators hH hA (l := atTop) (χ := fun i k ↦ χ i (π k))
    hsupp (fun i k ↦ h1 i (π k)) (fun k ↦ hlim (π k))
    (C := fun i ↦ max c 0 / ((i.1 : ℝ) + 1) * (1 / ((i.1 : ℝ) + 1)))
    (by
      have h2 := (tendsto_div_fst_add_one (Γ := Γ) (max c 0)).mul
        (tendsto_div_fst_add_one (Γ := Γ) 1)
      rwa [mul_zero] at h2) fun i ↦ ?_
  have hw : ∀ β (s : Finset B), ∑ β' ∈ s, a β' β * (|ℓ β' - ℓ β| / (i.1 + 1)) ^ 2 ≤
      max c 0 / (i.1 + 1) * (1 / (i.1 + 1)) := fun β s ↦ by
    have h2 : ∀ β', a β' β * (|ℓ β' - ℓ β| / (i.1 + 1)) ^ 2 =
        a β' β * |ℓ β' - ℓ β| ^ 2 * (1 / (i.1 + 1) * (1 / (i.1 + 1))) := fun β' ↦ by ring
    rw [Finset.sum_congr rfl fun β' _ ↦ h2 β', ← Finset.sum_mul, div_eq_mul_one_div (max c 0),
      mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hsum β s).trans (le_max_left _ _))
      (by have := hn i.1; positivity)
  refine isL2Bounded_of_blocks π (w := fun β' β ↦ a β' β * (|ℓ β' - ℓ β| / (i.1 + 1)) ^ 2)
    (fun β' β ↦ mul_nonneg (ha0 _ _) (sq_nonneg _))
    (mul_nonneg (div_nonneg (le_max_right _ _) (hn _).le) (by have := hn i.1; positivity))
    (fun β' β x ↦ ?_) (fun β' s ↦ ?_) hw
  · set D := diagonalEnd b fun k ↦ (χ i (π k) : ℂ) with hD
    have hl : ∀ y, blockPart b π β' (D y) = (χ i β' : ℂ) • blockPart b π β' y :=
      blockPart_diagonalEnd π (fun β ↦ (χ i β : ℂ)) β'
    have hr : D (blockPart b π β x) = (χ i β : ℂ) • blockPart b π β x :=
      diagonalEnd_blockPart π (fun β ↦ (χ i β : ℂ)) β x
    have h2 : blockPart b π β' (⁅D, ⁅D, H⁆⁆ (blockPart b π β x)) =
        (((χ i β - χ i β') ^ 2 : ℝ) : ℂ) • blockPart b π β' (H (blockPart b π β x)) := by
      simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, map_sub, hl, hr, map_smul,
        smul_smul, ← sub_smul]
      congr 1
      push_cast
      ring
    rw [h2, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rcases eq_or_ne β' β with rfl | hne
    · simp
    have h3 := ha β' β hne (blockPart b π β x)
    rw [blockPart_blockPart] at h3
    rcases eq_or_ne (a β' β) 0 with h0 | h0
    · rw [h0, zero_mul] at h3
      rw [h0, zero_mul, zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h3
    have h4 : (χ i β - χ i β') ^ 2 ≤ (|ℓ β' - ℓ β| / (i.1 + 1)) ^ 2 :=
      sq_le_sq.mpr ((hlip i β' β (hcomp β' β h0)).trans (le_abs_self _))
    calc _ ≤ (|ℓ β' - ℓ β| / (i.1 + 1)) ^ 2 * (a β' β * ‖toL2 b (blockPart b π β x)‖) := by gcongr
      _ = _ := by ring
  · refine le_of_eq_of_le (Finset.sum_congr rfl fun β _ ↦ ?_) (hw β' s)
    rw [hsymm, abs_sub_comm]

include hH hA ha0 hsymm ha hcomp in
/-- **Essential self-adjointness of a matrix bounded from below, for blocks of quadratic growth.**
Let `K ≥ 1` be a function of the blocks with finitely many configurations below every level in each
component. Let the block of the symmetric operator `H ≥ -A` from `β` to `β' ≠ β` have norm at most
`a β' β = a β β'`, let `|K β' - K β| ≤ d` where `a β' β ≠ 0`, and `Σ_{β' ≠ β} a β' β ≤ c (K β)²`.
Then the closure of `H` is self-adjoint. -/
theorem isSelfAdjoint_closure_of_blockQuadratic (K : B → ℝ) (hK : ∀ β, 1 ≤ K β)
    (hfin : ∀ γ R, {k | comp (π k) = γ ∧ K (π k) ≤ R}.Finite) {c d : ℝ}
    (hd : ∀ β' β, a β' β ≠ 0 → |K β' - K β| ≤ d)
    (hsum : ∀ β (s : Finset B), β ∉ s → ∑ β' ∈ s, a β' β ≤ c * K β ^ 2) :
    IsSelfAdjoint (operatorOn (toL2 b) H).closure := by
  classical
  have hK0 : ∀ β, 0 < K β := fun β ↦ zero_lt_one.trans_le (hK β)
  refine isSelfAdjoint_closure_of_blockLength_sq hH hA π comp ha0 hsymm ha hcomp
    (fun β ↦ Real.log (K β)) (fun γ R ↦ (hfin γ (Real.exp R)).subset fun k hk ↦
      ⟨hk.1, (Real.log_le_iff_le_exp (hK0 _)).mp hk.2⟩) (c := c * (|d| * (1 + |d|)) ^ 2)
    fun β s ↦ ?_
  have h1 : ∀ β', a β' β * |Real.log (K β') - Real.log (K β)| ^ 2 ≤
      a β' β * (|d| * (1 + |d|) / K β) ^ 2 := fun β' ↦ by
    rcases eq_or_ne (a β' β) 0 with h0 | h0
    · rw [h0, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
        (abs_log_sub_log_le (hK β) (hK β') ((hd β' β h0).trans (le_abs_self d))) 2) (ha0 _ _)
  calc _ = ∑ β' ∈ s.erase β, a β' β * |Real.log (K β') - Real.log (K β)| ^ 2 := by
        refine (Finset.sum_subset (Finset.erase_subset _ _) fun β' h2 h3 ↦ ?_).symm
        have h4 : β' = β := by
          by_contra h
          exact h3 (Finset.mem_erase.mpr ⟨h, h2⟩)
        rw [h4, sub_self, abs_zero, zero_pow two_ne_zero, mul_zero]
    _ ≤ (∑ β' ∈ s.erase β, a β' β) * (|d| * (1 + |d|) / K β) ^ 2 := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun β' _ ↦ h1 β'
    _ ≤ c * K β ^ 2 * (|d| * (1 + |d|) / K β) ^ 2 :=
        mul_le_mul_of_nonneg_right (hsum β _ (Finset.notMem_erase _ _)) (sq_nonneg _)
    _ = _ := by
        have := (hK0 β).ne'
        field_simp

end Blocks

/-! ### Matrix elements -/

section Entries

variable {Γ : Type*} (comp : κ → Γ)
  (hcomp : ∀ k j, b.repr (H (b k)) j ≠ 0 → comp j = comp k)

include hH hA hcomp in
/-- **Essential self-adjointness of a matrix bounded from below, from a length function.** Let `ℓ`
be a function of the configurations with finite level sets in each component, and
`Σ_j |H_jk| |ℓ_j - ℓ_k|² ≤ c` for every `k`. Then the closure of the symmetric operator `H ≥ -A` is
self-adjoint. -/
theorem isSelfAdjoint_closure_of_length_sq (ℓ : κ → ℝ)
    (hfin : ∀ γ R, {k | comp k = γ ∧ ℓ k ≤ R}.Finite) {c : ℝ}
    (hsum : ∀ k (s : Finset κ), ∑ j ∈ s, ‖b.repr (H (b k)) j‖ * |ℓ j - ℓ k| ^ 2 ≤ c) :
    IsSelfAdjoint (operatorOn (toL2 b) H).closure :=
  isSelfAdjoint_closure_of_blockLength_sq hH hA id comp (a := fun j k ↦ ‖b.repr (H (b k)) j‖)
    (fun _ _ ↦ norm_nonneg _) (norm_repr_comm hH) (fun j k _ ↦ norm_blockPart_id_le j k)
    (fun j k h ↦ hcomp k j (norm_ne_zero_iff.mp h)) ℓ hfin hsum

include hH hA hcomp in
/-- **Essential self-adjointness of a matrix bounded from below, for a quadratic growth of the
off-diagonal entries.** Let `K ≥ 1` be a function of the configurations with finite level sets in
each component, `|K_j - K_k| ≤ d` if `H_jk ≠ 0`, and `Σ_{j ≠ k} |H_jk| ≤ c K_k²` for every `k`. Then
the closure of the symmetric operator `H ≥ -A` is self-adjoint. -/
theorem isSelfAdjoint_closure_of_quadratic (K : κ → ℝ) (hK : ∀ k, 1 ≤ K k)
    (hfin : ∀ γ R, {k | comp k = γ ∧ K k ≤ R}.Finite) {c d : ℝ}
    (hd : ∀ k j, b.repr (H (b k)) j ≠ 0 → |K j - K k| ≤ d)
    (hsum : ∀ k (s : Finset κ), k ∉ s → ∑ j ∈ s, ‖b.repr (H (b k)) j‖ ≤ c * K k ^ 2) :
    IsSelfAdjoint (operatorOn (toL2 b) H).closure :=
  isSelfAdjoint_closure_of_blockQuadratic hH hA id comp (a := fun j k ↦ ‖b.repr (H (b k)) j‖)
    (fun _ _ ↦ norm_nonneg _) (norm_repr_comm hH) (fun j k _ ↦ norm_blockPart_id_le j k)
    (fun j k h ↦ hcomp k j (norm_ne_zero_iff.mp h)) K hK hfin
    (fun j k h ↦ hd k j (norm_ne_zero_iff.mp h)) hsum

omit hcomp in
/-- **A real diagonal operator plus adjoint pairs of monomial operators of quadratic growth is
essentially self-adjoint if it is bounded from below.** Let `H = ω + Σ_j (A_j + A_j†)` with finitely
many `j`, `ω` a real function of the configurations, and `A_j b_k = a_j(k) b_{σ_j k}`. Let `K ≥ 1`
be a function of the configurations with finite level sets in each component, and let, for every
`j`, `A_j` preserve the components, change `K` by at most `d_j`, and `|a_j(k)| ≤ c_j K(k)²`. If
`⟨x, H x⟩ ≥ -A ‖x‖²` for the finite combinations `x`, the closure of `H` is self-adjoint. -/
theorem isSelfAdjoint_closure_of_adjointPairs_quadratic {ι : Type*} [Fintype ι] {ω : κ → ℝ}
    {A₁ A₂ : ι → Module.End ℂ M} {a a' : ι → κ → ℂ} {σ σ' : ι → κ → κ}
    (h : ∀ i, IsAdjointPair b (A₁ i) (A₂ i) (a i) (a' i) (σ i) (σ' i))
    (hcomp : ∀ i k, a i k ≠ 0 → comp (σ i k) = comp k) (K : κ → ℝ) (hK : ∀ k, 1 ≤ K k)
    (hfin : ∀ γ R, {k | comp k = γ ∧ K k ≤ R}.Finite) {c d : ι → ℝ}
    (hd : ∀ i k, a i k ≠ 0 → |K (σ i k) - K k| ≤ d i) (hc : ∀ i k, ‖a i k‖ ≤ c i * K k ^ 2)
    (hH : H = diagonalEnd b (fun k ↦ (ω k : ℂ)) + ∑ i, (A₁ i + A₂ i)) {A : ℝ}
    (hA : ∀ x, -A * ‖toL2 b x‖ ^ 2 ≤ (⟪toL2 b x, toL2 b (H x)⟫_ℂ).re) :
    IsSelfAdjoint (operatorOn (toL2 b) H).closure := by
  obtain ⟨h1, h2, C, D, h3, h4⟩ := exists_entries_of_adjointPairs comp h hcomp hK 2 hd hc hH
  exact isSelfAdjoint_closure_of_quadratic h1 hA comp h2 K hK hfin h3 h4

end Entries

end ManyBody

end
