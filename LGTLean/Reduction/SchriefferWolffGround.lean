/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.CommonEigenvector
import LGTLean.Net.Feshbach.SecondOrderEigenvalues
import LGTLean.Reduction.SchriefferWolff
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# The effective Hamiltonian on the unviolated subspace, and its ground state

Let `H = λ N + V`, `N = Σ_n h_n`, `V = Σ_k V_k` be local terms in the sense of
`LGT.SchriefferWolff.LocalTerms` on a finite-dimensional space, with every `h_n` having its
eigenvalues in `ℕ`, and let `K = ⋂_n ker h_n` be the unviolated subspace. `LGT.SchriefferWolff`
gives a unitary `U` with `U H U* = λ N + 𝒟(V) + T₂ + R` and a small `R`. This file identifies the
right side on `K` and decides when its ground state lies in `K`.

* If `V` has no matrix elements within `K`, then `𝒟(V)` vanishes on `K` and `T₂` is there the
  second-order effective Hamiltonian `-P V R V P` of `LGT.Feshbach.effective`
  (`secondOrder_apply_of_mem`).
* If every `V_k` changes some `h_n`, and takes `ker h_n` into its orthogonal complement for each
  `n ∈ Y_k` (`IsOffDiagonal`), then `|⟨x, 𝒟(V) x⟩| ≤ z J ⟨x, N x⟩`, and `T₂` differs from
  `T̃ = Σ_{(k,l)} 𝒟(B_{kl}) P_{Y_k ∪ Y_l}` by at most `4 z² s J ⟨x, N x⟩`, `s = π J / (2 λ)`.
  Both are relative bounds: a term contributes only where something near it is violated. `T̃`
  commutes with every charge that vanishes with the `h_n`.
* It remains to compare `T̃` with `T₂` on `K`. This needs a hypothesis. It is that violations can be
  repaired (`Repairable`): a common eigenvector `x` of the charges is taken to `K` by an isometry
  `W` that commutes with all `V_k` and with those `h_n` that do not see a violation in `x`. Then
  `⟨W x, T₂ W x⟩ ≤ ⟨x, T̃ x⟩`: pairs of terms away from the violations contribute equally, and the
  terms near them, which `T̃` leaves out in `x`, contribute to the left side the second-order energy
  of their own sum, which is not positive.

Hence `λ N + 𝒟(V) + T₂` attains its lowest eigenvalue on `K` as soon as
`z J + 2 π z² J² / λ ≤ λ`, whatever the number of terms (`LocalTerms.le_re_inner_of_repairable`).
Without a hypothesis of this kind the bounds here do not decide where the ground state lies: the
second-order energy is extensive, and the vectors compatible with a violation may differ from those
of `K` far away from it.

This file states no gauge theory, and belongs in QICLean with `LGT.SchriefferWolff`.

Source: the application is the effective Hamiltonian of the ground sector of a Gauss-law penalty,
arXiv:1503.02312, `eq:HG`, lines 1749–1760. The role of the last statement is that of Lemma
`lemma:new` (line 1557) and Corollary `corol:overall` (line 1707) of Bravyi, DiVincenzo and Loss,
arXiv:1105.0675: a sum of block-diagonal local terms, weak against the gap of `H₀`, has a ground
state in the unexcited subspace. There `H₀` is a sum of terms on single spins, and excited spins are
returned to their ground states one by one (lines 1601–1620). A violated Gauss law cannot be
removed at one vertex without changing its neighbours, so that argument is not available, and
`Repairable` is a hypothesis which that lemma does not have.

## Main definitions

* `LGT.SchriefferWolff.kernelOn`, `LGT.SchriefferWolff.kernelProj` — the vectors not violated in a
  set of terms, and the projection `P_F` onto them.
* `LGT.SchriefferWolff.IsPenalty`, `LGT.SchriefferWolff.IsOffDiagonal`,
  `LGT.SchriefferWolff.Repairable` — the hypotheses.

## Main results

* `LGT.SchriefferWolff.IsPenalty.periodic`,
  `LGT.SchriefferWolff.IsPenalty.norm_sub_kernelProj_sq_le` — `exp (2π i N) = 1`, and the gap
  `‖x - P_F x‖² ≤ Σ_{n ∈ F} ⟨x, h_n x⟩`.
* `LGT.SchriefferWolff.average_apply_of_mem`, `LGT.SchriefferWolff.secondOrder_apply_of_mem`,
  `LGT.SchriefferWolff.re_inner_secondOrder_of_mem` — `𝒟(V)` and `T₂` on `K`.
* `LGT.SchriefferWolff.LocalTerms.abs_re_inner_average_le` — `𝒟(V)` is bounded by the penalty.
* `LGT.SchriefferWolff.LocalTerms.le_re_inner_of_repairable` — the ground state of the second-order
  Hamiltonian is unviolated.
-/

namespace LGT

namespace SchriefferWolff

open Module.End ContinuousLinearMap Submodule PeriodicAverage

open scoped InnerProductSpace Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-! ### Quadratic forms and common eigenvectors -/

section Common

/-- A symmetric operator whose eigenvalues are all at least `a` has a quadratic form at least
`a ‖x‖²`. -/
theorem le_re_inner_of_forall_hasEigenvalue {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {T : F →ₗ[ℂ] F} (hT : T.IsSymmetric) {a : ℝ}
    (h : ∀ μ : ℝ, HasEigenvalue T (μ : ℂ) → a ≤ μ) (x : F) :
    a * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℂ F) with h0 | hpos
  · have := Module.finrank_zero_iff.mp h0
    rw [Subsingleton.elim x 0]
    simp
  set j : Fin (Module.finrank ℂ F) := ⟨Module.finrank ℂ F - 1, by omega⟩
  have hj : Set.Iic j = Set.univ :=
    Set.eq_univ_of_forall fun i ↦ Fin.le_def.mpr (by simp only [j]; omega)
  have hx : x ∈ span ℂ (hT.eigenvectorBasis rfl '' Set.Iic j) := by
    rw [hj, Set.image_univ, ← OrthonormalBasis.coe_toBasis, Module.Basis.span_eq]
    exact mem_top
  refine le_trans ?_ (Feshbach.le_re_inner_apply_of_mem_span_Iic hT rfl j hx)
  exact mul_le_mul_of_nonneg_right (h _ (hT.hasEigenvalue_eigenvalues rfl j)) (sq_nonneg _)

/-- **A lower bound on common eigenvectors is a lower bound of the form.** Let the symmetric `T`
commute with the commuting symmetric `c_i`, and let `W` be invariant under all of them. If every
common eigenvector of `T` and the `c_i` in `W` has `T`-eigenvalue at least `a`, then
`⟨x, T x⟩ ≥ a ‖x‖²` on `W`. -/
theorem le_re_inner_of_common_eigenvector {ι : Type*} [Finite ι] {T : Module.End ℂ E}
    (hT : T.IsSymmetric) {c : ι → Module.End ℂ E} (hc : ∀ i, (c i).IsSymmetric)
    (hcc : ∀ i j, Commute (c i) (c j)) (hcT : ∀ i, Commute (c i) T) {W : Submodule ℂ E}
    (hWT : ∀ x ∈ W, T x ∈ W) (hWc : ∀ i, ∀ x ∈ W, c i x ∈ W) {a : ℝ}
    (h : ∀ x ∈ W, x ≠ 0 → ∀ (μ : ℝ) (t : ι → ℝ), T x = (μ : ℂ) • x →
      (∀ i, c i x = (t i : ℂ) • x) → a ≤ μ) {x : E} (hx : x ∈ W) :
    a * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ := by
  have key := le_re_inner_of_forall_hasEigenvalue (hT.restrict_invariant hWT) (a := a)
    (fun μ hμ ↦ ?_) ⟨x, hx⟩
  · exact key
  obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
  have hw1 : T (w : E) = (μ : ℂ) • (w : E) := congrArg Subtype.val hw.apply_eq_smul
  have hw0 : (w : E) ≠ 0 := fun h0 ↦ hw.2 (Subtype.ext h0)
  have hmem : (w : E) ∈ W ⊓ eigenspace T (μ : ℂ) := ⟨w.property, mem_eigenspace_iff.mpr hw1⟩
  obtain ⟨y, hy, hy0, t, ht⟩ := exists_forall_apply_eq_smul_of_commute hc hcc
    (W := W ⊓ eigenspace T (μ : ℂ)) (fun i z hz ↦ ⟨hWc i z hz.1, mem_eigenspace_iff.mpr (by
      rw [← mul_apply_eq_comp, ← (hcT i).eq, mul_apply_eq_comp,
        mem_eigenspace_iff.mp hz.2, map_smul])⟩) hmem hw0
  exact h y hy.1 hy0 μ t (mem_eigenspace_iff.mp hy.2) ht

end Common

/-! ### The unviolated subspaces -/

section Kernel

variable {ι : Type*} (h : ι → E →L[ℂ] E)

/-- The vectors on which the terms `h_n`, `n ∈ F`, vanish. -/
def kernelOn (F : Finset ι) : Submodule ℂ E :=
  ⨅ n ∈ F, LinearMap.ker (h n : E →ₗ[ℂ] E)

variable {h}

omit [FiniteDimensional ℂ E] in
theorem mem_kernelOn {F : Finset ι} {x : E} : x ∈ kernelOn h F ↔ ∀ n ∈ F, h n x = 0 := by
  simp [kernelOn, Submodule.mem_iInf]

variable (h) in
/-- The orthogonal projection onto the vectors on which the terms `h_n`, `n ∈ F`, vanish. -/
noncomputable def kernelProj (F : Finset ι) : E →L[ℂ] E :=
  (kernelOn h F).starProjection

/-- **The terms of `N`**: commuting self-adjoint operators with eigenvalues in `ℕ`. -/
structure IsPenalty (h : ι → E →L[ℂ] E) : Prop where
  /-- The terms are symmetric. -/
  isSymmetric : ∀ n, (h n : E →ₗ[ℂ] E).IsSymmetric
  /-- The terms commute. -/
  commute : ∀ m n, Commute (h m) (h n)
  /-- The eigenvalues are natural numbers. -/
  exists_nat : ∀ n (μ : ℝ), HasEigenvalue (h n : E →ₗ[ℂ] E) (μ : ℂ) → ∃ m : ℕ, μ = m

namespace IsPenalty

variable [Finite ι] (H : IsPenalty h)
include H

omit [Finite ι] [FiniteDimensional ℂ E] in
theorem commute_apply (m n : ι) (x : E) : h m (h n x) = h n (h m x) :=
  congrArg (fun X : E →L[ℂ] E ↦ X x) (H.commute m n).eq

omit [Finite ι] [FiniteDimensional ℂ E] in
private theorem apply_mem_kernelOn (F : Finset ι) (m : ι) {x : E} (hx : x ∈ kernelOn h F) :
    h m x ∈ kernelOn h F :=
  mem_kernelOn.mpr fun n hn ↦ by rw [H.commute_apply, mem_kernelOn.mp hx n hn, map_zero]

omit [Finite ι] [FiniteDimensional ℂ E] in
private theorem apply_mem_orthogonal (F : Finset ι) (m : ι) {x : E} (hx : x ∈ (kernelOn h F)ᗮ) :
    h m x ∈ (kernelOn h F)ᗮ := fun y hy ↦ by
  have := H.isSymmetric m y x
  rw [ContinuousLinearMap.coe_coe] at this
  rw [← this]
  exact hx _ (H.apply_mem_kernelOn F m hy)

/-- **A violation costs at least one**: `‖x‖² ≤ Σ_{n ∈ F} ⟨x, h_n x⟩` for `x` orthogonal to the
common kernel of the `h_n`, `n ∈ F`. -/
theorem norm_sq_le_of_mem_orthogonal (F : Finset ι) {x : E} (hx : x ∈ (kernelOn h F)ᗮ) :
    ‖x‖ ^ 2 ≤ ∑ n ∈ F, RCLike.re ⟪x, h n x⟫_ℂ := by
  have hsum : ∀ y : E, (∑ n ∈ F, (h n : E →ₗ[ℂ] E)) y = ∑ n ∈ F, h n y := fun y ↦ by
    simp [LinearMap.sum_apply]
  have hT : (∑ n ∈ F, (h n : E →ₗ[ℂ] E)).IsSymmetric := fun y z ↦ by
    rw [hsum, hsum, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun n _ ↦ H.isSymmetric n y z
  have hcl : ∀ m n, Commute (h m : E →ₗ[ℂ] E) (h n : E →ₗ[ℂ] E) := fun m n ↦
    LinearMap.ext fun y ↦ H.commute_apply m n y
  have key := le_re_inner_of_common_eigenvector hT (c := fun n ↦ (h n : E →ₗ[ℂ] E))
    H.isSymmetric hcl (fun i ↦ Commute.sum_right _ _ _ fun n _ ↦ hcl i n)
    (W := (kernelOn h F)ᗮ) (a := 1) (fun y hy ↦ ?_) (fun i y hy ↦ H.apply_mem_orthogonal F i hy)
    (fun y hy hy0 μ t hμ ht ↦ ?_) hx
  · rw [hsum, inner_sum, map_sum, one_mul] at key
    exact key
  · rw [hsum]
    exact sum_mem fun n _ ↦ H.apply_mem_orthogonal F n hy
  · have hm : ∀ n, ∃ m : ℕ, t n = m := fun n ↦
      H.exists_nat n (t n) (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr (ht n), hy0⟩)
    choose m hm using hm
    have hsm : μ = ∑ n ∈ F, t n := by
      have h1 : (μ : ℂ) • y = (∑ n ∈ F, (t n : ℂ)) • y := by
        rw [← hμ, hsum, Finset.sum_smul]
        exact Finset.sum_congr rfl fun n _ ↦ ht n
      have h2 := smul_left_injective ℂ hy0 h1
      exact_mod_cast h2
    by_contra hlt
    rw [not_le, hsm] at hlt
    have hz : ∀ n ∈ F, m n = 0 := by
      have h3 : ∑ n ∈ F, m n < 1 := by
        have : ((∑ n ∈ F, m n : ℕ) : ℝ) < 1 := by
          push_cast
          simpa only [hm] using hlt
        exact_mod_cast this
      exact Finset.sum_eq_zero_iff.mp (by omega)
    refine hy0 (inner_self_eq_zero (𝕜 := ℂ) |>.mp (hy y (mem_kernelOn.mpr fun n hn ↦ ?_)))
    have := ht n
    rw [hm, hz n hn] at this
    simpa using this

/-- `‖x - P_F x‖² ≤ Σ_{n ∈ F} ⟨x, h_n x⟩`, with `P_F` the projection onto the common kernel. -/
theorem norm_sub_kernelProj_sq_le (F : Finset ι) (x : E) :
    ‖x - kernelProj h F x‖ ^ 2 ≤ ∑ n ∈ F, RCLike.re ⟪x, h n x⟫_ℂ := by
  refine (H.norm_sq_le_of_mem_orthogonal F
    ((kernelOn h F).sub_starProjection_mem_orthogonal x)).trans_eq ?_
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hP : h n ((kernelOn h F).starProjection x) = 0 :=
    mem_kernelOn.mp ((kernelOn h F).starProjection_apply_mem x) n hn
  have h1 : ⟪(kernelOn h F).starProjection x, h n x⟫_ℂ = 0 := by
    have := H.isSymmetric n ((kernelOn h F).starProjection x) x
    simp only [ContinuousLinearMap.coe_coe] at this
    rw [← this, hP, inner_zero_left]
  rw [map_sub, hP, sub_zero, inner_sub_left, h1, sub_zero]

theorem re_inner_nonneg (n : ι) (x : E) : 0 ≤ RCLike.re ⟪x, h n x⟫_ℂ := by
  have := H.norm_sub_kernelProj_sq_le {n} x
  rw [Finset.sum_singleton] at this
  exact (sq_nonneg _).trans this

theorem mem_kernelOn_of_sum_eq_zero {F : Finset ι} {x : E} (hx : ∑ n ∈ F, h n x = 0) :
    x ∈ kernelOn h F := by
  have h1 := H.norm_sub_kernelProj_sq_le F x
  rw [← map_sum, ← inner_sum, hx, inner_zero_right, map_zero] at h1
  have h2 : x - kernelProj h F x = 0 := by
    rw [← norm_eq_zero]
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (sq_nonneg _))
  rw [sub_eq_zero.mp h2]
  exact (kernelOn h F).starProjection_apply_mem x

variable [CompleteSpace E]

/-- **An operator commuting with `Σ_{n ∈ F} h_n` commutes with the projection `P_F`.** -/
theorem commute_kernelProj {F : Finset ι} {X : E →L[ℂ] E} (hX : Commute X (∑ n ∈ F, h n)) :
    Commute X (kernelProj h F) := by
  set P := kernelProj h F
  have hself : ∀ n, IsSelfAdjoint (h n) := fun n ↦
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mpr (H.isSymmetric n)
  have hinv : ∀ Z : E →L[ℂ] E, Commute Z (∑ n ∈ F, h n) → P * Z * P = Z * P := fun Z hZ ↦ by
    ext x
    have hPx : P x ∈ kernelOn h F := (kernelOn h F).starProjection_apply_mem x
    refine starProjection_eq_self_iff.mpr (H.mem_kernelOn_of_sum_eq_zero ?_)
    have h1 : (∑ n ∈ F, h n) (Z (P x)) = Z ((∑ n ∈ F, h n) (P x)) :=
      (congrArg (fun X : E →L[ℂ] E ↦ X (P x)) hZ.eq).symm
    rw [_root_.sum_apply, _root_.sum_apply] at h1
    refine h1.trans ?_
    rw [Finset.sum_eq_zero fun n hn ↦ mem_kernelOn.mp hPx n hn, map_zero]
  have hsP : star P = P := (isSelfAdjoint_starProjection (kernelOn h F)).star_eq
  have hXs : Commute (star X) (∑ n ∈ F, h n) := by
    have h1 := hX.star_star
    rwa [(isSelfAdjoint_sum F fun n _ ↦ hself n).star_eq] at h1
  have h1 := hinv X hX
  have h2 := congrArg star (hinv (star X) hXs)
  simp only [star_mul, star_star, hsP, ← mul_assoc] at h2
  exact h1.symm.trans h2

/-- `P_F` commutes with every term. -/
theorem commute_h_kernelProj (F : Finset ι) (n : ι) : Commute (h n) (kernelProj h F) :=
  H.commute_kernelProj (Commute.sum_right _ _ _ fun m _ ↦ H.commute n m)

omit H [Finite ι] [CompleteSpace E] in
theorem h_mul_kernelProj {F : Finset ι} {n : ι} (hn : n ∈ F) : h n * kernelProj h F = 0 := by
  ext x
  exact mem_kernelOn.mp ((kernelOn h F).starProjection_apply_mem x) n hn

omit [CompleteSpace E] in
/-- **An operator preserving `P_F` differs from its restriction to `ran P_F` by the violations in
`F`**: if `X` commutes with `P_F` and `‖X‖ ≤ c`, then
`|⟨x, X x⟩ - ⟨x, X P_F x⟩| ≤ c Σ_{n ∈ F} ⟨x, h_n x⟩`. -/
theorem abs_re_inner_sub_le {F : Finset ι} {X : E →L[ℂ] E} (hX : Commute X (kernelProj h F))
    {c : ℝ} (hc : 0 ≤ c) (hXc : ‖X‖ ≤ c) (x : E) :
    |RCLike.re ⟪x, X x⟫_ℂ - RCLike.re ⟪x, X (kernelProj h F x)⟫_ℂ| ≤
      c * ∑ n ∈ F, RCLike.re ⟪x, h n x⟫_ℂ := by
  set P := kernelProj h F
  set w := x - P x with hw
  have hPP : ∀ y, P (P y) = P y := fun y ↦
    starProjection_eq_self_iff.mpr ((kernelOn h F).starProjection_apply_mem y)
  have hPw : P w = 0 := by rw [hw, map_sub, hPP, sub_self]
  have h0 : ⟪P x, X w⟫_ℂ = 0 := by
    have h1 : ⟪P x, X w⟫_ℂ = ⟪x, P (X w)⟫_ℂ :=
      (kernelOn h F).inner_starProjection_left_eq_right x (X w)
    have h2 : P (X w) = X (P w) := (congrArg (fun Z : E →L[ℂ] E ↦ Z w) hX.eq).symm
    rw [h1, h2, hPw, map_zero, inner_zero_right]
  have e : RCLike.re ⟪x, X x⟫_ℂ - RCLike.re ⟪x, X (P x)⟫_ℂ = RCLike.re ⟪w, X w⟫_ℂ := by
    rw [← map_sub, ← inner_sub_right, ← map_sub, ← hw]
    conv_lhs => rw [show x = P x + w by rw [hw]; abel]
    rw [inner_add_left, h0, zero_add]
  rw [e]
  calc |RCLike.re ⟪w, X w⟫_ℂ| ≤ ‖w‖ * ‖X w‖ :=
        (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖w‖ * (c * ‖w‖) := by
        gcongr
        exact X.le_of_opNorm_le hXc w
    _ = c * ‖w‖ ^ 2 := by ring
    _ ≤ _ := by
        gcongr
        exact H.norm_sub_kernelProj_sq_le F x

end IsPenalty

end Kernel

/-! ### One perturbation: the second-order term on the kernel of `N` -/

section One

variable [CompleteSpace E] {N V : E →L[ℂ] E} {lam : ℝ} {K : Submodule ℂ E}

omit [FiniteDimensional ℂ E] in
private theorem inner_apply_left {X : E →L[ℂ] E} (hX : IsSelfAdjoint X) (x y : E) :
    ⟪X x, y⟫_ℂ = ⟪x, X y⟫_ℂ :=
  (isSelfAdjoint_iff_isSymmetric.mp hX) x y

omit [FiniteDimensional ℂ E] in
private theorem inner_apply_left_skew {X : E →L[ℂ] E} (hX : star X = -X) (x y : E) :
    ⟪X x, y⟫_ℂ = -⟪x, X y⟫_ℂ := by
  have h1 : ⟪x, star X y⟫_ℂ = ⟪X x, y⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [← h1, hX, _root_.neg_apply, inner_neg_right]

/-- **On `K = ker N` the average is the compression**: `𝒟(X) x = P X x` for `x ∈ K`. -/
theorem average_apply_of_mem (hN : IsSelfAdjoint N)
    (hper : NormedSpace.exp ((2 * π) • (Complex.I • N)) = 1) (hK : ∀ x, x ∈ K ↔ N x = 0)
    (X : E →L[ℂ] E) {x : E} (hx : x ∈ K) : average N X x = K.starProjection (X x) := by
  set P := K.starProjection
  have hNP : N * P = 0 := by
    ext y
    exact (hK _).mp (K.starProjection_apply_mem y)
  have hPN : P * N = 0 := by
    have h1 := congrArg star hNP
    rwa [star_mul, hN.star_eq, (isSelfAdjoint_starProjection K).star_eq, star_zero] at h1
  have hc : Commute P N := by rw [commute_iff_eq, hNP, hPN]
  have hPx : P x = x := starProjection_eq_self_iff.mpr hx
  have h1 : P (average N X x) = average N X x := starProjection_eq_self_iff.mpr <| (hK _).mpr <| by
    have h2 := congrArg (fun Z : E →L[ℂ] E ↦ Z x) (commute_average_self X hper).eq
    change N (average N X x) = average N X (N x) at h2
    rw [h2, (hK x).mp hx, map_zero]
  have h2 : average N (P * X * P) = P * average N X * P := by
    rw [average_mul_right _ hc, average_mul_left _ hc]
  have h3 : average N (P * X * P) = P * X * P := average_of_commute (by
    rw [commute_iff_eq]
    rw [mul_assoc, hPN, mul_zero, mul_assoc P, ← mul_assoc N, hNP, zero_mul])
  have h4 := congrArg (fun Z : E →L[ℂ] E ↦ Z x) (h2.symm.trans h3)
  change P (average N X (P x)) = P (X (P x)) at h4
  rwa [hPx, h1] at h4

/-- **On `K = ker N` the average vanishes when `V` has no matrix elements within `K`.** -/
theorem average_apply_eq_zero_of_mem (hN : IsSelfAdjoint N)
    (hper : NormedSpace.exp ((2 * π) • (Complex.I • N)) = 1) (hK : ∀ x, x ∈ K ↔ N x = 0)
    (hVK : ∀ x ∈ K, ∀ y ∈ K, ⟪y, V x⟫_ℂ = 0) {x : E} (hx : x ∈ K) : average N V x = 0 := by
  rw [average_apply_of_mem hN hper hK V hx]
  exact (starProjection_apply_eq_zero_iff (K := K)).mpr fun y hy ↦ hVK x hx y hy

/-- `λ N S x = V x` for `x ∈ K = ker N`, when `V` has no matrix elements within `K`. -/
theorem smul_apply_generator_of_mem (hN : IsSelfAdjoint N)
    (hper : NormedSpace.exp ((2 * π) • (Complex.I • N)) = 1) (hl : lam ≠ 0)
    (hK : ∀ x, x ∈ K ↔ N x = 0) (hVK : ∀ x ∈ K, ∀ y ∈ K, ⟪y, V x⟫_ℂ = 0) {x : E} (hx : x ∈ K) :
    lam • N (generator N V lam x) = V x := by
  have h1 := congrArg (fun Z : E →L[ℂ] E ↦ Z x) (lie_generator (V := V) hper hl)
  rw [Ring.lie_def] at h1
  change generator N V lam (lam • N x) - lam • N (generator N V lam x) =
    average N V x - V x at h1
  rw [(hK x).mp hx, smul_zero, map_zero, zero_sub,
    average_apply_eq_zero_of_mem hN hper hK hVK hx, zero_sub, neg_inj] at h1
  exact h1

/-- **The second-order form on `K = ker N`** is `⟨y, T₂ y⟩ = -λ ⟨S y, N S y⟩`, up to its real
part; in particular the second-order term lowers the energy on `K`. -/
theorem re_inner_secondOrder_of_mem (hN : IsSelfAdjoint N) (hV : IsSelfAdjoint V)
    (hper : NormedSpace.exp ((2 * π) • (Complex.I • N)) = 1) (hl : lam ≠ 0)
    (hK : ∀ x, x ∈ K ↔ N x = 0) (hVK : ∀ x ∈ K, ∀ y ∈ K, ⟪y, V x⟫_ℂ = 0) {y : E} (hy : y ∈ K) :
    RCLike.re ⟪y, pairTerm N V V lam y⟫_ℂ =
      -(lam * RCLike.re ⟪generator N V lam y, N (generator N V lam y)⟫_ℂ) := by
  have hD := average_apply_eq_zero_of_mem hN hper hK hVK hy
  have hDs := isSelfAdjoint_average hN hV
  have hNS := smul_apply_generator_of_mem hN hper hl hK hVK hy
  have hS := star_generator (lam := lam) hN hV
  set s := generator N V lam y with hs
  have h1 : pairTerm N V V lam y =
      (1 / 2 : ℝ) • (generator N V lam (V y + average N V y) - (V s + average N V s)) := rfl
  rw [h1, hD, add_zero, inner_smul_right_eq_smul, inner_sub_right, inner_add_right,
    ← inner_apply_left hV, ← inner_apply_left hDs, hD, inner_zero_left, add_zero,
    ← neg_eq_iff_eq_neg.mpr (inner_apply_left_skew hS y (V y)), ← hs, ← hNS]
  have h2 : ⟪lam • N s, s⟫_ℂ = (lam : ℂ) * ⟪s, N s⟫_ℂ := by
    rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, inner_apply_left hN]
  have h3 : ⟪s, lam • N s⟫_ℂ = (lam : ℂ) * ⟪s, N s⟫_ℂ := by
    rw [← Complex.coe_smul, inner_smul_right]
  rw [h2, h3]
  have h4 : (1 / 2 : ℝ) • (-((lam : ℂ) * ⟪s, N s⟫_ℂ) - (lam : ℂ) * ⟪s, N s⟫_ℂ) =
      ((-lam : ℝ) : ℂ) * ⟪s, N s⟫_ℂ := by
    rw [Complex.real_smul]
    push_cast
    ring
  rw [h4]
  have h5 := RCLike.re_ofReal_mul (K := ℂ) (-lam) ⟪s, N s⟫_ℂ
  rw [neg_mul] at h5
  exact h5

/-- **The second-order term is the effective Hamiltonian of `LGT.Feshbach.effective`** on
`K = ker N`: if `R` inverts `λ N` on `V K` inside `Kᗮ` and `V` has no matrix elements within `K`,
then `T₂ x = -P V R V x` for `x ∈ K`. -/
theorem secondOrder_apply_of_mem (hN : IsSelfAdjoint N) (hV : IsSelfAdjoint V)
    (hper : NormedSpace.exp ((2 * π) • (Complex.I • N)) = 1) (hl : lam ≠ 0)
    (hK : ∀ x, x ∈ K ↔ N x = 0) (hVK : ∀ x ∈ K, ∀ y ∈ K, ⟪y, V x⟫_ℂ = 0) {R : E →ₗ[ℂ] E}
    (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ lam • N (R (V x)) = V x) {x : E} (hx : x ∈ K) :
    secondOrder N V lam x = Feshbach.effective K V R x := by
  have hDs := isSelfAdjoint_average hN hV
  have hS := star_generator (lam := lam) hN hV
  have hPx : K.starProjection x = x := starProjection_eq_self_iff.mpr hx
  -- `S y = R V y` up to a vector of `K`
  have hdiff : ∀ y ∈ K, generator N V lam y - R (V y) ∈ K := fun y hy ↦ by
    have h1 := smul_apply_generator_of_mem hN hper hl hK hVK hy
    have h2 : lam • N (generator N V lam y - R (V y)) = 0 := by
      rw [map_sub, smul_sub, h1, (hR y hy).2, sub_self]
    exact (hK _).mpr ((smul_eq_zero.mp h2).resolve_left hl)
  -- `⟨S y, V x⟩ = ⟨R V y, V x⟩ = ⟨V y, R V x⟩`
  have h1 : ∀ y ∈ K, ⟪generator N V lam y, V x⟫_ℂ = ⟪V y, R (V x)⟫_ℂ := fun y hy ↦ by
    have e1 : ⟪generator N V lam y, V x⟫_ℂ = ⟪R (V y), V x⟫_ℂ := by
      rw [← sub_eq_zero, ← inner_sub_left]
      exact hVK x hx _ (hdiff y hy)
    rw [e1]
    conv_lhs => rw [← (hR x hx).2]
    conv_rhs => rw [← (hR y hy).2]
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, inner_apply_left hN]
  have h2 : ∀ y ∈ K, ⟪V y, generator N V lam x⟫_ℂ = ⟪V y, R (V x)⟫_ℂ := fun y hy ↦ by
    rw [← sub_eq_zero, ← inner_sub_right, inner_apply_left hV]
    have := hVK _ (hdiff x hx) y hy
    exact this
  rw [secondOrder, average_apply_of_mem hN hper hK _ hx, Feshbach.effective_apply, hPx,
    ← map_neg, ← sub_eq_zero, ← map_sub]
  refine (starProjection_apply_eq_zero_iff (K := K)).mpr fun y hy ↦ ?_
  have hDx := average_apply_eq_zero_of_mem hN hper hK hVK hx
  have hDy := average_apply_eq_zero_of_mem hN hper hK hVK hy
  have e : pairTerm N V V lam x = (1 / 2 : ℝ) • (generator N V lam (V x + average N V x) -
    (V (generator N V lam x) + average N V (generator N V lam x))) := rfl
  rw [e, hDx, add_zero, inner_sub_right, inner_smul_right_eq_smul, inner_sub_right,
    inner_add_right, ← inner_apply_left hV, ← inner_apply_left hDs, hDy, inner_zero_left,
    add_zero, ← neg_eq_iff_eq_neg.mpr (inner_apply_left_skew hS y (V x)), h1 y hy, h2 y hy,
    inner_neg_right]
  have h3 : ⟪y, (V : E →ₗ[ℂ] E) (R ((V : E →ₗ[ℂ] E) x))⟫_ℂ = ⟪V y, R (V x)⟫_ℂ :=
    (inner_apply_left hV _ _).symm
  rw [h3, Complex.real_smul]
  push_cast
  ring

end One

/-! ### The effective Hamiltonian of local terms -/

section Effective

variable [CompleteSpace E] {ι κ : Type*} [Fintype ι] [Fintype κ] {h : ι → E →L[ℂ] E}
  {V : κ → E →L[ℂ] E} {Y : κ → Finset ι} {nb : κ → Finset κ} {z : ℕ} {J lam : ℝ}

/-- **Periodicity**: `exp (2π i N) = 1` for `N = Σ_n h_n`, because the eigenvalues of `N` are
integers. -/
theorem IsPenalty.periodic (H : IsPenalty h) :
    NormedSpace.exp ((2 * π) • (Complex.I • ∑ n, h n)) = 1 := by
  set N := ∑ n, h n
  have hN : (N : E →ₗ[ℂ] E).IsSymmetric := (isSelfAdjoint_iff_isSymmetric).mp
    (isSelfAdjoint_sum _ fun n _ ↦ (isSelfAdjoint_iff_isSymmetric).mpr (H.isSymmetric n))
  set b := hN.eigenvectorBasis rfl
  have hNb : ∀ i, N (b i) = ((hN.eigenvalues rfl i : ℝ) : ℂ) • b i :=
    hN.apply_eigenvectorBasis rfl
  -- the eigenvalues are natural numbers
  have hint : ∀ i, ∃ m : ℕ, hN.eigenvalues rfl i = m := fun i ↦ by
    have hcN : ∀ n, Commute (h n) N := fun n ↦ Commute.sum_right _ _ _ fun m _ ↦ H.commute n m
    obtain ⟨y, hy, hy0, t, ht⟩ := exists_forall_apply_eq_smul_of_commute
      (T := fun n ↦ (h n : E →ₗ[ℂ] E)) H.isSymmetric
      (fun m n ↦ LinearMap.ext fun y ↦ H.commute_apply m n y)
      (W := eigenspace (N : E →ₗ[ℂ] E) ((hN.eigenvalues rfl i : ℝ) : ℂ))
      (fun n y hy ↦ mem_eigenspace_iff.mpr (by
        have h1 : N (h n y) = h n (N y) :=
          (congrArg (fun X : E →L[ℂ] E ↦ X y) (hcN n).eq).symm
        have h2 : N y = ((hN.eigenvalues rfl i : ℝ) : ℂ) • y := mem_eigenspace_iff.mp hy
        change N (h n y) = _ • h n y
        rw [h1, h2, map_smul]))
      (mem_eigenspace_iff.mpr (hNb i)) (b.orthonormal.ne_zero i)
    have hm : ∀ n, ∃ m : ℕ, t n = m := fun n ↦
      H.exists_nat n (t n) (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr (ht n), hy0⟩)
    choose m hm using hm
    refine ⟨∑ n, m n, ?_⟩
    have h1 : ((hN.eigenvalues rfl i : ℝ) : ℂ) • y = (∑ n, (t n : ℂ)) • y := by
      have h2 : N y = ((hN.eigenvalues rfl i : ℝ) : ℂ) • y := mem_eigenspace_iff.mp hy
      rw [← h2, _root_.sum_apply, Finset.sum_smul]
      exact Finset.sum_congr rfl fun n _ ↦ ht n
    have h2 := smul_left_injective ℂ hy0 h1
    push_cast
    simp only [← hm]
    exact_mod_cast h2
  -- the exponential acts as the identity on every eigenvector
  have hexp : ∀ i, NormedSpace.exp ((2 * π) • (Complex.I • N)) (b i) = b i := fun i ↦ by
    obtain ⟨m, hm⟩ := hint i
    set T := (2 * π) • (Complex.I • N)
    set c : ℂ := (m : ℂ) * (2 * π * Complex.I)
    have hT : T (b i) = c • b i := by
      have h1 : T (b i) = (2 * π) • Complex.I • N (b i) := rfl
      rw [h1, hNb, hm, ← Complex.coe_smul, smul_smul, smul_smul]
      congr 1
      simp only [c]
      push_cast
      ring
    have hpow : ∀ k : ℕ, (T ^ k) (b i) = c ^ k • b i := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_apply_eq_comp, hT, map_smul, ih, smul_smul, pow_succ']
    let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
    have h1 := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) c).smul_const (b i)
    have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) T).mapL
      (ContinuousLinearMap.apply ℂ E (b i))
    have h3 : ∀ k : ℕ, (ContinuousLinearMap.apply ℂ E (b i)) ((k.factorial : ℂ)⁻¹ • T ^ k) =
        (c ^ k / k.factorial) • b i := fun k ↦ by
      rw [map_smul, ContinuousLinearMap.apply_apply, hpow, smul_smul, div_eq_inv_mul]
    simp only [h3] at h2
    have h4 := h2.unique h1
    rw [← Complex.exp_eq_exp_ℂ, Complex.exp_nat_mul_two_pi_mul_I, one_smul] at h4
    exact h4
  have : ((NormedSpace.exp ((2 * π) • (Complex.I • N)) : E →L[ℂ] E) : E →ₗ[ℂ] E) =
      ((1 : E →L[ℂ] E) : E →ₗ[ℂ] E) :=
    b.toBasis.ext fun i ↦ by simpa using hexp i
  exact ContinuousLinearMap.coe_injective this

omit [FiniteDimensional ℂ E] in
/-- The number of terms that change `h_n` is at most `z`. -/
theorem LocalTerms.card_mem_le [DecidableEq ι] (L : LocalTerms h V Y nb z J) (n : ι) :
    (Finset.univ.filter fun k ↦ n ∈ Y k).card ≤ z := by
  rcases (Finset.univ.filter fun k ↦ n ∈ Y k).eq_empty_or_nonempty with h0 | ⟨k₀, hk₀⟩
  · rw [h0]
    simp
  · refine (Finset.card_le_card fun k hk ↦ ?_).trans (L.card_le k₀)
    by_contra hkn
    exact Finset.disjoint_left.mp (L.disjoint k₀ k hkn) (Finset.mem_filter.mp hk₀).2
      (Finset.mem_filter.mp hk).2

omit [FiniteDimensional ℂ E] in
/-- The number of pairs of neighbours that change `h_n` is at most `2 z²`. -/
theorem LocalTerms.card_pairs_mem_le [DecidableEq ι] [DecidableEq κ]
    (L : LocalTerms h V Y nb z J) (n : ι) :
    ((pairs nb).filter fun p ↦ n ∈ Y p.1 ∪ Y p.2).card ≤ 2 * z ^ 2 := by
  set M := Finset.univ.filter fun k ↦ n ∈ Y k
  have hsub : ((pairs nb).filter fun p ↦ n ∈ Y p.1 ∪ Y p.2) ⊆
      (M.biUnion fun k ↦ (nb k).image fun l ↦ (k, l)) ∪
        M.biUnion fun l ↦ (nb l).image fun k ↦ (k, l) := fun p hp ↦ by
    obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hp3 : p.2 ∈ nb p.1 := (Finset.mem_filter.mp hp1).2
    rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
    rcases Finset.mem_union.mp hp2 with h1 | h1
    · exact Or.inl ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
        Finset.mem_image.mpr ⟨p.2, hp3, rfl⟩⟩
    · exact Or.inr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
        Finset.mem_image.mpr ⟨p.1, L.symm _ _ hp3, rfl⟩⟩
  have hb : ∀ f : κ → κ → κ × κ, (M.biUnion fun k ↦ (nb k).image (f k)).card ≤ z * z :=
    fun f ↦ (Finset.card_biUnion_le_card_mul _ _ z fun k _ ↦
      Finset.card_image_le.trans (L.card_le k)).trans (Nat.mul_le_mul_right z (L.card_mem_le n))
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    ((add_le_add (hb fun k l ↦ (k, l)) (hb fun l k ↦ (k, l))).trans_eq ?_))
  ring

omit [Fintype κ] in
private theorem sum_sum_mem_le [DecidableEq ι] {α : Type*} (s : Finset α) (G : α → Finset ι)
    {f : ι → ℝ} (hf : ∀ n, 0 ≤ f n) {m : ℕ}
    (hm : ∀ n, (s.filter fun a ↦ n ∈ G a).card ≤ m) :
    ∑ a ∈ s, ∑ n ∈ G a, f n ≤ m * ∑ n, f n := by
  have h1 : ∀ a, ∑ n ∈ G a, f n = ∑ n, if n ∈ G a then f n else 0 := fun a ↦ by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp only [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm n) (hf n)

/-- **Every term violates**: `V_k` changes some `h_n`, and has no matrix elements between two
vectors on which one of the `h_n`, `n ∈ Y_k`, vanishes. For the Gauss-law penalty: a hop violates
the Gauss law at each of its ends. -/
def IsOffDiagonal (h : ι → E →L[ℂ] E) (V : κ → E →L[ℂ] E) (Y : κ → Finset ι) : Prop :=
  ∀ k, (Y k).Nonempty ∧ ∀ n ∈ Y k, ∀ x y, h n x = 0 → h n y = 0 → ⟪y, V k x⟫_ℂ = 0

omit [FiniteDimensional ℂ E] [CompleteSpace E] [Fintype ι] [Fintype κ] in
theorem IsOffDiagonal.inner_eq_zero (hoff : IsOffDiagonal h V Y) (k : κ) {F : Finset ι}
    (hF : Y k ⊆ F) {x y : E} (hx : x ∈ kernelOn h F) (hy : y ∈ kernelOn h F) :
    ⟪y, V k x⟫_ℂ = 0 := by
  obtain ⟨⟨n, hn⟩, hk⟩ := hoff k
  exact hk n hn x y (mem_kernelOn.mp hx n (hF hn)) (mem_kernelOn.mp hy n (hF hn))

namespace LocalTerms

variable (L : LocalTerms h V Y nb z J) (H : IsPenalty h)
include L H

/-- An operator that commutes with `N` and is local on the terms in `F` commutes with the
projection onto the vectors not violated near `F`. -/
theorem commute_kernelProj_of_isLocal [DecidableEq ι] {F : Finset κ} {X : E →L[ℂ] E}
    (hX : IsLocal h V Y F X) (hXN : Commute (∑ n, h n) X) :
    Commute X (kernelProj h (F.biUnion Y)) := by
  refine H.commute_kernelProj ?_
  have h1 : Commute X (∑ n ∈ (F.biUnion Y)ᶜ, h n) := Commute.sum_right _ _ _ fun n hn ↦
    (hX (h n) (fun k hk ↦ (L.commute_V_h k n fun hkn ↦ Finset.mem_compl.mp hn
      (Finset.mem_biUnion.mpr ⟨k, hk, hkn⟩)).symm) fun k _ m _ ↦ L.commute_h n m).symm
  have h2 : ∑ n ∈ F.biUnion Y, h n = ∑ n, h n - ∑ n ∈ (F.biUnion Y)ᶜ, h n := by
    rw [← Finset.sum_add_sum_compl (F.biUnion Y) h, add_sub_cancel_right]
  rw [h2]
  exact hXN.symm.sub_right h1

/-- `𝒟(V_k)` vanishes on vectors on which the `h_n`, `n ∈ Y_k`, vanish. -/
theorem average_mul_kernelProj (hoff : IsOffDiagonal h V Y) (k : κ) :
    average (∑ n, h n) (V k) * kernelProj h (Y k) = 0 := by
  classical
  set N := ∑ n, h n
  set P := kernelProj h (Y k) with hP
  have hPN : Commute P N :=
    Commute.sum_right _ _ _ fun n _ ↦ (H.commute_h_kernelProj (Y k) n).symm
  have h1 : Commute (average N (V k)) P := by
    have := L.commute_kernelProj_of_isLocal H (L.isLocal_average (IsLocal.term (k := k)))
      (commute_average_self _ L.periodic)
    rwa [Finset.singleton_biUnion] at this
  have hPP : P * P = P := isIdempotentElem_starProjection (kernelOn h (Y k))
  have h2 : P * V k * P = 0 := by
    ext x
    refine (starProjection_apply_eq_zero_iff (K := kernelOn h (Y k))).mpr fun y hy ↦ ?_
    exact hoff.inner_eq_zero k subset_rfl ((kernelOn h (Y k)).starProjection_apply_mem x) hy
  calc average N (V k) * P = P * average N (V k) * P := by
        rw [← h1.eq, mul_assoc, hPP]
    _ = average N (P * V k * P) := by
        rw [average_mul_right _ hPN, average_mul_left _ hPN]
    _ = 0 := by rw [h2, map_zero]

/-- `𝒟(V)` vanishes on the unviolated subspace. -/
theorem average_apply_eq_zero (hoff : IsOffDiagonal h V Y) {x : E} (hx : ∀ n, h n x = 0) :
    average (∑ n, h n) (∑ k, V k) x = 0 := by
  rw [map_sum, _root_.sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h1 := congrArg (fun X : E →L[ℂ] E ↦ X x) (L.average_mul_kernelProj H hoff k)
  have h2 : kernelProj h (Y k) x = x :=
    starProjection_eq_self_iff.mpr (mem_kernelOn.mpr fun n _ ↦ hx n)
  simpa [h2] using h1

/-- **The diagonal part of `V` is bounded by the penalty**: `|⟨x, 𝒟(V) x⟩| ≤ z J ⟨x, N x⟩`. -/
theorem abs_re_inner_average_le (hJ : 0 ≤ J) (hoff : IsOffDiagonal h V Y) (x : E) :
    |RCLike.re ⟪x, average (∑ n, h n) (∑ k, V k) x⟫_ℂ| ≤
      z * J * RCLike.re ⟪x, (∑ n, h n) x⟫_ℂ := by
  classical
  have hk : ∀ k, |RCLike.re ⟪x, average (∑ n, h n) (V k) x⟫_ℂ| ≤
      J * ∑ n ∈ Y k, RCLike.re ⟪x, h n x⟫_ℂ := fun k ↦ by
    have h1 : Commute (average (∑ n, h n) (V k)) (kernelProj h (Y k)) := by
      have := L.commute_kernelProj_of_isLocal H (L.isLocal_average (IsLocal.term (k := k)))
        (commute_average_self _ L.periodic)
      rwa [Finset.singleton_biUnion] at this
    have h2 := H.abs_re_inner_sub_le h1 hJ
      ((norm_average_le _ L.isSelfAdjoint_N).trans (L.norm_le k)) x
    have h3 : average (∑ n, h n) (V k) (kernelProj h (Y k) x) = 0 :=
      congrArg (fun X : E →L[ℂ] E ↦ X x) (L.average_mul_kernelProj H hoff k)
    rwa [h3, inner_zero_right, map_zero, sub_zero] at h2
  rw [map_sum, _root_.sum_apply, inner_sum, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ hk k).trans ?_)
  rw [← Finset.mul_sum, _root_.sum_apply, inner_sum, map_sum]
  have h1 := sum_sum_mem_le Finset.univ Y (fun n ↦ H.re_inner_nonneg n x) L.card_mem_le
  calc J * ∑ k, ∑ n ∈ Y k, RCLike.re ⟪x, h n x⟫_ℂ ≤ J * (z * ∑ n, RCLike.re ⟪x, h n x⟫_ℂ) := by
        gcongr
    _ = _ := by ring

/-- The pair terms of `T₂` restricted to the vectors that violate nothing near the pair,
`T̃ = Σ_{(k,l)} 𝒟(B_{kl}) P_{Y_k ∪ Y_l}`, the sum over the pairs of neighbours. -/
private noncomputable def unviolatedPart [DecidableEq ι] (h : ι → E →L[ℂ] E)
    (V : κ → E →L[ℂ] E) (Y : κ → Finset ι) (nb : κ → Finset κ) [DecidableEq κ] (lam : ℝ) :
    E →L[ℂ] E :=
  ∑ p ∈ pairs nb, average (∑ n, h n) (pairTerm (∑ n, h n) (V p.1) (V p.2) lam) *
    kernelProj h (Y p.1 ∪ Y p.2)

private theorem commute_pair [DecidableEq ι] (lam : ℝ) (p : κ × κ) :
    Commute (average (∑ n, h n) (pairTerm (∑ n, h n) (V p.1) (V p.2) lam))
      (kernelProj h (Y p.1 ∪ Y p.2)) := by
  classical
  have := L.commute_kernelProj_of_isLocal H (L.isLocal_average (L.isLocal_pairTerm p lam))
    (commute_average_self _ L.periodic)
  rwa [Finset.biUnion_insert, Finset.singleton_biUnion] at this

/-- **`T₂` differs from its unviolated part by the penalty**:
`|⟨x, T₂ x⟩ - ⟨x, T̃ x⟩| ≤ 4 z² s J ⟨x, N x⟩` with `s = π J / (2 λ)`. -/
private theorem abs_re_inner_secondOrder_sub_le [DecidableEq ι] [DecidableEq κ] (hJ : 0 ≤ J)
    (hl : 0 < lam) (x : E) :
    |RCLike.re ⟪x, secondOrder (∑ n, h n) (∑ k, V k) lam x⟫_ℂ -
        RCLike.re ⟪x, unviolatedPart h V Y nb lam x⟫_ℂ| ≤
      4 * z ^ 2 * (π / (2 * lam) * J) * J * RCLike.re ⟪x, (∑ n, h n) x⟫_ℂ := by
  have hc : 0 ≤ 2 * (π / (2 * lam) * J) * J := by positivity
  have hk : ∀ p : κ × κ,
      |RCLike.re ⟪x, average (∑ n, h n) (pairTerm (∑ n, h n) (V p.1) (V p.2) lam) x⟫_ℂ -
        RCLike.re ⟪x, (average (∑ n, h n) (pairTerm (∑ n, h n) (V p.1) (V p.2) lam) *
          kernelProj h (Y p.1 ∪ Y p.2)) x⟫_ℂ| ≤
      2 * (π / (2 * lam) * J) * J * ∑ n ∈ Y p.1 ∪ Y p.2, RCLike.re ⟪x, h n x⟫_ℂ := fun p ↦
    H.abs_re_inner_sub_le (L.commute_pair H lam p) hc
      ((norm_average_le _ L.isSelfAdjoint_N).trans (L.norm_pairTerm_le hl p)) x
  rw [L.secondOrder_eq_sum, unviolatedPart, _root_.sum_apply, _root_.sum_apply, inner_sum,
    inner_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ ↦ hk p).trans ?_)
  rw [← Finset.mul_sum, _root_.sum_apply, inner_sum, map_sum]
  have h1 := sum_sum_mem_le (pairs nb) (fun p ↦ Y p.1 ∪ Y p.2) (fun n ↦ H.re_inner_nonneg n x)
    L.card_pairs_mem_le
  refine (mul_le_mul_of_nonneg_left h1 hc).trans_eq ?_
  push_cast
  ring

/-- Operators that are diagonal with the `h_n` and vanish where they do commute with `T̃`. -/
private theorem commute_unviolatedPart [DecidableEq ι] [DecidableEq κ] {q : ι → E →L[ℂ] E}
    (hqh : ∀ m n, Commute (q m) (h n)) (hqV : ∀ k, ∀ n ∉ Y k, Commute (q n) (V k))
    (hker : ∀ n x, h n x = 0 → q n x = 0) (lam : ℝ) (n : ι) :
    Commute (q n) (unviolatedPart h V Y nb lam) := by
  refine Commute.sum_right _ _ _ fun p _ ↦ ?_
  have hqP : Commute (q n) (kernelProj h (Y p.1 ∪ Y p.2)) :=
    H.commute_kernelProj (Commute.sum_right _ _ _ fun m _ ↦ hqh n m)
  by_cases hn : n ∈ Y p.1 ∪ Y p.2
  · have h1 : q n * kernelProj h (Y p.1 ∪ Y p.2) = 0 := by
      ext x
      exact hker n _ (mem_kernelOn.mp
        ((kernelOn h (Y p.1 ∪ Y p.2)).starProjection_apply_mem x) n hn)
    rw [commute_iff_eq, (L.commute_pair H lam p).eq, ← mul_assoc, h1, zero_mul,
      (L.commute_pair H lam p).symm.eq, mul_assoc, ← hqP.eq, h1, mul_zero]
  · refine Commute.mul_right ?_ hqP
    refine L.isLocal_average (L.isLocal_pairTerm p lam) (q n) (fun k hk ↦ hqV k n fun hkn ↦ ?_)
      fun k _ m _ ↦ hqh n m
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hn (Finset.mem_union_left _ hkn)
    · rw [Finset.mem_singleton] at hk
      exact hn (Finset.mem_union_right _ (hk ▸ hkn))

/-- Pair terms of which exactly one member changes `h_n` have no expectation where `h_n`
vanishes. -/
private theorem inner_pairTerm_eq_zero (hoff : IsOffDiagonal h V Y) (lam : ℝ) {k l : κ} {n : ι}
    (hk : n ∈ Y k) (hl : n ∉ Y l) {y : E} (hy : h n y = 0) :
    ⟪y, pairTerm (∑ n, h n) (V k) (V l) lam y⟫_ℂ = 0 ∧
      ⟪y, pairTerm (∑ n, h n) (V l) (V k) lam y⟫_ℂ = 0 := by
  set N := ∑ n, h n
  set P := kernelProj h {n} with hP
  have hPy : P y = y := starProjection_eq_self_iff.mpr (mem_kernelOn.mpr (by simpa using hy))
  have hPN : Commute P N :=
    Commute.sum_right _ _ _ fun m _ ↦ (H.commute_h_kernelProj {n} m).symm
  have hVP : P * V k * P = 0 := by
    ext x
    refine (starProjection_apply_eq_zero_iff (K := kernelOn h {n})).mpr fun z hz ↦ ?_
    exact (hoff k).2 n hk _ _
      (mem_kernelOn.mp ((kernelOn h {n}).starProjection_apply_mem x) n (by simp))
      (mem_kernelOn.mp hz n (by simp))
  have hSP : P * generator N (V k) lam * P = 0 := by
    rw [generator, mul_smul_comm, smul_mul_assoc, ← primitive_mul_left _ hPN,
      ← primitive_mul_right _ hPN, hVP, map_zero, smul_zero]
  have hDP : P * average N (V k) * P = 0 := by
    rw [← average_mul_left _ hPN, ← average_mul_right _ hPN, hVP, map_zero]
  have hcomm : ∀ {X : E →L[ℂ] E}, IsLocal h V Y {l} X → Commute X P := fun {X} hX ↦ by
    refine H.commute_kernelProj ?_
    rw [Finset.sum_singleton]
    refine (hX (h n) (fun j hj ↦ ?_) fun j _ m _ ↦ L.commute_h n m).symm
    rw [Finset.mem_singleton] at hj
    exact (L.commute_V_h j n (hj ▸ hl)).symm
  have hXl := hcomm (IsLocal.term.add (L.isLocal_average (IsLocal.term (k := l))))
  have hSl := hcomm (L.isLocal_generator (IsLocal.term (k := l)) lam)
  have hzero : ∀ {A B : E →L[ℂ] E}, P * A * P = 0 → Commute B P →
      ⟪y, (A * B) y⟫_ℂ = 0 ∧ ⟪y, (B * A) y⟫_ℂ = 0 := fun {A B} hA hB ↦ by
    have hsand : ∀ Z : E →L[ℂ] E, ⟪y, Z y⟫_ℂ = ⟪y, (P * Z * P) y⟫_ℂ := fun Z ↦ by
      have h1 : ⟪y, (P * Z * P) y⟫_ℂ = ⟪P y, Z (P y)⟫_ℂ :=
        ((kernelOn h {n}).inner_starProjection_left_eq_right _ _).symm
      rw [h1, hPy]
    constructor
    · rw [hsand, show P * (A * B) * P = P * A * P * B by simp only [mul_assoc, hB.eq], hA,
        zero_mul, _root_.zero_apply, inner_zero_right]
    · rw [hsand, show P * (B * A) * P = B * (P * A * P) by
        simp only [← mul_assoc, hB.eq], hA, mul_zero, _root_.zero_apply, inner_zero_right]
  have hlie : ∀ {A B : E →L[ℂ] E}, P * A * P = 0 → Commute B P →
      ⟪y, ((1 / 2 : ℝ) • ⁅A, B⁆) y⟫_ℂ = 0 ∧ ⟪y, ((1 / 2 : ℝ) • ⁅B, A⁆) y⟫_ℂ = 0 :=
    fun {A B} hA hB ↦ by
      obtain ⟨h1, h2⟩ := hzero hA hB
      simp only [Ring.lie_def, _root_.smul_apply, _root_.sub_apply,
        inner_smul_right_eq_smul, inner_sub_right, h1, h2, sub_self, smul_zero, and_self]
  refine ⟨(hlie hSP hXl).1, (hlie ?_ hSl).2⟩
  rw [mul_add, add_mul, hVP, hDP, add_zero]

end LocalTerms

/-- **Violations can be repaired at no cost in second order.** The charges `q_n` are diagonal with
the `h_n`, vanish where `h_n` does, and `V_k` changes them only for `n ∈ Y_k`. For every common
eigenvector `x ≠ 0` of the charges there is an isometry `W` that commutes with every `V_k` and
with every `h_n` that vanishes on `x`, and takes `x` to an unviolated vector. -/
structure Repairable (h : ι → E →L[ℂ] E) (V : κ → E →L[ℂ] E) (Y : κ → Finset ι)
    (q : ι → E →L[ℂ] E) : Prop where
  /-- The charges are self-adjoint. -/
  isSelfAdjoint : ∀ n, IsSelfAdjoint (q n)
  /-- The charges commute. -/
  commute : ∀ m n, Commute (q m) (q n)
  /-- The charges commute with the terms of the penalty. -/
  commute_h : ∀ m n, Commute (q m) (h n)
  /-- `V_k` changes only the charges in `Y_k`. -/
  commute_V : ∀ k, ∀ n ∉ Y k, Commute (q n) (V k)
  /-- No violation, no charge. -/
  apply_eq_zero : ∀ n x, h n x = 0 → q n x = 0
  /-- The repair. -/
  exists_repair : ∀ x : E, x ≠ 0 → ∀ t : ι → ℝ, (∀ n, q n x = (t n : ℂ) • x) →
    ∃ W : E →ₗᵢ[ℂ] E, (∀ k, Commute W.toContinuousLinearMap (V k)) ∧
      (∀ n, h n x = 0 → Commute W.toContinuousLinearMap (h n)) ∧ ∀ n, h n (W x) = 0

section Ground

variable {q : ι → E →L[ℂ] E}

omit [FiniteDimensional ℂ E] [Fintype κ] in
private theorem pairTerm_sum_sum {N : E →L[ℂ] E} (s : Finset κ)
    (V : κ → E →L[ℂ] E) (lam : ℝ) :
    pairTerm N (∑ k ∈ s, V k) (∑ k ∈ s, V k) lam =
      ∑ k ∈ s, ∑ l ∈ s, pairTerm N (V k) (V l) lam := by
  have h1 : generator N (∑ k ∈ s, V k) lam = ∑ k ∈ s, generator N (V k) lam := by
    simp only [generator, map_sum, Finset.smul_sum]
  simp only [pairTerm, h1, map_sum, ← Finset.sum_add_distrib, Ring.lie_def, Finset.sum_mul_sum,
    ← Finset.smul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ (V i + average N (V i)) * generator N (V j) lam)]

/-- **A repair does not raise the second-order energy**: for a common eigenvector `x` of the
`h_n` and its repaired vector `W x`, `⟨W x, T₂ W x⟩ ≤ ⟨x, T̃ x⟩`. The pairs of terms away from the
violations contribute equally; the pairs near them contribute a nonpositive amount to the left
side and nothing to the right side. -/
private theorem LocalTerms.re_inner_secondOrder_repair_le [DecidableEq ι] [DecidableEq κ]
    (L : LocalTerms h V Y nb z J) (H : IsPenalty h) (hoff : IsOffDiagonal h V Y)
    (hsa : ∀ s : Finset ι, IsSelfAdjoint (∑ k with ¬Disjoint (Y k) s, V k)) (hl : 0 < lam)
    {x : E} {m : ι → ℝ} (hm : ∀ n, h n x = (m n : ℂ) • x) {W : E →ₗᵢ[ℂ] E}
    (hWV : ∀ k, Commute W.toContinuousLinearMap (V k))
    (hWh : ∀ n, h n x = 0 → Commute W.toContinuousLinearMap (h n)) (hW : ∀ n, h n (W x) = 0) :
    RCLike.re ⟪W x, secondOrder (∑ n, h n) (∑ k, V k) lam (W x)⟫_ℂ ≤
      RCLike.re ⟪x, unviolatedPart h V Y nb lam x⟫_ℂ := by
  set N := ∑ n, h n with hN
  set y := W x with hy
  set K : Submodule ℂ E := kernelOn h Finset.univ
  have hNsa := L.isSelfAdjoint_N
  have hK : ∀ v, v ∈ K ↔ N v = 0 := fun v ↦ by
    refine ⟨fun hv ↦ ?_, fun hv ↦ H.mem_kernelOn_of_sum_eq_zero ?_⟩
    · rw [hN, _root_.sum_apply]
      exact Finset.sum_eq_zero fun n hn ↦ mem_kernelOn.mp hv n hn
    · rwa [hN, _root_.sum_apply] at hv
  have hyK : y ∈ K := mem_kernelOn.mpr fun n _ ↦ hW n
  -- the expectation of an average in `y` is that of the operator
  have hav : ∀ X : E →L[ℂ] E, ⟪y, average N X y⟫_ℂ = ⟪y, X y⟫_ℂ := fun X ↦ by
    rw [average_apply_of_mem hNsa L.periodic hK X hyK, ← K.inner_starProjection_left_eq_right,
      starProjection_eq_self_iff.mpr hyK]
  set g : κ → κ → ℝ := fun k l ↦ RCLike.re ⟪y, pairTerm N (V k) (V l) lam y⟫_ℂ
  have hg : ∀ k l, g k l = RCLike.re ⟪y, pairTerm N (V k) (V l) lam y⟫_ℂ := fun _ _ ↦ rfl
  have _ : DecidablePred fun n ↦ h n x ≠ 0 := Classical.decPred _
  set U : Finset ι := Finset.univ.filter fun n ↦ h n x ≠ 0 with hU
  set B : Finset κ := Finset.univ.filter fun k ↦ ¬Disjoint (Y k) U with hB
  -- mixed pairs
  have hmix : ∀ k ∈ B, ∀ l ∉ B, g k l = 0 ∧ g l k = 0 := fun k hk l hl' ↦ by
    obtain ⟨n, hn, hnU⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hk).2
    have hnl : n ∉ Y l := fun hnl ↦ hl' (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.not_disjoint_iff.mpr ⟨n, hnl, hnU⟩⟩)
    obtain ⟨h1, h2⟩ := L.inner_pairTerm_eq_zero H hoff lam hn hnl (hW n)
    exact ⟨by rw [hg, h1, map_zero], by rw [hg, h2, map_zero]⟩
  have hsumg : ∀ s : Finset κ, ∑ k ∈ s, ∑ l ∈ s, g k l =
      RCLike.re ⟪y, pairTerm N (∑ k ∈ s, V k) (∑ k ∈ s, V k) lam y⟫_ℂ := fun s ↦ by
    rw [pairTerm_sum_sum]
    simp only [_root_.sum_apply, inner_sum, map_sum, hg]
  -- pairs near the violations
  have hbad : ∑ k ∈ B, ∑ l ∈ B, g k l ≤ 0 := by
    have hVK : ∀ u ∈ K, ∀ v ∈ K, ⟪v, (∑ k ∈ B, V k) u⟫_ℂ = 0 := fun u hu v hv ↦ by
      rw [_root_.sum_apply, inner_sum]
      exact Finset.sum_eq_zero fun k _ ↦
        hoff.inner_eq_zero k (Finset.subset_univ _) hu hv
    rw [hsumg, re_inner_secondOrder_of_mem hNsa (hsa U) L.periodic hl.ne' hK hVK hyK,
      neg_nonpos]
    refine mul_nonneg hl.le ?_
    rw [_root_.sum_apply, inner_sum, map_sum]
    exact Finset.sum_nonneg fun n _ ↦ H.re_inner_nonneg n _
  -- the total
  have htot : RCLike.re ⟪y, secondOrder N (∑ k, V k) lam y⟫_ℂ =
      ∑ k ∈ B, ∑ l ∈ B, g k l + ∑ k ∈ Bᶜ, ∑ l ∈ Bᶜ, g k l := by
    rw [secondOrder, hav, ← hsumg, ← Finset.sum_add_sum_compl B]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← Finset.sum_add_sum_compl B]
      refine add_eq_left.mpr (Finset.sum_eq_zero fun l hl' ↦ ?_)
      exact (hmix k hk l (Finset.mem_compl.mp hl')).1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← Finset.sum_add_sum_compl B]
      refine add_eq_right.mpr (Finset.sum_eq_zero fun l hl' ↦ ?_)
      exact (hmix l hl' k (Finset.mem_compl.mp hk)).2
  -- pairs away from the violations
  have hgood : ∑ k ∈ Bᶜ, ∑ l ∈ Bᶜ, g k l = RCLike.re ⟪x, unviolatedPart h V Y nb lam x⟫_ℂ := by
    have hdis : ∀ k ∈ Bᶜ, ∀ n ∈ Y k, h n x = 0 := fun k hk n hn ↦ by
      by_contra hne
      exact Finset.mem_compl.mp hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.not_disjoint_iff.mpr ⟨n, hn, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩⟩)
    have hterm : ∀ p : κ × κ, RCLike.re ⟪x, (average N (pairTerm N (V p.1) (V p.2) lam) *
        kernelProj h (Y p.1 ∪ Y p.2)) x⟫_ℂ =
        if p.1 ∈ Bᶜ ∧ p.2 ∈ Bᶜ then g p.1 p.2 else 0 := fun p ↦ by
      split_ifs with hp
      · have hF : ∀ n ∈ Y p.1 ∪ Y p.2, h n x = 0 := fun n hn ↦
          (Finset.mem_union.mp hn).elim (hdis _ hp.1 n) (hdis _ hp.2 n)
        have hPx : kernelProj h (Y p.1 ∪ Y p.2) x = x :=
          starProjection_eq_self_iff.mpr (mem_kernelOn.mpr hF)
        have hWt : Commute W.toContinuousLinearMap
            (average N (pairTerm N (V p.1) (V p.2) lam)) := by
          refine L.isLocal_average (L.isLocal_pairTerm p lam) _ (fun k _ ↦ hWV k)
            fun k hk n hn ↦ hWh n ?_
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact hF n (Finset.mem_union_left _ hn)
          · rw [Finset.mem_singleton] at hk
            exact hF n (Finset.mem_union_right _ (hk ▸ hn))
        have h1 : average N (pairTerm N (V p.1) (V p.2) lam) y =
            W (average N (pairTerm N (V p.1) (V p.2) lam) x) :=
          (congrArg (fun Z : E →L[ℂ] E ↦ Z x) hWt.eq).symm
        change RCLike.re ⟪x, average N (pairTerm N (V p.1) (V p.2) lam)
          (kernelProj h (Y p.1 ∪ Y p.2) x)⟫_ℂ = _
        rw [hPx, hg]
        rw [← hav, h1, hy, W.inner_map_map]
      · have hn : ∃ n ∈ Y p.1 ∪ Y p.2, h n x ≠ 0 := by
          by_contra hne
          push Not at hne
          refine hp ⟨?_, ?_⟩ <;> refine Finset.mem_compl.mpr fun hmem ↦ ?_ <;>
            obtain ⟨n, hn, hnU⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hmem).2
          · exact (Finset.mem_filter.mp hnU).2 (hne n (Finset.mem_union_left _ hn))
          · exact (Finset.mem_filter.mp hnU).2 (hne n (Finset.mem_union_right _ hn))
        obtain ⟨n, hn, hne⟩ := hn
        have hm0 : (m n : ℂ) ≠ 0 := fun h0 ↦ hne (by rw [hm n, h0, zero_smul])
        have h1 : kernelProj h (Y p.1 ∪ Y p.2) (h n x) = 0 := by
          have h2 := congrArg (fun Z : E →L[ℂ] E ↦ Z x)
            (H.commute_h_kernelProj (Y p.1 ∪ Y p.2) n).eq
          exact h2.symm.trans
            (mem_kernelOn.mp ((kernelOn h (Y p.1 ∪ Y p.2)).starProjection_apply_mem x) n hn)
        have hPx : kernelProj h (Y p.1 ∪ Y p.2) x = 0 := by
          rw [hm n, map_smul] at h1
          exact (smul_eq_zero.mp h1).resolve_left hm0
        change RCLike.re ⟪x, average N (pairTerm N (V p.1) (V p.2) lam)
          (kernelProj h (Y p.1 ∪ Y p.2) x)⟫_ℂ = _
        rw [hPx, map_zero, inner_zero_right, map_zero]
    rw [unviolatedPart, _root_.sum_apply, inner_sum, map_sum]
    have hoffp : ∀ k l, l ∉ nb k → g k l = 0 := fun k l hkl ↦ by
      have h1 : pairTerm N (V k) (V l) lam = 0 := by
        have h2 := (L.commute (L.isLocal_generator (IsLocal.term (k := k)) lam)
          (IsLocal.term.add (L.isLocal_average (IsLocal.term (k := l)))) (by
            rintro ⟨a, ha, b, hb, hab⟩
            rw [Finset.mem_singleton] at ha hb
            exact hkl (hb ▸ ha ▸ hab))).lie_eq
        rw [pairTerm, h2, smul_zero]
      rw [hg, h1, _root_.zero_apply, inner_zero_right, map_zero]
    have hset : (Finset.univ.filter fun p : κ × κ ↦ p.1 ∈ Bᶜ ∧ p.2 ∈ Bᶜ) = Bᶜ ×ˢ Bᶜ := by
      ext p
      simp [Finset.mem_product]
    rw [Finset.sum_congr rfl fun p _ ↦ hterm p, pairs, Finset.sum_filter_of_ne fun p _ hp ↦ ?_,
      ← Finset.sum_filter, hset, Finset.sum_product]
    by_contra hkl
    exact hp (by rw [hoffp _ _ hkl, ite_self])
  rw [htot, hgood]
  linarith

/-- **The ground state of the second-order Hamiltonian is unviolated.** If violations can be
repaired and `z J + 2 π z² J² / λ ≤ λ`, a lower bound `e` of the second-order term on the
unviolated subspace is a lower bound of `λ N + 𝒟(V) + T₂` on the whole space. The condition on
`λ` does not involve the number of terms. -/
theorem LocalTerms.le_re_inner_of_repairable [DecidableEq ι] (L : LocalTerms h V Y nb z J)
    (H : IsPenalty h) (hoff : IsOffDiagonal h V Y)
    (hsa : ∀ s : Finset ι, IsSelfAdjoint (∑ k with ¬Disjoint (Y k) s, V k))
    (hq : Repairable h V Y q) (hJ : 0 ≤ J) (hl : 0 < lam)
    (hlJ : z * J + 2 * π * z ^ 2 * J ^ 2 / lam ≤ lam) {e : ℝ}
    (he : ∀ y, (∀ n, h n y = 0) →
      e * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, secondOrder (∑ n, h n) (∑ k, V k) lam y⟫_ℂ) (x : E) :
    e * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (lam • ∑ n, h n + average (∑ n, h n) (∑ k, V k) +
      secondOrder (∑ n, h n) (∑ k, V k) lam) x⟫_ℂ := by
  classical
  set N := ∑ n, h n with hN
  set T := unviolatedPart h V Y nb lam
  -- the lower bound for the unviolated part
  have hT : e * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ := by
    set Ts : E →L[ℂ] E := (1 / 2 : ℝ) • (T + star T) with hTs
    have hre : ∀ v : E, RCLike.re ⟪v, Ts v⟫_ℂ = RCLike.re ⟪v, T v⟫_ℂ := fun v ↦ by
      have h1 : ⟪v, star T v⟫_ℂ = ⟪T v, v⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      rw [hTs, _root_.smul_apply, _root_.add_apply, inner_smul_right_eq_smul, inner_add_right,
        h1, RCLike.smul_re, map_add, inner_re_symm (𝕜 := ℂ) (T v) v]
      ring
    have hTsa : IsSelfAdjoint Ts := by
      rw [IsSelfAdjoint, hTs, star_smul, star_add, star_star, add_comm (star T), star_trivial]
    have hcTs : ∀ c : ι → E →L[ℂ] E, (∀ n, IsSelfAdjoint (c n)) → (∀ n, Commute (c n) T) →
        ∀ n, Commute (c n) Ts := fun c hc hcT n ↦ by
      have h1 := (hcT n).star_star
      rw [(hc n).star_eq] at h1
      exact ((hcT n).add_right h1).smul_right _
    have hsah : ∀ n, IsSelfAdjoint (h n) := L.isSelfAdjoint_h
    have hqT := hcTs q hq.isSelfAdjoint
      (L.commute_unviolatedPart H hq.commute_h hq.commute_V hq.apply_eq_zero lam)
    have hhT := hcTs h hsah
      (L.commute_unviolatedPart H L.commute_h (fun k n hn ↦ (L.commute_V_h k n hn).symm)
        (fun _ _ hx ↦ hx) lam)
    have hlin : ∀ {A B : E →L[ℂ] E}, Commute A B → Commute (A : E →ₗ[ℂ] E) (B : E →ₗ[ℂ] E) :=
      fun {A B} hAB ↦ LinearMap.ext fun v ↦ congrArg (fun Z : E →L[ℂ] E ↦ Z v) hAB.eq
    rw [← hre]
    refine le_re_inner_of_common_eigenvector (ι := ι ⊕ ι) (T := (Ts : E →ₗ[ℂ] E))
      (isSelfAdjoint_iff_isSymmetric.mp hTsa)
      (c := Sum.elim (fun n ↦ (q n : E →ₗ[ℂ] E)) fun n ↦ (h n : E →ₗ[ℂ] E)) ?_ ?_ ?_ (W := ⊤)
      (fun _ _ ↦ mem_top) (fun _ _ _ ↦ mem_top) (fun v _ hv0 μ t hμ ht ↦ ?_) mem_top
    · rintro (n | n)
      exacts [isSelfAdjoint_iff_isSymmetric.mp (hq.isSelfAdjoint n), H.isSymmetric n]
    · rintro (m | m) (n | n)
      exacts [hlin (hq.commute m n), hlin (hq.commute_h m n), hlin (hq.commute_h n m).symm,
        hlin (L.commute_h m n)]
    · rintro (n | n)
      exacts [hlin (hqT n), hlin (hhT n)]
    · obtain ⟨W, hWV, hWh, hW⟩ := hq.exists_repair v hv0 (fun n ↦ t (Sum.inl n))
        fun n ↦ ht (Sum.inl n)
      have h1 := L.re_inner_secondOrder_repair_le H hoff hsa hl
        (m := fun n ↦ t (Sum.inr n)) (fun n ↦ ht (Sum.inr n)) hWV hWh hW
      have h2 := (he (W v) hW).trans h1
      rw [W.norm_map, ← hre] at h2
      have h3 : RCLike.re ⟪v, Ts v⟫_ℂ = μ * ‖v‖ ^ 2 := by
        have h4 : Ts v = (μ : ℂ) • v := hμ
        rw [h4, inner_smul_right, inner_self_eq_norm_sq_to_K]
        have h5 : (μ : ℂ) * ((‖v‖ : ℂ)) ^ 2 = ((μ * ‖v‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        exact (congrArg RCLike.re h5).trans (Complex.ofReal_re _)
      rw [h3] at h2
      exact le_of_mul_le_mul_right h2 (by positivity)
  -- the penalty dominates the rest
  have h1 := (abs_le.mp (L.abs_re_inner_average_le H hJ hoff x)).1
  have h2 := (abs_le.mp (L.abs_re_inner_secondOrder_sub_le H hJ hl x)).1
  have hNnn : 0 ≤ RCLike.re ⟪x, N x⟫_ℂ := by
    rw [hN, _root_.sum_apply, inner_sum, map_sum]
    exact Finset.sum_nonneg fun n _ ↦ H.re_inner_nonneg n _
  have h3 : RCLike.re ⟪x, (lam • N + average N (∑ k, V k) + secondOrder N (∑ k, V k) lam) x⟫_ℂ =
      lam * RCLike.re ⟪x, N x⟫_ℂ + RCLike.re ⟪x, average N (∑ k, V k) x⟫_ℂ +
        RCLike.re ⟪x, secondOrder N (∑ k, V k) lam x⟫_ℂ := by
    rw [_root_.add_apply, _root_.add_apply, _root_.smul_apply, inner_add_right,
      inner_add_right, inner_smul_right_eq_smul, map_add, map_add, RCLike.smul_re]
  have h4 := mul_le_mul_of_nonneg_right hlJ hNnn
  have h5 : 4 * (z : ℝ) ^ 2 * (π / (2 * lam) * J) * J = 2 * π * z ^ 2 * J ^ 2 / lam := by
    field_simp
    ring
  rw [h5] at h2
  rw [h3]
  linarith

end Ground

end Effective

end SchriefferWolff

end LGT
