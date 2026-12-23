/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.SchriefferWolffGround
import LGTLean.Reduction.WeylPerturbation

/-!
# The spectrum of local terms and of their second-order effective Hamiltonian

Consequences of `LGT.SchriefferWolff` for the eigenvalues of `H = λ N + V`, on a
finite-dimensional space and with the error `ε = 300 |κ| z² J³ / λ²` for `z J ≤ λ`, proportional to
the number `|κ|` of terms. Let `T = 𝒟(V) + T₂` (`effectiveTerm`), `K` the unviolated subspace and
`T|_K = -P V R V P` the second-order effective Hamiltonian.

What follows for any number of terms:

* the sorted eigenvalues of `λ N + V` and of `λ N + T` agree within `ε`
  (`LocalTerms.abs_eigenvalues_sub_le`);
* every eigenvalue of `T|_K` is within `ε` of an eigenvalue of `λ N + V`
  (`LocalTerms.exists_hasEigenvalue_abs_sub_le`);
* the `j`-th lowest eigenvalue of `λ N + V` is at most the `j`-th lowest of `T|_K` plus `ε`
  (`LocalTerms.eigenvalues_le_effectiveOn`).

The last two statements, and the next ones, assume that every `V_k` violates some `h_n`
(`IsOffDiagonal`).

What needs a condition: that the lowest eigenvalue of `λ N + V` is that of `T|_K` within `ε`. It
holds when the ground state of `λ N + T` is unviolated (`LocalTerms.abs_sub_le_of_forall_le`), and
that is the case

* if violations can be repaired and `4 z J ≤ λ` (`LocalTerms.abs_sub_le_of_repairable`), whatever
  the number of terms;
* if `z J + π |κ| z J² / λ ≤ λ` (`LocalTerms.abs_sub_le_of_card_le`), without a repair.

What does not follow: that the eigenvalues of `λ N + V` above the lowest are those of `T|_K`. The
spectrum of `T|_K` is extensive, and for many terms it overlaps the eigenvalues of `λ N + T` on
violated vectors.

This file states no gauge theory, and belongs in QICLean with `LGT.SchriefferWolff`.

Source: the application is arXiv:1503.02312, `eq:HG`, lines 1749–1760. The comparison of
ground-state energies is the second-order case of Theorem `thm:local` (line 1937) of Bravyi,
DiVincenzo and Loss, arXiv:1105.0675, for a different class of Hamiltonians: `H₀` is there a sum of
terms on single spins and the theorem has no further hypothesis; here the terms of `H₀` commute but
may overlap, and the repair, or the bound on the number of terms, is an additional hypothesis. That
paper states nothing about the other eigenvalues.
-/

namespace LGT

namespace SchriefferWolff

open Module.End ContinuousLinearMap Submodule PeriodicAverage

open scoped InnerProductSpace Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-! ### Weyl's inequality up to a unitary -/

section Weyl

variable {n : ℕ} {S T : E →ₗ[ℂ] E}

private theorem eigenvalues_le_of_isometry (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (hn : Module.finrank ℂ E = n) (W : E ≃ₗᵢ[ℂ] E) {η : ℝ}
    (hη : ∀ x, ‖T (W x) - W (S x)‖ ≤ η * ‖x‖) (i : Fin n) :
    hT.eigenvalues hn i ≤ hS.eigenvalues hn i + η := by
  set Z := span ℂ (hS.eigenvectorBasis hn '' Set.Ici i)
  refine hT.eigenvalue_le_of_trial_subspace hn (Z.map (W.toLinearEquiv : E →ₗ[ℂ] E)) _ ?_ i ?_
  · rintro _ ⟨x, hx, rfl⟩
    have h1 := Feshbach.re_inner_apply_le_of_mem_span_Ici hS hn i hx
    change (⟪W x, T (W x)⟫_ℂ).re ≤ _ * ‖W x‖ ^ 2
    have h2 : ⟪W x, T (W x)⟫_ℂ = ⟪x, S x⟫_ℂ + ⟪W x, T (W x) - W (S x)⟫_ℂ := by
      rw [inner_sub_right, W.inner_map_map]
      ring
    have h3 := (RCLike.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (W x) (T (W x) - W (S x)))
    have h4 := mul_le_mul_of_nonneg_left (hη x) (norm_nonneg x)
    rw [h2, Complex.add_re, W.norm_map]
    rw [W.norm_map] at h3
    change (⟪x, S x⟫_ℂ).re ≤ _ at h1
    change (⟪W x, T (W x) - W (S x)⟫_ℂ).re ≤ _ at h3
    nlinarith
  · rw [LinearEquiv.finrank_map_eq, Feshbach.finrank_span_eigenvectorBasis_Ici hS hn i]

/-- **Weyl's inequality up to a unitary**: if `‖T W x - W S x‖ ≤ η ‖x‖` for a unitary `W`, the
sorted eigenvalues of `S` and `T` differ by at most `η`. -/
theorem abs_eigenvalues_sub_le_of_isometry (hS : S.IsSymmetric) (hT : T.IsSymmetric)
    (hn : Module.finrank ℂ E = n) (W : E ≃ₗᵢ[ℂ] E) {η : ℝ}
    (hη : ∀ x, ‖T (W x) - W (S x)‖ ≤ η * ‖x‖) (i : Fin n) :
    |hS.eigenvalues hn i - hT.eigenvalues hn i| ≤ η := by
  have h1 := eigenvalues_le_of_isometry hS hT hn W hη i
  have h2 := eigenvalues_le_of_isometry hT hS hn W.symm (η := η) (fun x ↦ ?_) i
  · exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · have h3 := hη (W.symm x)
    rw [W.apply_symm_apply, W.symm.norm_map] at h3
    rw [← W.norm_map, map_sub, W.apply_symm_apply, norm_sub_rev]
    exact h3

end Weyl

variable [CompleteSpace E]

/-- **The effective Hamiltonian to second order**, without the penalty: `T = 𝒟(V) + T₂`. -/
noncomputable def effectiveTerm (N V : E →L[ℂ] E) (lam : ℝ) : E →L[ℂ] E :=
  average N V + secondOrder N V lam

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {h : ι → E →L[ℂ] E} {V : κ → E →L[ℂ] E}
  {Y : κ → Finset ι} {nb : κ → Finset κ} {z : ℕ} {J lam : ℝ}

namespace LocalTerms

variable (L : LocalTerms h V Y nb z J)
include L

omit [FiniteDimensional ℂ E] in
theorem isSelfAdjoint_effectiveTerm :
    IsSelfAdjoint (effectiveTerm (∑ n, h n) (∑ k, V k) lam) :=
  (isSelfAdjoint_average L.isSelfAdjoint_N L.isSelfAdjoint_V).add
    (isSelfAdjoint_secondOrder L.isSelfAdjoint_N L.isSelfAdjoint_V)

omit [FiniteDimensional ℂ E] in
theorem commute_effectiveTerm : Commute (∑ n, h n) (effectiveTerm (∑ n, h n) (∑ k, V k) lam) :=
  (commute_average_self _ L.periodic).add_right (commute_secondOrder L.periodic)

omit [FiniteDimensional ℂ E] in
/-- `λ N + V` is symmetric. -/
theorem isSymmetric_hamiltonian :
    ((lam • ∑ n, h n + ∑ k, V k : E →L[ℂ] E) : E →ₗ[ℂ] E).IsSymmetric :=
  isSelfAdjoint_iff_isSymmetric.mp
    (((IsSelfAdjoint.all lam).smul L.isSelfAdjoint_N).add L.isSelfAdjoint_V)

omit [FiniteDimensional ℂ E] in
/-- `λ N + T` is symmetric. -/
theorem isSymmetric_effective :
    ((lam • ∑ n, h n + effectiveTerm (∑ n, h n) (∑ k, V k) lam : E →L[ℂ] E) :
      E →ₗ[ℂ] E).IsSymmetric :=
  isSelfAdjoint_iff_isSymmetric.mp
    (((IsSelfAdjoint.all lam).smul L.isSelfAdjoint_N).add L.isSelfAdjoint_effectiveTerm)

omit [FiniteDimensional ℂ E] in
/-- **The unitary rotation, on vectors**: there is a unitary `W` with
`‖(λ N + T) W x - W (λ N + V) x‖ ≤ 300 |κ| z² J³ / λ² ‖x‖`. -/
theorem exists_isometry (hl : 0 < lam) (hzJ : z * J ≤ lam) :
    ∃ W : E ≃ₗᵢ[ℂ] E, ∀ x,
      ‖(lam • ∑ n, h n + effectiveTerm (∑ n, h n) (∑ k, V k) lam) (W x) -
          W ((lam • ∑ n, h n + ∑ k, V k) x)‖ ≤
        300 * Fintype.card κ * z ^ 2 * J ^ 3 / lam ^ 2 * ‖x‖ := by
  have hU := rotation_mem_unitary (lam := lam) L.isSelfAdjoint_N L.isSelfAdjoint_V
  have hb := L.norm_rotation_sub_le_cube hl hzJ
  set U := rotation (∑ n, h n) (∑ k, V k) lam
  refine ⟨Unitary.linearIsometryEquiv ⟨U, hU⟩, fun x ↦ ?_⟩
  have h1 : ∀ y, Unitary.linearIsometryEquiv ⟨U, hU⟩ y = U y := fun _ ↦ rfl
  have h2 : star U * U = 1 := (Unitary.mem_iff.mp hU).1
  have h3 : star U (U x) = x := congrArg (fun Z : E →L[ℂ] E ↦ Z x) h2
  have h4 : (U * (lam • ∑ n, h n + ∑ k, V k) * star U - (lam • ∑ n, h n +
      average (∑ n, h n) (∑ k, V k) + secondOrder (∑ n, h n) (∑ k, V k) lam)) (U x) =
      U ((lam • ∑ n, h n + ∑ k, V k) x) -
        (lam • ∑ n, h n + effectiveTerm (∑ n, h n) (∑ k, V k) lam) (U x) := by
    rw [effectiveTerm, ← add_assoc, _root_.sub_apply]
    congr 1
    change U ((lam • ∑ n, h n + ∑ k, V k) (star U (U x))) = _
    rw [h3]
  have h5 := ContinuousLinearMap.le_of_opNorm_le _ hb (U x)
  have h6 : ‖U x‖ = ‖x‖ := (Unitary.linearIsometryEquiv ⟨U, hU⟩).norm_map x
  rw [h4, h6, norm_sub_rev] at h5
  exact h5

/-- **All eigenvalues agree within the error**: the sorted eigenvalues of `λ N + V` and of
`λ N + T` differ by at most `300 |κ| z² J³ / λ²`. -/
theorem abs_eigenvalues_sub_le (hl : 0 < lam) (hzJ : z * J ≤ lam) {d : ℕ}
    (hd : Module.finrank ℂ E = d) (i : Fin d) :
    |(L.isSymmetric_hamiltonian (lam := lam)).eigenvalues hd i -
        (L.isSymmetric_effective (lam := lam)).eigenvalues hd i| ≤
      300 * Fintype.card κ * z ^ 2 * J ^ 3 / lam ^ 2 := by
  obtain ⟨W, hW⟩ := L.exists_isometry hl hzJ
  exact abs_eigenvalues_sub_le_of_isometry _ _ hd W hW i

variable {K : Submodule ℂ E} {R : E →ₗ[ℂ] E} (hoff : IsOffDiagonal h V Y)
  (H : IsPenalty h) (hK : ∀ x, x ∈ K ↔ ∀ n, h n x = 0)
  (hR : ∀ x ∈ K, R ((∑ k, V k) x) ∈ Kᗮ ∧ lam • (∑ n, h n) (R ((∑ k, V k) x)) = (∑ k, V k) x)
include hoff H hK

omit L hoff [CompleteSpace E] in
private theorem mem_iff (x : E) : x ∈ K ↔ (∑ n, h n) x = 0 := by
  rw [hK]
  refine ⟨fun hx ↦ ?_, fun hx n ↦ ?_⟩
  · rw [_root_.sum_apply]
    exact Finset.sum_eq_zero fun n _ ↦ hx n
  · rw [_root_.sum_apply] at hx
    exact mem_kernelOn.mp (H.mem_kernelOn_of_sum_eq_zero hx) n (Finset.mem_univ n)

omit L H [Fintype ι] [FiniteDimensional ℂ E] [CompleteSpace E] in
private theorem inner_eq_zero {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    ⟪y, (∑ k, V k) x⟫_ℂ = 0 := by
  rw [_root_.sum_apply, inner_sum]
  exact Finset.sum_eq_zero fun k _ ↦ hoff.inner_eq_zero k subset_rfl
    (mem_kernelOn.mpr fun n _ ↦ (hK x).mp hx n) (mem_kernelOn.mpr fun n _ ↦ (hK y).mp hy n)

include hR

/-- **On the unviolated subspace `T` is the second-order effective Hamiltonian**
`T x = -P V R V x` of `LGT.Feshbach.effective`. -/
theorem effectiveTerm_apply_of_mem (hl : 0 < lam) {x : E} (hx : x ∈ K) :
    effectiveTerm (∑ n, h n) (∑ k, V k) lam x =
      Feshbach.effective K (∑ k, V k : E →L[ℂ] E) R x := by
  have hK' := mem_iff H hK
  have hVK : ∀ x ∈ K, ∀ y ∈ K, ⟪y, (∑ k, V k) x⟫_ℂ = 0 := fun x hx y hy ↦
    inner_eq_zero hoff hK hx hy
  rw [effectiveTerm, _root_.add_apply,
    average_apply_eq_zero_of_mem L.isSelfAdjoint_N L.periodic hK' hVK hx, zero_add,
    secondOrder_apply_of_mem L.isSelfAdjoint_N L.isSelfAdjoint_V L.periodic hl.ne' hK' hVK hR hx]

private theorem coe_effectiveOn (hl : 0 < lam) (x : K) :
    ((Feshbach.effectiveOn K (∑ k, V k : E →L[ℂ] E) R x : K) : E) =
      (lam • ∑ n, h n + effectiveTerm (∑ n, h n) (∑ k, V k) lam) x := by
  rw [_root_.add_apply, _root_.smul_apply, (mem_iff H hK x).mp x.property, smul_zero, zero_add,
    L.effectiveTerm_apply_of_mem hoff H hK hR hl x.property]
  rfl

/-- `-P V R V P` is symmetric on the unviolated subspace. -/
theorem isSymmetric_effectiveOn (hl : 0 < lam) :
    (Feshbach.effectiveOn K (∑ k, V k : E →L[ℂ] E) R).IsSymmetric := fun x y ↦ by
  rw [coe_inner, coe_inner, L.coe_effectiveOn hoff H hK hR hl, L.coe_effectiveOn hoff H hK hR hl]
  exact L.isSymmetric_effective x y

/-- **Every eigenvalue of the effective Hamiltonian of the unviolated subspace is an eigenvalue of
`λ N + V` within the error.** -/
theorem exists_hasEigenvalue_abs_sub_le (hl : 0 < lam) (hzJ : z * J ≤ lam) {μ : ℝ}
    (hμ : HasEigenvalue (Feshbach.effectiveOn K (∑ k, V k : E →L[ℂ] E) R) (μ : ℂ)) :
    ∃ e : ℝ, HasEigenvalue ((lam • ∑ n, h n + ∑ k, V k : E →L[ℂ] E) : E →ₗ[ℂ] E) (e : ℂ) ∧
      |μ - e| ≤ 300 * Fintype.card κ * z ^ 2 * J ^ 3 / lam ^ 2 := by
  obtain ⟨W, hW⟩ := L.exists_isometry hl hzJ
  obtain ⟨y, hy⟩ := hμ.exists_hasEigenvector
  have hy1 : (lam • ∑ n, h n + effectiveTerm (∑ n, h n) (∑ k, V k) lam) (y : E) =
      (μ : ℂ) • (y : E) := by
    rw [← L.coe_effectiveOn hoff H hK hR hl]
    exact congrArg Subtype.val hy.apply_eq_smul
  have hy0 : (y : E) ≠ 0 := fun h0 ↦ hy.2 (Subtype.ext h0)
  have h1 := hW (W.symm y)
  rw [W.apply_symm_apply, hy1] at h1
  refine Feshbach.exists_hasEigenvalue_abs_sub_le L.isSymmetric_hamiltonian
    (φ := W.symm y) (fun h0 ↦ hy0 (by rw [← W.apply_symm_apply (y : E), h0, map_zero])) ?_
  rw [norm_sub_rev, ← W.norm_map, map_sub, map_smul, W.apply_symm_apply]
  exact h1

/-- **Upper bounds for the low eigenvalues, with multiplicity**: with both spectra sorted, the
`j`-th lowest eigenvalue of `λ N + V` is at most the `j`-th lowest eigenvalue of the effective
Hamiltonian of the unviolated subspace plus the error (`j = m - i` below). For the lowest
eigenvalue: the ground energy per term is at most the effective one plus
`300 z² J³ / λ²`. -/
theorem eigenvalues_le_effectiveOn (hl : 0 < lam) (hzJ : z * J ≤ lam) {d m : ℕ}
    (hd : Module.finrank ℂ E = d) (hm : Module.finrank ℂ K = m) (i : Fin m)
    (hi : d - m + i < d) :
    (L.isSymmetric_hamiltonian (lam := lam)).eigenvalues hd ⟨d - m + i, hi⟩ ≤
      (L.isSymmetric_effectiveOn hoff H hK hR hl).eigenvalues hm i +
        300 * Fintype.card κ * z ^ 2 * J ^ 3 / lam ^ 2 := by
  have hS := L.isSymmetric_effectiveOn hoff H hK hR hl
  have hmd : m ≤ d := hm ▸ hd ▸ K.finrank_le
  have h1 := (abs_sub_le_iff.mp (L.abs_eigenvalues_sub_le hl hzJ hd ⟨d - m + i, hi⟩)).1
  have h2 : (L.isSymmetric_effective (lam := lam)).eigenvalues hd ⟨d - m + i, hi⟩ ≤
      hS.eigenvalues hm i := by
    refine (L.isSymmetric_effective (lam := lam)).eigenvalue_le_of_trial_subspace hd
      ((span ℂ (hS.eigenvectorBasis hm '' Set.Ici i)).map K.subtype) _ ?_ _ ?_
    · rintro _ ⟨x, hx, rfl⟩
      have h3 := Feshbach.re_inner_apply_le_of_mem_span_Ici hS hm i hx
      rw [coe_inner, L.coe_effectiveOn hoff H hK hR hl] at h3
      exact h3
    · rw [← (Submodule.equivMapOfInjective K.subtype K.subtype_injective _).finrank_eq,
        Feshbach.finrank_span_eigenvectorBasis_Ici hS hm i]
      have := i.isLt
      simp only
      omega
  linarith

/-- **The ground energy within `O(|κ| J³ / λ²)`, when the ground state of `λ N + T` is
unviolated**: if the lowest eigenvalue `μ` of the effective Hamiltonian of the unviolated subspace
is a lower bound of `λ N + T` on the whole space, it differs from the lowest eigenvalue of
`λ N + V` by at most `300 |κ| z² J³ / λ²`. Without the condition only the upper bound of
`eigenvalues_le_effectiveOn` holds. -/
theorem abs_sub_le_of_forall_le (hl : 0 < lam) (hzJ : z * J ≤ lam) {e μ : ℝ}
    (he : IsLeast {e : ℝ | HasEigenvalue
      ((lam • ∑ n, h n + ∑ k, V k : E →L[ℂ] E) : E →ₗ[ℂ] E) (e : ℂ)} e)
    (hμ : IsLeast {μ : ℝ | HasEigenvalue
      (Feshbach.effectiveOn K (∑ k, V k : E →L[ℂ] E) R) (μ : ℂ)} μ)
    (hlow : ∀ x, μ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (lam • ∑ n, h n +
      effectiveTerm (∑ n, h n) (∑ k, V k) lam) x⟫_ℂ) :
    |e - μ| ≤ 300 * Fintype.card κ * z ^ 2 * J ^ 3 / lam ^ 2 := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · obtain ⟨e', he', hd⟩ := L.exists_hasEigenvalue_abs_sub_le hoff H hK hR hl hzJ hμ.1
    have h1 := he.2 he'
    have h2 := (abs_sub_le_iff.mp hd).2
    linarith
  · obtain ⟨W, hW⟩ := L.exists_isometry hl hzJ
    obtain ⟨x, hx⟩ := he.1.exists_hasEigenvector
    have hx1 : (lam • ∑ n, h n + ∑ k, V k) x = (e : ℂ) • x := hx.apply_eq_smul
    have h1 := hlow (W x)
    have h2 := hW x
    rw [hx1, map_smul] at h2
    set Q := (lam • ∑ n, h n + effectiveTerm (∑ n, h n) (∑ k, V k) lam) (W x)
    have h3 : RCLike.re ⟪W x, Q⟫_ℂ = e * ‖x‖ ^ 2 + RCLike.re ⟪W x, Q - (e : ℂ) • W x⟫_ℂ := by
      have h4 : ⟪W x, (e : ℂ) • W x⟫_ℂ = ((e * ‖x‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_smul_right, inner_self_eq_norm_sq_to_K, W.norm_map]
        push_cast
        rfl
      rw [inner_sub_right, map_sub, h4]
      change _ = _ + (_ - (((e * ‖x‖ ^ 2 : ℝ) : ℂ)).re)
      rw [Complex.ofReal_re]
      ring
    have h5 := (RCLike.re_le_norm _).trans
      (norm_inner_le_norm (𝕜 := ℂ) (W x) (Q - (e : ℂ) • W x))
    have h6 := mul_le_mul_of_nonneg_left h2 (norm_nonneg x)
    rw [W.norm_map] at h1 h5
    have hx0 : 0 < ‖x‖ ^ 2 := by
      have := norm_pos_iff.mpr hx.2
      positivity
    refine le_of_mul_le_mul_right ?_ hx0
    nlinarith

/-- The second-order form on the unviolated subspace is bounded below by the lowest eigenvalue. -/
private theorem le_re_inner_secondOrder (hl : 0 < lam) {μ : ℝ}
    (hμ : IsLeast {μ : ℝ | HasEigenvalue
      (Feshbach.effectiveOn K (∑ k, V k : E →L[ℂ] E) R) (μ : ℂ)} μ) {y : E} (hyK : y ∈ K) :
    μ * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, secondOrder (∑ n, h n) (∑ k, V k) lam y⟫_ℂ := by
  have h1 := le_re_inner_of_forall_hasEigenvalue
    (L.isSymmetric_effectiveOn hoff H hK hR hl) (fun ν hν ↦ hμ.2 hν) ⟨y, hyK⟩
  rw [coe_inner, L.coe_effectiveOn hoff H hK hR hl, _root_.add_apply, _root_.smul_apply,
    (mem_iff H hK y).mp hyK, smul_zero, zero_add, effectiveTerm, _root_.add_apply,
    average_apply_eq_zero_of_mem L.isSelfAdjoint_N L.periodic (mem_iff H hK)
      (fun x hx y hy ↦ inner_eq_zero hoff hK hx hy) hyK, zero_add] at h1
  exact h1

/-- **The ground energy when violations can be repaired.** If violations can be repaired
(`LGT.SchriefferWolff.Repairable`) and `4 z J ≤ λ`, the lowest eigenvalue of `λ N + V` and that
of the effective Hamiltonian `-P V R V P` of the unviolated subspace differ by at most
`300 |κ| z² J³ / λ²`: an error per term independent of the number of terms, under a condition on
`λ` independent of it. -/
theorem abs_sub_le_of_repairable [DecidableEq ι]
    (hsa : ∀ s : Finset ι, IsSelfAdjoint (∑ k with ¬Disjoint (Y k) s, V k))
    {q : ι → E →L[ℂ] E} (hq : Repairable h V Y q) (hJ : 0 ≤ J) (hl : 0 < lam)
    (hzJ : 4 * (z * J) ≤ lam) {e μ : ℝ}
    (he : IsLeast {e : ℝ | HasEigenvalue
      ((lam • ∑ n, h n + ∑ k, V k : E →L[ℂ] E) : E →ₗ[ℂ] E) (e : ℂ)} e)
    (hμ : IsLeast {μ : ℝ | HasEigenvalue
      (Feshbach.effectiveOn K (∑ k, V k : E →L[ℂ] E) R) (μ : ℂ)} μ) :
    |e - μ| ≤ 300 * Fintype.card κ * z ^ 2 * J ^ 3 / lam ^ 2 := by
  have hzJ0 : 0 ≤ z * J := by positivity
  have hcond : z * J + 2 * π * z ^ 2 * J ^ 2 / lam ≤ lam := by
    have h1 : 2 * π * z ^ 2 * J ^ 2 / lam ≤ 2 * π * (z * J) / 4 := by
      rw [div_le_iff₀ hl]
      have := mul_le_mul_of_nonneg_left hzJ (by positivity : 0 ≤ 2 * π * (z * J) / 4)
      nlinarith
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  refine L.abs_sub_le_of_forall_le hoff H hK hR hl (by linarith) he hμ fun x ↦ ?_
  rw [effectiveTerm, ← add_assoc]
  exact L.le_re_inner_of_repairable H hoff hsa hq hJ hl hcond (fun y hy ↦
    L.le_re_inner_secondOrder hoff H hK hR hl hμ ((hK y).mpr hy)) x

/-- **The ground energy when `|κ| J² ≲ λ²`**, without a repair: if
`z J + π |κ| z J² / λ ≤ λ`, the lowest eigenvalues of `λ N + V` and of the effective Hamiltonian
of the unviolated subspace differ by at most `300 |κ| z² J³ / λ²`. The condition involves the
number of terms, but is weaker than `‖V‖ ≲ λ`, which asks for `|κ| J ≲ λ`. -/
theorem abs_sub_le_of_card_le (hJ : 0 ≤ J) (hl : 0 < lam)
    (hzJ : z * J + π * Fintype.card κ * z * J ^ 2 / lam ≤ lam) {e μ : ℝ}
    (he : IsLeast {e : ℝ | HasEigenvalue
      ((lam • ∑ n, h n + ∑ k, V k : E →L[ℂ] E) : E →ₗ[ℂ] E) (e : ℂ)} e)
    (hμ : IsLeast {μ : ℝ | HasEigenvalue
      (Feshbach.effectiveOn K (∑ k, V k : E →L[ℂ] E) R) (μ : ℂ)} μ) :
    |e - μ| ≤ 300 * Fintype.card κ * z ^ 2 * J ^ 3 / lam ^ 2 := by
  have hN := L.isSelfAdjoint_N
  have hK' := mem_iff H hK
  have hzJ1 : z * J ≤ lam := by
    have : 0 ≤ π * Fintype.card κ * z * J ^ 2 / lam := by positivity
    linarith
  refine L.abs_sub_le_of_forall_le hoff H hK hR hl hzJ1 he hμ fun x ↦ ?_
  set N := ∑ n, h n with hNdef
  set Q := lam • N + effectiveTerm N (∑ k, V k) lam with hQ
  -- `μ ≤ 0`
  have hμ0 : μ ≤ 0 := by
    obtain ⟨y, hy⟩ := hμ.1.exists_hasEigenvector
    have hy1 : ((Feshbach.effectiveOn K (∑ k, V k : E →L[ℂ] E) R y : K) : E) =
        (μ : ℂ) • (y : E) := congrArg Subtype.val hy.apply_eq_smul
    have h1 := L.le_re_inner_secondOrder hoff H hK hR hl hμ y.property
    have h2 : RCLike.re ⟪(y : E), secondOrder N (∑ k, V k) lam y⟫_ℂ ≤ 0 := by
      rw [secondOrder, average_apply_of_mem hN L.periodic hK' _ y.property,
        ← K.inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr y.property,
        re_inner_secondOrder_of_mem hN L.isSelfAdjoint_V L.periodic hl.ne' hK'
          (fun x hx y hy ↦ inner_eq_zero hoff hK hx hy) y.property, neg_nonpos]
      refine mul_nonneg hl.le ?_
      rw [_root_.sum_apply, inner_sum, map_sum]
      exact Finset.sum_nonneg fun n _ ↦ H.re_inner_nonneg n _
    have hy0 : 0 < ‖(y : E)‖ ^ 2 := by
      have : (y : E) ≠ 0 := fun h0 ↦ hy.2 (Subtype.ext h0)
      positivity
    by_contra hpos
    have := mul_pos (not_le.mp hpos) hy0
    linarith
  have hKk : K = kernelOn h Finset.univ := by
    ext y
    rw [hK, mem_kernelOn]
    simp
  have hcQ : Commute Q (kernelProj h Finset.univ) := H.commute_kernelProj <|
    (((Commute.refl N).smul_right lam).add_right (L.commute_effectiveTerm (lam := lam))).symm
  set P := kernelProj h Finset.univ
  have hP : P = K.starProjection := by
    subst hKk
    rfl
  set u := P x
  set w := x - P x
  have hu : u ∈ K := by
    simp only [u, hP]
    exact K.starProjection_apply_mem x
  have hw : w ∈ (kernelOn h Finset.univ)ᗮ :=
    (kernelOn h Finset.univ).sub_starProjection_mem_orthogonal x
  have hQu : Q u ∈ K := by
    have h1 : Q u = P (Q x) := congrArg (fun Z : E →L[ℂ] E ↦ Z x) hcQ.eq
    rw [h1, hP]
    exact K.starProjection_apply_mem _
  have hQs : IsSelfAdjoint Q :=
    ((IsSelfAdjoint.all lam).smul hN).add L.isSelfAdjoint_effectiveTerm
  have hwu : ∀ v ∈ K, ⟪v, w⟫_ℂ = 0 := fun v hv ↦ hw v (hKk ▸ hv)
  have huw : ⟪u, Q w⟫_ℂ = 0 := by
    have h1 : ⟪Q u, w⟫_ℂ = ⟪u, Q w⟫_ℂ := (isSelfAdjoint_iff_isSymmetric.mp hQs) u w
    rw [← h1, hwu _ hQu]
  have hwQu : ⟪w, Q u⟫_ℂ = 0 := by rw [← inner_conj_symm, hwu _ hQu, map_zero]
  have hx : x = u + w := by simp only [u, w]; abel
  have hsplit : RCLike.re ⟪x, Q x⟫_ℂ = RCLike.re ⟪u, Q u⟫_ℂ + RCLike.re ⟪w, Q w⟫_ℂ := by
    conv_lhs => rw [hx, map_add, inner_add_left, inner_add_right, inner_add_right, huw, hwQu]
    simp
  have hnorm : ‖x‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    conv_lhs => rw [hx]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u w (hwu u hu)
  have h1 : μ * ‖u‖ ^ 2 ≤ RCLike.re ⟪u, Q u⟫_ℂ := by
    have h2 : Q u = secondOrder N (∑ k, V k) lam u := by
      rw [hQ, _root_.add_apply, _root_.smul_apply, (hK' u).mp hu, smul_zero, zero_add,
        effectiveTerm, _root_.add_apply, average_apply_eq_zero_of_mem hN L.periodic hK'
          (fun x hx y hy ↦ inner_eq_zero hoff hK hx hy) hu, zero_add]
    rw [h2]
    exact L.le_re_inner_secondOrder hoff H hK hR hl hμ hu
  have h2 : 0 ≤ RCLike.re ⟪w, Q w⟫_ℂ := by
    have h3 := (abs_le.mp (L.abs_re_inner_average_le H hJ hoff w)).1
    have h4 : -(Fintype.card κ * z * (2 * (π / (2 * lam) * J) * J) * ‖w‖ ^ 2) ≤
        RCLike.re ⟪w, secondOrder N (∑ k, V k) lam w⟫_ℂ := by
      have h5 := (RCLike.abs_re_le_norm _).trans
        (norm_inner_le_norm (𝕜 := ℂ) w (secondOrder N (∑ k, V k) lam w))
      have h6 := mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.le_of_opNorm_le _ (L.norm_secondOrder_le hl) w) (norm_nonneg w)
      have h7 := (abs_le.mp h5).1
      nlinarith
    have h5 : ‖w‖ ^ 2 ≤ RCLike.re ⟪w, N w⟫_ℂ := by
      rw [hNdef, _root_.sum_apply, inner_sum, map_sum]
      exact H.norm_sq_le_of_mem_orthogonal Finset.univ hw
    have h6 : RCLike.re ⟪w, Q w⟫_ℂ = lam * RCLike.re ⟪w, N w⟫_ℂ +
        (RCLike.re ⟪w, average N (∑ k, V k) w⟫_ℂ +
          RCLike.re ⟪w, secondOrder N (∑ k, V k) lam w⟫_ℂ) := by
      rw [hQ, effectiveTerm, _root_.add_apply, _root_.add_apply, _root_.smul_apply,
        inner_add_right, inner_add_right, inner_smul_right_eq_smul, map_add, map_add,
        RCLike.smul_re]
    have h7 : (Fintype.card κ : ℝ) * z * (2 * (π / (2 * lam) * J) * J) =
        π * Fintype.card κ * z * J ^ 2 / lam := by
      field_simp
    rw [h7] at h4
    have h8 := mul_le_mul_of_nonneg_left h5 (sub_nonneg.mpr hzJ1)
    have h9 := mul_le_mul_of_nonneg_right hzJ (sq_nonneg ‖w‖)
    rw [h6]
    nlinarith
  rw [hsplit, hnorm]
  nlinarith [mul_nonneg (neg_nonneg.mpr hμ0) (sq_nonneg ‖w‖)]

end LocalTerms

end SchriefferWolff

end LGT
