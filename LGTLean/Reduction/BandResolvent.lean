/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.AsymptoticBand

/-!
# An isolated band of eigenvalues of a self-adjoint operator

Let `A` be a self-adjoint operator with orthonormal eigenvectors `Ψ_0, …, Ψ_m` in a subspace `F`
that is preserved by the resolvents. Let the eigenvalues of `Ψ_1, …, Ψ_m` lie in `[-δ, δ]`, that
of `Ψ_0` outside `(-γ, γ)`, and let `⟨x, A x⟩ ≥ γ ‖x‖²` for the vectors `x` of `F` in the domain
that are orthogonal to all `Ψ_j`. This is the situation of a band of one particle above the
ground state `Ψ_0`, with `A = H - E` for an energy `E` in the band.

The span `W` of `Ψ_1, …, Ψ_m` and `F ⊓ Wᗮ` satisfy the hypotheses of
`LGT.IsAsymptoticallyLocal.of_band` (`LGT.IsIsolatedBand`). So for a family of such operators the
projections on the band preserve the asymptotically local families
(`LGT.IsAsymptoticallyLocal.band_projection`), and so does `A` on the band
(`LGT.IsAsymptoticallyLocal.apply_of_band`). No gauge theory is mentioned; this file belongs in
QICLean.
-/

open Filter Topology ManyBody
open scoped InnerProductSpace

noncomputable section

namespace LGT

section Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {m : ℕ}

/-- **An isolated band** of a self-adjoint operator `A` in the subspace `F`. -/
structure IsIsolatedBand (A : E →ₗ.[ℂ] E) (F : Submodule ℂ E) (Ψ : Fin (m + 1) → E)
    (lam : Fin (m + 1) → ℝ) (δ γ : ℝ) : Prop where
  /-- The vectors are orthonormal. -/
  orthonormal : Orthonormal ℂ Ψ
  /-- They are eigenvectors. -/
  eigen : ∀ j, (Ψ j, (lam j : ℂ) • Ψ j) ∈ A.graph
  /-- They lie in the subspace. -/
  mem : ∀ j, Ψ j ∈ F
  /-- The eigenvalues of the band. -/
  abs_le : ∀ j : Fin m, |lam j.succ| ≤ δ
  /-- The eigenvalue of the ground state is not close to zero. -/
  le_abs : γ ≤ |lam 0|
  /-- The bound of the gap is not negative. -/
  gap_nonneg : 0 ≤ γ
  /-- The gap above the band. -/
  gap : ∀ x y, (x, y) ∈ A.graph → x ∈ F → (∀ j, ⟪Ψ j, x⟫_ℂ = 0) → γ * ‖x‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re

namespace IsIsolatedBand

variable {A : E →ₗ.[ℂ] E} {F : Submodule ℂ E} {Ψ : Fin (m + 1) → E} {lam : Fin (m + 1) → ℝ}
  {δ γ : ℝ}

/-- The space of the band. -/
def _root_.LGT.bandSpan (Ψ : Fin (m + 1) → E) : Submodule ℂ E :=
  Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ)

/-- **On the band the operator is bounded by `δ`.** -/
theorem exists_apply (h : IsIsolatedBand A F Ψ lam δ γ) (hδ : 0 ≤ δ) {w : E}
    (hw : w ∈ bandSpan Ψ) : ∃ y ∈ bandSpan Ψ, (w, y) ∈ A.graph ∧ ‖y‖ ≤ δ * ‖w‖ := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hw
  have ho : Orthonormal ℂ fun j : Fin m ↦ Ψ j.succ :=
    h.orthonormal.comp _ (Fin.succ_injective m)
  have hn : ∀ c : Fin m → ℂ, ‖∑ j, c j • Ψ j.succ‖ ^ 2 = ∑ j, ‖c j‖ ^ 2 := fun c ↦ by
    have h1 := ho.inner_sum c c Finset.univ
    rw [inner_self_eq_norm_sq_to_K] at h1
    have h2 : (((‖∑ j, c j • Ψ j.succ‖ ^ 2 : ℝ)) : ℂ) = ((∑ j, ‖c j‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine h1.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [Complex.conj_mul']
    exact_mod_cast h2
  refine ⟨∑ j, (c j * lam j.succ) • Ψ j.succ, Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), ?_, ?_⟩
  · have h1 := A.graph.sum_mem (t := Finset.univ) fun (j : Fin m) _ ↦
      A.graph.smul_mem (c j) (h.eigen j.succ)
    have h2 : ∑ j, c j • (Ψ j.succ, (lam j.succ : ℂ) • Ψ j.succ) =
        (∑ j, c j • Ψ j.succ, ∑ j, (c j * lam j.succ) • Ψ j.succ) := by
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]
        rfl
      · rw [Prod.snd_sum]
        exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
    rwa [h2] at h1
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, hn, hn, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_mul, mul_pow, mul_comm, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (h.abs_le j) 2)
      (sq_nonneg _)

variable [CompleteSpace E] (hA : IsSelfAdjoint A) {μ : ℝ} (hμ : μ ≠ 0)

/-- The resolvent on an eigenvector. -/
theorem resolventI_apply (h : IsIsolatedBand A F Ψ lam δ γ) (j : Fin (m + 1)) :
    hA.resolventI hμ (Ψ j) = ((lam j : ℂ) + μ * Complex.I)⁻¹ • Ψ j := by
  have h0 : (lam j : ℂ) + μ * Complex.I ≠ 0 := fun h0 ↦ hμ (by
    have h1 := congrArg Complex.im h0
    simpa using h1)
  have h1 := hA.resolventI_apply_add hμ (h.eigen j)
  rw [← add_smul, map_smul] at h1
  rw [← h1, smul_smul, inv_mul_cancel₀ h0, one_smul, h1]

/-- The resolvents preserve the band. -/
theorem resolventI_mem (h : IsIsolatedBand A F Ψ lam δ γ) {w : E} (hw : w ∈ bandSpan Ψ) :
    hA.resolventI hμ w ∈ bandSpan Ψ := by
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨j, rfl⟩ := hw
    change hA.resolventI hμ (Ψ j.succ) ∈ _
    rw [h.resolventI_apply hA hμ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add w w' _ _ h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
  | smul r w _ h1 => rw [map_smul]; exact Submodule.smul_mem _ _ h1

/-- The resolvents preserve the rest of the subspace. -/
theorem resolventI_mem_rest (h : IsIsolatedBand A F Ψ lam δ γ)
    (hF : ∀ w ∈ F, hA.resolventI hμ w ∈ F) {w : E} (hw : w ∈ F ⊓ (bandSpan Ψ)ᗮ) :
    hA.resolventI hμ w ∈ F ⊓ (bandSpan Ψ)ᗮ := by
  refine ⟨hF w hw.1, (Submodule.mem_orthogonal _ _).2 fun u hu ↦ ?_⟩
  have h1 := hA.inner_resolventI (neg_ne_zero.2 hμ) u w
  simp only [neg_neg] at h1
  rw [← h1]
  exact (Submodule.mem_orthogonal _ _).1 hw.2 _ (h.resolventI_mem hA (neg_ne_zero.2 hμ) hu)

include hA in
/-- **Away from the band the operator is bounded from below.** -/
theorem sq_mul_norm_sq_le (h : IsIsolatedBand A F Ψ lam δ γ) {x y : E} (hxy : (x, y) ∈ A.graph)
    (hx : x ∈ F ⊓ (bandSpan Ψ)ᗮ) : γ ^ 2 * ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  set α := ⟪Ψ 0, x⟫_ℂ with hα
  have hΨ0 : ‖Ψ 0‖ = 1 := h.orthonormal.1 0
  have h1 : (x - α • Ψ 0, y - α • (lam 0 : ℂ) • Ψ 0) ∈ A.graph :=
    A.graph.sub_mem hxy (A.graph.smul_mem α (h.eigen 0))
  set x' := x - α • Ψ 0 with hx'
  set y' := y - α • (lam 0 : ℂ) • Ψ 0 with hy'
  have h2 : ⟪Ψ 0, x'⟫_ℂ = 0 := by
    rw [hx', inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hΨ0]
    simp [hα]
  have h3 : ∀ j, ⟪Ψ j, x'⟫_ℂ = 0 := fun j ↦ by
    refine Fin.cases h2 (fun j ↦ ?_) j
    rw [hx', inner_sub_right, inner_smul_right, h.orthonormal.2 (Fin.succ_ne_zero j), mul_zero,
      sub_zero]
    exact (Submodule.mem_orthogonal _ _).1 hx.2 _ (Submodule.subset_span ⟨j, rfl⟩)
  have h4 : ⟪Ψ 0, y'⟫_ℂ = 0 := by
    have h5 := hA.mem_graph_iff_inner.1 h1 _ _ (h.eigen 0)
    rw [← h5, inner_smul_left, h2, mul_zero]
  have h5 := h.gap x' y' h1 (F.sub_mem hx.1 (F.smul_mem _ (h.mem 0))) h3
  have h6 : γ * ‖x'‖ ≤ ‖y'‖ := by
    by_cases h0 : ‖x'‖ = 0
    · rw [h0, mul_zero]
      exact norm_nonneg _
    · have h7 : 0 < ‖x'‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h8 := h5.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
      refine le_of_mul_le_mul_left ?_ h7
      linarith
  have hpyth : ∀ (r : ℂ) (u : E), ⟪Ψ 0, u⟫_ℂ = 0 → ‖u + r • Ψ 0‖ ^ 2 = ‖u‖ ^ 2 + ‖r‖ ^ 2 :=
    fun r u hu ↦ by
      have h7 : ⟪u, r • Ψ 0⟫_ℂ = 0 := by
        rw [inner_smul_right, ← inner_conj_symm, hu, map_zero, mul_zero]
      have h8 := norm_add_pow_two (𝕜 := ℂ) u (r • Ψ 0)
      rw [h7, map_zero, mul_zero, add_zero, norm_smul, hΨ0, mul_one] at h8
      exact h8
  have h7 : ‖x‖ ^ 2 = ‖x'‖ ^ 2 + ‖α‖ ^ 2 := by
    rw [← hpyth α x' h2, hx', sub_add_cancel]
  have h8 : ‖y‖ ^ 2 = ‖y'‖ ^ 2 + ‖α * lam 0‖ ^ 2 := by
    rw [← hpyth _ y' h4, hy', smul_smul, sub_add_cancel]
  rw [h7, h8, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_add]
  have h9 : γ ^ 2 * ‖x'‖ ^ 2 ≤ ‖y'‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg h.gap_nonneg (norm_nonneg _)) h6 2
  have h10 : γ ^ 2 * ‖α‖ ^ 2 ≤ ‖α‖ ^ 2 * |lam 0| ^ 2 := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.gap_nonneg h.le_abs 2) (sq_nonneg _)
  exact add_le_add h9 h10

end IsIsolatedBand

end Operator

variable {I : Type*} {l : Filter I} {H : I → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)] {𝒜 : Type*} [AddCommGroup 𝒜]
  [Module ℂ 𝒜] {v : ∀ i, 𝒜 →ₗ[ℂ] H i} {A : ∀ i, H i →ₗ.[ℂ] H i} (hA : ∀ i, IsSelfAdjoint (A i))
  (hc : ∀ μ : ℝ, μ ≠ 0 → IsLocalCore l v A μ) {m : I → ℕ} {F : ∀ i, Submodule ℂ (H i)}
  {Ψ : ∀ i, Fin (m i + 1) → H i} {lam : ∀ i, Fin (m i + 1) → ℝ} {δ γ : ℝ}

include hA hc

/-- **The projections on isolated bands preserve the asymptotically local families**: if
`w_i + w'_i` is asymptotically local, with `w_i` in the band and `w'_i` in the rest of `F_i`,
then `w_i` is. -/
theorem IsAsymptoticallyLocal.band_projection (hδ : 0 ≤ δ) (hγ : 0 < γ) (hδγ : 4 * δ ≤ γ)
    (hB : ∀ᶠ i in l, IsIsolatedBand (A i) (F i) (Ψ i) (lam i) δ γ)
    (hF : ∀ μ : ℝ, ∀ hμ : μ ≠ 0, ∀ᶠ i in l, ∀ w ∈ F i, (hA i).resolventI hμ w ∈ F i)
    {w w' : ∀ i, H i} (hw : ∀ i, w i ∈ bandSpan (Ψ i))
    (hw' : ∀ i, w' i ∈ F i ⊓ (bandSpan (Ψ i))ᗮ) {C : ℝ} (hC : ∀ᶠ i in l, ‖w i‖ + ‖w' i‖ ≤ C)
    (h : IsAsymptoticallyLocal l v fun i ↦ w i + w' i) : IsAsymptoticallyLocal l v w := by
  have hρ : γ / 2 ≠ 0 := by positivity
  refine h.of_band hA hρ hδ (by nlinarith) (by nlinarith) (hc _ hρ) (hc _ (neg_ne_zero.2 hρ))
    (W := fun i ↦ bandSpan (Ψ i)) (W' := fun i ↦ F i ⊓ (bandSpan (Ψ i))ᗮ) (γ := γ)
    ?_ ?_ ?_ hw hw' hC
  · filter_upwards [hB] with i hi w hw
    exact Submodule.smul_mem _ _ (hi.resolventI_mem (hA i) _ (hi.resolventI_mem (hA i) _ hw))
  · filter_upwards [hB] with i hi w hw
    exact hi.exists_apply hδ hw
  · filter_upwards [hB, hF _ hρ, hF _ (neg_ne_zero.2 hρ)] with i hi h1 h2
    exact ⟨fun w hw ↦ hi.resolventI_mem_rest (hA i) hρ h1 hw,
      fun w hw ↦ hi.resolventI_mem_rest (hA i) (neg_ne_zero.2 hρ) h2 hw,
      fun x y hxy hx ↦ hi.sq_mul_norm_sq_le (hA i) hxy hx⟩

/-- **The operator on a band preserves the asymptotically local families.** If `w_i` is in the
domain of `A_i²`, with `A_i² w_i` bounded, and asymptotically local, then `A_i w_i` is, since
`i μ A_i (A_i + i μ)⁻¹ w_i` converges to it for `μ → ∞`, uniformly in `i`. -/
theorem IsAsymptoticallyLocal.apply_of_band {w y y' : ∀ i, H i}
    (hwy : ∀ᶠ i in l, (w i, y i) ∈ (A i).graph ∧ (y i, y' i) ∈ (A i).graph) {C : ℝ}
    (hC : ∀ᶠ i in l, ‖y' i‖ ≤ C) (h : IsAsymptoticallyLocal l v w) :
    IsAsymptoticallyLocal l v y := by
  refine .of_forall_le fun ε hε ↦ ?_
  set μ : ℝ := (|C| + 1) / ε with hμ'
  have hμ0 : 0 < μ := by positivity
  have hμ : μ ≠ 0 := hμ0.ne'
  refine ⟨fun i ↦ (μ * Complex.I) • (w i - (μ * Complex.I) • (hA i).resolventI hμ (w i)),
    (h.sub ((h.resolventI hA hμ (hc μ hμ)).smul _)).smul _, ?_⟩
  filter_upwards [hwy, hC] with i hi hCi
  rw [← (hA i).resolventI_apply_snd hμ hi.1]
  have h1 := (hA i).resolventI_apply_snd hμ hi.2
  have h2 : y i - (μ * Complex.I) • (hA i).resolventI hμ (y i) = (hA i).resolventI hμ (y' i) :=
    h1.symm
  rw [h2]
  have h3 := (hA i).mul_norm_resolventI_le hμ (y' i)
  rw [abs_of_pos hμ0] at h3
  refine le_of_mul_le_mul_left (h3.trans (hCi.trans ?_)) hμ0
  rw [hμ', div_mul_cancel₀ _ hε.ne']
  linarith [le_abs_self C]

/-- **The part of a local vector in the band, and its image**: if `x_i` is eventually the vector of
one local operator, and `w_i` is its part in the band, with `x_i - w_i` in the rest of `F_i`, then
`w_i` and `A_i w_i` are asymptotically local. -/
theorem isAsymptoticallyLocal_band_part (hδ : 0 ≤ δ) (hγ : 0 < γ) (hδγ : 4 * δ ≤ γ)
    (hB : ∀ i, IsIsolatedBand (A i) (F i) (Ψ i) (lam i) δ γ)
    (hF : ∀ μ : ℝ, ∀ hμ : μ ≠ 0, ∀ i, ∀ w ∈ F i, (hA i).resolventI hμ w ∈ F i)
    {x w y : ∀ i, H i} (hw : ∀ i, w i ∈ bandSpan (Ψ i)) (hy : ∀ i, y i ∈ bandSpan (Ψ i))
    (hx : ∀ i, x i - w i ∈ F i ⊓ (bandSpan (Ψ i))ᗮ) (hwy : ∀ i, (w i, y i) ∈ (A i).graph)
    {X : 𝒜} (hX : ∀ᶠ i in l, v i X = x i) {C : ℝ} (hC : ∀ᶠ i in l, ‖x i‖ ≤ C) :
    IsAsymptoticallyLocal l v w ∧ IsAsymptoticallyLocal l v y := by
  have hn : ∀ i, ‖w i‖ ≤ ‖x i‖ ∧ ‖x i - w i‖ ≤ ‖x i‖ := fun i ↦ by
    have h1 : ⟪w i, x i - w i⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).1 (hx i).2 _ (hw i)
    have h2 := norm_add_pow_two (𝕜 := ℂ) (w i) (x i - w i)
    rw [h1, map_zero, mul_zero, add_zero, add_sub_cancel] at h2
    constructor <;> refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
      <;> rw [h2]
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have h1 : IsAsymptoticallyLocal l v w := by
    refine IsAsymptoticallyLocal.band_projection hA hc hδ hγ hδγ (.of_forall hB)
      (fun μ hμ ↦ .of_forall (hF μ hμ)) hw hx (C := C + C) (hC.mono fun i hi ↦
        add_le_add ((hn i).1.trans hi) ((hn i).2.trans hi)) ?_
    exact (IsAsymptoticallyLocal.of_local X).congr' (hX.mono fun i hi ↦ by
      rw [hi, add_sub_cancel])
  refine ⟨h1, ?_⟩
  choose y' hy' hyy' hyn using fun i ↦ (hB i).exists_apply hδ (hy i)
  refine IsAsymptoticallyLocal.apply_of_band hA hc (y' := y')
    (.of_forall fun i ↦ ⟨hwy i, hyy' i⟩) (C := δ * (δ * C)) (hC.mono fun i hi ↦ ?_) h1
  obtain ⟨y₀, -, h2, h3⟩ := (hB i).exists_apply hδ (hw i)
  have h4 : y i = y₀ := LinearPMap.mem_graph_snd_inj (A i) (hwy i) h2 rfl
  refine (hyn i).trans (mul_le_mul_of_nonneg_left ?_ hδ)
  rw [h4]
  exact h3.trans (mul_le_mul_of_nonneg_left ((hn i).1.trans hi) hδ)

end LGT

end
