/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GappedVacua

/-!
# An isolated band with a freely permuted set of sectors

Suppose a Hamiltonian preserves a label in a finite group `G` and is
unchanged by permutations of the configurations inducing all right
translations of the label. In an isolated band of dimension `|G|`, a
single nonzero component of a low eigenvector, together with its translates,
exhausts the band. Every operator with the two symmetries compresses to a
scalar there. This includes the Hamiltonian itself.

On a torus the label will be a pair of Wilson loops and the permutations
will insert two independent flat twists. The argument does not assume that
the band comes with a choice of basis adapted to the loops.
-/

open Matrix Finset SpectralFilter
open scoped InnerProductSpace

noncomputable section

namespace LGT.IsGappedVacua

variable {ι J G : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
  {v : J → EuclideanSpace ℂ ι} {E₀ δ Δ : ℝ}

local notation "W" => Submodule.span ℂ (Set.range v)

/-- An eigenvector below the lower bound on the orthogonal complement
belongs to the low subspace, even for an eigenvalue of high multiplicity. -/
theorem low_eigenvector_mem (h : IsGappedVacua H v E₀ δ Δ)
    {x : EuclideanSpace ℂ ι} {e : ℝ} (he : e < E₀ + Δ)
    (hx : toEuclideanLin H x = (e : ℂ) • x) : x ∈ W := by
  let y := x - (W).starProjection x
  have hw : (W).starProjection x ∈ W := (W).starProjection_apply_mem _
  have hy : y ∈ (W)ᗮ := (W).sub_starProjection_mem_orthogonal x
  have hm : ⟪y, toEuclideanLin H y⟫_ℂ = (e : ℂ) * ⟪y, y⟫_ℂ := by
    change ⟪y, toEuclideanLin H (x - (W).starProjection x)⟫_ℂ =
      (e : ℂ) * ⟪y, x - (W).starProjection x⟫_ℂ
    rw [map_sub, hx, inner_sub_right, inner_sub_right, inner_smul_right,
      Submodule.inner_left_of_mem_orthogonal (h.mem_of_mem hw) hy,
      Submodule.inner_left_of_mem_orthogonal hw hy, sub_zero, sub_zero]
  have hgap := h.gap y hy
  have hform : (⟪y, toEuclideanLin H y⟫_ℂ).re = e * ‖y‖ ^ 2 := by
    rw [hm, inner_self_eq_norm_sq_to_K, Complex.re_ofReal_mul]
    norm_cast
  rw [hform] at hgap
  by_contra hn
  have hy0 : y ≠ 0 := fun hy0 ↦ hn ((sub_eq_zero.mp hy0).symm ▸ hw)
  exact (mul_lt_mul_of_pos_right he (sq_pos_of_pos (norm_pos_iff.mpr hy0))).not_ge hgap

private theorem exists_low_eigenvector [Nonempty J] (h : IsGappedVacua H v E₀ δ Δ)
    (hδ : δ < Δ) : ∃ (e : ℝ) (x : EuclideanSpace ℂ ι), e < E₀ + Δ ∧ x ≠ 0 ∧
      toEuclideanLin H x = (e : ℂ) • x := by
  obtain ⟨i, hi⟩ : ∃ i, h.isHermitian.eigenvalues i < E₀ + Δ := by
    by_contra! hhigh
    obtain ⟨j⟩ := ‹Nonempty J›
    have hz : v j = 0 := by
      rw [← h.isHermitian.eigenvectorBasis.sum_repr' (v j)]
      refine sum_eq_zero fun i _ ↦ ?_
      have ho := ((h.eigenvector_cases hδ i).resolve_left (fun h' ↦
        (not_lt.mpr (hhigh i)) (h'.2.2.trans_lt (by linarith)))).1
      rw [Submodule.inner_left_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self j)) ho, zero_smul]
    exact h.orthonormal.linearIndependent.ne_zero j hz
  refine ⟨_, h.isHermitian.eigenvectorBasis i, hi,
    h.isHermitian.eigenvectorBasis.orthonormal.linearIndependent.ne_zero i, ?_⟩
  apply WithLp.ofLp_injective 2
  exact mulVec_eigenvectorBasis_complex h.isHermitian i

private theorem commutes_relabel (M : Matrix ι ι ℂ) (σ : Equiv.Perm ι)
    (hσ : ∀ i j, M (σ i) (σ j) = M i j) (x : EuclideanSpace ℂ ι) :
    toEuclideanLin M (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ.symm x) =
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ.symm (toEuclideanLin M x) := by
  apply WithLp.ofLp_injective 2
  funext i
  change (∑ j, M i j * x (σ j)) = ∑ j, M (σ i) j * x j
  exact Fintype.sum_equiv σ _ _ fun j ↦ by rw [hσ]

omit [DecidableEq ι] in
private theorem inner_eq_zero_of_disjoint {w z : EuclideanSpace ℂ ι}
    (h : ∀ i, w i ≠ 0 → z i = 0) : ⟪w, z⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  refine sum_eq_zero fun i _ ↦ ?_
  by_cases hi : w i = 0
  · rw [hi, inner_zero_left]
  · rw [h i hi, inner_zero_right]

private theorem scalar_on_span {M : Matrix ι ι ℂ} {c : ℂ}
    (h : ∀ i j, ⟪v i, toEuclideanLin M (v j)⟫_ℂ = c * ⟪v i, v j⟫_ℂ)
    {x y : EuclideanSpace ℂ ι} (hx : x ∈ W) (hy : y ∈ W) :
    ⟪x, toEuclideanLin M y⟫_ℂ = c * ⟪x, y⟫_ℂ := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    exact h i j
  | zero_left => simp
  | zero_right => simp
  | add_left x y z _ _ _ h₁ h₂ => rw [inner_add_left, h₁, h₂, inner_add_left, mul_add]
  | add_right x y z _ _ _ h₁ h₂ =>
    rw [map_add, inner_add_right, h₁, h₂, inner_add_right, mul_add]
  | smul_left a x y _ _ h₁ => rw [inner_smul_left, h₁, inner_smul_left, mul_left_comm]
  | smul_right a x y _ _ h₁ =>
    rw [map_smul, inner_smul_right, h₁, inner_smul_right, mul_left_comm]

private theorem exists_sector_eigenvector [Nonempty J] (h : IsGappedVacua H v E₀ δ Δ)
    (hδ : δ < Δ) (p : ι → G) (hp : ∀ i j, H i j ≠ 0 → p i = p j) :
    ∃ (e : ℝ) (x : EuclideanSpace ℂ ι) (g : G), e < E₀ + Δ ∧ ‖x‖ = 1 ∧
      toEuclideanLin H x = (e : ℂ) • x ∧ ∀ i, x i ≠ 0 → p i = g := by
  classical
  obtain ⟨e, y, he, hy, hey⟩ := exists_low_eigenvector h hδ
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := by
    by_contra! h0
    exact hy (PiLp.ext h0)
  let z : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ if p i = p i₀ then y i else 0
  have hz (i) : z i = if p i = p i₀ then y i else 0 := rfl
  have hz0 : z ≠ 0 := by
    intro heq
    have := hz i₀
    rw [heq, ite_eq_left rfl] at this
    exact hi₀ this.symm
  have hez : toEuclideanLin H z = (e : ℂ) • z := by
    refine PiLp.ext fun i ↦ ?_
    change (∑ j, H i j * z j) = (e : ℂ) * z i
    rw [hz i]
    split_ifs with hi
    · have hiy : (∑ j, H i j * y j) = (e : ℂ) * y i :=
        congrArg (fun x : EuclideanSpace ℂ ι ↦ x i) hey
      refine Eq.trans (sum_congr rfl fun j _ ↦ ?_) hiy
      by_cases h0 : H i j = 0
      · simp [h0]
      rw [hz, ite_eq_left ((hp i j h0).symm.trans hi)]
    · rw [mul_zero]
      refine sum_eq_zero fun j _ ↦ ?_
      by_cases h0 : H i j = 0
      · simp [h0]
      rw [hz, ite_eq_right (fun hj ↦ hi ((hp i j h0).trans hj)), mul_zero]
  refine ⟨e, (‖z‖ : ℂ)⁻¹ • z, p i₀, he, norm_smul_inv_norm hz0, ?_, fun i hi ↦ ?_⟩
  · rw [map_smul, hez, smul_comm]
  · by_contra hne
    rw [PiLp.smul_apply, hz, ite_eq_right hne, smul_zero] at hi
    exact hi rfl

/-- **Scalar compression from sector permutations.** A band whose dimension is
the number of sectors has multiplicity one in each sector. This gives the
scalar compression of any operator which preserves the sectors and commutes
with the permutations, with no restriction on its norm or its adjoint. -/
theorem scalar_of_sector_permutations [Fintype J] [Nonempty J] [Group G] [Fintype G]
    (h : IsGappedVacua H v E₀ δ Δ) (hδ : δ < Δ) (hcard : Fintype.card J = Fintype.card G)
    (p : ι → G) (σ : G → Equiv.Perm ι) (hσ : ∀ a i, p (σ a i) = p i * a)
    (hp : ∀ i j, H i j ≠ 0 → p i = p j)
    (ht : ∀ a i j, H (σ a i) (σ a j) = H i j)
    {B : Matrix ι ι ℂ} (hB : ∀ i j, B i j ≠ 0 → p i = p j)
    (hb : ∀ a i j, B (σ a i) (σ a j) = B i j) :
    ∃ c : ℂ, ∀ x ∈ W, ∀ y ∈ W,
      ⟪x, toEuclideanLin B y⟫_ℂ = c * ⟪x, y⟫_ℂ := by
  obtain ⟨e, z, g, he, hz, hez, hzg⟩ := exists_sector_eigenvector h hδ p hp
  let U := fun a ↦ LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (σ a).symm
  let u := fun a ↦ U a z
  have hu (a : G) : u a ∈ W := by
    apply low_eigenvector_mem h he
    unfold u U
    rw [commutes_relabel H _ (ht a), hez, map_smul]
  have hus (a i) (hi : u a i ≠ 0) : p i * a = g := (hσ a i).symm.trans (hzg _ hi)
  have heq {a b : G} {i j : ι} (hi : u a i ≠ 0) (hj : u b j ≠ 0) (hpij : p i = p j) :
      a = b := by
    have hjg := hus b j hj
    rw [← hpij] at hjg
    exact mul_left_cancel ((hus a i hi).trans hjg.symm)
  have ho : Orthonormal ℂ u := by
    refine ⟨fun a ↦ ((U a).norm_map _).trans hz, fun {a b} hab ↦ ?_⟩
    exact inner_eq_zero_of_disjoint fun i hi ↦ by
      by_contra hj
      exact hab (heq hi hj rfl)
  have hspan : Submodule.span ℂ (Set.range u) = W := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨a, rfl⟩
      exact hu a
    · rw [finrank_span_eq_card h.orthonormal.linearIndependent,
        finrank_span_eq_card ho.linearIndependent, hcard]
  refine ⟨⟪z, toEuclideanLin B z⟫_ℂ, fun x hx y hy ↦ ?_⟩
  rw [← hspan] at hx hy
  refine scalar_on_span (fun a b ↦ ?_) hx hy
  by_cases hab : a = b
  · subst b
    rw [inner_self_eq_norm_sq_to_K, ho.1]
    simp only [RCLike.ofReal_one, one_pow, mul_one]
    unfold u U
    rw [commutes_relabel B _ (hb a), LinearIsometryEquiv.inner_map_map]
  · rw [ho.inner_eq_zero hab, mul_zero]
    refine inner_eq_zero_of_disjoint fun i hi ↦ ?_
    change (∑ j, B i j * u b j) = 0
    refine sum_eq_zero fun j _ ↦ ?_
    by_cases h0 : B i j = 0
    · rw [h0, zero_mul]
    have hj : u b j = 0 := by
      by_contra hn
      exact hab (heq hi hn (hB _ _ h0))
    rw [hj, mul_zero]

end LGT.IsGappedVacua
