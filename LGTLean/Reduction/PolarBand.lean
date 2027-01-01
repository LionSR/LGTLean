/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.OrthonormalNear

/-!
# Comparing bands by the probability of leaving a subspace

Suppose that the unit vectors of a finite dimensional subspace have probability at most
`q < 1` outside a model space of the same dimension. The polar part of the projection then
identifies the two spaces. For observables preserving the model space and its orthogonal
complement, the error is at most `3 q` in operator norm. This is useful for the band of
one-wall states in a quark crystal, whose dimension grows with the circumference.
-/

open scoped InnerProductSpace
open Module

noncomputable section

namespace LGT.BandComparison

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

/-- A contraction with loss of squared norm at most `q < 1` on unit vectors is within
`q` of an isometric equivalence in equal finite dimensions. -/
theorem exists_polar [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    (hd : finrank ℂ X = finrank ℂ Y) (F : X →L[ℂ] Y) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ x, (1 - q) * ‖x‖ ^ 2 ≤ ‖F x‖ ^ 2 ∧ ‖F x‖ ^ 2 ≤ ‖x‖ ^ 2) :
    ∃ V : X ≃ₗᵢ[ℂ] Y, ∀ x, ‖F x - V x‖ ≤ q * ‖x‖ := by
  classical
  have : CompleteSpace X := FiniteDimensional.completeSpace ℂ X
  have : CompleteSpace Y := FiniteDimensional.completeSpace ℂ Y
  have hS : ((F.adjoint ∘L F : X →L[ℂ] X) : X →ₗ[ℂ] X).IsSymmetric := fun u v ↦ by
    change ⟪F.adjoint (F u), v⟫_ℂ = ⟪u, F.adjoint (F v)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  let b := hS.eigenvectorBasis hd
  have hn : ∀ i, 1 - q ≤ ‖F (b i)‖ ∧ ‖F (b i)‖ ≤ 1 := fun i ↦ by
    have h' := h (b i)
    rw [b.orthonormal.1 i] at h'
    have h1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 h'.2
    exact ⟨by nlinarith [h'.1, norm_nonneg (F (b i))], h1⟩
  have hp : ∀ i, 0 < ‖F (b i)‖ := fun i ↦ (sub_pos.2 hq1).trans_le (hn i).1
  let v := fun i ↦ ((‖F (b i)‖⁻¹ : ℝ) : ℂ) • F (b i)
  have hv : Orthonormal ℂ v := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · simp [v, norm_smul, inv_mul_cancel₀ (hp i).ne']
    · have h' := hS.apply_eigenvectorBasis hd j
      change F.adjoint (F (b j)) = _ at h'
      have h0 : ⟪F (b i), F (b j)⟫_ℂ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, h', inner_smul_right,
          b.orthonormal.2 hij, mul_zero]
      simp only [v, inner_smul_left, inner_smul_right, h0, mul_zero]
  let c := OrthonormalBasis.mk hv
    (hv.linearIndependent.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge
  let V := b.equiv c (Equiv.refl _)
  have hc : ∀ i, V (b i) = v i := fun i ↦ by
    simp only [V, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, c, OrthonormalBasis.coe_mk]
  have hv' : ∀ i, F (b i) = (‖F (b i)‖ : ℂ) • v i := fun i ↦ by
    unfold v
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (hp i).ne',
      Complex.ofReal_one, one_smul]
  refine ⟨V, fun x ↦ ?_⟩
  have he : F x - V x =
      ∑ i, (⟪b i, x⟫_ℂ * ((‖F (b i)‖ - 1 : ℝ) : ℂ)) • v i := by
    conv_lhs => rw [← b.sum_repr' x]
    simp only [map_sum, map_smul, ← Finset.sum_sub_distrib, hc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_sub, mul_smul, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul,
      ← hv']
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [he, norm_sq_sum_smul_of_orthonormal hv, mul_pow, ← b.sum_sq_norm_inner_right x,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : |‖F (b i)‖ - 1| ≤ q := abs_le.2 ⟨by linarith [(hn i).1], by linarith [(hn i).2]⟩
  rw [norm_mul, mul_pow, mul_comm, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hi 2) (sq_nonneg _)

/-- If the weight outside the model space is at most `q` on all unit vectors of `W`,
the same identification works for all observables reduced by the model space. -/
theorem exists_equiv_of_leakage {W K : Submodule ℂ X} [FiniteDimensional ℂ W]
    [FiniteDimensional ℂ K] (hd : finrank ℂ W = finrank ℂ K)
    (U : X →L[ℂ] X) (hU : ∀ x, ‖U x‖ = ‖x‖) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hout : ∀ x ∈ W, ‖U x - K.starProjection (U x)‖ ^ 2 ≤ q * ‖x‖ ^ 2) :
    ∃ V : K ≃ₗᵢ[ℂ] W, ∀ x y : K, ‖x‖ = 1 → ‖y‖ = 1 → ∀ A : X →L[ℂ] X,
      ‖A‖ ≤ 1 → (∀ u ∈ K, A u ∈ K) → (∀ u v, ⟪u, A v⟫_ℂ = ⟪A u, v⟫_ℂ) →
      ‖⟪U (V x), A (U (V y))⟫_ℂ - ⟪(x : X), A y⟫_ℂ‖ ≤ 3 * q := by
  let F : W →L[ℂ] K := K.orthogonalProjectionOnto ∘L U ∘L W.subtypeL
  have h : ∀ x : W, (1 - q) * ‖x‖ ^ 2 ≤ ‖F x‖ ^ 2 ∧ ‖F x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x ↦ by
    change (1 - q) * ‖(x : X)‖ ^ 2 ≤ ‖K.starProjection (U x)‖ ^ 2 ∧
        ‖K.starProjection (U x)‖ ^ 2 ≤ ‖(x : X)‖ ^ 2
    have h1 := Submodule.norm_sq_eq_add_norm_sq_starProjection (U x) K
    rw [hU, Submodule.starProjection_orthogonal_val] at h1
    constructor
    · linarith [hout x x.property]
    · linarith [sq_nonneg (‖U x - K.starProjection (U x)‖)]
  obtain ⟨B, hB⟩ := exists_polar hd F hq hq1 h
  let V := B.symm
  let u := fun x : K ↦ U (V x)
  let p := fun x : K ↦ K.starProjection (u x)
  let r := fun x : K ↦ u x - p x
  have hp : ∀ x : K, ‖x‖ = 1 → ‖p x - x‖ ≤ q := fun x hx ↦ by
    have h1 := hB (V x)
    rw [LinearIsometryEquiv.norm_map, hx, mul_one, B.apply_symm_apply] at h1
    exact h1
  have hpn : ∀ x : K, ‖x‖ = 1 → ‖p x‖ ≤ 1 := fun x hx ↦ by
    have h1 := (h (V x)).2
    rw [LinearIsometryEquiv.norm_map, hx] at h1
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 h1
  have hr : ∀ x : K, ‖x‖ = 1 → ‖r x‖ ^ 2 ≤ q := fun x hx ↦ by
    have h1 := hout _ (V x).property
    rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map, hx, one_pow, mul_one] at h1
    exact h1
  have horth : ∀ x : K, ∀ v ∈ K, ⟪v, r x⟫_ℂ = 0 := fun x ↦
    (Submodule.mem_orthogonal _ _).1 (K.sub_starProjection_mem_orthogonal (u x))
  refine ⟨V, fun x y hx hy A hA hK hsym ↦ ?_⟩
  have hm : ∀ v w, ‖⟪v, A w⟫_ℂ‖ ≤ ‖v‖ * ‖w‖ := fun v w ↦
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((A.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hA)) (norm_nonneg _))
  have h1 : ‖⟪r x, A (r y)⟫_ℂ‖ ≤ q :=
    (hm _ _).trans (by nlinarith [hr x hx, hr y hy, sq_nonneg (‖r x‖ - ‖r y‖)])
  have h2 : ‖⟪p x - x, A (p y)⟫_ℂ‖ ≤ q := (hm _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (hpn y hy)).trans (hp x hx))
  have h3 : ‖⟪(x : X), A (p y - y)⟫_ℂ‖ ≤ q := (hm _ _).trans (by
    rw [Submodule.norm_coe, hx, one_mul]
    exact hp y hy)
  have he : ⟪u x, A (u y)⟫_ℂ - ⟪(x : X), A y⟫_ℂ =
      ⟪r x, A (r y)⟫_ℂ + ⟪p x - x, A (p y)⟫_ℂ + ⟪(x : X), A (p y - y)⟫_ℂ := by
    have h4 : ⟪p x, A (r y)⟫_ℂ = 0 := (hsym _ _).trans
      (horth y _ (hK _ (K.starProjection_apply_mem _)))
    have h5 : ⟪r x, A (p y)⟫_ℂ = 0 := by
      rw [← inner_conj_symm, horth x _ (hK _ (K.starProjection_apply_mem _)), map_zero]
    have hu : ∀ z, u z = p z + r z := fun z ↦ (add_sub_cancel _ _).symm
    rw [hu x, hu y, map_add, inner_add_left, inner_add_right, inner_add_right, h4, h5]
    simp only [inner_sub_left, map_sub, inner_sub_right]
    ring
  change ‖⟪u x, A (u y)⟫_ℂ - ⟪(x : X), A y⟫_ℂ‖ ≤ _
  rw [he, show 3 * q = q + q + q by ring]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add h1 h2)) h3)

/-- A common basis for every diagonal test on the model vectors. The bound is uniform
over all pairs of normalized superpositions, including those with disjoint supports. -/
theorem exists_basis_of_leakage [CompleteSpace X] {ι : Type*} [Fintype ι]
    {e ψ : ι → X} (he : Orthonormal ℂ e) (hψ : Orthonormal ℂ ψ)
    {U : X →L[ℂ] X} (hU : U ∈ unitary (X →L[ℂ] X)) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (hout : let K := Submodule.span ℂ (Set.range e)
            letI : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
            ∀ x ∈ Submodule.span ℂ (Set.range ψ),
              ‖U x - K.starProjection (U x)‖ ^ 2 ≤ q * ‖x‖ ^ 2) :
    ∃ φ : ι → X, Orthonormal ℂ φ ∧ (∀ i, φ i ∈ Submodule.span ℂ (Set.range ψ)) ∧
      ∀ (A : X →L[ℂ] X) (f : ι → ℂ), ‖A‖ ≤ 1 →
        (∀ u v, ⟪u, A v⟫_ℂ = ⟪A u, v⟫_ℂ) → (∀ i, A (e i) = f i • e i) →
        ∀ a b : ι → ℂ, ∑ i, ‖a i‖ ^ 2 = 1 → ∑ i, ‖b i‖ ^ 2 = 1 →
        ‖⟪∑ i, a i • φ i, A (∑ i, b i • φ i)⟫_ℂ -
          ∑ i, starRingEnd ℂ (a i) * (b i * f i)‖ ≤ ‖U * A - A * U‖ + 3 * q := by
  let W := Submodule.span ℂ (Set.range ψ)
  let K := Submodule.span ℂ (Set.range e)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range ψ)
  have : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
  have hd : finrank ℂ W = finrank ℂ K := by
    exact (finrank_span_eq_card hψ.linearIndependent).trans
      (finrank_span_eq_card he.linearIndependent).symm
  have hU1 : ∀ x y, ⟪U x, U y⟫_ℂ = ⟪x, y⟫_ℂ := fun x y ↦ by
    have h1 : star U (U y) = y := DFunLike.congr_fun (Unitary.mem_iff.1 hU).1 y
    rw [← ContinuousLinearMap.adjoint_inner_right, show U.adjoint (U y) = y from h1]
  have hUn : ∀ x, ‖U x‖ = ‖x‖ := fun x ↦ by
    rw [@norm_eq_sqrt_re_inner ℂ, hU1, ← @norm_eq_sqrt_re_inner ℂ]
  obtain ⟨V, hV⟩ := exists_equiv_of_leakage hd U hUn hq hq1 hout
  let x : ι → K := fun i ↦ ⟨e i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hx : Orthonormal ℂ x := he.codRestrict K fun i ↦ (x i).property
  let φ : ι → X := fun i ↦ V (x i)
  have hφ : Orthonormal ℂ φ :=
    (hx.comp_linearIsometry V.toLinearIsometry).comp_linearIsometry W.subtypeₗᵢ
  refine ⟨φ, hφ, fun i ↦ (V (x i)).property, fun A f hA hsym hf a b ha hb ↦ ?_⟩
  have hK : ∀ u ∈ K, A u ∈ K := by
    intro u hu
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hu
    simp only [map_sum, map_smul, hf]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.smul_mem _ _ (x i).property)
  let y := fun c : ι → ℂ ↦ ∑ i, c i • x i
  have hy : ∀ c : ι → ℂ, ∑ i, ‖c i‖ ^ 2 = 1 → ‖y c‖ = 1 := fun c hc ↦ by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
    rw [norm_sq_sum_smul_of_orthonormal hx c, hc, one_pow]
  have hy' : ∀ c : ι → ℂ, (y c : X) = ∑ i, c i • e i := fun c ↦ by
    change K.subtypeₗᵢ (∑ i, c i • x i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ K.subtypeₗᵢ.map_smul _ _
  have hVy : ∀ c : ι → ℂ, (V (y c) : X) = ∑ i, c i • φ i := fun c ↦ by
    change W.subtypeₗᵢ (V (∑ i, c i • x i)) = _
    simp only [map_sum, map_smul]
    rfl
  have heq : ⟪(y a : X), A (y b)⟫_ℂ = ∑ i, starRingEnd ℂ (a i) * (b i * f i) := by
    rw [hy', hy']
    simp only [map_sum, map_smul, hf, smul_smul]
    exact he.inner_sum a (fun i ↦ b i * f i) _
  rw [← hVy, ← hVy, ← heq]
  have ht := dist_triangle ⟪(V (y a) : X), A (V (y b))⟫_ℂ ⟪U (V (y a)), A (U (V (y b)))⟫_ℂ
    ⟪(y a : X), A (y b)⟫_ℂ
  simp only [dist_eq_norm] at ht
  refine ht.trans (add_le_add ?_ (hV (y a) (y b) (hy a ha) (hy b hb) A hA hK hsym))
  rw [← hU1 _ (A _), ← inner_sub_right]
  change ‖⟪_, (U * A - A * U) (V (y b))⟫_ℂ‖ ≤ _
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
    ((U * A - A * U).le_opNorm _) (norm_nonneg _)).trans ?_)
  rw [hUn, Submodule.norm_coe, Submodule.norm_coe, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map, hy a ha, hy b hb, one_mul, mul_one]

end LGT.BandComparison
