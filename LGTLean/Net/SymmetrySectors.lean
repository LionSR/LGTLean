/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SectorDecomposition

/-!
# The sectors of a symmetry

Let `𝒢` be a set of bounded operators on a Hilbert space `𝓗` that contains the adjoints of its
elements, for example the unitary operators of a group, and let `𝓗` be the closed orthogonal sum of
irreducible invariant subspaces `W_i` of finite dimension. Two of them are equivalent if there is a
partial isometry from one to the other that commutes with `𝒢`. The sectors are the equivalence
classes `k`, and

`𝓗 = ⨁_k ℂ^{d_k} ⊗ ℓ²(M_k)`,

`d_k` the dimension of the subspaces of the class and `M_k` the set of the subspaces in the class
(`LGT.exists_isSymmetrySectors`). In this decomposition (`LGT.IsSymmetrySectors`)

* the operators that commute with `𝒢` are exactly the operators `⨁_k 1 ⊗ T_k`;
* an operator `g` of `𝒢` is `⨁_k D_k(g) ⊗ 1` with matrices `D_k(g)` of size `d_k`;
* the subspaces `ℂ^{d_k} ⊗ |m⟩` are irreducible.

The first property contains that different sectors are inequivalent: no operator that commutes with
`𝒢` has a matrix element between two of them.

The hypothesis holds if `𝓗` is the closed orthogonal sum of invariant subspaces of finite
dimension (`LGT.exists_isSymmetrySectors_of_invariant`), and if a compact positive injective
operator commutes with `𝒢` (`LGT.exists_isSymmetrySectors_of_compact`).

The proof is Schur's lemma for two subspaces (`LGT.exists_partialIsometry`). The statements mention
no gauge theory and belong in QICLean.
-/

open scoped InnerProductSpace lp
open ManyBody

noncomputable section

namespace LGT

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  {𝒢 : Set (𝓗 →L[ℂ] 𝓗)}

/-- **The sectors of a symmetry `𝒢`**: a decomposition `𝓗 = ⨁_k ℂ^{d_k} ⊗ ℓ²(M_k)` in which the
operators that commute with `𝒢` are the operators `⨁_k 1 ⊗ T_k`, and `𝒢` acts irreducibly on the
first factors. -/
structure IsSymmetrySectors {K : Type*} {d : K → ℕ} {M : K → Type*} (𝒢 : Set (𝓗 →L[ℂ] 𝓗))
    (J : (s : Σ k, Fin (d k)) → ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] 𝓗) : Prop extends IsSectorSum J where
  /-- Every sector occurs. -/
  nonempty : ∀ k, Nonempty (M k)
  /-- The commutant consists of the operators `⨁_k 1 ⊗ T_k`. -/
  isSectorial_iff : ∀ T, IsSectorial J T ↔ ∀ g ∈ 𝒢, Commute g T
  /-- The operators of the symmetry act on the first factors. -/
  exists_matrix : ∀ g ∈ 𝒢, ∀ k, ∃ D : Matrix (Fin (d k)) (Fin (d k)) ℂ, ∀ α x,
    g (J ⟨k, α⟩ x) = ∑ β, D β α • J ⟨k, β⟩ x
  /-- The first factors are irreducible. -/
  irreducible : ∀ k (m : M k),
    IsIrreducibleSubspace 𝒢 (Submodule.span ℂ (Set.range fun α ↦ J ⟨k, α⟩ (ketL2 m)))

theorem commute_star_of_commute (h𝒢 : ∀ g ∈ 𝒢, star g ∈ 𝒢) {T : 𝓗 →L[ℂ] 𝓗}
    (hT : ∀ g ∈ 𝒢, Commute g T) : ∀ g ∈ 𝒢, Commute g (star T) := fun g hg ↦ by
  simpa using (hT _ (h𝒢 g hg)).star_star

/-- **Schur's lemma for two irreducible subspaces.** If an operator that commutes with `𝒢` has a
matrix element between them, there is a partial isometry from one to the other that commutes
with `𝒢`. -/
theorem exists_partialIsometry (h𝒢 : ∀ g ∈ 𝒢, star g ∈ 𝒢) {W W' : Submodule ℂ 𝓗}
    [FiniteDimensional ℂ W] [FiniteDimensional ℂ W'] (hW : IsIrreducibleSubspace 𝒢 W)
    (hW' : IsIrreducibleSubspace 𝒢 W') {T : 𝓗 →L[ℂ] 𝓗} (hT : ∀ g ∈ 𝒢, Commute g T)
    (h0 : W'.starProjection * T * W.starProjection ≠ 0) :
    ∃ V : 𝓗 →L[ℂ] 𝓗, (∀ g ∈ 𝒢, Commute g V) ∧ star V * V = W.starProjection ∧
      V * star V = W'.starProjection := by
  set P := W.starProjection with hP
  set P' := W'.starProjection with hP'
  have hPs : star P = P := isStarProjection_starProjection.isSelfAdjoint.star_eq
  have hPs' : star P' = P' := isStarProjection_starProjection.isSelfAdjoint.star_eq
  have hPP : P * P = P := isStarProjection_starProjection.isIdempotentElem.eq
  have hPP' : P' * P' = P' := isStarProjection_starProjection.isIdempotentElem.eq
  have hPc : ∀ g ∈ 𝒢, Commute g P := fun g hg ↦ hW.invariant.commute_starProjection h𝒢 hg
  have hPc' : ∀ g ∈ 𝒢, Commute g P' := fun g hg ↦ hW'.invariant.commute_starProjection h𝒢 hg
  have hTs := commute_star_of_commute h𝒢 hT
  set B := P' * T * P with hB
  obtain ⟨z, hz⟩ := hW.exists_smul_eq h𝒢 (T := star T * P' * T) fun g hg ↦
    ((hTs g hg).mul_right (hPc' g hg)).mul_right (hT g hg)
  obtain ⟨w, hw⟩ := hW'.exists_smul_eq h𝒢 (T := T * P * star T) fun g hg ↦
    ((hT g hg).mul_right (hPc g hg)).mul_right (hTs g hg)
  have h1 : star B * B = z • P := by
    rw [← hz, hB, star_mul, star_mul, hPs, hPs']
    calc P * (star T * P') * (P' * T * P) = P * (star T * (P' * P') * T) * P := by
          simp only [mul_assoc]
      _ = _ := by rw [hPP']
  have h2 : B * star B = w • P' := by
    rw [← hw, hB, star_mul, star_mul, hPs, hPs']
    calc P' * T * P * (P * (star T * P')) = P' * (T * (P * P) * star T) * P' := by
          simp only [mul_assoc]
      _ = _ := by rw [hPP]
  have hBP : B * P = B := by rw [hB, mul_assoc, hPP]
  have hPB : P' * B = B := by rw [hB, ← mul_assoc, ← mul_assoc, hPP']
  have hzw : z = w := by
    have h3 : z • B = w • B := by
      rw [← hBP, ← mul_smul_comm, ← h1, ← mul_assoc, h2, smul_mul_assoc, hPB, hBP]
    exact smul_left_injective ℂ h0 h3
  obtain ⟨x, hx⟩ : ∃ x, B x ≠ 0 := by
    by_contra! h
    exact h0 (ContinuousLinearMap.ext h)
  have h4 : ((‖B x‖ : ℝ) : ℂ) ^ 2 = z * ((‖P x‖ : ℝ) : ℂ) ^ 2 := by
    have h5 : ⟪x, (star B * B) x⟫_ℂ = ((‖B x‖ : ℝ) : ℂ) ^ 2 := by
      change ⟪x, star B (B x)⟫_ℂ = _
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      rfl
    have h6 : ⟪x, (star P * P) x⟫_ℂ = ((‖P x‖ : ℝ) : ℂ) ^ 2 := by
      change ⟪x, star P (P x)⟫_ℂ = _
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      rfl
    rw [hPs, hPP] at h6
    rw [← h5, h1, ← h6]
    exact inner_smul_right _ _ _
  have hBx : ‖B x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hPx : ‖P x‖ ≠ 0 := fun h ↦ hBx (by
    rw [h] at h4
    simpa using h4)
  set c : ℝ := ‖P x‖ / ‖B x‖ with hc
  have hcz : ((c : ℝ) : ℂ) * ((c : ℝ) : ℂ) * z = 1 := by
    have h5 : ((‖P x‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hPx
    have h6 : ((‖B x‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hBx
    rw [hc, Complex.ofReal_div]
    field_simp
    rw [h4, mul_comm]
  have hstar : star (((c : ℝ) : ℂ) • B) = ((c : ℝ) : ℂ) • star B := by
    rw [star_smul]
    exact congrArg (· • star B) (Complex.conj_ofReal c)
  refine ⟨((c : ℝ) : ℂ) • B, fun g hg ↦ (((hPc' g hg).mul_right (hT g hg)).mul_right
    (hPc g hg)).smul_right _, ?_, ?_⟩
  · rw [hstar, smul_mul_smul_comm, h1, smul_smul, hcz, one_smul]
  · rw [hstar, smul_mul_smul_comm, h2, ← hzw, smul_smul, hcz, one_smul]

/-- An operator between two spaces of functions vanishes if its matrix elements do. -/
theorem eq_of_inner_ketL2 {A B : Type*} {S T : ℓ²(A, ℂ) →L[ℂ] ℓ²(B, ℂ)}
    (h : ∀ b a, ⟪ketL2 b, S (ketL2 a)⟫_ℂ = ⟪ketL2 b, T (ketL2 a)⟫_ℂ) : S = T :=
  ext_ketL2 fun a ↦ lp.ext (funext fun b ↦ by simpa [inner_ketL2] using h b a)

/-- **Equivalent irreducible subspaces**: there is a partial isometry from one to the other that
commutes with `𝒢`. -/
def equivalentSubspaces (h𝒢 : ∀ g ∈ 𝒢, star g ∈ 𝒢) {ι : Type*} {W : ι → Submodule ℂ 𝓗}
    [∀ i, FiniteDimensional ℂ (W i)] (hW : ∀ i, IsIrreducibleSubspace 𝒢 (W i)) : Setoid ι where
  r i j := ∃ V : 𝓗 →L[ℂ] 𝓗, (∀ g ∈ 𝒢, Commute g V) ∧ star V * V = (W i).starProjection ∧
    V * star V = (W j).starProjection
  iseqv := by
    have hPP : ∀ i, (W i).starProjection * (W i).starProjection = (W i).starProjection :=
      fun i ↦ isStarProjection_starProjection.isIdempotentElem.eq
    have hPs : ∀ i, star (W i).starProjection = (W i).starProjection :=
      fun i ↦ isStarProjection_starProjection.isSelfAdjoint.star_eq
    refine ⟨fun i ↦ ⟨(W i).starProjection,
      fun g hg ↦ (hW i).invariant.commute_starProjection h𝒢 hg, by rw [hPs, hPP],
      by rw [hPs, hPP]⟩, ?_, ?_⟩
    · rintro i j ⟨V, h1, h2, h3⟩
      exact ⟨star V, commute_star_of_commute h𝒢 h1, by rw [star_star, h3], by rw [star_star, h2]⟩
    · rintro i j l ⟨V, h1, h2, h3⟩ ⟨V', h1', h2', h3'⟩
      refine ⟨V' * V, fun g hg ↦ (h1' g hg).mul_right (h1 g hg), ?_, ?_⟩
      · calc star (V' * V) * (V' * V) = star V * (star V' * V') * V := by
              rw [star_mul]; simp only [mul_assoc]
          _ = (star V * V) * (star V * V) := by rw [h2', ← h3]; simp only [mul_assoc]
          _ = _ := by rw [h2, hPP]
      · calc V' * V * star (V' * V) = V' * (V * star V) * star V' := by
              rw [star_mul]; simp only [mul_assoc]
          _ = (V' * star V') * (V' * star V') := by rw [h3, ← h2']; simp only [mul_assoc]
          _ = _ := by rw [h3', hPP]

theorem linearIsometry_ketL2 {A : Type*} {v : A → 𝓗} (hv : Orthonormal ℂ v) (a : A) :
    hv.orthogonalFamily.linearIsometry (ketL2 a) = v a := by
  classical
  rw [ketL2]
  exact (OrthogonalFamily.linearIsometry_apply_single _ _).trans (by simp)

/-- **The sectors of a symmetry exist** if the Hilbert space is the closed orthogonal sum of
irreducible invariant subspaces of finite dimension. -/
theorem exists_isSymmetrySectors (h𝒢 : ∀ g ∈ 𝒢, star g ∈ 𝒢) {ι : Type} {W : ι → Submodule ℂ 𝓗}
    [∀ i, FiniteDimensional ℂ (W i)] (hW : ∀ i, IsIrreducibleSubspace 𝒢 (W i))
    (hort : ∀ i j, i ≠ j → W i ⟂ W j) (htot : ∀ x, (∀ i, x ∈ (W i)ᗮ) → x = 0) :
    ∃ (K : Type) (d : K → ℕ) (M : K → Type)
      (J : (s : Σ k, Fin (d k)) → ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] 𝓗), IsSymmetrySectors 𝒢 J := by
  classical
  let P (i : ι) : 𝓗 →L[ℂ] 𝓗 := (W i).starProjection
  have hPs : ∀ i, star (P i) = P i := fun i ↦
    isStarProjection_starProjection.isSelfAdjoint.star_eq
  have hPP : ∀ i, P i * P i = P i := fun i ↦ isStarProjection_starProjection.isIdempotentElem.eq
  have hPi : ∀ i x y, ⟪x, P i y⟫_ℂ = ⟪P i x, y⟫_ℂ := fun i x y ↦
    ((W i).inner_starProjection_left_eq_right x y).symm
  have hPc : ∀ i, ∀ g ∈ 𝒢, Commute g (P i) := fun i g hg ↦
    (hW i).invariant.commute_starProjection h𝒢 hg
  have hPid : ∀ i, ∀ x ∈ W i, P i x = x := fun i x hx ↦ (W i).starProjection_eq_self_iff.2 hx
  have hPmem : ∀ i x, P i x ∈ W i := fun i ↦ Submodule.starProjection_apply_mem _
  let r := equivalentSubspaces h𝒢 hW
  let K := Quotient r
  let o (k : K) : ι := k.out
  let M (k : K) : Type := {i : ι // Quotient.mk r i = k}
  have hV : ∀ (k : K) (m : M k), ∃ V : 𝓗 →L[ℂ] 𝓗, (∀ g ∈ 𝒢, Commute g V) ∧
      star V * V = P (o k) ∧ V * star V = P m.val := fun k m ↦
    Quotient.exact (k.out_eq.trans m.property.symm)
  choose V hVc hV1 hV2 using hV
  let d (k : K) : ℕ := Module.finrank ℂ (W (o k))
  let b (k : K) := stdOrthonormalBasis ℂ (W (o k))
  let vec (k : K) (α : Fin (d k)) (m : M k) : 𝓗 := V k m (b k α)
  have hVP : ∀ k m, V k m * P (o k) = V k m := fun k m ↦ by
    -- `‖V (1 - P)‖² = 0`
    have h1 : star (V k m - V k m * P (o k)) * (V k m - V k m * P (o k)) = 0 := by
      rw [star_sub, star_mul, hPs]
      calc _ = star (V k m) * V k m - star (V k m) * V k m * P (o k) -
            P (o k) * (star (V k m) * V k m) + P (o k) * (star (V k m) * V k m) * P (o k) := by
              noncomm_ring
        _ = 0 := by rw [hV1, hPP, hPP]; abel
    exact (sub_eq_zero.1 (star_mul_self_eq_zero.1 h1)).symm
  have hPV : ∀ k m, P m.val * V k m = V k m := fun k m ↦ by
    rw [← hV2, mul_assoc, hV1, hVP]
  have hinner : ∀ k (α β : Fin (d k)), ⟪(b k α : 𝓗), (b k β : 𝓗)⟫_ℂ = if α = β then 1 else 0 :=
    fun k α β ↦ orthonormal_iff_ite.1 (b k).orthonormal α β
  -- matrix elements of the commutant
  have hE1 : ∀ T, (∀ g ∈ 𝒢, Commute g T) → ∀ k k', k ≠ k' → ∀ α α' m m',
      ⟪vec k α m, T (vec k' α' m')⟫_ℂ = 0 := fun T hT k k' hk α α' m m' ↦ by
    have h1 : P m.val * T * P m'.val = 0 := by
      by_contra h
      refine hk ?_
      rw [← m.property, ← m'.property]
      exact (Quotient.sound (exists_partialIsometry h𝒢 (hW m'.val) (hW m.val) hT h)).symm
    have h2 : ⟪vec k α m, T (vec k' α' m')⟫_ℂ =
        ⟪vec k α m, (P m.val * T * P m'.val) (vec k' α' m')⟫_ℂ := by
      have h3 : vec k α m = P m.val (vec k α m) := (congrArg (· (b k α : 𝓗)) (hPV k m)).symm
      have h4 : vec k' α' m' = P m'.val (vec k' α' m') :=
        (congrArg (· (b k' α' : 𝓗)) (hPV k' m')).symm
      change _ = ⟪vec k α m, P m.val (T (P m'.val (vec k' α' m')))⟫_ℂ
      rw [← h4, hPi, ← h3]
    rw [h2, h1]
    exact inner_zero_right _
  have hE2 : ∀ T, (∀ g ∈ 𝒢, Commute g T) → ∀ k m m', ∃ z : ℂ, ∀ α α',
      ⟪vec k α m, T (vec k α' m')⟫_ℂ = if α = α' then z else 0 := fun T hT k m m' ↦ by
    obtain ⟨z, hz⟩ := (hW (o k)).exists_smul_eq h𝒢 (T := star (V k m) * T * V k m')
      fun g hg ↦ ((commute_star_of_commute h𝒢 (hVc k m) g hg).mul_right (hT g hg)).mul_right
        (hVc k m' g hg)
    refine ⟨z, fun α α' ↦ ?_⟩
    have h1 : ⟪vec k α m, T (vec k α' m')⟫_ℂ =
        ⟪(b k α : 𝓗), (P (o k) * (star (V k m) * T * V k m') * P (o k)) (b k α')⟫_ℂ := by
      change _ = ⟪(b k α : 𝓗), P (o k) (star (V k m) (T (V k m' (P (o k) (b k α')))))⟫_ℂ
      rw [hPid _ _ (b k α').property, hPi, hPid _ _ (b k α).property,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rw [h1, hz]
    change ⟪(b k α : 𝓗), z • P (o k) (b k α')⟫_ℂ = _
    rw [hPid _ _ (b k α').property, inner_smul_right, hinner]
    simp
  have hvec : ∀ k α, Orthonormal ℂ (vec k α) := fun k α ↦ by
    have h1 : ∀ m, ⟪vec k α m, vec k α m⟫_ℂ = 1 := fun m ↦ by
      change ⟪V k m (b k α), V k m (b k α)⟫_ℂ = 1
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
      change ⟪(b k α : 𝓗), (star (V k m) * V k m) (b k α)⟫_ℂ = 1
      rw [hV1, hPid _ _ (b k α).property, hinner, ite_eq_left rfl]
    refine ⟨fun m ↦ ?_, fun m m' h ↦ ?_⟩
    · have h2 := h1 m
      have h3 : ‖vec k α m‖ ^ 2 = 1 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h2]
        simp
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3
    · have h3 : ∀ m, vec k α m ∈ W m.val := fun m ↦ by
        have h4 : vec k α m = P m.val (vec k α m) := (congrArg (· (b k α : 𝓗)) (hPV k m)).symm
        rw [h4]
        exact hPmem _ _
      exact (hort m.val m'.val fun h' ↦ h (Subtype.ext h')).inner_eq (h3 m) (h3 m')
  let J (s : Σ k, Fin (d k)) : ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] 𝓗 :=
    (hvec s.1 s.2).orthogonalFamily.linearIsometry
  have hJ : ∀ k α m, J ⟨k, α⟩ (ketL2 m) = vec k α m := fun k α m ↦
    linearIsometry_ketL2 (hvec k α) m
  have hspan : ∀ k m, Submodule.span ℂ (Set.range fun α ↦ vec k α m) = W m.val := fun k m ↦ by
    refine le_antisymm (Submodule.span_le.2 ?_) fun w hw ↦ ?_
    · rintro _ ⟨α, rfl⟩
      have h4 : vec k α m = P m.val (vec k α m) := (congrArg (· (b k α : 𝓗)) (hPV k m)).symm
      change vec k α m ∈ W m.val
      rw [h4]
      exact hPmem _ _
    · have h1 : star (V k m) = P (o k) * star (V k m) := by
        have := congrArg star (hVP k m)
        rwa [star_mul, hPs, eq_comm] at this
      have h2 : star (V k m) w ∈ W (o k) := by
        rw [h1]
        exact hPmem _ _
      have h3 := congrArg Subtype.val ((b k).sum_repr ⟨_, h2⟩)
      have h4 : w = V k m (star (V k m) w) := by
        change w = (V k m * star (V k m)) w
        rw [hV2, hPid _ _ hw]
      rw [h4, ← show _ = star (V k m) w from h3, Submodule.coe_sum, map_sum]
      refine Submodule.sum_mem _ fun α _ ↦ ?_
      rw [Submodule.coe_smul, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
  -- the blocks of an operator of the commutant
  have hblock : ∀ T, (∀ g ∈ 𝒢, Commute g T) → ∀ s t, s ≠ t → ∀ x y, ⟪J s x, T (J t y)⟫_ℂ = 0 := by
    rintro T hT ⟨k, α⟩ ⟨k', α'⟩ h x y
    have h1 : sectorPart J ⟨k, α⟩ ∘L T ∘L (J ⟨k', α'⟩).toContinuousLinearMap = 0 := by
      refine eq_of_inner_ketL2 fun m m' ↦ ?_
      change ⟪ketL2 m, sectorPart J ⟨k, α⟩ (T (J ⟨k', α'⟩ (ketL2 m')))⟫_ℂ = ⟪ketL2 m, 0⟫_ℂ
      rw [inner_sectorPart_mk, inner_zero_right, hJ, hJ]
      by_cases hk : k = k'
      · subst hk
        obtain ⟨z, hz⟩ := hE2 T hT k m m'
        rw [hz, ite_eq_right fun h' ↦ h (by rw [h'])]
      · exact hE1 T hT k k' hk α α' m m'
    have h2 := congrArg (fun S : ℓ²(M k', ℂ) →L[ℂ] ℓ²(M k, ℂ) ↦ ⟪x, S y⟫_ℂ) h1
    change ⟪x, sectorPart J ⟨k, α⟩ (T (J ⟨k', α'⟩ y))⟫_ℂ = ⟪x, 0⟫_ℂ at h2
    rwa [inner_sectorPart_mk, inner_zero_right] at h2
  have hsum : IsSectorSum J := by
    refine ⟨fun k ↦ ?_, fun s t h x y ↦ hblock 1 (fun g _ ↦ Commute.one_right g) s t h x y,
      fun x hx ↦ htot x fun i ↦ ?_⟩
    · have : Nontrivial (W (o k)) := Submodule.nontrivial_iff_ne_bot.2 (hW (o k)).ne_bot
      exact Module.finrank_pos
    · rw [← hspan (Quotient.mk r i) ⟨i, rfl⟩, Submodule.mem_orthogonal]
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨α, rfl⟩ := hw
        change ⟪vec _ α _, x⟫_ℂ = 0
        rw [← hJ]
        exact hx _ _
      | zero => exact inner_zero_left _
      | add w w' _ _ h h' => rw [inner_add_left, h, h', add_zero]
      | smul c w _ h => rw [inner_smul_left, h, mul_zero]
  have hmat : ∀ g ∈ 𝒢, ∀ k, ∃ D : Matrix (Fin (d k)) (Fin (d k)) ℂ, ∀ α x,
      g (J ⟨k, α⟩ x) = ∑ β, D β α • J ⟨k, β⟩ x := fun g hg k ↦ by
    refine ⟨fun β α ↦ ⟪(b k β : 𝓗), g (b k α)⟫_ℂ, fun α x ↦ ?_⟩
    have h1 : g ∘L (J ⟨k, α⟩).toContinuousLinearMap =
        ∑ β, ⟪(b k β : 𝓗), g (b k α)⟫_ℂ • (J ⟨k, β⟩).toContinuousLinearMap := by
      refine ext_ketL2 fun m ↦ ?_
      have h2 : g (vec k α m) = V k m (g (b k α)) :=
        congrArg (· (b k α : 𝓗)) (hVc k m g hg).eq
      have h3 : g (b k α) ∈ W (o k) := (hW (o k)).invariant g hg _ (b k α).property
      have h4 := congrArg Subtype.val ((b k).sum_repr ⟨_, h3⟩)
      rw [Submodule.coe_sum] at h4
      rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hJ, h2,
        ← show _ = g (b k α) from h4, map_sum, sum_apply]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [Submodule.coe_smul, map_smul, smul_apply, LinearIsometry.coe_toContinuousLinearMap, hJ,
        OrthonormalBasis.repr_apply_apply]
      change _ • vec k β m = ⟪(b k β : 𝓗), _⟫_ℂ • vec k β m
      rw [show _ = g (b k α) from h4]
      rfl
    have h2 := congrArg (fun S : ℓ²(M k, ℂ) →L[ℂ] 𝓗 ↦ S x) h1
    simpa [sum_apply] using h2
  refine ⟨K, d, M, J, hsum, fun k ↦ ⟨⟨o k, k.out_eq⟩⟩, fun T ↦ ⟨fun hT g hg ↦ ?_, fun hT k ↦ ?_⟩,
    hmat, fun k m ↦ ?_⟩
  · refine hsum.ext_clm fun ⟨k, α⟩ x ↦ ?_
    obtain ⟨S, hS⟩ := hT k
    obtain ⟨D, hD⟩ := hmat g hg k
    change g (T (J ⟨k, α⟩ x)) = T (g (J ⟨k, α⟩ x))
    rw [hS, hD, hD, map_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [map_smul, hS]
  · let α₀ : Fin (d k) := ⟨0, hsum.pos k⟩
    refine ⟨sectorPart J ⟨k, α₀⟩ ∘L T ∘L (J ⟨k, α₀⟩).toContinuousLinearMap, fun α x ↦ ?_⟩
    have h1 : sectorPart J ⟨k, α₀⟩ ∘L T ∘L (J ⟨k, α₀⟩).toContinuousLinearMap =
        sectorPart J ⟨k, α⟩ ∘L T ∘L (J ⟨k, α⟩).toContinuousLinearMap := by
      refine eq_of_inner_ketL2 fun m m' ↦ ?_
      change ⟪ketL2 m, sectorPart J ⟨k, α₀⟩ (T (J ⟨k, α₀⟩ (ketL2 m')))⟫_ℂ =
        ⟪ketL2 m, sectorPart J ⟨k, α⟩ (T (J ⟨k, α⟩ (ketL2 m')))⟫_ℂ
      obtain ⟨z, hz⟩ := hE2 T hT k m m'
      rw [inner_sectorPart_mk, inner_sectorPart_mk, hJ, hJ, hJ, hJ, hz, hz, ite_eq_left rfl,
        ite_eq_left rfl]
    rw [h1]
    refine hsum.ext_sectorPart fun s ↦ ?_
    by_cases hs : s = ⟨k, α⟩
    · subst hs
      exact (sectorPart_self ⟨k, α⟩ _).symm
    · rw [hsum.sectorPart_of_ne hs]
      exact ext_inner_left ℂ fun y ↦ by
        rw [inner_sectorPart, hblock T hT s _ hs, inner_zero_right]
  · have h1 : (fun α ↦ J ⟨k, α⟩ (ketL2 m)) = fun α ↦ vec k α m := funext fun α ↦ hJ k α m
    rw [h1, hspan]
    exact hW m.val

/-- **The sectors of a symmetry exist** if the Hilbert space is the closed orthogonal sum of
invariant subspaces of finite dimension. -/
theorem exists_isSymmetrySectors_of_invariant (h𝒢 : ∀ g ∈ 𝒢, star g ∈ 𝒢) {I : Type}
    {V : I → Submodule ℂ 𝓗} [∀ i, FiniteDimensional ℂ (V i)]
    (hV : ∀ i, IsInvariantSubspace 𝒢 (V i)) (hort : ∀ i j, i ≠ j → V i ⟂ V j)
    (htot : ∀ x, (∀ i, x ∈ (V i)ᗮ) → x = 0) :
    ∃ (K : Type) (d : K → ℕ) (M : K → Type)
      (J : (s : Σ k, Fin (d k)) → ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] 𝓗), IsSymmetrySectors 𝒢 J := by
  choose n W hW hWort hsup using fun i ↦ exists_irreducible_decomposition h𝒢 (V i) (hV i)
  have hle : ∀ i j, W i j ≤ V i := fun i j ↦ (le_iSup (W i) j).trans (hsup i).le
  have : ∀ q : Σ i, Fin (n i), FiniteDimensional ℂ (W q.1 q.2) := fun q ↦
    Submodule.finiteDimensional_of_le (hle _ _)
  refine exists_isSymmetrySectors h𝒢 (W := fun q : Σ i, Fin (n i) ↦ W q.1 q.2)
    (fun q ↦ hW _ _) ?_ fun x hx ↦ htot x fun i ↦ ?_
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    by_cases hi : i = i'
    · subst hi
      exact hWort i j j' fun h' ↦ h (by rw [h'])
    · exact (hort i i' hi).mono (hle _ _) (hle _ _)
  · rw [← hsup i, ← Submodule.iInf_orthogonal]
    exact (Submodule.mem_iInf _).2 fun j ↦ hx ⟨i, j⟩

/-- **The sectors of a symmetry exist** if a compact positive injective operator commutes
with it. -/
theorem exists_isSymmetrySectors_of_compact (h𝒢 : ∀ g ∈ 𝒢, star g ∈ 𝒢) {R : 𝓗 →L[ℂ] 𝓗}
    (hc : IsCompactOperator R) (hR : R.IsPositive) (hinj : ∀ x, R x = 0 → x = 0)
    (hcomm : ∀ g ∈ 𝒢, Commute g R) :
    ∃ (K : Type) (d : K → ℕ) (M : K → Type)
      (J : (s : Σ k, Fin (d k)) → ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] 𝓗), IsSymmetrySectors 𝒢 J := by
  obtain ⟨ι, W, r, -, hfin, hW, hort, -, hker⟩ := exists_irreducible_spectral h𝒢 hc hR hcomm
  exact exists_isSymmetrySectors h𝒢 hW hort fun x hx ↦ hinj x (hker x hx)

end LGT

end
