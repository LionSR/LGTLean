/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConfigurationSpace
import LGTLean.Net.DensityOperator

/-!
# Decompositions of a Hilbert space into sectors

A decomposition of the Hilbert space `𝓗` into sectors `k ∈ K` is an identification

`𝓗 = ⨁_k ℂ^{d_k} ⊗ ℓ²(M_k)`, `d_k ≥ 1`.

It is given by the isometries `J (k, α) : ℓ²(M_k) → 𝓗`, `x ↦ e_α ⊗ x`, for `α < d_k`
(`LGT.IsSectorSum`). The operators `⨁_k 1 ⊗ T_k` are those with `T J (k, α) = J (k, α) T_k` for all
`α` (`LGT.IsSectorial`). For the commutant of a compact group the sectors are the irreducible
representations, `d_k` is their dimension and `M_k` counts the multiplicity.

## Main results

* `LGT.IsSectorSum.hasSum_sq` — the squares of the norms of the components of a vector sum to the
  square of its norm.
* `LGT.sectorLift` — the operator `1 ⊗ S` on one sector.
* `LGT.IsSectorSum.exists_sectorLift_rankOne` — **the minimal projections of the algebra of the
  operators `⨁_k 1 ⊗ T_k` are the operators `1 ⊗ |x⟩⟨x|` on one sector.**

The statements mention no gauge theory and belong in QICLean.
-/

open scoped InnerProductSpace lp
open ManyBody

noncomputable section

namespace LGT

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗]
  {K : Type*} {d : K → ℕ} {M : K → Type*}

/-- **The norm of a vector by its components** in a Hilbert sum. -/
theorem _root_.IsHilbertSum.hasSum_sq_norm_adjoint {ι : Type*} {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℂ (F i)] [∀ i, CompleteSpace (F i)]
    {V : ∀ i, F i →ₗᵢ[ℂ] 𝓗} (hV : IsHilbertSum ℂ F V) (z : 𝓗) :
    HasSum (fun i ↦ ‖ContinuousLinearMap.adjoint (V i).toContinuousLinearMap z‖ ^ 2)
      (‖z‖ ^ 2) := by
  classical
  set w := hV.linearIsometryEquiv z with hw
  have h1 : ∀ i, ContinuousLinearMap.adjoint (V i).toContinuousLinearMap z = w i := fun i ↦
    ext_inner_left ℂ fun x ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap]
      refine Eq.trans ?_ (lp.inner_single_left (𝕜 := ℂ) i x w)
      rw [← hV.linearIsometryEquiv_symm_apply_single x, hw,
        ← LinearIsometryEquiv.inner_map_map hV.linearIsometryEquiv,
        LinearIsometryEquiv.apply_symm_apply]
  have h2 := lp.hasSum_norm (p := 2) (by simp) w
  rw [hw, LinearIsometryEquiv.norm_map] at h2
  simpa [h1] using h2

/-- **A decomposition into sectors** `𝓗 = ⨁_k ℂ^{d_k} ⊗ ℓ²(M_k)`, given by the isometries
`J (k, α) x = e_α ⊗ x`. -/
structure IsSectorSum (J : (s : Σ k, Fin (d k)) → ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] 𝓗) : Prop where
  /-- The first factors are not zero. -/
  pos : ∀ k, 0 < d k
  /-- The ranges of the isometries are orthogonal to each other. -/
  inner_eq_zero : ∀ s t, s ≠ t → ∀ x y, ⟪J s x, J t y⟫_ℂ = 0
  /-- The ranges of the isometries span a dense subspace. -/
  total : ∀ z, (∀ s x, ⟪J s x, z⟫_ℂ = 0) → z = 0

/-- **The operators `⨁_k 1 ⊗ T_k`.** -/
def IsSectorial (J : (s : Σ k, Fin (d k)) → ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] 𝓗) (T : 𝓗 →L[ℂ] 𝓗) : Prop :=
  ∀ k, ∃ S : ℓ²(M k, ℂ) →L[ℂ] ℓ²(M k, ℂ), ∀ (α : Fin (d k)) (x : ℓ²(M k, ℂ)),
    T (J ⟨k, α⟩ x) = J ⟨k, α⟩ (S x)

/-- The component of a vector in one of the summands, the adjoint of `J s`. -/
def sectorPart (J : (s : Σ k, Fin (d k)) → ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] 𝓗) (s : Σ k, Fin (d k)) :
    𝓗 →L[ℂ] ℓ²(M s.1, ℂ) :=
  ContinuousLinearMap.adjoint (J s).toContinuousLinearMap

/-- **The operator `1 ⊗ S` on the sector `k`**, and zero on the others. -/
def sectorLift (J : (s : Σ k, Fin (d k)) → ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] 𝓗) (k : K)
    (S : ℓ²(M k, ℂ) →L[ℂ] ℓ²(M k, ℂ)) : 𝓗 →L[ℂ] 𝓗 :=
  ∑ α, (J ⟨k, α⟩).toContinuousLinearMap ∘L S ∘L sectorPart J ⟨k, α⟩

variable {J : (s : Σ k, Fin (d k)) → ℓ²(M s.1, ℂ) →ₗᵢ[ℂ] 𝓗}

theorem inner_sectorPart (s : Σ k, Fin (d k)) (x : ℓ²(M s.1, ℂ)) (z : 𝓗) :
    ⟪x, sectorPart J s z⟫_ℂ = ⟪J s x, z⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_right _ _ _

theorem sectorPart_inner (s : Σ k, Fin (d k)) (x : ℓ²(M s.1, ℂ)) (z : 𝓗) :
    ⟪sectorPart J s z, x⟫_ℂ = ⟪z, J s x⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem inner_sectorPart_mk (k : K) (α : Fin (d k)) (x : ℓ²(M k, ℂ)) (z : 𝓗) :
    ⟪x, sectorPart J ⟨k, α⟩ z⟫_ℂ = ⟪J ⟨k, α⟩ x, z⟫_ℂ := inner_sectorPart ⟨k, α⟩ x z

theorem sectorPart_inner_mk (k : K) (α : Fin (d k)) (x : ℓ²(M k, ℂ)) (z : 𝓗) :
    ⟪sectorPart J ⟨k, α⟩ z, x⟫_ℂ = ⟪z, J ⟨k, α⟩ x⟫_ℂ := sectorPart_inner ⟨k, α⟩ x z

@[simp]
theorem sectorPart_self (s : Σ k, Fin (d k)) (x : ℓ²(M s.1, ℂ)) : sectorPart J s (J s x) = x :=
  ext_inner_left ℂ fun y ↦ by rw [inner_sectorPart, (J s).inner_map_map]

theorem sectorLift_apply (k : K) (S : ℓ²(M k, ℂ) →L[ℂ] ℓ²(M k, ℂ)) (z : 𝓗) :
    sectorLift J k S z = ∑ α, J ⟨k, α⟩ (S (sectorPart J ⟨k, α⟩ z)) := by
  simp [sectorLift]

namespace IsSectorSum

variable (hJ : IsSectorSum J)

include hJ

theorem sectorPart_of_ne {s t : Σ k, Fin (d k)} (h : s ≠ t) (x : ℓ²(M t.1, ℂ)) :
    sectorPart J s (J t x) = 0 :=
  ext_inner_left ℂ fun y ↦ by rw [inner_sectorPart, hJ.inner_eq_zero s t h, inner_zero_right]

/-- A vector without components is zero. -/
theorem eq_zero_of_sectorPart {z : 𝓗} (h : ∀ s, sectorPart J s z = 0) : z = 0 :=
  hJ.total z fun s x ↦ by rw [← inner_sectorPart, h, inner_zero_right]

/-- Two vectors with the same components are equal. -/
theorem ext_sectorPart {z z' : 𝓗} (h : ∀ s, sectorPart J s z = sectorPart J s z') : z = z' :=
  sub_eq_zero.1 (hJ.eq_zero_of_sectorPart fun s ↦ by rw [map_sub, h, sub_self])

/-- **Two operators that agree on all summands are equal.** -/
theorem ext_clm {A B : 𝓗 →L[ℂ] 𝓗} (h : ∀ s x, A (J s x) = B (J s x)) : A = B := by
  have h1 : ContinuousLinearMap.adjoint (A - B) = 0 := by
    ext1 z
    refine hJ.total _ fun s x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right, sub_apply, h, sub_self,
      inner_zero_left]
  have h2 := congrArg ContinuousLinearMap.adjoint h1
  rw [ContinuousLinearMap.adjoint_adjoint, map_zero] at h2
  exact sub_eq_zero.1 h2

/-- **The squares of the norms of the components sum to the square of the norm.** -/
theorem hasSum_sq (z : 𝓗) : HasSum (fun s ↦ ‖sectorPart J s z‖ ^ 2) (‖z‖ ^ 2) := by
  classical
  have hort : OrthogonalFamily ℂ (fun s : Σ k, Fin (d k) ↦ ℓ²(M s.1, ℂ)) J :=
    fun s t h x y ↦ hJ.inner_eq_zero s t h x y
  have hsum : IsHilbertSum ℂ (fun s : Σ k, Fin (d k) ↦ ℓ²(M s.1, ℂ)) J := by
    refine .mk hort ?_
    rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    refine fun z hz ↦ hJ.total z fun s x ↦ ?_
    exact (Submodule.mem_orthogonal _ _).1 hz _
      (Submodule.mem_iSup_of_mem s (LinearMap.mem_range_self (J s).toLinearMap x))
  exact hsum.hasSum_sq_norm_adjoint z

theorem sectorPart_sectorLift_self (k : K) (S : ℓ²(M k, ℂ) →L[ℂ] ℓ²(M k, ℂ)) (α : Fin (d k))
    (z : 𝓗) : sectorPart J ⟨k, α⟩ (sectorLift J k S z) = S (sectorPart J ⟨k, α⟩ z) := by
  rw [sectorLift_apply, map_sum, Finset.sum_eq_single α, sectorPart_self]
  · exact fun β _ h ↦ hJ.sectorPart_of_ne (fun h' ↦ h (by simpa using h'.symm)) _
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

theorem sectorLift_self (k : K) (S : ℓ²(M k, ℂ) →L[ℂ] ℓ²(M k, ℂ)) (α : Fin (d k))
    (x : ℓ²(M k, ℂ)) : sectorLift J k S (J ⟨k, α⟩ x) = J ⟨k, α⟩ (S x) := by
  rw [sectorLift_apply, Finset.sum_eq_single α, sectorPart_self]
  · exact fun β _ h ↦ by
      rw [hJ.sectorPart_of_ne (fun h' ↦ h (by simpa using h')), map_zero, map_zero]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

theorem sectorLift_of_ne {k k' : K} (h : k' ≠ k) (S : ℓ²(M k, ℂ) →L[ℂ] ℓ²(M k, ℂ))
    (α : Fin (d k')) (x : ℓ²(M k', ℂ)) : sectorLift J k S (J ⟨k', α⟩ x) = 0 := by
  rw [sectorLift_apply]
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  rw [hJ.sectorPart_of_ne (fun h' ↦ h (congrArg Sigma.fst h').symm), map_zero, map_zero]

/-- The operator `1 ⊗ S` on one sector is of the form `⨁_k 1 ⊗ T_k`. -/
theorem isSectorial_sectorLift (k : K) (S : ℓ²(M k, ℂ) →L[ℂ] ℓ²(M k, ℂ)) :
    IsSectorial J (sectorLift J k S) := fun k' ↦ by
  by_cases h : k' = k
  · subst h
    exact ⟨S, hJ.sectorLift_self _ S⟩
  · exact ⟨0, fun α x ↦ by rw [hJ.sectorLift_of_ne h]; simp⟩

theorem sectorLift_mul (k : K) (S S' : ℓ²(M k, ℂ) →L[ℂ] ℓ²(M k, ℂ)) :
    sectorLift J k S * sectorLift J k S' = sectorLift J k (S * S') := by
  refine hJ.ext_clm fun ⟨k', α⟩ x ↦ ?_
  rw [mul_apply_eq_comp]
  by_cases h : k' = k
  · subst h
    rw [hJ.sectorLift_self, hJ.sectorLift_self, hJ.sectorLift_self]
    rfl
  · rw [hJ.sectorLift_of_ne h, hJ.sectorLift_of_ne h, map_zero]

omit hJ in
theorem star_sectorLift (k : K) (S : ℓ²(M k, ℂ) →L[ℂ] ℓ²(M k, ℂ)) :
    star (sectorLift J k S) = sectorLift J k (star S) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun z z' ↦ ?_).symm
  rw [sectorLift_apply, sectorLift_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← inner_sectorPart, ← sectorPart_inner]
  exact ContinuousLinearMap.adjoint_inner_left S _ _

/-- The norm of `(1 ⊗ S) z` by components. -/
theorem sq_norm_sectorLift (k : K) (S : ℓ²(M k, ℂ) →L[ℂ] ℓ²(M k, ℂ)) (z : 𝓗) :
    ‖sectorLift J k S z‖ ^ 2 = ∑ α, ‖S (sectorPart J ⟨k, α⟩ z)‖ ^ 2 := by
  classical
  have h1 : ⟪sectorLift J k S z, sectorLift J k S z⟫_ℂ =
      ∑ α, ⟪S (sectorPart J ⟨k, α⟩ z), S (sectorPart J ⟨k, α⟩ z)⟫_ℂ := by
    conv_lhs => rw [sectorLift_apply, sum_inner]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← sectorLift_apply, ← inner_sectorPart, hJ.sectorPart_sectorLift_self]
  simp only [inner_self_eq_norm_sq_to_K] at h1
  exact_mod_cast h1

/-- **The minimal projections.** Let `P ≠ 0` be a projection of the form `⨁_k 1 ⊗ T_k`, and let
`P T P` be a multiple of `P` for all `T` of this form. Then `P = 1 ⊗ |x⟩⟨x|` on one sector, with a
unit vector `x`. -/
theorem exists_sectorLift_rankOne {P : 𝓗 →L[ℂ] 𝓗} (hP : IsSectorial J P) (hPs : star P = P)
    (hPP : P * P = P) (hP0 : P ≠ 0)
    (hmin : ∀ T, IsSectorial J T → ∃ z : ℂ, P * T * P = z • P) :
    ∃ k, ∃ x : ℓ²(M k, ℂ), ‖x‖ = 1 ∧ P = sectorLift J k (InnerProductSpace.rankOne ℂ x x) := by
  choose S hS using hP
  have hJinj : ∀ s, Function.Injective (J s) := fun s ↦ (J s).injective
  obtain ⟨k, a, ha⟩ : ∃ k a, S k (ketL2 a) ≠ 0 := by
    by_contra! h
    refine hP0 (hJ.ext_clm fun ⟨k, α⟩ x ↦ ?_)
    have h1 : S k = 0 := ext_ketL2 fun a ↦ by rw [h k a]; rfl
    rw [hS, h1]
    simp
  set v := S k (ketL2 a) with hv
  have α₀ : Fin (d k) := ⟨0, hJ.pos k⟩
  have hSS : ∀ y, S k (S k y) = S k y := fun y ↦ hJinj ⟨k, α₀⟩ (by
    rw [← hS, ← hS, ← mul_apply_eq_comp, hPP])
  have hSs : ∀ y y', ⟪S k y, y'⟫_ℂ = ⟪y, S k y'⟫_ℂ := fun y y' ↦ by
    rw [← (J ⟨k, α₀⟩).inner_map_map, ← (J ⟨k, α₀⟩).inner_map_map y, ← hS, ← hS,
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hPs]
  obtain ⟨z, hz⟩ := hmin _ (hJ.isSectorial_sectorLift k
    (InnerProductSpace.rankOne ℂ (ketL2 a) (ketL2 a)))
  -- on the sector `k`
  have h1 : ∀ y, ⟪v, y⟫_ℂ • v = z • S k y := fun y ↦ hJinj ⟨k, α₀⟩ (by
    have h2 := congrArg (fun T : 𝓗 →L[ℂ] 𝓗 ↦ T (J ⟨k, α₀⟩ y)) hz
    change P (sectorLift J k _ (P (J ⟨k, α₀⟩ y))) = z • P (J ⟨k, α₀⟩ y) at h2
    rw [hS, hJ.sectorLift_self, hS, InnerProductSpace.rankOne_apply, map_smul (S k), ← hSs] at h2
    rw [map_smul (J ⟨k, α₀⟩) z, ← h2])
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have hc : ((‖v‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv0
  have hz' : z = ((‖v‖ : ℝ) : ℂ) ^ 2 := by
    have h2 := h1 v
    rw [hv, hSS, ← hv, inner_self_eq_norm_sq_to_K] at h2
    exact (smul_left_injective ℂ ha h2).symm
  have hz0 : z ≠ 0 := hz' ▸ pow_ne_zero 2 hc
  refine ⟨k, ((‖v‖ : ℝ) : ℂ)⁻¹ • v, ?_, hJ.ext_clm fun ⟨k', α⟩ y ↦ ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hv0]
  by_cases h : k' = k
  · subst h
    rw [hJ.sectorLift_self, hS]
    congr 1
    have h3 : S k' y = z⁻¹ • (⟪v, y⟫_ℂ • v) := by
      rw [h1, smul_smul, inv_mul_cancel₀ hz0, one_smul]
    rw [h3, InnerProductSpace.rankOne_apply, inner_smul_left, map_inv₀, Complex.conj_ofReal,
      smul_smul, smul_smul, hz']
    congr 1
    ring
  · have h2 := congrArg (fun T : 𝓗 →L[ℂ] 𝓗 ↦ T (J ⟨k', α⟩ y)) hz
    change P (sectorLift J k _ (P (J ⟨k', α⟩ y))) = z • P (J ⟨k', α⟩ y) at h2
    rw [hS k', hJ.sectorLift_of_ne h, map_zero] at h2
    rw [hJ.sectorLift_of_ne h, hS k']
    exact (smul_eq_zero.1 h2.symm).resolve_left hz0

end IsSectorSum

end LGT

end
