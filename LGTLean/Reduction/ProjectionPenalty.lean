/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PenalizedGap
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.Matrix.Order

/-!
# An energy for the violation of commuting projections

Let `p_u` be commuting orthogonal projections that commute with a Hermitian matrix `H`, such as the
projections on the states that are invariant under the gauge transformations at the vertex `u`. If
the ground state energy of `H` is attained by a vector `Ω` in the common range of the `p_u`, with a
gap `Δ` among the vectors of the common range, then

`H + Δ ∑_u (1 - p_u)`

has the unique ground state `Ω`, with the gap `Δ` among all vectors
(`LGT.isGapped_add_projection_penalty`). A gap among the gauge-invariant states is so a gap of a
Hamiltonian on all states, and the additional terms are as local as the gauge transformations at a
vertex. For projections that are diagonal in a common basis, as for an abelian group in the electric
basis, this is `LGT.isGapped_add_penalty`.

The statements are elementary linear algebra and mention no gauge theory; the file moves to QICLean.
-/

open Finset Matrix ManyBody
open scoped ComplexConjugate InnerProductSpace ComplexOrder

noncomputable section

namespace LGT

variable {X U : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem _root_.IsStarProjection.posSemidef {p : Matrix X X ℂ} (hp : IsStarProjection p) :
    p.PosSemidef := by
  have h : p = pᴴ * p := by
    rw [show pᴴ = p from hp.isSelfAdjoint]
    exact hp.isIdempotentElem.symm
  rw [h]
  exact posSemidef_conjTranspose_mul_self p

/-- **The projection on the common range of commuting projections**, and the operator inequality
`1 - q ≤ ∑_u (1 - p_u)`. -/
theorem exists_isStarProjection_common {p : U → Matrix X X ℂ} (hp : ∀ u, IsStarProjection (p u))
    (hcomm : ∀ u v, Commute (p u) (p v)) {H : Matrix X X ℂ} (hH : ∀ u, Commute H (p u))
    (s : Finset U) :
    ∃ q : Matrix X X ℂ, IsStarProjection q ∧ Commute H q ∧ (∀ u, Commute (p u) q) ∧
      (∀ u ∈ s, p u * q = q) ∧ (∀ v : X → ℂ, (∀ u ∈ s, p u *ᵥ v = v) → q *ᵥ v = v) ∧
        ((∑ u ∈ s, (1 - p u)) - (1 - q)).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, .one _, Commute.one_right _, fun _ ↦ Commute.one_right _, by simp,
      fun v _ ↦ Matrix.one_mulVec v, ?_⟩
    rw [sum_empty, sub_self, sub_zero]
    exact .zero
  | insert a s ha ih =>
    obtain ⟨q, hq, hHq, hpq, hq1, hq2, hq3⟩ := ih
    refine ⟨p a * q, (hp a).mul hq (hpq a), (hH a).mul_right hHq, fun u ↦
      (hcomm u a).mul_right (hpq u), fun u hu ↦ ?_, fun v hv ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 hu with rfl | hu
      · rw [← Matrix.mul_assoc, (hp u).isIdempotentElem.eq]
      · rw [← Matrix.mul_assoc, (hcomm u a).eq, Matrix.mul_assoc, hq1 u hu]
    · rw [← mulVec_mulVec, hq2 v fun u hu ↦ hv u (Finset.mem_insert_of_mem hu),
        hv a (Finset.mem_insert_self a s)]
    · -- `1 - p q = (1 - p) + (1 - q) - (1 - p) (1 - q)`
      have h1 : IsStarProjection ((1 - p a) * (1 - q)) :=
        (hp a).one_sub.mul hq.one_sub (((Commute.one_left _).sub_left
          ((Commute.one_right _).sub_right (hpq a))))
      have h2 : (∑ u ∈ insert a s, (1 - p u)) - (1 - p a * q) =
          ((∑ u ∈ s, (1 - p u)) - (1 - q)) + (1 - p a) * (1 - q) := by
        rw [sum_insert ha]
        noncomm_ring
      rw [h2]
      exact hq3.add h1.posSemidef

variable [Fintype U] {H : Matrix X X ℂ} {E₀ Δ : ℝ} {Ω : EuclideanSpace ℂ X}

/-- **A gap in the common range of commuting projections becomes a gap among all vectors** when the
energy `Δ` is added for the violation of every projection. -/
theorem isGapped_add_projection_penalty (hH : H.IsHermitian) (hΔ : 0 < Δ) {p : U → Matrix X X ℂ}
    (hp : ∀ u, IsStarProjection (p u)) (hcomm : ∀ u v, Commute (p u) (p v))
    (hHp : ∀ u, Commute H (p u))
    (hE : ∀ v : EuclideanSpace ℂ X, E₀ * ‖v‖ ^ 2 ≤ (⟪v, toEuclideanLin H v⟫_ℂ).re)
    (hΩ : ‖Ω‖ = 1) (hpΩ : ∀ u, p u *ᵥ Ω.ofLp = Ω.ofLp) (h1 : toEuclideanLin H Ω = (E₀ : ℂ) • Ω)
    (h2 : ∀ v : EuclideanSpace ℂ X, (∀ u, p u *ᵥ v.ofLp = v.ofLp) → ⟪Ω, v⟫_ℂ = 0 →
      (E₀ + Δ) * ‖v‖ ^ 2 ≤ (⟪v, toEuclideanLin H v⟫_ℂ).re) :
    IsGapped (H + (Δ : ℂ) • ∑ u, (1 - p u)) E₀ Δ ∧
      groundSpace (H + (Δ : ℂ) • ∑ u, (1 - p u)) E₀ = Submodule.span ℂ {Ω} := by
  obtain ⟨q, hq, hHq, -, hq1, hq2, hq3⟩ := exists_isStarProjection_common hp hcomm hHp univ
  have hsym {M : Matrix X X ℂ} (hM : M.IsHermitian) (x y : EuclideanSpace ℂ X) :
      ⟪toEuclideanLin M x, y⟫_ℂ = ⟪x, toEuclideanLin M y⟫_ℂ :=
    Matrix.isSymmetric_toEuclideanLin_iff.2 hM x y
  have hmul (M N : Matrix X X ℂ) (x : EuclideanSpace ℂ X) :
      toEuclideanLin M (toEuclideanLin N x) = toEuclideanLin (M * N) x := by
    simp only [toLpLin_apply, mulVec_mulVec]
  have hsub (x : EuclideanSpace ℂ X) : toEuclideanLin (1 - q) x = x - toEuclideanLin q x := by
    rw [map_sub, LinearMap.sub_apply]
    congr 1
    rw [toLpLin_apply, one_mulVec]
  have hqh : q.IsHermitian := hq.isSelfAdjoint
  have hpen : (∑ u, (1 - p u)).IsHermitian :=
    isSelfAdjoint_sum _ fun u _ ↦ (hp u).one_sub.isSelfAdjoint
  have hΔh : ((Δ : ℂ) • ∑ u, (1 - p u)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, hpen.eq, RCLike.star_def, Complex.conj_ofReal]
  refine isGapped_of_eigenvector (hH.add hΔh) hΔ hΩ ?_ fun v hv ↦ ?_
  · have h3 : (∑ u, (1 - p u)) *ᵥ Ω.ofLp = 0 := by
      rw [Matrix.sum_mulVec]
      exact sum_eq_zero fun u _ ↦ by rw [sub_mulVec, one_mulVec, hpΩ, sub_self]
    have h4 : toEuclideanLin ((Δ : ℂ) • ∑ u, (1 - p u)) Ω = 0 := by
      rw [toLpLin_apply, smul_mulVec, h3, smul_zero, WithLp.toLp_zero]
    rw [map_add, LinearMap.add_apply, h1, h4, add_zero]
  -- the two parts of the vector
  set v₁ := toEuclideanLin q v with hv₁
  set v₂ := v - v₁ with hv₂
  have h3 : toEuclideanLin q v₁ = v₁ := by rw [hv₁, hmul, hq.isIdempotentElem.eq]
  have h4 : toEuclideanLin q v₂ = 0 := by rw [hv₂, map_sub, h3, ← hv₁, sub_self]
  have h5 (x) : ⟪v₁, x⟫_ℂ = ⟪v₁, toEuclideanLin q x⟫_ℂ := by rw [← hsym hqh, h3]
  have h6 : ⟪v₁, v₂⟫_ℂ = 0 := by rw [h5, h4, inner_zero_right]
  have h7 (x : EuclideanSpace ℂ X) : toEuclideanLin q (toEuclideanLin H x) =
      toEuclideanLin H (toEuclideanLin q x) := by rw [hmul, hmul, hHq.eq]
  have h8 : ⟪v₁, toEuclideanLin H v₂⟫_ℂ = 0 := by
    rw [h5, h7, h4, map_zero, inner_zero_right]
  have h9 : ⟪v₂, toEuclideanLin H v₁⟫_ℂ = 0 := by
    rw [← hsym hH, ← inner_conj_symm, h8, map_zero]
  have hsum : v = v₁ + v₂ := by rw [hv₂, add_sub_cancel]
  have hnorm : ‖v‖ ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
    conv_lhs => rw [hsum]
    rw [norm_add_sq (𝕜 := ℂ), h6, map_zero, mul_zero, add_zero]
  have hen : ⟪v, toEuclideanLin H v⟫_ℂ =
      ⟪v₁, toEuclideanLin H v₁⟫_ℂ + ⟪v₂, toEuclideanLin H v₂⟫_ℂ := by
    conv_lhs => rw [hsum]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, h8, h9]
    ring
  -- the energy of the part in the common range, and of the other part
  have h10 := h2 v₁ (fun u ↦ by
    have := congrArg WithLp.ofLp (hmul (p u) q v)
    rwa [hq1 u (mem_univ u)] at this) (by
    have h11 : toEuclideanLin q Ω = Ω := by
      rw [toLpLin_apply, hq2 _ fun u _ ↦ hpΩ u]
    rw [hv₁, ← hsym hqh, h11, hv])
  have h12 := hE v₂
  have h13 : ‖v₂‖ ^ 2 ≤ (⟪v, toEuclideanLin (∑ u, (1 - p u)) v⟫_ℂ).re := by
    have h14 := hq3.re_dotProduct_nonneg v.ofLp
    have h15 : ⟪v, toEuclideanLin (1 - q) v⟫_ℂ = ((‖v₂‖ ^ 2 : ℝ) : ℂ) := by
      rw [hsub, ← hv₁, ← hv₂]
      conv_lhs => rw [hsum]
      rw [inner_add_left, h6, zero_add, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have h16 : ⟪v, toEuclideanLin ((∑ u, (1 - p u)) - (1 - q)) v⟫_ℂ =
        star v.ofLp ⬝ᵥ ((∑ u, (1 - p u)) - (1 - q)) *ᵥ v.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, toLpLin_apply, dotProduct_comm]
    rw [← h16, map_sub, LinearMap.sub_apply, inner_sub_right, h15] at h14
    have h17 : 0 ≤ (⟪v, toEuclideanLin (∑ u, (1 - p u)) v⟫_ℂ - ((‖v₂‖ ^ 2 : ℝ) : ℂ)).re := h14
    rw [Complex.sub_re, Complex.ofReal_re] at h17
    linarith
  rw [map_add, LinearMap.add_apply, inner_add_right, map_smul, LinearMap.smul_apply,
    inner_smul_right, hen, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, hnorm]
  have := mul_le_mul_of_nonneg_left h13 hΔ.le
  linarith

end LGT
