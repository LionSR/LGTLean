/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FermionModes
import LGTLean.Net.MatrixContraction
import LGTLean.Reduction.OneComponentNorms

/-!
# The norms of Wilson loops and hops for links that are contractions

Let the link variable of a representation of dimension `n` be a contraction, as an `n × n` matrix of
observables: this holds for a unitary matrix of operators and for its compression to finitely many
representations of the gauge group. Then the Wilson line along any path is a contraction, a Wilson
loop has norm at most `n`, and a hop along any path has norm at most `n` if the matter operators
have norm at most one. The bounds do not depend on the length of the path. With the norms of the
entries alone, or their column sums, the bounds grow exponentially with the length.

For `n = 1` these are the bounds of `LGTLean/Reduction/OneComponentNorms.lean`, and for a finite
group in the group-element basis those of `LGTLean/Reduction/Digital/TermNorms.lean`.

## Main results

* `Matrix.IsContraction.diagonal`, `LGT.norm_le_one_of_car` — diagonal matrices and fermionic modes.
  They mention no gauge theory and belong in QICLean.
* `LGT.GaugeSystem.isContraction_wilsonLine`.
* `LGT.GaugeSystem.norm_wilsonLoop_le_card`, `LGT.GaugeSystem.norm_fermionHopping_le_card`.
-/

open Matrix

/-- A diagonal matrix of elements of norm at most one is a contraction. -/
theorem Matrix.IsContraction.diagonal {n A : Type*} [Fintype n] [CStarAlgebra A] [DecidableEq n]
    {d : n → A} (hd : ∀ a, ‖d a‖ ≤ 1) : (Matrix.diagonal d).IsContraction := by
  let φ : (n → A) →⋆ₙₐ[ℂ] CStarMatrix n n A :=
    { toFun d := CStarMatrix.ofMatrix (Matrix.diagonal d)
      map_smul' c d := congrArg CStarMatrix.ofMatrix (Matrix.diagonal_smul c d)
      map_zero' := congrArg CStarMatrix.ofMatrix Matrix.diagonal_zero
      map_add' d d' := congrArg CStarMatrix.ofMatrix (Matrix.diagonal_add d d').symm
      map_mul' d d' := congrArg CStarMatrix.ofMatrix (Matrix.diagonal_mul_diagonal d d').symm
      map_star' d := congrArg CStarMatrix.ofMatrix (Matrix.diagonal_conjTranspose d).symm }
  exact isContraction_of_starAlgHom φ ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hd) rfl

namespace LGT

/-- In a C⋆-algebra an operator with `T² = 0` and `T T† + T† T = 1` has norm at most one. -/
theorem norm_le_one_of_car {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜] {T : 𝒜}
    (h0 : T * T = 0) (h1 : T * star T + star T * T = 1) : ‖T‖ ≤ 1 := by
  refine norm_le_one_of_star_mul_self rfl ?_
  calc star T * T * (star T * T) = star T * (T * star T) * T := by simp only [mul_assoc]
    _ = _ := by
      rw [eq_sub_of_add_eq h1, mul_sub, sub_mul, mul_one, mul_assoc _ _ T, mul_assoc _ _ T, h0,
        mul_zero, mul_zero, sub_zero]

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} {𝒜 : Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  [CStarAlgebra 𝒜] {S : GaugeSystem Λ D AL AM 𝒜} (hS : S.IsAdjointLink)
  (hU : ∀ e, (S.U e).IsContraction)
include hS hU

/-- **A Wilson line is a contraction** if the link variables are. -/
theorem isContraction_wilsonLine : ∀ {x y : V} (p : Λ.Path x y),
    (S.wilsonLine p).IsContraction
  | _, _, .nil _ => by
    rw [wilsonLine_nil]
    exact .one
  | _, _, .forward e p => by
    rw [wilsonLine_forward]
    exact (hU e).mul (isContraction_wilsonLine p)
  | _, _, .backward e p => by
    rw [wilsonLine_backward]
    refine IsContraction.mul ?_ (isContraction_wilsonLine p)
    have h : S.Urev e = (S.U e).conjTranspose := by
      ext a b
      exact (hS e b a).symm
    rw [h]
    exact (hU e).conjTranspose

/-- **A Wilson loop has norm at most the dimension of the representation.** -/
theorem norm_wilsonLoop_le_card {x : V} (p : Λ.Path x x) :
    ‖S.wilsonLoop p‖ ≤ Fintype.card n :=
  (isContraction_wilsonLine hS hU p).norm_trace_le

/-- **A hop along a path has norm at most the dimension of the representation**, if the matter
operators have norm at most one. -/
theorem norm_fermionHopping_le_card [LinearOrder V] [Fintype V] {τ : ∀ v, AM v}
    (hτ : ∀ v, τ v * τ v = 1) (hτs : IsSelfAdjointString S τ) (hψ' : IsAdjointMatter S)
    (hψ : ∀ v a, ‖S.matterEmb v ((S.matter v).ψ a)‖ ≤ 1) {x y : V} (p : Λ.Path x y) :
    ‖S.fermionHopping τ p‖ ≤ Fintype.card n := by
  have hs : ∀ x, ‖S.jwString τ x‖ ≤ 1 := fun x ↦ by
    have h1 : ‖S.jwString τ x‖ * ‖S.jwString τ x‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self, star_jwString hτs, S.jwString_mul_self τ hτ]
      exact IsStarProjection.norm_le 1 (.one _)
    nlinarith [norm_nonneg (S.jwString τ x)]
  have ha : ∀ y a, ‖S.jwAnnihilation τ y a‖ ≤ 1 := fun y a ↦
    (norm_mul_le _ _).trans ((mul_le_mul (hs y) (hψ y a) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1))
  exact (isContraction_wilsonLine hS hU p).norm_dotProduct_mulVec_le
    (fun a ↦ by rw [← star_jwAnnihilation hτs hψ', norm_star]; exact ha x a) (ha y)

end GaugeSystem

end LGT
