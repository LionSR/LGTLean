/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EffectiveWords

/-!
# The energy of a state without energy in the fourth order

Let `ω` be a configuration without energy, `S` the generator of the first step, `K` the creators
with their adjoints, `R` the other terms, and `u = S ω`. Suppose that everything that `K` creates
from `ω` has one energy `D`, so `K ω = D u`, and that `u` is annihilated by the creators and
returned to `ω` by their adjoints: `S u = -‖u‖² ω` and `K u = D ‖u‖² ω`. Then the expectation of the
effective terms of `LGTLean/Reduction/FluxTwoSteps.lean` in `ω` is

`-D ‖u‖² + ⟨u, R u⟩ + D ‖u‖⁴ - ⟨R u, E⁻¹ R u⟩`

(`LGT.PatternGap.inner_effectiveTerms_ketL2`), with the inverse `E⁻¹` of the energy, zero on the
states without energy. These are the second to fourth orders of Rayleigh–Schrödinger perturbation
theory. The hypothesis holds for one coupling and for a pair of couplings that meet.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

/-! ### The algebra -/

section Algebra

variable {X : Type*} {S K R S₂ K₂ E Y : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {ω u v : ℓ²(X, ℂ)} {D n : ℝ}

theorem inner_star_left (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (φ ψ : ℓ²(X, ℂ)) :
    ⟪A φ, ψ⟫_ℂ = ⟪φ, star A ψ⟫_ℂ :=
  (ContinuousLinearMap.adjoint_inner_right A φ ψ).symm

/-- The expectation of a commutator with an antisymmetric operator. -/
theorem re_inner_commutator (hS : star S = -S) (hY : star Y = Y) (ω : ℓ²(X, ℂ)) :
    (⟪ω, (S * Y - Y * S) ω⟫_ℂ).re = -2 * (⟪S ω, Y ω⟫_ℂ).re := by
  have h1 : ⟪S ω, Y ω⟫_ℂ = -⟪ω, S (Y ω)⟫_ℂ := by
    rw [inner_star_left, hS]
    change ⟪ω, -(S (Y ω))⟫_ℂ = _
    rw [inner_neg_right]
  have h2 : ⟪ω, Y (S ω)⟫_ℂ = ⟪Y ω, S ω⟫_ℂ := by rw [inner_star_left, hY]
  have h3 : (⟪Y ω, S ω⟫_ℂ).re = (⟪S ω, Y ω⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  change (⟪ω, S (Y ω) - Y (S ω)⟫_ℂ).re = _
  have h4 := congrArg Complex.re h1
  rw [Complex.neg_re] at h4
  rw [inner_sub_right, Complex.sub_re, h2, h3]
  linarith

theorem star_commutator (hS : star S = -S) (hY : star Y = Y) :
    star (S * Y - Y * S) = S * Y - Y * S := by
  rw [star_sub, star_mul, star_mul, hS, hY]; noncomm_ring

/-- **The orders two to four in one state.** -/
theorem re_inner_effective (hS : star S = -S) (hK : star K = K) (hR : star R = R)
    (hS₂ : star S₂ = -S₂) (hK₂ : star K₂ = K₂) (hu : S ω = u) (hKω : K ω = (D : ℂ) • u)
    (hRω : R ω = 0) (hSu : S u = -(n : ℂ) • ω) (hKu : K u = ((D * n : ℝ) : ℂ) • ω)
    (hn : ‖u‖ ^ 2 = n) (huω : ⟪u, ω⟫_ℂ = 0) (hS₂ω : S₂ ω = -E (R u))
    (hK₂ω : (⟪E (R u), K₂ ω⟫_ℂ).re = -(⟪E (R u), R u⟫_ℂ).re) :
    (⟪ω, ((2⁻¹ : ℂ) • adMap S K + ((2⁻¹ : ℂ) • adMap S (adMap S R) +
      (3⁻¹ : ℂ) • adMap S (adMap S K)) + ((6⁻¹ : ℂ) • adMap S (adMap S (adMap S R)) +
        (8⁻¹ : ℂ) • adMap S (adMap S (adMap S K))) + (2⁻¹ : ℂ) • adMap S₂ K₂) ω⟫_ℂ).re =
      -(D * n) + (⟪u, R u⟫_ℂ).re + D * n ^ 2 - (⟪E (R u), R u⟫_ℂ).re := by
  have had : ∀ A A' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ), adMap A A' = A * A' - A' * A := fun A A' ↦ by
    rw [adMap_apply, Ring.lie_def]
  have hap : ∀ (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) ψ, adMap S A ψ = S (A ψ) - A (S ψ) := fun A ψ ↦ by
    rw [had]; rfl
  have hinn : (⟪u, u⟫_ℂ).re = n := by
    rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, hn]
  have hs1 : ∀ {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}, star A = A → star (adMap S A) = adMap S A :=
    fun hA ↦ by rw [had]; exact star_commutator hS hA
  have hre : ∀ {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}, star A = A →
      (⟪ω, adMap S A ω⟫_ℂ).re = -2 * (⟪u, A ω⟫_ℂ).re := fun {A} hA ↦ by
    rw [had, re_inner_commutator hS hA, hu]
  -- the commutators on `ω` and `u`
  have h1 : adMap S R ω = -R u := by rw [hap, hRω, hu, map_zero, zero_sub]
  have h2 : adMap S R u = S (R u) := by
    rw [hap, hSu, map_smul, hRω, smul_zero, sub_zero]
  have h3 : adMap S K ω = -((2 * (D * n) : ℝ) : ℂ) • ω := by
    rw [hap, hKω, map_smul, hSu, hu, hKu, smul_smul, ← sub_smul]
    congr 1; push_cast; ring
  have h4 : adMap S K u = ((2 * (D * n) : ℝ) : ℂ) • u := by
    rw [hap, hKu, map_smul, hu, hSu, map_smul, hKω, smul_smul, ← sub_smul]
    congr 1; push_cast; ring
  have h5 : adMap S (adMap S R) ω = -((2 : ℂ) • S (R u)) := by
    rw [hap, h1, hu, h2, map_neg, two_smul]; abel
  have h6 : adMap S (adMap S K) ω = -((4 * (D * n) : ℝ) : ℂ) • u := by
    rw [hap, h3, hu, h4, map_smul, hu, ← sub_smul]
    congr 1; push_cast; ring
  have h7 : ⟪u, S (R u)⟫_ℂ = 0 := by
    have h8 : ⟪u, S (R u)⟫_ℂ = -⟪S u, R u⟫_ℂ := by
      rw [inner_star_left S, hS]
      change _ = -⟪u, -(S (R u))⟫_ℂ
      rw [inner_neg_right, neg_neg]
    have h9 : ⟪ω, R u⟫_ℂ = 0 := by
      have h10 := inner_star_left R ω u
      rw [hR, hRω, inner_zero_left] at h10
      exact h10.symm
    rw [h8, hSu, inner_smul_left, h9, mul_zero, neg_zero]
  have hreal : ∀ (r : ℝ) (φ ψ : ℓ²(X, ℂ)), (⟪φ, (r : ℂ) • ψ⟫_ℂ).re = r * (⟪φ, ψ⟫_ℂ).re :=
    fun r φ ψ ↦ by rw [inner_smul_right, Complex.re_ofReal_mul]
  have e1 : (⟪ω, adMap S K ω⟫_ℂ).re = -2 * (D * n) := by
    rw [hre hK, hKω, hreal, hinn]
  have e2 : (⟪ω, adMap S (adMap S R) ω⟫_ℂ).re = 2 * (⟪u, R u⟫_ℂ).re := by
    rw [hre (hs1 hR), h1, inner_neg_right, Complex.neg_re]; ring
  have e3 : (⟪ω, adMap S (adMap S K) ω⟫_ℂ).re = 0 := by
    rw [hre (hs1 hK), h3, inner_smul_right, huω, mul_zero, Complex.zero_re, mul_zero]
  have e4 : (⟪ω, adMap S (adMap S (adMap S R)) ω⟫_ℂ).re = 0 := by
    rw [hre (hs1 (hs1 hR)), h5, inner_neg_right, inner_smul_right, h7, mul_zero, neg_zero,
      Complex.zero_re, mul_zero]
  have e5 : (⟪ω, adMap S (adMap S (adMap S K)) ω⟫_ℂ).re = 8 * (D * n ^ 2) := by
    rw [hre (hs1 (hs1 hK)), h6, ← Complex.ofReal_neg, hreal, hinn]; ring
  have e6 : (⟪ω, adMap S₂ K₂ ω⟫_ℂ).re = -2 * (⟪E (R u), R u⟫_ℂ).re := by
    rw [had, re_inner_commutator hS₂ hK₂, hS₂ω, inner_neg_left, Complex.neg_re, hK₂ω]; ring
  have c2 : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have c3 : (3⁻¹ : ℂ) = ((3⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have c6 : (6⁻¹ : ℂ) = ((6⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have c8 : (8⁻¹ : ℂ) = ((8⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  simp only [_root_.add_apply, _root_.smul_apply, inner_add_right, Complex.add_re, c2, c3, c6, c8,
    hreal, e1, e2, e3, e4, e5, e6]
  ring

/-- The terms of the second order on the state. -/
theorem second_apply (hu : S ω = u) (hKω : K ω = (D : ℂ) • u) (hRω : R ω = 0)
    (hSu : S u = -(n : ℂ) • ω) (hKu : K u = ((D * n : ℝ) : ℂ) • ω) :
    (adMap S R + (2⁻¹ : ℂ) • adMap S K) ω = -R u - ((D * n : ℝ) : ℂ) • ω := by
  rw [adMap_apply, adMap_apply, Ring.lie_def, Ring.lie_def]
  change S (R ω) - R (S ω) + (2⁻¹ : ℂ) • (S (K ω) - K (S ω)) = _
  rw [hRω, hu, hKω, hKu, map_smul, hSu, map_zero, zero_sub, sub_eq_add_neg (-_), smul_smul,
    ← sub_smul, smul_smul, ← neg_smul]
  congr 2
  push_cast
  ring

end Algebra

/-! ### The families -/

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {T A : OpFamily 𝔼 κ} {y : 𝔼 → κ} {D n : ℝ}

/-! ### The sums of the families -/

theorem commFamily_mem (h𝒞 : IsPatternSpace h I 𝒞 n₀) {S V : OpFamily 𝔼 κ} (hS : ∀ X, S X ∈ 𝒞 X)
    (hV : ∀ X, V X ∈ 𝒞 X) (Z : Finset 𝔼) : commFamily S V Z ∈ 𝒞 Z := by
  refine Submodule.sum_mem _ fun X _ ↦ Submodule.sum_mem _ fun Y _ ↦ ?_
  split_ifs with hXY
  · rw [← hXY.1]
    refine Submodule.sub_mem _ (h𝒞.mul_mem X Y hXY.2 _ (hS X) _ (hV Y)) ?_
    rw [Finset.union_comm]
    exact h𝒞.mul_mem Y X (by rw [Finset.inter_comm]; exact hXY.2) _ (hV Y) _ (hS X)
  · exact Submodule.zero_mem _

theorem diagonalPair_mem (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hT : ∀ X, T X ∈ 𝒞 X) (X : Finset 𝔼) :
    diagonalPair h I T X ∈ 𝒞 X :=
  Submodule.sub_mem _ (hT X) (creatorPair_mem h𝒞 hT X)

theorem secondTerms_mem (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hT : ∀ X, T X ∈ 𝒞 X) (X : Finset 𝔼) :
    secondTerms I hJ hh T X ∈ 𝒞 X :=
  Submodule.add_mem _
    (commFamily_mem h𝒞 (fluxGenerator_mem h𝒞 hJ hh hT) (diagonalPair_mem h𝒞 hT) X)
    (Submodule.smul_mem _ _
      (commFamily_mem h𝒞 (fluxGenerator_mem h𝒞 hJ hh hT) (creatorPair_mem h𝒞 hT) X))

/-- The effective terms are local operators. -/
theorem effectiveTerms_mem (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hT : ∀ X, T X ∈ 𝒞 X) (X : Finset 𝔼) :
    effectiveTerms I hJ hh T X ∈ 𝒞 X := by
  have hS := fluxGenerator_mem h𝒞 hJ hh hT
  have hK := creatorPair_mem h𝒞 hT
  have hR := diagonalPair_mem h𝒞 hT
  have hA := secondTerms_mem h𝒞 hJ hh hT
  have h2 : ∀ {V : OpFamily 𝔼 κ}, (∀ X, V X ∈ 𝒞 X) →
      ∀ X, (commFamily (fluxGenerator I hJ hh T))^[2] V X ∈ 𝒞 X := fun hV ↦
    commFamily_mem h𝒞 hS (commFamily_mem h𝒞 hS hV)
  have h3 : ∀ {V : OpFamily 𝔼 κ}, (∀ X, V X ∈ 𝒞 X) →
      ∀ X, (commFamily (fluxGenerator I hJ hh T))^[3] V X ∈ 𝒞 X := fun hV ↦
    commFamily_mem h𝒞 hS (h2 hV)
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (commFamily_mem h𝒞 hS hK X))
    (Submodule.add_mem _ (Submodule.smul_mem _ _ (h2 hR X)) (Submodule.smul_mem _ _ (h2 hK X))))
    (Submodule.add_mem _ (Submodule.smul_mem _ _ (h3 hR X)) (Submodule.smul_mem _ _ (h3 hK X))))
    (Submodule.smul_mem _ _
      (commFamily_mem h𝒞 (fluxGenerator_mem h𝒞 hJ hh hA) (creatorPair_mem h𝒞 hA) X))

/-- The sum of the terms of the second order. -/
theorem sum_secondTerms (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hT : ∀ X, T X ∈ 𝒞 X) :
    ∑ X, secondTerms I hJ hh T X =
      adMap (∑ X, fluxGenerator I hJ hh T X) (∑ X, diagonalPair h I T X) +
        (2⁻¹ : ℂ) • adMap (∑ X, fluxGenerator I hJ hh T X) (∑ X, creatorPair h I T X) := by
  have hSm := fluxGenerator_mem h𝒞 hJ hh hT
  rw [← sum_commFamily h𝒞.toIsLocalSpace hSm (diagonalPair_mem h𝒞 hT),
    ← sum_commFamily h𝒞.toIsLocalSpace hSm (creatorPair_mem h𝒞 hT), Finset.smul_sum,
    ← Finset.sum_add_distrib]
  rfl

/-- The iterated commutators with one family. -/
theorem sum_iterate_commFamily (h𝒞 : IsPatternSpace h I 𝒞 n₀) {S V : OpFamily 𝔼 κ}
    (hS : ∀ X, S X ∈ 𝒞 X) (hV : ∀ X, V X ∈ 𝒞 X) :
    ∑ X, (commFamily S)^[2] V X = adMap (∑ X, S X) (adMap (∑ X, S X) (∑ X, V X)) ∧
      ∑ X, (commFamily S)^[3] V X =
        adMap (∑ X, S X) (adMap (∑ X, S X) (adMap (∑ X, S X) (∑ X, V X))) := by
  have hc := h𝒞.toIsLocalSpace
  have h1 := commFamily_mem h𝒞 hS hV
  have h2 := commFamily_mem h𝒞 hS h1
  constructor
  · change ∑ X, commFamily S (commFamily S V) X = _
    rw [sum_commFamily hc hS h1, sum_commFamily hc hS hV]
  · change ∑ X, commFamily S (commFamily S (commFamily S V)) X = _
    rw [sum_commFamily hc hS h2, sum_commFamily hc hS h1, sum_commFamily hc hS hV]

/-- **The sum of the effective terms.** -/
theorem sum_effectiveTerms (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hT : ∀ X, T X ∈ 𝒞 X) :
    ∑ X, effectiveTerms I hJ hh T X =
      (2⁻¹ : ℂ) • adMap (∑ X, fluxGenerator I hJ hh T X) (∑ X, creatorPair h I T X) +
      ((2⁻¹ : ℂ) • adMap (∑ X, fluxGenerator I hJ hh T X)
          (adMap (∑ X, fluxGenerator I hJ hh T X) (∑ X, diagonalPair h I T X)) +
        (3⁻¹ : ℂ) • adMap (∑ X, fluxGenerator I hJ hh T X)
          (adMap (∑ X, fluxGenerator I hJ hh T X) (∑ X, creatorPair h I T X))) +
      ((6⁻¹ : ℂ) • adMap (∑ X, fluxGenerator I hJ hh T X)
          (adMap (∑ X, fluxGenerator I hJ hh T X)
            (adMap (∑ X, fluxGenerator I hJ hh T X) (∑ X, diagonalPair h I T X))) +
        (8⁻¹ : ℂ) • adMap (∑ X, fluxGenerator I hJ hh T X)
          (adMap (∑ X, fluxGenerator I hJ hh T X)
            (adMap (∑ X, fluxGenerator I hJ hh T X) (∑ X, creatorPair h I T X)))) +
      (2⁻¹ : ℂ) • adMap (∑ X, fluxGenerator I hJ hh (secondTerms I hJ hh T) X)
        (∑ X, creatorPair h I (secondTerms I hJ hh T) X) := by
  have hSm := fluxGenerator_mem h𝒞 hJ hh hT
  have hKm := creatorPair_mem h𝒞 hT
  have hRm := diagonalPair_mem h𝒞 hT
  have hAm := secondTerms_mem h𝒞 hJ hh hT
  simp only [effectiveTerms, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [sum_commFamily h𝒞.toIsLocalSpace hSm hKm, (sum_iterate_commFamily h𝒞 hSm hRm).1,
    (sum_iterate_commFamily h𝒞 hSm hKm).1, (sum_iterate_commFamily h𝒞 hSm hRm).2,
    (sum_iterate_commFamily h𝒞 hSm hKm).2,
    sum_commFamily h𝒞.toIsLocalSpace (fluxGenerator_mem h𝒞 hJ hh hAm) (creatorPair_mem h𝒞 hAm)]

section Vacuum

variable (hy : ∀ b, h b y = 0)

include hy

omit [Fintype 𝔼] [Fintype B] in
theorem energyLabel_eq_zero_of_forall (X : Finset 𝔼) : energyLabel h I X y = 0 :=
  funext fun b ↦ by rw [energyLabel, hy, ite_self]; rfl

omit [Fintype 𝔼] [Fintype B] in
theorem patternCut_ketL2_of_forall (X : Finset 𝔼) : patternCut h I X (ketL2 y) = ketL2 y := by
  classical
  rw [patternCut_ketL2, ite_eq_left (energyLabel_eq_zero_of_forall hy X)]

omit [Fintype B] in
/-- What a local operator creates from a state without energy has its energy inside the support. -/
theorem energyLabel_eq_univ {X : Finset 𝔼} {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : IsAdmissible h I X O) {x : 𝔼 → κ} (hx : O (ketL2 y) x ≠ 0) :
    energyLabel h I X x = energyLabel h I Finset.univ x := funext fun b ↦ by
  rw [energyLabel, energyLabel, ite_eq_left (Finset.subset_univ _)]
  split_ifs with hb
  · rfl
  · rw [hO b hb x y hx, hy]

theorem invEnergy_apply_eq_univ (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) {X : Finset 𝔼}
    {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hO : IsAdmissible h I X O) :
    invEnergy h I X J hJ hh (O (ketL2 y)) =
      invEnergy h I Finset.univ J hJ hh (O (ketL2 y)) := by
  refine lp.ext (funext fun x ↦ ?_)
  rw [invEnergy_apply, invEnergy_apply]
  by_cases hx : O (ketL2 y) x = 0
  · rw [hx, mul_zero, mul_zero]
  · rw [energyLabel_eq_univ hy hO hx]

omit [Fintype B] in
theorem patternCut_apply_eq_univ {X : Finset 𝔼} {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : IsAdmissible h I X O) :
    patternCut h I X (O (ketL2 y)) = patternCut h I Finset.univ (O (ketL2 y)) := by
  classical
  refine lp.ext (funext fun x ↦ ?_)
  rw [patternCut, patternCut, labelCut_apply, labelCut_apply]
  by_cases hx : O (ketL2 y) x = 0
  · rw [hx, ite_self, ite_self]
  · rw [energyLabel_eq_univ hy hO hx]

omit [Fintype 𝔼] [Fintype B] in
/-- The creators on a state without energy. -/
theorem creatorPair_ketL2 (X : Finset 𝔼) (T : OpFamily 𝔼 κ) :
    creatorPair h I T X (ketL2 y) =
      T X (ketL2 y) - patternCut h I X (T X (ketL2 y)) := by
  have h1 : star (creatorPart h I X (T X)) (ketL2 y) = 0 := by
    have h2 := congrArg star (patternCut_mul_creatorPart (h := h) (I := I) (X := X) (T := T X))
    rw [star_mul, star_patternCut, star_zero] at h2
    conv_lhs => rw [← patternCut_ketL2_of_forall hy X (I := I)]
    exact DFunLike.congr_fun h2 (ketL2 y)
  change creatorPart h I X (T X) (ketL2 y) + star (creatorPart h I X (T X)) (ketL2 y) = _
  rw [h1, add_zero]
  change T X (patternCut h I X (ketL2 y)) - patternCut h I X (T X (patternCut h I X (ketL2 y))) = _
  rw [patternCut_ketL2_of_forall hy]

omit [Fintype 𝔼] in
/-- The generator on a state without energy. -/
theorem fluxGenerator_ketL2 (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (X : Finset 𝔼)
    (T : OpFamily 𝔼 κ) : fluxGenerator I hJ hh T X (ketL2 y) =
      invEnergy h I X J hJ hh (T X (ketL2 y)) := by
  classical
  have h0 : ∀ χ : ConfigL2 𝔼 κ, invEnergy h I X J hJ hh (patternCut h I X χ) = 0 := fun χ ↦ by
    refine lp.ext (funext fun x ↦ ?_)
    rw [invEnergy_apply, patternCut, labelCut_apply]
    split_ifs with hx
    · rw [hx, labelEnergy_zero]; simp
    · simp
  have h1 : star (invEnergy h I X J hJ hh * creatorPart h I X (T X)) (ketL2 y) = 0 := by
    have h2 : patternCut h I X * (invEnergy h I X J hJ hh * creatorPart h I X (T X)) = 0 := by
      rw [← mul_assoc]
      change labelCut _ 0 * invEnergy h I X J hJ hh * _ = 0
      rw [labelCut_mul_invEnergy]
      simp [labelEnergy]
    have h3 := congrArg star h2
    rw [star_mul, star_patternCut, star_zero] at h3
    conv_lhs => rw [← patternCut_ketL2_of_forall hy X (I := I)]
    exact DFunLike.congr_fun h3 (ketL2 y)
  change invEnergy h I X J hJ hh (creatorPart h I X (T X) (ketL2 y)) -
    star (invEnergy h I X J hJ hh * creatorPart h I X (T X)) (ketL2 y) = _
  rw [h1, sub_zero]
  change invEnergy h I X J hJ hh (T X (patternCut h I X (ketL2 y)) -
    patternCut h I X (T X (patternCut h I X (ketL2 y)))) = _
  rw [patternCut_ketL2_of_forall hy, map_sub, h0, sub_zero]

/-- The inverse energy vanishes on the state. -/
theorem invEnergy_ketL2_of_forall (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) :
    invEnergy h I Finset.univ J hJ hh (ketL2 y) = 0 := by
  refine lp.ext (funext fun x ↦ ?_)
  rw [invEnergy_apply]
  by_cases hx : x = y
  · rw [hx, energyLabel_eq_zero_of_forall hy, labelEnergy_zero]; simp
  · have h3 : (ketL2 y : ConfigL2 𝔼 κ) x = 0 := by rw [ketL2_apply]; simp [hx]
    rw [h3, mul_zero]; rfl

/-- The generators of a family on the state. -/
theorem sum_fluxGenerator_ketL2 (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (hA : ∀ X, IsAdmissible h I X (A X)) : (∑ X, fluxGenerator I hJ hh A X) (ketL2 y) =
      invEnergy h I Finset.univ J hJ hh ((∑ X, A X) (ketL2 y)) := by
  rw [_root_.sum_apply, _root_.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun X _ ↦ (fluxGenerator_ketL2 hy hJ hh X A).trans
    (invEnergy_apply_eq_univ hy hJ hh (hA X))

/-- The creators of a family on the state. -/
theorem sum_creatorPair_ketL2 (hA : ∀ X, IsAdmissible h I X (A X)) :
    (∑ X, creatorPair h I A X) (ketL2 y) =
      (∑ X, A X) (ketL2 y) - patternCut h I Finset.univ ((∑ X, A X) (ketL2 y)) := by
  rw [_root_.sum_apply, _root_.sum_apply, map_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun X _ ↦ (creatorPair_ketL2 hy X A).trans
    (by rw [patternCut_apply_eq_univ hy (hA X)])

/-- The terms that create nothing vanish on the state. -/
theorem sum_diagonalPair_ketL2 (hTs : ∀ X, IsSelfAdjoint (T X))
    (hTP : ∀ X, patternPart h I X (T X) = 0) : (∑ X, diagonalPair h I T X) (ketL2 y) = 0 := by
  refine (_root_.sum_apply _ _ _).trans (Finset.sum_eq_zero fun X _ ↦ ?_)
  have h1 : diagonalPair h I T X * patternCut h I X = 0 := by
    rw [diagonalPair_eq (hTs X), hTP, zero_add, excitedPart_mul_patternCut]
  have h2 : (diagonalPair h I T X * patternCut h I X) (ketL2 y) = 0 := by rw [h1]; rfl
  rwa [mul_apply_eq_comp, patternCut_ketL2_of_forall hy] at h2

/-- **The energy of a state without energy in the orders two to four.** Here `u = S |y⟩` for the
generator `S`, and all that the terms create from `|y⟩` has the energy `D`. -/
theorem inner_effectiveTerms_ketL2 (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hT : ∀ X, T X ∈ 𝒞 X) (hTs : ∀ X, IsSelfAdjoint (T X))
    (hTP : ∀ X, patternPart h I X (T X) = 0) {u : ConfigL2 𝔼 κ}
    (hu : (∑ X, fluxGenerator I hJ hh T X) (ketL2 y) = u)
    (hKω : (∑ X, creatorPair h I T X) (ketL2 y) = (D : ℂ) • u)
    (hSu : (∑ X, fluxGenerator I hJ hh T X) u = -(n : ℂ) • ketL2 y)
    (hKu : (∑ X, creatorPair h I T X) u = ((D * n : ℝ) : ℂ) • ketL2 y) (hn : ‖u‖ ^ 2 = n)
    (huy : u y = 0) :
    (⟪ketL2 y, (∑ X, effectiveTerms I hJ hh T X) (ketL2 y)⟫_ℂ).re =
      -(D * n) + (⟪u, (∑ X, diagonalPair h I T X) u⟫_ℂ).re + D * n ^ 2 -
        (⟪invEnergy h I Finset.univ J hJ hh ((∑ X, diagonalPair h I T X) u),
          (∑ X, diagonalPair h I T X) u⟫_ℂ).re := by
  classical
  have hls := h𝒞.toIsLocalSpace
  have hSm := fluxGenerator_mem h𝒞 hJ hh hT
  have hKm := creatorPair_mem h𝒞 hT
  have hRm : ∀ X, diagonalPair h I T X ∈ 𝒞 X := fun X ↦ Submodule.sub_mem _ (hT X) (hKm X)
  have hAm := secondTerms_mem h𝒞 hJ hh hT
  have hS := fun X ↦ star_fluxGenerator (I := I) (T := T) hJ hh X
  have hKs : ∀ X, IsSelfAdjoint (creatorPair h I T X) := fun X ↦ IsSelfAdjoint.add_star_self _
  have hRs : ∀ X, IsSelfAdjoint (diagonalPair h I T X) := fun X ↦ (hTs X).sub (hKs X)
  have hF := sum_effectiveTerms h𝒞 hJ hh hT
  have hA1 := sum_secondTerms h𝒞 hJ hh hT
  generalize secondTerms I hJ hh T = A at hAm hF hA1
  have hstS : star (∑ X, fluxGenerator I hJ hh T X) = -∑ X, fluxGenerator I hJ hh T X := by
    rw [star_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun X _ ↦ hS X
  have hstS₂ : star (∑ X, fluxGenerator I hJ hh A X) = -∑ X, fluxGenerator I hJ hh A X := by
    rw [star_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun X _ ↦ star_fluxGenerator (I := I) (T := A) hJ hh X
  have hRω := sum_diagonalPair_ketL2 (T := T) hy hTs hTP
  have hS₂ω := sum_fluxGenerator_ketL2 (A := A) hy hJ hh fun X ↦ h𝒞.admissible X _ (hAm X)
  have hK₂ω := sum_creatorPair_ketL2 (A := A) hy fun X ↦ h𝒞.admissible X _ (hAm X)
  have hE0 := invEnergy_ketL2_of_forall (I := I) hy hJ hh
  have hEs : star (invEnergy h I Finset.univ J hJ hh) = invEnergy h I Finset.univ J hJ hh :=
    (isSelfAdjoint_mulOp _ _ _).star_eq
  have hEP : ∀ χ : ConfigL2 𝔼 κ,
      invEnergy h I Finset.univ J hJ hh (patternCut h I Finset.univ χ) = 0 := fun χ ↦ by
    refine lp.ext (funext fun x ↦ ?_)
    rw [invEnergy_apply, patternCut, labelCut_apply]
    split_ifs with hx
    · rw [hx, labelEnergy_zero]; simp
    · simp
  have hKss := (isSelfAdjoint_sum Finset.univ fun X _ ↦ hKs X).star_eq
  have hRss := (isSelfAdjoint_sum Finset.univ fun X _ ↦ hRs X).star_eq
  have hK₂s : star (∑ X, creatorPair h I A X) = ∑ X, creatorPair h I A X :=
    (isSelfAdjoint_sum _ fun X _ ↦ IsSelfAdjoint.add_star_self _).star_eq
  rw [hF]
  rw [hA1] at hS₂ω hK₂ω
  clear hF hA1 hAm hS hKs hRs hSm hKm hRm hls hTs hTP hT
  generalize (∑ X, fluxGenerator I hJ hh T X) = S at *
  generalize (∑ X, creatorPair h I T X) = K at *
  generalize (∑ X, diagonalPair h I T X) = R at *
  generalize (∑ X, fluxGenerator I hJ hh A X) = S₂ at *
  generalize (∑ X, creatorPair h I A X) = K₂ at *
  generalize invEnergy h I Finset.univ J hJ hh = E at *
  rw [second_apply hu hKω hRω hSu hKu] at hS₂ω hK₂ω
  rw [map_sub, map_neg, map_smul, hE0, smul_zero, sub_zero] at hS₂ω
  refine re_inner_effective hstS hKss hRss hstS₂ hK₂s hu hKω hRω hSu hKu hn ?_ hS₂ω ?_
  · rw [← inner_conj_symm, inner_ketL2, huy, map_zero]
  · rw [hK₂ω, inner_star_left, hEs, map_sub, hEP, sub_zero, map_sub, map_smul, hE0, smul_zero,
      sub_zero, map_neg, inner_neg_right, Complex.neg_re]
    conv_rhs => rw [inner_star_left, hEs]

end Vacuum

end PatternGap

end LGT

end
