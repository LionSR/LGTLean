/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GroundStateInvariance

/-!
# A ground state with a gap is an eigenvector of every commuting isometry

Let `Ω` be a ground state with a gap of `H = d + T` on `ℓ²(X)`, with a real function `d`, which may
be unbounded, and a bounded self-adjoint `T` (`LGT.FluxTail.IsGappedGroundState`). Let `U` be an
isometry that commutes with `T` and that has finitely many matrix elements `⟨x|U|y⟩` for every `y`,
all of them between configurations with `d(x) = d(y)`. Then `U Ω = c Ω` with `|c| = 1`
(`LGT.FluxTail.IsGappedGroundState.exists_map_eq_smul_of_commute`). So the expectation value of an
operator `L` with `U L = φ L U`, `φ ≠ 1`, vanishes
(`LGT.FluxTail.inner_apply_eq_zero_of_twisted`).

The file mentions no gauge theory and moves to QICLean with `LGT.FluxTail`.
-/

open ManyBody
open scoped lp InnerProductSpace ComplexConjugate

noncomputable section

namespace LGT

namespace FluxTail

/-- **The selection rule.** If `U Ω = c Ω` for an isometry `U`, and `U L = φ L U` with `φ ≠ 1`, then
`⟨Ω, L Ω⟩ = 0`. -/
theorem inner_apply_eq_zero_of_twisted {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] {U L : 𝓗 →L[ℂ] 𝓗} (hU : ∀ ψ, ‖U ψ‖ = ‖ψ‖) {Ω : 𝓗} {c φ : ℂ}
    (hc : ‖c‖ = 1) (hΩ : U Ω = c • Ω)
    (hφ : φ ≠ 1) (hUL : ∀ ψ, U (L ψ) = φ • L (U ψ)) : ⟪Ω, L Ω⟫_ℂ = 0 := by
  have hin (ψ χ : 𝓗) : ⟪U ψ, U χ⟫_ℂ = ⟪ψ, χ⟫_ℂ :=
    (⟨U.toLinearMap, hU⟩ : 𝓗 →ₗᵢ[ℂ] 𝓗).inner_map_map ψ χ
  have h1 : ⟪Ω, L Ω⟫_ℂ = φ * ⟪Ω, L Ω⟫_ℂ := by
    conv_lhs => rw [← hin, hUL, hΩ, map_smul, inner_smul_left, inner_smul_right, inner_smul_right]
    have h2 : conj c * c = 1 := by rw [Complex.conj_mul', hc]; norm_num
    linear_combination φ * ⟪Ω, L Ω⟫_ℂ * h2
  have h2 : (1 - φ) * ⟪Ω, L Ω⟫_ℂ = 0 := by linear_combination h1
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hφ.symm)

variable {X : Type*} {d : X → ℝ} {T U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ω : ℓ²(X, ℂ)} {E₀ Δ : ℝ}

/-- An operator with matrix elements between configurations of the same `d` commutes with the
bounded functions of `d`. -/
private theorem map_mulOp (hUd : ∀ x y, U (ketL2 y) x ≠ 0 → d x = d y) (g : ℝ → ℝ) {C : ℝ}
    (hg : ∀ x, |g (d x)| ≤ C) (ψ : ℓ²(X, ℂ)) :
    U (mulOp (fun x ↦ g (d x)) C hg ψ) = mulOp (fun x ↦ g (d x)) C hg (U ψ) := by
  suffices h : U ∘L mulOp (fun x ↦ g (d x)) C hg = mulOp (fun x ↦ g (d x)) C hg ∘L U from
    congrArg (fun A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ A ψ) h
  refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
  have h1 : mulOp (fun x ↦ g (d x)) C hg (ketL2 y) = (g (d y) : ℂ) • ketL2 y := by
    classical
    refine lp.ext (funext fun z ↦ ?_)
    rw [mulOp_apply, lp.coeFn_smul, Pi.smul_apply, ketL2_apply, smul_eq_mul]
    split_ifs with h
    · rw [h]
    · rw [mul_zero, mul_zero]
  change U (mulOp (fun x ↦ g (d x)) C hg (ketL2 y)) x =
    mulOp (fun x ↦ g (d x)) C hg (U (ketL2 y)) x
  rw [h1, map_smul, mulOp_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h2 : U (ketL2 y) x = 0
  · rw [h2, mul_zero, mul_zero]
  · rw [hUd x y h2]

/-- **A ground state with a gap is an eigenvector of every commuting isometry.** Let `U` be an
isometry that commutes with `T`, whose matrix elements `⟨x|U|y⟩` vanish unless `d(x) = d(y)`, with
finitely many of them for every `y`. Let `B M` be finite sets that increase to `X`. If `Ω` is a
normalized ground state of `d + T` with a gap `Δ > 0`, then `U Ω = c Ω` with `|c| = 1`. -/
theorem IsGappedGroundState.exists_map_eq_smul_of_commute (h : IsGappedGroundState d T Ω E₀ Δ)
    (hΔ : 0 < Δ) (hT : IsSelfAdjoint T) {B : ℕ → Set X} (hB : ∀ M, (B M).Finite)
    (hmono : Monotone B) (hex : ∀ x, ∃ M, x ∈ B M) (hU : ∀ ψ, ‖U ψ‖ = ‖ψ‖)
    (hUT : ∀ ψ, U (T ψ) = T (U ψ))
    (hUd : ∀ x y, U (ketL2 y) x ≠ 0 → d x = d y)
    (hUf : ∀ y, (Function.support (U (ketL2 y))).Finite) : ∃ c : ℂ, ‖c‖ = 1 ∧ U Ω = c • Ω := by
  classical
  have hin (ψ χ : ℓ²(X, ℂ)) : ⟪U ψ, U χ⟫_ℂ = ⟪ψ, χ⟫_ℂ :=
    (⟨U.toLinearMap, hU⟩ : ℓ²(X, ℂ) →ₗᵢ[ℂ] ℓ²(X, ℂ)).inner_map_map ψ χ
  have hUs (y : ℓ²(X, ℂ)) (hy : (Function.support y).Finite) :
      (Function.support (U y)).Finite := by
    have h1 : y = ∑ x ∈ hy.toFinset, y x • ketL2 x := by
      refine lp.ext (funext fun z ↦ ?_)
      rw [lp.coeFn_sum, Finset.sum_apply]
      simp only [lp.coeFn_smul, Pi.smul_apply, ketL2_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      split_ifs with h2
      · rfl
      · simpa using h2
    refine (Set.Finite.biUnion hy.toFinset.finite_toSet fun x _ ↦ hUf x).subset fun z hz ↦ ?_
    by_contra h2
    simp only [Set.mem_iUnion, not_exists, Function.mem_support, not_not] at h2
    refine hz ?_
    rw [h1, map_sum, lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, h2 x hx, smul_zero]
  refine (isGappedGroundStateOn_top.2 h).exists_map_eq_smul hB hmono hex hT
    (fun _ ↦ Submodule.mem_top) hΔ hU (fun _ _ ↦ Submodule.mem_top) hUs fun y hy ↦ ?_
  -- the function `d` can be cut off at the largest value on the two supports
  obtain ⟨R, hR⟩ := ((hy.union (hUs y hy)).image fun x ↦ |d x|).bddAbove
  set R' := max R 0 with hR'
  set g : ℝ → ℝ := fun t ↦ if |t| ≤ R' then t else 0 with hg
  have hgC (x : X) : |g (d x)| ≤ R' := by
    simp only [hg]
    split_ifs with h1
    · exact h1
    · rw [abs_zero]; exact le_max_right _ _
  have key (z : ℓ²(X, ℂ)) (hz : ∀ x, z x ≠ 0 → |d x| ≤ R') :
      ∑' x, d x * ‖z x‖ ^ 2 = (⟪z, mulOp (fun x ↦ g (d x)) R' hgC z⟫_ℂ).re := by
    rw [lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner _ _)]
    refine tsum_congr fun x ↦ ?_
    rw [mulOp_apply, RCLike.inner_apply]
    by_cases hx : z x = 0
    · simp [hx]
    · have h1 : g (d x) = d x := ite_eq_left (hz x hx)
      rw [h1, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
  have hle (x : X) (hx : x ∈ Function.support y ∪ Function.support (U y)) : |d x| ≤ R' :=
    (hR (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _)
  rw [LocalCutoff.energyForm, LocalCutoff.energyForm, key _ fun x hx ↦ hle x (.inr hx),
    key _ fun x hx ↦ hle x (.inl hx), ← map_mulOp hUd g hgC, hin, ← hUT, hin]

end FluxTail

end LGT
