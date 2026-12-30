/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.UniformMarginal.Rank

/-!
# Exact cost at every Schmidt rank

This is the attainable optimum across the specified cut. It uses the
QICLean maximizer for a Ky Fan partial sum and the explicit spectrum
of the maximally mixed marginal.

The finite tensor product arguments belong in QICLean.
-/

open Matrix Finset
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {D : Finset V} {u v : Config X → ℂ}

local notation "𝓚" => EuclideanSpace ℂ (Config X)

variable {x y : EuclideanSpace ℂ (Config X)}
local notation "m₀" => Fintype.card (RegionConfig X D)

theorem UniformMarginal.attains (h : UniformMarginal X D x.ofLp) (hx : ‖x‖ = 1)
    {k : ℕ} (h1 : 1 ≤ k) (hk : k < m₀) :
    ∃ y : 𝓚, ‖y‖ = 1 ∧ cutRank D y.ofLp ≤ k ∧ ‖⟪x, y⟫_ℂ‖ ^ 2 = (k : ℝ) / m₀ := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cutEquiv X D)
  have hu : star (U x).ofLp ⬝ᵥ (U x).ofLp = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K, U.norm_map, hx]
    simp
  obtain ⟨z, hz, hr, he⟩ := (maximalSchmidtOverlap_eq_kyFanNorm _ hu h1 hk).1
  let y := U.symm (WithLp.toLp 2 z)
  have hy : U y = WithLp.toLp 2 z := U.apply_symm_apply _
  refine ⟨y, ?_, ?_, ?_⟩
  · have hn : ‖U y‖ ^ 2 = 1 := by
      rw [← @inner_self_eq_norm_sq ℂ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,
        hy]
      simpa using congrArg Complex.re hz
    rw [U.norm_map] at hn
    nlinarith [norm_nonneg y]
  · change (schmidtCoeffMatrix (U y).ofLp).rank ≤ k
    rw [hy]
    exact hr
  rw [← U.inner_map_map, hy, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  exact he.trans (h.kyFan hx hk)

theorem UniformMarginal.best (h : UniformMarginal X D x.ofLp) (hx : ‖x‖ = 1)
    {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ m₀) :
    IsGreatest {t : ℝ | ∃ y : 𝓚, ‖y‖ = 1 ∧ cutRank D y.ofLp ≤ k ∧ ‖⟪x, y⟫_ℂ‖ ^ 2 = t}
      ((k : ℝ) / m₀) := by
  have hm : (0 : ℝ) < m₀ := by exact_mod_cast h1.trans hk
  constructor
  · rcases hk.eq_or_lt with rfl | hlt
    · refine ⟨x, hx, (h.rank hx).le, ?_⟩
      rw [inner_self_eq_norm_sq_to_K, hx, div_self hm.ne']
      simp
    exact h.attains hx h1 hlt
  rintro _ ⟨y, hy, hr, rfl⟩
  rw [le_div_iff₀ hm, mul_comm]
  exact (h.rank_bound hx hy).trans (by exact_mod_cast hr)

end ManyBody

end
