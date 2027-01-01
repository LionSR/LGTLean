/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.UniformMarginal.Transition
import QICLean.Channel.Positive.NPositivityChainStrict

/-!
# Sharp fidelity cost of a maximally mixed marginal

Across any cut with this property the normalized squared overlap
of a vector of Schmidt rank `k` is at most `k` divided by the number
of regional configurations.

The finite tensor product arguments belong in QICLean.
-/

open Matrix Finset
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {D : Finset V} {u v : Config X → ℂ}

local notation "𝓚" => EuclideanSpace ℂ (Config X)

variable {x y : EuclideanSpace ℂ (Config X)}
local notation "m₀" => Fintype.card (RegionConfig X D)

private theorem kyFan_scalar {N : Type*} [Fintype N] [DecidableEq N]
    {A : Matrix N N ℂ} (hA : A.IsHermitian)
    (ha : A = ((Fintype.card N : ℂ)⁻¹) • 1) {k : ℕ} (hk : k < Fintype.card N) :
    hA.kyFanNorm k = (k : ℝ) / Fintype.card N := by
  rw [show ((Fintype.card N : ℂ)⁻¹) =
    (((Fintype.card N : ℝ)⁻¹ : ℝ) : ℂ) by simp] at ha
  subst A
  obtain ⟨P, -, -, hP, hPA⟩ := hA.exists_isProj_trace_eq_kyFanNorm k
  rw [min_eq_left (by exact_mod_cast hk.le)] at hP
  rw [← hPA, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, hP, mul_comm, div_eq_mul_inv]

theorem UniformMarginal.kyFan (h : UniformMarginal X D x.ofLp) (hx : ‖x‖ = 1)
    {k : ℕ} (hk : k < m₀) :
    (posSemidef_self_mul_conjTranspose (cutMatrix D x.ofLp)).isHermitian.kyFanNorm k =
      (k : ℝ) / m₀ :=
  kyFan_scalar _ ((regionState_eq_cutMatrix_mul_conjTranspose x D).symm.trans (h.state hx)) hk

theorem UniformMarginal.rank_bound (h : UniformMarginal X D x.ofLp)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : m₀ * ‖⟪x, y⟫_ℂ‖ ^ 2 ≤ cutRank D y.ofLp := by
  by_cases hk : cutRank D y.ofLp < m₀
  · have hb := Matrix.normSq_inner_le_kyFanNorm (cutVector D x) (cutVector D y)
      ((norm_cutVector D y).trans hy) (cutRank D y.ofLp) (by rfl)
    have hi : ⟪cutVector D x, cutVector D y⟫_ℂ = ⟪x, y⟫_ℂ :=
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (cutEquiv X D)).inner_map_map x y
    have hm : (0 : ℝ) < m₀ := by exact_mod_cast (Nat.zero_le _).trans_lt hk
    rw [mul_comm, ← le_div_iff₀ hm, ← hi]
    exact hb.trans_eq (h.kyFan hx hk)
  have he := norm_inner_le_norm (𝕜 := ℂ) x y
  rw [hx, hy, mul_one] at he
  refine le_trans (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (norm_nonneg _) he)) ?_
  exact_mod_cast le_of_not_gt hk

theorem UniformMarginal.rank (h : UniformMarginal X D x.ofLp) (hx : ‖x‖ = 1) :
    cutRank D x.ofLp = m₀ := by
  refine le_antisymm (rank_le_card_height _) ?_
  have hh := h.rank_bound hx hx
  rw [inner_self_eq_norm_sq_to_K, hx] at hh
  simp only [one_pow, RCLike.ofReal_one, norm_one, mul_one] at hh
  exact_mod_cast hh

end ManyBody

end
