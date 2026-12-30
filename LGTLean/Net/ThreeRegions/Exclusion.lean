/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThreeRegions.Compression

/-!
# Complementary sectors after a common input test

We compare unnormalized vectors to the same upper norm bound. An
approximate eigenvector condition is charged in absolute norm,
without dividing by a small conditional survival probability.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix ManyBody.SpectralFlow ManyBody.Crossing
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.ThreeRegions

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {K S T M N : Finset V}
  {a : Config X} {A A' B C : Matrix (Config X) (Config X) ℂ}
  {z y : EuclideanSpace ℂ (Config X)} {s ε : ℝ}

local notation "𝓧" => Config X
local notation "ℋ" => EuclideanSpace ℂ (Config X)

theorem square_gap {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u ≤ s) (hv' : v ≤ s)
    (hε : 0 ≤ ε) (h : u ≤ v + ε * s) : u ^ 2 ≤ v ^ 2 + 2 * ε * s ^ 2 := by
  have hd := mul_le_mul (sub_le_iff_le_add'.2 h) (add_le_add hu' hv')
    (add_nonneg hu hv) (mul_nonneg hε (hu.trans hu'))
  linarith

theorem apply_le {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ} {b : ℝ}
    (hU : ‖U‖ ≤ b) (x : EuclideanSpace ℂ n) : ‖toEuclideanLin U x‖ ≤ b * ‖x‖ :=
  (l2_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg _))

theorem contract {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : ‖U‖ ≤ 1) (x : EuclideanSpace ℂ n) : ‖toEuclideanLin U x‖ ≤ ‖x‖ :=
  (apply_le hU x).trans_eq (one_mul _)

theorem in_sector (a : 𝓧) (hb : IsStarProjection B)
    (hc : C ∈ supportedOperators X K) (hε : ‖B - C‖ ≤ ε)
    (h : ‖z‖ ≤ s) (ha : ‖z - toEuclideanLin B z‖ ≤ ε * s) :
    ‖toEuclideanLin (pin a K) z‖ ^ 2 ≤ (‖B a a‖ + 4 * ε) * s ^ 2 := by
  let P := pin a K
  let w := toEuclideanLin B z
  have hw := (contract hb.norm_le z).trans h
  have hd : ‖toEuclideanLin P z‖ ≤ ‖toEuclideanLin P w‖ + ε * s := by
    refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add_right ?_ _)
    rw [norm_sub_rev, ← map_sub]
    exact (pin_contraction _ _ _).trans ha
  refine (square_gap (norm_nonneg _) (norm_nonneg _) ((pin_contraction ..).trans h)
    ((pin_contraction ..).trans hw) ((norm_nonneg _).trans hε) hd).trans ?_
  have he : ‖toEuclideanLin P w‖ ^ 2 ≤ (‖B a a‖ + 2 * ε) * s ^ 2 := by
    unfold w
    rw [← toEuclideanLin_mul_apply]
    refine (pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_mulVec _ _) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul (overlap_bound _ hb hc hε) (pow_le_pow_left₀ (norm_nonneg _) h _)
      (sq_nonneg _) ((sq_nonneg _).trans (overlap_bound a hb hc hε))
  linarith only [he]

theorem exclusive (a : 𝓧) (hb : IsStarProjection B)
    (hc : C ∈ supportedOperators X K) (hε : ‖B - C‖ ≤ ε)
    (hz : ‖z‖ ≤ s) (hy : ‖y‖ ≤ s)
    (hf : ‖z - toEuclideanLin B z‖ ≤ ε * s) (hk : ‖toEuclideanLin B y‖ ≤ ε * s) :
    ‖toEuclideanLin (pin a K) z‖ ^ 2 + ‖toEuclideanLin (pin a K) y‖ ^ 2 ≤
      (1 + 8 * ε) * s ^ 2 := by
  have he : ‖1 - B - (1 - C)‖ ≤ ε := by rw [sub_sub_sub_cancel_left, norm_sub_rev]; exact hε
  have hy' : ‖y - toEuclideanLin (1 - B) y‖ ≤ ε * s := by
    rw [map_sub, LinearMap.sub_apply, show toEuclideanLin 1 y = y from
      WithLp.ofLp_injective 2 (one_mulVec _), sub_sub_cancel]
    exact hk
  refine (add_le_add (in_sector a hb hc hε hz hf)
    (in_sector a hb.one_sub (sub_mem (one_mem _) hc) he hy hy')).trans_eq ?_
  rw [← add_mul, ← split_diagonal a hb]
  ring

end ManyBody.ThreeRegions

end
