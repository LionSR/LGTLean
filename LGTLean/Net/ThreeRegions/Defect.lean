/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ThreeRegions.Ordering

/-!
# The local obstruction after earlier projections

Even when those projections do not preserve the code, their
commutators with the paths suffice to control the defect in all
three operator identities.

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

variable {I : Type*} {D : I → Finset V} {i : I} {R H : Finset I} {ρ : ℝ}

theorem error_eq (A B : Matrix 𝓧 𝓧 ℂ) (z : ℋ) :
    error A B z = ‖toEuclideanLin A (toEuclideanLin B z) -
      toEuclideanLin B (toEuclideanLin A z)‖ := by
  rw [error, map_sub, LinearMap.sub_apply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]

theorem conditioned (p : Paths 𝓧) (hv : p.Valid z)
    (hc : Compatible X p K (2 * ε)) (a : 𝓧) (Q : Matrix 𝓧 𝓧 ℂ)
    (hQ : p.Controls fun U ↦ error Q U z ≤ ε * s)
    (hs : ‖toEuclideanLin Q z‖ ≤ s) :
    ‖toEuclideanLin (pin a K) (toEuclideanLin Q z)‖ ^ 2 ≤
      (2 / 3 + 12 * ε) * s ^ 2 := by
  obtain ⟨M, N, hd, hM, hN⟩ := hc.separation
  obtain ⟨ha, hb, hk, hf⟩ := hQ
  rw [error_eq] at ha
  rw [error_eq, hv.routes, norm_sub_rev] at hb
  rw [error_eq, hv.accepts] at hk
  rw [error_eq, toEuclideanLin_mul_apply, hv.rejects, map_zero, zero_sub, norm_neg,
    toEuclideanLin_mul_apply] at hf
  have h : ε * s ≤ 2 * ε * s := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left ((norm_nonneg _).trans hk) (by norm_num)
  refine (triangle a hd p.left p.right p.measurement hM hN hc.local_check hs (hk.trans h)
    ?_ (hf.trans h)).trans_eq (by ring)
  rw [two_mul, add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hb ha)

theorem additional (p : Paths 𝓧) (hv : p.Valid z)
    (hc : Compatible X p (D i) (2 * ε)) (hr : p.Controls (Remote D a i ε))
    (hε : 0 ≤ ε) (hρ : 1 / 2 ≤ ρ) (hb : 2 / 3 + 12 * ε ≤ ρ ^ 2)
    (hi : i ∉ R) (hp : Passed D a z ρ R) :
    ‖toEuclideanLin (pin a (D i)) (toEuclideanLin (pin a (R.biUnion D)) z)‖ ≤
      ρ ^ (R.card + 1) := by
  have he (U : Matrix 𝓧 𝓧 ℂ) (hh : Remote D a i ε U) := hh.bound hε hρ hi hp
  obtain ⟨h1, h2, h3, h4⟩ := hr
  have hu : 0 ≤ ρ := by linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  have h := conditioned p hv hc a _ ⟨he _ h1, he _ h2, he _ h3, he _ h4⟩ (hp _ Subset.rfl)
  rw [pow_succ' ρ, mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))

end ManyBody.ThreeRegions

end
