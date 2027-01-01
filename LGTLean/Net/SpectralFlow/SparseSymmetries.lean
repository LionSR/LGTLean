/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Transverse
import LGTLean.Net.SpectralFlow.TestSpacing

/-!
# Separation criterion for crossing tests

In every group of k other balls find one at distance at least a
constant times k times the chosen filter index. The commutator bound
then compensates for the cost of moving through all k tests.

This belongs with spectral flow in QICLean once the local net interface settles.
-/

open Finset Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

open Crossing

/-- The cost for testing one ball against a transported contraction. -/
def ballTestCost (s D : ℝ) (m : ℕ) (M : ℝ) (r : ℕ) : ℝ :=
  Real.exp (2 * generatorStrength s D m M) * 2 * volumeBound D m r

/-- Separation factor independent of the index and the total number of tests. -/
def ballStep (s D : ℝ) (m : ℕ) (M : ℝ) (r : ℕ) : ℕ :=
  testSpacing (rateBase s D m M) (ballTestCost s D m M r)

theorem ballStep_pos (s D : ℝ) (m : ℕ) (M : ℝ) (r : ℕ) : 0 < ballStep s D m M r :=
  testSpacing_pos ..

variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {p m : ℕ} {D s M C a α : ℝ} {g : Geometry V D m} {S K : Finset V} {ρ : V → ℕ}
  {W : Finset V → Matrix (Config X) (Config X) ℂ} {A O : Matrix (Config X) (Config X) ℂ}
  {x : ℝ} {o : V} {r k : ℕ}

theorem HasTwoTails.ball_test (h : HasTwoTails X ρ (adaptiveIndex x) s D m M A)
    (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M) (hρ : g.IsDistance ρ)
    (hk : 1 ≤ k) (hx : (adaptiveIndex x : ℝ) * k ≤ x)
    (hsep : r + ballStep s D m M r * (adaptiveIndex x * k) ≤ ρ o)
    (hO : O ∈ supportedOperators X (g.ball o r)) (hn : ‖O‖ ≤ 1) :
    ‖O * A - A * O‖ ≤ (1 / 4 : ℝ) ^ k / 64 := by
  let d := ballStep s D m M r * (adaptiveIndex x * k)
  have hd : ∀ y ∈ g.ball o r, (d : ℝ) ≤ ρ y := by
    intro y hy
    have h1 := g.mem_ball.1 hy
    have h2 := hρ o y
    apply Nat.cast_le.2
    unfold d
    omega
  have hc : 0 ≤ ballTestCost s D m M r := by unfold ballTestCost volumeBound; positivity
  have he := h.test (adaptiveIndex_pos x) hs hM (Nat.cast_nonneg d) hd hO hn
  refine he.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (g.card_ball o r) (by positivity)) (Real.exp_pos _).le).trans ?_)
  unfold d ballStep rate
  push_cast
  exact testSpacing_spec (rateBase_pos hs D m hM) hc hk hx

theorem HasTwoTails.avoids {ι : Type*} [Fintype ι] {f : ι → V} {i : ι}
    (h : HasTwoTails X ρ (adaptiveIndex x) s D m M A)
    (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M) (hρ : g.IsDistance ρ)
    (hx : (adaptiveIndex x : ℝ) * Fintype.card ι ≤ x)
    (hsep : ∀ J : Finset ι, i ∉ J → J.Nonempty → ∃ j ∈ J,
      r + ballStep s D m M r * (adaptiveIndex x * J.card) ≤ ρ (f j)) :
    Avoids X (fun j ↦ g.ball (f j) r) i A := by
  intro J hi hj
  obtain ⟨j, hj', h'⟩ := hsep J hi hj
  have hc : (adaptiveIndex x : ℝ) * J.card ≤ x :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (card_le_univ J)) (by positivity)).trans hx
  exact ⟨j, hj', fun _ hO hn ↦
    h.ball_test hs hD hM hρ (card_pos.2 hj) hc h' hO hn⟩

end ManyBody.SpectralFlow

end
