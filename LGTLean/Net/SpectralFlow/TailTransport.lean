/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Propagation
import LGTLean.Net.SpectralFlow.Transport

/-!
# A propagation estimate for spectral flow

Uniform control of each infinitesimal generator gives the same control for a limiting
transport. The subdivision disappears from the bound before taking the limit.

This belongs in QICLean when the interface between local nets and filtered evolutions settles.
-/

open Matrix SpectralFilter LGT.PeriodicAverage Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

variable {V n : Type*} [Fintype n] [DecidableEq n]
  {𝔄 : LocalNet ℂ V (Matrix n n ℂ)} {ω : V → ℝ} {C J d s : ℝ} {p : ℕ}
  {H : ℝ → Matrix n n ℂ} {B U O : Matrix n n ℂ}

/-- The uniform propagation property needed along a path. -/
def Propagates (𝔄 : LocalNet ℂ V (Matrix n n ℂ)) (ω : V → ℝ) (J : ℝ)
    (K : ℝ → Matrix n n ℂ) : Prop :=
  ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ {C : ℝ} {O : Matrix n n ℂ}, 0 ≤ C → HasTail 𝔄 ω C O →
    ∀ u, HasTail 𝔄 ω (Real.exp (2 * J * |u|) * C) (flow (K t) u O)

/-- Time-ordered product of exponentials of a generator. -/
def unitaryWalk (Y : ℝ → Matrix n n ℂ) (d : ℝ) : ℕ → Matrix n n ℂ
  | 0 => 1
  | j + 1 => hermitianUnitaryPath (Y (j * d)) d * unitaryWalk Y d j

theorem unitaryWalk_unitary (hY : ∀ t, (Y t).IsHermitian) (d : ℝ) (j : ℕ) :
    unitaryWalk Y d j ∈ unitary (Matrix n n ℂ) := by
  induction j with
  | zero => exact one_mem _
  | succ j ih => exact mul_mem (hermitianUnitaryPath_mem_unitary (hY _) d) ih

theorem walk_eq_unitaryWalk (p : ℕ) (s : ℝ) (H : ℝ → Matrix n n ℂ) (B : Matrix n n ℂ)
    (d : ℝ) (j : ℕ) :
    walk p s H B d j = unitaryWalk (fun t ↦ generator p s (H t) B) d j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [walk, unitaryWalk, ih]

theorem HasTail.unitaryWalk_star (h : HasTail 𝔄 ω C O) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hH : ∀ t, (H t).IsHermitian)
    (hK : Propagates 𝔄 ω J H)
    {j : ℕ} (hj : j * d ≤ 1) :
    HasTail 𝔄 ω (Real.exp (2 * J * (j * d)) * C)
      (star (unitaryWalk H d j) * O * unitaryWalk H d j) := by
  induction j generalizing O C with
  | zero => simpa [unitaryWalk] using h
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hj
    have hj' : j * d < 1 := by
      rcases hd.eq_or_lt with he | hpos
      · simp [← he]
      · linarith
    have h1 := hK (j * d) ⟨by positivity, hj'⟩ hC h (-d)
    rw [abs_neg, abs_of_nonneg hd] at h1
    have h2 := ih h1 (by positivity) hj'.le
    let K := H (j * d)
    have hk : K.IsHermitian := hH _
    have h3 : star (hermitianUnitaryPath K d) * O * hermitianUnitaryPath K d =
        LGT.PeriodicAverage.flow K (-d) O := by
      rw [star_eq_conjTranspose, hermitianUnitaryPath_conjTranspose hk,
        LGT.PeriodicAverage.flow, neg_neg]
      rfl
    rw [unitaryWalk, star_mul, Nat.cast_succ, add_mul, one_mul, mul_add, Real.exp_add, mul_assoc]
    rw [show star (unitaryWalk H d j) * star (hermitianUnitaryPath K d) * O *
        (hermitianUnitaryPath K d * unitaryWalk H d j) =
        star (unitaryWalk H d j) * (star (hermitianUnitaryPath K d) * O *
          hermitianUnitaryPath K d) * unitaryWalk H d j by simp only [mul_assoc]]
    rw [h3]
    exact h2

theorem HasTail.walk (h : HasTail 𝔄 ω C O) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hH : ∀ t, (H t).IsHermitian) (hB : B.IsHermitian)
    (hK : Propagates 𝔄 ω J (fun t ↦ generator p s (H t) B))
    {j : ℕ} (hj : j * d ≤ 1) :
    HasTail 𝔄 ω (Real.exp (2 * J * (j * d)) * C)
      (star (walk p s H B d j) * O * walk p s H B d j) := by
  rw [walk_eq_unitaryWalk]
  exact h.unitaryWalk_star hC hd (fun t ↦ generator_selfAdjoint p s (hH t) hB) hK hj

/-- A full traversal costs a factor of at most `exp(2 J)`, independently of the mesh. -/
theorem IsTransport.hasTail (hU : IsTransport p s H B U) (hH : ∀ t, (H t).IsHermitian)
    (hB : B.IsHermitian) (hK : Propagates 𝔄 ω J (fun t ↦ generator p s (H t) B))
    (hC : 0 ≤ C) (h : HasTail 𝔄 ω C O) :
    HasTail 𝔄 ω (Real.exp (2 * J) * C) (star U * O * U) := by
  obtain ⟨-, φ, hφ, ht⟩ := hU
  intro Z X hX
  have h1 := (ht.star.mul (tendsto_const_nhds (x := O))).mul ht
  have h2 := tendsto_const_nhds (f := atTop (α := ℕ)) (x := X)
  apply le_of_tendsto ((h2.mul h1).sub (h1.mul h2)).norm
  filter_upwards [hφ.eventually (eventually_gt_atTop 0)] with k hk
  have he : (φ k : ℝ) * (1 / ↑(φ k)) = 1 := by
    rw [one_div, mul_inv_cancel₀ (by positivity)]
  have h3 := h.walk hC (by positivity) hH hB hK he.le Z X hX
  rw [he, mul_one] at h3
  exact h3

end ManyBody.SpectralFlow

end
