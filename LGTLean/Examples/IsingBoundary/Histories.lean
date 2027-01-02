/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.EndpointWalk

/-!
# Summing over the two edge differences

A moment h gives the weights h² at the terminal sets. To compare two
terminal sets we use two independent decompositions of h(U)h(V).
In both the edge difference must have boundary U+V. The comparison
is independent of the number of hidden vertices.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

variable {V E X : Type*} [DecidableEq V] [Fintype V] [Fintype E]
local notation "𝕊" => V → ZMod 2

def layer (src dst : E → V) (a : 𝕊) :=
  univ.filter fun D : Finset E ↦ bdry src dst D = a

/-- A decomposition of the products of moments according to edge
differences with the indicated boundary. -/
structure Histories (src dst : E → V) (P : Finset V)
    (w : Finset E → 𝕊 → ℝ) (h : 𝕊 → ℝ) : Prop where
  nonneg : ∀ D u, 0 ≤ w D u
  pos : ∀ u, 0 ≤ h u
  support : ∀ a u, h u * h (u + a) ≠ 0 → Supported P a
  total : ∀ a u, ∑ D ∈ layer src dst a, w D u = h u * h (u + a)
  switch : IsSwitchable src dst P w

def mass (h : 𝕊 → ℝ) : ℝ := ∑ u, h u ^ 2

def spread [PseudoMetricSpace X] (h : 𝕊 → ℝ) (f : 𝕊 → X) : ℝ :=
  ∑ u, ∑ v, h u ^ 2 * h v ^ 2 * cost f u v

def collect (src dst : E → V) (g : Finset E → Finset E → ℝ) : ℝ :=
  ∑ a, ∑ D ∈ layer src dst a, ∑ F ∈ layer src dst a, g D F

variable {src dst : E → V} {P : Finset V} {w : Finset E → (V → ZMod 2) → ℝ}
  {h : (V → ZMod 2) → ℝ}

theorem collect_sum {I : Type*} (s : Finset I) (g : Finset E → Finset E → I → ℝ) :
    collect src dst (fun D F ↦ ∑ i ∈ s, g D F i) =
      ∑ i ∈ s, collect src dst (fun D F ↦ g D F i) := by
  unfold collect
  simp_rw [sum_comm (t := s)]

theorem collect_add (g G : Finset E → Finset E → ℝ) :
    collect src dst (fun D F ↦ g D F + G D F) = collect src dst g + collect src dst G := by
  simp only [collect, sum_add_distrib]

theorem collect_swap (g : Finset E → Finset E → ℝ) :
    collect src dst (fun D F ↦ g F D) = collect src dst g := by
  exact sum_congr rfl fun _ _ ↦ sum_comm

theorem collect_mul (g : Finset E → Finset E → ℝ) (c : ℝ) :
    collect src dst (fun D F ↦ g D F * c) = collect src dst g * c := by
  simp only [collect, sum_mul]

theorem collect_mono {g G : Finset E → Finset E → ℝ}
    (h : ∀ D F, g D F ≤ G D F) : collect src dst g ≤ collect src dst G :=
  sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ sum_le_sum fun _ _ ↦ h _ _

theorem Histories.joint (H : Histories src dst P w h) (a u v : 𝕊) :
    (∑ D ∈ layer src dst a, ∑ F ∈ layer src dst a, w D u * w F v) =
      h u * h (u + a) * (h v * h (v + a)) := by
  simp only [← mul_sum, ← sum_mul, H.total]

theorem Histories.mixed (H : Histories src dst P w h) (u v : 𝕊) :
    collect src dst (fun D F ↦ w D u * w F v) ≤ mass h * (h u * h v) := by
  have ht (x : 𝕊) : ∑ a, h (x + a) ^ 2 = mass h :=
    Equiv.sum_comp (Equiv.addLeft x) (fun u ↦ h u ^ 2)
  have he : ∑ a, h (u + a) * h (v + a) ≤ mass h := by
    have hc := sum_le_sum (s := univ) (fun a _ ↦
      show 2 * (h (u + a) * h (v + a)) ≤ h (u + a) ^ 2 + h (v + a) ^ 2 by
        linarith only [sq_nonneg (h (u + a) - h (v + a))])
    rw [← mul_sum, sum_add_distrib, ht, ht] at hc
    linarith only [hc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right he (mul_nonneg (H.pos _) (H.pos _)))
  unfold collect
  rw [sum_mul]
  exact sum_congr rfl fun a _ ↦ by rw [H.joint]; ring

end LGT.Ising.Boundary
