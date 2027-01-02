/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.TreeSchedule

/-!
# Intervals for a forest on the torus

Split a coordinate into intervals of width at most `r`. Count down
from the upper endpoint, allowing a short last interval and singletons.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement
open ManyBody.SpectralFlow.Regional
open LGT.QuantumDouble.TreeRegisters

noncomputable section

namespace LGT.QuantumDouble.Forest

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

local notation "𝕀" => Fin (chunks L r)

def bucket (r : ℕ) (x : ZMod L) : Fin (chunks L r) := ⟨x.val / r, val_div_lt x r⟩

def steps (L r : ℕ) (i : Fin (chunks L r)) := min (r - 1) (L - 1 - i.val * r)

def point (L r : ℕ) (i : Fin (chunks L r)) (u : ℕ) : ZMod L :=
  ((i.val * r + (steps L r i - u) : ℕ) : ZMod L)

def tip (r : ℕ) (x : ZMod L) : Prop := x = point L r (bucket r x) 0

variable {i j : Fin (chunks L r)} {u v : ℕ}

omit [NeZero L] in
theorem start_le (hr : 0 < r) (i : 𝕀) : i.val * r ≤ L - 1 :=
  (Nat.le_div_iff_mul_le hr).mp (Nat.le_of_lt_succ i.isLt)

theorem val_point (hr : 0 < r) (i : 𝕀) (u : ℕ) :
    (point L r i u).val = i.val * r + (steps L r i - u) := by
  apply ZMod.val_natCast_of_lt
  have := start_le hr i
  have := NeZero.pos L
  unfold steps
  omega

theorem bucket_point (hr : 0 < r) (i : 𝕀) (u : ℕ) :
    bucket r (point L r i u) = i := by
  apply Fin.ext
  change (point L r i u).val / r = _
  rw [val_point hr, Nat.mul_comm i.val r, Nat.mul_add_div hr,
    Nat.div_eq_of_lt (show steps L r i - u < r by unfold steps; omega), add_zero]

theorem point_inj (hr : 0 < r) (hu : u ≤ steps L r i) (hv : v ≤ steps L r j)
    (he : point L r i u = point L r j v) : i = j ∧ u = v := by
  have hh : i = j := by rw [← bucket_point hr i u, he, bucket_point hr]
  subst j
  refine ⟨rfl, ?_⟩
  have := congrArg ZMod.val he
  rw [val_point hr, val_point hr] at this
  omega

theorem tip_point (hr : 0 < r) (hu : u ≤ steps L r i) :
    tip r (point L r i u) ↔ u = 0 := by
  rw [tip, bucket_point hr]
  exact ⟨fun h ↦ (point_inj hr hu (Nat.zero_le _) h).2, fun h ↦ by rw [h]⟩

theorem cover (hr : 0 < r) (x : ZMod L) :
    ∃ i : 𝕀, ∃ u ≤ steps L r i, point L r i u = x := by
  let i := bucket r x
  have h : i.val * r + x.val % r = x.val := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod ..
  have hh : x.val % r ≤ steps L r i := by
    have := Nat.mod_lt x.val hr
    have := x.val_lt
    unfold steps
    omega
  refine ⟨i, steps L r i - x.val % r, Nat.sub_le .., ?_⟩
  rw [point, Nat.sub_sub_self hh, h, ZMod.natCast_zmod_val]

theorem cover_interior {x : ZMod L} (hr : 0 < r) (hx : ¬ tip r x) :
    ∃ i : 𝕀, ∃ u < steps L r i, point L r i (u + 1) = x := by
  obtain ⟨i, _ | u, hu, rfl⟩ := cover hr x
  · exact (hx ((tip_point hr hu).2 rfl)).elim
  exact ⟨i, u, hu, rfl⟩

omit [NeZero L] in
theorem next_point (hu : u < steps L r i) : point L r i (u + 1) + 1 = point L r i u := by
  unfold point
  rw [← Nat.cast_add_one]
  congr 1
  omega

theorem interior {x : ZMod L} (hr : 0 < r) (hx : ¬ tip r x) :
    (x + 1).val = x.val + 1 ∧ (x + 1).val / r = x.val / r := by
  obtain ⟨i, u, hu, rfl⟩ := cover_interior hr hx
  rw [next_point hu]
  refine ⟨?_, congrArg Fin.val ((bucket_point hr i u).trans (bucket_point hr i (u + 1)).symm)⟩
  rw [val_point hr, val_point hr]
  omega

end LGT.QuantumDouble.Forest

end
