/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Chains

/-!
# Horizontal rows and vertical spines

Each row ends at a column tip. Each column of tips is split into
vertical chains by the same one-dimensional partition.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic

noncomputable section

namespace LGT.QuantumDouble.Forest

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

local notation "𝕀" => Fin (chunks L r)

theorem rows (hr : 0 < r) :
    Lines r false (fun (i : 𝕀 × ZMod L) u ↦ (point L r i.1 u, i.2))
      (fun i ↦ steps L r i.1) := by
  constructor
  · exact fun _ ↦ min_le_left ..
  · intro i j u v hu hv he
    obtain ⟨hx, hy⟩ := Prod.mk.inj he
    obtain ⟨hi, he'⟩ := point_inj hr hu hv hx
    exact ⟨Prod.ext hi hy, he'⟩
  · rintro ⟨i, y⟩ j hj
    have hx : ¬ tip r (point L r i (j + 1)) := (tip_point hr hj).not.2 (Nat.succ_ne_zero _)
    have he := horizontal (y := y) |>.2 hx
    simp [reg, dirs, hx, he, next_point hj]
  rintro ⟨⟨x, y⟩, b⟩ he
  obtain ⟨he, rfl⟩ := mem_filter.1 he
  obtain ⟨i, j, hj, hx⟩ := cover_interior hr (horizontal.1 he)
  exact ⟨(i, y), j, hj, by simp [hx, reg, horizontal.1 he]⟩

theorem spines (hr : 0 < r) :
    Lines r true (fun (i : 𝕀 × 𝕀) u ↦ (point L r i.1 0, point L r i.2 u))
      (fun i ↦ steps L r i.2) := by
  constructor
  · exact fun _ ↦ min_le_left ..
  · intro i j u v hu hv he
    obtain ⟨hx, hy⟩ := Prod.mk.inj he
    obtain ⟨hi, he'⟩ := point_inj hr hu hv hy
    exact ⟨Prod.ext (point_inj hr (Nat.zero_le _) (Nat.zero_le _) hx).1 hi, he'⟩
  · rintro ⟨i, j⟩ u hu
    have hx : tip r (point L r i 0) := (tip_point hr (Nat.zero_le _)).2 rfl
    have hy : ¬ tip r (point L r j (u + 1)) := (tip_point hr hu).not.2 (Nat.succ_ne_zero _)
    have he := vertical.2 ⟨hx, hy⟩
    simp [reg, dirs, hx, he, next_point hu]
  rintro ⟨⟨x, y⟩, b⟩ he
  obtain ⟨he, rfl⟩ := mem_filter.1 he
  obtain ⟨hx, hy⟩ := vertical.1 he
  obtain ⟨j, u, hu, hj⟩ := cover_interior hr hy
  have hi : point L r (bucket r x) 0 = x := hx.symm
  exact ⟨(bucket r x, j), u, hu, by simp [hi, hj, reg, hx]⟩

end LGT.QuantumDouble.Forest

end
