/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.CornerConstraint
import LGTLean.Net.Crossing.Elimination

/-!
# Many independently constrained gauge values

Each cut corner determines one gauge value if the other three are
fixed. Each vertex has at most one test per index. Selecting by
elimination loses a factor of four times the number of indices.
-/

open Finset ManyBody LGT.GroupElement LGT.SquareTorus

noncomputable section

namespace LGT.QuantumDouble

variable {L : ℕ} {G : Type*} [Group G]
  {D : Finset ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
variable {k l : ZMod L × ZMod L → G} {x : (ZMod L × ZMod L) × Bool → G}

variable {I : Type*} [Fintype I] {S : Finset ((ZMod L × ZMod L) × I)}

/-- Apply the gauge transformation supported on `T`. -/
def signal (T : Finset 𝒱) (t : T → G) : 𝒱 → G :=
  fun v ↦ if h : v ∈ T then t ⟨v, h⟩ else 1

variable (G) in
theorem exists_signals [Fact (1 < L)] (b : 𝒱 × I → Bend)
    (hS : ∀ i ∈ S, ¬ (((b i).links i.1).1 ∈ D ↔ ((b i).links i.1).2 ∈ D)) :
    ∃ T : Finset 𝒱, S.card ≤ 4 * Fintype.card I * T.card ∧
      ∀ (x : ℰ → G) (c : ComplConfig 𝕏 D) (t u : T → G),
        IsFlat (squareTorusPlaquettes L) (hybrid D x c (signal T t)) →
        IsFlat (squareTorusPlaquettes L) (hybrid D x c (signal T u)) → t = u := by
  obtain ⟨T, -, ht, hp⟩ := ManyBody.Crossing.triangular S
    (fun i ↦ block ((b i).base i.1)) (fun _ ↦ block_corner _ _) (fun _ ↦ block_card _)
  refine ⟨T, ht, fun x c t u h1 h2 ↦ ?_⟩
  have he : ∀ v, signal T t v = signal T u v :=
    hp (fun v ↦ signal T t v = signal T u v) (fun v hv ↦ by simp [signal, hv])
      (fun i hi ↦ corner_force (b i) i.1 (hS i hi) h1 h2)
  funext v
  simpa only [signal, dite_eq_left v.property] using he v

end LGT.QuantumDouble

end
