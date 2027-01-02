/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.TorusCorners
import LGTLean.Models.PureGauge.Double.GroundWave
import LGTLean.Models.PureGauge.QuantumDoubleTorus

/-!
# A flatness constraint at a cut corner

Gauge transform the input on the first side of a cut and hold the
other side fixed. If the two links of a corner are separated by the
cut, flatness determines the gauge value at this vertex from the
other three gauge values.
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

/-- Use transformed links on `D` and a fixed string on its complement. -/
def hybrid (D : Finset ℰ) (x : ℰ → G) (c : ComplConfig 𝕏 D) (k : 𝒱 → G) : ℰ → G :=
  (cutEquiv 𝕏 D).symm ((cutEquiv 𝕏 D (gaugeAct (Λ := squareTorus L) k x)).1, c)

/-- The four vertices of one square. -/
def block (v : 𝒱) : Finset 𝒱 :=
  {v, (v.1 + 1, v.2), (v.1, v.2 + 1), (v.1 + 1, v.2 + 1)}

theorem block_card (v : 𝒱) : (block v).card ≤ 4 := by
  unfold block
  exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
    (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))))

theorem block_corner (s : Bend) (v : 𝒱) : v ∈ block (s.base v) := by
  rcases v with ⟨a, b⟩
  cases s <;> simp [block, Bend.base]

variable {c : ComplConfig (fun _ : (ZMod L × ZMod L) × Bool ↦ G) D}

theorem hybrid_apply (e : ℰ) : hybrid D x c k e =
    if e ∈ D then k ((squareTorus L).src e) * x e * (k ((squareTorus L).dst e))⁻¹
    else (cutEquiv 𝕏 D).symm (1, c) e := by
  unfold hybrid
  by_cases he : e ∈ D
  · rw [ite_eq_left he, cutEquiv_symm_apply_mem _ _ he]
    rfl
  rw [ite_eq_right he, cutEquiv_symm_apply_not_mem _ _ he,
    cutEquiv_symm_apply_not_mem _ _ he]

private theorem sided {P Q : Prop} (h : ¬(P ↔ Q)) : (P ∧ ¬Q) ∨ (¬P ∧ Q) := by tauto

/-- The only differing gauge value occurs in one factor in the flatness
relation. The position of that factor can vary with the cut. -/
theorem corner_force [Fact (1 < L)] (s : Bend) (v : 𝒱)
    (hs : ¬ ((s.links v).1 ∈ D ↔ (s.links v).2 ∈ D))
    (hk : IsFlat (squareTorusPlaquettes L) (hybrid D x c k))
    (hl : IsFlat (squareTorusPlaquettes L) (hybrid D x c l))
    (he : ∀ u ∈ block (s.base v), u ≠ v → k u = l u) : k v = l v := by
  have h1 := plaquette_relation (v := s.base v) (hk _)
  have h2 := plaquette_relation (v := s.base v) (hl _)
  rcases v with ⟨a, b⟩
  cases s
  · have hr := he (a + 1, b) (by simp [block, Bend.base]) (by simp)
    have hu := he (a, b + 1) (by simp [block, Bend.base]) (by simp)
    have ht := he (a + 1, b + 1) (by simp [block, Bend.base]) (by simp)
    simp only [Bend.links] at hs
    rcases sided hs with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      simp only [Bend.base, hybrid_apply, hr, hu, ht, h, h', ↓reduceIte]
        at h1 h2
    · exact mul_right_cancel (mul_right_cancel (mul_right_cancel (h1.trans h2.symm)))
    exact mul_right_cancel (mul_right_cancel (mul_right_cancel (h1.symm.trans h2)))
  · have hr := he (a - 1, b) (by simp [block, Bend.base]) (by simp)
    have hu := he (a, b + 1) (by simp [block, Bend.base]) (by simp)
    have ht := he (a - 1, b + 1) (by simp [block, Bend.base]) (by simp)
    simp only [Bend.links] at hs
    rcases sided hs with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      simp only [Bend.base, sub_add_cancel, hybrid_apply, hr, hu, ht,
        h, h', ↓reduceIte] at h1 h2 <;>
      simpa only [mul_left_inj, mul_right_inj, inv_inj] using h1.trans h2.symm
  have hr := he (a + 1, b) (by simp [block, Bend.base]) (by simp)
  have hu := he (a, b - 1) (by simp [block, Bend.base]) (by simp)
  have ht := he (a + 1, b - 1) (by simp [block, Bend.base]) (by simp)
  simp only [Bend.links] at hs
  rcases sided hs with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    simp only [Bend.base, sub_add_cancel, hybrid_apply, hr, hu, ht,
      h, h', ↓reduceIte] at h1 h2 <;>
    simpa only [mul_left_inj, mul_right_inj, inv_inj] using h1.symm.trans h2

end LGT.QuantumDouble

end
