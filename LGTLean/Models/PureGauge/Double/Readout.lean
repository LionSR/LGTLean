/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.TwoForests
import LGTLean.Models.PureGauge.Double.Filling
import LGTLean.Models.PureGauge.Double.Sewing

/-!
# A reversible decoder acting only on the surviving links

Both schedules depend on the cut alone. The forward direction performs
one dual pass (two multiplications and one inverse per entry), and reads
two products of length `L`. The inverse performs one primal pass with
the same cost per entry, and applies the resulting gauge once per
surviving link. These counts use random access to link and vertex values
and exclude constructing the schedules.
-/

open Finset ManyBody LGT.GroupElement LGT.SquareTorus

namespace LGT.QuantumDouble

variable {L : ℕ} [NeZero L] {G : Type*} [Group G]
  {D : Finset ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝒜" => RegionConfig 𝕏 D
local notation "𝒞" => ComplConfig 𝕏 D
local notation "𝒫" => {x : ℰ → G // FlatAway (-1, -1) x}

/-- Two reusable orders for a simultaneous tree. -/
structure Reader (D : Finset ℰ) where
  cut : TreeCut D
  primal : List (ℰ × Bool)
  dual : List (ℰ × Bool)
  hp : (squareTorus L).Peels D (univ.erase (0, 0)) primal
  hd : (squareDual L).Peels D (univ.erase (-1, -1)) dual

theorem reader_exists (h : TreeCut D) : Nonempty (Reader D) := by
  obtain ⟨p, hp⟩ := h.1.1.spanning_schedule h.card_vertices (0, 0)
  obtain ⟨d, hd⟩ := h.1.2.spanning_schedule h.card_vertices (-1, -1)
  exact ⟨⟨h, p, d, hp, hd⟩⟩

namespace Reader

variable (r : Reader D)

theorem lengths : r.primal.length = L ^ 2 - 1 ∧ r.dual.length = L ^ 2 - 1 :=
  ⟨r.hp.length.trans r.cut.size, r.hd.length.trans r.cut.size⟩

/-- Permute the surviving labels to a copy of the missing labels and
two logical registers. This works even off the ground subspace. -/
def readout : 𝒞 ≃ 𝒜 × G × G :=
  (outsideEquiv r.cut.1.2 r.hd).symm.trans (treeEquiv r.cut.1.1 r.cut.2 r.hp)

theorem readout_apply (c : 𝒞) :
    r.readout c = ((cutEquiv 𝕏 D (fromOutside D r.dual c)).1,
      winding (fromOutside D r.dual c)) := rfl

theorem readout_symm (z : 𝒜 × G × G) :
    r.readout.symm z = (cutEquiv 𝕏 D (sew D r.primal z)).2 := rfl

theorem readout_flat {x : ℰ → G} (hx : FlatAway (-1, -1) x) :
    r.readout (cutEquiv 𝕏 D x).2 = ((cutEquiv 𝕏 D x).1, winding x) := by
  change r.readout (outsideEquiv r.cut.1.2 r.hd ⟨x, hx⟩) = _
  rw [readout, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem diagonal (a : 𝒜) (i : G × G) :
    (cutEquiv 𝕏 D).symm (a, r.readout.symm (a, i)) = sew D r.primal (a, i) := by
  apply (cutEquiv 𝕏 D).injective
  rw [Equiv.apply_symm_apply]
  exact Prod.ext (sew_fst r.hp (a, i)).symm rfl

theorem diagonal_iff (a b : 𝒜) (i : G × G) :
    FlatAway (-1, -1) ((cutEquiv 𝕏 D).symm (a, r.readout.symm (b, i))) ↔ a = b := by
  constructor
  · intro h
    have he := r.readout_flat h
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at he
    exact (Prod.mk.inj he).1.symm
  rintro rfl
  rw [r.diagonal]
  exact sew_flat r.primal (a, i)

end Reader

end LGT.QuantumDouble
