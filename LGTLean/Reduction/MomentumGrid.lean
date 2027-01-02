/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochGrid

/-!
# The momenta of a torus in the cube `[0, 2π)^D`

The characters of `(ℤ/L)^D` are indexed by the tuples `p` with `0 ≤ p i < L`; the character of `p`
has the value `e^{i k_j}`, `k = 2π p / L`, at the unit vector of the direction `j`. The points
`gridMomentum p = 2π p / L` are the corners of a partition of the cube `[0, 2π]^D` into cubes of
side `2π / L`.

## Main definitions

* `LGT.gridMomentum`, `LGT.gridCharacterFin`.
-/

open Real Set

noncomputable section

namespace LGT

variable {D L : ℕ}

/-- The momentum `2π p / L` in `[0, 2π)^D` of the tuple `p`. -/
def gridMomentum (p : Fin D → Fin L) : Fin D → ℝ :=
  fun i ↦ 2 * π / L * (p i).val

/-- The injective map from the tuples `p` with `0 ≤ p i < L` to the characters of the torus
`(ℤ/L)^D`. -/
def gridCharacterFin [NeZero L] : (Fin D → Fin L) ↪ AddChar (Fin D → ZMod L) ℂ where
  toFun p := gridCharacter L (fun i ↦ (p i).val)
  inj' := by
    intro p q hpq
    funext i
    have hu := DFunLike.congr_fun hpq (Pi.single i 1)
    simp only [gridCharacter_single] at hu
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt (p i).isLt, ZMod.val_natCast_of_lt (q i).isLt]
      using congrArg ZMod.val (ZMod.injective_stdAddChar hu)

/-- The character of `p` has the value `e^{i (gridMomentum p)_j}` at the unit vector of the
direction `j`. -/
theorem gridCharacterFin_phase [NeZero L] (p : Fin D → Fin L) (i : Fin D) :
    gridCharacterFin p (Pi.single i 1) = Complex.exp (Complex.I * gridMomentum p i) :=
  gridCharacter_phase L _ i

/-- The points `gridMomentum p` are momenta of the torus. -/
theorem isTorusMomentum_gridMomentum [NeZero L] (p : Fin D → Fin L) :
    IsTorusMomentum L (fun i ↦ gridMomentum p i) :=
  ⟨_, gridCharacterFin_phase p⟩

end LGT
