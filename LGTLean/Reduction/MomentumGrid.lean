/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochGrid

/-!
# The complete momentum grid of a torus

Index the characters by tuples of integers between zero and
the side length minus one. Their phases are the left endpoints
of a partition of the momentum cube.
-/

open Real Set

noncomputable section

namespace LGT

variable {D L : ℕ}

/-- The representative in the half-open cube of periods. -/
def gridMomentum (p : Fin D → Fin L) : Fin D → ℝ :=
  fun i ↦ 2 * π / L * (p i).val

/-- Each grid point gives a translation character, with no repetitions. -/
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

theorem gridCharacterFin_phase [NeZero L] (p : Fin D → Fin L) (i : Fin D) :
    gridCharacterFin p (Pi.single i 1) = Complex.exp (Complex.I * gridMomentum p i) :=
  gridCharacter_phase L _ i

theorem isTorusMomentum_gridMomentum [NeZero L] (p : Fin D → Fin L) :
    IsTorusMomentum L (fun i ↦ gridMomentum p i) :=
  ⟨_, gridCharacterFin_phase p⟩

end LGT
