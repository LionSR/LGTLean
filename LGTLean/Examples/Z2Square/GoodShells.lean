/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.OneScale
import LGTLean.Net.CenteredBoxes
import LGTLean.Net.ShellIteration

/-!
# The toric code in two fields: shells that decouple

The classical model of `LGTLean/Examples/Z2Square/ClassicalModel.lean` in a large box with free
links. Around a vertex `x` there are the boxes with the radii `r` and `2r` in space and in units of
time; the cells of the second one that are not in the first one are a shell.

`LGT.Z2.HasGoodShells`: for a small coupling of the second field there is, for every shell, a set of
good configurations of the shell. Given a good one, the inside does not depend on the outside
(Lemma 14 of section 4.5 of `docs/conjectures/z2_phase_diagram.md`), and whatever the outside is,
the shell is not good with a probability of at most `C₀ r² e^{-c₀ r}` (Lemma 15). This is a
definition; that it holds is not proved in this file.
-/

open Finset Filter LGT.Ising LGT.SpinClusters LGT.CubicCells

noncomputable section

namespace LGT.Z2

/-- The couplings with the time step `1/(m + 1)` in a box with free links. -/
def stepFree (κ b J s : ℝ) (m : ℕ) (n : Fin 3 → ℕ) : BoxPlaq n ⊕ BoxLink n → ℝ :=
  freeCoupling n (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b))
    (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s))

/-- The cells of the box around the vertex `x` with the radius `r` in space and `r` units of
time. -/
def around (n : Fin 3 → ℕ) (x : BoxVertex n) (r m : ℕ) : Finset (BoxPlaq n ⊕ BoxLink n) :=
  boxCells n (fun j ↦ x j - scaleRadius r m j) fun j ↦ x j + scaleRadius r m j + 1

/-- The cells in the shell between the radii `r` and `2r`. -/
def shellAround (n : Fin 3 → ℕ) (x : BoxVertex n) (r m : ℕ) : Finset (BoxPlaq n ⊕ BoxLink n) :=
  around n x (2 * r) m \ around n x r m

/-- The box around `x` with the radius `r` does not meet the surface of the large box. -/
def Fits (n : Fin 3 → ℕ) (x : BoxVertex n) (r m : ℕ) : Prop :=
  ∀ j, scaleRadius r m j < x j ∧ (x j : ℕ) + scaleRadius r m j + 1 < n j

open scoped Classical in
/-- **Good shells.** For the time steps `1/(m + 1)` with the finite criterion, all but finitely
many of them, for all couplings `s ≤ s₀` of the second field, all boxes and all shells in them there
is a set of good configurations of the shell, such that

* the probability that a cell inside the shell is open, given all cells that are not inside,
  depends on the configuration of a good shell only;
* given all cells outside, the shell is not good with a probability of at most
  `C₀ r² e^{-c₀ r}`. -/
def HasGoodShells (κ β J : ℝ) (M R : ℕ) : Prop :=
  ∃ C₀ c₀ s₀ : ℝ, 0 < c₀ ∧ 0 < s₀ ∧ ∀ᶠ m : ℕ in atTop, IsGoodStep κ β M R m →
    ∀ s ∈ Set.Icc 0 s₀, ∀ (n : Fin 3 → ℕ) (x : BoxVertex n) (r : ℕ), 0 < r → Fits n x (2 * r) m →
      ∃ good : Set (Finset (BoxPlaq n ⊕ BoxLink n)),
        (∀ i ∈ around n x r m, ∀ η η' : Finset (BoxPlaq n ⊕ BoxLink n),
          η ∩ shellAround n x r m ∈ good → η ∩ shellAround n x r m = η' ∩ shellAround n x r m →
            openProb (boxSet n) (outerValues (around n x r m)
              (couplingProb (stepFree κ (-(2 * β)) J s m n)) η) i =
            openProb (boxSet n) (outerValues (around n x r m)
              (couplingProb (stepFree κ (-(2 * β)) J s m n)) η') i) ∧
        ∀ η : Finset (BoxPlaq n ⊕ BoxLink n),
          SpinClusters.mean (boxSet n) (outerValues (around n x (2 * r) m)
            (couplingProb (stepFree κ (-(2 * β)) J s m n)) η)
              (fun O ↦ if O ∩ shellAround n x r m ∈ good then 0 else 1) ≤
            C₀ * (r : ℝ) ^ 2 * Real.exp (-(c₀ * r))

end LGT.Z2

end
