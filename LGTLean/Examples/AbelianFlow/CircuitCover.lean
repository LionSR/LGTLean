/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Geometry
import LGTLean.Net.SpectralFlow.AdaptiveCircuit
import LGTLean.Net.SpectralFlow.ThreeColours

/-!
# Three layers on the original torus links

There are two wires per base point. A step of range r in the comparison theorem
requires blocks of diameter at most 44r, measured in the torus one-norm. The number
of blocks is at most three times the square of floor(L/(16r)). If the entire system
fits in one block, implement the exact transport with a single gate.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {L : ℕ} [NeZero L] {r : ℕ}

/-- Geometry of the circuit gates. All gates are unit cost on nonempty blocks with
the displayed diameter bound. -/
abbrev linkBlocks (L t : ℕ) [NeZero L] := blocks (linkGeometry L) t

/-- Number of block gates for the transformation between zero and nonzero fields. -/
def dressingGates (L r : ℕ) : ℕ := if L ≤ 44 * r then 1 else 3 * (L / (16 * r)) ^ 2

theorem dressingGates_le (L r : ℕ) :
    dressingGates L r ≤ max 1 (3 * (L / (16 * r)) ^ 2) := by
  unfold dressingGates
  split
  exacts [le_max_left .., le_max_right ..]

theorem link_card (L : ℕ) [NeZero L] :
    Fintype.card (TorusLink L L) = 2 * L ^ 2 := by
  simp only [TorusLink, Fintype.card_prod, Fintype.card_bool, ZMod.card]
  ring

/-- A schedule of depth three for the periodic square with both link directions. -/
theorem link_cover (L : ℕ) [NeZero L] (hr : 0 < r) :
    BlockCover (fun x ↦ (linkGeometry L).ball x r) (Small (linkGeometry L) (44 * r)) univ
      3 (3 * gridCount L (8 * r) ^ 2) := by
  let π := fun (x : TorusLink L L) (i : Bool) ↦ if i then x.1.2 else x.1.1
  have hc : Coordinates (linkGeometry L) π (8 * r) r (44 * r) := by
    constructor
    · intro x y i
      cases i <;> simp [π, linkGeometry, torusDist, cycleDist]
    · intro x y h
      have h1 := h false
      have h2 := h true
      simp only [π, Bool.false_eq_true, ↓reduceIte, linkGeometry, torusDist, cycleDist] at h1 h2 ⊢
      omega
  exact hc.three Fintype.card_bool hr

/-- Error per link at comparison radius `r`. -/
def dressingError (s M : ℝ) (r : ℕ) : ℝ :=
  circuitAmplitude 3 s 8 2 M * Real.exp (-(adaptiveRate (rateBase s 8 2 M) * nearLinear r))

/-- Radius sufficient for the prescribed precision on the entire torus. -/
def dressingRadius (s M ε : ℝ) (L : ℕ) : ℕ := circuitRadius 3 s 8 2 M (2 * L ^ 2) ε

theorem dressingRadius_pos (s M ε : ℝ) (L : ℕ) : 1 ≤ dressingRadius s M ε L :=
  circuitRadius_pos ..

theorem dressingRadius_le {s M : ℝ} (hs : 0 < s) (hM : 0 ≤ M) (ε : ℝ) (L : ℕ) :
    let x := max 0 (Real.log ((1 + circuitAmplitude 3 s 8 2 M * (2 * (L : ℝ) ^ 2)) / ε)) /
      adaptiveRate (rateBase s 8 2 M)
    (dressingRadius s M ε L : ℝ) ≤ 1 + 4 * x * logScale x := by
  have h := circuitRadius_le 3 hs 8 2 hM (2 * L ^ 2) ε
  dsimp only at h
  push_cast at h
  exact h

omit [NeZero L] in
theorem dressingRadius_spec {s M ε : ℝ} (hs : 0 < s) (hM : 0 ≤ M)
    (hε : 0 < ε) (hr : dressingRadius s M ε L ≤ r) :
    2 * (L : ℝ) ^ 2 * dressingError s M r ≤ ε := by
  unfold dressingRadius at hr
  have h := circuitRadius_spec hs (by norm_num : (0 : ℝ) ≤ 8) hM hε hr
  push_cast at h
  refine le_trans (le_of_eq ?_) h
  rw [dressingError]
  ring

variable {G : Type} [Fintype G] [DecidableEq G] [Nonempty G] {s M : ℝ}
  {H : ℝ → Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ}
  {F U : Matrix (TorusLink L L → G) (TorusLink L L → G) ℂ}

/-- **Three layers, no ancillary registers and an operator-norm estimate.**
A block of any shape is a single gate if it has sufficiently small diameter. -/
theorem exists_link_circuit (hr : 0 < r)
    (hU : IsTransport (adaptiveIndex r) s H F U) (hs : 0 < s) (hM : 0 ≤ M)
    (hH : ∀ t, (H t).IsHermitian)
    (hT : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasTerms (matrixNet (fun _ : TorusLink L L ↦ G)) (linkGeometry L) M (H t))
    (hF : HasTerms (matrixNet (fun _ : TorusLink L L ↦ G)) (linkGeometry L) M F) :
    ∃ c : QuantumCircuit.UnitaryCircuit (linkBlocks L (44 * r)) (fun _ ↦ G),
      c.depth ≤ 3 ∧ c.gateCount ≤ dressingGates L r ∧
      ‖U - c.op‖ ≤ 2 * (L : ℝ) ^ 2 * dressingError s M r := by
  by_cases hL : L ≤ 44 * r
  · have hsmall : Small (linkGeometry L) (44 * r) univ := by
      intro x _ y _
      change cycleDist _ _ + cycleDist _ _ ≤ _
      have := ZMod.natAbs_valMinAbs_le (x.1.1 - y.1.1)
      have := ZMod.natAbs_valMinAbs_le (x.1.2 - y.1.2)
      unfold cycleDist
      omega
    have hm : U ∈ supportedOperators (fun _ : TorusLink L L ↦ G) univ := by
      rw [supportedOperators_univ]
      trivial
    obtain ⟨c, -, hc, hd, hg⟩ := (hasBlocks _ _).single hsmall univ_nonempty hm hU.1
    refine ⟨c, by omega, by simpa [dressingGates, hL], ?_⟩
    have := circuitAmplitude_nonneg 3 hs (by norm_num : (0 : ℝ) ≤ 8) 2 hM
    rw [hc, sub_self, norm_zero, dressingError]
    positivity
  have hk : 1 ≤ L / (16 * r) := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  obtain ⟨c, hd, hg, he⟩ := hU.block_circuit hs (by norm_num) hM hH hT hF
    (hasBlocks _ _) (link_cover L hr)
  refine ⟨c, hd, ?_, he.trans_eq ?_⟩
  · simpa only [dressingGates, ite_eq_right hL, gridCount, show 2 * (8 * r) = 16 * r by omega,
      max_eq_right hk] using hg
  · rw [link_card, dressingError]
    push_cast
    ring

end LGT.AbelianFields

end
