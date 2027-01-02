/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.OddSupport
import LGTLean.Examples.IsingBoundary.Face

/-!
# The gap above the lowest odd state

An estimate for the ordinary boundary amplitudes gives the same
lower bound in both parity sectors. In the odd subspace we measure
the spacing above the lowest odd state. The earlier predicate
`HasOddGap` measures the distance from the even ground state.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)
open Z2 (flipAll)
open FieldResponse (form)

variable {L : ℕ} [NeZero L] {a b m c : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

/-- An odd eigenvector at the bottom of the odd sector of H, with a
gap d to all orthogonal odd states. The matrix in these formulas is −H. -/
def HasGapAboveOdd (L : ℕ) [NeZero L] (a b d : ℝ) : Prop :=
  ∃ (s : ℝ) (q : ((Fin 2 → ZMod L) → Multiplicative (ZMod 2)) → ℝ),
    q ≠ 0 ∧ (∀ U, q (flipAll U) = -q U) ∧ periodicMatrix L a b *ᵥ q = s • q ∧
    ∀ f : ((Fin 2 → ZMod L) → Multiplicative (ZMod 2)) → ℝ, (∀ U, f (flipAll U) = -f U) →
      form (periodicMatrix L a b) f ≤ s * ∑ U, f U ^ 2 ∧
      (q ⬝ᵥ f = 0 → form (periodicMatrix L a b) f ≤ (s - d) * ∑ U, f U ^ 2)

theorem hasGapAboveOdd_of_axis (ha : 0 < a) (hb : 0 < b) (hm : 0 ≤ m)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (hp : ∀ (x : 𝕍) (μ : Fin 2) (j : ZMod L),
       m ≤ boundaryAmplitude ((𝕄).eigenfunction i) (pairCharge x (x + Pi.single μ j))) :
    HasGapAboveOdd L a b (a * (a / (a + 4 * b)) * m ^ 2 / (24 * (L : ℝ) ^ 6)) := by
  obtain ⟨h, g, hj, r, t, he, ht⟩ := exists_joint_eigenvectors (tsrc L 2) (tdst L 2)
    (fun _ ↦ ha.le) (fun _ ↦ hb.le)
  have hh := hj.moment
  have hc := (hh.eq_ground ha hb he hi).2
  simp only [hc] at hp
  have hd := hj.ratios.axis hm hp
  have hpos := hh.pair_pos ha hb.le he
  obtain ⟨q, hq, hq', hq'', hqT⟩ := hj.odd_inverse hpos ht
  refine ⟨_, q, hq, hq'', hqT, fun f hf ↦ ?_⟩
  have hs := hj.odd_support hpos hf
  constructor
  · apply (amplitude_form_iff f _).mp
    rw [sub_add_cancel]
    exact energy_le hj.ratios.1 ha.le ht hs
  intro ho
  have ho' : g ⬝ᵥ amplitude f = 0 := by
    rw [← hq', amplitude_dot, ho, mul_zero]
  apply (amplitude_form_iff f _).mp
  rw [sub_add_eq_add_sub, sub_add_cancel]
  exact hj.ratios.torus_form ha hb.le (hh.nearest ha hb.le he) hj.mass_pos hj.comparison
    ht hd hs ho'

/-- The measured spacing is internal to each parity sector. The only
non-spectral premise is a lower bound for the ordinary free-end
amplitude at axial separations 2r with 4r + 1 ≤ L. -/
theorem both_gaps_of_face (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hc' : c ≤ 1)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (hp : ∀ r : ℕ, 1 ≤ r → 4 * r + 1 ≤ L →
       c / (r : ℝ) ^ 5 ≤ boundaryAmplitude ((𝕄).eigenfunction i)
         (pairCharge 0 (Pi.single 0 ((2 * r : ℕ) : ZMod L)))) :
    let d := a ^ 2 * (c * (a / (a + 4 * b)) ^ 2) ^ 2 / (24 * (a + 4 * b) * (L : ℝ) ^ 16)
    HasEvenGap L a b d ∧ HasGapAboveOdd L a b d := by
  refine ⟨hasEvenGap_of_face ha hb hc hc' hi hp, ?_⟩
  have hl := hasGapAboveOdd_of_axis ha hb (by positivity) hi (axis_of_face ha hb hc hc' hi hp)
  convert hl using 1
  have hL := NeZero.pos L
  field_simp

theorem both_gaps_explicit (L : ℕ) [NeZero L] (ha : 0 < a) (hb : 0 < b) :
    let d := a * (a / (a + 4 * b)) * ((a / (a + 4 * b)) ^ (L / 2)) ^ 2 / (24 * (L : ℝ) ^ 6)
    HasEvenGap L a b d ∧ HasGapAboveOdd L a b d := by
  obtain ⟨i, hi⟩ := Finite.exists_max
    (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenvalues
  exact ⟨hasEvenGap_explicit L ha hb, hasGapAboveOdd_of_axis ha hb (by positivity) hi
    ((ground_moment ha hb hi).2.axial ha hb.le (boundary_eigenvector i))⟩

end LGT.Ising.Boundary
