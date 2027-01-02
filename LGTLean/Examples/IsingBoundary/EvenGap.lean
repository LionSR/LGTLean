/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Ground

/-!
# The boundary criterion for a quantum even gap

The finite-volume criterion uses the ordinary free-end
amplitude at axial pairs. The L⁻¹⁶ conclusion below is conditional
on a c L⁻⁵ lower bound there. The last theorem supplies an elementary
unconditional bound, exponential in the side length.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {L : ℕ} [NeZero L] {a b m : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

/-- An axial lower bound gives a quantum even gap with only two powers of m.
The nearest-neighbour ratio comes from the ground-state equations. -/
theorem hasEvenGap_of_axis (ha : 0 < a) (hb : 0 < b) (hm : 0 ≤ m)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (hp : ∀ (x : 𝕍) (μ : Fin 2) (j : ZMod L),
       m ≤ boundaryAmplitude ((𝕄).eigenfunction i) (pairCharge x (x + Pi.single μ j))) :
    HasEvenGap L a b (a * (a / (a + 4 * b)) * m ^ 2 / (24 * (L : ℝ) ^ 6)) := by
  intro j hj
  have heq : j = i := by
    by_contra hn
    exact (twistedMatrix_top (fun _ ↦ 1) a hb hi).1 j hn |>.not_ge (hj i)
  subst j
  intro f hf ho
  have hh := (ground_moment ha hb hi).2
  have he := boundary_eigenvector (L := L) (a := a) (b := b) i
  have hm' := hh.bounds.1.axis hm hp
  let v := (𝕄).eigenfunction i
  have ho' : boundaryAmplitude v ⬝ᵥ amplitude f = 0 := by
    have hc : boundaryAmplitude v = (amplitude v 0)⁻¹ • amplitude v :=
      funext fun _ ↦ div_eq_inv_mul _ _
    change v ⬝ᵥ f = 0 at ho
    rw [hc, smul_dotProduct, amplitude_dot, ho, mul_zero, smul_zero]
  apply (amplitude_form_iff f _).mp
  rw [sub_add_eq_add_sub]
  exact hh.torus_form ha hb.le he hm' (hh.support ha hb.le he hf) ho'

/-- A power-law lower bound on all axial pairs gives a polynomial gap. -/
theorem hasEvenGap_of_axis_polynomial (ha : 0 < a) (hb : 0 < b) (hm : 0 ≤ m)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (hp : ∀ (x : 𝕍) (μ : Fin 2) (j : ZMod L),
       m / (L : ℝ) ^ 5 ≤ boundaryAmplitude ((𝕄).eigenfunction i)
         (pairCharge x (x + Pi.single μ j))) :
    HasEvenGap L a b (a ^ 2 * m ^ 2 / (24 * (a + 4 * b) * (L : ℝ) ^ 16)) := by
  have hc := hasEvenGap_of_axis ha hb (by positivity) hi hp
  convert hc using 1
  have hL := NeZero.pos L
  field_simp

/-- A direct lower bound for all positive couplings and ferromagnetic fields.
This bound alone does not distinguish the phases. -/
theorem hasEvenGap_explicit (L : ℕ) [NeZero L] (ha : 0 < a) (hb : 0 < b) :
    HasEvenGap L a b (a * (a / (a + 4 * b)) * ((a / (a + 4 * b)) ^ (L / 2)) ^ 2 /
      (24 * (L : ℝ) ^ 6)) := by
  obtain ⟨i, hi⟩ := Finite.exists_max
    (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenvalues
  exact hasEvenGap_of_axis ha hb (by positivity) hi
    ((ground_moment ha hb hi).2.axial ha hb.le (boundary_eigenvector i))

end LGT.Ising.Boundary
