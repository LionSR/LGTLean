/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.OddSupport
import LGTLean.Examples.IsingBoundary.Face

/-!
# The gap above the lowest odd state

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue. `HasEvenGap L a b d` means that `⟨f, M f⟩ ≤ (Λ − d) ‖f‖²` for every real
function `f` that is even, i.e. invariant under the flip `Z2.flipAll` of all spins, and orthogonal
to an eigenvector for the largest eigenvalue `Λ` of `M`. `HasGapAboveOdd L a b d` means that the
functions that are odd under the flip of all spins have a lowest state `q` of `H` and that
`⟨f, M f⟩ ≤ (s − d) ‖f‖²` for all odd `f` orthogonal to `q`, where `s` is the eigenvalue of `M` at
`q`. This differs from `HasOddGap`, which compares the energies of odd functions with the ground
state energy.

The Fourier transform of a real function `f` of the spins is `amplitude f u = ∑_U chi u U * f U`,
for subsets `u` of `V` (functions `V → ZMod 2`), where `chi u U = ∏_{u x = 1} Z_x(U)`. Under it
multiplication by `Z_x Z_y` becomes translation by the pair `pairCharge x y = δ_x + δ_y`, and `X_x`
becomes multiplication by `(−1)^{u x}`. `boundaryAmplitude f u = amplitude f u / amplitude f 0` is
the transform normalized to `1` at the empty set. If `f` is a ground state this is the correlation
of the spins in `u` at a free end of the imaginary-time evolution, with `f` at the other end.

For `a, b > 0`, if the normalized amplitude of the ground state is at least `m ≥ 0` at all pairs of
sites in a common row or column, then the gap above the lowest odd state is at least
`a (a/(a + 4b)) m² / (24 L⁶)`, the same bound as for the even gap. The lowest odd state is the limit
`g` of correlation functions with an auxiliary spin, and the ratios `g(u + δ_x + δ_y)/g(u)` are
bounded below by the amplitudes of the ground state.

## Main definitions

* `LGT.Ising.Boundary.HasGapAboveOdd`: a gap above the lowest odd state.

## Main results

* `LGT.Ising.Boundary.hasGapAboveOdd_of_axis`: the gap from a lower bound on axial amplitudes.
* `LGT.Ising.Boundary.both_gaps_of_face`: both gaps from the amplitudes at even axial distances.
* `LGT.Ising.Boundary.both_gaps_explicit`: an unconditional bound on both gaps.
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

/-- There is a nonzero function `q`, odd under the flip of all spins, with `M q = s q`, such that
`⟨f, M f⟩ ≤ s ‖f‖²` for all odd functions `f` and `⟨f, M f⟩ ≤ (s − d) ‖f‖²` for the odd functions
`f` orthogonal to `q`. Since `M = −H`, `q` is a lowest odd state of `H`. -/
def HasGapAboveOdd (L : ℕ) [NeZero L] (a b d : ℝ) : Prop :=
  ∃ (s : ℝ) (q : ((Fin 2 → ZMod L) → Multiplicative (ZMod 2)) → ℝ),
    q ≠ 0 ∧ (∀ U, q (flipAll U) = -q U) ∧ periodicMatrix L a b *ᵥ q = s • q ∧
    ∀ f : ((Fin 2 → ZMod L) → Multiplicative (ZMod 2)) → ℝ, (∀ U, f (flipAll U) = -f U) →
      form (periodicMatrix L a b) f ≤ s * ∑ U, f U ^ 2 ∧
      (q ⬝ᵥ f = 0 → form (periodicMatrix L a b) f ≤ (s - d) * ∑ U, f U ^ 2)

/-- Let `a, b > 0` and `m ≥ 0`. If the normalized amplitude of the ground state is at least `m` at
every pair of sites in a common row or column, then the gap above the lowest odd state is at least
`a (a/(a + 4b)) m² / (24 L⁶)`. -/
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

/-- Let `a, b > 0` and `0 ≤ c ≤ 1`. If the normalized amplitude of the ground state at `{0, 2r e₁}`
is at least `c/r⁵` for all `r ≥ 1` with `4r + 1 ≤ L`, then the even gap and the gap above the lowest
odd state are both at least `a² (c (a/(a + 4b))²)² / (24 (a + 4b) L¹⁶)`. -/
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

/-- For all `a, b > 0` and `L ≥ 1`, the even gap and the gap above the lowest odd state are both at
least `a (a/(a + 4b)) (a/(a + 4b))^(2⌊L/2⌋) / (24 L⁶)`. -/
theorem both_gaps_explicit (L : ℕ) [NeZero L] (ha : 0 < a) (hb : 0 < b) :
    let d := a * (a / (a + 4 * b)) * ((a / (a + 4 * b)) ^ (L / 2)) ^ 2 / (24 * (L : ℝ) ^ 6)
    HasEvenGap L a b d ∧ HasGapAboveOdd L a b d := by
  obtain ⟨i, hi⟩ := Finite.exists_max
    (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenvalues
  exact ⟨hasEvenGap_explicit L ha hb, hasGapAboveOdd_of_axis ha hb (by positivity) hi
    ((ground_moment ha hb hi).2.axial ha hb.le (boundary_eigenvector i))⟩

end LGT.Ising.Boundary
