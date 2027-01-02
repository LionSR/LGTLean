/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.FreeLimit
import LGTLean.Examples.IsingBoundary.SlabMesh
import LGTLean.Examples.IsingBoundary.Symmetry

/-!
# Lower bounds on ground state amplitudes when the finite criterion fails

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue.

The Fourier transform of a real function `f` of the spins is `amplitude f u = ∑_U chi u U * f U`,
for subsets `u` of `V` (functions `V → ZMod 2`), where `chi u U = ∏_{u x = 1} Z_x(U)`. Under it
multiplication by `Z_x Z_y` becomes translation by the pair `pairCharge x y = δ_x + δ_y`, and `X_x`
becomes multiplication by `(−1)^{u x}`. `boundaryAmplitude f u = amplitude f u / amplitude f 0` is
the transform normalized to `1` at the empty set. If `f` is a ground state this is the correlation
of the spins in `u` at a free end of the imaginary-time evolution, with `f` at the other end.

The finite criterion `HasFiniteCriterion a β`, with `b = −2β`, is a condition on the classical Ising
model on a space-time box that approximates the imaginary-time evolution with time step `1/(m+1)`:
for some fixed box sizes and infinitely many `m`, some set of vertices has a point whose
correlations to the boundary of the set, weighted with the parameters of the bonds leaving the set,
add up to at most `1/2`. It implies exponential decay of correlations.

If the criterion fails at `a > 0`, then the normalized amplitude of the ground state at the pair
`{0, 2r e₁}` is at least `1/(65536 (8 (1024 + A))² L¹⁶)`, for `a ≤ A`, `r ≥ 1` and `4r + 1 ≤ L`.
This comes from a lower bound on the correlations on a free temporal face, in the limit of small
time steps. The same bound holds at `a < A` if the criterion fails at every coupling larger than
`a`: one lets the coupling decrease to `a` and uses that the normalized amplitudes lie in a compact
set and that the eigenvector equation is preserved in the limit. So the bound includes the
transition point, whether or not the criterion fails there.

## Main results

* `LGT.Ising.Boundary.face_of_mesh_lower`: from free face correlations to ground state amplitudes.
* `LGT.Ising.Boundary.face_of_failure`: the lower bound if the criterion fails at `a`.
* `LGT.Ising.Boundary.critical_face`: the lower bound if it fails at all larger couplings.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (HasFiniteCriterion pairCharge)

variable {L : ℕ} [NeZero L] {a b β A c : ℝ}

local notation "𝕁" => (Fin 2 → ZMod L) → ZMod 2
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a (-(2 * β))

/-- Let `a > 0` and `b = −2β > 0`. Suppose that for all sufficiently small time steps `1/(m+1)` the
correlation of the spins at `0` and `j₀ e_j`, for one of the two directions `j`, on the free face of
the slab of temporal length `T` is at least `c`. Then the normalized amplitude of the ground state
at the pair `{0, j₀ e₁}` is at least `c`. -/
theorem face_of_mesh_lower (ha : 0 < a) (hβ : β < 0)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    {T : ℕ} [NeZero T] {j₀ : ZMod L}
    (he : ∀ᶠ m : ℕ in atTop, ∃ j : Fin 2, c ≤
      faceResponse L (T * (m + 1)) (stepTime (-(2 * β)) m) (Real.tanh (a / (m + 1))) 0
        (Pi.single j j₀)) :
    c ≤ boundaryAmplitude ((𝕄).eigenfunction i) (pairCharge 0 (Pi.single 0 j₀)) := by
  have hb : 0 < -(2 * β) := by linarith
  by_contra! h
  have hu (j : Fin 2) := free_end_eventually_lt ha hb hi T (Pi.single j j₀)
    (c := c) (by
      have hh := boundary_pair_axis ha hb hi 0 j j₀
      rw [zero_add] at hh
      exact hh.trans_lt h)
  obtain ⟨m, ⟨j, hj⟩, hm⟩ := (he.and (eventually_all.mpr hu)).exists
  exact hj.not_gt (hm j)

/-- Let `0 < a ≤ A` and `b = −2β > 0`, and suppose that `HasFiniteCriterion a β` fails. For `r ≥ 1`
with `4r + 1 ≤ L` the normalized amplitude of the ground state at the pair `{0, 2r e₁}` is at least
`1/(65536 (8 (1024 + A))² L¹⁶)`. -/
theorem face_of_failure (ha : 0 < a) (hβ : β < 0) (hA : a ≤ A)
    (hno : ¬ HasFiniteCriterion a β)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    {r : ℕ} (hr : 1 ≤ r) (hr' : 4 * r + 1 ≤ L) :
    1 / (65536 * (8 * (1024 + A)) ^ 2 * (L : ℝ) ^ 16) ≤
      boundaryAmplitude ((𝕄).eigenfunction i) (pairCharge 0 (Pi.single 0 (2 * r))) := by
  obtain ⟨T, hT, he⟩ := mesh_face ha hβ hA hno hr hr'
  have : NeZero T := ⟨hT.ne'⟩
  exact face_of_mesh_lower ha hβ hi he

/-- For fixed `b`, `c` and a set `u`, the set of the couplings `k` for which `squareAction L k b`
has an eigenvector `h` with `IsMoment h` (a limit of correlation functions of finite ferromagnets)
and `h u ≥ c` is closed. -/
theorem closed_amplitude_lower (b c : ℝ) (u : 𝕁) :
    IsClosed {k : ℝ | ∃ h : 𝕁 → ℝ, IsMoment h ∧ c ≤ h u ∧
      ∃ s : ℝ, squareAction L k b h = s • h} := by
  let X := {h : 𝕁 → ℝ | IsMoment h}
  have : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_moment _)
  let F (z : ℝ × X) := squareAction L z.1 b z.2.val
  have hx : Continuous (fun z : ℝ × X ↦ z.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  have hv (v : 𝕁) : Continuous (fun z : ℝ × X ↦ z.2.val v) :=
    (continuous_apply v).comp hx
  have hf : Continuous F := by
    refine continuous_pi fun v ↦ ?_
    simp only [F, squareAction, momentAction_apply]
    exact (continuous_finsetSum _ (fun j _ ↦ continuous_fst.mul (hv _))).add
      (continuous_const.mul (hv v))
  let Y := {z : ℝ × X | c ≤ z.2.val u ∧ F z = (F z 0) • z.2.val}
  have hy : IsClosed Y := (isClosed_le (continuous_const (y := c)) (hv u)).inter
    (isClosed_eq hf (((continuous_apply 0).comp hf).smul hx))
  have he : {k : ℝ | ∃ h : 𝕁 → ℝ, IsMoment h ∧ c ≤ h u ∧
      ∃ s : ℝ, squareAction L k b h = s • h} = Prod.fst '' Y := by
    ext k
    constructor
    · rintro ⟨h, hh, hu, s, hs⟩
      refine ⟨(k, ⟨h, hh⟩), ⟨hu, ?_⟩, rfl⟩
      change squareAction L k b h = squareAction L k b h 0 • h
      rw [hs, Pi.smul_apply, hh.zero, smul_eq_mul, mul_one]
    · rintro ⟨z, ⟨hu, hz⟩, rfl⟩
      exact ⟨_, z.2.property, hu, _, hz⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hy

/-- Let `0 < a < A` and `b = −2β > 0`, and suppose that the finite criterion fails at every coupling
larger than `a`. For `r ≥ 1` with `4r + 1 ≤ L` the normalized amplitude of the ground state at the
pair `{0, 2r e₁}` is at least `1/(65536 (8 (1024 + A))² L¹⁶)`. -/
theorem critical_face (ha : 0 < a) (hβ : β < 0) (hA : a < A)
    (hno : ∀ y, a < y → ¬ HasFiniteCriterion y β)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    {r : ℕ} (hr : 1 ≤ r) (hr' : 4 * r + 1 ≤ L) :
    1 / (65536 * (8 * (1024 + A)) ^ 2 * (L : ℝ) ^ 16) ≤
      boundaryAmplitude ((𝕄).eigenfunction i) (pairCharge 0 (Pi.single 0 (2 * r))) := by
  let c := 1 / (65536 * (8 * (1024 + A)) ^ 2 * (L : ℝ) ^ 16)
  let u : 𝕁 := pairCharge 0 (Pi.single 0 (2 * r))
  have hb : 0 < -(2 * β) := by linarith
  have hc : a ∈ closure (Set.Ioc a A) := by
    rw [closure_Ioc hA.ne]
    exact ⟨le_rfl, hA.le⟩
  have he : ∃ h : 𝕁 → ℝ, IsMoment h ∧ c ≤ h u ∧
      ∃ s : ℝ, squareAction L a (-(2 * β)) h = s • h := by
    refine closure_minimal ?_ (closed_amplitude_lower (-(2 * β)) c u) hc
    rintro y ⟨hy, hA'⟩
    obtain ⟨j, hj⟩ := Finite.exists_max
      (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) y (-(2 * β))).eigenvalues
    exact ⟨_, (ground_moment (ha.trans hy) hb hj).2,
      face_of_failure (ha.trans hy) hβ hA' (hno y hy) hj hr hr', _, boundary_eigenvector j⟩
  obtain ⟨h, hh, hu, s, hs⟩ := he
  rw [(hh.eq_ground ha hb hs hi).2]
  exact hu

end LGT.Ising.Boundary
