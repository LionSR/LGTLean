/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Support

/-!
# The ground state amplitudes are limits of Ising correlations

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
becomes multiplication by `(−1)^{u x}`. `squareAction L a b` is the transform of `M + C`, where `C`
is the constant `squareOffset L a b = 2L²a + L²b`: `(squareAction h) u = a ∑_{⟨x,y⟩} h (u + δ_x +
δ_y) + b (∑_x (−1)^{u x}) h u`. `boundaryAmplitude f u = amplitude f u / amplitude f 0` is the
transform normalized to `1` at the empty set. If `f` is a ground state this is the correlation of
the spins in `u` at a free end of the imaginary-time evolution, with `f` at the other end.

For a finite set `J`, `IsMoment h` says that `h : (J → ZMod 2) → ℝ` is a limit of functions
`u ↦ ⟨∏_{u x = 1} σ_x⟩` given by the spins at `J` in finite zero-field ferromagnetic Ising models
whose vertex sets contain `J`.

For `a, b > 0` the normalized amplitudes of a ground state satisfy `IsMoment`, so they are limits of
correlation functions of finite ferromagnetic Ising models. For the proof, `squareAction L a b` has
an eigenvector `h` with `IsMoment h`. By the ground state transform its eigenvalue is the largest
one on the transforms of even functions. The ground state is even and unique, so its normalized
transform is `h`. No limit of large imaginary time is taken.

## Main definitions

* `LGT.Ising.Boundary.boundaryAmplitude`: the amplitudes normalized to `1` at the empty set.

## Main results

* `LGT.Ising.Boundary.IsMoment.eq_ground`: an eigenvector with `IsMoment` is the transform of the
  ground state.
* `LGT.Ising.Boundary.ground_moment`: the normalized amplitudes of a ground state satisfy
  `IsMoment`.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)
open Z2 (flipAll)
open FieldResponse (form)

variable {L : ℕ} [NeZero L]
  {h : ((Fin 2 → ZMod L) → ZMod 2) → ℝ} {a b r : ℝ}

local notation "𝕊" => (Fin 2 → ZMod L) → ZMod 2
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

/-- Let `h ≥ 0` satisfy `squareAction L a b h = r h` with `a ≥ 0`. If the transform `g` of `f`
vanishes where `h` does, then `⟨g, squareAction L a b g⟩ ≤ r ⟨g, g⟩`. -/
theorem energy_le (hp : ∀ u, 0 ≤ h u) (ha : 0 ≤ a)
    (he : squareAction L a b h = r • h) {f : 𝕌 → ℝ} (hs : ∀ u, h u = 0 → amplitude f u = 0) :
    amplitude f ⬝ᵥ squareAction L a b (amplitude f) ≤ r * (amplitude f ⬝ᵥ amplitude f) := by
  let g (u : 𝕊) := amplitude f u / h u
  have hg (u) : amplitude f u = h u * g u := by
    by_cases hz : h u = 0
    · rw [hs u hz, hz, zero_mul]
    exact (mul_div_cancel₀ _ hz).symm
  have hc := moment_dirichlet he hg
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (hc.symm ▸ (sum_nonneg fun _ _ ↦ mul_nonneg ha
      (sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (hp _) (hp _)) (sq_nonneg _)))) two_pos)

/-- If `M f = t f`, then the transform of `f` is an eigenvector of `squareAction L a b` with the
eigenvalue `t + squareOffset L a b`. -/
theorem amplitude_eigenvector {f : 𝕌 → ℝ} {t : ℝ} (hf : periodicMatrix L a b *ᵥ f = t • f) :
    squareAction L a b (amplitude f) = (t + squareOffset L a b) • amplitude f := by
  rw [amplitude_intertwine, hf, map_smul, add_smul]

/-- The quadratic form of `squareAction L a b` at the transform of `f` is `2^(L²)` times the
quadratic form of `M + squareOffset L a b` at `f`. -/
theorem amplitude_energy (f : 𝕌 → ℝ) :
    amplitude f ⬝ᵥ squareAction L a b (amplitude f) =
    (Fintype.card ((Fin 2 → ZMod L) → ℤˣ) : ℝ) *
      (form (periodicMatrix L a b) f + squareOffset L a b * (f ⬝ᵥ f)) := by
  rw [amplitude_intertwine, dotProduct_add, dotProduct_smul, smul_eq_mul, amplitude_dot,
    amplitude_dot]
  change _ = _ * (f ⬝ᵥ (periodicMatrix L a b *ᵥ f) + _)
  ring

/-- A bound `s + squareOffset L a b` on the Rayleigh quotient of `squareAction L a b` at the
transform of `f` is equivalent to the bound `s` on the Rayleigh quotient of `M` at `f`. -/
theorem amplitude_form_iff (f : 𝕌 → ℝ) (s : ℝ) :
    amplitude f ⬝ᵥ squareAction L a b (amplitude f) ≤
      (s + squareOffset L a b) * (amplitude f ⬝ᵥ amplitude f) ↔
    form (periodicMatrix L a b) f ≤ s * ∑ U, f U ^ 2 := by
  have hp : (0 : ℝ) < Fintype.card ((Fin 2 → ZMod L) → ℤˣ) := by positivity
  rw [amplitude_energy, amplitude_dot, mul_left_comm (s + _), mul_le_mul_iff_right₀ hp, add_mul,
    add_le_add_iff_right]
  simp only [dotProduct, pow_two]

private theorem is_top (hh : IsMoment h) (ha : 0 < a) (hb : 0 < b)
    (he : squareAction L a b h = r • h) {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i) :
    (𝕄).eigenvalues i + squareOffset L a b ≤ r := by
  have hf := (twistedMatrix_top (fun _ ↦ 1) a hb hi).2
  have hc := energy_le hh.nonneg ha.le he (hh.support ha hb.le he hf)
  rw [amplitude_eigenvector ((𝕄).mulVec_eigenfunction i), dotProduct_smul, smul_eq_mul,
    amplitude_dot] at hc
  have hu : (𝕄).eigenfunction i ⬝ᵥ (𝕄).eigenfunction i = 1 := by
    simpa only [dotProduct, ite_true] using (𝕄).sum_eigenfunction_mul i i
  rw [hu, mul_one] at hc
  exact le_of_mul_le_mul_right hc (by positivity)

/-- The transform of `f` divided by its value at the empty set, `amplitude f u / amplitude f 0`. It
does not change when `f` is multiplied by a nonzero number. -/
def boundaryAmplitude (f : 𝕌 → ℝ) (u : 𝕊) : ℝ := amplitude f u / amplitude f 0

/-- Let `a, b > 0` and let `h` be a limit of correlation functions of finite ferromagnets with
`squareAction L a b h = r h`. Then for every eigenvector of `M` for its largest eigenvalue, the
amplitude at the empty set is nonzero and the normalized amplitudes are `h`. -/
theorem IsMoment.eq_ground (hh : IsMoment h) (ha : 0 < a) (hb : 0 < b)
    (he : squareAction L a b h = r • h)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i) :
    amplitude ((𝕄).eigenfunction i) 0 ≠ 0 ∧ boundaryAmplitude ((𝕄).eigenfunction i) = h := by
  obtain ⟨f, rfl⟩ := amplitude_surjective h
  have ht := is_top hh ha hb he hi
  have hc : (𝕄).eigenvalues i * ∑ U, f U ^ 2 ≤ form (periodicMatrix L a b) f := by
    have hu := mul_le_mul_of_nonneg_right ht
      (show 0 ≤ amplitude f ⬝ᵥ amplitude f from sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    change squareAction L a b (amplitude f) = r • amplitude f at he
    rw [← smul_eq_mul r, ← dotProduct_smul, ← he, amplitude_energy, amplitude_dot] at hu
    rw [mul_left_comm, mul_le_mul_iff_right₀ (by positivity), add_mul, add_le_add_iff_right] at hu
    simpa only [dotProduct, pow_two] using hu
  let c := (𝕄).realCoefficient f i
  have hf : f = c • (𝕄).eigenfunction i :=
    funext ((𝕄).eq_of_le_energy (twistedMatrix_top (fun _ ↦ 1) a hb hi).1 hc)
  let v := amplitude ((𝕄).eigenfunction i)
  have heq : amplitude f = c • v := by rw [hf, map_smul]
  have hc' : c * v 0 = 1 := by
    change (c • v) 0 = 1
    rw [← heq, hh.zero]
  have hv : v 0 ≠ 0 := right_ne_zero_of_mul_eq_one hc'
  have hg : boundaryAmplitude ((𝕄).eigenfunction i) = amplitude f := by
    rw [heq]
    funext u
    change v u / v 0 = c * v u
    rw [div_eq_iff hv, mul_right_comm, hc', one_mul]
  exact ⟨hv, hg⟩

/-- **Ground state amplitudes.** For `a, b > 0`, the normalized amplitudes of a ground state are
defined, i.e. the amplitude at the empty set is nonzero, and they are limits of correlation
functions of finite ferromagnetic Ising models. -/
theorem ground_moment (ha : 0 < a) (hb : 0 < b)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i) :
    amplitude ((𝕄).eigenfunction i) 0 ≠ 0 ∧
    IsMoment (boundaryAmplitude ((𝕄).eigenfunction i)) := by
  obtain ⟨h, hh, r, he⟩ := exists_moment_eigenvector (tsrc L 2) (tdst L 2)
    (fun _ ↦ ha.le) (fun _ ↦ hb.le)
  obtain ⟨hv, hg⟩ := hh.eq_ground ha hb he hi
  exact ⟨hv, hg ▸ hh⟩

/-- The normalized amplitudes of every vector of the eigenbasis of `M`, with eigenvalue `E`, satisfy
the eigenvector equation of `squareAction L a b` with the eigenvalue `E + squareOffset L a b`. -/
theorem boundary_eigenvector (i : 𝕌) :
    squareAction L a b (boundaryAmplitude ((𝕄).eigenfunction i)) =
      ((𝕄).eigenvalues i + squareOffset L a b) • boundaryAmplitude ((𝕄).eigenfunction i) := by
  let f := (𝕄).eigenfunction i
  have he : boundaryAmplitude f = (amplitude f 0)⁻¹ • amplitude f :=
    funext fun _ ↦ div_eq_inv_mul _ _
  rw [he, map_smul, amplitude_eigenvector ((𝕄).mulVec_eigenfunction i), smul_comm]

end LGT.Ising.Boundary
