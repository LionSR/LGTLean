/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Support

/-!
# The boundary law of the periodic quantum ground state

The stationary vector h of the moment set is a top eigenvector on all
even functions, by the ground-state transform and the support lemma.
The ordinary Perron eigenvector is even. Fourier inversion and simplicity
now identify the two vectors. Thus no limit of imaginary time evolutions
is needed for passing the finite comparison to this boundary law.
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

theorem amplitude_eigenvector {f : 𝕌 → ℝ} {t : ℝ} (hf : periodicMatrix L a b *ᵥ f = t • f) :
    squareAction L a b (amplitude f) = (t + squareOffset L a b) • amplitude f := by
  rw [amplitude_intertwine, hf, map_smul, add_smul]

theorem amplitude_energy (f : 𝕌 → ℝ) :
    amplitude f ⬝ᵥ squareAction L a b (amplitude f) =
    (Fintype.card ((Fin 2 → ZMod L) → ℤˣ) : ℝ) *
      (form (periodicMatrix L a b) f + squareOffset L a b * (f ⬝ᵥ f)) := by
  rw [amplitude_intertwine, dotProduct_add, dotProduct_smul, smul_eq_mul, amplitude_dot,
    amplitude_dot]
  change _ = _ * (f ⬝ᵥ (periodicMatrix L a b *ᵥ f) + _)
  ring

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

/-- A free-end spin amplitude. The normalization is independent
of both the sign and the Euclidean norm of the ground vector. -/
def boundaryAmplitude (f : 𝕌 → ℝ) (u : 𝕊) : ℝ := amplitude f u / amplitude f 0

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

/-- The normalized boundary amplitudes of the physical ground state
are limits of ordinary terminal moments of finite ferromagnets. -/
theorem ground_moment (ha : 0 < a) (hb : 0 < b)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i) :
    amplitude ((𝕄).eigenfunction i) 0 ≠ 0 ∧
    IsMoment (boundaryAmplitude ((𝕄).eigenfunction i)) := by
  obtain ⟨h, hh, r, he⟩ := exists_moment_eigenvector (tsrc L 2) (tdst L 2)
    (fun _ ↦ ha.le) (fun _ ↦ hb.le)
  obtain ⟨hv, hg⟩ := hh.eq_ground ha hb he hi
  exact ⟨hv, hg ▸ hh⟩

theorem boundary_eigenvector (i : 𝕌) :
    squareAction L a b (boundaryAmplitude ((𝕄).eigenfunction i)) =
      ((𝕄).eigenvalues i + squareOffset L a b) • boundaryAmplitude ((𝕄).eigenfunction i) := by
  let f := (𝕄).eigenfunction i
  have he : boundaryAmplitude f = (amplitude f 0)⁻¹ • amplitude f :=
    funext fun _ ↦ div_eq_inv_mul _ _
  rw [he, map_smul, amplitude_eigenvector ((𝕄).mulVec_eigenfunction i), smul_comm]

end LGT.Ising.Boundary
