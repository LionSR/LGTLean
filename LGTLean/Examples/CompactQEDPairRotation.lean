/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StatorPulseSequence
import LGTLean.Realization.SpinDecoupling

/-!
# The pair rotation between the strong- and the weak-coupling state

On a bipartite lattice the hopping matrix `h(θ)` connects even with odd sites. The sublattice sign
`Σ` anticommutes with it, so that its eigenvectors come in pairs `w_±` with eigenvalues `±λ` and
`w_- = Σ w_+`, and `w_± = (w_e ± w_o)/√2` with `w_e`, `w_o` on the even and the odd sites. In the
basis `(w_+, w_-)` of one pair the filled odd sites are the vector `o = (1, -1)/√2`. The variational
ansatz of the source rotates every pair by `R(ξ) = e^{iξ̃}`, `ξ̃ = -(π/4) ξ σ_y`.

This file computes `R(ξ) o = (cos φ, -sin φ)`, `φ = (π/4)(1 - ξ)`:

* `ξ = 0` is the state with filled odd sites, `ξ = 1` the filled mode `w_+` of eigenvalue `+λ`;
* the energy of the pair in `ψ† h ψ` is `λ cos((π/2)(1 - ξ))`, which increases from `0` to `+λ`, so
  that `ξ = 1` is the lowest state of `-t ψ† h ψ` for `t > 0` and the highest one of `ψ† h ψ`;
* the rotation to `w_-`, up to a sign, is the one with `+(π/4) ξ σ_y`;
* with the factor `½` in the exponent, `ξ = 1` reaches neither eigenvector.

**Local fix (factor, eigenvector and direction):** the source prints the exponent `(i/2) ψ† ξ ψ`,
says that the modes `w_-` are filled at the end, and calls the change of `ξ` from zero to one the
way from weak to strong coupling. See `docs/paper-gaps/bec23_pair_rotation.tex`.

Source: Bender, Emonts and Cirac, arXiv:2304.05916: lines 268 and 286 (exponent), 274 and 483
(hopping matrix), 301–316 (pairs), 424–430 and 750–760 (derivative) and 801–826 (the angle).

## Main definitions

* `LGT.PairRotation.oddMode` — the vector `o`.
* `LGT.PairRotation.rotation` — `R(ξ)`.

## Main results

* `LGT.PairRotation.mulVec_sign_mulVec`, `LGT.PairRotation.sum_sign_mul_norm_sq` — the pairs of
  eigenvectors of a bipartite hopping matrix.
* `LGT.PairRotation.rotation_mulVec_oddMode` — **`R(ξ) o`**.
* `LGT.PairRotation.rotation_one_conj` — `½ (1 - σ_x) ↦ ½ (1 + σ_z)`.
* `LGT.PairRotation.pair_energy` — the energy of the pair.
* `LGT.PairRotation.rotation_half_mulVec_not_eigenvector` — the factor `½`.
-/

open Matrix Real SpinCover

noncomputable section

namespace LGT

namespace PairRotation

/-! ### Eigenvectors of a bipartite hopping matrix -/

section Bipartite

variable {V : Type*} [Fintype V] {h : Matrix V V ℂ} {σ : V → ℂ}

/-- **The eigenvalues of a bipartite hopping matrix come in pairs**: if `h` connects only sites of
opposite sublattice sign, the sign `Σ` maps an eigenvector of the eigenvalue `λ` to one of `-λ`.
Source: arXiv:2304.05916, lines 301–309. -/
theorem mulVec_sign_mulVec (hσ : ∀ x y, h x y ≠ 0 → σ y = -σ x) {w : V → ℂ} {lam : ℂ}
    (hw : h *ᵥ w = lam • w) : h *ᵥ (σ * w) = (-lam) • (σ * w) := by
  funext x
  have h1 := congrFun hw x
  simp only [mulVec, dotProduct, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at h1 ⊢
  calc ∑ y, h x y * (σ y * w y) = ∑ y, -σ x * (h x y * w y) := Finset.sum_congr rfl fun y _ ↦ by
        by_cases hxy : h x y = 0
        · simp [hxy]
        · rw [hσ x y hxy]; ring
    _ = -lam * (σ x * w x) := by rw [← Finset.mul_sum, h1]; ring

/-- **The two halves of an eigenvector have the same norm**: for a Hermitian bipartite hopping
matrix and an eigenvector of an eigenvalue `λ ≠ 0`, `Σ_x σ_x |w_x|² = 0`. Hence
`w_± = (w_e ± w_o)/√2` with normalized `w_e`, `w_o`. Source: arXiv:2304.05916, lines 303–309. -/
theorem sum_sign_mul_norm_sq (hh : h.IsHermitian) (hσ : ∀ x y, h x y ≠ 0 → σ y = -σ x)
    {w : V → ℂ} {lam : ℝ} (hlam : lam ≠ 0) (hw : h *ᵥ w = (lam : ℂ) • w) :
    ∑ x, σ x * (star (w x) * w x) = 0 := by
  have h1 : star w ⬝ᵥ (h *ᵥ (σ * w)) = -(lam : ℂ) * ∑ x, σ x * (star (w x) * w x) := by
    rw [mulVec_sign_mulVec hσ hw, dotProduct_smul, smul_eq_mul, dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by simp only [Pi.star_apply, Pi.mul_apply]; ring
  have h2 : star w ⬝ᵥ (h *ᵥ (σ * w)) = (lam : ℂ) * ∑ x, σ x * (star (w x) * w x) := by
    have h3 : star w ᵥ* h = (lam : ℂ) • star w := by
      have := congrArg star hw
      rwa [star_mulVec, hh.eq, star_smul, Complex.star_def, Complex.conj_ofReal] at this
    rw [dotProduct_mulVec, h3, smul_dotProduct, smul_eq_mul, dotProduct]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by simp only [Pi.star_apply, Pi.mul_apply]; ring
  have h4 : (2 * lam : ℂ) * ∑ x, σ x * (star (w x) * w x) = 0 := by linear_combination h1 - h2
  exact (mul_eq_zero.mp h4).resolve_left (by simpa using hlam)

end Bipartite

/-! ### The rotation of one pair -/

/-- The filled odd sites in the basis `(w_+, w_-)` of a pair: `(w_+ - w_-)/√2`.
Source: arXiv:2304.05916, lines 801–805. -/
def oddMode : Fin 2 → ℂ :=
  ![((√2)⁻¹ : ℝ), -((√2)⁻¹ : ℝ)]

/-- **The rotation** `R(ξ) = e^{iξ̃}` with `ξ̃ = -(π/4) ξ σ_y`.
Source: arXiv:2304.05916, line 822. -/
def rotation (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp (Complex.I • (-(π / 4 * x : ℝ) : ℂ) • pauli 1)

theorem rotation_eq (x : ℝ) :
    rotation x = !![(cos (π / 4 * x) : ℂ), -(sin (π / 4 * x) : ℂ);
      (sin (π / 4 * x) : ℂ), (cos (π / 4 * x) : ℂ)] := by
  have h : rotation x = PulseSequence.rot (pauli 1) (π / 4 * x) := by
    rw [rotation, PulseSequence.rot, smul_smul]
    congr 2
    push_cast
    ring
  rw [h, PulseSequence.rot_involution (pauli_mul_self 1)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli, mul_assoc]

theorem cos_sin_sub (x : ℝ) :
    cos (π / 4 * (1 - x)) = (√2)⁻¹ * (cos (π / 4 * x) + sin (π / 4 * x)) ∧
      sin (π / 4 * (1 - x)) = (√2)⁻¹ * (cos (π / 4 * x) - sin (π / 4 * x)) := by
  have h : (√2)⁻¹ = √2 / 2 := by
    rw [inv_eq_one_div, div_eq_div_iff (by positivity) two_ne_zero]
    simp
  rw [mul_sub, mul_one, cos_sub, sin_sub, cos_pi_div_four, sin_pi_div_four, h]
  exact ⟨by ring, by ring⟩

/-- **The rotated pair**: `R(ξ) o = (cos φ, -sin φ)` with `φ = (π/4)(1 - ξ)`, which is the filled
odd sites at `ξ = 0` and the mode `w_+` at `ξ = 1`. -/
theorem rotation_mulVec_oddMode (x : ℝ) :
    rotation x *ᵥ oddMode =
      ![(cos (π / 4 * (1 - x)) : ℂ), -(sin (π / 4 * (1 - x)) : ℂ)] := by
  rw [rotation_eq, (cos_sin_sub x).1, (cos_sin_sub x).2, oddMode]
  funext i
  fin_cases i <;> simp <;> ring

/-- **At `ξ = 1` the mode `w_+` is filled**, not `w_-` as the text of the source says
(arXiv:2304.05916, lines 313–316 and 808–819). -/
theorem rotation_one_mulVec_oddMode : rotation 1 *ᵥ oddMode = ![1, 0] := by
  rw [rotation_mulVec_oddMode]
  simp

/-- At `ξ = 0` the odd sites are filled, the state of strong coupling. -/
theorem rotation_zero : rotation 0 = 1 := by
  rw [rotation_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **The opposite rotation** `e^{+i(π/4)σ_y}` fills the mode `w_-`. -/
theorem rotation_neg_one_mulVec_oddMode : rotation (-1) *ᵥ oddMode = ![0, -1] := by
  rw [rotation_mulVec_oddMode, show π / 4 * (1 - -1) = π / 2 by ring]
  simp

/-- The occupations at the two ends: `½ (1 - σ_x)` is rotated to `½ (1 + σ_z)`, as printed in
arXiv:2304.05916, line 821. -/
theorem rotation_one_conj :
    rotation 1 * ((1 / 2 : ℂ) • (1 - pauli 0)) * (rotation 1)ᴴ = (1 / 2 : ℂ) • (1 + pauli 2) := by
  rw [rotation_eq, mul_one, cos_pi_div_four, sin_pi_div_four]
  have h2 : ((√2 / 2 : ℝ) : ℂ) * ((√2 / 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, mul_self_sqrt zero_le_two]
    norm_num
  have h3 : starRingEnd ℂ ((√2 / 2 : ℝ) : ℂ) = ((√2 / 2 : ℝ) : ℂ) := Complex.conj_ofReal _
  generalize ((√2 / 2 : ℝ) : ℂ) = a at h2 h3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two, h3] <;> grind

/-- **The energy of the pair**: the expectation value of `ψ† h ψ`, with eigenvalues `λ` of `w_+` and
`-λ` of `w_-`, is `λ cos((π/2)(1 - ξ))`. It vanishes at `ξ = 0` and equals `+λ` at `ξ = 1`. -/
theorem pair_energy (lam x : ℝ) :
    star (rotation x *ᵥ oddMode) ⬝ᵥ (((lam : ℂ) • pauli 2) *ᵥ (rotation x *ᵥ oddMode)) =
      (lam * cos (π / 2 * (1 - x)) : ℝ) := by
  rw [rotation_mulVec_oddMode, show π / 2 * (1 - x) = 2 * (π / 4 * (1 - x)) by ring, cos_two_mul']
  generalize cos (π / 4 * (1 - x)) = a
  generalize sin (π / 4 * (1 - x)) = b
  simp [dotProduct, Fin.sum_univ_two, mulVec]
  ring

/-- **With the printed factor `½`** the exponent at `ξ = 1` is that of `R(½)`, and the rotated
vector is an eigenvector of neither eigenvalue: both its components are different from zero.
Source: arXiv:2304.05916, lines 268 and 286. -/
theorem rotation_half_mulVec_not_eigenvector :
    NormedSpace.exp ((Complex.I / 2) • (-(π / 4 : ℝ) : ℂ) • pauli 1) = rotation (1 / 2) ∧
      ∀ i, (rotation (1 / 2) *ᵥ oddMode) i ≠ 0 := by
  constructor
  · rw [rotation, smul_smul, smul_smul]
    congr 2
    push_cast
    ring
  · have h0 : 0 < π / 4 * (1 - 1 / 2) := by positivity
    have h1 : π / 4 * (1 - 1 / 2) < π / 2 := by nlinarith [pi_pos]
    have hc := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
    have hs := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
    rw [rotation_mulVec_oddMode]
    intro i
    fin_cases i
    · exact Complex.ofReal_ne_zero.mpr hc.ne'
    · exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hs.ne')

end PairRotation

end LGT

end
