/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionPairing

/-!
# The virtual electric field of a Gaussian state for a `ℤ_N` gauge theory

Emonts, Bañuls, Cirac and Zohar put two virtual fermions `k_+`, `k_-` on each leg `k ∈ {l, r, u, d}`
of a vertex. The fiducial operator is `A = exp(Σ T_{ij} a†_i b†_j)` with `a = (l_+, r_-, u_-, d_+)`
and `b = (l_-, r_+, u_+, d_-)`, and the bond states pair `l_±` at a vertex with `r_∓` at its left
neighbour.

**Local fix (sign in the virtual electric field):** the source prints
`E_0(k) = s (k_+† k_+ + k_-† k_-)`, `s = ±1` the parity of the vertex, and states that `A` is
invariant under `e^{iα G_0}`, `G_0 = E_0(r) + E_0(u) - E_0(l) - E_0(d)`. For the matrix `T` of the
source this holds only if `z = 0`; it fails for `z ≠ 0`, also for the angle `2π/3` of the group `ℤ₃`
of the source. With `E_0(k) = s (k_+† k_+ - k_-† k_-)` it holds for every matrix `T`. The identity
by which the electric field is moved over a bond is then
`ω e^{iα E_0(x-e₁, r)} = ω e^{iα E_0(x, l)}`, with the sign `+` in place of the printed `-`. See
`docs/paper-gaps/ebcz20_virtual_gauss_signs.tex`.

The operators `e^{iα Σ_c w_c c†c}` are the second quantizations of diagonal matrices of phases. Both
cases are treated at once: the mode `k_-` has the charge `σ s`, where `σ = 1` is the printed and
`σ = -1` the corrected sign. The identity for `ω = |H⟩⟨H|` is stated for the paired state `H`, that
is for the adjoint operators.

Source: arXiv:2008.00882 (`main.tex`), line 311 (the modes), lines 328–337 (`E_0`, `G_0`), lines
343–352 (the fiducial operator and its invariance), lines 368–375 (the gauging operator), lines
382–398 (the bond operators), lines 426–432 (the bond identity), lines 711–715 (the matrix `T`).

## Main definitions

* `LGT.VirtualGaussLaw.phase` — the operator `e^{iα Σ_c w_c c†c}`.
* `LGT.VirtualGaussLaw.chargeA`, `LGT.VirtualGaussLaw.chargeB` — the charges of `G_0`.
* `LGT.VirtualGaussLaw.fiducialMatrix` — the matrix `T`.
* `LGT.VirtualGaussLaw.bondMatrix` — the pairing of the modes on a bond.

## Main results

* `LGT.VirtualGaussLaw.fiducial_printed_iff` — **with the printed `E_0` the fiducial state is
  invariant if and only if `z = 0`.**
* `LGT.VirtualGaussLaw.fiducial_printed_ne` — for `z ≠ 0` it is not invariant for `α = 2π/3`.
* `LGT.VirtualGaussLaw.fiducial_corrected` — **with the corrected `E_0` the fiducial operator is
  invariant for every matrix `T`.**
* `LGT.VirtualGaussLaw.bond_printed`, `LGT.VirtualGaussLaw.bond_printed_sign_ne`,
  `LGT.VirtualGaussLaw.bond_corrected` — the bond identity.
-/

open Complex

noncomputable section

namespace LGT

namespace VirtualGaussLaw

open FermionFock

/-- The operator `e^{iα Σ_c w_c c†c}` for charges `w` and `w'` of two sets of modes. -/
def phase {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q] (w : p → ℝ)
    (w' : q → ℝ) (α : ℝ) : Module.End ℂ (Fock (p ⊕ q)) :=
  secondQ (Matrix.fromBlocks (Matrix.diagonal fun i ↦ exp ((α * w i : ℝ) * I)) 0 0
    (Matrix.diagonal fun j ↦ exp ((α * w' j : ℝ) * I)))

/-! ### The fiducial operator -/

/-- The charges of the modes `a = (l_+, r_-, u_-, d_+)` in
`G_0 = E_0(r) + E_0(u) - E_0(l) - E_0(d)`, for `E_0(k) = s (k_+† k_+ + σ k_-† k_-)`. Source:
arXiv:2008.00882, lines 328–337, with `σ = 1`. -/
def chargeA (s σ : ℝ) : Fin 4 → ℝ := ![-s, σ * s, σ * s, -s]

/-- The charges of the modes `b = (l_-, r_+, u_+, d_-)` in `G_0`. Source: arXiv:2008.00882,
lines 328–337, with `σ = 1`. -/
def chargeB (s σ : ℝ) : Fin 4 → ℝ := ![-(σ * s), s, s, -(σ * s)]

/-- The matrix `T` of the fiducial operator. Source: arXiv:2008.00882, lines 711–715. -/
def fiducialMatrix (y z : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, y, z / √2, z / √2; -y, 0, -(z / √2), z / √2; -(z / √2), z / √2, 0, y;
    -(z / √2), -(z / √2), -y, 0]

/-- **With the printed `E_0` the fiducial state `A |Ω⟩` is invariant under `e^{iα G_0}` for all `α`
if and only if `z = 0`.** Source, refuted: arXiv:2008.00882, lines 343–352. -/
theorem fiducial_printed_iff {s : ℝ} (hs : s ≠ 0) (y z : ℂ) :
    (∀ α, phase (chargeA s 1) (chargeB s 1) α
        (IsNilpotent.exp (pairing (fiducialMatrix y z)) 1) =
      IsNilpotent.exp (pairing (fiducialMatrix y z)) 1) ↔ z = 0 := by
  refine (forall_phase_exp_pairing_eq_self_iff _ _ _).trans ⟨fun h ↦ ?_, ?_⟩
  · by_contra hz
    have := h 0 3 (by simp [fiducialMatrix, hz])
    simp only [chargeA, chargeB, Matrix.cons_val_zero, Matrix.cons_val, one_mul] at this
    exact hs (by linarith)
  · rintro rfl i j h
    fin_cases i <;> fin_cases j <;> simp [fiducialMatrix, chargeA, chargeB] at h ⊢

/-- With the printed `E_0` and `z ≠ 0` the fiducial state is not invariant under `e^{iα G_0}` for
the angle `α = 2π/3` of the group `ℤ₃`, at even and at odd vertices. Source, refuted:
arXiv:2008.00882, lines 343–354. -/
theorem fiducial_printed_ne {s : ℝ} (hs : s = 1 ∨ s = -1) (y : ℂ) {z : ℂ} (hz : z ≠ 0) :
    phase (chargeA s 1) (chargeB s 1) (2 * Real.pi / 3)
        (IsNilpotent.exp (pairing (fiducialMatrix y z)) 1) ≠
      IsNilpotent.exp (pairing (fiducialMatrix y z)) 1 := by
  intro h
  have h1 := (phase_exp_pairing_eq_self_iff _ _ _ _).mp h 0 3 (by simp [fiducialMatrix, hz])
  have h2 := congrArg re h1
  rw [exp_ofReal_mul_I_re, one_re, Real.cos_eq_one_iff] at h2
  obtain ⟨k, hk⟩ := h2
  simp only [chargeA, chargeB, Matrix.cons_val_zero, Matrix.cons_val, one_mul] at hk
  have h3 : (3 * k : ℝ) = -(2 * s) := by
    have : (3 * k + 2 * s : ℝ) * (2 * Real.pi) = 0 := by linear_combination 3 * hk
    linarith [(mul_eq_zero.mp this).resolve_right (by positivity)]
  rcases hs with rfl | rfl
  · have : 3 * k = -2 := by exact_mod_cast (by linarith : (3 * k : ℝ) = -2)
    lia
  · have : 3 * k = 2 := by exact_mod_cast (by linarith : (3 * k : ℝ) = 2)
    lia

/-- **With `E_0(k) = s (k_+† k_+ - k_-† k_-)` the fiducial operator commutes with `e^{iα G_0}`**,
for every matrix `T`. Source, corrected: arXiv:2008.00882, lines 343–352. -/
theorem fiducial_corrected (s α : ℝ) (T : Matrix (Fin 4) (Fin 4) ℂ) :
    phase (chargeA s (-1)) (chargeB s (-1)) α * IsNilpotent.exp (pairing T) =
      IsNilpotent.exp (pairing T) * phase (chargeA s (-1)) (chargeB s (-1)) α := by
  have h := (secondQ_exp_pairing_eq_self_iff _ _ T).mp ((phase_exp_pairing_eq_self_iff
    (chargeA s (-1)) (chargeB s (-1)) T α).mpr fun i j _ ↦ by
      fin_cases i <;> fin_cases j <;> simp [chargeA, chargeB])
  rw [phase, secondQ_mul_exp_pairing, h]

/-! ### The bond state -/

/-- The bond state pairs the modes `(l_+, l_-)` at a vertex with `(r_+, r_-)` at its left neighbour
as `l_+† r_-† + l_-† r_+†`. Source: arXiv:2008.00882, lines 382–398. -/
def bondMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The printed bond identity `ω e^{iα E_0(x-e₁, r)} = ω e^{-iα E_0(x, l)}` holds for the printed
`E_0`: the bond state is invariant under `e^{iα(E_0(x-e₁, r) + E_0(x, l))}`. The signs at the two
vertices are `-s` and `s`. Source: arXiv:2008.00882, lines 426–432. -/
theorem bond_printed (s α : ℝ) :
    phase ![s, s] ![-s, -s] α (IsNilpotent.exp (pairing bondMatrix) 1) =
      IsNilpotent.exp (pairing bondMatrix) 1 :=
  (phase_exp_pairing_eq_self_iff _ _ _ _).mpr fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp

/-- For `E_0(k) = s (k_+† k_+ - k_-† k_-)` the printed bond identity fails: the bond state is not
invariant under `e^{iα(E_0(x-e₁, r) + E_0(x, l))}`. -/
theorem bond_printed_sign_ne {s : ℝ} (hs : s ≠ 0) :
    ¬ ∀ α, phase ![s, -s] ![-s, s] α (IsNilpotent.exp (pairing bondMatrix) 1) =
      IsNilpotent.exp (pairing bondMatrix) 1 := by
  intro h
  have := (forall_phase_exp_pairing_eq_self_iff _ _ _).mp h 0 1 (by simp [bondMatrix])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
  exact hs (by linarith)

/-- **The bond identity `ω e^{iα E_0(x-e₁, r)} = ω e^{iα E_0(x, l)}`** for
`E_0(k) = s (k_+† k_+ - k_-† k_-)`: the bond state is invariant under
`e^{iα(E_0(x-e₁, r) - E_0(x, l))}`. Source, corrected: arXiv:2008.00882, lines 426–432. -/
theorem bond_corrected (s α : ℝ) :
    phase ![-s, s] ![-s, s] α (IsNilpotent.exp (pairing bondMatrix) 1) =
      IsNilpotent.exp (pairing bondMatrix) 1 :=
  (phase_exp_pairing_eq_self_iff _ _ _ _).mpr fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp [bondMatrix] at h ⊢

end VirtualGaussLaw

end LGT

end
