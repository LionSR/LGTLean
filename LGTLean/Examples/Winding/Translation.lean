/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Winding.Ising
import LGTLean.Gauge.Lattices.SquareTorusWindings

/-!
# Translations of spins on a torus with antiperiodic boundary conditions

Consider Ising spins on the torus `(ℤ/L)²`, and let the bonds that cross the seam in the direction
`μ` have the sign `s_μ ∈ {±1}` (`LGT.torusSign s`). For `s_μ = -1` the boundary condition in this
direction is antiperiodic. The translation that leaves the Hamiltonian invariant is then

`(signedTranslation L μ x)_p = ± x_{p + e_μ}`,

with the sign `-` exactly if the step from `p` to `p + e_μ` crosses the seam. Its `L`-th power is
the flip of all spins, for odd and for even `L`, and its `2L`-th power is the identity. We prove
that it preserves the potential and the matrix `twistedMatrix (torusSign s) a b` of minus the
transverse-field Ising Hamiltonian, whatever the sign in the other direction, and that it fixes
the ground state.

## Main definitions

* `LGT.Ising.signedTranslation`: the translation with a sign at the seam.

## Main results

* `LGT.Ising.signedTranslation_period`: the `L`-th power is the global flip.
* `LGT.Ising.twistedMatrix_signedTranslation`: invariance of the Hamiltonian.
* `LGT.Ising.twistedEigenstate_signedTranslation`: invariance of the ground state.
-/

open LGT.GroupElement (sgn)
open Matrix Finset

noncomputable section

namespace LGT.Ising

open GroupElement Z2

local notation "ℤ₂" => Multiplicative (ZMod 2)
variable {L : ℕ} [NeZero L]

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝒮" => (Fin 2 → ZMod L) → ℤ₂

private def gate (t : ZMod L) : ℤ₂ :=
  if t + 1 = 0 then Multiplicative.ofAdd 1 else 1

/-- The translation by one lattice spacing in the direction `μ`, composed with the flip of the
spins for which the step crosses the seam. -/
def signedTranslation (L : ℕ) [NeZero L] (μ : Fin 2) :
    Equiv.Perm ((Fin 2 → ZMod L) → ℤ₂) where
  toFun x p := gate (p μ) * x (p + Pi.single μ 1)
  invFun x p := (gate (p μ - 1))⁻¹ * x (p - Pi.single μ 1)
  left_inv x := by funext p; simp
  right_inv x := by funext p; simp

variable (μ : Fin 2)

private theorem translation_apply (x : 𝒮) (p : 𝕍) :
    signedTranslation L μ x p = gate (p μ) * x (p + Pi.single μ 1) := rfl

private theorem iterate_apply (x : 𝒮) (p : 𝕍) (n : ℕ) :
    (signedTranslation L μ)^[n] x p =
      (∏ k ∈ range n, gate (p μ + (k : ZMod L))) * x (p + Pi.single μ (n : ZMod L)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, translation_apply, Pi.add_apply, Pi.single_eq_same,
      prod_range_succ, Nat.cast_succ, Pi.single_add, ← add_assoc, mul_assoc]

/-- The `L`-th power of the signed translation flips all spins. -/
theorem signedTranslation_period (x : 𝒮) :
    (signedTranslation L μ)^[L] x = flipAll x := by
  funext p
  have h : ∏ k ∈ range L, gate (p μ + (k : ZMod L)) = Multiplicative.ofAdd 1 := by
    have hg : ∏ t : ZMod L, gate t = Multiplicative.ofAdd 1 := by
      simp only [gate, add_eq_zero_iff_eq_neg, prod_ite_eq', mem_univ, ite_true]
    have h' := prod_range_natCast_add (n := L) gate (p μ).val
    simpa [hg] using h'
  rw [iterate_apply, h, ZMod.natCast_self, Pi.single_zero, add_zero]
  rfl

/-- The `2L`-th power of the signed translation is the identity. -/
theorem signedTranslation_double_period (x : 𝒮) :
    (signedTranslation L μ)^[2 * L] x = x := by
  rw [two_mul, Function.iterate_add_apply, signedTranslation_period, signedTranslation_period,
    flipAll_flipAll]

/-- The signed translation commutes with the global flip. -/
theorem signedTranslation_even (x : 𝒮) (n : ℕ) :
    (signedTranslation L μ)^[n] (flipAll x) = flipAll ((signedTranslation L μ)^[n] x) := by
  rw [← signedTranslation_period μ, ← signedTranslation_period μ,
    ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]

/-- For a site `p` with `p_μ = 0` and `n < L`, the value at `p` of the `n`-th translate of `x` is
`x_{p + n e_μ}`, without a sign. -/
theorem signedTranslation_axis (x : 𝒮) (p : 𝕍) (hp : p μ = 0) {n : ℕ} (hn : n < L) :
    (signedTranslation L μ)^[n] x p = x (p + Pi.single μ (n : ZMod L)) := by
  rw [iterate_apply, hp]
  have h (k : ℕ) (hk : k ∈ range n) : gate (0 + (k : ZMod L)) = 1 := by
    have h' : (k : ZMod L) + 1 ≠ 0 := by
      rw [← Nat.cast_succ, ← Nat.cast_zero (R := ZMod L), Ne, ZMod.natCast_eq_natCast_iff',
        Nat.mod_eq_of_lt (show k + 1 < L from lt_of_le_of_lt (mem_range.mp hk) hn)]
      simp
    rw [zero_add, gate, ite_eq_right h']
  rw [prod_eq_one h, one_mul]

/-- The translation carries the flip of the spin at `p + n e_μ` to the flip of the spin at `p`. -/
theorem signedTranslation_flip (x : 𝒮) (p : 𝕍) (n : ℕ) :
    (signedTranslation L μ)^[n] (flipSpin (p + Pi.single μ (n : ZMod L)) x) =
      flipSpin p ((signedTranslation L μ)^[n] x) := by
  funext q
  rw [iterate_apply, flipSpin, flipSpin]
  by_cases h : q = p
  · subst q
    rw [Function.update_self, Function.update_self, iterate_apply, mul_left_comm]
  rw [Function.update_of_ne (show q + Pi.single μ (n : ZMod L) ≠ p + Pi.single μ (n : ZMod L)
      from fun h' ↦ h (add_right_cancel h')), Function.update_of_ne h, iterate_apply]


variable {s : Fin 2 → ℤˣ}

private theorem sign_translate (hs : s μ = -1) (x : 𝒮) (p : 𝕍) :
    sgn (signedTranslation L μ x p) =
      sgnR (torusSign s (p, μ)) * sgn (x (p + Pi.single μ 1)) := by
  rw [translation_apply]
  by_cases h : p μ + 1 = 0
  · rw [gate, ite_eq_left h, signR_ofAdd_mul]
    simp [torusSign, hs, h, sgnR]
  simp [gate, h, torusSign, sgnR]

private theorem shifted_bond (hs : s μ = -1) (x : 𝒮) (p : 𝕍) (ν : Fin 2) :
    sgnR (torusSign s (p, ν)) * (sgn (signedTranslation L μ x p) *
      sgn (signedTranslation L μ x (p + Pi.single ν 1))) =
    sgnR (torusSign s (p + Pi.single μ 1, ν)) * (sgn (x (p + Pi.single μ 1)) *
      sgn (x (p + Pi.single μ 1 + Pi.single ν 1))) := by
  rw [sign_translate μ hs, sign_translate μ hs, add_right_comm p (Pi.single ν 1)]
  by_cases h : ν = μ
  · subst ν
    rcases sgnR_eq (torusSign s (p, μ)) with h | h <;> rw [h] <;> ring
  have h₁ : torusSign s (p + Pi.single μ 1, ν) = torusSign s (p, ν) := by
    simp [torusSign, Pi.single_eq_of_ne h]
  have h₂ : torusSign s (p + Pi.single ν 1, μ) = torusSign s (p, μ) := by
    simp [torusSign, Pi.single_eq_of_ne (Ne.symm h)]
  rw [h₁, h₂]
  rcases sgnR_eq (torusSign s (p, μ)) with h' | h' <;> rw [h'] <;> ring

/-- If `s_μ = -1`, the Ising potential with the bond signs of the seams is invariant under the
signed translation in the direction `μ`. -/
theorem isingPotential_signedTranslation (hs : s μ = -1) (a : ℝ) (x : 𝒮) :
    isingPotential (torusSign s) a (signedTranslation L μ x) =
      isingPotential (torusSign s) a x := by
  rw [isingPotential, isingPotential]
  congr 2
  refine Fintype.sum_equiv
    ((Equiv.addRight (Pi.single μ 1 : 𝕍)).prodCongr (Equiv.refl (Fin 2))) _ _ ?_
  rintro ⟨p, ν⟩
  exact congrArg (fun r : ℝ ↦ 1 - r) (shifted_bond μ hs x p ν)

/-- If `s_μ = -1`, the entries of `twistedMatrix (torusSign s) a b` are invariant under the signed
translation of both indices. -/
theorem twistedMatrix_signedTranslation (hs : s μ = -1) (a b : ℝ) (x y : 𝒮) :
    twistedMatrix (torusSign s) a b (signedTranslation L μ x) (signedTranslation L μ y) =
      twistedMatrix (torusSign s) a b x y := by
  let T := signedTranslation L μ
  let f (z : 𝒮) : ℝ := if z = T y then 1 else 0
  let M := twistedMatrix (torusSign (l := L) s) a b
  have hf : (M *ᵥ f) (T x) = M (T x) (T y) := by simp [mulVec, dotProduct, f]
  have hg : (M *ᵥ (f ∘ T)) x = M x y := by simp [mulVec, dotProduct, f, T.injective.eq_iff]
  change M (T x) (T y) = M x y
  rw [← hf, ← hg]
  unfold M T
  rw [twistedMatrix_mulVec_real, twistedMatrix_mulVec_real,
    isingPotential_signedTranslation μ hs]
  simp only [Function.comp_apply]
  congr 3
  apply Fintype.sum_equiv (Equiv.addRight (Pi.single μ 1))
  intro p
  have h := signedTranslation_flip μ x p 1
  simp only [Nat.cast_one, Function.iterate_one] at h
  simp only [Equiv.coe_addRight, h]

/-- If `s_μ = -1` and `b > 0`, the ground state is invariant under the signed translation in the
direction `μ`. -/
theorem twistedEigenstate_signedTranslation (hs : s μ = -1) {a b : ℝ} (hb : 0 < b)
    {i : 𝒮} (hi : ∀ j, (isHermitian_twistedMatrix (l := L) (torusSign s) a b).eigenvalues j ≤
      (isHermitian_twistedMatrix (l := L) (torusSign s) a b).eigenvalues i) (x : 𝒮) :
    twistedEigenstate (torusSign s) a b i (signedTranslation L μ x) =
      twistedEigenstate (torusSign s) a b i x :=
  congrArg ((↑) : ℝ → ℂ) ((isHermitian_twistedMatrix (l := L) (torusSign s) a b).top_comp_eq
    (twistedMatrix_top _ a hb hi).1 (twistedMatrix_nonneg _ a hb.le) _
    (twistedMatrix_signedTranslation μ hs a b) x)

end LGT.Ising
