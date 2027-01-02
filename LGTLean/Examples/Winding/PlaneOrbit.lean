/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Winding.IsingTower
import LGTLean.Examples.Winding.Unwrapped
import LGTLean.Net.Winding.Equivariance

/-!
# The two translation directions

A second translation, with its own seam sign, commutes with the first
and preserves the amplitude of the ground state. Its every iterate
reindexes the flips and so gives the same one-dimensional orbit bounds.
-/

open Matrix Finset
open scoped BigOperators

noncomputable section

namespace LGT.Ising

open GroupElement Z2 Winding

local notation "ℤ₂" => Multiplicative (ZMod 2)
variable {L n : ℕ} [NeZero L] {s : Fin 2 → ℤˣ} {a b d : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝒮" => (Fin 2 → ZMod L) → ℤ₂

/-- Translation on the double cover in direction μ. The seam contributes
the global spin sign on completing a circuit if the boundary is twisted. -/
def spinTranslation (L : ℕ) [NeZero L] (s : Fin 2 → ℤˣ) (μ : Fin 2) :
    Equiv.Perm ((Fin 2 → ZMod L) → ℤ₂) :=
  if s μ = -1 then signedTranslation L μ
  else (Equiv.addRight (Pi.single μ (1 : ZMod L))).symm.arrowCongr (Equiv.refl ℤ₂)

/-- A transverse translation suitable for Fourier analysis, whether
or not the transverse boundary sign is negative. -/
theorem exists_transverse_shift (μ : Fin 2) (hb : 0 < b) {i : 𝒮}
    (hi : ∀ j, (isHermitian_twistedMatrix (l := L) (torusSign s) a b).eigenvalues j ≤
      (isHermitian_twistedMatrix (torusSign s) a b).eigenvalues i) :
    ∃ S : Equiv.Perm 𝒮, S = spinTranslation L s (μ + 1) ∧
      (∀ x, twistedEigenstate (torusSign s) a b i (S x) =
        twistedEigenstate (torusSign s) a b i x) ∧
      (∀ x y, twistedMatrix (torusSign s) a b (S x) (S y) = twistedMatrix (torusSign s) a b x y) ∧
      Function.Commute S (signedTranslation L μ) ∧ (∀ x, S^[2 * L] x = x) ∧
      (∀ (x : 𝒮) (p : 𝕍) (k : ℕ),
        S^[k] (flipSpin (p + Pi.single (μ + 1) (k : ZMod L)) x) = flipSpin p (S^[k] x)) ∧
      ∀ (z : 𝒮) (p : 𝕍), p (μ + 1) = 0 → ∀ {k : ℕ}, k < L →
        S^[k] z p = z (p + Pi.single (μ + 1) (k : ZMod L)) := by
  let ν := μ + 1
  have hn : μ ≠ ν := transverse_ne μ
  by_cases h : s ν = -1
  · refine ⟨signedTranslation L ν, by rw [spinTranslation, ite_eq_left h],
      twistedEigenstate_signedTranslation ν h hb hi,
      twistedMatrix_signedTranslation ν h a b, ?_,
      signedTranslation_double_period ν, signedTranslation_flip ν, signedTranslation_axis ν⟩
    intro x
    funext p
    simp only [signedTranslation, Equiv.coe_fn_mk, Pi.add_apply, Pi.single_eq_of_ne hn,
      Pi.single_eq_of_ne (Ne.symm hn), add_zero]
    rw [add_right_comm p, mul_left_comm]
  obtain ⟨S, hs, hM⟩ := plain_translate (a := a) (b := b) ν h (1 : ZMod L)
  have he (k : ℕ) (x p) : S^[k] x p = x (p + Pi.single ν (k : ZMod L)) := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply, ih, hs, Nat.cast_succ, Pi.single_add, add_assoc]
  refine ⟨S, ?_, ?_, hM, ?_, ?_, ?_, fun z p _ {k} _ ↦ he k z p⟩
  · rw [spinTranslation, ite_eq_right h]
    exact Equiv.ext fun x ↦ funext (hs x)
  · intro x
    exact congrArg ((↑) : ℝ → ℂ) ((isHermitian_twistedMatrix (l := L) (torusSign s) a b).top_comp_eq
      (twistedMatrix_top _ a hb hi).1 (twistedMatrix_nonneg _ a hb.le) _ hM x)
  · intro x
    funext p
    rw [hs]
    simp only [signedTranslation, Equiv.coe_fn_mk, hs, Pi.add_apply,
      Pi.single_eq_of_ne hn, add_zero]
    rw [add_right_comm p]
  · intro x
    funext p
    rw [he]
    simp
  intro x p k
  funext q
  rw [he, flipSpin, flipSpin]
  by_cases h : q = p
  · subst q
    rw [Function.update_self, Function.update_self, he]
  rw [Function.update_of_ne (show q + Pi.single ν (k : ZMod L) ≠ p + Pi.single ν (k : ZMod L)
    from fun h' ↦ h (add_right_cancel h')), Function.update_of_ne h, he]

end LGT.Ising
