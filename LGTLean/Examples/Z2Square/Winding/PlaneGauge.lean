/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Winding.PlaneOrbit
import LGTLean.Examples.Z2Square.Winding.Momentum
import LGTLean.Net.Winding.PlaneTower
import LGTLean.Net.Winding.SquareSpectrum

/-!
# Counting physical excitations using both translation directions

The second moment of a single square gives two bounds on the energy
window. The number of powers is limited by the width of the square.
-/

open Matrix Finset

noncomputable section

namespace LGT.Z2

open GroupElement Ising Winding

local notation "ℤ₂" => Multiplicative (ZMod 2)
variable {L n M : ℕ} [NeZero L] {a b d k u : ℝ} {s : ℤˣ × ℤˣ}
local notation "𝒮" => (Fin 2 → ZMod L) → ℤ₂

open scoped BigOperators

/-- All signed translates of one ordered square, with the estimates
on their first differences and average changes under a single flip. -/
theorem exists_square_plane (ha : 0 ≤ a) (hb : 0 < b) (hs : s ≠ 1)
    (hn : 0 < n) (hL : n ≤ L) {i : 𝒮}
    (hi : ∀ j, sectorEigenvalue (L := L) a b ![s.2, s.1] j ≤
      sectorEigenvalue a b ![s.2, s.1] i)
    (ho : d ≤ blockSecondMoment
      ((isHermitian_twistedMatrix (torusSign ![s.2, s.1]) a b).eigenfunction i) n) :
    ∃ (B : ZMod (2 * L) → ZMod (2 * L) → 𝒮 → ℂ) (T S : Equiv.Perm 𝒮),
      let ψ := twistedEigenstate (torusSign ![s.2, s.1]) a b i
      let H := toEuclideanLin (-((twistedMatrix (l := L)
        (torusSign ![s.2, s.1]) a b).map ((↑) : ℝ → ℂ)))
      (∃ μ : Fin 2, (![s.2, s.1] : Fin 2 → ℤˣ) μ = -1 ∧
        T = spinTranslation L ![s.2, s.1] μ ∧ S = spinTranslation L ![s.2, s.1] (μ + 1)) ∧
      PreservesMomenta H T ∧ PreservesMomenta H S ∧
      (∀ l, TwistedOrbit ψ T flipAll (fun j ↦ B j l) flipSpin L (1 + 8 * a / b)
        (4 / (n : ℝ) ^ 2) (4 / ((L : ℝ) * n)) (2 / n) d) ∧
      (∀ x, ψ (S x) = ψ x) ∧ (∀ j l x, B j l (S x) = B j (l + 1) x) ∧
      (∀ j l x, ‖B j (l + 1) x - B j l x‖ ≤ 2 / n) ∧
      (∀ x, ∑ p, (𝔼 j, 𝔼 l, ‖B j l (flipSpin p x) - B j l x‖) ^ 2 ≤ 4 / (L : ℝ) ^ 2) := by
  obtain ⟨μ, hμ⟩ := (by decide : ∀ s : ℤˣ × ℤˣ, s ≠ 1 →
    ∃ μ : Fin 2, (![s.2, s.1] : Fin 2 → ℤˣ) μ = -1) s hs
  have hv : d ≤ ‖trial (twistedEigenstate (torusSign ![s.2, s.1]) a b i)
      (squareSpinMean n)‖ ^ 2 := by
    simpa only [norm_trial_sq, twistedEigenstate, squareSpinMean, WithLp.ofLp_toLp,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, blockSecondMoment] using ho
  have P := twistedOrbit_squareSpinMean ha hb μ hμ hn hL hi hv
  obtain ⟨S, hsp, hS, hMS, hcomm, hs', hf, haxis⟩ := exists_transverse_shift μ hb hi
  let B (j l : ZMod (2 * L)) (x : 𝒮) := translatedMean μ n j (S^[l.val] x)
  have he (k : ℕ) (x : 𝒮) :
      twistedEigenstate (torusSign ![s.2, s.1]) a b i (S^[k] x) =
        twistedEigenstate (torusSign ![s.2, s.1]) a b i x := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, ih, hS]
  have P' := fun l : ZMod (2 * L) ↦ P.reindex (S.bijective.iterate l.val) (he l.val)
    (hcomm.iterate_left l.val) (Equiv.addRight (Pi.single (μ + 1) (l.val : ZMod L)))
    (fun x p ↦ hf x p _)
  have h₂ (j l x) : B j l (S x) = B j (l + 1) x := by
    unfold B
    rw [iterate_periodic_shift hs']
  let H := -((twistedMatrix (l := L) (torusSign ![s.2, s.1]) a b).map ((↑) : ℝ → ℂ))
  have hT (x y : 𝒮) : H (signedTranslation L μ x) (signedTranslation L μ y) = H x y := by
    simp only [H, Matrix.neg_apply, Matrix.map_apply, twistedMatrix_signedTranslation μ hμ]
  have hS' (x y : 𝒮) : H (S x) (S y) = H x y := by
    simp only [H, Matrix.neg_apply, Matrix.map_apply, hMS]
  refine ⟨B, signedTranslation L μ, S, ⟨μ, hμ, by rw [spinTranslation, ite_eq_left hμ], hsp⟩,
    matrix_translation_sector hT, matrix_translation_sector hS',
    P', hS, h₂, ?_, translatedMean_plane_variation μ hn hf⟩
  intro j l x
  rw [← h₂]
  unfold B translatedMean
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', ← hcomm.iterate_right j.val _]
  exact squareSpinMean_step (μ + 1) hn hL haxis _

/-- The order on one square of side n bounds the number of excited
states in the same sector below a specified energy threshold. -/
theorem hasSectorTower_of_square_plane
    (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 < d) (hs : s ≠ 1)
    (hn : 0 < n) (hL : n ≤ L) (hM : 0 < M) (hsep : (M : ℝ) ≤ d * n / 2)
    (hk : k + 1 ≤ (M : ℝ) / 4)
    (hprod : 16 * (b + 8 * a) / (d ^ 2 * (n : ℝ) ^ 2) ≤ u)
    (hpow : 32 * (b + 8 * a) * (M : ℝ) ^ 3 / (d ^ 2 * (L : ℝ) ^ 2) ≤ u)
    {i : 𝒮} (hi : ∀ j, sectorEigenvalue (L := L) a b ![s.2, s.1] j ≤
      sectorEigenvalue a b ![s.2, s.1] i)
    (ho : d ≤ blockSecondMoment
      ((isHermitian_twistedMatrix (torusSign ![s.2, s.1]) a b).eigenfunction i) n) :
    HasSectorTower L a b s k u := by
  obtain ⟨B, T, S, _, _, _, P', hS, h₂, _, hvar⟩ := exists_square_plane ha hb hs hn hL hi ho
  have h₃ : 32 * (b / 2) * (1 + 8 * a / b) = 16 * (b + 8 * a) := by field_simp; ring
  have h₄ : 64 * (b / 2) * (1 + 8 * a / b) = 32 * (b + 8 * a) := by field_simp; ring
  obtain ⟨l, v, e, hc', horth, he⟩ := exists_tower_plane (B := B) (S := S) (u := u)
    (isFlipHamiltonian_twistedMatrix hb hi) P' hS h₂ hvar
    (half_pos hb) (by positivity) hd (by exact_mod_cast hn) (NeZero.pos L) hM hsep
    (by rw [h₃]; exact hprod) (by rw [h₄]; exact hpow)
  exact hasSectorTower_of_even hb hi (v := v) (e := e) (by linarith only [hk, hc']) horth he

/-- The order on one square forces at least M/14 different pairs of
translation characters in the indicated window. The first direction
has negative boundary sign, and its character is nontrivial. -/
theorem exists_square_momenta {R : ℕ}
    (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 < d) (hs : s ≠ 1)
    (hn : 0 < n) (hL : n ≤ L) (hM : M ≤ R) (hR : 0 < R)
    (hsep : (R : ℝ) ^ 2 ≤ d * (n : ℝ) ^ 2 / 64)
    (he : 32 * b / d * ((M : ℝ) ^ 2 / (L : ℝ) ^ 2 + 64 / (R : ℝ) ^ 2) ≤ u)
    {i : 𝒮} (hi : ∀ j, sectorEigenvalue (L := L) a b ![s.2, s.1] j ≤
      sectorEigenvalue a b ![s.2, s.1] i)
    (ho : d ≤ blockSecondMoment
      ((isHermitian_twistedMatrix (torusSign ![s.2, s.1]) a b).eigenfunction i) n) :
    ∃ μ : Fin 2, (![s.2, s.1] : Fin 2 → ℤˣ) μ = -1 ∧
      HasMomentumStates
        (toEuclideanLin (-((twistedMatrix (l := L)
          (torusSign ![s.2, s.1]) a b).map ((↑) : ℝ → ℂ)))) flipAll
        (spinTranslation L ![s.2, s.1] μ) (spinTranslation L ![s.2, s.1] (μ + 1))
        (-sectorEigenvalue a b ![s.2, s.1] i) ((M : ℝ) / 14) u := by
  obtain ⟨B, T, S, ⟨μ, hμ, rfl, rfl⟩, hHT, hHS, P, hS, h₂, hstep, hvar⟩ :=
    exists_square_plane ha hb hs hn hL hi ho
  have ht := (isHermitian_twistedMatrix (torusSign ![s.2, s.1]) a b).sum_eigenfunction_mul i i
  have hd' := ho.trans (blockSecondMoment_le_one _ (by simpa [sq] using ht) hn)
  have hL' : R ≤ 2 * L := by
    have hr : (R : ℝ) ≤ n := by
      apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
      linarith only [hsep, mul_le_of_le_one_left (sq_nonneg (n : ℝ)) hd', sq_nonneg (n : ℝ)]
    have : R ≤ n := by exact_mod_cast hr
    omega
  let ψ := twistedEigenstate (torusSign ![s.2, s.1]) a b i
  have hv (p) : response ψ flipSpin (planeMode B p) ≤ 4 / (L : ℝ) ^ 2 := by
    have hu : ∑ x, ‖ψ x‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, (P 0).unit, one_pow]
    rw [response, sum_comm]
    calc
      _ ≤ ∑ x, ‖ψ x‖ ^ 2 * (4 / (L : ℝ) ^ 2) := by
        refine sum_le_sum fun x _ ↦ le_trans ?_
          (mul_le_mul_of_nonneg_left (hvar x) (sq_nonneg _))
        rw [mul_sum]
        refine sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (sq_nonneg _)
        exact (norm_mode_sub_le _ _ _).trans (expect_le_expect fun _ _ ↦ norm_mode_sub_le _ _ _)
      _ = _ := by rw [← sum_mul, hu, one_mul]
  refine ⟨μ, hμ, (isFlipHamiltonian_twistedMatrix hb hi).exists_square_spectrum
    (B := B) (P 0).invariant hS (P 0).twist hHT hHS (P 0).flips (half_pos hb).le
    (fun j l ↦ (P l).translate j) h₂ (fun j l ↦ (P l).odd j) (P 0).unit (P 0).ordered
    (fun j l ↦ (P l).step j) hstep ?_ hv hM hR hL' hd ?_⟩
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    field_simp
    linarith only [hsep]
  refine le_trans (le_of_eq ?_) he
  have hLp : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  push_cast
  field_simp
  ring

/-- **Finite tower criterion.** The integers M and R govern the desired
rank and the number of powers for which there is no ambiguity modulo
2π. Both may be chosen proportional to the side of the square. -/
theorem hasSectorMomenta_of_square {R : ℕ}
    (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 < d) (hs : s ≠ 1)
    (hn : 0 < n) (hL : n ≤ L) (hM : M ≤ R) (hR : 0 < R)
    (hsep : (R : ℝ) ^ 2 ≤ d * (n : ℝ) ^ 2 / 64) (hk : k ≤ (M : ℝ) / 14)
    (he : 32 * b / d * ((M : ℝ) ^ 2 / (L : ℝ) ^ 2 + 64 / (R : ℝ) ^ 2) ≤ u)
    {i : 𝒮} (hi : ∀ j, sectorEigenvalue (L := L) a b ![s.2, s.1] j ≤
      sectorEigenvalue a b ![s.2, s.1] i)
    (ho : d ≤ blockSecondMoment
      ((isHermitian_twistedMatrix (torusSign ![s.2, s.1]) a b).eigenfunction i) n) :
    HasSectorMomenta L a b s k u := by
  obtain ⟨μ, hμ, m, v, e, z, w, hm, ho', hinj, hv⟩ :=
    exists_square_momenta ha hb hd hs hn hL hM hR hsep he hi ho
  refine ⟨μ, m, z, w, hμ, hk.trans hm, hinj, fun j ↦ (hv j).2.2.2.2.1,
    realizesMomenta_of_even hb hi (e := e) ho' ?_ (fun j ↦ (hv j).2.2.2.2.2.1)
      (fun j ↦ (hv j).2.2.2.2.2.2)⟩
  intro j
  obtain ⟨h₁, h₂, h₃, h₄, _⟩ := hv j
  exact ⟨h₁, h₂, h₃, h₄⟩

end LGT.Z2
