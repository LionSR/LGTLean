/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.PairWaves
import LGTLean.Gauge.Lattices.HypercubicLinkWaves
import LGTLean.Gauge.Lattices.HypercubicNeighbourForm
import LGTLean.Net.FourierForm

/-!
# The form of neighbouring plaquettes for characters of the torus

On the torus `(ℤ_L)^D`, `L ≥ 2`, a plaquette is a pair `(z, q)` of a vertex `z` and a pair of
directions `q = (μ, ν)`, `μ < ν`, in Lean `q : ManyBody.PairIndex (Fin D)`. Two different
plaquettes are neighbours if they have a common link (`LGT.IsNeighbour`). Let `k` be a vector of
`D` real numbers and `χ` the character of `(ℤ_L)^D` with `χ (e_μ) = exp (i k_μ)` for the unit
vectors `e_μ`.

For `v : PairIndex (Fin D) → ℂ` let `P(v)` be the sum of `|v_q - χ(-z) v_{q'}|²` over all `z`, `q`,
`q'` such that `(z, q)` and `(0, q')` are neighbours (`LGT.neighbourForm`).

Let `B(k)` be the matrix with the rows `q = (μ, ν)` and the columns the directions, with the
entries `1 + exp (i k_ν)` in the column `μ` and `1 + exp (i k_μ)` in the column `ν` and `0`
elsewhere (`ManyBody.pairFactor 1 (LGT.plusWave k)`), and let `W(v) = 8 (D - 1) ‖v‖² - ‖B(k)ᴴ v‖²`
(`LGT.waveDeficit k v`).

The entry `(q, q')` of `B(k) B(k)ᴴ` is the sum over `z` of `χ(-z)` times the number of common links
of `(z, q)` and `(0, q')`. For `D ≥ 2` it follows that `2 W(v)` is the sum over all `z`, `q`, `q'`
of `|v_q - χ(-z) v_{q'}|²`, each term multiplied by the number of common links. For `L ≥ 3` two
different plaquettes have at most one common link, and therefore `P(v) = 2 W(v)`. The bounds for `W`
then give

  `∑_μ (1 - cos k_μ) ‖v‖² + ∑_{q, q'} |v_q - v_{q'}|² ≤ (D / 4) P(v)`.

The constant has to grow linearly in `D`: for `k = 0`, `D ≥ 3`, the best constant in
`∑_{q, q'} |v_q - v_{q'}|² ≤ C P(v)` is `(D - 1) / 8`. For phases `χ` that are not characters there
is the weaker estimate `LGT.sum_le_neighbourForm`.

## Main definitions

* `LGT.plaquetteOverlap` — the number of common links of two plaquettes.

## Main results

* `LGT.sum_plaquetteOverlap_eq` — the form weighted with the numbers of common links, `L ≥ 2`.
* `LGT.neighbourForm_eq_waveDeficit` — `P(v) = 2 W(v)` for `L ≥ 3`.
* `LGT.sum_le_neighbourForm_character` — the inequality with the constant `D / 4`.
* `LGT.neighbourForm_one_optimal` — the best constant at `k = 0`.
-/

open Matrix Finset ManyBody

noncomputable section

namespace LGT

variable {D L : ℕ} [NeZero L] [Fact (1 < L)]

/-- The number of common links of the plaquettes `(z, q)` and `(0, q')`, as a real number. -/
def plaquetteOverlap (z : Fin D → ZMod L) (q q' : PairIndex (Fin D)) : ℝ :=
  ((hypercubicSquares L D (0, q')).2.links ∩ (hypercubicSquares L D (z, q)).2.links).card

/-- Let `χ` be a character of the torus with `χ (e_μ) = exp (i k_μ)`, and `L ≥ 2`. The entry
`(q, q')` of `B(k) B(k)ᴴ`, with `B(k) = pairFactor 1 (plusWave k)`, is the sum over `z` of `χ(-z)`
times the number of common links of `(z, q)` and `(0, q')`. -/
theorem pair_wave_entry {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ))
    (q q' : PairIndex (Fin D)) :
    (pairFactor 1 (plusWave k) * (pairFactor 1 (plusWave k))ᴴ) q q' =
      ∑ z, χ (-z) * (plaquetteOverlap z q q' : ℂ) := by
  have h := sum_addChar_mul_card_inter_links hk q q'
  simp only [plaquetteOverlap, Complex.ofReal_natCast, h, linkWave_neg_ofReal]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, linkWave,
    pairFactor, plusWave, Matrix.of_apply, one_mul]

omit [NeZero L] [Fact (1 < L)] in
/-- For `D ≥ 2` and `k = 0`, each row of `B(0) B(0)ᴴ` has the sum `8 (D - 1)`. -/
theorem pair_wave_row_zero (hD : 2 ≤ D) :
    (pairFactor 1 (plusWave (0 : Fin D → ℝ)) * (pairFactor 1 (plusWave (0 : Fin D → ℝ)))ᴴ) *ᵥ
      (fun _ ↦ 1) = ((8 * (D - 1) : ℝ) : ℂ) • (fun _ ↦ 1) := by
  have : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  have h : pairFactor 1 (plusWave (0 : Fin D → ℝ)) = (2 : ℂ) • pairIncidence (Fin D) := by
    ext q μ
    simp only [pairFactor, pairIncidence, plusWave, Pi.zero_apply, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> norm_num
  rw [h, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_mulVec, smul_mulVec,
    pairIncidence_top, Fintype.card_fin, smul_smul, smul_smul]
  push_cast
  congr 1
  simp
  ring

/-- For `L ≥ 2`, `D ≥ 2` and a character `χ` with `χ (e_μ) = exp (i k_μ)`, the sum of
`|v_q - χ(-z) v_{q'}|²` over all `z`, `q`, `q'`, each term multiplied by the number of common links
of `(z, q)` and `(0, q')`, is `2 waveDeficit k v`. For `L = 2` parallel plaquettes can have two
common links. -/
theorem sum_plaquetteOverlap_eq (hD : 2 ≤ D)
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) (v : PairIndex (Fin D) → ℂ) :
    ∑ z, ∑ q, ∑ q', plaquetteOverlap z q q' * ‖v q - χ (-z) * v q'‖ ^ 2 =
      2 * waveDeficit k v := by
  classical
  have h0 := pair_wave_entry (L := L) (χ := 1) (k := (0 : Fin D → ℝ)) (fun _ ↦ by simp)
  simp only [_root_.one_apply, one_mul] at h0
  have h := formRe_fourier (τ := plaquetteOverlap (L := L) (D := D))
    (χ := fun z ↦ χ (-z)) (by change _ᴴ = _; simp) (pair_wave_row_zero hD) h0
    (fun _ ↦ AddChar.norm_apply _ _) (pair_wave_entry hk) v
  rw [formRe_gram] at h
  unfold waveDeficit
  linarith

/-- **The form of the neighbouring plaquettes for characters.** For `L ≥ 3`, `D ≥ 2` and a
character `χ` with `χ (e_μ) = exp (i k_μ)`, the sum of `|v_q - χ(-z) v_{q'}|²` over the
neighbouring plaquettes `(z, q)`, `(0, q')` is `2 waveDeficit k v`. -/
theorem neighbourForm_eq_waveDeficit (hL : 3 ≤ L) (hD : 2 ≤ D)
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) (v : PairIndex (Fin D) → ℂ) :
    neighbourForm (fun z ↦ χ (-z)) v = 2 * waveDeficit k v := by
  classical
  have h1 : neighbourForm (fun z ↦ χ (-z)) v =
      ∑ z, ∑ q, ∑ q', plaquetteOverlap z q q' * ‖v q - χ (-z) * v q'‖ ^ 2 := by
    unfold neighbourForm
    refine sum_congr rfl fun z _ ↦ sum_congr rfl fun q _ ↦ sum_congr rfl fun q' _ ↦ ?_
    by_cases hp : (z, q) = (0, q')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      simp
    · by_cases hd : Disjoint (hypercubicSquares L D (z, q)).2.links
          (hypercubicSquares L D (0, q')).2.links
      · simp [IsNeighbour, hd, plaquetteOverlap, disjoint_iff_inter_eq_empty.mp hd.symm]
      · have hc := le_antisymm (card_inter_links_hypercubicSquares_le hL (Ne.symm hp))
          (card_pos.mpr (not_disjoint_iff_nonempty_inter.mp fun h ↦ hd h.symm))
        simp [IsNeighbour, hd, hp, plaquetteOverlap, hc]
  rw [h1, sum_plaquetteOverlap_eq hD hk]

/-- **Poincaré inequality for plaquettes, with a constant linear in `D`.** For `L ≥ 3` and a
character `χ` with `χ (e_μ) = exp (i k_μ)`, the sum of `∑_μ (1 - cos k_μ) ∑_q |v_q|²` and
`∑_{q, q'} |v_q - v_{q'}|²` is at most `D / 4` times the form of the neighbouring plaquettes. -/
theorem sum_le_neighbourForm_character (hL : 3 ≤ L)
    {χ : AddChar (Fin D → ZMod L) ℂ} {k : Fin D → ℝ}
    (hk : ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * k μ)) (v : PairIndex (Fin D) → ℂ) :
    (∑ μ, (1 - Real.cos (k μ))) * ∑ q, ‖v q‖ ^ 2 + ∑ q, ∑ q', ‖v q - v q'‖ ^ 2 ≤
      (D / 4 : ℝ) * neighbourForm (fun z ↦ χ (-z)) v := by
  cases isEmpty_or_nonempty (PairIndex (Fin D)) with
  | inl h => simp [neighbourForm, PairIndex] at *
  | inr h =>
    obtain ⟨⟨⟨i, j⟩, hij⟩⟩ := h
    have hD : 2 ≤ D := by change i < j at hij; omega
    have h1 := energy_le_waveDeficit hD k v
    have h2 : laplaceWave k = 2 * ∑ μ, (1 - Real.cos (k μ)) := by
      simp only [laplaceWave, mul_sum, mul_sub, mul_one]
    rw [h2, normSqSum, spreadSq] at h1
    rw [neighbourForm_eq_waveDeficit hL hD hk]
    linarith

private theorem neighbourForm_one (hL : 3 ≤ L) (hD : 2 ≤ D)
    (v : PairIndex (Fin D) → ℂ) :
    neighbourForm (fun _ : Fin D → ZMod L ↦ 1) v = 8 *
      (2 * (D - 1 : ℝ) * normSqSum v - normSqSum ((pairIncidence (Fin D))ᴴ *ᵥ v)) := by
  have hz := neighbourForm_eq_waveDeficit hL hD (χ := 1) (k := 0) (by simp) v
  simp only [_root_.one_apply] at hz
  have hw : pairFactor 1 (plusWave (0 : Fin D → ℝ)) = (2 : ℂ) • pairIncidence (Fin D) := by
    ext p i
    simp [pairFactor, pairIncidence, plusWave]
    split_ifs <;> ring
  have hsq (w : Fin D → ℂ) : normSqSum ((2 : ℂ) • w) = 4 * normSqSum w := by
    simp [normSqSum, mul_pow, mul_sum]
    norm_num
  rw [hz, waveDeficit, hw, conjTranspose_smul, smul_mulVec, star_ofNat, hsq]
  ring

/-- **The best constant at `k = 0`.** For `L ≥ 3` and `D ≥ 3`, the smallest `C` with
`∑_{q, q'} |v_q - v_{q'}|² ≤ C P(v)` for all `v`, where `P` is the form of the neighbouring
plaquettes with all phases equal to `1`, is `(D - 1) / 8`. A constant valid for all characters
therefore grows at least linearly in `D`. -/
theorem neighbourForm_one_optimal (hL : 3 ≤ L) (hD : 3 ≤ D) :
    IsLeast {C : ℝ | ∀ v : PairIndex (Fin D) → ℂ,
      spreadSq v ≤ C * neighbourForm (fun _ : Fin D → ZMod L ↦ 1) v} ((D - 1) / 8) := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hc := two_mul_card_pairIndex_real (by omega : 1 ≤ D)
  refine ⟨fun v ↦ ?_, fun C hC ↦ ?_⟩
  · have hs := pairIncidence_spread (by simpa using (by omega : 2 ≤ D)) v
    rw [Fintype.card_fin, hc] at hs
    rw [neighbourForm_one hL (by omega)]
    apply le_of_mul_le_mul_left _ hd
    linarith only [hs]
  · obtain ⟨v, hv, hz, he⟩ := pairIncidence_gap_attained (I := Fin D) (by simpa using hD)
    have hs : spreadSq v = D * (D - 1 : ℝ) * normSqSum v := by
      rw [spreadSq_eq, hz, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, ← mul_assoc, hc]
    have hn : neighbourForm (fun _ : Fin D → ZMod L ↦ 1) v = 8 * D * normSqSum v := by
      rw [neighbourForm_one hL (by omega), he, Fintype.card_fin]
      ring
    have ht := hC v
    rw [hs, hn] at ht
    apply le_of_mul_le_mul_right _ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hd)
      (normSqSum_pos hv))
    linarith only [ht]

end LGT

end
