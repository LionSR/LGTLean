/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Winding.Doubling
import LGTLean.Examples.Z2Square.Winding.PlaneGauge
import LGTLean.Net.Winding.Mesoscopic

/-!
# At least `c √L` momenta within `C / L` of the lowest energy at strong coupling

Consider the `ℤ₂` gauge theory `a Σ_e (1 - X_e) - b Σ_p W_p` on the gauge-invariant states of the
`L × L` torus, in a sector `s ≠ 1` of the values of the two 't Hooft loops. We prove that for
`a > 32 b > 0` and all large `L` every such sector contains excited states with at least

`d √L / 2¹⁴` different momenta, with energies of at most `2³³ b / (d³ L)` above the lowest energy
of the sector, `d = 1/2 - 16 b / a`.

There is no further hypothesis, and `L` may be even or odd.

More generally, let `m₂(n)` be the second moment of the mean of the spins over a square of side
`n` in the ground state of the dual Ising model with the signs `s`. The same conclusion holds for
all `a, b > 0` if for one fixed `n` and one integer `D ≥ 1`

`m₂(n) ≥ d + (16 / D + b D / (2 a)) / n`.

*Proof.* An inequality that compares `m₂(2n)` with `m₂(n)` propagates the lower bound from the
side `n` to sides proportional to `√L`. There `LGT.Z2.hasSectorMomenta_of_square` applies. For
`n = 1` we have `m₂ = 1`, and `D` can be chosen such that the condition holds with
`d = 1/2 - 16 b / a`.

## Main results

* `LGT.Z2.hasSectorMomenta_of_fixed_square`, `LGT.Z2.eventually_hasSectorMomenta_of_fixed_square`:
  the criterion on one square.
* `LGT.Z2.hasSectorMomenta_strong`, `LGT.Z2.eventually_hasSectorMomenta_inverse_linear`: strong
  coupling.
-/

open Matrix Finset Filter

noncomputable section

namespace LGT.Z2

open GroupElement Ising Winding

local notation "ℤ₂" => Multiplicative (ZMod 2)
variable {L n D : ℕ} [NeZero L] {a b d : ℝ} {s : ℤˣ × ℤˣ}

private theorem energy_rescale {M : ℕ} (hb : 0 < b) (hd : 0 < d) (hd' : d ≤ 1)
    (h₁ : d * Real.sqrt L / 1024 ≤ M) (h₂ : (M : ℝ) ^ 2 ≤ L) :
    32 * b / (d / 2) * ((M : ℝ) ^ 2 / (L : ℝ) ^ 2 + 64 / (M : ℝ) ^ 2) ≤
      2 ^ 33 * b / (d ^ 3 * L) := by
  have hL := NeZero.pos L
  have hd₂ : d ^ 2 ≤ 1 := by nlinarith
  have hM : d ^ 2 * L / 1024 ^ 2 ≤ (M : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h₁ 2
    rwa [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at this
  calc
    _ ≤ 32 * b / (d / 2) * ((L : ℝ) / (L : ℝ) ^ 2 +
        64 / (d ^ 2 * L / 1024 ^ 2)) := by gcongr
    _ = 64 * b / (d ^ 3 * L) * (d ^ 2 + 64 * 1024 ^ 2) := by field_simp; ring
    _ ≤ 64 * b / (d ^ 3 * L) * (1 + 64 * 1024 ^ 2) := by gcongr
    _ ≤ _ := by field_simp; norm_num

/-- **A criterion on one square.** Let `a, b, d > 0`, `s ≠ 1`, `n, D ≥ 1`, `512 n² ≤ d L` and
`512 ≤ d √L`. If the second moment of the mean of the spins over a square of side `n`, in the
ground state of the dual model with the signs `s`, is at least `d + (16 / D + b D / (2 a)) / n`,
then the sector `s` contains excited states with at least `d √L / 2¹⁴` different momenta and with
energies of at most `2³³ b / (d³ L)` above the lowest one. -/
theorem hasSectorMomenta_of_fixed_square (hn : 0 < n) (hd : 0 < d)
    (h₁ : 512 * (n : ℝ) ^ 2 ≤ d * L) (h₂ : 512 ≤ d * Real.sqrt L)
    (ha : 0 < a) (hb : 0 < b) (hne : s ≠ 1)
    (hD : 0 < D)
    {i : (Fin 2 → ZMod L) → ℤ₂}
    (hi : ∀ j, sectorEigenvalue (L := L) a b ![s.2, s.1] j ≤
      sectorEigenvalue a b ![s.2, s.1] i)
    (hbase : d + (16 / (D : ℝ) + b * D / (2 * a)) / n ≤ blockSecondMoment
      ((isHermitian_twistedMatrix (torusSign ![s.2, s.1]) a b).eigenfunction i) n) :
    HasSectorMomenta L a b s (d * Real.sqrt L / 2 ^ 14)
      (2 ^ 33 * b / (d ^ 3 * L)) := by
  have ht := (isHermitian_twistedMatrix (torusSign ![s.2, s.1]) a b).sum_eigenfunction_mul i i
  have hd' : d ≤ 1 := (le_add_of_nonneg_right (by positivity)).trans
    (hbase.trans (blockSecondMoment_le_one _ (by simpa [sq] using ht) hn))
  obtain ⟨k, M, h⟩ := dyadic_tower_sizes hn hd hd' (NeZero.pos L) h₁ h₂
  obtain ⟨hm, hL, hsize, hM, hsep, hl, hu, hk⟩ := h
  have ho := signed_block_order ha hb hi hn hD hbase k hsize
  exact hasSectorMomenta_of_square ha.le hb (half_pos hd) hne hm hL le_rfl hM
    hsep hk (energy_rescale hb hd hd' hl hu) hi ho

/-- For fixed `n` and `d` the criterion `LGT.Z2.hasSectorMomenta_of_fixed_square` holds for all
sufficiently large `L`, and the bound for `L` does not depend on the couplings, on `s` or on `D`. -/
theorem eventually_hasSectorMomenta_of_fixed_square (hn : 0 < n) (hd : 0 < d) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] {a b : ℝ} (s : ℤˣ × ℤˣ), 0 < a → 0 < b → s ≠ 1 →
      ∀ D : ℕ, 0 < D →
      ∀ (i : (Fin 2 → ZMod L) → ℤ₂),
        (∀ j, sectorEigenvalue (L := L) a b ![s.2, s.1] j ≤
          sectorEigenvalue a b ![s.2, s.1] i) →
        d + (16 / (D : ℝ) + b * D / (2 * a)) / n ≤ blockSecondMoment
          ((isHermitian_twistedMatrix (torusSign ![s.2, s.1]) a b).eigenfunction i) n →
        HasSectorMomenta L a b s (d * Real.sqrt L / 2 ^ 14)
          (2 ^ 33 * b / (d ^ 3 * L)) := by
  have ht : Tendsto (fun L : ℕ ↦ (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (512 * (n : ℝ) ^ 2 / d)),
    (Real.tendsto_sqrt_atTop.comp ht).eventually (eventually_ge_atTop (512 / d))]
    with L h₁ h₂
  intro _ a b s ha hb hne D hD i hi hbase
  exact hasSectorMomenta_of_fixed_square hn hd
    (by linarith only [(div_le_iff₀ hd).mp h₁])
    (by simpa only [mul_comm, Function.comp_apply] using (div_le_iff₀ hd).mp h₂)
    ha hb hne hD hi hbase

/-- **Strong coupling.** If `d + 16 b / a ≤ 1/2`, `d > 0`, and `512 ≤ d √L`, every sector `s ≠ 1`
contains excited states with at least `d √L / 2¹⁴` different momenta and with energies of at most
`2³³ b / (d³ L)` above the lowest one. -/
theorem hasSectorMomenta_strong (hd : 0 < d) (hb : 0 < b) (ha : 0 < a)
    (h : d + 16 * b / a ≤ 1 / 2) (hL : 512 ≤ d * Real.sqrt L) (hne : s ≠ 1) :
    HasSectorMomenta L a b s (d * Real.sqrt L / 2 ^ 14) (2 ^ 33 * b / (d ^ 3 * L)) := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ
    (sectorEigenvalue (L := L) a b ![s.2, s.1]) univ_nonempty
  have h₁ : 512 * ((1 : ℕ) : ℝ) ^ 2 ≤ d * L := by
    rw [Nat.cast_one, one_pow, mul_one]
    refine hL.trans (mul_le_mul_of_nonneg_left ?_ hd.le)
    have hl : 1 ≤ (L : ℝ) := by exact_mod_cast NeZero.pos L
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  refine hasSectorMomenta_of_fixed_square (n := 1) one_pos hd h₁ hL ha hb hne
    (D := 32) (by decide) (i := i) (fun j ↦ hi j (mem_univ _)) ?_
  have hu := (isHermitian_twistedMatrix (torusSign ![s.2, s.1]) a b).sum_eigenfunction_mul i i
  rw [blockSecondMoment_one _ (by simpa [sq] using hu)]
  push_cast
  field_simp at h ⊢
  linarith

/-- For `a > 32 b > 0` and `d = 1/2 - 16 b / a`, for all sufficiently large `L`, every sector
`s ≠ 1` contains excited states with at least `d √L / 2¹⁴` different momenta and with energies of
at most `2³³ b / (d³ L)` above the lowest one. -/
theorem eventually_hasSectorMomenta_inverse_linear (hb : 0 < b) (ha : 32 * b < a) :
    let d := 1 / 2 - 16 * b / a
    0 < d ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] (s : ℤˣ × ℤˣ), s ≠ 1 →
      HasSectorMomenta L a b s (d * Real.sqrt L / 2 ^ 14) (2 ^ 33 * b / (d ^ 3 * L)) := by
  let d := 1 / 2 - 16 * b / a
  have ha' : 0 < a := by linarith
  have hd : 0 < d := by unfold d; field_simp; linarith
  refine ⟨hd, ?_⟩
  have ht : Tendsto (fun L : ℕ ↦ (L : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [(Real.tendsto_sqrt_atTop.comp ht).eventually (eventually_ge_atTop (512 / d))]
    with L h
  intro _ s hs
  exact hasSectorMomenta_strong (d := d) hd hb ha' (by unfold d; linarith)
    (by simpa only [mul_comm, Function.comp_apply] using (div_le_iff₀ hd).mp h) hs

end LGT.Z2
