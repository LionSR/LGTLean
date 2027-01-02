/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Winding.Doubling
import LGTLean.Examples.Z2Square.Winding.PlaneGauge
import LGTLean.Net.Winding.Mesoscopic

/-!
# A winding tower from a fixed scale

For positive a,b one fixed square suffices if its second moment exceeds
an explicit multiple of the inverse side. At 32 b < a the square of
side one suffices, and no order assumption is needed.

In each nontrivial winding sector there are at least c√L distinct pairs
of physical momenta, each with a state of energy strictly above the
sector minimum and within C/L of it.
The estimates apply in both parities of the circumference.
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

/-- **Tower criterion on one fixed square.** The integers n and D are
the initial side and the number of binary readings per unit of length.
The threshold in L depends only on n,d. -/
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

/-- The criterion is uniform over all couplings obeying its two
inequalities. The initial square and its lower bound may be fixed first. -/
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

/-- **Physical winding excitations at fixed strong coupling.**
Taking a single spin for the initial square leaves a surplus of
1/2 − 16 b/a. Any positive lower bound d for this surplus suffices.
The constants are uniform in the winding and in both couplings. -/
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

/-- At every fixed ratio a/b > 32 at least a constant times √L
different momenta occur strictly above the minimum in each nontrivial
sector, with energy increment at most a constant times 1/L. -/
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
