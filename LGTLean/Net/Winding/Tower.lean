/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.Spectrum

/-!
# Low levels from a twist on the scale of a square

A square of side n has an average changing by at most 2/n on translation.
Each spin belongs to at most n positions per period of its translates. The
corresponding two estimates for sums of squares are 4/n² and 4/(Ln).
With these inputs and second moment at least d, the finite counting theorem
gives order min(n, (L/n)^(1/3)) excited levels within order n^(-2) of
the ground energy. Here L is the circumference along the twisted direction.
The estimate permits either parity of L. In particular it gives order n
levels for n^4 ≤ L. The proof uses the gain from
estimating all large momenta together.

All statements count vectors, so degeneracies are counted with
multiplicity. The ground level is excluded.
-/

open Finset Filter
open scoped InnerProductSpace Topology

noncomputable section

namespace LGT.Winding

variable {N : ℕ} [NeZero N] {Ω ι : Type*} [Fintype Ω] [Fintype ι]
  {ψ : EuclideanSpace ℂ Ω} {U : Ω → Ω} {τ : ι → Ω → Ω}
  {H : Module.End ℂ (EuclideanSpace ℂ Ω)} {T : Equiv.Perm Ω}
  {B : ZMod N → Ω → ℂ} {b r d E n : ℝ} {L M : ℕ}

private theorem parameters {L : ℝ} (hb : 0 < b) (hr : 0 < r) (hd : 0 < d)
    (hn : 0 < n) (hM : 0 < M)
    (hL : 2 * n * (M : ℝ) ^ 3 ≤ L) :
    (d * n / 4 * (2 / n)) ^ 2 ≤ d ^ 2 / 4 ∧
    b * (r * (4 * (4 / n ^ 2))) ≤ 32 * b * r / (d ^ 2 * n ^ 2) * d ^ 2 / 2 ∧
    b * (2 * r * (4 / (L * n)) * (2 * (M : ℝ)) ^ 2) ≤
      32 * b * r / (d ^ 2 * n ^ 2) * (d ^ 2 / (M : ℝ)) / 2 := by
  have hL' := lt_of_lt_of_le (by positivity : 0 < 2 * n * (M : ℝ) ^ 3) hL
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    norm_num
  · field_simp
    norm_num
  field_simp
  linarith only [hL]

/-- A form of the counting bound with no rounding. One may take any
positive integer M with 2 n M³ ≤ L and no divisor k of L with odd
cofactor in (d n/2, M). In particular M ≤ d n/2 always suffices for
the latter condition. The energy window is independent of M. -/
theorem exists_tower_of_square
    (A : IsFlipHamiltonian H ψ U τ b E)
    (P : TwistedOrbit ψ T U B τ L r (4 / n ^ 2) (4 / ((L : ℝ) * n)) (2 / n) d)
    (hb : 0 < b) (hr : 0 < r) (hd : 0 < d) (hn : 0 < n)
    (hM : 0 < M) (hs : ∀ k : ℕ, k ∣ L → Odd (L / k) → d * n / 2 < k → M ≤ k)
    (hL : 2 * n * (M : ℝ) ^ 3 ≤ L) :
    ∃ (m : ℕ) (v : Fin m → EuclideanSpace ℂ Ω) (e : Fin m → ℝ),
      (M : ℝ) / 4 ≤ m + 1 ∧ Orthonormal ℂ v ∧
      ∀ i, (∀ x, v i (U x) = v i x) ∧ E < e i ∧
        e i ≤ E + 32 * b * r / (d ^ 2 * n ^ 2) ∧ H (v i) = (e i : ℂ) • v i := by
  obtain ⟨hstep, hprod, hpow⟩ := parameters hb hr hd hn hM hL
  have hL' := lt_of_lt_of_le (by positivity : 0 < 2 * n * (M : ℝ) ^ 3) hL
  refine A.exists_excitations P.unit fun m v W ↦ ?_
  rcases P.count W hd.le (by positivity) hb.le hr.le (by positivity)
    (by positivity : 0 ≤ d ^ 2 / (M : ℝ)) (by exact_mod_cast hL')
    (by positivity : 0 ≤ d * n / 4) hstep
    (fun k hk ho hk' ↦ hs k hk ho (by linarith only [hk'])) hprod hpow with h | h
  · rw [Fintype.card_fin, ← mul_div_assoc, le_div_iff₀ (by positivity)] at h
    apply (mul_le_mul_iff_right₀ (show 0 < d ^ 2 by positivity)).mp
    linarith only [h]
  rw [Fintype.card_fin] at h
  linarith [Nat.cast_nonneg (α := ℝ) m]

end LGT.Winding
