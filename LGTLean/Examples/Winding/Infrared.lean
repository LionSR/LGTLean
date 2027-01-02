/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Winding.Dipoles
import LGTLean.Examples.Winding.TorusEmbedding

/-!
# An infrared bound for the twisted transverse-field Ising model

Let `ψ` be the normalized ground state of the transverse-field Ising model on the torus `(ℤ/L)²`
with coupling `a > 0`, field `b > 0` and periodic or antiperiodic boundary conditions in each
direction. Let `m_p` be the average of the spins over the square of side `n` at `p`, where
`2n ≤ L`. For every integer `r ≥ 1` and every direction `ν`

`⟨(m_0 - m_{n e_ν})²⟩_ψ ≤ 16/r + (b/a) r / (2n²) + 896 n²/L`.

With `r` proportional to `n` the first two terms are of order `1/n`. Side lengths may be odd, and
no order is assumed.

The ground state `ψ` is a trial state for the periodic model with an energy error at most `28aL`
(`LGT.Ising.signed_shifted_score_deficit`). Place about `(L/2n)²` pairs of adjacent squares on the
torus such that the corresponding flows have disjoint supports (`LGT.Block.exists_packed_flows`),
and apply the infrared bound for a family of observables (`LGT.Winding.sum_moment_le`), in which
the energy error occurs once. All pairs have the same second moment, by translation invariance,
and the error is divided by their number.

## Main results

* `LGT.Ising.signed_average_sub_sq_le`: the bound above.
-/

open LGT.GroupElement (sgn)
open Matrix Finset

noncomputable section

namespace LGT.Ising

open GroupElement Z2 Winding Block

local notation "ℤ₂" => Multiplicative (ZMod 2)
variable {L n r m : ℕ} [NeZero L] {s : Fin 2 → ℤˣ} {a b : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "ℰ" => (Fin 2 → ZMod L) × Fin 2
local notation "𝒮" => (Fin 2 → ZMod L) → ℤ₂
local notation "τ" => (fun g : ℤ₂ ↦ Multiplicative.ofAdd 1 * g)

private theorem unpack (ha : 0 < a) (hn : 0 < n) (hr : 0 < r)
    (hm : 0 < m) (hm' : L ≤ 4 * n * m) {d : ℝ}
    (h : a * (((m : ℝ) ^ 2 * d) / 2 - (m : ℝ) ^ 2 * (8 / (r : ℝ))) ≤
      28 * a * L + b / 2 * ((r : ℝ) / 32 * ((m : ℝ) ^ 2 * (16 / (n : ℝ) ^ 2)))) :
    d ≤ 16 / (r : ℝ) + (b / a) * r / (2 * (n : ℝ) ^ 2) + 896 * (n : ℝ) ^ 2 / L := by
  have hL := NeZero.pos L
  have h' : (L : ℝ) ≤ 4 * (n : ℝ) * m := by exact_mod_cast hm'
  have he : 56 * (L : ℝ) / (m : ℝ) ^ 2 ≤ 896 * (n : ℝ) ^ 2 / L := by
    field_simp
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) h' 2]
  refine le_trans ?_ (add_le_add_right he _)
  field_simp at h ⊢
  linarith only [h]

omit [NeZero L] in
private theorem coordinate_bound (hn : 0 < n) (hL : 2 * n ≤ L) (ν μ : Fin 2) :
    ((Pi.single ν (n : ZMod L) : 𝕍) μ).val ≤ n := by
  by_cases h : μ = ν
  · rw [h, Pi.single_eq_same, ZMod.val_natCast_of_lt (by omega)]
  simp [Pi.single_eq_of_ne h]

/-- Let `a, b > 0`, `0 < 2n ≤ L` and `r ≥ 1`. In the ground state with any signs at the seams, the
mean square of the difference of the averages of the spins over two adjacent squares of side `n`
is at most `16/r + (b/a) r/(2n²) + 896 n²/L`. -/
theorem signed_average_sub_sq_le (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (hL : 2 * n ≤ L) (hr : 0 < r) (ν : Fin 2) {i : 𝒮}
    (hi : ∀ j, (isHermitian_twistedMatrix (l := L) (torusSign s) a b).eigenvalues j ≤
      (isHermitian_twistedMatrix (torusSign s) a b).eigenvalues i) :
    (∑ x, (isHermitian_twistedMatrix (torusSign s) a b).eigenfunction i x ^ 2 *
      (average n 0 (sgn ∘ x) -
        average n (Pi.single ν (n : ZMod L)) (sgn ∘ x)) ^ 2) ≤
      16 / (r : ℝ) + (b / a) * r / (2 * (n : ℝ) ^ 2) + 896 * (n : ℝ) ^ 2 / L := by
  let ψ := (isHermitian_twistedMatrix (torusSign s) a b).eigenfunction i
  have hψ : ∑ x, ψ x ^ 2 = 1 := by
    simpa [ψ, sq] using (isHermitian_twistedMatrix (torusSign s) a b).sum_eigenfunction_mul i i
  obtain ⟨B, hB, he⟩ := signed_shifted_score_deficit s ha.le hb.le hi
  obtain ⟨m, p, hm, hm', hp, hd⟩ := exists_packed_flows hn hL ν
  let I := Fin 2 → Fin m
  let y : 𝕍 := Pi.single ν (n : ZMod L)
  let A (j : I) (x : 𝒮) :=
    average n (p j) (sgn ∘ x) - average n (p j + y) (sgn ∘ x)
  let F (u : I → ℝ) (e : ℰ) := ∑ j, u j * flow n n (p j) ν e
  have hc : (Fintype.card I : ℝ) = (m : ℝ) ^ 2 := by simp [I]
  have hA (j x) : |A j x| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (abs_average_sign hn _ x)
      (abs_average_sign hn _ x)).trans_eq (by norm_num))
  have hg (x) : ∑ v, ∑ j, (A j x - A j (flipSpin v x)) ^ 2 ≤
      (m : ℝ) ^ 2 * (16 / (n : ℝ) ^ 2) := by
    rw [sum_comm]
    exact (sum_le_sum (s := univ) (fun j _ ↦ sum_dipole_flip_sq hn (by omega : n ≤ L)
      (p j) (p j + y) x)).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul, hc])
  have ht := sum_moment_le ha.le hb.le (show Function.Involutive τ from by
    unfold Function.Involutive; decide) hB ψ hψ A hA hg F
    (dipole_field_reward hn (by omega) ν p hd) hr
  have ht' (j : I) : ∑ x, ψ x ^ 2 * A j x ^ 2 =
      ∑ x, ψ x ^ 2 * (average n 0 (sgn ∘ x) - average n y (sgn ∘ x)) ^ 2 := by
    exact sum_average_translate hb hi (p j) y (n := n) (fun μ ↦ by
      have hh := hp j μ
      have hy : (y μ).val ≤ n := coordinate_bound hn hL ν μ
      omega) (fun x z ↦ (x - z) ^ 2)
  rw [sum_congr rfl fun j _ ↦ ht' j, sum_const, card_univ, nsmul_eq_mul, hc] at ht
  exact unpack ha hn hr hm hm' (ht.trans (add_le_add_left he _))

end LGT.Ising
