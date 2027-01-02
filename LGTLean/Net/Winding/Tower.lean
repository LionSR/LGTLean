/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.Spectrum

/-!
# Low energy states from averages over squares in a twisted spin system

Consider a finite spin system with Hamiltonian `H`, simple ground state `ψ` and ground state
energy `E` (`LGT.Winding.IsFlipHamiltonian`), and a translation `T` with `T^L` equal to the global
spin flip `U`. Let `B_j` be the translates of the average of the spins over a square of side `n`.
They change by at most `2/n` under a translation, by squares adding up to at most `4/n²` under
single flips, and to at most `4/(Ln)` if the change is first averaged over the translates. Let
`‖B_0 ψ‖² ≥ d > 0` and `|ψ(τ_a x)| ≤ r |ψ(x)|`.

Let `M ≥ 1` with `2 n M³ ≤ L`, such that `L` has no divisor `k` with odd cofactor and
`dn/2 < k < M`; this is automatic for `M ≤ dn/2`. Then `H` has `m ≥ M/4 - 1` orthonormal excited
eigenstates, invariant under `U`, with energies at most

`E + 32 b r / (d² n²)`.

For `n⁴ ≤ L` this gives a number of states of order `n`, and in general of order
`min (n, (L/n)^{1/3})`. Levels are counted with multiplicity and the ground state is excluded. The
theorem is the counting inequality `LGT.Winding.TwistedOrbit.count` with the threshold `q = d²/M`.

## Main results

* `LGT.Winding.exists_tower_of_square`: the excited states.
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

/-- Let `H` be a Hamiltonian with the properties `IsFlipHamiltonian` and let `B_j` be a twisted
orbit with the bounds of an average over a square of side `n`. Let `M ≥ 1`, `2 n M³ ≤ L`, and let
every divisor `k > dn/2` of `L` with odd cofactor satisfy `M ≤ k`. Then there are `m ≥ M/4 - 1`
orthonormal eigenvectors of `H`, invariant under the global flip, with energies in
`(E, E + 32 b r / (d² n²)]`. -/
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
