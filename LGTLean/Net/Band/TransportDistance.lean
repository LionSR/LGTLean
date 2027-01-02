/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Band.TransportMeasurements

/-!
# Distinguishing states by local measurements after a local transport

Let `W 0, …, W N` be subspaces of a finite quantum system with sites `V`. For every `j < N` let a
unitary `exp (i ∑ i, D i)` map `W j` into `W (j + 1)` up to the relative error `ε`
(`LGT.Transfers`). Here the `D i` are Hermitian, supported on regions `S i ∋ i`, and of norm at most
`b`. At most `a` of the regions meet any given one (`ManyBody.near`). Let `d : V → ℕ` vary by at
most one in every `S i`, vanish on a region `X`, and let the region `Y` contain all sites with
`d ≤ r`.

Say that observables on a region distinguish the states of `W` by at most `η` if
`⟨x, B x⟩ - ⟨y, B y⟩ ≤ 2 η` for all unit vectors `x, y ∈ W` and all Hermitian `B` on this region
with `‖B‖ ≤ 1` (`ManyBody.HasDistinguishabilityLE`). If this holds for `W N`, `Y` and `η`, and
`N ε < 1`, then it holds for `W 0` and `X` with

`η + 2 |V| exp (2 a b e² N - r) + 4 N ε`.

The proof is the Lieb–Robinson argument of `LGTLean/Net/Band/TransportPropagation.lean` with the
weights `e^{1 - d i}`. Two sites whose regions meet have weights with a ratio of at most `e²`.
Compare arXiv:1102.0842, Theorem 4.5.

## Main results

* `LGT.weighted_near_sum_le`: the sum of the weights over the regions that meet `S i`.
* `LGT.distinguishability_le_of_transport_distance`: the bound above.
-/

open Matrix ManyBody Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

variable {V : Type*} [Fintype V] [DecidableEq V]
  {σ : V → Type*} [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
  {S : V → Finset V} {d : V → ℕ} {b : ℝ} {a : ℕ}

local notation "Mat" => Matrix (Config σ) (Config σ) ℂ

omit [Fintype V] [DecidableEq V] in
/-- If `d` varies by at most one in every region and at most `a` regions meet `S i`, then
`∑ b e^{1 - d j} ≤ a b e² e^{1 - d i}`, the sum over the `j` for which `S j` meets `S i`. -/
theorem weighted_near_sum_le [Finite V] (hS : ∀ i, i ∈ S i)
    (hd : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, d x ≤ d y + 1)
    (ha : ∀ i, (near S i).card ≤ a) (hb : 0 ≤ b) (i : V) :
    ∑ j ∈ near S i, b * Real.exp (1 - d j) ≤
      a * b * Real.exp 2 * Real.exp (1 - d i) := by
  have he (j : V) (hj : j ∈ near S i) :
      b * Real.exp (1 - d j) ≤ b * (Real.exp 2 * Real.exp (1 - d i)) := by
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp (mem_near.mp hj)
    rw [← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hb
    apply Real.exp_le_exp.mpr
    have h : (d i : ℝ) ≤ d j + 2 := by
      exact_mod_cast show d i ≤ d j + 2 by
        have := hd i i (hS i) x hx
        have := hd j x hx' j (hS j)
        omega
    linarith
  refine (sum_le_sum he).trans ?_
  rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
  gcongr
  exact ha i

/-- **Distinguishability after a transport with local generators.** Under the assumptions of this
file, with `N ε < 1`, `d = 0` on `X`, and `Y` containing all sites with `d ≤ r`: if the states of
`W N` are distinguished by observables on `Y` by at most `η`, then the states of `W 0` are
distinguished by observables on `X` by at most `η + 2 |V| exp (2 a b e² N - r) + 4 N ε`. -/
theorem distinguishability_le_of_transport_distance
    {N r : ℕ} {ε η : ℝ} {X Y : Finset V}
    {W : ℕ → Submodule ℂ (EuclideanSpace ℂ (Config σ))}
    (hε : 0 ≤ ε) (hsmall : N * ε < 1)
    (hS : ∀ i, i ∈ S i) (hd : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, d x ≤ d y + 1)
    (ha : ∀ i, (near S i).card ≤ a) (hb : 0 ≤ b)
    (hX : ∀ i ∈ X, d i = 0) (hY : ∀ i, d i ≤ r → i ∈ Y)
    (hstep : ∀ j < N, ∃ D : V → Mat, (∀ i, (D i).IsHermitian) ∧
      (∀ i, D i ∈ supportedOperators σ (S i)) ∧ (∀ i, ‖D i‖ ≤ b) ∧
      Transfers (hermitianUnitaryPath (∑ i, D i) 1) (W j) (W (j + 1)) ε)
    (hvis : HasDistinguishabilityLE (W N) (supportedOperators σ Y) η) :
    HasDistinguishabilityLE (W 0) (supportedOperators σ X)
      (η + 2 * Fintype.card V * Real.exp (2 * (a * b * Real.exp 2) * N - r) +
        4 * (N * ε)) := by
  rw [sub_eq_add_neg, Real.exp_add]
  refine distinguishability_le_of_transfers (ω := fun i ↦ Real.exp (1 - d i))
    hε hsmall hS (fun i ↦ (Real.exp_pos _).le) ?_ (Real.exp_pos _).le ?_
    (weighted_near_sum_le hS hd ha hb) hstep hvis
  · intro i hi
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp hi
    apply Real.one_le_exp_iff.mpr
    apply sub_nonneg.mpr
    have hm := hd i i (hS i) x hx
    rw [hX x hx', zero_add] at hm
    exact_mod_cast hm
  · intro i hi
    apply Real.exp_le_exp.mpr
    have h : (r : ℝ) + 1 ≤ d i := by
      exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge (mt (hY i) hi))
    linarith

end LGT
