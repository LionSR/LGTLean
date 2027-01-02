/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.LongRangeEntanglement
import LGTLean.Examples.Z2Square.MacroscopicOrder

/-!
# The overlap of low states of the toric code with outputs of circuits

Consider the toric code in two fields on the `L × L` torus, in a rectangle of fields below the
critical value, with four low states `ψ_i` (`LGT.Z2.IsLowStates`). Let `U` be a circuit of depth
`D`, each layer being a product of commuting unitary gates on squares of side `s`
(`LGT.Z2.IsCircuit`), and let `Ω` be a product state of the links. We prove: for every `δ > 0`
there are `K` and `N` such that for `L ≥ N`, `K D s ≤ L`, every unit vector `χ` in the span of the
`ψ_i`, and all such `U` and `Ω`

`|⟨U Ω, χ⟩|² ≤ δ`.

So a circuit that reaches a fixed overlap with some low state must have `D s` of order `L`. The
constants are the same for all fields of the rectangle, both signs included, and for the rectangle
with the two fields exchanged. The circuit acts on the links only, without auxiliary qubits.

By `LGT.Z2.square_fidelity_bound` the overlap is at most `1 - (r/L)² + 32ε` if the states are
indistinguishable up to `ε` on squares of side `r + 2Ds`. Taking `r = (1 - 1/k) L` approximately,
where the error is exponentially small (`LGT.Z2.HasSquareBand`), one obtains the bound `4/k` up to
an exponentially small term. The argument with one local test is that of arXiv:quant-ph/0603121,
lines 285–318.

## Main definitions

* `LGT.Z2.HasCircuitFidelityLE`: the bound for the overlap.

## Main results

* `LGT.Z2.HasSquareBand.circuit_fidelity`, `LGT.Z2.exists_linear_circuit_bound`.
-/

open Finset ManyBody Filter

noncomputable section

namespace LGT.Z2

open GroupElement Ising

private theorem exists_test_side {L R k : ℕ} (hk : 2 ≤ k) (hR : 4 * k * R ≤ L) (hp : 0 < R) :
    ∃ r : ℕ, r ≤ L ∧ L ≤ k * (L - (r + 2 * R)) ∧ k * (L - r) ≤ 2 * L := by
  let d := L / k + 1 + 2 * R
  have hd : k * d ≤ 2 * L := by
    have h₀ := Nat.mul_div_le L k
    unfold d
    nlinarith [Nat.mul_le_mul_left k hp]
  have h : d ≤ L :=
    Nat.le_of_mul_le_mul_left (hd.trans (Nat.mul_le_mul_right _ hk)) (by omega)
  refine ⟨L - d, Nat.sub_le .., ?_, by rwa [Nat.sub_sub_self h]⟩
  have h1 := Nat.lt_mul_div_succ L (show 0 < k by omega)
  have cancel (t : ℕ) (ht : t + 2 * R ≤ L) : L - (L - (t + 2 * R) + 2 * R) = t := by
    omega
  have he : L - (L - d + 2 * R) = L / k + 1 := cancel _ h
  rw [he]
  exact h1.le

private theorem area_bound {L r k : ℕ} [NeZero L] (hr : r ≤ L) (hd : k * (L - r) ≤ 2 * L)
    {F ε : ℝ} (hf : (r : ℝ) ^ 2 ≤ L ^ 2 * (1 - F + ε)) :
    k * F ≤ 4 + k * ε := by
  have h : (k : ℝ) * (L - (r : ℝ)) ≤ 2 * L := by
    have h' : (k : ℝ) * ((L - r : ℕ) : ℝ) ≤ 2 * L := by exact_mod_cast hd
    rwa [Nat.cast_sub hr] at h'
  have hL : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hL)
  linarith only [mul_le_mul_of_nonneg_left h hL.le,
    mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) k),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg ((L : ℝ) - r))]

/-- On the `L × L` torus there are four orthonormal low states such that every unit vector `χ` of
their span satisfies `|⟨U Ω, χ⟩|² ≤ δ` for every circuit `U` of depth `D` with gates of side `s`,
`K D s ≤ L`, and every product state `Ω`. -/
def HasCircuitFidelityLE (L : ℕ) [NeZero L] (κ b J h g : ℝ) (K : ℕ) (δ : ℝ) : Prop :=
  ∃ ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
    IsLowStates L κ b J h 1 g g ψ ∧
    ∀ χ ∈ Submodule.span ℂ (Set.range ψ), ∑ g, ‖linkFun χ g‖ ^ 2 = 1 →
      ∀ s D : ℕ, K * (D * s) ≤ L → ∀ U Ω, IsCircuit s D U → IsProductState Ω →
        ‖stateInner L (U Ω) χ‖ ^ 2 ≤ δ

/-- Let four low states be indistinguishable on macroscopic squares (`HasSquareBand`), let `k ≥ 2`
and `8k ≤ L`, and let `L` be at least `size k`. If `4/k + 128 e^{-c_k L} ≤ δ`, then the squared
overlap is at most `δ` for all circuits with `8k D s ≤ L`. -/
theorem HasSquareBand.circuit_fidelity {L : ℕ} [NeZero L] {κ b J h g : ℝ}
    {c : ℕ → ℝ} {size : ℕ → ℕ} (H : HasSquareBand L κ b J h g c size 0)
    {k : ℕ} (hk : 2 ≤ k) (hsize : size k ≤ L) (hL : 8 * k ≤ L) {δ : ℝ}
    (hδ : 4 + k * (128 * Real.exp (-(c k * L))) ≤ k * δ) :
    HasCircuitFidelityLE L κ b J h g (8 * k) δ := by
  obtain ⟨ψ, hlow, htest⟩ := H
  refine ⟨ψ, hlow, fun χ hχ hχ1 s D hD U Ω hU hΩ ↦ ?_⟩
  obtain ⟨W, hW, rfl⟩ := hΩ.exists_layer one_pos
  obtain ⟨r, hr, hfit, hd⟩ := exists_test_side hk
    (show 4 * k * (1 + D * s) ≤ L by linarith) (by omega)
  have h := square_fidelity_bound hr (ε := 4 * Real.exp (-(c k * L))) hlow.1
    (fun v O hO hnorm ↦ by
      simpa only [one_mul] using htest k hsize (r + 2 * (1 + D * s)) hfit
        v O hO 1 zero_le_one hnorm)
    (hU.spreads.mul hW.spreads) hχ hχ1
  have ha := area_bound hr hd h
  have hp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  apply le_of_mul_le_mul_left _ hp
  exact ha.trans (by linarith only [hδ])

/-- Let `l` be the critical value of the `ℤ₂` gauge theory and `0 < a < l |β|`, `J > 0`. There are
`h₀, g > 0` such that for every `δ > 0` there are `K` and `N` with the following property: for all
`L ≥ N` and `|κ| ≤ a`, `|h| ≤ h₀` the squared overlap of every low state with the output of a
circuit with `K D s ≤ L` on a product state is at most `δ`, at the couplings `(κ, 2|β|, J, h)` and
at `(h, J, 2|β|, κ)`. -/
theorem exists_linear_circuit_bound : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
      (a < l * |β| → ∀ J : ℝ, 0 < J → ∃ h₀ > 0, ∃ g > 0,
        ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, 0 < K ∧ ∃ N : ℕ,
          ∀ (L : ℕ) [NeZero L], N ≤ L → ∀ κ h : ℝ, |κ| ≤ a → |h| ≤ h₀ →
            HasCircuitFidelityLE L κ (2 * |β|) J h g K δ ∧
            HasCircuitFidelityLE L h J (2 * |β|) κ g K δ) := by
  obtain ⟨l, hl, H⟩ := exists_macroscopicLocalOrder_axes
  refine ⟨l, hl, fun ha hβ ↦ ⟨(H ha hβ).1, fun hlt J hJ ↦ ?_⟩⟩
  obtain ⟨h₀, hh₀, g, hg, L₀, c, size, hc, hband⟩ := (H ha hβ).2 hlt J hJ
  refine ⟨h₀, hh₀, g, hg, fun δ hδ ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / δ)
  let k := m + 2
  have hk : 2 ≤ k := by unfold k; omega
  have hε : 4 < k * δ := (div_lt_iff₀ hδ).mp
    (hm.trans_le (Nat.cast_le.mpr (by unfold k; omega)))
  have ht := ((tendsto_nat_pow_mul_exp_neg 0 (hc k)).const_mul 128).const_mul (k : ℝ)
  simp only [pow_zero, one_mul, mul_zero] at ht
  obtain ⟨M, hM⟩ := eventually_atTop.mp (ht.eventually_le_const (sub_pos.mpr hε))
  refine ⟨8 * k, by omega, max L₀ (max M (max (size k) (8 * k))), ?_⟩
  intro L _ hL κ h hκ hh
  have h1 := hM L (by omega)
  obtain ⟨B, B'⟩ := hband L (by omega) κ h hκ hh
  have h2 : 4 + k * (128 * Real.exp (-(c k * L))) ≤ k * δ := by linarith
  exact ⟨B.circuit_fidelity hk (by omega) (by omega) h2,
    B'.circuit_fidelity hk (by omega) (by omega) h2⟩

end LGT.Z2
