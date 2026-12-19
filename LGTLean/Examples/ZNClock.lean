/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.AbelianFlux
import Mathlib.Analysis.Complex.Basic

/-!
# Example: the `ℤ_N` clock and shift operators

The review of Zohar, Cirac and Reznik describes the `ℤ_N` link by two unitary operators `P` and
`Q` with `P^N = Q^N = 1` and `P† Q P = e^{iδ} Q`, `δ = 2π/N`: `P |m⟩ = e^{imδ} |m⟩` is the
clock operator and `Q |m⟩ = |m - 1⟩` the cyclic shift. The Gauss law at a vertex is
`G_n = ∏_{outgoing} P† ∏_{incoming} P`, and the Hamiltonian is
`-λ/2 Σ (P + P†) - 1/2 Σ_□ (Q₁ Q₂ Q₃† Q₄† + h.c.)`.

This file identifies these operators with the `ℤ_N` link of the library
(`LGT.AbelianFlux.zmodLink`), whose flux basis is the eigenbasis of `P`. For a gauge group `G`, a
character `c` with `c^N = 1` and an element `g₀` with `c(g₀) = ω`:

* `P` is the right translation by `g₀` and `P⁻¹` the left translation by `g₀`, so
  `G_n = ∏_{outgoing} P† ∏_{incoming} P` is the gauge transformation at `n` by `g₀`, with the left
  translation on outgoing links and the right one on incoming links, as in the library;
* `Q` is the reverse link variable `Urev`, the inverse of the link variable `U`; since the
  group is abelian, the plaquette term `Q₁ Q₂ Q₃† Q₄†` is the Wilson loop of the reversed
  plaquette, and with its Hermitian conjugate it gives the same Hamiltonian;
* `P^N = Q^N = 1` and `P⁻¹ Q P = ω Q`; for `ω = e^{2πi/N}` this is the `ℤ_N` algebra of the
  source, and `P |m⟩ = ω^m |m⟩`.

For `ℤ_N` itself take `G = ℤ_N`, `c` the character sending the generator to `ω`, and `g₀` the
generator.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, Section 2.2.2 (`ℤ_N`), lines 815–888.

## Main results

* `LGT.ZNClock.clock_single` — `P |m⟩ = c(g₀)^m |m⟩`.
* `LGT.ZNClock.clock_pow`, `LGT.ZNClock.shift_pow` — `P^N = Q^N = 1`.
* `LGT.ZNClock.clockInv_mul_shift_mul_clock` — `P⁻¹ Q P = c(g₀) Q`.
* `LGT.ZNClock.shift_eq_Urev`, `LGT.ZNClock.clock_eq_right`, `LGT.ZNClock.clockInv_eq_left` —
  the identification with the library's link.
-/

noncomputable section

namespace LGT

open AbelianFlux

namespace ZNClock

variable {G : Type*} [Group G] (N : ℕ) (c : G →* ℂˣ) (hcN : c ^ N = 1) (g₀ : G)

/-- The character of the flux `l` at `g`. -/
abbrev χ : Multiplicative (ZMod N) →* G →* ℂˣ :=
  zmodPairing N c hcN

/-- The clock operator `P`: the right translation by `g₀`. -/
def clock : Module.End ℂ (ZMod N →₀ ℂ) :=
  diagEnd (fluxChar (χ N c hcN) g₀)

/-- `P⁻¹`: the left translation by `g₀`. -/
def clockInv : Module.End ℂ (ZMod N →₀ ℂ) :=
  diagEnd (fluxChar (χ N c hcN) g₀⁻¹)

/-- The shift operator `Q |m⟩ = |m - 1⟩`. -/
def shift : Module.End ℂ (ZMod N →₀ ℂ) :=
  lower 1

theorem zmodPairing_natCast (v : ℕ) :
    zmodPairing N c hcN (Multiplicative.ofAdd (v : ZMod N)) = c ^ v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Nat.cast_succ, ofAdd_add, map_mul, ih, zmodPairing_one, pow_succ]

theorem zmodPairing_ofAdd [NeZero N] (l : ZMod N) :
    zmodPairing N c hcN (Multiplicative.ofAdd l) = c ^ l.val := by
  conv_lhs => rw [← ZMod.natCast_zmod_val l]
  exact zmodPairing_natCast N c hcN l.val

/-- `P |m⟩ = c(g₀)^m |m⟩`; for `c(g₀) = e^{2πi/N}` this is `P |m⟩ = e^{imδ} |m⟩`. Source:
arXiv:1503.02312v2, line 838. -/
theorem clock_single [NeZero N] (l : ZMod N) (a : ℂ) :
    clock N c hcN g₀ (Finsupp.single l a) = Finsupp.single l ((c g₀ : ℂ) ^ l.val * a) := by
  simp [clock, diagEnd_single, fluxChar, zmodPairing_ofAdd]

/-- `Q |m⟩ = |m - 1⟩`. Source: arXiv:1503.02312v2, line 848. -/
theorem shift_single (l : ZMod N) (a : ℂ) :
    shift N (Finsupp.single l a) = Finsupp.single (l - 1) a :=
  lower_single _ _ _

/-- `P` is the right translation by `g₀` of the `ℤ_N` link. -/
theorem clock_eq_right :
    clock N c hcN g₀ = ((zmodLink N c hcN).right g₀ : Module.End ℂ (ZMod N →₀ ℂ)) :=
  rfl

/-- `P⁻¹` is the left translation by `g₀` of the `ℤ_N` link. -/
theorem clockInv_eq_left :
    clockInv N c hcN g₀ = ((zmodLink N c hcN).left g₀ : Module.End ℂ (ZMod N →₀ ℂ)) :=
  rfl

/-- `Q` is the reverse link variable of the `ℤ_N` link. -/
theorem shift_eq_Urev : shift N = (zmodLink N c hcN).Urev () () :=
  rfl

theorem clockInv_mul_clock : clockInv N c hcN g₀ * clock N c hcN g₀ = 1 := by
  rw [clockInv, clock, diagEnd_mul, ← fluxChar_mul, inv_mul_cancel, fluxChar_one, diagEnd_one]

theorem clock_mul_clockInv : clock N c hcN g₀ * clockInv N c hcN g₀ = 1 := by
  rw [clockInv, clock, diagEnd_mul, ← fluxChar_mul, mul_inv_cancel, fluxChar_one, diagEnd_one]

/-- **`P^N = 1`**. Source: arXiv:1503.02312v2, line 832. -/
theorem clock_pow : clock N c hcN g₀ ^ N = 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have : NeZero N := ⟨hN.ne'⟩
  refine Finsupp.lhom_ext fun l a ↦ ?_
  have hc : (c g₀ : ℂ) ^ N = 1 := by
    have := congrArg (fun φ : G →* ℂˣ ↦ ((φ g₀ : ℂˣ) : ℂ)) hcN
    simpa using this
  have h : ∀ k : ℕ, (clock N c hcN g₀ ^ k) (Finsupp.single l a) =
      Finsupp.single l (((c g₀ : ℂ) ^ l.val) ^ k * a) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, clock_single]
      ring_nf
  rw [h, ← pow_mul, mul_comm l.val N, pow_mul, hc, one_pow, one_mul, Module.End.one_apply]

/-- **`Q^N = 1`**. Source: arXiv:1503.02312v2, line 832. -/
theorem shift_pow : shift N ^ N = 1 := by
  refine Finsupp.lhom_ext fun l a ↦ ?_
  have h : ∀ k : ℕ, (shift N ^ k) (Finsupp.single l a) = Finsupp.single (l - k) a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, shift_single]
      congr 1
      push_cast
      ring
  rw [h, ZMod.natCast_self, sub_zero, Module.End.one_apply]

/-- **`P⁻¹ Q P = c(g₀) Q`**, the `ℤ_N` algebra `P† Q P = e^{iδ} Q` for `c(g₀) = e^{2πi/N}`.
Source: arXiv:1503.02312v2, line 832. -/
theorem clockInv_mul_shift_mul_clock :
    clockInv N c hcN g₀ * shift N * clock N c hcN g₀ = (c g₀ : ℂ) • shift N := by
  refine Finsupp.lhom_ext fun l a ↦ ?_
  simp only [clockInv, clock, shift, Module.End.mul_apply, diagEnd_single, lower_single,
    LinearMap.smul_apply, Finsupp.smul_single, smul_eq_mul]
  congr 1
  have h1 : fluxChar (χ N c hcN) g₀ l =
      fluxChar (χ N c hcN) g₀ (l - 1) * fluxChar (χ N c hcN) g₀ 1 := by
    rw [← fluxChar_add, sub_add_cancel]
  have h2 : fluxChar (χ N c hcN) g₀⁻¹ (l - 1) * fluxChar (χ N c hcN) g₀ (l - 1) = 1 := by
    rw [← Pi.mul_apply, ← fluxChar_mul, inv_mul_cancel, fluxChar_one, Pi.one_apply]
  have h3 : fluxChar (χ N c hcN) g₀ 1 = (c g₀ : ℂ) := by
    simp [fluxChar, zmodPairing_one]
  rw [h1, h3]
  linear_combination (c g₀ : ℂ) * a * h2

/-- The electric term `P + P⁻¹` is the function `c(g₀)^m + c(g₀)^{-m}` of the flux, which is
`2 cos(2πm/N)` for `c(g₀) = e^{2πi/N}`; it lies in the electric terms of the link. Source:
arXiv:1503.02312v2, line 864. -/
theorem clock_add_clockInv_mem_invariants :
    clock N c hcN g₀ + clockInv N c hcN g₀ ∈ (zmodLink N c hcN).invariants := by
  exact Subalgebra.add_mem _ (fluxOperator_mem_invariants _ _ _ _)
    (fluxOperator_mem_invariants _ _ _ _)

end ZNClock

end LGT

end
