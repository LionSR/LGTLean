/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FermionElimination.TorusOrder

/-!
# Elimination of fermionic matter: the strings of the square lattice on a torus

The transformed meson terms `mestr` of Zohar and Cirac (arXiv:1805.05347, `mes0` and `mestr`,
lines 303–316, Fig. 2e) on the square lattice `LGT.squareTorus L` with the order `h, v, h', v'`
of `LGT.FermionElimination.torusOrder`. Every vertex of the torus is a bulk vertex, so the closed
forms of the bulk hold for every straight string that does not wrap around the torus, of
`1 ≤ N < L` links:

* **to the right** in the row `b` from `x = (a, b)` to `y = (a + N, b)`:
  `Φ(ψ_x† U_1 ⋯ U_N ψ_y) Ω = -i^N ξ_𝓜 η_x† U_1 ⋯ U_N η_y Ω` with
  `ξ_𝓜 = ∏_{0 ≤ j < N} P_{up j} P_{hor j} · P_{down 0} P_{down N}`, `hor j`, `up j`, `down j` the
  left, upper and lower links at `(a + j, b)` (`LGT.FermionElimination.Setup.globalConj_torusMeson`,
  the source's `mestr`);
* **up** in the column `a` from `(a, b)` to `(a, b + N)`: the coefficient `-i^N` and
  `ξ = ∏_{0 ≤ j < N} P_{left j} P_{ver j}`, `ver j` and `left j` the lower and left links at
  `(a, b + j)` (`LGT.FermionElimination.Setup.globalConj_torusVertMeson`);
* **to the left** and **down**, with matrices `W` on the links: the coefficient `i^N` and the sign
  factors of the strings to the right and up between the same vertices
  (`LGT.FermionElimination.Setup.globalConj_torusLeftMeson`,
  `LGT.FermionElimination.Setup.globalConj_torusDownMeson`).

The source draws the square lattice in the bulk and does not discuss periodic boundary conditions;
the statements on the torus are an extension, and those for strings up, to the left and down are
extensions of the source as on the rectangle (line 304). Recorded in
`docs/paper-gaps/zc18_bulk_sign_factors.tex`.

## Main results

* `LGT.FermionElimination.Setup.globalConj_torusMeson` — `mestr` on the torus.
* `LGT.FermionElimination.Setup.globalConj_torusVertMeson` — the transformed string up.
* `LGT.FermionElimination.Setup.globalConj_torusLeftMeson`,
  `LGT.FermionElimination.Setup.globalConj_torusDownMeson` — the strings to the left and down.
-/

open Matrix

noncomputable section

namespace LGT

/-- The link to the left of `(a + (j + 1), b)` is the link to the right of `(a + j, b)`. -/
theorem torusLeft_natCast_succ {L : ℕ} (a b : ZMod L) (j : ℕ) :
    torusLeft (a + ((j + 1 : ℕ) : ZMod L), b) = ((a + j, b), false) := by
  push_cast
  rw [← add_assoc, torusLeft_add_one]

/-- The link down from `(a, b + (j + 1))` is the link up from `(a, b + j)`. -/
theorem torusDown_natCast_succ {L : ℕ} (a b : ZMod L) (j : ℕ) :
    torusDown (a, b + ((j + 1 : ℕ) : ZMod L)) = ((a, b + j), true) := by
  push_cast
  rw [← add_assoc, torusDown_add_one]

/-- Residues of natural numbers below `L` are distinct. -/
private theorem eq_of_natCast_eq_of_lt {L i j : ℕ} (hi : i < L) (hj : j < L)
    (h : (i : ZMod L) = j) : i = j := by
  rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h

namespace FermionElimination

namespace Setup

variable {L : ℕ} [Fact (1 < L)] {R : Type*} [Ring R] [Algebra ℂ R] (S : Setup (torusOrder L) R)
  {k : Type*} [Fintype k] [DecidableEq k]

/-- **`mestr` on the torus.** For the horizontal string of `1 ≤ N < L` links in the row `b` from
`x = (a, b)` to `y = (a + N, b)`, `Φ(ψ_x† U_1 ⋯ U_N ψ_y) Ω = -i^N ξ_𝓜 η_x† U_1 ⋯ U_N η_y Ω` with
`η_x† = ψ_x† c_x`, `η_y = c_y ψ_y` and `ξ_𝓜 = ∏_{0 ≤ j < N} P_{up j} P_{hor j} · P_{down 0}
P_{down N}` (Fig. 2e): `hor j`, `up j` and `down j` the left, upper and lower links at
`(a + j, b)`. Source: arXiv:1805.05347, `mes0` and `mestr`, lines 303–316, Fig. 2e. -/
theorem globalConj_torusMeson {a b : ZMod L} {N : ℕ} (hN : N ≠ 0) (hNL : N < L)
    {U : _ → Matrix k k R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j)) {ψd ψ : k → R}
    (hψ : ∀ i, S.AnticommutesWithModes (ψd i) ∧ S.AnticommutesWithModes (ψ i) ∧
      ∀ ℓ, Commute (ψd i) (S.P ℓ) ∧ Commute (ψ i) (S.P ℓ))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range N).map fun j : ℕ ↦ U ((a + j, b), false)).prod *ᵥ ψ)) * Ω =
      (-(Complex.I ^ N)) • (xiMeson S.P (fun j ↦ torusLeft (a + j, b))
          (fun j ↦ torusUp (a + j, b)) (fun j ↦ torusDown (a + j, b)) N *
        ((fun i ↦ ψd i * S.c (a, b)) ⬝ᵥ
          (((List.range N).map fun j : ℕ ↦ U ((a + j, b), false)).prod *ᵥ
            fun i ↦ S.c (a + N, b) * ψ i))) * Ω := by
  have h := S.globalConj_meson (hor := fun j ↦ torusLeft (a + j, b))
    (up := fun j ↦ torusUp (a + j, b)) (down := fun j ↦ torusDown (a + j, b))
    (z := fun j ↦ (a + j, b)) hN
    (fun i hi j hj ↦ ⟨fun h ↦ eq_of_natCast_eq_of_lt (L := L) (by omega) (by omega) (by
        simpa [torusLeft] using h), by simp [torusLeft], by simp [torusLeft, torusDown]⟩)
    (fun j _ ↦ by
      rw [torusLeft_natCast_succ]
      exact ⟨rfl, by push_cast; rw [add_assoc]⟩)
    (fun j _ ↦ by rw [torusOrder_links, torusLeft_natCast_succ]) (B := [_, _])
    (by rw [torusOrder_links]; rfl) hU hψ hΩ
  simpa only [torusLeft_natCast_succ, Nat.cast_zero, add_zero] using h

/-- **The transformed string up on the torus.** For the vertical string of `1 ≤ N < L` links in
the column `a` from `x = (a, b)` to `y = (a, b + N)`,
`Φ(ψ_x† U_1 ⋯ U_N ψ_y) Ω = -i^N ξ η_x† U_1 ⋯ U_N η_y Ω` with
`ξ = ∏_{0 ≤ j < N} P_{left j} P_{ver j}`: `ver j` and `left j` the lower and left links at
`(a, b + j)`. An extension of the source (line 304). Source: arXiv:1805.05347, `Urtrans` and
`sgnfactors` (lines 244–255), `mes0` and `mestr` (lines 303–316). -/
theorem globalConj_torusVertMeson {a b : ZMod L} {N : ℕ} (hN : N ≠ 0) (hNL : N < L)
    {U : _ → Matrix k k R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j)) {ψd ψ : k → R}
    (hψ : ∀ i, S.AnticommutesWithModes (ψd i) ∧ S.AnticommutesWithModes (ψ i) ∧
      ∀ ℓ, Commute (ψd i) (S.P ℓ) ∧ Commute (ψ i) (S.P ℓ))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range N).map fun j : ℕ ↦ U ((a, b + j), true)).prod *ᵥ ψ)) * Ω =
      (-(Complex.I ^ N)) • (xiVertMeson S.P (fun j ↦ torusDown (a, b + j))
          (fun j ↦ torusLeft (a, b + j)) N *
        ((fun i ↦ ψd i * S.c (a, b)) ⬝ᵥ
          (((List.range N).map fun j : ℕ ↦ U ((a, b + j), true)).prod *ᵥ
            fun i ↦ S.c (a, b + N) * ψ i))) * Ω := by
  have h := S.globalConj_vertMeson (ver := fun j ↦ torusDown (a, b + j))
    (right := fun j ↦ torusRight (a, b + j)) (left := fun j ↦ torusLeft (a, b + j))
    (z := fun j ↦ (a, b + j)) hN
    (fun i hi j hj h ↦ eq_of_natCast_eq_of_lt (L := L) (by omega) (by omega) (by
        simpa [torusDown] using h))
    (fun j _ ↦ by
      rw [torusDown_natCast_succ]
      exact ⟨rfl, by push_cast; rw [add_assoc]⟩)
    (fun j _ ↦ by rw [torusOrder_links, torusDown_natCast_succ]) (B := [_, _, _])
    (by rw [torusOrder_links]; rfl) hU hψ hΩ
  simpa only [torusDown_natCast_succ, Nat.cast_zero, add_zero] using h

/-- **The transformed string to the left on the torus.** For the horizontal string of
`1 ≤ N < L` links in the row `b` from `x = (a + N, b)` to the left to `y = (a, b)`, with matrices
`W` on the links (the adjoint link variables in the source),
`Φ(ψ_x† W_N ⋯ W_1 ψ_y) Ω = i^N ξ_𝓜 η_x† W_N ⋯ W_1 η_y Ω`, with `ξ_𝓜` the sign factor of the
string to the right from `y` to `x` as in `LGT.FermionElimination.Setup.globalConj_torusMeson`.
An extension of the source (line 304). Source: arXiv:1805.05347, `Urtrans` and `sgnfactors`
(lines 244–255), `mes0` and `mestr` (lines 303–316). -/
theorem globalConj_torusLeftMeson {a b : ZMod L} {N : ℕ} (hN : N ≠ 0) (hNL : N < L)
    {W : _ → Matrix k k R}
    (hW : ∀ ℓ i j, IsLinkOp S.P ℓ (W ℓ i j) ∧ S.CommutesWithModes (W ℓ i j)) {ψd ψ : k → R}
    (hψ : ∀ i, S.AnticommutesWithModes (ψd i) ∧ S.AnticommutesWithModes (ψ i) ∧
      ∀ ℓ, Commute (ψd i) (S.P ℓ) ∧ Commute (ψ i) (S.P ℓ))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range N).reverse.map fun j : ℕ ↦
        W ((a + j, b), false)).prod *ᵥ ψ)) * Ω =
      Complex.I ^ N • (xiMeson S.P (fun j ↦ torusLeft (a + j, b))
          (fun j ↦ torusUp (a + j, b)) (fun j ↦ torusDown (a + j, b)) N *
        ((fun i ↦ ψd i * S.c (a + N, b)) ⬝ᵥ
          (((List.range N).reverse.map fun j : ℕ ↦ W ((a + j, b), false)).prod *ᵥ
            fun i ↦ S.c (a, b) * ψ i))) * Ω := by
  have : NeZero L := ⟨by have := (Fact.out : 1 < L); omega⟩
  have h := S.globalConj_leftMeson (hor := fun j ↦ torusLeft (a + j, b))
    (up := fun j ↦ torusUp (a + j, b)) (down := fun j ↦ torusDown (a + j, b))
    (z := fun j ↦ (a + j, b)) hN
    (fun i hi j hj h ↦ eq_of_natCast_eq_of_lt (L := L) (by omega) (by omega) (by
        simpa [torusLeft] using h))
    (fun j _ ↦ by
      rw [torusLeft_natCast_succ]
      exact ⟨rfl, by push_cast; rw [add_assoc]⟩)
    (fun j _ ↦ by rw [torusOrder_links, torusLeft_natCast_succ]) (B := [_, _])
    (by rw [torusOrder_links]; rfl) hW hψ hΩ
  simpa only [torusLeft_natCast_succ, Nat.cast_zero, add_zero] using h

/-- **The transformed string down on the torus.** For the vertical string of `1 ≤ N < L` links in
the column `a` from `x = (a, b + N)` down to `y = (a, b)`, with matrices `W` on the links,
`Φ(ψ_x† W_N ⋯ W_1 ψ_y) Ω = i^N ξ η_x† W_N ⋯ W_1 η_y Ω`, with `ξ` the sign factor of the string up
from `y` to `x` as in `LGT.FermionElimination.Setup.globalConj_torusVertMeson`. An extension of
the source (line 304). Source: arXiv:1805.05347, `Urtrans` and `sgnfactors` (lines 244–255),
`mes0` and `mestr` (lines 303–316). -/
theorem globalConj_torusDownMeson {a b : ZMod L} {N : ℕ} (hNL : N < L) {W : _ → Matrix k k R}
    (hW : ∀ ℓ i j, IsLinkOp S.P ℓ (W ℓ i j) ∧ S.CommutesWithModes (W ℓ i j)) {ψd ψ : k → R}
    (hψ : ∀ i, S.AnticommutesWithModes (ψd i) ∧ S.AnticommutesWithModes (ψ i) ∧
      ∀ ℓ, Commute (ψd i) (S.P ℓ) ∧ Commute (ψ i) (S.P ℓ))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range N).reverse.map fun j : ℕ ↦
        W ((a, b + j), true)).prod *ᵥ ψ)) * Ω =
      Complex.I ^ N • (xiVertMeson S.P (fun j ↦ torusDown (a, b + j))
          (fun j ↦ torusLeft (a, b + j)) N *
        ((fun i ↦ ψd i * S.c (a, b + N)) ⬝ᵥ
          (((List.range N).reverse.map fun j : ℕ ↦ W ((a, b + j), true)).prod *ᵥ
            fun i ↦ S.c (a, b) * ψ i))) * Ω := by
  have : NeZero L := ⟨by have := (Fact.out : 1 < L); omega⟩
  have h := S.globalConj_downMeson (L := N) (ver := fun j ↦ torusDown (a, b + j))
    (right := fun j ↦ torusRight (a, b + j)) (left := fun j ↦ torusLeft (a, b + j))
    (z := fun j ↦ (a, b + j))
    (fun i hi j hj h ↦ eq_of_natCast_eq_of_lt (L := L) (by omega) (by omega) (by
        simpa [torusDown] using h))
    (fun j _ ↦ by
      rw [torusDown_natCast_succ]
      exact ⟨rfl, by push_cast; rw [add_assoc]⟩)
    (fun j _ ↦ by rw [torusOrder_links, torusDown_natCast_succ]) (B := [_, _, _])
    (by rw [torusOrder_links]; rfl) hW hψ hΩ
  simpa only [torusDown_natCast_succ, Nat.cast_zero, add_zero] using h

end Setup

end FermionElimination

end LGT

end
