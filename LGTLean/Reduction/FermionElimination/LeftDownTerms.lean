/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FermionElimination.GlobalTerms

/-!
# Elimination of fermionic matter: strings to the left and down in the bulk

For the order right, up, left, down (`h, v, h', v'`) of the links at every vertex and links
pointing right and up, `LGT.FermionElimination.Setup.globalConj_meson` (`mestr`) and
`LGT.FermionElimination.Setup.globalConj_vertMeson` give the transformed strings to the right
and up in the bulk, with the coefficient `-i^L` and the sign factors `ξ_𝓜`
(`LGT.FermionElimination.xiMeson`, Fig. 2e) and `∏_j P_{left j} P_{ver j}`
(`LGT.FermionElimination.xiVertMeson`). This file gives the closed forms for the strings to the
left and down.

A string to the left from `x` to `y` follows backwards the links of the string to the right from
`y` to `x`. The sign factor `ξ_ℓ` of `Urtrans` depends on the link `ℓ` only, not on the
direction in which it is followed, and the operators `P` commute, so the sign factor of the
string is that of the string to the right with the same links: `ξ_𝓜` with the vertices numbered
from the left, the upper and left links at every vertex of the string except the rightmost one
`x`, and the lower links at its two ends. Likewise a string down from `x` to `y` carries the sign
factor of the string up from `y` to `x`: the left and lower links at every vertex except the
uppermost one `x`. The coefficient is `i^L` instead of `-i^L`: the `L` links are followed
backwards, and at every inner vertex the incoming link comes before the outgoing one in the
order, so no sign changes arise from collecting the sign factors
(`LGT.FermionElimination.Setup.globalConj_reversedString_of_order`).

With `W = U†` the string to the left from `z_L` to `z_0` is the Hermitian conjugate
`ψ_{z_L}† U_L† ⋯ U_1† ψ_{z_0}` of the horizontal meson `ψ_{z_0}† U_1 ⋯ U_L ψ_{z_L}` (`mes0`).

The source states `mestr` for the horizontal meson to the right only, and says that mesons
"transform similarly to the plaquette and link interactions" (line 304); the strings to the left
and down are an extension of the source, recorded in `docs/paper-gaps/zc18_bulk_sign_factors.tex`.

Source: Zohar and Cirac, arXiv:1805.05347, `Urtrans` and `sgnfactors` (lines 244–255), `etadef`
(line 267), `mes0` and `mestr` (lines 303–316), line 304, and Fig. 2a, 2e.

## Main results

* `LGT.FermionElimination.Setup.globalConj_leftMeson` — the transformed string to the left, with
  the sign factor `ξ_𝓜` and the coefficient `i^L`.
* `LGT.FermionElimination.Setup.globalConj_downMeson` — the transformed string down, with the
  sign factor `∏_j P_{left j} P_{ver j}` and the coefficient `i^L`.
-/

noncomputable section

namespace LGT

namespace FermionElimination

namespace Setup

open Matrix

variable {V E : Type*} {Λ : Lattice V E} {O : LinkOrder Λ} {R : Type*} [Ring R] [Algebra ℂ R]
  (S : Setup O R) {n : Type*} [Fintype n] [DecidableEq n]

/-- **The transformed string to the left under `𝒰` in the bulk.** For the order `h, v, h', v'`,
number the vertices of a horizontal string of `L ≥ 1` links from the left as in
`LGT.FermionElimination.Setup.globalConj_meson`: `hor j` is the link from `z_{j-1}` to `z_j`,
`hor 0` the link to the left of `z_0`, and `up j`, `down j` are the upper and lower link at `z_j`.
For the string from `x = z_L` to the left to `y = z_0`, with matrices `W` on the links (the
adjoint link variables `U†` in the source),
`Φ(ψ_x† W_L ⋯ W_1 ψ_y) Ω = i^L ξ_𝓜 η_x† W_L ⋯ W_1 η_y Ω`, with `η_x† = ψ_x† c_x`,
`η_y = c_y ψ_y` (`etadef`) and `ξ_𝓜 = ∏_{0 ≤ j < L} P_{up j} P_{hor j} · P_{down 0} P_{down L}`
the sign factor of the string to the right from `y` to `x` (Fig. 2e): the upper and left links at
every vertex of the string except `x`, and the lower links at its ends. The coefficient is the
opposite of the `-i^L` of `mestr`.

The source treats the horizontal meson to the right only (`mestr`, lines 303–316); the string to
the left is an extension of the source (line 304). Source: arXiv:1805.05347, `Urtrans` and
`sgnfactors` (lines 244–255), `etadef` (line 267), `mes0` and `mestr` (lines 303–316). -/
theorem globalConj_leftMeson [Fintype V] {hor up down : ℕ → E} {z : ℕ → V} {L : ℕ} (hL : L ≠ 0)
    (h : O.IsHorString hor up down z L) (hdist : ∀ i ≤ L, ∀ j ≤ L, hor i = hor j → i = j)
    {W : E → Matrix n n R}
    (hW : ∀ ℓ i j, IsLinkOp S.P ℓ (W ℓ i j) ∧ S.CommutesWithModes (W ℓ i j)) {ψd ψ : n → R}
    (hψ : ∀ m, S.AnticommutesWithModes (ψd m) ∧ S.AnticommutesWithModes (ψ m) ∧
      ∀ ℓ, Commute (ψd m) (S.P ℓ) ∧ Commute (ψ m) (S.P ℓ))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range L).reverse.map fun j ↦ W (hor (j + 1))).prod *ᵥ ψ)) * Ω =
      Complex.I ^ L • (xiMeson S.P hor up down L *
        ((fun m ↦ ψd m * S.c (z L)) ⬝ᵥ
          (((List.range L).reverse.map fun j ↦ W (hor (j + 1))).prod *ᵥ
            fun m ↦ S.c (z 0) * ψ m))) * Ω := by
  classical
  rw [S.globalConj_reversedString_of_order h.ends (h.injective hdist) h.order
    (W := fun j ↦ W (hor (j + 1))) (fun j _ ↦ hW _) hψ hΩ, h.prod_xiLinks S.parity hL,
    smul_mul_assoc]

/-- **The transformed string down under `𝒰` in the bulk.** For the order `h, v, h', v'`, number
the vertices of a vertical string of `L ≥ 1` links from below as in
`LGT.FermionElimination.Setup.globalConj_vertMeson`: `ver j` is the link from `z_{j-1}` up to
`z_j`, `ver 0` the link below `z_0`, and `right j`, `left j` are the right and left link at
`z_j`. For the string from `x = z_L` down to `y = z_0`, with matrices `W` on the links (the
adjoint link variables `U†` in the source),
`Φ(ψ_x† W_L ⋯ W_1 ψ_y) Ω = i^L ξ η_x† W_L ⋯ W_1 η_y Ω`, with `η_x† = ψ_x† c_x`,
`η_y = c_y ψ_y` (`etadef`) and `ξ = ∏_{0 ≤ j < L} P_{left j} P_{ver j}`
(`LGT.FermionElimination.xiVertMeson`) the sign factor of the string up from `y` to `x`: the left
and lower links at every vertex of the string except `x`. The coefficient is the opposite of
the `-i^L` of `mestr`.

The source treats the horizontal meson to the right only (`mestr`, lines 303–316); the string
down is an extension of the source (line 304). Source: arXiv:1805.05347, `Urtrans` and
`sgnfactors` (lines 244–255), `etadef` (line 267), `mes0` and `mestr` (lines 303–316). -/
theorem globalConj_downMeson [Fintype V] {ver right left : ℕ → E} {z : ℕ → V} {L : ℕ}
    (h : O.IsVertString ver right left z L) (hdist : ∀ i ≤ L, ∀ j ≤ L, ver i = ver j → i = j)
    {W : E → Matrix n n R}
    (hW : ∀ ℓ i j, IsLinkOp S.P ℓ (W ℓ i j) ∧ S.CommutesWithModes (W ℓ i j)) {ψd ψ : n → R}
    (hψ : ∀ m, S.AnticommutesWithModes (ψd m) ∧ S.AnticommutesWithModes (ψ m) ∧
      ∀ ℓ, Commute (ψd m) (S.P ℓ) ∧ Commute (ψ m) (S.P ℓ))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range L).reverse.map fun j ↦ W (ver (j + 1))).prod *ᵥ ψ)) * Ω =
      Complex.I ^ L • (xiVertMeson S.P ver left L *
        ((fun m ↦ ψd m * S.c (z L)) ⬝ᵥ
          (((List.range L).reverse.map fun j ↦ W (ver (j + 1))).prod *ᵥ
            fun m ↦ S.c (z 0) * ψ m))) * Ω := by
  classical
  rw [S.globalConj_reversedString_of_order h.ends (h.injective hdist) h.order
    (W := fun j ↦ W (ver (j + 1))) (fun j _ ↦ hW _) hψ hΩ, h.prod_xiLinks, smul_mul_assoc]

end Setup

end FermionElimination

end LGT

end
