/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorusLinks
import LGTLean.Reduction.FermionElimination.SquareOrder

/-!
# Elimination of fermionic matter: the order of the links of the square lattice on a torus

The order `h, v, h', v'` of the links at every vertex of Zohar and Cirac (right, up, left, down;
`Ulocdef`, `VVdef`, Fig. 2a), on the square lattice `LGT.squareTorus L` on the `L × L` torus,
for `L ≥ 2` (`LGT.FermionElimination.torusOrder`). Every vertex has all four links, so the sign
factors are those of the bulk of the source everywhere:

* **Sign factors of the links** (`sgnfactors`): for the horizontal link from `x` to
  `y = x + (1, 0)`, `ξ_h = P_{x,2} P_{x,3} P_{x,4} P_{y,4}`, the upper, left and lower links at
  `x` and the lower link at `y`; for the vertical link from `x`, `ξ_v = P_{x,3} P_{x,4}`, the left
  and lower links at `x` (`LGT.FermionElimination.torusOrder_xiLinks_hor`,
  `LGT.FermionElimination.torusOrder_xiLinks_vert`).
* **Plaquettes** (`HBtr`): at every plaquette `ξ_p = P_a P_b P_e P_f`, with `e`, `f` the upper and
  left links at the upper left corner (Fig. 2d), and the coefficient is `1`.

The source draws the square lattice in the bulk and discusses periodic boundary conditions only
for the auxiliary `ℤ₂` field (line 446); on the torus every vertex is a bulk
vertex, and the order and the sign factors are the displayed ones of the source. The torus is an
extension of the source. For `L = 2` the
lattice has two links between neighbouring vertices in each direction; the order remains a
valid order, and the statements hold for every `L ≥ 2`.

Source: Zohar and Cirac, arXiv:1805.05347, Fig. 1e and 2a, `Ulocdef` and `VVdef`
(lines 222–236), `Urtrans` and `sgnfactors` (lines 244–255), `HBtr` (lines 294–301), and
appendix B, lines 584–615.

## Main definitions

* `LGT.FermionElimination.torusOrder` — the order `h, v, h', v'` of the links at every vertex of
  the square lattice on the torus.
* `LGT.FermionElimination.torusXiHor`, `LGT.FermionElimination.torusXiVert`,
  `LGT.FermionElimination.torusXi` — the links of the sign factors `ξ_h`, `ξ_v` of `sgnfactors`.

## Main results

* `LGT.FermionElimination.torusOrder_links` — the order at every vertex.
* `LGT.FermionElimination.torusOrder_xiLinks_hor`,
  `LGT.FermionElimination.torusOrder_xiLinks_vert`, `LGT.FermionElimination.torusOrder_xiLinks`
  — `sgnfactors`.
* `LGT.FermionElimination.torusOrder_pathCoeff_squarePlaquette`,
  `LGT.FermionElimination.Setup.pathXi_squarePlaquette` — the coefficient `1` and the sign factor
  `ξ_p = P_a P_b P_e P_f` of the plaquettes.
* `LGT.FermionElimination.Setup.globalConj_torusPlaquette`,
  `LGT.FermionElimination.Setup.globalConj_torusPlaquette_adjoint` — `HBtr` at every plaquette.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionElimination

variable {L : ℕ} [Fact (1 < L)]

/-- **The order `h, v, h', v'` of the links at every vertex of the square lattice on the torus**:
right, up, left, down. Source: arXiv:1805.05347, `Ulocdef` and `VVdef` (lines 222–236),
Fig. 1e and 2a. -/
def torusOrder (L : ℕ) [Fact (1 < L)] : LinkOrder (squareTorus L) where
  links v := [torusRight v, torusUp v, torusLeft v, torusDown v]
  mem_links_iff := torusLinks_iff
  nodup_links := nodup_torusLinks
  src_ne_dst := torus_src_ne_dst

/-- **The order at a vertex**: right, up, left, down. -/
theorem torusOrder_links (v : ZMod L × ZMod L) :
    (torusOrder L).links v = [torusRight v, torusUp v, torusLeft v, torusDown v] :=
  rfl

/-- The links of the sign factor `ξ_h` of the horizontal link from `x = v` to `y = v + (1, 0)`:
the upper, left and lower links at `x` and the lower link at `y`. Source: arXiv:1805.05347,
`sgnfactors`, line 252, and Fig. 2c. -/
def torusXiHor (v : ZMod L × ZMod L) : List ((ZMod L × ZMod L) × Bool) :=
  [torusUp v, torusLeft v, torusDown v, torusDown (v.1 + 1, v.2)]

/-- The links of the sign factor `ξ_v` of the vertical link from `x = v` to `v + (0, 1)`: the
left and lower links at `x`. Source: arXiv:1805.05347, `sgnfactors`, line 253, and Fig. 2c. -/
def torusXiVert (v : ZMod L × ZMod L) : List ((ZMod L × ZMod L) × Bool) :=
  [torusLeft v, torusDown v]

/-- The links of the sign factor of a link of the torus: `torusXiHor` for a horizontal and
`torusXiVert` for a vertical link. -/
def torusXi (e : (ZMod L × ZMod L) × Bool) : List ((ZMod L × ZMod L) × Bool) :=
  if e.2 then torusXiVert e.1 else torusXiHor e.1

/-- **`sgnfactors` for a horizontal link**: `ξ_h = P_{x,2} P_{x,3} P_{x,4} P_{y,4}`. Source:
arXiv:1805.05347, `sgnfactors`, lines 250–253. -/
theorem torusOrder_xiLinks_hor (v : ZMod L × ZMod L) :
    (torusOrder L).xiLinks (v, false) = torusXiHor v := by
  have hx : (torusOrder L).links v = [] ++ (v, false) :: [torusUp v, torusLeft v, torusDown v] :=
    rfl
  have hy : (torusOrder L).links (v.1 + 1, v.2) =
      [torusRight (v.1 + 1, v.2), torusUp (v.1 + 1, v.2)] ++
        (v, false) :: [torusDown (v.1 + 1, v.2)] := by
    rw [torusOrder_links, torusLeft_add_one]
    rfl
  rw [LinkOrder.xiLinks, (torusOrder L).after_eq hx, (torusOrder L).after_eq hy]
  rfl

/-- **`sgnfactors` for a vertical link**: `ξ_v = P_{x,3} P_{x,4}`. Source: arXiv:1805.05347,
`sgnfactors`, lines 250–253. -/
theorem torusOrder_xiLinks_vert (v : ZMod L × ZMod L) :
    (torusOrder L).xiLinks (v, true) = torusXiVert v := by
  have hx : (torusOrder L).links v = [torusRight v] ++ (v, true) :: [torusLeft v, torusDown v] :=
    rfl
  have hy : (torusOrder L).links (v.1, v.2 + 1) =
      [torusRight (v.1, v.2 + 1), torusUp (v.1, v.2 + 1), torusLeft (v.1, v.2 + 1)] ++
        (v, true) :: [] := by
    rw [torusOrder_links, torusDown_add_one]
    rfl
  rw [LinkOrder.xiLinks, (torusOrder L).after_eq hx, (torusOrder L).after_eq hy, List.append_nil]
  rfl

/-- **`sgnfactors` on the torus.** Source: arXiv:1805.05347, `sgnfactors`, lines 250–253. -/
theorem torusOrder_xiLinks (e : (ZMod L × ZMod L) × Bool) :
    (torusOrder L).xiLinks e = torusXi e := by
  obtain ⟨v, _ | _⟩ := e
  exacts [torusOrder_xiLinks_hor v, torusOrder_xiLinks_vert v]

/-! ### Plaquettes of the torus -/

section Plaquette

variable (v : ZMod L × ZMod L)

/-- The upper and left links at the upper left corner `v + (0, 1)` of the plaquette at `v`: the
links `e`, `f` of Fig. 2d. -/
def torusPlaquetteM : List ((ZMod L × ZMod L) × Bool) :=
  [torusUp (v.1, v.2 + 1), torusLeft (v.1, v.2 + 1)]

omit [Fact (1 < L)] in
theorem torusPlaquette_corners_ne [Fact (1 < L)] :
    v ≠ (v.1 + 1, v.2 + 1) ∧ ((v.1 + 1, v.2) : ZMod L × ZMod L) ≠ (v.1, v.2 + 1) := by
  constructor <;> simp [Prod.ext_iff]

theorem torusOrder_links_plaquette :
    (torusOrder L).links v = (v, false) :: (v, true) :: [torusLeft v, torusDown v] ∧
      (torusOrder L).links (v.1 + 1, v.2) =
        [torusRight (v.1 + 1, v.2)] ++ ((v.1 + 1, v.2), true) :: (v, false) ::
          [torusDown (v.1 + 1, v.2)] ∧
      (torusOrder L).links (v.1 + 1, v.2 + 1) =
        [torusRight (v.1 + 1, v.2 + 1), torusUp (v.1 + 1, v.2 + 1)] ++
          [((v.1, v.2 + 1), false), ((v.1 + 1, v.2), true)] ∧
      (torusOrder L).links (v.1, v.2 + 1) =
        ((v.1, v.2 + 1), false) :: (torusPlaquetteM v ++ [(v, true)]) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [torusOrder_links, torusLeft_add_one]
    rfl
  · rw [torusOrder_links, torusLeft_add_one, torusDown_add_one]
    rfl
  · rw [torusOrder_links, torusDown_add_one]
    rfl

/-- **The coefficient of a plaquette path is `1`**: two sign changes from collecting the sign
factors, `(-i)^4` and two links followed backwards. -/
theorem torusOrder_pathCoeff_squarePlaquette :
    (torusOrder L).pathCoeff (squarePlaquette v) = 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := torusOrder_links_plaquette v
  obtain ⟨h₀₂, h₁₃⟩ := torusPlaquette_corners_ne v
  have hk := (torusOrder L).listCrossings_plaquette
    (a := (v, false)) (b := ((v.1 + 1, v.2), true)) (c := ((v.1, v.2 + 1), false))
    (d := (v, true)) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ h₀₂ h₁₃ h₀ h₁ h₂ h₃
  rw [LinkOrder.pathCoeff]
  change (-1 : ℂ) ^ listCrossings _ [_, _, _, _] * (-Complex.I) ^ 4 * (-1) ^ 2 = 1
  rw [hk, neg_pow Complex.I, Complex.I_pow_four]
  norm_num

end Plaquette

namespace Setup

variable {R : Type*} [Ring R] [Algebra ℂ R] (S : Setup (torusOrder L) R) {k : Type*} [Fintype k]

omit [Algebra ℂ R] in
/-- **The sign factor of a plaquette path** of the torus is `ξ_p = P_a P_b P_e P_f`, with `e`,
`f` the upper and left links at the upper left corner. Source: arXiv:1805.05347, `HBtr`,
lines 294–301, and Fig. 2d. -/
theorem pathXi_squarePlaquette (v : ZMod L × ZMod L) :
    S.pathXi (squarePlaquette v) =
      S.P (v, false) * S.P ((v.1 + 1, v.2), true) * ((torusPlaquetteM v).map S.P).prod := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := torusOrder_links_plaquette v
  obtain ⟨h₀₂, h₁₃⟩ := torusPlaquette_corners_ne v
  exact (torusOrder L).prod_xiLinks_plaquette S.parity
    (a := (v, false)) (b := ((v.1 + 1, v.2), true)) (c := ((v.1, v.2 + 1), false))
    (d := (v, true)) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ h₀₂ h₁₃ h₀ h₁ h₂ h₃

/-- **`HBtr` at every plaquette of the torus.** For the plaquette at `v`, with links `a` from `v`
to `v + (1, 0)`, `b` from `v + (1, 0)` to `v + (1, 1)`, `c` from `v + (0, 1)` to `v + (1, 1)` and
`d` from `v` to `v + (0, 1)`, and on the vacuum `Ω` of the modes of type II,
`Φ(Tr(U_a U_b W_c W_d)) Ω = ξ_p Tr(U_a U_b W_c W_d) Ω` with `ξ_p = P_a P_b P_e P_f`. Source:
arXiv:1805.05347, `HB` (line 107), `HBtr` (lines 294–301), Fig. 1b, 2d, and lines 584–615. -/
theorem globalConj_torusPlaquette (v : ZMod L × ZMod L) {U W : _ → Matrix k k R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j))
    (hW : ∀ ℓ i j, IsLinkOp S.P ℓ (W ℓ i j) ∧ S.CommutesWithModes (W ℓ i j)) {Ω : R}
    (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (trace (U (v, false) * U ((v.1 + 1, v.2), true) *
        W ((v.1, v.2 + 1), false) * W (v, true))) * Ω =
      S.P (v, false) * S.P ((v.1 + 1, v.2), true) * ((torusPlaquetteM v).map S.P).prod *
        trace (U (v, false) * U ((v.1 + 1, v.2), true) *
          W ((v.1, v.2 + 1), false) * W (v, true)) * Ω := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := torusOrder_links_plaquette v
  obtain ⟨h₀₂, h₁₃⟩ := torusPlaquette_corners_ne v
  exact S.globalConj_plaquette_of_order
    (a := (v, false)) (b := ((v.1 + 1, v.2), true)) (c := ((v.1, v.2 + 1), false))
    (d := (v, true)) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ h₀₂ h₁₃
    h₀ h₁ h₂ h₃ hU hW hΩ

/-- **The `h.c.` part of `HBtr` at every plaquette of the torus**: in the notation of
`LGT.FermionElimination.Setup.globalConj_torusPlaquette`,
`Φ(Tr(U_d U_c W_b W_a)) Ω = ξ_p Tr(U_d U_c W_b W_a) Ω`. Source: arXiv:1805.05347, `HBtr`
(lines 294–301) and lines 584–615. -/
theorem globalConj_torusPlaquette_adjoint (v : ZMod L × ZMod L) {U W : _ → Matrix k k R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j))
    (hW : ∀ ℓ i j, IsLinkOp S.P ℓ (W ℓ i j) ∧ S.CommutesWithModes (W ℓ i j)) {Ω : R}
    (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (trace (U (v, true) * U ((v.1, v.2 + 1), false) *
        W ((v.1 + 1, v.2), true) * W (v, false))) * Ω =
      S.P (v, false) * S.P ((v.1 + 1, v.2), true) * ((torusPlaquetteM v).map S.P).prod *
        trace (U (v, true) * U ((v.1, v.2 + 1), false) *
          W ((v.1 + 1, v.2), true) * W (v, false)) * Ω := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := torusOrder_links_plaquette v
  obtain ⟨h₀₂, h₁₃⟩ := torusPlaquette_corners_ne v
  exact S.globalConj_plaquette_adjoint_of_order
    (a := (v, false)) (b := ((v.1 + 1, v.2), true)) (c := ((v.1, v.2 + 1), false))
    (d := (v, true)) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ h₀₂ h₁₃
    h₀ h₁ h₂ h₃ hU hW hΩ

end Setup

end FermionElimination

end LGT

end
