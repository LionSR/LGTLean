/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.RectangularTorus
import LGTLean.Reduction.FermionElimination.SquareOrder

/-!
# Elimination of fermionic matter: the order of the links on the rectangular torus

The order right, up, left, down of the links at every vertex (`h, v, h', v'` of
arXiv:1805.05347, `Ulocdef` and `VVdef`, lines 222–236), on the square lattice
`LGT.rectangularTorus M N` on the `M × N` torus with `M, N ≥ 2`, the lattice of
arXiv:2206.08909. The case `M = N` is `LGT.FermionElimination.torusOrder`. The sign factors are

* `ξ_h(x, y) = P_u(x, y) P_l(x, y) P_d(x, y) P_d(x + 1, y)`,
* `ξ_v(x, y) = P_l(x, y) P_d(x, y)`,
* `ξ_p = P_{p₁} P_{p₂} P_{p₅} P_{p₆}`, with `p₁, p₂` the lower and right links of the plaquette and
  `p₅, p₆` the links up and to the left at its upper left corner, and coefficient `1`,

the phase factors of Irmejs, Bañuls and Cirac, arXiv:2206.08909, lines 200–204.

## Main definitions

* `LGT.FermionElimination.rectOrder` — the order of the links.

## Main results

* `LGT.FermionElimination.rectOrder_xiLinks_hor`,
  `LGT.FermionElimination.rectOrder_xiLinks_vert` — `ξ_h` and `ξ_v`.
* `LGT.FermionElimination.rectOrder_pathCoeff_plaquette`,
  `LGT.FermionElimination.rectOrder_prod_plaquette` — the coefficient `1` and `ξ_p`.
-/

noncomputable section

namespace LGT

namespace FermionElimination

variable {M N : ℕ} [Fact (1 < M)] [Fact (1 < N)]

/-- **The order right, up, left, down of the links** at every vertex of the `M × N` torus. Source:
arXiv:1805.05347, `Ulocdef` and `VVdef` (lines 222–236). -/
def rectOrder (M N : ℕ) [Fact (1 < M)] [Fact (1 < N)] : LinkOrder (rectangularTorus M N) where
  links v := [(v, false), (v, true), rectLeft v, rectDown v]
  mem_links_iff := rectLinks_iff
  nodup_links := nodup_rectLinks
  src_ne_dst := rect_src_ne_dst

theorem rectOrder_links (v : ZMod M × ZMod N) :
    (rectOrder M N).links v = [(v, false), (v, true), rectLeft v, rectDown v] :=
  rfl

/-- **The links of `ξ_h`**: up, left and down at `(x, y)`, and down at `(x + 1, y)`. Source:
arXiv:2206.08909, line 201. -/
theorem rectOrder_xiLinks_hor (v : ZMod M × ZMod N) :
    (rectOrder M N).xiLinks (v, false) =
      [(v, true), rectLeft v, rectDown v, rectDown (v.1 + 1, v.2)] := by
  have hx : (rectOrder M N).links v = [] ++ (v, false) :: [(v, true), rectLeft v, rectDown v] :=
    rfl
  have hy : (rectOrder M N).links (v.1 + 1, v.2) =
      [((v.1 + 1, v.2), false), ((v.1 + 1, v.2), true)] ++
        (v, false) :: [rectDown (v.1 + 1, v.2)] := by
    rw [rectOrder_links, rectLeft_add_one]
    rfl
  rw [LinkOrder.xiLinks, (rectOrder M N).after_eq hx, (rectOrder M N).after_eq hy]
  rfl

/-- **The links of `ξ_v`**: left and down at `(x, y)`. Source: arXiv:2206.08909, line 202. -/
theorem rectOrder_xiLinks_vert (v : ZMod M × ZMod N) :
    (rectOrder M N).xiLinks (v, true) = [rectLeft v, rectDown v] := by
  have hx : (rectOrder M N).links v = [(v, false)] ++ (v, true) :: [rectLeft v, rectDown v] :=
    rfl
  have hy : (rectOrder M N).links (v.1, v.2 + 1) =
      [((v.1, v.2 + 1), false), ((v.1, v.2 + 1), true), rectLeft (v.1, v.2 + 1)] ++
        (v, true) :: [] := by
    rw [rectOrder_links, rectDown_add_one]
    rfl
  rw [LinkOrder.xiLinks, (rectOrder M N).after_eq hx, (rectOrder M N).after_eq hy,
    List.append_nil]

theorem rectPlaquette_corners_ne (v : ZMod M × ZMod N) :
    v ≠ (v.1 + 1, v.2 + 1) ∧ ((v.1 + 1, v.2) : ZMod M × ZMod N) ≠ (v.1, v.2 + 1) := by
  constructor <;> simp [Prod.ext_iff]

theorem rectOrder_links_plaquette (v : ZMod M × ZMod N) :
    (rectOrder M N).links v = (v, false) :: (v, true) :: [rectLeft v, rectDown v] ∧
      (rectOrder M N).links (v.1 + 1, v.2) =
        [((v.1 + 1, v.2), false)] ++ ((v.1 + 1, v.2), true) :: (v, false) ::
          [rectDown (v.1 + 1, v.2)] ∧
      (rectOrder M N).links (v.1 + 1, v.2 + 1) =
        [((v.1 + 1, v.2 + 1), false), ((v.1 + 1, v.2 + 1), true)] ++
          [((v.1, v.2 + 1), false), ((v.1 + 1, v.2), true)] ∧
      (rectOrder M N).links (v.1, v.2 + 1) = ((v.1, v.2 + 1), false) ::
        ([((v.1, v.2 + 1), true), rectLeft (v.1, v.2 + 1)] ++ [(v, true)]) := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [rectOrder_links, rectLeft_add_one]
    rfl
  · rw [rectOrder_links, rectLeft_add_one, rectDown_add_one]
    rfl
  · rw [rectOrder_links, rectDown_add_one]
    rfl

/-- **The coefficient of a plaquette is `1`.** Source: arXiv:1805.05347, `HBtr`,
lines 294–301; arXiv:2206.08909, line 194. -/
theorem rectOrder_pathCoeff_plaquette (v : ZMod M × ZMod N) :
    (rectOrder M N).pathCoeff (rectangularPlaquette v) = 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := rectOrder_links_plaquette v
  obtain ⟨h₀₂, h₁₃⟩ := rectPlaquette_corners_ne v
  have hk := (rectOrder M N).listCrossings_plaquette
    (a := (v, false)) (b := ((v.1 + 1, v.2), true)) (c := ((v.1, v.2 + 1), false))
    (d := (v, true)) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ h₀₂ h₁₃ h₀ h₁ h₂ h₃
  rw [LinkOrder.pathCoeff]
  change (-1 : ℂ) ^ listCrossings _ [_, _, _, _] * (-Complex.I) ^ 4 * (-1) ^ 2 = 1
  rw [hk, neg_pow Complex.I, Complex.I_pow_four]
  norm_num

/-- **The sign factor of a plaquette** is `ξ_p = P_{p₁} P_{p₂} P_{p₅} P_{p₆}`. Source:
arXiv:2206.08909, line 203; arXiv:1805.05347, `HBtr`, lines 294–301. -/
theorem rectOrder_prod_plaquette {S : Type*} [Ring S] {P : (ZMod M × ZMod N) × Bool → S}
    (hP : IsParityFamily P) (v : ZMod M × ZMod N) :
    (((rectangularPlaquette v).linkList.flatMap (rectOrder M N).xiLinks).map P).prod =
      P (v, false) * P ((v.1 + 1, v.2), true) *
        (P ((v.1, v.2 + 1), true) * P (rectLeft (v.1, v.2 + 1))) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := rectOrder_links_plaquette v
  obtain ⟨h₀₂, h₁₃⟩ := rectPlaquette_corners_ne v
  have h := (rectOrder M N).prod_xiLinks_plaquette hP
    (a := (v, false)) (b := ((v.1 + 1, v.2), true)) (c := ((v.1, v.2 + 1), false))
    (d := (v, true)) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ h₀₂ h₁₃ h₀ h₁ h₂ h₃
  simpa [rectangularPlaquette] using h

end FermionElimination

end LGT
