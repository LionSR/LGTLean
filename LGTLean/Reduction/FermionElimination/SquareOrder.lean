/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareRectangleLinks
import LGTLean.Reduction.FermionElimination.AuxiliaryModes
import LGTLean.Reduction.FermionElimination.LeftDownTerms

/-!
# Elimination of fermionic matter: the order of the links of the square lattice

Zohar and Cirac build the vertex unitary `𝒰_x = V_{x,4} V_{x,3} V_{x,2} V_{x,1}` (`Ulocdef`) from
one building block for each link at `x`, in the order right, up, left, down: `V_1` for `h`, `V_2`
for `v`, `V_3` for `h'` and `V_4` for `v'` (`VVdef`, Fig. 2a; the links `h, v, h', v'` of Fig. 1e).
This file constructs this order on the square lattice `LGT.squareRectangle m n` on the rectangle
with open boundaries (`LGT.FermionElimination.squareOrder`); at the boundary the missing links
are left out. It then discharges the hypotheses on the order in the statements of
`LGTLean.Reduction.FermionElimination.GlobalTerms`,
`LGTLean.Reduction.FermionElimination.LeftDownTerms` and
`LGTLean.Reduction.FermionElimination.GeneralTerms` for the concrete paths of the lattice.

* **Sign factors of the links** (`sgnfactors`): for a horizontal link from `x` to `y` the links of
  `ξ_h` are the upper, left and lower links at `x` and the lower link at `y`; for a vertical link
  from `x` to `y` the links of `ξ_v` are the left and lower links at `x`
  (`LGT.FermionElimination.squareOrder_xiLinks_inl`,
  `LGT.FermionElimination.squareOrder_xiLinks_inr`). At the boundary the missing links drop out.
* **Plaquettes** (`HBtr`): at every plaquette of the rectangle the sign factor is
  `ξ_p = P_a P_b ∏_{M} P`, with `M` the upper and left links at the upper left corner that exist,
  and in the bulk `ξ_p = P_a P_b P_e P_f` (Fig. 2d).
* **Mesons** (`mestr`): a horizontal string to the right in a row of the bulk, and the strings up,
  to the left and down, with the coefficients `-i^L` and `i^L`.

Vertices and links of the bulk are written in natural coordinates (`LGT.rectangleVertex`,
`LGT.rectangleHor`, `LGT.rectangleVert`).

Source: Zohar and Cirac, arXiv:1805.05347, Fig. 1e and 2a, `Ulocdef` and `VVdef` (lines 222–236),
`Urtrans` and `sgnfactors` (lines 244–255), `HBtr` (lines 294–301), `mes0` and `mestr`
(lines 303–316), and appendix B, lines 584–615.

## Main definitions

* `LGT.FermionElimination.squareOrder` — the order `h, v, h', v'` of the links at every vertex
  of the square lattice on a rectangle.
* `LGT.FermionElimination.squareXiHor`, `LGT.FermionElimination.squareXiVert` — the links of the
  sign factors `ξ_h`, `ξ_v` of `sgnfactors`.

## Main results

* `LGT.FermionElimination.squareOrder_links_bulk` — the order at a vertex of the bulk.
* `LGT.FermionElimination.squareOrder_xiLinks_inl`,
  `LGT.FermionElimination.squareOrder_xiLinks_inr` — `sgnfactors`.
* `LGT.FermionElimination.Setup.globalConj_rectanglePlaquette`,
  `LGT.FermionElimination.Setup.globalConj_rectanglePlaquette_adjoint`,
  `LGT.FermionElimination.Setup.globalConj_rectanglePlaquette_bulk` — `HBtr` at every plaquette.
* `LGT.FermionElimination.squareOrder_pathCoeff_rectanglePlaquette`,
  `LGT.FermionElimination.Setup.pathXi_rectanglePlaquette` — the coefficient `1` and the sign
  factor `ξ_p` of the plaquette paths.
* `LGT.FermionElimination.Setup.globalConj_rectangleMeson`,
  `LGT.FermionElimination.Setup.globalConj_rectangleVertMeson`,
  `LGT.FermionElimination.Setup.globalConj_rectangleLeftMeson`,
  `LGT.FermionElimination.Setup.globalConj_rectangleDownMeson` — `mestr` and the strings up, to
  the left and down in the bulk.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionElimination

/-! ### Plaquettes for any order -/

namespace LinkOrder

variable {V E : Type*} {Λ : Lattice V E} (O : LinkOrder Λ) [DecidableEq E]

/-- The sign factors along a plaquette cross the earlier links twice, under the hypotheses of
`LGT.FermionElimination.LinkOrder.plaquette_xiLinks`. -/
theorem listCrossings_plaquette {a b c d : E} {x₀ x₁ x₂ x₃ : V}
    (ha : Λ.src a = x₀ ∧ Λ.dst a = x₁) (hb : Λ.src b = x₁ ∧ Λ.dst b = x₂)
    (hc : Λ.src c = x₃ ∧ Λ.dst c = x₂) (hd : Λ.src d = x₀ ∧ Λ.dst d = x₃)
    (h₀₂ : x₀ ≠ x₂) (h₁₃ : x₁ ≠ x₃) {T₀ H₁ T₁ H₂ M₃ : List E}
    (h₀ : O.links x₀ = a :: d :: T₀) (h₁ : O.links x₁ = H₁ ++ b :: a :: T₁)
    (h₂ : O.links x₂ = H₂ ++ [c, b]) (h₃ : O.links x₃ = c :: (M₃ ++ [d])) :
    listCrossings O.xiLinks [a, b, c, d] = 2 := by
  obtain ⟨⟨-, xb, xc, xd⟩, ⟨a0, b0, c0, -⟩, ⟨a1, -, -, -⟩, ⟨aM, bM, -⟩, ⟨hab, had, hbd, -, -⟩⟩ :=
    O.plaquette_xiLinks ha hb hc hd h₀₂ h₁₃ h₀ h₁ h₂ h₃
  simp [listCrossings, xb, xc, xd, List.count_eq_zero_of_not_mem, a0, b0, c0, a1, aM, bM,
    Ne.symm hab, Ne.symm had, Ne.symm hbd]

/-- The sign factor of a plaquette, under the hypotheses of
`LGT.FermionElimination.LinkOrder.plaquette_xiLinks`: `ξ_p = P_a P_b ∏_{M₃} P`. -/
theorem prod_xiLinks_plaquette {S : Type*} [Ring S] {P : E → S} (hP : IsParityFamily P)
    {a b c d : E} {x₀ x₁ x₂ x₃ : V}
    (ha : Λ.src a = x₀ ∧ Λ.dst a = x₁) (hb : Λ.src b = x₁ ∧ Λ.dst b = x₂)
    (hc : Λ.src c = x₃ ∧ Λ.dst c = x₂) (hd : Λ.src d = x₀ ∧ Λ.dst d = x₃)
    (h₀₂ : x₀ ≠ x₂) (h₁₃ : x₁ ≠ x₃) {T₀ H₁ T₁ H₂ M₃ : List E}
    (h₀ : O.links x₀ = a :: d :: T₀) (h₁ : O.links x₁ = H₁ ++ b :: a :: T₁)
    (h₂ : O.links x₂ = H₂ ++ [c, b]) (h₃ : O.links x₃ = c :: (M₃ ++ [d])) :
    (([a, b, c, d].flatMap O.xiLinks).map P).prod = P a * P b * (M₃.map P).prod := by
  obtain ⟨⟨xa, xb, xc, xd⟩, -⟩ := O.plaquette_xiLinks ha hb hc hd h₀₂ h₁₃ h₀ h₁ h₂ h₃
  rw [show P a * P b * (M₃.map P).prod = ((a :: b :: M₃).map P).prod by simp [mul_assoc]]
  refine hP.prod_map_eq_of_perm (D := d :: (T₀ ++ T₁)) ?_
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, xa, xb, xc, xd,
    List.cons_append]
  rw [← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
  abel

end LinkOrder

/-! ### The order on the rectangle -/

section Order

variable {m n : ℕ}

theorem reduceOption_some_some {α : Type*} (r d : Option α) (x y : α) :
    [r, some x, some y, d].reduceOption = [r].reduceOption ++ x :: y :: [d].reduceOption := by
  cases r <;> cases d <;> rfl

/-- **The order `h, v, h', v'` of the links at every vertex of the square lattice on a
rectangle**: right, up, left, down, the missing links at the boundary left out. Source:
arXiv:1805.05347, `Ulocdef` and `VVdef` (lines 222–236), Fig. 1e and 2a. -/
def squareOrder (m n : ℕ) : LinkOrder (squareRectangle m n) where
  links x := [rectangleRight x, rectangleUp x, rectangleLeft x, rectangleDown x].reduceOption
  mem_links_iff x e := by
    rw [List.reduceOption_mem_iff, ← rectangleLinks_iff]
    simp [eq_comm]
  nodup_links := nodup_rectangleLinks
  src_ne_dst := rectangle_src_ne_dst

theorem squareOrder_links (x : Fin (m + 1) × Fin (n + 1)) :
    (squareOrder m n).links x =
      [rectangleRight x, rectangleUp x, rectangleLeft x, rectangleDown x].reduceOption :=
  rfl

/-- **The order at a vertex of the bulk**: right, up, left, down. -/
theorem squareOrder_links_bulk [NeZero m] [NeZero n] {a b : ℕ} (ha₀ : 0 < a) (ha : a < m)
    (hb₀ : 0 < b) (hb : b < n) :
    (squareOrder m n).links (rectangleVertex m n a b) =
      [rectangleHor m n a b, rectangleVert m n a b, rectangleHor m n (a - 1) b,
        rectangleVert m n a (b - 1)] := by
  rw [squareOrder_links, rectangleRight_vertex ha, rectangleUp_vertex hb,
    rectangleLeft_vertex ha₀ ha.le, rectangleDown_vertex hb₀ hb.le]
  rfl

/-- The order at a vertex with a left and a lower link ends with these two links. -/
theorem squareOrder_links_left_down [NeZero m] [NeZero n] {a b : ℕ} (ha₀ : 0 < a)
    (ha : a ≤ m) (hb₀ : 0 < b) (hb : b ≤ n) :
    (squareOrder m n).links (rectangleVertex m n a b) =
      [rectangleRight (rectangleVertex m n a b),
          rectangleUp (rectangleVertex m n a b)].reduceOption ++
        [rectangleHor m n (a - 1) b, rectangleVert m n a (b - 1)] := by
  rw [squareOrder_links, rectangleLeft_vertex ha₀ ha, rectangleDown_vertex hb₀ hb,
    show ∀ r u x y : Option ((Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)),
      [r, u, x, y] = [r, u] ++ [x, y] from fun _ _ _ _ ↦ rfl, List.reduceOption_append]
  rfl

/-- The order at a vertex with a lower link ends with it. -/
theorem squareOrder_links_down [NeZero n] {a b : ℕ} (hb₀ : 0 < b) (hb : b ≤ n) :
    (squareOrder m n).links (rectangleVertex m n a b) =
      [rectangleRight (rectangleVertex m n a b), rectangleUp (rectangleVertex m n a b),
        rectangleLeft (rectangleVertex m n a b)].reduceOption ++
        [rectangleVert m n a (b - 1)] := by
  rw [squareOrder_links, rectangleDown_vertex hb₀ hb,
    show ∀ r u l x : Option ((Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)),
      [r, u, l, x] = [r, u, l] ++ [x] from fun _ _ _ _ ↦ rfl, List.reduceOption_append]
  rfl

/-- The links of the sign factor `ξ_h` of the horizontal link from `x = (i, b)` to
`y = (i + 1, b)`: the upper, left and lower links at `x` and the lower link at `y`, those that
exist. Source: arXiv:1805.05347, `sgnfactors`, line 252, and Fig. 2c. -/
def squareXiHor (e : Fin m × Fin (n + 1)) :
    List ((Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)) :=
  [rectangleUp (e.1.castSucc, e.2), rectangleLeft (e.1.castSucc, e.2),
    rectangleDown (e.1.castSucc, e.2), rectangleDown (e.1.succ, e.2)].reduceOption

/-- The links of the sign factor `ξ_v` of the vertical link from `x = (a, j)` to `(a, j + 1)`:
the left and lower links at `x`, those that exist. Source: arXiv:1805.05347, `sgnfactors`,
line 253, and Fig. 2c. -/
def squareXiVert (e : Fin (m + 1) × Fin n) :
    List ((Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)) :=
  [rectangleLeft (e.1, e.2.castSucc), rectangleDown (e.1, e.2.castSucc)].reduceOption

/-- **`sgnfactors` for a horizontal link**: `ξ_h = P_{x,2} P_{x,3} P_{x,4} P_{y,4}`, the links
missing at the boundary left out. Source: arXiv:1805.05347, `sgnfactors`, lines 250–253. -/
theorem squareOrder_xiLinks_inl (e : Fin m × Fin (n + 1)) :
    (squareOrder m n).xiLinks (.inl e) = squareXiHor e := by
  have hx : (squareOrder m n).links (e.1.castSucc, e.2) =
      [] ++ .inl e :: [rectangleUp (e.1.castSucc, e.2), rectangleLeft (e.1.castSucc, e.2),
        rectangleDown (e.1.castSucc, e.2)].reduceOption := by
    rw [squareOrder_links, rectangleRight_castSucc, List.reduceOption_cons_of_some]
    rfl
  have hy : (squareOrder m n).links (e.1.succ, e.2) =
      [rectangleRight (e.1.succ, e.2), rectangleUp (e.1.succ, e.2)].reduceOption ++
        .inl e :: [rectangleDown (e.1.succ, e.2)].reduceOption := by
    rw [squareOrder_links, rectangleLeft_succ,
      show ∀ r u x d : Option ((Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)),
        [r, u, x, d] = [r, u] ++ x :: [d] from fun _ _ _ _ ↦ rfl, List.reduceOption_append,
      List.reduceOption_cons_of_some]
  rw [LinkOrder.xiLinks, (squareOrder m n).after_eq hx, (squareOrder m n).after_eq hy,
    squareXiHor, show ∀ u l d d' : Option ((Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)),
      [u, l, d, d'] = [u, l, d] ++ [d'] from fun _ _ _ _ ↦ rfl, List.reduceOption_append]

/-- **`sgnfactors` for a vertical link**: `ξ_v = P_{x,3} P_{x,4}`, the links missing at the
boundary left out. Source: arXiv:1805.05347, `sgnfactors`, lines 250–253. -/
theorem squareOrder_xiLinks_inr (e : Fin (m + 1) × Fin n) :
    (squareOrder m n).xiLinks (.inr e) = squareXiVert e := by
  have hx : (squareOrder m n).links (e.1, e.2.castSucc) =
      [rectangleRight (e.1, e.2.castSucc)].reduceOption ++
        .inr e :: [rectangleLeft (e.1, e.2.castSucc),
          rectangleDown (e.1, e.2.castSucc)].reduceOption := by
    rw [squareOrder_links, rectangleUp_castSucc,
      show ∀ r x l d : Option ((Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)),
        [r, x, l, d] = [r] ++ x :: [l, d] from fun _ _ _ _ ↦ rfl, List.reduceOption_append,
      List.reduceOption_cons_of_some]
  have hy : (squareOrder m n).links (e.1, e.2.succ) =
      [rectangleRight (e.1, e.2.succ), rectangleUp (e.1, e.2.succ),
        rectangleLeft (e.1, e.2.succ)].reduceOption ++ .inr e :: [] := by
    rw [squareOrder_links, rectangleDown_succ,
      show ∀ r u l x : Option ((Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)),
        [r, u, l, x] = [r, u, l] ++ [x] from fun _ _ _ _ ↦ rfl, List.reduceOption_append]
    rfl
  rw [LinkOrder.xiLinks, (squareOrder m n).after_eq hx, (squareOrder m n).after_eq hy,
    List.append_nil]
  rfl

/-! ### Plaquettes of the rectangle -/

section Plaquette

variable (p : Fin m × Fin n)

/-- The upper and left links at the upper left corner of a plaquette, those that exist: the links
`e`, `f` of Fig. 2d in the bulk. -/
def squarePlaquetteM : List ((Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)) :=
  [rectangleUp (p.1.castSucc, p.2.succ), rectangleLeft (p.1.castSucc, p.2.succ)].reduceOption

theorem squarePlaquette_corners_ne :
    ((p.1.castSucc, p.2.castSucc) : Fin (m + 1) × Fin (n + 1)) ≠ (p.1.succ, p.2.succ) ∧
      ((p.1.succ, p.2.castSucc) : Fin (m + 1) × Fin (n + 1)) ≠ (p.1.castSucc, p.2.succ) := by
  constructor <;> simp [Prod.ext_iff, Fin.ext_iff]

theorem squareOrder_links_plaquette :
    (squareOrder m n).links (p.1.castSucc, p.2.castSucc) =
        .inl (p.1, p.2.castSucc) :: .inr (p.1.castSucc, p.2) ::
          [rectangleLeft (p.1.castSucc, p.2.castSucc),
            rectangleDown (p.1.castSucc, p.2.castSucc)].reduceOption ∧
      (squareOrder m n).links (p.1.succ, p.2.castSucc) =
        [rectangleRight (p.1.succ, p.2.castSucc)].reduceOption ++
          .inr (p.1.succ, p.2) :: .inl (p.1, p.2.castSucc) ::
            [rectangleDown (p.1.succ, p.2.castSucc)].reduceOption ∧
      (squareOrder m n).links (p.1.succ, p.2.succ) =
        [rectangleRight (p.1.succ, p.2.succ), rectangleUp (p.1.succ, p.2.succ)].reduceOption ++
          [.inl (p.1, p.2.succ), .inr (p.1.succ, p.2)] ∧
      (squareOrder m n).links (p.1.castSucc, p.2.succ) =
        .inl (p.1, p.2.succ) :: (squarePlaquetteM p ++ [.inr (p.1.castSucc, p.2)]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [squareOrder_links, rectangleRight_castSucc, rectangleUp_castSucc]
    rfl
  · rw [squareOrder_links, rectangleUp_castSucc, rectangleLeft_succ, reduceOption_some_some]
  · rw [squareOrder_links, rectangleLeft_succ, rectangleDown_succ,
      show ∀ r u x y : Option ((Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)),
        [r, u, x, y] = [r, u] ++ [x, y] from fun _ _ _ _ ↦ rfl, List.reduceOption_append]
    rfl
  · rw [squareOrder_links, rectangleRight_castSucc, rectangleDown_succ,
      List.reduceOption_cons_of_some, squarePlaquetteM,
      show ∀ u l x : Option ((Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)),
        [u, l, x] = [u, l] ++ [x] from fun _ _ _ ↦ rfl, List.reduceOption_append]
    rfl

/-- **The coefficient of a plaquette path is `1`**: two sign changes from collecting the sign
factors, `(-i)^4` and two links followed backwards. -/
theorem squareOrder_pathCoeff_rectanglePlaquette :
    (squareOrder m n).pathCoeff (rectanglePlaquette p) = 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := squareOrder_links_plaquette p
  obtain ⟨h₀₂, h₁₃⟩ := squarePlaquette_corners_ne p
  have hk := (squareOrder m n).listCrossings_plaquette
    (a := .inl (p.1, p.2.castSucc)) (b := .inr (p.1.succ, p.2)) (c := .inl (p.1, p.2.succ))
    (d := .inr (p.1.castSucc, p.2)) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ h₀₂ h₁₃ h₀ h₁ h₂ h₃
  rw [LinkOrder.pathCoeff]
  change (-1 : ℂ) ^ listCrossings _ [_, _, _, _] * (-Complex.I) ^ 4 * (-1) ^ 2 = 1
  rw [hk, neg_pow Complex.I, Complex.I_pow_four]
  norm_num

end Plaquette

end Order

namespace Setup

variable {m n : ℕ} {R : Type*} [Ring R] [Algebra ℂ R] (S : Setup (squareOrder m n) R)
  {k : Type*} [Fintype k]

omit [Algebra ℂ R] in
/-- **The sign factor of a plaquette path** is `ξ_p = P_a P_b ∏_{M} P`, with `M` the upper and
left links at the upper left corner that exist. Source: arXiv:1805.05347, `HBtr`,
lines 294–301, and Fig. 2d. -/
theorem pathXi_rectanglePlaquette (p : Fin m × Fin n) :
    S.pathXi (rectanglePlaquette p) =
      S.P (.inl (p.1, p.2.castSucc)) * S.P (.inr (p.1.succ, p.2)) *
        ((squarePlaquetteM p).map S.P).prod := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := squareOrder_links_plaquette p
  obtain ⟨h₀₂, h₁₃⟩ := squarePlaquette_corners_ne p
  exact (squareOrder m n).prod_xiLinks_plaquette S.parity
    (a := .inl (p.1, p.2.castSucc)) (b := .inr (p.1.succ, p.2)) (c := .inl (p.1, p.2.succ))
    (d := .inr (p.1.castSucc, p.2)) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ h₀₂ h₁₃ h₀ h₁ h₂ h₃

/-- **`HBtr` at every plaquette of the rectangle.** For the plaquette with lower left corner
`(i, j)`, links `a` from `(i, j)` to `(i + 1, j)`, `b` from `(i + 1, j)` to `(i + 1, j + 1)`, `c`
from `(i, j + 1)` to `(i + 1, j + 1)` and `d` from `(i, j)` to `(i, j + 1)`, and on the vacuum `Ω`
of the modes of type II, `Φ(Tr(U_a U_b W_c W_d)) Ω = ξ_p Tr(U_a U_b W_c W_d) Ω` with
`ξ_p = P_a P_b ∏_{M} P`, `M` the upper and left links at `(i, j + 1)` that exist. In the bulk
`M = [e, f]` (`LGT.FermionElimination.Setup.globalConj_rectanglePlaquette_bulk`). Source:
arXiv:1805.05347, `HB` (line 107), `HBtr` (lines 294–301), Fig. 1b, 2d, and lines 584–615;
the plaquettes at the boundary are an extension of the source. -/
theorem globalConj_rectanglePlaquette (p : Fin m × Fin n) {U W : _ → Matrix k k R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j))
    (hW : ∀ ℓ i j, IsLinkOp S.P ℓ (W ℓ i j) ∧ S.CommutesWithModes (W ℓ i j)) {Ω : R}
    (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (trace (U (.inl (p.1, p.2.castSucc)) * U (.inr (p.1.succ, p.2)) *
        W (.inl (p.1, p.2.succ)) * W (.inr (p.1.castSucc, p.2)))) * Ω =
      S.P (.inl (p.1, p.2.castSucc)) * S.P (.inr (p.1.succ, p.2)) *
        ((squarePlaquetteM p).map S.P).prod *
        trace (U (.inl (p.1, p.2.castSucc)) * U (.inr (p.1.succ, p.2)) *
          W (.inl (p.1, p.2.succ)) * W (.inr (p.1.castSucc, p.2))) * Ω := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := squareOrder_links_plaquette p
  obtain ⟨h₀₂, h₁₃⟩ := squarePlaquette_corners_ne p
  exact S.globalConj_plaquette_of_order
    (a := .inl (p.1, p.2.castSucc)) (b := .inr (p.1.succ, p.2)) (c := .inl (p.1, p.2.succ))
    (d := .inr (p.1.castSucc, p.2)) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ h₀₂ h₁₃
    h₀ h₁ h₂ h₃ hU hW hΩ

/-- **The `h.c.` part of `HBtr` at every plaquette of the rectangle**: in the notation of
`LGT.FermionElimination.Setup.globalConj_rectanglePlaquette`,
`Φ(Tr(U_d U_c W_b W_a)) Ω = ξ_p Tr(U_d U_c W_b W_a) Ω`. Source: arXiv:1805.05347, `HBtr`
(lines 294–301) and lines 584–615. -/
theorem globalConj_rectanglePlaquette_adjoint (p : Fin m × Fin n) {U W : _ → Matrix k k R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j))
    (hW : ∀ ℓ i j, IsLinkOp S.P ℓ (W ℓ i j) ∧ S.CommutesWithModes (W ℓ i j)) {Ω : R}
    (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (trace (U (.inr (p.1.castSucc, p.2)) * U (.inl (p.1, p.2.succ)) *
        W (.inr (p.1.succ, p.2)) * W (.inl (p.1, p.2.castSucc)))) * Ω =
      S.P (.inl (p.1, p.2.castSucc)) * S.P (.inr (p.1.succ, p.2)) *
        ((squarePlaquetteM p).map S.P).prod *
        trace (U (.inr (p.1.castSucc, p.2)) * U (.inl (p.1, p.2.succ)) *
          W (.inr (p.1.succ, p.2)) * W (.inl (p.1, p.2.castSucc))) * Ω := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := squareOrder_links_plaquette p
  obtain ⟨h₀₂, h₁₃⟩ := squarePlaquette_corners_ne p
  exact S.globalConj_plaquette_adjoint_of_order
    (a := .inl (p.1, p.2.castSucc)) (b := .inr (p.1.succ, p.2)) (c := .inl (p.1, p.2.succ))
    (d := .inr (p.1.castSucc, p.2)) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ h₀₂ h₁₃
    h₀ h₁ h₂ h₃ hU hW hΩ

/-- At a plaquette whose upper left corner `(i, j + 1)` has an upper and a left link, `M = [e, f]`
with `e` the link from `(i, j + 1)` to `(i, j + 2)` and `f` the link from `(i - 1, j + 1)` to
`(i, j + 1)`. -/
theorem squarePlaquetteM_bulk [NeZero m] [NeZero n] {p : Fin m × Fin n} (hi : 0 < (p.1 : ℕ))
    (hj : (p.2 : ℕ) + 1 < n) :
    squarePlaquetteM p =
      [rectangleVert m n p.1 (p.2 + 1), rectangleHor m n (p.1 - 1) (p.2 + 1)] := by
  have hx : ((p.1.castSucc, p.2.succ) : Fin (m + 1) × Fin (n + 1)) =
      rectangleVertex m n p.1 (p.2 + 1) := by
    ext <;> simp [Nat.mod_eq_of_lt (show (p.2 : ℕ) + 1 < n + 1 by omega)]
  rw [squarePlaquetteM, hx, rectangleUp_vertex hj, rectangleLeft_vertex hi p.1.isLt.le]
  rfl

/-- **`HBtr` at a plaquette of the bulk**: `ξ_p = P_a P_b P_e P_f`, with `e` the upper and `f` the
left link at the upper left corner (Fig. 2d). Source: arXiv:1805.05347, `HBtr`, lines 294–301,
Fig. 2d, and lines 584–615. -/
theorem globalConj_rectanglePlaquette_bulk [NeZero m] [NeZero n] (p : Fin m × Fin n)
    (hi : 0 < (p.1 : ℕ)) (hj : (p.2 : ℕ) + 1 < n) {U W : _ → Matrix k k R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j))
    (hW : ∀ ℓ i j, IsLinkOp S.P ℓ (W ℓ i j) ∧ S.CommutesWithModes (W ℓ i j)) {Ω : R}
    (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (trace (U (.inl (p.1, p.2.castSucc)) * U (.inr (p.1.succ, p.2)) *
        W (.inl (p.1, p.2.succ)) * W (.inr (p.1.castSucc, p.2)))) * Ω =
      S.P (.inl (p.1, p.2.castSucc)) * S.P (.inr (p.1.succ, p.2)) *
        S.P (rectangleVert m n p.1 (p.2 + 1)) * S.P (rectangleHor m n (p.1 - 1) (p.2 + 1)) *
        trace (U (.inl (p.1, p.2.castSucc)) * U (.inr (p.1.succ, p.2)) *
          W (.inl (p.1, p.2.succ)) * W (.inr (p.1.castSucc, p.2))) * Ω := by
  rw [S.globalConj_rectanglePlaquette p hU hW hΩ, squarePlaquetteM_bulk hi hj]
  simp [mul_assoc]

/-! ### Strings in the bulk -/

variable [NeZero m] [NeZero n] [DecidableEq k]

/-- **`mestr` on the square lattice.** For the horizontal string of `L ≥ 1` links in the row `b`
from `x = (a₀, b)` to `y = (a₀ + L, b)`, in the bulk (`0 < a₀`, `a₀ + L ≤ m`, `0 < b < n`),
`Φ(ψ_x† U_1 ⋯ U_L ψ_y) Ω = -i^L ξ_𝓜 η_x† U_1 ⋯ U_L η_y Ω` with `η_x† = ψ_x† c_x`,
`η_y = c_y ψ_y` and `ξ_𝓜 = ∏_{0 ≤ j < L} P_{up j} P_{hor j} · P_{down 0} P_{down L}` (Fig. 2e):
`hor j` the link from `(a₀ + j - 1, b)` to `(a₀ + j, b)`, `up j` and `down j` the upper and lower
links at `(a₀ + j, b)`. Source: arXiv:1805.05347, `mes0` and `mestr`, lines 303–316, Fig. 2e. -/
theorem globalConj_rectangleMeson {a₀ b L : ℕ} (hL : L ≠ 0) (ha₀ : 0 < a₀) (haL : a₀ + L ≤ m)
    (hb₀ : 0 < b) (hb : b < n) {U : _ → Matrix k k R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j)) {ψd ψ : k → R}
    (hψ : ∀ i, S.AnticommutesWithModes (ψd i) ∧ S.AnticommutesWithModes (ψ i) ∧
      ∀ ℓ, Commute (ψd i) (S.P ℓ) ∧ Commute (ψ i) (S.P ℓ))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range L).map fun j ↦ U (rectangleHor m n (a₀ + j) b)).prod *ᵥ
        ψ)) * Ω =
      (-(Complex.I ^ L)) • (xiMeson S.P (fun j ↦ rectangleHor m n (a₀ + j - 1) b)
          (fun j ↦ rectangleVert m n (a₀ + j) b) (fun j ↦ rectangleVert m n (a₀ + j) (b - 1)) L *
        ((fun i ↦ ψd i * S.c (rectangleVertex m n a₀ b)) ⬝ᵥ
          (((List.range L).map fun j ↦ U (rectangleHor m n (a₀ + j) b)).prod *ᵥ
            fun i ↦ S.c (rectangleVertex m n (a₀ + L) b) * ψ i))) * Ω := by
  have h := S.globalConj_meson (hor := fun j ↦ rectangleHor m n (a₀ + j - 1) b)
    (up := fun j ↦ rectangleVert m n (a₀ + j) b)
    (down := fun j ↦ rectangleVert m n (a₀ + j) (b - 1))
    (z := fun j ↦ rectangleVertex m n (a₀ + j) b) hL
    (fun i hi j hj ↦ ⟨fun h ↦ by have := rectangleHor_inj (by omega) (by omega) h; omega,
      Sum.inr_ne_inl, Sum.inr_ne_inl⟩)
    (fun j hj ↦ by
      simp only [show a₀ + (j + 1) - 1 = a₀ + j by omega]
      exact ⟨src_rectangleHor (by omega), dst_rectangleHor (by omega)⟩)
    (fun j hj ↦ by
      simp only [show a₀ + (j + 1) - 1 = a₀ + j by omega]
      exact squareOrder_links_bulk (by omega) (by omega) hb₀ hb)
    (squareOrder_links_left_down (by omega) haL hb₀ hb.le) hU hψ hΩ
  simp only [show ∀ j, a₀ + (j + 1) - 1 = a₀ + j from fun j ↦ by omega, add_zero] at h
  exact h

/-- **The transformed string up on the square lattice.** For the vertical string of `L ≥ 1` links
in the column `a` from `x = (a, b₀)` to `y = (a, b₀ + L)`, in the bulk (`0 < a < m`, `0 < b₀`,
`b₀ + L ≤ n`), `Φ(ψ_x† U_1 ⋯ U_L ψ_y) Ω = -i^L ξ η_x† U_1 ⋯ U_L η_y Ω` with
`ξ = ∏_{0 ≤ j < L} P_{left j} P_{ver j}`: `ver j` the link from `(a, b₀ + j - 1)` to
`(a, b₀ + j)` and `left j` the left link at `(a, b₀ + j)`. An extension of the source (line 304).
Source: arXiv:1805.05347, `Urtrans` and `sgnfactors` (lines 244–255), `mes0` and `mestr`
(lines 303–316). -/
theorem globalConj_rectangleVertMeson {a b₀ L : ℕ} (hL : L ≠ 0) (ha₀ : 0 < a) (ha : a < m)
    (hb₀ : 0 < b₀) (hbL : b₀ + L ≤ n) {U : _ → Matrix k k R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j)) {ψd ψ : k → R}
    (hψ : ∀ i, S.AnticommutesWithModes (ψd i) ∧ S.AnticommutesWithModes (ψ i) ∧
      ∀ ℓ, Commute (ψd i) (S.P ℓ) ∧ Commute (ψ i) (S.P ℓ))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range L).map fun j ↦ U (rectangleVert m n a (b₀ + j))).prod *ᵥ
        ψ)) * Ω =
      (-(Complex.I ^ L)) • (xiVertMeson S.P (fun j ↦ rectangleVert m n a (b₀ + j - 1))
          (fun j ↦ rectangleHor m n (a - 1) (b₀ + j)) L *
        ((fun i ↦ ψd i * S.c (rectangleVertex m n a b₀)) ⬝ᵥ
          (((List.range L).map fun j ↦ U (rectangleVert m n a (b₀ + j))).prod *ᵥ
            fun i ↦ S.c (rectangleVertex m n a (b₀ + L)) * ψ i))) * Ω := by
  have h := S.globalConj_vertMeson (ver := fun j ↦ rectangleVert m n a (b₀ + j - 1))
    (right := fun j ↦ rectangleHor m n a (b₀ + j))
    (left := fun j ↦ rectangleHor m n (a - 1) (b₀ + j))
    (z := fun j ↦ rectangleVertex m n a (b₀ + j)) hL
    (fun i hi j hj h ↦ by have := rectangleVert_inj (by omega) (by omega) h; omega)
    (fun j hj ↦ by
      simp only [show b₀ + (j + 1) - 1 = b₀ + j by omega]
      exact ⟨src_rectangleVert (by omega), dst_rectangleVert (by omega)⟩)
    (fun j hj ↦ by
      simp only [show b₀ + (j + 1) - 1 = b₀ + j by omega]
      exact squareOrder_links_bulk ha₀ ha (by omega) (by omega))
    (squareOrder_links_down (by omega) hbL) hU hψ hΩ
  simp only [show ∀ j, b₀ + (j + 1) - 1 = b₀ + j from fun j ↦ by omega, add_zero] at h
  exact h

/-- **The transformed string to the left on the square lattice.** For the horizontal string of
`L ≥ 1` links in the row `b` from `x = (a₀ + L, b)` to the left to `y = (a₀, b)`, in the bulk
(`0 < a₀`, `a₀ + L ≤ m`, `0 < b < n`), with matrices `W` on the links (the adjoint link variables
in the source), `Φ(ψ_x† W_L ⋯ W_1 ψ_y) Ω = i^L ξ_𝓜 η_x† W_L ⋯ W_1 η_y Ω`, with `ξ_𝓜` the sign
factor of the string to the right from `y` to `x` as in
`LGT.FermionElimination.Setup.globalConj_rectangleMeson`. An extension of the source
(line 304). Source: arXiv:1805.05347, `Urtrans` and `sgnfactors` (lines 244–255), `mes0` and
`mestr` (lines 303–316). -/
theorem globalConj_rectangleLeftMeson {a₀ b L : ℕ} (hL : L ≠ 0) (ha₀ : 0 < a₀)
    (haL : a₀ + L ≤ m) (hb₀ : 0 < b) (hb : b < n) {W : _ → Matrix k k R}
    (hW : ∀ ℓ i j, IsLinkOp S.P ℓ (W ℓ i j) ∧ S.CommutesWithModes (W ℓ i j)) {ψd ψ : k → R}
    (hψ : ∀ i, S.AnticommutesWithModes (ψd i) ∧ S.AnticommutesWithModes (ψ i) ∧
      ∀ ℓ, Commute (ψd i) (S.P ℓ) ∧ Commute (ψ i) (S.P ℓ))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range L).reverse.map fun j ↦
        W (rectangleHor m n (a₀ + j) b)).prod *ᵥ ψ)) * Ω =
      Complex.I ^ L • (xiMeson S.P (fun j ↦ rectangleHor m n (a₀ + j - 1) b)
          (fun j ↦ rectangleVert m n (a₀ + j) b) (fun j ↦ rectangleVert m n (a₀ + j) (b - 1)) L *
        ((fun i ↦ ψd i * S.c (rectangleVertex m n (a₀ + L) b)) ⬝ᵥ
          (((List.range L).reverse.map fun j ↦ W (rectangleHor m n (a₀ + j) b)).prod *ᵥ
            fun i ↦ S.c (rectangleVertex m n a₀ b) * ψ i))) * Ω := by
  have h := S.globalConj_leftMeson (hor := fun j ↦ rectangleHor m n (a₀ + j - 1) b)
    (up := fun j ↦ rectangleVert m n (a₀ + j) b)
    (down := fun j ↦ rectangleVert m n (a₀ + j) (b - 1))
    (z := fun j ↦ rectangleVertex m n (a₀ + j) b) hL
    (fun i hi j hj h ↦ by have := rectangleHor_inj (by omega) (by omega) h; omega)
    (fun j hj ↦ by
      simp only [show a₀ + (j + 1) - 1 = a₀ + j by omega]
      exact ⟨src_rectangleHor (by omega), dst_rectangleHor (by omega)⟩)
    (fun j hj ↦ by
      simp only [show a₀ + (j + 1) - 1 = a₀ + j by omega]
      exact squareOrder_links_bulk (by omega) (by omega) hb₀ hb)
    (squareOrder_links_left_down (by omega) haL hb₀ hb.le) hW hψ hΩ
  simp only [show ∀ j, a₀ + (j + 1) - 1 = a₀ + j from fun j ↦ by omega, add_zero] at h
  exact h

/-- **The transformed string down on the square lattice.** For the vertical string of `L ≥ 1`
links in the column `a` from `x = (a, b₀ + L)` down to `y = (a, b₀)`, in the bulk (`0 < a < m`,
`0 < b₀`, `b₀ + L ≤ n`), with matrices `W` on the links,
`Φ(ψ_x† W_L ⋯ W_1 ψ_y) Ω = i^L ξ η_x† W_L ⋯ W_1 η_y Ω`, with `ξ` the sign factor of the string
up from `y` to `x` as in `LGT.FermionElimination.Setup.globalConj_rectangleVertMeson`. An
extension of the source (line 304). Source: arXiv:1805.05347, `Urtrans` and `sgnfactors`
(lines 244–255), `mes0` and `mestr` (lines 303–316). -/
theorem globalConj_rectangleDownMeson {a b₀ L : ℕ} (ha₀ : 0 < a) (ha : a < m)
    (hb₀ : 0 < b₀) (hbL : b₀ + L ≤ n) {W : _ → Matrix k k R}
    (hW : ∀ ℓ i j, IsLinkOp S.P ℓ (W ℓ i j) ∧ S.CommutesWithModes (W ℓ i j)) {ψd ψ : k → R}
    (hψ : ∀ i, S.AnticommutesWithModes (ψd i) ∧ S.AnticommutesWithModes (ψ i) ∧
      ∀ ℓ, Commute (ψd i) (S.P ℓ) ∧ Commute (ψ i) (S.P ℓ))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range L).reverse.map fun j ↦
        W (rectangleVert m n a (b₀ + j))).prod *ᵥ ψ)) * Ω =
      Complex.I ^ L • (xiVertMeson S.P (fun j ↦ rectangleVert m n a (b₀ + j - 1))
          (fun j ↦ rectangleHor m n (a - 1) (b₀ + j)) L *
        ((fun i ↦ ψd i * S.c (rectangleVertex m n a (b₀ + L))) ⬝ᵥ
          (((List.range L).reverse.map fun j ↦ W (rectangleVert m n a (b₀ + j))).prod *ᵥ
            fun i ↦ S.c (rectangleVertex m n a b₀) * ψ i))) * Ω := by
  have h := S.globalConj_downMeson (ver := fun j ↦ rectangleVert m n a (b₀ + j - 1))
    (right := fun j ↦ rectangleHor m n a (b₀ + j))
    (left := fun j ↦ rectangleHor m n (a - 1) (b₀ + j))
    (z := fun j ↦ rectangleVertex m n a (b₀ + j))
    (fun i hi j hj h ↦ by have := rectangleVert_inj (by omega) (by omega) h; omega)
    (fun j hj ↦ by
      simp only [show b₀ + (j + 1) - 1 = b₀ + j by omega]
      exact ⟨src_rectangleVert (by omega), dst_rectangleVert (by omega)⟩)
    (fun j hj ↦ by
      simp only [show b₀ + (j + 1) - 1 = b₀ + j by omega]
      exact squareOrder_links_bulk ha₀ ha (by omega) (by omega))
    (squareOrder_links_down (by omega) hbL) hW hψ hΩ
  simp only [show ∀ j, b₀ + (j + 1) - 1 = b₀ + j from fun j ↦ by omega, add_zero] at h
  exact h

end Setup

end FermionElimination

end LGT

end
