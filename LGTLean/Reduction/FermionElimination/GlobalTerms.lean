/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FermionElimination.PathTerms

/-!
# Elimination of fermionic matter: the transformed plaquette and mesons in the bulk

`LGT.FermionElimination.plaquette_transform` and `LGT.FermionElimination.meson_transform`
compute the transformed plaquette term (`HBtr`) and horizontal meson operator (`mestr`) for any
ring endomorphism that acts on the link variables by `Urtrans`. For the conjugation `Φ` by the
transformation `𝒰 = ∏_x 𝒰_x` of `LGT.FermionElimination.Setup.globalConj`, the plaquette and
string terms at every plaquette and string, at the boundary included, are computed in
`LGTLean.Reduction.FermionElimination.GeneralTerms` and
`LGTLean.Reduction.FermionElimination.PathTerms`, with the sign factor a product of the
operators `P` over the lists of links after each link of the path. This file specializes those
statements to the bulk of a lattice with the order right, up, left, down (`h, v, h', v'`) at every
vertex (Fig. 2a), where the lists are given by the named neighbouring links, and recovers the sign
factors `ξ_p` and `ξ_𝓜` of Fig. 2d, 2e. It adds the analogous statement for strings along the
vertical direction, which the source does not treat.

The vacuum `Ω` of the modes of type II enters through `f_ℓ f_ℓ† Ω = Ω` for every link, that is
`f_ℓ Ω_II = 0`.

Source: Zohar and Cirac, arXiv:1805.05347, `HB` (line 107), `HBtr` (lines 294–301), `mes0` and
`mestr` (lines 303–316), Fig. 2a, 2d, 2e, and appendix B, lines 584–615.

## Main definitions

* `LGT.FermionElimination.LinkOrder.IsHorString`, `LGT.FermionElimination.LinkOrder.IsVertString` —
  a horizontal or vertical string in the bulk: its links, the neighbouring links and the order at
  its vertices.

## Main results

* `LGT.FermionElimination.LinkOrder.IsHorString.prod_xiLinks`,
  `LGT.FermionElimination.LinkOrder.IsVertString.prod_xiLinks` — the sign factors of the links of
  a horizontal and a vertical string in the bulk multiply to `ξ_𝓜` and to its vertical analogue.
* `LGT.FermionElimination.Setup.globalConj_plaquette` — `HBtr` for the plaquette operator.
* `LGT.FermionElimination.Setup.globalConj_plaquette_adjoint` — `HBtr` for its Hermitian
  conjugate.
* `LGT.FermionElimination.Setup.globalConj_meson` — `mestr`.
* `LGT.FermionElimination.Setup.globalConj_vertMeson` — the transformed vertical meson, an
  extension of the source.
-/

noncomputable section

namespace LGT

namespace FermionElimination

namespace LinkOrder

variable {V E : Type*} {Λ : Lattice V E} (O : LinkOrder Λ)

/-- **A horizontal string in the bulk** of a lattice with the order `h, v, h', v'`: the links
`hor (j + 1)` from `z_j` to `z_{j+1}` for `j < L`, with `up j`, `down j` the upper and lower link at
`z_j` and `hor 0` the link to the left of `z_0`; at the last vertex `z_L` only the left and lower
links are named. Source: arXiv:1805.05347, Fig. 2a and 2e. -/
structure IsHorString (hor up down : ℕ → E) (z : ℕ → V) (L : ℕ) : Prop where
  ends : ∀ j < L, Λ.src (hor (j + 1)) = z j ∧ Λ.dst (hor (j + 1)) = z (j + 1)
  links : ∀ j < L, O.links (z j) = [hor (j + 1), up j, hor j, down j]
  last : ∃ B, O.links (z L) = B ++ [hor L, down L]

/-- **A vertical string in the bulk** of a lattice with the order `h, v, h', v'`: the links
`ver (j + 1)` from `z_j` up to `z_{j+1}` for `j < L`, with `right j`, `left j` the right and left
link at `z_j` and `ver 0` the link below `z_0`; at the last vertex `z_L` only the lower link is
named. Source: arXiv:1805.05347, Fig. 2a. -/
structure IsVertString (ver right left : ℕ → E) (z : ℕ → V) (L : ℕ) : Prop where
  ends : ∀ j < L, Λ.src (ver (j + 1)) = z j ∧ Λ.dst (ver (j + 1)) = z (j + 1)
  links : ∀ j < L, O.links (z j) = [right j, ver (j + 1), left j, ver j]
  last : ∃ B, O.links (z L) = B ++ [ver L]

variable {O} {hor up down ver right left : ℕ → E} {z : ℕ → V} {L : ℕ}

theorem IsHorString.exists_links (h : O.IsHorString hor up down z L) {j : ℕ} (hj : j ≤ L) :
    ∃ B, O.links (z j) = B ++ [hor j, down j] := by
  rcases hj.eq_or_lt with rfl | hj
  exacts [h.last, ⟨[hor (j + 1), up j], h.links j hj⟩]

theorem IsVertString.exists_links (h : O.IsVertString ver right left z L) {j : ℕ} (hj : j ≤ L) :
    ∃ B, O.links (z j) = B ++ [ver j] := by
  rcases hj.eq_or_lt with rfl | hj
  exacts [h.last, ⟨[right j, ver (j + 1), left j], h.links j hj⟩]

/-- **The vertices of a horizontal string in the bulk are distinct** if its links are. -/
theorem IsHorString.injective (h : O.IsHorString hor up down z L)
    (hdist : ∀ i ≤ L, ∀ j ≤ L, hor i = hor j → i = j) :
    ∀ i ≤ L, ∀ j ≤ L, z i = z j → i = j := by
  intro i hi j hj hij
  obtain ⟨B, hB⟩ := h.exists_links hi
  obtain ⟨C, hC⟩ := h.exists_links hj
  rw [hij, hC] at hB
  exact hdist i hi j hj (List.cons.inj (List.append_inj_right' hB rfl)).1.symm

/-- **The vertices of a vertical string in the bulk are distinct** if its links are. -/
theorem IsVertString.injective (h : O.IsVertString ver right left z L)
    (hdist : ∀ i ≤ L, ∀ j ≤ L, ver i = ver j → i = j) :
    ∀ i ≤ L, ∀ j ≤ L, z i = z j → i = j := by
  intro i hi j hj hij
  obtain ⟨B, hB⟩ := h.exists_links hi
  obtain ⟨C, hC⟩ := h.exists_links hj
  rw [hij, hC] at hB
  exact hdist i hi j hj (List.cons.inj (List.append_inj_right' hB rfl)).1.symm

/-- The outgoing link of a horizontal string comes before the incoming one. -/
theorem IsHorString.order (h : O.IsHorString hor up down z L) (j : ℕ) (hj : j + 1 < L) :
    ∃ B M A, O.links (z (j + 1)) = B ++ hor (j + 1 + 1) :: (M ++ hor (j + 1) :: A) :=
  ⟨[], [up (j + 1)], [down (j + 1)], by rw [h.links _ hj]; rfl⟩

/-- The outgoing link of a vertical string comes before the incoming one. -/
theorem IsVertString.order (h : O.IsVertString ver right left z L) (j : ℕ) (hj : j + 1 < L) :
    ∃ B M A, O.links (z (j + 1)) = B ++ ver (j + 1 + 1) :: (M ++ ver (j + 1) :: A) :=
  ⟨[right (j + 1)], [left (j + 1)], [], by rw [h.links _ hj]; rfl⟩

variable [DecidableEq E] {S : Type*} [Ring S] {P : E → S}

/-- **The sign factor of a horizontal string in the bulk is `ξ_𝓜`**: for the order
`h, v, h', v'` along the string of `L ≥ 1` links `hor (j + 1)` from `z_j` to `z_{j+1}`, the
product of the operators `P` over the lists `xiLinks (hor (j + 1))` is `ξ_𝓜`. Source:
arXiv:1805.05347, `sgnfactors` (lines 250–253), `mestr` (lines 310–315) and Fig. 2e. -/
theorem IsHorString.prod_xiLinks (h : O.IsHorString hor up down z L) (hP : IsParityFamily P)
    (hL : L ≠ 0) : (((List.range L).flatMap fun j ↦ O.xiLinks (hor (j + 1))).map P).prod =
      xiMeson P hor up down L := by
  rw [prod_map_flatMap_range, ← prod_range_xiHor hP hor up down hL]
  refine congrArg List.prod (List.map_congr_left fun j hj ↦ ?_)
  have hj := List.mem_range.mp hj
  obtain ⟨B, hB⟩ := h.exists_links hj
  rw [xiLinks, (h.ends j hj).1, (h.ends j hj).2,
    O.after_eq (B := []) (by rw [h.links j hj]; rfl), O.after_eq hB]
  rfl

/-- **The sign factor of a vertical string in the bulk**: for the order `h, v, h', v'` along the
string of `L` links `ver (j + 1)` from `z_j` up to `z_{j+1}`, the product of the operators `P`
over the lists `xiLinks (ver (j + 1))` is `LGT.FermionElimination.xiVertMeson`. -/
theorem IsVertString.prod_xiLinks (h : O.IsVertString ver right left z L) :
    (((List.range L).flatMap fun j ↦ O.xiLinks (ver (j + 1))).map P).prod =
      xiVertMeson P ver left L := by
  rw [prod_map_flatMap_range, xiVertMeson]
  refine congrArg List.prod (List.map_congr_left fun j hj ↦ ?_)
  have hj := List.mem_range.mp hj
  obtain ⟨B, hB⟩ := h.exists_links hj
  rw [xiLinks, (h.ends j hj).1, (h.ends j hj).2,
    O.after_eq (B := [right j]) (by rw [h.links j hj]; rfl), O.after_eq hB]
  simp

end LinkOrder

namespace Setup

open Matrix

variable {V E : Type*} {Λ : Lattice V E} {O : LinkOrder Λ} {R : Type*} [Ring R] [Algebra ℂ R]
  (S : Setup O R) {n : Type*} [Fintype V] [Fintype n]

omit [Fintype V] in
/-- The two diagonals of a plaquette in the bulk join different corners. -/
theorem plaquette_corners_ne {a b c d e f g k m : E} (hnd : [a, b, c, d, e, f, g, k, m].Nodup)
    {x₀ x₁ x₂ x₃ : V} {B₁ B₂ : List E} (h₀ : O.links x₀ = [a, d, g, k])
    (h₁ : O.links x₁ = B₁ ++ [b, a, m]) (h₂ : O.links x₂ = B₂ ++ [c, b])
    (h₃ : O.links x₃ = [c, e, f, d]) : x₀ ≠ x₂ ∧ x₁ ≠ x₃ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congrArg List.reverse (h₀.symm.trans (h ▸ h₂))
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.reverse_append, List.cons.injEq] at this
    exact hnd.2.1.2.2.2.2.2.1 this.1.symm
  · have := congrArg List.reverse (h₁.symm.trans (h ▸ h₃))
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.reverse_append, List.cons.injEq] at this
    exact hnd.2.2.2.1.2.2.2.2 this.1.symm

/-- **The transformed plaquette operator under `𝒰` in the bulk**, `HBtr`: on the vacuum `Ω` of the
modes of type II, `Φ(Tr(U_a U_b W_c W_d)) Ω = ξ_p Tr(U_a U_b W_c W_d) Ω` with
`ξ_p = P_a P_b P_e P_f`, for `W` the adjoint link variables (`W_ℓ = U_ℓ†` in the source). The
plaquette has corners `x₀` (lower left), `x₁`, `x₂`, `x₃` and links `a` from `x₀` to `x₁`, `b`
from `x₁` to `x₂`, `c` from `x₃` to `x₂` and `d` from `x₀` to `x₃`; `e`, `f` are the upper and
left link at `x₃`, `g`, `k` the left and lower link at `x₀`, and `m` the lower link at `x₁`
(Fig. 1b, 2d). This is `LGT.FermionElimination.Setup.globalConj_plaquette_of_order` with
`M₃ = [e, f]`; that statement also covers the plaquettes at the boundary. Source:
arXiv:1805.05347, `HBtr`, lines 294–301, and lines 584–615. -/
theorem globalConj_plaquette {a b c d e f g k m : E} (hnd : [a, b, c, d, e, f, g, k, m].Nodup)
    {x₀ x₁ x₂ x₃ : V} (ha : Λ.src a = x₀ ∧ Λ.dst a = x₁) (hb : Λ.src b = x₁ ∧ Λ.dst b = x₂)
    (hc : Λ.src c = x₃ ∧ Λ.dst c = x₂) (hd : Λ.src d = x₀ ∧ Λ.dst d = x₃) {B₁ B₂ : List E}
    (h₀ : O.links x₀ = [a, d, g, k]) (h₁ : O.links x₁ = B₁ ++ [b, a, m])
    (h₂ : O.links x₂ = B₂ ++ [c, b]) (h₃ : O.links x₃ = [c, e, f, d])
    {U W : E → Matrix n n R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j))
    (hW : ∀ ℓ i j, IsLinkOp S.P ℓ (W ℓ i j) ∧ S.CommutesWithModes (W ℓ i j)) {Ω : R}
    (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (trace (U a * U b * W c * W d)) * Ω =
      S.P a * S.P b * S.P e * S.P f * trace (U a * U b * W c * W d) * Ω := by
  obtain ⟨h₀₂, h₁₃⟩ := plaquette_corners_ne hnd h₀ h₁ h₂ h₃
  rw [S.globalConj_plaquette_of_order ha hb hc hd h₀₂ h₁₃ h₀ h₁ h₂ (M₃ := [e, f])
    (by rw [h₃]; rfl) hU hW hΩ]
  simp [mul_assoc]

/-- **The transformed Hermitian conjugate plaquette operator under `𝒰` in the bulk**, the `h.c.`
part of `HBtr`: under the hypotheses of `LGT.FermionElimination.Setup.globalConj_plaquette`,
`Φ(Tr(U_d U_c W_b W_a)) Ω = ξ_p Tr(U_d U_c W_b W_a) Ω` (with `W = U†` this is the Hermitian
conjugate of `Tr(U_a U_b U_c† U_d†)`). Source: arXiv:1805.05347, `HBtr`, lines 294–301, and
lines 584–615. -/
theorem globalConj_plaquette_adjoint {a b c d e f g k m : E}
    (hnd : [a, b, c, d, e, f, g, k, m].Nodup) {x₀ x₁ x₂ x₃ : V}
    (ha : Λ.src a = x₀ ∧ Λ.dst a = x₁) (hb : Λ.src b = x₁ ∧ Λ.dst b = x₂)
    (hc : Λ.src c = x₃ ∧ Λ.dst c = x₂) (hd : Λ.src d = x₀ ∧ Λ.dst d = x₃) {B₁ B₂ : List E}
    (h₀ : O.links x₀ = [a, d, g, k]) (h₁ : O.links x₁ = B₁ ++ [b, a, m])
    (h₂ : O.links x₂ = B₂ ++ [c, b]) (h₃ : O.links x₃ = [c, e, f, d])
    {U W : E → Matrix n n R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j))
    (hW : ∀ ℓ i j, IsLinkOp S.P ℓ (W ℓ i j) ∧ S.CommutesWithModes (W ℓ i j)) {Ω : R}
    (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (trace (U d * U c * W b * W a)) * Ω =
      S.P a * S.P b * S.P e * S.P f * trace (U d * U c * W b * W a) * Ω := by
  obtain ⟨h₀₂, h₁₃⟩ := plaquette_corners_ne hnd h₀ h₁ h₂ h₃
  rw [S.globalConj_plaquette_adjoint_of_order ha hb hc hd h₀₂ h₁₃ h₀ h₁ h₂ (M₃ := [e, f])
    (by rw [h₃]; rfl) hU hW hΩ]
  simp [mul_assoc]

/-- **The transformed meson operator under `𝒰`**, `mestr`: for the horizontal string of `L ≥ 1`
links from `x = z_0` to `y = z_L`, with `hor j` the link from `z_{j-1}` to `z_j`, `hor 0` the
link to the left of `x`, and `up j`, `down j` the upper and lower link at `z_j`,
`Φ(ψ_x† U_1 ⋯ U_L ψ_y) Ω = -i^L ξ_𝓜 η_x† U_1 ⋯ U_L η_y Ω` with `η_x† = ψ_x† c_x`,
`η_y = c_y ψ_y` (`etadef`) and `ξ_𝓜` the product of the operators `P` of the links circled in
Fig. 2e. The physical fermions `ψ` anticommute with the Majorana modes and commute with the
operators `P`. This is `LGT.FermionElimination.Setup.globalConj_string_of_order` in the bulk;
that statement also covers the strings at the boundary. Source: arXiv:1805.05347, `mes0` and
`mestr`, lines 303–316, and line 267. -/
theorem globalConj_meson [DecidableEq n] {hor up down : ℕ → E} {z : ℕ → V} {L : ℕ}
    (hL : L ≠ 0) (h : O.IsHorString hor up down z L)
    (hdist : ∀ i ≤ L, ∀ j ≤ L, hor i = hor j → i = j) {U : E → Matrix n n R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j)) {ψd ψ : n → R}
    (hψ : ∀ m, S.AnticommutesWithModes (ψd m) ∧ S.AnticommutesWithModes (ψ m) ∧
      ∀ ℓ, Commute (ψd m) (S.P ℓ) ∧ Commute (ψ m) (S.P ℓ))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range L).map fun j ↦ U (hor (j + 1))).prod *ᵥ ψ)) * Ω =
      (-(Complex.I ^ L)) • (xiMeson S.P hor up down L *
        ((fun m ↦ ψd m * S.c (z 0)) ⬝ᵥ (((List.range L).map fun j ↦ U (hor (j + 1))).prod *ᵥ
          fun m ↦ S.c (z L) * ψ m))) * Ω := by
  classical
  rw [S.globalConj_string_of_order hL h.ends (h.injective hdist) h.order
    (W := fun j ↦ U (hor (j + 1))) (fun j _ ↦ hU _) hψ hΩ, h.prod_xiLinks S.parity hL,
    smul_mul_assoc]

/-- **The transformed vertical meson operator under `𝒰`**: for the vertical string of `L ≥ 1`
links from `x = z_0` up to `y = z_L`, with `ver j` the link from `z_{j-1}` to `z_j`, `ver 0` the
link below `x`, and `right j`, `left j` the right and left link at `z_j`, in the bulk of a lattice
with the order `h, v, h', v'`,
`Φ(ψ_x† U_1 ⋯ U_L ψ_y) Ω = -i^L ξ η_x† U_1 ⋯ U_L η_y Ω` with `η_x† = ψ_x† c_x`, `η_y = c_y ψ_y`
(`etadef`) and `ξ = ∏_{0 ≤ j < L} P_{left j} P_{ver j}`
(`LGT.FermionElimination.xiVertMeson`): the left links at `z_0, …, z_{L-1}`, the lower link at
`x` and the links `ver 1, …, ver (L-1)` of the string. The coefficient is that of `mestr`.

The source states the transformation of the horizontal meson only (`mestr`, lines 303–316) and
says that mesons transform similarly (line 304); the vertical string is an extension of the
source. The strings at the boundary are covered by
`LGT.FermionElimination.Setup.globalConj_string_of_order`. Source: arXiv:1805.05347, `Urtrans`
and `sgnfactors` (lines 244–255), `etadef` (line 267), `mes0` and `mestr` (lines 303–316). -/
theorem globalConj_vertMeson [DecidableEq n] {ver right left : ℕ → E} {z : ℕ → V} {L : ℕ}
    (hL : L ≠ 0) (h : O.IsVertString ver right left z L)
    (hdist : ∀ i ≤ L, ∀ j ≤ L, ver i = ver j → i = j) {U : E → Matrix n n R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j)) {ψd ψ : n → R}
    (hψ : ∀ m, S.AnticommutesWithModes (ψd m) ∧ S.AnticommutesWithModes (ψ m) ∧
      ∀ ℓ, Commute (ψd m) (S.P ℓ) ∧ Commute (ψ m) (S.P ℓ))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range L).map fun j ↦ U (ver (j + 1))).prod *ᵥ ψ)) * Ω =
      (-(Complex.I ^ L)) • (xiVertMeson S.P ver left L *
        ((fun m ↦ ψd m * S.c (z 0)) ⬝ᵥ (((List.range L).map fun j ↦ U (ver (j + 1))).prod *ᵥ
          fun m ↦ S.c (z L) * ψ m))) * Ω := by
  classical
  rw [S.globalConj_string_of_order hL h.ends (h.injective hdist) h.order
    (W := fun j ↦ U (ver (j + 1))) (fun j _ ↦ hU _) hψ hΩ, h.prod_xiLinks, smul_mul_assoc]

end Setup

end FermionElimination

end LGT

end
