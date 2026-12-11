/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FermionElimination.GeneralTerms

/-!
# Elimination of fermionic matter: the transformed plaquette and mesons in the bulk

`LGT.FermionElimination.plaquette_transform` and `LGT.FermionElimination.meson_transform`
compute the transformed plaquette term (`HBtr`) and horizontal meson operator (`mestr`) for any
ring endomorphism that acts on the link variables by `Urtrans`. For the conjugation `Φ` by the
transformation `𝒰 = ∏_x 𝒰_x` of `LGT.FermionElimination.Setup.globalConj`, the plaquette and
string terms at every plaquette and string, at the boundary included, are computed in
`LGTLean.Reduction.FermionElimination.GeneralTerms`, with the sign factor a product of the
operators `P` over the lists of links after each link of the path. This file specializes those
statements to the bulk of a lattice with the order right, up, left, down (`h, v, h', v'`) at every
vertex (Fig. 2a), where the lists are given by the named neighbouring links, and recovers the sign
factors `ξ_p` and `ξ_𝓜` of Fig. 2d, 2e. It adds the analogous statement for strings along the
vertical direction, which the source does not treat.

The vacuum `Ω` of the modes of type II enters through `f_ℓ f_ℓ† Ω = Ω` for every link, that is
`f_ℓ Ω_II = 0`.

Source: Zohar and Cirac, arXiv:1805.05347, `HB` (line 107), `HBtr` (lines 294–301), `mes0` and
`mestr` (lines 303–316), Fig. 2a, 2d, 2e, and appendix B, lines 591–615.

## Main results

* `LGT.FermionElimination.LinkOrder.prod_xiLinks_horString`,
  `LGT.FermionElimination.LinkOrder.prod_xiLinks_vertString` — the sign factors of the links of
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

/-- **The vertices of a horizontal string in the bulk are distinct**: if the order at `z_j` is
`hor (j + 1), up j, hor j, down j` for `j < L` and ends with `hor L, down L` at `z_L`, with the
links `hor 0, …, hor L` distinct, then `z_0, …, z_L` are distinct. -/
theorem horString_injective {hor up down : ℕ → E} {z : ℕ → V} {L : ℕ}
    (hdist : ∀ i ≤ L, ∀ j ≤ L, hor i = hor j → i = j)
    (hlinks : ∀ j < L, O.links (z j) = [hor (j + 1), up j, hor j, down j]) {B : List E}
    (hlast : O.links (z L) = B ++ [hor L, down L]) :
    ∀ i ≤ L, ∀ j ≤ L, z i = z j → i = j := by
  have hne : ∀ i j, i < j → j ≤ L → z i ≠ z j := by
    intro i j hij hj h
    have hi := hlinks i (by omega)
    rcases Nat.lt_or_ge j L with hjL | hjL
    · rw [h, hlinks j hjL, List.cons.injEq] at hi
      have := hdist (j + 1) hjL (i + 1) (by omega) hi.1
      omega
    · obtain rfl : j = L := by omega
      rw [h, hlast] at hi
      have := congrArg List.reverse hi
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.reverse_append, List.cons.injEq] at this
      have := hdist j le_rfl i (by omega) this.2.1
      omega
  intro i hi j hj h
  rcases lt_trichotomy i j with hij | rfl | hij
  exacts [absurd h (hne i j hij hj), rfl, absurd h.symm (hne j i hij hi)]

/-- **The vertices of a vertical string in the bulk are distinct**: if the order at `z_j` is
`right j, ver (j + 1), left j, ver j` for `j < L` and ends with `ver L` at `z_L`, with the links
`ver 0, …, ver L` distinct, then `z_0, …, z_L` are distinct. -/
theorem vertString_injective {ver right left : ℕ → E} {z : ℕ → V} {L : ℕ}
    (hdist : ∀ i ≤ L, ∀ j ≤ L, ver i = ver j → i = j)
    (hlinks : ∀ j < L, O.links (z j) = [right j, ver (j + 1), left j, ver j]) {B : List E}
    (hlast : O.links (z L) = B ++ [ver L]) :
    ∀ i ≤ L, ∀ j ≤ L, z i = z j → i = j := by
  have hne : ∀ i j, i < j → j ≤ L → z i ≠ z j := by
    intro i j hij hj h
    have hi := hlinks i (by omega)
    rcases Nat.lt_or_ge j L with hjL | hjL
    · rw [h, hlinks j hjL, List.cons.injEq, List.cons.injEq] at hi
      have := hdist (j + 1) hjL (i + 1) (by omega) hi.2.1
      omega
    · obtain rfl : j = L := by omega
      rw [h, hlast] at hi
      have := congrArg List.getLast? hi
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, List.getLast?_append,
        Option.some_or, Option.some.injEq] at this
      have := hdist j le_rfl i (by omega) this
      omega
  intro i hi j hj h
  rcases lt_trichotomy i j with hij | rfl | hij
  exacts [absurd h (hne i j hij hj), rfl, absurd h.symm (hne j i hij hi)]

variable [DecidableEq E] {S : Type*} [Ring S] {P : E → S}

/-- **The sign factor of a horizontal string in the bulk is `ξ_𝓜`**: for the order
`h, v, h', v'` along the string of `L ≥ 1` links `hor (j + 1)` from `z_j` to `z_{j+1}`, the
product of the operators `P` over the lists `xiLinks (hor (j + 1))` is `ξ_𝓜`. Source:
arXiv:1805.05347, `sgnfactors` (lines 250–253), `mestr` (lines 312–316) and Fig. 2e. -/
theorem prod_xiLinks_horString (hP : IsParityFamily P) {hor up down : ℕ → E} {z : ℕ → V}
    {L : ℕ} (hL : L ≠ 0)
    (hz : ∀ j < L, Λ.src (hor (j + 1)) = z j ∧ Λ.dst (hor (j + 1)) = z (j + 1))
    (hlinks : ∀ j < L, O.links (z j) = [hor (j + 1), up j, hor j, down j]) {B : List E}
    (hlast : O.links (z L) = B ++ [hor L, down L]) :
    (((List.range L).flatMap fun j ↦ O.xiLinks (hor (j + 1))).map P).prod =
      xiMeson P hor up down L := by
  rw [prod_map_flatMap_range, ← prod_range_xiHor hP hor up down hL]
  refine congrArg List.prod (List.map_congr_left fun j hj ↦ ?_)
  have hj := List.mem_range.mp hj
  obtain ⟨By, hy⟩ : ∃ By, O.links (z (j + 1)) = By ++ [hor (j + 1), down (j + 1)] := by
    rcases Nat.lt_or_ge (j + 1) L with h | h
    · exact ⟨[hor (j + 1 + 1), up (j + 1)], hlinks (j + 1) h⟩
    · obtain rfl : j + 1 = L := by omega
      exact ⟨B, hlast⟩
  rw [xiLinks, (hz j hj).1, (hz j hj).2, O.after_eq (B := []) (by rw [hlinks j hj]; rfl),
    O.after_eq hy]
  rfl

/-- **The sign factor of a vertical string in the bulk**: for the order `h, v, h', v'` along the
string of `L` links `ver (j + 1)` from `z_j` up to `z_{j+1}`, the product of the operators `P`
over the lists `xiLinks (ver (j + 1))` is `LGT.FermionElimination.xiVertMeson`. -/
theorem prod_xiLinks_vertString {ver right left : ℕ → E} {z : ℕ → V} {L : ℕ}
    (hz : ∀ j < L, Λ.src (ver (j + 1)) = z j ∧ Λ.dst (ver (j + 1)) = z (j + 1))
    (hlinks : ∀ j < L, O.links (z j) = [right j, ver (j + 1), left j, ver j]) {B : List E}
    (hlast : O.links (z L) = B ++ [ver L]) :
    (((List.range L).flatMap fun j ↦ O.xiLinks (ver (j + 1))).map P).prod =
      xiVertMeson P ver left L := by
  rw [prod_map_flatMap_range, xiVertMeson]
  refine congrArg List.prod (List.map_congr_left fun j hj ↦ ?_)
  have hj := List.mem_range.mp hj
  obtain ⟨By, hy⟩ : ∃ By, O.links (z (j + 1)) = By ++ [ver (j + 1)] := by
    rcases Nat.lt_or_ge (j + 1) L with h | h
    · exact ⟨[right (j + 1), ver (j + 1 + 1), left (j + 1)], by rw [hlinks (j + 1) h]; rfl⟩
    · obtain rfl : j + 1 = L := by omega
      exact ⟨B, hlast⟩
  rw [xiLinks, (hz j hj).1, (hz j hj).2, O.after_eq (B := [right j]) (by rw [hlinks j hj]; rfl),
    O.after_eq hy]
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
arXiv:1805.05347, `HBtr`, lines 294–301, and lines 591–615. -/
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
lines 591–615. -/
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
    (hL : L ≠ 0)
    (hdist : ∀ i ≤ L, ∀ j ≤ L, (hor i = hor j → i = j) ∧ up i ≠ hor j ∧ down i ≠ hor j)
    (hz : ∀ j < L, Λ.src (hor (j + 1)) = z j ∧ Λ.dst (hor (j + 1)) = z (j + 1))
    (hlinks : ∀ j < L, O.links (z j) = [hor (j + 1), up j, hor j, down j]) {B : List E}
    (hlast : O.links (z L) = B ++ [hor L, down L]) {U : E → Matrix n n R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j)) {ψd ψ : n → R}
    (hψ : ∀ m, S.AnticommutesWithModes (ψd m) ∧ S.AnticommutesWithModes (ψ m) ∧
      ∀ ℓ, Commute (ψd m) (S.P ℓ) ∧ Commute (ψ m) (S.P ℓ))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range L).map fun j ↦ U (hor (j + 1))).prod *ᵥ ψ)) * Ω =
      (-(Complex.I ^ L)) • (xiMeson S.P hor up down L *
        ((fun m ↦ ψd m * S.c (z 0)) ⬝ᵥ (((List.range L).map fun j ↦ U (hor (j + 1))).prod *ᵥ
          fun m ↦ S.c (z L) * ψ m))) * Ω := by
  classical
  have hinj := O.horString_injective (fun i hi j hj ↦ (hdist i hi j hj).1) hlinks hlast
  have hξ := O.prod_xiLinks_horString S.parity hL hz hlinks hlast
  have h := S.globalConj_string_of_order (v := z) (ℓ := fun j ↦ hor (j + 1))
    (W := fun j ↦ U (hor (j + 1))) hL hz hinj
    (fun j h ↦ ⟨[], [up (j + 1)], [down (j + 1)], by rw [hlinks (j + 1) h]; rfl⟩)
    (fun j _ a b ↦ hU _ a b) hψ hΩ
  rw [h, hξ, smul_mul_assoc]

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
    (hL : L ≠ 0) (hdist : ∀ i ≤ L, ∀ j ≤ L, ver i = ver j → i = j)
    (hz : ∀ j < L, Λ.src (ver (j + 1)) = z j ∧ Λ.dst (ver (j + 1)) = z (j + 1))
    (hlinks : ∀ j < L, O.links (z j) = [right j, ver (j + 1), left j, ver j]) {B : List E}
    (hlast : O.links (z L) = B ++ [ver L]) {U : E → Matrix n n R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j)) {ψd ψ : n → R}
    (hψ : ∀ m, S.AnticommutesWithModes (ψd m) ∧ S.AnticommutesWithModes (ψ m) ∧
      ∀ ℓ, Commute (ψd m) (S.P ℓ) ∧ Commute (ψ m) (S.P ℓ))
    {Ω : R} (hΩ : ∀ ℓ, S.ffDag ℓ * Ω = Ω) :
    S.globalConj (ψd ⬝ᵥ (((List.range L).map fun j ↦ U (ver (j + 1))).prod *ᵥ ψ)) * Ω =
      (-(Complex.I ^ L)) • (xiVertMeson S.P ver left L *
        ((fun m ↦ ψd m * S.c (z 0)) ⬝ᵥ (((List.range L).map fun j ↦ U (ver (j + 1))).prod *ᵥ
          fun m ↦ S.c (z L) * ψ m))) * Ω := by
  classical
  have hinj := O.vertString_injective hdist hlinks hlast
  have hξ := O.prod_xiLinks_vertString (P := S.P) hz hlinks hlast
  have h := S.globalConj_string_of_order (v := z) (ℓ := fun j ↦ ver (j + 1))
    (W := fun j ↦ U (ver (j + 1))) hL hz hinj
    (fun j h ↦ ⟨[right (j + 1)], [left (j + 1)], [], by rw [hlinks (j + 1) h]; rfl⟩)
    (fun j _ a b ↦ hU _ a b) hψ hΩ
  rw [h, hξ, smul_mul_assoc]

end Setup

end FermionElimination

end LGT

end
