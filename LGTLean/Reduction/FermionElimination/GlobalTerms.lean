/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FermionElimination.Global
import LGTLean.Reduction.FermionElimination.Meson

/-!
# Elimination of fermionic matter: the transformed plaquette and meson under `𝒰`

`LGT.FermionElimination.plaquette_transform` and `LGT.FermionElimination.meson_transform`
compute the transformed plaquette term (`HBtr`) and horizontal meson operator (`mestr`) for any
ring endomorphism that acts on the link variables by `Urtrans`. This file applies them to the
conjugation `Φ` by the transformation `𝒰 = ∏_x 𝒰_x` of
`LGT.FermionElimination.Setup.globalConj`, for which `Urtrans` is a theorem
(`LGT.FermionElimination.Setup.urtrans_hor`, `LGT.FermionElimination.Setup.urtrans_vert`), so the
results carry no hypothesis on `Φ`.

The links at every vertex are ordered right, up, left, down (`h, v, h', v'`), as in Fig. 2a of
the source; the order at a vertex is given by the lists `O.links x`. The vacuum `Ω` of the modes
of type II enters through `f_ℓ f_ℓ† Ω = Ω` for every link, that is `f_ℓ Ω_II = 0`.

**Scope restriction (plaquettes and strings away from the boundary):** the plaquette statements
assume that the links `e, f` at the upper left corner, `g, k` at the lower left corner and `m` at
the lower right corner of the plaquette exist, and the meson statement that the left link at the
first vertex and the upper and lower links at the vertices of the string exist. On a large
enough torus this holds for every plaquette and string; with open boundaries it excludes the
plaquettes at the lower, left and upper boundary and the strings along the lower or upper
boundary or starting at the left boundary. The source does not treat boundaries. Documented in
`docs/paper-gaps/zc18_bulk_sign_factors.tex`.

Source: Zohar and Cirac, arXiv:1805.05347, `HB` (line 107), `HBtr` (lines 294–301), `mes0` and
`mestr` (lines 303–316), Fig. 2a, 2d, 2e, and appendix B, lines 591–615.

## Main results

* `LGT.FermionElimination.Setup.globalConj_plaquette` — `HBtr` for the plaquette operator.
* `LGT.FermionElimination.Setup.globalConj_plaquette_adjoint` — `HBtr` for its Hermitian
  conjugate.
* `LGT.FermionElimination.Setup.globalConj_meson` — `mestr`.
-/

noncomputable section

namespace LGT

namespace FermionElimination

namespace Setup

open Matrix

variable {V E : Type*} {Λ : Lattice V E} {O : LinkOrder Λ} {R : Type*} [Ring R] [Algebra ℂ R]
  (S : Setup O R) {n : Type*}

omit [Algebra ℂ R] in
theorem commutesWithLinks_c {U : E → Matrix n n R}
    (hU : ∀ ℓ i j, S.CommutesWithModes (U ℓ i j)) (x : V) :
    CommutesWithLinks S.P U (S.c x) :=
  fun ℓ ↦ ⟨(S.P_c ℓ x).symm, fun i j ↦ ((hU ℓ i j).1 x).symm⟩

/-- `1 - 2 f f†` commutes with the gauge field. -/
theorem commutesWithLinks_linkF {U : E → Matrix n n R}
    (hU : ∀ ℓ i j, S.CommutesWithModes (U ℓ i j)) (r : E) :
    CommutesWithLinks S.P U (S.linkF r) := fun ℓ ↦ by
  rw [linkF_eq]
  exact ⟨((S.P_ζ ℓ _ r).mul_right (S.P_ζ ℓ _ r)).symm.smul_left _, fun i j ↦
    (((hU ℓ i j).2 _ r (O.src_mem r)).mul_right ((hU ℓ i j).2 _ r (O.dst_mem r))).symm.smul_left
      _⟩

/-- `1 - 2 f f†` commutes with the Majorana modes of type I. -/
theorem commute_linkF_c (r : E) (x : V) : Commute (S.linkF r) (S.c x) := by
  rw [linkF_eq]
  exact ((commute_mul_of_anticomm (S.c_anticomm_ζ x _ r (O.src_mem r))
    (S.c_anticomm_ζ x _ r (O.dst_mem r))).smul_right _).symm

/-- `1 - 2 f f†` commutes with an element that anticommutes with the Majorana modes. -/
theorem commute_linkF_of_anticomm {w : R} (hw : S.AnticommutesWithModes w) (r : E) :
    Commute (S.linkF r) w := by
  rw [linkF_eq]
  exact ((commute_mul_of_anticomm (hw.2 _ r (O.src_mem r)) (hw.2 _ r (O.dst_mem r))).smul_right
    _).symm

variable [Fintype V]

/-- The four links of a plaquette transform by `Urtrans` with the sign factors of
`sgnfactors`, in the notation of `LGT.FermionElimination.plaquette_transform`. -/
theorem urtrans_plaquette {a b c d e f g k m : E} {x₀ x₁ x₂ x₃ : V}
    (ha : Λ.src a = x₀ ∧ Λ.dst a = x₁) (hb : Λ.src b = x₁ ∧ Λ.dst b = x₂)
    (hc : Λ.src c = x₃ ∧ Λ.dst c = x₂) (hd : Λ.src d = x₀ ∧ Λ.dst d = x₃) {B₁ B₂ : List E}
    (h₀ : O.links x₀ = [a, d, g, k]) (h₁ : O.links x₁ = B₁ ++ [b, a, m])
    (h₂ : O.links x₂ = B₂ ++ [c, b]) (h₃ : O.links x₃ = [c, e, f, d]) {U : E → Matrix n n R}
    (hU : ∀ ℓ i j, IsLinkOp S.P ℓ (U ℓ i j) ∧ S.CommutesWithModes (U ℓ i j)) :
    Urtrans (S.globalConj : R →+* R) (xiHor S.P d g k m) (S.linkF a) (S.c x₀) (S.c x₁) (U a) ∧
      Urtrans (S.globalConj : R →+* R) (xiVert S.P a m) (S.linkF b) (S.c x₁) (S.c x₂) (U b) ∧
      Urtrans (S.globalConj : R →+* R) (xiHor S.P e f d b) (S.linkF c) (S.c x₃) (S.c x₂)
        (U c) ∧
      Urtrans (S.globalConj : R →+* R) (xiVert S.P g k) (S.linkF d) (S.c x₀) (S.c x₃) (U d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := S.urtrans_hor (x₂ := d) (x₃ := g) (x₄ := k) (y₄ := m) (Bx := [])
      (By := B₁ ++ [b]) (hU a) (by rw [ha.1, h₀]; rfl) (by rw [ha.2, h₁]; simp)
    rwa [ha.1, ha.2] at h
  · have h := S.urtrans_vert (x₃ := a) (x₄ := m) (Bx := B₁) (By := B₂ ++ [c]) (hU b)
      (by rw [hb.1, h₁]) (by rw [hb.2, h₂]; simp)
    rwa [hb.1, hb.2] at h
  · have h := S.urtrans_hor (x₂ := e) (x₃ := f) (x₄ := d) (y₄ := b) (Bx := []) (By := B₂)
      (hU c) (by rw [hc.1, h₃]; rfl) (by rw [hc.2, h₂])
    rwa [hc.1, hc.2] at h
  · have h := S.urtrans_vert (x₃ := g) (x₄ := k) (Bx := [a]) (By := [c, e, f]) (hU d)
      (by rw [hd.1, h₀]; rfl) (by rw [hd.2, h₃]; rfl)
    rwa [hd.1, hd.2] at h

variable [Fintype n]

/-- **The transformed plaquette operator under `𝒰`**, `HBtr`: on the vacuum `Ω` of the modes of
type II, `Φ(Tr(U_a U_b W_c W_d)) Ω = ξ_p Tr(U_a U_b W_c W_d) Ω` with `ξ_p = P_a P_b P_e P_f`,
for `W` the adjoint link variables (`W_ℓ = U_ℓ†` in the source). The plaquette has corners
`x₀` (lower left), `x₁`, `x₂`, `x₃` and links `a` from `x₀` to `x₁`, `b` from `x₁` to `x₂`, `c`
from `x₃` to `x₂` and `d` from `x₀` to `x₃`; `e`, `f` are the upper and left link at `x₃`, `g`,
`k` the left and lower link at `x₀`, and `m` the lower link at `x₁` (Fig. 1b, 2d). Source:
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
  classical
  obtain ⟨hUa, hUb, -, -⟩ := S.urtrans_plaquette ha hb hc hd h₀ h₁ h₂ h₃ hU
  obtain ⟨-, -, hWc, hWd⟩ := S.urtrans_plaquette ha hb hc hd h₀ h₁ h₂ h₃ hW
  have hUm := fun ℓ i j ↦ (hU ℓ i j).2
  have hWm := fun ℓ i j ↦ (hW ℓ i j).2
  refine plaquette_transform (S.globalConj : R →+* R) S.parity hnd (fun ℓ i j ↦ (hU ℓ i j).1)
    (fun ℓ i j ↦ (hW ℓ i j).1) (F := S.linkF) ?_ ?_ ?_ ?_ hUa hUb hWc hWd
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact ⟨S.c_mul_self _, S.commutesWithLinks_c hUm _, S.commutesWithLinks_c hWm _⟩
  · exact S.c_anticomm_c x₂ x₃ fun h ↦ O.src_ne_dst c (hc.1.trans (h.symm.trans hc.2.symm))
  · exact S.c_anticomm_c x₀ x₃ fun h ↦ O.src_ne_dst d (hd.1.trans (h.trans hd.2.symm))
  · refine fun r ↦ ⟨S.commutesWithLinks_linkF hUm r, S.commutesWithLinks_linkF hWm r,
      fun x hx ↦ ?_, S.linkF_mul_of_ffDag (hΩ r)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact S.commute_linkF_c r _

/-- **The transformed Hermitian conjugate plaquette operator under `𝒰`**, the `h.c.` part of
`HBtr`: under the hypotheses of `LGT.FermionElimination.Setup.globalConj_plaquette`,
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
  classical
  obtain ⟨-, -, hUc, hUd⟩ := S.urtrans_plaquette ha hb hc hd h₀ h₁ h₂ h₃ hU
  obtain ⟨hWa, hWb, -, -⟩ := S.urtrans_plaquette ha hb hc hd h₀ h₁ h₂ h₃ hW
  have hUm := fun ℓ i j ↦ (hU ℓ i j).2
  have hWm := fun ℓ i j ↦ (hW ℓ i j).2
  refine plaquette_adjoint_transform (S.globalConj : R →+* R) S.parity hnd
    (fun ℓ i j ↦ (hU ℓ i j).1) (fun ℓ i j ↦ (hW ℓ i j).1) (F := S.linkF) ?_ ?_ ?_ ?_ hUd hUc
    hWb hWa
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact ⟨S.c_mul_self _, S.commutesWithLinks_c hUm _, S.commutesWithLinks_c hWm _⟩
  · exact S.c_anticomm_c x₂ x₁ fun h ↦ O.src_ne_dst b (hb.1.trans (h.symm.trans hb.2.symm))
  · exact S.c_anticomm_c x₀ x₁ fun h ↦ O.src_ne_dst a (ha.1.trans (h.trans ha.2.symm))
  · refine fun r ↦ ⟨S.commutesWithLinks_linkF hUm r, S.commutesWithLinks_linkF hWm r,
      fun x hx ↦ ?_, S.linkF_mul_of_ffDag (hΩ r)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact S.commute_linkF_c r _

/-- **The transformed meson operator under `𝒰`**, `mestr`: for the horizontal string of `L ≥ 1`
links from `x = z_0` to `y = z_L`, with `hor j` the link from `z_{j-1}` to `z_j`, `hor 0` the
link to the left of `x`, and `up j`, `down j` the upper and lower link at `z_j`,
`Φ(ψ_x† U_1 ⋯ U_L ψ_y) Ω = -i^L ξ_𝓜 η_x† U_1 ⋯ U_L η_y Ω` with `η_x† = ψ_x† c_x`,
`η_y = c_y ψ_y` (`etadef`) and `ξ_𝓜` the product of the operators `P` of the links circled in
Fig. 2e. The physical fermions `ψ` anticommute with the Majorana modes and commute with the
operators `P`. Source: arXiv:1805.05347, `mes0` and `mestr`, lines 303–316, and line 267. -/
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
  have hUm := fun ℓ i j ↦ (hU ℓ i j).2
  refine meson_transform (S.globalConj : R →+* R) S.parity hL hdist (fun ℓ i j ↦ (hU ℓ i j).1)
    (F := S.linkF) (c := fun j ↦ S.c (z j))
    (fun j _ ↦ ⟨S.c_mul_self _, S.commutesWithLinks_c hUm _⟩)
    (fun ℓ ↦ ⟨S.commutesWithLinks_linkF hUm ℓ, fun j _ ↦ S.commute_linkF_c ℓ _,
      fun m ↦ S.commute_linkF_of_anticomm (hψ m).2.1 ℓ, S.linkF_mul_of_ffDag (hΩ ℓ)⟩)
    (fun m ↦ ⟨S.globalConj_apply_of_anticomm (hψ m).1 fun ℓ ↦ ((hψ m).2.2 ℓ).1,
      S.globalConj_apply_of_anticomm (hψ m).2.1 fun ℓ ↦ ((hψ m).2.2 ℓ).2,
      fun ℓ ↦ ((hψ m).2.2 ℓ).1⟩) fun j hj ↦ ?_
  obtain ⟨By, hy⟩ : ∃ By, O.links (z (j + 1)) = By ++ [hor (j + 1), down (j + 1)] := by
    rcases Nat.lt_or_ge (j + 1) L with h | h
    · exact ⟨[hor (j + 1 + 1), up (j + 1)], hlinks (j + 1) h⟩
    · obtain rfl : j + 1 = L := by omega
      exact ⟨B, hlast⟩
  have h := S.urtrans_hor (Bx := []) (hU (hor (j + 1)))
    (by rw [(hz j hj).1, hlinks j hj]; rfl) (by rw [(hz j hj).2]; exact hy)
  rwa [(hz j hj).1, (hz j hj).2] at h

end Setup

end FermionElimination

end LGT

end
