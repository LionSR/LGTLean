/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorusWindings
import LGTLean.Reduction.FermionElimination.Z2Sectors

/-!
# The four topological sectors of the auxiliary field on the torus

With periodic boundary conditions the configurations of the auxiliary `ℤ₂` field obeying the dual
Gauss law `∏_{ℓ ∈ 𝔭} Z_ℓ = 1` at every plaquette are not all generated from `|L = 0⟩` by the
operators `A_x`: arXiv:1805.05347, line 446, adds the strings `A_hor` and `A_vert` of `X` along
lines wrapping the torus, and the space of loops has four sectors
`A_hor^{n_h} A_vert^{n_v} span{A_L |L = 0⟩}`, `n_h, n_v ∈ {0, 1}`, those of the toric code. A
sector is labelled here by its windings `w ∈ ℤ₂ × ℤ₂`, the eigenvalues of the strings of `Z`
around the row `y = 0` and the column `x = 0` (`LGT.Z2.rowLoop`, `LGT.Z2.columnLoop`). The string
`A_vert` of `X` on the horizontal links of a column flips the row winding, and `A_hor` on the
vertical links of a row flips the column winding: the sector `(n_h, n_v)` of the source has
`w = ((-1)^{n_v}, (-1)^{n_h})`, and its reference configuration
`A_hor^{n_h} A_vert^{n_v} |L = 0⟩` is `LGT.Z2.windingConfig w`, the signs `w.1` on the horizontal
links of the column `x = 0` and `w.2` on the vertical links of the row `y = 0`.

For each sector, `W_w = (Σ_s Θ_s)(1 ⊗ |w⟩⟨w|)`, with `|w⟩⟨w|` the projection onto
`LGT.Z2.windingConfig w`, is an isometry on the even states and maps onto the states obeying the
`ℤ₂` Gauss laws, the dual Gauss law at the plaquettes and the windings `w`; every state obeying
the `ℤ₂` Gauss laws and the dual Gauss law at the plaquettes is the sum of its four components
in the sectors (`LGT.GaugeSystem.eq_sum_torusSectors`). In the sector `w` the enlarged
Hamiltonian is equivalent to the Hamiltonian `H_w` whose hopping terms along a path `p` carry
the sign `c(p)` of `LGT.Z2.windingConfig w`: the hopping across the column `x = 0` is multiplied
by `w.1` and the hopping across the row `y = 0` by `w.2`, a `ℤ₂` flux through the two holes of
the torus. Only the sector `w = (1, 1)` gives `H` itself, which is the source's remark that `H'`
is equivalent to `H` only for `n_h = n_v = 0`.

The plaquettes and the two cycles determine the holonomy around every closed path
(`LGT.Z2.holonomy_eq_of_flat`), so the dual Gauss law of the sector on them gives it on every
closed path (`LGT.GaugeSystem.tmul_zString_mul_of_torusSector`), the hypothesis of the general
statements of `LGTLean/Reduction/FermionElimination/Z2Sectors.lean`.

## Main definitions

* `LGT.GaugeSystem.torusLoops` — the plaquettes and the two non-contractible cycles.
* `LGT.GaugeSystem.windingProj` — the projection onto the windings `w` of the auxiliary field.

## Main results

* `LGT.GaugeSystem.tmul_zString_mul_of_torusSector` — the dual Gauss law of the sector `w` on
  every closed path.
* `LGT.GaugeSystem.isometry_z2Average_torusSector` — `W_w' W_w = 2^{L²} (1 + Γ) ⊗ |w⟩⟨w|`.
* `LGT.GaugeSystem.z2Average_mul_tmul_zConfigProj_mul_torus` — `W_w` maps onto the enlarged
  physical space of the sector `w`.
* `LGT.GaugeSystem.tmul_zString_mul_z2Average_mul_tmul_torusSector` — the range of `W_w` lies
  in the sector `w`.
* `LGT.GaugeSystem.eq_sum_torusSectors` — the enlarged physical space is the sum of the four
  sectors.
* `LGT.GaugeSystem.KogutSusskind.compress_z2Extension_fermionicHamiltonian_torusSector` —
  `W_w' H' W_w = 2^{L²} ((1 + Γ) H_w) ⊗ |w⟩⟨w|`.
* `LGT.GaugeSystem.KogutSusskind.twist_windingConfig_plaquetteCoupling`,
  `LGT.GaugeSystem.KogutSusskind.twist_hopCoupling_link` — `H_w` differs from `H` only by the
  signs of the hopping terms.

## Deviations from the source

Recorded in `docs/paper-gaps/zc18_bulk_sign_factors.tex`. The source states that `H'` and `H`
are equivalent in the sector `n_h = n_v = 0` only; here the Hamiltonian of every sector is
identified. On the closed torus the isometry holds on the states of even total parity
(the scope restriction of the note; the torus has no outside vertex).
-/

open scoped TensorProduct

noncomputable section

namespace LGT

open Z2Extension

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {L : ℕ} [NeZero L]
  {D : G →* Matrix n n ℂ} {AL : (ZMod L × ZMod L) × Bool → Type*} {AM : ZMod L × ZMod L → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (GS : GaugeSystem (squareTorus L) D AL AM 𝒜)
  {τ : ∀ v, AM v} (hJW : ∀ v, (GS.matter v).IsJWString (τ v)) {Q : Type*} [Ring Q]
  [Algebra ℂ Q] (q : (ZMod L × ZMod L) × Bool → Qubit →ₐ[ℂ] Q)
  (hq : Pairwise fun e e' ↦ ∀ a b, Commute (q e a) (q e' b))

variable (L) in
/-- **The plaquettes and the two non-contractible cycles of the torus**: the closed paths on which
the dual Gauss law and the windings of a sector are imposed (arXiv:1805.05347, lines 399–403 and
446). -/
def torusLoops : (ZMod L × ZMod L) ⊕ Bool → Σ x : ZMod L × ZMod L, (squareTorus L).Path x x
  | .inl v => ⟨v, squarePlaquette v⟩
  | .inr false => ⟨(0, 0), Z2.rowLoop 0⟩
  | .inr true => ⟨(0, 0), Z2.columnLoop 0⟩

omit [NeZero L] in
/-- The horizontal cycle has holonomy `w.1` in the sector `w` (arXiv:1805.05347, line 446). -/
theorem holonomy_rowLoop_windingConfig [NeZero L] (w : ℤˣ × ℤˣ) :
    (Z2.rowLoop 0).holonomy (Z2.windingConfig (L := L) w) = w.1 :=
  congrArg Prod.fst ((Z2.winding_eq_holonomy _).symm.trans (Z2.winding_windingConfig w))

omit [NeZero L] in
/-- The vertical cycle has holonomy `w.2` in the sector `w` (arXiv:1805.05347, line 446). -/
theorem holonomy_columnLoop_windingConfig [NeZero L] (w : ℤˣ × ℤˣ) :
    (Z2.columnLoop 0).holonomy (Z2.windingConfig (L := L) w) = w.2 :=
  congrArg Prod.snd ((Z2.winding_eq_holonomy _).symm.trans (Z2.winding_windingConfig w))

include hq in
/-- **The dual Gauss law of a sector of the torus on every closed path.** A state obeying the
dual Gauss law `∏_{ℓ ∈ 𝔭} Z_ℓ Ψ = Ψ` at every plaquette and with the windings `w`, the
eigenvalues of the strings of `Z` around the row `y = 0` and the column `x = 0`, satisfies
`(∏_{ℓ ∈ p} Z_ℓ) Ψ = c(p) Ψ` around every closed path `p`, with `c(p)` the holonomy of
`LGT.Z2.windingConfig w`. Source: arXiv:1805.05347, lines 399–403 and 446. -/
theorem tmul_zString_mul_of_torusSector (w : ℤˣ × ℤˣ) {Ψ : 𝒜 ⊗[ℂ] Q}
    (hplaq : ∀ v, (1 ⊗ₜ zString q (squarePlaquette v)) * Ψ = Ψ)
    (hrow : (1 ⊗ₜ zString q (Z2.rowLoop (L := L) 0)) * Ψ = unitSign w.1 • Ψ)
    (hcol : (1 ⊗ₜ zString q (Z2.columnLoop (L := L) 0)) * Ψ = unitSign w.2 • Ψ)
    {x : ZMod L × ZMod L} (p : (squareTorus L).Path x x) :
    (1 ⊗ₜ zString q p) * Ψ = unitSign (p.holonomy (Z2.windingConfig w)) • Ψ := by
  refine tmul_zString_mul_of_generates q hq (torusLoops L) (Z2.windingConfig w) ?_ ?_ p
  · intro z hz y r
    refine Z2.holonomy_eq_of_flat
      (fun v ↦ (hz (.inl v)).trans (Z2.holonomy_squarePlaquette_windingConfig w v))
      (Z2.holonomy_squarePlaquette_windingConfig w) ?_ r
    rw [Z2.winding_eq_holonomy, Z2.winding_eq_holonomy]
    exact Prod.ext (hz (.inr false)) (hz (.inr true))
  · rintro (v | _ | _)
    · simp only [torusLoops, Z2.holonomy_squarePlaquette_windingConfig, unitSign, Units.val_one,
        Int.cast_one, one_smul, hplaq]
    · simp only [torusLoops, holonomy_rowLoop_windingConfig, hrow]
    · simp only [torusLoops, holonomy_columnLoop_windingConfig, hcol]

/-- **`W_w` is an isometry on the even states**: `W_w' W_w = 2^{L²} (1 + Γ) ⊗ |w⟩⟨w|` for the
projection `|w⟩⟨w|` onto the reference configuration `A_hor^{n_h} A_vert^{n_v} |L = 0⟩` of the
sector. Source: arXiv:1805.05347, lines 433–443 and 446. -/
theorem isometry_z2Average_torusSector (w : ℤˣ × ℤˣ) :
    (1 ⊗ₜ zConfigProj q hq (Z2.windingConfig w)) * GS.z2Average hJW q hq ∅ *
        GS.z2Average hJW q hq ∅ * (1 ⊗ₜ zConfigProj q hq (Z2.windingConfig w)) =
      (2 ^ Fintype.card (ZMod L × ZMod L) : ℂ) •
        ((1 + GS.jwStringOn τ Finset.univ) ⊗ₜ zConfigProj q hq (Z2.windingConfig w)) :=
  GS.isometry_z2Average_zConfigProj hJW q hq Z2.squareTorus_connected _

/-- **`W_w` maps onto the enlarged physical space of the sector `w`**: every `Ψ'` obeying the
`ℤ₂` Gauss laws, the dual Gauss law at every plaquette and with the windings `w` satisfies
`(Σ_s Θ_s)(1 ⊗ |w⟩⟨w|) Ψ' = 2 Ψ'`. Source: arXiv:1805.05347, lines 414–436 and 446. -/
theorem z2Average_mul_tmul_zConfigProj_mul_torus (w : ℤˣ × ℤˣ) {Ψ : 𝒜 ⊗[ℂ] Q}
    (hG : ∀ s, (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q) * Ψ = Ψ)
    (hplaq : ∀ v, (1 ⊗ₜ zString q (squarePlaquette v)) * Ψ = Ψ)
    (hrow : (1 ⊗ₜ zString q (Z2.rowLoop (L := L) 0)) * Ψ = unitSign w.1 • Ψ)
    (hcol : (1 ⊗ₜ zString q (Z2.columnLoop (L := L) 0)) * Ψ = unitSign w.2 • Ψ) :
    GS.z2Average hJW q hq ∅ * (1 ⊗ₜ zConfigProj q hq (Z2.windingConfig w)) * Ψ = (2 : ℂ) • Ψ :=
  GS.z2Average_mul_tmul_zConfigProj_mul hJW q hq Z2.squareTorus_connected _ hG
    fun _ p ↦ tmul_zString_mul_of_torusSector q hq w hplaq hrow hcol p

/-- **The range of `W_w` lies in the sector `w`**: it obeys the dual Gauss law at every
plaquette, and the strings of `Z` around the row `y = 0` and the column `x = 0` act on it by
`w.1` and `w.2`. Source: arXiv:1805.05347, lines 399–403 and 446. -/
theorem tmul_zString_mul_z2Average_mul_tmul_torusSector (w : ℤˣ × ℤˣ) :
    (∀ v, (1 ⊗ₜ zString q (squarePlaquette v)) *
        (GS.z2Average hJW q hq ∅ * (1 ⊗ₜ zConfigProj q hq (Z2.windingConfig w))) =
      GS.z2Average hJW q hq ∅ * (1 ⊗ₜ zConfigProj q hq (Z2.windingConfig w))) ∧
    (1 ⊗ₜ zString q (Z2.rowLoop (L := L) 0)) *
        (GS.z2Average hJW q hq ∅ * (1 ⊗ₜ zConfigProj q hq (Z2.windingConfig w))) =
      unitSign w.1 • (GS.z2Average hJW q hq ∅ * (1 ⊗ₜ zConfigProj q hq (Z2.windingConfig w))) ∧
    (1 ⊗ₜ zString q (Z2.columnLoop (L := L) 0)) *
        (GS.z2Average hJW q hq ∅ * (1 ⊗ₜ zConfigProj q hq (Z2.windingConfig w))) =
      unitSign w.2 • (GS.z2Average hJW q hq ∅ * (1 ⊗ₜ zConfigProj q hq (Z2.windingConfig w))) := by
  refine ⟨fun v ↦ ?_, ?_, ?_⟩
  · rw [GS.tmul_zString_mul_z2Average_mul_tmul_zConfigProj hJW q hq,
      Z2.holonomy_squarePlaquette_windingConfig]
    simp [unitSign]
  · rw [GS.tmul_zString_mul_z2Average_mul_tmul_zConfigProj hJW q hq,
      holonomy_rowLoop_windingConfig]
  · rw [GS.tmul_zString_mul_z2Average_mul_tmul_zConfigProj hJW q hq,
      holonomy_columnLoop_windingConfig]

/-! ### The decomposition into sectors -/

/-- **The projection onto the windings `w`** of the auxiliary field: the joint spectral
projection `(1 + w₁ R)/2 · (1 + w₂ C)/2` of the strings `R`, `C` of `Z` around the row `y = 0`
and the column `x = 0` (arXiv:1805.05347, line 446). -/
def windingProj (w : ℤˣ × ℤˣ) : 𝒜 ⊗[ℂ] Q :=
  letI := zAlgebraCommRing q hq
  zIncl q 𝒜 (halfProj (unitSign w.1) (((Z2.rowLoop (L := L) 0).linkList.map (zOf q)).prod) *
    halfProj (unitSign w.2) (((Z2.columnLoop (L := L) 0).linkList.map (zOf q)).prod))

omit [NeZero L] in
/-- The projections onto the four windings sum to `1`. -/
theorem sum_windingProj : ∑ w : ℤˣ × ℤˣ, windingProj (L := L) (𝒜 := 𝒜) q hq w = 1 := by
  let _ := zAlgebraCommRing q hq
  simp only [windingProj, ← map_sum, Fintype.sum_prod_type, ← Finset.mul_sum,
    sum_halfProj, mul_one, map_one]

omit [NeZero L] in
/-- The projection onto a winding sector commutes with every string of `Z` (arXiv:1805.05347,
line 446). -/
theorem tmul_zString_mul_windingProj_comm {x : ZMod L × ZMod L} (p : (squareTorus L).Path x x)
    (w : ℤˣ × ℤˣ) (Ψ : 𝒜 ⊗[ℂ] Q) :
    (1 ⊗ₜ zString q p) * (windingProj q hq w * Ψ) =
      windingProj q hq w * ((1 ⊗ₜ zString q p) * Ψ) := by
  let _ := zAlgebraCommRing q hq
  rw [windingProj, zString_eq_prod, ← zIncl_apply, ← mul_assoc, ← mul_assoc, ← map_mul,
    ← map_mul, mul_comm]

omit [NeZero L] in
/-- The string of `Z` along the horizontal cycle is `w.1` on the winding sector `w`
(arXiv:1805.05347, line 446). -/
theorem tmul_zString_rowLoop_mul_windingProj (w : ℤˣ × ℤˣ) :
    (1 ⊗ₜ zString q (Z2.rowLoop (L := L) 0)) * windingProj (𝒜 := 𝒜) q hq w =
      unitSign w.1 • windingProj q hq w := by
  let _ := zAlgebraCommRing q hq
  rw [windingProj, zString_eq_prod, ← zIncl_apply, ← map_mul, ← mul_assoc,
    mul_halfProj (list_prod_mul_self (zOf_mul_self q) _) (unitSign_mul_self _), smul_mul_assoc,
    map_smul]

omit [NeZero L] in
/-- The string of `Z` along the vertical cycle is `w.2` on the winding sector `w`
(arXiv:1805.05347, line 446). -/
theorem tmul_zString_columnLoop_mul_windingProj (w : ℤˣ × ℤˣ) :
    (1 ⊗ₜ zString q (Z2.columnLoop (L := L) 0)) * windingProj (𝒜 := 𝒜) q hq w =
      unitSign w.2 • windingProj q hq w := by
  let _ := zAlgebraCommRing q hq
  rw [windingProj, zString_eq_prod, ← zIncl_apply, ← map_mul, mul_left_comm,
    mul_halfProj (list_prod_mul_self (zOf_mul_self q) _) (unitSign_mul_self _), mul_smul_comm,
    map_smul]

/-- The `ℤ₂` gauge transformations commute with the projections onto the windings. -/
theorem commute_z2Gauge_windingProj (s : ZMod L × ZMod L → ℤˣ) (w : ℤˣ × ℤˣ) :
    Commute (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q) (windingProj q hq w) := by
  let _ := zAlgebraCommRing q hq
  have h : ∀ (c : ℂ) {x : ZMod L × ZMod L} (p : (squareTorus L).Path x x),
      Commute (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q)
        (zIncl q 𝒜 (halfProj c ((p.linkList.map (zOf q)).prod))) := fun c x p ↦ by
    have hp := GS.commute_z2Gauge_tmul_zString hJW q hq s p
    rw [zString_eq_prod, ← zIncl_apply] at hp
    simp only [halfProj, map_smul, map_add, map_one]
    exact (((Commute.one_right _).add_right (hp.smul_right c)).smul_right _)
  rw [windingProj, map_mul]
  exact (h _ _).mul_right (h _ _)

/-- **The enlarged physical space of the torus is the sum of the four sectors**: every `Ψ'`
obeying the `ℤ₂` Gauss laws and the dual Gauss law at every plaquette is
`Σ_w ½ W_w (1 ⊗ |w⟩⟨w|) Ψ'_w`, with `Ψ'_w` its component with the windings `w`, which obeys the
same laws. Source: arXiv:1805.05347, line 446: "the whole space has four sectors". -/
theorem eq_sum_torusSectors {Ψ : 𝒜 ⊗[ℂ] Q} (hG : ∀ s, (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q) * Ψ = Ψ)
    (hplaq : ∀ v, (1 ⊗ₜ zString q (squarePlaquette v)) * Ψ = Ψ) :
    Ψ = ∑ w : ℤˣ × ℤˣ, (2⁻¹ : ℂ) • (GS.z2Average hJW q hq ∅ *
      (1 ⊗ₜ zConfigProj q hq (Z2.windingConfig w)) * (windingProj q hq w * Ψ)) := by
  have hw : ∀ w : ℤˣ × ℤˣ, GS.z2Average hJW q hq ∅ *
      (1 ⊗ₜ zConfigProj q hq (Z2.windingConfig w)) * (windingProj q hq w * Ψ) =
        (2 : ℂ) • (windingProj q hq w * Ψ) := fun w ↦
    GS.z2Average_mul_tmul_zConfigProj_mul_torus hJW q hq w
      (fun s ↦ by rw [← mul_assoc, (GS.commute_z2Gauge_windingProj hJW q hq s w).eq, mul_assoc,
        hG])
      (fun v ↦ by rw [tmul_zString_mul_windingProj_comm, hplaq])
      (by rw [← mul_assoc, tmul_zString_rowLoop_mul_windingProj, smul_mul_assoc])
      (by rw [← mul_assoc, tmul_zString_columnLoop_mul_windingProj, smul_mul_assoc])
  simp only [hw, smul_smul, inv_mul_cancel₀ (two_ne_zero (α := ℂ)), one_smul, ← Finset.sum_mul,
    sum_windingProj, one_mul]

/-! ### The Hamiltonian of a sector -/

namespace KogutSusskind

variable {GS} {P H : Type*} (K : GS.KogutSusskind P H)

omit [NeZero L] in
/-- **The plaquette terms are the same in every sector**: the configuration of a sector is flat,
so the twist leaves the magnetic terms on the plaquettes of the torus unchanged. -/
theorem twist_windingConfig_plaquetteCoupling (w : ℤˣ × ℤˣ) {p : P} {v : ZMod L × ZMod L}
    (hp : K.plaquette p = ⟨v, squarePlaquette v⟩) :
    (K.twist (Z2.windingConfig w)).plaquetteCoupling p = K.plaquetteCoupling p :=
  K.twist_plaquetteCoupling _ (by rw [hp]; exact Z2.holonomy_squarePlaquette_windingConfig w v)

omit [NeZero L] in
/-- **A hopping term along one link changes by the sign of the sector on the link**: `w.1` on
the horizontal links of the column `x = 0`, `w.2` on the vertical links of the row `y = 0`, and
`1` elsewhere (arXiv:1805.05347, line 446). -/
theorem twist_hopCoupling_link (c : (ZMod L × ZMod L) × Bool → ℤˣ) {h : H}
    {e : (ZMod L × ZMod L) × Bool}
    (hh : K.hop h = ⟨(squareTorus L).src e, (squareTorus L).dst e, .forward e (.nil _)⟩) :
    (K.twist c).hopCoupling h = unitSign (c e) * K.hopCoupling h := by
  change unitSign ((K.hop h).2.2.holonomy c) * _ = _
  rw [hh]
  simp [Lattice.Path.holonomy]

variable [LinearOrder (ZMod L × ZMod L)] [Fintype P] [Fintype H]
  (hmass : ∀ v, Commute (τ v) (K.mass v))

include hmass in
/-- **`W_w' H' W_w = 2^{L²} ((1 + Γ) H_w) ⊗ |w⟩⟨w|`**: in the sector `w` of the torus the
enlarged Hamiltonian is equivalent, on the even states, to the Hamiltonian `H_w` whose hopping
terms carry the signs of `LGT.Z2.windingConfig w`; for `w = (1, 1)` it is `H`. Source:
arXiv:1805.05347, lines 437–446. -/
theorem compress_z2Extension_fermionicHamiltonian_torusSector (w : ℤˣ × ℤˣ) :
    (1 ⊗ₜ zConfigProj q hq (Z2.windingConfig w)) * GS.z2Average hJW q hq ∅ *
        (K.z2Extension hJW q hq hmass).fermionicHamiltonian τ *
        (GS.z2Average hJW q hq ∅ * (1 ⊗ₜ zConfigProj q hq (Z2.windingConfig w))) =
      (2 ^ Fintype.card (ZMod L × ZMod L) : ℂ) •
        (((1 + GS.jwStringOn τ Finset.univ) *
            (K.twist (Z2.windingConfig w)).fermionicHamiltonian τ) ⊗ₜ
          zConfigProj q hq (Z2.windingConfig w)) :=
  K.compress_z2Extension_fermionicHamiltonian_zConfigProj hJW q hq hmass
    Z2.squareTorus_connected _

end KogutSusskind

end GaugeSystem

end LGT
