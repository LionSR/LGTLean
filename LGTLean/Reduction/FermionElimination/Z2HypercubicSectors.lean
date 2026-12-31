/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.HypercubicWindings
import LGTLean.Reduction.FermionElimination.Z2Sectors

/-!
# The topological sectors of the auxiliary field on the hypercubic torus

On the periodic lattice `(ℤ_L)^d` the configurations of the auxiliary `ℤ₂` field obeying the dual
Gauss law `∏_{ℓ ∈ 𝔭} Z_ℓ = 1` at every plaquette, in all planes, form `2^d` sectors, labelled by
their windings `w ∈ (ℤ₂)^d`: the eigenvalues of the strings of `Z` around the `d` coordinate cycles
(`LGT.QuantumDouble.coordinateLoop`). In three dimensions there are eight. The reference
configuration of the sector `w` is `LGT.QuantumDouble.tupleConfig w`, the sign `w_μ` on the links of
direction `μ` that end at `x_μ = 0`: it is created from `|L = 0⟩` by the operators `X` of the links
crossing a hyperplane `x_μ = const`, which replace the strings `A_hor` and `A_vert` of the source.

For each sector, `W_w = (Σ_s Θ_s)(1 ⊗ |w⟩⟨w|)` is an isometry on the even states and maps onto the
states obeying the `ℤ₂` Gauss laws, the dual Gauss law at the plaquettes and the windings `w`;
every state obeying the `ℤ₂` Gauss laws and the dual Gauss law at the plaquettes is the sum of
its components in the `2^d` sectors. In the sector `w` the enlarged Hamiltonian is equivalent to
the Hamiltonian `H_w` whose hopping across `x_μ = 0` carries the sign `w_μ`: periodic or
antiperiodic boundary conditions of the fermions in every direction. Only `w = 1` gives `H`.

The case `d = 2`, with the cycles written as a row and a column, is
`LGTLean/Reduction/FermionElimination/Z2TorusSectors.lean`.

Source: Zohar and Cirac, arXiv:1805.05347, lines 399–446 (the four sectors of the square lattice at
line 446) and line 457, that the construction generalizes to other dimensions. The number `2^d` of
sectors and their Hamiltonians are not stated there. The scope restriction to even total parity on
the closed torus is that of `docs/paper-gaps/zc18_bulk_sign_factors.tex`.

## Main definitions

* `LGT.GaugeSystem.hypercubicWindingProj` — the projection onto the windings `w` of the auxiliary
  field.

## Main results

* `LGT.GaugeSystem.tmul_zString_mul_of_hypercubicSector` — the dual Gauss law of the sector `w` on
  every closed path.
* `LGT.GaugeSystem.isometry_z2Average_hypercubicSector` —
  `W_w' W_w = 2^{L^d} (1 + Γ) ⊗ |w⟩⟨w|`.
* `LGT.GaugeSystem.z2Average_mul_tmul_zConfigProj_mul_hypercubic` — `W_w` maps onto the enlarged
  physical space of the sector `w`.
* `LGT.GaugeSystem.tmul_zString_mul_z2Average_mul_tmul_hypercubicSector` — the range of `W_w` lies
  in the sector `w`.
* `LGT.GaugeSystem.eq_sum_hypercubicSectors` — the enlarged physical space is the sum of the `2^d`
  sectors.
* `LGT.GaugeSystem.KogutSusskind.twist_tupleConfig_hopCoupling` — the signs of the hopping terms
  of `H_w`.
* `LGT.GaugeSystem.KogutSusskind.compress_z2Extension_fermionicHamiltonian_hypercubicSector` —
  `W_w' H' W_w = 2^{L^d} ((1 + Γ) H_w) ⊗ |w⟩⟨w|`.
-/

open scoped TensorProduct

noncomputable section

namespace LGT

open Z2Extension QuantumDouble

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {L d : ℕ} [NeZero L]
  {D : G →* Matrix n n ℂ} {AL : (Fin d → ZMod L) × Fin d → Type*} {AM : (Fin d → ZMod L) → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (GS : GaugeSystem (hypercubicTorus L d) D AL AM 𝒜)
  {τ : ∀ v, AM v} (hJW : ∀ v, (GS.matter v).IsJWString (τ v)) {Q : Type*} [Ring Q]
  [Algebra ℂ Q] (q : (Fin d → ZMod L) × Fin d → Qubit →ₐ[ℂ] Q)
  (hq : Pairwise fun e e' ↦ ∀ a b, Commute (q e a) (q e' b))

omit [NeZero L] in
/-- The reference configuration of a sector is flat. -/
theorem holonomy_hypercubicPlaquettes_tupleConfig (w : Fin d → ℤˣ) :
    ∀ p, (hypercubicSquares L d p).2.holonomy (tupleConfig w) = 1 :=
  isFlat_tupleConfig fun _ _ ↦ Commute.all _ _

/-- The cycle in the direction `μ` has holonomy `w_μ` in the sector `w`. -/
theorem holonomy_coordinateLoop_tupleConfig (w : Fin d → ℤˣ) (μ : Fin d) :
    (coordinateLoop μ).holonomy (tupleConfig (L := L) w) = w μ := by
  rw [holonomy_coordinateLoop, hypercubicWinding_tupleConfig]

include hq in
/-- **The dual Gauss law of a sector on every closed path.** A state obeying the dual Gauss law
`∏_{ℓ ∈ 𝔭} Z_ℓ Ψ = Ψ` at every plaquette and with the windings `w`, the eigenvalues of the
strings of `Z` around the `d` coordinate cycles, satisfies `(∏_{ℓ ∈ p} Z_ℓ) Ψ = c(p) Ψ` around
every closed path `p`, with `c(p)` the holonomy of the reference configuration of `w`. Source:
arXiv:1805.05347, lines 399–403 and 446, for `d = 2`, and line 457. -/
theorem tmul_zString_mul_of_hypercubicSector (w : Fin d → ℤˣ) {Ψ : 𝒜 ⊗[ℂ] Q}
    (hplaq : ∀ p, (1 ⊗ₜ zString q (hypercubicSquares L d p).2) * Ψ = Ψ)
    (hw : ∀ μ, (1 ⊗ₜ zString q (coordinateLoop (L := L) μ)) * Ψ = unitSign (w μ) • Ψ)
    {x : Fin d → ZMod L} (p : (hypercubicTorus L d).Path x x) :
    (1 ⊗ₜ zString q p) * Ψ = unitSign (p.holonomy (tupleConfig w)) • Ψ := by
  refine tmul_zString_mul_of_generates q hq
    (Sum.elim (hypercubicSquares L d) fun μ ↦ ⟨0, coordinateLoop μ⟩) (tupleConfig w) ?_ ?_ p
  · intro z hz y r
    refine holonomy_eq_of_hypercubicWinding_eq
      (fun p ↦ (hz (.inl p)).trans (holonomy_hypercubicPlaquettes_tupleConfig w p))
      (holonomy_hypercubicPlaquettes_tupleConfig w) (funext fun μ ↦ ?_) r
    rw [← holonomy_coordinateLoop, ← holonomy_coordinateLoop]
    exact hz (.inr μ)
  · rintro (p | μ)
    · simp only [Sum.elim_inl, holonomy_hypercubicPlaquettes_tupleConfig, unitSign, Units.val_one,
        Int.cast_one, one_smul, hplaq]
    · simp only [Sum.elim_inr, holonomy_coordinateLoop_tupleConfig, hw]

/-- **`W_w` is an isometry on the even states**: `W_w' W_w = 2^{L^d} (1 + Γ) ⊗ |w⟩⟨w|` for the
projection `|w⟩⟨w|` onto the reference configuration of the sector. Source: arXiv:1805.05347,
lines 433–443 and 446, for `d = 2`, and line 457. -/
theorem isometry_z2Average_hypercubicSector (w : Fin d → ℤˣ) :
    (1 ⊗ₜ zConfigProj q hq (tupleConfig w)) * GS.z2Average hJW q hq ∅ *
        GS.z2Average hJW q hq ∅ * (1 ⊗ₜ zConfigProj q hq (tupleConfig w)) =
      (2 ^ Fintype.card (Fin d → ZMod L) : ℂ) •
        ((1 + GS.jwStringOn τ Finset.univ) ⊗ₜ zConfigProj q hq (tupleConfig w)) :=
  GS.isometry_z2Average_zConfigProj hJW q hq hypercubicTorus_connected _

/-- **`W_w` maps onto the enlarged physical space of the sector `w`**: every `Ψ'` obeying the
`ℤ₂` Gauss laws, the dual Gauss law at every plaquette and with the windings `w` satisfies
`(Σ_s Θ_s)(1 ⊗ |w⟩⟨w|) Ψ' = 2 Ψ'`. Source: arXiv:1805.05347, lines 414–436 and 446, for `d = 2`,
and line 457. -/
theorem z2Average_mul_tmul_zConfigProj_mul_hypercubic (w : Fin d → ℤˣ) {Ψ : 𝒜 ⊗[ℂ] Q}
    (hG : ∀ s, (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q) * Ψ = Ψ)
    (hplaq : ∀ p, (1 ⊗ₜ zString q (hypercubicSquares L d p).2) * Ψ = Ψ)
    (hw : ∀ μ, (1 ⊗ₜ zString q (coordinateLoop (L := L) μ)) * Ψ = unitSign (w μ) • Ψ) :
    GS.z2Average hJW q hq ∅ * (1 ⊗ₜ zConfigProj q hq (tupleConfig w)) * Ψ = (2 : ℂ) • Ψ :=
  GS.z2Average_mul_tmul_zConfigProj_mul hJW q hq hypercubicTorus_connected _ hG
    fun _ p ↦ tmul_zString_mul_of_hypercubicSector q hq w hplaq hw p

/-- **The range of `W_w` lies in the sector `w`**: it obeys the dual Gauss law at every
plaquette, and the string of `Z` around the cycle in the direction `μ` acts on it by `w_μ`.
Source: arXiv:1805.05347, lines 399–403 and 446, for `d = 2`, and line 457. -/
theorem tmul_zString_mul_z2Average_mul_tmul_hypercubicSector (w : Fin d → ℤˣ) :
    (∀ p, (1 ⊗ₜ zString q (hypercubicSquares L d p).2) *
        (GS.z2Average hJW q hq ∅ * (1 ⊗ₜ zConfigProj q hq (tupleConfig w))) =
      GS.z2Average hJW q hq ∅ * (1 ⊗ₜ zConfigProj q hq (tupleConfig w))) ∧
    ∀ μ, (1 ⊗ₜ zString q (coordinateLoop (L := L) μ)) *
        (GS.z2Average hJW q hq ∅ * (1 ⊗ₜ zConfigProj q hq (tupleConfig w))) =
      unitSign (w μ) • (GS.z2Average hJW q hq ∅ * (1 ⊗ₜ zConfigProj q hq (tupleConfig w))) := by
  refine ⟨fun p ↦ ?_, fun μ ↦ ?_⟩
  · rw [GS.tmul_zString_mul_z2Average_mul_tmul_zConfigProj hJW q hq,
      holonomy_hypercubicPlaquettes_tupleConfig]
    simp [unitSign]
  · rw [GS.tmul_zString_mul_z2Average_mul_tmul_zConfigProj hJW q hq,
      holonomy_coordinateLoop_tupleConfig]

/-! ### The decomposition into sectors -/

/-- **The projection onto the windings `w`** of the auxiliary field: the joint spectral projection
`∏_μ (1 + w_μ S_μ)/2` of the strings `S_μ` of `Z` around the `d` coordinate cycles
(arXiv:1805.05347, line 446, for `d = 2`). -/
def hypercubicWindingProj (w : Fin d → ℤˣ) : 𝒜 ⊗[ℂ] Q :=
  letI := zAlgebraCommRing q hq
  zIncl q 𝒜 (∏ μ, halfProj (unitSign (w μ))
    (((coordinateLoop (L := L) μ).linkList.map (zOf q)).prod))

omit [NeZero L] in
/-- The projections onto the `2^d` windings sum to `1`. -/
theorem sum_hypercubicWindingProj :
    ∑ w : Fin d → ℤˣ, hypercubicWindingProj (L := L) (𝒜 := 𝒜) q hq w = 1 := by
  let _ := zAlgebraCommRing q hq
  simp only [hypercubicWindingProj, ← map_sum]
  rw [← Fintype.prod_sum fun (μ : Fin d) (u : ℤˣ) ↦ halfProj (unitSign u)
    (((coordinateLoop (L := L) μ).linkList.map (zOf q)).prod)]
  simp only [sum_halfProj, Finset.prod_const_one, map_one]

omit [NeZero L] in
/-- The projection onto a winding sector commutes with every string of `Z`. -/
theorem tmul_zString_mul_hypercubicWindingProj_comm {x : Fin d → ZMod L}
    (p : (hypercubicTorus L d).Path x x) (w : Fin d → ℤˣ) (Ψ : 𝒜 ⊗[ℂ] Q) :
    (1 ⊗ₜ zString q p) * (hypercubicWindingProj q hq w * Ψ) =
      hypercubicWindingProj q hq w * ((1 ⊗ₜ zString q p) * Ψ) := by
  let _ := zAlgebraCommRing q hq
  rw [hypercubicWindingProj, zString_eq_prod, ← zIncl_apply, ← mul_assoc, ← mul_assoc, ← map_mul,
    ← map_mul, mul_comm]

omit [NeZero L] in
/-- The string of `Z` around the cycle in the direction `μ` is `w_μ` on the winding sector `w`. -/
theorem tmul_zString_coordinateLoop_mul_hypercubicWindingProj (w : Fin d → ℤˣ) (μ : Fin d) :
    (1 ⊗ₜ zString q (coordinateLoop (L := L) μ)) * hypercubicWindingProj (𝒜 := 𝒜) q hq w =
      unitSign (w μ) • hypercubicWindingProj q hq w := by
  let _ := zAlgebraCommRing q hq
  rw [hypercubicWindingProj, zString_eq_prod, ← zIncl_apply, ← map_mul,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ μ), ← mul_assoc,
    mul_halfProj (list_prod_mul_self (zOf_mul_self q) _) (unitSign_mul_self _), smul_mul_assoc,
    map_smul]

/-- The `ℤ₂` gauge transformations commute with the projections onto the windings. -/
theorem commute_z2Gauge_hypercubicWindingProj (s : (Fin d → ZMod L) → ℤˣ) (w : Fin d → ℤˣ) :
    Commute (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q) (hypercubicWindingProj q hq w) := by
  let _ := zAlgebraCommRing q hq
  rw [hypercubicWindingProj]
  refine Finset.prod_induction _ (fun a ↦ Commute (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q) (zIncl q 𝒜 a))
    (fun a b ha hb ↦ by rw [map_mul]; exact ha.mul_right hb)
    (by rw [map_one]; exact Commute.one_right _) fun μ _ ↦ ?_
  have hp := GS.commute_z2Gauge_tmul_zString hJW q hq s (coordinateLoop (L := L) μ)
  rw [zString_eq_prod, ← zIncl_apply] at hp
  simp only [halfProj, map_smul, map_add, map_one]
  exact ((Commute.one_right _).add_right (hp.smul_right _)).smul_right _

/-- **The enlarged physical space of the hypercubic torus is the sum of the `2^d` sectors**: every
`Ψ'` obeying the `ℤ₂` Gauss laws and the dual Gauss law at every plaquette is
`Σ_w ½ W_w (1 ⊗ |w⟩⟨w|) Ψ'_w`, with `Ψ'_w` its component with the windings `w`, which obeys the
same laws. Source: arXiv:1805.05347, line 446, for `d = 2`: "the whole space has four sectors";
line 457. -/
theorem eq_sum_hypercubicSectors {Ψ : 𝒜 ⊗[ℂ] Q}
    (hG : ∀ s, (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q) * Ψ = Ψ)
    (hplaq : ∀ p, (1 ⊗ₜ zString q (hypercubicSquares L d p).2) * Ψ = Ψ) :
    Ψ = ∑ w : Fin d → ℤˣ, (2⁻¹ : ℂ) • (GS.z2Average hJW q hq ∅ *
      (1 ⊗ₜ zConfigProj q hq (tupleConfig w)) * (hypercubicWindingProj q hq w * Ψ)) := by
  have hw (w : Fin d → ℤˣ) : GS.z2Average hJW q hq ∅ *
      (1 ⊗ₜ zConfigProj q hq (tupleConfig w)) * (hypercubicWindingProj q hq w * Ψ) =
        (2 : ℂ) • (hypercubicWindingProj q hq w * Ψ) :=
    GS.z2Average_mul_tmul_zConfigProj_mul_hypercubic hJW q hq w
      (fun s ↦ by rw [← mul_assoc, (GS.commute_z2Gauge_hypercubicWindingProj hJW q hq s w).eq,
        mul_assoc, hG])
      (fun p ↦ by rw [tmul_zString_mul_hypercubicWindingProj_comm, hplaq])
      fun μ ↦ by rw [← mul_assoc, tmul_zString_coordinateLoop_mul_hypercubicWindingProj,
        smul_mul_assoc]
  simp only [hw, smul_smul, inv_mul_cancel₀ (two_ne_zero (α := ℂ)), one_smul, ← Finset.sum_mul,
    sum_hypercubicWindingProj, one_mul]

/-! ### The Hamiltonian of a sector -/

namespace KogutSusskind

variable {GS} {P H : Type*} (K : GS.KogutSusskind P H)

omit [NeZero L] in
/-- **The plaquette terms are the same in every sector**: the reference configuration is flat, for
the plaquettes of all planes and both orientations. -/
theorem twist_tupleConfig_plaquetteCoupling (w : Fin d → ℤˣ) {p : P} {x : Fin d → ZMod L}
    {μ ν : Fin d} (hp : K.plaquette p = ⟨x, hypercubicPlaquette x μ ν⟩) :
    (K.twist (tupleConfig w)).plaquetteCoupling p = K.plaquetteCoupling p := by
  refine K.twist_plaquetteCoupling _ ?_
  rw [hp, holonomy_hypercubicPlaquette,
    hypercubic_plaquette_relation (holonomy_hypercubicPlaquettes_tupleConfig w) x μ ν]
  group

omit [NeZero L] in
/-- **The boundary conditions of a sector**: the coupling of the hopping term along the link from
`x` to `x + μ̂` is multiplied by `w_μ` if the link ends at `x_μ = 0`, and is unchanged otherwise.
Source: arXiv:1805.05347, line 446, for `d = 2`, and line 457. -/
theorem twist_tupleConfig_hopCoupling (w : Fin d → ℤˣ) {h : H} {x : Fin d → ZMod L} {μ : Fin d}
    (hh : K.hop h = ⟨x, x + Pi.single μ 1,
      .forward (Λ := hypercubicTorus L d) (x, μ) (.nil _)⟩) :
    (K.twist (tupleConfig w)).hopCoupling h =
      (if x μ + 1 = 0 then unitSign (w μ) else 1) * K.hopCoupling h := by
  change unitSign ((K.hop h).2.2.holonomy (tupleConfig w)) * _ = _
  rw [hh]
  simp only [Lattice.Path.holonomy, mul_one, tupleConfig]
  split_ifs <;> simp [unitSign]

variable [LinearOrder (Fin d → ZMod L)] [Fintype P] [Fintype H]
  (hmass : ∀ v, Commute (τ v) (K.mass v))

include hmass in
/-- **`W_w' H' W_w = 2^{L^d} ((1 + Γ) H_w) ⊗ |w⟩⟨w|`**: in the sector `w` the enlarged Hamiltonian
is equivalent, on the even states, to the Hamiltonian `H_w` whose hopping terms across `x_μ = 0`
carry the sign `w_μ`; for `w = 1` it is `H`. Source: arXiv:1805.05347, lines 437–446, for
`d = 2`, and line 457. -/
theorem compress_z2Extension_fermionicHamiltonian_hypercubicSector (w : Fin d → ℤˣ) :
    (1 ⊗ₜ zConfigProj q hq (tupleConfig w)) * GS.z2Average hJW q hq ∅ *
        (K.z2Extension hJW q hq hmass).fermionicHamiltonian τ *
        (GS.z2Average hJW q hq ∅ * (1 ⊗ₜ zConfigProj q hq (tupleConfig w))) =
      (2 ^ Fintype.card (Fin d → ZMod L) : ℂ) •
        (((1 + GS.jwStringOn τ Finset.univ) *
            (K.twist (tupleConfig w)).fermionicHamiltonian τ) ⊗ₜ
          zConfigProj q hq (tupleConfig w)) :=
  K.compress_z2Extension_fermionicHamiltonian_zConfigProj hJW q hq hmass
    hypercubicTorus_connected _

end KogutSusskind

end GaugeSystem

end LGT
