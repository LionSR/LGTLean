/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.OutsideVertex
import LGTLean.Reduction.FermionElimination.Z2Loops

/-!
# The equivalence of `H` and `H'` on the open lattice

The source works with open boundary conditions (arXiv:1805.05347, Fig. 3a, lines 373–378): the
links at the boundary end outside the lattice, and the `ℤ₂` Gauss laws are imposed at the
vertices of the lattice only. Here the dangling links end at the outside vertex of
`LGT.Lattice.withOutside Λ a b`, and the `ℤ₂` gauge transformations are those trivial there,
`fixingSet {none}`; they are the operators `A_L` of the source, `2^{N_v}` of them for the `N_v`
vertices of `Λ` (`LGT.GaugeSystem.card_fixingSet_none`, line 418). The lattice with its outside
vertex is connected as soon as `Λ` is connected and has a dangling link, so the statements with
an outside vertex of `LGTLean/Reduction/FermionElimination/Z2Equivalence.lean` and
`LGTLean/Reduction/FermionElimination/Z2Loops.lean` apply: `2^{-N_v/2} W` is an isometry on all
states tensored with `|L = 0⟩`, of either total parity, `W' H' W = 2^{N_v} H ⊗ |L = 0⟩⟨L = 0|`,
and `W` maps onto the enlarged physical space. This is the source's statement on its open
rectangle (`LGT.openRectangle`), with the normalization `2^{-N_v/2}` of lines 425–436.

The outside vertex carries matter like every vertex of a gauge system; nothing depends on it,
and the site without colours, whose Fock space is `ℂ`, is a choice that makes it absent.

## Main results

* `LGT.GaugeSystem.card_fixingSet_none` — `2^{N_v}` transformations.
* `LGT.GaugeSystem.isometry_z2Average_withOutside` — `W' W = 2^{N_v} (1 ⊗ |L = 0⟩⟨L = 0|)`.
* `LGT.GaugeSystem.z2Average_mul_tmul_zeroLoop_mul_withOutside` — `W` maps onto the enlarged
  physical space.
* `LGT.GaugeSystem.KogutSusskind.compress_z2Extension_fermionicHamiltonian_withOutside` —
  `W' H' W = 2^{N_v} H ⊗ |L = 0⟩⟨L = 0|`.
* `LGT.GaugeSystem.isometry_z2Average_openRectangle`,
  `LGT.GaugeSystem.KogutSusskind.compress_z2Extension_fermionicHamiltonian_openRectangle` —
  the same on the open rectangle of the source.

## Deviations from the source

Recorded in `docs/paper-gaps/zc18_bulk_sign_factors.tex`. The dual Gauss law in the range
statement is imposed on every closed path of the lattice with its outside vertex, which includes
the boundary and corner plaquettes of Fig. 3a through the outside vertex. On the open rectangle
the source's plaquettes generate these closed paths, and the range statement with the law at the
plaquettes only is `LGT.GaugeSystem.z2Average_mul_tmul_zeroLoop_mul_openRectangle` in
`LGTLean/Reduction/FermionElimination/Z2OpenPlaquettes.lean`.
-/

open scoped TensorProduct

noncomputable section

namespace LGT

open Z2Extension

namespace GaugeSystem

/-- **The number of `ℤ₂` transformations of the open lattice**: those trivial at the outside
vertex are the `2^{N_v}` operators `A_L` of arXiv:1805.05347, line 418. -/
theorem card_fixingSet_none {V : Type*} [Fintype V] [DecidableEq V] :
    (fixingSet ({none} : Finset (Option V))).card = 2 ^ Fintype.card V := by
  rw [← Fintype.card_units_int, ← Fintype.card_fun, ← Finset.card_univ]
  refine Finset.card_nbij' (fun s ↦ s ∘ some) (fun t o ↦ o.elim 1 t) (fun _ _ ↦ by simp)
    (fun _ _ ↦ mem_fixingSet.2 fun v hv ↦ by rw [Finset.mem_singleton.1 hv]; rfl)
    (fun s hs ↦ funext fun o ↦ ?_) fun _ _ ↦ rfl
  cases o with
  | none => exact (mem_fixingSet.1 hs none (Finset.mem_singleton_self _)).symm
  | some v => rfl

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E A B : Type*} {Λ : Lattice V E} {a : A → V} {b : B → V} {D : G →* Matrix n n ℂ}
  {AL : E ⊕ A ⊕ B → Type*} {AM : Option V → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)]
  [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
  (GS : GaugeSystem (Λ.withOutside a b) D AL AM 𝒜)
  {τ : ∀ v, AM v} (hJW : ∀ v, (GS.matter v).IsJWString (τ v)) {Q : Type*} [Ring Q]
  [Algebra ℂ Q] (q : E ⊕ A ⊕ B → Qubit →ₐ[ℂ] Q)
  (hq : Pairwise fun e e' ↦ ∀ a b, Commute (q e a) (q e' b))
  [Fintype V] [DecidableEq V] [Fintype E] [Fintype A] [Fintype B]

/-- **`W` is an isometry on the open lattice**: with the dangling links ending at the outside
vertex, `W' W = 2^{N_v} (1 ⊗ |L = 0⟩⟨L = 0|)` for `W = (Σ_s Θ_s)(1 ⊗ |L = 0⟩⟨L = 0|)`, the sum
over the transformations trivial at the outside vertex; `2^{-N_v/2} W` is an isometry on the
states of either total parity. Source: arXiv:1805.05347, lines 425–443, Fig. 3a. -/
theorem isometry_z2Average_withOutside (hconn : ∀ x y : V, Nonempty (Λ.Path x y))
    (hd : Nonempty A ∨ Nonempty B) :
    (1 ⊗ₜ zeroLoop q hq) * GS.z2Average hJW q hq {none} * GS.z2Average hJW q hq {none} *
        (1 ⊗ₜ zeroLoop q hq) =
      (2 ^ Fintype.card V : ℂ) • ((1 : 𝒜) ⊗ₜ zeroLoop q hq) := by
  rw [GS.isometry_z2Average_singleton hJW q hq (zeroLoop_mul_pauliZ q hq)
    (pauliZ_mul_zeroLoop q hq) (zeroLoop_mul_self q hq) (Lattice.withOutside_connected hconn hd),
    card_fixingSet_none]
  push_cast
  rfl

/-- **`W` maps onto the enlarged physical space of the open lattice**: every `Ψ'` obeying the
`ℤ₂` Gauss laws at the vertices of `Λ` and the dual Gauss law on every closed path satisfies
`Ψ' = W (1 ⊗ |L = 0⟩⟨L = 0|) Ψ'`. Source: arXiv:1805.05347, lines 414–436, Fig. 3a. -/
theorem z2Average_mul_tmul_zeroLoop_mul_withOutside (hconn : ∀ x y : V, Nonempty (Λ.Path x y))
    (hd : Nonempty A ∨ Nonempty B) {Ψ : 𝒜 ⊗[ℂ] Q}
    (hG : ∀ s ∈ fixingSet {none}, (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q) * Ψ = Ψ)
    (hZ : ∀ (x : Option V) (p : (Λ.withOutside a b).Path x x), (1 ⊗ₜ zString q p) * Ψ = Ψ) :
    GS.z2Average hJW q hq {none} * (1 ⊗ₜ zeroLoop q hq) * Ψ = Ψ :=
  GS.z2Average_mul_tmul_zeroLoop_mul_singleton hJW q hq (Lattice.withOutside_connected hconn hd)
    none hG hZ

namespace KogutSusskind

variable {GS} {P H : Type*} (K : GS.KogutSusskind P H) [LinearOrder (Option V)] [Fintype P]
  [Fintype H] (hmass : ∀ v, Commute (τ v) (K.mass v))

include hmass in
/-- **`W' H' W = 2^{N_v} H ⊗ |L = 0⟩⟨L = 0|` on the open lattice**: `H'` on the enlarged
physical space is unitarily equivalent to `H` on the states of either total parity. Source:
arXiv:1805.05347, lines 437–444, Fig. 3a. -/
theorem compress_z2Extension_fermionicHamiltonian_withOutside
    (hconn : ∀ x y : V, Nonempty (Λ.Path x y)) (hd : Nonempty A ∨ Nonempty B) :
    (1 ⊗ₜ zeroLoop q hq) * GS.z2Average hJW q hq {none} *
        (K.z2Extension hJW q hq hmass).fermionicHamiltonian τ *
        (GS.z2Average hJW q hq {none} * (1 ⊗ₜ zeroLoop q hq)) =
      (2 ^ Fintype.card V : ℂ) • (K.fermionicHamiltonian τ ⊗ₜ zeroLoop q hq) := by
  rw [K.compress_z2Extension_fermionicHamiltonian_singleton hJW q hq (zeroLoop_mul_pauliZ q hq)
    (pauliZ_mul_zeroLoop q hq) (zeroLoop_mul_self q hq) hmass
    (Lattice.withOutside_connected hconn hd), card_fixingSet_none]
  push_cast
  rfl

end KogutSusskind

/-! ### The open rectangle -/

section Rectangle

variable {m k : ℕ} {AL : _ → Type*} {AM : Option (Fin (m + 1) × Fin (k + 1)) → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  (GS : GaugeSystem (openRectangle m k) D AL AM 𝒜) {τ : ∀ v, AM v}
  (hJW : ∀ v, (GS.matter v).IsJWString (τ v)) (q : _ → Qubit →ₐ[ℂ] Q)
  (hq : Pairwise fun e e' ↦ ∀ a b, Commute (q e a) (q e' b))

/-- **`W` is an isometry on the open rectangle of the source**: on the rectangle of
`N_v = (m + 1)(k + 1)` vertices with the dangling links of Fig. 3a,
`W' W = 2^{N_v} (1 ⊗ |L = 0⟩⟨L = 0|)`, for either total parity. Source: arXiv:1805.05347,
lines 373–378 and 425–443. -/
theorem isometry_z2Average_openRectangle :
    (1 ⊗ₜ zeroLoop q hq) * GS.z2Average hJW q hq {none} * GS.z2Average hJW q hq {none} *
        (1 ⊗ₜ zeroLoop q hq) =
      (2 ^ ((m + 1) * (k + 1)) : ℂ) • ((1 : 𝒜) ⊗ₜ zeroLoop q hq) := by
  rw [GS.isometry_z2Average_withOutside hJW q hq (squareRectangle_connected m k)
    (.inl ⟨.inl 0⟩)]
  simp

/-- **`W' H' W = 2^{N_v} H ⊗ |L = 0⟩⟨L = 0|` on the open rectangle of the source**: the
enlarged Hamiltonian on the enlarged physical space is unitarily equivalent to the original one
on the states of either total parity. Source: arXiv:1805.05347, lines 373–378 and 437–444. -/
theorem KogutSusskind.compress_z2Extension_fermionicHamiltonian_openRectangle {P H : Type*}
    {GS : GaugeSystem (openRectangle m k) D AL AM 𝒜} (hJW : ∀ v, (GS.matter v).IsJWString (τ v))
    (K : GS.KogutSusskind P H) [LinearOrder (Option (Fin (m + 1) × Fin (k + 1)))] [Fintype P]
    [Fintype H] (hmass : ∀ v, Commute (τ v) (K.mass v)) :
    (1 ⊗ₜ zeroLoop q hq) * GS.z2Average hJW q hq {none} *
        (K.z2Extension hJW q hq hmass).fermionicHamiltonian τ *
        (GS.z2Average hJW q hq {none} * (1 ⊗ₜ zeroLoop q hq)) =
      (2 ^ ((m + 1) * (k + 1)) : ℂ) • (K.fermionicHamiltonian τ ⊗ₜ zeroLoop q hq) := by
  rw [K.compress_z2Extension_fermionicHamiltonian_withOutside hJW q hq hmass
    (squareRectangle_connected m k) (.inl ⟨.inl 0⟩)]
  simp

end Rectangle

end GaugeSystem

end LGT
