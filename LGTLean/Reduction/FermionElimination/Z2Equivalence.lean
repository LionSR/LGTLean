/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Z2Extension

/-!
# The equivalence of `H` and `H'` on the physical spaces

The enlarged system of `LGT.GaugeSystem.z2Extension` has the `ℤ₂` gauge transformations
`Θ_s = Θ_{(1, s)}`, `s : V → ℤ₂`, which flip the auxiliary qubits of the links whose ends `s`
treats differently and multiply by the parity `τ_v` at the vertices with `s v = -1`. Let `ω` be a
state of the auxiliary field fixed by every `Z_ℓ`, such as the projection onto the configuration
`|L = 0⟩` without loops, and `W = Σ_s Θ_s (1 ⊗ ω)` the average of the `ℤ₂` gauge transformations
applied to `1 ⊗ ω`, the map `Ψ ↦ Σ_L e^{iπ n_L} Ψ ⊗ |L⟩` of arXiv:1805.05347, lines 414–444. In
a `*`-realization the transformations are self-adjoint unitaries, and the adjoint of `W` is
`W' = (1 ⊗ ω) Σ_s Θ_s`. This file proves, at the level of operators:

* `W' W = 2^{N_v} (1 + Γ) ⊗ ω` on a connected lattice, `Γ = ∏_v τ_v` the total parity: `W`,
  divided by `2^{(N_v + 1)/2}`, is an isometry on the states of even total parity tensored with
  `|L = 0⟩`, and annihilates those of odd parity (the lines 431–436 of the source, with the
  restriction to even parity recorded below).
* `W' H' W = 2^{N_v} ((1 + Γ) H) ⊗ ω`: the source's `⟨Ψ'_1|H'|Ψ'_2⟩ = ⟨Ψ_1|H|Ψ_2⟩` (lines
  437–440).
* `W` maps into the enlarged physical space: its range is fixed by every `ℤ₂` gauge
  transformation (`Gauss2`, lines 389–398) and by the string `∏_{ℓ ∈ p} Z_ℓ` of every closed path
  (`Gauss3`, lines 399–403).

## Outside vertices

The averages are taken over the transformations trivial on a set `S` of vertices: the vertices
outside the lattice, at which the Gauss laws are not imposed. For `S = ∅` the lattice is closed,
every link has two ends, and the product of the `ℤ₂` Gauss laws over all vertices is the total
parity (`LGT.GaugeSystem.z2Extension_gauge_one_neg_one`). For `S = {o}` the vertex `o` is the
outside of the source's open lattice (Fig. 3a), the end of its dangling links, and
`W' W = 2^{N_v - 1} (1 ⊗ ω)`: the parity constraint disappears and `W` is an isometry on all
states. The matter at `o`, if any, plays no role.

## Main definitions

* `LGT.GaugeSystem.z2Gauge` — the `ℤ₂` gauge transformations `s ↦ Θ_{(1, s)}`.
* `LGT.GaugeSystem.fixingSet` — the transformations trivial on a set of vertices.
* `LGT.GaugeSystem.z2Average` — their sum `Σ_s Θ_s`.

## Main results

* `LGT.GaugeSystem.z2Gauge_mul_tmul_pauliZ` — `Θ_s Z_ℓ = s(src ℓ) s(dst ℓ) Z_ℓ Θ_s`.
* `LGT.GaugeSystem.tmul_mul_z2Gauge_mul_tmul_eq_zero` — `(1 ⊗ ω) Θ_s (1 ⊗ ω) = 0` when `s`
  flips a link.
* `LGT.GaugeSystem.tmul_mul_z2Average_mul_tmul_empty`,
  `LGT.GaugeSystem.tmul_mul_z2Average_mul_tmul_singleton` — the compressions of the average.
* `LGT.GaugeSystem.isometry_z2Average`, `LGT.GaugeSystem.isometry_z2Average_singleton` —
  `W' W`.
* `LGT.GaugeSystem.KogutSusskind.compress_z2Extension_fermionicHamiltonian`,
  `LGT.GaugeSystem.KogutSusskind.compress_z2Extension_fermionicHamiltonian_singleton` —
  `W' H' W`.
* `LGT.GaugeSystem.z2Gauge_mul_z2Average_mul_tmul`,
  `LGT.GaugeSystem.tmul_zString_mul_z2Average_mul_tmul` — the range of `W` obeys the Gauss laws.

## Deviations from the source

Recorded in `docs/paper-gaps/zc18_bulk_sign_factors.tex`.

* **Scope restriction (closed links, parity):** for `S = ∅` the isometry holds on the states of
  even total parity only; the source's open lattice is the case `S = {o}`.
* The dual Gauss law is imposed on every closed path, not only on the plaquettes; on the open
  lattice of the source the two agree, and on the torus the closed paths winding around it select
  the topological sector `n_h = n_v = 0` of line 446, the only one in which `H'` is equivalent to
  `H`; the other sectors are in `LGTLean/Reduction/FermionElimination/Z2Sectors.lean` and
  `Z2TorusSectors.lean`.
* The normalization `2^{-N_v/2}` of the source counts each loop pattern once; the sum over `s`
  counts each twice on a closed lattice, whence the factors here.
-/

open Matrix
open scoped TensorProduct

noncomputable section

namespace LGT

open Z2Extension

namespace Lattice.Path

variable {V E : Type*} {Λ : Lattice V E} {α : Type*}

/-- A function of the vertices that takes the same value at both ends of every link is constant
along every path. -/
theorem eq_of_forall_src_eq_dst {s : V → α} (h : ∀ e, s (Λ.src e) = s (Λ.dst e)) :
    ∀ {x y : V}, Λ.Path x y → s x = s y
  | _, _, .nil _ => rfl
  | _, _, .forward e p => (h e).trans (eq_of_forall_src_eq_dst h p)
  | _, _, .backward e p => (h e).symm.trans (eq_of_forall_src_eq_dst h p)

end Lattice.Path

/-- On a connected lattice, a function of the vertices that is not constant differs at the two
ends of some link. -/
theorem Lattice.exists_src_ne_dst {V E : Type*} {Λ : Lattice V E} {α : Type*}
    (hconn : ∀ x y : V, Nonempty (Λ.Path x y)) {s : V → α} {x y : V} (hxy : s x ≠ s y) :
    ∃ e, s (Λ.src e) ≠ s (Λ.dst e) := by
  by_contra h
  exact hxy (Lattice.Path.eq_of_forall_src_eq_dst (fun e ↦ not_not.1 fun he ↦ h ⟨e, he⟩)
    (hconn x y).some)

theorem units_int_mul_self (u : ℤˣ) : u * u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

theorem units_int_mul_eq_neg_one {u v : ℤˣ} (h : u ≠ v) : u * v = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
    first | exact absurd rfl h | decide

theorem cast_units_int_mul_mul (a b c : ℤˣ) :
    (((a * b : ℤˣ) : ℤ) : ℂ) * (((b * c : ℤˣ) : ℤ) : ℂ) = (((a * c : ℤˣ) : ℤ) : ℂ) := by
  rw [← Int.cast_mul, ← Units.val_mul, mul_assoc, ← mul_assoc b, units_int_mul_self, one_mul]

/-- Conjugation by a unit, written as a commutation rule. -/
theorem mul_eq_conjAlgEquiv_mul {A : Type*} [Ring A] [Algebra ℂ A] (u : Aˣ) (a : A) :
    (u : A) * a = conjAlgEquiv ℂ u a * u := by
  simp [mul_assoc]

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*}
  {AM : V → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra ℂ (AM v)] {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (GS : GaugeSystem Λ D AL AM 𝒜)
  {τ : ∀ v, AM v} (hJW : ∀ v, (GS.matter v).IsJWString (τ v)) {Q : Type*} [Ring Q]
  [Algebra ℂ Q] (q : E → Qubit →ₐ[ℂ] Q) (hq : Pairwise fun e e' ↦ ∀ a b, Commute (q e a) (q e' b))
  [Fintype V] [Fintype E]

/-- **The `ℤ₂` gauge transformations** `s ↦ Θ_{(1, s)}` of the enlarged system: the operators
`A_x e^{iπ n_x}` of the Gauss law `Gauss2` at the vertices `x` with `s x = -1`
(arXiv:1805.05347, lines 389–398). -/
def z2Gauge : (V → ℤˣ) →* (𝒜 ⊗[ℂ] Q)ˣ :=
  (GS.z2Extension hJW q hq).gauge.comp (MonoidHom.compLeft (MonoidHom.inr G ℤˣ) V)

theorem coe_z2Gauge (s : V → ℤˣ) :
    (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q) =
      (GS.z2Extension hJW q hq).gauge (fun v ↦ ((1 : G), s v)) :=
  rfl

/-- `Θ_s Z_ℓ Θ_s⁻¹ = s(src ℓ) s(dst ℓ) Z_ℓ`: a `ℤ₂` gauge transformation flips the auxiliary
qubit of a link whose ends it treats differently. -/
theorem z2Gauge_mul_tmul_pauliZ (s : V → ℤˣ) (e : E) :
    (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q) * (1 ⊗ₜ q e pauliZ) =
      (((s (Λ.src e) * s (Λ.dst e) : ℤˣ) : ℤ) : ℂ) •
        ((1 ⊗ₜ q e pauliZ) * (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q)) := by
  have h := (GS.z2Extension hJW q hq).conj_gauge_linkEmb (fun v ↦ ((1 : G), s v)) e
    (1 ⊗ₜ pauliZ)
  have hl : (GS.z2Extension hJW q hq).linkEmb e (1 ⊗ₜ pauliZ) = 1 ⊗ₜ q e pauliZ := by
    rw [z2Extension_linkEmb_tmul, map_one]
  rw [hl, linkAct_apply, GaugeLink.leftRight_apply, conjAlgEquiv_mul] at h
  change _ = (GS.z2Extension hJW q hq).linkEmb e (conjAlgEquiv ℂ
    (AuxField.tensorUnits (GS.link e).left flip ((1 : G), s (Λ.src e)))
    (conjAlgEquiv ℂ (AuxField.tensorUnits (GS.link e).right flip ((1 : G), s (Λ.dst e)))
      (1 ⊗ₜ pauliZ))) at h
  rw [AuxField.conjAlgEquiv_tensorUnits_tmul, conjAlgEquiv_flip_pauliZ, map_one,
    TensorProduct.tmul_smul, map_smul, AuxField.conjAlgEquiv_tensorUnits_tmul,
    conjAlgEquiv_flip_pauliZ, map_one,
    TensorProduct.tmul_smul, map_smul, map_smul, z2Extension_linkEmb_tmul, map_one,
    smul_smul] at h
  rw [coe_z2Gauge, mul_eq_conjAlgEquiv_mul, h, smul_mul_assoc]
  congr 1
  push_cast
  ring

/-- The string of `Z` along a path from `x` to `y` is multiplied by `s x s y` under the gauge
transformation `Θ_s`; it is invariant for a closed path. -/
theorem z2Gauge_mul_tmul_zString (s : V → ℤˣ) {x y : V} (p : Λ.Path x y) :
    (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q) * (1 ⊗ₜ zString q p) =
      (((s x * s y : ℤˣ) : ℤ) : ℂ) •
        ((1 ⊗ₜ zString q p) * (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q)) := by
  induction p with
  | nil v => simp [← Algebra.TensorProduct.one_def]
  | forward e p ih =>
    have hZ : (1 : 𝒜) ⊗ₜ[ℂ] zString q (.forward e p) = (1 ⊗ₜ q e pauliZ) * (1 ⊗ₜ zString q p) := by
      rw [zString_forward, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [hZ, ← mul_assoc, z2Gauge_mul_tmul_pauliZ, smul_mul_assoc, mul_assoc, ih, mul_smul_comm,
      smul_smul, ← mul_assoc, cast_units_int_mul_mul]
  | backward e p ih =>
    have hZ : (1 : 𝒜) ⊗ₜ[ℂ] zString q (.backward e p) = (1 ⊗ₜ q e pauliZ) * (1 ⊗ₜ zString q p) := by
      rw [zString_backward, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [hZ, ← mul_assoc, z2Gauge_mul_tmul_pauliZ, smul_mul_assoc, mul_assoc, ih, mul_smul_comm,
      smul_smul, ← mul_assoc, mul_comm (s (Λ.src e)), cast_units_int_mul_mul]

/-- The `ℤ₂` gauge transformations commute with the string of `Z` along every closed path. -/
theorem commute_z2Gauge_tmul_zString (s : V → ℤˣ) {x : V} (p : Λ.Path x x) :
    Commute (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q) (1 ⊗ₜ zString q p) := by
  change _ * _ = _ * _
  rw [z2Gauge_mul_tmul_zString, units_int_mul_self]
  simp

/-- **A transformation that flips a link vanishes between configurations fixed by `Z`**: if
`Z_ℓ ω = ω = ω Z_ℓ` for every link and `s` differs at the two ends of a link, then
`(1 ⊗ ω) Θ_s (1 ⊗ ω) = 0`. For the projection `ω` onto `|L = 0⟩` this says that `Θ_s` creates
loops (arXiv:1805.05347, lines 418–425). -/
theorem tmul_mul_z2Gauge_mul_tmul_eq_zero {ω : Q} (hωZ : ∀ e, ω * q e pauliZ = ω)
    (hZω : ∀ e, q e pauliZ * ω = ω) {s : V → ℤˣ} {e : E} (he : s (Λ.src e) ≠ s (Λ.dst e)) :
    (1 ⊗ₜ ω) * (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q) * (1 ⊗ₜ ω) = 0 := by
  set x := (1 ⊗ₜ ω) * (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q) * (1 ⊗ₜ ω) with hx
  have hneg : x = -x := by
    have h1 : (1 ⊗ₜ[ℂ] q e pauliZ) * (1 ⊗ₜ ω) = (1 : 𝒜) ⊗ₜ ω := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hZω]
    have h2 : (1 ⊗ₜ[ℂ] ω) * (1 ⊗ₜ q e pauliZ) = (1 : 𝒜) ⊗ₜ ω := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hωZ]
    calc x = (1 ⊗ₜ ω) * ((GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q) * (1 ⊗ₜ q e pauliZ)) *
          (1 ⊗ₜ ω) := by simp only [hx, mul_assoc, h1]
      _ = -x := by
        rw [z2Gauge_mul_tmul_pauliZ, units_int_mul_eq_neg_one he]
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul,
          mul_neg, neg_mul, ← mul_assoc, h2, hx]
  have h2x : (2 : ℂ) • x = 0 := by rw [two_smul]; nth_rw 1 [hneg]; exact neg_add_cancel x
  rw [← inv_smul_smul₀ (two_ne_zero (α := ℂ)) x, h2x, smul_zero]

/-! ### Averages over the `ℤ₂` gauge transformations -/

variable [DecidableEq V]

/-- The `ℤ₂` gauge transformations trivial on the set `S` of vertices, the vertices outside the
lattice at which the Gauss laws are not imposed. -/
def fixingSet (S : Finset V) : Finset (V → ℤˣ) :=
  Finset.univ.filter fun s ↦ ∀ v ∈ S, s v = 1

theorem mem_fixingSet {S : Finset V} {s : V → ℤˣ} : s ∈ fixingSet S ↔ ∀ v ∈ S, s v = 1 := by
  simp [fixingSet]

theorem mul_mem_fixingSet {S : Finset V} {s t : V → ℤˣ} (hs : s ∈ fixingSet S) :
    s * t ∈ fixingSet S ↔ t ∈ fixingSet S := by
  simp only [mem_fixingSet] at hs ⊢
  exact ⟨fun h v hv ↦ by simpa [hs v hv] using h v hv, fun h v hv ↦ by simp [hs v hv, h v hv]⟩

@[simp]
theorem fixingSet_empty : fixingSet (∅ : Finset V) = Finset.univ := by
  simp [fixingSet]

theorem card_fixingSet_empty : (fixingSet (∅ : Finset V)).card = 2 ^ Fintype.card V := by
  rw [fixingSet_empty, Finset.card_univ, Fintype.card_fun, Fintype.card_units_int]

/-- **The sum of the `ℤ₂` gauge transformations** trivial on `S`, `Σ_s Θ_s`; it is
`|fixingSet S|` times the projection onto the states obeying the `ℤ₂` Gauss laws at the vertices
outside `S`. -/
def z2Average (S : Finset V) : 𝒜 ⊗[ℂ] Q :=
  ∑ s ∈ fixingSet S, (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q)

theorem z2Gauge_mul_z2Average {S : Finset V} {s : V → ℤˣ} (hs : s ∈ fixingSet S) :
    (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q) * GS.z2Average hJW q hq S = GS.z2Average hJW q hq S := by
  rw [z2Average, Finset.mul_sum]
  refine Finset.sum_equiv (Equiv.mulLeft s) (fun t ↦ (mul_mem_fixingSet hs).symm) fun t _ ↦ ?_
  rw [Equiv.coe_mulLeft, map_mul, Units.val_mul]

theorem z2Average_mul_z2Gauge {S : Finset V} {s : V → ℤˣ} (hs : s ∈ fixingSet S) :
    GS.z2Average hJW q hq S * (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q) = GS.z2Average hJW q hq S := by
  rw [z2Average, Finset.sum_mul]
  refine Finset.sum_equiv (Equiv.mulRight s) (fun t ↦ ?_) fun t _ ↦ ?_
  · change t ∈ fixingSet S ↔ t * s ∈ fixingSet S
    rw [mul_comm, mul_mem_fixingSet hs]
  · rw [Equiv.coe_mulRight, map_mul, Units.val_mul]

/-- `(Σ_s Θ_s)² = |fixingSet S| Σ_s Θ_s`. -/
theorem z2Average_mul_self (S : Finset V) :
    GS.z2Average hJW q hq S * GS.z2Average hJW q hq S =
      ((fixingSet S).card : ℂ) • GS.z2Average hJW q hq S := by
  have h : GS.z2Average hJW q hq S * GS.z2Average hJW q hq S =
      ∑ s ∈ fixingSet S, (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q) * GS.z2Average hJW q hq S :=
    Finset.sum_mul _ _ _
  rw [h, Finset.sum_congr rfl fun s hs ↦ GS.z2Gauge_mul_z2Average hJW q hq hs, Finset.sum_const,
    Nat.cast_smul_eq_nsmul]

/-- The sum of the `ℤ₂` gauge transformations commutes with the string of `Z` along every
closed path. -/
theorem commute_z2Average_tmul_zString (S : Finset V) {x : V} (p : Λ.Path x x) :
    Commute (GS.z2Average hJW q hq S) (1 ⊗ₜ zString q p) :=
  Commute.sum_left _ _ _ fun s _ ↦ GS.commute_z2Gauge_tmul_zString hJW q hq s p

/-! ### The compression to configurations fixed by `Z` -/

variable {ω : Q} (hωZ : ∀ e, ω * q e pauliZ = ω) (hZω : ∀ e, q e pauliZ * ω = ω)
  (hωω : ω * ω = ω)

include hωZ hZω hωω in
/-- **The compression of the `ℤ₂` average on a closed lattice**: on a connected lattice only the
identity and the global transformation survive between configurations fixed by `Z`, and
`(1 ⊗ ω) (Σ_s Θ_s) (1 ⊗ ω) = (1 + Γ) ⊗ ω` with `Γ = ∏_v τ_v` the total parity. Source:
arXiv:1805.05347, lines 418–436, on a lattice without dangling links. -/
theorem tmul_mul_z2Average_mul_tmul_empty [Nonempty V]
    (hconn : ∀ x y : V, Nonempty (Λ.Path x y)) :
    (1 ⊗ₜ ω) * GS.z2Average hJW q hq ∅ * (1 ⊗ₜ ω) = (1 + GS.jwStringOn τ Finset.univ) ⊗ₜ ω := by
  have hne : (1 : V → ℤˣ) ≠ fun _ ↦ -1 := fun h ↦
    absurd (by simpa using congrFun h (Classical.arbitrary V)) (by decide : ¬(1 : ℤˣ) = -1)
  rw [z2Average, fixingSet_empty, Finset.mul_sum, Finset.sum_mul,
    Fintype.sum_eq_add 1 (fun _ ↦ -1) hne fun s ⟨h1, h2⟩ ↦ ?_]
  · have hm : (GS.z2Gauge hJW q hq (fun _ ↦ -1) : 𝒜 ⊗[ℂ] Q) = GS.jwStringOn τ Finset.univ ⊗ₜ 1 :=
      GS.z2Extension_gauge_one_neg_one hJW q hq
    rw [map_one, Units.val_one, mul_one, hm, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hωω, one_mul,
      mul_one, one_mul, mul_one, hωω, TensorProduct.add_tmul]
  · obtain ⟨x, y, hxy⟩ : ∃ x y, s x ≠ s y := by
      by_contra h
      have h' : ∀ v, s v = s (Classical.arbitrary V) := fun v ↦ not_not.1 fun hv ↦ h ⟨v, _, hv⟩
      rcases Int.units_eq_one_or (s (Classical.arbitrary V)) with h0 | h0
      · exact h1 (funext fun v ↦ (h' v).trans h0)
      · exact h2 (funext fun v ↦ (h' v).trans h0)
    obtain ⟨e, he⟩ := Lattice.exists_src_ne_dst hconn hxy
    exact GS.tmul_mul_z2Gauge_mul_tmul_eq_zero hJW q hq hωZ hZω he

include hωZ hZω hωω in
/-- **The compression of the `ℤ₂` average with an outside vertex**: when the Gauss laws are not
imposed at the vertex `o`, the end of the dangling links of the source's open lattice (Fig. 3a),
only the identity survives: `(1 ⊗ ω) (Σ_s Θ_s) (1 ⊗ ω) = 1 ⊗ ω`. Source: arXiv:1805.05347,
lines 418–436. -/
theorem tmul_mul_z2Average_mul_tmul_singleton (hconn : ∀ x y : V, Nonempty (Λ.Path x y))
    (o : V) : (1 ⊗ₜ ω) * GS.z2Average hJW q hq {o} * (1 ⊗ₜ ω) = (1 : 𝒜) ⊗ₜ ω := by
  rw [z2Average, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single (1 : V → ℤˣ)]
  · rw [map_one, Units.val_one, mul_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hωω]
  · intro s hs h1
    have hso : s o = 1 := mem_fixingSet.1 hs o (Finset.mem_singleton_self o)
    obtain ⟨x, hx⟩ : ∃ x, s x ≠ s o := by
      by_contra h
      exact h1 (funext fun v ↦ (not_not.1 fun hv ↦ h ⟨v, hv⟩).trans hso)
    obtain ⟨e, he⟩ := Lattice.exists_src_ne_dst hconn hx
    exact GS.tmul_mul_z2Gauge_mul_tmul_eq_zero hJW q hq hωZ hZω he
  · exact fun h ↦ absurd (mem_fixingSet.2 fun v _ ↦ rfl) h

/-- `W' W = |fixingSet S| (1 ⊗ ω) (Σ_s Θ_s) (1 ⊗ ω)` for `W = (Σ_s Θ_s) (1 ⊗ ω)` and its
adjoint `W' = (1 ⊗ ω) Σ_s Θ_s`. -/
theorem tmul_mul_z2Average_mul_z2Average_mul_tmul (S : Finset V) (ω : Q) :
    (1 ⊗ₜ ω) * GS.z2Average hJW q hq S * GS.z2Average hJW q hq S * (1 ⊗ₜ ω) =
      ((fixingSet S).card : ℂ) • ((1 ⊗ₜ ω) * GS.z2Average hJW q hq S * (1 ⊗ₜ ω)) := by
  rw [mul_assoc (1 ⊗ₜ ω), z2Average_mul_self, mul_smul_comm, smul_mul_assoc]

include hωZ hZω hωω in
/-- **`W` is an isometry on the even sector**: on a connected lattice without outside vertices,
`W' W = 2^{N_v} (1 + Γ) ⊗ ω` for `W = (Σ_s Θ_s)(1 ⊗ ω)` and `W' = (1 ⊗ ω) Σ_s Θ_s`. Since
`(1 + Γ)/2` is the projection onto the states of even total parity, `2^{-(N_v + 1)/2} W` is an
isometry on the even states tensored with `ω` and vanishes on the odd ones. Source:
arXiv:1805.05347, lines 431–436; the restriction to even parity is the scope restriction of
`docs/paper-gaps/zc18_bulk_sign_factors.tex`. -/
theorem isometry_z2Average [Nonempty V] (hconn : ∀ x y : V, Nonempty (Λ.Path x y)) :
    (1 ⊗ₜ ω) * GS.z2Average hJW q hq ∅ * GS.z2Average hJW q hq ∅ * (1 ⊗ₜ ω) =
      (2 ^ Fintype.card V : ℂ) • ((1 + GS.jwStringOn τ Finset.univ) ⊗ₜ ω) := by
  rw [tmul_mul_z2Average_mul_z2Average_mul_tmul,
    GS.tmul_mul_z2Average_mul_tmul_empty hJW q hq hωZ hZω hωω hconn, card_fixingSet_empty]
  push_cast
  rfl

include hωZ hZω hωω in
/-- **`W` is an isometry with an outside vertex**: when the Gauss laws are not imposed at `o`,
`W' W = |fixingSet {o}| (1 ⊗ ω)`, so `W` divided by the square root of the number
`2^{N_v - 1}` of transformations is an isometry on all states tensored with `ω`, of either total
parity. Source: arXiv:1805.05347, lines 431–436, with the dangling links of Fig. 3a. -/
theorem isometry_z2Average_singleton (hconn : ∀ x y : V, Nonempty (Λ.Path x y)) (o : V) :
    (1 ⊗ₜ ω) * GS.z2Average hJW q hq {o} * GS.z2Average hJW q hq {o} * (1 ⊗ₜ ω) =
      ((fixingSet {o}).card : ℂ) • ((1 : 𝒜) ⊗ₜ ω) := by
  rw [tmul_mul_z2Average_mul_z2Average_mul_tmul,
    GS.tmul_mul_z2Average_mul_tmul_singleton hJW q hq hωZ hZω hωω hconn]

/-! ### The range of `W` -/

omit hωZ hZω hωω in
/-- **The range of `W` obeys the `ℤ₂` Gauss laws**: `Θ_s W = W` for every `ℤ₂` gauge
transformation trivial on `S` (`Gauss2`, arXiv:1805.05347, lines 389–398). -/
theorem z2Gauge_mul_z2Average_mul_tmul {S : Finset V} {s : V → ℤˣ} (hs : s ∈ fixingSet S)
    (ω : Q) :
    (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q) * (GS.z2Average hJW q hq S * (1 ⊗ₜ ω)) =
      GS.z2Average hJW q hq S * (1 ⊗ₜ ω) := by
  rw [← mul_assoc, GS.z2Gauge_mul_z2Average hJW q hq hs]

include hZω in
/-- **The range of `W` obeys the dual Gauss law**: `(∏_{ℓ ∈ p} Z_ℓ) W = W` for every closed path
`p`, in particular for every plaquette (`Gauss3`, arXiv:1805.05347, lines 399–403). -/
theorem tmul_zString_mul_z2Average_mul_tmul (S : Finset V) {x : V} (p : Λ.Path x x) :
    (1 ⊗ₜ zString q p) * (GS.z2Average hJW q hq S * (1 ⊗ₜ ω)) =
      GS.z2Average hJW q hq S * (1 ⊗ₜ ω) := by
  rw [← mul_assoc, ← (GS.commute_z2Average_tmul_zString hJW q hq S p).eq, mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, zString_mul_of_forall q hZω]

/-! ### The Hamiltonian -/

namespace KogutSusskind

variable {GS} {P H : Type*} (K : GS.KogutSusskind P H) [LinearOrder V] [Fintype P] [Fintype H]
  (hmass : ∀ v, Commute (τ v) (K.mass v))

include hZω in
/-- `H' W = W (H ⊗ 1)` for the average over the transformations trivial on `S`. -/
theorem z2Extension_fermionicHamiltonian_mul_z2Average_mul_tmul (S : Finset V) :
    (K.z2Extension hJW q hq hmass).fermionicHamiltonian τ *
        (GS.z2Average hJW q hq S * (1 ⊗ₜ ω)) =
      GS.z2Average hJW q hq S * (1 ⊗ₜ ω) * (K.fermionicHamiltonian τ ⊗ₜ 1) := by
  simp only [z2Average, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦
    K.z2Extension_fermionicHamiltonian_mul_gauge hJW q hq hmass hZω _

include hZω in
/-- `W' H' W = W' W (H ⊗ 1)`. -/
theorem compress_z2Extension_fermionicHamiltonian_eq (S : Finset V) :
    (1 ⊗ₜ ω) * GS.z2Average hJW q hq S *
        (K.z2Extension hJW q hq hmass).fermionicHamiltonian τ *
        (GS.z2Average hJW q hq S * (1 ⊗ₜ ω)) =
      (1 ⊗ₜ ω) * GS.z2Average hJW q hq S * GS.z2Average hJW q hq S * (1 ⊗ₜ ω) *
        (K.fermionicHamiltonian τ ⊗ₜ 1) := by
  rw [mul_assoc _ ((K.z2Extension hJW q hq hmass).fermionicHamiltonian τ),
    K.z2Extension_fermionicHamiltonian_mul_z2Average_mul_tmul hJW q hq hZω hmass]
  simp only [mul_assoc]

include hωZ hZω hωω in
/-- **`W' H' W = 2^{N_v} ((1 + Γ) H) ⊗ ω`** on a connected lattice without outside vertices:
on the even states tensored with `ω` the matrix elements of `H'` between images under `W` are
those of `H`, up to the normalization of `LGT.GaugeSystem.isometry_z2Average`. Source:
arXiv:1805.05347, lines 437–444. -/
theorem compress_z2Extension_fermionicHamiltonian [Nonempty V]
    (hconn : ∀ x y : V, Nonempty (Λ.Path x y)) :
    (1 ⊗ₜ ω) * GS.z2Average hJW q hq ∅ *
        (K.z2Extension hJW q hq hmass).fermionicHamiltonian τ *
        (GS.z2Average hJW q hq ∅ * (1 ⊗ₜ ω)) =
      (2 ^ Fintype.card V : ℂ) •
        (((1 + GS.jwStringOn τ Finset.univ) * K.fermionicHamiltonian τ) ⊗ₜ ω) := by
  rw [K.compress_z2Extension_fermionicHamiltonian_eq hJW q hq hZω hmass,
    GS.isometry_z2Average hJW q hq hωZ hZω hωω hconn, smul_mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one]

include hωZ hZω hωω in
/-- **`W' H' W = |fixingSet {o}| H ⊗ ω`** when the Gauss laws are not imposed at the vertex `o`:
`H'` on the enlarged physical space is unitarily equivalent to `H` on the states of either total
parity. Source: arXiv:1805.05347, lines 437–444, with the dangling links of Fig. 3a. -/
theorem compress_z2Extension_fermionicHamiltonian_singleton
    (hconn : ∀ x y : V, Nonempty (Λ.Path x y)) (o : V) :
    (1 ⊗ₜ ω) * GS.z2Average hJW q hq {o} *
        (K.z2Extension hJW q hq hmass).fermionicHamiltonian τ *
        (GS.z2Average hJW q hq {o} * (1 ⊗ₜ ω)) =
      ((fixingSet {o}).card : ℂ) • (K.fermionicHamiltonian τ ⊗ₜ ω) := by
  rw [K.compress_z2Extension_fermionicHamiltonian_eq hJW q hq hZω hmass,
    GS.isometry_z2Average_singleton hJW q hq hωZ hZω hωω hconn, smul_mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

end KogutSusskind

end GaugeSystem

end LGT
