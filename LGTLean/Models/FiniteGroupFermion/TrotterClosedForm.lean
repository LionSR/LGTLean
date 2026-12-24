/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorus
import LGTLean.Gauge.Lattices.SquareTorusLinks
import LGTLean.Models.FiniteGroupFermion.Digital
import LGTLean.Reduction.Digital.TrotterAnyOrder

/-!
# The Trotter bounds of a finite gauge group with staggered fermions in closed form

For the model `LGT.FiniteGroupFermion.latticeModel` on any finite bipartite lattice with square
plaquettes, each link in at most `4(d - 1)` of the plaquette terms, and with the links split into
`2d` matchings, the bounds of `LGTLean.Reduction.Digital.TrotterFermionic` hold with `𝒩_links` the
number of links, `ε` and `β` the largest norms of the electric and the magnetic terms
(`λ_E max_j |f(j)|` and `λ_B` in the source), and `M`, `λ_GM` the norms of the mass and of the
coupling:

* first order (`LGT.FiniteGroupFermion.norm_exp_sub_trotter_le_lattice`):
  `‖e^{-iHt} - 𝒰_N(t)‖ ≤ t² 𝒩_links/N (4(d - 1) ε β + λ_GM ε + M λ_GM + (2d - 1)/2 λ_GM²)`,
  `firstordertrott` of arXiv:1804.02082 (lines 567–573) with `d_U = 1` and the gauge–matter
  constant `(2d - 1)/2` in place of the printed `(2d - 1)/4`;
* second order (`LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_lattice`):
  `‖e^{-iHt} - 𝒰_{2,N}(t)‖ ≤ |t|³ 𝒩_links/(6N²) ((d - 1)(32 β ε² + 8 β ε λ_GM + 16(d - 1) β² ε)
  + 2 ε M λ_GM + 2(4d - 1) ε λ_GM² + ε² λ_GM + 4d M λ_GM² + M² λ_GM
  + (2d - 1)((4d - 1)/3 + 1/2) λ_GM³)`, `secondordertrott` (lines 579–586) with every printed
  coefficient, plus the triples `8(d - 1) β ε λ_GM` and `2 ε M λ_GM` that the source omits.

The parts are `H_B, H_E, H_M, H_{GM,1}, …, H_{GM,2d}` in this order, the classes of links in any
order. On the `L × L` torus of `LGT.FiniteGroupFermion.model`, `L` even and `L > 2`, with the four
gauge–matter parts of the source (the horizontal and vertical links starting at even and at odd
vertices, lines 395–401 and `Trott`, line 560), `d = 2` and `𝒩_links = 2L²`. The hypercubic
lattices are in `LGTLean.Models.FiniteGroupFermion.TrotterHypercubic`.

**Local fix (constants of the nested commutators):** the second-order bound contains the
triples `β ε λ` and `ε M λ` that the source omits, and the first-order constant of `λ_GM²` is
twice the printed one. Documented in `docs/paper-gaps/bzfc18_trotter_constants.tex`.

**Scope restriction (finite groups, one-dimensional representation):** the source states the
bounds for `U(1)` and `SU(2)` on a cubic lattice; here the group is finite and the representation a
character (`d_U = 1`). Documented in `docs/paper-gaps/bzfc18_trotter_constants.tex`.

## Main definitions

* `LGT.FiniteGroupFermion.parityClass` — the `2d` gauge–matter parts of the source.

## Main results

* `LGT.FiniteGroupFermion.norm_exp_sub_trotter_le_lattice`,
  `LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_lattice` — the bounds on a lattice.
* `LGT.FiniteGroupFermion.norm_suzukiFour_sub_exp_le_lattice` — the fourth-order formula.
* `LGT.FiniteGroupFermion.isMatchingSplitting_torus` — the four parts of the torus are matchings.
* `LGT.FiniteGroupFermion.norm_exp_sub_trotter_le_closedForm`,
  `LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_closedForm` — the bounds on the torus.
-/

open Finset ProductFormula
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open AbelianFlux HardCoreBoson GaugeSystem Digital

/-! ### Bipartite lattices with square plaquettes -/

/-- **The classes of the gauge–matter parts**: `d π + μ` for a link starting at a vertex of
parity `π` in the direction `μ`, the `2d` parts `H_{GM,i}` of arXiv:1804.02082 (the links of one
direction starting at even or at odd vertices, line 401 and `Trott`, line 560). -/
def parityClass {V E : Type*} (Λ : Lattice V E) (π : V → ZMod 2) {d : ℕ} (dir : E → Fin d)
    (e : E) : Fin (2 * d) :=
  finProdFinEquiv (⟨(π (Λ.src e)).val, ZMod.val_lt _⟩, dir e)

/-- Two links are in the same class of `parityClass` exactly when they have the same direction
and start at vertices of the same parity. -/
theorem parityClass_eq_iff {V E : Type*} (Λ : Lattice V E) (π : V → ZMod 2) {d : ℕ}
    (dir : E → Fin d) (e e' : E) :
    parityClass Λ π dir e = parityClass Λ π dir e' ↔
      dir e = dir e' ∧ π (Λ.src e) = π (Λ.src e') := by
  rw [parityClass, parityClass, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, Fin.mk.injEq,
    (ZMod.val_injective 2).eq_iff, and_comm]

section Lattice

variable {V E : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] [Fintype E] [DecidableEq E]
  {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ) (Λ : Lattice V E)
  (π : V → ZMod 2) {elec : Module.End ℂ (G →₀ ℂ)}
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) {P : Type*} [Fintype P]
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {lamE m : ℂ} (lamGM : ℂ) {ρ : P → P}
  (hρ : IsOrientationReversal G plaq β ρ) (hlamE : star lamE = lamE) (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))
  {d : ℕ} (hlinks : ∀ p, (plaq p).2.links.card = 4)
  (hdeg : ∀ e, (univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ 4 * (d - 1))
  {cls : E → Fin (2 * d)} (hcls : IsMatchingSplitting (fun e ↦ {Λ.src e, Λ.dst e}) cls)

/-- The Kogut–Susskind structure of the model. -/
local notation "𝕂" => latticeModel c Λ π elec helec plaq β lamE lamGM m

/-- The end points of the links, with the equality test of the ordering of the vertices. -/
local notation "𝔼" => fun e : E ↦
  @insert V (Finset V) (@Finset.instInsert V LinearOrder.toDecidableEq) (Λ.src e) {Λ.dst e}

omit [Fintype P] in
/-- **The bonds of the model are unitary bonds**: the bond of a link is `λ_GM ψ†_x U_e ψ_y + h.c.`.
arXiv:1804.02082, lines 395–401. -/
theorem hasUnitaryBonds_latticeModel (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hinj : Function.Injective (𝔼)) :
    (𝕂).HasUnitaryBonds (fun _ ↦ parity ℂ) Prod.fst
      (linkBond Λ (isGroupElementBasis c Λ π) (isLinkDiagonal c Λ π) (charRep_mem_unitaryGroup c)
        hloop fun _ ↦ lamGM) fun v ↦ m * staggeredSign π v :=
  KogutSusskind.hasUnitaryBonds_linkHopping _ _ _ _ _ _ _ _ _ _ (fun _ ↦ isJWString_parity c _)
    (fun _ ↦ isCAR c _) (isSelfAdjointString c Λ π) (isAdjointMatter c Λ π) hloop hinj
    (mass_latticeModel c Λ π elec helec plaq β lamE lamGM m)

include hρ hlamE hm helecH hlinks hdeg hcls

/-- **The first-order Trotter error on a bipartite lattice with square plaquettes**:
`‖e^{-iHt} - 𝒰_N(t)‖ ≤ t² 𝒩_links/N (4(d - 1) ε β + λ_GM ε + M λ_GM + (2d - 1)/2 λ_GM²)`, for `2d`
gauge–matter parts whose links are matchings and at most `4(d - 1)` plaquette terms at a link, and
for the parts applied in any order `σ`.
`firstordertrott` of arXiv:1804.02082 (lines 567–573) for `d_U = 1`, with the gauge–matter
constant `(2d - 1)/2` in place of the printed `(2d - 1)/4`. -/
theorem norm_exp_sub_trotter_le_lattice (σ : Equiv.Perm (Fin (2 * d + 3))) (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        trotter ((𝕂).fermionicParts (fun _ ↦ parity ℂ) Prod.fst cls ∘ σ) t N‖ ≤
      t ^ 2 * Fintype.card E / N *
        (4 * (d - 1) * (𝕂).electricNorm * (𝕂).magneticNorm + ‖lamGM‖ * (𝕂).electricNorm +
          ‖m‖ * ‖lamGM‖ + (2 * d - 1) / 2 * ‖lamGM‖ ^ 2) := by
  have hloop : ∀ e, Λ.src e ≠ Λ.dst e := fun e h ↦ by simpa [h] using hcls.card_ends e
  have hinj : Function.Injective (𝔼) := by convert hcls.ends_injective
  replace hcls : @IsMatchingSplitting V E LinearOrder.toDecidableEq _ _ (𝔼) cls := by
    convert hcls
  have hterm := fermionicTerm_latticeModel_swap c Λ π helec lamGM hρ hlamE hm helecH
  have h := KogutSusskind.norm_exp_sub_trotter_fermionic_le_closedForm (K := 𝕂)
    (hasUnitaryBonds_latticeModel c Λ π helec lamGM hloop hinj)
    (KogutSusskind.isSelfAdjoint_magnetic _ hterm hρ.involutive)
    (KogutSusskind.isSelfAdjoint_electric _ hterm) (KogutSusskind.isSelfAdjoint_mass _ hterm)
    (𝕂).magneticNorm_nonneg (𝕂).electricNorm_nonneg (𝕂).norm_electric_le (𝕂).norm_magnetic_le
    (norm_mul_staggeredSign_le π m) (lam := ‖lamGM‖) (fun _ ↦ le_rfl)
    (KogutSusskind.bondLinks_linkHopping _ _ _ _ _ _ _ _) hlinks hdeg hcls σ t hN
  simpa only [Fintype.card_unit, Nat.cast_one, mul_one] using h

/-- **The second-order Trotter error on a bipartite lattice with square plaquettes**: under the
hypotheses of `norm_exp_sub_trotter_le_lattice`, and if the `2d` parts have equally many links or
`d ≤ 1`, `N` steps of the symmetric product formula differ from `e^{-iHt}` by at most
`|t|³ 𝒩_links/(6N²) ((d - 1)(32 β ε² + 8 β ε λ_GM + 16(d - 1) β² ε) + 2 ε M λ_GM +
2(4d - 1) ε λ_GM² + ε² λ_GM + 4d M λ_GM² + M² λ_GM + (2d - 1)((4d - 1)/3 + 1/2) λ_GM³)`.
`secondordertrott` of arXiv:1804.02082 (lines 579–586) for `d_U = 1` with all its coefficients,
plus the two triples `8(d - 1) β ε λ_GM` and `2 ε M λ_GM` that the source omits. -/
theorem norm_exp_sub_symmetricTrotter_le_lattice
    (hq : (∀ k, 2 * d * (univ.filter fun e ↦ cls e = k).card = Fintype.card E) ∨ d ≤ 1)
    (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        symmetricTrotter ((𝕂).fermionicParts (fun _ ↦ parity ℂ) Prod.fst cls) t N‖ ≤
      |t| ^ 3 * Fintype.card E / (6 * N ^ 2) *
        ((d - 1) * (32 * (𝕂).magneticNorm * (𝕂).electricNorm ^ 2 +
            8 * (𝕂).magneticNorm * (𝕂).electricNorm * ‖lamGM‖ +
            16 * (d - 1) * (𝕂).magneticNorm ^ 2 * (𝕂).electricNorm) +
          2 * (𝕂).electricNorm * ‖m‖ * ‖lamGM‖ +
          2 * (4 * d - 1) * (𝕂).electricNorm * ‖lamGM‖ ^ 2 +
          (𝕂).electricNorm ^ 2 * ‖lamGM‖ + 4 * d * ‖m‖ * ‖lamGM‖ ^ 2 + ‖m‖ ^ 2 * ‖lamGM‖ +
          (2 * d - 1) * ((4 * d - 1) / 3 + 1 / 2) * ‖lamGM‖ ^ 3) := by
  have hloop : ∀ e, Λ.src e ≠ Λ.dst e := fun e h ↦ by simpa [h] using hcls.card_ends e
  have hinj : Function.Injective (𝔼) := by convert hcls.ends_injective
  replace hcls : @IsMatchingSplitting V E LinearOrder.toDecidableEq _ _ (𝔼) cls := by
    convert hcls
  have hterm := fermionicTerm_latticeModel_swap c Λ π helec lamGM hρ hlamE hm helecH
  have h := KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le_closedForm (K := 𝕂)
    (hasUnitaryBonds_latticeModel c Λ π helec lamGM hloop hinj)
    (KogutSusskind.isSelfAdjoint_magnetic _ hterm hρ.involutive)
    (KogutSusskind.isSelfAdjoint_electric _ hterm) (KogutSusskind.isSelfAdjoint_mass _ hterm)
    (𝕂).magneticNorm_nonneg (𝕂).electricNorm_nonneg (norm_nonneg m) (norm_nonneg lamGM)
    (𝕂).norm_electric_le (𝕂).norm_magnetic_le (norm_mul_staggeredSign_le π m) (fun _ ↦ le_rfl)
    (KogutSusskind.bondLinks_linkHopping _ _ _ _ _ _ _ _) hlinks hdeg hcls hq t hN
  simpa only [Fintype.card_unit, Nat.cast_one, mul_one, one_pow] using h

/-- **The fourth-order Trotter error on a bipartite lattice with square plaquettes**: under the
hypotheses of `norm_exp_sub_trotter_le_lattice`, and for `J` at least the norms `ε` and `β` of the
electric and magnetic terms, `|M|` and `|λ_GM|`, `N` steps of Suzuki's formula `𝒮₄` over the parts
in any order differ from `e^{-iHt}` by at most
`(24/5) (7/3)^5 |t|^5/N^4 (2(4d + 2)J)^4 J ((d + 1) 𝒩_links + #V)`. The formula and the scaling
with nested commutators are those of arXiv:1912.08854, `theory.tex`, lines 268–291. -/
theorem norm_suzukiFour_sub_exp_le_lattice {J : ℝ} (hJE : (𝕂).electricNorm ≤ J)
    (hJB : (𝕂).magneticNorm ≤ J) (hJM : ‖m‖ ≤ J) (hJGM : ‖lamGM‖ ≤ J)
    {order : List (Fin (2 * d + 3))} (horder : order.Perm univ.toList) (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖productFormula
          (fun k ↦ (-Complex.I) • (𝕂).fermionicParts (fun _ ↦ parity ℂ) Prod.fst cls k)
          (suzukiList order 1) (t / N) ^ N -
        NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ))‖ ≤
      24 / 5 * (7 / 3) ^ 5 * (|t| ^ 5 / N ^ 4) * (2 * ((4 * d + 2) * J)) ^ 4 *
        (J * ((d + 1) * Fintype.card E + Fintype.card V)) := by
  have hloop : ∀ e, Λ.src e ≠ Λ.dst e := fun e h ↦ by simpa [h] using hcls.card_ends e
  have hinj : Function.Injective (𝔼) := by convert hcls.ends_injective
  replace hcls : @IsMatchingSplitting V E LinearOrder.toDecidableEq _ _ (𝔼) cls := by
    convert hcls
  have hterm := fermionicTerm_latticeModel_swap c Λ π helec lamGM hρ hlamE hm helecH
  exact KogutSusskind.norm_suzukiFour_fermionic_le_unitaryBond (K := 𝕂)
    (hasUnitaryBonds_latticeModel c Λ π helec lamGM hloop hinj)
    (KogutSusskind.isSelfAdjoint_magnetic _ hterm hρ.involutive)
    (KogutSusskind.isSelfAdjoint_electric _ hterm) (KogutSusskind.isSelfAdjoint_mass _ hterm)
    (fun e ↦ ((𝕂).norm_electric_le e).trans hJE) (fun p ↦ ((𝕂).norm_magnetic_le p).trans hJB)
    (fun v ↦ by simpa using (norm_mul_staggeredSign_le π m v).trans hJM)
    (fun _ ↦ by simpa [linkBond] using hJGM)
    (KogutSusskind.bondLinks_linkHopping _ _ _ _ _ _ _ _) hlinks hdeg hcls horder t hN

end Lattice

/-! ### The links of the square torus -/

variable {L : ℕ}

/-- **A link of the torus is determined by its end points** when `L > 2`: for `L = 2` the links
from `(0, 0)` to `(1, 0)` and from `(1, 0)` to `(0, 0)` join the same vertices. -/
theorem eq_of_torus_pair_eq (hL2 : 2 < L) {e e' : (ZMod L × ZMod L) × Bool}
    (h : ({(squareTorus L).src e, (squareTorus L).dst e} : Set (ZMod L × ZMod L)) =
      {(squareTorus L).src e', (squareTorus L).dst e'}) : e = e' := by
  obtain ⟨h1, h2⟩ := one_ne_zero_two_ne_zero_of_two_lt hL2
  rw [Set.pair_eq_pair_iff] at h
  obtain ⟨⟨a, b⟩, _ | _⟩ := e <;> obtain ⟨⟨a', b'⟩, _ | _⟩ := e' <;>
    simp only [Prod.mk.injEq] at h <;>
    rcases h with ⟨⟨p1, p2⟩, p3, p4⟩ | ⟨⟨p1, p2⟩, p3, p4⟩ <;> subst p1 p2 <;>
    first
      | rfl
      | exact absurd (by linear_combination p3 : (1 : ZMod L) = 0) h1
      | exact absurd (by linear_combination p4 : (1 : ZMod L) = 0) h1
      | exact absurd (by linear_combination p3 : (2 : ZMod L) = 0) h2
      | exact absurd (by linear_combination p4 : (2 : ZMod L) = 0) h2

/-- Every link of the even torus joins vertices of different parity. -/
theorem plaquetteParity_src_ne_dst (hL : 2 ∣ L) (e : (ZMod L × ZMod L) × Bool) :
    plaquetteParity hL ((squareTorus L).src e) ≠ plaquetteParity hL ((squareTorus L).dst e) := by
  rw [plaquetteParity_dst]
  change plaquetteParity hL e.1 ≠ plaquetteParity hL e.1 + 1
  generalize plaquetteParity hL e.1 = x
  revert x
  decide

/-- **The plaquette has four links** for `L > 1`. -/
theorem card_plaquetteLinks [Fact (1 < L)] (v : ZMod L × ZMod L) :
    (plaquetteLinks v).card = 4 := by
  obtain ⟨a, b⟩ := v
  simp [plaquetteLinks, Prod.ext_iff]

/-- **A link of the torus lies in two plaquettes**, for `L > 1`: the plaquettes at `w` and at
`w - 2̂` for a horizontal link `(w, 1)`, at `w` and at `w - 1̂` for a vertical one
(the `2(d - 1)` of arXiv:1804.02082, line 1146, at `d = 2`). -/
theorem card_filter_mem_plaquetteLinks [Fact (1 < L)] (e : (ZMod L × ZMod L) × Bool) :
    (univ.filter fun w ↦ e ∈ plaquetteLinks w).card = 2 := by
  have h1 : (1 : ZMod L) ≠ 0 := one_ne_zero
  have p : ∀ x : ZMod L, x ≠ x - 1 := fun x h ↦ h1 (by linear_combination h)
  obtain ⟨⟨a, b⟩, _ | _⟩ := e
  · have e : (univ.filter fun w ↦ ((a, b), false) ∈ plaquetteLinks w) = {(a, b), (a, b - 1)} := by
      ext w
      simp [mem_plaquetteLinks_false]
    rw [e, Finset.card_pair (by simp [Prod.ext_iff, p])]
  · have e : (univ.filter fun w ↦ ((a, b), true) ∈ plaquetteLinks w) = {(a, b), (a - 1, b)} := by
      ext w
      simp [mem_plaquetteLinks_true]
    rw [e, Finset.card_pair (by simp [Prod.ext_iff, p])]

/-- The link set of `linkPart` from the parity of the starting vertex and the direction. -/
theorem linkPart_eq_linkPart_iff (hL : 2 ∣ L) (e e' : (ZMod L × ZMod L) × Bool) :
    linkPart hL e = linkPart hL e' ↔
      plaquetteParity hL e.1 = plaquetteParity hL e'.1 ∧ e.2 = e'.2 := by
  obtain ⟨x, b⟩ := e
  obtain ⟨x', b'⟩ := e'
  have key : ∀ (p p' : ZMod 2) (b b' : Bool),
      ((if p = 0 then (if b then DigitalPart.evenVertical else DigitalPart.evenHorizontal)
        else (if b then DigitalPart.oddVertical else DigitalPart.oddHorizontal)) =
      (if p' = 0 then (if b' then DigitalPart.evenVertical else DigitalPart.evenHorizontal)
        else (if b' then DigitalPart.oddVertical else DigitalPart.oddHorizontal))) ↔
        p = p' ∧ b = b' := by decide
  exact key _ _ _ _

/-- **The four links at a vertex lie in the four different link sets** of `linkPart`: the links
to the right and up start at the vertex, the links to the left and down at vertices of the other
parity. -/
theorem linkPart_injOn (hL : 2 ∣ L) [Fact (1 < L)] (v : ZMod L × ZMod L) :
    Set.InjOn (linkPart hL) {l | l ∈ [torusRight v, torusUp v, torusLeft v, torusDown v]} := by
  have hp : ∀ x : ZMod 2, x ≠ x + 1 := by decide
  intro l hl l' hl' h
  rw [linkPart_eq_linkPart_iff] at h
  simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hl hl'
  obtain ⟨a, b⟩ := v
  rcases hl with rfl | rfl | rfl | rfl <;> rcases hl' with rfl | rfl | rfl | rfl <;>
    simp_all [torusLeft, torusDown, plaquetteParity_mk_sub_one, plaquetteParity_mk_mk_sub_one]

/-- The classes of `parityClass` on the torus are the link sets of `linkPart`: the order
`H_{GM,1e}, H_{GM,2e}, H_{GM,1o}, H_{GM,2o}` of arXiv:1804.02082, lines 397–403 and 522. -/
theorem parityClass_eq_iff_linkPart (hL : 2 ∣ L) (e e' : (ZMod L × ZMod L) × Bool) :
    parityClass (squareTorus L) (plaquetteParity hL) (fun e ↦ if e.2 then (1 : Fin 2) else 0) e =
      parityClass (squareTorus L) (plaquetteParity hL) (fun e ↦ if e.2 then 1 else 0) e' ↔
        linkPart hL e = linkPart hL e' := by
  rw [linkPart_eq_linkPart_iff, parityClass_eq_iff, and_comm]
  obtain ⟨_, _ | _⟩ := e <;> obtain ⟨_, _ | _⟩ := e' <;> simp

/-- The plaquette terms of the torus are the plaquettes in both orientations. -/
theorem links_orientedPlaquette (p : (ZMod L × ZMod L) × Bool) :
    (orientedPlaquette p).2.links = plaquetteLinks p.1 := by
  obtain ⟨⟨a, b⟩, _ | _⟩ := p <;>
    ext e <;> simp [orientedPlaquette, squarePlaquette, Lattice.Path.reverse,
      Lattice.Path.append, Lattice.Path.links, plaquetteLinks]
  tauto

/-- **Every link of the torus lies in four plaquette terms**, the two plaquettes through it in
both orientations, for `L > 1`: the `2(d - 1)` plaquettes through a link of
arXiv:1804.02082, line 1146, at `d = 2`. -/
theorem card_filter_mem_links_orientedPlaquette [NeZero L] [Fact (1 < L)]
    (e : (ZMod L × ZMod L) × Bool) :
    (univ.filter fun p ↦ e ∈ (orientedPlaquette p).2.links).card = 4 := by
  simp only [links_orientedPlaquette]
  have h : (univ.filter fun p : (ZMod L × ZMod L) × Bool ↦ e ∈ plaquetteLinks p.1) =
      (univ.filter fun w ↦ e ∈ plaquetteLinks w) ×ˢ univ := by
    ext
    simp
  rw [h, Finset.card_product, card_filter_mem_plaquetteLinks]
  rfl

/-- The links at a vertex of the torus. -/
theorem filter_mem_ends_torus [NeZero L] (v : ZMod L × ZMod L) :
    (univ.filter fun l ↦ v ∈ ({(squareTorus L).src l, (squareTorus L).dst l} : Finset _)) =
      [torusRight v, torusUp v, torusLeft v, torusDown v].toFinset := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, List.mem_toFinset, torusLinks_iff]
  tauto

/-- **The gauge–matter parts of the source are matchings of the even torus**: for `L > 2` even
and classes `cls` with the link sets of `linkPart` (the links of one direction starting at even
or at odd vertices, arXiv:1804.02082, line 401), every vertex is an end point of at most one link
of each class, different links have different end points, and three pairwise meeting links share
an end point. -/
theorem isMatchingSplitting_torus [NeZero L] (hL : 2 ∣ L) (hL2 : 2 < L)
    {cls : (ZMod L × ZMod L) × Bool → Fin 4}
    (hcls : ∀ e e', cls e = cls e' ↔ linkPart hL e = linkPart hL e') :
    IsMatchingSplitting (fun e ↦ {(squareTorus L).src e, (squareTorus L).dst e}) cls :=
  have : Fact (1 < L) := ⟨by omega⟩
  isMatchingSplitting_of_coloring (plaquetteParity hL) (plaquetteParity_src_ne_dst hL)
    (fun _ _ ↦ eq_of_torus_pair_eq hL2) fun v l l' hl hl' h ↦ linkPart_injOn hL v
      ((torusLinks_iff v l).mpr hl) ((torusLinks_iff v l').mpr hl') ((hcls l l').mp h)

/-- The torus has `2 L²` links. -/
theorem card_links_torus [NeZero L] :
    (Fintype.card ((ZMod L × ZMod L) × Bool) : ℝ) = 2 * L ^ 2 := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool]
  push_cast
  ring

/-! ### The model on the square torus -/

section Torus

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ) [NeZero L] (hL : 2 ∣ L)
  (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB lamGM m : ℂ)
  [LinearOrder (ZMod L × ZMod L)] (hlamE : star lamE = lamE) (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))

/-- The Kogut–Susskind structure of the model. -/
local notation "𝕂" => model c hL elec helec lamE lamB lamGM m

include hlamE hm helecH in
/-- **The first-order Trotter error on the torus in closed form**: on the even `L × L` torus
with `L > 2` and the seven parts of the Hamiltonian applied in any order `σ`,
`‖e^{-iHt} - 𝒰_N(t)‖ ≤ t² 𝒩_links/N (4 ε β + λ_GM ε + M λ_GM + (3/2) λ_GM²)` with
`𝒩_links = 2L²`: `norm_exp_sub_trotter_le_lattice` at `d = 2`. -/
theorem norm_exp_sub_trotter_le_closedForm (hL2 : 2 < L)
    {cls : (ZMod L × ZMod L) × Bool → Fin 4}
    (hcls : ∀ e e', cls e = cls e' ↔ linkPart hL e = linkPart hL e')
    (σ : Equiv.Perm (Fin (4 + 3))) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        trotter ((𝕂).fermionicParts (fun _ ↦ parity ℂ) Prod.fst cls ∘ σ) t N‖ ≤
      t ^ 2 * (2 * L ^ 2) / N *
        (4 * (𝕂).electricNorm * (𝕂).magneticNorm + ‖lamGM‖ * (𝕂).electricNorm + ‖m‖ * ‖lamGM‖ +
          3 / 2 * ‖lamGM‖ ^ 2) := by
  have : Fact (1 < L) := ⟨by omega⟩
  refine (norm_exp_sub_trotter_le_lattice c (squareTorus L) (plaquetteParity hL) helec lamGM
    (isOrientationReversal_orientedPlaquette lamB) hlamE hm helecH (d := 2)
    (fun p ↦ (congrArg _ (links_orientedPlaquette p)).trans (card_plaquetteLinks p.1))
    (fun e ↦ (card_filter_mem_links_orientedPlaquette e).le)
    (isMatchingSplitting_torus hL hL2 hcls) σ t hN).trans_eq ?_
  rw [card_links_torus]
  unfold model
  push_cast
  ring

include hlamE hm helecH in
/-- **The second-order Trotter error on the torus with the constants of the source**: on the even
`L × L` torus with `L > 2` and the four gauge–matter parts of the source (in any order), `N` steps
of the symmetric product formula differ from `e^{-iHt}` by at most
`|t|³ 𝒩_links/(6N²) (32 β ε² + 16 β² ε + 8 β ε λ_GM + 14 ε λ_GM² + ε² λ_GM + 2 ε M λ_GM
+ 8 M λ_GM² + M² λ_GM + (17/2) λ_GM³)` with `𝒩_links = 2L²`:
`norm_exp_sub_symmetricTrotter_le_lattice` at `d = 2`. -/
theorem norm_exp_sub_symmetricTrotter_le_closedForm (hL2 : 2 < L)
    {cls : (ZMod L × ZMod L) × Bool → Fin 4}
    (hcls : ∀ e e', cls e = cls e' ↔ linkPart hL e = linkPart hL e') (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        symmetricTrotter ((𝕂).fermionicParts (fun _ ↦ parity ℂ) Prod.fst cls) t N‖ ≤
      |t| ^ 3 * (2 * L ^ 2) / (6 * N ^ 2) *
        (32 * (𝕂).magneticNorm * (𝕂).electricNorm ^ 2 +
          16 * (𝕂).magneticNorm ^ 2 * (𝕂).electricNorm +
          8 * (𝕂).magneticNorm * (𝕂).electricNorm * ‖lamGM‖ +
          14 * (𝕂).electricNorm * ‖lamGM‖ ^ 2 + (𝕂).electricNorm ^ 2 * ‖lamGM‖ +
          2 * (𝕂).electricNorm * ‖m‖ * ‖lamGM‖ + 8 * ‖m‖ * ‖lamGM‖ ^ 2 + ‖m‖ ^ 2 * ‖lamGM‖ +
          17 / 2 * ‖lamGM‖ ^ 3) := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hsplit := isMatchingSplitting_torus hL hL2 hcls
  refine (norm_exp_sub_symmetricTrotter_le_lattice c (squareTorus L) (plaquetteParity hL) helec
    lamGM (isOrientationReversal_orientedPlaquette lamB) hlamE hm helecH (d := 2)
    (fun p ↦ (congrArg _ (links_orientedPlaquette p)).trans (card_plaquetteLinks p.1))
    (fun e ↦ (card_filter_mem_links_orientedPlaquette e).le) hsplit
    (.inl (hsplit.card_fiber_of_card_star fun v ↦ by
      rw [filter_mem_ends_torus, List.toFinset_card_of_nodup (nodup_torusLinks v)]; rfl))
    t hN).trans_eq ?_
  rw [card_links_torus]
  unfold model
  push_cast
  ring

end Torus

end FiniteGroupFermion

end LGT
