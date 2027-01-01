/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.Colour
import LGTLean.Models.FiniteGroupFermion.TrotterHypercubic
import LGTLean.Realization.GroupElementUnitary

/-!
# The Trotter bounds for spinors in a representation of any dimension

The Trotter bounds of arXiv:1804.02082 for a finite gauge group `G` and staggered spinors
`ψ†_m(x)`, `m = 1, …, d_U`, in a unitary representation `D` of `G` of any dimension `d_U`, the
model `LGT.FiniteGroupFermion.Colour.latticeModel`. The lattice is bipartite, every plaquette has
four links, every link lies in at most `4(d - 1)` plaquette terms, and the `2d` gauge–matter parts
are matchings. With `ε`, `β` the largest norms of the electric and of the magnetic terms
(`λ_E max_j |f(j)|` and `λ_B d_U` in the source):

* First order (`LGT.FiniteGroupFermion.Colour.norm_exp_sub_trotter_le_lattice`):
  `‖e^{-iHt} - 𝒰_N(t)‖ ≤ t² 𝒩_links/N (4(d - 1) ε β + d_U (λ_GM ε + M λ_GM + (2d - 1)/2 λ_GM²))`,
  `firstordertrott` (lines 567–573) with the gauge–matter constant `(2d - 1)/2` in place of the
  printed `(2d - 1)/4`.
* Second order (`LGT.FiniteGroupFermion.Colour.norm_exp_sub_symmetricTrotter_le_lattice`):
  `‖e^{-iHt} - 𝒰_{2,N}(t)‖ ≤ |t|³ 𝒩_links/(6N²) ((d - 1)(32 β ε² + 8 β ε λ_GM d_U
  + 16 (d - 1) β² ε) + 2(4d - 1) ε λ_GM² d_U² + d_U (2 ε M λ_GM + ε² λ_GM + 4d M λ_GM²
  + M² λ_GM + (2d - 1)((4d - 1)/3 + 1/2) λ_GM³))`, `secondordertrott` (lines 579–586) with every
  printed coefficient, plus the triples `8(d - 1) β ε λ_GM d_U` and `2 ε M λ_GM d_U` that the source
  omits (lines 1157–1164).

They are stated on the open hypercubic lattice `{0, …, L - 1}^d` of the source, with
`𝒩_links = d (L - 1) L^{d-1}` links (line 587), for every `d` and `L`. For a character, `d_U = 1`,
they are the bounds of `LGTLean.Models.FiniteGroupFermion.TrotterHypercubic`.

The setting is that of the source: its error bounds assume a finite group or a truncation of the
link space (line 574), and its truncation is by group-element states (line 592).

**Local fix (constants of the nested commutators):** the second-order bound contains the
triples `β ε λ` and `ε M λ` that the source omits, and the first-order constant of `λ_GM²` is
twice the printed one. Documented in `docs/paper-gaps/bzfc18_trotter_constants.tex`.

## Main definitions

* `LGT.FiniteGroupFermion.Colour.hypercubicOpenModel` — the model on the open hypercubic lattice.

## Main results

* `LGT.FiniteGroupFermion.Colour.norm_exp_sub_trotter_le_lattice`,
  `LGT.FiniteGroupFermion.Colour.norm_exp_sub_symmetricTrotter_le_lattice` — the bounds on a
  lattice.
* `LGT.FiniteGroupFermion.Colour.norm_exp_sub_trotter_le_hypercubicOpen`,
  `LGT.FiniteGroupFermion.Colour.norm_exp_sub_symmetricTrotter_le_hypercubicOpen` — the bounds of
  the source on its lattice.
* `LGT.FiniteGroupFermion.Colour.norm_magnetic_le` — a magnetic term is at most `|β_p| d_U`.
-/

open Finset ProductFormula
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FiniteGroupFermion

namespace Colour

open AbelianFlux GaugeSystem Digital FermionFock

section Lattice

variable {V E : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] [Fintype E] [DecidableEq E]
  {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n] [LinearOrder n]
  (D : G →* Matrix n n ℂ) (Λ : Lattice V E) (π : V → ZMod 2) {elec : Module.End ℂ (G →₀ ℂ)}
  (helec : elec ∈ (GroupElement.gaugeLink D).invariants) {P : Type*} [Fintype P]
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {lamE m : ℂ} (lamGM : ℂ) {ρ : P → P}
  (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hρ : FiniteGroupFermion.IsOrientationReversal G plaq β ρ) (hlamE : star lamE = lamE)
  (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))
  {d : ℕ} (hlinks : ∀ p, (plaq p).2.links.card = 4)
  (hdeg : ∀ e, (univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ 4 * (d - 1))
  {cls : E → Fin (2 * d)} (hcls : IsMatchingSplitting (fun e ↦ {Λ.src e, Λ.dst e}) cls)

/-- The Kogut–Susskind structure of the model. -/
local notation "𝕂" => latticeModel D Λ π elec helec plaq β lamE lamGM m

/-- The end points of the links, with the equality test of the ordering of the vertices. -/
local notation "𝔼" => fun e : E ↦
  @insert V (Finset V) (@Finset.instInsert V LinearOrder.toDecidableEq) (Λ.src e) {Λ.dst e}

omit [LinearOrder V] [Fintype P] in
/-- **The mass terms of the model** are `M (-1)^{π(x)} N_x`, `N_x = Σ_m ψ†_m ψ_m`.
arXiv:1804.02082, line 1128. -/
theorem mass_latticeModel (v : V) :
    (𝕂).mass v = (m * staggeredSign π v) • ((latticeSystem D Λ π).matter v).number := by
  change (m * staggeredSign π v) • numberOp n =
    (m * staggeredSign π v) • (basisMatter D (staggeredChar D π v)).number
  congr 1
  rw [Matter.number, numberOp, ← basisConj_sum_number, map_sum]
  simp only [basisMatter_ψ, basisMatter_ψdag, number, map_mul]

omit [Fintype P] in
include hD in
/-- **The bonds of the model are unitary bonds**: the bond of a link is
`λ_GM ψ†_m(x) U_{mn} ψ_n(y) + h.c.` arXiv:1804.02082, lines 395–401. -/
theorem hasUnitaryBonds_latticeModel (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hinj : Function.Injective (𝔼)) :
    (𝕂).HasUnitaryBonds (fun _ ↦ parityOp n) Prod.fst
      (linkBond Λ (isGroupElementBasis D Λ π) (isLinkDiagonal D Λ π) hD hloop fun _ ↦ lamGM)
      fun v ↦ m * staggeredSign π v :=
  KogutSusskind.hasUnitaryBonds_linkHopping _ _ _ _ _ _ _ _ _ _
    (fun _ ↦ isJWString_basisMatter D _) (fun _ ↦ isCAR_basisMatter D _)
    (isSelfAdjointString D Λ π) (isAdjointMatter D Λ π) hloop hinj
    (mass_latticeModel (plaq := plaq) (β := β) (lamE := lamE) D Λ π helec lamGM)

omit [LinearOrder V] [Fintype P] in
include hD in
/-- **A magnetic term is at most `|β_p| d_U`**, the `λ_B d_U` of arXiv:1804.02082, line 1150. -/
theorem norm_magnetic_le (p : P) :
    ‖(𝕂).plaquetteCoupling p • (latticeSystem D Λ π).wilsonLoop ((𝕂).plaquette p).2‖ ≤
      ‖β p‖ * Fintype.card n := by
  refine (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  change ‖(latticeSystem D Λ π).wilsonLoop (plaq p).2‖ ≤ _
  rw [wilsonLoop_eq_diagonal (isGroupElementBasis D Λ π) (isLinkDiagonal D Λ π),
    Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun c ↦ ?_
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ ↦
    entry_norm_bound_of_unitary (hD _) a a).trans ?_)
  simp

include hD hρ hlamE hm helecH hlinks hdeg hcls

/-- **The first-order Trotter error on a bipartite lattice with square plaquettes**, for spinors in
a unitary representation of dimension `d_U`:
`‖e^{-iHt} - 𝒰_N(t)‖ ≤ t² 𝒩_links/N (4(d - 1) ε β + d_U (λ_GM ε + M λ_GM + (2d - 1)/2 λ_GM²))`, for
`2d` gauge–matter parts whose links are matchings and at most `4(d - 1)` plaquette terms at a link,
and for the parts applied in any order `σ`. `firstordertrott` of arXiv:1804.02082
(lines 567–573), with the gauge–matter constant `(2d - 1)/2` in place of the printed
`(2d - 1)/4`. -/
theorem norm_exp_sub_trotter_le_lattice (σ : Equiv.Perm (Fin (2 * d + 3))) (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parityOp n)) -
        trotter ((𝕂).fermionicParts (fun _ ↦ parityOp n) Prod.fst cls ∘ σ) t N‖ ≤
      t ^ 2 * Fintype.card E / N *
        (4 * (d - 1) * (𝕂).electricNorm * (𝕂).magneticNorm +
          Fintype.card n * (‖lamGM‖ * (𝕂).electricNorm + ‖m‖ * ‖lamGM‖ +
            (2 * d - 1) / 2 * ‖lamGM‖ ^ 2)) := by
  have hloop : ∀ e, Λ.src e ≠ Λ.dst e := fun e h ↦ by simpa [h] using hcls.card_ends e
  have hinj : Function.Injective (𝔼) := by convert hcls.ends_injective
  replace hcls : @IsMatchingSplitting V E LinearOrder.toDecidableEq _ _ (𝔼) cls := by
    convert hcls
  have hterm := fermionicTerm_latticeModel_swap D Λ π helec lamGM hρ hD hlamE hm helecH
  refine (KogutSusskind.norm_exp_sub_trotter_fermionic_le_closedForm (K := 𝕂)
    (hasUnitaryBonds_latticeModel D Λ π helec lamGM hD hloop hinj)
    (KogutSusskind.isSelfAdjoint_magnetic _ hterm hρ.involutive)
    (KogutSusskind.isSelfAdjoint_electric _ hterm) (KogutSusskind.isSelfAdjoint_mass _ hterm)
    (𝕂).magneticNorm_nonneg (𝕂).electricNorm_nonneg (𝕂).norm_electric_le (𝕂).norm_magnetic_le
    (norm_mul_staggeredSign_le π m) (lam := ‖lamGM‖) (fun _ ↦ le_rfl)
    (KogutSusskind.bondLinks_linkHopping _ _ _ _ _ _ _ _) hlinks hdeg hcls σ t hN).trans_eq ?_
  ring

/-- **The second-order Trotter error on a bipartite lattice with square plaquettes**, for spinors in
a unitary representation of dimension `d_U`: under the hypotheses of
`norm_exp_sub_trotter_le_lattice`, and if the `2d` parts have equally many links or `d ≤ 1`, `N`
steps of the symmetric product formula differ from `e^{-iHt}` by at most
`|t|³ 𝒩_links/(6N²) ((d - 1)(32 β ε² + 8 β ε λ_GM d_U + 16(d - 1) β² ε) + 2(4d - 1) ε λ_GM² d_U²
+ d_U (2 ε M λ_GM + ε² λ_GM + 4d M λ_GM² + M² λ_GM + (2d - 1)((4d - 1)/3 + 1/2) λ_GM³))`.
`secondordertrott` of arXiv:1804.02082 (lines 579–586) with all its coefficients, plus the two
triples `8(d - 1) β ε λ_GM d_U` and `2 ε M λ_GM d_U` that the source omits. -/
theorem norm_exp_sub_symmetricTrotter_le_lattice
    (hq : (∀ k, 2 * d * (univ.filter fun e ↦ cls e = k).card = Fintype.card E) ∨ d ≤ 1)
    (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parityOp n)) -
        symmetricTrotter ((𝕂).fermionicParts (fun _ ↦ parityOp n) Prod.fst cls) t N‖ ≤
      |t| ^ 3 * Fintype.card E / (6 * N ^ 2) *
        ((d - 1) * (32 * (𝕂).magneticNorm * (𝕂).electricNorm ^ 2 +
            8 * (𝕂).magneticNorm * (𝕂).electricNorm * ‖lamGM‖ * Fintype.card n +
            16 * (d - 1) * (𝕂).magneticNorm ^ 2 * (𝕂).electricNorm) +
          2 * (4 * d - 1) * (𝕂).electricNorm * ‖lamGM‖ ^ 2 * Fintype.card n ^ 2 +
          Fintype.card n * (2 * (𝕂).electricNorm * ‖m‖ * ‖lamGM‖ +
            (𝕂).electricNorm ^ 2 * ‖lamGM‖ + 4 * d * ‖m‖ * ‖lamGM‖ ^ 2 + ‖m‖ ^ 2 * ‖lamGM‖ +
            (2 * d - 1) * ((4 * d - 1) / 3 + 1 / 2) * ‖lamGM‖ ^ 3)) := by
  have hloop : ∀ e, Λ.src e ≠ Λ.dst e := fun e h ↦ by simpa [h] using hcls.card_ends e
  have hinj : Function.Injective (𝔼) := by convert hcls.ends_injective
  replace hcls : @IsMatchingSplitting V E LinearOrder.toDecidableEq _ _ (𝔼) cls := by
    convert hcls
  have hterm := fermionicTerm_latticeModel_swap D Λ π helec lamGM hρ hD hlamE hm helecH
  refine (KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le_closedForm (K := 𝕂)
    (hasUnitaryBonds_latticeModel D Λ π helec lamGM hD hloop hinj)
    (KogutSusskind.isSelfAdjoint_magnetic _ hterm hρ.involutive)
    (KogutSusskind.isSelfAdjoint_electric _ hterm) (KogutSusskind.isSelfAdjoint_mass _ hterm)
    (𝕂).magneticNorm_nonneg (𝕂).electricNorm_nonneg (norm_nonneg m) (norm_nonneg lamGM)
    (𝕂).norm_electric_le (𝕂).norm_magnetic_le (norm_mul_staggeredSign_le π m) (fun _ ↦ le_rfl)
    (KogutSusskind.bondLinks_linkHopping _ _ _ _ _ _ _ _) hlinks hdeg hcls hq t hN).trans_eq ?_
  ring

end Lattice

/-! ### The open hypercubic lattice -/

section Open

variable {L d : ℕ} {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n]
  [LinearOrder n] (D : G →* Matrix n n ℂ) (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink D).invariants) (lamE lamB lamGM m : ℂ)

/-- **The Hamiltonian of the source on the open hypercubic lattice** `{0, …, L - 1}^d`, for spinors
in a representation of any dimension. arXiv:1804.02082, lines 150–188. -/
def hypercubicOpenModel :
    (latticeSystem D (hypercubicOpen L d) hypercubicOpenParity).KogutSusskind
      (HypercubicOpenPlaquetteIndex L d) (HypercubicOpenLink L d × Bool) :=
  latticeModel D (hypercubicOpen L d) hypercubicOpenParity elec helec
    hypercubicOpenOrientedPlaquette (hypercubicOpenCoupling lamB) lamE lamGM m

variable [LinearOrder (Fin d → Fin L)] (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
  (hlamE : star lamE = lamE) (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))

/-- The Kogut–Susskind structure of the model. -/
local notation "𝕂ₒ" => hypercubicOpenModel (L := L) (d := d) D elec helec lamE lamB lamGM m

include hD hlamE hm helecH in
/-- **The first-order Trotter error on the open hypercubic lattice in closed form, for every `d`
and `L`** and every unitary representation of dimension `d_U`: `norm_exp_sub_trotter_le_lattice`
on `{0, …, L - 1}^d`, with the `2d + 3` parts of the Hamiltonian applied in any order `σ` and
`𝒩_links = d (L - 1) L^{d-1}` (line 587). This is `firstordertrott` of arXiv:1804.02082
(lines 567–573), where `β = λ_B d_U`, with the corrected gauge–matter constant `(2d - 1)/2`. -/
theorem norm_exp_sub_trotter_le_hypercubicOpen
    {cls : HypercubicOpenLink L d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.val.2 = e'.val.2 ∧ hypercubicOpenParity e.val.1 = hypercubicOpenParity e'.val.1)
    (σ : Equiv.Perm (Fin (2 * d + 3))) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂ₒ).fermionicHamiltonian (fun _ ↦ parityOp n)) -
        trotter ((𝕂ₒ).fermionicParts (fun _ ↦ parityOp n) Prod.fst cls ∘ σ) t N‖ ≤
      t ^ 2 * ((d * (L - 1) * L ^ (d - 1) : ℕ) : ℝ) / N *
        (4 * (d - 1) * (𝕂ₒ).electricNorm * (𝕂ₒ).magneticNorm +
          Fintype.card n * (‖lamGM‖ * (𝕂ₒ).electricNorm + ‖m‖ * ‖lamGM‖ +
            (2 * d - 1) / 2 * ‖lamGM‖ ^ 2)) := by
  rw [mul_assoc d, ← card_hypercubicOpenLink]
  exact norm_exp_sub_trotter_le_lattice D _ _ helec lamGM hD
    (isOrientationReversal_hypercubicOpen G lamB) hlamE hm helecH card_links_hypercubicOpenPlaquette
    card_filter_mem_links_hypercubicOpenPlaquette_le (isMatchingSplitting_hypercubicOpen hcls)
    σ t hN

include hD hlamE hm helecH in
/-- **The second-order Trotter error on the open hypercubic lattice with the constants of the
source, for every `d` and `L`** and every unitary representation of dimension `d_U`:
`norm_exp_sub_symmetricTrotter_le_lattice` on `{0, …, L - 1}^d` with the `2d` gauge–matter parts of
the source in any order (line 401) and `𝒩_links = d (L - 1) L^{d-1}` (line 587). This is
`secondordertrott` of arXiv:1804.02082 (lines 579–586), where `β = λ_B d_U`, with all its
coefficients, plus the two triples that the source omits. -/
theorem norm_exp_sub_symmetricTrotter_le_hypercubicOpen
    {cls : HypercubicOpenLink L d → Fin (2 * d)}
    (hcls : ∀ e e', cls e = cls e' ↔
      e.val.2 = e'.val.2 ∧ hypercubicOpenParity e.val.1 = hypercubicOpenParity e'.val.1)
    (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖NormedSpace.exp ((-Complex.I * t) • (𝕂ₒ).fermionicHamiltonian (fun _ ↦ parityOp n)) -
        symmetricTrotter ((𝕂ₒ).fermionicParts (fun _ ↦ parityOp n) Prod.fst cls) t N‖ ≤
      |t| ^ 3 * ((d * (L - 1) * L ^ (d - 1) : ℕ) : ℝ) / (6 * N ^ 2) *
        ((d - 1) * (32 * (𝕂ₒ).magneticNorm * (𝕂ₒ).electricNorm ^ 2 +
            8 * (𝕂ₒ).magneticNorm * (𝕂ₒ).electricNorm * ‖lamGM‖ * Fintype.card n +
            16 * (d - 1) * (𝕂ₒ).magneticNorm ^ 2 * (𝕂ₒ).electricNorm) +
          2 * (4 * d - 1) * (𝕂ₒ).electricNorm * ‖lamGM‖ ^ 2 * Fintype.card n ^ 2 +
          Fintype.card n * (2 * (𝕂ₒ).electricNorm * ‖m‖ * ‖lamGM‖ +
            (𝕂ₒ).electricNorm ^ 2 * ‖lamGM‖ + 4 * d * ‖m‖ * ‖lamGM‖ ^ 2 + ‖m‖ ^ 2 * ‖lamGM‖ +
            (2 * d - 1) * ((4 * d - 1) / 3 + 1 / 2) * ‖lamGM‖ ^ 3)) := by
  rw [mul_assoc d, ← card_hypercubicOpenLink]
  refine norm_exp_sub_symmetricTrotter_le_lattice D _ _ helec lamGM hD
    (isOrientationReversal_hypercubicOpen G lamB) hlamE hm helecH card_links_hypercubicOpenPlaquette
    card_filter_mem_links_hypercubicOpenPlaquette_le (isMatchingSplitting_hypercubicOpen hcls)
    ?_ t hN
  by_cases hd : 2 ≤ d
  · exact .inl (two_mul_mul_card_filter_hypercubicOpenClass (.inl hd) hcls)
  · exact .inr (by omega)

end Open

end Colour

end FiniteGroupFermion

end LGT
