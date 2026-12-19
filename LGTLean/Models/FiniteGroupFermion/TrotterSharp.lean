/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorusLinks
import LGTLean.Models.FiniteGroupFermion.Digital
import LGTLean.Reduction.Digital.TrotterSharpNested

/-!
# The sharp Trotter constants for a finite gauge group with staggered fermions

The Kogut–Susskind model of `LGTLean.Models.FiniteGroupFermion.Digital` on the `L × L` torus,
with a finite gauge group in the group-element basis and one staggered fermionic mode at every
vertex, satisfies the hypotheses of the sharp Trotter bounds of
`LGTLean.Reduction.Digital.TrotterSharpNested`:

* every gauge–matter term `λ_GM ψ†_x U_e ψ_y + h.c.` is a unitary bond with coefficients the
  functions of the link configuration (`LGT.Digital.linkBond`), an algebra of coefficients for
  the fermions;
* for `L > 2` different links have different end points
  (`LGT.FiniteGroupFermion.eq_of_torus_pair_eq`), and for `L` even every link joins vertices of
  different parity, so that three pairwise meeting links share a vertex;
* the mass terms are `M (-1)^{x₁+x₂} N_x`, with `N_x` the number operator of the site.

So the first-order bound with the local constants `2 M λ_GM d_U` and `λ_GM² d_U` of
arXiv:1804.02082, lines 1120 and 1136
(`LGT.FiniteGroupFermion.norm_exp_sub_trotter_le_unitaryBond`), and the second-order bound with
the sharp nested commutators of lines 1157–1171
(`LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_sharpNested`), hold for this model, for
real `λ_E` and `M` and a Hermitian electric operator, with `d_U = 1` and no norm hypothesis: the
constants are `‖M‖`, `‖λ_GM‖` and the largest norms of the electric and magnetic terms.

**Scope restriction (finite groups, one-dimensional representation, even torus with `L > 2`):**
the source treats `U(1)` and `SU(2)` with spinors in the defining representation on a cubic
lattice; here the group is finite, the representation a character (`d_U = 1`) and the lattice the
`L × L` torus with `L` even and `L ≠ 2` (for `L = 2` two links join the same pair of vertices).
Documented in `docs/paper-gaps/bzfc18_trotter_constants.tex`.

## Main results

* `LGT.FiniteGroupFermion.matter_number` — the number operator of the site is `ψ† ψ`.
* `LGT.FiniteGroupFermion.eq_of_torus_pair_eq` — for `L > 2` a link is determined by its end
  points.
* `LGT.FiniteGroupFermion.norm_exp_sub_trotter_le_unitaryBond` — the first-order bound.
* `LGT.FiniteGroupFermion.norm_exp_sub_symmetricTrotter_le_sharpNested` — the second-order bound
  with the sharp nested commutators.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open AbelianFlux HardCoreBoson GaugeSystem Digital

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ) {L : ℕ} [NeZero L]
  (hL : 2 ∣ L)

omit [Fintype G] [DecidableEq G] [NeZero L] in
/-- **The number operator of a site** `Σ_a ψ†_a ψ_a` is the occupation number `ψ† ψ` of the
two-state site. arXiv:1804.02082, line 1131. -/
theorem matter_number (s : ℤ) : (HardCoreBoson.matter (𝕜 := ℂ) c s).number = number ℂ :=
  ext_site fun o ↦ by cases o <;> simp [Matter.number, HardCoreBoson.matter, number_single]

omit [NeZero L] in
/-- **A link of the torus is determined by its end points** when `L > 2`: for `L = 2` the links
from `(0, 0)` to `(1, 0)` and from `(1, 0)` to `(0, 0)` join the same vertices. -/
theorem eq_of_torus_pair_eq (hL2 : 2 < L) {e e' : (ZMod L × ZMod L) × Bool}
    (h : ({(squareTorus L).src e, (squareTorus L).dst e} : Set (ZMod L × ZMod L)) =
      {(squareTorus L).src e', (squareTorus L).dst e'}) : e = e' := by
  have h1 : (1 : ZMod L) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd one_pos ((ZMod.natCast_eq_zero_iff 1 L).mp (by exact_mod_cast h0))
    omega
  have h2 : (2 : ZMod L) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 L).mp (by exact_mod_cast h0))
    omega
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

omit [NeZero L] in
/-- Every link of the even torus joins vertices of different parity. -/
theorem plaquetteParity_src_ne_dst (e : (ZMod L × ZMod L) × Bool) :
    plaquetteParity hL ((squareTorus L).src e) ≠ plaquetteParity hL ((squareTorus L).dst e) := by
  rw [plaquetteParity_dst]
  change plaquetteParity hL e.1 ≠ plaquetteParity hL e.1 + 1
  generalize plaquetteParity hL e.1 = x
  revert x
  decide

variable (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB lamGM m : ℂ)
  [LinearOrder (ZMod L × ZMod L)] (hlamE : star lamE = lamE) (hm : star m = m)
  (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))

omit [LinearOrder (ZMod L × ZMod L)] in
/-- **The magnetic term of the model is Hermitian**: `H_B = Σ_x (λ_B Tr U_□(x) + h.c.)`. -/
theorem isHermitian_magnetic :
    (∑ p, (model c hL elec helec lamE lamB lamGM m).plaquetteCoupling p •
        (torusSystem c hL).wilsonLoop
          ((model c hL elec helec lamE lamB lamGM m).plaquette p).2).IsHermitian := by
  rw [sum_plaquetteCoupling_smul_wilsonLoop, Matrix.isHermitian_iff_isSelfAdjoint]
  exact isSelfAdjoint_sum _ fun v _ ↦ IsSelfAdjoint.add_star_self _

include hlamE hm helecH in
/-- **The electric term of the model is Hermitian**, for real `λ_E` and a Hermitian `Π`. -/
theorem isHermitian_electric :
    ((torusSystem c hL).electric
      (model c hL elec helec lamE lamB lamGM m).electric).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSelfAdjoint, GaugeSystem.electric]
  exact isSelfAdjoint_sum _ fun e _ ↦
    (fermionicTerm_linkHoppingSwap c hL elec helec lamE lamB lamGM m hlamE hm helecH
      (.inl e)).symm

include hlamE hm helecH in
/-- **The mass term of the model is Hermitian**, for real `M`. -/
theorem isHermitian_mass :
    (∑ v, (torusSystem c hL).matterEmb v
      ((model c hL elec helec lamE lamB lamGM m).mass v)).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSelfAdjoint]
  exact isSelfAdjoint_sum _ fun v _ ↦
    (fermionicTerm_linkHoppingSwap c hL elec helec lamE lamB lamGM m hlamE hm helecH
      (.inr (.inl v))).symm

omit [LinearOrder (ZMod L × ZMod L)] in
/-- **The mass terms of the model** are `M (-1)^{x₁+x₂} N_x`. arXiv:1804.02082, line 1131. -/
theorem mass_model (v : ZMod L × ZMod L) :
    (model c hL elec helec lamE lamB lamGM m).mass v =
      (m * staggeredSign hL v) • ((torusSystem c hL).matter v).number := by
  change (m * staggeredSign hL v) • number ℂ =
    (m * staggeredSign hL v) • (HardCoreBoson.matter (𝕜 := ℂ) c (staggeredCharge hL v)).number
  rw [matter_number]

variable [Fact (1 < L)]

/-- The unitary bonds of the links of the torus, with coupling `λ_GM`. -/
abbrev torusBond (e : (ZMod L × ZMod L) × Bool) :
    UnitaryBond (ZMod L × ZMod L) Unit (linkDiagonalAlgebra G ((ZMod L × ZMod L) × Bool)
      (MatterConfig L)) :=
  linkBond (squareTorus L) (isGroupElementBasis c hL) (isLinkDiagonal c hL)
    (charRep_mem_unitaryGroup c) torus_src_ne_dst (fun _ ↦ lamGM) e

/-- **The bonds of the model are unitary bonds**: the bond of a link is
`λ_GM ψ†_x U_e ψ_y + h.c.`. arXiv:1804.02082, lines 395–401. -/
theorem bondTerm_model (e : (ZMod L × ZMod L) × Bool) :
    (model c hL elec helec lamE lamB lamGM m).bondTerm (fun _ ↦ parity ℂ) Prod.fst e =
      (torusSystem c hL).unitaryBondTerm (fun _ ↦ parity ℂ) (torusBond c hL lamGM e) := by
  exact (KogutSusskind.bondTerm_linkHopping _ _ _ _ _ _ _ _ e).trans
    (gaugeMatterTerm_eq_unitaryBondTerm (isGroupElementBasis c hL) (isLinkDiagonal c hL)
      (charRep_mem_unitaryGroup c) torus_src_ne_dst (fun _ ↦ lamGM) e)

/-- The Kogut–Susskind structure of the model. -/
local notation "𝕂" => model c hL elec helec lamE lamB lamGM m

/-- The gauge system of the model. -/
local notation "𝕊" => torusSystem c hL

omit [NeZero L] [LinearOrder (ZMod L × ZMod L)] [Fact (1 < L)] in
/-- The staggered mass `M (-1)^{x₁+x₂}` has norm `‖M‖`. -/
theorem norm_mul_staggeredSign_le (v : ZMod L × ZMod L) : ‖m * staggeredSign hL v‖ ≤ ‖m‖ := by
  rw [norm_mul, staggeredSign]
  split_ifs <;> simp

omit [LinearOrder (ZMod L × ZMod L)] [Fact (1 < L)] in
/-- Every electric term is bounded by the largest of them. -/
theorem norm_electric_le_iSup (e : (ZMod L × ZMod L) × Bool) :
    ‖(𝕊).linkEmb e ((𝕂).electric e)‖ ≤ ⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖ :=
  le_ciSup (f := fun e ↦ ‖(𝕊).linkEmb e ((𝕂).electric e)‖)
    (Set.finite_range _).bddAbove e

omit [LinearOrder (ZMod L × ZMod L)] [Fact (1 < L)] in
/-- Every magnetic term is bounded by the largest of them. -/
theorem norm_magnetic_le_iSup (p : (ZMod L × ZMod L) × Bool) :
    ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖ ≤
      ⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖ :=
  le_ciSup (f := fun p ↦ ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖)
    (Set.finite_range _).bddAbove p

/-- For `L > 2` the bonds of different links have different end points. -/
theorem eq_of_verts_torusBond_eq (hL2 : 2 < L) {e e' : (ZMod L × ZMod L) × Bool}
    (h : (torusBond c hL lamGM e).verts = (torusBond c hL lamGM e').verts) : e = e' :=
  eq_of_torus_pair_eq hL2 (by
    simpa only [verts_linkBond, Finset.coe_pair] using
      congrArg (fun s : Finset (ZMod L × ZMod L) ↦ (s : Set (ZMod L × ZMod L))) h)

include hlamE hm helecH in
/-- **The first-order Trotter error of the model, with the local constants of the source**:
`n` steps of time `t/n` of the product formula `e^{-iH_B t/n} e^{-iH_E t/n} e^{-iH_M t/n}
Π_i e^{-iH_{GM,i} t/n}` differ from `e^{-iHt}` by at most `t²/(2n)` times
`2εβ #(link, plaquette) + 2 λ_GM ε #(bond, link) + 2 M λ_GM #links + λ_GM² #(meeting pairs)`,
with `ε` and `β` the largest norms of the electric and magnetic terms: the constants of
arXiv:1804.02082, lines 1120, 1136 and 1143, with `d_U = 1`, for real `λ_E` and `M` and a
Hermitian electric operator. -/
theorem norm_exp_sub_trotter_le_unitaryBond (hL2 : 2 < L) {q : ℕ}
    (cls : (ZMod L × ZMod L) × Bool → Fin q) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        (exp ((-Complex.I * (t / N : ℝ)) •
            ∑ p, (𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2) *
          exp ((-Complex.I * (t / N : ℝ)) • (𝕊).electric (𝕂).electric) *
          exp ((-Complex.I * (t / N : ℝ)) • ∑ v, (𝕊).matterEmb v ((𝕂).mass v)) *
          (List.ofFn fun i ↦ exp ((-Complex.I * (t / N : ℝ)) •
            (𝕂).gaugeMatter (fun _ ↦ parity ℂ) Prod.fst cls i)).prod) ^ N‖ ≤
      t ^ 2 / (2 * N) *
        (2 * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) *
            (⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖) *
            ∑ e, ((Finset.univ.filter fun p ↦ e ∈ ((𝕂).plaquette p).2.links).card : ℝ) +
          2 * (‖lamGM‖ * 1) * (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) *
            ∑ l, (((𝕂).bondLinks Prod.fst l).card : ℝ) +
          2 * ‖m‖ * ‖lamGM‖ * 1 * Fintype.card ((ZMod L × ZMod L) × Bool) +
          ‖lamGM‖ ^ 2 * 1 * ∑ i, ∑ j with i < j, ∑ l with cls l = i,
            ((Finset.univ.filter fun l' ↦ cls l' = j ∧
              (¬Disjoint ((𝕂).bondVertices Prod.fst l) ((𝕂).bondVertices Prod.fst l') ∨
                ¬Disjoint ((𝕂).bondLinks Prod.fst l)
                  ((𝕂).bondLinks Prod.fst l'))).card : ℝ)) := by
  have h := KogutSusskind.norm_exp_sub_trotter_fermionic_le_unitaryBond (K := 𝕂)
    (grp := Prod.fst) cls (fun v ↦ isJWString_parity c _) (fun v ↦ isCAR c _)
    (star_jwAnnihilation (isSelfAdjointString c hL) (isAdjointMatter c hL))
    (isCoefficientAlgebra_linkDiagonalAlgebra (isLinkDiagonal c hL)) (torusBond c hL lamGM)
    (bondTerm_model c hL elec helec lamE lamB lamGM m)
    (fun _ _ h ↦ eq_of_verts_torusBond_eq c hL lamGM hL2 h)
    (mass_model c hL elec helec lamE lamB lamGM m)
    ((𝕊).linkEntriesCommute_of_isGroupElementBasis (isGroupElementBasis c hL))
    (isHermitian_magnetic c hL elec helec lamE lamB lamGM m)
    (isHermitian_electric c hL elec helec lamE lamB lamGM m hlamE hm helecH)
    (isHermitian_mass c hL elec helec lamE lamB lamGM m hlamE hm helecH)
    (norm_electric_le_iSup c hL elec helec lamE lamB lamGM m)
    (norm_magnetic_le_iSup c hL elec helec lamE lamB lamGM m)
    (M := ‖m‖) (lam := ‖lamGM‖) (norm_mul_staggeredSign_le hL m) (fun _ ↦ le_rfl) t hN
  rw [Fintype.card_unit, Nat.cast_one] at h
  convert h using 10

include hlamE hm helecH in
/-- **The second-order Trotter error of the model, with the sharp nested commutators of the
source**: `n` steps of time `t/n` of the symmetric product formula differ from `e^{-iHt}` by at
most `|t|³/(12n²)` times the sum over the triples of interacting terms of the weights
`sharpNestedWeight β ε ‖M‖ ‖λ_GM‖ 1`: `‖λ_GM‖³` for three links (arXiv:1804.02082,
line 1171), `‖M‖ ‖λ_GM‖²` and `2 ‖M‖ ‖λ_GM‖²` for a mass and two links (line 1163), `‖M‖² ‖λ_GM‖`
for two masses and a link (line 1164), and `4 w_a w_b w_c` with `w = β, ε, ‖λ_GM‖` otherwise
(lines 1157–1162), with `ε` and `β` the largest norms of the electric and magnetic terms. For
real `λ_E` and `M`, a Hermitian electric operator and `L > 2`. -/
theorem norm_exp_sub_symmetricTrotter_le_sharpNested (hL2 : 2 < L) {q : ℕ}
    (cls : (ZMod L × ZMod L) × Bool → Fin q) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • (𝕂).fermionicHamiltonian (fun _ ↦ parity ℂ)) -
        (exp ((-Complex.I * (t / (2 * N) : ℝ)) •
            ∑ p, (𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2) *
          exp ((-Complex.I * (t / (2 * N) : ℝ)) • (𝕊).electric (𝕂).electric) *
            exp ((-Complex.I * (t / (2 * N) : ℝ)) • ∑ v, (𝕊).matterEmb v ((𝕂).mass v)) *
              (List.ofFn fun i ↦ exp ((-Complex.I * (t / (2 * N) : ℝ)) •
                (𝕂).gaugeMatter (fun _ ↦ parity ℂ) Prod.fst cls i)).prod *
          ((List.ofFn fun i ↦ exp ((-Complex.I * (t / (2 * N) : ℝ)) •
              (𝕂).gaugeMatter (fun _ ↦ parity ℂ) Prod.fst cls i)).reverse.prod *
            exp ((-Complex.I * (t / (2 * N) : ℝ)) • ∑ v, (𝕊).matterEmb v ((𝕂).mass v)) *
              exp ((-Complex.I * (t / (2 * N) : ℝ)) • (𝕊).electric (𝕂).electric) *
                exp ((-Complex.I * (t / (2 * N) : ℝ)) •
                  ∑ p, (𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2))) ^ N‖ ≤
      |t| ^ 3 / (12 * N ^ 2) *
        ProductFormula.nestedCommutatorSum (KogutSusskind.splitGroup cls)
          ((𝕂).TermsInteract Prod.fst)
          (fun a b c ↦ (𝕂).TermsInteract Prod.fst a c ∨ (𝕂).TermsInteract Prod.fst b c)
          (KogutSusskind.sharpNestedWeight
            (⨆ p, ‖(𝕂).plaquetteCoupling p • (𝕊).wilsonLoop ((𝕂).plaquette p).2‖)
            (⨆ e, ‖(𝕊).linkEmb e ((𝕂).electric e)‖) ‖m‖ ‖lamGM‖ 1) := by
  have h := KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le_sharpNested (K := 𝕂)
    (grp := Prod.fst) cls (fun v ↦ isJWString_parity c _) (fun v ↦ isCAR c _)
    (star_jwAnnihilation (isSelfAdjointString c hL) (isAdjointMatter c hL))
    (isCoefficientAlgebra_linkDiagonalAlgebra (isLinkDiagonal c hL)) (torusBond c hL lamGM)
    (bondTerm_model c hL elec helec lamE lamB lamGM m)
    (fun _ _ h ↦ eq_of_verts_torusBond_eq c hL lamGM hL2 h)
    (fun l l' l'' ↦ UnitaryBond.inter_nonempty_of_coloring (plaquetteParity hL)
      (fun e ↦ plaquetteParity_src_ne_dst hL e) l l' l'')
    (mass_model c hL elec helec lamE lamB lamGM m)
    ((𝕊).linkEntriesCommute_of_isGroupElementBasis (isGroupElementBasis c hL))
    (isHermitian_magnetic c hL elec helec lamE lamB lamGM m)
    (isHermitian_electric c hL elec helec lamE lamB lamGM m hlamE hm helecH)
    (isHermitian_mass c hL elec helec lamE lamB lamGM m hlamE hm helecH)
    (norm_electric_le_iSup c hL elec helec lamE lamB lamGM m)
    (norm_magnetic_le_iSup c hL elec helec lamE lamB lamGM m)
    (M := ‖m‖) (lam := ‖lamGM‖) (norm_mul_staggeredSign_le hL m) (fun _ ↦ le_rfl) t hN
  rw [Fintype.card_unit, Nat.cast_one] at h
  exact h

end FiniteGroupFermion

end LGT
