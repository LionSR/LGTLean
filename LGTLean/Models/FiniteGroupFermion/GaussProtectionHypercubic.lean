/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicNeighbours
import LGTLean.Models.FiniteGroupFermion.Colour
import LGTLean.Models.FiniteGroupFermion.GaussProtection
import LGTLean.Models.FiniteGroupFermion.Hypercubic

/-!
# The protection of the gauge invariance of a finite group on the hypercubic torus

The results of `LGTLean.Models.FiniteGroupFermion.GaussProtection` on the periodic hypercubic
lattice `(ℤ_L)^d`, for any finite group `G`, abelian or not, with fermions in a unitary
representation of dimension `d_U`, and a perturbation `Σ_j W_j` whose terms belong to sets `T_j` of
at most `r` vertices, at most `b` of them at a vertex. With `2 d` links and at most
`4 d (d - 1)` oriented plaquettes at a vertex, the strength of the Hamiltonian at a vertex is
```
J(κ) = 2 d e^{2 κ} (ε + 2 t d_U) + e^κ μ + 4 d (d - 1) e^{4 κ} |λ_B| d_U + b e^{r κ} δ .
```

* **Penalty** `λ Σ_v (1 - P_v)`: the number of violated Gauss laws changes by at most
  `2 L^d J(0) / λ`, for all times (`penalty_hypercubic`).
* **Linear protection** `λ Σ_v c_v (1 - P_v)`: for every `R ≥ 1` there are integers
  `1 ≤ c_v ≤ 2^{(2 R - 1)^d - 1}`, independent of `L`, for which every `P_v` is conserved up to
  `2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |t| J(κ₀) e^{-κ' (R + 1)})`
  (`exists_linear_protection_hypercubic`). Up to a small error the Gauss laws hold for times
  exponential in `R`, that is, exponential in `(ln c_max)^{1/d}`.

The matter of the general statement is any system of fermions on the configuration matrices;
`exists_linear_protection_hypercubic_colour` is the case of the Hamiltonian
`λ_E Σ_e Π_e + M Σ_v (-1)^v N_v + Σ_□ (λ_B Tr U_□ + h.c.) + Σ_e (λ_GM ψ†_x U_e ψ_y + h.c.)` with
several colours.

Source: Halimeh, Lang, Mildenberger, Jiang and Hauke, arXiv:2007.00668, lines 148–280, for
commuting generators, with a `U(1)` model in one dimension as the example and a remark on `ℤ₂`. The
Hamiltonian is that of arXiv:1607.08121, lines 381–425, and arXiv:1804.02082, lines 150–188.

## Main definitions

* `LGT.FiniteGroupFermion.colourHypercubicModel` — staggered fermions with several colours.

## Main results

* `LGT.FiniteGroupFermion.penalty_hypercubic`.
* `LGT.FiniteGroupFermion.exists_linear_protection_hypercubic`.
* `LGT.FiniteGroupFermion.exists_linear_protection_hypercubic_colour`.
-/

open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open ManyBody ManyBody.Potential PeriodicAverage GaugeSystem Digital

/- The equality of the vertices is decided by their linear order, as in the general statement. -/
attribute [local instance high] LinearOrder.toDecidableEq

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n]
  {L d : ℕ} [NeZero L] [Fact (1 < L)] [LinearOrder (Fin d → ZMod L)]
  [Invertible (Fintype.card G : ℂ)] {J : Type*} [Fintype J] {T : J → Finset (Fin d → ZMod L)}
  {b r : ℕ}

/-- Both orientations of a plaquette have a coupling of size `|λ_B|`. -/
theorem norm_hypercubicCoupling {L d : ℕ} (lamB : ℂ) (p : HypercubicPlaquetteIndex L d) :
    ‖hypercubicCoupling lamB p‖ ≤ ‖lamB‖₊ := by
  rw [hypercubicCoupling]
  split_ifs
  · exact le_rfl
  · exact (norm_star _).le

section General

variable [DecidableEq n] {D : G →* Matrix n n ℂ}
  {AL : (Fin d → ZMod L) × Fin d → Type*} {AM : (Fin d → ZMod L) → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {M : Type*} [Fintype M] [DecidableEq M]
  {S : GaugeSystem (hypercubicTorus L d) D AL AM (Matrix (((Fin d → ZMod L) × Fin d → G) × M)
    (((Fin d → ZMod L) × Fin d → G) × M) ℂ)}
  {τ : ∀ v, AM v} {Q : ∀ e, G → AL e} (hS : IsFermionSystem S τ Q)
  {elec : ∀ e, AL e} {helec : ∀ e, elec e ∈ (S.link e).invariants} {mass : ∀ v, AM v}
  {hmass : ∀ v, mass v ∈ (S.matter v).invariants} {t : (Fin d → ZMod L) × Fin d → ℂ}
  (hel : ∀ e, IsSelfAdjoint (S.linkEmb e (elec e)))
  (hma : ∀ v, IsSelfAdjoint (S.matterEmb v (mass v)))
  {W : J → Matrix (((Fin d → ZMod L) × Fin d → G) × M) (((Fin d → ZMod L) × Fin d → G) × M) ℂ}
  (hW : ∀ j, IsSelfAdjoint (W j)) {ε μ t₀ δ : ℝ≥0} (lamB : ℂ)
  (hb : ∀ x, #{j | x ∈ T j} ≤ b) (hr : ∀ j, #(T j) ≤ r) (hε : ∀ e, ‖S.linkEmb e (elec e)‖ ≤ ε)
  (hμ : ∀ v, ‖S.matterEmb v (mass v)‖ ≤ μ) (ht : ∀ e, ‖t e‖ ≤ t₀) (hδ : ∀ j, ‖W j‖ ≤ δ)

/-- The Hamiltonian on the hypercubic torus. -/
local notation "ℍ" => KogutSusskind.fermionicHamiltonian τ
  (KogutSusskind.linkHopping S elec helec mass hmass hypercubicOrientedPlaquette
    (hypercubicCoupling lamB) t fun e ↦ star (t e))

include hS hel hma hW hb hr hε hμ ht hδ

/-- **The penalty `λ Σ_v (1 - P_v)` on the hypercubic torus**: the number `N = Σ_v (1 - P_v)` of
violated Gauss laws satisfies `‖τ_t(N) - N‖ ≤ 2 L^d J(0) / λ` for all times under
`λ N + H₀ + Σ_j W_j`, with
`J(0) = 2 d (ε + 2 t d_U) + μ + 4 d (d - 1) |λ_B| d_U + b δ`. -/
theorem penalty_hypercubic (hT : ∀ j, (T j).Nonempty) {lam : ℝ} (hl : 0 < lam) (x : ℝ) :
    ‖flow (lam • ∑ v, (1 - S.gaussProjector v) + (ℍ + ∑ j, W j)) x
        (∑ v, (1 - S.gaussProjector v)) - ∑ v, (1 - S.gaussProjector v)‖ ≤
      (L : ℝ) ^ d * (2 * couplingStrength (2 * d) (4 * (d * d - d)) 4 b r (Fintype.card n) ε μ
        ‖lamB‖₊ t₀ δ 0 / lam) := by
  have h1 := hS.penalty (helec := helec) (hmass := hmass) hel hma
    (isOrientationReversal_hypercubic (L := L) (d := d) G lamB)
    (fun q ↦ vertices_hypercubicPlaquette_swap q.1 q.2.val.1 q.2.val.2)
    hypercubic_src_ne_dst hW (g := 2 * d) (p := 4 * (d * d - d)) (s := 4)
    (fun x ↦ card_filter_mem_linkEnds_hypercubic x)
    (fun x ↦ card_filter_mem_vertices_hypercubicPlaquette x)
    (fun q ↦ card_vertices_hypercubicPlaquette_le q.1 q.2.val.1 q.2.val.2)
    hb hr hε hμ (norm_hypercubicCoupling lamB) ht hδ hT hl x
  have h2 : (Fintype.card (Fin d → ZMod L) : ℝ) = (L : ℝ) ^ d := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rfl
  rwa [h2] at h1

/-- **The linear protection of a finite gauge group, abelian or not, on the hypercubic torus**: for
every `R ≥ 1` there are integers `1 ≤ c_v ≤ 2^{(2 R - 1)^d - 1}` such that, for
`ln 2 / 2 ≤ κ' < κ₀` and `λ ≥ κ' (R + 1) λ₁ / ln 2`, under `λ Σ_v c_v (1 - P_v) + H₀ + Σ_j W_j`
`‖τ_t(P_v) - P_v‖ ≤ 2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |t| J(κ₀) e^{-κ' (R + 1)})`
at every vertex and for all times. The constants do not depend on `L`. -/
theorem exists_linear_protection_hypercubic (hτm : ∀ v, Commute (τ v) (mass v))
    (hWT : ∀ j, W j ∈ hS.net.region (T j))
    (hΓT : ∀ j, IsConnectedIn (hypercubicNeighbours L d) (T j)) {R : ℕ} (hR : 1 ≤ R) :
    ∃ c : (Fin d → ZMod L) → ℤ, (∀ v, 1 ≤ c v ∧ c v ≤ 2 ^ ((2 * R - 1) ^ d - 1)) ∧
      ∀ {κ₀ κ' lam : ℝ}, 0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ →
        κ' * (R + 1) / Real.log 2 * energyScale (couplingStrength (2 * d) (4 * (d * d - d)) 4 b r
          (Fintype.card n) ε μ ‖lamB‖₊ t₀ δ κ₀) κ₀ κ' ≤ lam →
        ∀ (v : Fin d → ZMod L) (x : ℝ),
        ‖flow (lam • ∑ u, (c u : ℝ) • (1 - S.gaussProjector u) + (ℍ + ∑ j, W j)) x
            (S.gaussProjector v) - S.gaussProjector v‖ ≤
          2 * (energyScale (couplingStrength (2 * d) (4 * (d * d - d)) 4 b r (Fintype.card n) ε μ
              ‖lamB‖₊ t₀ δ κ₀) κ₀ κ' / lam * Real.exp (κ₀ - κ') +
            10 * |x| * couplingStrength (2 * d) (4 * (d * d - d)) 4 b r (Fintype.card n) ε μ
              ‖lamB‖₊ t₀ δ κ₀ * Real.exp (-(κ' * (R + 1)))) :=
  hS.exists_linear_protection (helec := helec) (hmass := hmass) hel hma hτm
    (isOrientationReversal_hypercubic (L := L) (d := d) G lamB)
    (fun q ↦ vertices_hypercubicPlaquette_swap q.1 q.2.val.1 q.2.val.2)
    hypercubic_src_ne_dst hW (g := 2 * d) (p := 4 * (d * d - d)) (s := 4)
    (fun x ↦ card_filter_mem_linkEnds_hypercubic x)
    (fun x ↦ card_filter_mem_vertices_hypercubicPlaquette x)
    (fun q ↦ card_vertices_hypercubicPlaquette_le q.1 q.2.val.1 q.2.val.2)
    hb hr hε hμ (norm_hypercubicCoupling lamB) ht hδ hWT (hypercubicNeighbours L d)
    (fun e ↦ hypercubicNeighbours_adj_single e.1 e.2)
    (fun q ↦ isConnectedIn_hypercubicPlaquette q.1 q.2.val.1 q.2.val.2) hΓT hR
    (fun x ↦ (card_graphBall_hypercubicNeighbours_le x (R - 1)).trans
      (Nat.pow_le_pow_left (by lia) d))

end General

/-! ### Fermions with several colours -/

section Colour

open FermionFock Colour

variable [LinearOrder n] {D : G →* Matrix n n ℂ} (χ : (Fin d → ZMod L) → G →* ℂˣ) (hL : 2 ∣ L)
  {elec : Module.End ℂ (G →₀ ℂ)} (helec : elec ∈ (GroupElement.gaugeLink D).invariants)
  (lamE lamB lamGM m : ℂ)

omit [Fact (1 < L)] [LinearOrder (Fin d → ZMod L)] [Invertible (Fintype.card G : ℂ)] in
variable (D) in
/-- **The Hamiltonian of a finite gauge group with staggered fermions of several colours on the
hypercubic torus**: the electric term `λ_E Π` on every link, the staggered mass
`M (-1)^{Σ_i x_i} Σ_a ψ†_a ψ_a` on every vertex, the plaquettes in both orientations with couplings
`λ_B` and `λ̄_B`, and the hopping `λ_GM ψ†_x U ψ_{x+μ̂} + h.c.` along every link, for a
representation `D` of `G` and characters `χ_v` for the static charges. Source: arXiv:1607.08121,
lines 381–425. -/
def colourHypercubicModel :
    (GroupElement.matrixSystem (hypercubicTorus L d) fun v ↦ basisMatter D (χ v)).KogutSusskind
      (HypercubicPlaquetteIndex L d) (((Fin d → ZMod L) × Fin d) × Bool) :=
  KogutSusskind.linkHopping _ (fun _ ↦ lamE • elec) (fun _ ↦ Subalgebra.smul_mem _ helec _)
    (fun v ↦ (m * staggeredSign (hypercubicParity hL) v) • numberOp n)
    (fun _ ↦ Subalgebra.smul_mem _ (number_mem_basisMatter_invariants D _) _)
    hypercubicOrientedPlaquette (hypercubicCoupling lamB) (fun _ ↦ lamGM) (fun _ ↦ star lamGM)

/-- **The linear protection for a finite group, abelian or not, with staggered fermions of several
colours on the hypercubic torus.** Let `D` be a unitary representation of dimension `d_U`, `λ_E`
and `M` real, and `Π` Hermitian with `‖λ_E Π‖ ≤ ε`. Let `Σ_j W_j` be a self-adjoint perturbation of
terms of norm at most `δ`, supported on connected sets of at most `r` vertices, at most `b` of them
at a vertex. For every `R ≥ 1` there are integers `1 ≤ c_v ≤ 2^{(2 R - 1)^d - 1}` such that, for
`ln 2 / 2 ≤ κ' < κ₀` and `λ ≥ κ' (R + 1) λ₁ / ln 2`, under `λ Σ_v c_v (1 - P_v) + H₀ + Σ_j W_j`
`‖τ_t(P_v) - P_v‖ ≤ 2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |t| J(κ₀) e^{-κ' (R + 1)})`, with
`J(κ) = 2 d e^{2 κ} (ε + 2 |λ_GM| d_U) + e^κ |M| d_U + 4 d (d - 1) e^{4 κ} |λ_B| d_U + b e^{r κ} δ`
and `λ₁ = 60 π e^{-κ'} J(κ₀) / (κ₀ - κ')`. -/
theorem exists_linear_protection_hypercubic_colour (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hlamE : star lamE = lamE) (hm : star m = m)
    (helecH : ∀ g g' : G, elec (Finsupp.single g' 1) g = star (elec (Finsupp.single g 1) g'))
    {W : J → Matrix (((Fin d → ZMod L) × Fin d → G) × ((Fin d → ZMod L) → Finset n))
      (((Fin d → ZMod L) × Fin d → G) × ((Fin d → ZMod L) → Finset n)) ℂ}
    (hW : ∀ j, IsSelfAdjoint (W j)) {ε δ : ℝ≥0} (hb : ∀ x, #{j | x ∈ T j} ≤ b)
    (hr : ∀ j, #(T j) ≤ r)
    (hε : ∀ e, ‖(GroupElement.matrixSystem (hypercubicTorus L d) fun v ↦
      basisMatter D (χ v)).linkEmb e (lamE • elec)‖ ≤ ε) (hδ : ∀ j, ‖W j‖ ≤ δ)
    (hWT : ∀ j, W j ∈ (isFermionSystem_basisMatter (hypercubicTorus L d) hD χ).net.region (T j))
    (hΓT : ∀ j, IsConnectedIn (hypercubicNeighbours L d) (T j)) {R : ℕ} (hR : 1 ≤ R) :
    ∃ c : (Fin d → ZMod L) → ℤ, (∀ v, 1 ≤ c v ∧ c v ≤ 2 ^ ((2 * R - 1) ^ d - 1)) ∧
      ∀ {κ₀ κ' lam : ℝ}, 0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ →
        κ' * (R + 1) / Real.log 2 * energyScale (couplingStrength (2 * d) (4 * (d * d - d)) 4 b r
          (Fintype.card n) ε (‖m‖₊ * Fintype.card n : ℝ≥0) ‖lamB‖₊ ‖lamGM‖₊ δ κ₀) κ₀ κ' ≤ lam →
        ∀ (v : Fin d → ZMod L) (x : ℝ),
        ‖flow (lam • ∑ u, (c u : ℝ) • (1 - gaussProjector (GroupElement.matrixSystem
              (hypercubicTorus L d) fun v ↦ basisMatter D (χ v)) u) +
            (KogutSusskind.fermionicHamiltonian (fun _ ↦ parityOp n)
              (colourHypercubicModel D χ hL helec lamE lamB lamGM m) + ∑ j, W j)) x
            (gaussProjector (GroupElement.matrixSystem (hypercubicTorus L d)
              fun v ↦ basisMatter D (χ v)) v) -
            gaussProjector (GroupElement.matrixSystem (hypercubicTorus L d)
              fun v ↦ basisMatter D (χ v)) v‖ ≤
          2 * (energyScale (couplingStrength (2 * d) (4 * (d * d - d)) 4 b r (Fintype.card n) ε
              (‖m‖₊ * Fintype.card n : ℝ≥0) ‖lamB‖₊ ‖lamGM‖₊ δ κ₀) κ₀ κ' / lam *
                Real.exp (κ₀ - κ') +
            10 * |x| * couplingStrength (2 * d) (4 * (d * d - d)) 4 b r (Fintype.card n) ε
              (‖m‖₊ * Fintype.card n : ℝ≥0) ‖lamB‖₊ ‖lamGM‖₊ δ κ₀ *
                Real.exp (-(κ' * (R + 1)))) := by
  refine exists_linear_protection_hypercubic (isFermionSystem_basisMatter _ hD χ)
    (fun e ↦ ?_) (fun v ↦ ?_) hW lamB hb hr hε (fun v ↦ ?_) (fun _ ↦ le_rfl) hδ (fun v ↦ ?_)
    hWT hΓT hR
  · rw [IsSelfAdjoint, map_smul, star_smul, hlamE]
    exact congrArg _ (GroupElement.conjTranspose_matrixSystem_linkEmb _ _ e helecH)
  · rw [IsSelfAdjoint, map_smul, star_smul, star_mul_staggeredSign _ hm]
    exact congrArg _ (GroupElement.isHermitian_matrixSystem_matterEmb_diagEnd _ _ v fun o ↦ by
      simp)
  · rw [map_smul, norm_smul, GroupElement.matrixSystem_matterEmb_diagEnd, l2_opNorm_diagonal]
    push_cast
    refine mul_le_mul (norm_mul_staggeredSign_le _ m v) ?_ (norm_nonneg _) (norm_nonneg _)
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun q ↦ ?_
    rw [Complex.norm_natCast]
    exact_mod_cast card_le_univ _
  · exact (commute_number_parity (n := n)).symm.smul_right _

end Colour

end FiniteGroupFermion

end LGT
