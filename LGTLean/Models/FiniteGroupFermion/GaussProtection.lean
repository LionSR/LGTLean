/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.Lattice
import LGTLean.Realization.GroupElementUnitary
import LGTLean.Reduction.Digital.TermNorms
import LGTLean.Reduction.GaussPenaltyColouring
import LGTLean.Rep.GaussProjectorNet

/-!
# The protection of the gauge invariance of a finite group, abelian or not

Let `G` be a finite group, not necessarily abelian, and
```
H₀ = Σ_e Π_e + Σ_v M_v + Σ_p β_p Tr U_p + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)
```
the Hamiltonian of its lattice gauge theory on any finite lattice, with links in the group-element
basis and fermions in a unitary representation of dimension `d_U`. The gauge invariance at the
vertex `v` is broken by `1 - P_v`, where `P_v` is the projection on the states that are
invariant at `v`; these operators commute, also for a nonabelian group, and have the values `0`
and `1`. For an arbitrary perturbation `Σ_j W_j` by self-adjoint terms localized in sets `T_j` of
vertices:

* **Penalty.** Under `λ Σ_v (1 - P_v) + H₀ + Σ_j W_j` the number of violated Gauss laws changes
  by at most `2 |V| J(0) / λ` at all times (`IsFermionSystem.penalty`).
* **Linear protection.** Under `λ Σ_v c_v (1 - P_v) + H₀ + Σ_j W_j`, with integer coefficients
  `1 ≤ c_v ≤ 2^{N - 1}` independent of the number of vertices, every `1 - P_v` is conserved up to
  `2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |t| J(κ₀) e^{-κ' (R + 1)})`
  (`IsFermionSystem.exists_linear_protection`), and in terms of the number `N` of colours up to
  `2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |t| J(κ₀) e^{-κ'} N^{-κ' / ln (z + 1)})`
  (`IsFermionSystem.exists_linear_protection_of_degree`), `z` the number of neighbours of a vertex.

Here `λ₁ = 60 π e^{-κ'} J(κ₀) / (κ₀ - κ')`, and the strength of the Hamiltonian at a vertex is
```
J(κ) = g e^{2 κ} (ε + 2 t d_U) + e^κ μ + p e^{s κ} β d_U + b e^{r κ} δ
```
(`couplingStrength`) if at most `g` links end at a vertex, at most `p` plaquettes with at most `s`
vertices pass through it, and it lies in at most `b` of the sets `T_j`, which have at most `r`
vertices, and `ε`, `μ`, `β`, `t`, `δ` bound `‖Π_e‖`, `‖M_v‖`, `|β_p|`, `|t_e|` and `‖W_j‖`.

Source: Halimeh, Lang, Mildenberger, Jiang and Hauke, arXiv:2007.00668, lines 60–254, for the
gauge groups `U(1)` and `ℤ₂` in one dimension. The case of a finite nonabelian group, with
the projections in place of the generators, is not in the source. The Hamiltonian is that of
arXiv:1607.08121, lines 389–425, and arXiv:1804.02082, lines 150–188.

## Main definitions

* `LGT.FiniteGroupFermion.IsFermionSystem` — a finite group with fermions on configuration matrices.
* `LGT.FiniteGroupFermion.IsFermionSystem.net` — the net over the vertices with the Gauss laws
  `1 - P_v` localized at the vertices.
* `LGT.FiniteGroupFermion.couplingStrength` — `J(κ)`.

## Main results

* `LGT.FiniteGroupFermion.IsFermionSystem.penalty`.
* `LGT.FiniteGroupFermion.IsFermionSystem.exists_linear_protection`,
  `LGT.FiniteGroupFermion.IsFermionSystem.exists_linear_protection_of_degree`.
* `LGT.FiniteGroupFermion.isFermionSystem_latticeSystem` — one staggered mode charged under a
  character of `G`, on any lattice.
* `LGT.FiniteGroupFermion.isFermionSystem_basisMatter` — fermions with several colours in any
  unitary representation of `G`, on any lattice.
-/

open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open ManyBody ManyBody.Potential PeriodicAverage GaugeSystem Digital

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n ℂ} {V E : Type*} [Fintype E] [DecidableEq E]
  {Λ : Lattice V E} {AL : E → Type*} {AM : V → Type*} [∀ e, Ring (AL e)]
  [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] {M : Type*} [Fintype M]
  [DecidableEq M] {S : GaugeSystem Λ D AL AM (Matrix ((E → G) × M) ((E → G) × M) ℂ)}

/-- **A finite gauge group with fermionic matter**, written on the matrices of the configurations of
the links and the matter: the links are in the group-element basis, the representation and the
action of the gauge group are unitary, and the matter operators satisfy the canonical
anticommutation relations, with `ψ†` the adjoint of `ψ` and self-adjoint parities `τ_v`. -/
structure IsFermionSystem (S : GaugeSystem Λ D AL AM (Matrix ((E → G) × M) ((E → G) × M) ℂ))
    (τ : ∀ v, AM v) (Q : ∀ e, G → AL e) : Prop where
  isGroupElementBasis : ∀ e, (S.link e).IsGroupElementBasis (Q e)
  isLinkDiagonal : IsLinkDiagonal S Q
  mem_unitaryGroup : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ
  isUnitaryAction : S.IsUnitaryAction
  isJWString : ∀ v, (S.matter v).IsJWString (τ v)
  isCAR : ∀ v, (S.matter v).IsCAR
  isSelfAdjointString : IsSelfAdjointString S τ
  isAdjointMatter : IsAdjointMatter S

/-- **The strength of the Hamiltonian at a vertex**,
`J(κ) = g e^{2 κ} (ε + 2 t d_U) + e^κ μ + p e^{s κ} β d_U + b e^{r κ} δ`. -/
def couplingStrength (g p s b r dU : ℕ) (ε μ β t δ κ : ℝ) : ℝ :=
  g * (Real.exp (κ * 2) * (ε + 2 * (t * dU))) + Real.exp κ * μ +
    p * (Real.exp (κ * s) * (β * dU)) + b * (Real.exp (κ * r) * δ)

theorem couplingStrength_nonneg (g p s b r dU : ℕ) (ε μ β t δ : ℝ≥0) (κ : ℝ) :
    0 ≤ couplingStrength g p s b r dU ε μ β t δ κ := by
  unfold couplingStrength
  positivity

variable [LinearOrder V] [Fintype V] {τ : ∀ v, AM v} {Q : ∀ e, G → AL e}

namespace IsFermionSystem

variable (hS : IsFermionSystem S τ Q) [Invertible (Fintype.card G : ℂ)]
include hS

/-- The Gauss laws `1 - P_v` are localized at the vertices. -/
theorem isGaussLaw : S.IsGaussLaw τ fun v ↦ 1 - S.gaussProjector v :=
  S.isGaussLaw_one_sub_gaussProjector fun v ↦ (hS.isJWString v).mem_invariants

/-- **The net over the vertices** of a finite gauge group with fermions, in which the Gauss law
`1 - P_v` is localized at `v`. -/
abbrev net : LocalNet ℂ V (Matrix ((E → G) × M) ((E → G) × M) ℂ) :=
  S.vertexNet (fun v ↦ (hS.isJWString v).mul_self) hS.isGaussLaw

theorem isSelfAdjoint_gaussLaw (v : V) : IsSelfAdjoint (1 - S.gaussProjector v) :=
  (IsSelfAdjoint.one _).sub (S.isSelfAdjoint_gaussProjector fun g ↦ by
    rw [hS.isUnitaryAction.star_gauge, ← Pi.mulSingle_inv])

omit hS in
theorem isIdempotentElem_gaussLaw (v : V) : IsIdempotentElem (1 - S.gaussProjector v) :=
  (S.isIdempotentElem_gaussProjector v).one_sub

omit hS in
theorem abs_sub_lt_two (v : V) (μ : ℝ) (hμ : μ ∈ spectrum ℝ (1 - S.gaussProjector v)) (ν : ℝ)
    (hν : ν ∈ spectrum ℝ (1 - S.gaussProjector v)) : |μ - ν| < (2 : ℤ) := by
  rcases (isIdempotentElem_gaussLaw v).spectrum_subset ℝ hμ with rfl | rfl <;>
    rcases (isIdempotentElem_gaussLaw v).spectrum_subset ℝ hν with rfl | rfl <;> norm_num

theorem norm_gaussLaw_le (v : V) : ‖1 - S.gaussProjector v‖ ≤ 1 :=
  IsStarProjection.norm_le _ ⟨isIdempotentElem_gaussLaw v, hS.isSelfAdjoint_gaussLaw v⟩

/-- A relative bound on the change of `1 - P_v` is a bound on the change of `P_v`. -/
theorem norm_flow_gaussProjector_sub_le {H : Matrix ((E → G) × M) ((E → G) × M) ℂ} (v : V)
    {x C : ℝ} (hC : 0 ≤ C) (h : ‖flow H x (1 - S.gaussProjector v) - (1 - S.gaussProjector v)‖ ≤
      2 * ‖1 - S.gaussProjector v‖ * C) :
    ‖flow H x (S.gaussProjector v) - S.gaussProjector v‖ ≤ 2 * C := by
  have h1 : flow H x (1 - S.gaussProjector v) - (1 - S.gaussProjector v) =
      -(flow H x (S.gaussProjector v) - S.gaussProjector v) := by
    have h2 := flow_add H (1 - S.gaussProjector v) (S.gaussProjector v) x
    rw [sub_add_cancel, flow_of_commute _ _ _ (Commute.one_left _)] at h2
    rw [eq_sub_of_add_eq h2.symm]
    abel
  rw [h1, norm_neg] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hC)
  linarith [hS.norm_gaussLaw_le v]

end IsFermionSystem

/-! ### The Hamiltonian and its strength -/

variable {elec : ∀ e, AL e} {helec : ∀ e, elec e ∈ (S.link e).invariants} {mass : ∀ v, AM v}
  {hmass : ∀ v, mass v ∈ (S.matter v).invariants} {P : Type*} [Fintype P]
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}

/-- The Kogut–Susskind structure of the Hamiltonian. -/
local notation "𝕂" =>
  KogutSusskind.linkHopping S elec helec mass hmass plaq β t fun e ↦ star (t e)

omit [Fintype P] [Fintype V] in
/-- The vertices of a hop along a link are the ends of the link. -/
theorem vertices_hop_linkHopping (i : E × Bool) :
    ((𝕂).hop i).2.2.vertices = Λ.linkEnds i.1 := by
  obtain ⟨e, _ | _⟩ := i
  · rfl
  · exact pair_comm _ _

section Bounds

variable {J : Type*} [Fintype J] {T : J → Finset V}
  {W : J → Matrix ((E → G) × M) ((E → G) × M) ℂ} (hS : IsFermionSystem S τ Q)
  (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {g p s b r : ℕ}
  {ε μ β₀ t₀ δ : ℝ≥0} (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g)
  (hp : ∀ x, #{q | x ∈ (plaq q).2.vertices} ≤ p) (hsz : ∀ q, #(plaq q).2.vertices ≤ s)
  (hb : ∀ x, #{j | x ∈ T j} ≤ b) (hr : ∀ j, #(T j) ≤ r) (hε : ∀ e, ‖S.linkEmb e (elec e)‖ ≤ ε)
  (hμ : ∀ v, ‖S.matterEmb v (mass v)‖ ≤ μ) (hβ : ∀ q, ‖β q‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ t₀)
  (hδ : ∀ j, ‖W j‖ ≤ δ)

variable (elec helec mass hmass plaq β t T W) in
include hS hloop hg hp hsz hb hr hε hμ hβ ht hδ in
/-- **The numbers and the strengths of the terms** of the Hamiltonian, from the degree of the
lattice and the couplings: a hopping term has two vertices and norm at most `t₀ d_U`, and a
magnetic term norm at most `β₀ d_U`. -/
def termBounds : (𝕂).TermBounds ((𝕂).fermionicTerm τ) T W where
  degree := g
  plaquettes := p
  plaquetteSize := s
  hops := g * 2
  hopSize := 2
  breaking := b
  breakingSize := r
  electricStrength := ε
  massStrength := μ
  magneticStrength := β₀ * Fintype.card n
  hopStrength := t₀ * Fintype.card n
  breakingStrength := δ
  card_links := hg
  card_plaquettes := hp
  card_plaquette := hsz
  card_hops x := by
    have h1 : ({i | x ∈ ((𝕂).hop i).2.2.vertices} : Finset (E × Bool)) =
        ({e | x ∈ Λ.linkEnds e} : Finset E) ×ˢ (univ : Finset Bool) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_product, and_true]
      rw [vertices_hop_linkHopping]
    rw [h1, card_product, card_univ, Fintype.card_bool]
    exact Nat.mul_le_mul_right _ (hg x)
  card_hop i := by
    rw [vertices_hop_linkHopping]
    exact Λ.card_linkEnds_le _
  card_breaking := hb
  card_support := hr
  norm_electric := hε
  norm_mass := hμ
  norm_magnetic q := by
    change ‖β q • S.wilsonLoop (plaq q).2‖ ≤ _
    rw [norm_smul]
    push_cast
    exact mul_le_mul (hβ q) (norm_wilsonLoop_le hS.isGroupElementBasis hS.isLinkDiagonal
      hS.mem_unitaryGroup _) (norm_nonneg _) β₀.coe_nonneg
  norm_hop i := by
    obtain ⟨e, _ | _⟩ := i
    · change ‖t e • S.fermionHopping τ _‖ ≤ _
      rw [norm_smul]
      push_cast
      exact mul_le_mul (ht e) (norm_fermionHopping_forward_le hS.isGroupElementBasis
        hS.isLinkDiagonal hS.mem_unitaryGroup hS.isJWString hS.isCAR hS.isSelfAdjointString
        hS.isAdjointMatter (hloop e)) (norm_nonneg _) t₀.coe_nonneg
    · change ‖star (t e) • S.fermionHopping τ _‖ ≤ _
      rw [norm_smul, norm_star]
      push_cast
      exact mul_le_mul (ht e) (norm_fermionHopping_backward_le hS.isGroupElementBasis
        hS.isLinkDiagonal hS.mem_unitaryGroup hS.isJWString hS.isCAR hS.isSelfAdjointString
        hS.isAdjointMatter (hloop e)) (norm_nonneg _) t₀.coe_nonneg
  norm_breaking := hδ

theorem strength_termBounds (κ : ℝ) :
    (termBounds elec helec mass hmass plaq β t T W hS hloop hg hp hsz hb hr hε hμ hβ ht
      hδ).strength κ = couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ κ := by
  rw [KogutSusskind.TermBounds.strength, couplingStrength]
  simp only [termBounds]
  push_cast
  ring

end Bounds

/-! ### The protection -/

section Protection

variable (hS : IsFermionSystem S τ Q)
  (hel : ∀ e, IsSelfAdjoint (S.linkEmb e (elec e)))
  (hma : ∀ v, IsSelfAdjoint (S.matterEmb v (mass v))) (hτm : ∀ v, Commute (τ v) (mass v))
  {ρ : P → P} (hρ : IsOrientationReversal G plaq β ρ)
  (hρv : ∀ q, (plaq (ρ q)).2.vertices = (plaq q).2.vertices)

omit [Fintype P] in
include hS hel hma hρ in
/-- **Every term of the Hamiltonian is sent to its adjoint** by the exchange of the two directions
of every link and of the two orientations of every plaquette. -/
theorem fermionicTerm_linkHopping_swap (i : E ⊕ V ⊕ P ⊕ (E × Bool)) :
    (𝕂).fermionicTerm τ (KogutSusskind.linkHoppingSwap ρ i) = star ((𝕂).fermionicTerm τ i) :=
  KogutSusskind.fermionicTerm_linkHoppingSwap _ _ _ _ _ _ _ _ _ hel hma hρ.coupling
    (fun q ↦ by
      rw [star_eq_conjTranspose, conjTranspose_wilsonLoop hS.isGroupElementBasis
        hS.isLinkDiagonal hS.mem_unitaryGroup,
        wilsonLoop_eq_diagonal hS.isGroupElementBasis hS.isLinkDiagonal,
        wilsonLoop_eq_diagonal hS.isGroupElementBasis hS.isLinkDiagonal]
      simp only [hρ.holonomy, Lattice.Path.holonomy_reverse])
    (fun _ ↦ rfl)
    (fun e ↦ conjTranspose_fermionHopping_link hS.isGroupElementBasis hS.isLinkDiagonal
      hS.mem_unitaryGroup hS.isSelfAdjointString hS.isAdjointMatter e) i

include hS hel hma hρ hρv in
/-- The potential of the Hamiltonian is self-adjoint. -/
theorem star_gather_linkHopping :
    star (gather (𝕂).vertexSupport ((𝕂).fermionicTerm τ)) =
      gather (𝕂).vertexSupport ((𝕂).fermionicTerm τ) :=
  star_gather (KogutSusskind.linkHoppingSwap_involutive hρ.involutive).toPerm
    (by
      rintro (e | v | q | i)
      · rfl
      · rfl
      · exact hρv q
      · change ((𝕂).hop _).2.2.vertices = ((𝕂).hop _).2.2.vertices
        rw [vertices_hop_linkHopping, vertices_hop_linkHopping])
    fun i ↦ fermionicTerm_linkHopping_swap hS hel hma hρ i

variable [Invertible (Fintype.card G : ℂ)] (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {J : Type*} [Fintype J]
  {T : J → Finset V} {W : J → Matrix ((E → G) × M) ((E → G) × M) ℂ}
  (hW : ∀ j, IsSelfAdjoint (W j)) {g p s b r : ℕ}
  {ε μ β₀ t₀ δ : ℝ≥0} (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g)
  (hp : ∀ x, #{q | x ∈ (plaq q).2.vertices} ≤ p) (hsz : ∀ q, #(plaq q).2.vertices ≤ s)
  (hb : ∀ x, #{j | x ∈ T j} ≤ b) (hr : ∀ j, #(T j) ≤ r) (hε : ∀ e, ‖S.linkEmb e (elec e)‖ ≤ ε)
  (hμ : ∀ v, ‖S.matterEmb v (mass v)‖ ≤ μ) (hβ : ∀ q, ‖β q‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ t₀)
  (hδ : ∀ j, ‖W j‖ ≤ δ)

namespace IsFermionSystem

include hS hel hma hρ hρv hloop hW hg hp hsz hb hr hε hμ hβ ht hδ

/-- **The penalty `λ Σ_v (1 - P_v)` of a finite gauge group, abelian or not**: for every
self-adjoint perturbation `Σ_j W_j` whose terms belong to nonempty sets `T_j` of vertices, the
number `N = Σ_v (1 - P_v)` of violated Gauss laws satisfies
`‖τ_t(N) - N‖ ≤ 2 |V| J(0) / λ` for all times under `λ N + H₀ + Σ_j W_j`, with
`J(0) = g (ε + 2 t d_U) + μ + p β d_U + b δ`. -/
theorem penalty (hT : ∀ j, (T j).Nonempty) {lam : ℝ} (hl : 0 < lam) (x : ℝ) :
    ‖flow (lam • ∑ v, (1 - S.gaussProjector v) + ((𝕂).fermionicHamiltonian τ + ∑ j, W j)) x
        (∑ v, (1 - S.gaussProjector v)) - ∑ v, (1 - S.gaussProjector v)‖ ≤
      Fintype.card V *
        (2 * couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ 0 / lam) := by
  have h1 := KogutSusskind.penalty (termBounds elec helec mass hmass plaq β t T W hS hloop hg hp
    hsz hb hr hε hμ hβ ht hδ) (fun v ↦ (hS.isJWString v).mul_self) hS.isGaussLaw
    hS.isSelfAdjoint_gaussLaw (fun v ↦ (isIdempotentElem_gaussLaw v).hasIntegerSpectrum)
    (star_gather_linkHopping hS hel hma hρ hρv) hW hT hl x
  rw [strength_termBounds] at h1
  simp only [fun v ↦ (isIdempotentElem_gaussLaw (S := S) v).eq] at h1
  exact h1

include hτm

/-- **The linear protection of a finite gauge group, abelian or not, with coefficients that do
not depend on the volume.** Let `Γ` be a graph on the vertices whose balls of radius `R - 1` have
at most `N` vertices and in which the ends of every link are adjacent and the plaquettes and the
sets `T_j` are connected. There are integers `1 ≤ c_v ≤ 2^{N - 1}` such that, for
`ln 2 / 2 ≤ κ' < κ₀` and `λ ≥ κ' (R + 1) λ₁ / ln 2`, `λ₁ = 60 π e^{-κ'} J(κ₀) / (κ₀ - κ')`,
under `λ Σ_v c_v (1 - P_v) + H₀ + Σ_j W_j`
`‖τ_t(P_v) - P_v‖ ≤ 2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |t| J(κ₀) e^{-κ' (R + 1)})`
at every vertex and for all times. -/
theorem exists_linear_protection (hWT : ∀ j, W j ∈ hS.net.region (T j)) (Γ : SimpleGraph V)
    (hΓl : ∀ e, Γ.Adj (Λ.src e) (Λ.dst e)) (hΓp : ∀ q, IsConnectedIn Γ (plaq q).2.vertices)
    (hΓT : ∀ j, IsConnectedIn Γ (T j)) {R N : ℕ} (hR : 1 ≤ R)
    (hN : ∀ x, #(graphBall Γ x (R - 1)) ≤ N) :
    ∃ c : V → ℤ, (∀ v, 1 ≤ c v ∧ c v ≤ 2 ^ (N - 1)) ∧
      ∀ {κ₀ κ' lam : ℝ}, 0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ →
        κ' * (R + 1) / Real.log 2 * energyScale
          (couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ κ₀) κ₀ κ' ≤ lam →
        ∀ (v : V) (x : ℝ),
        ‖flow (lam • ∑ u, (c u : ℝ) • (1 - S.gaussProjector u) +
            ((𝕂).fermionicHamiltonian τ + ∑ j, W j)) x (S.gaussProjector v) -
            S.gaussProjector v‖ ≤
          2 * (energyScale (couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ κ₀) κ₀ κ' /
              lam * Real.exp (κ₀ - κ') +
            10 * |x| * couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ κ₀ *
              Real.exp (-(κ' * (R + 1)))) := by
  obtain ⟨c, hc, h1⟩ := KogutSusskind.exists_linear_protection (termBounds elec helec mass hmass
    plaq β t T W hS hloop hg hp hsz hb hr hε hμ hβ ht hδ) (fun v ↦ (hS.isJWString v).mul_self)
    hS.isGaussLaw hS.isSelfAdjoint_gaussLaw
    (fun v ↦ (isIdempotentElem_gaussLaw v).hasIntegerSpectrum) one_le_two abs_sub_lt_two
    (star_gather_linkHopping hS hel hma hρ hρv) hW
    ((𝕂).fermionicTerm_mem_vertexNet hS.isJWString hτm hS.isGaussLaw) hWT Γ
    (by
      rintro (e | v | q | i)
      · exact isConnectedIn_pair (hΓl e)
      · exact isConnectedIn_singleton Γ v
      · exact hΓp q
      · change IsConnectedIn Γ ((𝕂).hop i).2.2.vertices
        rw [vertices_hop_linkHopping]
        exact isConnectedIn_pair (hΓl i.1)) hΓT hR hN
  refine ⟨c, hc, fun {κ₀ κ' lam} hl hκ' hκ hlam v x ↦ ?_⟩
  simp only [strength_termBounds] at h1
  have hJ : 0 ≤ couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ κ₀ :=
    couplingStrength_nonneg _ _ _ _ _ _ _ _ _ _ _ _
  have hE : 0 ≤ energyScale (couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ κ₀) κ₀ κ' :=
    div_nonneg (by positivity) (by linarith)
  exact norm_flow_gaussProjector_sub_le hS v (by positivity) (h1 hl hκ' hκ hlam v x)

/-- **The protection time of a finite gauge group as a function of the largest coefficient**, on
any lattice: with `z ≥ 1` a bound on the number `g + p (s - 1) + 2 g + b (r - 1)` of neighbours of
a vertex, for every `N ≥ 1` there are integers `1 ≤ c_v ≤ 2^{N - 1}` such that, for
`ln 2 / 2 ≤ κ' < κ₀` and `λ ≥ κ' (2 + ln N / ln (z + 1)) λ₁ / ln 2`,
`‖τ_t(P_v) - P_v‖ ≤ 2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |t| J(κ₀) e^{-κ'} N^{-κ' / ln (z + 1)})`. -/
theorem exists_linear_protection_of_degree (hWT : ∀ j, W j ∈ hS.net.region (T j)) {z N : ℕ}
    (hz : 1 ≤ z) (hB : g + p * (s - 1) + g * 2 + b * (r - 1) ≤ z) (hN : 1 ≤ N) :
    ∃ c : V → ℤ, (∀ v, 1 ≤ c v ∧ c v ≤ 2 ^ (N - 1)) ∧
      ∀ {κ₀ κ' lam : ℝ}, 0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ →
        κ' * (2 + Real.log N / Real.log (z + 1)) / Real.log 2 * energyScale
          (couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ κ₀) κ₀ κ' ≤ lam →
        ∀ (v : V) (x : ℝ),
        ‖flow (lam • ∑ u, (c u : ℝ) • (1 - S.gaussProjector u) +
            ((𝕂).fermionicHamiltonian τ + ∑ j, W j)) x (S.gaussProjector v) -
            S.gaussProjector v‖ ≤
          2 * (energyScale (couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ κ₀) κ₀ κ' /
              lam * Real.exp (κ₀ - κ') +
            10 * |x| * couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ κ₀ *
              (Real.exp (-κ') * (N : ℝ) ^ (-(κ' / Real.log (z + 1))))) := by
  obtain ⟨c, hc, h1⟩ := KogutSusskind.exists_linear_protection_of_degree (termBounds elec helec
    mass hmass plaq β t T W hS hloop hg hp hsz hb hr hε hμ hβ ht hδ)
    (fun v ↦ (hS.isJWString v).mul_self)
    hS.isGaussLaw hS.isSelfAdjoint_gaussLaw
    (fun v ↦ (isIdempotentElem_gaussLaw v).hasIntegerSpectrum) one_le_two abs_sub_lt_two
    (star_gather_linkHopping hS hel hma hρ hρv) hW
    ((𝕂).fermionicTerm_mem_vertexNet hS.isJWString hτm hS.isGaussLaw) hWT hz
    (by simpa [KogutSusskind.TermBounds.neighbours, termBounds] using hB) hN
  refine ⟨c, hc, fun {κ₀ κ' lam} hl hκ' hκ hlam v x ↦ ?_⟩
  simp only [strength_termBounds] at h1
  have hJ : 0 ≤ couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ κ₀ :=
    couplingStrength_nonneg _ _ _ _ _ _ _ _ _ _ _ _
  have hE : 0 ≤ energyScale (couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ κ₀) κ₀ κ' :=
    div_nonneg (by positivity) (by linarith)
  exact norm_flow_gaussProjector_sub_le hS v (by positivity) (h1 hl hκ' hκ hlam v x)

end IsFermionSystem

end Protection

/-! ### The instances -/

section Instances

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : Type*}
  [Group G] [Fintype G] [DecidableEq G] (Λ : Lattice V E)

/-- **One staggered mode charged under a character of a finite group**, in particular of `ℤ_N`, on
any lattice: the model `latticeModel` of arXiv:1804.02082, lines 150–188. -/
theorem isFermionSystem_latticeSystem (c : G →* ℂˣ) (π : V → ZMod 2) :
    IsFermionSystem (latticeSystem c Λ π) (fun _ ↦ HardCoreBoson.parity ℂ) linkProj where
  isGroupElementBasis := isGroupElementBasis c Λ π
  isLinkDiagonal := isLinkDiagonal c Λ π
  mem_unitaryGroup := charRep_mem_unitaryGroup c
  isUnitaryAction := GroupElement.isUnitaryAction_matrixSystem Λ _ fun _ ↦
    HardCoreBoson.hasUnitaryCharge c _
  isJWString _ := HardCoreBoson.isJWString_parity c _
  isCAR _ := HardCoreBoson.isCAR c _
  isSelfAdjointString := isSelfAdjointString c Λ π
  isAdjointMatter := isAdjointMatter c Λ π

/-- **Fermions with several colours in a unitary representation of any finite group**, on any
lattice, with any characters `χ_v` for the static charges of the vertices, such as the staggered
charges `1` and `det D⁻¹` of arXiv:1607.08121, lines 180–205. The group need not be abelian and
the representation need not be irreducible. -/
theorem isFermionSystem_basisMatter {n : Type*} [Fintype n] [LinearOrder n]
    {D : G →* Matrix n n ℂ} (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (χ : V → G →* ℂˣ) :
    IsFermionSystem (GroupElement.matrixSystem Λ fun v ↦ FermionFock.basisMatter D (χ v))
      (fun _ ↦ diagEnd fun s : Finset n ↦ (-1 : ℂ) ^ s.card) linkProj where
  isGroupElementBasis _ := GroupElement.isGroupElementBasis_gaugeLink _
  isLinkDiagonal e g := (GroupElement.matrixSystem_linkEmb_diagEnd _ _ e _).trans
    (by simp only [Pi.single_apply])
  mem_unitaryGroup := hD
  isUnitaryAction := GroupElement.isUnitaryAction_matrixSystem Λ _ fun v ↦
    FermionFock.hasUnitaryCharge hD (χ v)
  isJWString v := FermionFock.isJWString_basisMatter D (χ v)
  isCAR v := FermionFock.isCAR_basisMatter D (χ v)
  isSelfAdjointString v := GroupElement.isHermitian_matrixSystem_matterEmb_diagEnd _ _ v
    fun o ↦ by simp
  isAdjointMatter v a := GroupElement.conjTranspose_matrixSystem_matterEmb _ _ v
    (FermionFock.basisMatter_ψdag_single_apply D (χ v) a)

end Instances

end FiniteGroupFermion

end LGT
