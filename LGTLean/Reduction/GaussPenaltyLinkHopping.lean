/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.Hermitian
import LGTLean.Reduction.GaussPenaltyColouring

/-!
# The strength of a Kogut–Susskind Hamiltonian with hopping along the links

For the Kogut–Susskind Hamiltonian with electric terms `Π_e`, mass terms `M_v`, plaquettes
`β_p Tr U_p` and hopping `t_e ψ†_x U_e ψ_y` along every link and `t'_e ψ†_y U_e† ψ_x` back, together
with further terms `W_j` supported on sets `T_j` of vertices, the strength of the terms at a vertex
is
```
J(κ) = g e^{2 κ} (ε + 2 t u) + e^κ μ + p e^{s κ} β u + b e^{r κ} δ
```
if at most `g` links end at a vertex, at most `p` plaquettes with at most `s` vertices pass
through it and it lies in at most `b` of the sets `T_j`, which have at most `r` vertices, if `ε`,
`μ`, `β`, `t`, `δ` bound `‖Π_e‖`, `‖M_v‖`, `|β_p|`, `|t_e|`, `|t'_e|` and `‖W_j‖`, and if the Wilson
loops and the hops have norm at most `u`. For a finite group with a unitary representation of
dimension `d_U` one has `u = d_U`; for a link variable of one component with norm at most one, as
for a truncated `U(1)`, `u = 1`.

Hamiltonian: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, lines 381–425.

## Main definitions

* `LGT.couplingStrength` — `J(κ)`.
* `LGT.GaugeSystem.KogutSusskind.linkHoppingTermBounds` — the numbers and strengths of the terms.

## Main results

* `LGT.GaugeSystem.KogutSusskind.strength_linkHoppingTermBounds`.
* `LGT.GaugeSystem.KogutSusskind.star_gather_linkHopping` — the potential of the Hamiltonian is
  self-adjoint.
-/

open Finset
open scoped NNReal

noncomputable section

namespace LGT

open ManyBody ManyBody.Potential

/-- **The strength of the Hamiltonian at a vertex**,
`J(κ) = g e^{2 κ} (ε + 2 t u) + e^κ μ + p e^{s κ} β u + b e^{r κ} δ`. -/
def couplingStrength (g p s b r u : ℕ) (ε μ β t δ κ : ℝ) : ℝ :=
  g * (Real.exp (κ * 2) * (ε + 2 * (t * u))) + Real.exp κ * μ +
    p * (Real.exp (κ * s) * (β * u)) + b * (Real.exp (κ * r) * δ)

theorem couplingStrength_nonneg (g p s b r u : ℕ) (ε μ β t δ : ℝ≥0) (κ : ℝ) :
    0 ≤ couplingStrength g p s b r u ε μ β t δ κ := by
  unfold couplingStrength
  positivity

namespace GaugeSystem.KogutSusskind

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  [LinearOrder V] [Fintype V] {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*}
  {AM : V → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra ℂ (AM v)] {𝒜 : Type*} [CStarAlgebra 𝒜] {S : GaugeSystem Λ D AL AM 𝒜}
  {τ : ∀ v, AM v} {elec : ∀ e, AL e} {helec : ∀ e, elec e ∈ (S.link e).invariants}
  {mass : ∀ v, AM v} {hmass : ∀ v, mass v ∈ (S.matter v).invariants} {P : Type*}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t t' : E → ℂ}

/-- The Kogut–Susskind structure of the Hamiltonian. -/
local notation "𝕂" => linkHopping S elec helec mass hmass plaq β t t'

omit [Fintype V] in
/-- The vertices of a hop along a link are the ends of the link. -/
theorem vertices_hop_linkHopping (i : E × Bool) :
    ((𝕂).hop i).2.2.vertices = Λ.linkEnds i.1 := by
  obtain ⟨e, _ | _⟩ := i
  · rfl
  · exact pair_comm _ _

/-- **The potential of the Hamiltonian is self-adjoint** if the exchange of the two directions of
every link and an involution `ρ` of the plaquettes that preserves their vertices send every term
to its adjoint. -/
theorem star_gather_linkHopping [Fintype E] [Fintype P] {ρ : P → P} (hρ : Function.Involutive ρ)
    (hρv : ∀ q, (plaq (ρ q)).2.vertices = (plaq q).2.vertices)
    (hterm : ∀ i, (𝕂).fermionicTerm τ (linkHoppingSwap ρ i) = star ((𝕂).fermionicTerm τ i)) :
    star (gather (𝕂).vertexSupport ((𝕂).fermionicTerm τ)) =
      gather (𝕂).vertexSupport ((𝕂).fermionicTerm τ) :=
  star_gather (linkHoppingSwap_involutive hρ).toPerm
    (by
      rintro (e | v | q | i)
      · rfl
      · rfl
      · exact hρv q
      · change ((𝕂).hop _).2.2.vertices = ((𝕂).hop _).2.2.vertices
        rw [vertices_hop_linkHopping, vertices_hop_linkHopping])
    hterm

variable [Fintype E] [Fintype P] {J : Type*} [Fintype J] {T : J → Finset V} {W : J → 𝒜}
  {g p s b r u : ℕ} {ε μ β₀ t₀ δ : ℝ≥0} (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g)
  (hp : ∀ x, #{q | x ∈ (plaq q).2.vertices} ≤ p) (hsz : ∀ q, #(plaq q).2.vertices ≤ s)
  (hb : ∀ x, #{j | x ∈ T j} ≤ b) (hr : ∀ j, #(T j) ≤ r) (hε : ∀ e, ‖S.linkEmb e (elec e)‖ ≤ ε)
  (hμ : ∀ v, ‖S.matterEmb v (mass v)‖ ≤ μ) (hβ : ∀ q, ‖β q‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ t₀)
  (ht' : ∀ e, ‖t' e‖ ≤ t₀) (hδ : ∀ j, ‖W j‖ ≤ δ) (hu : ∀ q, ‖S.wilsonLoop (plaq q).2‖ ≤ u)
  (huf : ∀ e, ‖S.fermionHopping τ (.forward e (.nil (Λ.dst e)))‖ ≤ u)
  (hub : ∀ e, ‖S.fermionHopping τ (.backward e (.nil (Λ.src e)))‖ ≤ u)

variable (τ elec helec mass hmass plaq β t t' T W) in
include hg hp hsz hb hr hε hμ hβ ht ht' hδ hu huf hub in
/-- **The numbers and the strengths of the terms** of the Hamiltonian, from the degree of the
lattice, the couplings and the norm `u` of the Wilson loops and of the hops. -/
def linkHoppingTermBounds : (𝕂).TermBounds ((𝕂).fermionicTerm τ) T W where
  degree := g
  plaquettes := p
  plaquetteSize := s
  hops := g * 2
  hopSize := 2
  breaking := b
  breakingSize := r
  electricStrength := ε
  massStrength := μ
  magneticStrength := β₀ * u
  hopStrength := t₀ * u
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
    exact mul_le_mul (hβ q) (hu q) (norm_nonneg _) β₀.coe_nonneg
  norm_hop i := by
    obtain ⟨e, _ | _⟩ := i
    · change ‖t e • S.fermionHopping τ _‖ ≤ _
      rw [norm_smul]
      push_cast
      exact mul_le_mul (ht e) (huf e) (norm_nonneg _) t₀.coe_nonneg
    · change ‖t' e • S.fermionHopping τ _‖ ≤ _
      rw [norm_smul]
      push_cast
      exact mul_le_mul (ht' e) (hub e) (norm_nonneg _) t₀.coe_nonneg
  norm_breaking := hδ

theorem strength_linkHoppingTermBounds (κ : ℝ) :
    (linkHoppingTermBounds τ elec helec mass hmass plaq β t t' T W hg hp hsz hb hr hε hμ hβ ht ht'
      hδ hu huf hub).strength κ = couplingStrength g p s b r u ε μ β₀ t₀ δ κ := by
  rw [TermBounds.strength, couplingStrength]
  simp only [linkHoppingTermBounds]
  push_cast
  ring

/-- The number of neighbours of a vertex: `3 g + p (s - 1) + b (r - 1)`. -/
theorem neighbours_linkHoppingTermBounds :
    (linkHoppingTermBounds τ elec helec mass hmass plaq β t t' T W hg hp hsz hb hr hε hμ hβ ht ht'
      hδ hu huf hub).neighbours = g + p * (s - 1) + g * 2 + b * (r - 1) := by
  rw [TermBounds.neighbours]
  simp only [linkHoppingTermBounds]
  lia

end GaugeSystem.KogutSusskind

end LGT
