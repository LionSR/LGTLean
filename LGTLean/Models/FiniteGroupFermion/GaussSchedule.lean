/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.GaussProtectionHypercubic
import LGTLean.Reduction.GaussScheduleProtection

/-!
# Gauge transformations between the steps, for a finite gauge group, abelian or not

The digital simulation of a finite gauge group with fermions, in the setting of
`LGTLean.Models.FiniteGroupFermion.GaussProtection`, with errors `Σ_j W_j` that break the gauge
invariance, is protected by products of gauge transformations at the vertices, by elements of the
group, between the steps.

* On any lattice, for a colouring in which the vertices of every support `T_j` have different
  colours, one sequence of transformations of the period `|G|^{#colours}` conserves every projection
  `P_v` on the states invariant at `v`, up to an error that is proportional to the length of the
  steps and grows linearly with the time (`IsFermionSystem.exists_protecting_schedule`).
* On the hypercubic torus of even size, for arbitrary errors on the links with their ends, two
  colours are enough, the even and the odd vertices, and the period is `|G|²`, in every dimension
  (`exists_protecting_schedule_hypercubic`): for `N` steps of length `t` of a product formula with
  the total length `γ` of the exponentials of one group of terms,
```
‖𝒞† P_v 𝒞 - P_v‖ ≤ 2 t b δ ((|G|² + 2 γ) + 12 J(0) N t γ (|G|² + 3 γ)) ,
J(0) = 2 d (ε + 2 t₀ d_U) + μ + 4 d (d - 1) |λ_B| d_U + b δ .
```

The matter may be the fermions with several colours in any unitary representation of `G`
(`isFermionSystem_basisMatter`), so the statements contain nonabelian gauge theories. The bound for
one repeated unitary, which is not a gauge transformation, is in
`LGTLean.Models.FiniteGroupFermion.GaussRotation`; there the error stays small for an exponentially
long time.

Source: Tran, Su, Carney and Taylor, arXiv:2006.16248, `main-arxiv.tex`, lines 247–315 and 722–850,
for the scheme. The statements are not in the source.

## Main results

* `LGT.FiniteGroupFermion.IsFermionSystem.exists_protecting_schedule`.
* `LGT.FiniteGroupFermion.exists_protecting_schedule_hypercubic`.
-/

open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open ManyBody ManyBody.Potential ProductFormula GaugeSystem Digital

section Lattice

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n ℂ} {V E : Type*} [Fintype E] [DecidableEq E]
  {Λ : Lattice V E} {AL : E → Type*} {AM : V → Type*} [∀ e, Ring (AL e)]
  [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] {M : Type*} [Fintype M]
  [DecidableEq M] {S : GaugeSystem Λ D AL AM (Matrix ((E → G) × M) ((E → G) × M) ℂ)}
  [LinearOrder V] [Fintype V] {τ : ∀ v, AM v} {Q : ∀ e, G → AL e}
  {elec : ∀ e, AL e} {helec : ∀ e, elec e ∈ (S.link e).invariants} {mass : ∀ v, AM v}
  {hmass : ∀ v, mass v ∈ (S.matter v).invariants} {P : Type*} [Fintype P]
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}
  [Invertible (Fintype.card G : ℂ)]

/-- The Kogut–Susskind structure of the Hamiltonian. -/
local notation "𝕂" =>
  KogutSusskind.linkHopping S elec helec mass hmass plaq β t fun e ↦ star (t e)

/-- **Gauge transformations between the steps protect the gauge invariance of a finite group,
abelian or not, on any lattice.** For a colouring `c` of the vertices there is a sequence `g_n` of
gauge transformations that depend on the colour only, with `g_0 = 1` and the period
`L = |G|^{#colours}`, with the following property. Let the errors `W_j`, of norm at most `δ`, belong
to sets `T_j` of at most `r` vertices with different colours, at most `b` of them at a vertex. Let
`𝒮` be the step, of length `x`, of a product formula over a grouping of the terms into self-adjoint
sums, with weights `Σ_{k_i = k} a_i = 1`, `Σ_{k_i = k} |a_i| ≤ γ`. With
`𝒞 = Θ_{g_N g_{N-1}⁻¹} 𝒮 ⋯ Θ_{g_1 g_0⁻¹} 𝒮`
`‖𝒞† P_v 𝒞 - P_v‖ ≤ 2 x b δ ((L + 2 γ) + 6 r J(0) N x γ (L + 3 γ))` at every vertex. -/
theorem IsFermionSystem.exists_protecting_schedule (hS : IsFermionSystem S τ Q)
    (hτm : ∀ v, Commute (τ v) (mass v)) (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {χ : Type*} [Fintype χ]
    (c : V → χ) {g p s b r : ℕ} {ε μ β₀ t₀ δ : ℝ≥0} (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g)
    (hp : ∀ x, #{q | x ∈ (plaq q).2.vertices} ≤ p) (hsz : ∀ q, #(plaq q).2.vertices ≤ s)
    (hε : ∀ e, ‖S.linkEmb e (elec e)‖ ≤ ε) (hμ : ∀ v, ‖S.matterEmb v (mass v)‖ ≤ μ)
    (hβ : ∀ q, ‖β q‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ t₀) :
    ∃ θ : ℕ → V → G, θ 0 = 1 ∧ (∀ n, θ (n + Fintype.card G ^ Fintype.card χ) = θ n) ∧
      (∀ n u v, c u = c v → θ n u = θ n v) ∧
      ∀ {J κ : Type*} [Fintype J] [DecidableEq κ] {T : J → Finset V}
        {W : J → Matrix ((E → G) × M) ((E → G) × M) ℂ}, (∀ x, #{j | x ∈ T j} ≤ b) →
        (∀ j, #(T j) ≤ r) → (∀ j, ‖W j‖ ≤ δ) → (∀ j, W j ∈ hS.net.region (T j)) →
        (∀ j, Set.InjOn c (T j)) → ∀ (gX : E ⊕ V ⊕ P ⊕ (E × Bool) → κ) (gW : J → κ),
        (∀ k, IsSelfAdjoint (∑ i with gX i = k, (𝕂).fermionicTerm τ i +
          ∑ j with gW j = k, W j)) →
        ∀ {l : List (ℝ × κ)}, (∀ k, (l.map fun x ↦ if x.2 = k then x.1 else 0).sum = 1) →
        ∀ {γ : ℝ}, 0 ≤ γ → (∀ k, weight l k ≤ γ) → ∀ {x : ℝ}, 0 ≤ x →
        ∀ {𝒮 : unitary (Matrix ((E → G) × M) ((E → G) × M) ℂ)},
        (𝒮 : Matrix ((E → G) × M) ((E → G) × M) ℂ) = productFormula (fun k ↦ (-Complex.I) •
          (∑ i with gX i = k, (𝕂).fermionicTerm τ i + ∑ j with gW j = k, W j)) l x →
        ∀ (v : V) (N : ℕ),
        ‖conjIsometry (stepProd (fun n ↦
            hS.isUnitaryAction.gaugeUnitary (θ (n + 1) * (θ n)⁻¹) * 𝒮) N)
            (S.gaussProjector v) - S.gaussProjector v‖ ≤
          2 * x * (b * δ) * (((Fintype.card G ^ Fintype.card χ : ℕ) + 2 * γ) +
            6 * r * couplingStrength g p s b r (Fintype.card n) ε μ β₀ t₀ δ 0 * (N * x) *
              (γ * ((Fintype.card G ^ Fintype.card χ : ℕ) + 3 * γ))) := by
  obtain ⟨θ, h0, hper, hcol, key⟩ := KogutSusskind.exists_protecting_schedule (K := 𝕂)
    hS.isUnitaryAction (fun v ↦ (hS.isJWString v).mul_self) hS.isJWString c
  refine ⟨θ, h0, hper, hcol, ?_⟩
  intro J κ _ _ T W hb hr hδ hWT hinj gX gW hsa l hl γ hγ0 hγ x hx 𝒮 h𝒮 v N
  have h1 := key (termBounds elec helec mass hmass plaq β t T W hS hloop hg hp hsz hb hr hε hμ hβ
    ht hδ) hτm hWT hinj gX gW hsa hl hγ0 hγ hx h𝒮 v N
  rw [strength_termBounds] at h1
  exact h1

end Lattice

section Hypercubic

/- The equality of the vertices is decided by their linear order, as in the general statement. -/
attribute [local instance high] LinearOrder.toDecidableEq

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n]
  {L d : ℕ} [NeZero L] [Fact (1 < L)] [LinearOrder (Fin d → ZMod L)]
  [Invertible (Fintype.card G : ℂ)] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {AL : (Fin d → ZMod L) × Fin d → Type*} {AM : (Fin d → ZMod L) → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {M : Type*} [Fintype M] [DecidableEq M]
  {S : GaugeSystem (hypercubicTorus L d) D AL AM (Matrix (((Fin d → ZMod L) × Fin d → G) × M)
    (((Fin d → ZMod L) × Fin d → G) × M) ℂ)}
  {τ : ∀ v, AM v} {Q : ∀ e, G → AL e} (hS : IsFermionSystem S τ Q)
  {elec : ∀ e, AL e} {helec : ∀ e, elec e ∈ (S.link e).invariants} {mass : ∀ v, AM v}
  {hmass : ∀ v, mass v ∈ (S.matter v).invariants} {t : (Fin d → ZMod L) × Fin d → ℂ}

/-- The Kogut–Susskind structure on the hypercubic torus. -/
local notation "𝕂(" lamB ")" =>
  KogutSusskind.linkHopping S elec helec mass hmass hypercubicOrientedPlaquette
    (hypercubicCoupling lamB) t fun e ↦ star (t e)

/-- **Gauge transformations between the steps on the hypercubic torus of even size `L`: the
period is `|G|²` in every dimension.** The transformations `g_n` have one value on the even and one
on the odd vertices. The errors `W_j` are arbitrary operators of norm at most `δ` on links with
their ends, at most `b` of them at a vertex; the finite group `G` may be nonabelian. For `N` steps
of length `x`
`‖𝒞† P_v 𝒞 - P_v‖ ≤ 2 x b δ ((|G|² + 2 γ) + 12 J(0) N x γ (|G|² + 3 γ))` at every vertex, with
`J(0) = 2 d (ε + 2 t₀ d_U) + μ + 4 d (d - 1) |λ_B| d_U + b δ`, which does not depend on `L`. -/
theorem exists_protecting_schedule_hypercubic (hL : 2 ∣ L) (hτm : ∀ v, Commute (τ v) (mass v))
    {b : ℕ} {ε μ t₀ δ : ℝ≥0} (lamB : ℂ) (hε : ∀ e, ‖S.linkEmb e (elec e)‖ ≤ ε)
    (hμ : ∀ v, ‖S.matterEmb v (mass v)‖ ≤ μ) (ht : ∀ e, ‖t e‖ ≤ t₀) :
    ∃ θ : ℕ → (Fin d → ZMod L) → G, θ 0 = 1 ∧ (∀ n, θ (n + Fintype.card G ^ 2) = θ n) ∧
      (∀ n u v, hypercubicParity hL u = hypercubicParity hL v → θ n u = θ n v) ∧
      ∀ {J κ : Type*} [Fintype J] [DecidableEq κ] {link : J → (Fin d → ZMod L) × Fin d}
        {W : J → Matrix (((Fin d → ZMod L) × Fin d → G) × M)
          (((Fin d → ZMod L) × Fin d → G) × M) ℂ},
        (∀ x, #{j | x ∈ (hypercubicTorus L d).linkEnds (link j)} ≤ b) → (∀ j, ‖W j‖ ≤ δ) →
        (∀ j, W j ∈ hS.net.region ((hypercubicTorus L d).linkEnds (link j))) →
        ∀ (gX : ((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L) ⊕ HypercubicPlaquetteIndex L d ⊕
          (((Fin d → ZMod L) × Fin d) × Bool) → κ) (gW : J → κ),
        (∀ k, IsSelfAdjoint (∑ i with gX i = k, (𝕂(lamB)).fermionicTerm τ i +
          ∑ j with gW j = k, W j)) →
        ∀ {l : List (ℝ × κ)}, (∀ k, (l.map fun x ↦ if x.2 = k then x.1 else 0).sum = 1) →
        ∀ {γ : ℝ}, 0 ≤ γ → (∀ k, weight l k ≤ γ) → ∀ {x : ℝ}, 0 ≤ x →
        ∀ {𝒮 : unitary (Matrix (((Fin d → ZMod L) × Fin d → G) × M)
          (((Fin d → ZMod L) × Fin d → G) × M) ℂ)},
        (𝒮 : Matrix (((Fin d → ZMod L) × Fin d → G) × M)
          (((Fin d → ZMod L) × Fin d → G) × M) ℂ) = productFormula (fun k ↦ (-Complex.I) •
          (∑ i with gX i = k, (𝕂(lamB)).fermionicTerm τ i + ∑ j with gW j = k, W j)) l x →
        ∀ (v : Fin d → ZMod L) (N : ℕ),
        ‖conjIsometry (stepProd (fun n ↦
            hS.isUnitaryAction.gaugeUnitary (θ (n + 1) * (θ n)⁻¹) * 𝒮) N)
            (S.gaussProjector v) - S.gaussProjector v‖ ≤
          2 * x * (b * δ) * (((Fintype.card G ^ 2 : ℕ) + 2 * γ) +
            12 * couplingStrength (2 * d) (4 * (d * d - d)) 4 b 2 (Fintype.card n) ε μ ‖lamB‖₊ t₀ δ
              0 * (N * x) * (γ * ((Fintype.card G ^ 2 : ℕ) + 3 * γ))) := by
  obtain ⟨θ, h0, hper, hcol, key⟩ := hS.exists_protecting_schedule (helec := helec)
    (hmass := hmass) (plaq := hypercubicOrientedPlaquette) (β := hypercubicCoupling lamB) (t := t)
    (b := b) (r := 2) (δ := δ) hτm hypercubic_src_ne_dst (hypercubicParity hL)
    (g := 2 * d) (p := 4 * (d * d - d)) (s := 4)
    (fun x ↦ card_filter_mem_linkEnds_hypercubic x)
    (fun x ↦ card_filter_mem_vertices_hypercubicPlaquette x)
    (fun q ↦ card_vertices_hypercubicPlaquette_le q.1 q.2.val.1 q.2.val.2)
    hε hμ (norm_hypercubicCoupling lamB) ht
  rw [ZMod.card] at hper
  refine ⟨θ, h0, hper, hcol, ?_⟩
  intro J κ _ _ link W hb hδ hWT gX gW hsa l hl γ hγ0 hγ x hx 𝒮 h𝒮 v N
  have hinj : ∀ j, Set.InjOn (hypercubicParity hL)
      ((hypercubicTorus L d).linkEnds (link j) : Set (Fin d → ZMod L)) := fun j ↦ by
    have h2 := hypercubicParity_src_ne_dst hL (link j)
    intro u hu w hw huw
    simp only [Lattice.linkEnds, coe_insert, coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hw
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    exacts [rfl, absurd huw h2, absurd huw.symm h2, rfl]
  have h1 := key (κ := κ) (T := fun j ↦ (hypercubicTorus L d).linkEnds (link j)) (W := W) hb
    (fun j ↦ (hypercubicTorus L d).card_linkEnds_le (link j)) hδ hWT hinj
  have h2 := h1 gX gW hsa hl hγ0 hγ hx h𝒮 v N
  rw [ZMod.card] at h2
  refine h2.trans_eq ?_
  push_cast
  ring

end Hypercubic

end FiniteGroupFermion

end LGT
