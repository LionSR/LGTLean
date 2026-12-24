/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.VertexNet
import LGTLean.Net.LocalSchriefferWolff.Family
import LGTLean.Reduction.GaussPenaltyConservation
import Mathlib.Basic.NNReal.Basic

/-!
# The protection of the Gauss laws of a lattice gauge theory, in terms of its couplings

Let `H = H₀ + H₁`, where `H₀` is the Kogut–Susskind Hamiltonian of a gauge system on a finite
lattice, with matter, and `H₁ = Σ_j W_j` is an arbitrary perturbation by terms of bounded support
and strength that break the Gauss laws `Q_v`. The theorems of
`LGTLean.Reduction.GaussPenaltyConservation` hold for `H`, with constants determined by the
couplings and by the numbers of terms at one vertex. In the net over the vertices
(`LGT.GaugeSystem.vertexNet`) an electric term has two sites, a mass term one, and a Wilson loop
or a hopping term the vertices of its path. If at every vertex

* at most `g` links end, with electric terms of norm at most `ε`,
* the mass term has norm at most `μ`,
* at most `p` plaquettes pass, with at most `s` vertices each and norms at most `β`,
* at most `q` hopping terms pass, with at most `ℓ` vertices each and norms at most `t`,
* at most `b` of the terms `W_j` act, with at most `r` vertices each and norms at most `δ`,

then `‖H‖_κ ≤ J(κ)`, the strength of the Hamiltonian at a vertex,
```
J(κ) = g e^{2 κ} ε + e^κ μ + p e^{s κ} β + q e^{ℓ κ} t + b e^{r κ} δ
```
(`TermBounds.strength`, `TermBounds.siteStrength_le`), independent of the number of vertices, of
the dimension of the link and matter spaces and of the gauge group. Hence:

* **Penalty** `λ Σ_v Q_v²`: `‖τ_t(Σ_v Q_v²) - Σ_v Q_v²‖ ≤ 2 |V| J(0) / λ` for all times
  (`IsGaussFamily.penalty_of_terms`).
* **Linear protection** `λ Σ_v c_v Q_v` with coefficients that separate the values of `Q_v` on the
  regions with at most `R` vertices: with `λ₁ = 60 π e^{-κ'} J(κ₀) / (κ₀ - κ')`, `λ ≥ n λ₁` and
  `n ln 2 ≤ κ' (R + 1)`,
  `‖τ_t(Q_v) - Q_v‖ ≤ 2 ‖Q_v‖ ((λ₁ / λ) e^{κ₀ - κ'} + 5 |t| 2^{-n} J(κ₀))` at every vertex
  (`IsGaussFamily.linear_protection_of_terms`).

The perturbations `W_j` can contain link operators, even matter operators and hopping without the
link variable, `ψ†_x ψ_y`, also for fermions.

Source: Halimeh, Lang, Mildenberger, Jiang and Hauke, arXiv:2007.00668, lines 60–254, for the
gauge groups `U(1)` and `ℤ₂`. The Kogut–Susskind Hamiltonian is that of
`LGT.GaugeSystem.KogutSusskind`.

## Main definitions

* `LGT.energyScale` — `60 π e^{-κ'} J / (κ₀ - κ')`.
* `LGT.GaugeSystem.KogutSusskind.TermBounds` — the numbers and strengths of the terms.
* `LGT.GaugeSystem.KogutSusskind.TermBounds.strength` — `J(κ)`.

## Main results

* `LGT.IsGaussFamily.penalty_of_terms`, `LGT.IsGaussFamily.linear_protection_of_terms` — for an
  arbitrary family of local terms.
* `LGT.GaugeSystem.IsGaussLaw.isGaussFamily` — Gauss laws with integer spectrum over the vertices
  of a gauge system.
* `LGT.GaugeSystem.KogutSusskind.TermBounds.siteStrength_le`.
* `LGT.GaugeSystem.KogutSusskind.penalty`, `LGT.GaugeSystem.KogutSusskind.linear_protection`.
-/

open Finset NormedSpace
open scoped NNReal

namespace LGT

open ManyBody ManyBody.Potential PeriodicAverage

/-- **The energy scale of the protection** of a Hamiltonian with the strength `J` at a site,
`λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`. -/
noncomputable def energyScale (J κ₀ κ' : ℝ) : ℝ :=
  60 * Real.pi * Real.exp (-κ') * J / (κ₀ - κ')

theorem energyScale_mono {J J' κ₀ κ' : ℝ} (hJ : J ≤ J') (h : κ' < κ₀) :
    energyScale J κ₀ κ' ≤ energyScale J' κ₀ κ' := by
  have h1 := sub_pos.mpr h
  rw [energyScale, energyScale]
  gcongr

namespace IsGaussFamily

variable {V : Type*} {A : Type*} [CStarAlgebra A] [Fintype V] [DecidableEq V] {𝔄 : LocalNet ℂ V A}
  {G : V → A} (hG : IsGaussFamily 𝔄 G) {ι : Type*} [Fintype ι] {T : ι → Finset V} {h : ι → A}
  (hs : star (gather T h) = gather T h)
include hG hs

/-- **The penalty for a Hamiltonian given by local terms**: if the terms at every site have norms
that add up to at most `J`, then `‖τ_t(Σ_v G_v²) - Σ_v G_v²‖ ≤ 2 |V| J / λ` for all `t` and
`λ > 0`. -/
theorem penalty_of_terms (hT : ∀ i, (T i).Nonempty) {J lam : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ x, ∑ i with x ∈ T i, ‖h i‖ ≤ J) (hl : 0 < lam) (t : ℝ) :
    ‖flow (lam • ∑ v, G v * G v + ∑ i, h i) t (∑ v, G v * G v) - ∑ v, G v * G v‖ ≤
      Fintype.card V * (2 * J / lam) := by
  have h1 := hG.penalty_all_times (H := gather T h) hs (gather_empty hT h) hl t
  rw [total_gather] at h1
  refine h1.trans ?_
  have h2 : localNorm 0 (gather T h) ≤ J := localNorm_gather_le hJ0 fun x ↦ by
    simpa using hJ x
  gcongr

/-- **The linear protection for a Hamiltonian given by local terms.** Let `h_i` be localized in
`T_i`, with `Σ_{i : v ∈ T_i} e^{κ₀ |T_i|} ‖h_i‖ ≤ J` at every site, and let the supports belong to
a class `P` of regions that is closed under unions of regions that meet. If the integer
coefficients `c` separate the values of `G_v` on the regions of this class with at most `R` sites
that contain `v`, `n ≥ 1`, `n ln 2 ≤ κ' (R + 1)` and `λ ≥ n λ₁`, `λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`,
then for every `K` in the region `{v}` that commutes with all operators commuting with `G_v`
`‖τ_t(K) - K‖ ≤ 2 ‖K‖ ((λ₁ / λ) e^{κ₀ - κ'} + 5 |t| 2^{-n} J)` for all `t`. -/
theorem linear_protection_of_terms_of_commute (hh : ∀ i, h i ∈ 𝔄.region (T i)) {κ₀ κ' lam J : ℝ}
    {n R : ℕ} (hl : 0 < lam) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hn : 0 < n) (hJ0 : 0 ≤ J)
    (hJ : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ ≤ J)
    (hlam : n * energyScale J κ₀ κ' ≤ lam) (hR : n * Real.log 2 ≤ κ' * (R + 1))
    {P : Finset V → Prop} (hP : ∀ i, P (T i))
    (hPu : ∀ Z₁ Z₂, P Z₁ → P Z₂ → ¬Disjoint Z₁ Z₂ → P (Z₁ ∪ Z₂)) {c : V → ℤ} {v : V}
    (hsep : ∀ Z, P Z → v ∈ Z → #Z ≤ R → Separates G (fun u ↦ (c u : ℝ)) Z v) {K : A}
    (hK : K ∈ 𝔄.region {v}) (hKG : ∀ X, Commute X (G v) → Commute X K) (t : ℝ) :
    ‖flow (lam • ∑ u, (c u : ℝ) • G u + ∑ i, h i) t K - K‖ ≤
      2 * ‖K‖ * (energyScale J κ₀ κ' / lam * Real.exp (κ₀ - κ') + 5 * |t| * (1 / 2) ^ n * J) := by
  have h2 : localNorm κ₀ (gather T h) ≤ J := localNorm_gather_le hJ0 hJ
  have h3 : protectionScale (gather T h) κ₀ κ' ≤ energyScale J κ₀ κ' := energyScale_mono h2 hκ
  have h1 := hG.linear_protection (isLocal_gather hh) hs hl hκ' hκ hn
    ((mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans hlam)
    hR (supportedOn_gather hP h) hPu hsep hK hKG t
  rw [total_gather] at h1
  refine h1.trans ?_
  gcongr

/-- The linear protection for a Hamiltonian given by local terms, for the Gauss law itself. -/
theorem linear_protection_of_terms (hh : ∀ i, h i ∈ 𝔄.region (T i)) {κ₀ κ' lam J : ℝ} {n R : ℕ}
    (hl : 0 < lam) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hn : 0 < n) (hJ0 : 0 ≤ J)
    (hJ : ∀ x, ∑ i with x ∈ T i, Real.exp (κ₀ * #(T i)) * ‖h i‖ ≤ J)
    (hlam : n * energyScale J κ₀ κ' ≤ lam) (hR : n * Real.log 2 ≤ κ' * (R + 1))
    {P : Finset V → Prop} (hP : ∀ i, P (T i))
    (hPu : ∀ Z₁ Z₂, P Z₁ → P Z₂ → ¬Disjoint Z₁ Z₂ → P (Z₁ ∪ Z₂)) {c : V → ℤ} {v : V}
    (hsep : ∀ Z, P Z → v ∈ Z → #Z ≤ R → Separates G (fun u ↦ (c u : ℝ)) Z v) (t : ℝ) :
    ‖flow (lam • ∑ u, (c u : ℝ) • G u + ∑ i, h i) t (G v) - G v‖ ≤
      2 * ‖G v‖ * (energyScale J κ₀ κ' / lam * Real.exp (κ₀ - κ') + 5 * |t| * (1 / 2) ^ n * J) :=
  hG.linear_protection_of_terms_of_commute hs hh hl hκ' hκ hn hJ0 hJ hlam hR hP hPu hsep
    (hG.mem_region v) (fun _ hX ↦ hX) t

end IsGaussFamily

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [CStarAlgebra 𝒜] {S : GaugeSystem Λ D AL AM 𝒜} {τ : ∀ v, AM v} [LinearOrder V]
  [Fintype V]

/-- **The Gauss laws of a gauge system over its vertices**: self-adjoint Gauss laws with integer
spectrum satisfy the hypotheses of the protection theorems in the net over the vertices. -/
theorem IsGaussLaw.isGaussFamily (hτ : ∀ v, τ v * τ v = 1) {Q : V → 𝒜} (hQ : S.IsGaussLaw τ Q)
    (hsa : ∀ v, IsSelfAdjoint (Q v)) (hint : ∀ v, HasIntegerSpectrum (Q v)) :
    IsGaussFamily (S.vertexNet hτ hQ) Q :=
  ⟨hsa, hint, gaussLaw_mem_vertexNet hτ hQ⟩

namespace KogutSusskind

variable {P H : Type*} [Fintype P] [Fintype H] [Fintype E]

/-- **The numbers and the strengths of the terms at a vertex**, for the terms `h` of a
Kogut–Susskind Hamiltonian with couplings `K` and further terms `W_j` with supports `T_j`. -/
structure TermBounds (K : S.KogutSusskind P H) (h : E ⊕ V ⊕ P ⊕ H → 𝒜) {J : Type*} [Fintype J]
    (T : J → Finset V) (W : J → 𝒜) where
  /-- The degree: the number of links that end at a vertex. -/
  degree : ℕ
  /-- The number of plaquettes through a vertex. -/
  plaquettes : ℕ
  /-- The number of vertices of a plaquette. -/
  plaquetteSize : ℕ
  /-- The number of hopping terms at a vertex. -/
  hops : ℕ
  /-- The number of vertices of a hopping term. -/
  hopSize : ℕ
  /-- The number of terms `W_j` at a vertex. -/
  breaking : ℕ
  /-- The number of vertices of a term `W_j`. -/
  breakingSize : ℕ
  /-- The strength of the electric terms. -/
  electricStrength : ℝ≥0
  /-- The strength of the mass terms. -/
  massStrength : ℝ≥0
  /-- The strength of the magnetic terms. -/
  magneticStrength : ℝ≥0
  /-- The strength of the hopping terms. -/
  hopStrength : ℝ≥0
  /-- The strength of the terms `W_j`. -/
  breakingStrength : ℝ≥0
  card_links : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ degree
  card_plaquettes : ∀ x, #{p | x ∈ (K.plaquette p).2.vertices} ≤ plaquettes
  card_plaquette : ∀ p, #(K.plaquette p).2.vertices ≤ plaquetteSize
  card_hops : ∀ x, #{i | x ∈ (K.hop i).2.2.vertices} ≤ hops
  card_hop : ∀ i, #(K.hop i).2.2.vertices ≤ hopSize
  card_breaking : ∀ x, #{j | x ∈ T j} ≤ breaking
  card_support : ∀ j, #(T j) ≤ breakingSize
  norm_electric : ∀ e, ‖h (.inl e)‖ ≤ electricStrength
  norm_mass : ∀ v, ‖h (.inr (.inl v))‖ ≤ massStrength
  norm_magnetic : ∀ p, ‖h (.inr (.inr (.inl p)))‖ ≤ magneticStrength
  norm_hop : ∀ i, ‖h (.inr (.inr (.inr i)))‖ ≤ hopStrength
  norm_breaking : ∀ j, ‖W j‖ ≤ breakingStrength

variable {K : S.KogutSusskind P H} {h : E ⊕ V ⊕ P ⊕ H → 𝒜} {J : Type*} [Fintype J]
  {T : J → Finset V} {W : J → 𝒜} (B : K.TermBounds h T W)

namespace TermBounds

/-- **The strength of the Hamiltonian at a vertex**,
`J(κ) = g e^{2 κ} ε + e^κ μ + p e^{s κ} β + q e^{ℓ κ} t + b e^{r κ} δ`. -/
noncomputable def strength (κ : ℝ) : ℝ :=
  B.degree * (Real.exp (κ * 2) * B.electricStrength) + Real.exp κ * B.massStrength +
    B.plaquettes * (Real.exp (κ * B.plaquetteSize) * B.magneticStrength) +
    B.hops * (Real.exp (κ * B.hopSize) * B.hopStrength) +
    B.breaking * (Real.exp (κ * B.breakingSize) * B.breakingStrength)

omit [Fintype V] in
theorem strength_nonneg (κ : ℝ) : 0 ≤ B.strength κ := by
  rw [strength]
  positivity

/-- **The norm of the Hamiltonian at a vertex is at most `J(κ)`.** -/
theorem siteStrength_le {κ : ℝ} (hκ : 0 ≤ κ) (x : V) :
    ∑ i with x ∈ Sum.elim K.vertexSupport T i,
      Real.exp (κ * #(Sum.elim K.vertexSupport T i)) * ‖Sum.elim h W i‖ ≤ B.strength κ := by
  have h1 : ∑ v with x ∈ ({v} : Finset V), Real.exp (κ * #{v}) * ‖h (.inr (.inl v))‖ ≤
      Real.exp κ * B.massStrength := by
    simp only [mem_singleton, sum_filter, sum_ite_eq, mem_univ, ite_true, card_singleton,
      Nat.cast_one, mul_one]
    gcongr
    exact B.norm_mass x
  have h2 := sum_mem_support_le (T := Λ.linkEnds) (h := fun e ↦ h (.inl e)) hκ
    B.electricStrength.coe_nonneg (B.card_links x) (fun e _ ↦ Λ.card_linkEnds_le e)
    fun e _ ↦ B.norm_electric e
  have h3 := sum_mem_support_le (T := fun p ↦ (K.plaquette p).2.vertices)
    (h := fun p ↦ h (.inr (.inr (.inl p)))) hκ B.magneticStrength.coe_nonneg (B.card_plaquettes x)
    (fun p _ ↦ B.card_plaquette p) fun p _ ↦ B.norm_magnetic p
  have h4 := sum_mem_support_le (T := fun i ↦ (K.hop i).2.2.vertices)
    (h := fun i ↦ h (.inr (.inr (.inr i)))) hκ B.hopStrength.coe_nonneg (B.card_hops x)
    (fun i _ ↦ B.card_hop i) fun i _ ↦ B.norm_hop i
  have h5 := sum_mem_support_le (T := T) (h := W) hκ B.breakingStrength.coe_nonneg
    (B.card_breaking x) (fun j _ ↦ B.card_support j) fun j _ ↦ B.norm_breaking j
  have h6 : ∑ i with x ∈ Sum.elim K.vertexSupport T i,
      Real.exp (κ * #(Sum.elim K.vertexSupport T i)) * ‖Sum.elim h W i‖ =
        ∑ e with x ∈ Λ.linkEnds e, Real.exp (κ * #(Λ.linkEnds e)) * ‖h (.inl e)‖ +
        (∑ v with x ∈ ({v} : Finset V), Real.exp (κ * #{v}) * ‖h (.inr (.inl v))‖ +
          (∑ p with x ∈ (K.plaquette p).2.vertices,
              Real.exp (κ * #(K.plaquette p).2.vertices) * ‖h (.inr (.inr (.inl p)))‖ +
            ∑ i with x ∈ (K.hop i).2.2.vertices,
              Real.exp (κ * #(K.hop i).2.2.vertices) * ‖h (.inr (.inr (.inr i)))‖)) +
        ∑ j with x ∈ T j, Real.exp (κ * #(T j)) * ‖W j‖ := by
    simp only [sum_filter, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, vertexSupport]
    congr!
  rw [h6, strength]
  push_cast at h2
  linarith

end TermBounds

/-- The potential of the Hamiltonian with the gauge-breaking terms is self-adjoint. -/
theorem star_gather_sumElim (hs : star (gather K.vertexSupport h) = gather K.vertexSupport h)
    (hW : ∀ j, IsSelfAdjoint (W j)) :
    star (gather (Sum.elim K.vertexSupport T) (Sum.elim h W)) =
      gather (Sum.elim K.vertexSupport T) (Sum.elim h W) := by
  rw [gather_sumElim, star_add, hs,
    star_gather (Equiv.refl J) (fun _ ↦ rfl) fun j ↦ (hW j).star_eq.symm]

variable (hτ : ∀ v, τ v * τ v = 1) {Q : V → 𝒜} (hQ : S.IsGaussLaw τ Q)
  (hsa : ∀ v, IsSelfAdjoint (Q v)) (hint : ∀ v, HasIntegerSpectrum (Q v))
  (hs : star (gather K.vertexSupport h) = gather K.vertexSupport h) (hW : ∀ j, IsSelfAdjoint (W j))
include hτ hQ hsa hint hs hW

include B in
/-- **The penalty `λ Σ_v Q_v²` bounds the average violation of the Gauss laws at all times** for a
Kogut–Susskind Hamiltonian `H₀ = Σ_i h_i` with arbitrary gauge-breaking terms `W_j`:
`‖τ_t(Σ_v Q_v²) - Σ_v Q_v²‖ ≤ 2 |V| J(0) / λ` with
`J(0) = g ε + μ + p β + q t + b δ`. -/
theorem penalty (hT : ∀ j, (T j).Nonempty) {lam : ℝ} (hl : 0 < lam) (t : ℝ) :
    ‖flow (lam • ∑ v, Q v * Q v + (∑ i, h i + ∑ j, W j)) t (∑ v, Q v * Q v) -
        ∑ v, Q v * Q v‖ ≤ Fintype.card V * (2 * B.strength 0 / lam) := by
  have h1 := (hQ.isGaussFamily hτ hsa hint).penalty_of_terms (star_gather_sumElim (T := T) hs hW)
    (by rintro (i | j); exacts [K.vertexSupport_nonempty i, hT j]) (B.strength_nonneg 0)
    (fun x ↦ by simpa using B.siteStrength_le le_rfl x) hl t
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using h1

/-- **The linear protection `λ Σ_v c_v Q_v` conserves the Gauss law at every vertex for
exponentially long times** for a Kogut–Susskind Hamiltonian `H₀ = Σ_i h_i` with arbitrary
gauge-breaking terms `W_j` localized in sets `T_j` of vertices. With
`λ₁ = 60 π e^{-κ'} J(κ₀) / (κ₀ - κ')`, `λ ≥ n λ₁`, `n ln 2 ≤ κ' (R + 1)` and integer coefficients
that separate the values of `Q_v` on the regions of the class `P` with at most `R` vertices,
`‖τ_t(Q_v) - Q_v‖ ≤ 2 ‖Q_v‖ ((λ₁ / λ) e^{κ₀ - κ'} + 5 |t| 2^{-n} J(κ₀))` for all `t`. -/
theorem linear_protection (hh : ∀ i, h i ∈ (S.vertexNet hτ hQ).region (K.vertexSupport i))
    (hWT : ∀ j, W j ∈ (S.vertexNet hτ hQ).region (T j)) {κ₀ κ' lam : ℝ} {n R : ℕ} (hl : 0 < lam)
    (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hn : 0 < n)
    (hlam : n * energyScale (B.strength κ₀) κ₀ κ' ≤ lam) (hR : n * Real.log 2 ≤ κ' * (R + 1))
    {P' : Finset V → Prop} (hP : ∀ i, P' (K.vertexSupport i)) (hPT : ∀ j, P' (T j))
    (hPu : ∀ Z₁ Z₂, P' Z₁ → P' Z₂ → ¬Disjoint Z₁ Z₂ → P' (Z₁ ∪ Z₂)) {c : V → ℤ} {v : V}
    (hsep : ∀ Z, P' Z → v ∈ Z → #Z ≤ R → Separates Q (fun u ↦ (c u : ℝ)) Z v) (t : ℝ) :
    ‖flow (lam • ∑ u, (c u : ℝ) • Q u + (∑ i, h i + ∑ j, W j)) t (Q v) - Q v‖ ≤
      2 * ‖Q v‖ * (energyScale (B.strength κ₀) κ₀ κ' / lam * Real.exp (κ₀ - κ') +
        5 * |t| * (1 / 2) ^ n * B.strength κ₀) := by
  have h1 := (hQ.isGaussFamily hτ hsa hint).linear_protection_of_terms
    (star_gather_sumElim (T := T) hs hW) (by rintro (i | j); exacts [hh i, hWT j]) hl hκ' hκ hn
    (B.strength_nonneg κ₀) (B.siteStrength_le (hκ'.trans hκ.le)) hlam hR
    (by rintro (i | j); exacts [hP i, hPT j]) hPu hsep t
  simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using h1

end KogutSusskind

end GaugeSystem

end LGT
