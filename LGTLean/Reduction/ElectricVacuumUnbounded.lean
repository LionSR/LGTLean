/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.PeriodicGenerator
import LGTLean.Reduction.ContractiveFermionSystem
import LGTLean.Reduction.ElectricVacuum
import LGTLean.Reduction.GaussPenaltyEffective

/-!
# Strong coupling with an unbounded electric energy

Let a gauge system with fermionic matter act on a Hilbert space by bounded operators, and let
`N = Σ_e E_e²` be the electric energy, an unbounded self-adjoint operator with integer spectrum,
given by its unitary group `V_t = e^{-itN}`. The evolution `e^{itN} · e^{-itN}` takes the operators
of a link to operators of this link and fixes those of the matter
(`LGT.GaugeSystem.IsLinkEvolution`). For the Hamiltonian
```
λ N + Σ_v M_v + Σ_p β_p W(p) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)
```
on any finite lattice the effective Hamiltonian on the states without electric flux is explicit to
second order, with an error that is proportional to the number of vertices and does not know the
norm of the electric energy: there is no cutoff of the flux
(`LGT.GaugeSystem.IsElectricVacuum.exists_unitary_effective`). The terms are bounded, so that the
theorem is one on bounded perturbations of an unbounded operator, and it states the domains.

The source of the unitary transformation is arXiv:1509.05386; see
`LGTLean.Net.LocalSchriefferWolff.PeriodicGenerator`.

## Main definitions

* `LGT.GaugeSystem.IsLinkEvolution` — the evolution acts on every link and fixes the matter.

## Main results

* `LGT.GaugeSystem.IsLinkEvolution.commute_conj` — evolved operators of disjoint regions commute.
* `LGT.GaugeSystem.IsElectricVacuum.exists_unitary_effective` — **the effective Hamiltonian**.
* `LGT.GaugeSystem.norm_sub_exchange_mul_le`, `LGT.GaugeSystem.norm_sub_heisenberg_mul_le` — its
  form on the states with one fermion at every vertex.
-/

open Finset Matrix
open scoped NNReal

noncomputable section

namespace LGT

namespace GaugeSystem

open ManyBody ManyBody.Potential PeriodicAverage

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} {Λ : Lattice V E} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- **An evolution of the links**: conjugation by the unitary group takes the operators of every
link to operators of this link, and fixes the operators of the matter. -/
structure IsLinkEvolution (S : GaugeSystem Λ D AL AM (𝓗 →L[ℂ] 𝓗)) (F : UnitaryFlow 𝓗) :
    Prop where
  link : ∀ t e a, ∃ b, F.conj t (S.linkEmb e a) = S.linkEmb e b
  matter : ∀ t v a, F.conj t (S.matterEmb v a) = S.matterEmb v a

namespace IsLinkEvolution

variable {S : GaugeSystem Λ D AL AM (𝓗 →L[ℂ] 𝓗)} {F : UnitaryFlow 𝓗} (hF : S.IsLinkEvolution F)
  [LinearOrder V] [Fintype V] {τ : ∀ v, AM v}
include hF

/-- A product of a string and a matter operator is fixed. -/
theorem conj_dressed (t : ℝ) (v : V) (a : AM v) :
    F.conj t (S.dressed τ v a) = S.dressed τ v a := by
  have h1 : F.conj t (S.jwString τ v) = S.jwString τ v :=
    noncommProd_induction _ _ (fun _ _ _ _ h ↦ S.matter_commute h _ _)
      (fun K ↦ F.conj t K = K) (fun K K' h h' ↦ by rw [UnitaryFlow.conj_mul, h, h'])
      (F.conj_one t)
      fun w _ ↦ hF.matter t w _
  rw [dressed, UnitaryFlow.conj_mul, h1, hF.matter]

/-- The evolution preserves the local algebras over the vertices. -/
theorem conj_mem_vertexNet (hτ : ∀ v, τ v * τ v = 1) (hQ : S.IsGaussLaw τ 0) (t : ℝ)
    {Z : Finset V} {X : 𝓗 →L[ℂ] 𝓗} (hX : X ∈ (S.vertexNet hτ hQ).region Z) :
    F.conj t X ∈ (S.vertexNet hτ hQ).region Z := by
  induction hX using Algebra.adjoin_induction with
  | mem X hX =>
    obtain ⟨v | i, hi, rfl⟩ := hX
    · exact (congrArg (· ∈ (S.vertexNet hτ hQ).region Z) (F.conj_zero t)).mpr
        (Subalgebra.zero_mem _)
    · obtain ⟨e, a⟩ | ⟨v, a⟩ | ⟨p, q⟩ := i
      · obtain ⟨b, hb⟩ := hF.link t e a
        exact (congrArg (· ∈ (S.vertexNet hτ hQ).region Z) hb).mpr
          (localOp_mem_vertexNet hτ hQ (.inl ⟨e, b⟩) hi)
      · exact (congrArg (· ∈ (S.vertexNet hτ hQ).region Z) (hF.matter t v _)).mpr
          (localOp_mem_vertexNet hτ hQ (.inr (.inl ⟨v, a⟩)) hi)
      · refine (congrArg (· ∈ (S.vertexNet hτ hQ).region Z) ?_).mpr
          (localOp_mem_vertexNet hτ hQ (.inr (.inr (p, q))) hi)
        change F.conj t (S.dressed τ p.1 p.2.val * S.dressed τ q.1 q.2.val) =
          S.dressed τ p.1 p.2.val * S.dressed τ q.1 q.2.val
        rw [UnitaryFlow.conj_mul, hF.conj_dressed, hF.conj_dressed]
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, F.conj_smul, F.conj_one]
    exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) c
  | add X Y _ _ hX hY =>
    rw [F.conj_add]
    exact Subalgebra.add_mem _ hX hY
  | mul X Y _ _ hX hY =>
    rw [F.conj_mul]
    exact Subalgebra.mul_mem _ hX hY

/-- **Evolved operators of disjoint regions commute.** -/
theorem commute_conj (hτ : ∀ v, τ v * τ v = 1) (hQ : S.IsGaussLaw τ 0) (t : ℝ)
    {Z Z' : Finset V} (h : Disjoint Z Z') {X Y : 𝓗 →L[ℂ] 𝓗}
    (hX : X ∈ (S.vertexNet hτ hQ).region Z) (hY : Y ∈ (S.vertexNet hτ hQ).region Z') :
    Commute X (F.conj t Y) :=
  (S.vertexNet hτ hQ).commute_of_disjoint h hX (hF.conj_mem_vertexNet hτ hQ t hY)

end IsLinkEvolution

/-- The Gauss law zero. -/
theorem isGaussLaw_zero {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)
    (τ : ∀ v, AM v) : S.IsGaussLaw τ 0 :=
  ⟨fun _ _ ↦ .zero_left _, fun _ _ _ _ _ ↦ .zero_right _, fun _ _ _ _ ↦ .zero_right _,
    fun _ ↦ .zero_right _⟩

variable [CompleteSpace 𝓗] [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E]
  {S : GaugeSystem Λ D AL AM (𝓗 →L[ℂ] 𝓗)} {τ : ∀ v, AM v} {Sh : (E → ℤ) → (𝓗 →L[ℂ] 𝓗) → Prop}
  {u u' : ∀ e, AL e} {P₀ R : 𝓗 →L[ℂ] 𝓗} {F : UnitaryFlow 𝓗} {P : Type*} [Fintype P]
  {mass : ∀ v, AM v} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ}

variable (S) in
/-- **The bounded part of the Hamiltonian**,
`Σ_v M_v + Σ_p β_p W(p) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`. -/
def strongCouplingTerms (mass : ∀ v, AM v) (hmass : ∀ v, mass v ∈ (S.matter v).invariants)
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ) : S.KogutSusskind P (E × Bool) :=
  KogutSusskind.linkHopping S 0 (fun _ ↦ Subalgebra.zero_mem _) mass hmass plaq β t
    fun e ↦ star (t e)

variable {hmass : ∀ v, mass v ∈ (S.matter v).invariants} {ρ : P → P}

/-- **The effective Hamiltonian at strong coupling without a cutoff of the electric flux**, to
second order, on any finite lattice without loops whose plaquettes follow no link twice and have at
least two links. Let `N` be the electric energy, `P` the projection onto the states without flux,
and `H = Σ_v M_v + Σ_p β_p W(p) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`. For `0 ≤ κ' < κ₀`, `m ≥ 1` and
`λ ≥ m λ₁`, `λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')`, with `N_c` components of the fermions and
`J = 2 g e^{2 κ₀} N_c t + e^{κ₀} μ + p e^{l κ₀} N_c β`, there are a unitary `Y` and a bounded `G`
with `(λ N + H) Y* P = Y* G`, where the image of `Y* P` is in the domain of `N`, and
```
‖G - (Σ_v M_v - λ⁻¹ (Σ_e |t_e|² (N_x + N_y - 2 Π_{xy})
    + Σ_{p, p'} (β_p β_{p'} / |p'|) W(p) W(p'))) P‖ ≤ |V| (2^{-m} · 2 J + (5 / 8) m (λ₁ / λ)² J).
```
`Y` commutes with every operator that commutes with the electric energy and with the terms of
`H`. -/
theorem IsElectricVacuum.exists_unitary_effective (hv : S.IsElectricVacuum Sh u u' P₀ R)
    (hS : S.IsContractiveFermionSystem τ) (hc : ∀ v, (S.matter v).IsCAR)
    (hF : S.IsLinkEvolution F) (hper : ∀ x, F (2 * Real.pi) x = x)
    (hP : IsReducedResolventOf F.generator P₀ 0 R) (hPs : IsSelfAdjoint P₀)
    (hρ : S.IsOrientationReversal plaq β ρ) (hMτ : ∀ v, Commute (τ v) (mass v))
    (hMs : ∀ v, IsSelfAdjoint (S.matterEmb v (mass v))) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hcard : ∀ p, #(plaq p).2.links = (plaq p).2.length) (hlen : ∀ p, 2 ≤ (plaq p).2.length)
    {g p l : ℕ} {μ β₀ t₀ : ℝ≥0} (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g)
    (hp : ∀ x, #{q | x ∈ (plaq q).2.vertices} ≤ p) (hsz : ∀ q, #(plaq q).2.vertices ≤ l)
    (hμ : ∀ v, ‖S.matterEmb v (mass v)‖ ≤ μ) (hβ : ∀ q, ‖β q‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ t₀)
    {κ₀ κ' lam J : ℝ} {m : ℕ}
    (hJ : J = couplingStrength g p l 0 0 (Fintype.card n) 0 μ β₀ t₀ 0 κ₀)
    (hl : 0 < lam) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hm : 0 < m)
    (hlam : m * energyScale J κ₀ κ' ≤ lam) :
    ∃ Y ∈ unitary (𝓗 →L[ℂ] 𝓗),
      (∀ A : 𝓗 →L[ℂ] 𝓗, (∀ s, Commute A (F.toCLM s)) →
        (∀ i, Commute A ((S.strongCouplingTerms mass hmass plaq β t).fermionicTerm τ i)) →
          Commute A Y) ∧
      ∃ G : 𝓗 →L[ℂ] 𝓗,
        ‖G - (∑ v, S.matterEmb v (mass v) - lam⁻¹ • S.vacuumExchange τ plaq β t) * P₀‖ ≤
          Fintype.card V * ((1 / 2) ^ m * (2 * J) +
            5 / 8 * m * (energyScale J κ₀ κ' / lam) ^ 2 * J) ∧
        ∀ x, (star Y (P₀ x), star Y (G x)) ∈
          ((((S.strongCouplingTerms mass hmass plaq β t).fermionicHamiltonian τ : 𝓗 →L[ℂ] 𝓗) :
            𝓗 →ₗ[ℂ] 𝓗) +ᵥ ((lam : ℂ) • F.generator)).graph := by
  set K := S.strongCouplingTerms mass hmass plaq β t with hK
  have hτ (v : V) : τ v * τ v = 1 := (hS.isJWString v).mul_self
  have hQ := S.isGaussLaw_zero τ
  have hT := K.vertexSupport_nonempty
  have hmem := K.fermionicTerm_mem_vertexNet hS.isJWString hMτ hQ
  have hs : star (gather K.vertexSupport (K.fermionicTerm τ)) =
      gather K.vertexSupport (K.fermionicTerm τ) :=
    hS.star_gather_linkHopping (fun e ↦ by
      rw [Pi.zero_apply, map_zero]
      exact .zero _) hMs hρ
  let B := hS.termBounds 0 (fun _ ↦ Subalgebra.zero_mem _) mass hmass plaq β t (J := Empty)
    Empty.elim Empty.elim hg hp hsz (b := 0) (r := 0) (ε := 0) (δ := 0) (fun x ↦ by simp)
    (fun j ↦ j.elim) (fun e ↦ by simp) hμ hβ ht fun j ↦ j.elim
  have hBJ : B.strength κ₀ = J := by
    rw [hJ]
    exact_mod_cast hS.strength_termBounds ..
  have hJx (x : V) : ∑ i with x ∈ K.vertexSupport i,
      Real.exp (κ₀ * #(K.vertexSupport i)) * ‖K.fermionicTerm τ i‖ ≤ J := by
    have h1 := B.siteStrength_le (hκ'.trans hκ.le) x
    rw [hBJ, sum_filter, Fintype.sum_sum_type, univ_eq_empty (α := Empty), sum_empty, add_zero,
      ← sum_filter] at h1
    exact h1
  obtain ⟨Y, hY, hYc, G', hG, hgraph⟩ := UnitaryFlow.exists_unitary_effective hper
    (fun i j hij s ↦ hF.commute_conj hτ hQ s hij (hmem i) (hmem j)) hs hT hl hκ' hκ hm
    (hBJ ▸ B.strength_nonneg κ₀) hJx hlam (q := 0) (by rwa [Complex.ofReal_zero]) hPs
  refine ⟨Y, hY, hYc, G', ?_, hgraph⟩
  have h3 := hv.effective_eq (hmass := hmass) (β := β) (t := t) (elec := 0)
    (helec := fun _ ↦ Subalgebra.zero_mem _) hS.isJWString hc hloop hcard hlen
    (fun e ↦ by rw [Pi.zero_apply, map_zero]) lam
  rw [mul_zero, zero_smul, zero_add] at hG
  exact (congrArg (fun A ↦ ‖G' - A‖) h3.symm).trans_le hG

omit [CompleteSpace 𝓗] in
/-- **The exchange of the components on the states with one fermion at every vertex**: the bound of
`LGT.GaugeSystem.IsElectricVacuum.exists_unitary_effective` on an operator `B` with values in the
vacuum states with one fermion at every vertex. -/
theorem norm_sub_exchange_mul_le {T M₀ B : 𝓗 →L[ℂ] 𝓗} {ε lam : ℝ} (hl : lam ≠ 0)
    (hT : ‖T - (M₀ - lam⁻¹ • S.vacuumExchange τ plaq β t) * P₀‖ ≤ ε) (hB : P₀ * B = B)
    (hN : ∀ v, S.fermionNumber τ v * B = B) :
    ‖(T - (M₀ + ∑ e, (2 * ‖t e‖ ^ 2 / lam) • (S.fermionExchange τ (Λ.src e) (Λ.dst e) - 1) -
        lam⁻¹ • ∑ q : P × P with (plaq q.1).2.flow + (plaq q.2).2.flow = 0,
          (β q.1 * β q.2 / (plaq q.2).2.length) •
            (S.wilsonLoop (plaq q.1).2 * S.wilsonLoop (plaq q.2).2))) * B‖ ≤ ε * ‖B‖ := by
  refine Eq.trans_le (congrArg _ ?_) ((norm_mul_le _ B).trans
    (mul_le_mul_of_nonneg_right hT (norm_nonneg B)))
  rw [sub_mul, ← vacuumExchange_mul hl hN, ← sub_mul, sub_mul T, sub_mul T, mul_assoc _ P₀ B, hB]

omit [CompleteSpace 𝓗] in
/-- **The Heisenberg Hamiltonian on the states with one fermion at every vertex**, for fermions with
two components and the electric energy `(g² / 2) Σ_e E_e²`. -/
theorem norm_sub_heisenberg_mul_le {D : G →* Matrix (Fin 2) (Fin 2) ℂ}
    {S : GaugeSystem Λ D AL AM (𝓗 →L[ℂ] 𝓗)} {T M₀ B : 𝓗 →L[ℂ] 𝓗} {ε g : ℝ} (hg : g ≠ 0)
    (hT : ‖T - (M₀ - (g ^ 2 / 2)⁻¹ • S.vacuumExchange τ plaq β t) * P₀‖ ≤ ε) (hB : P₀ * B = B)
    (hN : ∀ v, S.fermionNumber τ v * B = B) :
    ‖(T - (M₀ + ∑ e, (8 * ‖t e‖ ^ 2 / g ^ 2) •
          (spinDot (fun i : V × Fin 2 ↦ S.jwCreation τ i.1 i.2)
            (fun i ↦ S.jwAnnihilation τ i.1 i.2) (Λ.src e) (Λ.dst e) - algebraMap ℂ _ (1 / 4)) -
        (g ^ 2 / 2)⁻¹ • ∑ q : P × P with (plaq q.1).2.flow + (plaq q.2).2.flow = 0,
          (β q.1 * β q.2 / (plaq q.2).2.length) •
            (S.wilsonLoop (plaq q.1).2 * S.wilsonLoop (plaq q.2).2))) * B‖ ≤ ε * ‖B‖ := by
  refine Eq.trans_le (congrArg _ ?_)
    (norm_sub_exchange_mul_le (by positivity : g ^ 2 / 2 ≠ 0) hT hB hN)
  rw [sub_mul, sub_mul _ _ B, sub_mul, add_mul, sub_mul _ _ B, add_mul _ _ B,
    sum_mul (univ : Finset E), sum_mul (univ : Finset E)]
  congr 3
  refine sum_congr rfl fun e _ ↦ ?_
  rw [smul_mul_assoc, smul_mul_assoc]
  exact (smul_flavourExchange_sub_one_mul hN ‖t e‖ g _ _).symm

end GaugeSystem

end LGT
