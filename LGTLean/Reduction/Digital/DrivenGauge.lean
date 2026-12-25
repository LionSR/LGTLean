/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.DrivenChargeOrder
import LGTLean.Net.ProductFormula.DrivenSymmetry
import LGTLean.Reduction.ChirpedGaussLaw
import LGTLean.Reduction.Digital.UntruncatedLocalOrder
import LGTLean.Rep.SectorDynamics

/-!
# Lattice gauge theory with time-dependent couplings, without a cutoff

Let `H(s) = ∑_i f_i(s) F_i(q_i) + ∑_a β_a(s) T_a` on a finite lattice, with all values of the flux
and any gauge group, where `i` runs over the links and vertices, `F_i` is the electric or mass
energy as a function of the charge `q_i`, and `a` runs over the loops and hopping terms
`T_p = β_p tr W(p) + h.c.` and `T_h = t_h ψ†_x W(h) ψ_y + h.c.`. The coefficients have values in
`[-1, 1]` and change by at most `osc + lip |s - s'|` within a step. In particular the electric
energy may be `g(s)² E²`, with the constants `F_e = max g² E²`. In a step of length `T/N` the
coefficients are replaced by their means, and the step is a product formula of order `p ≥ 1` over
the evolutions of the parts, as in `LGTLean/Net/ProductFormula/DrivenChargeOrder.lean`. A complex
amplitude with a phase that depends on the time is the sum of two terms, with the amplitudes `1`
and `i`; the families of loops and of paths are arbitrary, so that a path may occur twice.

* `LGT.GaugeSystem.IsUnitary.norm_sub_drivenFormula_untruncated_le` bounds the error of `N` steps on
  a state with moments of order `p` of the derivatives `F_i'(q_i)`.
* `LGT.GaugeSystem.IsUnitary.norm_inner_drivenFormula_sub_untruncated_le` bounds the error of the
  expectation value of a local observable, for example a Wilson loop or a meson
  (`LGT.GaugeSystem.IsUnitary.fluxTerms_mem_centralizer`) or a function of the flux of a link
  (`LGT.GaugeSystem.IsUnitary.charge_mem_centralizer`), by a number that does not depend on the size
  of the lattice, with the moments in the light cone of the observable only.
* **The Gauss law is exact in every step.** Every solution of the Schrödinger equation and every
  product formula of any number of steps preserves the space of the states with
  `U(g) x = ρ(g) x` for all gauge transformations `g`, for unitary gauge transformations
  (`LGT.GaugeSystem.IsUnitary.driven_gauge_eq_smul`), and the Hilbert space of every sector of
  static charges, for gauge transformations that multiply the configurations by phases
  (`LGT.GaugeSystem.IsUnitary.driven_mem_sectorL2`). There is no assumption on the coefficients but
  their measurability, none on the length of the steps, and none on the order of the formula.
* `LGT.GaugeSystem.IsUnitary.exists_driven_untruncated`: the evolutions of the parts exist, and the
  Schrödinger equation has exactly one solution for every initial state.

*Hypothesis (paths).* Closed paths and hopping paths use no link twice, and hopping paths
join different vertices, as in `LGTLean/Reduction/Digital/TruncatedSimulation.lean`.

The theorems are not taken from a source.
-/

open Matrix MeasureTheory ManyBody ProductFormula
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace GaugeSystem

namespace IsUnitary

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {S : GaugeSystem Λ D AL AM (Module.End ℂ M)} {τ : ∀ v, AM v}
  [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {P H : Type*} [Fintype P] [Fintype H]
  (h : S.IsUnitary τ b) {qE : E → κ → ℤ}
  (hqE : ∀ c : ℤ, S.IsFluxHeight b fun e k ↦ (qE e k - c).natAbs) {qV : V → κ → ℤ}
  (hqV : ∀ c : ℤ, S.IsSiteHeight τ b fun v k ↦ (qV v k - c).natAbs)
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (hop : H → Σ x y : V, Λ.Path x y) (t : H → ℂ)
  (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hhop : ∀ p, (hop p).2.2.linkList.Nodup)
  (hne : ∀ p, (hop p).1 ≠ (hop p).2.1) {D₀ : E ⊕ V → Module.End ℂ M} {F : E ⊕ V → ℤ → ℝ}
  (hD : ∀ i k, D₀ i (b k) = (F i (Sum.elim qE qV i k) : ℂ) • b k)
  {σ : ℝ} (hσ : ∀ i l, |halfSecondDiff (F i) l| ≤ σ)
  {K : Type*} [DecidableEq K] (grpD : E ⊕ V → K) (grp : P ⊕ H → K)
  {f : E ⊕ V → ℝ → ℝ} {βc : P ⊕ H → ℝ → ℝ}
include h hqE hqV hplaq hhop hne hD hσ

omit [Fintype E] in
private theorem exists_weightedSteps : ∃ (w : E ⊕ V → κ → ℝ) (η : E ⊕ V → ℝ),
    WeightedSteps b (fluxTerms S τ plaq β hop t) (fluxTermBound n β t)
      (fun i k ↦ F i (Sum.elim qE qV i k)) w η
      (fun i ↦ Finset.univ.filter fun a ↦ i ∈ termSites plaq hop a)
      fun a a' ↦ ¬Disjoint (termSites plaq hop a) (termSites plaq hop a') := by
  have hc := h.chargeTerms (hqE 0) hqE hqV plaq β hop t hplaq hhop hne hD
  exact ⟨_, _, (((integerCharges (τ := τ) hqE hqV plaq β hop t hplaq hhop hne F).chargeSteps
    hσ).mono (σ' := fun _ ↦ |σ| + 1) fun _ ↦ by linarith [le_abs_self σ]).weightedSteps hc.nonneg
      hc.bounded hc.symm hc.commute hc.notMem_energy (fun _ ↦ by positivity) le_rfl⟩

/-- **The driven evolutions exist**: every part of the Hamiltonian with averaged couplings generates
a unitary group, and the Schrödinger equation with couplings of absolute value at most one,
measurable for the energies and continuous for the loops and hopping terms, has exactly one solution
for every initial state. -/
theorem exists_driven_untruncated (hfm : ∀ i, AEStronglyMeasurable (f i) volume)
    (hf1 : ∀ i s, |f i s| ≤ 1) (hβc : ∀ a, Continuous (βc a)) (hβ1 : ∀ a s, |βc a s| ≤ 1)
    (τ₀ : ℝ) : (∃ W : ℕ → K → UnitaryFlow ℓ²(κ, ℂ),
        IsMeanFlow b D₀ (fluxTerms S τ plaq β hop t) grpD grp f βc τ₀ W) ∧
      ∀ x : ℓ²(κ, ℂ), ∃! ψ, IsCoefficientSolution b (fun i k ↦ F i (Sum.elim qE qV i k))
        (fluxTerms S τ plaq β hop t) f βc x ψ := by
  obtain ⟨w, η, hw⟩ := h.exists_weightedSteps hqE hqV plaq β hop t hplaq hhop hne hD hσ
  refine ⟨hw.exists_isGeneratedBy_part hD grpD grp (fun n i ↦ stepMean (f i) τ₀ n)
    fun n a ↦ stepMean (βc a) τ₀ n, fun x ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := hw.exists_isDrivenSolution hfm hf1 hβc hβ1 x
  exact ⟨ψ, hψ, fun ψ' hψ' ↦ hw.isDrivenSolution_unique hfm hf1
    (fun a ↦ (hβc a).aestronglyMeasurable) hβ1 hψ' hψ⟩

section GaussLaw

variable {τ₀ : ℝ} (hfm : ∀ i, AEStronglyMeasurable (f i) volume) (hf1 : ∀ i s, |f i s| ≤ 1)
  (hβm : ∀ a, AEStronglyMeasurable (βc a) volume) (hβ1 : ∀ a s, |βc a s| ≤ 1)
  {W : ℕ → K → UnitaryFlow ℓ²(κ, ℂ)}
  (hW : IsMeanFlow b D₀ (fluxTerms S τ plaq β hop t) grpD grp f βc τ₀ W)
  {x : ℓ²(κ, ℂ)} {ψ : ℝ → ℓ²(κ, ℂ)} (hψ : IsCoefficientSolution b
    (fun i k ↦ F i (Sum.elim qE qV i k)) (fluxTerms S τ plaq β hop t) f βc x ψ)
include hfm hf1 hβm hβ1 hW hψ

/-- **Symmetries of the terms are symmetries of the simulation.** Let a bounded operator `A` commute
with the electric and mass energies, the loops and the hopping terms. The exact evolution and the
formula preserve every eigenspace of `A`. -/
theorem driven_eq_smul {A : Module.End ℂ M} {C : ℝ} (hA : IsL2Bounded b A C)
    (hAD : ∀ i, Commute A (D₀ i)) (hAT : ∀ a, Commute A (fluxTerms S τ plaq β hop t a)) {z : ℂ}
    (hx : extendL2 b A x = z • x) (l : List (ℝ × K)) (T : ℝ) (N : ℕ) :
    extendL2 b A (ψ T) = z • ψ T ∧ extendL2 b A (UnitaryFlow.drivenFormula W l τ₀ N x) =
      z • UnitaryFlow.drivenFormula W l τ₀ N x := by
  obtain ⟨w, η, hw⟩ := h.exists_weightedSteps hqE hqV plaq β hop t hplaq hhop hne hD hσ
  exact ⟨hw.extendL2_drivenSolution_eq_smul hD hA hAD hAT hfm hf1 hβm hβ1 hψ hx T,
    hw.extendL2_drivenFormula_eq_smul hD hA hAD hAT grpD grp hW l N hx⟩

/-- **The Gauss law is exact in every step**, for a gauge group that acts by unitary operators: if
the initial state satisfies `U(g) x = ρ(g) x` for every gauge transformation, with `ρ = 1` for the
physical states and a character `ρ` for static charges, the exact state at every time and the state
after every number of steps of the formula satisfy it. -/
theorem driven_gauge_eq_smul (hU : S.IsUnitaryGauge b)
    (hDg : ∀ i g, Commute (S.gauge g : Module.End ℂ M) (D₀ i))
    (hTg : ∀ a g, Commute (S.gauge g : Module.End ℂ M) (fluxTerms S τ plaq β hop t a))
    {ρ : (V → G) → ℂ} (hx : ∀ g, extendL2 b (S.gauge g : Module.End ℂ M) x = ρ g • x)
    (l : List (ℝ × K)) (T : ℝ) (N : ℕ) (g : V → G) :
    extendL2 b (S.gauge g : Module.End ℂ M) (ψ T) = ρ g • ψ T ∧
      extendL2 b (S.gauge g : Module.End ℂ M) (UnitaryFlow.drivenFormula W l τ₀ N x) =
        ρ g • UnitaryFlow.drivenFormula W l τ₀ N x :=
  h.driven_eq_smul hqE hqV plaq β hop t hplaq hhop hne hD hσ grpD grp hfm hf1 hβm hβ1 hW hψ
    (hU.isL2Bounded_gauge g) (fun i ↦ hDg i g) (fun a ↦ hTg a g) (hx g) l T N

/-- **The Gauss law is exact in every step**, for gauge transformations that multiply the
configurations by phases: the exact state at every time and the state after every number of steps of
the formula are in the Hilbert space of the sector of static charges of the initial state. For
`ρ = 1` this is the physical Hilbert space. -/
theorem driven_mem_sectorL2 {φ : (V → G) → κ → ℂ}
    (hφ : ∀ g k, (S.gauge g : Module.End ℂ M) (b k) = φ g k • b k)
    (hTg : ∀ a g, Commute (S.gauge g : Module.End ℂ M) (fluxTerms S τ plaq β hop t a))
    {ρ : (V → G) →* ℂˣ} (hx : x ∈ S.sectorL2 b ρ) (l : List (ℝ × K)) (T : ℝ) (N : ℕ) :
    ψ T ∈ S.sectorL2 b ρ ∧ UnitaryFlow.drivenFormula W l τ₀ N x ∈ S.sectorL2 b ρ := by
  classical
  set p : κ → Prop := fun k ↦ ∀ g, φ g k = ρ g with hp
  have hb : IsL2Bounded b (cutoffEnd b p) 1 := isL2Bounded_of_basis (σ := id)
    (a := fun k ↦ if p k then 1 else 0) (fun k ↦ by rw [cutoffEnd_basis]; split_ifs <;> simp)
    (fun _ _ _ _ h ↦ h) zero_le_one fun k ↦ by split_ifs <;> simp
  have hP : ∀ y : ℓ²(κ, ℂ), extendL2 b (cutoffEnd b p) y = (1 : ℂ) • y ↔ y ∈ S.sectorL2 b ρ :=
    fun y ↦ by
      have h1 : extendL2 b (cutoffEnd b p) = (cutoffSpace p).starProjection :=
        ext_toL2 (b := b) fun x ↦ by rw [extendL2_toL2 hb, toL2_cutoffEnd]
      rw [sectorL2_eq_cutoffSpace hφ, h1, one_smul]
      exact Submodule.starProjection_eq_self_iff
  have hc : ∀ {X : Module.End ℂ M}, (∀ g, Commute (S.gauge g : Module.End ℂ M) X) →
      Commute (cutoffEnd b p) X := fun hX ↦
    commute_cutoffEnd_of_commute_diagonalEnd (φ := φ)
      (fun g ↦ gauge_eq_diagonalEnd hφ g ▸ hX g) fun g ↦ (ρ g : ℂ)
  have key := h.driven_eq_smul hqE hqV plaq β hop t hplaq hhop hne hD hσ grpD grp hfm hf1 hβm hβ1 hW
    hψ hb (fun i ↦ hc fun g ↦ ?_) (fun a ↦ hc (hTg a)) ((hP x).2 hx) l T N
  · exact ⟨(hP _).1 key.1, (hP _).1 key.2⟩
  · exact b.ext fun k ↦ by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hφ, hD, map_smul, map_smul, hφ, hD, smul_comm]

end GaussLaw

variable [Fintype K] (hσ0 : 0 ≤ σ) {χ : ℝ} (hχ0 : 0 ≤ χ)
  (hχ : ∀ i, ∑ a with i ∈ termSites plaq hop a, fluxTermBound n β t a ≤ χ)
  {s : ℕ} (hs : ∀ a, (termSites plaq hop a).card ≤ s) {osc lip T : ℝ} {N : ℕ}
  (hf : SlowCoefficients f (T / N) osc lip N) (hβ : SlowCoefficients βc (T / N) osc lip N)
  (hT : 0 ≤ T) (hN : 0 < N) {W : ℕ → K → UnitaryFlow ℓ²(κ, ℂ)}
  (hW : IsMeanFlow b D₀ (fluxTerms S τ plaq β hop t) grpD grp f βc (T / N) W)
  {x : ℓ²(κ, ℂ)} {ψ : ℝ → ℓ²(κ, ℂ)} (hψ : IsCoefficientSolution b
    (fun i k ↦ F i (Sum.elim qE qV i k)) (fluxTerms S τ plaq β hop t) f βc x ψ)
  {l : List (ℝ × K)} {γ : ℝ} (hγ : 1 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
  (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p)
  {m : ℝ} (hm : 0 ≤ m)
include hσ0 hχ0 hχ hs hf hβ hT hN hW hψ hγ hl hp hS hm

/-- **The error of a product formula for lattice gauge theory with time-dependent couplings, without
a cutoff.** Let `σ` bound half the second differences of the energies `F_i`, let the terms at every
link and vertex have total norm at most `χ`, and let every term act on at most `s` links and
vertices. If the initial state satisfies `‖|F_i'(q_i)|^p x‖ ≤ m^p ‖x‖` for every link and vertex,
then after `N` steps
`‖ψ(T) - 𝒮_{N-1} ⋯ 𝒮_0 x‖ ≤ 2 e 𝓔(A) ∑_a c_a ‖x‖`, where `𝓔` is the
`ManyBody.drivenTrotterError` and
`A = 2 s (2 χ + 3 (m + 4 p (1 + γ χ T) σ))`. -/
theorem norm_sub_drivenFormula_untruncated_le
    (hx : ∀ i, MulNormLE (fun k ↦ |centralDiff (F i) (Sum.elim qE qV i k)| ^ p) (m ^ p * ‖x‖) x) :
    ‖ψ T - UnitaryFlow.drivenFormula W l (T / N) N x‖ ≤
      2 * Real.exp 1 * drivenTrotterError γ p osc lip T N
        (2 * s * (2 * χ + 3 * (m + 4 * p * (1 + γ * χ * T) * σ))) *
          (∑ a, fluxTermBound n β t a) * ‖x‖ := by
  classical
  have hc := h.chargeTerms (hqE 0) hqE hqV plaq β hop t hplaq hhop hne hD
  have hq := integerCharges (τ := τ) hqE hqV plaq β hop t hplaq hhop hne F
  refine ((hq.chargeSteps hσ).norm_sub_drivenFormula_le_of_le hc.nonneg hc.bounded hc.symm
    hc.commute hc.notMem_energy (g := s * χ)
    (fun a ↦ sum_not_disjoint_le plaq hop hc.nonneg hχ hχ0 hs a) hχ0 hχ grpD grp hD hf hβ hT hN hW
    hψ hγ hl hp hS hm (fun _ ↦ le_rfl) hσ0 (fun i _ ↦ hx i) (L := s) fun a ↦ ?_).trans_eq ?_
  · simpa using hs a
  · ring_nf

variable {q : ℕ} (hq : ∀ i, ({a | i ∈ termSites plaq hop a} : Finset (P ⊕ H)).card ≤ q)
  {c₀ : ℝ} (hc0 : 0 ≤ c₀) (hc₀ : ∀ a, fluxTermBound n β t a ≤ c₀)
  {S₀ : Finset (P ⊕ H)} {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
  (hO : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ
    (influenceSet b (fluxTerms S τ plaq β hop t) (fun i k ↦ F i (Sum.elim qE qV i k))
      (fun i ↦ Finset.univ.filter fun a ↦ i ∈ termSites plaq hop a) a))
  {μ : ℝ} (hμ : 0 < μ) {C : ℝ} {d : ℕ}
  (hball : ∀ a ∈ S₀, ∀ R : ℕ,
    ((graphBall (termGraph plaq hop) a R).card : ℝ) ≤ C * (1 + R) ^ d)
  (hosc : 0 ≤ osc) (hlip : 0 ≤ lip)
include hq hc0 hc₀ hO hμ hball hosc hlip

/-- **The error in a local observable of lattice gauge theory with time-dependent couplings, without
a cutoff**, does not depend on the size of the lattice. In the setting of
`LGT.GaugeSystem.IsUnitary.norm_sub_drivenFormula_untruncated_le`, with `k` parts, let the terms at
every link and vertex be at most `q` and let every term have norm at most `c₀`. Let the bounded
observable `O` commute with the terms outside `S₀` and with the energies that they change, let the
balls of radius `r` around the terms of `S₀` have at most `C (1 + r)^d` elements, and let
`‖|F_i'(q_i)|^p x‖ ≤ m^p ‖x‖` for the links and vertices `i` on the terms at distance at most `ℓ`
from `S₀`. With `ρ = 2 e^μ s χ (1 + k γ) T`, `V_μ(u) = C d! (2 + u)^d / (1 - e^{-μ})^{d+1}` and `A`
as before, the expectation values of `O` after `N` steps and in the exact state differ by at most
`2 ‖O‖ c₀ |S₀| ‖x‖²` times
`2 e 𝓔(A) (s q + 1)^p V_μ(ρ/μ) + (1 + γ) T e^{ρ - μ ℓ / 2} V_{μ/2}(0)`. -/
theorem norm_inner_drivenFormula_sub_untruncated_le (ℓ : ℕ)
    (hx : ∀ i, (∃ a, i ∈ termSites plaq hop a ∧ ∃ a₀ ∈ S₀,
        (termGraph plaq hop).edist a₀ a ≤ ℓ) →
      MulNormLE (fun k ↦ |centralDiff (F i) (Sum.elim qE qV i k)| ^ p) (m ^ p * ‖x‖) x) :
    ‖⟪UnitaryFlow.drivenFormula W l (T / N) N x,
        O (UnitaryFlow.drivenFormula W l (T / N) N x)⟫_ℂ - ⟪ψ T, O (ψ T)⟫_ℂ‖ ≤
      2 * ‖O‖ * c₀ * S₀.card * (2 * Real.exp 1 * drivenTrotterError γ p osc lip T N
          (2 * s * (2 * χ + 3 * (m + 4 * p * (1 + γ * χ * T) * σ))) *
          ((s * q + 1) ^ p * coneVolume C μ d
            (2 * (Real.exp μ * (s * χ)) * ((1 + Fintype.card K * γ) * T) / μ)) +
        (1 + γ) * T * (Real.exp (2 * (Real.exp μ * (s * χ)) * ((1 + Fintype.card K * γ) * T) -
          μ * ℓ / 2) * coneVolume C (μ / 2) d 0)) * ‖x‖ ^ 2 := by
  classical
  have hc := h.chargeTerms (hqE 0) hqE hqV plaq β hop t hplaq hhop hne hD
  have hq' := integerCharges (τ := τ) hqE hqV plaq β hop t hplaq hhop hne F
  refine ((hq'.chargeSteps hσ).norm_inner_drivenFormula_sub_le_volume hc.nonneg hc.bounded hc.symm
    hc.commute hc.notMem_energy (g := s * χ)
    (fun a ↦ sum_not_disjoint_le plaq hop hc.nonneg hχ hχ0 hs a) hχ0 hχ grpD grp hD hf hβ hT hN hW
    hψ hγ hl hp hS (Γ := termGraph plaq hop) (fun a a' ha ↦ ?_)
    (card_not_disjoint_termSites_le plaq hop hs hq) (by positivity) hc₀ hc0 (L := s)
    (fun a ↦ by simpa using hs a) hO hμ (hasBallGrowth_of_graphBall hball) hosc hlip hm
    (fun _ ↦ le_rfl) hσ0 ℓ (fun i hi ↦ hx i ?_)).trans_eq ?_
  · by_cases haa : a' = a
    · exact .inl haa
    · exact .inr ⟨fun h1 ↦ haa h1.symm, .inl ha⟩
  · obtain ⟨a, ha, hi⟩ := hi
    exact ⟨a, by simpa using ha, hi⟩
  · push_cast
    ring_nf

/-- **The error in a local observable, for moments on the whole lattice**: if
`‖|F_i'(q_i)|^p x‖ ≤ m^p ‖x‖` for every link and vertex, the term with the distance `ℓ` in
`LGT.GaugeSystem.IsUnitary.norm_inner_drivenFormula_sub_untruncated_le` is absent. -/
theorem norm_inner_drivenFormula_sub_untruncated_le_of_forall
    (hx : ∀ i, MulNormLE (fun k ↦ |centralDiff (F i) (Sum.elim qE qV i k)| ^ p) (m ^ p * ‖x‖) x) :
    ‖⟪UnitaryFlow.drivenFormula W l (T / N) N x,
        O (UnitaryFlow.drivenFormula W l (T / N) N x)⟫_ℂ - ⟪ψ T, O (ψ T)⟫_ℂ‖ ≤
      2 * ‖O‖ * c₀ * S₀.card * (2 * Real.exp 1 * drivenTrotterError γ p osc lip T N
          (2 * s * (2 * χ + 3 * (m + 4 * p * (1 + γ * χ * T) * σ))) *
          ((s * q + 1) ^ p * coneVolume C μ d
            (2 * (Real.exp μ * (s * χ)) * ((1 + Fintype.card K * γ) * T) / μ))) * ‖x‖ ^ 2 := by
  have hlim : Filter.Tendsto (fun ℓ : ℕ ↦ Real.exp (2 * (Real.exp μ * (s * χ)) *
      ((1 + Fintype.card K * γ) * T) - μ * ℓ / 2)) Filter.atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp (Filter.tendsto_atBot_add_const_left _ _
      (Filter.tendsto_neg_atTop_atBot.comp ?_))
    simpa only [mul_div_right_comm] using
      tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hμ)
  refine ge_of_tendsto' (x := Filter.atTop) ?_ fun ℓ : ℕ ↦
    h.norm_inner_drivenFormula_sub_untruncated_le hqE hqV plaq β hop t hplaq hhop hne hD hσ grpD grp
      hσ0 hχ0 hχ hs hf hβ hT hN hW hψ hγ hl hp hS hm hq hc0 hc₀ hO hμ hball hosc hlip ℓ
      fun i _ ↦ hx i
  simpa only [zero_mul, mul_zero, add_zero] using ((((hlim.mul_const _).const_mul _).const_add
    _).const_mul _).mul_const _

end IsUnitary

end GaugeSystem

end LGT

end
