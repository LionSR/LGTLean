/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.FluxCutoff
import LGTLean.Reduction.Digital.TruncatedSimulation

/-!
# The total error of a digital simulation of `U(1)` lattice gauge theory

Compact lattice QED with staggered fermions on a finite lattice, with integer flux without bound
and arbitrary electric energies `f_e(l)`, is simulated by `N` steps of a product formula over parts
of the Hamiltonian with the link variables cut off at `|l| ≤ Λ = k + r`. Let

* `|t_e| + 2 ∑_{p ∋ e} |β_p| ≤ χ` for every link and `∑_{e ∋ v} |t_e| ≤ χ` for every vertex,
* every plaquette have at most `s ≥ 3` links,
* `|f_e(l) - f_e(l - 1)| ≤ d` for `|l|, |l - 1| ≤ Λ`, and `|m_v| ≤ d`.

For a state of flux at most `k`, `γ` a bound on `∑_{j : κ_j = κ} |a_j|` and `p` the order of the
formula, the error is at most

`√|E| (χT)^{r+1}/(r+1)! + |E| (χT)^{r+2}/(r+2)! +
  γ^{p+1}/(p+1) T^{p+1}/N^p p! (2 s (χ + d))^p (2 ∑_p |β_p| + ∑_e |t_e|)`

(`LGT.FluxMatter.norm_sub_formula_pow_le`). For the electric energy `(g²/2) l²` one may take
`d ≥ (g²/2)(2Λ - 1)`, linear in the cutoff although the energy is quadratic
(`LGT.FluxMatter.abs_electric_sub_le`). With Suzuki's formulas the error is at most `ε` for
`r + 1 ≥ e² χT`, `r + 1 ≥ log(4|E|/ε)` and the number of steps stated in
`LGT.FluxMatter.norm_sub_suzuki_pow_le_of_le`.

*Source.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`, lines
593–684 (the `U(1)` theory) and 1095–1150 (its simulation, by another algorithm and with asymptotic
constants). The source has no bound of this form for a lattice gauge theory.
-/

open Matrix ManyBody ProductFormula
open scoped TensorProduct lp Nat

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson

/-! ### Charges of a link and of a site -/

/-- The number of particles of a site, as an integer. -/
def occupationCharge (o : Bool) : ℤ := if o then 1 else 0

theorem raisesBy_create (c : ℤ) :
    RaisesBy Finsupp.basisSingleOne (fun o ↦ (occupationCharge o - c).natAbs) 1 (create ℂ) := by
  rintro (_ | _) (_ | _) - <;> simp only [occupationCharge] <;> simp <;> omega

theorem raisesBy_annihilate (c : ℤ) :
    RaisesBy Finsupp.basisSingleOne (fun o ↦ (occupationCharge o - c).natAbs) 1
      (annihilate ℂ) := by
  rintro (_ | _) (_ | _) - <;> simp only [occupationCharge] <;> simp <;> omega

theorem raisesBy_parity (c : ℤ) :
    RaisesBy Finsupp.basisSingleOne (fun o ↦ (occupationCharge o - c).natAbs) 0 (parity ℂ) := by
  rintro (_ | _) (_ | _) h <;> first | exact le_rfl | exact absurd (by simp [parity_single]) h

/-! ### The lattice -/

variable {G : Type*} [Group G] (c : G →* ℂˣ) {V E : Type*} [DecidableEq E] (Λ : Lattice V E)
  (s : V → ℤ)

section Finite

variable [DecidableEq V] [Finite V] [Finite E]

/-- The flux of a link is a charge changed by one only by the link variables of that link. -/
theorem isFluxHeight_charge (a : ℤ) :
    (system (integerPairing c) 1 (integerPairing_one c) Λ s).IsFluxHeight (configBasis ℤ V E)
      fun e q ↦ (q.2 e - a).natAbs :=
  isFluxHeight _ 1 _ Λ s (η := fun l ↦ (l - a).natAbs) (fun l ↦ by omega) fun l ↦ by omega

/-- The number of particles at a vertex is a charge changed by one only by the matter there. -/
theorem isSiteHeight_charge (a : ℤ) :
    (system (integerPairing c) 1 (integerPairing_one c) Λ s).IsSiteHeight (τ (𝕜 := ℂ))
      (configBasis ℤ V E) fun v q ↦ (occupationCharge (q.1 v) - a).natAbs :=
  GaugeSystem.isSiteHeight_tensor Λ
    (fun _ ↦ gaugeLink (integerPairing c) 1 (integerPairing_one c))
    (fun v ↦ HardCoreBoson.matter c (s v)) (fun _ ↦ Finsupp.basisSingleOne)
    (fun _ ↦ Finsupp.basisSingleOne) (f := fun _ o ↦ (occupationCharge o - a).natAbs)
    (fun _ _ ↦ raisesBy_create a) (fun _ _ ↦ raisesBy_annihilate a) fun _ ↦ raisesBy_parity a

end Finite

variable (V E) in
/-- The charges of a configuration: the flux of a link and the number of particles of a vertex. -/
abbrev charge : E ⊕ V → Config ℤ V E → ℤ :=
  Sum.elim (fun e q ↦ q.2 e) fun v q ↦ occupationCharge (q.1 v)

variable (f : E → ℤ → ℝ) (m : V → ℝ)

/-- The energy `f_e(l)` of a link and the energy `m_v n` of a vertex as functions of the charge. -/
def chargeEnergy : E ⊕ V → ℤ → ℝ := Sum.elim f fun v l ↦ m v * l

theorem diagTerms_configBasis [DecidableEq V] [Finite V] [Finite E] (i : E ⊕ V)
    (q : Config ℤ V E) :
    diagTerms (integerPairing c) 1 (integerPairing_one c) Λ s f m i (configBasis ℤ V E q) =
      (chargeEnergy f m i (charge V E i q) : ℂ) • configBasis ℤ V E q := by
  rw [configBasis_apply]
  rcases i with e | v
  · exact fluxOperator_tensorBasis _ _ _ Λ s e _ _ _
  · simp only [diagTerms, Sum.elim_inr, map_smul, LinearMap.smul_apply, number_tensorBasis,
      smul_smul, chargeEnergy, occupationCharge]
    split_ifs <;> simp

variable [LinearOrder V] [Fintype V] [Fintype E] {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ)

/-- **A part of the truncated Hamiltonian**: the electric and mass energies in the group `κ` of
`grpD` and the loop and hopping terms, with their adjoints and with the links truncated at
`|l| ≤ N`, in the group `κ` of `grp`. -/
def truncatedPart (N : ℕ) {K : Type*} [DecidableEq K] (grpD : E ⊕ V → K) (grp : P ⊕ E → K)
    (κ : K) : Module.End ℂ (StateSpace ℂ ℤ V E) :=
  ∑ i with grpD i = κ, diagTerms (integerPairing c) 1 (integerPairing_one c) Λ s f m i +
    ∑ a with grp a = κ, GaugeSystem.fluxTerms
      (cutoffSystem (integerPairing c) 1 (integerPairing_one c) {l : ℤ | l.natAbs ≤ N} Λ s)
      (τ (𝕜 := ℂ)) plaq β Λ.linkPath t a

/-- The parts add up to the Hamiltonian with truncated links. -/
theorem sum_truncatedPart (N : ℕ) {K : Type*} [Fintype K] [DecidableEq K] (grpD : E ⊕ V → K)
    (grp : P ⊕ E → K) :
    ∑ κ, truncatedPart c Λ s f m plaq β t N grpD grp κ =
      hermitianCutoffFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β f
        m t {l : ℤ | l.natAbs ≤ N} := by
  simp only [truncatedPart, Finset.sum_add_distrib, Finset.sum_fiberwise]
  rw [hermitianCutoffFermionicHamiltonian_eq]

variable (hplaq : ∀ p, (plaq p).2.linkList.Nodup)

include hplaq in
/-- **Every part generates exactly one unitary group.** -/
theorem existsUnique_isGeneratedBy_truncatedPart (N : ℕ) {K : Type*} [DecidableEq K]
    (grpD : E ⊕ V → K) (grp : P ⊕ E → K) (κ : K) :
    ∃! U, IsGeneratedBy (configBasis ℤ V E) U
      (truncatedPart c Λ s f m plaq β t N grpD grp κ) :=
  (isCutoffOf _ 1 _ Λ s Int.natAbs N).existsUnique_isGeneratedBy_part (isUnitary _ 1 _ Λ s)
    (isFluxHeight _ 1 _ Λ s natAbs_add_one_le natAbs_sub_one_le) plaq β Λ.linkPath t hplaq
    (fun _ ↦ List.nodup_singleton _) (diagTerms_configBasis c Λ s f m) grpD grp κ

omit [DecidableEq E] in
/-- For the electric energy `(g²/2) l²` the change between neighbouring fluxes at most `N` is at
most `(g²/2)(2N - 1)`. -/
theorem abs_electric_sub_le (g2 : ℝ) {N : ℕ} {l : ℤ} (hl : l.natAbs ≤ N)
    (hl' : (l - 1).natAbs ≤ N) :
    |g2 / 2 * (l : ℝ) ^ 2 - g2 / 2 * ((l - 1 : ℤ) : ℝ) ^ 2| ≤ |g2| / 2 * (2 * N - 1) := by
  have h1 : |2 * l - 1| ≤ 2 * N - 1 := by rw [abs_le]; omega
  have h2 : |2 * (l : ℝ) - 1| ≤ 2 * N - 1 := by exact_mod_cast h1
  rw [show g2 / 2 * (l : ℝ) ^ 2 - g2 / 2 * ((l - 1 : ℤ) : ℝ) ^ 2 = g2 / 2 * (2 * l - 1) by
    push_cast; ring, abs_mul, abs_div, abs_two]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

omit [DecidableEq E] [LinearOrder V] [Fintype V] [Fintype E] in
theorem abs_chargeEnergy_sub_le {N : ℕ} {d : ℝ}
    (hdE : ∀ e (l : ℤ), l.natAbs ≤ N → (l - 1).natAbs ≤ N → |f e l - f e (l - 1)| ≤ d)
    (hdV : ∀ v, |m v| ≤ d) (i : E ⊕ V) (q q' : Config ℤ V E) (hq : ∀ e, (q.2 e).natAbs ≤ N)
    (hq' : ∀ e, (q'.2 e).natAbs ≤ N) (h : charge V E i q = charge V E i q' + 1) :
    |chargeEnergy f m i (charge V E i q) - chargeEnergy f m i (charge V E i q')| ≤ d := by
  rcases i with e | v
  · have h1 : q'.2 e = q.2 e - 1 := by simp only [Sum.elim_inl] at h; omega
    simp only [chargeEnergy, Sum.elim_inl, h1]
    exact hdE e _ (hq e) (h1 ▸ hq' e)
  · simp only [Sum.elim_inr] at h ⊢
    simp only [chargeEnergy, Sum.elim_inr, h]
    refine le_trans (le_of_eq ?_) (hdV v)
    push_cast
    congr 1; ring

omit [DecidableEq E] [LinearOrder V] [Fintype V] [Fintype E] in
/-- The electric and mass energies are bounded in the cutoff theory. -/
theorem exists_chargeEnergy_le (N : ℕ) (i : E ⊕ V) :
    ∃ B, ∀ q : Config ℤ V E, (∀ e, (q.2 e).natAbs ≤ N) →
      |chargeEnergy f m i (charge V E i q)| ≤ B := by
  rcases i with e | v
  · refine ⟨∑ l ∈ Finset.Icc (-N : ℤ) N, |f e l|, fun q hq ↦ ?_⟩
    exact Finset.single_le_sum (f := fun l ↦ |f e l|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_Icc.2 (by have := hq e; simp only [Sum.elim_inl]; omega))
  · refine ⟨|m v|, fun q _ ↦ ?_⟩
    simp only [chargeEnergy, Sum.elim_inr, abs_mul, occupationCharge]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    split_ifs <;> simp

/-! ### The errors -/

section Error

variable (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {χ : ℝ} (hχ0 : 0 ≤ χ)
  (hχE : ∀ e, ‖t e‖ + 2 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ ≤ χ)
  (hχV : ∀ v, ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ χ) {n : ℕ} (hn : 3 ≤ n)
  (hlen : ∀ p, (plaq p).2.links.card ≤ n) {k r : ℕ} {d : ℝ} (hd0 : 0 ≤ d)
  (hdE : ∀ e (l : ℤ), l.natAbs ≤ k + r → (l - 1).natAbs ≤ k + r → |f e l - f e (l - 1)| ≤ d)
  (hdV : ∀ v, |m v| ≤ d) {K : Type*} [Fintype K] [DecidableEq K] (grpD : E ⊕ V → K)
  (grp : P ⊕ E → K) {W : K → UnitaryFlow ℓ²(Config ℤ V E, ℂ)}
  (hW : ∀ κ, IsGeneratedBy (configBasis ℤ V E) (W κ)
    (truncatedPart c Λ s f m plaq β t (k + r) grpD grp κ))
  {U : UnitaryFlow ℓ²(Config ℤ V E, ℂ)}
  (hU : IsGeneratedBy (configBasis ℤ V E) U
    (hermitianFermionicHamiltonian (integerPairing c) 1 (integerPairing_one c) Λ s plaq β f m t))
  {x : ℓ²(Config ℤ V E, ℂ)} (hx : ∀ e, x ∈ cutoffSpace fun q ↦ (q.2 e).natAbs ≤ k)

include hplaq hloop hχ0 hχE hχV hn hlen hd0 hdE hdV hW hU hx

/-- **The total error of a digital simulation of `U(1)` lattice gauge theory with staggered
fermions.** Let `U` be the unitary group of the Hamiltonian with all integer fluxes, `W_κ` those of
the parts of the Hamiltonian with links truncated at `|l| ≤ k + r`, and `𝒮` a product formula of
order `p ≥ 1` over the parts. If the terms at every link and at every vertex have total norm at most
`χ`, every loop has at most `n ≥ 3` links, the electric energies change by at most `d` between
neighbouring fluxes within the cutoff and `|m_v| ≤ d`, then for a state `x` of flux at most `k` on
every link and `N` steps
`‖U(T) x - 𝒮(T/N)^N x‖ ≤ (√|E| (χ|T|)^{r+1}/(r+1)! + |E| (χ|T|)^{r+2}/(r+2)! +
  γ^{p+1}/(p+1) |T|^{p+1}/N^p p! (2 n (χ + d))^p (2 ∑_p |β_p| + ∑_e |t_e|)) ‖x‖`. -/
theorem norm_sub_formula_pow_le {l : List (ℝ × K)} {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ κ, weight l κ ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : ∀ A : K → ℓ²(Config ℤ V E, ℂ) →L[ℂ] ℓ²(Config ℤ V E, ℂ),
      IsOrder (productFormula A l) (∑ κ, A κ) p)
    (T : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖U T x - (UnitaryFlow.formula W l (T / N) ^ N) x‖ ≤
      (√(Fintype.card E) * ((χ * |T|) ^ (r + 1) / (r + 1)!) +
          Fintype.card E * ((χ * |T|) ^ (r + 2) / (r + 2)!) +
        γ ^ (p + 1) / (p + 1) * (|T| ^ (p + 1) / N ^ p) *
          (p ! * (2 * (n * χ + n * d)) ^ p * (2 * ∑ p, ‖β p‖ + ∑ e, ‖t e‖))) * ‖x‖ := by
  rw [hermitianFermionicHamiltonian_eq] at hU
  rw [show 2 * ∑ p, ‖β p‖ + ∑ e, ‖t e‖ = ∑ a, GaugeSystem.fluxTermBound Unit β t a by
    rw [GaugeSystem.sum_fluxTermBound]; simp]
  exact (isUnitary _ 1 _ Λ s).norm_sub_formula_pow_le
    (isFluxHeight _ 1 _ Λ s natAbs_add_one_le natAbs_sub_one_le) (isFluxHeight_charge c Λ s)
    (isSiteHeight_charge c Λ s) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (isCutoffOf _ 1 _ Λ s Int.natAbs (k + r)) (diagTerms_configBasis c Λ s f m) hχ0
    (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by simp [add_comm])).trans (hχE e)) fun v ↦ by simpa using hχV v)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen) hd0
    (abs_chargeEnergy_sub_le f m hdE hdV) (exists_chargeEnergy_le f m (k + r)) grpD grp hW hγ hl hp
    hS hU T hN hx

/-- **The cost of a digital simulation of `U(1)` lattice gauge theory with error `ε`.** In the
situation of `LGT.FluxMatter.norm_sub_formula_pow_le`, let `𝒮` be Suzuki's formula of order `2j + 2`
over the parts, and
`C = (7/3)^{j(2j+3)}/(2j+3) (2j+2)! (2 n (χ + d))^{2j+2} (2 ∑_p |β_p| + ∑_e |t_e|)`. The error is at
most `ε ‖x‖` if `r + 1 ≥ e² χ|T|`, `r + 1 ≥ log(4 |E| / ε)` and
`N ≥ (2 C |T|^{2j+3} / ε)^{1/(2j+2)}`. -/
theorem norm_sub_suzuki_pow_le_of_le {order : List K} (horder : order.Perm Finset.univ.toList)
    (j : ℕ) {T ε : ℝ} (hε : 0 < ε) (hr : Real.exp 2 * (χ * |T|) ≤ r + 1)
    (hr' : Real.log (4 * Fintype.card E / ε) ≤ r + 1) {N : ℕ} (hN : 0 < N)
    (hN' : (2 * (((7 / 3 : ℝ) ^ j) ^ (2 * j + 3) / (2 * j + 3) *
      ((2 * j + 2)! * (2 * (n * χ + n * d)) ^ (2 * j + 2) *
        (2 * ∑ p, ‖β p‖ + ∑ e, ‖t e‖))) *
        |T| ^ (2 * j + 3) / ε) ^ (1 / (2 * j + 2 : ℝ)) ≤ N) :
    ‖U T x - (UnitaryFlow.formula W (suzukiList order j) (T / N) ^ N) x‖ ≤ ε * ‖x‖ := by
  rw [hermitianFermionicHamiltonian_eq] at hU
  rw [show 2 * ∑ p, ‖β p‖ + ∑ e, ‖t e‖ = ∑ a, GaugeSystem.fluxTermBound Unit β t a by
    rw [GaugeSystem.sum_fluxTermBound]; simp] at hN'
  exact (isUnitary _ 1 _ Λ s).norm_sub_suzuki_pow_le_of_le
    (isFluxHeight _ 1 _ Λ s natAbs_add_one_le natAbs_sub_one_le) (isFluxHeight_charge c Λ s)
    (isSiteHeight_charge c Λ s) plaq β Λ.linkPath t hplaq (fun _ ↦ List.nodup_singleton _) hloop
    (isCutoffOf _ 1 _ Λ s Int.natAbs (k + r)) (diagTerms_configBasis c Λ s f m) hχ0
    (GaugeSystem.sum_fluxTermBound_linkPath_le plaq β t
      (fun e ↦ (le_of_eq (by simp [add_comm])).trans (hχE e)) fun v ↦ by simpa using hχV v)
    (GaugeSystem.card_termSites_linkPath_le plaq hn hlen) hd0
    (abs_chargeEnergy_sub_le f m hdE hdV) (exists_chargeEnergy_le f m (k + r)) grpD grp hW horder j
    hU hε hr hr' hN hN' hx

end Error

end FluxMatter

end LGT

end
