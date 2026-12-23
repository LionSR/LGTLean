/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.FluxCutoff
import LGTLean.Reduction.Digital.TruncatedSimulation

/-!
# The total error of a digital simulation of `SU(2)` lattice gauge theory

The Kogut–Susskind Hamiltonian of `SU(2)` with two-colour fermions on a finite lattice, with all
spins, is simulated by `N` steps of a product formula over parts of the Hamiltonian with the link
variables cut off at the spin `2 j ≤ Λ = k + r`. Let

* `2 |t_e| + 4 ∑_{p ∋ e} |β_p| ≤ χ` for every link and `2 ∑_{e ∋ v} |t_e| ≤ χ` for every vertex,
* every plaquette have at most `s ≥ 3` links,
* `|g²| (2Λ + 1) / 8 ≤ d` and `|m_v| ≤ d`.

For a state of spins `2 j_e ≤ k`, `γ` a bound on `∑_{j : κ_j = κ} |a_j|` and `p` the order of the
formula, the error is at most

`√|E| (χT)^{r+1}/(r+1)! + |E| (χT)^{r+2}/(r+2)! +
  γ^{p+1}/(p+1) T^{p+1}/N^p p! (2 s (χ + d))^p (4 ∑_p |β_p| + 2 ∑_e |t_e|)`

(`LGT.SU2Lattice.Untruncated.norm_sub_formula_pow_le`). The electric energy of a link in the cutoff
theory has norm `(g²/2) (Λ/2)(Λ/2 + 1)`, quadratic in `Λ`; the error contains only its change `d`
between neighbouring spins, linear in `Λ`. With Suzuki's formulas the error is at most `ε` for
`r + 1 ≥ e² χT`, `r + 1 ≥ log(4|E|/ε)` and the number of steps stated in
`LGT.SU2Lattice.Untruncated.norm_sub_suzuki_pow_le_of_le`.

**Scope restriction (normalization and basis):** as for `LGT.SU2Irreps.coupling`; see
`docs/paper-gaps/su2_monomial_coupling.tex`.

*Source.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`, lines
593–684 (the `SU(2)` theory) and 1095–1150 (its simulation, by another algorithm and with
asymptotic constants). The source has no bound of this form for a lattice gauge theory.
-/

open Matrix ManyBody ProductFormula
open scoped lp Nat

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

/-! ### Charges of a link and of a site -/

section Link

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ g, (D g).det = 1)

/-- The operators coupling the neighbouring blocks change `2j` by one, or fix `2j = 0`. -/
theorem raisesBy_blockOp_charge (c : ℤ) (a : ∀ J K : ℕ, Matrix (Fin (K + 1)) (Fin (J + 1)) ℂ)
    (b : ∀ J K : ℕ, Matrix (Fin (J + 1)) (Fin (K + 1)) ℂ) :
    RaisesBy linkBasis (fun k ↦ ((k.1 : ℤ) - c).natAbs) 1
      (LGT.RepBasis.blockOp (normCoupling D hD).nbr a b) := fun k j hj ↦ by
  have := fst_mem_of_repr_blockOp hD a b hj
  rw [Finset.mem_insert, Finset.mem_singleton] at this
  dsimp only
  omega

end Link

/-- The number of fermions of an occupation state, as an integer. -/
def fermionNumber : SiteLabel → ℤ := Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) fun _ ↦ 2)

theorem occupation_eq (k : SiteLabel) : occupation k = fermionNumber k := by
  rcases k with k | k | k <;> simp [occupation, fermionNumber]

theorem raisesBy_cdag (c : ℤ) (a : Fin 2) :
    RaisesBy SU2Fermion.siteBasis (fun k ↦ (fermionNumber k - c).natAbs) 1
      (SU2Fermion.cdag a) := by
  rintro (k | k | k) (j | j | j) hj <;> simp only [fermionNumber, Sum.elim_inl, Sum.elim_inr] <;>
    first
    | omega
    | exact absurd (by simp [SU2Fermion.siteBasis, SU2Half.ε, Matrix.mulVec, dotProduct]) hj

theorem raisesBy_c (c : ℤ) (a : Fin 2) :
    RaisesBy SU2Fermion.siteBasis (fun k ↦ (fermionNumber k - c).natAbs) 1
      (SU2Fermion.c a) := by
  rintro (k | k | k) (j | j | j) hj <;> simp only [fermionNumber, Sum.elim_inl, Sum.elim_inr] <;>
    first
    | omega
    | exact absurd (by simp [SU2Fermion.siteBasis, SU2Half.ε]) hj

theorem raisesBy_parity (c : ℤ) :
    RaisesBy SU2Fermion.siteBasis (fun k ↦ (fermionNumber k - c).natAbs) 0
      SU2Fermion.parity := by
  rintro (k | k | k) (j | j | j) hj <;> simp only [fermionNumber, Sum.elim_inl, Sum.elim_inr] <;>
    first
    | omega
    | exact absurd (by simp [SU2Fermion.siteBasis]) hj

/-! ### The lattice -/

variable {V E : Type*} [DecidableEq E] {G : Type*} [Group G]
  (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1) (Λ : Lattice V E)

section Finite

variable [DecidableEq V] [Finite V] [Finite E]

/-- Twice the spin of a link is a charge changed by one only by the link variables of that link. -/
theorem isFluxHeight_charge (c : ℤ) :
    (RepBasis.system D (normCoupling D hD) Λ).IsFluxHeight (configBasis V E)
      fun e q ↦ (((q.2 e).1 : ℤ) - c).natAbs :=
  GaugeSystem.isFluxHeight_tensor Λ _ _ _ _ (f := fun _ (k : LinkLabel) ↦ ((k.1 : ℤ) - c).natAbs)
    (fun _ _ _ ↦ raisesBy_blockOp_charge hD c _ _) fun _ _ _ ↦ raisesBy_blockOp_charge hD c _ _

/-- The number of fermions at a vertex is a charge changed by one only by the fermions there. -/
theorem isSiteHeight_charge (c : ℤ) :
    (RepBasis.system D (normCoupling D hD) Λ).IsSiteHeight (fun _ ↦ SU2Fermion.parity)
      (configBasis V E) fun v q ↦ (fermionNumber (q.1 v) - c).natAbs :=
  GaugeSystem.isSiteHeight_tensor Λ _ _ _ _ (f := fun _ k ↦ (fermionNumber k - c).natAbs)
    (fun _ ↦ raisesBy_cdag c) (fun _ ↦ raisesBy_c c) fun _ ↦ raisesBy_parity c

end Finite

variable [LinearOrder V] [Fintype V] [Fintype E] {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (g2 : ℝ) (m : V → ℝ) (t : E → ℂ)

omit [DecidableEq E] [LinearOrder V] [Fintype V] [Fintype E] in
variable (V E) in
/-- The charges of a configuration: `2 j_e` of a link and the number of fermions of a vertex. -/
abbrev charge : E ⊕ V → (V → SiteLabel) × (E → LinkLabel) → ℤ :=
  Sum.elim (fun e q ↦ (q.2 e).1) fun v q ↦ fermionNumber (q.1 v)

/-- The electric energy of a link or the mass energy of a vertex. -/
def diagTerms : E ⊕ V → Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :=
  Sum.elim (fun e ↦ (RepBasis.system D (normCoupling D hD) Λ).linkEmb e
      (LGT.RepBasis.electric (casimir (g2 : ℂ))))
    fun v ↦ (RepBasis.system D (normCoupling D hD) Λ).matterEmb v ((m v : ℂ) • siteNumber)

theorem sum_diagTerms : ∑ i, diagTerms D hD Λ g2 m i = diagTerm D hD Λ g2 m := by
  rw [Fintype.sum_sum_type]; rfl

/-- The energy `(g²/2) j(j+1)` of a link as a function of `2j`, and `m_v n_v` of a vertex. -/
def chargeEnergy : E ⊕ V → ℤ → ℝ :=
  Sum.elim (fun _ l ↦ g2 / 2 * ((l : ℝ) / 2 * ((l : ℝ) / 2 + 1))) fun v l ↦ m v * l

omit [Fintype V] [Fintype E] in
theorem diagTerms_configBasis [Finite V] [Finite E] (i : E ⊕ V)
    (q : (V → SiteLabel) × (E → LinkLabel)) :
    diagTerms D hD Λ g2 m i (configBasis V E q) =
      (chargeEnergy g2 m i (charge V E i q) : ℂ) • configBasis V E q := by
  rcases i with e | v
  · exact ((GaugeSystem.isFactorAction_linkEmb Λ (fun _ ↦ (normCoupling D hD).gaugeLink)
      (fun _ ↦ SU2Fermion.matter D) (fun _ ↦ SU2Fermion.siteBasis) (fun _ ↦ linkBasis)
      e).apply_of_eigen (electric_casimir_linkBasis g2) q).trans (by
        simp [chargeEnergy, spinEnergy])
  · exact ((GaugeSystem.isFactorAction_matterEmb Λ (fun _ ↦ (normCoupling D hD).gaugeLink)
      (fun _ ↦ SU2Fermion.matter D) (fun _ ↦ SU2Fermion.siteBasis) (fun _ ↦ linkBasis)
      v).apply_of_eigen (mass_siteBasis m v) q).trans (by
        simp [chargeEnergy, occupation_eq])

/-- **A part of the truncated Hamiltonian**: the electric and mass energies in the group `κ` of
`grpD` and the loop and hopping terms, with their adjoints and with the links truncated at spin
`2 j ≤ N`, in the group `κ` of `grp`. -/
def truncatedPart (N : ℕ) {K : Type*} [DecidableEq K] (grpD : E ⊕ V → K) (grp : P ⊕ E → K)
    (κ : K) : Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :=
  ∑ i with grpD i = κ, diagTerms D hD Λ g2 m i +
    ∑ a with grp a = κ, GaugeSystem.fluxTerms (RepBasis.system D (truncatedCoupling D hD N) Λ)
      (fun _ ↦ SU2Fermion.parity) plaq β (linkPath Λ) t a

/-- The parts add up to the truncated Kogut–Susskind Hamiltonian. -/
theorem sum_truncatedPart (N : ℕ) {K : Type*} [Fintype K] [DecidableEq K] (grpD : E ⊕ V → K)
    (grp : P ⊕ E → K) :
    ∑ κ, truncatedPart D hD Λ plaq β g2 m t N grpD grp κ =
      hermitianTruncatedHamiltonian D hD Λ N plaq β g2 m t := by
  simp only [truncatedPart, Finset.sum_add_distrib, Finset.sum_fiberwise]
  rw [hermitianTruncatedHamiltonian_eq, sum_diagTerms]

variable (hplaq : ∀ p, (plaq p).2.linkList.Nodup)

include hplaq in
/-- **Every part generates exactly one unitary group.** -/
theorem existsUnique_isGeneratedBy_truncatedPart (N : ℕ) {K : Type*} [DecidableEq K]
    (grpD : E ⊕ V → K) (grp : P ⊕ E → K) (κ : K) :
    ∃! U, IsGeneratedBy (configBasis V E) U (truncatedPart D hD Λ plaq β g2 m t N grpD grp κ) :=
  (isCutoffOf hD Λ N).existsUnique_isGeneratedBy_part (isUnitary D hD Λ) (isFluxHeight D hD Λ)
    plaq β (linkPath Λ) t hplaq (fun _ ↦ List.nodup_singleton _)
    (diagTerms_configBasis D hD Λ g2 m) grpD grp κ

omit [DecidableEq E] [LinearOrder V] [Fintype V] [Fintype E] in
/-- The electric energy changes by at most `|g²| (2N + 1) / 8` between neighbouring spins
`2 j ≤ N`, and the mass energy by `|m_v|` for one fermion. -/
theorem abs_chargeEnergy_sub_le {N : ℕ} {d : ℝ} (hdE : |g2| * (2 * N + 1) / 8 ≤ d)
    (hdV : ∀ v, |m v| ≤ d) (i : E ⊕ V) (q q' : (V → SiteLabel) × (E → LinkLabel))
    (hq : ∀ e, (q.2 e).1 ≤ N)
    (h : charge V E i q = charge V E i q' + 1) :
    |chargeEnergy g2 m i (charge V E i q) - chargeEnergy g2 m i (charge V E i q')| ≤ d := by
  rcases i with e | v
  · simp only [Sum.elim_inl] at h ⊢
    have h1 : ((q.2 e).1 : ℝ) = (q'.2 e).1 + 1 := by exact_mod_cast h
    have h2 : ((q.2 e).1 : ℝ) ≤ N := by exact_mod_cast hq e
    have h3 : (0 : ℝ) ≤ (q'.2 e).1 := Nat.cast_nonneg _
    refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show 2 * ((q'.2 e).1 : ℝ) + 3 ≤ 2 * N + 1 by linarith) (abs_nonneg g2))
        (by norm_num : (0 : ℝ) ≤ 8)).trans hdE)
    have h4 : chargeEnergy g2 m (.inl e) (q.2 e).1 - chargeEnergy g2 m (.inl e) (q'.2 e).1 =
        g2 * (2 * (q'.2 e).1 + 3) / 8 := by
      simp only [chargeEnergy, Sum.elim_inl, Int.cast_natCast, h1]
      ring
    rw [h4, abs_div, abs_mul, abs_of_nonneg (show 0 ≤ 2 * ((q'.2 e).1 : ℝ) + 3 by linarith),
      abs_of_pos (show (0 : ℝ) < 8 by norm_num)]
  · simp only [Sum.elim_inr] at h ⊢
    simp only [chargeEnergy, Sum.elim_inr, h]
    refine le_trans (le_of_eq ?_) (hdV v)
    push_cast
    congr 1; ring

omit [DecidableEq E] [LinearOrder V] [Fintype V] [Fintype E] in
/-- The electric and mass energies are bounded in the cutoff theory. -/
theorem exists_chargeEnergy_le (N : ℕ) (i : E ⊕ V) :
    ∃ B, ∀ q : (V → SiteLabel) × (E → LinkLabel), (∀ e, (q.2 e).1 ≤ N) →
      |chargeEnergy g2 m i (charge V E i q)| ≤ B := by
  rcases i with e | v
  · refine ⟨∑ l ∈ Finset.range (N + 1), |g2 / 2 * ((l : ℝ) / 2 * ((l : ℝ) / 2 + 1))|,
      fun q hq ↦ ?_⟩
    simpa [chargeEnergy] using Finset.single_le_sum
      (f := fun l : ℕ ↦ |g2 / 2 * ((l : ℝ) / 2 * ((l : ℝ) / 2 + 1))|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (hq e)))
  · refine ⟨|m v| * 2, fun q _ ↦ ?_⟩
    simp only [chargeEnergy, Sum.elim_inr, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rcases q.1 v with k | k | k <;> simp [fermionNumber]

section Constants

variable {Λ plaq β t} {χ : ℝ}
  (hχE : ∀ e, 2 * ‖t e‖ + 4 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ ≤ χ)
  (hχV : ∀ v, 2 * ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ χ)
include hχE hχV

omit [Fintype V] in
/-- The total norm of the terms at a link and at a vertex. -/
theorem sum_fluxTermBound_le (i : E ⊕ V) :
    ∑ a with i ∈ GaugeSystem.termSites plaq (linkPath Λ) a,
      GaugeSystem.fluxTermBound (Fin 2) β t a ≤ χ := by
  rcases i with e | v
  · refine le_of_eq_of_le ?_ ((fluxConstant_eq Λ plaq β t e).trans_le (hχE e))
    rw [← GaugeSystem.sum_fluxTermsAt]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext a
    simp [GaugeSystem.mem_fluxTermsAt_iff]
  · refine le_of_eq_of_le ?_ (hχV v)
    rw [Finset.sum_filter, Fintype.sum_sum_type, Finset.mul_sum, Finset.sum_filter]
    simp [GaugeSystem.termSites, GaugeSystem.fluxTermBound, linkPath, eq_comm]

end Constants

omit [LinearOrder V] [Fintype V] [Fintype E] [Fintype P] in
/-- The number of links and vertices of a term, for loops of at most `s ≥ 3` links. -/
theorem card_termSites_le [DecidableEq V] {s : ℕ} (hs : 3 ≤ s)
    (hlen : ∀ p, (plaq p).2.links.card ≤ s) (a : P ⊕ E) :
    (GaugeSystem.termSites plaq (linkPath Λ) a).card ≤ s := by
  rcases a with p | e
  · simp only [GaugeSystem.termSites, Sum.elim_inl, Finset.card_disjSum, Finset.card_empty,
      add_zero]
    exact hlen p
  · simp only [GaugeSystem.termSites, Sum.elim_inr, Finset.card_disjSum]
    refine le_trans (Nat.add_le_add ?_ Finset.card_le_two) hs
    simp [linkPath, Lattice.Path.links]

omit [DecidableEq E] in
theorem sum_fluxTermBound_eq : ∑ a, GaugeSystem.fluxTermBound (Fin 2) β t a =
    4 * ∑ p, ‖β p‖ + 2 * ∑ e, ‖t e‖ := by
  rw [Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  simp only [GaugeSystem.fluxTermBound, Sum.elim_inl, Sum.elim_inr, Fintype.card_fin]
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ by push_cast; ring

/-! ### The errors -/

section Error

variable (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {χ : ℝ} (hχ0 : 0 ≤ χ)
  (hχE : ∀ e, 2 * ‖t e‖ + 4 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ ≤ χ)
  (hχV : ∀ v, 2 * ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ χ) {s : ℕ} (hs : 3 ≤ s)
  (hlen : ∀ p, (plaq p).2.links.card ≤ s) {k r : ℕ} {d : ℝ} (hd0 : 0 ≤ d)
  (hdE : |g2| * (2 * (k + r : ℕ) + 1) / 8 ≤ d) (hdV : ∀ v, |m v| ≤ d) {K : Type*} [Fintype K]
  [DecidableEq K] (grpD : E ⊕ V → K) (grp : P ⊕ E → K)
  {W : K → UnitaryFlow ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
  (hW : ∀ κ, IsGeneratedBy (configBasis V E) (W κ)
    (truncatedPart D hD Λ plaq β g2 m t (k + r) grpD grp κ))
  {U : UnitaryFlow ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
  (hU : IsGeneratedBy (configBasis V E) U (hermitianHamiltonian D hD Λ plaq β g2 m t))
  {x : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
  (hx : ∀ e, x ∈ cutoffSpace fun q ↦ (q.2 e).1 ≤ k)

include hplaq hloop hχ0 hχE hχV hs hlen hd0 hdE hdV hW hU hx

/-- **The total error of a digital simulation of `SU(2)` lattice gauge theory with fermions.** Let
`U` be the unitary group of the Kogut–Susskind Hamiltonian with all spins, `W_κ` those of the parts
of the Hamiltonian truncated at `2 j ≤ k + r`, and `𝒮` a product formula of order `p ≥ 1` over the
parts. If the terms at every link and at every vertex have total norm at most `χ`, every loop has
at most `s ≥ 3` links, `|g²|(2(k+r)+1)/8 ≤ d` and `|m_v| ≤ d`, then for a state `x` with
`2 j_e ≤ k` on every link and `N` steps
`‖U(T) x - 𝒮(T/N)^N x‖ ≤ (√|E| (χ|T|)^{r+1}/(r+1)! + |E| (χ|T|)^{r+2}/(r+2)! +
  γ^{p+1}/(p+1) |T|^{p+1}/N^p p! (2 s (χ + d))^p (4 ∑_p |β_p| + 2 ∑_e |t_e|)) ‖x‖`. -/
theorem norm_sub_formula_pow_le {l : List (ℝ × K)} {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ κ, weight l κ ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : ∀ A : K → ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ) →L[ℂ]
      ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ), IsOrder (productFormula A l) (∑ κ, A κ) p)
    (T : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖U T x - (UnitaryFlow.formula W l (T / N) ^ N) x‖ ≤
      (√(Fintype.card E) * ((χ * |T|) ^ (r + 1) / (r + 1)!) +
          Fintype.card E * ((χ * |T|) ^ (r + 2) / (r + 2)!) +
        γ ^ (p + 1) / (p + 1) * (|T| ^ (p + 1) / N ^ p) *
          (p ! * (2 * (s * χ + s * d)) ^ p * (4 * ∑ p, ‖β p‖ + 2 * ∑ e, ‖t e‖))) * ‖x‖ := by
  rw [hermitianHamiltonian_eq, ← sum_diagTerms] at hU
  rw [← sum_fluxTermBound_eq]
  exact (isUnitary D hD Λ).norm_sub_formula_pow_le (isFluxHeight D hD Λ)
    (isFluxHeight_charge D hD Λ) (isSiteHeight_charge D hD Λ) plaq β (linkPath Λ) t hplaq
    (fun _ ↦ List.nodup_singleton _) hloop (isCutoffOf hD Λ (k + r))
    (diagTerms_configBasis D hD Λ g2 m) hχ0 (sum_fluxTermBound_le hχE hχV)
    (card_termSites_le Λ plaq hs hlen) hd0
    (fun i q q' hq _ ↦ abs_chargeEnergy_sub_le g2 m hdE hdV i q q' hq)
    (exists_chargeEnergy_le g2 m (k + r)) grpD grp hW hγ hl hp hS hU T hN hx

/-- **The cost of a digital simulation of `SU(2)` lattice gauge theory with error `ε`.** In the
situation of `LGT.SU2Lattice.Untruncated.norm_sub_formula_pow_le`, let `𝒮` be Suzuki's formula of
order `2j + 2` over the parts, and
`C = (7/3)^{j(2j+3)}/(2j+3) (2j+2)! (2 s (χ + d))^{2j+2} (4 ∑_p |β_p| + 2 ∑_e |t_e|)`. The error is
at most `ε ‖x‖` if `r + 1 ≥ e² χ|T|`, `r + 1 ≥ log(4 |E| / ε)` and
`N ≥ (2 C |T|^{2j+3} / ε)^{1/(2j+2)}`. -/
theorem norm_sub_suzuki_pow_le_of_le {order : List K} (horder : order.Perm Finset.univ.toList)
    (j : ℕ) {T ε : ℝ} (hε : 0 < ε) (hr : Real.exp 2 * (χ * |T|) ≤ r + 1)
    (hr' : Real.log (4 * Fintype.card E / ε) ≤ r + 1) {N : ℕ} (hN : 0 < N)
    (hN' : (2 * (((7 / 3 : ℝ) ^ j) ^ (2 * j + 3) / (2 * j + 3) *
      ((2 * j + 2)! * (2 * (s * χ + s * d)) ^ (2 * j + 2) *
        (4 * ∑ p, ‖β p‖ + 2 * ∑ e, ‖t e‖))) *
        |T| ^ (2 * j + 3) / ε) ^ (1 / (2 * j + 2 : ℝ)) ≤ N) :
    ‖U T x - (UnitaryFlow.formula W (suzukiList order j) (T / N) ^ N) x‖ ≤ ε * ‖x‖ := by
  rw [hermitianHamiltonian_eq, ← sum_diagTerms] at hU
  rw [← sum_fluxTermBound_eq] at hN'
  exact (isUnitary D hD Λ).norm_sub_suzuki_pow_le_of_le (isFluxHeight D hD Λ)
    (isFluxHeight_charge D hD Λ) (isSiteHeight_charge D hD Λ) plaq β (linkPath Λ) t hplaq
    (fun _ ↦ List.nodup_singleton _) hloop (isCutoffOf hD Λ (k + r))
    (diagTerms_configBasis D hD Λ g2 m) hχ0 (sum_fluxTermBound_le hχE hχV)
    (card_termSites_le Λ plaq hs hlen) hd0
    (fun i q q' hq _ ↦ abs_chargeEnergy_sub_le g2 m hdE hdV i q q' hq)
    (exists_chargeEnergy_le g2 m (k + r)) grpD grp hW horder j hU hε hr hr' hN hN' hx

end Error

end Untruncated

end SU2Lattice

end LGT

end
