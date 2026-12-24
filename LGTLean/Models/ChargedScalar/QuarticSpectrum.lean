/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.ChargedScalar.Dynamics
import LGTLean.Models.ChargedScalar.Quartic
import LGTLean.Rep.SectorSpectrum

/-!
# Discrete spectrum and ground state of a charged scalar field with a quartic potential

Let `H_λ` be the Hamiltonian of `LGTLean/Models/ChargedScalar/Quartic.lean` on a finite lattice
without links from a vertex to itself. It has a compact resolvent
(`LGT.ChargedScalar.exists_isCompactResolvent_quarticHamiltonian`) if
(`LGT.ChargedScalar.IsConfining`)

* the electric energy of every link has finite level sets, as `l²` on the integers;
* `λ_v ≥ 0` for every vertex;
* for every vertex there are `ρ_v > r_v` and `C_v` with `W_v(m, n) ≥ ρ_v (m + n + 1) - C_v`;
* `ρ_v + r_v > 2 Σ |t_e|`, with the sum over the links `e` at `v`, for every vertex with `λ_v = 0`.

For a kinetic energy `κ π†π` and a mass term `M φ†φ` the third condition is `κ > 0`, for any real
`M`. Hence:

* every sector of static charges has an orthonormal basis of eigenvectors, with finitely many
  eigenvalues below every level (`LGT.ChargedScalar.exists_hilbertBasis_sectorL2_quartic`);
* the physical Hilbert space contains a state of lowest energy, for every background charge `s`
  (`LGT.ChargedScalar.exists_groundState_physicalL2`). The physical space is never zero: it contains
  the configuration without flux in which the matter screens the background charge at every vertex
  (`LGT.ChargedScalar.gaugePhase_screened`).

No coupling has to be small. The ground state need not be unique, and nothing is said about the gap
or about its behaviour for large lattices. The statements are not taken from a source.
-/

open scoped lp InnerProductSpace
open ManyBody

noncomputable section

namespace LGT

namespace ChargedScalar

open AbelianFlux Boson PureFlux BoseMatter BosonMatter

universe uF uV uE

variable {G : Type*} [Group G] {F : Type uF} [AddCommGroup F]
  (χ : Multiplicative F →* G →* ℂˣ) (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V : Type uV} {E : Type uE} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  (Λ : Lattice V E)
  (s : V → ℤ) {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)

section Energies

variable (f : E → F → ℝ) (W : V → ℕ → ℕ → ℝ) (r : V → ℝ) (t : E → ℂ) (lam : V → ℝ)

omit [DecidableEq E] [Fintype V] in
/-- **The conditions for a Hamiltonian with a compact resolvent**: the electric energies have finite
level sets, `λ_v ≥ 0`, and at every vertex `W_v(m, n) ≥ ρ_v (m + n + 1) - C_v` with `ρ_v > r_v`;
where `λ_v = 0`, moreover `ρ_v + r_v` is larger than twice the hopping rate. -/
structure IsConfining : Prop where
  electric : ∀ e a, {l | f e l ≤ a}.Finite
  quartic_nonneg : ∀ v, 0 ≤ lam v
  onsite : ∀ v, ∃ ρ C : ℝ, (∀ m n : ℕ, ρ * (m + n + 1) - C ≤ W v m n) ∧ r v < ρ ∧
    (lam v = 0 → 2 * hopRate Λ t v < ρ + r v)

end Energies

variable {f : E → F → ℝ} {W : V → ℕ → ℕ → ℝ} {r : V → ℝ} {t : E → ℂ} {lam : V → ℝ}

omit [DecidableEq E] [Fintype V] [AddCommGroup F] in
theorem IsConfining.isSemibounded (h : IsConfining Λ f W r t lam) :
    IsSemibounded Λ f W r t lam where
  electric e := by
    obtain ⟨m, hm⟩ := exists_le_of_finite_le (h.electric e)
    exact ⟨m, Set.forall_mem_range.mpr hm⟩
  quartic_nonneg := h.quartic_nonneg
  onsite v := by
    obtain ⟨ρ, C, h1, h2, h3⟩ := h.onsite v
    exact ⟨ρ, C, h1, h2.le, fun h0 ↦ (h3 h0).le⟩

omit [DecidableEq V] [DecidableEq E] [AddCommGroup F] in
/-- The energies `Σ_e f_e(l_e) + 2 Σ_v δ_v (n^a_v + n^b_v + 1)` have finite level sets for
`δ_v > 0`. -/
theorem finite_diagEnergy_le (hf : ∀ e a, {l | f e l ≤ a}.Finite) {δ : V → ℝ}
    (hδ : ∀ v, 0 < δ v) (a : ℝ) :
    {q : Config Bool F V E | diagEnergy f (fun v m n ↦ 2 * δ v * (m + n + 1)) q ≤ a}.Finite := by
  have h1 : ∀ v a, {n : Bool → ℕ | 2 * δ v * (n true + n false + 1) ≤ a}.Finite := fun v a ↦ by
    refine (Set.Finite.pi' fun _ : Bool ↦ Set.finite_Iic ⌊a / (2 * δ v)⌋₊).subset
      fun n (hn : 2 * δ v * (n true + n false + 1) ≤ a) σ ↦ ?_
    have h2 : (n true : ℝ) + n false + 1 ≤ a / (2 * δ v) := by
      rw [le_div_iff₀ (by linarith [hδ v])]
      linarith
    have h3 : (0 : ℝ) ≤ n true := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ n false := Nat.cast_nonneg _
    exact Nat.le_floor (by cases σ <;> linarith)
  refine (finite_add_le (finite_sum_le h1) (finite_sum_le hf) a).subset fun q hq ↦ ?_
  change _ + _ ≤ a at hq
  change _ + _ ≤ a
  rwa [add_comm]

/-- **The Hamiltonian with a quartic potential has a compact resolvent**, under the conditions
`LGT.ChargedScalar.IsConfining`. -/
theorem exists_isCompactResolvent_quarticHamiltonian (h : IsConfining Λ f W r t lam)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) :
    ∃ (σ : ℝ) (R : ℓ²(Config Bool F V E, ℂ) →L[ℂ] ℓ²(Config Bool F V E, ℂ)),
      IsCompactResolvent (toL2 (configBasis Bool F V E))
        (quarticHamiltonian χ u hc Λ s plaq β f W r t lam) σ R := by
  have h1 : ∀ v, ∃ δ, 0 < δ ∧ ∃ ρ C : ℝ, (∀ m n : ℕ, ρ * (m + n + 1) - C ≤ W v m n) ∧
      2 * δ ≤ ρ - r v ∧ (lam v = 0 → 2 * hopRate Λ t v + 2 * δ ≤ ρ + r v) := fun v ↦ by
    obtain ⟨ρ, C, h1, h2, h3⟩ := h.onsite v
    by_cases h0 : lam v = 0
    · refine ⟨min ((ρ - r v) / 2) ((ρ + r v - 2 * hopRate Λ t v) / 2),
        lt_min (by linarith) (by linarith [h3 h0]), ρ, C, h1, ?_, fun _ ↦ ?_⟩
      · linarith [min_le_left ((ρ - r v) / 2) ((ρ + r v - 2 * hopRate Λ t v) / 2)]
      · linarith [min_le_right ((ρ - r v) / 2) ((ρ + r v - 2 * hopRate Λ t v) / 2)]
    · exact ⟨(ρ - r v) / 2, by linarith, ρ, C, h1, by linarith, fun h4 ↦ (h0 h4).elim⟩
  choose δ hδ hW using h1
  obtain ⟨C, hC⟩ := exists_le_formValue_quarticHamiltonian χ u hc Λ s plaq β f W r t lam
    h.quartic_nonneg hW
  exact exists_isCompactResolvent_of_formValue
    (isSelfAdjoint_closure_quarticHamiltonian χ u hc Λ s plaq β h.isSemibounded hloop)
    (finite_diagEnergy_le h.electric hδ) hC

/-- **Discrete spectrum in every sector of static charges**: an orthonormal basis of eigenvectors of
the closure of the Hamiltonian, with finitely many eigenvalues below every level. -/
theorem exists_hilbertBasis_sectorL2_quartic (h : IsConfining Λ f W r t lam)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (ρ : (V → G) →* ℂˣ) :
    ∃ (η : Type (max uF uV uE)) (v : HilbertBasis η ℂ
        ((system χ u hc Λ s).sectorL2 (configBasis Bool F V E) ρ)) (ev : η → ℝ),
      (∀ j, ((v j : ℓ²(Config Bool F V E, ℂ)), (ev j : ℂ) • (v j : ℓ²(Config Bool F V E, ℂ))) ∈
        (operatorOn (toL2 (configBasis Bool F V E))
          (quarticHamiltonian χ u hc Λ s plaq β f W r t lam)).closure.graph) ∧
      ∀ e, {j | ev j ≤ e}.Finite := by
  obtain ⟨σ, R, hR⟩ := exists_isCompactResolvent_quarticHamiltonian χ u hc Λ s plaq β h hloop
  exact GaugeSystem.KogutSusskind.exists_hilbertBasis_sectorL2
    (K := quarticCouplings χ u hc Λ s plaq β f W r t lam)
    (gauge_configBasis χ u hc Λ (coe_charge_matter s)) hR ρ

/-! ### The ground state in the physical Hilbert space -/

/-- The configuration without flux in which the matter screens the background charge: `s_v`
particles at `v` if `s_v ≥ 0`, and `-s_v` antiparticles if `s_v < 0`. -/
def screened : Config Bool F V E :=
  (fun v σ ↦ match σ with
    | true => (s v).toNat
    | false => (-s v).toNat, 0)

omit [DecidableEq V] [DecidableEq E] in
/-- **The screened configuration is gauge invariant.** -/
theorem gaugePhase_screened (g : V → G) :
    gaugePhase χ Λ (fun v ↦ chargeChar c charge (s v)) g (screened s : Config Bool F V E) = 1 := by
  have h1 : ∀ v, ∑ σ, charge σ * (((screened s : Config Bool F V E).1 v σ : ℕ) : ℤ) - s v = 0 :=
    fun v ↦ by
      rw [Fintype.sum_bool]
      simp only [screened, charge]
      omega
  simp only [gaugePhase, chargeChar, h1]
  simp [screened]

/-- **The ground state exists on the physical Hilbert space.** Under the conditions
`LGT.ChargedScalar.IsConfining`, for every finite lattice without links from a vertex to itself, all
magnetic couplings and every background charge `s`, there is a normalized gauge-invariant
eigenvector `Ω` of the closure of the Hamiltonian, whose eigenvalue is the lowest energy of the
gauge-invariant states: `⟨x, H x⟩ ≥ E₀ ‖x‖²`. -/
theorem exists_groundState_physicalL2 (h : IsConfining Λ f W r t lam)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) :
    ∃ (E₀ : ℝ) (Ω : ℓ²(Config Bool F V E, ℂ)),
      Ω ∈ (system χ u hc Λ s).physicalL2 (configBasis Bool F V E) ∧ ‖Ω‖ = 1 ∧
      (Ω, (E₀ : ℂ) • Ω) ∈ (operatorOn (toL2 (configBasis Bool F V E))
        (quarticHamiltonian χ u hc Λ s plaq β f W r t lam)).closure.graph ∧
      ∀ x y, (x, y) ∈ (operatorOn (toL2 (configBasis Bool F V E))
          (quarticHamiltonian χ u hc Λ s plaq β f W r t lam)).closure.graph →
        x ∈ (system χ u hc Λ s).physicalL2 (configBasis Bool F V E) →
          E₀ * ‖x‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re := by
  obtain ⟨σ, R, hR⟩ := exists_isCompactResolvent_quarticHamiltonian χ u hc Λ s plaq β h hloop
  exact GaugeSystem.KogutSusskind.exists_lowest_sectorL2
    (K := quarticCouplings χ u hc Λ s plaq β f W r t lam) (ρ := 1)
    (gauge_configBasis χ u hc Λ (coe_charge_matter s)) hR (gaugePhase_screened χ Λ s)

end ChargedScalar

end LGT

end
