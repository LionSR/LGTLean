/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.BoseMatter.SelfAdjoint
import LGTLean.Net.CutoffFlow
import LGTLean.Rep.SectorDynamics

/-!
# The dynamics of abelian gauge theories with bosonic matter

The Hamiltonian `H` of `LGTLean/Models/BoseMatter/Defs.lean`, with one bosonic mode at every vertex
of a finite lattice without links from a vertex to itself, has exactly one time evolution
`V(t) = e^{-itH}` on the square-summable states, for all real electric and on-site energies and all
couplings (`LGT.BoseMatter.evolution`, `LGT.BoseMatter.eq_evolution`).

* It preserves the physical Hilbert space and that of every sector of static charges
  (`LGT.BoseMatter.preserves_physicalL2_evolution`, `LGT.BoseMatter.preserves_sectorL2_evolution`),
  and commutes with the unitary gauge transformations (`LGT.BoseMatter.gauge_evolution_apply`).
* It is the limit of the dynamics of truncated theories
  (`LGT.BoseMatter.tendstoUniformlyOn_truncated`). For a finite set `K` of fluxes and a number `N`,
  let `p` be the projection onto the configurations with at most `N` bosons in every mode and every
  flux in `K`. The truncated Hamiltonian is `p H p`, a bounded operator. It is gauge invariant as
  well (`LGT.BoseMatter.commute_gauge_truncated`). When finally every flux belongs to `K_n`, and
  `N_n → ∞`, then `e^{-it p_n H p_n} ψ → V(t) ψ` for every square-summable `ψ`, uniformly for `t` in
  bounded intervals. For `U(1)` one can take `K_n = {-n, …, n}`.

There is no rate of convergence for general `ψ`; for bounds on the error of a truncation see the
files on leakage. The first section is about any number of modes at every vertex and is used for the
charged scalar field (`LGTLean/Models/ChargedScalar/Dynamics.lean`). The statements are not taken
from a source.
-/

open scoped lp TensorProduct Topology
open ManyBody Filter

noncomputable section

namespace LGT

namespace BoseMatter

open AbelianFlux Boson PureFlux

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* ℂˣ) (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)

section Modes

variable {ι : Type*}

/-! ### Gauge transformations of the configurations -/

/-- The phase by which a gauge transformation multiplies a configuration, for matter that is
multiplied by `w v g n` at the vertex `v`. -/
def gaugePhase (w : V → G → (ι → ℕ) → ℂ) (g : V → G) (q : Config ι F V E) : ℂ :=
  (∏ v, w v (g v) (q.1 v)) * ∏ e, (((χ (Multiplicative.ofAdd (q.2 e)) (g (Λ.src e)))⁻¹ *
    χ (Multiplicative.ofAdd (q.2 e)) (g (Λ.dst e)) : ℂˣ) : ℂ)

/-- **A gauge transformation multiplies a configuration by a phase**, if it does so at every
vertex. -/
theorem gauge_configBasis {m : V → Matter (charRep c) (Module.End ℂ (Fock ι))}
    {w : V → G → (ι → ℕ) → ℂ}
    (hm : ∀ v g, ((m v).charge g : Module.End ℂ (Fock ι)) = diagEnd (w v g)) (g : V → G)
    (q : Config ι F V E) :
    ((fockSystem χ u hc Λ m).gauge g : Module.End ℂ (StateSpace ι F V E))
      (configBasis ι F V E q) = gaugePhase χ Λ w g q • configBasis ι F V E q := by
  rw [tensorBasisBasis_apply]
  unfold tensorBasis basisVec fockSystem
  erw [GaugeSystem.tensor_gauge_tprod]
  have h1 : ∀ v, ((m v).charge (g v) : Module.End ℂ (Fock ι)) (Finsupp.single (q.1 v) 1) =
      w v (g v) (q.1 v) • Finsupp.single (q.1 v) 1 := fun v ↦ by
    rw [hm, diagEnd_single, Finsupp.smul_single, smul_eq_mul]
  have h2 : ∀ e, ((gaugeLink χ u hc).leftRight (g (Λ.src e), g (Λ.dst e)) :
        Module.End ℂ (F →₀ ℂ)) (Finsupp.single (q.2 e) 1) =
      (((χ (Multiplicative.ofAdd (q.2 e)) (g (Λ.src e)))⁻¹ *
          χ (Multiplicative.ofAdd (q.2 e)) (g (Λ.dst e)) : ℂˣ) : ℂ) •
        Finsupp.single (q.2 e) 1 := fun e ↦ by
    rw [GaugeLink.leftRight_apply, Units.val_mul, mul_apply_eq_comp]
    change diagEnd (fluxChar χ (g (Λ.src e))⁻¹)
      (diagEnd (fluxChar χ (g (Λ.dst e))) (Finsupp.single (q.2 e) 1)) = _
    simp [diagEnd_single, fluxChar, Finsupp.smul_single, mul_comm]
  simp only [h1, h2, MultilinearMap.map_smul_univ, RingHom.id_apply, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_smul]
  rw [mul_comm]
  rfl

omit [DecidableEq V] [DecidableEq E] in
theorem norm_gaugePhase {w : V → G → (ι → ℕ) → ℂ} (hw : ∀ v g n, ‖w v g n‖ = 1)
    (hχ : ∀ a g, ‖(χ a g : ℂ)‖ = 1) (g : V → G) (q : Config ι F V E) :
    ‖gaugePhase χ Λ w g q‖ = 1 := by
  simp [gaugePhase, hw, hχ]

/-! ### The truncation of fluxes and occupations -/

/-- The configurations with at most `N` bosons in every mode and every flux in the finite set
`K`. -/
def IsTruncated (K : Finset F) (N : ℕ) (q : Config ι F V E) : Prop :=
  (∀ v i, q.1 v i ≤ N) ∧ ∀ e, q.2 e ∈ K

instance (K : Finset F) (N : ℕ) : DecidablePred (IsTruncated (V := V) (E := E) (ι := ι) K N) :=
  Classical.decPred _

omit [AddCommGroup F] [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem finite_isTruncated [Finite ι] [Finite V] [Finite E] (K : Finset F) (N : ℕ) :
    {q : Config ι F V E | IsTruncated K N q}.Finite := by
  have h1 : {n : V → ι → ℕ | ∀ v, n v ∈ {m : ι → ℕ | ∀ i, m i ∈ Set.Iic N}}.Finite :=
    Set.Finite.pi' fun _ ↦ Set.Finite.pi' fun _ ↦ Set.finite_Iic N
  have h2 : {l : E → F | ∀ e, l e ∈ (K : Set F)}.Finite :=
    Set.Finite.pi' fun _ ↦ K.finite_toSet
  exact h1.prod h2

omit [AddCommGroup F] [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- Truncations that finally contain every flux and every occupation finally contain every
configuration. -/
theorem eventually_isTruncated [Finite ι] [Finite V] [Finite E] {ν : Type*} {l : Filter ν}
    {K : ν → Finset F} {N : ν → ℕ} (hK : ∀ a, ∀ᶠ n in l, a ∈ K n) (hN : Tendsto N l atTop)
    (q : Config ι F V E) :
    ∀ᶠ n in l, IsTruncated (K n) (N n) q :=
  (eventually_all.mpr fun v ↦ eventually_all.mpr fun i ↦
    hN.eventually_ge_atTop (q.1 v i)).and (eventually_all.mpr fun e ↦ hK (q.2 e))

/-- **A truncation of the fluxes and occupations keeps the gauge invariance.** -/
theorem commute_gauge_truncated {m : V → Matter (charRep c) (Module.End ℂ (Fock ι))}
    {w : V → G → (ι → ℕ) → ℂ}
    (hm : ∀ v g, ((m v).charge g : Module.End ℂ (Fock ι)) = diagEnd (w v g)) (g : V → G)
    {H : Module.End ℂ (StateSpace ι F V E)}
    (hH : Commute ((fockSystem χ u hc Λ m).gauge g : Module.End ℂ (StateSpace ι F V E)) H)
    (K : Finset F) (N : ℕ) :
    Commute ((fockSystem χ u hc Λ m).gauge g : Module.End ℂ (StateSpace ι F V E))
      (cutoffEnd (configBasis ι F V E) (IsTruncated K N) * H *
        cutoffEnd (configBasis ι F V E) (IsTruncated K N)) := by
  have h1 : Commute ((fockSystem χ u hc Λ m).gauge g : Module.End ℂ (StateSpace ι F V E))
      (cutoffEnd (configBasis ι F V E) (IsTruncated K N)) :=
    (configBasis ι F V E).ext fun q ↦ by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, gauge_configBasis χ u hc Λ hm, map_smul,
        cutoffEnd_basis]
      split_ifs
      · exact gauge_configBasis χ u hc Λ hm g q
      · rw [map_zero, smul_zero]
  exact (h1.mul_right hH).mul_right h1

/-- **The dynamics of the truncated theory**, with the Hamiltonian `p H p` for the projection `p`
onto the configurations with at most `N` bosons in every mode and every flux in the finite set
`K`. -/
def truncatedFlow [Finite ι] {H : Module.End ℂ (StateSpace ι F V E)}
    (h : IsSelfAdjoint (operatorOn (toL2 (configBasis ι F V E)) H).closure) (K : Finset F)
    (N : ℕ) : UnitaryFlow ℓ²(Config ι F V E, ℂ) :=
  cutoffFlow (configBasis ι F V E) (IsTruncated K N) (basisInner_symm_of_isSelfAdjoint h)
    (exists_isL2Bounded_cutoff H (finite_isTruncated K N))

omit [AddCommGroup F] [DecidableEq V] [DecidableEq E] in
/-- **The truncated theories converge to the untruncated one**, for a Hamiltonian with self-adjoint
closure: when finally every flux belongs to `K_n`, and `N_n → ∞`, the evolutions of the bounded
Hamiltonians `p_n H p_n` converge to that of `H` for every state, uniformly for `|t| ≤ T`. -/
theorem tendstoUniformlyOn_truncatedFlow [Finite ι] {H : Module.End ℂ (StateSpace ι F V E)}
    (h : IsSelfAdjoint (operatorOn (toL2 (configBasis ι F V E)) H).closure) {ν : Type*}
    {l : Filter ν} {K : ν → Finset F} {N : ν → ℕ} (hK : ∀ a, ∀ᶠ n in l, a ∈ K n)
    (hN : Tendsto N l atTop) (ψ : ℓ²(Config ι F V E, ℂ)) (T : ℝ) :
    TendstoUniformlyOn (fun n t ↦ truncatedFlow h (K n) (N n) t ψ)
      (fun t ↦ UnitaryFlow.ofSelfAdjoint h t ψ) l (Set.Icc (-T) T) :=
  tendstoUniformlyOn_cutoffFlow h (isGeneratedBy_ofSelfAdjoint h)
    (fun n ↦ exists_isL2Bounded_cutoff H (finite_isTruncated (K n) (N n)))
    (eventually_isTruncated hK hN) ψ T

end Modes

/-! ### One mode at every vertex -/

/-- The phase of the matter: `n` bosons with the background charge `s` have the charge `n - s`. -/
theorem norm_chargeChar {ι : Type*} [Fintype ι] {q : ι → ℤ} {s : ℤ}
    (hχ : ∀ a g, ‖(χ a g : ℂ)‖ = 1) (g : G) (n : ι → ℕ) :
    ‖BosonMatter.chargeChar (χ (Multiplicative.ofAdd u)) q s g n‖ = 1 := by
  rw [BosonMatter.chargeChar, Units.val_zpow_eq_zpow_val, norm_zpow, hχ, one_zpow]

variable (s : V → ℤ) {P : Type*} [Fintype P]
  (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (f : E → F → ℝ) (W : V → ℕ → ℝ) (t : E → ℂ)
  (hloop : ∀ e, Λ.src e ≠ Λ.dst e)

/-- **The time evolution** `e^{-iτH}` of the theory with bosonic matter on the square-summable
states, for all energies and couplings. -/
def evolution : UnitaryFlow ℓ²(Config Unit F V E, ℂ) :=
  .ofSelfAdjoint (isSelfAdjoint_closure_hermitianHamiltonian u χ hc Λ s plaq β f W t hloop)

/-- The evolution solves the Schrödinger equation for all finite combinations of the product
states. -/
theorem isGeneratedBy_evolution :
    IsGeneratedBy (configBasis Unit F V E) (evolution χ u hc Λ s plaq β f W t hloop)
      (hermitianHamiltonian χ u hc Λ s plaq β f W t) :=
  isGeneratedBy_ofSelfAdjoint _

/-- **Uniqueness of the dynamics**: a strongly continuous unitary group that solves the Schrödinger
equation for the finite combinations of the product states is the time evolution. -/
theorem eq_evolution {U : UnitaryFlow ℓ²(Config Unit F V E, ℂ)}
    (hU : IsGeneratedBy (configBasis Unit F V E) U
      (hermitianHamiltonian χ u hc Λ s plaq β f W t)) :
    U = evolution χ u hc Λ s plaq β f W t hloop :=
  hU.eq_ofSelfAdjoint _

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem coe_charge_matter (v : V) (g : G) :
    ((BosonMatter.matter c (s v)).charge g : Module.End ℂ (Fock Unit)) =
      diagEnd (BosonMatter.chargeChar c 1 (s v) g) := rfl

/-- **The time evolution preserves the Hilbert space of every sector of static charges.** -/
theorem preserves_sectorL2_evolution (ρ : (V → G) →* ℂˣ) :
    (evolution χ u hc Λ s plaq β f W t hloop).Preserves
      ((system χ u hc Λ s).sectorL2 (configBasis Unit F V E) ρ) :=
  GaugeSystem.KogutSusskind.preserves_sectorL2 (K := couplings χ u hc Λ s plaq β f W t)
    (gauge_configBasis χ u hc Λ (coe_charge_matter s))
    (isSelfAdjoint_closure_hermitianHamiltonian u χ hc Λ s plaq β f W t hloop)
    (isGeneratedBy_evolution χ u hc Λ s plaq β f W t hloop) ρ

/-- **The time evolution preserves the physical Hilbert space.** -/
theorem preserves_physicalL2_evolution :
    (evolution χ u hc Λ s plaq β f W t hloop).Preserves
      ((system χ u hc Λ s).physicalL2 (configBasis Unit F V E)) :=
  preserves_sectorL2_evolution χ u hc Λ s plaq β f W t hloop 1

/-- **The time evolution commutes with the gauge transformations**, for unitary characters. -/
theorem gauge_evolution_apply (hχ : ∀ a g, ‖(χ a g : ℂ)‖ = 1) (g : V → G) (τ : ℝ)
    (ψ : ℓ²(Config Unit F V E, ℂ)) :
    extendL2 (configBasis Unit F V E) ((system χ u hc Λ s).gauge g : Module.End ℂ _)
        (evolution χ u hc Λ s plaq β f W t hloop τ ψ) =
      evolution χ u hc Λ s plaq β f W t hloop τ
        (extendL2 (configBasis Unit F V E) ((system χ u hc Λ s).gauge g : Module.End ℂ _) ψ) :=
  GaugeSystem.KogutSusskind.extendL2_gauge_apply_comm (K := couplings χ u hc Λ s plaq β f W t)
    (isSelfAdjoint_closure_hermitianHamiltonian u χ hc Λ s plaq β f W t hloop)
    (isGeneratedBy_evolution χ u hc Λ s plaq β f W t hloop)
    (GaugeSystem.isL2Bounded_gauge (gauge_configBasis χ u hc Λ (coe_charge_matter s))
      fun q ↦ norm_gaugePhase χ Λ (fun _ g n ↦ hc ▸ norm_chargeChar χ u hχ g n) hχ g q) τ ψ

/-- **Removal of the truncations**: the theories with at most `N_n` bosons at every vertex and the
fluxes of a finite set `K_n`, with the Hamiltonians `p_n H p_n`, converge to the untruncated theory
when finally every flux belongs to `K_n`, and `N_n → ∞`: the evolutions converge for every state,
uniformly for `|τ| ≤ T`, for all energies and couplings. -/
theorem tendstoUniformlyOn_truncated {ν : Type*} {l : Filter ν} {K : ν → Finset F} {N : ν → ℕ}
    (hK : ∀ a, ∀ᶠ n in l, a ∈ K n) (hN : Tendsto N l atTop) (ψ : ℓ²(Config Unit F V E, ℂ))
    (T : ℝ) :
    TendstoUniformlyOn (fun n τ ↦ truncatedFlow
        (isSelfAdjoint_closure_hermitianHamiltonian u χ hc Λ s plaq β f W t hloop)
        (K n) (N n) τ ψ)
      (fun τ ↦ evolution χ u hc Λ s plaq β f W t hloop τ ψ) l (Set.Icc (-T) T) :=
  tendstoUniformlyOn_truncatedFlow _ hK hN ψ T

end BoseMatter

end LGT

end
