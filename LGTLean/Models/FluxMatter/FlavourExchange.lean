/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FluxVacuum

/-!
# The Heisenberg exchange of compact electrodynamics with several flavours, without a flux cutoff

Compact electrodynamics on a finite lattice with fermions of several flavours has the Hamiltonian
```
H = λ Σ_e E_e² + Σ_v M_v + Σ_p β_p W(p) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)
```
on the square-summable functions of the integer electric fluxes of the links and of the occupations
of the vertices (`LGT.FluxMatter.flavourSystem`). The electric energy is unbounded, and `H` is its
sum with a bounded operator. At strong coupling, on the states without electric flux, `H` is
unitarily equivalent to the effective Hamiltonian of second order in `1/λ`, up to an error per
vertex (`LGT.FluxMatter.exists_unitary_flavour_effective`). On the states with one fermion at every
vertex the hops give the exchange of the flavours, and for two flavours and `λ = g² / 2` the
Heisenberg Hamiltonian `Σ_e (8 |t_e|² / g²) (S⃗_x · S⃗_y - 1/4)`
(`LGT.FluxMatter.exists_unitary_heisenberg`). The constants are those of the theory with a cutoff of
the flux (`LGTLean/Models/TruncatedU1/FlavourExchange.lean`).

Source of the model: arXiv:2304.05916v1, `eq:full_hamiltonian`; in its Gauss law
(`eq:gauss_operator`, `eq:gauss_phys`) the sector with one fermion at every vertex and no flux has,
for two flavours, the static charges `q_x = (-1)^x`. The source names the Heisenberg model as the
second order of perturbation theory at half filling (line 256 and lines 841–844) and prints neither
a coefficient nor an error bound: the coefficient and the constants are ours.

## Main definitions

* `LGT.FluxMatter.flavourSystem` — the gauge system.
* `LGT.FluxMatter.flavourHamiltonian` — the Hamiltonian, a partially defined operator.

## Main results

* `LGT.FluxMatter.exists_unitary_flavour_effective` — the effective Hamiltonian of second order.
* `LGT.FluxMatter.exists_unitary_flavour_exchange` — the exchange of the flavours.
* `LGT.FluxMatter.exists_unitary_heisenberg` — **the Heisenberg Hamiltonian**.
* `LGT.FluxMatter.flavour_fermionNumber_ketL2` — the number of fermions of a configuration.
-/

open Finset ManyBody
open scoped lp NNReal

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux FermionFock PeriodicAverage GaugeSystem

section Flavours

variable {G : Type*} [Group G] {Φ : Type*} [Fintype Φ] [LinearOrder Φ] {V E : Type*}
  [LinearOrder V] [DecidableEq E] (Λ : Lattice V E) (c : G →* Circle) (χ : V → G →* ℂˣ)

variable (V E Φ) in
/-- The square-summable functions of the fluxes of the links and the occupations of the vertices. -/
abbrev FlavourSpace : Type _ := ℓ²((E → ℤ) × (V → Finset Φ), ℂ)

/-- **Compact electrodynamics with the flavours `Φ`** without a cutoff of the flux: the gauge system
on the square-summable functions of the integer fluxes and of the occupations, for a unitary
character `c` of the gauge group, the charge of the fermions, and background charges given by the
characters `χ_v`. -/
def flavourSystem : GaugeSystem Λ (scalarRep (Circle.toUnits.comp c) Φ)
    (fun _ ↦ ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ)) (fun _ ↦ Module.End ℂ (Finset Φ →₀ ℂ))
    (FlavourSpace Φ V E →L[ℂ] FlavourSpace Φ V E) :=
  squareSummableSystem Λ (fun _ ↦ diagonalLink Φ (integerSquareSummableLink c))
    (fun v ↦ basisMatter (scalarRep (Circle.toUnits.comp c) Φ) (χ v)) fun _ ↦ finiteRep (Finset Φ)

/-- The gauge system of the theory. -/
local notation "𝕊" => flavourSystem (Φ := Φ) Λ c χ

/-- The parity of the fermions at a vertex. -/
local notation "τ₀" => fun _ : V ↦ parityOp Φ

variable {Λ χ}

/-- **The number of fermions** at `v` in a configuration. -/
theorem flavour_fermionNumber_ketL2 [Fintype V] (v : V) (q : (E → ℤ) × (V → Finset Φ)) :
    (𝕊).fermionNumber τ₀ v (ketL2 q) = (#(q.2 v) : ℂ) • ketL2 q := by
  have h1 : ∑ a, (basisMatter (scalarRep (Circle.toUnits.comp c) Φ) (χ v)).ψdag a *
      (basisMatter (scalarRep (Circle.toUnits.comp c) Φ) (χ v)).ψ a =
        diagEnd fun t : Finset Φ ↦ (t.card : ℂ) := by
    rw [← basisConj_sum_number, map_sum]
    simp only [basisMatter_ψ, basisMatter_ψdag, number, map_mul]
  rw [fermionNumber_eq fun v ↦ (isJWString_basisMatter
    (scalarRep (Circle.toUnits.comp c) Φ) (χ v)).mul_self]
  exact (congrArg (fun K ↦ (𝕊).matterEmb v K (ketL2 q)) h1).trans
    (Coordinate.op_ketL2_eq_smul _ (finiteRep_ketL2_eq_smul ((diagEnd_single _ _ _).trans <| by
      rw [mul_one, Finsupp.smul_single_one]
      rfl)))

/-- The electric vacuum of the theory. -/
theorem isElectricVacuum_flavourSystem [Fintype E] : (𝕊).IsElectricVacuum
    (ShiftsFluxOperator fun (_ : E) (l : ℤ) ↦ l) (fun _ ↦ translation 1)
    (fun _ ↦ star (translation 1)) (fluxVacuumProj (fun (_ : E) (l : ℤ) ↦ l) _)
    (fluxResolvent (fun (_ : E) (l : ℤ) ↦ l) _) :=
  isElectricVacuum_squareSummableSystem fun _ ↦ isFluxLinkOperator_integer c

theorem isLinkEvolution_flavourSystem [Fintype E] :
    (𝕊).IsLinkEvolution (fluxFlow (fun (_ : E) (l : ℤ) ↦ l) _) :=
  isLinkEvolution_squareSummableSystem

theorem isContractiveFermionSystem_flavourSystem : (𝕊).IsContractiveFermionSystem τ₀ :=
  isContractiveFermionSystem_squareSummableSystem (fun _ ↦ isFluxLinkOperator_integer c)
    fun v ↦ isFermionRepresentation_basisMatter _ (χ v)

variable [Fintype V] [Fintype E] {P : Type*} [Fintype P]
  {mass : V → Module.End ℂ (Finset Φ →₀ ℂ)}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {ρ : P → P}

variable (Λ χ) in
/-- **The Hamiltonian** `λ Σ_e E_e² + Σ_v M_v + Σ_p β_p W(p) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)` with
the domain of the electric energy. -/
def flavourHamiltonian (lam : ℝ) (mass : V → Module.End ℂ (Finset Φ →₀ ℂ))
    (hmass : ∀ v, mass v ∈ (basisMatter (scalarRep (Circle.toUnits.comp c) Φ) (χ v)).invariants)
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ) :
    FlavourSpace Φ V E →ₗ.[ℂ] FlavourSpace Φ V E :=
  ((((𝕊).strongCouplingTerms mass hmass plaq β t).fermionicHamiltonian τ₀ :
      FlavourSpace Φ V E →L[ℂ] FlavourSpace Φ V E) :
    FlavourSpace Φ V E →ₗ[ℂ] FlavourSpace Φ V E) +ᵥ ((lam : ℂ) • diagonalOperator fun q ↦
      (electricEnergy (fun (_ : E) (l : ℤ) ↦ l) q : ℝ))

variable (Φ V E) in
/-- The projection onto the states without electric flux. -/
abbrev noFluxProj : FlavourSpace Φ V E →L[ℂ] FlavourSpace Φ V E :=
  fluxVacuumProj (fun (_ : E) (l : ℤ) ↦ l) (V → Finset Φ)

variable {hmass : ∀ v,
  mass v ∈ (basisMatter (scalarRep (Circle.toUnits.comp c) Φ) (χ v)).invariants}

/-- **The effective Hamiltonian at strong coupling on the states without electric flux**, for
compact electrodynamics with several flavours and no cutoff of the flux, to second order. The
lattice is finite without loops, and its plaquettes follow no link twice and have at least two
links. With `N_f` flavours, `0 ≤ κ' < κ₀`, `m ≥ 1`,
`J = 2 d e^{2 κ₀} N_f t + e^{κ₀} μ + p e^{l κ₀} N_f β`, `λ₁ = 60 π e^{-κ'} J / (κ₀ - κ')` and
`λ ≥ m λ₁`, there are a unitary `Y` and a bounded `T` with `H Y* P = Y* T` and
```
‖T - (Σ_v M_v - λ⁻¹ (Σ_e |t_e|² (N_x + N_y - 2 Π_{xy})
    + Σ_{p, p'} (β_p β_{p'} / |p'|) W(p) W(p'))) P‖ ≤ |V| (2^{-m} · 2 J + (5 / 8) m (λ₁ / λ)² J).
```
The identity `H Y* P = Y* T` is stated with the graph of `H`, and contains that the image of `Y* P`
is in the domain of the electric energy. -/
theorem exists_unitary_flavour_effective (hρ : (𝕊).IsOrientationReversal plaq β ρ)
    (hMτ : ∀ v, Commute (parityOp Φ) (mass v))
    (hMs : ∀ v, IsSelfAdjoint ((𝕊).matterEmb v (mass v))) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hcard : ∀ p, #(plaq p).2.links = (plaq p).2.length) (hlen : ∀ p, 2 ≤ (plaq p).2.length)
    {d p l : ℕ} {μ β₀ t₀ : ℝ≥0} (hd : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ d)
    (hp : ∀ x, #{q | x ∈ (plaq q).2.vertices} ≤ p) (hsz : ∀ q, #(plaq q).2.vertices ≤ l)
    (hμ : ∀ v, ‖(𝕊).matterEmb v (mass v)‖ ≤ μ) (hβ : ∀ q, ‖β q‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ t₀)
    {κ₀ κ' lam J : ℝ} {m : ℕ}
    (hJ : J = couplingStrength d p l 0 0 (Fintype.card Φ) 0 μ β₀ t₀ 0 κ₀)
    (hl : 0 < lam) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hm : 0 < m)
    (hlam : m * energyScale J κ₀ κ' ≤ lam) :
    ∃ Y ∈ unitary (FlavourSpace Φ V E →L[ℂ] FlavourSpace Φ V E),
      ∃ T : FlavourSpace Φ V E →L[ℂ] FlavourSpace Φ V E,
        (∀ x, (star Y (noFluxProj Φ V E x), star Y (T x)) ∈
          (flavourHamiltonian Λ c χ lam mass hmass plaq β t).graph) ∧
        ‖T - (∑ v, (𝕊).matterEmb v (mass v) - lam⁻¹ • (𝕊).vacuumExchange τ₀ plaq β t) *
            noFluxProj Φ V E‖ ≤
          Fintype.card V * ((1 / 2) ^ m * (2 * J) +
            5 / 8 * m * (energyScale J κ₀ κ' / lam) ^ 2 * J) := by
  obtain ⟨Y, hY, -, T, hT, hg⟩ := (isElectricVacuum_flavourSystem c).exists_unitary_effective
    (S := 𝕊) (hmass := hmass) (isContractiveFermionSystem_flavourSystem c)
    (fun v ↦ isCAR_basisMatter _ (χ v)) (isLinkEvolution_flavourSystem c) fluxFlow_two_pi
    isReducedResolventOf_fluxFlow isSelfAdjoint_fluxVacuumProj hρ hMτ hMs hloop hcard hlen hd hp hsz
    hμ hβ ht hJ hl hκ' hκ hm hlam
  rw [generator_diagonalFlow] at hg
  exact ⟨Y, hY, T, hg, hT⟩

/-- **The exchange of the flavours**: on every operator `B` with values in the states without flux
and with one fermion at every vertex the operator `T` of
`LGT.FluxMatter.exists_unitary_flavour_effective` is
```
Σ_v M_v + Σ_e (2 |t_e|² / λ) (Π_{xy} - 1) - λ⁻¹ Σ_{p, p'} (β_p β_{p'} / |p'|) W(p) W(p')
```
up to `|V| (2^{-m} · 2 J + (5 / 8) m (λ₁ / λ)² J) ‖B‖`, where `Π_{xy}` exchanges the flavours of the
fermions at `x` and `y`. -/
theorem exists_unitary_flavour_exchange (hρ : (𝕊).IsOrientationReversal plaq β ρ)
    (hMτ : ∀ v, Commute (parityOp Φ) (mass v))
    (hMs : ∀ v, IsSelfAdjoint ((𝕊).matterEmb v (mass v))) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hcard : ∀ p, #(plaq p).2.links = (plaq p).2.length) (hlen : ∀ p, 2 ≤ (plaq p).2.length)
    {d p l : ℕ} {μ β₀ t₀ : ℝ≥0} (hd : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ d)
    (hp : ∀ x, #{q | x ∈ (plaq q).2.vertices} ≤ p) (hsz : ∀ q, #(plaq q).2.vertices ≤ l)
    (hμ : ∀ v, ‖(𝕊).matterEmb v (mass v)‖ ≤ μ) (hβ : ∀ q, ‖β q‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ t₀)
    {κ₀ κ' lam J : ℝ} {m : ℕ}
    (hJ : J = couplingStrength d p l 0 0 (Fintype.card Φ) 0 μ β₀ t₀ 0 κ₀)
    (hl : 0 < lam) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hm : 0 < m)
    (hlam : m * energyScale J κ₀ κ' ≤ lam) :
    ∃ Y ∈ unitary (FlavourSpace Φ V E →L[ℂ] FlavourSpace Φ V E),
      ∃ T : FlavourSpace Φ V E →L[ℂ] FlavourSpace Φ V E,
        (∀ x, (star Y (noFluxProj Φ V E x), star Y (T x)) ∈
          (flavourHamiltonian Λ c χ lam mass hmass plaq β t).graph) ∧
        ∀ B, noFluxProj Φ V E * B = B → (∀ v, (𝕊).fermionNumber τ₀ v * B = B) →
          ‖(T - (∑ v, (𝕊).matterEmb v (mass v) + ∑ e, (2 * ‖t e‖ ^ 2 / lam) •
                ((𝕊).fermionExchange τ₀ (Λ.src e) (Λ.dst e) - 1) -
              lam⁻¹ • ∑ q : P × P with (plaq q.1).2.flow + (plaq q.2).2.flow = 0,
                (β q.1 * β q.2 / (plaq q.2).2.length) •
                  ((𝕊).wilsonLoop (plaq q.1).2 * (𝕊).wilsonLoop (plaq q.2).2))) * B‖ ≤
            Fintype.card V * ((1 / 2) ^ m * (2 * J) +
              5 / 8 * m * (energyScale J κ₀ κ' / lam) ^ 2 * J) * ‖B‖ := by
  obtain ⟨Y, hY, T, hg, hT⟩ := exists_unitary_flavour_effective c (hmass := hmass) hρ hMτ hMs hloop
    hcard hlen hd hp hsz hμ hβ ht hJ hl hκ' hκ hm hlam
  exact ⟨Y, hY, T, hg, fun B hB hN ↦ norm_sub_exchange_mul_le hl.ne' hT hB hN⟩

end Flavours

/-! ### Two flavours -/

section Heisenberg

variable {G : Type*} [Group G] {V E : Type*} [LinearOrder V] [DecidableEq E] {Λ : Lattice V E}
  (c : G →* Circle) {χ : V → G →* ℂˣ} [Fintype V] [Fintype E] {P : Type*} [Fintype P]
  {mass : V → Module.End ℂ (Finset (Fin 2) →₀ ℂ)} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}
  {t : E → ℂ} {ρ : P → P}
  {hmass : ∀ v, mass v ∈
    (basisMatter (scalarRep (Circle.toUnits.comp c) (Fin 2)) (χ v)).invariants}

/-- The gauge system of the theory with two flavours. -/
local notation "𝕊" => flavourSystem (Φ := Fin 2) Λ c χ

/-- The parity of the fermions at a vertex. -/
local notation "τ₀" => fun _ : V ↦ parityOp (Fin 2)

-- The two instances of decidable equality on `Fin 2` are compared by unfolding the linear order.
set_option maxRecDepth 2000 in
/-- **The Heisenberg Hamiltonian at strong coupling without a cutoff of the electric flux**: for
compact electrodynamics with two flavours and the electric energy `(g² / 2) Σ_e E_e²`, with `J`,
`λ₁` as in `LGT.FluxMatter.exists_unitary_flavour_effective` and `g² / 2 ≥ m λ₁`, there are a
unitary `Y` and a bounded `T` with `H Y* P = Y* T`, `P` the projection onto the states without
flux, and on every operator `B` with values in the states without flux and with one fermion at every
vertex `T` is
```
Σ_v M_v + Σ_e (8 |t_e|² / g²) (S⃗_x · S⃗_y - 1/4)
  - (2 / g²) Σ_{p, p'} (β_p β_{p'} / |p'|) W(p) W(p')
```
up to `|V| (2^{-m} · 2 J + (5 / 8) m (2 λ₁ / g²)² J) ‖B‖`. Source of the model: arXiv:2304.05916v1,
`eq:full_hamiltonian`, where the coefficient is not given. -/
theorem exists_unitary_heisenberg (hρ : (𝕊).IsOrientationReversal plaq β ρ)
    (hMτ : ∀ v, Commute (parityOp (Fin 2)) (mass v))
    (hMs : ∀ v, IsSelfAdjoint ((𝕊).matterEmb v (mass v))) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hcard : ∀ p, #(plaq p).2.links = (plaq p).2.length) (hlen : ∀ p, 2 ≤ (plaq p).2.length)
    {d p l : ℕ} {μ β₀ t₀ : ℝ≥0} (hd : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ d)
    (hp : ∀ x, #{q | x ∈ (plaq q).2.vertices} ≤ p) (hsz : ∀ q, #(plaq q).2.vertices ≤ l)
    (hμ : ∀ v, ‖(𝕊).matterEmb v (mass v)‖ ≤ μ) (hβ : ∀ q, ‖β q‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ t₀)
    {κ₀ κ' g J : ℝ} {m : ℕ} (hJ : J = couplingStrength d p l 0 0 2 0 μ β₀ t₀ 0 κ₀)
    (hg : g ≠ 0) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hm : 0 < m)
    (hlam : m * energyScale J κ₀ κ' ≤ g ^ 2 / 2) :
    ∃ Y ∈ unitary (FlavourSpace (Fin 2) V E →L[ℂ] FlavourSpace (Fin 2) V E),
      ∃ T : FlavourSpace (Fin 2) V E →L[ℂ] FlavourSpace (Fin 2) V E,
        (∀ x, (star Y (noFluxProj (Fin 2) V E x), star Y (T x)) ∈
          (flavourHamiltonian Λ c χ (g ^ 2 / 2) mass hmass plaq β t).graph) ∧
        ∀ B, noFluxProj (Fin 2) V E * B = B → (∀ v, (𝕊).fermionNumber τ₀ v * B = B) →
          ‖(T - (∑ v, (𝕊).matterEmb v (mass v) + ∑ e, (8 * ‖t e‖ ^ 2 / g ^ 2) •
                (spinDot (fun i : V × Fin 2 ↦ (𝕊).jwCreation τ₀ i.1 i.2)
                  (fun i ↦ (𝕊).jwAnnihilation τ₀ i.1 i.2) (Λ.src e) (Λ.dst e) -
                    algebraMap ℂ _ (1 / 4)) -
              (g ^ 2 / 2)⁻¹ • ∑ q : P × P with (plaq q.1).2.flow + (plaq q.2).2.flow = 0,
                (β q.1 * β q.2 / (plaq q.2).2.length) •
                  ((𝕊).wilsonLoop (plaq q.1).2 * (𝕊).wilsonLoop (plaq q.2).2))) * B‖ ≤
            Fintype.card V * ((1 / 2) ^ m * (2 * J) +
              5 / 8 * m * (energyScale J κ₀ κ' / (g ^ 2 / 2)) ^ 2 * J) * ‖B‖ := by
  obtain ⟨Y, hY, T, hG, hT⟩ := exists_unitary_flavour_effective c (hmass := hmass) hρ hMτ hMs hloop
    hcard hlen hd hp hsz hμ hβ ht (by rwa [Fintype.card_fin]) (by positivity : 0 < g ^ 2 / 2) hκ'
    hκ hm hlam
  exact ⟨Y, hY, T, hG, fun B hB hN ↦ norm_sub_heisenberg_mul_le hg hT hB hN⟩

end Heisenberg

end FluxMatter

end LGT
