/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.TruncatedU1.StrongCouplingSecondOrder
import LGTLean.Realization.NaiveFermion

/-!
# The Heisenberg exchange of compact electrodynamics with several flavours at strong coupling

For the Hamiltonian of `LGT.TruncatedU1.IsFluxFermionSystem.exists_norm_conj_mul_vacuumProj_sub_le`
with leading term `λ Σ_e E_e²`, restricted to the states without electric flux and with one fermion
at every vertex, the hops give the exchange of the flavours,
```
Σ_e (2 |t_e|² / λ) (Π_{xy} - 1),
```
and for two flavours, with `λ = g² / 2`, the Heisenberg Hamiltonian
`Σ_e (8 |t_e|² / g²) (S⃗_x · S⃗_y - 1/4)`, antiferromagnetic on every lattice and for all phases of
the `t_e` (`LGT.TruncatedU1.IsFluxFermionSystem.exists_norm_conj_sub_heisenberg_mul_le`). The error
is the one per vertex of the general theorem. These states are the vacuum of the electric field for
the background charge one at every vertex. A staggered mass that is an integer multiple of `λ` could
be put into the leading term, whose spectrum stays integer; here the masses are in the perturbation
and enter `J`.

Source of the model: arXiv:2304.05916v1, `eq:full_hamiltonian`; in its Gauss law
(`eq:gauss_operator`, `eq:gauss_phys`) this sector has, for two flavours, the static charges
`q_x = (-1)^x`. The source names the Heisenberg model as the second order of perturbation theory at
half filling (line 256 and lines 841–844) and prints neither a coefficient nor an error bound: the
coefficient and the constants are ours. Its magnetic term is `β_p = -g_mag / 4` for both
orientations of a plaquette, since a Wilson loop is here the trace over two flavours, plus a
constant.

**Scope restriction (truncation):** the flux takes finitely many values on every link. The constants
do not depend on the cutoff. See `docs/paper-gaps/truncated_u1_protection.tex`.

## Main results

* `LGT.TruncatedU1.isFluxFermionSystem_flavour` — fermions with several flavours.
* `LGT.TruncatedU1.fermionNumber_mul_singleOccupancy` — the states with one fermion at a vertex.
* `LGT.TruncatedU1.smul_flavourExchange_sub_one_mul` — the exchange as a product of spins.
* `LGT.TruncatedU1.IsFluxFermionSystem.exists_norm_conj_sub_heisenberg_mul_le` — **the Heisenberg
  Hamiltonian**.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace LGT

namespace TruncatedU1

open ManyBody PeriodicAverage GaugeSystem AbelianFlux FermionFock

section Flavours

variable {G : Type*} [Group G] {Φ : Type*} [Fintype Φ] [LinearOrder Φ] {V E : Type*}
  {X : E → Type*} {F : ∀ e, FluxLink ℂ (X e)}

/-- **Fermions with the flavours `Φ`**, all of the same charge, coupled to links with integer flux,
with any background charges, given by characters `χ_v`: for the charge `s_v` the character is
`c^{-s_v}`. -/
theorem isFluxFermionSystem_flavour (c : G →* ℂˣ) (χ : V → G →* ℂˣ)
    (hF : ∀ e, (F e).IsContractive) :
    IsFluxFermionSystem F (fun e ↦ diagonalLink Φ ((F e).gaugeLink c))
      (fun v ↦ basisMatter (scalarRep c Φ) (χ v)) fun _ ↦ parityOp Φ where
  isLinkVariable e :=
    { U := fun _ _ ↦ diagonal_apply ..
      Urev := fun _ _ ↦ diagonal_apply ..
      diagEnd_mem := fun φ ↦ (F e).diagEnd_mem_invariants c φ }
  isContractive := hF
  isJWString v := isJWString_basisMatter _ (χ v)
  isCAR v := isCAR_basisMatter _ (χ v)
  string _ o o' := by
    rw [diagEnd_single, diagEnd_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : o = o'
    · subst h
      simp
    · simp [h, Ne.symm h]
  ψdag v := basisMatter_ψdag_single_apply _ (χ v)

/-- A diagonal operator supported on the configurations with one fermion at `v` is fixed by the
number of fermions at `v`: so is the projection onto the states with one fermion everywhere. -/
theorem fermionNumber_mul_singleOccupancy [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E]
    [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] {Λ : Lattice V E} (c : G →* ℂˣ)
    (χ : V → G →* ℂˣ) (v : V) {f : (∀ e, X e) × (V → Finset Φ) → ℂ}
    (hf : ∀ q, f q ≠ 0 → #(q.2 v) = 1) :
    (configurationSystem Λ (fun e ↦ diagonalLink Φ ((F e).gaugeLink c))
      fun v ↦ basisMatter (scalarRep c Φ) (χ v)).fermionNumber (fun _ ↦ parityOp Φ) v *
        Matrix.diagonal f = Matrix.diagonal f := by
  have h1 : ∑ a, (basisMatter (scalarRep c Φ) (χ v)).ψdag a *
      (basisMatter (scalarRep c Φ) (χ v)).ψ a = diagEnd fun t : Finset Φ ↦ (t.card : ℂ) := by
    rw [← basisConj_sum_number, map_sum]
    simp only [basisMatter_ψ, basisMatter_ψdag, number, map_mul]
  rw [fermionNumber_eq fun v ↦ (isJWString_basisMatter (scalarRep c Φ) (χ v)).mul_self]
  refine (congrArg (fun K ↦ matterEmb _ v K * Matrix.diagonal f) h1).trans ?_
  rw [configurationSystem_matterEmb_diagEnd, diagonal_mul_diagonal]
  congr 1
  funext q
  by_cases h : f q = 0
  · rw [h, mul_zero]
  · rw [hf q h, Nat.cast_one, one_mul]

end Flavours

/-- **The Heisenberg exchange**: for two flavours and the electric energy `(g² / 2) Σ_e E_e²`, that
is `λ = g² / 2`, the exchange term `(2 |t|² / λ) (Π_{xy} - 1)` is
`(8 |t|² / g²) (S⃗_x · S⃗_y - 1/4)` on the states with one fermion at every vertex. -/
theorem smul_flavourExchange_sub_one_mul {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    {ι : Type*} {cd c : ι × Fin 2 → 𝒜} {B : 𝒜} (hN : ∀ v, siteNumber cd c v * B = B) (r g : ℝ)
    (x y : ι) :
    (2 * r ^ 2 / (g ^ 2 / 2)) • ((flavourExchange cd c x y - 1) * B) =
      (8 * r ^ 2 / g ^ 2) • ((spinDot cd c x y - algebraMap ℂ 𝒜 (1 / 4)) * B) := by
  have h1 : (flavourExchange cd c x y - 1) * B =
      (2 : ℝ) • ((spinDot cd c x y - algebraMap ℂ 𝒜 (1 / 4)) * B) := by
    rw [flavourExchange_two, sub_mul, add_mul, smul_mul_assoc, smul_mul_assoc, mul_assoc _ _ B, hN,
      hN, one_mul, sub_mul, ← Algebra.smul_def, ← Complex.coe_smul, Complex.ofReal_ofNat]
    module
  rw [h1, smul_smul]
  congr 1
  ring

namespace IsFluxFermionSystem

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ}
  {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {X : E → Type*} [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] {XM : V → Type*}
  [∀ v, Fintype (XM v)] [∀ v, DecidableEq (XM v)] {F : ∀ e, FluxLink ℂ (X e)}
  {link : ∀ e, GaugeLink D (Module.End ℂ (X e →₀ ℂ))}
  {matter : ∀ v, Matter D (Module.End ℂ (XM v →₀ ℂ))} {τ : ∀ v, Module.End ℂ (XM v →₀ ℂ)}

/-- The gauge system on the matrices of the configurations. -/
local notation "𝕊" => configurationSystem Λ link matter

/-- **The Heisenberg Hamiltonian at strong coupling**: for two flavours with the Hamiltonian
```
H = (g² / 2) Σ_e E_e² + Σ_v M_v + Σ_p β_p W(p) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)
```
on any finite lattice without loops whose plaquettes follow no link twice and have at least two
links, and with `J`, `λ₁` as in
`LGT.TruncatedU1.IsFluxFermionSystem.exists_norm_conj_mul_vacuumProj_sub_le` and `g² / 2 ≥ m λ₁`,
there is a unitary `Y` such that on every operator `B` with values in the states without flux and
with one fermion at every vertex `Y H Y*` is
```
Σ_v M_v + Σ_e (8 |t_e|² / g²) (S⃗_x · S⃗_y - 1/4)
  - (2 / g²) Σ_{p, p'} (β_p β_{p'} / |p'|) W(p) W(p')
```
up to `|V| (2^{-m} · 2 J + (5 / 8) m (2 λ₁ / g²)² J) ‖B‖`. Source of the model: arXiv:2304.05916v1,
`eq:full_hamiltonian`, where the coefficient is not given. -/
theorem exists_norm_conj_sub_heisenberg_mul_le (hS : IsFluxFermionSystem F link matter τ)
    {P : Type*} [Fintype P] {M : ∀ v, Module.End ℂ (XM v →₀ ℂ)}
    {hM : ∀ v, M v ∈ (matter v).invariants} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}
    {t : E → ℂ} {ρ : P → P} (hρ : (𝕊).IsOrientationReversal plaq β ρ)
    (hMτ : ∀ v, Commute (τ v) (M v)) (hMs : ∀ v, IsSelfAdjoint ((𝕊).matterEmb v (M v)))
    (hU : ∀ e, (F e).IsUnitaryAtZero) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hcard : ∀ p, #(plaq p).2.links = (plaq p).2.length) (hlen : ∀ p, 2 ≤ (plaq p).2.length)
    {d p l : ℕ} {μ β₀ t₀ : ℝ≥0} (hd : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ d)
    (hp : ∀ x, #{q | x ∈ (plaq q).2.vertices} ≤ p) (hsz : ∀ q, #(plaq q).2.vertices ≤ l)
    (hμ : ∀ v, ‖(𝕊).matterEmb v (M v)‖ ≤ μ) (hβ : ∀ q, ‖β q‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ t₀)
    {κ₀ κ' g J : ℝ} {m : ℕ} (hJ : J = couplingStrength d p l 0 0 2 0 μ β₀ t₀ 0 κ₀)
    (hg : g ≠ 0) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hm : 0 < m)
    (hlam : m * energyScale J κ₀ κ' ≤ g ^ 2 / 2) :
    ∃ Y ∈ unitary (Matrix ((∀ e, X e) × (∀ v, XM v)) ((∀ e, X e) × (∀ v, XM v)) ℂ), ∀ B,
      vacuumProj _ F * B = B → (∀ v, (𝕊).fermionNumber τ v * B = B) →
      ‖(Y * (hS.hamiltonian Λ (fun e x ↦ g ^ 2 / 2 * ((F e).flux x : ℝ) ^ 2) M hM plaq β
            t).fermionicHamiltonian τ * star Y -
          (∑ v, (𝕊).matterEmb v (M v) + ∑ e, (8 * ‖t e‖ ^ 2 / g ^ 2) •
              (spinDot (fun i : V × Fin 2 ↦ (𝕊).jwCreation τ i.1 i.2)
                (fun i ↦ (𝕊).jwAnnihilation τ i.1 i.2) (Λ.src e) (Λ.dst e) -
                  algebraMap ℂ _ (1 / 4)) -
            (g ^ 2 / 2)⁻¹ • ∑ q : P × P with (plaq q.1).2.flow + (plaq q.2).2.flow = 0,
              (β q.1 * β q.2 / (plaq q.2).2.length) •
                ((𝕊).wilsonLoop (plaq q.1).2 * (𝕊).wilsonLoop (plaq q.2).2))) * B‖ ≤
        Fintype.card V * ((1 / 2) ^ m * (2 * J) +
          5 / 8 * m * (energyScale J κ₀ κ' / (g ^ 2 / 2)) ^ 2 * J) * ‖B‖ := by
  obtain ⟨Y, hY, h1⟩ := hS.exists_norm_conj_sub_exchange_mul_le (hM := hM) hρ hMτ hMs hU hloop
    hcard hlen hd hp hsz hμ hβ ht (by rwa [Fintype.card_fin]) (by positivity : 0 < g ^ 2 / 2) hκ'
    hκ hm hlam
  refine ⟨Y, hY, fun B hB hN ↦ (Eq.trans_le (congrArg _ ?_) (h1 B hB hN))⟩
  rw [sub_mul, sub_mul _ _ B, sub_mul, add_mul, sub_mul _ _ B, add_mul _ _ B,
    sum_mul (univ : Finset E), sum_mul (univ : Finset E)]
  congr 3
  refine sum_congr rfl fun e _ ↦ ?_
  rw [smul_mul_assoc, smul_mul_assoc]
  exact (smul_flavourExchange_sub_one_mul hN ‖t e‖ g _ _).symm

end IsFluxFermionSystem

end TruncatedU1

end LGT
