/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StrongCouplingU1
import LGTLean.Examples.U1Square
import LGTLean.Gauge.Lattices.SquareTorusBridgeless

/-!
# The strong-coupling gap of compact QED

In the strong-coupling limit the Kogut–Susskind Hamiltonian of compact QED reduces to its
electric part `H_E = g²/2 Σ_e E_e²`, diagonal in the flux basis. Without charges the Gauss law
requires the flux to be divergence free, so the energies are `g²/2 Σ_e l_e²` over the
divergence-free integer fluxes `l`; the vacuum of no flux is the unique ground state. The lowest
excitation is a closed flux line, and on the `L × L` square torus with `L ≥ 4` the shortest one
is the boundary of a plaquette, `W_p |Ω⟩`, of energy `4 · g²/2 = 2g²`: the strong-coupling gap,
the mass of the lightest glueball, is `2g²`.

The theory is that of `LGT.StrongCouplingU1`, compact QED with integer flux and hard-core matter,
without background charges. The source disregards the matter; its pure gauge theory is the sector
without charges, the states that satisfy the Gauss law with no vertex occupied, on which the
Gauss law reads `div E = 0`.

On any finite lattice this file proves:

* the eigenvalues of `H_E` with an eigenvector in the sector without charges are exactly
  `g²/2 Σ_e l_e²` over the divergence-free integer fluxes `l`;
* for `g² ≠ 0` the vacuum is the unique state of the sector annihilated by `H_E`;
* the Wilson loop of a closed path that follows no link twice, applied to the vacuum, is in the
  sector, with energy `g²/2` times its length.

On the square torus, where `H_E` is the Hamiltonian of `LGT.U1Square` at vanishing plaquette,
mass and hopping couplings, every energy other than `0` is `g²/2 · n` with `n ≥ 4`
(`LGT.four_le_sum_sq_of_isDivergenceFree`), and the plaquette excitation attains `n = 4`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 1075–1132: the
strong-coupling limit `H_E ≡ H_0` (lines 1078–1081), the no-charge vacuum with no electric field
(lines 1095–1104), `L² U |0⟩ = U |0⟩` for compact QED (lines 1116–1119), and "if we have `N`
links with a single excitation, the energy of the state (in zeroth order) will be `N g²/2 C₂`"
(lines 1131–1132); the plaquette operator is that of arXiv:1409.3085v2, `mag` (lines 387–390).
The gap `2g²` of the plaquette excitation is that of Kogut and Susskind, Phys. Rev. D 11 (1975)
395, which is not available here.

**Scope restriction (square torus, `L ≥ 4`):** the source describes the strong-coupling
spectrum on the infinite lattice. The spectrum and the ground state are formalized on every
finite lattice, the gap `2g²` on the `L × L` square torus with `L ≥ 4`; for `L ≤ 3` a flux line
winding around the torus has fewer than four links and the gap is smaller. See
`docs/paper-gaps/zcr16_u1_strong_coupling_gap.tex`.

## Main definitions

* `LGT.StrongCouplingU1.noChargeSector` — the states satisfying the Gauss law without charges.
* `LGT.StrongCouplingU1.vacuum` — the strong-coupling vacuum, no flux and no particles.

## Main results

* `LGT.StrongCouplingU1.mem_noChargeSector_iff` — the sector is spanned by the product states
  of divergence-free fluxes with no vertex occupied.
* `LGT.StrongCouplingU1.exists_eigenvector_iff` — the spectrum of `H_E` on the sector.
* `LGT.StrongCouplingU1.electric_eq_zero_iff` — the vacuum is the unique ground state.
* `LGT.StrongCouplingU1.electric_wilsonLoop_vacuum` — a closed flux line and its energy.
* `LGT.StrongCouplingU1.hamiltonian_zero` — the strong-coupling limit of the theory on the torus.
* `LGT.StrongCouplingU1.strongCoupling_plaquette` — the plaquette excitation, of energy `2g²`.
* `LGT.StrongCouplingU1.strongCoupling_gap`, `LGT.StrongCouplingU1.isLeast_strongCoupling_gap`
  — for `L ≥ 4` every excited energy is `g²/2 · n` with `n ≥ 4`, and the gap is exactly `2g²`.
-/

noncomputable section

namespace LGT

namespace StrongCouplingU1

open AbelianFlux FluxMatter HardCoreBoson

variable {G : Type*} [Group G] (c : G →* ℂˣ) {V E : Type*} [DecidableEq V] [DecidableEq E]
  [Fintype E] (Λ : Lattice V E)

/-- **The sector without charges**: the states that satisfy the Gauss law of the theory without
background charges and in which no vertex is occupied. On it the Gauss law reads `div E = 0`,
that of the pure gauge theory of arXiv:1503.02312v2, lines 1095–1104, which disregards the
matter. -/
def noChargeSector : Submodule ℂ (StateSpace ℂ ℤ V E) :=
  ⨅ v, LinearMap.ker (gaussOp c Λ 0 v) ⊓
    LinearMap.ker ((system c Λ 0).matterEmb v (number ℂ))

variable (V E) in
/-- **The strong-coupling vacuum** `|Ω⟩`: no flux on any link and no particle on any vertex.
Source: arXiv:1503.02312v2, lines 1095–1104. -/
def vacuum : StateSpace ℂ ℤ V E :=
  basisState (fun _ ↦ false) 0

/-- The product basis of the theory. -/
abbrev fluxBasis [Finite V] := tensorBasisBasis ℂ (fun _ : V ↦ Bool) (fun _ : E ↦ ℤ)

/-- **The sector without charges is spanned by the divergence-free fluxes**: a state is in it
exactly when its coefficients vanish on every product state with an occupied vertex or a flux
that is not divergence free. -/
theorem mem_noChargeSector_iff [Finite V] (ψ : StateSpace ℂ ℤ V E) :
    ψ ∈ noChargeSector c Λ ↔
      ∀ p, ¬ (p.1 = (fun _ ↦ false) ∧ Λ.IsDivergenceFree p.2) →
        (fluxBasis (V := V)).repr ψ p = 0 := by
  have hG := fun v ↦ fluxBasis.apply_eq_zero_iff_of_apply_eq_smul (gaussOp c Λ 0 v)
    (fun p ↦ ((gaussCharge Λ 0 p.2 v - if p.1 v then 1 else 0 : ℤ) : ℂ))
    (fun p ↦ by rw [tensorBasisBasis_apply]; exact gaussOp_tensorBasis c Λ 0 v p.1 p.2) ψ
  have hN := fun v ↦ fluxBasis.apply_eq_zero_iff_of_apply_eq_smul
    ((system c Λ 0).matterEmb v (number ℂ)) (fun p ↦ if p.1 v then 1 else 0)
    (fun p ↦ by rw [tensorBasisBasis_apply]; exact number_tensorBasis _ _ _ Λ 0 v p.1 p.2) ψ
  simp only [noChargeSector, Submodule.mem_iInf, Submodule.mem_inf, LinearMap.mem_ker, hG, hN]
  constructor
  · intro h p hp
    by_contra h0
    refine hp ⟨funext fun v ↦ ?_, fun v ↦ ?_⟩
    · have := ((h v).2 p).resolve_right h0
      simpa using this
    · have h1 := ((h v).1 p).resolve_right h0
      have h2 := ((h v).2 p).resolve_right h0
      have h3 : p.1 v = false := by simpa using h2
      rw [Int.cast_eq_zero] at h1
      simpa [gaussCharge, h3] using h1
  · intro h v
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩ <;>
    · by_cases hp : p.1 = (fun _ ↦ false) ∧ Λ.IsDivergenceFree p.2
      · left
        simp [gaussCharge, hp.1, hp.2 v]
      · exact Or.inr (h p hp)

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
theorem basisState_eq [Finite V] [Finite E] (occ : V → Bool) (l : E → ℤ) :
    basisState occ l = tensorBasisBasis ℂ (fun _ : V ↦ Bool) (fun _ : E ↦ ℤ) (occ, l) := by
  rw [tensorBasisBasis_apply]

theorem basis_mem_noChargeSector [Finite V] {l : E → ℤ} (hl : Λ.IsDivergenceFree l) :
    basisState (fun _ : V ↦ false) l ∈ noChargeSector c Λ := by
  classical
  rw [mem_noChargeSector_iff, basisState_eq]
  intro p hp
  rw [Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right_iff]
  rintro rfl
  exact absurd ⟨rfl, hl⟩ hp

theorem vacuum_mem_noChargeSector [Finite V] : vacuum V E ∈ noChargeSector c Λ :=
  basis_mem_noChargeSector c Λ fun v ↦ by simp

theorem electric_vacuum (g2 : ℂ) : electric c Λ 0 g2 (vacuum V E) = 0 := by
  rw [vacuum, electric_tensorBasis]
  simp

theorem electric_fluxBasis [Finite V] (g2 : ℂ) (p : (V → Bool) × (E → ℤ)) :
    electric c Λ 0 g2 (fluxBasis p) = (g2 / 2 * ((∑ e, p.2 e ^ 2 : ℤ) : ℂ)) • fluxBasis p := by
  rw [tensorBasisBasis_apply]
  exact electric_tensorBasis c Λ 0 g2 p.1 p.2

/-- **The spectrum of the electric Hamiltonian without charges**: `μ` is an eigenvalue of
`H_E = g²/2 Σ_e E_e²` with an eigenvector in the sector without charges exactly when
`μ = g²/2 Σ_e l_e²` for a divergence-free integer flux `l`. Source: arXiv:1503.02312v2,
lines 1095–1132. -/
theorem exists_eigenvector_iff [Finite V] (g2 μ : ℂ) :
    (∃ ψ ∈ noChargeSector c Λ, ψ ≠ 0 ∧ electric c Λ 0 g2 ψ = μ • ψ) ↔
      ∃ l, Λ.IsDivergenceFree l ∧ μ = g2 / 2 * ((∑ e, l e ^ 2 : ℤ) : ℂ) := by
  constructor
  · rintro ⟨ψ, hψ, hne, h⟩
    obtain ⟨p, hp⟩ : ∃ p, (fluxBasis (V := V)).repr ψ p ≠ 0 := by
      by_contra! h0
      exact hne (fluxBasis.ext_elem fun p ↦ by simp [h0 p])
    have hgood : p.1 = (fun _ ↦ false) ∧ Λ.IsDivergenceFree p.2 := by
      by_contra hc
      exact hp ((mem_noChargeSector_iff c Λ ψ).mp hψ p hc)
    have h1 := fluxBasis.repr_apply_eq_mul_of_apply_eq_smul (electric c Λ 0 g2) _
      (electric_fluxBasis c Λ g2) ψ p
    rw [h, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    exact ⟨p.2, hgood.2, mul_right_cancel₀ hp h1⟩
  · rintro ⟨l, hl, rfl⟩
    refine ⟨basisState (fun _ ↦ false) l, basis_mem_noChargeSector c Λ hl, ?_,
      electric_tensorBasis c Λ 0 g2 _ l⟩
    rw [basisState_eq]
    exact fluxBasis.ne_zero _

/-- **The strong-coupling vacuum is the unique ground state**: for `g² ≠ 0`, a state without
charges is annihilated by `H_E` exactly when it is a multiple of `|Ω⟩`. Source:
arXiv:1503.02312v2, lines 1095–1104. -/
theorem electric_eq_zero_iff [Finite V] {g2 : ℂ} (hg : g2 ≠ 0) {ψ : StateSpace ℂ ℤ V E}
    (hψ : ψ ∈ noChargeSector c Λ) :
    electric c Λ 0 g2 ψ = 0 ↔ ∃ a : ℂ, ψ = a • vacuum V E := by
  classical
  have hvac : vacuum V E = fluxBasis ((fun _ ↦ false), 0) := by
    rw [tensorBasisBasis_apply]
    rfl
  constructor
  · intro h
    refine ⟨fluxBasis.repr ψ ((fun _ ↦ false), 0), fluxBasis.ext_elem fun p ↦ ?_⟩
    rw [hvac, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      smul_eq_mul]
    split_ifs with hp0
    · rw [mul_one, hp0]
    rw [mul_zero]
    by_cases hp : p.1 = (fun _ ↦ false) ∧ Λ.IsDivergenceFree p.2
    · have h1 := fluxBasis.repr_apply_eq_mul_of_apply_eq_smul (electric c Λ 0 g2) _
        (electric_fluxBasis c Λ g2) ψ p
      rw [h, map_zero, Finsupp.zero_apply, eq_comm, mul_eq_zero] at h1
      refine h1.resolve_left fun h0 ↦ hp0 (Prod.ext hp.1.symm (funext fun e ↦ ?_))
      have hsum : (∑ e, p.2 e ^ 2 : ℤ) = 0 := by
        have := (mul_eq_zero.mp h0).resolve_left (div_ne_zero hg two_ne_zero)
        exact_mod_cast this
      have := (Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ sq_nonneg (p.2 e)).mp hsum e
        (Finset.mem_univ e)
      exact (pow_eq_zero_iff two_ne_zero).mp this |>.symm
    · exact (mem_noChargeSector_iff c Λ ψ).mp hψ p hp
  · rintro ⟨a, rfl⟩
    rw [map_smul, electric_vacuum, smul_zero]

omit [Fintype E] in
/-- A Wilson loop on the strong-coupling vacuum is the product state of the flow of the loop. -/
theorem wilsonLoop_vacuum {x : V} (q : Λ.Path x x) :
    (system c Λ 0).wilsonLoop q (vacuum V E) = basisState (fun _ ↦ false) q.flow := by
  rw [GaugeSystem.wilsonLoop, Matrix.trace, Finset.univ_unique, Finset.sum_singleton,
    Matrix.diag_apply]
  exact wilsonLine_vacuum c Λ 0 q _

/-- **A closed flux line**: the Wilson loop of a closed path that follows no link twice, applied
to the vacuum, is a state without charges and an eigenstate of `H_E` with energy `g²/2` times its
length. Source: arXiv:1503.02312v2, lines 1106–1132. -/
theorem electric_wilsonLoop_vacuum [Finite V] (g2 : ℂ) {x : V} (q : Λ.Path x x)
    (hq : q.links.card = q.length) :
    (system c Λ 0).wilsonLoop q (vacuum V E) ∈ noChargeSector c Λ ∧
      electric c Λ 0 g2 ((system c Λ 0).wilsonLoop q (vacuum V E)) =
        (g2 / 2 * q.length) • (system c Λ 0).wilsonLoop q (vacuum V E) := by
  rw [wilsonLoop_vacuum]
  refine ⟨basis_mem_noChargeSector c Λ q.isDivergenceFree_flow, ?_⟩
  rw [electric_tensorBasis, q.sum_flow_sq_eq_length hq]
  push_cast
  rfl

section Torus

variable {L : ℕ} [NeZero L]

/-- **The strong-coupling limit on the torus**: the Hamiltonian of `LGT.U1Square` without
background charges, with electric energy `g²/2 · l²` and vanishing plaquette, mass and hopping
couplings, is `H_E`. Source: arXiv:1503.02312v2, lines 1078–1081. -/
theorem hamiltonian_zero (g2 : ℂ) :
    U1Square.hamiltonian c 0 (g2 / 2) 0 0 0 = electric c (squareTorus L) 0 g2 := by
  simp [U1Square.hamiltonian, FluxMatter.hamiltonian_eq, electric]

/-- **The spectrum of the strong-coupling limit on the torus**: `μ` is an eigenvalue with an
eigenvector without charges exactly when `μ = g²/2 Σ_e l_e²` for a divergence-free integer flux.
Source: arXiv:1503.02312v2, lines 1095–1132. -/
theorem strongCoupling_spectrum (g2 μ : ℂ) :
    (∃ ψ ∈ noChargeSector c (squareTorus L), ψ ≠ 0 ∧
        U1Square.hamiltonian c 0 (g2 / 2) 0 0 0 ψ = μ • ψ) ↔
      ∃ l, (squareTorus L).IsDivergenceFree l ∧ μ = g2 / 2 * ((∑ e, l e ^ 2 : ℤ) : ℂ) := by
  rw [hamiltonian_zero]
  exact exists_eigenvector_iff c _ g2 μ

/-- **The strong-coupling vacuum is the unique ground state on the torus** for `g² ≠ 0`.
Source: arXiv:1503.02312v2, lines 1095–1104. -/
theorem strongCoupling_ground_iff {g2 : ℂ} (hg : g2 ≠ 0)
    {ψ : StateSpace ℂ ℤ (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)}
    (hψ : ψ ∈ noChargeSector c (squareTorus L)) :
    U1Square.hamiltonian c 0 (g2 / 2) 0 0 0 ψ = 0 ↔ ∃ a : ℂ, ψ = a • vacuum _ _ := by
  rw [hamiltonian_zero]
  exact electric_eq_zero_iff c _ hg hψ

/-- **The plaquette excitation**: for `L ≥ 2` the Wilson loop `W_p |Ω⟩` of a plaquette is a
nonzero state without charges and an eigenstate of energy `4 · g²/2 = 2g²`. Source:
arXiv:1503.02312v2, lines 1106–1132; the plaquette is that of arXiv:1409.3085v2, `mag`. -/
theorem strongCoupling_plaquette (hL : 2 ≤ L) (g2 : ℂ) (v : ZMod L × ZMod L) :
    (system c (squareTorus L) 0).wilsonLoop (squarePlaquette v) (vacuum _ _) ∈
        noChargeSector c (squareTorus L) ∧
      (system c (squareTorus L) 0).wilsonLoop (squarePlaquette v) (vacuum _ _) ≠ 0 ∧
      U1Square.hamiltonian c 0 (g2 / 2) 0 0 0
          ((system c (squareTorus L) 0).wilsonLoop (squarePlaquette v) (vacuum _ _)) =
        (2 * g2) • (system c (squareTorus L) 0).wilsonLoop (squarePlaquette v) (vacuum _ _) := by
  rw [hamiltonian_zero]
  obtain ⟨h1, h2⟩ := electric_wilsonLoop_vacuum c (squareTorus L) g2 (squarePlaquette v)
    (card_links_squarePlaquette hL v)
  refine ⟨h1, ?_, ?_⟩
  · rw [wilsonLoop_vacuum, basisState_eq]
    exact Module.Basis.ne_zero _ _
  · rw [h2, length_squarePlaquette]
    congr 1
    push_cast
    ring

/-- **The strong-coupling gap on the torus**: for `L ≥ 4` every eigenvalue with an eigenvector
without charges, other than the vacuum energy `0`, is `g²/2 · n` for some `n ≥ 4`. With
`strongCoupling_plaquette`, the first excited level is `2g²`, a single plaquette of flux.
Source: arXiv:1503.02312v2, lines 1106–1132. -/
theorem strongCoupling_gap (hL : 4 ≤ L) {g2 μ : ℂ}
    (h : ∃ ψ ∈ noChargeSector c (squareTorus L), ψ ≠ 0 ∧
      U1Square.hamiltonian c 0 (g2 / 2) 0 0 0 ψ = μ • ψ) :
    μ = 0 ∨ ∃ n : ℕ, 4 ≤ n ∧ μ = g2 / 2 * n := by
  obtain ⟨l, hl, rfl⟩ := (strongCoupling_spectrum c g2 μ).mp h
  by_cases hne : l = 0
  · left
    simp [hne]
  · right
    have h4 := four_le_sum_sq_of_isDivergenceFree hL hl hne
    refine ⟨(∑ e, l e ^ 2).toNat, by omega, ?_⟩
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]

/-- **The strong-coupling gap is `2g²`**: for `L ≥ 4` and `g² > 0`, the least nonzero
eigenvalue of the strong-coupling Hamiltonian with an eigenvector without charges is `2g²`.
Source: arXiv:1503.02312v2, lines 1106–1132; Kogut and Susskind, Phys. Rev. D 11 (1975) 395. -/
theorem isLeast_strongCoupling_gap (hL : 4 ≤ L) {g2 : ℝ} (hg : 0 < g2) :
    IsLeast {μ : ℝ | μ ≠ 0 ∧ ∃ ψ ∈ noChargeSector c (squareTorus L), ψ ≠ 0 ∧
      U1Square.hamiltonian c 0 ((g2 : ℂ) / 2) 0 0 0 ψ = (μ : ℂ) • ψ} (2 * g2) := by
  refine ⟨⟨by positivity, ?_⟩, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := strongCoupling_plaquette (L := L) c (by omega) (g2 : ℂ) 0
    exact ⟨_, h1, h2, by rw [h3]; push_cast; rfl⟩
  · rintro μ ⟨hμ, h⟩
    rcases strongCoupling_gap c hL h with h0 | ⟨n, hn, hμn⟩
    · exact absurd (Complex.ofReal_eq_zero.mp h0) hμ
    · have hμ' : μ = g2 / 2 * n := by exact_mod_cast hμn
      have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
      rw [hμ']
      nlinarith

end Torus

end StrongCouplingU1

end LGT

end
