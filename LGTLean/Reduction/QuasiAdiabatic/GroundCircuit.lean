/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MatrixNet
import LGTLean.Reduction.QuasiAdiabatic.FlowCircuit
import LGTLean.Reduction.QuasiAdiabatic.GroundVector

/-!
# Ground states connected by a flow and by a circuit

Let `H(s) = W + Σ_v D_v + s Σ_k h_k`, `0 ≤ s ≤ 1`, be a path of Hamiltonians of a finite system of
sites: the `D_v` act on single sites and have arbitrary norms, the `h_k` have norms at most `J` and
finite range, and `W` commutes with all of them, for instance an energy for the violation of a
conservation law. Let `H(s)` have a gap of at least `Δ` for all `s`, let `Ω₀` be a ground state of
`H(0)` and `Ω` the unique ground state of `H(1)` (`ManyBody.IsGappedPathBetween`).

* **The flow.** The propagator `U` of the generators `Σ_k K_k(s)` of the quasi-adiabatic flow with a
  filter of width `σ` satisfies `‖U(1) Ω₀ - z Ω‖ ≤ (|K| J / Δ) e^{-Δ² σ² / 2}` with a phase `z`
  (`ManyBody.IsGappedPathBetween.exists_flow`). Every `K_k(s)` is Hermitian, of norm at most `σ J`,
  and close to operators on balls about the support of `h_k`.
* **The circuit.** If the number of balls of radius `R` that meet a given one is at most `g(R)`,
  then for every `ℓ ≥ 1` there is a circuit `C` of unitary gates on balls of radius `ρ`, of depth
  `g(ρ) + 1`, with `‖C Ω₀ - z Ω‖ ≤ 3 |K| e^{-ℓ}`; `ρ` depends on `g` and on `ℓ` only, not on the
  size of the system (`ManyBody.IsGappedPathBetween.exists_gateCircuit`).

A symmetry of all `D_v` and `h_k` commutes with every generator `K_k(s)`, with `U` and with every
gate of `C`. This includes the local symmetries of a gauge theory: a gauge-invariant interaction
gives a gauge-invariant flow and gauge-invariant gates. In both cases the expectation value of an
observable `A` in `Ω` is the one of `U(1)* A U(1)` or `C* A C` in `Ω₀` up to `2 ‖A‖` times the error
(`ManyBody.norm_expectation_sub_le_of_phase`).

The flow, with a Gaussian filter, is that of Hastings and Wen, arXiv:cond-mat/0503554; see also
Bachmann, Michalakis, Nachtergaele and Sims, arXiv:1102.0842. The simulation of the adiabatic
evolution of gapped spin systems by local unitaries is studied by Osborne, arXiv:quant-ph/0601019.
The explicit bounds are the library's own. The statements mention no gauge theory; the file moves to
QICLean with `ManyBody.LocalNet`.

## Main definitions

* `ManyBody.IsGappedPathBetween` — a path with a gap between two ground states.
* `ManyBody.IsGappedPathBetween.IsQuasiLocalGenerator` — the properties of the generators.

## Main results

* `ManyBody.IsGappedPathBetween.exists_flow` — **the ground states are connected by the flow**.
* `ManyBody.IsGappedPathBetween.exists_gateCircuit` — **they are connected by a circuit**.
-/

open Finset Matrix
open scoped NNReal Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody

open LocalNet

section MatrixNet

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)]

theorem isClosed_matrixNet_region (Y : Finset V) :
    IsClosed ((matrixNet X).region Y : Set (Matrix (Config X) (Config X) ℂ)) :=
  Submodule.isClosed_of_finiteDimensional (Subalgebra.toSubmodule ((matrixNet X).region Y))

theorem star_mem_matrixNet_region (Y : Finset V) (A : Matrix (Config X) (Config X) ℂ)
    (hA : A ∈ (matrixNet X).region Y) : star A ∈ (matrixNet X).region Y :=
  star_mem (s := supportedOperators X Y) hA

variable {K : Type*} [Fintype K] [DecidableEq K] {S : K → Finset V}

/-- **A gapped path between two ground states.** The Hamiltonians are
`H(s) = W + Σ_v D_v + s Σ_k h_k` for `0 ≤ s ≤ 1`, with the terms `h_k` of an interaction on the
supports `S(k)`. -/
structure IsGappedPathBetween (Φ : Interaction X S) (D : V → Matrix (Config X) (Config X) ℂ)
    (W : Matrix (Config X) (Config X) ℂ) (n q : ℕ) (J Δ : ℝ)
    (Ω₀ Ω : EuclideanSpace ℂ (Config X)) : Prop where
  /-- the `h_k` are Hermitian, `‖h_k‖ ≤ J`, every support has at most `q` sites, and every site
  belongs to at most `n` supports -/
  isUniform : (Interaction.netEquiv Φ).IsUniform n q J
  /-- the `D_v` act on single sites -/
  site_mem : ∀ v, D v ∈ supportedOperators X {v}
  /-- the `D_v` are Hermitian -/
  isHermitian_site : ∀ v, (D v).IsHermitian
  /-- `W` commutes with the `D_v` -/
  commute_site : ∀ v, Commute W (D v)
  /-- `W` commutes with the `h_k` -/
  commute_term : ∀ k, Commute W (Φ.term k)
  /-- `H(s)` has the gap `Δ` above its least eigenvalue, `Ω₀` is a ground state of `H(0)`, and `Ω`
  spans the ground space of `H(1)` -/
  gap : ∃ E : ℝ → ℝ, (∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasGapAbove (W + (Interaction.netEquiv Φ).pathHamiltonian D s) (E s) Δ) ∧
    Ω₀ ∈ groundSpace (W + (Interaction.netEquiv Φ).pathHamiltonian D 0) (E 0) ∧
    groundSpace (W + (Interaction.netEquiv Φ).pathHamiltonian D 1) (E 1) = Submodule.span ℂ {Ω}
  norm_zero : ‖Ω₀‖ = 1
  norm_one : ‖Ω‖ = 1

namespace IsGappedPathBetween

variable {Φ : Interaction X S} {D : V → Matrix (Config X) (Config X) ℂ}
  {W : Matrix (Config X) (Config X) ℂ} {n q : ℕ} {J Δ : ℝ} {Ω₀ Ω : EuclideanSpace ℂ (Config X)}
  {𝒢 : Set (Matrix (Config X) (Config X) ℂ)}

/-- **The generators of the flow** between two ground states for a filter of width `σ`: families
`K_k(s)`, `0 ≤ s ≤ 1`, with the following properties.

* `K_k(s)` is Hermitian, of norm at most `σ J`, and commutes with the symmetries `𝒢`.
* `K_k(s)` is quasi-local: for every radius `R` there is an operator with the same properties that
  is supported on the region reached from `S(k)` in fewer than `R` steps through overlapping
  supports, and that differs from `K_k(s)` by at most `4 a J² / y² (2 a² J / y)^R e^{y² σ² / 2}`,
  `a = q n`, for every `y > 0`. -/
structure IsQuasiLocalGenerator (S : K → Finset V) (𝒢 : Set (Matrix (Config X) (Config X) ℂ))
    (n q : ℕ) (J : ℝ) (σ : ℝ≥0) (G : K → ℝ → Matrix (Config X) (Config X) ℂ) : Prop where
  continuous : ∀ k, Continuous (G k)
  isHermitian : ∀ k s, (G k s).IsHermitian
  norm_le : ∀ k s, ‖G k s‖ ≤ σ * J
  commute : ∀ B ∈ 𝒢, ∀ k s, Commute B (G k s)
  exists_local : ∀ R k, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ A ∈ supportedOperators X (ballRegion S (S k) R),
    A.IsHermitian ∧ ‖A‖ ≤ σ * J ∧ (∀ B ∈ 𝒢, Commute B A) ∧
        ∀ y : ℝ, 0 < y → ‖G k s - A‖ ≤ 4 * (q * n) * J ^ 2 / y ^ 2 * (2 * (q * n) ^ 2 * J / y) ^ R *
          Real.exp ((y * σ) ^ 2 / 2)

theorem isQuasiLocalGenerator (h : IsGappedPathBetween Φ D W n q J Δ Ω₀ Ω)
    (h𝒢D : ∀ B ∈ 𝒢, ∀ v, Commute B (D v)) (h𝒢Φ : ∀ B ∈ 𝒢, ∀ k, Commute B (Φ.term k)) (σ : ℝ≥0) :
    IsQuasiLocalGenerator S 𝒢 n q J σ ((Interaction.netEquiv Φ).termGenerator D σ) := by
  have hΦs := h.isUniform.isSelfAdjoint_term
  have hDs := h.isHermitian_site
  exact {
    continuous := LocalNet.Interaction.continuous_termGenerator hΦs hDs σ
    isHermitian := LocalNet.Interaction.isSelfAdjoint_termGenerator hΦs hDs σ
    norm_le := fun k s ↦ (LocalNet.Interaction.norm_termGenerator_le hΦs hDs σ k s).trans
      (mul_le_mul_of_nonneg_left (h.isUniform.norm_term_le k) σ.property)
    commute := fun B hB ↦
      LocalNet.Interaction.commute_termGenerator hΦs hDs (h𝒢D B hB) (h𝒢Φ B hB) σ
    exists_local := fun R k s hs ↦ ⟨(Interaction.netEquiv Φ).localGenerator D σ R k s,
      LocalNet.Interaction.localGenerator_mem hΦs h.site_mem hDs isClosed_matrixNet_region σ R k s,
      LocalNet.Interaction.isSelfAdjoint_localGenerator hΦs hDs σ R k s,
      (LocalNet.Interaction.norm_localGenerator_le hΦs hDs σ R k s).trans
        (mul_le_mul_of_nonneg_left (h.isUniform.norm_term_le k) σ.property),
      fun B hB ↦
        LocalNet.Interaction.commute_localGenerator hΦs hDs (h𝒢D B hB) (h𝒢Φ B hB) σ R k s,
      fun _ hy ↦ LocalNet.Interaction.norm_termGenerator_sub_localGenerator_le h.isUniform
        h.site_mem hDs σ R k hs hy⟩ }

/-- **The ground states are connected by a quasi-local flow.** For every width `σ` of the filter
there are quasi-local generators `K_k(s)` (`ManyBody.IsGappedPathBetween.IsQuasiLocalGenerator`)
such that the solution `U` of `U' = i Σ_k K_k(s) U`, `U(0) = 1`, is unitary and satisfies
`‖U(1) Ω₀ - z Ω‖ ≤ (|K| J / Δ) e^{-Δ² σ² / 2}` with a phase `z`. The symmetries `𝒢` of all `D_v` and
`h_k` commute with the `K_k(s)` and with `U`. -/
theorem exists_flow (h : IsGappedPathBetween Φ D W n q J Δ Ω₀ Ω)
    (h𝒢D : ∀ B ∈ 𝒢, ∀ v, Commute B (D v)) (h𝒢Φ : ∀ B ∈ 𝒢, ∀ k, Commute B (Φ.term k)) (σ : ℝ≥0) :
    ∃ (G : K → ℝ → Matrix (Config X) (Config X) ℂ) (U : ℝ → Matrix (Config X) (Config X) ℂ),
      IsQuasiLocalGenerator S 𝒢 n q J σ G ∧ IsPropagator (fun s ↦ ∑ k, G k s) U ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, U s ∈ unitary (Matrix (Config X) (Config X) ℂ)) ∧
      (∀ B ∈ 𝒢, ∀ s ∈ Set.Icc (0 : ℝ) 1, Commute B (U s)) ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ‖toEuclideanLin (U 1) Ω₀ - z • Ω‖ ≤
        Fintype.card K * J / Δ * Real.exp (-(Δ * σ) ^ 2 / 2) := by
  have hG := h.isQuasiLocalGenerator h𝒢D h𝒢Φ σ
  have h1I : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hcont := (continuous_finsetSum univ fun k _ ↦ hG.continuous k).continuousOn
    (s := Set.Icc (0 : ℝ) 1)
  obtain ⟨U, hU⟩ := exists_isPropagator hcont
  obtain ⟨E, hgap, hΩ₀, hspan⟩ := h.gap
  obtain ⟨Y, hY, hYP, hYU⟩ := LocalNet.Interaction.exists_unitary_intertwining h.isUniform
    h.isHermitian_site h.commute_site h.commute_term hgap hU h1I
  rw [mul_one] at hYU
  exact ⟨_, U, hG, hU,
    fun s hs ↦ hU.mem_unitary hcont (fun t _ ↦ isSelfAdjoint_sum _ fun k _ ↦ hG.isHermitian k t) hs,
    fun B hB s hs ↦ hU.commute hcont
      (fun t _ ↦ Commute.sum_right _ _ _ fun k _ ↦ hG.commute B hB k t) hs,
    (hgap 1 h1I).exists_phase_norm_sub_le hY hYP hYU hΩ₀ h.norm_zero h.norm_one hspan⟩

/-- **The ground states are connected by a circuit of local gates.** Let `J ≤ Δ` and
`(2 e a² J)² ≤ κ Δ²`, `a = q n`, and let at most `g(R)` balls of radius `R` meet a given one. For
every `ℓ ≥ 1` there is a circuit `C` of range `ρ = flowRange κ g ℓ` and depth `g(ρ) + 1` with
`‖C Ω₀ - z Ω‖ ≤ 3 |K| e^{-ℓ}`, `z` a phase. The symmetries `𝒢` of all `D_v` and `h_k` commute with
every gate. -/
theorem exists_gateCircuit (h : IsGappedPathBetween Φ D W n q J Δ Ω₀ Ω)
    (h𝒢D : ∀ B ∈ 𝒢, ∀ v, Commute B (D v)) (h𝒢Φ : ∀ B ∈ 𝒢, ∀ k, Commute B (Φ.term k)) (hJΔ : J ≤ Δ)
    {κ : ℕ}
    (hκ1 : 1 ≤ κ) (hκ : (2 * Real.exp 1 * (q * n) ^ 2 * J) ^ 2 ≤ κ * Δ ^ 2) {g : ℕ → ℕ}
    (hg : ∀ R k, (univ.filter fun l ↦
      ¬Disjoint (ballRegion S (S k) R) (ballRegion S (S l) R)).card ≤ g R) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ C : GateCircuit (matrixNet X) S (LocalNet.Interaction.flowRange κ g ℓ),
      C.depth = g (LocalNet.Interaction.flowRange κ g ℓ) + 1 ∧
      (∀ B ∈ 𝒢, ∀ k, Commute B (C.gate k)) ∧
      ∃ z : ℂ, ‖z‖ = 1 ∧ ‖toEuclideanLin C.op Ω₀ - z • Ω‖ ≤
        3 * Fintype.card K * Real.exp (-ℓ) := by
  obtain ⟨E, hgap, hΩ₀, hspan⟩ := h.gap
  obtain ⟨C, h1, h2, Y, hY, hYP, hYC⟩ := LocalNet.Interaction.exists_gateCircuit_of_growth
    h.isUniform h.site_mem h.isHermitian_site isClosed_matrixNet_region star_mem_matrixNet_region
    (hgap 0 ⟨le_rfl, zero_le_one⟩).pos h.commute_site h.commute_term hgap hJΔ hκ1 hκ hg hℓ
  exact ⟨C, h1, fun B hB ↦ h2 B (h𝒢D B hB) (h𝒢Φ B hB),
    (hgap 1 ⟨zero_le_one, le_rfl⟩).exists_phase_norm_sub_le hY hYP hYC hΩ₀
    h.norm_zero h.norm_one hspan⟩

end IsGappedPathBetween

end MatrixNet

end ManyBody
