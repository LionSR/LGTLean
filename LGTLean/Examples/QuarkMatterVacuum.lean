/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexUniform
import LGTLean.Examples.FreeVertexVacuum
import LGTLean.Examples.QuarkMatterPhases
import LGTLean.Examples.SiteGroundState

/-!
# The vacuum of `SU(N)` at strong coupling up to the onset of quark matter

The model is that of `LGTLean/Examples/QuarkMatterPhases.lean`: `SU(N)`, `N ≥ 3`, on the torus
`V = (ℤ/L)^d`, `4 d ∣ L`, `d ≥ 1`, with staggered quarks of mass `M`, hopping amplitudes with
`|t_e| = τ`, coefficients `β_p` that depend only on the plane of the plaquette, `τ, |β_p| ≤ θ`,
without truncation of the links. `E(N₁)` is the lowest energy of the gauge-invariant states with
`N₁` quarks, `σ = a C_F`, `Δ = min(σ, M)`, `n₀ = N |V| / 2`,

`W = (2 N / (σ + 2 M)³ + N / (σ (σ + 2 M)²)) τ⁴`, `x_j = μ_c + (2 d W / N) j`,

and `μ_c = x_0` is the position of the first step of the density, near
`μ₂ = M + 2 d τ² / (2 M + σ)`.

`LGT.YangMills.exists_vacuum_up_to_onset`: for every `0 < ε < 1` there are `x₀, δ₀, C₀ > 0`, which
depend on `N`, `d` and `ε` only, such that for `θ ≤ x₀ Δ` and `θ⁵ / Δ⁴ ≤ x₀ W`, with the window
`w = C₀ θ⁵ / Δ⁴`,

* **up to the onset there is only the vacuum**: for `M - δ₀ Δ ≤ μ ≤ μ_c - w` the closed
  Hamiltonian `H - μ 𝒩` on the Hilbert space of the gauge-invariant states, for all numbers of
  quarks together, has a simple lowest eigenvalue `E(n₀) - μ n₀` and a gap of at least
  `(1 - ε) N (μ_c - μ)`, and `E(N₁) - μ N₁` is higher by this gap for all `N₁ ≠ n₀`;
* **after the last step there is only the filled lattice**: the same for
  `x_{2d-1} + w ≤ μ ≤ M + δ₀ Δ`, with `N |V| = 2 n₀` quarks and the gap `(1 - ε) N (μ - x_{2d-1})`;
* `E(N₁) - μ N₁` has its only minimum at `n₀` for all `-(M - δ₀ Δ) < μ ≤ μ_c - w`, and at `N |V|`
  for all `μ ≥ x_{2d-1} + w`;
* **the mass of the baryon**: for all `B ≤ |V| / (4 d)`
  `|E(n₀ + N B) - E(n₀) - N B μ_c| ≤ 2 N B w`, uniformly in `L`. So the lightest state with one
  baryon more than the vacuum has the energy `N μ_c` up to `2 N w`, and the binding energy of `B`
  baryons is at most `4 w` for each quark, which is small against the repulsion `W` of two baryons
  with a common neighbour. A weak binding of the order `w` is not excluded;
* in between are the steps of `LGT.YangMills.exists_quark_matter_phases`, with the same `μ_c`: the
  energies `E(N₁)` lie above the lines with the slopes `x_{k-1}` and `x_k` through
  `E(n₀ (1 + k / (2 d)))`, up to `C₀ θ⁵ |V| / Δ⁴`.

So the number of quarks in the ground state does not depend on `μ` up to a distance `w` from the
first step, which is small compared with the steps, `w ≤ C₀ x₀ W`, and the bounds do not depend on
the volume. In the continuum theory the statement that nothing depends on a chemical potential below
the threshold for matter is called the Silver Blaze problem; see
`docs/conjectures/quark_matter_onset.md`. The gap is that on the gauge-invariant states. For
`|μ| ≤ M - δ₀ Δ` a gap on all states is in `LGT.YangMills.exists_quark_matter_phases`.

The condition `θ⁵ / Δ⁴ ≤ x₀ W` holds for small `θ / Δ`, if `θ ≤ 2 τ` and `σ / M` is bounded from
above and below. The theorem is at strong coupling and a fixed lattice spacing; nothing is claimed
on the continuum limit, nor in the windows between the two regions.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
open Matrix (specialUnitaryGroup)
open scoped lp TensorProduct InnerProductSpace

noncomputable section

attribute [-instance] LGT.DualWeights.instMeasurableSpaceSU

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem MatterSites FermionFock

/-! ### The site picture -/

/-- The numbers in the proof. -/
private theorem vacuum_bounds {N a₁ K K' Δ θ : ℝ} (hN : 0 < N) (hK : 0 < K)
    (hK' : 0 < K') (hΔ : 0 < Δ) (hθ : 0 < θ) {x₀ : ℝ} (h1 : x₀ ≤ a₁ / (4 * K'))
    (h2 : x₀ ≤ a₁ / (208 * K)) (h3 : x₀ ≤ a₁ / (16 * N)) (hle : θ ≤ x₀ * Δ) :
    K' * θ / (Δ / 4) ≤ a₁ ∧ 13 * (K * θ / (Δ / 4)) * (Δ / 4) ≤ a₁ * Δ / 16 ∧
      N * (x₀ * Δ) ≤ a₁ * Δ / 16 ∧
        (K' * θ / (Δ / 4)) ^ 5 * (Δ / 4) = 256 * K' ^ 5 * (θ ^ 5 / Δ ^ 4) := by
  have h1' := (le_div_iff₀ (by positivity)).1 h1
  have h2' := (le_div_iff₀ (by positivity)).1 h2
  have h3' := (le_div_iff₀ (by positivity)).1 h3
  refine ⟨?_, ?_, by nlinarith, by field_simp; ring⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hle hK'.le]
  · have h4 : 13 * (K * θ / (Δ / 4)) * (Δ / 4) = 13 * (K * θ) := by field_simp
    rw [h4]
    nlinarith [mul_le_mul_of_nonneg_left hle hK.le]

variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}

/-- **The uniform ground states in the site picture**, for the model on the torus. The constants
`x₀` and `C₀` depend on `N`, `d` and `ε` only. -/
theorem IsQuarkLinkBasis.exists_uniform_groundState_torus (hN : 3 ≤ N) (hT : IsColourBasis T)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {κ : Type} {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hq : IsQuarkLinkBasis μ T b ev o) {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ x₀ C₀ : ℝ, 0 < x₀ ∧ 0 < C₀ ∧ ∀ {L : ℕ} [NeZero L], 3 ≤ L →
      ∀ (r : (Fin d → ZMod L) ↪ ℕ) {a₀ M θ τ : ℝ} {m : (Fin d → ZMod L) → ℝ}
        {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
        {t : (Fin d → ZMod L) × Fin d → ℂ}
        {u : Bool → (Fin d → ZMod L) × Fin d → κ → ℝ} {s : (Fin d → ZMod L) → Bool} {κ₁ : ℝ},
      0 < a₀ → 0 < M → 0 < θ → θ ≤ x₀ * min (a₀ * fundamentalCasimir (Fin N)) M →
      θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 ≤
        x₀ * (repulsion (Fin N) (a₀ * fundamentalCasimir (Fin N)) (2 * M) * τ ^ 4) →
      IsTorusModel T b ev o r a₀ M θ τ m β t u s κ₁ →
      (∀ s' : ℝ, M - x₀ * min (a₀ * fundamentalCasimir (Fin N)) M ≤ s' →
        s' ≤ M + κ₁ / N - C₀ * θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 →
        ∃ Q : ℕ, 2 * Q = N * Fintype.card (Fin d → ZMod L) ∧
        ∃ Ω ∈ numberSubspace κ (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d)
          (Finset.card : Finset (Fin N) → ℕ) Q, ∃ E₀ : ℝ,
          IsGappedGroundStateOn (physicalSubspace b (basis (Fin N)) (hypercubicTorus L d)
              (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅)
            (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ (m v - s') * S.card)
            (∑ i, quarkTerm b (hypercubicTorus L d) (hypercubicSquares L d) β t r i) Ω E₀
            ((1 - ε) * (N * (M + κ₁ / N - s'))) ∧
          ∀ ν : (Fin d → ZMod L) → Bool, HasTrialState
            (physicalSubspace b (basis (Fin N)) (hypercubicTorus L d)
                (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅ ⊓
              numberSubspace κ (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d)
                (Finset.card : Finset (Fin N) → ℕ) (Q + N * freeNumber s ν))
            (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ (m v - s') * S.card)
            (∑ i, quarkTerm b (hypercubicTorus L d) (hypercubicSquares L d) β t r i)
            (E₀ + (1 + ε) * (N * (M + κ₁ / N - s') * freeNumber s ν +
              repulsion (Fin N) (a₀ * fundamentalCasimir (Fin N)) (2 * M) * τ ^ 4 *
                ∑ z, ((fullNeighbours (hypercubicTorus L d) s ν z).choose 2 : ℝ)) +
              ε * (N * (M + κ₁ / N - s')))) ∧
      ∀ s' : ℝ, s' ≤ M + x₀ * min (a₀ * fundamentalCasimir (Fin N)) M →
        stairPosition N d (a₀ * fundamentalCasimir (Fin N)) M τ (M + κ₁ / N) (2 * d - 1) +
          C₀ * θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 ≤ s' →
        ∃ Ω ∈ numberSubspace κ (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d)
          (Finset.card : Finset (Fin N) → ℕ) (N * Fintype.card (Fin d → ZMod L)), ∃ E₀ : ℝ,
          IsGappedGroundStateOn (physicalSubspace b (basis (Fin N)) (hypercubicTorus L d)
              (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅)
            (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ (m v - s') * S.card)
            (∑ i, quarkTerm b (hypercubicTorus L d) (hypercubicSquares L d) β t r i) Ω E₀
            ((1 - ε) * (N * (s' - stairPosition N d (a₀ * fundamentalCasimir (Fin N)) M τ
              (M + κ₁ / N) (2 * d - 1)))) := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨u₀, hb, ⟨f, hUl⟩, -, -, -⟩ := hq
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  obtain ⟨z₀, ζ, hζ, hz₀⟩ := exists_isPrimitiveRoot_specialUnitaryGroup (Fin N)
  have hζ' : IsPrimitiveRoot (ζ : ℂ) (Fintype.card (Fin N)) := IsPrimitiveRoot.coe_units_iff.2 hζ
  obtain ⟨a₁, c₀, ha₁, hc₀, ha₁1, H⟩ := exists_uniform_groundState hT hC.le hb hUl
    (fun g ↦ (Matrix.mem_specialUnitaryGroup_iff.1 g.property).2) hζ' hz₀
    (by rwa [Fintype.card_fin]) (2 * d) hε hε1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set K := couplingConstant N d 4 with hKdef
  set K' := couplingConstant N d c₀ with hK'def
  have hK : 0 < K := lt_of_lt_of_le (by positivity) (le_couplingConstant (by norm_num))
  have hK' : 0 < K' := lt_of_lt_of_le (by positivity) (le_couplingConstant hc₀)
  set x₀ := min (min (a₁ / (4 * K')) (a₁ / (208 * K))) (min (a₁ / (16 * N))
    (a₁ / (256 * K' ^ 5))) with hx₀
  refine ⟨x₀, 256 * K' ^ 5 / a₁, by positivity, by positivity, ?_⟩
  intro L _ hL r a₀ M θ τ m β t u s κ₁ ha₀ hM hθ hle hrep hmod
  have : Fact (1 < L) := ⟨by omega⟩
  have hfree := hmod.free
  have hs := hfree.bipartite
  obtain ⟨w, hw, hwt⟩ := hmod.couplings c₀ hc₀
  have hκ := hmod.abs_le
  have hE := hmod.filling
  set σ := a₀ * fundamentalCasimir (Fin N) with hσ
  have hσ0 : 0 < σ := mul_pos ha₀ hC
  set Δ := min σ M with hΔdef
  have hΔ : 0 < Δ := lt_min hσ0 hM
  set W := repulsion (Fin N) σ (2 * M) * τ ^ 4 with hW
  obtain ⟨h1, h2, h3, h4⟩ := vacuum_bounds hN0 hK hK' hΔ hθ
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _)) hle
  have h5 : 0 < θ ^ 5 / Δ ^ 4 := by positivity
  have hx₀0 : 0 < x₀ := by positivity
  have hW0 : 0 < W := pos_of_mul_pos_right (h5.trans_le hrep) hx₀0.le
  have hκ' := abs_le.1 (hκ.trans h2)
  have hwin : 256 * K' ^ 5 / a₁ * θ ^ 5 / Δ ^ 4 * a₁ = 256 * K' ^ 5 * (θ ^ 5 / Δ ^ 4) := by
    field_simp
  have hwin0 : 0 < 256 * K' ^ 5 / a₁ * θ ^ 5 / Δ ^ 4 := by positivity
  have haW : (K' * θ / (Δ / 4)) ^ 5 * (Δ / 4) ≤ a₁ * W := by
    rw [h4]
    have h6 := (le_div_iff₀ (by positivity)).1
      (((min_le_right _ _).trans (min_le_right _ _) : x₀ ≤ a₁ / (256 * K' ^ 5)))
    calc 256 * K' ^ 5 * (θ ^ 5 / Δ ^ 4) ≤ 256 * K' ^ 5 * (x₀ * W) :=
          mul_le_mul_of_nonneg_left hrep (by positivity)
      _ = x₀ * (256 * K' ^ 5) * W := by ring
      _ ≤ a₁ * W := mul_le_mul_of_nonneg_right h6 hW0.le
  -- one uniform state
  have key : ∀ (g : Bool) (s' D₁ e₀ : ℝ), N * |s' - M| ≤ a₁ * (Δ / 4) → D₁ ≤ Δ / 4 →
      256 * K' ^ 5 / a₁ * θ ^ 5 / Δ ^ 4 ≤ D₁ →
      (∀ ν : (Fin d → ZMod L) → Bool,
        fillingEnergy b (hypercubicSquares L d) β t r hfree (fun v ↦ ν v ^^ g) -
        (s' - M) * (Fintype.card (Fin N) * fullNumber s fun v ↦ ν v ^^ g) =
          e₀ + (D₁ * freeNumber s ν +
            W * ∑ z, ((fullNeighbours (hypercubicTorus L d) s ν z).choose 2 : ℝ))) →
      ∃ Ω ∈ numberSubspace κ (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d)
        (Finset.card : Finset (Fin N) → ℕ) (Fintype.card (Fin N) * fullNumber s fun _ ↦ g),
        ∃ E₀ : ℝ, IsGappedGroundStateOn (physicalSubspace b (basis (Fin N)) (hypercubicTorus L d)
            (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅)
          (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ (m v - s') * S.card)
          (∑ i, quarkTerm b (hypercubicTorus L d) (hypercubicSquares L d) β t r i) Ω E₀
          ((1 - ε) * D₁) ∧
        ∀ ν : (Fin d → ZMod L) → Bool, HasTrialState
          (physicalSubspace b (basis (Fin N)) (hypercubicTorus L d)
              (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅ ⊓
            numberSubspace κ (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d)
              (Finset.card : Finset (Fin N) → ℕ)
                (Fintype.card (Fin N) * fullNumber s fun v ↦ ν v ^^ g))
          (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ (m v - s') * S.card)
          (∑ i, quarkTerm b (hypercubicTorus L d) (hypercubicSquares L d) β t r i)
          (E₀ + (1 + ε) * (D₁ * freeNumber s ν +
            W * ∑ z, ((fullNeighbours (hypercubicTorus L d) s ν z).choose 2 : ℝ)) + ε * D₁) := by
    intro g s' D₁ e₀ hξ hDJ hDw hΦ
    obtain ⟨Ω, hΩ, E₀, hE₀, htrial⟩ := H r hfree hmod.commute
      (hasSimplePlaquettes_torus (d := d) hL)
      (fun v ↦ by
        refine le_trans (le_of_eq (congrArg Finset.card (Finset.filter_congr fun e _ ↦ ?_)))
          (card_filter_incident_hypercubicTorus v).le
        rw [eq_comm, @eq_comm _ ((hypercubicTorus L d).dst e)]) hw hwt (by positivity) h1 (g := g)
      (ξ := s' - M) (by rwa [Fintype.card_fin]) (hwin0.trans_le hDw) hDJ hW0
      (by
        rw [h4, ← hwin, mul_comm]
        exact mul_le_mul_of_nonneg_left hDw ha₁.le) haW hΦ
    have hagree : ∀ ψ ∈ physicalSubspace b (basis (Fin N)) (hypercubicTorus L d)
        (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅, ∀ x,
        ((MatterLattice.latticeEnergy ev (fun _ ↦ a₀) (fun v S ↦ (m v - s') * S.card) x : ℝ) : ℂ) *
          ψ x + (∑ i, quarkTerm b (hypercubicTorus L d) (hypercubicSquares L d) β t r i) ψ x =
        ((∑ i, freeEnergy o u s (2 * M) (Δ / 4) i x -
          (s' - M) * (MatterSites.totalNumber Finset.card x : ℕ) : ℝ) : ℂ) * ψ x +
          (∑ i, quarkTerm b (hypercubicTorus L d) (hypercubicSquares L d) β t r i) ψ x +
          ((-(2 * M * (Fintype.card (Fin N) *
            (Finset.univ.filter fun v ↦ s v = true).card)) : ℝ) : ℂ) * ψ x := fun ψ hψ x ↦ by
      by_cases hx : ψ x = 0
      · rw [hx]; ring
      · rw [latticeEnergy_sub, latticeEnergy_eq_freeEnergy (Ji := Δ / 4) hfree.add_eq hmod.mass_eq
          (o := o) fun c ↦ by
            by_contra h
            exact hx (hψ.2 x c h)]
        push_cast
        ring
    exact ⟨Ω, hΩ.2, _, hE₀.congr_on hagree, fun ν ↦
      ((htrial ν).congr_on fun ψ hψ x ↦ hagree ψ hψ.1 x).mono (le_of_eq (by ring))⟩
  have hNκ : (N : ℝ) * (κ₁ / N) = κ₁ := by field_simp
  have haΔ0 : 0 < a₁ * Δ := mul_pos ha₁ hΔ
  have haΔ : a₁ * Δ ≤ Δ := mul_le_of_le_one_left hΔ.le (by linarith)
  constructor
  · intro s' hlow hup
    have hD : N * (M + κ₁ / N - s') = κ₁ - Fintype.card (Fin N) * (s' - M) := by
      rw [Fintype.card_fin]; linear_combination hNκ
    have h6 : 256 * K' ^ 5 / a₁ * θ ^ 5 / Δ ^ 4 ≤ N * (M + κ₁ / N - s') := by
      calc _ ≤ M + κ₁ / N - s' := by linarith
        _ ≤ _ := le_mul_of_one_le_left (by linarith) hN1
    have h7 : N * (s' - M) = κ₁ - N * (M + κ₁ / N - s') := by linear_combination hNκ
    have h8 : -(N * (x₀ * Δ)) ≤ N * (s' - M) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith) hN0.le
    obtain ⟨Ω, hΩ, E₀, hE₀, htrial⟩ := key false s' (N * (M + κ₁ / N - s')) _
      (by
        rw [← abs_of_pos hN0, ← abs_mul, abs_le]
        constructor <;> linarith [hκ'.1, hκ'.2])
      (by linarith [hκ'.1, hκ'.2]) h6
      (fun ν ↦ by rw [hD]; exact hE.empty (s' - M) ν)
    have h9 : (fullNumber s fun _ ↦ false) = (Finset.univ.filter fun v ↦ s v = true).card := by
      rw [fullNumber_eq, freeNumber]; simp
    refine ⟨_, ?_, Ω, hΩ, E₀, hE₀, fun ν ↦ ?_⟩
    swap
    · have h11 := htrial ν
      simp only [Bool.xor_false] at h11
      rw [fullNumber_eq, mul_add, ← h9, Fintype.card_fin] at h11
      rwa [Fintype.card_fin]
    have h10 : 2 * (Finset.univ.filter fun v ↦ s v = true).card =
        Fintype.card (Fin d → ZMod L) := by exact_mod_cast hmod.card_full
    rw [h9, Fintype.card_fin, ← h10]
    ring
  · intro s' hup hlow
    rw [stairPosition] at hlow ⊢
    set y := M + κ₁ / N + 2 * d * W / N * (2 * d - 1) with hy
    have hyN : N * (y - M) = κ₁ + 2 * d * (2 * d - 1) * W := by
      rw [hy]; field_simp; ring
    have hD : N * (s' - y) =
        Fintype.card (Fin N) * (s' - M) - κ₁ - (2 * d : ℕ) * ((2 * d : ℕ) - 1) * W := by
      rw [Fintype.card_fin]; push_cast; linear_combination -hyN
    have h6 : 256 * K' ^ 5 / a₁ * θ ^ 5 / Δ ^ 4 ≤ N * (s' - y) := by
      calc _ ≤ s' - y := by linarith
        _ ≤ _ := le_mul_of_one_le_left (by linarith) hN1
    have h7 : N * (s' - M) = N * (s' - y) + (κ₁ + 2 * d * (2 * d - 1) * W) := by
      linear_combination hyN
    have h8 : N * (s' - M) ≤ N * (x₀ * Δ) := mul_le_mul_of_nonneg_left (by linarith) hN0.le
    have h9 : 0 ≤ 2 * (d : ℝ) * (2 * d - 1) * W :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hW0.le
    obtain ⟨e₀, he₀⟩ := hE.full (card_freeEnd_torus hs hL) (card_fullEnd_torus hs hL) (s' - M)
    obtain ⟨Ω, hΩ, E₀, hE₀, -⟩ := key true s' (N * (s' - y)) e₀
      (by
        rw [← abs_of_pos hN0, ← abs_mul, abs_le]
        constructor <;> linarith [hκ'.1, hκ'.2])
      (by linarith [hκ'.1, hκ'.2]) h6
      (fun ν ↦ by rw [hD]; exact he₀ ν)
    refine ⟨Ω, ?_, E₀, hE₀⟩
    have h10 : (fullNumber s fun _ ↦ true) = Fintype.card (Fin d → ZMod L) := by
      rw [fullNumber]; simp
    rwa [h10, Fintype.card_fin] at hΩ

/-! ### The Hamiltonian on the gauge-invariant states -/

variable (hT : IsColourBasis T) (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

attribute [local instance high] LinearOrder.toDecidableEq

/-- **From the site picture to the Hamiltonian** with the chemical potential `s'`, on the torus. -/
theorem IsQuarkLinkBasis.isGappedOperator_torus [μ.IsOpenPosMeasure] [Nontrivial (Fin N)] {κ : Type}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hq : IsQuarkLinkBasis μ T b ev o) {L d : ℕ} [NeZero L] [Fact (1 < L)]
    (r : (Fin d → ZMod L) ↪ ℕ) {a₀ : ℝ} {m : (Fin d → ZMod L) → ℝ}
    {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
    {t : (Fin d → ZMod L) × Fin d → ℂ} (ha₀ : 0 < a₀) {s' E₀ Δ : ℝ} (hΔ : 0 < Δ) {Q : ℕ}
    {Ω : ConfigL2 ((Fin d → ZMod L) × Fin d ⊕ (Fin d → ZMod L)) (κ × Finset (Fin N))}
    (hQ : Ω ∈ numberSubspace κ (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d)
      (Finset.card : Finset (Fin N) → ℕ) Q)
    (hΩ : letI : DecidableEq (Fin d → ZMod L) := Fintype.decidablePiFintype
      IsGappedGroundStateOn (physicalSubspace b (basis (Fin N)) (hypercubicTorus L d)
        (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅)
      (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ (m v - s') * S.card)
      (∑ i, quarkTerm b (hypercubicTorus L d) (hypercubicSquares L d) β t r i) Ω E₀ Δ) :
    letI := rankOrder r
    IsGappedOperator (closedOperator (fun _ : Fin d → ZMod L ↦ basis (Fin N)) μ
        continuous_specialUnitaryHom
        (massiveHamiltonian (Λ := hypercubicTorus L d) hT β (hypercubicSquares L d) t (fun _ ↦ a₀)
          fun x ↦ m x - s')
        (massiveHamiltonian_mem_physical (Λ := hypercubicTorus L d) hT β (hypercubicSquares L d) t
          (fun _ ↦ a₀) fun x ↦ m x - s')) (quarkEnergy hT μ a₀ m β t Q - s' * Q) Δ ∧
      ∀ N₁ : ℕ, N₁ ≠ Q →
        numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m N₁ ≠ ⊥ →
        quarkEnergy hT μ a₀ m β t Q - s' * Q + Δ ≤ quarkEnergy hT μ a₀ m β t N₁ - s' * N₁ := by
  let _ := rankOrder r
  have hE := quarkEnergy_eq_sInf hT μ (a₀ := a₀) (m := m) (β := β) (t := t) hq r
  obtain ⟨u₀, hb, ⟨f, hUl⟩, -⟩ := hq
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hdet : ∀ g, (specialUnitaryHom (Fin N) g).det = 1 := fun g ↦
    (Matrix.mem_specialUnitaryGroup_iff.1 g.property).2
  have hU := specialUnitaryHom_mem_unitaryGroup (n := Fin N)
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hC.le.trans (hb.le_ev k hk)
  have h1 :=
    (isLeast_quarkEnergies hΩ hQ hΔ.le hT hl hr hU hUl hb.casimir_eq hev hb.finite).csInf_eq
  have h2 : quarkEnergy hT μ a₀ m β t Q - s' * Q = E₀ := by
    rw [(hE Q).1]
    exact (congrArg (· - s' * (Q : ℝ)) h1).trans (add_sub_cancel_right _ _)
  rw [h2]
  refine ⟨isGappedOperator_of_isGappedGroundStateOn μ hC.le hb ha₀ hT hdet hUl r hΔ hΩ hQ,
    fun N₁ hN₁ hne ↦ ?_⟩
  rw [(hE N₁).1]
  have h3 := le_csInf ((hE N₁).2.1 hne) fun e he ↦
    add_le_of_mem_quarkEnergies hΩ hQ hT hl hr hU hb.casimir_eq hev hb.finite hN₁ he
  linarith

/-- **A trial state in the site picture** bounds the lowest energy with its number of quarks. -/
theorem IsQuarkLinkBasis.quarkEnergy_le_torus [Nontrivial (Fin N)] {κ : Type}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hq : IsQuarkLinkBasis μ T b ev o) {L d : ℕ} [NeZero L] [Fact (1 < L)]
    (r : (Fin d → ZMod L) ↪ ℕ) {a₀ : ℝ} {m : (Fin d → ZMod L) → ℝ}
    {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
    {t : (Fin d → ZMod L) × Fin d → ℂ} {s' E₀ Δ x y : ℝ} (hΔ : 0 ≤ Δ) {Q N₁ : ℕ}
    {Ω : ConfigL2 ((Fin d → ZMod L) × Fin d ⊕ (Fin d → ZMod L)) (κ × Finset (Fin N))}
    (hQ : Ω ∈ numberSubspace κ (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d)
      (Finset.card : Finset (Fin N) → ℕ) Q)
    (hΩ : letI : DecidableEq (Fin d → ZMod L) := Fintype.decidablePiFintype
      IsGappedGroundStateOn (physicalSubspace b (basis (Fin N)) (hypercubicTorus L d)
        (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅)
      (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ (m v - s') * S.card)
      (∑ i, quarkTerm b (hypercubicTorus L d) (hypercubicSquares L d) β t r i) Ω E₀ Δ)
    (h : letI : DecidableEq (Fin d → ZMod L) := Fintype.decidablePiFintype
      HasTrialState (physicalSubspace b (basis (Fin N)) (hypercubicTorus L d)
          (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅ ⊓
        numberSubspace κ (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d)
          (Finset.card : Finset (Fin N) → ℕ) N₁)
      (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ (m v - s') * S.card)
      (∑ i, quarkTerm b (hypercubicTorus L d) (hypercubicSquares L d) β t r i) (E₀ + x + y)) :
    letI := rankOrder r
    numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m N₁ ≠ ⊥ ∧
      quarkEnergy hT μ a₀ m β t N₁ - s' * N₁ ≤
        quarkEnergy hT μ a₀ m β t Q - s' * Q + x + y := by
  let _ := rankOrder r
  have hE := quarkEnergy_eq_sInf hT μ (a₀ := a₀) (m := m) (β := β) (t := t) hq r
  obtain ⟨u₀, hb, ⟨f, hUl⟩, -⟩ := hq
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hU := specialUnitaryHom_mem_unitaryGroup (n := Fin N)
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hC.le.trans (hb.le_ev k hk)
  have h0 := isLeast_quarkEnergies hΩ hQ hΔ hT hl hr hU hUl hb.casimir_eq hev hb.finite
  have h2 : quarkEnergy hT μ a₀ m β t Q - s' * Q = E₀ := by
    rw [(hE Q).1]
    exact (congrArg (· - s' * (Q : ℝ)) h0.csInf_eq).trans (add_sub_cancel_right _ _)
  obtain ⟨e, he, hle⟩ := h.mem_quarkEnergies (r := r)
  refine ⟨(hE N₁).2.2 ⟨e, he⟩, ?_⟩
  have hbdd : BddBelow (quarkEnergies b ev o (hypercubicTorus L d) (hypercubicSquares L d) β t a₀ m
      r N₁) := by
    by_cases hN₁ : N₁ = Q
    · exact hN₁ ▸ ⟨_, h0.2⟩
    · exact ⟨_, fun e he ↦
        add_le_of_mem_quarkEnergies hΩ hQ hT hl hr hU hb.casimir_eq hev hb.finite hN₁ he⟩
  have h3 := csInf_le hbdd he
  rw [h2, (hE N₁).1]
  linarith

/-- **The two gapped regions for the model on the torus**, on the gauge-invariant states: the vacuum
up to the first step of the density, and the filled lattice after the last one. -/
theorem IsQuarkLinkBasis.exists_gapped_regions [μ.IsOpenPosMeasure] (hN : 3 ≤ N) {κ : Type}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hq : IsQuarkLinkBasis μ T b ev o) {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ x₀ C₀ : ℝ, 0 < x₀ ∧ 0 < C₀ ∧ ∀ {L : ℕ} [NeZero L] [Fact (1 < L)], 4 * d ∣ L →
      ∀ (r : (Fin d → ZMod L) ↪ ℕ) {a₀ M θ τ : ℝ} {m : (Fin d → ZMod L) → ℝ}
        {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
        {t : (Fin d → ZMod L) × Fin d → ℂ}
        {u : Bool → (Fin d → ZMod L) × Fin d → κ → ℝ} {s₀ : (Fin d → ZMod L) → Bool} {κ₁ : ℝ},
      0 < a₀ → 0 < M → 0 < θ → θ ≤ x₀ * min (a₀ * fundamentalCasimir (Fin N)) M →
      θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 ≤
        x₀ * (repulsion (Fin N) (a₀ * fundamentalCasimir (Fin N)) (2 * M) * τ ^ 4) →
      IsTorusModel T b ev o r a₀ M θ τ m β t u s₀ κ₁ →
      letI := rankOrder r
      -- the vacuum up to the onset
      (∀ (s : ℝ) (n₀ : ℕ), 2 * n₀ = N * Fintype.card (Fin d → ZMod L) →
        M - x₀ * min (a₀ * fundamentalCasimir (Fin N)) M ≤ s →
        s ≤ (M + κ₁ / N) - C₀ * θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 →
        0 < (1 - ε) * (N * ((M + κ₁ / N) - s)) ∧
        IsGappedOperator (closedOperator (fun _ : Fin d → ZMod L ↦ basis (Fin N)) μ
            continuous_specialUnitaryHom
            (massiveHamiltonian (Λ := hypercubicTorus L d) hT β (hypercubicSquares L d) t
              (fun _ ↦ a₀) fun x ↦ m x - s)
            (massiveHamiltonian_mem_physical (Λ := hypercubicTorus L d) hT β
              (hypercubicSquares L d) t (fun _ ↦ a₀) fun x ↦ m x - s))
          (quarkEnergy hT μ a₀ m β t n₀ - s * n₀) ((1 - ε) * (N * ((M + κ₁ / N) - s))) ∧
        ∀ N₁ : ℕ, N₁ ≠ n₀ →
          numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m N₁ ≠ ⊥ →
          quarkEnergy hT μ a₀ m β t n₀ - s * n₀ + (1 - ε) * (N * ((M + κ₁ / N) - s)) ≤
            quarkEnergy hT μ a₀ m β t N₁ - s * N₁) ∧
      -- the filled lattice after the last step
      (∀ (s : ℝ) (n₁ : ℕ), n₁ = N * Fintype.card (Fin d → ZMod L) →
        s ≤ M + x₀ * min (a₀ * fundamentalCasimir (Fin N)) M →
        stairPosition N d (a₀ * fundamentalCasimir (Fin N)) M τ (M + κ₁ / N) (2 * d - 1) +
          C₀ * θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 ≤ s →
        0 < (1 - ε) * (N * (s - stairPosition N d (a₀ * fundamentalCasimir (Fin N)) M τ (M + κ₁ / N)
          (2 * d - 1))) ∧
        IsGappedOperator (closedOperator (fun _ : Fin d → ZMod L ↦ basis (Fin N)) μ
            continuous_specialUnitaryHom
            (massiveHamiltonian (Λ := hypercubicTorus L d) hT β (hypercubicSquares L d) t
              (fun _ ↦ a₀) fun x ↦ m x - s)
            (massiveHamiltonian_mem_physical (Λ := hypercubicTorus L d) hT β
              (hypercubicSquares L d) t (fun _ ↦ a₀) fun x ↦ m x - s))
          (quarkEnergy hT μ a₀ m β t n₁ - s * n₁)
          ((1 - ε) * (N * (s - stairPosition N d (a₀ * fundamentalCasimir (Fin N)) M τ (M + κ₁ / N)
            (2 * d - 1)))) ∧
        ∀ N₁ : ℕ, N₁ ≠ n₁ →
          numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m N₁ ≠ ⊥ →
          quarkEnergy hT μ a₀ m β t n₁ - s * n₁ +
            (1 - ε) * (N * (s - stairPosition N d (a₀ * fundamentalCasimir (Fin N)) M τ (M + κ₁ / N)
              (2 * d - 1))) ≤ quarkEnergy hT μ a₀ m β t N₁ - s * N₁) ∧
      -- `B` baryons without a common neighbour
      ∀ (s : ℝ) (n₀ : ℕ), 2 * n₀ = N * Fintype.card (Fin d → ZMod L) →
        M - x₀ * min (a₀ * fundamentalCasimir (Fin N)) M ≤ s →
        s ≤ M + κ₁ / N - C₀ * θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 →
        ∀ B : ℕ, 4 * d * B ≤ Fintype.card (Fin d → ZMod L) →
          numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m (n₀ + N * B) ≠ ⊥ ∧
          quarkEnergy hT μ a₀ m β t (n₀ + N * B) - s * (n₀ + N * B : ℕ) ≤
            quarkEnergy hT μ a₀ m β t n₀ - s * n₀ + (1 + ε) * (N * (M + κ₁ / N - s) * B) +
              ε * (N * (M + κ₁ / N - s)) := by
  obtain ⟨x₂, C₂, hx₂, hC₂, H₂⟩ := hq.exists_uniform_groundState_torus hN hT hd hε hε1.le
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  refine ⟨x₂, C₂, hx₂, hC₂, ?_⟩
  intro L _ _ hL r a₀ M θ τ m β t u s₀ κ₁ ha₀ hM hθ hle hrep hmod
  have hL3 : 3 ≤ L := by have := Nat.le_of_dvd (NeZero.pos L) hL; omega
  obtain ⟨hvac, hfull⟩ := H₂ hL3 r ha₀ hM hθ hle hrep hmod
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hΔ : 0 < min (a₀ * fundamentalCasimir (Fin N)) M :=
    lt_min (mul_pos ha₀ fundamentalCasimir_pos) hM
  have hw₂ : 0 < C₂ * θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 := by positivity
  refine ⟨fun s n₀ hn₀ h1 h2 ↦ ?_, fun s n₁ hn₁ h1 h2 ↦ ?_,
    fun s n₀ hn₀ h1 h2 B hB ↦ ?_⟩
  · have hpos : 0 < (1 - ε) * (N * (M + κ₁ / N - s)) :=
      mul_pos (by linarith) (mul_pos hN0 (by linarith))
    obtain ⟨Q, hQ, Ω, hΩ, E₀, hE₀, -⟩ := hvac s h1 h2
    obtain rfl : Q = n₀ := by omega
    exact ⟨hpos, hq.isGappedOperator_torus hT μ r ha₀ hpos hΩ hE₀⟩
  · subst hn₁
    have hpos := mul_pos (sub_pos.2 hε1) (mul_pos hN0
      (sub_pos.2 ((lt_add_of_pos_right _ hw₂).trans_le h2)))
    obtain ⟨Ω, hΩ, E₀, hE₀⟩ := hfull s h1 h2
    exact ⟨hpos, hq.isGappedOperator_torus hT μ r ha₀ hpos hΩ hE₀⟩
  · have hpos : 0 < (1 - ε) * (N * (M + κ₁ / N - s)) :=
      mul_pos (by linarith) (mul_pos hN0 (by linarith))
    obtain ⟨Q, hQ, Ω, hΩ, E₀, hE₀, htrial⟩ := hvac s h1 h2
    obtain rfl : Q = n₀ := by omega
    have : NeZero d := ⟨by omega⟩
    obtain ⟨ν, hνB, hν0⟩ := exists_filling_of_card hmod.free.bipartite hL hL3
      (by exact_mod_cast hmod.card_full) hB
    have h3 := htrial ν
    rw [hνB, hν0, mul_zero, add_zero] at h3
    exact hq.quarkEnergy_le_torus hT μ r hpos.le hΩ hE₀ h3

/-- **The vacuum up to the onset of quark matter, and the filled lattice after the last step**, for
`SU(N)`, `N ≥ 3`, on the torus of any dimension `d ≥ 1`, at strong coupling. See the module
docstring. -/
theorem exists_vacuum_up_to_onset [μ.IsOpenPosMeasure] (hN : 3 ≤ N) {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ x₀ δ₀ C₀ : ℝ, 0 < x₀ ∧ 0 < δ₀ ∧ 0 < C₀ ∧ ∀ {L : ℕ} [NeZero L] [Fact (1 < L)]
      [LinearOrder (Fin d → ZMod L)], 4 * d ∣ L →
      ∀ {a₀ M θ τ : ℝ} {m : (Fin d → ZMod L) → ℝ}
        {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
        {t : (Fin d → ZMod L) × Fin d → ℂ},
      0 < a₀ → 0 < M → 0 < θ → IsStaggeredMass L d M m →
      (∀ p, ‖β p‖ ≤ θ) → (∀ p p', p.2 = p'.2 → β p = β p') → (∀ e, ‖t e‖ = τ) → τ ≤ θ →
      θ ≤ x₀ * min (a₀ * fundamentalCasimir (Fin N)) M →
      θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 ≤
        x₀ * (repulsion (Fin N) (a₀ * fundamentalCasimir (Fin N)) (2 * M) * τ ^ 4) →
      ∃ μc : ℝ, |μc - (M + 2 * d * τ ^ 2 / (2 * M + a₀ * fundamentalCasimir (Fin N)))| ≤
          C₀ * θ ^ 4 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 3 ∧
        -- the vacuum up to the onset
        (∀ (s : ℝ) (n₀ : ℕ), 2 * n₀ = N * Fintype.card (Fin d → ZMod L) →
          M - δ₀ * min (a₀ * fundamentalCasimir (Fin N)) M ≤ s →
          s ≤ μc - C₀ * θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 →
          0 < (1 - ε) * (N * (μc - s)) ∧
          IsGappedOperator (closedOperator (fun _ : Fin d → ZMod L ↦ basis (Fin N)) μ
              continuous_specialUnitaryHom
              (massiveHamiltonian (Λ := hypercubicTorus L d) hT β (hypercubicSquares L d) t
                (fun _ ↦ a₀) fun x ↦ m x - s)
              (massiveHamiltonian_mem_physical (Λ := hypercubicTorus L d) hT β
                (hypercubicSquares L d) t (fun _ ↦ a₀) fun x ↦ m x - s))
            (quarkEnergy hT μ a₀ m β t n₀ - s * n₀) ((1 - ε) * (N * (μc - s))) ∧
          ∀ N₁ : ℕ, N₁ ≠ n₀ →
            numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m N₁ ≠ ⊥ →
            quarkEnergy hT μ a₀ m β t n₀ - s * n₀ + (1 - ε) * (N * (μc - s)) ≤
              quarkEnergy hT μ a₀ m β t N₁ - s * N₁) ∧
        -- the filled lattice after the last step
        (∀ (s : ℝ) (n₁ : ℕ), n₁ = N * Fintype.card (Fin d → ZMod L) →
          s ≤ M + δ₀ * min (a₀ * fundamentalCasimir (Fin N)) M →
          stairPosition N d (a₀ * fundamentalCasimir (Fin N)) M τ μc (2 * d - 1) +
            C₀ * θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 ≤ s →
          0 < (1 - ε) * (N * (s - stairPosition N d (a₀ * fundamentalCasimir (Fin N)) M τ μc
            (2 * d - 1))) ∧
          IsGappedOperator (closedOperator (fun _ : Fin d → ZMod L ↦ basis (Fin N)) μ
              continuous_specialUnitaryHom
              (massiveHamiltonian (Λ := hypercubicTorus L d) hT β (hypercubicSquares L d) t
                (fun _ ↦ a₀) fun x ↦ m x - s)
              (massiveHamiltonian_mem_physical (Λ := hypercubicTorus L d) hT β
                (hypercubicSquares L d) t (fun _ ↦ a₀) fun x ↦ m x - s))
            (quarkEnergy hT μ a₀ m β t n₁ - s * n₁)
            ((1 - ε) * (N * (s - stairPosition N d (a₀ * fundamentalCasimir (Fin N)) M τ μc
              (2 * d - 1)))) ∧
          ∀ N₁ : ℕ, N₁ ≠ n₁ →
            numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m N₁ ≠ ⊥ →
            quarkEnergy hT μ a₀ m β t n₁ - s * n₁ +
              (1 - ε) * (N * (s - stairPosition N d (a₀ * fundamentalCasimir (Fin N)) M τ μc
                (2 * d - 1))) ≤ quarkEnergy hT μ a₀ m β t N₁ - s * N₁) ∧
        -- the numbers of the quarks, for all chemical potentials
        (∀ (s : ℝ) (n₀ N₁ : ℕ), 2 * n₀ = N * Fintype.card (Fin d → ZMod L) → N₁ ≠ n₀ →
          numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m N₁ ≠ ⊥ →
          -(M - δ₀ * min (a₀ * fundamentalCasimir (Fin N)) M) < s →
          s ≤ μc - C₀ * θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 →
          quarkEnergy hT μ a₀ m β t n₀ - s * n₀ < quarkEnergy hT μ a₀ m β t N₁ - s * N₁) ∧
        (∀ (s : ℝ) (N₁ : ℕ), N₁ ≠ N * Fintype.card (Fin d → ZMod L) →
          numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m N₁ ≠ ⊥ →
          stairPosition N d (a₀ * fundamentalCasimir (Fin N)) M τ μc (2 * d - 1) +
            C₀ * θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 ≤ s →
          quarkEnergy hT μ a₀ m β t (N * Fintype.card (Fin d → ZMod L)) -
              s * (N * Fintype.card (Fin d → ZMod L)) <
            quarkEnergy hT μ a₀ m β t N₁ - s * N₁) ∧
        -- the masses of the baryons
        (∀ n₀ B : ℕ, 2 * n₀ = N * Fintype.card (Fin d → ZMod L) →
          4 * d * B ≤ Fintype.card (Fin d → ZMod L) →
          |quarkEnergy hT μ a₀ m β t (n₀ + N * B) - quarkEnergy hT μ a₀ m β t n₀ - N * B * μc| ≤
            N * B * (2 * (C₀ * θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4))) ∧
        -- the steps
        ∀ k ≤ 2 * d, ∃ M₁ : ℕ,
          (M₁ : ℝ) = N * Fintype.card (Fin d → ZMod L) / 2 * (1 + k / (2 * d)) ∧
          numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m M₁ ≠ ⊥ ∧
          ∀ N₁ : ℕ, numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m N₁ ≠ ⊥ →
            ∀ j : ℝ, j = k - 1 ∨ j = k →
            quarkEnergy hT μ a₀ m β t M₁ +
                stairPosition N d (a₀ * fundamentalCasimir (Fin N)) M τ μc j * (N₁ - M₁) -
              C₀ * θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 *
                Fintype.card (Fin d → ZMod L) ≤ quarkEnergy hT μ a₀ m β t N₁ := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨κ, b, ev, o, hq⟩ := exists_quarkModel_specialUnitary hN μ hT
  obtain ⟨x₁, C₁, hx₁, hC₁, H₁⟩ := exists_quarkEnergy_corners_model hT μ hq hN hd
  obtain ⟨x₂, C₂, hx₂, hC₂, H₂⟩ := hq.exists_gapped_regions hT μ hN hd hε hε1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set K₀ := 160 * Real.exp 1 * N * d with hK₀
  have hK₀0 : 0 < K₀ := by positivity
  set δ₀ := min x₂ (1 / 2) with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min hx₂ (by norm_num)
  refine ⟨min (min (min x₁ x₂) (δ₀ / (2 * K₀))) (min 1 (x₂ / (C₁ + C₂))), δ₀, C₁ + C₂,
    by positivity, hδ₀0, by positivity, ?_⟩
  intro L _ _ i hL a₀ M θ τ m β t ha₀ hM hθ hm hβ hβt ht hτ hle hrep
  obtain ⟨r, rfl⟩ := @exists_rankOrder_eq (Fin d → ZMod L) _ Fintype.decidablePiFintype i
  let _ := rankOrder r
  set σ := a₀ * fundamentalCasimir (Fin N) with hσ
  have hσ0 : 0 < σ := mul_pos ha₀ fundamentalCasimir_pos
  set Δ := min σ M with hΔdef
  have hΔ : 0 < Δ := lt_min hσ0 hM
  have hle₂ := hle.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hΔ.le)
  replace hle := hle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hΔ.le)
  obtain ⟨u, s₀, κ₁, hmod, hμc, hcorn⟩ := H₁ hL r ha₀ hM hθ hm hβ hβt ht hτ
    (hle.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hΔ.le))
  have hW0 : 0 ≤ repulsion (Fin N) σ (2 * M) * τ ^ 4 := hmod.filling.nonneg
  replace hrep := hrep.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hW0)
  obtain ⟨hV, hF, hB⟩ := H₂ hL r ha₀ hM hθ
    (hle.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hΔ.le))
    (hrep.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hW0)) hmod
  set μc := M + κ₁ / N with hμcdef
  have hθ4 : 0 < θ ^ 4 / Δ ^ 3 := by positivity
  have hθ5 : 0 < θ ^ 5 / Δ ^ 4 := by positivity
  -- the constants
  have hw : (C₁ + C₂) * θ ^ 5 / Δ ^ 4 = C₁ * θ ^ 5 / Δ ^ 4 + C₂ * θ ^ 5 / Δ ^ 4 := by ring
  have hw₁ : 0 < C₁ * θ ^ 5 / Δ ^ 4 := by positivity
  have hw₂ : 0 < C₂ * θ ^ 5 / Δ ^ 4 := by positivity
  have hδx : δ₀ * Δ ≤ x₂ * Δ := mul_le_mul_of_nonneg_right (min_le_left _ _) hΔ.le
  have hδM : δ₀ * Δ ≤ M / 2 := by
    calc δ₀ * Δ ≤ 1 / 2 * M := mul_le_mul (min_le_right _ _) (min_le_right _ _) hΔ.le (by norm_num)
      _ = _ := by ring
  have hδ : K₀ * θ < δ₀ * Δ := by
    have h1 := hle.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hΔ.le)
    have h2 := mul_le_mul_of_nonneg_left h1 hK₀0.le
    have h3 : K₀ * (δ₀ / (2 * K₀) * Δ) = δ₀ * Δ / 2 := by field_simp
    have h4 : 0 < δ₀ * Δ := by positivity
    linarith
  have hcard : (Fintype.card (Fin N) : ℝ) = N := by rw [Fintype.card_fin]
  have ht' : ∀ e, ‖t e‖ ≤ θ := fun e ↦ (ht e).le.trans hτ
  have hσ' : 160 * Real.exp 1 * Fintype.card (Fin N) * d * θ ≤ σ := by
    rw [hcard]
    have h1 : δ₀ * Δ ≤ 1 * σ :=
      mul_le_mul ((min_le_right _ _).trans (by norm_num)) (min_le_left _ _) hΔ.le zero_le_one
    linarith
  have hM' : 160 * Real.exp 1 * Fintype.card (Fin N) * d * θ < M := by
    rw [hcard]; linarith
  refine ⟨μc, hμc.trans ?_, fun s n₀ hn₀ h1 h2 ↦ hV s n₀ hn₀ (by linarith) (by linarith),
    fun s n₁ hn₁ h1 h2 ↦ hF s n₁ hn₁ (by linarith) (by linarith),
    fun s n₀ N₁ hn₀ hN₁ hne h1 h2 ↦ ?_, fun s N₁ hN₁ hne h1 ↦ ?_,
    fun n₀ B hn₀ hBV ↦ ?_, fun k hk ↦ ?_⟩
  · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (by positivity)
    linarith
  · by_cases h3 : M - δ₀ * Δ ≤ s
    · obtain ⟨h4, -, h5⟩ := hV s n₀ hn₀ (by linarith) (by linarith)
      linarith [h5 N₁ hN₁ hne]
    · refine quarkEnergy_half_lt hT μ (N₀ := n₀) (N₁ := N₁) (s := s) hd hθ hm hβ ht' hσ' hM'
        (by rwa [Fintype.card_fin]) hN₁ hne ?_
      rw [hcard, abs_lt]
      constructor <;> linarith
  · by_cases h3 : s ≤ M + δ₀ * Δ
    · obtain ⟨h4, -, h5⟩ := hF s _ rfl (by linarith) (by linarith)
      have h6 := h5 N₁ hN₁ hne
      push_cast at h6
      linarith
    · have h4 : N₁ < Fintype.card (Fin N) * Fintype.card (Fin d → ZMod L) := by
        rw [Fintype.card_fin]
        exact lt_of_le_of_ne (le_of_numberSector_ne_bot hT μ hN hne) hN₁
      have h5 := quarkEnergy_filled_lt hT μ (N₁ := N₁) (s := s) hd hθ hm hβ ht' hσ' hM' h4 hne
        (by rw [hcard]; linarith)
      rwa [Fintype.card_fin] at h5
  · -- the chemical potential at the end of the window
    set w := C₂ * θ ^ 5 / Δ ^ 4 with hwdef
    have hy1 : θ / Δ ≤ 1 := (div_le_iff₀ hΔ).2 (hle₂.trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hΔ.le))
    have hy2 : (C₁ + C₂) * (θ / Δ) ≤ x₂ := by
      have h1 := (div_le_iff₀ hΔ).2 (hle₂.trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) hΔ.le))
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity)).1 h1
    have hy0 : 0 < θ / Δ := by positivity
    have hp4 : (θ / Δ) ^ 4 ≤ θ / Δ := pow_le_of_le_one hy0.le hy1 (by norm_num)
    have hp5 : (θ / Δ) ^ 5 ≤ θ / Δ := pow_le_of_le_one hy0.le hy1 (by norm_num)
    have h1 : C₁ * θ ^ 4 / Δ ^ 3 = C₁ * (θ / Δ) ^ 4 * Δ := by field_simp
    have h2 : w = C₂ * (θ / Δ) ^ 5 * Δ := by rw [hwdef]; field_simp
    have h3 : C₁ * θ ^ 4 / Δ ^ 3 + w ≤ x₂ * Δ := by
      rw [h1, h2, ← add_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hy2) hΔ.le
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hp4 hC₁.le)
        (mul_le_mul_of_nonneg_left hp5 hC₂.le)
    have h4 : 0 ≤ 2 * d * τ ^ 2 / (2 * M + σ) := by positivity
    have h5 : M - x₂ * Δ ≤ μc - w := by linarith [(abs_le.1 hμc).1]
    obtain ⟨h6, h7⟩ := hB (μc - w) n₀ hn₀ h5 le_rfl B hBV
    rcases Nat.eq_zero_or_pos B with rfl | hB1
    · simp
    have hB1' : (1 : ℝ) ≤ B := by exact_mod_cast hB1
    have hN1 : 0 < N * B := Nat.mul_pos (by omega) hB1
    obtain ⟨h8, -, h9⟩ := hV (μc - w) n₀ hn₀ h5 le_rfl
    have h10 := h9 (n₀ + N * B) (by omega) h6
    push_cast at h7 h10
    have h11 : 0 < N * w := mul_pos hN0 hw₂
    have h12 : N * w ≤ N * w * B := le_mul_of_one_le_right h11.le hB1'
    have h13 : ε * (N * w * B) ≤ 1 * (N * w * B) :=
      mul_le_mul_of_nonneg_right hε1.le (by positivity)
    have h14 : ε * (N * w) ≤ ε * (N * w * B) := mul_le_mul_of_nonneg_left h12 hε.le
    have h15 : 0 ≤ N * B * (C₁ * θ ^ 5 / Δ ^ 4) := by positivity
    rw [sub_sub_cancel] at h7 h10 h8
    rw [hw, abs_le]
    constructor <;> linarith
  · obtain ⟨M₁, h1, h2, h3⟩ := hcorn k hk
    refine ⟨M₁, h1, h2, fun N₁ hN₁ j hj ↦ le_trans ?_ (h3 N₁ hN₁ j hj)⟩
    have h4 : 0 ≤ C₂ * θ ^ 5 / Δ ^ 4 * (Fintype.card (Fin d → ZMod L) : ℝ) := by positivity
    rw [hw]
    linarith

end YangMills

end LGT

end
