/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexWallEnergies
import LGTLean.Examples.QuarkMatterCrystalSpectrum

/-!
# Half a baryon: the number of quarks of the crystal on an odd ring

The model is that of `LGTLean/Examples/QuarkMatterCrystal.lean`: `SU(N)`, `N ≥ 3`, on the ring `ℤ/L`
with staggered quarks of mass `M`, without truncation of the links; `σ = a C_F`, `Δ = min(σ, M)`,
`W = (2 N / (σ + 2 M)³ + N / (σ (σ + 2 M)²)) τ⁴`, and `h = N (μ - μ_c)`. For `4 ∣ L` every second
vertex of the empty sublattice contains a baryon in the ground states, for all `h` in the window
`ε' W ≤ h ≤ (2 - ε') W`, and there are exactly `3 N L / 4` quarks
(`LGT.YangMills.exists_crystal_spectrum`). **For `L ≡ 2` modulo `4` the empty sublattice has an odd
number of vertices, and the alternating filling does not close**: there is at least one wall, two
empty neighbours with the energy `h / 2` or two full ones with the energy `W - h / 2`.

`LGT.YangMills.exists_half_baryon`: for all `ε, ε' > 0` there are `x₀, C₀ > 0`, which depend on `N`,
`ε` and `ε'` only, such that for `L ≡ 2` modulo `4`, `L > 2`, `8 L e^{-L/4} ≤ ε ε'`, `θ ≤ x₀ Δ`,
`θ⁵ / Δ⁴ ≤ x₀ W` and hopping amplitudes that are invariant under the translation by two sites
there is `μ_c` with `|μ_c - M - 2 τ² / (2 M + σ)| ≤ C₀ θ⁴ / Δ³`, and for the lowest energies
`E(N₁)` of the gauge-invariant states with `N₁` quarks:

* **for `ε' W ≤ h ≤ (1 - ε') W` the ground state has exactly `3 N L / 4 - N / 2` quarks**, and
  `E(N₁) - μ N₁` is higher by at least `(1 - ε) min(h, W - h)` for every other `N₁`;
* **for `(1 + ε') W ≤ h ≤ (2 - ε') W` it has exactly `3 N L / 4 + N / 2` quarks**, and
  `E(N₁) - μ N₁` is higher by at least `(1 - ε) min(h - W, 2 W - h)` for every other `N₁`.

So the wall that the length of the ring forces changes the number of quarks by `∓ N / 2` against the
density `3 N / 4` of the crystal: half a baryon.

**What is not shown.** The number `μ_c` is a number for each `L`; that it is the same for the rings
with `4 ∣ L` and those with `L ≡ 2` modulo `4` is not shown here. The states with one wall are
about `L / 2` in number, the positions of the wall; nothing is said on their energies among each
other, nor on the region `|h - W| < ε' W`, where the two kinds of walls have nearly the same energy.
The theorem is at strong coupling and a fixed lattice spacing; nothing is claimed on the continuum
limit.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
open Matrix (specialUnitaryGroup)
open scoped lp TensorProduct InnerProductSpace

noncomputable section

attribute [-instance] LGT.DualWeights.instMeasurableSpaceSU

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem MatterSites FermionFock

variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}

/-- **The energies in the sectors of the ring `ℤ/L`, `L ≥ 3`, as energies of walls**, in the site
picture. The constant `x₀` depends on `N` and `ε` only. -/
theorem IsQuarkLinkBasis.exists_wall_bounds_ring (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {κ : Type} {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hq : IsQuarkLinkBasis μ T b ev o) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ {L : ℕ} [NeZero L], 3 ≤ L →
      ∀ (r : (Fin 1 → ZMod L) ↪ ℕ) {a₀ M θ τ : ℝ} {m : (Fin 1 → ZMod L) → ℝ}
        {β : (Fin 1 → ZMod L) × {μν : Fin 1 × Fin 1 // μν.1 < μν.2} → ℂ}
        {t : (Fin 1 → ZMod L) × Fin 1 → ℂ}
        {u : Bool → (Fin 1 → ZMod L) × Fin 1 → κ → ℝ} {s : (Fin 1 → ZMod L) → Bool} {κ₁ : ℝ},
      0 < a₀ → 0 < M → 0 < θ → 0 ≤ τ → τ ≤ θ →
      θ ≤ x₀ * min (a₀ * fundamentalCasimir (Fin N)) M →
      IsTorusModel T b ev o r a₀ M θ τ m β t u s κ₁ →
      (∀ v j, t (v + (fun _ ↦ 2), j) = t (v, j)) →
      ∀ {s' h W : ℝ}, h = N * (s' - (M + κ₁ / N)) →
      W = repulsion (Fin N) (a₀ * fundamentalCasimir (Fin N)) (2 * M) * τ ^ 4 →
      θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 ≤ x₀ * min h (2 * W - h) →
      ∃ E₀ : ℝ, (∀ ν : (Fin 1 → ZMod L) → Bool, HasTrialState
          (physicalSubspace b (basis (Fin N)) (hypercubicTorus L 1)
              (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅ ⊓
            numberSubspace κ (Fin 1 → ZMod L) ((Fin 1 → ZMod L) × Fin 1)
              (Finset.card : Finset (Fin N) → ℕ) (N * fullNumber s ν))
          (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ (m v - s') * S.card)
          (∑ i, quarkTerm b (hypercubicTorus L 1) (hypercubicSquares L 1) β t r i)
          (E₀ + (1 + ε) * wallSum (hypercubicTorus L 1) s h W ν +
            6 * L * Real.exp (-(L / 4)) * min (h / 2) (W - h / 2))) ∧
        ∀ (M₁ : ℕ) (e : ℝ), 0 ≤ e → e ≤ W →
          (∀ ν : (Fin 1 → ZMod L) → Bool, N * fullNumber s ν = M₁ →
            e ≤ wallSum (hypercubicTorus L 1) s h W ν) →
          HasEnergyBound
            (physicalSubspace b (basis (Fin N)) (hypercubicTorus L 1)
                (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅ ⊓
              numberSubspace κ (Fin 1 → ZMod L) ((Fin 1 → ZMod L) × Fin 1)
                (Finset.card : Finset (Fin N) → ℕ) M₁)
            (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ (m v - s') * S.card)
            (∑ i, quarkTerm b (hypercubicTorus L 1) (hypercubicSquares L 1) β t r i)
            (E₀ + (1 - ε) * e - 6 * L * Real.exp (-(L / 4)) * min (h / 2) (W - h / 2)) := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨u₀, hb, ⟨f, hUl⟩, -, -, -⟩ := hq
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  obtain ⟨z₀, ζ, hζ, hz₀⟩ := exists_isPrimitiveRoot_specialUnitaryGroup (Fin N)
  have hζ' : IsPrimitiveRoot (ζ : ℂ) (Fintype.card (Fin N)) := IsPrimitiveRoot.coe_units_iff.2 hζ
  obtain ⟨a₁, c₀, ha₁, hc₀, ha₁1, H⟩ := exists_wall_bounds hb hUl
    (fun g ↦ (Matrix.mem_specialUnitaryGroup_iff.1 g.property).2) hζ' hz₀
    (by rwa [Fintype.card_fin]) (2 * 1) hε hε1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  set K := couplingConstant N 1 4 with hKdef
  set K' := couplingConstant N 1 c₀ with hK'def
  have hK : 0 < K := lt_of_lt_of_le (by positivity) (le_couplingConstant (by norm_num))
  have hK' : 0 < K' := lt_of_lt_of_le (by positivity) (le_couplingConstant hc₀)
  set x₀ := min 1 (min (min (a₁ / (4 * K')) (a₁ / (208 * K))) (min (a₁ / (48 * N))
    (a₁ / (512 * K' ^ 5)))) with hx₀
  have hx₀0 : 0 < x₀ := by positivity
  have hx₀' : x₀ ≤ min (min (a₁ / (4 * K')) (a₁ / (208 * K))) (min (a₁ / (48 * N))
    (a₁ / (512 * K' ^ 5))) := min_le_right _ _
  refine ⟨x₀, hx₀0, ?_⟩
  intro L _ hL3 r a₀ M θ τ m β t u s κ₁ ha₀ hM hθ hτ0 hτ hle hmod ht s' h W hh hW hrep
  have : Fact (1 < L) := ⟨by omega⟩
  have : IsEmpty ((Fin 1 → ZMod L) × {μν : Fin 1 × Fin 1 // μν.1 < μν.2}) :=
    ⟨fun p ↦ absurd p.2.property (by simp [Subsingleton.elim p.2.val.1 p.2.val.2])⟩
  have hfree := hmod.free
  have hs := hfree.bipartite
  obtain ⟨w, hw, hwt⟩ := hmod.couplings c₀ hc₀
  have hR := isWallRing_torus hs hL3
  set σ := a₀ * fundamentalCasimir (Fin N) with hσ
  have hσ0 : 0 < σ := mul_pos ha₀ hC
  set Δ := min σ M with hΔdef
  have hΔ : 0 < Δ := lt_min hσ0 hM
  have hRle := repulsion_le (n := Fin N) hΔ (min_le_left σ M) (by linarith : 0 ≤ 2 * M)
  rw [Fintype.card_fin] at hRle
  rw [hW] at hrep
  obtain ⟨h1, h2, h3, h4, h5, h5'⟩ := crystal_bounds hN1 hK hK' hΔ hθ ha₁ hτ0 hτ hRle hx₀0
    (min_le_left _ _) (hx₀'.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (hx₀'.trans ((min_le_left _ _).trans (min_le_right _ _)))
    (hx₀'.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hx₀'.trans ((min_le_right _ _).trans (min_le_right _ _))) hle hmod.abs_le hrep
  rw [← hW] at h3 h4 h5 h5'
  set J₂ := min (h / 2) (W - h / 2) with hJ₂
  have hNκ : (N : ℝ) * (κ₁ / N) = κ₁ := by field_simp
  have hhξ : Fintype.card (Fin N) * (s' - M) - κ₁ = h := by
    rw [Fintype.card_fin, hh]; linear_combination hNκ
  -- the numbers of the sites
  have hcV : Fintype.card (Fin 1 → ZMod L) = L := by simp [ZMod.card]
  have hcA : (Fintype.card {v // s v = false} : ℝ) = L / 2 := by
    have h6 := hmod.card_full
    have h7 : (Finset.univ.filter fun v ↦ s v = true).card + Fintype.card {v // s v = false} =
        Fintype.card (Fin 1 → ZMod L) := by
      rw [Fintype.card_subtype, ← Finset.card_univ,
        ← Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun v ↦ s v = true)]
      simp
    have h8 : ((Finset.univ.filter fun v ↦ s v = true).card : ℝ) +
        Fintype.card {v // s v = false} = Fintype.card (Fin 1 → ZMod L) := by exact_mod_cast h7
    rw [hcV] at h6 h8
    linarith
  have hcE : (Fintype.card ((Fin 1 → ZMod L) × Fin 1 ⊕ (Fin 1 → ZMod L)) : ℝ) = 2 * L := by
    rw [Fintype.card_sum, Fintype.card_prod, hcV]
    push_cast
    simp; ring
  have hη : 6 * L * Real.exp (-(L / 4)) * J₂ = 3 * J₂ *
      Fintype.card ((Fin 1 → ZMod L) × Fin 1 ⊕ (Fin 1 → ZMod L)) *
        Real.exp (-(1 / 2 * Fintype.card {v // s v = false})) := by
    rw [hcA, hcE, show (1 / 2 * (L / 2) : ℝ) = L / 4 by ring]; ring
  have hv : ∃ v, s v = false := by
    have h6 : 0 < Fintype.card {v // s v = false} := by
      have : (0 : ℝ) < Fintype.card {v // s v = false} := by
        rw [hcA]; have : (3 : ℝ) ≤ L := by exact_mod_cast hL3
        linarith
      exact_mod_cast this
    obtain ⟨v⟩ := Fintype.card_pos_iff.1 h6
    exact ⟨v.val, v.property⟩
  obtain ⟨E₀, hup, hlow⟩ := H (plaq := hypercubicSquares L 1) (β := β) r
    hfree hmod.commute
    (fun v ↦ by
      refine le_trans (le_of_eq (congrArg Finset.card (Finset.filter_congr fun e _ ↦ ?_)))
        (card_filter_incident_hypercubicTorus v).le
      rw [eq_comm, @eq_comm _ ((hypercubicTorus L 1).dst e)])
    (MatterLattice.isLatticeSymmetry_hypercubicTorus fun _ ↦ 2) hR hv
    (fun g e k ↦ congrFun (hmod.link_eq g _ _) k) (fun e ↦ ht e.1 e.2) hw hwt
    (by positivity) h1 (ξ := s' - M) (J₂ := J₂) (h := h) (W := W)
    (by
      rw [← abs_of_nonneg (Nat.cast_nonneg (Fintype.card (Fin N)) : (0 : ℝ) ≤ _), ← abs_mul]
      rwa [show (Fintype.card (Fin N) : ℝ) * (s' - M) = h + κ₁ by linarith])
    h3 h4 (min_le_left _ _) (min_le_right _ _) h5
    (fun ν ↦ by
      have h6 := hmod.filling.wall (card_freeEnd_torus hs hL3) hR (s' - M) ν
      rw [hhξ, ← hW] at h6
      exact h6) hη
  -- the two forms of the energies
  have hagree : ∀ ψ ∈ physicalSubspace b (basis (Fin N)) (hypercubicTorus L 1)
      (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅, ∀ x,
      ((MatterLattice.latticeEnergy ev (fun _ ↦ a₀) (fun v S ↦ (m v - s') * S.card) x : ℝ) : ℂ) *
        ψ x + (∑ i, quarkTerm b (hypercubicTorus L 1) (hypercubicSquares L 1) β t r i) ψ x =
      ((∑ i, freeEnergy o u s (2 * M) (Δ / 4) i x -
        (s' - M) * (MatterSites.totalNumber Finset.card x : ℕ) : ℝ) : ℂ) * ψ x +
        (∑ i, quarkTerm b (hypercubicTorus L 1) (hypercubicSquares L 1) β t r i) ψ x +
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
  refine ⟨E₀ + -(2 * M * (Fintype.card (Fin N) *
    (Finset.univ.filter fun v ↦ s v = true).card)), fun ν ↦ ?_, fun M₁ e he0 heW hν ↦ ?_⟩
  · have h6 := (hup ν).congr_on fun ψ hψ ↦ hagree ψ hψ.1
    rw [Fintype.card_fin] at h6
    exact h6.mono (le_of_eq (by rw [Fintype.card_fin]; ring))
  · have h6 := (hlow M₁ e he0 (heW.trans (h5'.trans (mul_le_of_le_one_left (by positivity)
      (ha₁1.trans (by norm_num))))) (by rwa [Fintype.card_fin])).congr_on fun ψ hψ ↦ hagree ψ hψ.1
    exact h6.mono (le_of_eq (by rw [Fintype.card_fin]; ring))

/-! ### The numbers of the quarks -/

/-- The numbers in the proof. -/
private theorem half_baryon_bound {E₀ δ ε ε' w₀ m g W X e₁ e₂ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ ε * ε' / 4) (hε : 0 ≤ ε) (hW : 0 ≤ W) (hX : X ≤ 3 / 8 * (ε * ε') * W)
    (hm : m = w₀ + g) (hmW : w₀ + m ≤ W) (hg : ε' * W ≤ g)
    (h1 : e₁ ≤ E₀ + (1 + δ) * w₀ + X) (h2 : E₀ + (1 - δ) * m - X ≤ e₂) :
    e₁ + (1 - ε) * g ≤ e₂ := by
  have h3 : δ * (w₀ + m) ≤ ε * ε' / 4 * W := (mul_le_mul_of_nonneg_left hmW hδ0).trans
    (mul_le_mul_of_nonneg_right hδ hW)
  have h4 : ε * (ε' * W) ≤ ε * g := mul_le_mul_of_nonneg_left hg hε
  subst hm
  nlinarith

variable (hT : IsColourBasis T) (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- **Half a baryon on an odd ring**, for `SU(N)`, `N ≥ 3`: the number of quarks in the ground state
for `L ≡ 2` modulo `4` is `3 N L / 4 ∓ N / 2`. See the module docstring. -/
theorem exists_half_baryon (hN : 3 ≤ N) {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') :
    ∃ x₀ C₀ : ℝ, 0 < x₀ ∧ 0 < C₀ ∧ ∀ {L : ℕ} [NeZero L] [Fact (1 < L)]
      [LinearOrder (Fin 1 → ZMod L)], 2 < L → L % 4 = 2 →
      8 * L * Real.exp (-(L / 4)) ≤ ε * ε' →
      ∀ {a₀ M θ τ : ℝ} {m : (Fin 1 → ZMod L) → ℝ}
        (β : (Fin 1 → ZMod L) × {μν : Fin 1 × Fin 1 // μν.1 < μν.2} → ℂ)
        {t : (Fin 1 → ZMod L) × Fin 1 → ℂ},
      0 < a₀ → 0 < M → 0 < θ → IsStaggeredMass L 1 M m → (∀ e, ‖t e‖ = τ) → τ ≤ θ →
      (∀ v j, t (v + (fun _ ↦ 2), j) = t (v, j)) →
      θ ≤ x₀ * min (a₀ * fundamentalCasimir (Fin N)) M →
      ∃ μc : ℝ, |μc - (M + 2 * τ ^ 2 / (2 * M + a₀ * fundamentalCasimir (Fin N)))| ≤
          C₀ * θ ^ 4 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 3 ∧
        ∀ {s h W : ℝ}, h = N * (s - μc) →
        W = repulsion (Fin N) (a₀ * fundamentalCasimir (Fin N)) (2 * M) * τ ^ 4 →
        θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 ≤ x₀ * W →
        (ε' * W ≤ h → h ≤ (1 - ε') * W → 0 < min h (W - h) ∧
          ∃ Q : ℕ, 4 * Q + 2 * N = 3 * N * L ∧
            numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L 1) m Q ≠ ⊥ ∧
            ∀ N₁ : ℕ, N₁ ≠ Q →
              numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L 1) m N₁ ≠ ⊥ →
              quarkEnergy hT μ a₀ m β t Q - s * Q + (1 - ε) * min h (W - h) ≤
                quarkEnergy hT μ a₀ m β t N₁ - s * N₁) ∧
        ((1 + ε') * W ≤ h → h ≤ (2 - ε') * W → 0 < min (h - W) (2 * W - h) ∧
          ∃ Q : ℕ, 4 * Q = 3 * N * L + 2 * N ∧
            numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L 1) m Q ≠ ⊥ ∧
            ∀ N₁ : ℕ, N₁ ≠ Q →
              numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L 1) m N₁ ≠ ⊥ →
              quarkEnergy hT μ a₀ m β t Q - s * Q + (1 - ε) * min (h - W) (2 * W - h) ≤
                quarkEnergy hT μ a₀ m β t N₁ - s * N₁) := by
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨κ, b, ev, o, hq⟩ := exists_quarkModel_specialUnitary hN μ hT
  set δ := min 1 (ε * ε' / 4) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨x₁, hx₁, H⟩ := hq.exists_wall_bounds_ring hN hδ0 (min_le_left _ _)
  set K := couplingConstant N 1 4 with hK
  have hK0 : 0 < K := lt_of_lt_of_le (by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity) (le_couplingConstant (by norm_num))
  refine ⟨min (min x₁ (x₁ * ε')) (1 / (1600 * K)), 384 * 10 ^ 5 * K ^ 4, by positivity,
    by positivity, ?_⟩
  intro L _ _ i hL3 hL hLε a₀ M θ τ m β t ha₀ hM hθ hm ht hτ htr hle
  obtain ⟨r, rfl⟩ := @exists_rankOrder_eq (Fin 1 → ZMod L) _ Fintype.decidablePiFintype i
  let _ := rankOrder r
  have hΔ : 0 < min (a₀ * fundamentalCasimir (Fin N)) M :=
    lt_min (mul_pos ha₀ fundamentalCasimir_pos) hM
  have hτ0 : 0 ≤ τ := by rw [← ht (0, 0)]; exact norm_nonneg _
  have hP : ∀ p : (Fin 1 → ZMod L) × {μν : Fin 1 × Fin 1 // μν.1 < μν.2}, False :=
    fun p ↦ absurd p.2.property (by simp [Subsingleton.elim p.2.val.1 p.2.val.2])
  obtain ⟨u, s₀, κ₁, hmod⟩ := hq.exists_isTorusModel hN (d := 1) le_rfl hL3 r ha₀ hM hθ hm
    (fun p ↦ (hP p).elim) (β := β) (fun p ↦ (hP p).elim) ht hτ
    (hle.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hΔ.le))
  refine ⟨M + κ₁ / N, by simpa using hmod.abs_onset_sub_le (by omega) ha₀ hM,
    fun {s h W} hh hW hrep ↦ ?_⟩
  have hθ5 : 0 < θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 := by positivity
  have hW0 : 0 < W := pos_of_mul_pos_right (hθ5.trans_le hrep) (by positivity)
  have hs := hmod.free.bipartite
  have hR := isWallRing_torus hs hL3
  have hq2 : ∀ x, s₀ x = false → (Finset.univ.filter fun e ↦
      freeEnd (hypercubicTorus L 1) s₀ e = x).card = 2 := card_freeEnd_torus hs hL3
  -- the numbers of the sites
  set ℓ := (Finset.univ.filter fun v ↦ s₀ v = true).card with hℓ
  have hℓL : 2 * ℓ = L := by
    have h1 := hmod.card_full
    rw [show Fintype.card (Fin 1 → ZMod L) = L by simp [ZMod.card]] at h1
    exact_mod_cast h1
  have hodd : ℓ % 2 = 1 := by omega
  have hA : ∃ v, s₀ v = false := by
    by_contra h1
    push Not at h1
    have h2 : ℓ = L := by
      rw [hℓ, Finset.filter_true_of_mem fun v _ ↦ by simpa using h1 v, Finset.card_univ]
      simp [ZMod.card]
    omega
  -- the comparison of the sectors
  have hE := quarkEnergy_eq_sInf hT μ (a₀ := a₀) (m := m) (β := β) (t := t) hq r
  have key : ε' * W ≤ h → h ≤ (2 - ε') * W → ∀ {w₀ e g : ℝ} (ν₀ : (Fin 1 → ZMod L) → Bool),
      wallSum (hypercubicTorus L 1) s₀ h W ν₀ = w₀ → e = w₀ + g → w₀ + e ≤ W → 0 ≤ w₀ →
      ε' * W ≤ g → (∀ ν : (Fin 1 → ZMod L) → Bool, N * fullNumber s₀ ν ≠ N * fullNumber s₀ ν₀ →
        e ≤ wallSum (hypercubicTorus L 1) s₀ h W ν) →
      numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L 1) m (N * fullNumber s₀ ν₀) ≠ ⊥ ∧
        ∀ N₁ : ℕ, N₁ ≠ N * fullNumber s₀ ν₀ →
          numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L 1) m N₁ ≠ ⊥ →
          quarkEnergy hT μ a₀ m β t (N * fullNumber s₀ ν₀) - s * (N * fullNumber s₀ ν₀ : ℕ) +
            (1 - ε) * g ≤ quarkEnergy hT μ a₀ m β t N₁ - s * N₁ := by
    intro hlow hup w₀ e g ν₀ hw₀ he heW hw0 hg hν
    have hε'W : 0 < ε' * W := by positivity
    obtain ⟨E₀, hE₁, hE₂⟩ := H hL3 r ha₀ hM hθ hτ0 hτ
      (hle.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hΔ.le))
      hmod htr hh hW (hrep.trans (by
        calc _ ≤ x₁ * ε' * W := mul_le_mul_of_nonneg_right
              ((min_le_left _ _).trans (min_le_right _ _)) hW0.le
          _ = x₁ * (ε' * W) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_min hlow (by linarith)) hx₁.le))
    have hX : 6 * L * Real.exp (-(L / 4)) * min (h / 2) (W - h / 2) ≤
        3 / 8 * (ε * ε') * W := by
      have h1 : min (h / 2) (W - h / 2) ≤ W / 2 := by
        rcases le_total h W with h2 | h2
        · exact (min_le_left _ _).trans (by linarith)
        · exact (min_le_right _ _).trans (by linarith)
      have h3 : 0 ≤ 6 * L * Real.exp (-(L / 4) : ℝ) := by positivity
      calc _ ≤ 6 * L * Real.exp (-(L / 4)) * (W / 2) := mul_le_mul_of_nonneg_left h1 h3
        _ = 3 / 8 * (8 * L * Real.exp (-(L / 4))) * W := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hW0.le
    obtain ⟨e₁, he₁, hle₁⟩ := (hE₁ ν₀).mem_quarkEnergies (r := r)
    refine ⟨(hE _).2.2 ⟨e₁, he₁⟩, fun N₁ hN₁ hne ↦ ?_⟩
    have hbound : ∀ M₁ : ℕ, ∃ c : ℝ, ∀ e' ∈ quarkEnergies b ev o (hypercubicTorus L 1)
        (hypercubicSquares L 1) β t a₀ m r M₁, c ≤ e' := fun M₁ ↦
      ⟨_, fun e' he' ↦ (hE₂ M₁ 0 le_rfl hW0.le fun ν _ ↦ by
        refine Finset.sum_nonneg fun z _ ↦ ?_
        split_ifs
        · match fullNeighbours (hypercubicTorus L 1) s₀ ν z with
          | 0 => exact div_nonneg (hε'W.le.trans hlow) zero_le_two
          | 1 => exact le_rfl
          | k + 2 =>
            change 0 ≤ W - h / 2
            linarith
        · exact le_rfl).le_of_mem_quarkEnergies he'⟩
    have h1 : quarkEnergy hT μ a₀ m β t (N * fullNumber s₀ ν₀) ≤ e₁ := by
      rw [(hE _).1]
      obtain ⟨c, hc⟩ := hbound (N * fullNumber s₀ ν₀)
      exact csInf_le ⟨c, hc⟩ he₁
    have h2 : E₀ + (1 - δ) * e - 6 * L * Real.exp (-(L / 4)) * min (h / 2) (W - h / 2) + s * N₁ ≤
        quarkEnergy hT μ a₀ m β t N₁ := by
      rw [(hE _).1]
      exact le_csInf ((hE _).2.1 hne) fun e' he' ↦ (hE₂ N₁ e (by linarith) (by linarith)
        fun ν hνN ↦ hν ν (by rw [hνN]; exact hN₁)).le_of_mem_quarkEnergies he'
    rw [hw₀] at hle₁
    exact half_baryon_bound (E₀ := E₀) hδ0.le (min_le_right _ _) hε.le hW0.le hX he heW hg
      (by linarith) (by linarith)
  obtain ⟨⟨ν₁, hν₁, hw₁⟩, ν₂, hν₂, hw₂⟩ := exists_wallSum_eq hR hs hq2 (h := h) (W := W) hA hodd
  rw [← hℓ] at hν₁ hν₂
  have hN0 : 0 < N := by omega
  have hfull : ∀ ν, fullNumber s₀ ν = ℓ + freeNumber s₀ ν := fun ν ↦ fullNumber_eq ν
  have hεW : 0 < ε' * W := by positivity
  constructor
  · intro hlow hup
    have hg : ε' * W ≤ min h (W - h) := le_min hlow (by linarith)
    obtain ⟨h1, h2⟩ := key hlow (by nlinarith) (g := min h (W - h)) ν₁ hw₁ rfl
      (by linarith [min_le_right h (W - h)]) (by linarith) hg fun ν hν ↦ by
        obtain ⟨h3, h4⟩ := le_wallSum hR hs hq2 (h := h) (W := W) (by linarith) (by linarith) ν
        rw [← hℓ] at h3 h4
        have h5 : freeNumber s₀ ν ≠ freeNumber s₀ ν₁ := fun h5 ↦ hν (by rw [hfull, hfull, h5])
        rcases Nat.lt_or_ge ℓ (2 * freeNumber s₀ ν) with h6 | h6
        · have h7 : (ℓ : ℝ) + 1 ≤ 2 * freeNumber s₀ ν := by exact_mod_cast h6
          have h8 : 0 ≤ W - h / 2 := by linarith
          nlinarith [min_le_right h (W - h)]
        · have h7 : (2 * freeNumber s₀ ν : ℝ) + 3 ≤ ℓ := by
            exact_mod_cast (by omega : 2 * freeNumber s₀ ν + 3 ≤ ℓ)
          have h8 : 0 ≤ h / 2 := by linarith
          nlinarith [min_le_left h (W - h)]
    refine ⟨hεW.trans_le hg, _, ?_, h1, h2⟩
    rw [hfull]
    zify at hν₁ hℓL ⊢
    linear_combination (2 * (N : ℤ)) * hν₁ + 3 * (N : ℤ) * hℓL
  · intro hlow hup
    have hg : ε' * W ≤ min (h - W) (2 * W - h) := le_min (by linarith) (by linarith)
    obtain ⟨h1, h2⟩ := key (by nlinarith) hup (g := min (h - W) (2 * W - h)) ν₂ hw₂ rfl
      (by linarith [min_le_left (h - W) (2 * W - h)]) (by linarith) hg fun ν hν ↦ by
        obtain ⟨h3, h4⟩ := le_wallSum hR hs hq2 (h := h) (W := W) (by linarith) (by linarith) ν
        rw [← hℓ] at h3 h4
        have h5 : freeNumber s₀ ν ≠ freeNumber s₀ ν₂ := fun h5 ↦ hν (by rw [hfull, hfull, h5])
        rcases Nat.lt_or_ge (2 * freeNumber s₀ ν) ℓ with h6 | h6
        · have h7 : (2 * freeNumber s₀ ν : ℝ) + 1 ≤ ℓ := by exact_mod_cast h6
          have h8 : 0 ≤ h / 2 := by linarith
          nlinarith [min_le_left (h - W) (2 * W - h)]
        · have h7 : (ℓ : ℝ) + 3 ≤ 2 * freeNumber s₀ ν := by
            exact_mod_cast (by omega : ℓ + 3 ≤ 2 * freeNumber s₀ ν)
          have h8 : 0 ≤ W - h / 2 := by linarith
          nlinarith [min_le_right (h - W) (2 * W - h)]
    refine ⟨hεW.trans_le hg, _, ?_, h1, h2⟩
    rw [hfull]
    zify at hν₂ hℓL ⊢
    linear_combination (2 * (N : ℤ)) * hν₂ + 3 * (N : ℤ) * hℓL

end YangMills

end LGT

end
