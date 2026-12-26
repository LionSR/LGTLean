/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexWallBand
import LGTLean.Examples.QuarkMatterCrystalSpectrum

/-!
# The states with one wall in quark matter: `L / 2` eigenvalues below a gap

The model is that of `LGTLean/Examples/QuarkMatterCrystal.lean`: `SU(N)`, `N ≥ 3`, on the ring `ℤ/L`
with staggered quarks of mass `M`, without truncation of the links; `σ = a C_F`, `Δ = min(σ, M)`,
`W = (2 N / (σ + 2 M)³ + N / (σ (σ + 2 M)²)) τ⁴`, `|t_e| = τ`, and `h = N (μ - μ_c)`, with the onset
`μ_c` of `LGT.YangMills.quarkOnset`, which does not depend on `L`. For `L ≡ 2` modulo `4` every
filling of the empty sublattice has a wall, and a single wall can be at `L / 2` places.

`LGT.YangMills.exists_wall_spectrum`: for all `ε < 1 / 2` and `ε' > 0` there is `x₀ > 0`, which
depends on `N`, `ε` and `ε'` only, such that for `τ ≤ x₀ Δ`, `τ⁵ / Δ⁴ ≤ x₀ W`, for all `L ≡ 2`
modulo `4` with `L > 4` and `8 L e^{-L/4} ≤ ε ε'`, and for hopping amplitudes that are invariant
under the translation by two sites:

* for `ε' W ≤ h ≤ (1 - ε') W` let `D = min(h, W - h)` and `Q = 3 N L / 4 - N / 2`; for
  `(1 + ε') W ≤ h ≤ (2 - ε') W` let `D = min(h - W, 2 W - h)` and `Q = 3 N L / 4 + N / 2`;
* **the closed Hamiltonian `H - μ 𝒩` on the Hilbert space of the gauge-invariant states, for all
  numbers of quarks together, has exactly `L / 2` eigenvalues, counted with multiplicity, below
  `E₀ + (1 - ε) D`**; they lie in `[E₀, E₀ + ε D]`, and the rest of the spectrum is in
  `[E₀ + (1 - ε) D, ∞)`;
* the lowest energy with `Q` quarks is in `[E₀, E₀ + ε D]`, and with every other number of quarks it
  is at least `E₀ + (1 - ε) D`.

So the number of the low states is the number of the positions of the wall, and grows with the
length of the ring, while the gap above them does not depend on the length.

**What is not shown.** The energies inside the interval of the length `ε D`: that a wall moves with
a dispersion, and which momentum has the lowest energy, is not resolved. The region
`|h - W| < ε' W`, where the two kinds of walls have nearly the same energy, is not covered. The
theorem is at strong coupling and a fixed lattice spacing; nothing is claimed on the continuum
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

/-- **The low states with a given energy of the walls on the ring `ℤ/L`, `L ≥ 3`**, in the site
picture. The constant `x₀` depends on `N` and `ε` only. -/
theorem IsQuarkLinkBasis.exists_wall_level_ring (hN : 3 ≤ N) (hT : IsColourBasis T)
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
      ∀ {ιp : Type*} [Fintype ιp] {p : ιp → (Fin 1 → ZMod L) → Bool} {m₁ m₂ : ℝ} {n₁ : ℕ},
      (∀ i, wallSum (hypercubicTorus L 1) s h W (p i) = m₁) →
      (∀ i j, (∀ w, s w = false → p i w = p j w) → i = j) →
      (∀ ν : (Fin 1 → ZMod L) → Bool, (∃ i, ∀ w, s w = false → p i w = ν w) ∨
        m₂ ≤ wallSum (hypercubicTorus L 1) s h W ν) →
      (∀ i, fullNumber s (p i) = n₁) → 0 ≤ m₁ → m₁ ≤ m₂ → m₂ ≤ W →
      2 * ε * m₁ + 2 * (6 * L * Real.exp (-(L / 4)) * min (h / 2) (W - h / 2)) <
        (1 - ε) * (m₂ - m₁) →
      ∃ (Ψ : ιp → ConfigL2 ((Fin 1 → ZMod L) × Fin 1 ⊕ (Fin 1 → ZMod L)) (κ × Finset (Fin N)))
        (E' : ιp → ℝ) (E₀ : ℝ),
        IsGappedGroundSpaceOn (physicalSubspace b (basis (Fin N)) (hypercubicTorus L 1)
            (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅)
          (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ (m v - s') * S.card)
          (∑ i, quarkTerm b (hypercubicTorus L 1) (hypercubicSquares L 1) β t r i) Ψ E' E₀
          (2 * ε * m₁ + 2 * (6 * L * Real.exp (-(L / 4)) * min (h / 2) (W - h / 2)))
          ((1 - ε) * (m₂ - m₁)) ∧
        ∀ i, Ψ i ∈ numberSubspace κ (Fin 1 → ZMod L) ((Fin 1 → ZMod L) × Fin 1)
          (Finset.card : Finset (Fin N) → ℕ) (N * n₁) := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨u₀, hb, ⟨f, hUl⟩, -, -, -⟩ := hq
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  obtain ⟨z₀, ζ, hζ, hz₀⟩ := exists_isPrimitiveRoot_specialUnitaryGroup (Fin N)
  have hζ' : IsPrimitiveRoot (ζ : ℂ) (Fintype.card (Fin N)) := IsPrimitiveRoot.coe_units_iff.2 hζ
  obtain ⟨a₁, c₀, ha₁, hc₀, ha₁1, H⟩ := exists_wall_level hT hC.le hb hUl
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
  intro L _ hL3 r a₀ M θ τ m β t u s κ₁ ha₀ hM hθ hτ0 hτ hle hmod ht s' h W hh hW hrep ιp _ p
    m₁ m₂ n₁ hp₁ hpi hp₂ hpM hm0 hm₁₂ hm₂W hlt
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
  obtain ⟨Ψ, E', E₀, hΨ, hΨn⟩ := H (plaq := hypercubicSquares L 1) (β := β) r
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
      exact h6) hη hp₁ hpi hp₂ hpM hm0 hm₁₂
    (hm₂W.trans (h5'.trans (mul_le_of_le_one_left (by positivity) (ha₁1.trans (by norm_num))))) hlt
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
  rw [Fintype.card_fin] at hΨn
  exact ⟨Ψ, _, _, hΨ.congr_on (E' := -(2 * M * (Fintype.card (Fin N) *
    (Finset.univ.filter fun v ↦ s v = true).card))) hagree, hΨn⟩

/-- The numbers in the proof. -/
private theorem wall_window {ε ε' δ m₁ g W X : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε / 4)
    (hδ' : δ ≤ ε * ε' / 4) (hW : 0 ≤ W) (hm : m₁ ≤ W / 2) (hg0 : 0 < g) (hg : ε' * W ≤ g)
    (hε : 0 < ε) (hε2 : ε < 1 / 2) (hX : X ≤ 3 / 8 * (ε * ε') * W) :
    2 * δ * m₁ + 2 * X ≤ ε * g ∧ (1 - ε) * g ≤ (1 - δ) * g ∧
      2 * δ * m₁ + 2 * X < (1 - δ) * g := by
  have h1 : δ * m₁ ≤ ε * ε' / 4 * (W / 2) :=
    (mul_le_mul_of_nonneg_left hm hδ0).trans (mul_le_mul_of_nonneg_right hδ' (by linarith))
  have h2 : ε * (ε' * W) ≤ ε * g := mul_le_mul_of_nonneg_left hg hε.le
  have h3 : 2 * δ * m₁ + 2 * X ≤ ε * g := by nlinarith
  have h4 : (1 - ε) * g ≤ (1 - δ) * g := mul_le_mul_of_nonneg_right (by linarith) hg0.le
  exact ⟨h3, h4, lt_of_le_of_lt h3 (lt_of_lt_of_le (by nlinarith) h4)⟩

variable (hT : IsColourBasis T) (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

attribute [local instance high] LinearOrder.toDecidableEq

/-- **The states with one wall: `L / 2` eigenvalues and a gap**, for `SU(N)`, `N ≥ 3`, on the
Hilbert space of the gauge-invariant states. See the module docstring. -/
theorem exists_wall_spectrum [μ.IsOpenPosMeasure] (hN : 3 ≤ N) {ε ε' : ℝ} (hε : 0 < ε)
    (hε2 : ε < 1 / 2) (hε' : 0 < ε') :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ {a₀ M τ : ℝ}, 0 < a₀ → 0 < M → 0 < τ →
      τ ≤ x₀ * min (a₀ * fundamentalCasimir (Fin N)) M →
      ∀ {s h W : ℝ}, h = N * (s - quarkOnset hN hT μ a₀ M τ) →
      W = repulsion (Fin N) (a₀ * fundamentalCasimir (Fin N)) (2 * M) * τ ^ 4 →
      τ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 ≤ x₀ * W →
      ∀ {L : ℕ} [NeZero L] [Fact (1 < L)] [LinearOrder (Fin 1 → ZMod L)], 4 < L → L % 4 = 2 →
        8 * L * Real.exp (-(L / 4)) ≤ ε * ε' →
      ∀ {m : (Fin 1 → ZMod L) → ℝ}
        (β : (Fin 1 → ZMod L) × {μν : Fin 1 × Fin 1 // μν.1 < μν.2} → ℂ)
        {t : (Fin 1 → ZMod L) × Fin 1 → ℂ},
      IsStaggeredMass L 1 M m → (∀ e, ‖t e‖ = τ) →
      (∀ v j, t (v + (fun _ ↦ 2), j) = t (v, j)) →
      ∀ {D : ℝ}, (ε' * W ≤ h ∧ h ≤ (1 - ε') * W ∧ D = min h (W - h) ∨
        (1 + ε') * W ≤ h ∧ h ≤ (2 - ε') * W ∧ D = min (h - W) (2 * W - h)) →
      0 < D ∧ ∃ (E₀ : ℝ) (Q : ℕ),
        (h < W → 4 * Q + 2 * N = 3 * N * L) ∧ (W < h → 4 * Q = 3 * N * L + 2 * N) ∧
        HasLowEigenspace (closedOperator (fun _ : Fin 1 → ZMod L ↦ basis (Fin N)) μ
            continuous_specialUnitaryHom
            (massiveHamiltonian (Λ := hypercubicTorus L 1) hT β (hypercubicSquares L 1) t
              (fun _ ↦ a₀) fun x ↦ m x - s)
            (massiveHamiltonian_mem_physical (Λ := hypercubicTorus L 1) hT β
              (hypercubicSquares L 1) t (fun _ ↦ a₀) fun x ↦ m x - s)) (L / 2) E₀
          (ε * D) ((1 - ε) * D) ∧
        (E₀ ≤ quarkEnergy hT μ a₀ m β t Q - s * Q ∧
          quarkEnergy hT μ a₀ m β t Q - s * Q ≤ E₀ + ε * D) ∧
        ∀ N₁ : ℕ, N₁ ≠ Q →
          numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L 1) m N₁ ≠ ⊥ →
          E₀ + (1 - ε) * D ≤ quarkEnergy hT μ a₀ m β t N₁ - s * N₁ := by
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨κ, b, ev, o, w, κ₀, hq, hκ₀, hon⟩ := exists_quarkOnset_eq hN hT μ
  set δ := min (ε / 4) (ε * ε' / 4) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨x₁, hx₁, H⟩ := hq.exists_wall_level_ring hN hT hδ0 ((min_le_left _ _).trans (by linarith))
  set K := couplingConstant N 1 4 with hK
  have hK0 : 0 < K := lt_of_lt_of_le (by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity) (le_couplingConstant (by norm_num))
  refine ⟨min (min x₁ (x₁ * ε')) (1 / (1600 * K)), by positivity, ?_⟩
  intro a₀ M τ ha₀ hM hτ hle s h W hh hW hrep L _ _ i hL4 hL hLε m β t hm ht htr D hD
  have hΔ : 0 < min (a₀ * fundamentalCasimir (Fin N)) M :=
    lt_min (mul_pos ha₀ fundamentalCasimir_pos) hM
  have hτ5 : 0 < τ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 := by positivity
  have hW0 : 0 < W := pos_of_mul_pos_right (hτ5.trans_le hrep) (by positivity)
  have hεW : 0 < ε' * W := by positivity
  have hL3 : 3 ≤ L := by omega
  rw [hon] at hh
  obtain ⟨r, rfl⟩ := @exists_rankOrder_eq (Fin 1 → ZMod L) _ Fintype.decidablePiFintype i
  let _ := rankOrder r
  obtain ⟨s₀, hmod⟩ := hκ₀ hL4 r (β := β) ha₀ hM hτ hm ht le_rfl
    (hle.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hΔ.le))
  have hs := hmod.free.bipartite
  have hR := isWallRing_torus hs hL3
  have hq2 : ∀ x, s₀ x = false → (Finset.univ.filter fun e ↦
      freeEnd (hypercubicTorus L 1) s₀ e = x).card = 2 := card_freeEnd_torus hs hL3
  -- the numbers of the sites
  have hcV : Fintype.card (Fin 1 → ZMod L) = L := by simp [ZMod.card]
  set ℓ := (Finset.univ.filter fun v ↦ s₀ v = true).card with hℓ
  have hℓL : 2 * ℓ = L := by
    have h1 := hmod.card_full
    rw [hcV] at h1
    exact_mod_cast h1
  have hodd : ℓ % 2 = 1 := by omega
  have hcA : Fintype.card {v // s₀ v = false} = L / 2 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun v : Fin 1 → ZMod L ↦ s₀ v = true)
    rw [Finset.card_univ, hcV] at h1
    simp only [Bool.not_eq_true] at h1
    rw [Fintype.card_subtype]
    omega
  let ρ : Fin (L / 2) ≃ {v // s₀ v = false} := (Fintype.equivFinOfCardEq hcA).symm
  have hlow : ε' * W ≤ h := by
    rcases hD with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ <;> linarith
  have hup : h ≤ (2 - ε') * W := by
    rcases hD with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> linarith
  -- the exponentially small error
  have hX : 6 * L * Real.exp (-(L / 4)) * min (h / 2) (W - h / 2) ≤ 3 / 8 * (ε * ε') * W := by
    have h1 : min (h / 2) (W - h / 2) ≤ W / 2 := by
      rcases le_total h W with h2 | h2
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
    have h3 : 0 ≤ 6 * L * Real.exp (-(L / 4) : ℝ) := by positivity
    calc _ ≤ 6 * L * Real.exp (-(L / 4)) * (W / 2) := mul_le_mul_of_nonneg_left h1 h3
      _ = 3 / 8 * (8 * L * Real.exp (-(L / 4))) * W := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hW0.le
  -- the states with one wall, for both kinds of walls
  have key : ∀ {p : {v // s₀ v = false} → (Fin 1 → ZMod L) → Bool} {m₁ : ℝ} {n₁ : ℕ},
      (∀ v, wallSum (hypercubicTorus L 1) s₀ h W (p v) = m₁) →
      (∀ v v', (∀ w, s₀ w = false → p v w = p v' w) → v = v') →
      (∀ ν : (Fin 1 → ZMod L) → Bool, (∃ v, ∀ w, s₀ w = false → p v w = ν w) ∨
        m₁ + D ≤ wallSum (hypercubicTorus L 1) s₀ h W ν) →
      (∀ v, fullNumber s₀ (p v) = n₁) → 0 ≤ m₁ → m₁ ≤ W / 2 → m₁ + D ≤ W → ε' * W ≤ D →
      ∃ E₀ : ℝ, HasLowEigenspace (closedOperator (fun _ : Fin 1 → ZMod L ↦ basis (Fin N)) μ
            continuous_specialUnitaryHom
            (massiveHamiltonian (Λ := hypercubicTorus L 1) hT β (hypercubicSquares L 1) t
              (fun _ ↦ a₀) fun x ↦ m x - s)
            (massiveHamiltonian_mem_physical (Λ := hypercubicTorus L 1) hT β
              (hypercubicSquares L 1) t (fun _ ↦ a₀) fun x ↦ m x - s)) (L / 2) E₀
          (ε * D) ((1 - ε) * D) ∧
        (E₀ ≤ quarkEnergy hT μ a₀ m β t (N * n₁) - s * (N * n₁ : ℕ) ∧
          quarkEnergy hT μ a₀ m β t (N * n₁) - s * (N * n₁ : ℕ) ≤ E₀ + ε * D) ∧
        ∀ N₁ : ℕ, N₁ ≠ N * n₁ →
          numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L 1) m N₁ ≠ ⊥ →
          E₀ + (1 - ε) * D ≤ quarkEnergy hT μ a₀ m β t N₁ - s * N₁ := by
    intro p m₁ n₁ hp₁ hpi hp₂ hpM hm0 hmW hmD hgD
    have hD0 : 0 < D := hεW.trans_le hgD
    obtain ⟨e1, e2, e3⟩ := wall_window hδ0.le (min_le_left _ _) (min_le_right _ _) hW0.le hmW hD0
      hgD hε hε2 hX
    obtain ⟨Ψ, E', E₀, hΨ, hΨn⟩ := H hL3 r ha₀ hM hτ hτ.le le_rfl
      (hle.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hΔ.le))
      hmod htr hh hW (hrep.trans (by
        calc _ ≤ x₁ * ε' * W := mul_le_mul_of_nonneg_right
              ((min_le_left _ _).trans (min_le_right _ _)) hW0.le
          _ = x₁ * (ε' * W) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_min hlow (by linarith)) hx₁.le))
      (p := fun i ↦ p (ρ i)) (m₁ := m₁) (m₂ := m₁ + D) (n₁ := n₁) (fun i ↦ hp₁ _)
      (fun i j hij ↦ ρ.injective (hpi _ _ hij))
      (fun ν ↦ (hp₂ ν).imp (fun ⟨v, hv⟩ ↦ ⟨ρ.symm v, by rwa [ρ.apply_symm_apply]⟩) id)
      (fun i ↦ hpM _) hm0 (by linarith) hmD (by rwa [add_sub_cancel_left])
    rw [add_sub_cancel_left] at hΨ
    have hΨ' : IsGappedGroundSpaceOn _ _ _ Ψ E' E₀ (ε * D) ((1 - ε) * D) :=
      ⟨hΨ.mem, hΨ.orthonormal, hΨ.eigen, hΨ.le_energy, fun i ↦ (hΨ.energy_le i).trans (by linarith),
        fun y hy hfin h0 ↦ (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans
          (hΨ.gap y hy hfin h0)⟩
    exact ⟨E₀, hq.hasLowEigenspace_torus hT μ r ha₀ (by nlinarith) (by omega) hΨn hΨ'⟩
  rcases hD with ⟨h1, h2, hDe⟩ | ⟨h1, h2, hDe⟩
  · obtain ⟨p, hp, hp₁, hpi, hp₂⟩ := exists_empty_wall_states hR hs hq2 hodd (h := h) (W := W)
      (by linarith) (by linarith)
    have hgD : ε' * W ≤ D := by rw [hDe]; exact le_min h1 (by linarith)
    have hn : ∀ v, fullNumber s₀ (p v) = ℓ + (ℓ - 1) / 2 := fun v ↦ by
      have := hp v
      rw [fullNumber_eq]
      omega
    obtain ⟨E₀, hE₀⟩ := key hp₁ hpi (by rwa [hDe]) hn (by linarith) (by linarith)
      (by rw [hDe]; linarith [min_le_right h (W - h)]) hgD
    refine ⟨hεW.trans_le hgD, E₀, _, fun _ ↦ ?_, fun h3 ↦ by linarith, hE₀⟩
    obtain ⟨k, hk⟩ : ∃ k, ℓ = 2 * k + 1 := ⟨ℓ / 2, by omega⟩
    rw [← hℓL, hk, show (2 * k + 1 - 1) / 2 = k by omega]
    ring
  · obtain ⟨p, hp, hp₁, hpi, hp₂⟩ := exists_full_wall_states hR hs hq2 hodd (h := h) (W := W)
      (by linarith) (by linarith)
    have hgD : ε' * W ≤ D := by rw [hDe]; exact le_min (by linarith) (by linarith)
    have hn : ∀ v, fullNumber s₀ (p v) = ℓ + (ℓ + 1) / 2 := fun v ↦ by
      have := hp v
      rw [fullNumber_eq]
      omega
    obtain ⟨E₀, hE₀⟩ := key hp₁ hpi (by rwa [hDe]) hn (by linarith) (by linarith)
      (by rw [hDe]; linarith [min_le_left (h - W) (2 * W - h)]) hgD
    refine ⟨hεW.trans_le hgD, E₀, _, fun h3 ↦ by linarith, fun _ ↦ ?_, hE₀⟩
    obtain ⟨k, hk⟩ : ∃ k, ℓ = 2 * k + 1 := ⟨ℓ / 2, by omega⟩
    rw [← hℓL, hk, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
    ring

end YangMills

end LGT

end
