/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkMatterRing
import LGTLean.Examples.QuarkMatterVacuum

/-!
# The crystal of quark matter for `SU(N)` in one dimension

The Kogut–Susskind Hamiltonian of `SU(N)`, `N ≥ 3`, with staggered quarks of mass `M` on the ring
`ℤ/L`, `4 ∣ L`, without truncation of the links, with the chemical potential `μ`:

`H = a ∑_e E_e² + ∑_v (m_v - μ) ψ†_v ψ_v + ∑_e t_e (ψ†_x U_e ψ_y + h.c.)`,

`m_v = ± M` with opposite signs at neighbours, `|t_e| = τ ≤ θ` for all links. Let `σ = a C_F`,
`Δ = min(σ, M)` and `W = (2 N / (σ + 2 M)³ + N / (σ (σ + 2 M)²)) τ⁴`. The first baryons enter near
`μ_c`, and the first step of the density has the width `2 W / N`: with

`h = N (μ - μ_c)`

it is the interval `0 < h < 2 W`, and there the energies favour that every second vertex of the
empty sublattice contains a baryon.

`LGT.YangMills.IsQuarkLinkBasis.exists_crystal`: **there are two crystal states and a gap, uniformly
in the length of the ring.** For every `ε > 0` there are `x₀, C₀ > 0`, which depend on `N` and `ε`
only, with the following property. Let `θ ≤ x₀ Δ` and `6 L e^{-L/4} < 1 - ε`, and let the hopping
amplitudes be invariant under the translation by two sites. Then there is `μ_c` with
`|μ_c - M - 2 τ² / (2 M + σ)| ≤ C₀ θ⁴ / Δ³` such that for `0 < ε' ≤ 1`, **in the window
`ε' W ≤ h ≤ (2 - ε') W` and for couplings with `θ⁵ / Δ⁴ ≤ x₀ ε' W`**, on the gauge-invariant states
with all numbers of quarks together,

* `H` has two orthonormal eigenvectors with energies in `[E₀, E₀ + 6 L e^{-L/4} D]`,
  `D = min(h, 2 W - h)`, and `H ≥ E₀ + (1 - ε) D` on the vectors orthogonal to both: one baryon less
  costs the energy `h`, one more costs `2 W - h`;
* both have exactly `3 N L / 4` quarks: the filled sublattice and one baryon on every second vertex
  of the other one.

**The size of the couplings depends on the position in the window.** With `τ = ρ θ` and
`R = 2 N / (σ + 2 M)³ + N / (σ (σ + 2 M)²)`, `W = R τ⁴`, the last condition is
`θ ≤ θ₀ = x₀ ε' ρ⁴ R Δ⁴`, linear in `ε'`: the theorem does not reach the ends `h = 0` and `h = 2 W`
of the window at fixed couplings. The condition on `L` depends on `ε` only.

**What is not shown.** The low vectors are obtained by a unitary operator from the two alternating
fillings; that their densities of baryons alternate, a long-range order in the ground states, is not
stated here. The theorem is on the site picture of the states
(`LGT.YangMills.MatterSites.physicalSubspace`), at strong coupling and a fixed lattice spacing; nothing is claimed on the continuum limit. In dimension one there is no magnetic
energy, and nothing is claimed for `d ≥ 2`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
open Matrix (specialUnitaryGroup)
open scoped lp TensorProduct InnerProductSpace

noncomputable section

attribute [-instance] LGT.DualWeights.instMeasurableSpaceSU

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem MatterSites FermionFock

/-- The numbers in the proof. -/
private theorem crystal_bounds {N a₁ K K' Δ θ τ R h κ₁ : ℝ} (hN : 1 ≤ N) (hK : 0 < K)
    (hK' : 0 < K') (hΔ : 0 < Δ) (hθ : 0 < θ) (ha₁ : 0 < a₁) (hτ0 : 0 ≤ τ) (hτ : τ ≤ θ)
    (hR : R ≤ 3 * N / Δ ^ 3) {x₀ : ℝ} (hx₀ : 0 < x₀) (h0 : x₀ ≤ 1)
    (h1 : x₀ ≤ a₁ / (4 * K')) (h2 : x₀ ≤ a₁ / (208 * K)) (h3 : x₀ ≤ a₁ / (48 * N))
    (h4 : x₀ ≤ a₁ / (512 * K' ^ 5)) (hle : θ ≤ x₀ * Δ)
    (hκ : |κ₁| ≤ 13 * (K * θ / (Δ / 4)) * (Δ / 4))
    (hh : θ ^ 5 / Δ ^ 4 ≤ x₀ * min h (2 * (R * τ ^ 4) - h)) :
    K' * θ / (Δ / 4) ≤ a₁ ∧ |h + κ₁| ≤ a₁ * (Δ / 4) ∧
      0 < min (h / 2) (R * τ ^ 4 - h / 2) ∧
      min (h / 2) (R * τ ^ 4 - h / 2) ≤ a₁ * (Δ / 4) ∧
      (K' * θ / (Δ / 4)) ^ 5 * (Δ / 4) ≤ a₁ * min (h / 2) (R * τ ^ 4 - h / 2) := by
  have hN0 : 0 < N := by linarith
  have h1' := (le_div_iff₀ (by positivity)).1 h1
  have h2' := (le_div_iff₀ (by positivity)).1 h2
  have h3' := (le_div_iff₀ (by positivity)).1 h3
  have h4' := (le_div_iff₀ (by positivity)).1 h4
  set W := R * τ ^ 4 with hW
  have hmin : min h (2 * W - h) = 2 * min (h / 2) (W - h / 2) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1 <;> ring
  rw [hmin] at hh
  set J₂ := min (h / 2) (W - h / 2) with hJ₂
  have h5 : 0 < θ ^ 5 / Δ ^ 4 := by positivity
  have hJ₂0 : 0 < J₂ := by
    have := pos_of_mul_pos_right (h5.trans_le hh) hx₀.le
    linarith
  have hJh : J₂ ≤ h / 2 := min_le_left _ _
  have hJW : J₂ ≤ W - h / 2 := min_le_right _ _
  have hWle : W ≤ 3 * N * x₀ * Δ := by
    have h6 : θ / Δ ≤ x₀ := (div_le_iff₀ hΔ).2 hle
    have h7 : 0 ≤ θ / Δ := by positivity
    have h8 : (θ / Δ) ^ 4 ≤ x₀ := by
      calc (θ / Δ) ^ 4 ≤ x₀ ^ 4 := pow_le_pow_left₀ h7 h6 4
        _ ≤ x₀ := by
          calc x₀ ^ 4 ≤ x₀ ^ 1 := pow_le_pow_of_le_one hx₀.le h0 (by norm_num)
            _ = x₀ := pow_one _
    calc W ≤ 3 * N / Δ ^ 3 * θ ^ 4 :=
          mul_le_mul hR (pow_le_pow_left₀ hτ0 hτ 4) (by positivity) (by positivity)
      _ = 3 * N * (θ / Δ) ^ 4 * Δ := by field_simp
      _ ≤ _ := by gcongr
  have hWa : W ≤ a₁ * Δ / 16 := by nlinarith
  have hKθ : 13 * (K * θ / (Δ / 4)) * (Δ / 4) ≤ a₁ * Δ / 16 := by
    have h6 : 13 * (K * θ / (Δ / 4)) * (Δ / 4) = 13 * (K * θ) := by field_simp
    rw [h6]
    nlinarith [mul_le_mul_of_nonneg_left hle hK.le]
  have hκ' := abs_le.1 (hκ.trans hKθ)
  have haΔ : 0 < a₁ * Δ := by positivity
  refine ⟨?_, abs_le.2 ⟨by linarith [hκ'.1], by linarith [hκ'.2]⟩, hJ₂0, by linarith, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hle hK'.le]
  · have h6 : (K' * θ / (Δ / 4)) ^ 5 * (Δ / 4) = 256 * K' ^ 5 * (θ ^ 5 / Δ ^ 4) := by
      field_simp; ring
    rw [h6]
    calc 256 * K' ^ 5 * (θ ^ 5 / Δ ^ 4) ≤ 256 * K' ^ 5 * (x₀ * (2 * J₂)) :=
          mul_le_mul_of_nonneg_left hh (by positivity)
      _ = x₀ * (512 * K' ^ 5) * J₂ := by ring
      _ ≤ a₁ * J₂ := mul_le_mul_of_nonneg_right h4' hJ₂0.le

variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}

/-- **The two crystal states in the site picture**, for the model on the ring `ℤ/L`, `4 ∣ L`. The
constant `x₀` depends on `N` and `ε` only. -/
theorem IsQuarkLinkBasis.exists_crystal_ring (hN : 3 ≤ N) (hT : IsColourBasis T)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {κ : Type} {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hq : IsQuarkLinkBasis μ T b ev o) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ {L : ℕ} [NeZero L], 4 ∣ L →
      6 * L * Real.exp (-(L / 4)) < 1 - ε →
      ∀ (r : (Fin 1 → ZMod L) ↪ ℕ) {a₀ M θ τ : ℝ} {m : (Fin 1 → ZMod L) → ℝ}
        {β : (Fin 1 → ZMod L) × {μν : Fin 1 × Fin 1 // μν.1 < μν.2} → ℂ}
        {t : (Fin 1 → ZMod L) × Fin 1 → ℂ}
        {u : Bool → (Fin 1 → ZMod L) × Fin 1 → κ → ℝ} {s : (Fin 1 → ZMod L) → Bool} {κ₁ : ℝ},
      0 < a₀ → 0 < M → 0 < θ → 0 ≤ τ → τ ≤ θ →
      θ ≤ x₀ * min (a₀ * fundamentalCasimir (Fin N)) M →
      IsTorusModel T b ev o r a₀ M θ τ m β t u s κ₁ →
      (∀ v j, t (v + (fun _ ↦ 2), j) = t (v, j)) →
      ∀ {s' h : ℝ}, h = N * (s' - (M + κ₁ / N)) →
      θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 ≤
        x₀ * min h (2 * (repulsion (Fin N) (a₀ * fundamentalCasimir (Fin N)) (2 * M) * τ ^ 4) - h) →
      ∃ (Ψ : Fin 2 → ConfigL2 ((Fin 1 → ZMod L) × Fin 1 ⊕ (Fin 1 → ZMod L)) (κ × Finset (Fin N)))
        (E' : Fin 2 → ℝ) (E₀ : ℝ),
        IsGappedGroundSpaceOn (physicalSubspace b (basis (Fin N)) (hypercubicTorus L 1)
            (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅)
          (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ (m v - s') * S.card)
          (∑ i, quarkTerm b (hypercubicTorus L 1) (hypercubicSquares L 1) β t r i) Ψ E' E₀
          (6 * L * Real.exp (-(L / 4)) * min h (2 *
            (repulsion (Fin N) (a₀ * fundamentalCasimir (Fin N)) (2 * M) * τ ^ 4) - h))
          ((1 - ε) * min h (2 *
            (repulsion (Fin N) (a₀ * fundamentalCasimir (Fin N)) (2 * M) * τ ^ 4) - h)) ∧
        ∃ Q : ℕ, 4 * Q = 3 * N * L ∧ ∀ i, Ψ i ∈ numberSubspace κ (Fin 1 → ZMod L)
          ((Fin 1 → ZMod L) × Fin 1) (Finset.card : Finset (Fin N) → ℕ) Q := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨u₀, hb, ⟨f, hUl⟩, -, -, -⟩ := hq
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  obtain ⟨z₀, ζ, hζ, hz₀⟩ := exists_isPrimitiveRoot_specialUnitaryGroup (Fin N)
  have hζ' : IsPrimitiveRoot (ζ : ℂ) (Fintype.card (Fin N)) := IsPrimitiveRoot.coe_units_iff.2 hζ
  obtain ⟨a₁, c₀, ha₁, hc₀, ha₁1, H⟩ := exists_crystal hT hC.le hb hUl
    (fun g ↦ (Matrix.mem_specialUnitaryGroup_iff.1 g.property).2) hζ' hz₀
    (by rwa [Fintype.card_fin]) (2 * 1) hε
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
  intro L _ hL hLε r a₀ M θ τ m β t u s κ₁ ha₀ hM hθ hτ0 hτ hle hmod ht s' h hh hrep
  have hL3 : 3 ≤ L := by have := Nat.le_of_dvd (NeZero.pos L) hL; omega
  have : Fact (1 < L) := ⟨by omega⟩
  have : IsEmpty ((Fin 1 → ZMod L) × {μν : Fin 1 × Fin 1 // μν.1 < μν.2}) :=
    ⟨fun p ↦ absurd p.2.property (by simp [Subsingleton.elim p.2.val.1 p.2.val.2])⟩
  have hfree := hmod.free
  have hs := hfree.bipartite
  obtain ⟨w, hw, hwt⟩ := hmod.couplings c₀ hc₀
  have hR := isRing_torus hs hL
  set σ := a₀ * fundamentalCasimir (Fin N) with hσ
  have hσ0 : 0 < σ := mul_pos ha₀ hC
  set Δ := min σ M with hΔdef
  have hΔ : 0 < Δ := lt_min hσ0 hM
  have hRle := repulsion_le (n := Fin N) hΔ (min_le_left σ M) (by linarith : 0 ≤ 2 * M)
  rw [Fintype.card_fin] at hRle
  obtain ⟨h1, h2, h3, h4, h5⟩ := crystal_bounds hN1 hK hK' hΔ hθ ha₁ hτ0 hτ hRle hx₀0
    (min_le_left _ _) (hx₀'.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (hx₀'.trans ((min_le_left _ _).trans (min_le_right _ _)))
    (hx₀'.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hx₀'.trans ((min_le_right _ _).trans (min_le_right _ _))) hle hmod.abs_le hrep
  set W := repulsion (Fin N) σ (2 * M) * τ ^ 4 with hW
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
  have hmin : min h (2 * W - h) = 2 * J₂ := by
    rw [hJ₂, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1 <;> ring
  have hη : 6 * L * Real.exp (-(L / 4)) * min h (2 * W - h) = 2 * (3 * J₂ *
      Fintype.card ((Fin 1 → ZMod L) × Fin 1 ⊕ (Fin 1 → ZMod L)) *
        Real.exp (-(1 / 2 * Fintype.card {v // s v = false}))) := by
    rw [hmin, hcA, hcE, show (1 / 2 * (L / 2) : ℝ) = L / 4 by ring]; ring
  have hv : ∃ v, s v = false := by
    have h6 : 0 < Fintype.card {v // s v = false} := by
      have : (0 : ℝ) < Fintype.card {v // s v = false} := by
        rw [hcA]; have : (3 : ℝ) ≤ L := by exact_mod_cast hL3
        linarith
      exact_mod_cast this
    obtain ⟨v⟩ := Fintype.card_pos_iff.1 h6
    exact ⟨v.val, v.property⟩
  obtain ⟨Ψ, E', E₀, hE₀, hQ⟩ := H (plaq := hypercubicSquares L 1) (β := β) r
    hfree hmod.commute
    (fun v ↦ by
      refine le_trans (le_of_eq (congrArg Finset.card (Finset.filter_congr fun e _ ↦ ?_)))
        (card_filter_incident_hypercubicTorus v).le
      rw [eq_comm, @eq_comm _ ((hypercubicTorus L 1).dst e)])
    (MatterLattice.isLatticeSymmetry_hypercubicTorus fun _ ↦ 2)
    (fun g e k ↦ congrFun (hmod.link_eq g _ _) k) (fun e ↦ ht e.1 e.2) hR hv hw hwt
    (by positivity) h1 (ξ := s' - M) (J₂ := J₂) (h := h) (W := W)
    (by
      rw [← abs_of_nonneg (Nat.cast_nonneg (Fintype.card (Fin N)) : (0 : ℝ) ≤ _), ← abs_mul]
      rwa [show (Fintype.card (Fin N) : ℝ) * (s' - M) = h + κ₁ by linarith])
    h3 h4 (min_le_left _ _) (min_le_right _ _) h5
    (fun ν ↦ by
      have h6 := hmod.filling.wall (card_freeEnd_torus hs hL3) hR (s' - M) ν
      rw [hhξ] at h6
      exact h6) rfl
    (by rw [← hη, hmin]; exact mul_lt_mul_of_pos_right hLε (by linarith))
  rw [← hη, ← hmin] at hE₀
  refine ⟨Ψ, _, _, hE₀.congr_on (E' := -(2 * M * (Fintype.card (Fin N) *
    (Finset.univ.filter fun v ↦ s v = true).card))) fun ψ hψ x ↦ ?_, _, ?_, hQ⟩
  swap
  · have h6 := hR.two_mul_freeNumber
    rw [← Fintype.card_subtype] at h6
    have h7 : 2 * Fintype.card {v // s v = false} = L := by
      have : (2 : ℝ) * Fintype.card {v // s v = false} = L := by rw [hcA]; ring
      exact_mod_cast this
    have h8 : 2 * (Finset.univ.filter fun v ↦ s v = true).card = L := by
      have h9 := hmod.card_full
      rw [hcV] at h9
      exact_mod_cast h9
    have h9 : 4 * fullNumber s (ringFilling hL) = 3 * L := by rw [fullNumber_eq]; omega
    rw [Fintype.card_fin, mul_left_comm, h9]
    ring
  by_cases hx : ψ x = 0
  · rw [hx]; ring
  · rw [latticeEnergy_sub, latticeEnergy_eq_freeEnergy (Ji := Δ / 4) hfree.add_eq hmod.mass_eq
      (o := o) fun c ↦ by
        by_contra h
        exact hx (hψ.2 x c h)]
    push_cast
    ring

/-- **The crystal of quark matter in one dimension**, for `SU(N)`, `N ≥ 3`. See the module
docstring. The constants `x₀` and `C₀` depend on `N` and `ε` only. With
`W = (2 N / (σ + 2 M)³ + N / (σ (σ + 2 M)²)) τ⁴` and `h = N (s' - μ_c)`, the window of the chemical
potentials `s'` is `ε' W ≤ h ≤ (2 - ε') W`, and the couplings satisfy `θ⁵ / Δ⁴ ≤ x₀ ε' W`. -/
theorem IsQuarkLinkBasis.exists_crystal (hN : 3 ≤ N) (hT : IsColourBasis T)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {κ : Type} {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hq : IsQuarkLinkBasis μ T b ev o) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ C₀ : ℝ, 0 < x₀ ∧ 0 < C₀ ∧ ∀ {L : ℕ} [NeZero L], 4 ∣ L →
      6 * L * Real.exp (-(L / 4)) < 1 - ε →
      ∀ (r : (Fin 1 → ZMod L) ↪ ℕ) {a₀ M θ τ : ℝ} {m : (Fin 1 → ZMod L) → ℝ}
        (β : (Fin 1 → ZMod L) × {μν : Fin 1 × Fin 1 // μν.1 < μν.2} → ℂ)
        {t : (Fin 1 → ZMod L) × Fin 1 → ℂ},
      0 < a₀ → 0 < M → 0 < θ → IsStaggeredMass L 1 M m → (∀ e, ‖t e‖ = τ) → τ ≤ θ →
      (∀ v j, t (v + (fun _ ↦ 2), j) = t (v, j)) →
      θ ≤ x₀ * min (a₀ * fundamentalCasimir (Fin N)) M →
      ∃ μc : ℝ, |μc - (M + 2 * τ ^ 2 / (2 * M + a₀ * fundamentalCasimir (Fin N)))| ≤
          C₀ * θ ^ 4 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 3 ∧
        ∀ {s' h W ε' : ℝ}, h = N * (s' - μc) →
        W = repulsion (Fin N) (a₀ * fundamentalCasimir (Fin N)) (2 * M) * τ ^ 4 →
        ε' * W ≤ h → h ≤ (2 - ε') * W →
        θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 ≤ x₀ * (ε' * W) →
        ∃ (Ψ : Fin 2 → ConfigL2 ((Fin 1 → ZMod L) × Fin 1 ⊕ (Fin 1 → ZMod L)) (κ × Finset (Fin N)))
          (E' : Fin 2 → ℝ) (E₀ : ℝ),
          IsGappedGroundSpaceOn (physicalSubspace b (basis (Fin N)) (hypercubicTorus L 1)
              (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅)
            (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ (m v - s') * S.card)
            (∑ i, quarkTerm b (hypercubicTorus L 1) (hypercubicSquares L 1) β t r i) Ψ E' E₀
            (6 * L * Real.exp (-(L / 4)) * min h (2 * W - h)) ((1 - ε) * min h (2 * W - h)) ∧
          ∃ Q : ℕ, 4 * Q = 3 * N * L ∧ ∀ i, Ψ i ∈ numberSubspace κ (Fin 1 → ZMod L)
            ((Fin 1 → ZMod L) × Fin 1) (Finset.card : Finset (Fin N) → ℕ) Q := by
  obtain ⟨x₁, hx₁, H₁⟩ := hq.exists_crystal_ring hN hT hε
  obtain ⟨x₂, C₀, hx₂, hC₀, H₂⟩ := hq.exists_corners hN (d := 1) le_rfl
  refine ⟨min x₁ x₂, C₀, lt_min hx₁ hx₂, hC₀, ?_⟩
  intro L _ hL hLε r a₀ M θ τ m β t ha₀ hM hθ hm ht hτ htr hle
  have hΔ : 0 < min (a₀ * fundamentalCasimir (Fin N)) M := by
    have : NeZero N := ⟨by omega⟩
    have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
    exact lt_min (mul_pos ha₀ fundamentalCasimir_pos) hM
  have hP : ∀ p : (Fin 1 → ZMod L) × {μν : Fin 1 × Fin 1 // μν.1 < μν.2}, False :=
    fun p ↦ absurd p.2.property (by simp [Subsingleton.elim p.2.val.1 p.2.val.2])
  have hτ0 : 0 ≤ τ := by rw [← ht (0, 0)]; exact norm_nonneg _
  obtain ⟨u, s, κ₁, hmod, hμ, -⟩ := H₂ (by simpa using hL) r ha₀ hM hθ hm
    (fun p ↦ (hP p).elim) (β := β) (fun p ↦ (hP p).elim) ht hτ
    (hle.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hΔ.le))
  refine ⟨M + κ₁ / N, by simpa using hμ, ?_⟩
  rintro s' h W ε' hh rfl hlow hup hrep
  refine H₁ hL hLε r ha₀ hM hθ hτ0 hτ
    (hle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hΔ.le)) hmod htr hh (hrep.trans ?_)
  have h5 : 0 < θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 := by positivity
  have h6 := pos_of_mul_pos_right (h5.trans_le hrep) (lt_min hx₁ hx₂).le
  exact mul_le_mul (min_le_left _ _) (le_min hlow (by linarith)) h6.le hx₁.le

end YangMills

end LGT

end
