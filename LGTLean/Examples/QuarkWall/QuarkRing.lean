/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkWall.WallDensity
import LGTLean.Examples.QuarkWall.WallResolution
import LGTLean.Examples.QuarkMatterWallBand

/-!
# The low states with one wall for `SU(N)` with staggered quarks on a ring

Consider `SU(N)` lattice gauge theory, `N ≥ 3`, with one species of staggered quarks on the ring
`ℤ/L`, without truncation of the links. The masses are `±M`, the hopping amplitudes have modulus
`τ` and are invariant under translation by two sites, and the electric energy of a link is `a₀`
times the Casimir operator, with value `a₀ C_F` in the fundamental representation. The chemical
potential `μ` is measured by `h = N (μ - M - κ₁/N)`, where `κ₁` is the energy of one filled vertex
of positive mass. Put `Δ = min (a₀ C_F, M)` and
`W = (2N/(a₀ C_F + 2M)³ + N/(a₀ C_F (a₀ C_F + 2M)²)) τ⁴` (`repulsion`), the repulsion of two such
vertices next to each other.

At strong coupling the vertices of negative mass are filled. Those of positive mass, called free,
are alternately full and empty; if `L ≡ 2` modulo `4` their number `L/2` is odd, and there is a
wall, a pair of neighbouring free vertices `(v, v+2)` that are both empty for `0 < h < W` and both
full for `W < h < 2W`. We prove for every `ε < 1/2` and `β₀ > 0`, with a constant `x` that depends
on `N`, `ε`, `β₀` and the link basis only, for `τ ≤ xΔ`, `τ⁵/Δ⁴ ≤ xW`, `L > 4` with
`8 L e^{-L/4} ≤ ε β₀`, and `g ≥ β₀ W`, where `g = min (h, W - h)` or `g = min (h - W, 2W - h)`:

the Hamiltonian on the physical states has exactly `L/2` eigenvalues below `E₀ + (1 - ε) g`; they
lie in `[E₀, E₀ + εg]`, belong to the quark number `3NL/4 ∓ N/2`, and their eigenspace has an
orthonormal basis labelled by the positions of the wall. In this basis measurements of quark
numbers on a set `S` of vertices have the classical values up to `ε² |S|/2 + 3ε`.

The states are represented by functions of the configurations of sites and links, and the
normalization is that of `LGTLean.Examples.QuarkMatterWallBand`.

## Main definitions

* `LGT.YangMills.HasResolvedWall`: the conclusion for a given quark number and gap.

## Main results

* `LGT.YangMills.IsQuarkLinkBasis.exists_resolved_ring`: the theorem.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
open Matrix (specialUnitaryGroup)
open scoped lp TensorProduct InnerProductSpace

noncomputable section

attribute [-instance] LGT.DualWeights.instMeasurableSpaceSU

namespace LGT.YangMills

open RepFunctions GaugeSystem MatterSites FermionFock

/-- For every free vertex `v` (`s v = false`) there is an eigenvector of `d + T` in `K`,
orthonormal and with quark number `Q`, with energies in `[E₀, E₀ + εg]`, such that the energies on
the orthogonal complement in `K` are at least `E₀ + (1 - ε) g`; and the span of these eigenvectors
has an orthonormal basis `φ_v` with the occupation numbers of a wall at `(v, σ v)`, full for
`b = true` and empty for `b = false`, up to the errors `ε²/2` for each vertex and `3ε`. The
vectors `φ_v` need not be eigenvectors. -/
def HasResolvedWall {V E κ n : Type*} [Fintype V] [Fintype E] [Fintype n] [DecidableEq V]
    (s : V → Bool) (σ : V → V) (b : Bool) (Q : ℕ) (g ε E₀ : ℝ)
    (K : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × Finset n))) (d : (E ⊕ V → κ × Finset n) → ℝ)
    (T : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n)) : Prop :=
  ∃ (Ψ : {v // s v = false} → ConfigL2 (E ⊕ V) (κ × Finset n)) (E' : {v // s v = false} → ℝ),
    IsGappedGroundSpaceOn K d T Ψ E' E₀ (ε * g) ((1 - ε) * g) ∧
    (∀ i, Ψ i ∈ numberSubspace κ V E (Finset.card : Finset n → ℕ) Q) ∧
    ∃ c φ, IsWallShape (Fintype.card n) s σ b c ∧ IsNumberProfile c Ψ φ (ε ^ 2 / 2) (3 * ε)

variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}

/-- For `N ≥ 1` and `K, K', a > 0` there is `x ∈ (0, 1]` below five given positive bounds. -/
private theorem choose_wall_scale (N : ℝ) (hN : 1 ≤ N) {K K' a : ℝ}
    (hK : 0 < K) (hK' : 0 < K') (ha : 0 < a) :
    ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ x ≤ a / (4 * K') ∧ x ≤ a / (208 * K) ∧
      x ≤ a / (48 * N) ∧ x ≤ a / (512 * K' ^ 5) := by
  have hn : 0 < N := by linarith
  refine ⟨min 1 (min (a / (4 * K')) (min (a / (208 * K))
    (min (a / (48 * N)) (a / (512 * K' ^ 5))))), by positivity, ?_⟩
  simp only [← le_min_iff]
  exact le_rfl

/-- **The low states on a ring with `L ≡ 2` modulo `4`.** Let `N ≥ 3`, `0 < ε < 1/2` and `β₀ > 0`.
There is `x > 0` such that for all `L > 4`, `L ≡ 2` modulo `4`, with `8 L e^{-L/4} ≤ ε β₀`, all
couplings with `τ ≤ x min (a₀ C_F, M)` and `τ⁵ / min (a₀ C_F, M)⁴ ≤ xW`, hopping amplitudes
invariant under translation by two sites, and all `h ≠ W` with `g ≥ β₀ W`, where
`g = min (h, W - h)` for `h < W` and `g = min (h - W, 2W - h)` for `h > W`: the `L/2` low states
are described by the position of a wall in the sense of `HasResolvedWall`, with quark number
`3NL/4 - N/2` and an empty wall for `h < W`, and with `3NL/4 + N/2` and a full wall for `h > W`. -/
theorem IsQuarkLinkBasis.exists_resolved_ring (hN : 3 ≤ N) (hT : IsColourBasis T)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {κ : Type} {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hq : IsQuarkLinkBasis μ T b ev o) {ε β₀ : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2)
    (hβ : 0 < β₀) :
    ∃ x : ℝ, 0 < x ∧ ∀ {L : ℕ} [NeZero L], 4 < L → L % 4 = 2 →
      8 * L * Real.exp (-(L / 4)) ≤ ε * β₀ →
      ∀ (r : (Fin 1 → ZMod L) ↪ ℕ) {a₀ M τ : ℝ} {m : (Fin 1 → ZMod L) → ℝ}
        {β : (Fin 1 → ZMod L) × {μν : Fin 1 × Fin 1 // μν.1 < μν.2} → ℂ}
        {t : (Fin 1 → ZMod L) × Fin 1 → ℂ}
        {u : Bool → (Fin 1 → ZMod L) × Fin 1 → κ → ℝ} {s : (Fin 1 → ZMod L) → Bool} {κ₁ : ℝ},
      0 < a₀ → 0 < M → 0 < τ → τ ≤ x * min (a₀ * fundamentalCasimir (Fin N)) M →
      IsTorusModel T b ev o r a₀ M τ τ m β t u s κ₁ →
      (∀ v j, t (v + (fun _ ↦ 2), j) = t (v, j)) →
      ∀ {μ' h W g : ℝ}, h = N * (μ' - (M + κ₁ / N)) →
      W = repulsion (Fin N) (a₀ * fundamentalCasimir (Fin N)) (2 * M) * τ ^ 4 →
      τ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 ≤ x * W →
      β₀ * W ≤ g →
      (h < W ∧ g = min h (W - h) ∨ W < h ∧ g = min (h - W) (2 * W - h)) →
      Fintype.card {v // s v = false} = L / 2 ∧
      ∃ (Q : ℕ) (E₀ : ℝ), (h < W → 4 * Q + 2 * N = 3 * N * L) ∧
        (W < h → 4 * Q = 3 * N * L + 2 * N) ∧
        HasResolvedWall s (fun v ↦ v + fun _ ↦ 2) (decide (W < h)) Q g ε E₀
          (physicalSubspace b (basis (Fin N)) (hypercubicTorus L 1)
            (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅)
          (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ (m v - μ') * S.card)
          (∑ i, quarkTerm b (hypercubicTorus L 1) (hypercubicSquares L 1) β t r i) := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨u₀, hb, ⟨f, hUl⟩, -, -, -⟩ := hq
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  obtain ⟨z₀, ζ, hζ, hz₀⟩ := exists_isPrimitiveRoot_specialUnitaryGroup (Fin N)
  have hζ' : IsPrimitiveRoot (ζ : ℂ) (Fintype.card (Fin N)) := IsPrimitiveRoot.coe_units_iff.2 hζ
  -- Reserve an eighth of the width for the relative gap loss and make
  -- the cost per observed site quadratic in the requested precision.
  let ρ := min (ε ^ 2 / 4) (ε * β₀ / 8)
  have hρ₁ : ρ ≤ ε ^ 2 / 4 := min_le_left _ _
  have hρε : ρ ≤ ε := by nlinarith
  have hρ₂ : ρ ≤ 1 / 8 := by nlinarith
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨a, c₀, ha, hc, ha1, H⟩ :=
    exists_wall_profiles_leakage hT hC.le hb hUl
      (fun g ↦ (Matrix.mem_specialUnitaryGroup_iff.1 g.property).2) hζ' hz₀
      (by rwa [Fintype.card_fin]) (2 * 1) hρ
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hn' : 0 < (N : ℝ) := by linarith
  have hK : 0 < couplingConstant N 1 4 :=
    lt_of_lt_of_le (by positivity) (le_couplingConstant (by norm_num))
  have hK' : 0 < couplingConstant N 1 c₀ := lt_of_lt_of_le (by positivity) (le_couplingConstant hc)
  obtain ⟨x₀, hx, hx₁, h₁, h₂, h₃, h₄⟩ := choose_wall_scale N hn hK hK' ha
  refine ⟨min x₀ (x₀ * β₀), by positivity, ?_⟩
  intro L _ hL ho hsize r a₀ M τ m β t u s κ₁ ha₀ hM hτ hτx hmod ht μ' h W g hh hW hsmall hβg hg
  have : Fact (1 < L) := ⟨by omega⟩
  have : IsEmpty ((Fin 1 → ZMod L) × {μν : Fin 1 × Fin 1 // μν.1 < μν.2}) :=
    ⟨fun p ↦ absurd p.2.property (by simp [Subsingleton.elim p.2.val.1 p.2.val.2])⟩
  let Δ := min (a₀ * fundamentalCasimir (Fin N)) M
  have hΔ : 0 < Δ := lt_min (mul_pos ha₀ hC) hM
  have hW0 : 0 < W := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hsmall) (by positivity)
  have hg0 : 0 < g := (mul_pos hβ hW0).trans_le hβg
  let J₂ := min (h / 2) (W - h / 2)
  have hg' : g ≤ min h (2 * W - h) ∧ J₂ + g ≤ W ∧ J₂ ≤ W / 2 := by
    unfold J₂
    rcases hg with ⟨hlt, rfl⟩ | ⟨hlt, rfl⟩
    · have h1 := min_le_right h (W - h)
      have h2 := min_le_left h (W - h)
      have h3 := min_le_left (h / 2) (W - h / 2)
      exact ⟨le_min h2 (by linarith), by linarith, by linarith⟩
    · have h1 := min_le_left (h - W) (2 * W - h)
      have h2 := min_le_right (h - W) (2 * W - h)
      have h3 := min_le_right (h / 2) (W - h / 2)
      exact ⟨le_min (by linarith) h2, by linarith, by linarith⟩
  have hsmall' : τ ^ 5 / Δ ^ 4 ≤ x₀ * min h (2 * W - h) := by
    refine hsmall.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) hW0.le).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hβg.trans hg'.1) hx.le
  have hR := repulsion_le (n := Fin N) hΔ (min_le_left _ _) (by linarith : 0 ≤ 2 * M)
  rw [Fintype.card_fin] at hR
  rw [hW] at hsmall'
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ :=
    crystal_bounds hn hK hK' hΔ hτ ha hτ.le le_rfl hR hx hx₁ h₁ h₂ h₃ h₄
      (hτx.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hΔ.le)) hmod.abs_le hsmall'
  rw [← hW] at hb3 hb4 hb5 hb6
  have hhξ : Fintype.card (Fin N) * (μ' - M) - κ₁ = h := by
    rw [Fintype.card_fin, hh]
    field_simp
    ring
  have hξ : Fintype.card (Fin N) * |μ' - M| ≤ a * (Δ / 4) := by
    rw [← abs_of_nonneg (Nat.cast_nonneg (Fintype.card (Fin N)) : (0 : ℝ) ≤ _), ← abs_mul,
      show (Fintype.card (Fin N) : ℝ) * (μ' - M) = h + κ₁ by linarith]
    exact hb2
  have hL3 : 3 ≤ L := by omega
  have hs := hmod.free.bipartite
  have hring := isWallRing_torus hs hL3
  have hq2 := card_freeEnd_torus hs hL3
  have hcard : Fintype.card (Fin 1 → ZMod L) = L := by simp [ZMod.card]
  let ℓ := (Finset.univ.filter fun v ↦ s v = true).card
  have hℓ : 2 * ℓ = L := by
    have hc' := hmod.card_full
    rw [hcard] at hc'
    exact_mod_cast hc'
  have hA : Fintype.card {v // s v = false} = L / 2 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun v ↦ s v = true)
    simp only [Finset.card_univ, hcard, Bool.not_eq_true] at h1
    rw [Fintype.card_subtype]
    unfold ℓ at hℓ
    omega
  have hodd : ℓ % 2 = 1 := by omega
  obtain ⟨m₀, p, hp⟩ := hring.exists_one_wall_family hs hq2 hodd hg0 hg
  have hres : 2 * ρ * J₂ + 2 * (3 * J₂ *
      Fintype.card ((Fin 1 → ZMod L) × Fin 1 ⊕ (Fin 1 → ZMod L)) *
        Real.exp (-(1 / 2 * Fintype.card {v // s v = false}))) ≤ ε * ((1 - ρ) * g) := by
    have hcA : (Fintype.card {v // s v = false} : ℝ) = L / 2 := by
      have hh' : 2 * Fintype.card {v // s v = false} = L := by omega
      have h1 : (2 : ℝ) * Fintype.card {v // s v = false} = L := by exact_mod_cast hh'
      linarith
    have hcE : (Fintype.card ((Fin 1 → ZMod L) × Fin 1 ⊕ (Fin 1 → ZMod L)) : ℝ) = 2 * L := by
      simp [Fintype.card_sum, Fintype.card_prod, hcard, two_mul]
    rw [hcE, hcA, show (1 / 2 * (L / 2) : ℝ) = L / 4 by ring]
    have h1 : 2 * ρ + 12 * L * Real.exp (-(L / 4)) ≤ 7 / 4 * (ε * β₀) := by
      linarith [show ρ ≤ ε * β₀ / 8 from min_le_right _ _]
    have h2 := mul_le_mul h1 hg'.2.2 hb3.le (by positivity)
    linarith only [h2, mul_le_mul_of_nonneg_left hβg hε.le,
      mul_le_mul_of_nonneg_right hρ₂ (mul_pos hε hg0).le]
  have hwidth := hres.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hg0.le (by linarith : 1 - ρ ≤ 1)) hε.le)
  obtain ⟨w, hw, hw'⟩ := hmod.couplings c₀ hc
  obtain ⟨Ψ, E', E₀, hΨ, hnum, φ, hprof⟩ :=
    H (plaq := hypercubicSquares L 1) (β := β) r hmod.free hmod.commute
      (fun v ↦ by
        refine le_trans (le_of_eq (congrArg Finset.card (Finset.filter_congr fun e _ ↦ ?_)))
          (card_filter_incident_hypercubicTorus v).le
        rw [eq_comm, @eq_comm _ ((hypercubicTorus L 1).dst e)])
      (MatterLattice.isLatticeSymmetry_hypercubicTorus fun _ ↦ 2) hring
      (fun j e k ↦ congrFun (hmod.link_eq j _ _) k) (fun e ↦ ht e.1 e.2)
      hw hw' (by positivity) hb1 hξ hb3 hb4 rfl hb5
      (fun ν ↦ by
        have h1 := hmod.filling.wall hq2 hring (μ' - M) ν
        rw [hhξ, ← hW] at h1
        exact h1)
      hp (by omega) hg0
      (hg'.2.1.trans (hb6.trans (mul_le_of_le_one_left (by positivity) (ha1.trans (by norm_num)))))
      hρε hε2 hwidth
  rw [Fintype.card_fin] at hnum
  refine ⟨hA, N * m₀, E₀ - 2 * M * (Fintype.card (Fin N) * (ℓ : ℝ)), fun hlt ↦ ?_,
    fun hlt ↦ ?_, Ψ, (fun i ↦ E' i + -(2 * M * (Fintype.card (Fin N) * (ℓ : ℝ)))),
    ?_, hnum, _, φ, hp.shape hring.sublattice (Fintype.card (Fin N)), ?_⟩
  · have h1 : 2 * m₀ + 1 = 3 * ℓ := hp.below hlt
    rw [← hℓ, show 4 * (N * m₀) + 2 * N = 2 * N * (2 * m₀ + 1) by ring, h1]
    ring
  · have h1 : 2 * m₀ = 3 * ℓ + 1 := hp.above hlt
    rw [← hℓ, show 4 * (N * m₀) = 2 * N * (2 * m₀) by ring, h1]
    ring
  · rw [sub_eq_add_neg]
    apply hΨ.congr_on
    intro ψ hψ y
    by_cases h0 : ψ y = 0
    · rw [h0]; ring
    · rw [latticeEnergy_sub, latticeEnergy_eq_freeEnergy (Ji := Δ / 4) hmod.free.add_eq
        hmod.mass_eq (o := o) fun v ↦ by
          by_contra hv
          exact h0 (hψ.2 y v hv)]
      unfold ℓ
      push_cast
      ring
  · apply hprof.mono (by linarith only [hρ₁])
    exact mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (mul_pos (by linarith : 0 < 1 - ρ) hg0)).2 hres) (by norm_num)

end LGT.YangMills
