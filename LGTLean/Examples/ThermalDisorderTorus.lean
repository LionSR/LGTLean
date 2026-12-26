/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MasslessThermal
import LGTLean.Examples.PatternTorus
import LGTLean.Examples.StaggeredTransition
import LGTLean.Examples.ThermalDisorder
import LGTLean.Reduction.ThermalExchange

/-!
# Massless quarks at strong coupling and high temperature

The Kogut–Susskind Hamiltonian of `SU(N)` with one species of massless fermions on the torus
`(ℤ/L)^D`, without a truncation of the links, with hopping amplitudes and coefficients of the
plaquettes of absolute value at most `θ` and the electric coupling `a`. In the window

`θ/ε₀ ≤ T ≤ a/y₀`

of temperatures, not empty for `θ ≤ (ε₀/y₀) a`, there is no long-range order:

* `LGT.YangMills.IsLinkBasis.exists_covariance_le_torus`: the correlations of all even operators
  decay exponentially with the distance, for every compact group of matrices.
* `LGT.YangMills.IsLinkBasis.exists_covariance_le_torus_mass`: the same for quarks with arbitrary
  masses, for example a staggered mass, with constants that do not depend on the masses.
* `LGT.YangMills.exists_staggered_correlation_le_torus`: for `SU(N)`, `N ≥ 2`, and even `L` the
  staggered density `s_v = (-1)^v (2 n_v/N - 1)` has the mean zero, and
  `|⟨s_v s_w⟩| ≤ C e^{-|v - w|}`.

`ε₀`, `y₀` and `C` depend on `N` and `D` only, not on the volume. The signs of the amplitudes are
arbitrary, so periodic and antiperiodic fermions are included, and every flux through the
plaquettes. The dimension `D` is arbitrary.

**What is not stated.** Order at lower temperature, which is a separate statement and is not used
here, and any statement on the decay for temperatures below `θ/ε₀` or above `a/y₀`.
-/

open Finset ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.ProductVacuum
open Matrix (specialUnitaryGroup)
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites RepFunctions GaugeSystem MatterLattice

/-- **The excited states of a link have a small weight at low temperature**, compared with the
electric coupling. -/
theorem IsLinkBasis.exists_sum_exp_le {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 < c) (hb : IsLinkBasis μ hD hU T b ev o c) {ε : ℝ} (hε : 0 < ε) :
    ∃ y₀ : ℝ, 0 < y₀ ∧ ∀ y, y₀ ≤ y → ∀ F : Finset κ,
      ∑ k ∈ F.erase o, Real.exp (-(y * ev k)) ≤ ε := by
  obtain ⟨Z, hZ1, hZ⟩ := exists_sum_exp_casimir_le_pow μ hD hU hT
  set K := Z * (1 + 1 / 1) ^ (2 * Fintype.card n ^ 2) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨1 + K / (ε * c), by positivity, fun y hy F ↦ ?_⟩
  have hy1 : K / (ε * c) ≤ y - 1 := by linarith
  have h1 : Real.exp (-((y - 1) * c)) * K ≤ ε := by
    have h2 : K / ε ≤ (y - 1) * c := by
      calc K / ε = K / (ε * c) * c := by field_simp
        _ ≤ _ := by gcongr
    have h3 := Real.add_one_le_exp ((y - 1) * c)
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    rw [div_le_iff₀ hε] at h2
    nlinarith
  refine le_trans ?_ h1
  calc _ ≤ ∑ k ∈ F.erase o, Real.exp (-((y - 1) * c)) * Real.exp (-(1 * ev k)) := by
        refine sum_le_sum fun k hk ↦ ?_
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h2 := hb.le_ev k (mem_erase.1 hk).1
        have h3 : 0 ≤ y - 1 := le_trans (by positivity) hy1
        nlinarith
    _ = Real.exp (-((y - 1) * c)) * ∑ k ∈ F.erase o, Real.exp (-(1 * ev k)) := (mul_sum _ _ _).symm
    _ ≤ _ := by
        gcongr
        exact hZ hb.haarInner_eq hb.casimir_eq (hb.ev_nonneg hc) one_pos _

/-! ### The torus -/

/-- **The distance on the torus**, the sum of the distances of the coordinates. -/
def latticeDist {L D : ℕ} (v w : Fin D → ZMod L) : ℕ := ∑ i, torusDist (v i) (w i)

theorem latticeDist_self {L D : ℕ} (v : Fin D → ZMod L) : latticeDist v v = 0 :=
  sum_eq_zero fun _ _ ↦ torusDist_self _

/-- The distance changes by at most one along a link. -/
theorem latticeDist_link {L D : ℕ} [NeZero L] (v : Fin D → ZMod L) (e : (Fin D → ZMod L) × Fin D) :
    latticeDist v ((hypercubicTorus L D).src e) ≤ latticeDist v ((hypercubicTorus L D).dst e) + 1 ∧
      latticeDist v ((hypercubicTorus L D).dst e) ≤
        latticeDist v ((hypercubicTorus L D).src e) + 1 := by
  obtain ⟨x, i⟩ := e
  set y : Fin D → ZMod L := x + Pi.single i 1 with hy
  have h0 : y i = x i + 1 := by rw [hy, Pi.add_apply, Pi.single_eq_same]
  have h1 : ∀ j ∈ univ.erase i, torusDist (v j) (y j) = torusDist (v j) (x j) := fun j hj ↦ by
    rw [hy, Pi.add_apply, Pi.single_eq_of_ne (mem_erase.1 hj).1, add_zero]
  change latticeDist v x ≤ latticeDist v y + 1 ∧ latticeDist v y ≤ latticeDist v x + 1
  rw [latticeDist, latticeDist, ← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i),
    sum_congr rfl h1, h0]
  have h2 := torusDist_add_one_le (v i) (x i)
  have h3 := torusDist_le_add_one (v i) (x i)
  omega

/-- At most `12 D²` terms are at a vertex of the torus. -/
theorem card_filter_fermionSites_torus_le {L D : ℕ} [NeZero L] [Fact (1 < L)]
    (v : Fin D → ZMod L) :
    #{i | v ∈ (fermionSites (hypercubicSquares L D) i).biUnion (siteEnds (hypercubicTorus L D))} ≤
      12 * D ^ 2 := by
  refine (card_le_card fun i hi ↦ ?_).trans (card_filter_quarkSites_torus_le (.inr v))
  refine mem_filter.2 ⟨mem_univ i, ?_⟩
  obtain ⟨s, hs, hv⟩ := mem_biUnion.1 (mem_filter.1 hi).2
  rcases i with p | e
  · obtain ⟨e, he, rfl⟩ := mem_map.1 hs
    refine mem_biUnion.2 ⟨e, he, ?_⟩
    have hv : v ∈ ({(hypercubicTorus L D).src e, (hypercubicTorus L D).dst e} : Finset _) := hv
    rcases mem_insert.1 hv with rfl | hv
    · simp [hopSites]
    · rw [mem_singleton.1 hv]
      simp [hopSites]
  · refine fermionSites_subset_quarkSites (.inr e) ?_
    have hv : v ∈ (fermionSites (hypercubicSquares L D) (.inr e)).biUnion
        (siteEnds (hypercubicTorus L D)) := mem_biUnion.2 ⟨s, hs, hv⟩
    rw [biUnion_fermionSites_inr] at hv
    rcases mem_insert.1 hv with rfl | hv
    · simp [fermionSites, hopSites]
    · rw [mem_singleton.1 hv]
      simp [fermionSites, hopSites]

/-! ### The theorems -/

/-- **Decay of correlations at high temperature on the torus**, for a compact gauge group and any
fermions with nonnegative gauge-invariant masses `M_v` and a gauge-invariant basis state `μ₀` of
energy zero. For every dimension `d` there are `ε₀`, `y₀ > 0` such that for `β₀ a ≥ y₀` and
`β₀ |t_e|`, `β₀ |β_p| ≤ β₀ θ ≤ ε₀` the correlations in the Gibbs state decay exponentially with the
distance `ℓ` of the regions of two even operators. The masses do not enter the constants. -/
theorem IsLinkBasis.exists_covariance_le_torus_of_matter {G : Type*} [Group G] {n : Type*}
    [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 < c) (hb : IsLinkBasis μ hD hU T b ev o c) {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) {m Mm : Type*} [Fintype m]
    [DecidableEq m] [AddCommGroup Mm] [Module ℂ Mm] (bm : Module.Basis m ℂ Mm) (μ₀ : m) (d : ℕ) :
    ∃ ε₀ y₀ : ℝ, 0 < ε₀ ∧ 0 < y₀ ∧ ∀ (L : ℕ) [NeZero L], 2 ≤ L →
      ∀ {matter : (Fin d → ZMod L) → Matter D (Module.End ℂ Mm)}
        {τ : (Fin d → ZMod L) → Module.End ℂ Mm} {q : (Fin d → ZMod L) → m → ℂ}
        {M : (Fin d → ZMod L) → m → ℝ} {a β₀ θ : ℝ} {t : (Fin d → ZMod L) × Fin d → ℂ}
        {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
        {r : (Fin d → ZMod L) ↪ ℕ} {η : Type*}
        {ψ : η → ConfigL2 (((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L)) (κ × m)}
        {lam p : η → ℝ} {z : ℝ},
      IsFermionMatter bm matter τ q → (∀ v ν, 0 ≤ M v ν) → (∀ v, M v μ₀ = 0) →
      (∀ v g, Commute ((matter v).charge g).val (diagonalEnd bm fun ν ↦ (M v ν : ℂ))) →
      (∀ v g, ((matter v).charge g).val (bm μ₀) = bm μ₀) →
      0 < a → 0 < β₀ → (∀ e, ‖t e‖ ≤ θ) → (∀ p, ‖β p‖ ≤ θ) → y₀ ≤ β₀ * a → β₀ * θ ≤ ε₀ →
      IsThermalFamily (latticeEnergy ev (fun _ ↦ a) M)
        (∑ i, fermionCoupling b bm (hypercubicTorus L d) matter τ r (hypercubicSquares L d) β t i)
          β₀ ψ lam p z →
      (∀ k, ψ k ∈ physicalSubspace b bm (hypercubicTorus L d) matter o μ₀) →
      (∀ x ∈ physicalSubspace b bm (hypercubicTorus L d) matter o μ₀,
        HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) →
      ∀ {A : Fin 2 → ConfigL2 (((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L)) (κ × m) →L[ℂ]
          ConfigL2 (((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L)) (κ × m)}
        {R : Fin 2 → Finset (((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L))} {ℓ : ℕ},
      (∀ i, A i ∈ (evenNet κ q μ₀ r).region (R i)) →
      Disjoint (R 0) (R 1) → (∀ i, (R i).Nonempty) →
      (∀ v ∈ (R 0).biUnion (siteEnds (hypercubicTorus L d)),
        ∀ w ∈ (R 1).biUnion (siteEnds (hypercubicTorus L d)), ℓ ≤ latticeDist w v) →
      ∀ {x₀₁ x₀ x₁ : ℂ}, HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, (A 0 * A 1) (ψ k)⟫_ℂ) x₀₁ →
        HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, A 0 (ψ k)⟫_ℂ) x₀ →
        HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, A 1 (ψ k)⟫_ℂ) x₁ →
        ‖x₀₁ - x₀ * x₁‖ ≤ covarianceConst (2 * Fintype.card (m)) #(R 0)
          #((R 0).biUnion (siteEnds (hypercubicTorus L d))) #(R 1)
          #((R 1).biUnion (siteEnds (hypercubicTorus L d))) * ‖A 0‖ * ‖A 1‖ * Real.exp (-ℓ) := by
  set ε₀ := disorderThreshold (Fintype.card n) (Fintype.card m) (12 * d ^ 2) with hε₀
  have hm : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos_iff.2 ⟨μ₀⟩
  have hε₀0 : 0 < ε₀ := by
    rw [hε₀, disorderThreshold]
    positivity
  obtain ⟨y₀, hy₀, hy⟩ := hb.exists_sum_exp_le hT hc hε₀0
  refine ⟨ε₀, y₀, hε₀0, hy₀, ?_⟩
  intro L _ hL matter τ q M a β₀ θ t β r η ψ lam p z hF hM0 hMμ hmass hμ₀ ha hβ₀ ht hβ hya hθ hψ
    hψP hψc A R ℓ hA hR hR0 hdist x₀₁ x₀ x₁ h₀₁ h₀ h₁
  have : Fact (1 < L) := ⟨hL⟩
  set Λ := hypercubicTorus L d with hΛ
  have hW : ((R 1).biUnion (siteEnds Λ)).Nonempty := by
    obtain ⟨s, hs⟩ := hR0 1
    rcases s with e | v
    · exact ⟨Λ.src e, mem_biUnion.2 ⟨_, hs, mem_insert_self _ _⟩⟩
    · exact ⟨v, mem_biUnion.2 ⟨_, hs, mem_singleton_self v⟩⟩
  -- the distance to the second region
  set δ : (Fin d → ZMod L) → ℕ := fun v ↦ ((R 1).biUnion (siteEnds Λ)).inf' hW
    fun w ↦ latticeDist w v with hδ
  have hδ1 : ∀ {v v' : Fin d → ZMod L}, (∀ w, latticeDist w v ≤ latticeDist w v' + 1) →
      δ v ≤ δ v' + 1 := fun {v v'} h ↦ by
    obtain ⟨w, hw, h1⟩ := exists_mem_eq_inf' hW fun w ↦ latticeDist w v'
    rw [hδ]
    dsimp only
    rw [h1]
    exact (inf'_le _ hw).trans (h w)
  refine hb.norm_covariance_le (a := fun _ ↦ a) (a₀ := a) (B := θ) (k := 12 * d ^ 2) (d := δ) hT hc
    hf hF r (fun p ↦ ?_) (fun p ↦ ?_) card_filter_fermionSites_torus_le hM0 hMμ hmass hμ₀ ha
    (fun _ ↦ le_rfl) hβ ht hβ₀ hθ (fun F ↦ ?_) hψ hψP hψc hA hR hR0
    (fun e ↦ ⟨hδ1 fun w ↦ (latticeDist_link w e).1, hδ1 fun w ↦ (latticeDist_link w e).2⟩)
    (fun v hv ↦ ?_) (fun v hv ↦ le_inf' hW _ fun w hw ↦ hdist v hv w hw) h₀₁ h₀ h₁
  · rw [← card_pos, card_links_hypercubicSquares]
    norm_num
  · rw [card_links_hypercubicSquares]
  · refine (sum_congr rfl fun k _ ↦ ?_).trans_le (hy (β₀ * a) hya F)
    rw [mul_assoc]
  · exact Nat.le_zero.1 ((inf'_le _ hv).trans_eq (latticeDist_self v))

/-- **Decay of correlations at high temperature for massless quarks and a compact gauge group.** For
every dimension `d` there are `ε₀`, `y₀ > 0` such that for `β₀ a ≥ y₀` and `β₀ |t_e|`,
`β₀ |β_p| ≤ β₀ θ ≤ ε₀` the correlations in the Gibbs state decay exponentially with the distance
`ℓ` of the regions of two even operators. -/
theorem IsLinkBasis.exists_covariance_le_torus {G : Type*} [Group G] {n : Type*} [Fintype n]
    [LinearOrder n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 < c) (hb : IsLinkBasis μ hD hU T b ev o c) {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) (d : ℕ) :
    ∃ ε₀ y₀ : ℝ, 0 < ε₀ ∧ 0 < y₀ ∧ ∀ (L : ℕ) [NeZero L], 2 ≤ L →
      ∀ {a β₀ θ : ℝ} {t : (Fin d → ZMod L) × Fin d → ℂ}
        {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
        {r : (Fin d → ZMod L) ↪ ℕ} {η : Type*}
        {ψ : η → ConfigL2 (((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L)) (κ × Finset n)}
        {lam p : η → ℝ} {z : ℝ},
      0 < a → 0 < β₀ → (∀ e, ‖t e‖ ≤ θ) → (∀ p, ‖β p‖ ≤ θ) → y₀ ≤ β₀ * a → β₀ * θ ≤ ε₀ →
      IsGaugeGibbs b ev o (hypercubicTorus L d) (hypercubicSquares L d) β t a r β₀
            ψ lam p z →
      ∀ {A : Fin 2 → ConfigL2 (((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L)) (κ × Finset n) →L[ℂ]
          ConfigL2 (((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L)) (κ × Finset n)}
        {R : Fin 2 → Finset (((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L))} {ℓ : ℕ},
      (∀ i, A i ∈ (evenNet κ (fockSign (Fin d → ZMod L) n) ∅ r).region (R i)) →
      Disjoint (R 0) (R 1) → (∀ i, (R i).Nonempty) →
      (∀ v ∈ (R 0).biUnion (siteEnds (hypercubicTorus L d)),
        ∀ w ∈ (R 1).biUnion (siteEnds (hypercubicTorus L d)), ℓ ≤ latticeDist w v) →
      ∀ {x₀₁ x₀ x₁ : ℂ}, HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, (A 0 * A 1) (ψ k)⟫_ℂ) x₀₁ →
        HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, A 0 (ψ k)⟫_ℂ) x₀ →
        HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, A 1 (ψ k)⟫_ℂ) x₁ →
        ‖x₀₁ - x₀ * x₁‖ ≤ covarianceConst (2 * Fintype.card (Finset n)) #(R 0)
          #((R 0).biUnion (siteEnds (hypercubicTorus L d))) #(R 1)
          #((R 1).biUnion (siteEnds (hypercubicTorus L d))) * ‖A 0‖ * ‖A 1‖ * Real.exp (-ℓ) := by
  obtain ⟨ε₀, y₀, hε₀, hy₀, H⟩ := hb.exists_covariance_le_torus_of_matter hT hc hf
    (FermionFock.basis n) ∅ d
  refine ⟨ε₀, y₀, hε₀, hy₀, ?_⟩
  intro L _ hL a β₀ θ t β r η ψ lam p z ha hβ₀ ht hβ hya hθ hG
  refine H L hL (isFermionMatter_fock_lattice hU) (fun _ _ ↦ le_rfl) (fun _ ↦ rfl) (fun _ g ↦ ?_)
    (fun _ g ↦ ?_) ha hβ₀ ht hβ hya hθ hG.thermal hG.physical hG.complete
  · have h8 : diagonalEnd (FermionFock.basis n) (fun _ ↦ ((0 : ℝ) : ℂ)) = 0 :=
      (FermionFock.basis n).ext fun k ↦ by rw [diagonalEnd_basis]; simp
    rw [h8]
    exact Commute.zero_right _
  · change FermionFock.secondQ (D g) _ = _
    have h2 : FermionFock.basis n ∅ = 1 := FermionFock.basis_empty
    rw [h2, FermionFock.secondQ_apply_one]

/-- **Decay of correlations at high temperature for quarks with any masses.** The masses `M_v` are
arbitrary real numbers, for example a staggered mass `M (-1)^v` of any size, and do not enter the
constants. The states of a vertex with a negative mass are labelled by the holes
(`LGT.YangMills.holeMatter`), so that the energies are `|M_v|` times the number of particles or
holes. As on the odd sublattice of staggered fermions, a vertex with a negative mass has the inverse
determinant as a background charge; for matrices of determinant one there is none. -/
theorem IsLinkBasis.exists_covariance_le_torus_mass {G : Type*} [Group G] {n : Type*} [Fintype n]
    [LinearOrder n] {D : G →* Matrix n n ℂ} {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
    {o : κ} {c : ℝ} (hc : 0 < c) (hb : IsLinkBasis μ hD hU T b ev o c) {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) (d : ℕ) :
    ∃ ε₀ y₀ : ℝ, 0 < ε₀ ∧ 0 < y₀ ∧ ∀ (L : ℕ) [NeZero L], 2 ≤ L →
      ∀ {a β₀ θ : ℝ} {t : (Fin d → ZMod L) × Fin d → ℂ}
        {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
        {r : (Fin d → ZMod L) ↪ ℕ} {η : Type*}
        {ψ : η → ConfigL2 (((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L)) (κ × Finset n)}
        {lam p : η → ℝ} {z : ℝ} (M : (Fin d → ZMod L) → ℝ),
      0 < a → 0 < β₀ → (∀ e, ‖t e‖ ≤ θ) → (∀ p, ‖β p‖ ≤ θ) → y₀ ≤ β₀ * a → β₀ * θ ≤ ε₀ →
      IsThermalFamily (latticeEnergy ev (fun _ ↦ a) fun v s ↦ |M v| * #s)
        (∑ i, fermionCoupling b (FermionFock.basis n) (hypercubicTorus L d)
          (fun v ↦ holeMatter D (M v)) (fun v ↦ holeParity n (M v)) r (hypercubicSquares L d) β t i)
          β₀ ψ lam p z →
      (∀ k, ψ k ∈ physicalSubspace b (FermionFock.basis n) (hypercubicTorus L d)
        (fun v ↦ holeMatter D (M v)) o ∅) →
      (∀ x ∈ physicalSubspace b (FermionFock.basis n) (hypercubicTorus L d)
        (fun v ↦ holeMatter D (M v)) o ∅, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) →
      ∀ {A : Fin 2 → ConfigL2 (((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L)) (κ × Finset n) →L[ℂ]
          ConfigL2 (((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L)) (κ × Finset n)}
        {R : Fin 2 → Finset (((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L))} {ℓ : ℕ},
      (∀ i, A i ∈ (evenNet κ (fun v s ↦ (-1) ^ #((holePerm (M v)).symm s)) ∅ r).region (R i)) →
      Disjoint (R 0) (R 1) → (∀ i, (R i).Nonempty) →
      (∀ v ∈ (R 0).biUnion (siteEnds (hypercubicTorus L d)),
        ∀ w ∈ (R 1).biUnion (siteEnds (hypercubicTorus L d)), ℓ ≤ latticeDist w v) →
      ∀ {x₀₁ x₀ x₁ : ℂ}, HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, (A 0 * A 1) (ψ k)⟫_ℂ) x₀₁ →
        HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, A 0 (ψ k)⟫_ℂ) x₀ →
        HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, A 1 (ψ k)⟫_ℂ) x₁ →
        ‖x₀₁ - x₀ * x₁‖ ≤ covarianceConst (2 * Fintype.card (Finset n)) #(R 0)
          #((R 0).biUnion (siteEnds (hypercubicTorus L d))) #(R 1)
          #((R 1).biUnion (siteEnds (hypercubicTorus L d))) * ‖A 0‖ * ‖A 1‖ * Real.exp (-ℓ) := by
  obtain ⟨ε₀, y₀, hε₀, hy₀, H⟩ := hb.exists_covariance_le_torus_of_matter hT hc hf
    (FermionFock.basis n) ∅ d
  refine ⟨ε₀, y₀, hε₀, hy₀, ?_⟩
  intro L _ hL a β₀ θ t β r η ψ lam p z M ha hβ₀ ht hβ hya hθ hψ hψP hψc A R ℓ hA hR hR0 hdist x₀₁
    x₀ x₁ h₀₁ h₀ h₁
  have hvac : ∀ (v : Fin d → ZMod L) (g : G), ((holeMatter D (M v)).charge g).val
      (FermionFock.basis n ∅) = FermionFock.basis n ∅ := fun v g ↦ charge_vacuum_hole (M v) g
  refine H L hL (M := fun v s ↦ |M v| * #s) (isFermionMatter_hole hU M)
    (fun v s ↦ mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
    (fun v ↦ by rw [card_empty, Nat.cast_zero, mul_zero])
    (fun v g ↦ commute_mass_hole (M v) g) (fun v g ↦ ?_) ha hβ₀ ht hβ hya hθ hψ hψP hψc
    hA hR hR0 hdist h₀₁ h₀ h₁
  rw [hvac v g]

/-! ### The staggered density -/

/-- **The staggered density** `s_v = (-1)^v (2 n_v/N - 1)` of a configuration on the torus. It is
one at every vertex if the even vertices are full and the odd ones empty, and minus one in the
opposite case. -/
abbrev torusStaggeredDensity {κ : Type*} {L d : ℕ} (N : ℕ) (v : Fin d → ZMod L)
    (x : ((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L) → κ × Finset (Fin N)) : ℝ :=
  staggeredDensity N (evenVertex L d) v (x (.inr v)).2.card

theorem torusStaggeredDensity_eq {κ : Type*} {L d N : ℕ} (v : Fin d → ZMod L)
    (x : ((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L) → κ × Finset (Fin N)) :
    torusStaggeredDensity N v x =
      (if evenVertex L d v then 1 else -1) * (2 * #(x (.inr v)).2 / N - 1) := by
  rw [torusStaggeredDensity, staggeredDensity]
  split_ifs <;> ring

theorem abs_torusStaggeredDensity_le {κ : Type*} {L d N : ℕ} (v : Fin d → ZMod L)
    (x : ((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L) → κ × Finset (Fin N)) :
    |torusStaggeredDensity N v x| ≤ 1 := by
  have h1 : |(if evenVertex L d v then 1 else -1 : ℝ)| = 1 := by split_ifs <;> simp
  rw [torusStaggeredDensity_eq, abs_mul, h1, one_mul, abs_le]
  have h2 : (#(x (.inr v)).2 : ℝ) ≤ N := by
    exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin N)
  have h3 : (0 : ℝ) ≤ #(x (.inr v)).2 := Nat.cast_nonneg _
  have h4 : 2 * (#(x (.inr v)).2 : ℝ) / N ≤ 2 := by
    rcases (Nat.cast_nonneg (α := ℝ) N).eq_or_lt with h5 | h5
    · rw [← h5, div_zero]
      norm_num
    · rw [div_le_iff₀ h5]
      linarith
  constructor <;> linarith [show 0 ≤ 2 * (#(x (.inr v)).2 : ℝ) / N by positivity]

/-- **The charge conjugation of `SU(N)` on the torus** for real couplings: a unitary operator that
preserves the gauge-invariant states, commutes with the terms, and changes the electric energy not
at all and the staggered densities by a sign. -/
theorem exists_torus_conjugation {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) {κ : Type}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
      (fundamentalCasimir (Fin N))) {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU (specialUnitaryHom (Fin N)))
      (linkUrev (specialUnitaryHom (Fin N)))) {D L : ℕ} [NeZero L] (hL : Even L)
    {t : (Fin D → ZMod L) × Fin D → ℂ}
    {β : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ}
    (r : (Fin D → ZMod L) ↪ ℕ) (ht : ∀ e, star (t e) = t e) (hβ : ∀ p, star (β p) = β p) (a : ℝ) :
    ∃ C : ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)) →L[ℂ]
        ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L)) (κ × Finset (Fin N)),
      (∀ φ χ, ⟪C φ, C χ⟫_ℂ = ⟪φ, χ⟫_ℂ) ∧
      (∀ ψ ∈ physicalSubspace b (FermionFock.basis (Fin N)) (hypercubicTorus L D)
          (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅,
        C ψ ∈ physicalSubspace b (FermionFock.basis (Fin N)) (hypercubicTorus L D)
          (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅) ∧
      Commute C (∑ i, quarkTerm b (hypercubicTorus L D) (hypercubicSquares L D) β t r i) ∧
      (∀ x y, C (ketL2 y) x ≠ 0 → latticeEnergy ev (fun _ ↦ a) (fun _ _ ↦ 0) x =
        latticeEnergy ev (fun _ ↦ a) (fun _ _ ↦ 0) y) ∧
      ∀ x y, C (ketL2 y) x ≠ 0 → ∀ (s : (Fin D → ZMod L) → Bool) v,
        staggeredDensity N s v (x (.inr v)).2.card =
          -staggeredDensity N s v (y (.inr v)).2.card := by
  classical
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have hs := evenVertex_dst (D := D) hL
  obtain ⟨Cj, hCj, hCjF, hCp, hCe⟩ := hb.exists_isConjugationOp hT hf
    (fun g ↦ g.property.2) (hypercubicTorus L D) r (hypercubicSquares L D) hβ ht
    isDualHom_specialUnitaryConj continuous_specialUnitaryConj surjective_specialUnitaryConj
    (η := fun v ↦ if evenVertex L D v then 1 else -1) (fun v ↦ by split_ifs <;> norm_num)
    (u := fun _ _ k ↦ ev k) fun _ _ ↦ by
      have h1 : diagonalEnd b (fun k ↦ (ev k : ℂ)) = casimir T := b.ext fun k ↦ by
        rw [diagonalEnd_basis, hb.casimir_eq]
      rw [h1]
      exact commute_dualLink_casimir _ hT
  refine ⟨Cj, fun φ χ ↦ ?_, hCjF, Commute.sum_right _ _ _ fun i _ ↦ ?_, fun x y hxy ↦ ?_,
    fun x y hxy s v ↦ ?_⟩
  · rw [← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg _ (DFunLike.congr_fun (Unitary.mem_iff.1 hCj.mem_unitary).1 χ)
  · rcases i with p | e
    · exact hCp p
    · have h2 := hs e
      refine hCe e (fun h ↦ ?_) ?_
      · rw [← h] at h2
        cases h3 : evenVertex L D ((hypercubicTorus L D).src e) <;> simp [h3] at h2
      · rw [h2]
        cases evenVertex L D ((hypercubicTorus L D).src e) <;> simp
  · rw [latticeEnergy, latticeEnergy]
    congr 1
    exact Finset.sum_congr rfl fun e _ ↦ congrArg (a * ·) (hCj.electric x y hxy true e)
  · have h2 := hCj.card_add x y hxy v
    rw [Fintype.card_fin] at h2
    exact staggeredDensity_of_add_eq (by omega) v h2

/-- **There is no long-range order at high temperature for `SU(N)` with massless quarks**, for a given
eigenbasis `b` of the electric energy of a link. See
`LGT.YangMills.exists_staggered_correlation_le_torus`. -/
theorem IsLinkBasis.exists_staggered_correlation_le_torus {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) {κ : Type}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
      (fundamentalCasimir (Fin N))) {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU (specialUnitaryHom (Fin N)))
      (linkUrev (specialUnitaryHom (Fin N)))) :
      ∀ d : ℕ, ∃ ε₀ y₀ : ℝ, 0 < ε₀ ∧ 0 < y₀ ∧ ∀ (L : ℕ) [NeZero L], Even L →
        ∀ {a β₀ θ : ℝ} {t : (Fin d → ZMod L) × Fin d → ℂ}
          {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
          (r : (Fin d → ZMod L) ↪ ℕ),
        0 < a → 0 < β₀ → (∀ e, star (t e) = t e) → (∀ e, ‖t e‖ ≤ θ) →
        (∀ p, star (β p) = β p) → (∀ p, ‖β p‖ ≤ θ) → y₀ ≤ β₀ * a → β₀ * θ ≤ ε₀ →
        (∃ (η : Type) (ψ : η → _) (lam p : η → ℝ) (z : ℝ),
          IsGaugeGibbs b ev o (hypercubicTorus L d) (hypercubicSquares L d) β t a r β₀
            ψ lam p z) ∧
        ∀ {η : Type} {ψ : η → _} {lam p : η → ℝ} {z : ℝ},
          IsGaugeGibbs b ev o (hypercubicTorus L d) (hypercubicSquares L d) β t a r β₀
            ψ lam p z →
          (∀ v, configMean p ψ (torusStaggeredDensity N v) = 0) ∧
          ∀ v w, v ≠ w →
            |configMean p ψ fun x ↦ torusStaggeredDensity N v x * torusStaggeredDensity N w x| ≤
              covarianceConst (2 * 2 ^ N) 1 1 1 1 * Real.exp (-latticeDist v w) := by
  classical
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  intro d
  obtain ⟨ε₀, y₀, hε₀, hy₀, H⟩ := hb.exists_covariance_le_torus hT hC hf d
  refine ⟨ε₀, y₀, hε₀, hy₀, ?_⟩
  intro L _ hLeven a β₀ θ t β r ha hβ₀ ht htθ hβ hβθ hya hθ
  have hL2 : 2 ≤ L := by
    obtain ⟨l, hl⟩ := hLeven
    have := NeZero.ne L
    omega
  have : Fact (1 < L) := ⟨hL2⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨η, ψ, lam, p, z, h1, h2, h3⟩ := hb.exists_isThermalFamily hT hC hf
      (hypercubicSquares L d) β t r ha hβ₀
    exact ⟨η, ψ, lam, p, z, ⟨h1, h2, h3⟩⟩
  intro η ψ lam p z hG
  have hF : IsFermionMatter (FermionFock.basis (Fin N))
      (fun _ : Fin d → ZMod L ↦ FermionFock.matter (specialUnitaryHom (Fin N)))
      (fun _ ↦ FermionFock.parity) (fockSign (Fin d → ZMod L) (Fin N)) :=
    isFermionMatter_fock_lattice specialUnitaryHom_mem_unitaryGroup
  obtain ⟨C, hCi, hCjF, hCt, hCu, hCd⟩ := exists_torus_conjugation (D := d) hN hT hb hf hLeven r ht
    hβ a
  have hmean : ∀ v, configMean p ψ (torusStaggeredDensity N v) = 0 := fun v ↦ by
    have h1 := hG.thermal.mean_eq_zero_of_exchange
      (isSelfAdjoint_sum _ fun i _ ↦ hF.isSelfAdjoint hf r i)
      (𝓥 := physicalSubspace b (FermionFock.basis (Fin N)) (hypercubicTorus L d)
        (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅)
      hG.physical hG.complete hCi hCjF hCt hCu (abs_torusStaggeredDensity_le v)
      fun x y hxy ↦ hCd x y hxy _ v
    exact_mod_cast (hG.thermal.hasSum_configMean (abs_torusStaggeredDensity_le v)).unique h1
  refine ⟨hmean, fun v w hvw ↦ ?_⟩
  -- the correlation
  set A : Fin 2 →
      ConfigL2 (((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L)) (κ × Finset (Fin N)) →L[ℂ]
        ConfigL2 (((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L)) (κ × Finset (Fin N)) :=
    fun i ↦ mulOp (torusStaggeredDensity N (![w, v] i)) 1 (abs_torusStaggeredDensity_le _) with hA
  have hAn : ∀ i, ‖A i‖ ≤ 1 := fun i ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun φ ↦ norm_mulOp_apply_le _ _ _ zero_le_one φ
  have hprod : ∀ x : ((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L) → κ × Finset (Fin N),
      |torusStaggeredDensity N v x * torusStaggeredDensity N w x| ≤ 1 := fun x ↦ by
    rw [abs_mul]
    exact (mul_le_mul (abs_torusStaggeredDensity_le v x) (abs_torusStaggeredDensity_le w x)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hA01 : A 0 * A 1 = mulOp
      (fun x ↦ torusStaggeredDensity N v x * torusStaggeredDensity N w x) 1
      hprod := ContinuousLinearMap.ext fun φ ↦ lp.ext (funext fun x ↦ by
    change (torusStaggeredDensity N w x : ℂ) * ((torusStaggeredDensity N v x : ℂ) * φ x) = _
    rw [mulOp_apply]
    push_cast
    ring)
  have key := H L hL2 ha hβ₀ htθ hβθ hya hθ hG (A := A) (R := fun i ↦ {.inr (![w, v] i)})
    (ℓ := latticeDist v w) (fun i ↦ (isSiteNet_evenNet _ _ r).mulOp_mem _ _ fun x x' hx ↦ by
      rw [torusStaggeredDensity_eq, torusStaggeredDensity_eq, hx]) (by simpa using hvw.symm)
    (fun i ↦ singleton_nonempty _) (fun v' hv' w' hw' ↦ by
      rw [singleton_biUnion] at hv' hw'
      rw [mem_singleton.1 hv', mem_singleton.1 hw']
      exact le_rfl)
    (hA01 ▸ hG.thermal.hasSum_configMean hprod)
    (hG.thermal.hasSum_configMean (abs_torusStaggeredDensity_le _))
    (hG.thermal.hasSum_configMean (abs_torusStaggeredDensity_le _))
  have hzero : ∀ i, configMean p ψ (torusStaggeredDensity N (![w, v] i)) = 0 := fun i ↦ hmean _
  rw [hzero, Complex.ofReal_zero, zero_mul, sub_zero, Complex.norm_real, Real.norm_eq_abs] at key
  have hc1 : ∀ i, #(({.inr (![w, v] i)} : Finset (((Fin d → ZMod L) × Fin d) ⊕
      (Fin d → ZMod L))).biUnion (siteEnds (hypercubicTorus L d))) = 1 := fun i ↦ by
    rw [singleton_biUnion]
    exact card_singleton _
  simp only [card_singleton, hc1, Fintype.card_finset, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at key
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  have hc0 : 0 ≤ covarianceConst (2 * 2 ^ N) 1 1 1 1 := by
    rw [covarianceConst, sourceCost]
    positivity
  calc covarianceConst (2 * 2 ^ N) 1 1 1 1 * ‖A 0‖ * ‖A 1‖
      ≤ covarianceConst (2 * 2 ^ N) 1 1 1 1 * 1 * 1 := by
        gcongr
        exacts [hAn 0, hAn 1]
    _ = _ := by rw [mul_one, mul_one]

/-- **There is no long-range order at high temperature for `SU(N)` with massless quarks.** Let
`N ≥ 2`. There is an eigenbasis `b` of the electric energy of a link of `SU(N)`, such that for every
dimension `d` there are `ε₀`, `y₀ > 0` and `C` with the following property. Let `L` be even, let the
hopping amplitudes `t_e` and the coefficients `β_p` of the plaquettes on the torus `(ℤ/L)^d` be
real, of any sign and of absolute value at most `θ`. Let the temperature `T = 1/β₀` satisfy

`θ/ε₀ ≤ T ≤ a/y₀`.

* The Gibbs state on the gauge-invariant states exists.
* The staggered density `s_v` has the mean zero in it.
* `|⟨s_v s_w⟩| ≤ C e^{-|v - w|}` for `v ≠ w`, with the distance `|v - w| = Σ_i |v_i - w_i|` on the
  torus. `C` depends on `N` only, `ε₀` and `y₀` on `N` and `d`. -/
theorem exists_staggered_correlation_le_torus {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∀ d : ℕ, ∃ ε₀ y₀ : ℝ, 0 < ε₀ ∧ 0 < y₀ ∧ ∀ (L : ℕ) [NeZero L], Even L →
        ∀ {a β₀ θ : ℝ} {t : (Fin d → ZMod L) × Fin d → ℂ}
          {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
          (r : (Fin d → ZMod L) ↪ ℕ),
        0 < a → 0 < β₀ → (∀ e, star (t e) = t e) → (∀ e, ‖t e‖ ≤ θ) →
        (∀ p, star (β p) = β p) → (∀ p, ‖β p‖ ≤ θ) → y₀ ≤ β₀ * a → β₀ * θ ≤ ε₀ →
        (∃ (η : Type) (ψ : η → _) (lam p : η → ℝ) (z : ℝ),
          IsGaugeGibbs b ev o (hypercubicTorus L d) (hypercubicSquares L d) β t a r β₀
            ψ lam p z) ∧
        ∀ {η : Type} {ψ : η → _} {lam p : η → ℝ} {z : ℝ},
          IsGaugeGibbs b ev o (hypercubicTorus L d) (hypercubicSquares L d) β t a r β₀
            ψ lam p z →
          (∀ v, configMean p ψ (torusStaggeredDensity N v) = 0) ∧
          ∀ v w, v ≠ w →
            |configMean p ψ fun x ↦ torusStaggeredDensity N v x * torusStaggeredDensity N w x| ≤
              covarianceConst (2 * 2 ^ N) 1 1 1 1 * Real.exp (-latticeDist v w) := by
  obtain ⟨κ, b, ev, o, f, hb, hf⟩ := exists_isLinkBasis_degree μ
    continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup hT (by
      have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
      exact hasLinkGap_specialUnitary hT)
  exact ⟨κ, b, ev, o, hb, hb.exists_staggered_correlation_le_torus hN hT hf.unitary⟩

end YangMills

end LGT

end
