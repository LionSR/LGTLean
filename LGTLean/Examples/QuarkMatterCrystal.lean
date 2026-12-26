/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FreeVertexOrder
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

**The order.** The span of the two eigenvectors has an orthonormal basis `φ₀, φ₁` that looks like
the two crystals `c₀, c₁` (`LGT.YangMills.IsCrystalPair`), which the translation by two sites
exchanges: for every set `S` of vertices and every function `|f| ≤ 1` of the numbers of quarks on
`S`,

`|⟨φ_i, f φ_j⟩ - δ_{ij} f(c_i)| ≤ 2 ε |S| + 24 L e^{-L/4} / (1 - ε)`

(`LGT.YangMills.IsCrystalBasis`), whatever the distances in `S`. So in every normalized state in the
span the product of the deviations of `n_v` and `n_{v'}` from `N / 2`, in units of `N / 2`, has the
mean `± 1` of the crystals up to `8 ε` and a term that vanishes for `L → ∞`, at all distances
(`LGT.YangMills.IsCrystalBasis.norm_inner_product_sub_le`). The `φ_i` need not be eigenvectors.

The theorem is on the site picture of the states (`LGT.YangMills.MatterSites.physicalSubspace`). The
spectrum of the closed Hamiltonian on the Hilbert space is in
`LGTLean/Examples/QuarkMatterCrystalSpectrum.lean`. All is at strong coupling and a fixed lattice
spacing; nothing is claimed on the continuum limit. In dimension one there is no magnetic energy,
and nothing is claimed for `d ≥ 2`.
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
theorem crystal_bounds {N a₁ K K' Δ θ τ R h κ₁ : ℝ} (hN : 1 ≤ N) (hK : 0 < K)
    (hK' : 0 < K') (hΔ : 0 < Δ) (hθ : 0 < θ) (ha₁ : 0 < a₁) (hτ0 : 0 ≤ τ) (hτ : τ ≤ θ)
    (hR : R ≤ 3 * N / Δ ^ 3) {x₀ : ℝ} (hx₀ : 0 < x₀) (h0 : x₀ ≤ 1)
    (h1 : x₀ ≤ a₁ / (4 * K')) (h2 : x₀ ≤ a₁ / (208 * K)) (h3 : x₀ ≤ a₁ / (48 * N))
    (h4 : x₀ ≤ a₁ / (512 * K' ^ 5)) (hle : θ ≤ x₀ * Δ)
    (hκ : |κ₁| ≤ 13 * (K * θ / (Δ / 4)) * (Δ / 4))
    (hh : θ ^ 5 / Δ ^ 4 ≤ x₀ * min h (2 * (R * τ ^ 4) - h)) :
    K' * θ / (Δ / 4) ≤ a₁ ∧ |h + κ₁| ≤ a₁ * (Δ / 4) ∧
      0 < min (h / 2) (R * τ ^ 4 - h / 2) ∧
      min (h / 2) (R * τ ^ 4 - h / 2) ≤ a₁ * (Δ / 4) ∧
      (K' * θ / (Δ / 4)) ^ 5 * (Δ / 4) ≤ a₁ * min (h / 2) (R * τ ^ 4 - h / 2) ∧
      R * τ ^ 4 ≤ a₁ * (Δ / 4) := by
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
  refine ⟨?_, abs_le.2 ⟨by linarith [hκ'.1], by linarith [hκ'.2]⟩, hJ₂0, by linarith,
    ?_, by linarith⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hle hK'.le]
  · have h6 : (K' * θ / (Δ / 4)) ^ 5 * (Δ / 4) = 256 * K' ^ 5 * (θ ^ 5 / Δ ^ 4) := by
      field_simp; ring
    rw [h6]
    calc 256 * K' ^ 5 * (θ ^ 5 / Δ ^ 4) ≤ 256 * K' ^ 5 * (x₀ * (2 * J₂)) :=
          mul_le_mul_of_nonneg_left hh (by positivity)
      _ = x₀ * (512 * K' ^ 5) * J₂ := by ring
      _ ≤ a₁ * J₂ := mul_le_mul_of_nonneg_right h4' hJ₂0.le

/-- **The numbers of quarks in the two crystals** on the ring `ℤ/L`: `N` quarks at the vertices with
negative mass; `N` or none at the others, with a change under the translation by two sites, and
opposite in the two crystals. -/
structure IsCrystalPair {L : ℕ} (N : ℕ) (m : (Fin 1 → ZMod L) → ℝ)
    (c : Fin 2 → (Fin 1 → ZMod L) → ℕ) : Prop where
  full : ∀ i v, m v < 0 → c i v = N
  eq_or_eq : ∀ i v, c i v = 0 ∨ c i v = N
  translate : ∀ i v, 0 < m v → c i (v + fun _ ↦ 2) + c i v = N
  opposite : ∀ v, 0 < m v → c 0 v + c 1 v = N

/-- **The order in the two crystals**: the product of the deviations `2 c / N - 1 = ± 1` of the
numbers of quarks from half filling, at two vertices with positive mass, is the same in both. -/
theorem IsCrystalPair.product_eq {L N : ℕ} {m : (Fin 1 → ZMod L) → ℝ}
    {c : Fin 2 → (Fin 1 → ZMod L) → ℕ} (hc : IsCrystalPair N m c) (hN : 0 < N)
    {v v' : Fin 1 → ZMod L} (hv : 0 < m v) (hv' : 0 < m v') (i : Fin 2) :
    (2 * c i v / N - 1 : ℝ) * (2 * c i v' / N - 1) = (2 * c 0 v / N - 1) * (2 * c 0 v' / N - 1) ∧
      |(2 * c i v / N - 1 : ℝ) * (2 * c i v' / N - 1)| = 1 := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : ∀ i w, |(2 * c i w / N - 1 : ℝ)| = 1 := fun i w ↦ by
    rcases hc.eq_or_eq i w with h | h
    · rw [h]; simp
    · rw [h, mul_div_cancel_right₀ _ hN']; norm_num
  refine ⟨?_, by rw [abs_mul, h1, h1, one_mul]⟩
  have h2 : ∀ w, 0 < m w → (2 * c 1 w / N - 1 : ℝ) = -(2 * c 0 w / N - 1) := fun w hw ↦ by
    have h3 : (c 0 w : ℝ) + c 1 w = N := by exact_mod_cast hc.opposite w hw
    rw [eq_sub_of_add_eq' h3]
    field_simp
    ring
  fin_cases i
  · rfl
  · change (2 * c 1 v / N - 1 : ℝ) * (2 * c 1 v' / N - 1) = _
    rw [h2 v hv, h2 v' hv', neg_mul_neg]

/-- **Two states that look like the two crystals**: an orthonormal basis `φ₀, φ₁` of the span of
`Ψ₀, Ψ₁` such that for every set `S` of vertices and every function `|f| ≤ 1` of the numbers of
quarks on `S` the matrix elements `⟨φ_i, f φ_j⟩` and `δ_{ij} f(c_i)` differ by at most
`δ₁ |S| + δ₂`. The distances of the vertices in `S` do not occur. -/
structure IsCrystalBasis {L N : ℕ} {κ : Type*} (c : Fin 2 → (Fin 1 → ZMod L) → ℕ)
    (Ψ φ : Fin 2 → ConfigL2 ((Fin 1 → ZMod L) × Fin 1 ⊕ (Fin 1 → ZMod L)) (κ × Finset (Fin N)))
    (δ₁ δ₂ : ℝ) : Prop where
  orthonormal : Orthonormal ℂ φ
  mem_span : ∀ i, φ i ∈ Submodule.span ℂ (Set.range Ψ)
  near : ∀ (S : Finset (Fin 1 → ZMod L)) (f : ((Fin 1 → ZMod L) → ℕ) → ℝ),
    (∀ k, (∀ v, k v ≤ N) → |f k| ≤ 1) →
    (∀ k k' : (Fin 1 → ZMod L) → ℕ, (∀ v ∈ S, k v = k' v) → f k = f k') →
    ∀ A : ConfigL2 ((Fin 1 → ZMod L) × Fin 1 ⊕ (Fin 1 → ZMod L)) (κ × Finset (Fin N)) →L[ℂ]
      ConfigL2 ((Fin 1 → ZMod L) × Fin 1 ⊕ (Fin 1 → ZMod L)) (κ × Finset (Fin N)),
    (∀ ψ x, A ψ x = (f fun v ↦ (x (.inr v)).2.card : ℂ) * ψ x) → ∀ i j,
      ‖⟪φ i, A (φ j)⟫_ℂ - if i = j then (f (c i) : ℂ) else 0‖ ≤ δ₁ * S.card + δ₂

/-- **Long-range order in every low state.** Let `A` be the product of the deviations
`2 n_v / N - 1` of the numbers of quarks from half filling at two vertices `v, v'` with positive
mass. In every normalized combination `w` of the two low states its mean is the value `± 1` in the
two crystals, up to `2 (2 δ₁ + δ₂)`, for all distances of `v` and `v'`. -/
theorem IsCrystalBasis.norm_inner_product_sub_le {L N : ℕ} {κ : Type*}
    {m : (Fin 1 → ZMod L) → ℝ} {c : Fin 2 → (Fin 1 → ZMod L) → ℕ}
    {Ψ φ : Fin 2 → ConfigL2 ((Fin 1 → ZMod L) × Fin 1 ⊕ (Fin 1 → ZMod L)) (κ × Finset (Fin N))}
    {δ₁ δ₂ : ℝ} (h : IsCrystalBasis c Ψ φ δ₁ δ₂) (hc : IsCrystalPair N m c) (hN : 0 < N)
    (hδ : 0 ≤ δ₁) {v v' : Fin 1 → ZMod L} (hv : 0 < m v) (hv' : 0 < m v')
    {A : ConfigL2 ((Fin 1 → ZMod L) × Fin 1 ⊕ (Fin 1 → ZMod L)) (κ × Finset (Fin N)) →L[ℂ]
      ConfigL2 ((Fin 1 → ZMod L) × Fin 1 ⊕ (Fin 1 → ZMod L)) (κ × Finset (Fin N))}
    (hA : ∀ ψ x, A ψ x = (((2 * (x (.inr v)).2.card / N - 1) *
      (2 * (x (.inr v')).2.card / N - 1) : ℝ) : ℂ) * ψ x)
    {w : ConfigL2 ((Fin 1 → ZMod L) × Fin 1 ⊕ (Fin 1 → ZMod L)) (κ × Finset (Fin N))}
    (hw : w ∈ Submodule.span ℂ (Set.range Ψ)) (hw1 : ‖w‖ = 1) :
    ‖⟪w, A w⟫_ℂ - (((2 * c 0 v / N - 1) * (2 * c 0 v' / N - 1) : ℝ) : ℂ)‖ ≤
      2 * (2 * δ₁ + δ₂) := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∀ k : ℕ, k ≤ N → |(2 * k / N - 1 : ℝ)| ≤ 1 := fun k hk ↦ by
    have h2 : (k : ℝ) / N ≤ 1 := (div_le_one hN').2 (by exact_mod_cast hk)
    have h3 : 0 ≤ (k : ℝ) / N := by positivity
    rw [mul_div_assoc, abs_le]
    constructor <;> linarith
  -- the two bases have the same span
  have hs : Submodule.span ℂ (Set.range φ) = Submodule.span ℂ (Set.range Ψ) := by
    have := FiniteDimensional.span_of_finite ℂ (Set.finite_range Ψ)
    refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      exact h.mem_span i
    · rw [finrank_span_eq_card h.orthonormal.linearIndependent]
      exact finrank_range_le_card Ψ
  refine norm_inner_numberFunction_sub_le h.orthonormal (fun i j ↦ ?_) (hs ▸ hw) hw1
  have h2 := h.near {v, v'} (fun k ↦ (2 * k v / N - 1) * (2 * k v' / N - 1))
    (fun k hk ↦ by
      rw [abs_mul]
      exact mul_le_one₀ (h1 _ (hk v)) (abs_nonneg _) (h1 _ (hk v')))
    (fun k k' hk ↦ by
      rw [hk v (Finset.mem_insert_self _ _),
        hk v' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]) A hA i j
  rw [(hc.product_eq hN hv hv' i).1] at h2
  refine h2.trans (add_le_add_left ?_ _)
  have h3 : ((({v, v'} : Finset (Fin 1 → ZMod L)).card : ℕ) : ℝ) ≤ 2 := by
    exact_mod_cast Finset.card_le_two
  linarith [mul_le_mul_of_nonneg_left h3 hδ]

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
        (∃ Q : ℕ, 4 * Q = 3 * N * L ∧ ∀ i, Ψ i ∈ numberSubspace κ (Fin 1 → ZMod L)
          ((Fin 1 → ZMod L) × Fin 1) (Finset.card : Finset (Fin N) → ℕ) Q) ∧
        ∃ (c : Fin 2 → (Fin 1 → ZMod L) → ℕ) (φ : Fin 2 →
            ConfigL2 ((Fin 1 → ZMod L) × Fin 1 ⊕ (Fin 1 → ZMod L)) (κ × Finset (Fin N))),
          IsCrystalPair N m c ∧
          IsCrystalBasis c Ψ φ (2 * ε) (24 * L * Real.exp (-(L / 4)) / (1 - ε)) := by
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
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := crystal_bounds hN1 hK hK' hΔ hθ ha₁ hτ0 hτ hRle hx₀0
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
  obtain ⟨Ψ, E', E₀, hE₀, hQ, φ, hφ, hφs, hφn⟩ := H (plaq := hypercubicSquares L 1) (β := β) r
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
      have h6 := hmod.filling.wall (card_freeEnd_torus hs hL3) hR.toIsWallRing (s' - M) ν
      rw [hhξ] at h6
      exact h6) rfl
    (by rw [← hη, hmin]; exact mul_lt_mul_of_pos_right hLε (by linarith))
  rw [← hη, ← hmin] at hE₀
  refine ⟨Ψ, _, _, hE₀.congr_on (E' := -(2 * M * (Fintype.card (Fin N) *
    (Finset.univ.filter fun v ↦ s v = true).card))) fun ψ hψ x ↦ ?_, ⟨_, ?_, hQ⟩,
    fun i v ↦ if (s v || (ringFilling hL v ^^ decide (i = 1))) = true then N else 0, φ, ?_,
    ⟨hφ, hφs, fun S f hf0 hf A hA i j ↦ ?_⟩⟩
  rotate_left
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
  · have hsm : ∀ v, m v < 0 → s v = true := fun v hv ↦ by
      by_contra h6
      rw [hmod.mass_eq, ite_eq_right h6] at hv
      linarith
    have hsp : ∀ v, 0 < m v → s v = false := fun v hv ↦ by
      by_contra h6
      rw [Bool.not_eq_false] at h6
      rw [hmod.mass_eq, ite_eq_left h6] at hv
      linarith
    refine ⟨fun i v hv ↦ by simp [hsm v hv], fun i v ↦ ?_, fun i v hv ↦ ?_, fun v hv ↦ ?_⟩
    · split_ifs
      exacts [.inr rfl, .inl rfl]
    · have h6 : s (v + fun _ ↦ 2) = false := (hR.sublattice v).trans (hsp v hv)
      have h7 : ringFilling hL (v + fun _ ↦ 2) = !ringFilling hL v := hR.alternating v (hsp v hv)
      simp only [h6, h7, hsp v hv, Bool.false_or]
      cases ringFilling hL v <;> cases decide (i = 1) <;> simp
    · simp only [hsp v hv, Bool.false_or]
      cases ringFilling hL v <;> simp
  · have h6 := hφn (S.map .inr) A (fun X hX B hB ↦ commute_of_numberFunction r hf hA hX hB) i j
    have hf1 : ∀ x : (Fin 1 → ZMod L) × Fin 1 ⊕ (Fin 1 → ZMod L) → κ × Finset (Fin N),
        |f fun v ↦ (x (.inr v)).2.card| ≤ 1 := fun x ↦ hf0 _ fun v ↦
      (x (.inr v)).2.card_le_univ.trans (Fintype.card_fin N).le
    have h7 : ‖A‖ ≤ 1 := by
      refine A.opNorm_le_bound zero_le_one fun ψ ↦ ?_
      have h8 : A ψ = mulOp (fun x ↦ f fun v ↦ (x (.inr v)).2.card) 1 hf1 ψ :=
        lp.ext (funext fun x ↦ hA ψ x)
      rw [h8]
      exact ((mulOp _ _ _).le_opNorm ψ).trans
        (mul_le_mul_of_nonneg_right (norm_mulOp_le _ _ _ zero_le_one) (norm_nonneg _))
    have hε1 : 0 < 1 - ε := lt_of_le_of_lt (by positivity) hLε
    have h8 : 2 * (4 * (3 * J₂ * Fintype.card ((Fin 1 → ZMod L) × Fin 1 ⊕ (Fin 1 → ZMod L)) *
        Real.exp (-(1 / 2 * Fintype.card {v // s v = false}))) / ((1 - ε) * (2 * J₂))) =
          24 * L * Real.exp (-(L / 4)) / (1 - ε) := by
      rw [hcA, hcE, show (1 / 2 * (L / 2) : ℝ) = L / 4 by ring]
      field_simp
      ring
    have h9 := inner_ketL2_mul (A := A) hA
      (![alternatingState (Fin N) ((Fin 1 → ZMod L) × Fin 1) o s (ringFilling hL) false,
        alternatingState (Fin N) _ o s (ringFilling hL) true] i)
        (![alternatingState (Fin N) ((Fin 1 → ZMod L) × Fin 1) o s (ringFilling hL) false,
          alternatingState (Fin N) _ o s (ringFilling hL) true] j)
    have h10 : alternatingState (κ := κ) (Fin N) ((Fin 1 → ZMod L) × Fin 1) o s (ringFilling hL)
        false ≠ alternatingState (Fin N) _ o s (ringFilling hL) true := by
      obtain ⟨v, hv⟩ := hv
      exact fun h ↦ alternatingState_ne hv false (congrFun h (.inr v))
    have h11 : ∀ q : Bool, (fill (Fin N) q).card = if q = true then N else 0 := fun q ↦ by
      cases q <;> simp [fill]
    rw [h9, h8, Finset.card_map] at h6
    have h12 := h6.trans (mul_le_of_le_one_right (by positivity) h7)
    refine le_trans (le_of_eq (congrArg norm (congrArg _ ?_))) h12
    fin_cases i <;> fin_cases j
    · refine (ite_eq_left rfl).trans ((congrArg (fun k ↦ ((f k : ℝ) : ℂ))
        (funext fun v ↦ ?_)).trans (ite_eq_left rfl).symm)
      exact (h11 _).symm
    · exact (ite_eq_right zero_ne_one).trans (ite_eq_right h10).symm
    · exact (ite_eq_right one_ne_zero).trans (ite_eq_right h10.symm).symm
    · refine (ite_eq_left rfl).trans ((congrArg (fun k ↦ ((f k : ℝ) : ℂ))
        (funext fun v ↦ ?_)).trans (ite_eq_left rfl).symm)
      exact (h11 _).symm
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
          (∃ Q : ℕ, 4 * Q = 3 * N * L ∧ ∀ i, Ψ i ∈ numberSubspace κ (Fin 1 → ZMod L)
            ((Fin 1 → ZMod L) × Fin 1) (Finset.card : Finset (Fin N) → ℕ) Q) ∧
          ∃ (c : Fin 2 → (Fin 1 → ZMod L) → ℕ) (φ : Fin 2 →
              ConfigL2 ((Fin 1 → ZMod L) × Fin 1 ⊕ (Fin 1 → ZMod L)) (κ × Finset (Fin N))),
            IsCrystalPair N m c ∧
            IsCrystalBasis c Ψ φ (2 * ε) (24 * L * Real.exp (-(L / 4)) / (1 - ε)) := by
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
