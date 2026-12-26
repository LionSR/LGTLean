/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SpatialAreaLawTorus

/-!
# The area law of the spatial Wilson loops at every temperature

The pure gauge theory of a compact group `G` of unitary `N × N` matrices on a finite lattice,

`H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + h.c.)`, `a_e ≥ a > 0`,

without a cutoff of the links, where the electric energy of a link has a gap. Let a central element
of `G` be `ζ 1` with a primitive root of unity `ζ` of the order `m`, and let `0 < q ≤ 1`. There is
`x₀ > 0`, which does not depend on the temperature and on the size of the lattice, such that for
`|β_p| ≤ x₀ a` and **every** temperature `T > 0`

`|⟨W_C⟩_T| ≤ N 2^{|C|} q^A`

in the Gibbs state on the gauge-invariant states, for every closed path `C` whose area modulo `m` is
at least `A` (`LGT.YangMills.exists_norm_thermal_wilsonLoop_le_of_ratio`). For `SU(N)`, `N ≥ 2`, on
`(ℤ/L)^d`: `|⟨W_{R×S}⟩_T| ≤ N 4^{R+S} q^{R S}` (`LGT.YangMills.exists_spatial_areaLaw_of_ratio`).
For `q < 1` the spatial string tension is at least `log (1/q) > 0`, uniformly in the temperature.

*Proof.* If `a / T` is bounded, then `|β_p| / T` is small, and this is
`LGTLean/Examples/SpatialAreaLaw.lean`. Otherwise the time `1/T` is cut into slabs of a length of
the order of `1/a`. In one slab the heat kernels of the links are close to one, since the electric
energy has a gap, and the magnetic factors too. The paths in a slab are functions of independent
variables, and the area law for groups of variables applies, a group for every link of the lattice.
The charge of the loop can be compensated by plaquettes at any times, but plaquettes far from the
time of the loop have to be connected to it by links with small factors, so that the number of the
slabs does not enter (`LGTLean/Reduction/CellKernels.lean`, `LGTLean/Net/ColouredSurface.lean`).

**Scope.** `|β| / a` is small: the strong coupling of the Hamiltonian theory. There is no statement
on the continuum limit, in which `|β| / a → ∞`.
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions Filter Topology LGT.FluxTail
open scoped InnerProductSpace lp TensorProduct ComplexOrder

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

namespace YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*}

section General

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)}
  {ev : κ → ℝ} {o : κ} {c₀ : ℝ}

/-- **The area law of the spatial Wilson loops at every temperature.** Let `G` be a compact group of
unitary `N × N` matrices (in the faithful representation `D`) with a central element `ζ 1`, `ζ` a
primitive root of unity of the order `m`, and with a gap `c₀ > 0` of the electric energy of a link.
Let `0 < q ≤ 1`, and let `k`, `l` be numbers. There is `x₀ > 0` such that for
`H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + h.c.)`, `a_e ≥ a > 0`, `|β_p| ≤ x₀ a`, on every finite lattice
with at most `k` plaquettes at a link and at most `l` links in a plaquette, at **every** inverse
temperature `β₀ > 0`, for every closed path `C` whose area modulo `m` is at least `A`:

`|Σ_i e^{-β₀ ω_i} ⟨φ_i, W_C φ_i⟩| ≤ N 2^{|C|} q^A Σ_i e^{-β₀ ω_i}`,

with an orthonormal basis `φ_i` of the gauge-invariant states, of eigenvectors of `H` with the
eigenvalues `ω_i`. Both sums converge. -/
theorem exists_norm_thermal_wilsonLoop_le_of_ratio (hb : IsLinkBasis μ hD hU T b ev o c₀)
    (hc₀ : 0 < c₀) (hT : IsColourBasis T) (hinj : Function.Injective D) {m : ℕ} (hm : m ≠ 0)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {z₀ : G} (hz₀ : D z₀ = ζ • 1) (k l : ℕ) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      [Fintype P] {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x},
      (∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ k) →
      (∀ p, (plaq p).2.links.card ≤ l) →
      ∀ {a₀ : ℝ} {a : E → ℝ} {β : P → ℂ} {β₀ : ℝ}, 0 < a₀ → (∀ e, a₀ ≤ a e) →
        (∀ p, ‖β p‖ ≤ x₀ * a₀) → 0 < β₀ →
      ∀ {I : Type*} {φ : I → ℓ²((V → Unit) × (E → κ), ℂ)} {ω : I → ℝ},
        IsInvariantEigenbasis (noMatterBasis V) b Λ (noMatter V D) ev plaq a β φ ω →
        ∀ {x : V} (C : Λ.Path x x) {A : ℕ}, HasAreaAtLeast plaq C m A →
          (Summable fun i ↦ Real.exp (-(β₀ * ω i))) ∧
          (Summable fun i ↦ (Real.exp (-(β₀ * ω i)) : ℂ) * ⟪φ i, loopObservable hb C (φ i)⟫_ℂ) ∧
          ‖∑' i, (Real.exp (-(β₀ * ω i)) : ℂ) * ⟪φ i, loopObservable hb C (φ i)⟫_ℂ‖ ≤
            Fintype.card n * 2 ^ C.links.card * q ^ A * ∑' i, Real.exp (-(β₀ * ω i)) := by
  have : NeZero m := ⟨hm⟩
  obtain ⟨ε₀, hε₀, hhigh⟩ := exists_norm_thermal_wilsonLoop_le hb hT hinj hm hζ hz₀ k l hq0 hq1
  set N : ℝ := (Fintype.card n : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  -- the constants
  have hcont : Continuous fun b : ℝ ↦
      (Real.exp b * (1 + m * ((Real.exp b - 1) * 2 ^ (3 * l + 2) / q))) ^ (3 * k + 2) := by fun_prop
  have h0 := hcont.tendsto 0
  simp only [Real.exp_zero, sub_self, zero_mul, zero_div, mul_zero, add_zero, mul_one, one_pow]
    at h0
  obtain ⟨δ, hδ, hδ2⟩ := Metric.eventually_nhds_iff.1
    (h0.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  set b₀ : ℝ := δ / 2 with hb₀
  have hb₀0 : 0 < b₀ := half_pos hδ
  have hcond := (hδ2 (y := b₀) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hb₀0]
    exact half_lt_self hδ)).le
  have hη : 0 < 1 - Real.exp (-b₀) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  obtain ⟨M, hM, hMs⟩ := hb.exists_abs_heatDensity_sub_one_le hT hinj
  have hlim : Tendsto (fun y : ℝ ↦ M * Real.exp (-(y * c₀))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_mul_const hc₀)).const_mul M
    rwa [mul_zero] at h1
  obtain ⟨y₀, hy₀1, hy₀⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hlim.eventually (gt_mem_nhds hη))).exists
  have hy₀0 : 0 < y₀ := one_pos.trans_le hy₀1
  set x₀ : ℝ := min (ε₀ / y₀) (b₀ / (2 * y₀ * (2 * N + 1))) with hx₀
  have hx₀0 : 0 < x₀ := by positivity
  have hx1 : x₀ * y₀ ≤ ε₀ := (le_div_iff₀ hy₀0).1 (min_le_left _ _)
  have hx2 : x₀ * (2 * y₀ * (2 * N + 1)) ≤ b₀ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨x₀, hx₀0, fun {V E P} _ _ _ _ _ {Λ plaq} hk hl {a₀ a β β₀} ha₀ ha hβ hβ₀ {I φ ω} hφ {x} C
    {A} hA ↦ ?_⟩
  have ha' : ∀ e, 0 < a e := fun e ↦ ha₀.trans_le (ha e)
  rcases le_or_gt (β₀ * a₀) y₀ with hcase | hcase
  · -- high temperature
    refine hhigh hk hl ha' hβ₀ (fun p ↦ ?_) hφ C hA
    calc β₀ * ‖β p‖ ≤ β₀ * (x₀ * a₀) := mul_le_mul_of_nonneg_left (hβ p) hβ₀.le
      _ = x₀ * (β₀ * a₀) := by ring
      _ ≤ x₀ * y₀ := mul_le_mul_of_nonneg_left hcase hx₀0.le
      _ ≤ ε₀ := hx1
  · -- low temperature: the number of the slabs
    set K : ℕ := ⌊β₀ * a₀ / y₀⌋₊ with hK
    have hr1 : 1 ≤ β₀ * a₀ / y₀ := (one_le_div hy₀0).2 hcase.le
    have hK1 : 1 ≤ K := Nat.le_floor (by simpa using hr1)
    obtain ⟨N₁, hN₁⟩ : ∃ N₁, K = N₁ + 1 := ⟨K - 1, by omega⟩
    have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    have hK0 : (0 : ℝ) < K := by linarith
    have hKle : (K : ℝ) * y₀ ≤ β₀ * a₀ :=
      (le_div_iff₀ hy₀0).1 (Nat.floor_le (by positivity))
    have hKlt : β₀ * a₀ < (K + 1) * y₀ := (div_lt_iff₀ hy₀0).1 (Nat.lt_floor_add_one _)
    obtain ⟨η, ψ, lam, p, z, hth⟩ := hb.exists_isPureThermal hT Λ plaq ha' β hβ₀
    obtain ⟨h1, h2, h3⟩ := hth.norm_tsum_loop_le hT hinj ha' hβ₀ C (fun g ↦
      hth.norm_twistedPartition_loop_slabs_le hT hinj ha' hβ₀ hζ (z₀ := z₀) (fun u ↦ hinj (by
        rw [map_mul, map_mul, hz₀, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one])) hz₀
      hb₀0.le N₁ (fun p ↦ by
        rw [← hN₁, div_mul_eq_mul_div, div_le_iff₀ hK0]
        calc β₀ * (2 * ‖β p‖ * N) ≤ β₀ * (2 * (x₀ * a₀) * N) := by
              have := hβ p
              gcongr
          _ = (β₀ * a₀) * (2 * x₀ * N) := by ring
          _ ≤ ((K + 1) * y₀) * (2 * x₀ * N) := by gcongr
          _ ≤ (2 * K * y₀) * (x₀ * (2 * N + 1)) := by
              have h4 : (K : ℝ) + 1 ≤ 2 * K := by linarith
              have h5 : 2 * x₀ * N ≤ x₀ * (2 * N + 1) := by linarith
              gcongr
          _ = x₀ * (2 * y₀ * (2 * N + 1)) * K := by ring
          _ ≤ b₀ * K := by gcongr)
      (fun r hr e u v ↦ by
        rw [← hN₁, div_le_iff₀ hK0] at hr
        have hr0 : 0 < r := pos_of_mul_pos_left (hβ₀.trans_le hr) hK0.le
        have h4 : y₀ ≤ r * a₀ := by
          refine le_of_mul_le_mul_left ?_ hK0
          calc (K : ℝ) * y₀ ≤ β₀ * a₀ := hKle
            _ ≤ r * K * a₀ := mul_le_mul_of_nonneg_right hr ha₀.le
            _ = K * (r * a₀) := by ring
        have h5 : y₀ ≤ r * a e := h4.trans (mul_le_mul_of_nonneg_left (ha e) hr0.le)
        have h6 := hMs (r * a e) (hy₀1.trans h5) (u⁻¹ * v)
        have h7 : M * Real.exp (-(r * a e * c₀)) ≤ M * Real.exp (-(y₀ * c₀)) := by gcongr
        obtain ⟨h8, h9⟩ := abs_le.1 (h6.trans (h7.trans hy₀.le))
        have h10 : 2 ≤ Real.exp b₀ + Real.exp (-b₀) := by
          have := Real.add_one_le_exp b₀
          have := Real.add_one_le_exp (-b₀)
          linarith
        change _ ≤ heatDensity b hb.finite (r * a e) (u⁻¹ * v) ∧
          heatDensity b hb.finite (r * a e) (u⁻¹ * v) ≤ _
        constructor <;> linarith) g C hA hq0 hq1 hk hl hcond) hφ
    refine ⟨h1, h2, h3.trans (le_of_eq ?_)⟩
    ring

end General

section SpecialUnitary

open LGT.QuantumDouble

variable {n : Type*} [Fintype n] [LinearOrder n]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  {ν : Measure (specialUnitaryGroup n ℂ)} [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)}
  {κ : Type*} {b : Module.Basis κ ℂ (Space (specialUnitaryHom n))} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}
  (hb : IsLinkBasis ν continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev
    o c₀) (hT : IsColourBasis T)

include hT in
/-- **The area law of the spatial Wilson loops for `SU(N)` at every temperature**, `N ≥ 2`, on
`(ℤ/L)^d`. For every `0 < q ≤ 1` there is `x₀ > 0` such that for
`H = a Σ_e E_e² + β Σ_p (tr U_p + h.c.)`, `a > 0`, `|β| ≤ x₀ a`, at **every** temperature `τ > 0`,
for every `L ≥ 2` and every rectangle with the sides `R, S ≤ L`, `2 R S ≤ L²`,

`|Σ_i e^{-ω_i/τ} ⟨φ_i, W φ_i⟩| ≤ N 2^{2 (R + S)} q^{R S} Σ_i e^{-ω_i/τ}`,

with an orthonormal basis `φ_i` of the gauge-invariant states, of eigenvectors of `H` with the
eigenvalues `ω_i`. Both sums converge. -/
theorem exists_spatial_areaLaw_of_ratio [Nontrivial n] (hc₀ : 0 < c₀) (d : ℕ) {q : ℝ} (hq0 : 0 < q)
    (hq1 : q ≤ 1) :
    ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ {a β τ : ℝ}, 0 < a → |β| ≤ x₀ * a → 0 < τ → ∀ (L : ℕ) [NeZero L], 1 < L →
      ∀ {I : Type*} {φ : I → ℓ²(((Fin d → ZMod L) → Unit) × ((Fin d → ZMod L) × Fin d → κ), ℂ)}
        {ω : I → ℝ},
        IsInvariantEigenbasis (noMatterBasis _) b (hypercubicTorus L d)
          (noMatter _ (specialUnitaryHom n)) ev (hypercubicSquares L d) (fun _ ↦ a)
            (fun _ ↦ (β : ℂ)) φ ω →
        ∀ (x : Fin d → ZMod L) {i j : Fin d}, i ≠ j → ∀ {R S : ℕ}, R ≤ L → S ≤ L →
          2 * (R * S) ≤ L ^ 2 →
          (Summable fun k ↦ Real.exp (-(τ⁻¹ * ω k))) ∧
          (Summable fun k ↦ (Real.exp (-(τ⁻¹ * ω k)) : ℂ) *
            ⟪φ k, loopObservable hb (torusRectangle x i j R S) (φ k)⟫_ℂ) ∧
          ‖∑' k, (Real.exp (-(τ⁻¹ * ω k)) : ℂ) *
              ⟪φ k, loopObservable hb (torusRectangle x i j R S) (φ k)⟫_ℂ‖ ≤
            Fintype.card n * 2 ^ (2 * (R + S)) * q ^ (R * S) *
              ∑' k, Real.exp (-(τ⁻¹ * ω k)) := by
  obtain ⟨z₀, -, ζ, hζ1, -, hz₀⟩ := exists_mem_center_specialUnitaryGroup n
  -- the order of the central element
  have hpow : ζ ^ Fintype.card n = 1 := by
    have h1 : (specialUnitaryHom n z₀).det = 1 := (mem_specialUnitaryGroup_iff.1 z₀.2).2
    rwa [hz₀, det_smul, det_one, mul_one] at h1
  have hm0 : 0 < orderOf ζ :=
    orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨_, Fintype.card_pos, hpow⟩)
  have hm1 : orderOf ζ ≠ 1 := fun h ↦ hζ1 (orderOf_eq_one_iff.1 h)
  obtain ⟨x₀, hx₀, h⟩ := exists_norm_thermal_wilsonLoop_le_of_ratio hb hc₀ hT
    Subtype.val_injective hm0.ne'
    (IsPrimitiveRoot.orderOf ζ) hz₀ (2 * (d - 1)) 4 hq0 hq1
  refine ⟨x₀, hx₀, fun {a β τ} ha hβ hτ L _ hL {I φ ω} hφ x {i j} hij {R S} hR hS hRS ↦ ?_⟩
  have : Fact (1 < L) := ⟨hL⟩
  obtain ⟨h1, h2, h3⟩ := h (Λ := hypercubicTorus L d) (plaq := hypercubicSquares L d)
    (fun e ↦ card_filter_mem_links_hypercubicSquares_le e)
    (fun p ↦ (card_links_hypercubicSquares p).le) ha (fun _ ↦ le_rfl) (fun _ ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hβ) (inv_pos.2 hτ) hφ (torusRectangle x i j R S) (A := R * S)
    fun j' hj' ↦ le_card_of_boundary_torusRectangle (by omega) hij x hR hS hRS j' hj'
  refine ⟨h1, h2, h3.trans ?_⟩
  have h4 : (2 : ℝ) ^ (torusRectangle x i j R S).links.card ≤ 2 ^ (2 * (R + S)) :=
    pow_le_pow_right₀ one_le_two (card_links_torusRectangle_le x i j R S)
  have h5 : 0 ≤ ∑' k, Real.exp (-(τ⁻¹ * ω k)) := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  gcongr

end SpecialUnitary

end YangMills

end LGT

end
