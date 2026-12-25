/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GaugeInvariantSector
import LGTLean.Models.YangMills.InfiniteVolumeCore

/-!
# The Kogut–Susskind theory on `ℤ^d` at strong coupling, in one statement

The Kogut–Susskind Hamiltonian has the electric coupling `g²/2` and the magnetic coupling
`-1/(2 g²)`,

`H = (g²/2) Σ_t E_t² - (1/(2 g²)) Σ_p (tr U_p + tr U_p†)`.

`LGT.YangMills.IsInfiniteVolumeVacuum` collects what is proved at strong coupling about its vacuum
`ω` on the infinite lattice: `ω` is the limit of the vacua of all finite lattices that agree with
`ℤ^d` on boxes that exhaust it, it is invariant under translations and gauge transformations, its
correlations decay as `ρ^R`, it is invariant under the dynamics, and in its Hilbert space the
Hamiltonian, defined on the local vectors, is essentially self-adjoint, with a gap `Δ` above the
simple eigenvalue `0`, and with a gap `Δ₀` in the gauge-invariant sector.

**The number `ρ`.** The theorems on infinite volume need a strict inequality
`160 e N (d - 1) < c g⁴`, where `c` is the gap of the electric energy of a link. The rate `ρ` of the
decay is the ratio of the two sides, `ρ = 160 e N (d - 1)/(c g⁴)`
(`LGT.YangMills.decayRate`, `LGT.YangMills.isUniformStrongCoupling_decayRate`).

**The link basis.** The operators on the links are written on the square-summable functions of the
configurations `ℤ^d × {1, …, d} → κ` by an orthonormal basis `b_k`, `k ∈ κ`, of eigenvectors of the
electric energy in the space of the representative functions on `G`
(`LGT.YangMills.IsLinkBasis`). `LGT.YangMills.HasInfiniteVolumeVacuum` says that there are such
bases and that the statement holds for each of them. The theories of two bases are related by an
isomorphism of the algebras of quasi-local operators that preserves the vacuum, the dynamics and the
gauge transformations: see `LGTLean/Models/YangMills/LinkBasisChange.lean`.

The instances for the classical groups are in
`LGTLean/Models/YangMills/InfiniteVolumeClassical.lean`. The lattice spacing is fixed: this is not a
statement about the continuum theory.
-/

open Filter ManyBody MeasureTheory Topology
open scoped ComplexOrder TensorProduct Matrix InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsMulRightInvariant] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {d : ℕ}

/-- The magnetic coupling `β = -1/(2 g²)` of the Kogut–Susskind Hamiltonian. -/
def magneticCoupling (g2 : ℝ) : ℂ := ((-(1 / (2 * g2)) : ℝ) : ℂ)

/-- **The rate of the decay of correlations**, `ρ = 160 e N (d - 1)/(c g⁴)`. -/
def decayRate (N d : ℕ) (c g2 : ℝ) : ℝ := 160 * Real.exp 1 * N * (d - 1 : ℕ) / (c * g2 ^ 2)

/-- **The choice of `ρ`**: the condition of strong coupling with a strict inequality,
`160 e N (d - 1) < c g⁴`, is the uniform condition with the ratio of the two sides for `ρ`. -/
theorem isUniformStrongCoupling_decayRate {N : ℕ} {g2 : ℝ} (hN : 0 < N) (hd : 2 ≤ d) (hc : 0 < c)
    (hg : 0 < g2) (h : 160 * Real.exp 1 * N * (d - 1 : ℕ) < c * g2 ^ 2) :
    IsUniformStrongCoupling N d c (g2 / 2) (magneticCoupling g2) (decayRate N d c g2) where
  pos := by
    have h1 : (0 : ℝ) < N := by exact_mod_cast hN
    have h2 : (0 : ℝ) < (d - 1 : ℕ) := by exact_mod_cast (by omega : 0 < d - 1)
    unfold decayRate
    positivity
  lt_one := (div_lt_one (by positivity)).2 h
  gap_pos := hc
  electric_pos := by positivity
  le := by
    rw [magneticCoupling, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity),
      decayRate]
    refine le_of_eq ?_
    field_simp

/-- **The vacuum of the Kogut–Susskind Hamiltonian on `ℤ^d`** with the coupling `g² = g2`: the state
`ω` of the quasi-local operators has the properties below, with the rate `ρ` of the decay of
correlations, the gap `Δ` of the Hamiltonian, and its gap `Δ₀` in the gauge-invariant sector. -/
structure IsInfiniteVolumeVacuum (hb : IsLinkBasis μ hD hU T b ev o c) (g2 ρ Δ Δ₀ : ℝ)
    (ω : quasiLocalStarAlgebra (IntLink d) κ →ₚ[ℂ] ℂ) : Prop where
  /-- The open lattices have ground vectors. -/
  exists_groundVector : ∀ L : ℕ, ∃ (E₀ : ℝ)
    (Ω : ℓ²(((Fin d → Fin L) → Unit) × (HypercubicOpenLink L d → κ), ℂ)),
    IsGroundVector (pureBasis b (Fin d → Fin L) (HypercubicOpenLink L d))
      (pureHamiltonian T (hypercubicOpen L d) (fun _ ↦ g2 / 2) (hypercubicOpenSquares L d)
        fun _ ↦ magneticCoupling g2) E₀ Ω
  /-- **`ω` is the limit of the vacua of the finite lattices**, along every family of lattices that
  agree with `ℤ^d` on boxes that exhaust it, for arbitrary boundary conditions. -/
  tendsto_vacuumState : ∀ {I : Type} {l : Filter I} {V E P : I → Type}
    [∀ i, Fintype (P i)] [∀ i, DecidableEq (E i)] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Fintype (E i)] {Λ : ∀ i, Lattice (V i) (E i)}
    {plaq : ∀ i, P i → Σ x : V i, (Λ i).Path x x} {η : ∀ i, E i ↪ IntLink d}
    {E₀ : I → ℝ} {Ω : ∀ i, ℓ²((V i → Unit) × (E i → κ), ℂ)} {u : I → Fin d → ℤ} {L : I → ℕ},
    (∀ i, AgreesOnBox (plaq i) (η i) (u i) (L i)) → (∀ i p, (plaq i p).2.length ≤ 4) →
    (∀ i e, (Finset.univ.filter fun p ↦ e ∈ (plaq i p).2.links).card ≤ 2 * (d - 1)) →
    (∀ i, IsGroundVector (pureBasis b (V i) (E i)) (pureHamiltonian T (Λ i) (fun _ ↦ g2 / 2)
      (plaq i) fun _ ↦ magneticCoupling g2) (E₀ i) (Ω i)) →
    (∀ y : Fin d → ℤ, ∀ m, ∀ᶠ i in l, InBox (u i) (L i) m y) →
    ∀ X : quasiLocalStarAlgebra (IntLink d) κ,
      Tendsto (fun i ↦ vacuumState o (η i) (Ω i) X.val) l (𝓝 (ω X))
  /-- `ω` is normalized. -/
  one : ω 1 = 1
  /-- **`ω` is invariant under translations.** -/
  translate : ∀ (z : Fin d → ℤ) (X : quasiLocalStarAlgebra (IntLink d) κ),
    ω ⟨relabelOperator (linkShift z) X.val, relabelOperator_mem_quasiLocal _ X.property⟩ = ω X
  /-- **The Gauss law**: the gauge transformations have the expectation value one. -/
  gauge_eq_one : ∀ {F : Finset (Fin d → ℤ)} {g : (Fin d → ℤ) → G}, (∀ y ∉ F, g y = 1) →
    ω (hb.quasiLocalGauge F g) = 1
  /-- **`ω` is invariant under gauge transformations.** -/
  gauge : ∀ {F : Finset (Fin d → ℤ)} {g : (Fin d → ℤ) → G}, (∀ y ∉ F, g y = 1) →
    ∀ X, ω (star (hb.quasiLocalGauge F g) * X * hb.quasiLocalGauge F g) = ω X
  /-- **Exponential decay of correlations**, for operators on `A₁` and `A₂` at a distance of at
  least `R`. -/
  decay : ∀ {R : ℕ} {A₁ A₂ : Finset (IntLink d)}, (∀ t ∈ A₂, ∀ t' ∈ A₁, R ≤ linkDist t t') →
    ∀ {O₁ O₂ : quasiLocalStarAlgebra (IntLink d) κ},
      O₁.val ∈ (configNet (IntLink d) κ).region A₁ →
      O₂.val ∈ (configNet (IntLink d) κ).region A₂ →
      ‖ω (O₁ * O₂) - ω O₁ * ω O₂‖ ≤ 6 * ((√2 ^ A₁.card * ‖O₁‖) * (√2 ^ A₂.card * ‖O₂‖) *
        Real.exp ((A₁.card + A₂.card) / 4)) * ρ ^ R
  /-- **The dynamics** `τ_t` is the limit in the norm of the evolutions in finite regions. -/
  tendsto_dynamics : ∀ (t : ℝ) (X : quasiLocalStarAlgebra (IntLink d) κ),
    Tendsto (fun Λ ↦ (hb.regionFlow d (g2 / 2) (magneticCoupling g2) Λ).conj t X.val) atTop
      (𝓝 (hb.infiniteVolumeDynamics d (g2 / 2) (magneticCoupling g2) t X).val)
  /-- **`ω` is invariant under the dynamics.** -/
  dynamics : ∀ t X, ω (hb.infiniteVolumeDynamics d (g2 / 2) (magneticCoupling g2) t X) = ω X
  /-- The dynamics is a strongly continuous unitary group `V t = e^{-itH}` in the Hilbert space of
  `ω`, with `V t X Ω = τ_{-t}(X) Ω`. -/
  isStateFlow : IsStateFlow ω fun t ↦
    (hb.infiniteVolumeDynamics d (g2 / 2) (magneticCoupling g2) t).toAlgHom.toLinearMap
  /-- The map `O Ω ↦ [H, O] Ω` on the local operators with a bounded commutator is a well defined,
  densely defined and symmetric operator. -/
  isSymmetricRelation :
    IsSymmetricRelation ω (hb.localCommutators d (g2 / 2) (magneticCoupling g2))
  /-- **The Hamiltonian is essentially self-adjoint on the local vectors**: the closure of
  `O Ω ↦ [H, O] Ω` is the self-adjoint generator of the dynamics. -/
  closure_eq :
    (gnsHamiltonian ω (hb.localCommutators d (g2 / 2) (magneticCoupling g2))).IsClosable ∧
      (gnsHamiltonian ω (hb.localCommutators d (g2 / 2) (magneticCoupling g2))).closure =
        isStateFlow.unitaryFlow.generator
  /-- **The mass gap**: the closure of the Hamiltonian is self-adjoint, `0` is a simple eigenvalue,
  and the rest of the spectrum is in `[Δ, ∞)`. -/
  isGappedOperator : IsGappedOperator
    (gnsHamiltonian ω (hb.localCommutators d (g2 / 2) (magneticCoupling g2))).closure 0 Δ
  /-- The closed span of the vectors `X Ω`, for the gauge-invariant `X`, is invariant under the
  dynamics. -/
  preserves : isStateFlow.unitaryFlow.Preserves
    (gnsSector ω (hb.gaugeInvariantOperators d).toSubmodule)
  /-- **The mass gap in the gauge-invariant sector**: the restriction of the Hamiltonian is
  self-adjoint, `0` is a simple eigenvalue, and the rest of the spectrum is in `[Δ₀, ∞)`. -/
  isGappedOperator_sector : IsGappedOperator (UnitaryFlow.restrict preserves).generator 0 Δ₀

/-- The boxes `[-L, L]^d` exhaust `ℤ^d`. -/
theorem eventually_inBox_symmetric (y : Fin d → ℤ) (m : ℕ) :
    ∀ᶠ L : ℕ in atTop, InBox (fun _ ↦ -(L : ℤ)) (2 * L + 1) m y := by
  filter_upwards [eventually_ge_atTop ((Finset.univ.sup fun i ↦ (y i).natAbs) + m)] with L hL i
  have := (Nat.add_le_add_right
    (Finset.le_sup (f := fun i ↦ (y i).natAbs) (Finset.mem_univ i)) m).trans hL
  push_cast
  omega

/-- The vacuum in infinite volume is unique: it is the limit of the finite lattices. -/
theorem IsInfiniteVolumeVacuum.unique {hb : IsLinkBasis μ hD hU T b ev o c}
    {g2 ρ Δ Δ₀ ρ' Δ' Δ₀' : ℝ} {ω ω' : quasiLocalStarAlgebra (IntLink d) κ →ₚ[ℂ] ℂ}
    (h : IsInfiniteVolumeVacuum hb g2 ρ Δ Δ₀ ω) (h' : IsInfiniteVolumeVacuum hb g2 ρ' Δ' Δ₀' ω')
    (X : quasiLocalStarAlgebra (IntLink d) κ) : ω X = ω' X := by
  classical
  choose E₀ Ω hΩ using h.exists_groundVector
  exact tendsto_nhds_unique
    (h.tendsto_vacuumState (fun L : ℕ ↦ agreesOnBox_hypercubicOpen _ (2 * L + 1))
      (fun _ ↦ length_hypercubicOpenSquares_le)
      (fun _ ↦ card_filter_mem_links_hypercubicOpenSquares_le) (fun L ↦ hΩ _)
      eventually_inBox_symmetric X)
    (h'.tendsto_vacuumState (fun L : ℕ ↦ agreesOnBox_hypercubicOpen _ (2 * L + 1))
      (fun _ ↦ length_hypercubicOpenSquares_le)
      (fun _ ↦ card_filter_mem_links_hypercubicOpenSquares_le) (fun L ↦ hΩ _)
      eventually_inBox_symmetric X)

attribute [local irreducible] IsLinkBasis.infiniteVolumeFunctional in
/-- **The vacuum on `ℤ^d` at strong coupling**, `d ≥ 2`: for `160 e N (d - 1) < c g⁴` there is a
vacuum in infinite volume with the rate `ρ = 160 e N (d - 1)/(c g⁴)`, the gap `(2/5) c g²`, and the
gap `4 δ`, `δ = (g²/2) c - 16 e N (d - 1)/g²`, in the gauge-invariant sector. -/
theorem IsLinkBasis.exists_isInfiniteVolumeVacuum [DecidableEq ι] [μ.IsOpenPosMeasure]
    [Nonempty n] (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hc : HasLinkGap T c) (hd : 2 ≤ d) {g2 : ℝ} (hg : 0 < g2)
    (h : 160 * Real.exp 1 * Fintype.card n * (d - 1 : ℕ) < c * g2 ^ 2) :
    ∃ ω : quasiLocalStarAlgebra (IntLink d) κ →ₚ[ℂ] ℂ,
      IsInfiniteVolumeVacuum hb g2 (decayRate (Fintype.card n) d c g2) (2 / 5 * c * g2)
        (4 * excitedLinkEnergy (Fintype.card n) c g2 (d - 1)) ω := by
  classical
  have hs := isUniformStrongCoupling_decayRate (N := Fintype.card n) Fintype.card_pos hd hc.pos hg h
  have happ : ∀ X, hb.infiniteVolumeFunctional hs X =
      infiniteVolumeState T b o (g2 / 2) (magneticCoupling g2) X.val :=
    hb.infiniteVolumeFunctional_apply hs
  refine ⟨hb.infiniteVolumeFunctional hs, ?_⟩
  exact
    { exists_groundVector := fun L ↦ hb.exists_isGroundVector hc.pos.le fun _ ↦ hs.electric_pos
      tendsto_vacuumState := fun h1 h2 h3 h4 h5 X ↦ by
        rw [happ]
        exact hb.tendsto_vacuumState hs h1 h2 h3 h4 h5 X.property
      one := by
        rw [happ]
        exact hb.infiniteVolumeState_one hs
      translate := fun z X ↦ by
        rw [happ, happ]
        exact hb.infiniteVolumeState_translate hs z X.property
      gauge_eq_one := fun hg ↦ by
        rw [happ]
        exact hb.infiniteVolumeState_gauge_eq_one hT hs hg
      gauge := fun hg X ↦ by
        rw [happ, happ]
        exact hb.infiniteVolumeState_gauge hT hs hg X.property
      decay := fun hA O₁ O₂ hO₁ hO₂ ↦ by
        rw [happ, happ, happ]
        exact hb.norm_infiniteVolumeState_mul_sub_le hs hA hO₁ hO₂
      tendsto_dynamics := hb.tendsto_infiniteVolumeDynamics _ _
      dynamics := fun t X ↦ by
        rw [happ, happ]
        exact hb.infiniteVolumeState_dynamics hs t X
      isStateFlow := hb.isStateFlow_infiniteVolumeDynamics hs
      isSymmetricRelation := hb.isSymmetricRelation_localCommutators hs
      closure_eq := hb.closure_infiniteVolumeHamiltonian hs
      isGappedOperator := by
        have h1 := hb.isGappedOperator_closure_infiniteVolumeHamiltonian hs
        rw [show 4 / 5 * (c * (g2 / 2)) = 2 / 5 * c * g2 by ring] at h1
        exact h1
      preserves := hb.preserves_gaugeInvariantSector hT hs
      isGappedOperator_sector := by
        have h1 := hb.isGappedOperator_gaugeInvariantSector hT hs hd hc
        have h2 : linkGap (g2 / 2 * c) (2 * ‖magneticCoupling g2‖ * Fintype.card n) 4
            (2 * (d - 1)) = excitedLinkEnergy (Fintype.card n) c g2 (d - 1) := by
          rw [← linkGap_eq_excitedLinkEnergy, magneticCoupling, Complex.norm_real, norm_neg,
            Real.norm_of_nonneg (by positivity)]
          congr 1
          field_simp
        rw [h2] at h1
        exact h1 }

/-- **The Kogut–Susskind theory on `ℤ^d` has a vacuum** with the rate `ρ` of the decay of
correlations, the gap `Δ`, and the gap `Δ₀` in the gauge-invariant sector. Here `c` is the gap of
the electric energy of a link. There are bases of a link in which the operators can be written, and
for each of them there is a vacuum in infinite volume, `LGT.YangMills.IsInfiniteVolumeVacuum`. The
Haar measure `μ` of a compact group is invariant on both sides. -/
def HasInfiniteVolumeVacuum (hD : Continuous D) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (T : ι → lieAlgebra D) (d : ℕ) (c g2 ρ Δ Δ₀ : ℝ) : Prop :=
  haveI := isMulRightInvariant_of_isFiniteMeasure μ
  (∃ (κ : Type) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ),
    IsLinkBasis μ hD hU T b ev o c) ∧
  ∀ (κ : Type) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ)
    (hb : IsLinkBasis μ hD hU T b ev o c),
    ∃ ω : quasiLocalStarAlgebra (IntLink d) κ →ₚ[ℂ] ℂ, IsInfiniteVolumeVacuum hb g2 ρ Δ Δ₀ ω

/-- **The vacuum on `ℤ^d` at strong coupling**, for a compact group of unitary matrices with the gap
`c` of the electric energy of a link. -/
theorem hasInfiniteVolumeVacuum_of_hasLinkGap [DecidableEq ι] (hD : Continuous D)
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [Nonempty n]
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) (hc : HasLinkGap T c) (hd : 2 ≤ d) {g2 : ℝ}
    (hg : 0 < g2) (h : 160 * Real.exp 1 * Fintype.card n * (d - 1 : ℕ) < c * g2 ^ 2) :
    HasInfiniteVolumeVacuum hD hU μ T d c g2 (decayRate (Fintype.card n) d c g2) (2 / 5 * c * g2)
      (4 * excitedLinkEnergy (Fintype.card n) c g2 (d - 1)) :=
  haveI := isMulRightInvariant_of_isFiniteMeasure μ
  ⟨exists_isLinkBasis μ hD hU hT hc, fun _ _ _ _ hb ↦
    hb.exists_isInfiniteVolumeVacuum hT hc hd hg h⟩

end YangMills

end LGT

end
