/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.InfiniteVolume
import LGTLean.Models.YangMills.LatticeCommutator
import LGTLean.Net.StatesProjection

/-!
# The mass gap of the infinite lattice at strong coupling

Let `ω` be the vacuum of the Yang–Mills Hamiltonian on `ℤ^d` at strong coupling
(`LGT.YangMills.infiniteVolumeState`), and let `C = [H, O]` be the commutator of a local bounded
operator `O` with the Hamiltonian, where `C` is bounded as well
(`LGT.YangMills.IsLinkBasis.IsLocalCommutator`). We prove:

* the vacuum is stationary, `ω([H, O]) = 0`
  (`LGT.YangMills.IsLinkBasis.infiniteVolumeState_commutator`), and the commutator is symmetric,
  `ω(O₁* [H, O₂]) = ω([H, O₁]* O₂)`
  (`LGT.YangMills.IsLinkBasis.infiniteVolumeState_star_mul_commutator`);
* **the gap** (`LGT.YangMills.IsLinkBasis.infiniteVolumeState_gap`):

  `(4/5) c a (ω(O* O) - |ω(O)|²) ≤ Re ω(O* [H, O])`,

  with the gap `c a` of the electric energy of a link. The operators `O` need not be gauge
  invariant;
* the operators in the domain of the commutator are dense: for every operator `X` on finitely many
  links and `ε > 0` there is one with `ω((X - O)* (X - O)) < ε`
  (`LGT.YangMills.IsLinkBasis.exists_isLocalCommutator_near`).

The first two hold as well on every finite lattice that agrees with `ℤ^d` near the links of `O`, for
arbitrary boundary conditions, with the same constant
(`LGT.YangMills.IsLinkBasis.vacuumState_gap`).

*Proof.* On a finite lattice the ground vector `Ω` is in the closure of the graph of the
Hamiltonian, and the inequality is that of the gap for the vector `O Ω`. The gap is bounded from
below uniformly in the lattice, and all expectation values converge. For the last statement, let
`P_s` be the projection to finitely many states of the links of `X`. On a finite lattice
`P_s X P_s Ω → X Ω`, and the expectation values in finite and in infinite volume differ by an amount
that is uniform in `s`.
-/

open Filter ManyBody MeasureTheory Topology
open scoped TensorProduct Matrix InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {d : ℕ} {a : ℝ} {β : ℂ} {ρ : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c)
  (hs : IsUniformStrongCoupling (Fintype.card n) d c a β ρ)

/-! ### Finite lattices -/

section Finite

/-- Expectation values of products in terms of the vectors `O Ω` of the lattice. -/
theorem vacuumState_star_mul {V E 𝔼 : Type*} {η : E ↪ 𝔼} {B : Finset 𝔼}
    (hB : ∀ t ∈ B, t ∈ Set.range η) {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : O ∈ (configNet 𝔼 κ).region B) (Ω : ℓ²((V → Unit) × (E → κ), ℂ))
    (Y : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    vacuumState o η Ω (star O * Y) = ⟪latticeOperator o V η O Ω, latticeOperator o V η Y Ω⟫_ℂ := by
  rw [vacuumState, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ← embedL2_latticeOperator hB hO]
  exact (ContinuousLinearMap.adjoint_inner_right
    (embedL2 (placeLinks o V η)).toContinuousLinearMap _ _).symm

theorem vacuumState_star_mul' {V E 𝔼 : Type*} {η : E ↪ 𝔼} {B : Finset 𝔼}
    (hB : ∀ t ∈ B, t ∈ Set.range η) {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : O ∈ (configNet 𝔼 κ).region B) (Ω : ℓ²((V → Unit) × (E → κ), ℂ))
    (Y : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    vacuumState o η Ω (star Y * O) = ⟪latticeOperator o V η Y Ω, latticeOperator o V η O Ω⟫_ℂ := by
  rw [vacuumState, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ← embedL2_latticeOperator hB hO]
  exact (ContinuousLinearMap.adjoint_inner_left
    (embedL2 (placeLinks o V η)).toContinuousLinearMap _ _).symm

variable {V E P : Type*} [Fintype P] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype E]
  {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {η : E ↪ IntLink d}
  {E₀ : ℝ} {Ω : ℓ²((V → Unit) × (E → κ), ℂ)} {u : Fin d → ℤ} {L : ℕ} {B : Finset (IntLink d)}
  {O K O' K' : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ}

/-- The commutator `[H, O]` for an operator `O` on the links in `B` and the commutator `K` of `O`
with the electric energy. -/
abbrev IsLinkBasis.commutatorOn (β : ℂ) (B : Finset (IntLink d))
    (O K : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ) :
    ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ :=
  K + ∑ q ∈ plaquettesAt B, (hb.magneticOperator β (plaquetteSteps q) * O -
    O * hb.magneticOperator β (plaquetteSteps q))

/-- **The vacuum of a finite lattice is stationary**: `ω([H, O]) = 0` for operators on links in the
interior of the box. -/
theorem IsLinkBasis.vacuumState_commutator (h : AgreesOnBox plaq η u L)
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ (fun _ ↦ a) plaq fun _ ↦ β) E₀ Ω)
    (hB : ∀ t ∈ B, InBox u L 1 t.1) (hO : O ∈ (configNet (IntLink d) κ).region B)
    (hK : IsElectricCommutator ev a B O K) :
    vacuumState o η Ω (hb.commutatorOn β B O K) = 0 := by
  have hH := isDiagonalAddTerms_couplingHamiltonian (Λ := Λ) (noMatterBasis V) μ hD hU
    (noMatter V D) (fun _ ↦ β) plaq hb.haarInner_eq hb.casimir_eq fun _ ↦ a
  rw [← inner_latticeOperator]
  exact (hb.isBoundedCommutator_latticeOperator h hB hO hK).inner_eq_zero
    hH hΩ

/-- **The commutator is symmetric in the vacuum of a finite lattice**:
`ω(O* [H, O']) = ω([H, O]* O')`. -/
theorem IsLinkBasis.vacuumState_star_mul_commutator (h : AgreesOnBox plaq η u L)
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ (fun _ ↦ a) plaq fun _ ↦ β) E₀ Ω)
    (hB : ∀ t ∈ B, InBox u L 1 t.1) (hO : O ∈ (configNet (IntLink d) κ).region B)
    (hK : IsElectricCommutator ev a B O K) (hO' : O' ∈ (configNet (IntLink d) κ).region B)
    (hK' : IsElectricCommutator ev a B O' K') :
    vacuumState o η Ω (star O * hb.commutatorOn β B O' K') =
      vacuumState o η Ω (star (hb.commutatorOn β B O K) * O') := by
  have hH := isDiagonalAddTerms_couplingHamiltonian (Λ := Λ) (noMatterBasis V) μ hD hU
    (noMatter V D) (fun _ ↦ β) plaq hb.haarInner_eq hb.casimir_eq fun _ ↦ a
  have hBη : ∀ t ∈ B, t ∈ Set.range η := fun t ht ↦ mem_range_of_inBox h (hB t ht)
  rw [vacuumState_star_mul hBη hO, vacuumState_star_mul' hBη hO']
  exact (hb.isBoundedCommutator_latticeOperator h hB hO hK).inner_comm hH hΩ
    (hb.isBoundedCommutator_latticeOperator h hB hO' hK')

include hb hs in
/-- **Approximate ground vectors of a finite lattice with a uniform gap**: the vacua of the cutoffs,
with the gap `δ ≥ (4/5) c a` above them on the finite combinations of the basis. -/
theorem IsLinkBasis.exists_gap_above_cutoff_groundVectors
    (hlen : ∀ p, (plaq p).2.length ≤ 4)
    (hcard : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ 2 * (d - 1))
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ (fun _ ↦ a) plaq fun _ ↦ β) E₀ Ω) :
    ∃ (δ : ℝ) (χ : LinkCutoff o → ℓ²((V → Unit) × (E → κ), ℂ)) (Es : LinkCutoff o → ℝ),
      4 / 5 * (c * a) ≤ δ ∧ 0 < δ ∧ (∀ s, ‖χ s‖ = 1) ∧ (∀ s, E₀ ≤ Es s) ∧
      ∀ x, ∀ᶠ s in atTop, Es s * ‖toL2 (pureBasis b V E) x‖ ^ 2 +
        δ * (‖toL2 (pureBasis b V E) x‖ ^ 2 - ‖⟪χ s, toL2 (pureBasis b V E) x⟫_ℂ‖ ^ 2) ≤
        (basisInner (pureBasis b V E) x
          (pureHamiltonian T Λ (fun _ ↦ a) plaq (fun _ ↦ β) x)).re := by
  classical
  have hsc := hs.isStrongCoupling (Λ := Λ) hlen hcard
  have hw := (hb.isWeakPerturbationL2 hsc hs.gap_pos {o}
    (Finset.mem_singleton_self o)).toIsWeakCoupling
  choose Es χ hχ hE _ hgap using fun s : LinkCutoff o ↦
    hb.exists_cutoff_groundVector (V := V) (β := fun _ ↦ β) hs.gap_pos hs.pos hs.lt_one hsc
      s.val s.property
  refine ⟨_, fun s ↦ finiteL2 (cutoffIndex V s.val) (χ s), Es,
    le_trans (le_of_eq ?_) hw.gap_sub_pos, hw.gapConstant_pos,
    fun s ↦ (norm_finiteL2 _ _).trans (hχ s),
    fun s ↦ hΩ.le_truncated_energy _ (hχ s) (hE s),
    eventually_gap_of_truncation _ (fun q ↦ ?_) hgap⟩
  · push_cast
    ring
  · filter_upwards [eventually_ge_atTop (⟨insert o (Finset.univ.image q.2),
      Finset.mem_insert_self _ _⟩ : LinkCutoff o)] with s hsq
    refine ⟨fun e ↦ ⟨q.2 e, hsq (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ e)))⟩, ?_⟩
    exact Prod.ext (Subsingleton.elim _ _) rfl

include hs in
/-- **The gap on a finite lattice, uniformly in the lattice**: for operators on links in the
interior of a box where the lattice agrees with `ℤ^d`, and arbitrary boundary conditions,

`(4/5) c a (ω(O* O) - |ω(O)|²) ≤ Re ω(O* [H, O])`. -/
theorem IsLinkBasis.vacuumState_gap (h : AgreesOnBox plaq η u L)
    (hlen : ∀ p, (plaq p).2.length ≤ 4)
    (hcard : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ 2 * (d - 1))
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ (fun _ ↦ a) plaq fun _ ↦ β) E₀ Ω)
    (hB : ∀ t ∈ B, InBox u L 1 t.1) (hO : O ∈ (configNet (IntLink d) κ).region B)
    (hK : IsElectricCommutator ev a B O K) :
    4 / 5 * (c * a) * ((vacuumState o η Ω (star O * O)).re - ‖vacuumState o η Ω O‖ ^ 2) ≤
      (vacuumState o η Ω (star O * hb.commutatorOn β B O K)).re := by
  classical
  have hH := isDiagonalAddTerms_couplingHamiltonian (Λ := Λ) (noMatterBasis V) μ hD hU
    (noMatter V D) (fun _ ↦ β) plaq hb.haarInner_eq hb.casimir_eq fun _ ↦ a
  have hBη : ∀ t ∈ B, t ∈ Set.range η := fun t ht ↦ mem_range_of_inBox h (hB t ht)
  obtain ⟨δ, χ, Es, hδ, hδ0, hχ, hE, hgap⟩ :=
    hb.exists_gap_above_cutoff_groundVectors hs hlen hcard hΩ
  have h1 := (hb.isBoundedCommutator_latticeOperator h hB hO hK).gap_le hH hΩ hχ hE hδ0 hgap
  rw [vacuumState_star_mul hBη hO, vacuumState_star_mul hBη hO, ← inner_latticeOperator]
  refine le_trans (mul_le_mul hδ (le_of_eq ?_) ?_ hδ0.le) h1
  · rw [show (⟪latticeOperator o V η O Ω, latticeOperator o V η O Ω⟫_ℂ).re = _ from
      inner_self_eq_norm_sq (𝕜 := ℂ) (latticeOperator o V η O Ω)]
  · have h2 := norm_inner_le_norm (𝕜 := ℂ) Ω (latticeOperator o V η O Ω)
    rw [hΩ.norm_eq_one, one_mul] at h2
    have h3 := inner_self_eq_norm_sq (𝕜 := ℂ) (latticeOperator o V η O Ω)
    change (⟪latticeOperator o V η O Ω, latticeOperator o V η O Ω⟫_ℂ).re = _ at h3
    rw [h3, sub_nonneg]
    gcongr

end Finite

/-! ### The infinite lattice -/

/-- A finite set of links is in the interior of the boxes `[-L, L]^d` for large `L`. -/
theorem eventually_inBox (B : Finset (IntLink d)) (m : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ t ∈ B, InBox (fun _ ↦ -(L : ℤ)) (2 * L + 1) m t.1 := by
  obtain ⟨R, hR⟩ := exists_abs_le B
  filter_upwards [eventually_ge_atTop (R + m)] with L hL t ht i
  have := abs_le.1 (hR t ht i)
  push_cast
  omega

variable {O C O' C' X : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ}

include hs in
/-- **The vacuum in infinite volume is stationary**: `ω([H, O]) = 0`. -/
theorem IsLinkBasis.infiniteVolumeState_commutator (h : hb.IsLocalCommutator a β O C) :
    infiniteVolumeState T b o a β C = 0 := by
  classical
  have hC := h.right_mem
  obtain ⟨B, hO, K, hK, rfl⟩ := h
  refine tendsto_nhds_unique (hb.tendsto_openVacuumExpectation hs hC)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_inBox B 1] with L hL
  obtain ⟨E₀, Ω, hΩ, hexp⟩ := hb.exists_openVacuumExpectation_eq hs L
  rw [hexp]
  exact (hb.vacuumState_commutator (agreesOnBox_hypercubicOpen _ _) hΩ hL hO hK).symm

include hs in
/-- **The commutator is symmetric in the vacuum in infinite volume**:
`ω(O* [H, O']) = ω([H, O]* O')`. -/
theorem IsLinkBasis.infiniteVolumeState_star_mul_commutator (h : hb.IsLocalCommutator a β O C)
    (h' : hb.IsLocalCommutator a β O' C') :
    infiniteVolumeState T b o a β (star O * C') = infiniteVolumeState T b o a β (star C * O') := by
  classical
  have h1 := mul_mem (star_mem_configNet_quasiLocal h.left_mem) h'.right_mem
  have h2 := mul_mem (star_mem_configNet_quasiLocal h.right_mem) h'.left_mem
  obtain ⟨B, hB⟩ := h.exists_of_subset
  obtain ⟨B', hB'⟩ := h'.exists_of_subset
  obtain ⟨hO, K, hK, rfl⟩ := hB (B ∪ B') Finset.subset_union_left
  obtain ⟨hO', K', hK', rfl⟩ := hB' _ (Finset.subset_union_right (s₁ := B))
  refine tendsto_nhds_unique (hb.tendsto_openVacuumExpectation hs h1)
    ((hb.tendsto_openVacuumExpectation hs h2).congr' ?_)
  filter_upwards [eventually_inBox (B ∪ B') 1] with L hL
  obtain ⟨E₀, Ω, hΩ, hexp⟩ := hb.exists_openVacuumExpectation_eq hs L
  rw [hexp, hexp]
  exact (hb.vacuumState_star_mul_commutator (agreesOnBox_hypercubicOpen _ _) hΩ hL hO hK hO'
    hK').symm

include hs in
/-- **The mass gap of the infinite lattice at strong coupling.** Let `160 e N (d - 1) |β| ≤ ρ c a`
with `ρ < 1`. For every local bounded operator `O` on the links of `ℤ^d` whose commutator
`[H, O]` with the Hamiltonian is bounded, the vacuum `ω` in infinite volume satisfies

`(4/5) c a (ω(O* O) - |ω(O)|²) ≤ Re ω(O* [H, O])`. -/
theorem IsLinkBasis.infiniteVolumeState_gap (h : hb.IsLocalCommutator a β O C) :
    4 / 5 * (c * a) * ((infiniteVolumeState T b o a β (star O * O)).re -
        ‖infiniteVolumeState T b o a β O‖ ^ 2) ≤
      (infiniteVolumeState T b o a β (star O * C)).re := by
  classical
  have hO1 := star_mem_configNet_quasiLocal h.left_mem
  have h1 := hb.tendsto_openVacuumExpectation hs (mul_mem hO1 h.left_mem)
  have h2 := hb.tendsto_openVacuumExpectation hs h.left_mem
  have h3 := hb.tendsto_openVacuumExpectation hs (mul_mem hO1 h.right_mem)
  obtain ⟨B, hO, K, hK, rfl⟩ := h
  refine le_of_tendsto_of_tendsto
    ((((Complex.continuous_re.tendsto _).comp h1).sub (h2.norm.pow 2)).const_mul _)
    ((Complex.continuous_re.tendsto _).comp h3) ?_
  filter_upwards [eventually_inBox B 1] with L hL
  obtain ⟨E₀, Ω, hΩ, hexp⟩ := hb.exists_openVacuumExpectation_eq hs L
  simp only [Function.comp_def, hexp]
  exact hb.vacuumState_gap hs (agreesOnBox_hypercubicOpen _ _) length_hypercubicOpenSquares_le
    card_filter_mem_links_hypercubicOpenSquares_le hΩ hL hO hK

/-! ### The domain of the commutator is dense -/

include hs in
/-- **The local operators with a bounded commutator are dense** in the norm of the vacuum: for every
operator `X` on finitely many links and `ε > 0` there is an `O` in the domain with
`ω((X - O)* (X - O)) < ε`. -/
theorem IsLinkBasis.exists_isLocalCommutator_near {B : Finset (IntLink d)}
    (hX : X ∈ (configNet (IntLink d) κ).region B) {ε : ℝ} (hε : 0 < ε) :
    ∃ O C, hb.IsLocalCommutator a β O C ∧
      ‖infiniteVolumeState T b o a β (star (X - O) * (X - O))‖ < ε := by
  classical
  let P := fun s : Finset κ ↦ statesProjection B s
  let Z := fun s ↦ X - P s * X * P s
  have hO : ∀ s, P s * X * P s ∈ (configNet (IntLink d) κ).region B := fun s ↦
    mul_mem (mul_mem (statesProjection_mem s) hX) (statesProjection_mem s)
  have hZ : ∀ s, star (Z s) * Z s ∈ (configNet (IntLink d) κ).region B := fun s ↦
    mul_mem (star_mem_configNet_region (sub_mem hX (hO s))) (sub_mem hX (hO s))
  have hZn : ∀ s, ‖star (Z s) * Z s‖ ≤ (2 * ‖X‖) ^ 2 := fun s ↦ by
    have h1 : ‖Z s‖ ≤ 2 * ‖X‖ := by
      refine (norm_sub_le _ _).trans ?_
      have h2 : ‖P s * X * P s‖ ≤ 1 * ‖X‖ * 1 := by
        refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans ?_)
          (norm_statesProjection_le s) (norm_nonneg _) (by positivity))
        exact mul_le_mul_of_nonneg_right (norm_statesProjection_le s) (norm_nonneg _)
      linarith
    rw [CStarRing.norm_star_mul_self, ← sq]
    gcongr
  -- the comparison with a finite lattice, uniform in the projection
  set M := 8 * (√2 ^ B.card * (2 * ‖X‖) ^ 2 * Real.exp (B.card / 4)) with hM
  have hlim : Tendsto (fun m : ℕ ↦ M * ρ ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs.pos.le hs.lt_one).const_mul M
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨L, hL⟩ := (eventually_inBox B m).exists
  obtain ⟨E₀, Ω, hΩ, -⟩ := hb.exists_openVacuumExpectation_eq hs L
  set η := openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1) (d := d)
  have h1 : ∀ s, ‖vacuumState o η Ω (star (Z s) * Z s) -
      infiniteVolumeState T b o a β (star (Z s) * Z s)‖ < ε / 2 := fun s ↦ by
    refine (hb.norm_vacuumState_sub_infiniteVolumeState_le hs (agreesOnBox_hypercubicOpen _ _)
      length_hypercubicOpenSquares_le card_filter_mem_links_hypercubicOpenSquares_le hΩ hL
      (hZ s)).trans_lt (lt_of_le_of_lt ?_ hm)
    have := pow_nonneg hs.pos.le m
    refine mul_le_mul_of_nonneg_right ?_ this
    rw [hM]
    gcongr
    exact hZn s
  -- on a finite lattice the projections converge
  set f := embedL2 (placeLinks o _ η) Ω with hf
  have h2 : Tendsto (fun s ↦ Z s f) atTop (𝓝 0) := by
    have h3 : Tendsto (fun s ↦ ‖X‖ * ‖P s f - f‖ + ‖P s (X f) - X f‖) atTop (𝓝 0) := by
      have h4 := (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_statesProjection B f)).const_mul ‖X‖
      have h5 := tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_statesProjection B (X f))
      simpa using h4.add h5
    refine squeeze_zero_norm (fun s ↦ ?_) h3
    have h6 : Z s f = -(P s (X (P s f - f)) + (P s (X f) - X f)) := by
      change X f - P s (X (P s f)) = _
      rw [map_sub, map_sub]
      abel
    rw [h6, norm_neg]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine ((P s).le_of_opNorm_le (norm_statesProjection_le s) _).trans ?_
    rw [one_mul]
    exact X.le_opNorm _
  have h7 : Tendsto (fun s ↦ ‖Z s f‖ ^ 2) atTop (𝓝 0) := by simpa using h2.norm.pow 2
  obtain ⟨s, hs'⟩ := (h7.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨C, hC⟩ := hb.exists_isLocalCommutator a β (hO s) s fun x y hxy ↦
    statesProjection_mul_mul_apply s X hxy
  refine ⟨_, C, hC, ?_⟩
  have h8 : ‖vacuumState o η Ω (star (Z s) * Z s)‖ < ε / 2 := by
    rw [vacuumState, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    simpa using hs'
  have h9 := norm_sub_le (vacuumState o η Ω (star (Z s) * Z s))
    (vacuumState o η Ω (star (Z s) * Z s) - infiniteVolumeState T b o a β (star (Z s) * Z s))
  rw [sub_sub_cancel] at h9
  exact h9.trans_lt (by linarith [h1 s])

end YangMills

end LGT

end
