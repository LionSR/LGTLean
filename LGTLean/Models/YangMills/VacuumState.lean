/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.CutoffSpectrum
import LGTLean.Models.YangMills.LatticeComparison
import LGTLean.Models.YangMills.MassGap
import LGTLean.Net.GroundVectorExistence
import LGTLean.Reduction.ProductVacuum.CutConfiguration
import LGTLean.Reduction.ProductVacuum.GroundVector

/-!
# The vacuum of a lattice gauge theory at strong coupling: locality and decay of correlations

Let `H = Σ_e a_e E_e² + Σ_p (β_p Tr U_p + β̄_p Tr U_p†)` be the Hamiltonian of a compact matrix
group on a finite lattice, without matter, on `L²(G)^{⊗E}`, without a cutoff of the link spaces. An
orthonormal eigenbasis `b k` of the electric energy of one link, with the constant function `b o`
(`LGT.YangMills.IsLinkBasis`, `LGT.YangMills.exists_isLinkBasis`), identifies `L²(G)^{⊗E}` with the
square-summable functions of the configurations `E → κ`. Let the links be links of a larger set `𝔼`,
finite or infinite. The ground vector `Ω` of `H`, with the other links of `𝔼` without flux, defines
the state `ω(O) = ⟨Ω, O Ω⟩` on the bounded operators on `ℓ²(𝔼 → κ)`
(`LGT.YangMills.vacuumState`), in particular on the operators on finitely many links, the functions
of the link variables and of the electric fields.

Let the condition of strong coupling hold with some room: it holds for the couplings `β_p / ρ` with
some `ρ < 1`. The plaquettes have at most `k` links. We prove, with constants that depend neither on
the lattice nor on the boundary conditions:

* **Decay of correlations** (`LGT.YangMills.norm_vacuumState_mul_sub_le`): if `O₁` and `O₂` act on
  the links in `A₁` and `A₂`, at a distance of at least `n` plaquettes, then

  `|ω(O₁ O₂) - ω(O₁) ω(O₂)| ≤ 6 (2^{1/2} e^{1/k})^{|A₁| + |A₂|} ‖O₁‖ ‖O₂‖ ρ^n`.

* **Comparison of lattices** (`LGT.YangMills.norm_vacuumState_sub_le`): if a lattice is part of
  another one and contains all its plaquettes at a distance of less than `n` from the set `A` of
  links, then the two states differ on the operators `O` on the links in `A` by at most

  `4 (2^{1/2} e^{1/k})^{|A|} ‖O‖ ρ^n`.

The distance is given by a function of the links that varies by at most one on every plaquette. The
lattice spacing is fixed.

*Proof.* On a finite set `s` of basis vectors of the links these are the estimates of
`LGTLean/Reduction/ProductVacuum/Locality.lean` and
`LGTLean/Reduction/ProductVacuum/Subsystem.lean`, uniform in `s`. For growing `s` the
ground vectors converge, because the gap of the truncated Hamiltonians does not depend on `s`
(`LGTLean/Net/GroundVectorLimit.lean`).
-/

open Filter ManyBody MeasureTheory Topology
open scoped TensorProduct Matrix InnerProductSpace lp Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι]

/-! ### The basis of a link -/

/-- **An orthonormal eigenbasis of the electric energy of a link**, with the constant function
`b o` and a gap `c` above it. -/
structure IsLinkBasis (μ : Measure G) [IsFiniteMeasure μ] (hD : Continuous D)
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (T : ι → lieAlgebra D) {κ : Type*}
    (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ) (c : ℝ) : Prop where
  /-- The basis is orthonormal in `L²(G)`. -/
  haarInner_eq : ∀ f f', haarInner μ hD hU f f' = basisInner b f f'
  /-- The basis diagonalizes the electric energy. -/
  casimir_eq : ∀ k, casimir T (b k) = (ev k : ℂ) • b k
  /-- `b o` is a constant function. -/
  vacuum : ∃ r, b o = algebraMap ℂ (Space D) r
  /-- The state `b o` has no electric energy. -/
  ev_vacuum : ev o = 0
  /-- The other states have an electric energy of at least `c`. -/
  le_ev : ∀ k ≠ o, c ≤ ev k
  /-- Finitely many states lie below every level of the electric energy. -/
  finite : ∀ r, {k | ev k ≤ r}.Finite

/-- **A link basis exists** for every compact matrix group with a gap of the electric energy of a
link. -/
theorem exists_isLinkBasis [DecidableEq ι] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (hD : Continuous D)
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {T : ι → lieAlgebra D} (hT : IsColourBasis T) {c : ℝ}
    (hc : HasLinkGap T c) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ hD hU T b ev o c := by
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  obtain ⟨F, hF, h1⟩ := exists_isCutoff_mem (1 : Space D)
  obtain ⟨κ, b, ev, s, h⟩ := exists_isAdaptedBasis μ hD hU hTh hF
  have hcas := h.casimir_eq
  rw [casimir_eq_casimir hT hT'] at hcas
  have hev0 : ∀ k, ev k = 0 ↔ ∃ r, b k = algebraMap ℂ (Space D) r := fun k ↦ by
    constructor
    · intro h0
      refine (hc.le_of_apply_eq _ _ (hcas k)).resolve_right fun h2 ↦ ?_
      rw [h0] at h2
      exact h2.not_gt hc.pos
    · rintro ⟨r, hr⟩
      have h2 := hcas k
      rw [hr, casimir_algebraMap, ← hr, eq_comm, smul_eq_zero] at h2
      exact_mod_cast h2.resolve_right (b.ne_zero k)
  obtain ⟨o, ho⟩ := h.exists_vacuum h1 hev0
  exact ⟨κ, b, ev, o, h.haarInner_eq, hcas, (hev0 _).1 ((ho _).2 rfl), (ho _).2 rfl,
    fun k hk ↦ (hc.le_of_apply_eq _ _ (hcas k)).resolve_left fun h0 ↦
      hk ((ho k).1 ((hev0 k).2 h0)), finite_setOf_casimir_le hD hU hT hcas⟩

variable {μ : Measure G} [IsFiniteMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*} [DecidableEq κ]
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c)
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  {Λ : Lattice V E} {a : E → ℝ} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {Δ v : ℝ} {k d : ℕ}

/-! ### The weak perturbation at a cutoff -/

omit [DecidableEq V] in
include hb in
/-- On every finite set of states of the links the magnetic energy is a weak perturbation. -/
theorem IsLinkBasis.isWeakPerturbationL2
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq β c Δ v k d) (hc : 0 < c) (s : Finset κ)
    (ho : o ∈ s) :
    IsWeakPerturbationL2 (fun _ : E ↦ (⟨o, ho⟩ : s)) (cutoffEnergy s ev a)
      (cutoffInteraction Λ b s plaq β) Δ v k d where
  energy_vacuum e := by
    change a e * ev o = 0
    rw [hb.ev_vacuum, mul_zero]
  le_energy e j hj := (hs.le_link e).trans (mul_le_mul_of_nonneg_left
    (hb.le_ev j fun h ↦ hj (Subtype.ext h))
    (pos_of_mul_pos_left (hs.pos.trans_le (hs.le_link e)) hc.le).le)
  gap_pos := hs.pos
  card_support_le p := (plaq p).2.card_links_le_length.trans (hs.length_le p)
  one_le := hs.one_le
  card_terms_le := hs.card_le
  nonneg := mul_nonneg (by positivity) hs.nonneg
  weak := hs.weak
  norm_le p := (norm_cutoffInteraction_le Λ s μ hD hU hb.haarInner_eq plaq β p).trans
    (hs.plaquette_le p)

omit [DecidableEq V] [Fintype P] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] in
/-- The couplings `β_p` are `ρ` times the couplings `β_p / ρ`. -/
theorem coupled_cutoffInteraction (s : Finset κ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    coupled (cutoffInteraction Λ b s plaq fun p ↦ (ρ : ℂ)⁻¹ * β p) (fun _ ↦ (ρ : ℂ)) =
      cutoffInteraction Λ b s plaq β := by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ
  refine Interaction.ext (funext fun p ↦ ?_)
  rw [coupled_term]
  change (ρ : ℂ) • (((ρ : ℂ)⁻¹ * β p) • _ + star ((ρ : ℂ)⁻¹ * β p) • _) = β p • _ + star (β p) • _
  have h : star ((ρ : ℂ)⁻¹ * β p) = (ρ : ℂ)⁻¹ * star (β p) := by
    rw [star_mul', star_inv₀]
    congr 2
    exact Complex.conj_ofReal ρ
  rw [h, smul_add, smul_smul, smul_smul, mul_inv_cancel_left₀ hρ', mul_inv_cancel_left₀ hρ']

/-! ### The matrix elements of the Hamiltonian -/

variable (V) in
/-- The configurations of a cutoff among the basis states without matter. -/
def cutoffIndex (s : Finset κ) : Config (fun _ : E ↦ s) ↪ (V → Unit) × (E → κ) :=
  ⟨fun y ↦ (fun _ ↦ (), fun e ↦ (y e : κ)), fun _ _ h ↦
    funext fun e ↦ Subtype.ext (congrFun (Prod.ext_iff.1 h).2 e)⟩

variable (Λ a plaq β T) in
/-- The Hamiltonian without matter. -/
abbrev pureHamiltonian : Module.End ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  couplingHamiltonian Λ (noMatter V D) T a β plaq

variable (b V E) in
/-- The basis of the states without matter. -/
abbrev pureBasis : Module.Basis ((V → Unit) × (E → κ)) ℂ
    ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  productBasis (noMatterBasis V) fun _ : E ↦ b

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
/-- **The matrix of the cutoff** consists of the matrix elements of the Hamiltonian. -/
theorem cutoffHamiltonian_eq_of (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (s : Finset κ) :
    cutoffHamiltonian Λ b s ev a plaq β = Matrix.of fun z y ↦ (pureBasis b V E).repr
      (pureHamiltonian T Λ a plaq β (pureBasis b V E (cutoffIndex V s y))) (cutoffIndex V s z) := by
  ext z y
  have h := configCoord_couplingHamiltonian Λ s (noMatter V D) hev a plaq β
    (Basis.piTensorProduct (noMatterBasis V) (fun _ ↦ ()) ⊗ₜ[ℂ] Pi.single y 1)
  rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, configEmb_single] at h
  have h' := congrArg (fun Φ ↦ ((Basis.piTensorProduct (noMatterBasis V)).tensorProduct
    (Pi.basisFun ℂ (Config fun _ : E ↦ s))).repr Φ (fun _ ↦ (), z)) h
  rw [repr_lTensor_configCoord, Module.Basis.tensorProduct_repr_tmul_apply] at h'
  simp only [Module.Basis.repr_self, Finsupp.single_eq_same, Pi.basisFun_repr, smul_eq_mul,
    mul_one, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply] at h'
  rw [Matrix.of_apply, ← h', pureBasis, productBasis_apply, Basis.piTensorProduct_apply]
  rfl

omit [DecidableEq κ] in
/-- **The Hamiltonian has a ground vector**, for all couplings `a_e > 0` and `β_p`. -/
theorem IsLinkBasis.exists_isGroundVector {μ : Measure G} [IsProbabilityMeasure μ]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hc : 0 ≤ c) (ha : ∀ e, 0 < a e) :
    ∃ E₀ Ω, IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ a plaq β) E₀ Ω := by
  classical
  have : Nonempty ((V → Unit) × (E → κ)) := ⟨(fun _ ↦ (), fun _ ↦ o)⟩
  refine (isDiagonalAddTerms_couplingHamiltonian (noMatterBasis V) μ hD hU (noMatter V D) β plaq
    hb.haarInner_eq hb.casimir_eq a).exists_isGroundVector
    (finite_sum_mul_le (fun k ↦ ?_) hb.finite ha)
  by_cases hk : k = o
  · rw [hk, hb.ev_vacuum]
  · exact hc.trans (hb.le_ev k hk)

/-! ### The vacuum state -/

/-- The configurations of the lattice as configurations on `𝔼`, without flux on the other links. -/
def placeLinks {κ : Type*} (o : κ) (V : Type*) {E 𝔼 : Type*} (η : E ↪ 𝔼) :
    (V → Unit) × (E → κ) ↪ (𝔼 → κ) :=
  ⟨fun q ↦ extend (X := fun _ ↦ κ) (fun _ ↦ o) η q.2, fun _ _ h ↦
    Prod.ext (Subsingleton.elim _ _) (extend_injective (X := fun _ ↦ κ) (fun _ ↦ o) η h)⟩

/-- **The state of a vector of the lattice** on the bounded operators on `ℓ²(𝔼 → κ)`,
`ω(O) = ⟨Ω, O Ω⟩`, where the links of `𝔼` outside the lattice are without flux. -/
def vacuumState {κ : Type*} (o : κ) {V E 𝔼 : Type*} (η : E ↪ 𝔼) (Ω : ℓ²((V → Unit) × (E → κ), ℂ))
    (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : ℂ :=
  ⟪embedL2 (placeLinks o V η) Ω, O (embedL2 (placeLinks o V η) Ω)⟫_ℂ

/-- An operator on `ℓ²(𝔼 → κ)` between the states of the lattice. -/
def latticeOperator {κ : Type*} (o : κ) (V : Type*) {E 𝔼 : Type*} (η : E ↪ 𝔼)
    (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    ℓ²((V → Unit) × (E → κ), ℂ) →L[ℂ] ℓ²((V → Unit) × (E → κ), ℂ) :=
  ContinuousLinearMap.adjoint (embedL2 (placeLinks o V η)).toContinuousLinearMap ∘L O ∘L
    (embedL2 (placeLinks o V η)).toContinuousLinearMap

theorem inner_latticeOperator {κ : Type*} (o : κ) {V E 𝔼 : Type*} (η : E ↪ 𝔼)
    (Ω : ℓ²((V → Unit) × (E → κ), ℂ)) (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    ⟪Ω, latticeOperator o V η O Ω⟫_ℂ = vacuumState o η Ω O := by
  rw [latticeOperator, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rfl

omit [DecidableEq κ] [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- The matrix of an operator at a cutoff. -/
theorem compressMatrix_latticeOperator {𝔼 : Type*} (η : E ↪ 𝔼) (s : Finset κ) (ho : o ∈ s)
    (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    compressMatrix (cutoffIndex V s) (latticeOperator o V η O) =
      compressMatrix (cutConfig η s ⟨o, ho⟩) O := by
  ext x y
  rw [compressMatrix_apply, compressMatrix_apply, latticeOperator, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, inner_embedL2_ketL2, LinearIsometry.coe_toContinuousLinearMap,
    embedL2_ketL2]
  rfl

include hb in
/-- The unit ground vector at a cutoff. -/
theorem IsLinkBasis.exists_cutoff_groundVector (hc : 0 < c) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq (fun p ↦ (ρ : ℂ)⁻¹ * β p) c Δ v k d)
    (s : Finset κ) (ho : o ∈ s) :
    ∃ (E₀ : ℝ) (χ : Config (fun _ : E ↦ s) → ℂ), ‖WithLp.toLp 2 χ‖ = 1 ∧
      (Matrix.of fun z y ↦ (pureBasis b V E).repr (pureHamiltonian T Λ a plaq β
        (pureBasis b V E (cutoffIndex V s y))) (cutoffIndex V s z)) *ᵥ χ = (E₀ : ℂ) • χ ∧
      (∀ O, star χ ⬝ᵥ (O *ᵥ χ) = vacuumExpectation (fun _ : E ↦ (⟨o, ho⟩ : s))
        (cutoffEnergy s ev a) (cutoffInteraction Λ b s plaq fun p ↦ (ρ : ℂ)⁻¹ * β p)
        (fun _ ↦ (ρ : ℂ)) O) ∧
      ∀ φ : Config (fun _ : E ↦ s) → ℂ, E₀ * ‖WithLp.toLp 2 φ‖ ^ 2 +
          (Δ - 2 * Real.exp 1 * (√2 ^ k * v) * d) *
          (‖WithLp.toLp 2 φ‖ ^ 2 - ‖star χ ⬝ᵥ φ‖ ^ 2) ≤
        (star φ ⬝ᵥ ((Matrix.of fun z y ↦ (pureBasis b V E).repr (pureHamiltonian T Λ a plaq β
          (pureBasis b V E (cutoffIndex V s y))) (cutoffIndex V s z)) *ᵥ φ)).re := by
  have hcρ : ‖fun _ : P ↦ (ρ : ℂ)‖ < 1 := by
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hρ0.le).2 fun _ ↦ ?_) hρ
    rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  rw [← cutoffHamiltonian_eq_of (Λ := Λ) (a := a) (plaq := plaq) (β := β) hb.casimir_eq s,
    cutoffHamiltonian, ← coupled_cutoffInteraction (β := β) s hρ0.ne']
  refine (hb.isWeakPerturbationL2 hs hc s ho).isWeakPerturbationIn.exists_unit_groundVector hcρ ?_
  rw [coupled_cutoffInteraction s hρ0.ne']
  exact isHermitian_cutoffHamiltonian Λ s μ hD hU hb.haarInner_eq ev a plaq β

variable {𝔼 : Type*} {η : E ↪ 𝔼}

/-- The finite sets of states of a link that contain the vacuum. -/
abbrev LinkCutoff (o : κ) : Type _ := {s : Finset κ // o ∈ s}

instance (o : κ) : Nonempty (LinkCutoff o) := ⟨⟨{o}, Finset.mem_singleton_self o⟩⟩

omit [DecidableEq κ] in
instance (o : κ) : IsDirectedOrder (LinkCutoff o) := by
  classical exact ⟨fun s t ↦ ⟨⟨s.val ∪ t.val, Finset.mem_union_left _ s.property⟩,
    Finset.subset_union_left, Finset.subset_union_right⟩⟩

include hb in
/-- **The vacuum state is the limit of the expectation values at a cutoff**, for every bounded
operator, if the condition of strong coupling holds for the couplings `β_p / ρ`, `ρ < 1`. -/
theorem IsLinkBasis.tendsto_vacuumExpectation (hc : 0 < c) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq (fun p ↦ (ρ : ℂ)⁻¹ * β p) c Δ v k d) {E₀ : ℝ}
    {Ω : ℓ²((V → Unit) × (E → κ), ℂ)}
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ a plaq β) E₀ Ω)
    (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    Tendsto (fun s : LinkCutoff o ↦ vacuumExpectation (fun _ : E ↦ (⟨o, s.property⟩ : s.val))
        (cutoffEnergy s.val ev a) (cutoffInteraction Λ b s.val plaq fun p ↦ (ρ : ℂ)⁻¹ * β p)
        (fun _ ↦ (ρ : ℂ)) (compressMatrix (cutConfig η s.val ⟨o, s.property⟩) O)) atTop
      (𝓝 (vacuumState o η Ω O)) := by
  choose Es χ hχ hE hO hgap using fun s : LinkCutoff o ↦
    hb.exists_cutoff_groundVector (V := V) hc hρ0 hρ hs s.val s.property
  have hδ := (hb.isWeakPerturbationL2 hs hc {o} (Finset.mem_singleton_self o)).gapConstant_pos
  have h1 := hΩ.tendsto_dotProduct_compressMatrix (l := atTop)
    (fun s : LinkCutoff o ↦ cutoffIndex V s.val) (fun q ↦ ?_) hχ hE hδ hgap
    (latticeOperator o V η O)
  · rw [inner_latticeOperator] at h1
    refine h1.congr fun s ↦ ?_
    rw [compressMatrix_latticeOperator η s.val s.property, hO]
  · filter_upwards [eventually_ge_atTop (⟨insert o (Finset.univ.image q.2),
      Finset.mem_insert_self _ _⟩ : LinkCutoff o)] with s hsq
    refine ⟨fun e ↦ ⟨q.2 e, hsq (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ e)))⟩, ?_⟩
    exact Prod.ext (Subsingleton.elim _ _) rfl

/-! ### Locality and decay of correlations -/

theorem card_preimage_le {E 𝔼 : Type*} (η : E ↪ 𝔼) (A : Finset 𝔼) :
    (A.preimage η η.injective.injOn).card ≤ A.card := by
  rw [← Finset.card_map η]
  refine Finset.card_le_card fun e he ↦ ?_
  obtain ⟨f, hf, rfl⟩ := Finset.mem_map.1 he
  simpa using hf

/-- **Decay of correlations.** Let the function `lev` of the links vary by at most one on every
plaquette, let it vanish on the links in `A₁` and be at least `n` on the links in `A₂`. For
operators `O₁`, `O₂` on the links in `A₁`, `A₂` and the vacuum `ω`,

`|ω(O₁ O₂) - ω(O₁) ω(O₂)| ≤ 6 (2^{|A₁|/2} ‖O₁‖) (2^{|A₂|/2} ‖O₂‖) e^{(|A₁| + |A₂|)/k} ρ^n`,

omit [DecidableEq κ] in
if the condition of strong coupling holds for the couplings `β_p / ρ`, `ρ < 1`. -/
theorem IsLinkBasis.norm_vacuumState_mul_sub_le (hb : IsLinkBasis μ hD hU T b ev o c) (hc : 0 < c)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq (fun p ↦ (ρ : ℂ)⁻¹ * β p) c Δ v k d) {E₀ : ℝ}
    {Ω : ℓ²((V → Unit) × (E → κ), ℂ)}
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ a plaq β) E₀ Ω)
    {lev : E → ℕ} {N : ℕ} (hlev : IsLevel (fun p ↦ (plaq p).2.links) lev) {A₁ A₂ : Finset 𝔼}
    (hA : Disjoint A₁ A₂) (hA₁ : ∀ e, η e ∈ A₁ → lev e = 0) (hA₂ : ∀ e, η e ∈ A₂ → N ≤ lev e)
    {O₁ O₂ : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hO₁ : O₁ ∈ (configNet 𝔼 κ).region A₁)
    (hO₂ : O₂ ∈ (configNet 𝔼 κ).region A₂) :
    ‖vacuumState o η Ω (O₁ * O₂) - vacuumState o η Ω O₁ * vacuumState o η Ω O₂‖ ≤
      6 * ((√2 ^ A₁.card * ‖O₁‖) * (√2 ^ A₂.card * ‖O₂‖) *
        Real.exp ((A₁.card + A₂.card) / k)) * ρ ^ N := by
  classical
  have key := fun O ↦ hb.tendsto_vacuumExpectation hc hρ0 hρ hs hΩ (η := η) O
  refine le_of_tendsto ((key (O₁ * O₂)).sub ((key O₁).mul (key O₂))).norm
    (Eventually.of_forall fun s ↦ ?_)
  have hw := (hb.isWeakPerturbationL2 hs hc s.val s.property).isWeakPerturbationIn
  have hcρ : ‖fun _ : P ↦ (ρ : ℂ)‖ ≤ ρ := (pi_norm_le_iff_of_nonneg hρ0.le).2 fun _ ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  rw [compressMatrix_mul η s.val ⟨o, s.property⟩ hA hO₁ hO₂]
  refine (hw.norm_expectation_mul_sub_le (n := N) hlev hρ0 hρ hcρ
    (compressMatrix_mem_supportedOperators η s.val _ hO₁)
    (compressMatrix_mem_supportedOperators η s.val _ hO₂)
    (fun e he ↦ hA₁ e (by simpa using he)) (fun e he ↦ hA₂ e (by simpa using he))
    (blockOpNorm_compressMatrix_le η s.val _ hO₁)
    (blockOpNorm_compressMatrix_le η s.val _ hO₂)).trans ?_
  gcongr
  · exact card_preimage_le η A₁
  · exact card_preimage_le η A₂

variable {V' F P' : Type*} [DecidableEq V'] [DecidableEq F] [Fintype V'] [Fintype F] [Fintype P']
  {Λ' : Lattice V' F} {a' : F → ℝ} {plaq' : P' → Σ x : V', Λ'.Path x x} {β' : P' → ℂ}
  {Δ' v' : ℝ} {k' d' : ℕ}

/-- **Comparison of a lattice with a part of it.** Let the links of a lattice `F` be links of a
lattice `E`, by `σ`, let every plaquette `q` of `F` be a plaquette `τ q` of `E`, with the same steps
and couplings, and let every plaquette of `E` on levels less than `n` be a plaquette of `F`. Let the
links of `E` in the set `A` have level zero and belong to `F`. For an operator `O` on the links in
`A` the vacua `ω` of `E` and `ω'` of `F` satisfy

`|ω(O) - ω'(O)| ≤ 4 (2^{|A|/2} ‖O‖) e^{|A|/k} ρ^n`,

omit [DecidableEq κ] in
if the condition of strong coupling holds in both lattices for the couplings `β_p / ρ`, `ρ < 1`. The
constant depends neither on the lattices nor on the boundary conditions. -/
theorem IsLinkBasis.norm_vacuumState_sub_le (hb : IsLinkBasis μ hD hU T b ev o c) (hc : 0 < c)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (hs : IsStrongCoupling Λ (Fintype.card n) a plaq (fun p ↦ (ρ : ℂ)⁻¹ * β p) c Δ v k d)
    (hs' : IsStrongCoupling Λ' (Fintype.card n) a' plaq' (fun p ↦ (ρ : ℂ)⁻¹ * β' p) c Δ' v' k' d')
    {E₀ E₀' : ℝ} {Ω : ℓ²((V → Unit) × (E → κ), ℂ)} {Ω' : ℓ²((V' → Unit) × (F → κ), ℂ)}
    (hΩ : IsGroundVector (pureBasis b V E) (pureHamiltonian T Λ a plaq β) E₀ Ω)
    (hΩ' : IsGroundVector (pureBasis b V' F) (pureHamiltonian T Λ' a' plaq' β') E₀' Ω')
    (σ : F ↪ E) (τ : P' ↪ P)
    (hsteps : ∀ q, (plaq (τ q)).2.steps = (plaq' q).2.steps.map (Prod.map σ id))
    (ha : ∀ f, a (σ f) = a' f) (hβ : ∀ q, β (τ q) = β' q) {lev : E → ℕ} {N : ℕ}
    (hlev : IsLevel (fun p ↦ (plaq p).2.links) lev)
    (hN : ∀ p, (∀ e ∈ (plaq p).2.links, lev e < N) → ∃ q, τ q = p) {A : Finset 𝔼}
    (hA : ∀ e, η e ∈ A → lev e = 0) (hAσ : ∀ e, η e ∈ A → e ∈ Set.range σ)
    {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hO : O ∈ (configNet 𝔼 κ).region A) :
    ‖vacuumState o η Ω O - vacuumState o (σ.trans η) Ω' O‖ ≤
      4 * (√2 ^ A.card * ‖O‖ * Real.exp (A.card / k)) * ρ ^ N := by
  classical
  refine le_of_tendsto ((hb.tendsto_vacuumExpectation hc hρ0 hρ hs hΩ (η := η) O).sub
    (hb.tendsto_vacuumExpectation hc hρ0 hρ hs' hΩ' (η := σ.trans η) O)).norm
    (Eventually.of_forall fun s ↦ ?_)
  obtain rfl : a' = fun f ↦ a (σ f) := funext fun f ↦ (ha f).symm
  have hw := (hb.isWeakPerturbationL2 hs hc s.val s.property).isWeakPerturbationIn
  have hw' := (hb.isWeakPerturbationL2 hs' hc s.val s.property).isWeakPerturbationIn
  have hcρ : ‖fun _ : P ↦ (ρ : ℂ)‖ ≤ ρ := (pi_norm_le_iff_of_nonneg hρ0.le).2 fun _ ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  rw [← compressMatrix_submatrix_extend η s.val ⟨o, s.property⟩ O σ]
  refine (hw.norm_vacuumExpectation_sub_subsystem_le (n := N) (σ := σ) (τ := τ)
    (c' := fun _ ↦ (ρ : ℂ)) hw' hlev hρ0 hρ hcρ (fun q e he ↦ ?_) (fun q ↦ ?_) (fun _ ↦ rfl) hN
    (compressMatrix_mem_supportedOperators η s.val _ hO) (fun e he ↦ ?_)
    (fun e he ↦ hA e (by simpa using he)) (blockOpNorm_compressMatrix_le η s.val _ hO)).trans ?_
  · rw [Lattice.Path.mem_links_iff, Lattice.Path.linkList, hsteps, List.map_map] at he
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 he
    exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
  · exact cutoffInteraction_submatrix Λ Λ' σ b s.val ⟨o, s.property⟩ plaq plaq' _ _ (hsteps q)
      (by rw [hβ])
  · obtain ⟨f, rfl⟩ := hAσ e (by simpa using he)
    exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
  · gcongr
    exact card_preimage_le η A

end YangMills

end LGT

end
