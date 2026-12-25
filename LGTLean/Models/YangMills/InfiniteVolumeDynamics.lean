/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.InfiniteVolumeHamiltonian
import LGTLean.Models.YangMills.PlaquettePotential
import LGTLean.Net.VacuumLimit

/-!
# The dynamics of the infinite lattice and the spectral gap at strong coupling

For the Yang–Mills Hamiltonian on `ℤ^d`, with a compact gauge group and its unbounded electric
energies, we prove:

* **for every coupling**, the evolutions of a quasi-local operator in the finite regions converge in
  the norm, `τ_t(X) = lim_Λ e^{itH_Λ} X e^{-itH_Λ}`, to a one-parameter group of automorphisms of
  the C*-algebra of the quasi-local operators
  (`LGT.YangMills.IsLinkBasis.infiniteVolumeDynamics`,
  `LGT.YangMills.IsLinkBasis.tendsto_infiniteVolumeDynamics`);
* at strong coupling, `160 e N (d - 1) |β| ≤ ρ c a` with `ρ < 1`, the vacuum `ω` in infinite volume
  is invariant, `ω(τ_t(X)) = ω(X)` (`LGT.YangMills.IsLinkBasis.infiniteVolumeState_dynamics`);
* in its Hilbert space `τ` is implemented by a strongly continuous unitary group
  `V t = e^{-itH}` with `V t Ω = Ω` (`LGT.YangMills.IsLinkBasis.vacuumFlow`), whose generator `H` is
  self-adjoint and extends the operator `O Ω ↦ [H, O] Ω` on the local operators
  (`LGT.YangMills.IsLinkBasis.infiniteVolumeHamiltonian_le_generator`);
* **the spectral gap** (`LGT.YangMills.IsLinkBasis.isGappedOperator_vacuumFlow_generator`): `0` is a
  simple eigenvalue of `H`, with the eigenvector `Ω`, and the rest of the spectrum of `H` is in
  `[(4/5) c a, ∞)`.

The function `t ↦ τ_t(X)` is not continuous in the norm in general, because of the electric energy;
the strong continuity of `V` comes from the vacuum. That `H` is the closure of its restriction to
the local vectors is not needed for the gap; it is proved in
`LGTLean/Models/YangMills/InfiniteVolumeCore.lean`. The lattice spacing is fixed.

*Method.* The open lattice on `[-L, L]^d` has a unitary group `U_L` with the vacuum `Ω_L`. The
embedding of its states in `ℓ²` of the configurations of `ℤ^d` intertwines `U_L` with the evolution
of the box (`LGT.YangMills.IsLinkBasis.embedL2_flow`). The gap of `H_L` above `Ω_L` is an inequality
for the correlation functions `⟨y, e^{-itH_L} y⟩`, which converge for `L → ∞`
(`ManyBody.IsVacuumLimit`).
-/

open Filter ManyBody MeasureTheory Topology
open scoped ComplexOrder TensorProduct Matrix InnerProductSpace lp

noncomputable section

namespace ManyBody

variable {𝔼 κ : Type*} [DecidableEq 𝔼] {Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}

namespace IsDecayingPotential

variable (h : IsDecayingPotential Φ) (E : 𝔼 → κ → ℝ) (t : ℝ)

/-- The dynamics on the elements of the C*-algebra of the quasi-local operators. -/
private def dynamicsAux (X : quasiLocalStarAlgebra 𝔼 κ) : quasiLocalStarAlgebra 𝔼 κ :=
  ⟨(h.dynamics E t ⟨X.val, X.property⟩).val, (h.dynamics E t ⟨X.val, X.property⟩).property⟩

private theorem dynamicsAux_eq (X Y : quasiLocalStarAlgebra 𝔼 κ) (Z : (configNet 𝔼 κ).quasiLocal)
    (hZ : Z = ⟨X.val, X.property⟩) (hY : (h.dynamics E t Z).val = Y.val) :
    h.dynamicsAux E t X = Y :=
  Subtype.ext (by rw [← hY, hZ]; rfl)

/-- The dynamics of a decaying potential as automorphisms of the C*-algebra of the quasi-local
operators. -/
def starDynamics : quasiLocalStarAlgebra 𝔼 κ →⋆ₐ[ℂ] quasiLocalStarAlgebra 𝔼 κ where
  toFun := h.dynamicsAux E t
  map_one' := h.dynamicsAux_eq E t _ _ 1 rfl (by rw [map_one]; rfl)
  map_mul' X Y := h.dynamicsAux_eq E t _ _ (⟨X.val, X.property⟩ * ⟨Y.val, Y.property⟩) rfl
    (by rw [map_mul]; rfl)
  map_zero' := h.dynamicsAux_eq E t _ _ 0 rfl (by rw [map_zero]; rfl)
  map_add' X Y := h.dynamicsAux_eq E t _ _ (⟨X.val, X.property⟩ + ⟨Y.val, Y.property⟩) rfl
    (by rw [map_add]; rfl)
  commutes' r := h.dynamicsAux_eq E t _ _ (algebraMap ℂ _ r) rfl
    (by rw [AlgEquiv.commutes]; rfl)
  map_star' X := h.dynamicsAux_eq E t _ _ ⟨(star X).val, (star X).property⟩ rfl
    (h.dynamics_star E t (X := ⟨X.val, X.property⟩) rfl)

theorem starDynamics_apply (X : quasiLocalStarAlgebra 𝔼 κ) :
    (h.starDynamics E t X).val = (h.dynamics E t ⟨X.val, X.property⟩).val := rfl

end IsDecayingPotential

end ManyBody

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

/-! ### The links and plaquettes of a box -/

section Box

variable {d : ℕ}

/-- The links of the open lattice on a box of `ℤ^d`. -/
def boxLinks (u : Fin d → ℤ) (L : ℕ) : Finset (IntLink d) :=
  Finset.univ.map (openLinkEmb u L)

theorem mem_boxLinks {u : Fin d → ℤ} {L : ℕ} {t : IntLink d} :
    t ∈ boxLinks u L ↔ t ∈ Set.range (openLinkEmb (d := d) u L) := by
  simp [boxLinks]

/-- The boxes `[-L, L]^d` exhaust the links of `ℤ^d`. -/
theorem tendsto_boxLinks :
    Tendsto (fun L : ℕ ↦ boxLinks (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1)) atTop atTop := by
  refine tendsto_atTop.2 fun B ↦ ?_
  filter_upwards [eventually_inBox B 1] with L hL t ht
  exact mem_boxLinks.2 (mem_range_of_inBox (agreesOnBox_hypercubicOpen _ _) (hL t ht))

/-- **The plaquettes with all links in the box** are those of the open lattice. -/
theorem sum_plaquettes_boxLinks {A : Type*} [AddCommMonoid A] (u : Fin d → ℤ) (L : ℕ)
    (f : List (IntLink d × Bool) → A) :
    ∑ q ∈ plaquettesAt (boxLinks u L) with plaquetteLinks q ⊆ boxLinks u L, f (plaquetteSteps q) =
      ∑ p, f ((hypercubicOpenSquares L d p).2.steps.map (Prod.map (openLinkEmb u L) id)) := by
  classical
  set η := openLinkEmb (d := d) u L with hη
  have h := agreesOnBox_hypercubicOpen (d := d) u L
  refine (Finset.sum_nbij (fun p ↦ ((fun i ↦ u i + ((p.val.val.1 i : ℕ) : ℤ)), p.val.val.2.val))
    (fun p _ ↦ ?_) (fun p _ p' _ hpp ↦ ?_) (fun q hq ↦ ?_) fun p _ ↦ ?_).symm
  · have h1 : plaquetteLinks ((fun i ↦ u i + ((p.val.val.1 i : ℕ) : ℤ)), p.val.val.2.val) ⊆
        boxLinks u L := fun t ht ↦ by
      obtain ⟨s, hs, rfl⟩ := mem_plaquetteLinks.1 ht
      have hs' : s ∈ (hypercubicOpenSquares L d p).2.steps.map (Prod.map η id) := by
        rw [map_steps_hypercubicOpenSquares]
        exact hs
      obtain ⟨s', -, rfl⟩ := List.mem_map.1 hs'
      exact mem_boxLinks.2 ⟨s'.1, rfl⟩
    refine Finset.mem_filter.2 ⟨mem_plaquettesAt.2 ⟨p.property, ?_⟩, h1⟩
    obtain ⟨s, hs, hs'⟩ := mem_plaquetteLinks.1 (first_mem_plaquetteLinks _)
    exact ⟨s, hs, hs' ▸ h1 (first_mem_plaquetteLinks _)⟩
  · refine h.injective p p' ((η.injective.prodMap Function.injective_id).list_map ?_)
    rw [map_steps_hypercubicOpenSquares, map_steps_hypercubicOpenSquares]
    exact congrArg plaquetteSteps hpp
  · obtain ⟨y, μ, ν⟩ := q
    obtain ⟨hq, hbox⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
    have hμν : μ < ν := (mem_plaquettesAt.1 hq).1
    have h1 : ∀ t ∈ plaquetteLinks (y, μ, ν), InBox u L 0 t.1 ∧ t.1 t.2 + 1 < u t.2 + L :=
      fun t ht ↦ by
        obtain ⟨e, rfl⟩ := mem_boxLinks.1 (hbox ht)
        refine ⟨fun i ↦ ?_, ?_⟩
        · have := (e.val.1 i).isLt
          change u i + ((0 : ℕ) : ℤ) ≤ u i + _ ∧ u i + _ + ((0 : ℕ) : ℤ) < _
          omega
        · have h2 := e.property
          have h3 : ((e.val.1 e.val.2 : ℕ) : ℤ) + 1 < L := by exact_mod_cast h2
          change u e.val.2 + ((e.val.1 e.val.2 : ℕ) : ℤ) + 1 < u e.val.2 + L
          linarith
    have h2 := h1 (y, μ) (first_mem_plaquetteLinks _)
    have h3 := (h1 (y + Pi.single μ 1, ν) (mem_plaquetteLinks.2
      ⟨((y + Pi.single μ 1, ν), false), by simp [plaquetteSteps, intPlaquetteSteps], rfl⟩)).2
    change y ν + (Pi.single μ 1 : Fin d → ℤ) ν + 1 < u ν + L at h3
    rw [Pi.single_eq_of_ne hμν.ne', add_zero] at h3
    obtain ⟨p, hp⟩ := h.plaquette y μ ν hμν h2.1 h2.2 h3
    refine ⟨p, Finset.mem_coe.2 (Finset.mem_univ p), ?_⟩
    rw [map_steps_hypercubicOpenSquares] at hp
    obtain ⟨h4, h5, h6⟩ := intPlaquetteSteps_injective hp
    exact Prod.ext h4 (Prod.ext h5 h6)
  · rw [map_steps_hypercubicOpenSquares]

end Box

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {d : ℕ}
  (hb : IsLinkBasis μ hD hU T b ev o c)

/-! ### The dynamics, for every coupling -/

variable (d) in
/-- The unitary group of the Yang–Mills Hamiltonian
`H_Λ = a Σ_{t ∈ Λ} E_t² + Σ_{p ⊆ Λ} (β tr U_p + β̄ tr U_p†)` of a finite set `Λ` of links. -/
def IsLinkBasis.regionFlow (a : ℝ) (β : ℂ) (Λ : Finset (IntLink d)) :
    UnitaryFlow (ConfigL2 (IntLink d) κ) :=
  onSiteFlow (fun _ k ↦ a * ev k) (hb.isDecayingPotential (d := d) β).star_eq Λ

variable (d) in
/-- **The dynamics of the infinite lattice**, for every coupling: the automorphisms
`τ_t(X) = lim_Λ e^{itH_Λ} X e^{-itH_Λ}` of the C*-algebra of the quasi-local operators on the links
of `ℤ^d`. -/
def IsLinkBasis.infiniteVolumeDynamics (a : ℝ) (β : ℂ) (t : ℝ) :
    quasiLocalStarAlgebra (IntLink d) κ →⋆ₐ[ℂ] quasiLocalStarAlgebra (IntLink d) κ :=
  (hb.isDecayingPotential (d := d) β).starDynamics (fun _ k ↦ a * ev k) t

/-- **The evolutions in finite regions converge in the norm.** -/
theorem IsLinkBasis.tendsto_infiniteVolumeDynamics (a : ℝ) (β : ℂ) (t : ℝ)
    (X : quasiLocalStarAlgebra (IntLink d) κ) :
    Tendsto (fun Λ ↦ (hb.regionFlow d a β Λ).conj t X.val) atTop
      (𝓝 (hb.infiniteVolumeDynamics d a β t X).val) :=
  (hb.isDecayingPotential (d := d) β).tendsto_dynamics _ t ⟨X.val, X.property⟩

theorem IsLinkBasis.infiniteVolumeDynamics_zero (a : ℝ) (β : ℂ)
    (X : quasiLocalStarAlgebra (IntLink d) κ) : hb.infiniteVolumeDynamics d a β 0 X = X :=
  Subtype.ext (congrArg (fun Y ↦ Y.val)
    ((hb.isDecayingPotential (d := d) β).dynamics_zero _ ⟨X.val, X.property⟩))

/-- **The group law** `τ_{s+t} = τ_s ∘ τ_t`. -/
theorem IsLinkBasis.infiniteVolumeDynamics_add (a : ℝ) (β : ℂ) (s t : ℝ)
    (X : quasiLocalStarAlgebra (IntLink d) κ) : hb.infiniteVolumeDynamics d a β (s + t) X =
      hb.infiniteVolumeDynamics d a β s (hb.infiniteVolumeDynamics d a β t X) :=
  Subtype.ext (congrArg (fun Y ↦ Y.val)
    ((hb.isDecayingPotential (d := d) β).dynamics_add _ s t ⟨X.val, X.property⟩))

/-! ### The open lattice on a box -/

section Finite

variable {u : Fin d → ℤ} {L : ℕ} {a : ℝ} {β : ℂ}
  {U : UnitaryFlow ℓ²(((Fin d → Fin L) → Unit) × (HypercubicOpenLink L d → κ), ℂ)}

/-- **The evolution of the open lattice is that of its box in `ℤ^d`.** -/
theorem IsLinkBasis.embedL2_flow
    (hUH : IsGeneratedBy (pureBasis b (Fin d → Fin L) (HypercubicOpenLink L d)) U
      (pureHamiltonian T (hypercubicOpen L d) (fun _ ↦ a) (hypercubicOpenSquares L d) fun _ ↦ β))
    (t : ℝ) (f : ℓ²(((Fin d → Fin L) → Unit) × (HypercubicOpenLink L d → κ), ℂ)) :
    embedL2 (placeLinks o (Fin d → Fin L) (openLinkEmb u L)) (U t f) =
      hb.regionFlow d a β (boxLinks u L) t
        (embedL2 (placeLinks o (Fin d → Fin L) (openLinkEmb u L)) f) := by
  classical
  have hH := isDiagonalAddTerms_couplingHamiltonian (Λ := hypercubicOpen L d)
    (noMatterBasis (Fin d → Fin L)) μ hD hU (noMatter (Fin d → Fin L) D) (fun _ ↦ β)
    (hypercubicOpenSquares L d) hb.haarInner_eq hb.casimir_eq fun _ ↦ a
  set η := openLinkEmb (d := d) u L with hη
  set J := embedL2 (placeLinks o (Fin d → Fin L) η) with hJ
  have hUp := hUH.eq_perturb hH.apply_basis' (hH.isL2Bounded_sum _) (hH.isSymmetric_sum _)
  -- the electric energies
  have h1 : ∀ t x, J (diagonalFlow (fun q : ((Fin d → Fin L) → Unit) ×
      (HypercubicOpenLink L d → κ) ↦ ∑ e, a * ev (q.2 e)) t x) =
      diagonalFlow (fun k : IntLink d → κ ↦ ∑ t ∈ boxLinks u L, a * ev (k t)) t (J x) :=
    fun t x ↦ lp.ext (funext fun k ↦ by
      rw [diagonalFlow_apply]
      by_cases hk : ∃ q, placeLinks o (Fin d → Fin L) η q = k
      · obtain ⟨q, rfl⟩ := hk
        have h3 : ∑ t ∈ boxLinks u L, a * ev (placeLinks o (Fin d → Fin L) η q t) =
            ∑ e, a * ev (q.2 e) := by
          rw [boxLinks, Finset.sum_map]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [show placeLinks o (Fin d → Fin L) η q (η e) = q.2 e from
            extend_apply (X := fun _ ↦ κ) (fun _ ↦ o) η q.2 e]
        rw [hJ, embedL2_apply_map, embedL2_apply_map, diagonalFlow_apply, h3]
      · push Not at hk
        rw [hJ, embedL2_apply_of_notMem _ _ hk, embedL2_apply_of_notMem _ _ hk, mul_zero])
  -- the magnetic energies
  have h2 : J.toContinuousLinearMap ∘L extendL2 (pureBasis b (Fin d → Fin L)
      (HypercubicOpenLink L d)) (∑ p, loopTerm (noMatter (Fin d → Fin L) D) (fun _ ↦ β)
        (hypercubicOpenSquares L d) p) =
      Potential.totalOn (boxLinks u L) (hb.plaquettePotential β) ∘L J.toContinuousLinearMap := by
    refine clm_ext_basis (pureBasis b (Fin d → Fin L) (HypercubicOpenLink L d)) fun k ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      extendL2_toL2 (hH.isL2Bounded_sum _), LinearMap.sum_apply, hb.totalOn_plaquettePotential,
      sum_plaquettes_boxLinks u L (hb.magneticOperator β), _root_.sum_apply, map_sum, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦
      (hb.magneticOperator_stateEmb (hypercubicOpenSquares L d) (fun _ ↦ β) p _).symm
  rw [hUp]
  exact UnitaryFlow.map_perturb_of_eqOn (K := ⊤) J.toContinuousLinearMap
    (fun _ _ _ ↦ trivial) (fun t x _ ↦ h1 t x) _ (fun _ _ ↦ trivial)
    (isSymmetric_totalOn (hb.isDecayingPotential β).star_eq _)
    (fun x _ ↦ DFunLike.congr_fun h2 x) trivial t

end Finite

/-! ### Strong coupling -/

section StrongCoupling

variable {a : ℝ} {β : ℂ} {ρ : ℝ} (hs : IsUniformStrongCoupling (Fintype.card n) d c a β ρ)

include hs in
/-- **The vacuum in infinite volume is the limit of the vacua `Ω_L`** of the open lattices on
`[-L, L]^d`, with converging dynamics; the commutators with the Hamiltonian and the gap are those of
the finite lattices. The vectors `Ω_L` and the unitary groups `U_L = e^{-itH_L}` are those of the
finite lattices, embedded in the square-summable functions of the configurations on `ℤ^d`. -/
theorem IsLinkBasis.exists_isVacuumLimit_boxes :
    ∃ (E₀ : ℕ → ℝ) (Ω : ∀ L : ℕ, ℓ²(((Fin d → Fin (2 * L + 1)) → Unit) ×
        (HypercubicOpenLink (2 * L + 1) d → κ), ℂ))
      (U : ∀ L : ℕ, UnitaryFlow ℓ²(((Fin d → Fin (2 * L + 1)) → Unit) ×
        (HypercubicOpenLink (2 * L + 1) d → κ), ℂ)),
      (∀ L, IsGroundVector
        (pureBasis b (Fin d → Fin (2 * L + 1)) (HypercubicOpenLink (2 * L + 1) d))
        (pureHamiltonian T (hypercubicOpen (2 * L + 1) d) (fun _ ↦ a)
          (hypercubicOpenSquares (2 * L + 1) d) fun _ ↦ β) (E₀ L) (Ω L)) ∧
      (∀ L, IsGeneratedBy (pureBasis b (Fin d → Fin (2 * L + 1)) (HypercubicOpenLink (2 * L + 1) d))
        (U L) (pureHamiltonian T (hypercubicOpen (2 * L + 1) d) (fun _ ↦ a)
          (hypercubicOpenSquares (2 * L + 1) d) fun _ ↦ β)) ∧
      IsVacuumLimit atTop (quasiLocalStarAlgebra (IntLink d) κ).subtype
        (hb.infiniteVolumeFunctional hs) (hb.infiniteVolumeDynamics d a β)
        (fun L ↦ embedL2 (placeLinks o (Fin d → Fin (2 * L + 1))
          (openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1))) (Ω L))
        (fun L ↦ (hb.regionFlow d a β (boxLinks (fun _ ↦ -(L : ℤ)) (2 * L + 1))).rotate (E₀ L)) ∧
      ∀ p ∈ hb.localCommutators d a β, ∀ᶠ L : ℕ in atTop,
        (p.1.val (embedL2 (placeLinks o (Fin d → Fin (2 * L + 1))
            (openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1))) (Ω L)),
          p.2.val (embedL2 (placeLinks o (Fin d → Fin (2 * L + 1))
            (openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1))) (Ω L))) ∈
          ((hb.regionFlow d a β (boxLinks (fun _ ↦ -(L : ℤ)) (2 * L + 1))).rotate
            (E₀ L)).generator.graph ∧
        (((hb.regionFlow d a β (boxLinks (fun _ ↦ -(L : ℤ)) (2 * L + 1))).rotate
          (E₀ L)).gapIntegral (4 / 5 * (c * a))
          (p.1.val (embedL2 (placeLinks o (Fin d → Fin (2 * L + 1))
              (openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1))) (Ω L)) -
            ⟪embedL2 (placeLinks o (Fin d → Fin (2 * L + 1))
                (openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1))) (Ω L),
              p.1.val (embedL2 (placeLinks o (Fin d → Fin (2 * L + 1))
                (openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1))) (Ω L))⟫_ℂ •
              embedL2 (placeLinks o (Fin d → Fin (2 * L + 1))
                (openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1))) (Ω L))).im ≤ 0 := by
  classical
  choose E₀ Ω hΩ hexp using hb.exists_openVacuumExpectation_eq (d := d) hs
  have hH := fun L : ℕ ↦ isDiagonalAddTerms_couplingHamiltonian
    (Λ := hypercubicOpen (2 * L + 1) d) (noMatterBasis (Fin d → Fin (2 * L + 1))) μ hD hU
    (noMatter (Fin d → Fin (2 * L + 1)) D) (fun _ ↦ β) (hypercubicOpenSquares (2 * L + 1) d)
    hb.haarInner_eq hb.casimir_eq fun _ ↦ a
  choose U hUH _ using fun L ↦ (hH L).existsUnique_isGeneratedBy
  set η := fun L : ℕ ↦ openLinkEmb (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1) with hη
  set J := fun L : ℕ ↦ embedL2 (placeLinks o (Fin d → Fin (2 * L + 1)) (η L)) with hJ
  set N := fun L : ℕ ↦ (hb.regionFlow d a β (boxLinks (fun _ ↦ -(L : ℤ)) (2 * L + 1))).rotate
    (E₀ L) with hN
  have hJN : ∀ L t f, J L ((U L).rotate (E₀ L) t f) = N L t (J L f) := fun L t f ↦ by
    rw [hN, UnitaryFlow.rotate_apply, UnitaryFlow.rotate_apply, map_smul, ← hb.embedL2_flow (hUH L)]
  have h0 : ∀ L, (Ω L, 0) ∈ ((U L).rotate (E₀ L)).generator.graph := fun L ↦
    (hΩ L).mem_generator_graph (hUH L)
  refine ⟨E₀, Ω, U, hΩ, hUH, ⟨fun L ↦ ?_, fun L t ↦ ?_, fun X ↦ ?_, fun t X ↦ ?_,
    hb.infiniteVolumeDynamics_zero a β, hb.infiniteVolumeDynamics_add a β⟩, ?_⟩
  · rw [LinearIsometry.norm_map, (hΩ L).norm_eq_one]
  · rw [← hJN, UnitaryFlow.mem_generator_graph_zero_iff.1 (h0 L)]
  · exact (hb.tendsto_openVacuumExpectation hs X.property).congr fun L ↦ hexp L X.val
  · simp only [UnitaryFlow.conj_rotate]
    exact (hb.tendsto_infiniteVolumeDynamics a β t X).comp tendsto_boxLinks
  rintro ⟨O, C⟩ hp
  obtain ⟨B, hO, K, hK, hC⟩ := hp
  dsimp only at hO hK hC ⊢
  filter_upwards [eventually_inBox B 1, eventually_inBox (linksNear B) 1] with L hL hL'
  have hbox := agreesOnBox_hypercubicOpen (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1)
  have hBη : ∀ t ∈ B, t ∈ Set.range (η L) := fun t ht ↦ mem_range_of_inBox hbox (hL t ht)
  have hBη' : ∀ t ∈ linksNear B, t ∈ Set.range (η L) := fun t ht ↦
    mem_range_of_inBox hbox (hL' t ht)
  have hC' : C.val ∈ (configNet (IntLink d) κ).region (linksNear B) := by
    rw [hC]
    exact IsLocalCommutator.mem_region_linksNear hO hK
  have hOJ := embedL2_latticeOperator (o := o) (V := Fin d → Fin (2 * L + 1)) hBη hO (Ω L)
  have hCJ := embedL2_latticeOperator (o := o) (V := Fin d → Fin (2 * L + 1)) hBη' hC' (Ω L)
  have h1 : (latticeOperator o (Fin d → Fin (2 * L + 1)) (η L) O.val (Ω L),
      latticeOperator o (Fin d → Fin (2 * L + 1)) (η L) C.val (Ω L)) ∈
      ((U L).rotate (E₀ L)).generator.graph := by
    rw [hC]
    exact (hb.isBoundedCommutator_latticeOperator hbox hL hO hK).mem_generator_graph
      (hH L) (hΩ L) (hUH L)
  constructor
  · have h2 := UnitaryFlow.mem_generator_graph_map (hJN L) h1
    rwa [hJ, hOJ, hCJ] at h2
  · obtain ⟨δ, χ, Es, hδ, hδ0, hχ, hE, hgap⟩ := hb.exists_gap_above_cutoff_groundVectors hs
      length_hypercubicOpenSquares_le card_filter_mem_links_hypercubicOpenSquares_le (hΩ L)
    have h2 : ∀ x y, (x, y) ∈ ((U L).rotate (E₀ L)).generator.graph →
        4 / 5 * (c * a) * (‖x‖ ^ 2 - ‖⟪Ω L, x⟫_ℂ‖ ^ 2) ≤ (⟪x, y⟫_ℂ).re := fun x y hxy ↦ by
      refine le_trans (mul_le_mul_of_nonneg_right hδ ?_)
        ((hΩ L).gap_le_generator (hH L) (hUH L) hχ hE hδ0 hgap hxy)
      have h3 := norm_inner_le_norm (𝕜 := ℂ) (Ω L) x
      rw [(hΩ L).norm_eq_one, one_mul] at h3
      rw [sub_nonneg]
      gcongr
    have h3 := UnitaryFlow.im_nonpos_of_gap (hΩ L).norm_eq_one (h0 L) h2
      (latticeOperator o (Fin d → Fin (2 * L + 1)) (η L) O.val (Ω L))
    rw [← UnitaryFlow.gapIntegral_map (hJN L), map_sub, map_smul,
      ← LinearIsometry.inner_map_map (J L)] at h3
    rwa [hJ, hOJ] at h3

include hs in
/-- **The vacuum in infinite volume is a limit of vacua** of the open lattices on `[-L, L]^d`, with
converging dynamics; the commutators with the Hamiltonian and the gap are those of the finite
lattices. -/
theorem IsLinkBasis.exists_isVacuumLimit :
    ∃ (Ω : ℕ → ConfigL2 (IntLink d) κ) (N : ℕ → UnitaryFlow (ConfigL2 (IntLink d) κ)),
      IsVacuumLimit atTop (quasiLocalStarAlgebra (IntLink d) κ).subtype
        (hb.infiniteVolumeFunctional hs) (hb.infiniteVolumeDynamics d a β) Ω N ∧
      ∀ p ∈ hb.localCommutators d a β, ∀ᶠ L in atTop,
        (p.1.val (Ω L), p.2.val (Ω L)) ∈ (N L).generator.graph ∧
        ((N L).gapIntegral (4 / 5 * (c * a))
          (p.1.val (Ω L) - ⟪Ω L, p.1.val (Ω L)⟫_ℂ • Ω L)).im ≤ 0 := by
  obtain ⟨E₀, Ω, U, -, -, h, h1⟩ := hb.exists_isVacuumLimit_boxes hs
  exact ⟨_, _, h, h1⟩

include hs in
/-- **The vacuum is invariant under the dynamics**: `ω(τ_t(X)) = ω(X)`. -/
theorem IsLinkBasis.infiniteVolumeState_dynamics (t : ℝ)
    (X : quasiLocalStarAlgebra (IntLink d) κ) :
    infiniteVolumeState T b o a β (hb.infiniteVolumeDynamics d a β t X).val =
      infiniteVolumeState T b o a β X.val := by
  obtain ⟨Ω, N, h, -⟩ := hb.exists_isVacuumLimit hs
  exact h.apply_eq t X

theorem IsLinkBasis.isStateFlow_infiniteVolumeDynamics :
    IsStateFlow (hb.infiniteVolumeFunctional hs)
      fun t ↦ (hb.infiniteVolumeDynamics d a β t).toAlgHom.toLinearMap := by
  obtain ⟨Ω, N, h, h1⟩ := hb.exists_isVacuumLimit hs
  exact h.isStateFlow (hb.isSymmetricRelation_localCommutators hs) fun p hp ↦
    (h1 p hp).mono fun _ hL ↦ hL.1

/-- **The unitary group `V t = e^{-itH}` of the infinite lattice** in the Hilbert space of the
vacuum: strongly continuous, with `V t X Ω = τ_{-t}(X) Ω`. -/
def IsLinkBasis.vacuumFlow : UnitaryFlow (hb.infiniteVolumeFunctional hs).GNS :=
  (hb.isStateFlow_infiniteVolumeDynamics hs).unitaryFlow

theorem IsLinkBasis.vacuumFlow_gnsVector (t : ℝ) (X : quasiLocalStarAlgebra (IntLink d) κ) :
    hb.vacuumFlow hs t (gnsVector (hb.infiniteVolumeFunctional hs) X) =
      gnsVector (hb.infiniteVolumeFunctional hs) (hb.infiniteVolumeDynamics d a β (-t) X) :=
  (hb.isStateFlow_infiniteVolumeDynamics hs).unitaryFlow_gnsVector t X

/-- **The vacuum vector is fixed**: `V t Ω = Ω`. -/
theorem IsLinkBasis.vacuumFlow_vacuum (t : ℝ) :
    hb.vacuumFlow hs t (gnsVector (hb.infiniteVolumeFunctional hs) 1) =
      gnsVector (hb.infiniteVolumeFunctional hs) 1 := by
  rw [vacuumFlow_gnsVector, map_one]

/-- **The unitary group implements the dynamics**: `V(-t) X V(t) = τ_t(X)` in the representation of
the vacuum. -/
theorem IsLinkBasis.vacuumFlow_gnsStarAlgHom_apply (t : ℝ)
    (X : quasiLocalStarAlgebra (IntLink d) κ) (x : (hb.infiniteVolumeFunctional hs).GNS) :
    hb.vacuumFlow hs (-t) ((hb.infiniteVolumeFunctional hs).gnsStarAlgHom X
      (hb.vacuumFlow hs t x)) =
      (hb.infiniteVolumeFunctional hs).gnsStarAlgHom (hb.infiniteVolumeDynamics d a β t X) x :=
  (hb.isStateFlow_infiniteVolumeDynamics hs).unitaryFlow_gnsStarAlgHom_apply
    (fun t X Y ↦ map_mul (hb.infiniteVolumeDynamics d a β t) X Y) t X x

/-- **The self-adjoint Hamiltonian of the infinite lattice extends the operator**
`O Ω ↦ [H, O] Ω` on the local operators. -/
theorem IsLinkBasis.infiniteVolumeHamiltonian_le_generator :
    hb.infiniteVolumeHamiltonian hs ≤ (hb.vacuumFlow hs).generator := by
  obtain ⟨Ω, N, h, h1⟩ := hb.exists_isVacuumLimit hs
  exact h.gnsHamiltonian_le (hb.isSymmetricRelation_localCommutators hs) fun p hp ↦
    (h1 p hp).mono fun _ hL ↦ hL.1

/-- **The spectral gap of the infinite lattice at strong coupling.** Let
`160 e N (d - 1) |β| ≤ ρ c a` with `ρ < 1`. The generator `H` of the dynamics of the Yang–Mills
theory on `ℤ^d` in the Hilbert space of its vacuum is self-adjoint, `0` is a simple eigenvalue of
`H`, and the rest of the spectrum of `H` is in `[(4/5) c a, ∞)`. -/
theorem IsLinkBasis.isGappedOperator_vacuumFlow_generator :
    IsGappedOperator (hb.vacuumFlow hs).generator 0 (4 / 5 * (c * a)) := by
  obtain ⟨Ω, N, h, h1⟩ := hb.exists_isVacuumLimit hs
  have hδ := hb.isSymmetricRelation_localCommutators hs
  refine h.isGappedOperator hδ (fun p hp ↦ (h1 p hp).mono fun _ hL ↦ hL.1)
    hb.one_zero_mem_localCommutators
    (mul_pos (by norm_num) (mul_pos hs.gap_pos hs.electric_pos))
    (S := Prod.fst '' (hb.localCommutators d a β :
      Set (quasiLocalStarAlgebra (IntLink d) κ × quasiLocalStarAlgebra (IntLink d) κ))) ?_ ?_
  · rw [Set.image_image]
    exact hδ.dense
  · rintro _ ⟨p, hp, rfl⟩
    exact (h1 p hp).mono fun _ hL ↦ hL.2

/-- **The vacuum is the only state of energy zero**: `H x = 0` exactly for the multiples `x` of the
vacuum vector. -/
theorem IsLinkBasis.mem_vacuumFlow_generator_graph_zero_iff
    {x : (hb.infiniteVolumeFunctional hs).GNS} :
    (x, 0) ∈ (hb.vacuumFlow hs).generator.graph ↔
      x ∈ Submodule.span ℂ {gnsVector (hb.infiniteVolumeFunctional hs) 1} :=
  (hb.isGappedOperator_vacuumFlow_generator hs).mem_graph_zero_iff
    (norm_gnsVector_one _ (hb.infiniteVolumeState_one hs))
    (UnitaryFlow.mem_generator_graph_zero_iff.2 (hb.vacuumFlow_vacuum hs))

end StrongCoupling

end YangMills

end LGT

end
