/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GaugeInvariantSector

/-!
# The plaquettes of the infinite lattice are gauge invariant

The operator `tr U_p` of a plaquette of `ℤ^d` commutes with the gauge transformations that differ
from the identity at finitely many vertices
(`LGT.YangMills.IsLinkBasis.commute_latticeGauge_loopOperator`), so it creates from the vacuum a
vector of the gauge-invariant sector
(`LGT.YangMills.IsLinkBasis.plaquette_mem_gaugeInvariantSector`). The proof is on a large open box,
where the gauge transformation and the plaquette are those of a finite lattice.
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
  (hb : IsLinkBasis μ hD hU T b ev o c)

/-- **The Wilson loops of `ℤ^d` commute with the gauge transformations.** The steps `l` are those of
a closed path in every large box. -/
theorem IsLinkBasis.commute_latticeGauge_loopOperator_of_path {F : Finset (Fin d → ℤ)}
    {g : (Fin d → ℤ) → G} (hg : ∀ y ∉ F, g y = 1) {l : List (IntLink d × Bool)}
    (hl : ∀ᶠ L : ℕ in atTop, ∃ (x : Fin d → Fin (2 * L + 1))
      (p : (hypercubicOpen (2 * L + 1) d).Path x x),
        p.steps.map (Prod.map (openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1)) id) = l) :
    Commute (hb.latticeGauge F g) (hb.loopOperator l) := by
  classical
  set B : Finset (IntLink d) := adjacentLinks F ∪ (l.map Prod.fst).toFinset with hB
  obtain ⟨L, ⟨h1, h2, h3⟩, ⟨x, p, hp⟩, h5⟩ := ((eventually_linkGauge_openLinkEmb (D := D) hg).and
    (hl.and (eventually_inBox B 1))).exists
  have hbox := agreesOnBox_hypercubicOpen (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1)
  have hlB : hb.loopOperator l ∈ (configNet (IntLink d) κ).region B :=
    hb.loopOperator_mem fun t ht ↦ Finset.mem_union_right _
      (List.mem_toFinset.2 (List.mem_map_of_mem ht))
  have hgB := (configNet (IntLink d) κ).mono (Finset.subset_union_left
    (s₂ := (l.map Prod.fst).toFinset)) (hb.latticeGauge_mem F g)
  refine eq_of_embedL2 (o := o) (V := Fin d → Fin (2 * L + 1))
    (η := openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1)) (B := B)
    (fun t ht ↦ mem_range_of_inBox hbox (h5 t ht)) (mul_mem hgB hlB) (mul_mem hlB hgB) fun f ↦ ?_
  set J := embedL2 (placeLinks o (Fin d → Fin (2 * L + 1))
    (openLinkEmb (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1))) with hJ
  set S := system (hypercubicOpen (2 * L + 1) d) (noMatter (Fin d → Fin (2 * L + 1)) D) with hS
  set k : (Fin d → Fin (2 * L + 1)) → G := fun x ↦ g fun i ↦ -(L : ℤ) + ((x i : ℕ) : ℤ) with hk
  have e1 : ∀ x, hb.latticeGauge F g (J (toL2 (pureBasis b _ _) x)) =
      J (toL2 (pureBasis b _ _) ((S.gauge k : Module.End ℂ _) x)) :=
    productIsometry_embedL2_toL2 (hb.basisInner_linkGauge g) h1 (fun t ht ↦ .inl (h2 t ht)) h3
  have e2 : ∀ x, hb.loopOperator l (J (toL2 (pureBasis b _ _) x)) =
      J (toL2 (pureBasis b _ _) (S.wilsonLoop p x)) :=
    fun x ↦ by
      rw [← hp]
      exact hb.loopOperator_stateEmb _ x
  have e3 : Commute (S.gauge k : Module.End ℂ _)
      (S.wilsonLoop p) :=
    (Units.mul_inv_eq_iff_eq_mul _).1 (S.conj_gauge_wilsonLoop k _)
  have key : (hb.latticeGauge F g * hb.loopOperator l) ∘L J.toContinuousLinearMap =
      (hb.loopOperator l * hb.latticeGauge F g) ∘L J.toContinuousLinearMap := by
    refine clm_ext_basis (pureBasis b _ _) fun q ↦ ?_
    change hb.latticeGauge F g (hb.loopOperator l (J _)) =
      hb.loopOperator l (hb.latticeGauge F g (J _))
    rw [e2, e1, e1, e2]
    exact congrArg (fun x ↦ J (toL2 (pureBasis b _ _) x)) (LinearMap.congr_fun e3.eq _)
  exact DFunLike.congr_fun key f

/-- The steps of a plaquette of `ℤ^d` are those of a closed path in every large box. -/
theorem eventually_exists_plaquette (y : Fin d → ℤ) {i j : Fin d} (hij : i < j) :
    ∀ᶠ L : ℕ in atTop, ∃ (x : Fin d → Fin (2 * L + 1))
      (p : (hypercubicOpen (2 * L + 1) d).Path x x),
      p.steps.map (Prod.map (openLinkEmb (fun _ ↦ -(L : ℤ)) (2 * L + 1)) id) =
        intPlaquetteSteps y i j :=
  (eventually_inBox {(y, i)} 1).mono fun L hL ↦ by
    have h4 := hL _ (Finset.mem_singleton_self (y, i))
    obtain ⟨p, hp⟩ := (agreesOnBox_hypercubicOpen (d := d) (fun _ ↦ -(L : ℤ)) (2 * L + 1)).plaquette
      y i j hij (h4.mono zero_le_one) (by simpa using (h4 i).2) (by simpa using (h4 j).2)
    exact ⟨_, _, hp⟩

/-- **The plaquettes of `ℤ^d` commute with the gauge transformations.** -/
theorem IsLinkBasis.commute_latticeGauge_loopOperator {F : Finset (Fin d → ℤ)}
    {g : (Fin d → ℤ) → G} (hg : ∀ y ∉ F, g y = 1) (y : Fin d → ℤ) {i j : Fin d} (hij : i < j) :
    Commute (hb.latticeGauge F g) (hb.loopOperator (intPlaquetteSteps y i j)) :=
  hb.commute_latticeGauge_loopOperator_of_path hg (eventually_exists_plaquette y hij)

/-- The plaquettes of `ℤ^d` with the other orientation commute with the gauge transformations. -/
theorem IsLinkBasis.commute_latticeGauge_loopOperator_reverse {F : Finset (Fin d → ℤ)}
    {g : (Fin d → ℤ) → G} (hg : ∀ y ∉ F, g y = 1) (y : Fin d → ℤ) {i j : Fin d} (hij : i < j) :
    Commute (hb.latticeGauge F g)
      (hb.loopOperator (reverseSteps (intPlaquetteSteps y i j))) := by
  refine hb.commute_latticeGauge_loopOperator_of_path hg
    ((eventually_exists_plaquette y hij).mono fun L ⟨x, p, hp⟩ ↦ ⟨x, p.reverse, ?_⟩)
  rw [Lattice.Path.steps_reverse, ← hp, reverseSteps, List.map_reverse, List.map_map, List.map_map]
  rfl

/-- **A plaquette creates a gauge-invariant vector**, in either orientation, from the vacuum of the
infinite lattice. -/
theorem IsLinkBasis.plaquette_mem_gaugeInvariantSector {a : ℝ} {β : ℂ} {ρ : ℝ}
    (hs : IsUniformStrongCoupling (Fintype.card n) d c a β ρ) (y : Fin d → ℤ) {i j : Fin d}
    (hij : i < j) (X : quasiLocalStarAlgebra (IntLink d) κ)
    (hX : X.val = hb.loopOperator (intPlaquetteSteps y i j) ∨
      X.val = hb.loopOperator (reverseSteps (intPlaquetteSteps y i j))) :
    gnsVector (hb.infiniteVolumeFunctional hs) X ∈ hb.gaugeInvariantSector hs := by
  refine gnsVector_mem_gnsSector ?_
  refine hb.mem_gaugeInvariantOperators.2 fun F g hg ↦ ?_
  rcases hX with hX | hX <;> rw [hX]
  · exact hb.commute_latticeGauge_loopOperator hg y hij
  · exact hb.commute_latticeGauge_loopOperator_reverse hg y hij

end YangMills

end LGT

end
