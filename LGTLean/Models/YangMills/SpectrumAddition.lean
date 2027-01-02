/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GaugeInvariantSector
import LGTLean.Net.DynamicsRelabelling
import LGTLean.Net.GappedForm

/-!
# The energies of the pure gauge theory on the infinite lattice add

Let `H` be the Hamiltonian of the pure lattice gauge theory on `ℤ^d`, `d ≥ 1`, for any compact gauge
group, in the Hilbert space of its vacuum at strong coupling.

* `LGT.YangMills.IsLinkBasis.relabelHom_infiniteVolumeDynamics`: the translations commute with the
  dynamics of the infinite lattice, for every coupling.
* `LGT.YangMills.IsLinkBasis.relabelHom_mem_gaugeInvariantOperators`: they map the gauge-invariant
  operators to gauge-invariant operators.
* `LGT.YangMills.IsLinkBasis.sum_mem_spectrumSet_gaugeInvariantFlow`: **every finite sum of points
  of the spectrum of `H` on the gauge-invariant sector is in this spectrum**, at strong coupling.
  So with the energy `E` of an excitation the spectrum contains `n E` for every `n`.
* `LGT.YangMills.IsLinkBasis.sum_mem_spectrumSet_vacuumFlow`: the same on the whole Hilbert space of
  the vacuum, which contains states with static charges.

The reason is that two excitations that a translation has moved far apart evolve independently
(`LGTLean/Net/SpectrumAddition.lean`).
-/

open Filter ManyBody MeasureTheory Topology
open scoped ComplexOrder InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {d : ℕ}

/-! ### The magnetic energy -/

section Magnetic

variable [IsFiniteMeasure μ] (hb : IsLinkBasis μ hD hU T b ev o c)

/-- A permutation of the links moves the steps of a loop. -/
theorem IsLinkBasis.relabelOperator_linkOperator {𝔼 : Type*} (σ : Equiv.Perm 𝔼) (t : 𝔼 × Bool)
    (i j : n) : relabelOperator σ (hb.linkOperator t i j) =
      hb.linkOperator (Prod.map σ id t) i j := by
  refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
  rw [relabelOperator_ketL2_apply]
  by_cases h : ∀ s ≠ σ t.1, x s = y s
  · refine (siteOperator_apply (hb.isIsometricMatrix t.2) t.1 i j (x := x ∘ σ) (y := y ∘ σ)
      fun s hs ↦ h (σ s) fun h' ↦ hs (σ.injective h')).trans ?_
    exact (siteOperator_apply (hb.isIsometricMatrix t.2) (σ t.1) i j h).symm
  · push Not at h
    obtain ⟨s, hs, hne⟩ := h
    refine (siteOperator_apply_of_ne (hb.isIsometricMatrix t.2) t.1 i j (x := x ∘ σ) (y := y ∘ σ)
      ⟨σ.symm s, fun h' ↦ hs (by rw [← h', σ.apply_symm_apply]), by simpa using hne⟩).trans ?_
    exact (siteOperator_apply_of_ne (hb.isIsometricMatrix t.2) (σ t.1) i j ⟨s, hs, hne⟩).symm

theorem relabelOperator_sum {𝔼 I : Type*} (σ : Equiv.Perm 𝔼) (s : Finset I)
    (O : I → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    relabelOperator σ (∑ i ∈ s, O i) = ∑ i ∈ s, relabelOperator σ (O i) :=
  map_sum (AddMonoidHom.mk' (relabelOperator σ) (relabelOperator_add σ)) O s

theorem IsLinkBasis.relabelOperator_lineOperator {𝔼 : Type*} (σ : Equiv.Perm 𝔼)
    (l : List (𝔼 × Bool)) (i j : n) : relabelOperator σ (hb.lineOperator l i j) =
      hb.lineOperator (l.map (Prod.map σ id)) i j := by
  induction l generalizing i j with
  | nil =>
    simp only [lineOperator, List.map_nil, List.prod_nil, Matrix.one_apply]
    split_ifs
    · exact relabelOperator_one σ
    · have h := relabelOperator_smul σ 0 (0 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
      rwa [zero_smul, zero_smul] at h
  | cons t l ih =>
    have h1 : ∀ (t : 𝔼 × Bool) (l : List (𝔼 × Bool)),
        hb.lineOperator (t :: l) = hb.linkOperator t * hb.lineOperator l := fun t l ↦ by
      rw [lineOperator, List.map_cons, List.prod_cons, lineOperator]
    rw [List.map_cons, h1, h1, Matrix.mul_apply, Matrix.mul_apply, relabelOperator_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [relabelOperator_mul, hb.relabelOperator_linkOperator, ih]

theorem IsLinkBasis.relabelOperator_magneticOperator {𝔼 : Type*} (σ : Equiv.Perm 𝔼) (β : ℂ)
    (l : List (𝔼 × Bool)) : relabelOperator σ (hb.magneticOperator β l) =
      hb.magneticOperator β (l.map (Prod.map σ id)) := by
  have h1 : ∀ l : List (𝔼 × Bool), relabelOperator σ (hb.loopOperator l) =
      hb.loopOperator (l.map (Prod.map σ id)) := fun l ↦ by
    rw [loopOperator, Matrix.trace, relabelOperator_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hb.relabelOperator_lineOperator σ l i i
  have h2 : (reverseSteps l).map (Prod.map σ id) = reverseSteps (l.map (Prod.map σ id)) := by
    simp only [reverseSteps, List.map_reverse, List.map_map]
    rfl
  rw [magneticOperator, magneticOperator, relabelOperator_add, relabelOperator_smul,
    relabelOperator_smul, h1, h1, h2]

/-- The steps of a translated plaquette. -/
theorem plaquetteSteps_add (z : Fin d → ℤ) (q : (Fin d → ℤ) × Fin d × Fin d) :
    plaquetteSteps (q.1 + z, q.2) = (plaquetteSteps q).map (Prod.map (linkShift z) id) := by
  simp [plaquetteSteps, intPlaquetteSteps, linkShift, add_right_comm]

theorem plaquetteLinks_add (z : Fin d → ℤ) (q : (Fin d → ℤ) × Fin d × Fin d) :
    plaquetteLinks (q.1 + z, q.2) = (plaquetteLinks q).map (linkShift z).toEmbedding := by
  ext t
  simp only [mem_plaquetteLinks, plaquetteSteps_add, Finset.mem_map, List.mem_map]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s.1, ⟨s, hs, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨_, ⟨s, hs, rfl⟩, rfl⟩

/-- **The magnetic energy is invariant under the translations.** -/
theorem IsLinkBasis.relabelOperator_plaquettePotential (z : Fin d → ℤ) (β : ℂ)
    (Z : Finset (IntLink d)) : relabelOperator (linkShift z) (hb.plaquettePotential β Z) =
      hb.plaquettePotential β (Z.map (linkShift z).toEmbedding) := by
  rw [plaquettePotential, plaquettePotential, relabelOperator_sum]
  refine Finset.sum_bij (fun q _ ↦ (q.1 + z, q.2)) (fun q hq ↦ ?_) (fun q _ q' _ h ↦ ?_)
    (fun q hq ↦ ?_) fun q _ ↦ ?_
  · rw [mem_plaquettesOn] at hq ⊢
    exact ⟨hq.1, by rw [plaquetteLinks_add, hq.2]⟩
  · exact Prod.ext (add_right_cancel (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  · have h1 : ((q.1 - z) + z, q.2) = q := Prod.ext (sub_add_cancel _ _) rfl
    refine ⟨(q.1 - z, q.2), ?_, h1⟩
    rw [mem_plaquettesOn] at hq ⊢
    refine ⟨hq.1, Finset.map_injective (linkShift z).toEmbedding ?_⟩
    rw [← plaquetteLinks_add, h1, hq.2]
  · rw [hb.relabelOperator_magneticOperator, plaquetteSteps_add]

end Magnetic

variable [IsProbabilityMeasure μ]

/-- **The translations commute with the dynamics of the infinite lattice**, for every coupling. -/
theorem IsLinkBasis.relabelHom_infiniteVolumeDynamics (hb : IsLinkBasis μ hD hU T b ev o c)
    (z : Fin d → ℤ) (a : ℝ) (β : ℂ) (t : ℝ) (X : quasiLocalStarAlgebra (IntLink d) κ) :
    relabelHom (linkShift z) (hb.infiniteVolumeDynamics d a β t X) =
      hb.infiniteVolumeDynamics d a β t (relabelHom (linkShift z) X) :=
  (hb.isDecayingPotential (d := d) β).relabelHom_starDynamics (fun _ ↦ rfl)
    (hb.relabelOperator_plaquettePotential z β) t X

/-! ### The gauge transformations -/

section Gauge

variable [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (hb : IsLinkBasis μ hD hU T b ev o c)

/-- The links at a translated set of vertices. -/
theorem map_adjacentLinks (z : Fin d → ℤ) (F : Finset (Fin d → ℤ)) :
    (adjacentLinks F).map (linkShift z).toEmbedding =
      adjacentLinks (F.map (Equiv.addRight z).toEmbedding) := by
  have hmem : ∀ (F : Finset (Fin d → ℤ)) (t : IntLink d),
      t ∈ adjacentLinks F ↔ t.1 ∈ F ∨ t.1 + Pi.single t.2 1 ∈ F := fun F t ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ by_contra fun h' ↦ ?_⟩
    · rcases Finset.mem_union.1 h with h | h
      · exact .inl (Finset.mem_product.1 h).1
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h
        exact .inr (by simpa using (Finset.mem_product.1 hs).1)
    · obtain ⟨h1, h2⟩ := notMem_of_notMem_adjacentLinks h'
      exact h.elim h1 h2
  have hF : ∀ y, y ∈ F.map (Equiv.addRight z).toEmbedding ↔ y - z ∈ F := fun y ↦ by
    rw [Finset.mem_map_equiv]
    rfl
  ext t
  rw [Finset.mem_map_equiv, hmem, hmem, hF, hF]
  have h1 : t.1 + Pi.single t.2 1 - z = t.1 - z + Pi.single t.2 1 := by abel
  rw [h1]
  rfl

/-- A translation moves the gauge transformations. -/
theorem IsLinkBasis.relabelOperator_latticeGauge (z : Fin d → ℤ) (F : Finset (Fin d → ℤ))
    (g : (Fin d → ℤ) → G) : relabelOperator (linkShift z) (hb.latticeGauge F fun y ↦ g (y + z)) =
      hb.latticeGauge (F.map (Equiv.addRight z).toEmbedding) g := by
  classical
  refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
  rw [relabelOperator_ketL2_apply]
  refine (productIsometry_ketL2_apply (hb.basisInner_linkGauge _) _ _).trans
    (Eq.trans ?_ (productIsometry_ketL2_apply (hb.basisInner_linkGauge g) _ _).symm)
  rw [← map_adjacentLinks, Finset.prod_map]
  have h1 : (∀ t ∉ adjacentLinks F, (x ∘ linkShift z) t = (y ∘ linkShift z) t) ↔
      ∀ t ∉ (adjacentLinks F).map (linkShift z).toEmbedding, x t = y t := by
    refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ h _ fun h' ↦ ht ((Finset.mem_map' _).1 h')⟩
    have h2 := h ((linkShift z).symm t) fun h' ↦ ht (Finset.mem_map_equiv.2 h')
    simpa using h2
  refine if_congr h1 (Finset.prod_congr rfl fun t _ ↦ ?_) rfl
  have h2 : linkGauge D (fun y ↦ g (y + z)) t = linkGauge D g (linkShift z t) := by
    change ((gaugeLink D).leftRight (g (t.1 + z), g (t.1 + Pi.single t.2 1 + z)) :
      Module.End ℂ (Space D)) = ((gaugeLink D).leftRight (g (t.1 + z),
        g (t.1 + z + Pi.single t.2 1)) : Module.End ℂ (Space D))
    rw [add_right_comm]
  rw [h2]
  rfl

/-- **The translations preserve the gauge-invariant operators.** -/
theorem IsLinkBasis.relabelHom_mem_gaugeInvariantOperators (z : Fin d → ℤ)
    {X : quasiLocalStarAlgebra (IntLink d) κ} (hX : X ∈ hb.gaugeInvariantOperators d) :
    relabelHom (linkShift z) X ∈ hb.gaugeInvariantOperators d := by
  rw [mem_gaugeInvariantOperators] at hX ⊢
  intro F g hg
  set F' := F.map (Equiv.addRight (-z)).toEmbedding with hF'
  have h1 : F'.map (Equiv.addRight z).toEmbedding = F := by
    rw [hF', Finset.map_map]
    refine (Finset.map_eq_image _ _).trans (Eq.trans ?_ Finset.image_id)
    exact congrArg (fun f ↦ Finset.image f F) (funext fun y ↦ neg_add_cancel_right y z)
  have h2 := hX F' (fun y ↦ g (y + z)) fun y hy ↦ hg _ fun h' ↦ hy (by
    rw [← h1] at h'
    obtain ⟨y', hy', h3⟩ := Finset.mem_map.1 h'
    exact (add_right_cancel h3 : y' = y) ▸ hy')
  have h3 := congrArg (relabelOperator (linkShift z)) h2.eq
  rw [relabelOperator_mul, relabelOperator_mul, hb.relabelOperator_latticeGauge, h1] at h3
  exact h3

end Gauge

/-! ### Sums of energies -/

/-- The translations by multiples of a unit vector move every finite set of links away from every
other one. -/
theorem eventually_disjoint_linkShift [NeZero d] (A B : Finset (IntLink d)) :
    ∀ᶠ i : ℕ in atTop, Disjoint (A.map (linkShift (Pi.single 0 (i : ℤ))).toEmbedding) B := by
  obtain ⟨R, hR⟩ := exists_abs_le (A ∪ B)
  filter_upwards [eventually_gt_atTop (2 * R)] with i hi
  refine Finset.disjoint_left.2 fun t ht ht' ↦ ?_
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ht
  have h1 := abs_le.1 (hR s (Finset.mem_union_left _ hs) 0)
  have h2 := abs_le.1 (hR _ (Finset.mem_union_right _ ht') 0)
  have h3 : ((linkShift (Pi.single 0 (i : ℤ))).toEmbedding s).1 0 = s.1 0 + i := by
    change s.1 0 + (Pi.single 0 (i : ℤ) : Fin d → ℤ) 0 = _
    rw [Pi.single_eq_same]
  rw [h3] at h2
  omega

section Sums

variable (hb : IsLinkBasis μ hD hU T b ev o c) {a : ℝ} {β : ℂ} {ρ : ℝ}
  (hs : IsUniformStrongCoupling (Fintype.card n) d c a β ρ)

/-- The translations leave the vacuum invariant. -/
theorem IsLinkBasis.infiniteVolumeFunctional_relabelHom (z : Fin d → ℤ)
    (X : quasiLocalStarAlgebra (IntLink d) κ) :
    hb.infiniteVolumeFunctional hs (relabelHom (linkShift z) X) =
      hb.infiniteVolumeFunctional hs X :=
  hb.infiniteVolumeState_translate hs z X.property

/-- **Every finite sum of points of the spectrum is in the spectrum**, for the Hamiltonian of the
infinite lattice on the whole Hilbert space of the vacuum at strong coupling. -/
theorem IsLinkBasis.sum_mem_spectrumSet_vacuumFlow [NeZero d] {J : Type*} (s : Finset J)
    {E : J → ℝ} (hE : ∀ j ∈ s, (E j : ℂ) ∈ spectrumSet (hb.vacuumFlow hs).generator) :
    ((∑ j ∈ s, E j : ℝ) : ℂ) ∈ spectrumSet (hb.vacuumFlow hs).generator :=
  IsStateFlow.sum_mem_spectrumSet (l := atTop)
    (α := fun i : ℕ ↦ relabelHom (linkShift (Pi.single 0 (i : ℤ))))
    (hb.isStateFlow_infiniteVolumeDynamics hs) (hb.infiniteVolumeState_one hs)
    (hb.isGappedOperator_vacuumFlow_generator hs)
    (fun _ X ↦ hb.infiniteVolumeFunctional_relabelHom hs _ X)
    (tendsto_commutator_relabelHom eventually_disjoint_linkShift)
    (fun _ t X ↦ hb.relabelHom_infiniteVolumeDynamics _ a β t X) s hE

variable [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [DecidableEq ι] (hT : IsColourBasis T)

/-- **The sum of two energies of gauge-invariant states is such an energy.** -/
theorem IsLinkBasis.add_mem_spectrumSet_gaugeInvariantFlow [NeZero d] {e₁ e₂ : ℝ}
    (he₁ : (e₁ : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator)
    (he₂ : (e₂ : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator) :
    ((e₁ + e₂ : ℝ) : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator :=
  IsStateFlow.add_mem_spectrumSet_restrict (l := atTop)
    (α := fun i : ℕ ↦ relabelHom (linkShift (Pi.single 0 (i : ℤ))))
    (hb.isStateFlow_infiniteVolumeDynamics hs) (hb.infiniteVolumeState_one hs)
    (hb.isGappedOperator_vacuumFlow_generator hs)
    (fun _ X ↦ hb.infiniteVolumeFunctional_relabelHom hs _ X)
    (tendsto_commutator_relabelHom eventually_disjoint_linkShift)
    (fun _ t X ↦ hb.relabelHom_infiniteVolumeDynamics _ a β t X)
    (hb.preserves_gaugeInvariantSector hT hs) (𝔅 := hb.gaugeInvariantOperators d)
    (fun _ _ hX _ hY ↦ mul_mem hX (hb.relabelHom_mem_gaugeInvariantOperators _ hY))
    (fun _ hX ↦ gnsVector_mem_gnsSector hX) subset_rfl he₁ he₂

/-- The energy of the vacuum is in the spectrum on the gauge-invariant sector. -/
theorem IsLinkBasis.zero_mem_spectrumSet_gaugeInvariantFlow :
    (0 : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator := by
  set Ω : hb.gaugeInvariantSector hs := ⟨gnsVector (hb.infiniteVolumeFunctional hs) 1,
    gnsVector_mem_gnsSector (one_mem (hb.gaugeInvariantOperators d))⟩ with hΩ
  have h0 : Ω ≠ 0 := fun h ↦ by
    have h1 := norm_gnsVector_one (hb.infiniteVolumeFunctional hs) (hb.infiniteVolumeState_one hs)
    rw [show gnsVector (hb.infiniteVolumeFunctional hs) 1 = 0 from congrArg Subtype.val h,
      norm_zero] at h1
    exact zero_ne_one h1
  refine mem_spectrumSet_of_mem_graph h0 ?_
  rw [zero_smul]
  exact UnitaryFlow.mem_generator_graph_zero_iff.2 fun t ↦ Subtype.ext (hb.vacuumFlow_vacuum hs t)

/-- **Every finite sum of energies of gauge-invariant states is such an energy**: the spectrum of
the Hamiltonian of the infinite lattice on the gauge-invariant sector is closed under finite sums,
at strong coupling. -/
theorem IsLinkBasis.sum_mem_spectrumSet_gaugeInvariantFlow [NeZero d] {J : Type*} (s : Finset J)
    {E : J → ℝ} (hE : ∀ j ∈ s, (E j : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator) :
    ((∑ j ∈ s, E j : ℝ) : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hb.zero_mem_spectrumSet_gaugeInvariantFlow hs hT
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact hb.add_mem_spectrumSet_gaugeInvariantFlow hs hT (hE j (Finset.mem_insert_self j s))
      (ih fun k hk ↦ hE k (Finset.mem_insert_of_mem hk))

end Sums

end YangMills

end LGT

end
