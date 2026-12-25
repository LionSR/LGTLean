/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupMatterPhysicalGap
import LGTLean.Models.YangMills.MatterLatticeMeanEnergy

/-!
# Gauge theories with matter on a lattice that is placed in the plane

Let a finite lattice with plaquettes be **placed** in a finite region of the plane: every link and
every vertex has a position, with a bounded number of them at a position, and the links of a
plaquette, and a link and its ends, are close to each other
(`LGT.YangMills.MatterLattice.IsPlacedLattice`). Different vertices may have the same position, so a
folded torus is allowed.

* `LGT.YangMills.IsLinkBasis.exists_planar_of_placed` — the Hamiltonian of a compact matrix group
  with matter is a planar Hamiltonian, and the gauge transformations are a planar symmetry of it,
  with bounds that do not depend on the lattice. A gap on the gauge-invariant states is a gap on
  the invariant functions.
* `LGT.YangMills.IsLinkBasis.exists_configEntropy_le_of_placed` — **the area law**, from the gap on
  the gauge-invariant states and the bound `P(ev(k_e) > ε) ≤ 1/4` of the electric energies.
* `LGT.YangMills.IsLinkBasis.mean_electric_energy_le` — the bound of the mean electric energy of
  `LGTLean/Models/YangMills/MatterLatticeMeanEnergy.lean` for the basis of a link of a compact
  matrix group, and with it `P(ev(k_e) > ε) ≤ 1/4`
  (`LGT.YangMills.IsLinkBasis.norm_cut_electric_sq_le`).

The square with open boundary conditions of
`LGTLean/Examples/CompactGroupMatterPhysicalGap.lean` is the case in which the position of a vertex
is the vertex itself. The proofs are those of that file.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
open scoped InnerProductSpace lp TensorProduct ComplexConjugate

noncomputable section

namespace LGT

namespace YangMills

namespace MatterLattice

open RepFunctions CompactQED MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E Pq : Type*} [DecidableEq V]
  [DecidableEq E]

/-- The group structure of the space of a site, given here to shorten the search for it. -/
local instance : AddCommGroup (Space D ⊗[ℂ] Mm) := TensorProduct.addCommGroup

/-! ### The mass as a bounded term -/

section Mass

variable (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm)

variable (E) in
/-- The unitary operator of the phases of the mass at the vertex `v`. -/
def massUnitary (M₁ : ℝ) (M : V → m → ℝ) (v : V) : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) :=
  matterAlg E b bm v (diagonalEnd bm fun μ ↦ massPhase M₁ (M v μ))

variable (E) in
/-- The adjoint of `massUnitary`. -/
def massUnitaryAdjoint (M₁ : ℝ) (M : V → m → ℝ) (v : V) :
    Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) :=
  matterAlg E b bm v (diagonalEnd bm fun μ ↦ conj (massPhase M₁ (M v μ)))

variable {b bm} [Fintype V] [Fintype E]

/-- **The phases of the mass are terms at a single vertex.** -/
theorem isSiteTerm_massUnitary (f : κ → ℕ) (M₁ : ℝ) (M : V → m → ℝ) (v : V) :
    IsSiteTerm (fun x : κ × m ↦ f x.1) {.inr v} (massUnitary E b bm M₁ M v)
      (massUnitaryAdjoint E b bm M₁ M v) 1 1 := by
  have h1 := hasDefect_massPhase (bm := bm) fun μ ↦ massPhase_mul_conj M₁ (M v μ)
  have h2 := hasDefect_massPhase (bm := bm) (F := fun μ ↦ conj (massPhase M₁ (M v μ))) fun μ ↦ by
    rw [mul_comm, Complex.conj_conj, massPhase_mul_conj]
  simp only [Complex.conj_conj] at h2
  have h3 := isAdjoint_matterAlg (b := b) (E := E) v h1.isAdjoint
  refine ⟨h3, zero_le_one, isL2Bounded_of_mem_isometrySubmonoid (h3.mem_isometrySubmonoid ?_),
    isProductSum_matterAlg v h1, isProductSum_matterAlg v h2,
    fun s ↦ (raisesBy_matterAlg v _ s).mono zero_le_one,
    fun s ↦ (raisesBy_matterAlg v _ s).mono zero_le_one⟩
  rw [← map_mul, diagonalEnd_mul_diagonalEnd]
  have h4 : (diagonalEnd bm fun μ ↦ conj (massPhase M₁ (M v μ)) * massPhase M₁ (M v μ)) = 1 :=
    bm.ext fun μ ↦ by rw [diagonalEnd_basis, massPhase_mul_conj, one_smul]; rfl
  rw [h4, map_one]

omit [Fintype V] [Fintype E] in
/-- The mass at `v` multiplies by `M_v(μ)`, with `μ` the state of the matter at `v`. -/
theorem hermitianTerm_massUnitary_apply {M₁ : ℝ} {M : V → m → ℝ} (hM : ∀ v μ, |M v μ| ≤ M₁) (v : V)
    (ψ : ConfigL2 (E ⊕ V) (κ × m)) (k : E ⊕ V → κ × m) :
    hermitianTerm ((M₁ / 2 : ℝ) : ℂ) (massUnitary E b bm M₁ M v) (massUnitaryAdjoint E b bm M₁ M v)
      ψ k = (M v (k (.inr v)).2 : ℂ) * ψ k := by
  have h1 (F : m → ℂ) (k : E ⊕ V → κ × m) :
      matterAlg E b bm v (diagonalEnd bm F) (configBasisL2 (E ⊕ V) (κ × m) k) =
        F (k (.inr v)).2 • configBasisL2 (E ⊕ V) (κ × m) k := by
    refine (isFactorAction_siteAction (b.tensorProduct bm) (Sum.inr v)).apply_of_eigen
      (A := (diagonalEnd bm F).lTensor (Space D)) (a := fun x ↦ F x.2) (fun x ↦ ?_) k
    rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul, diagonalEnd_basis,
      TensorProduct.tmul_smul]
  have h2 : ((M₁ / 2 : ℝ) : ℂ) • massUnitary E b bm M₁ M v + star ((M₁ / 2 : ℝ) : ℂ) •
      massUnitaryAdjoint E b bm M₁ M v = diagonalEnd (configBasisL2 (E ⊕ V) (κ × m))
        fun k ↦ (M v (k (.inr v)).2 : ℂ) :=
    (configBasisL2 (E ⊕ V) (κ × m)).ext fun k ↦ by
      rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, massUnitary,
        massUnitaryAdjoint, h1, h1, diagonalEnd_basis, smul_smul, smul_smul, ← add_smul,
        mul_massPhase_add (hM v _)]
  rw [hermitianTerm, h2,
    extendL2_diagonalEnd_apply (C := M₁) ((abs_nonneg _).trans (hM v (k (.inr v)).2))]
  exact fun k ↦ by rw [Complex.norm_real]; exact hM v _

end Mass

/-! ### The geometry -/

/-- **A lattice that is placed in the region `Λ'` of the plane**: at most `b₀` links and vertices
have the same position, a link belongs to at most `d` plaquettes, at most `d` links end at a vertex,
the links of a plaquette are within distance one of a common position, and so are a link and its two
ends. -/
structure IsPlacedLattice (Λ : Lattice V E) (pl : Pq → Σ x : V, Λ.Path x x) [Fintype V]
    [Fintype E] [Fintype Pq] {Λ' : Finset (ℤ × ℤ)} (pos : E ⊕ V → ↥Λ') (b₀ d : ℕ) : Prop
    extends IsSquareLattice Λ pl where
  /-- The number of links and vertices at a position. -/
  card_pos_le : ∀ v, (Finset.univ.filter fun s ↦ pos s = v).card ≤ b₀
  /-- The number of plaquettes at a link. -/
  card_loop_le : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (pl p).2.links).card ≤ d
  /-- The number of links at a vertex. -/
  card_link_le : ∀ v, (Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card ≤ d
  /-- The links of a plaquette. -/
  exists_edist_le : ∀ p, ∃ w, ∀ e ∈ (pl p).2.links, (planeDomainGraph Λ').edist w (pos (.inl e)) ≤ 1
  /-- The first vertex of a link. -/
  edist_src_le : ∀ e, (planeDomainGraph Λ').edist (pos (.inr (Λ.src e))) (pos (.inl e)) ≤ 1
  /-- The second vertex of a link. -/
  edist_dst_le : ∀ e, (planeDomainGraph Λ').edist (pos (.inr (Λ.dst e))) (pos (.inl e)) ≤ 1

section Geometry

variable [Fintype V] [Fintype E] [Fintype Pq] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
  {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'} {b₀ d : ℕ} (h : IsPlacedLattice Λ pl pos b₀ d)

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
/-- Sites within distance one of a common position are within distance two. -/
private theorem edist_le_two {S : Finset (E ⊕ V)} {w : ↥Λ'}
    (hw : ∀ s ∈ S, (planeDomainGraph Λ').edist w (pos s) ≤ 1) :
    ∀ s ∈ S, ∀ s' ∈ S, (planeDomainGraph Λ').edist (pos s) (pos s') ≤ (2 : ℕ) := by
  intro s hs s' hs'
  have h1 := hw s hs
  rw [SimpleGraph.edist_comm] at h1
  exact SimpleGraph.edist_triangle.trans ((add_le_add h1 (hw s' hs')).trans
    (by norm_num [one_add_one_eq_two]))

include h

theorem IsPlacedLattice.edist_symmetrySites_le (w : V ⊕ (E ⊕ V)) :
    ∀ s ∈ symmetrySites Λ w, ∀ s' ∈ symmetrySites Λ w,
      (planeDomainGraph Λ').edist (pos s) (pos s') ≤ (2 : ℕ) := by
  rcases w with v | s
  · refine edist_le_two (w := pos (.inr v)) fun s hs ↦ ?_
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact (SimpleGraph.edist_self).trans_le zero_le_one
    · obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hs
      rcases (Finset.mem_filter.1 he).2 with rfl | rfl
      exacts [h.edist_src_le e, h.edist_dst_le e]
  · intro t ht t' ht'
    rw [Finset.mem_singleton.1 ht, Finset.mem_singleton.1 ht', SimpleGraph.edist_self]
    exact zero_le

omit h [Fintype Pq] in
theorem card_symmetrySites_le (s : E ⊕ V) :
    (Finset.univ.filter fun w ↦ s ∈ symmetrySites Λ w).card ≤ 3 := by
  classical
  have key : ∀ x y : V ⊕ (E ⊕ V), (∀ v, s ∈ gaussSites Λ v →
      (.inl v : V ⊕ (E ⊕ V)) = x ∨ .inl v = y) →
        (Finset.univ.filter fun w ↦ s ∈ symmetrySites Λ w).card ≤ 3 := by
    intro x y h
    refine (Finset.card_le_card (t := {x, y, .inr s}) fun w hw ↦ ?_).trans Finset.card_le_three
    have h1 := (Finset.mem_filter.1 hw).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases w with v | s'
    · exact (h v h1).imp_right .inl
    · exact .inr (.inr (by rw [Finset.mem_singleton.1 h1]))
  rcases s with e | v'
  · refine key (.inl (Λ.src e)) (.inl (Λ.dst e)) fun v hv ↦ ?_
    rcases Finset.mem_insert.1 hv with h0 | hv
    · exact (Sum.inl_ne_inr h0).elim
    · obtain ⟨e', he', h0⟩ := Finset.mem_map.1 hv
      obtain rfl := Sum.inl_injective h0
      exact (Finset.mem_filter.1 he').2.imp (fun h ↦ by rw [h]) fun h ↦ by rw [h]
  · refine key (.inl v') (.inl v') fun v hv ↦ ?_
    rcases Finset.mem_insert.1 hv with h0 | hv
    · exact .inl (by rw [Sum.inr_injective h0])
    · obtain ⟨e', -, h0⟩ := Finset.mem_map.1 hv
      exact (Sum.inl_ne_inr h0).elim

/-- The sites of the plaquettes, the hopping terms and the masses. -/
theorem IsPlacedLattice.edist_termSites_le (p : (Pq ⊕ E) ⊕ V) :
    ∀ s ∈ Sum.elim (loopSites Λ pl) (fun v ↦ {.inr v}) p,
      ∀ s' ∈ Sum.elim (loopSites Λ pl) (fun v ↦ {.inr v}) p,
        (planeDomainGraph Λ').edist (pos s) (pos s') ≤ (2 : ℕ) := by
  rcases p with (p | e) | v
  · obtain ⟨w, hw⟩ := h.exists_edist_le p
    refine edist_le_two (w := w) fun s hs ↦ ?_
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hs
    exact hw e he
  · refine edist_le_two (w := pos (.inl e)) fun s hs ↦ ?_
    have h1 : s ∈ hopSites Λ e := hs
    simp only [hopSites, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl
    · rw [SimpleGraph.edist_comm]; exact h.edist_src_le e
    · exact (SimpleGraph.edist_self).trans_le zero_le_one
    · rw [SimpleGraph.edist_comm]; exact h.edist_dst_le e
  · intro s hs s' hs'
    rw [Finset.mem_singleton.1 hs, Finset.mem_singleton.1 hs', SimpleGraph.edist_self]
    exact zero_le

/-- The number of terms at a site. -/
theorem IsPlacedLattice.card_termSites_le (s : E ⊕ V) :
    (Finset.univ.filter fun p : (Pq ⊕ E) ⊕ V ↦
      s ∈ Sum.elim (loopSites Λ pl) (fun v ↦ {.inr v}) p).card ≤ d + 3 := by
  classical
  rcases s with e | x
  · refine (Finset.card_le_card (t := (Finset.univ.filter fun p : Pq ↦
      e ∈ (pl p).2.links).map (Function.Embedding.inl.trans Function.Embedding.inl) ∪
        {.inl (.inr e)}) fun p hp ↦ ?_).trans ?_
    · have h1 := (Finset.mem_filter.1 hp).2
      rcases p with (p | e') | v
      · refine Finset.mem_union_left _ (Finset.mem_map.2 ⟨p, Finset.mem_filter.2
          ⟨Finset.mem_univ p, ?_⟩, rfl⟩)
        obtain ⟨e', he', h⟩ := Finset.mem_map.1 h1
        exact Sum.inl_injective h ▸ he'
      · refine Finset.mem_union_right _ (Finset.mem_singleton.2 ?_)
        have h2 : Sum.inl e ∈ hopSites Λ e' := h1
        simp only [hopSites, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
          or_false, Sum.inl.injEq] at h2
        rw [h2]
      · exact absurd (Finset.mem_singleton.1 h1) Sum.inl_ne_inr
    · refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_map, Finset.card_singleton]
      have := h.card_loop_le e
      omega
  · refine (Finset.card_le_card (t := (Finset.univ.filter fun e : E ↦
      Λ.src e = x ∨ Λ.dst e = x).map (Function.Embedding.inr.trans Function.Embedding.inl) ∪
        {.inr x}) fun p hp ↦ ?_).trans ?_
    · have h1 := (Finset.mem_filter.1 hp).2
      rcases p with (p | e) | v
      · obtain ⟨e', -, h⟩ := Finset.mem_map.1 h1
        exact absurd h Sum.inl_ne_inr
      · refine Finset.mem_union_left _ (Finset.mem_map.2 ⟨e, Finset.mem_filter.2
          ⟨Finset.mem_univ e, ?_⟩, rfl⟩)
        have h2 : Sum.inr x ∈ hopSites Λ e := h1
        simp only [hopSites, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
          Sum.inr.injEq] at h2
        exact h2.imp Eq.symm Eq.symm
      · refine Finset.mem_union_right _ (Finset.mem_singleton.2 ?_)
        rw [Sum.inr_injective (Finset.mem_singleton.1 h1)]
    · refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_map, Finset.card_singleton]
      have := h.card_link_le x
      omega

end Geometry

/-! ### The planar Hamiltonian -/

section Planar

variable [Fintype V] [Fintype E] [Fintype Pq] {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
  {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ} {M : V → m → ℝ}
  {a₀ a₁ B M₁ : ℝ} {ev : κ → ℝ} {o : κ} {μ₀ : m}

/-- The factor of the electric energy at a site: `a_e` on a link and `a₀` on the idle factor of a
vertex. -/
def siteCoupling (a : E → ℝ) (a₀ : ℝ) : E ⊕ V → ℝ := Sum.elim a fun _ ↦ a₀

variable (b bm Λ pl matter β t M M₁) in
/-- All bounded terms: the plaquettes, the hopping terms and the masses. -/
def allTerm (p : (Pq ⊕ E) ⊕ V) :
    ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  hermitianTerm (Sum.elim (Sum.elim β t) (fun _ ↦ ((M₁ / 2 : ℝ) : ℂ)) p)
    (Sum.elim (loopEnd b bm Λ pl matter) (massUnitary E b bm M₁ M) p)
      (Sum.elim (loopEndAdjoint b bm Λ pl matter) (massUnitaryAdjoint E b bm M₁ M) p)

theorem sum_allTerm : ∑ p, allTerm b bm Λ pl matter β t M M₁ p =
    ∑ p, latticeTerm b bm Λ pl matter β t p + ∑ v, hermitianTerm ((M₁ / 2 : ℝ) : ℂ)
      (massUnitary E b bm M₁ M v) (massUnitaryAdjoint E b bm M₁ M v) :=
  Fintype.sum_sum_type _

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype Pq] in
theorem IsBoundedLatticeMatter.norm_coupling_le [Nonempty m]
    (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁) (p : (Pq ⊕ E) ⊕ V) :
    ‖Sum.elim (Sum.elim β t) (fun _ ↦ ((M₁ / 2 : ℝ) : ℂ)) p‖ ≤ max B M₁ := by
  rcases p with (p | e) | v
  · exact (h.plaquette_le p).trans (le_max_left _ _)
  · exact (h.hopping_le e).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans (h.mass_le v (Classical.arbitrary m))
    change ‖((M₁ / 2 : ℝ) : ℂ)‖ ≤ M₁
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith

omit [Fintype Pq] in
/-- **Every term is made of operators on single sites.** -/
theorem IsBoundedLatticeMatter.isSiteTerm_allTerm
    (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁) (hΛ : IsSquareLattice Λ pl)
    {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) (p : (Pq ⊕ E) ⊕ V) :
    IsSiteTerm (fun x : κ × m ↦ f x.1) (Sum.elim (loopSites Λ pl) (fun v ↦ {.inr v}) p)
      (Sum.elim (loopEnd b bm Λ pl matter) (massUnitary E b bm M₁ M) p)
      (Sum.elim (loopEndAdjoint b bm Λ pl matter) (massUnitaryAdjoint E b bm M₁ M) p)
      ((max (Fintype.card n) 1 : ℕ) : ℝ) (max (loopProducts (Fintype.card n)) 1) := by
  rcases p with p | v
  · exact (isSiteTerm_loopEnd hΛ hf h.unitary p).mono (by exact_mod_cast le_max_left _ _)
      (le_max_left _ _)
  · exact (isSiteTerm_massUnitary f M₁ M v).mono (by exact_mod_cast le_max_right _ _)
      (le_max_right _ _)

omit [Fintype Pq] in
/-- **The gauge transformations commute with the terms.** -/
theorem IsBoundedLatticeMatter.conj_gauge_allTerm
    (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁) (g : V → G) (p : (Pq ⊕ E) ⊕ V) :
    LGT.conjAlgEquiv ℂ ((siteSystem b bm Λ matter).gauge g)
        (Sum.elim (loopEnd b bm Λ pl matter) (massUnitary E b bm M₁ M) p) =
          Sum.elim (loopEnd b bm Λ pl matter) (massUnitary E b bm M₁ M) p ∧
      LGT.conjAlgEquiv ℂ ((siteSystem b bm Λ matter).gauge g)
        (Sum.elim (loopEndAdjoint b bm Λ pl matter) (massUnitaryAdjoint E b bm M₁ M) p) =
          Sum.elim (loopEndAdjoint b bm Λ pl matter) (massUnitaryAdjoint E b bm M₁ M) p := by
  rcases p with (p | e) | v
  · exact ⟨GaugeSystem.conj_gauge_wilsonLoop _ g _, GaugeSystem.conj_gauge_wilsonLoop _ g _⟩
  · exact ⟨GaugeSystem.conj_gauge_hopping _ g _, GaugeSystem.conj_gauge_hopping _ g _⟩
  · have key (F : ℝ → ℂ) : LGT.conjAlgEquiv ℂ ((siteSystem b bm Λ matter).gauge g)
        (matterAlg E b bm v (diagonalEnd bm fun μ ↦ F (M v μ))) =
          matterAlg E b bm v (diagonalEnd bm fun μ ↦ F (M v μ)) := by
      refine (GaugeSystem.conj_gauge_matterEmb _ g v _).trans ?_
      exact congrArg _ (conjAlgEquiv_apply_of_commute
        (commute_diagonalEnd_comp (h.mass_invariant v (g v)) F))
    exact ⟨key _, key fun r ↦ conj (massPhase M₁ r)⟩

omit [Fintype V] [Fintype E] [Fintype Pq] in
/-- The signs of the idle factors commute with the terms. -/
theorem commute_idleSign_allTerm (o : κ) (μ₀ : m) (s : E ⊕ V) (p : (Pq ⊕ E) ⊕ V) :
    Commute (idleSign b bm o μ₀ s)
        (Sum.elim (loopEnd b bm Λ pl matter) (massUnitary E b bm M₁ M) p) ∧
      Commute (idleSign b bm o μ₀ s)
        (Sum.elim (loopEndAdjoint b bm Λ pl matter) (massUnitaryAdjoint E b bm M₁ M) p) := by
  obtain ⟨h1, h2⟩ := commute_idleSign (b := b) (bm := bm) o μ₀ s
  have hl : ∀ e A, linkAlg V b bm e A ∈
      Subalgebra.centralizer ℂ {idleSign b bm o μ₀ s} := fun e A ↦
    Subalgebra.mem_centralizer_iff ℂ |>.2 (by rintro _ rfl; exact (h1 e A).eq)
  have hm : ∀ v A, matterAlg E b bm v A ∈
      Subalgebra.centralizer ℂ {idleSign b bm o μ₀ s} := fun v A ↦
    Subalgebra.mem_centralizer_iff ℂ |>.2 (by rintro _ rfl; exact (h2 v A).eq)
  have key : ∀ X ∈ Subalgebra.centralizer ℂ {idleSign b bm o μ₀ s},
      Commute (idleSign b bm o μ₀ s) X := fun X hX ↦
    (Subalgebra.mem_centralizer_iff ℂ).1 hX _ rfl
  rcases p with (p | e) | v
  · exact ⟨key _ (sum_mem fun i _ ↦ wilsonLine_mem hl _ i i),
      key _ (sum_mem fun i _ ↦ wilsonLine_mem hl _ i i)⟩
  · exact ⟨key _ (hopping_mem hl hm _), key _ (hopping_mem hl hm _)⟩
  · exact ⟨h2 v _, h2 v _⟩

variable {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'} {b₀ d : ℕ}

/-- **The bounds of the Hamiltonian** for a lattice with at most `b₀` links and vertices at a
position and at most `d + 3` terms at a site. They do not depend on the lattice. -/
def latticeBounds (N K b₀ d : ℕ) {C a₀ a₁ B : ℝ} (hC : 0 < C) (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁)
    (hB : 0 ≤ B) (Z : ℝ) : PlanarBounds :=
  { matterBounds N K (d + 3) 2 hC ha₀ ha₁ hB (M₁ := 0) le_rfl Z with b := b₀ }

omit [DecidableEq n] in
/-- **A gauge theory with matter on a placed lattice is a planar Hamiltonian.** -/
theorem IsPlacedLattice.isPlanarHamiltonian [Fintype m] (hΛ : IsPlacedLattice Λ pl pos b₀ d)
    {X X' : (Pq ⊕ E) ⊕ V → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} {z : (Pq ⊕ E) ⊕ V → ℂ}
    {N₀ N' : ℕ} (hz : ∀ p, ‖z p‖ ≤ B) (hev : ∀ k, 0 ≤ ev k) (hev0 : ev o = 0) {C Z : ℝ}
    (hC : 0 < C) (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B)
    (ha : ∀ e, a₀ ≤ a e ∧ a e ≤ a₁)
    (hX : ∀ p, IsSiteTerm (fun x : κ × m ↦ casimirHeight C (ev x.1))
      (Sum.elim (loopSites Λ pl) (fun v ↦ {.inr v}) p) (X p) (X' p) N₀ N')
    (hZ : ∀ s : Finset κ, ∑ k ∈ s, Real.exp (-(a₀ * ev k)) ≤ Z) :
    IsPlanarHamiltonian (latticeBounds N₀ (Fintype.card m) b₀ d hC ha₀ ha₁ hB Z)
      pos (fun p ↦ hermitianTerm (z p) (X p) (X' p)) (Sum.elim (loopSites Λ pl) fun v ↦ {.inr v})
      (fun x : κ × m ↦ casimirHeight C (ev x.1)) (fun s x ↦ siteCoupling a a₀ s * ev x.1 + 0)
      (o, μ₀) := by
  have hw (s : E ⊕ V) : a₀ ≤ siteCoupling a a₀ s ∧ siteCoupling a a₀ s ≤ a₁ := by
    rcases s with e | v
    exacts [ha e, ⟨le_rfl, ha₁⟩]
  exact
  { toIsLocalInteraction := isLocalInteraction_hermitianTerm hX hz hΛ.card_termSites_le
    card_pos_le := hΛ.card_pos_le
    edist_le := hΛ.edist_termSites_le
    energy_nonneg := fun s x ↦ add_nonneg (mul_nonneg (ha₀.le.trans (hw s).1) (hev _)) le_rfl
    energy_vacuum := fun s ↦ by rw [hev0, mul_zero, add_zero]
    growth_le := fun s x ↦ (mul_sq_le_of_casimirHeight hC ha₀.le (hw s).1
      (hev x.1)).trans (le_add_of_nonneg_right le_rfl)
    energy_le := fun s x ↦ by
      have h1 : ev x.1 ≤ C * (casimirHeight C (ev x.1) : ℝ) ^ 2 :=
        (casimirHeight_le_iff hC).1 le_rfl
      have h2 : (0 : ℝ) ≤ casimirHeight C (ev x.1) := Nat.cast_nonneg _
      have h3 : 0 ≤ a₁ := ha₀.le.trans ha₁
      calc siteCoupling a a₀ s * ev x.1 + 0 ≤ a₁ * (C * (casimirHeight C (ev x.1) : ℝ) ^ 2) + 0 :=
            add_le_add (mul_le_mul (hw s).2 h1 (hev _) h3) le_rfl
        _ ≤ a₁ * (C * (1 + (casimirHeight C (ev x.1) : ℝ)) ^ 2) + 0 := by
            have : (casimirHeight C (ev x.1) : ℝ) ^ 2 ≤ (1 + (casimirHeight C (ev x.1) : ℝ)) ^ 2 :=
              pow_le_pow_left₀ h2 (by linarith) 2
            gcongr
        _ = _ := by simp only [latticeBounds, matterBounds]; ring
    sum_exp_le := fun s S ↦ by
      classical
      have h1 : ∀ x ∈ S, Real.exp (-(1 * (siteCoupling a a₀ s * ev x.1 + 0))) ≤
          Real.exp (-(a₀ * ev x.1)) := fun x _ ↦ Real.exp_le_exp.2 (neg_le_neg (by
        rw [one_mul, add_zero]
        exact mul_le_mul_of_nonneg_right (hw s).1 (hev _)))
      refine (Finset.sum_le_sum h1).trans ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg (t := S.image Prod.fst ×ˢ Finset.univ)
        (fun x hx ↦ Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hx, Finset.mem_univ _⟩)
          fun _ _ _ ↦ (Real.exp_pos _).le).trans ?_
      rw [Finset.sum_product]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hZ _) (Nat.cast_nonneg _) }

omit [Fintype Pq] in
/-- The idle factors of the vertices in a physical state. -/
theorem fst_eq_of_mem_physicalSubspace {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ψ ∈ physicalSubspace b bm Λ matter o μ₀) {k : E ⊕ V → κ × m}
    (hk : ψ k ≠ 0) (v : V) : (k (.inr v)).1 = o := by
  by_contra h0
  refine hk (hψ.2 k (.inr v) ?_)
  simp only [idleValue, Sum.elim_inr, ite_eq_right h0]
  norm_num

/-- **The ground state for the Hamiltonian with idle factors.** The mass is a part of the bounded
terms, and the idle factors have an energy that vanishes on the physical states. -/
theorem IsBoundedLatticeMatter.isGappedGroundStateOn
    (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁)
    (hev0 : ev o = 0) {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ Δ : ℝ}
    (hΩ : IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀)
      (latticeEnergy ev a M) (∑ p, latticeTerm b bm Λ pl matter β t p) Ω E₀ Δ) :
    IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀)
      (fun k ↦ ∑ s, (siteCoupling a a₀ s * ev (k s).1 + 0))
        (∑ p, allTerm b bm Λ pl matter β t M M₁ p) Ω E₀ Δ := by
  rw [sum_allTerm]
  refine hΩ.of_diagonal (g := fun k ↦ ∑ v, M v (k (.inr v)).2) (fun ψ k ↦ ?_) fun ψ hψ k hk ↦ ?_
  · rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ ↦ hermitianTerm_massUnitary_apply h.mass_le v ψ k
  · rw [Fintype.sum_sum_type, latticeEnergy]
    have h1 : ∑ v, (siteCoupling a a₀ (.inr v) * ev (k (.inr v)).1 + 0) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by
        rw [fst_eq_of_mem_physicalSubspace hψ hk v, hev0, mul_zero, add_zero]
    rw [h1]
    simp [siteCoupling]

end Planar

/-! ### The theorems for a compact matrix group -/

section Theorems

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- **A gap on the physical states is a gap on the invariant functions of a planar Hamiltonian**,
for a lattice that is placed in the plane. The bounds `𝔅` and the height `m₀` depend on the bounds
of the couplings, on `ε`, and on the numbers `b₀` and `d` of the placement, not on the lattice, the
region or the positions. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_planar_of_placed [Finite m]
    [DecidableEq κ] [DecidableEq m]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) (b₀ d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a₀ a₁ B M₁ : ℝ}, 0 < a₀ → a₀ ≤ a₁ → 0 ≤ B → ∀ ε : ℝ,
      ∃ (𝔅 : PlanarBounds) (m₀ : ℕ), 𝔅.R = 2 ∧ ∀ {V E Pq : Type*} [DecidableEq V] [DecidableEq E]
      [Fintype V] [Fintype E] [Fintype Pq] [Nonempty V] {Λ : Lattice V E}
      {pl : Pq → Σ x : V, Λ.Path x x} {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ}
      {t : E → ℂ} {M : V → m → ℝ} {Ω : ConfigL2 (E ⊕ V) (κ × m)}
      {E₀ Δ : ℝ}, IsPlacedLattice Λ pl pos b₀ d →
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ →
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀)
        (latticeEnergy ev a M) (∑ p, latticeTerm b bm Λ pl matter β t p) Ω E₀ Δ →
      (∀ e : E, ‖cut {k : E ⊕ V → κ × m | ε < ev (k (.inl e)).1} Ω‖ ^ 2 ≤ 1 / 4) →
      IsPlanarHamiltonian 𝔅 pos (allTerm b bm Λ pl matter β t M M₁)
          (Sum.elim (loopSites Λ pl) fun v ↦ {.inr v}) (fun x : κ × m ↦ casimirHeight C (ev x.1))
          (fun s x ↦ siteCoupling a a₀ s * ev x.1 + 0) (o, μ₀) ∧
        (∀ p, HasSiteProducts (Sum.elim (loopSites Λ pl) (fun v ↦ {.inr v}) p)
          (allTerm b bm Λ pl matter β t M M₁ p) (max B M₁)
          (2 * max (loopProducts (Fintype.card n)) 1)) ∧
        IsPlanarSymmetry 𝔅 pos (allTerm b bm Λ pl matter β t M M₁)
          (fun x : κ × m ↦ casimirHeight C (ev x.1))
          (fun s x ↦ siteCoupling a a₀ s * ev x.1 + 0)
          (factorMatrices (b.tensorProduct bm) (symmetryFamily b bm Λ matter o μ₀))
          (symmetrySites Λ) ∧
        IsGappedGroundStateOn (invariantSubspace (fun x : κ × m ↦ casimirHeight C (ev x.1))
            (factorMatrices (b.tensorProduct bm)
              (symmetryFamily b bm Λ matter o μ₀)))
          (fun k ↦ ∑ s, (siteCoupling a a₀ s * ev (k s).1 + 0))
          (∑ p, allTerm b bm Λ pl matter β t M M₁ p) Ω E₀ Δ ∧
        ∀ s, ‖cut {k : E ⊕ V → κ × m | m₀ < casimirHeight C (ev (k s).1)} Ω‖ ^ 2 ≤
          1 / 4 := by
  classical
  have _ := Fintype.ofFinite m
  have hev (k : κ) : 0 ≤ ev k :=
    casimir_eigenvalue_nonneg hD hU μ hTh hb.haarInner_eq hb.casimir_eq k
  obtain ⟨C₁, hC₁, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₁ hb.casimir_eq hCD
  refine ⟨C₁, hC₁, fun {a₀ a₁ B M₁} ha₀ ha₁ hB ε ↦ ?_⟩
  obtain ⟨Z, hZ⟩ := exists_sum_exp_casimir_le μ hD hU hT ha₀
  have hZ' := hZ hb.haarInner_eq hb.casimir_eq
  have hB' : 0 ≤ max B M₁ := hB.trans (le_max_left _ _)
  refine ⟨latticeBounds (max (Fintype.card n) 1) (Fintype.card m) b₀ d hC₁ ha₀ ha₁ hB' Z,
    casimirHeight C₁ ε, rfl, ?_⟩
  intro V E Pq _ _ _ _ _ _ Λ pl Λ' pos matter a β t M Ω E₀ Δ hΛ h hΩ hε
  have _ : Nonempty m := ⟨μ₀⟩
  have hX := h.isSiteTerm_allTerm (b := b) (pl := pl) hΛ.toIsSquareLattice hf
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hP := hΛ.isPlanarHamiltonian (μ₀ := μ₀) (a := a) (N₀ := max (Fintype.card n) 1)
    h.norm_coupling_le hev hb.ev_vacuum hC₁ ha₀ ha₁ hB' (fun e ↦ ⟨h.le_electric e, h.electric_le e⟩)
    hX hZ'
  have hfam : IsUnitaryProductFamily (b.tensorProduct bm)
      (latticeBounds (max (Fintype.card n) 1) (Fintype.card m) b₀ d hC₁ ha₀ ha₁ hB' Z) pos
      (allTerm b bm Λ pl matter β t M M₁) (fun x : κ × m ↦ casimirHeight C₁ (ev x.1))
      (fun s x ↦ siteCoupling a a₀ s * ev x.1 + 0) (symmetryFamily b bm Λ matter o μ₀)
      (symmetrySites Λ) := by
    refine MatterSites.isUnitaryProductFamily hl hr h.unitary hT hb.casimir_eq
      (fun x y hxy ↦ by simp only [hxy]) (fun s x y hxy ↦ by simp only [hxy]) o μ₀ (fun g p ↦ ?_)
      (fun s p ↦ ?_) hΛ.edist_symmetrySites_le
      fun s ↦ (card_symmetrySites_le s).trans (Nat.le_add_left 3 d)
    · obtain ⟨h1, h2⟩ := h.conj_gauge_allTerm (b := b) (pl := pl) g p
      exact commute_gaugeL2_hermitianTerm hl hr h.unitary (hX p) _ g h1 h2
    · obtain ⟨h6, h7⟩ := isAdjoint_idleSign (b := b) (bm := bm) o μ₀ s
      obtain ⟨h1, h2⟩ := commute_idleSign_allTerm (b := b) (bm := bm) (pl := pl) (matter := matter)
        (M := M) (M₁ := M₁) o μ₀ s p
      exact commute_extendL2_hermitianTerm (hX p)
        (isL2Bounded_of_mem_isometrySubmonoid (h6.mem_isometrySubmonoid h7)) h1 h2 _
  have hK : invariantSubspace (fun x : κ × m ↦ casimirHeight C₁ (ev x.1))
      (factorMatrices (b.tensorProduct bm) (symmetryFamily b bm Λ matter o μ₀)) =
        physicalSubspace b bm Λ matter o μ₀ :=
    SetLike.ext fun ψ ↦ (hfam.mem_invariantSubspace_iff hP).trans
      (mem_physicalSubspace_iff hl hr h.unitary o μ₀).symm
  have hΩ' := h.isGappedGroundStateOn hb.ev_vacuum hΩ
  rw [← hK] at hΩ'
  refine ⟨hP, fun p ↦ ?_, hfam.isPlanarSymmetry hP, hΩ', fun s ↦ ?_⟩
  · exact ((hX p).hasSiteProducts _).mono subset_rfl (h.norm_coupling_le p) le_rfl
  · have hmon : ∀ {x : ℝ}, casimirHeight C₁ ε < casimirHeight C₁ x → ε < x := fun {x} hx ↦ by
      by_contra h0
      refine hx.not_ge (Nat.ceil_mono (Real.sqrt_le_sqrt ?_))
      exact div_le_div_of_nonneg_right (not_lt.1 h0) hC₁.le
    rcases s with e | v
    · exact (pow_le_pow_left₀ (norm_nonneg _)
        (norm_cut_le_of_subset (fun k hk ↦ hmon hk) Ω) 2).trans (hε e)
    · have h1 : cut {k : E ⊕ V → κ × m |
          casimirHeight C₁ ε < casimirHeight C₁ (ev (k (.inr v)).1)} Ω = 0 := by
        refine lp.ext (funext fun k ↦ ?_)
        by_cases hk : casimirHeight C₁ ε < casimirHeight C₁ (ev (k (.inr v)).1)
        · rw [cut_apply_of_mem hk]
          by_contra h0
          rw [fst_eq_of_mem_physicalSubspace hΩ.mem h0 v, hb.ev_vacuum] at hk
          simp [casimirHeight] at hk
        · rw [cut_apply_of_notMem hk]
          rfl
      rw [h1]
      norm_num

/-- **The area law on a lattice that is placed in the plane**, from a gap on the physical states and
`P(ev(k_e) > ε) ≤ 1/4` for every link. For every set `A` of positions the entropy of the links and
the vertices with positions in `A` is at most `C |∂A|`, and `C` does not depend on the lattice, the
region or the positions. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_configEntropy_le_of_placed [Finite m]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) (b₀ d : ℕ)
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V E Pq : Type} [DecidableEq V] [DecidableEq E]
      [Fintype V] [Fintype E] [Fintype Pq] [Nonempty V] {Λ : Lattice V E}
      {pl : Pq → Σ x : V, Λ.Path x x} {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ}
      {t : E → ℂ} {M : V → m → ℝ} {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ},
      (planeDomainGraph Λ').Preconnected → IsPlacedLattice Λ pl pos b₀ d →
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ →
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀)
        (latticeEnergy ev a M) (∑ p, latticeTerm b bm Λ pl matter β t p) Ω E₀ Δ →
      (∀ e : E, ‖cut {k : E ⊕ V → κ × m | ε < ev (k (.inl e)).1} Ω‖ ^ 2 ≤ 1 / 4) →
      ∀ A : Finset ↥Λ', configEntropy Ω (sitesOver pos A) ≤
        ENNReal.ofReal (C * (edgeBoundary (planeDomainGraph Λ') A).card) := by
  classical
  obtain ⟨C₁, -, H₁⟩ := hb.exists_planar_of_placed hT hTh bm μ₀ b₀ d
  obtain ⟨𝔅, m₀, -, H₁⟩ := H₁ (M₁ := M₁) ha₀ ha₁ hB ε
  obtain ⟨C, hC, H⟩ := exists_configEntropy_le_of_height_le 𝔅 (max B M₁)
    (2 * max (loopProducts (Fintype.card n)) 1) hΔ m₀
  refine ⟨C, hC, ?_⟩
  intro V E Pq _ _ _ _ _ _ Λ pl Λ' pos matter a β t M Ω E₀ hconn hΛ h hΩ hε A
  obtain ⟨hP, hprod, hU, hΩ', h0⟩ := H₁ hΛ h hΩ hε
  exact H hconn hP hprod hU hΩ' h0 A

variable [Fintype V] [Fintype E] [Fintype Pq]
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
  {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ} {M : V → m → ℝ}
  {a₀ a₁ B M₁ : ℝ} {μ₀ : m} {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ Δ : ℝ}

/-- **The mean electric energy of a link** in a gauge theory of a compact matrix group with matter,
with a symmetry of the lattice, the couplings and the matter for every vertex, and with a gap on the
gauge-invariant states: at most `2 (M₁ + 2 N B c₀) / a₀`, if there are at most `c₀` plaquettes and
links for every vertex. The matter has a gauge-invariant vector `χ_v ≠ 0` at every vertex. See
`LGT.YangMills.MatterLattice.IsBoundedLatticeMatter.mean_electric_energy_le`. -/
theorem _root_.LGT.YangMills.IsLinkBasis.mean_electric_energy_le [Finite m]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian)
    (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁) (hΛ : IsSquareLattice Λ pl)
    (ha₀ : 0 < a₀) (hB : 0 ≤ B) (hΔ : 0 < Δ)
    {χ : V → Mm} (hχ0 : ∀ v, χ v ≠ 0) (hχ : ∀ v g, ((matter v).charge g).val (χ v) = χ v)
    {σV : V → Equiv.Perm V} {σE : V → Equiv.Perm E} {σP : V → Equiv.Perm Pq}
    (hσ : ∀ w, IsLatticeSymmetry Λ pl (σV w) (σE w) (σP w))
    (hm : ∀ w v, matter (σV w v) = matter v) (ha : ∀ w e, a (σE w e) = a e)
    (hβ : ∀ w p, β (σP w p) = β p) (ht : ∀ w e, t (σE w e) = t e)
    (hMσ : ∀ w v, M (σV w v) = M v) {c₀ : ℝ}
    (hc : (Fintype.card (Pq ⊕ E) : ℝ) ≤ c₀ * Fintype.card V)
    (hΩ : IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
      (∑ p, latticeTerm b bm Λ pl matter β t p) Ω E₀ Δ)
    (e : E) (he : Function.Injective fun w ↦ σE w e) :
    (Summable fun k ↦ ev (k (.inl e)).1 * ‖Ω k‖ ^ 2) ∧
      ∑' k, ev (k (.inl e)).1 * ‖Ω k‖ ^ 2 ≤ 2 * (M₁ + 2 * Fintype.card n * B * c₀) / a₀ := by
  have hev (k : κ) : 0 ≤ ev k :=
    casimir_eigenvalue_nonneg hD hU μ hTh hb.haarInner_eq hb.casimir_eq k
  obtain ⟨C₁, hC₁, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₁ hb.casimir_eq hCD
  exact h.mean_electric_energy_le hΛ (fun g ↦ (hb.isAdjoint_translations g).1)
    (fun g ↦ (hb.isAdjoint_translations g).2) hT hb.casimir_eq hf hb.vacuum hb.ev_vacuum hev
    hb.finite ha₀ hB hΔ hχ0 hχ hσ hm ha hβ ht hMσ hc hΩ e he

omit [DecidableEq V] [DecidableEq E] [DecidableEq ι] [μ.IsOpenPosMeasure] [Fintype V]
  [Fintype E] in
/-- **The electric energy of a link is at most `ε = 4 (δ + 1)` with probability at least `3/4`**, if
its mean is at most `δ`. -/
theorem _root_.LGT.YangMills.IsLinkBasis.norm_cut_electric_sq_le
    (hb : IsLinkBasis μ hD hU T b ev o c) (hTh : ∀ c, (T c).val.IsHermitian) {δ : ℝ} {e : E}
    (hsum : Summable fun k ↦ ev (k (.inl e)).1 * ‖Ω k‖ ^ 2)
    (hmean : ∑' k, ev (k (.inl e)).1 * ‖Ω k‖ ^ 2 ≤ δ) :
    ‖cut {k : E ⊕ V → κ × m | 4 * (δ + 1) < ev (k (.inl e)).1} Ω‖ ^ 2 ≤ 1 / 4 := by
  have hev (k : κ) : 0 ≤ ev k :=
    casimir_eigenvalue_nonneg hD hU μ hTh hb.haarInner_eq hb.casimir_eq k
  have hδ : 0 ≤ δ := (tsum_nonneg fun k ↦ mul_nonneg (hev _) (sq_nonneg _)).trans hmean
  have h1 := norm_cut_sq_le_of_mean_energy (Ω := Ω) (w := fun x : κ × m ↦ ev x.1) (ε := δ + 1)
    (by linarith) (fun x ↦ hev _) (.inl e) hsum (hmean.trans (by linarith))
    (B := {x | 4 * (δ + 1) < ev x.1}) fun x hx ↦ le_of_lt hx
  exact h1

end Theorems

end MatterLattice

end YangMills

end LGT

end
