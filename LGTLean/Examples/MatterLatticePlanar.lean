/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupMatter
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
  the invariant functions. The plaquettes and the hopping terms may be any gauge-invariant close
  terms (`LGT.YangMills.MatterSites.IsGaugeCloseTerms`), so that the theorem can be used for
  fermions as well (`LGTLean/Examples/FermionLatticePlanar.lean`).
* `LGT.YangMills.IsLinkBasis.exists_configEntropy_le_closeTerms_of_placed` — the area law for all
  such terms.
* `LGT.YangMills.IsLinkBasis.exists_configEntropy_le_of_placed` — **the area law**, from the gap on
  the gauge-invariant states and the bound `P(ev(k_e) > ε) ≤ 1/4` of the electric energies.
* `LGT.YangMills.IsLinkBasis.mean_electric_energy_le` — the bound of the mean electric energy of
  `LGTLean/Models/YangMills/MatterLatticeMeanEnergy.lean` for the basis of a link of a compact
  matrix group, and with it `P(ev(k_e) > ε) ≤ 1/4`
  (`LGT.YangMills.IsLinkBasis.norm_cut_electric_sq_le`).

The square with open boundary conditions of
`LGTLean/Examples/CompactGroupMatterPhysicalGap.lean` is the case in which the position of a vertex
is the vertex itself, and the torus of `LGTLean/Examples/TorusMatterAreaLaw.lean` is folded.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
open scoped InnerProductSpace lp TensorProduct ComplexConjugate

noncomputable section

namespace LGT

namespace YangMills

/-! ### Phases with a given real part -/

namespace MatterSites

open RepFunctions CompactQED

/-- The phase `e^{iθ}` with `M₁ cos θ = r`. -/
def massPhase (M₁ r : ℝ) : ℂ := Complex.exp (Real.arccos (r / M₁) * Complex.I)

theorem massPhase_mul_conj (M₁ r : ℝ) : conj (massPhase M₁ r) * massPhase M₁ r = 1 := by
  rw [Complex.conj_mul', massPhase, Complex.norm_exp_ofReal_mul_I]
  norm_num

theorem mul_massPhase_add {M₁ r : ℝ} (h : |r| ≤ M₁) :
    ((M₁ / 2 : ℝ) : ℂ) * massPhase M₁ r + star ((M₁ / 2 : ℝ) : ℂ) * conj (massPhase M₁ r) = r := by
  have h0 : 0 ≤ M₁ := (abs_nonneg r).trans h
  have h1 : M₁ * Real.cos (Real.arccos (r / M₁)) = r := by
    rcases h0.eq_or_lt with rfl | h0
    · simpa using (abs_nonpos_iff.1 h).symm
    · obtain ⟨h2, h3⟩ := abs_le.1 h
      rw [Real.cos_arccos (by rw [le_div_iff₀ h0]; linarith) (by rw [div_le_iff₀ h0]; linarith)]
      field_simp
  rw [Complex.star_def, Complex.conj_ofReal, ← mul_add, Complex.add_conj, massPhase,
    Complex.exp_ofReal_mul_I_re, ← Complex.ofReal_mul, Complex.ofReal_inj]
  linarith

variable {m Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {bm : Module.Basis m ℂ Mm}

theorem hasDefect_massPhase {F : m → ℂ} (hF : ∀ μ, conj (F μ) * F μ = 1) :
    HasDefect bm (diagonalEnd bm F) (diagonalEnd bm fun μ ↦ conj (F μ)) := by
  classical
  refine hasDefect_of_mul_eq_one (isAdjoint_iff.2 fun k l ↦ ?_) ?_
  · rw [diagonalEnd_basis, diagonalEnd_basis, map_smul, map_smul, bm.repr_self, bm.repr_self,
      Finsupp.smul_apply, Finsupp.smul_apply]
    by_cases h : k = l
    · subst h
      simp
    · simp [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne (Ne.symm h)]
  · rw [diagonalEnd_mul_diagonalEnd]
    exact bm.ext fun μ ↦ by rw [diagonalEnd_basis, hF, one_smul]; rfl

/-- An operator that commutes with a diagonal operator commutes with its functions. -/
theorem commute_diagonalEnd_comp {N X : Type*} [AddCommGroup N] [Module ℂ N]
    {c : Module.Basis X ℂ N} {A : Module.End ℂ N} {r : X → ℝ}
    (h : Commute A (diagonalEnd c fun x ↦ (r x : ℂ))) (F : ℝ → ℂ) :
    Commute A (diagonalEnd c fun x ↦ F (r x)) := by
  refine c.ext fun x ↦ c.repr.injective (Finsupp.ext fun y ↦ ?_)
  rw [mul_apply_eq_comp, diagonalEnd_basis, map_smul, map_smul, Finsupp.smul_apply,
    repr_diagonalEnd_mul, smul_eq_mul]
  have h1 := congrArg (fun K : Module.End ℂ N ↦ c.repr (K (c x)) y) h.eq
  simp only [mul_apply_eq_comp, diagonalEnd_basis, map_smul, Finsupp.smul_apply,
    repr_diagonalEnd, smul_eq_mul] at h1
  by_cases h0 : c.repr (A (c x)) y = 0
  · rw [h0, mul_zero, mul_zero]
  · have h2 : r x = r y := by exact_mod_cast mul_right_cancel₀ h0 h1
    rw [h2]

end MatterSites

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

/-- **Links and vertices of a lattice with positions in the region `Λ'` of the plane**: at most `b₀`
links and vertices have the same position, a link is at the position of the vertex where it begins,
and the position of the other end is at most one step away. Different vertices may have the same
position. -/
structure IsPlacement (Λ : Lattice V E) [Fintype V] [Fintype E] {Λ' : Finset (ℤ × ℤ)}
    (pos : E ⊕ V → ↥Λ') (b₀ : ℕ) : Prop where
  /-- The number of links and vertices at a position. -/
  card_pos_le : ∀ v, (Finset.univ.filter fun s ↦ pos s = v).card ≤ b₀
  /-- The position of a link. -/
  pos_link : ∀ e, pos (.inl e) = pos (.inr (Λ.src e))
  /-- The second vertex of a link. -/
  edist_dst_le : ∀ e, (planeDomainGraph Λ').edist (pos (.inr (Λ.dst e))) (pos (.inl e)) ≤ 1

/-- **A lattice with plaquettes that is placed in the region `Λ'` of the plane**
(`LGT.YangMills.MatterLattice.IsPlacement`): a link belongs to at most `d` plaquettes, at most `d`
links end at a vertex, and the links of a plaquette are within distance one of a common position. -/
structure IsPlacedLattice (Λ : Lattice V E) (pl : Pq → Σ x : V, Λ.Path x x) [Fintype V]
    [Fintype E] [Fintype Pq] {Λ' : Finset (ℤ × ℤ)} (pos : E ⊕ V → ↥Λ') (b₀ d : ℕ) : Prop
    extends IsSquareLattice Λ pl, IsPlacement Λ pos b₀ where
  /-- The number of plaquettes at a link. -/
  card_loop_le : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (pl p).2.links).card ≤ d
  /-- The number of links at a vertex. -/
  card_link_le : ∀ v, (Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).card ≤ d
  /-- The links of a plaquette. -/
  exists_edist_le : ∀ p, ∃ w, ∀ e ∈ (pl p).2.links, (planeDomainGraph Λ').edist w (pos (.inl e)) ≤ 1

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

omit [DecidableEq V] [DecidableEq E] [Fintype Pq] in
/-- The first vertex of a link. -/
theorem IsPlacement.edist_src_le (h : IsPlacement Λ pos b₀) (e : E) :
    (planeDomainGraph Λ').edist (pos (.inr (Λ.src e))) (pos (.inl e)) ≤ 1 := by
  rw [h.pos_link, SimpleGraph.edist_self]
  exact zero_le_one

omit [Fintype Pq] in
theorem IsPlacement.edist_symmetrySites_le (h : IsPlacement Λ pos b₀) (w : V ⊕ (E ⊕ V)) :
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

omit [Fintype Pq] in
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

include h in
/-- The sites of the plaquettes and of the hopping terms are within distance two. -/
theorem IsPlacedLattice.edist_loopSites_le (p : Pq ⊕ E) :
    ∀ s ∈ fermionSites pl p, ∀ s' ∈ fermionSites pl p,
      (planeDomainGraph Λ').edist (pos s) (pos s') ≤ (2 : ℕ) := by
  rcases p with p | e
  · obtain ⟨w, hw⟩ := h.exists_edist_le p
    refine edist_le_two (w := w) fun s hs ↦ ?_
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hs
    exact hw e he
  · refine edist_le_two (w := pos (.inl e)) fun s hs ↦ ?_
    have h1 : s ∈ hopSites Λ e := hs
    simp only [hopSites, Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with rfl | rfl | rfl
    · rw [SimpleGraph.edist_comm]; exact h.toIsPlacement.edist_src_le e
    · exact (SimpleGraph.edist_self).trans_le zero_le_one
    · rw [SimpleGraph.edist_comm]; exact h.edist_dst_le e

include h in
/-- The number of plaquettes and hopping terms at a site. -/
theorem IsPlacedLattice.card_filter_loopSites_le (s : E ⊕ V) :
    (Finset.univ.filter fun p : Pq ⊕ E ↦ s ∈ fermionSites pl p).card ≤ d + 1 := by
  classical
  rcases s with e | x
  · refine (Finset.card_le_card (t := (Finset.univ.filter fun p : Pq ↦
      e ∈ (pl p).2.links).disjSum {e}) fun p hp ↦ ?_).trans ?_
    · have h1 := (Finset.mem_filter.1 hp).2
      rcases p with p | e'
      · refine Finset.inl_mem_disjSum.2 (Finset.mem_filter.2 ⟨Finset.mem_univ p, ?_⟩)
        obtain ⟨e', he', h⟩ := Finset.mem_map.1 h1
        exact Sum.inl_injective h ▸ he'
      · refine Finset.inr_mem_disjSum.2 (Finset.mem_singleton.2 ?_)
        have h2 : Sum.inl e ∈ hopSites Λ e' := h1
        simp only [hopSites, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
          or_false, Sum.inl.injEq] at h2
        exact h2.symm
    · rw [Finset.card_disjSum, Finset.card_singleton]
      exact Nat.add_le_add_right (h.card_loop_le e) 1
  · refine (Finset.card_le_card (t := (Finset.univ.filter fun e : E ↦
      Λ.src e = x ∨ Λ.dst e = x).map Function.Embedding.inr) fun p hp ↦ ?_).trans ?_
    · have h1 := (Finset.mem_filter.1 hp).2
      rcases p with p | e
      · obtain ⟨e', -, h⟩ := Finset.mem_map.1 h1
        exact absurd h Sum.inl_ne_inr
      · refine Finset.mem_map.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ e, ?_⟩, rfl⟩
        have h2 : Sum.inr x ∈ hopSites Λ e := h1
        simp only [hopSites, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
          Sum.inr.injEq] at h2
        exact h2.imp Eq.symm Eq.symm
    · rw [Finset.card_map]
      exact (h.card_link_le x).trans d.le_succ

end Geometry

/-! ### The planar Hamiltonian -/

section Planar

variable [Fintype V] [Fintype E] [Fintype Pq] {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
  {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ} {M : V → m → ℝ}
  {a₀ a₁ B M₁ : ℝ} {ev : κ → ℝ} {o : κ} {μ₀ : m}

/-- **The plaquettes and the hopping terms are gauge-invariant close terms.** -/
theorem IsPlacedLattice.isGaugeCloseTerms {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'} {b₀ d : ℕ}
    (hΛ : IsPlacedLattice Λ pl pos b₀ d) (hM : ∀ v, IsUnitaryMatter bm (matter v)) {f : κ → ℕ}
    (hf : IsUnitaryLink b f (linkU D) (linkUrev D)) (o : κ) (μ₀ : m) :
    IsGaugeCloseTerms b bm Λ matter o μ₀ pos f (fermionSites pl) (loopEnd b bm Λ pl matter)
      (loopEndAdjoint b bm Λ pl matter) (Fintype.card n) (loopProducts (Fintype.card n)) 4 (d + 1)
        2 where
  isSiteTerm := isSiteTerm_loopEnd hΛ.toIsSquareLattice hf hM
  card_le := card_loopSites_le hΛ.toIsSquareLattice
  degree_le := hΛ.card_filter_loopSites_le
  edist_le := hΛ.edist_loopSites_le
  gauge := conj_gauge_loopEnd
  idle := commute_idleSign_loopEnd o μ₀

variable {S : Pq ⊕ E → Finset (E ⊕ V)}
  {X X' : Pq ⊕ E → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} {N N' k d R : ℕ}
  {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'}

/-- Close terms remain close if the masses are added. -/
theorem _root_.LGT.YangMills.MatterSites.IsCloseTerms.add_mass (M₁ : ℝ) (M : V → m → ℝ) {f : κ → ℕ}
    (hX : IsCloseTerms pos f S X X' N N' k d R) :
    IsCloseTerms pos f (Sum.elim S fun v ↦ {.inr v}) (Sum.elim X (massUnitary E b bm M₁ M))
      (Sum.elim X' (massUnitaryAdjoint E b bm M₁ M)) (max N 1) (max N' 1) (max k 1) (d + 1) R where
  isSiteTerm := by
    rintro (p | v)
    · exact (hX.isSiteTerm p).mono (by exact_mod_cast le_max_left _ _) (le_max_left _ _)
    · exact (isSiteTerm_massUnitary f M₁ M v).mono (by exact_mod_cast le_max_right _ _)
        (le_max_right _ _)
  card_le := by
    rintro (p | v)
    · exact (hX.card_le p).trans (le_max_left _ _)
    · exact (Finset.card_singleton _).trans_le (le_max_right _ _)
  degree_le s := by
    classical
    have h1 : (Finset.univ.filter fun v : V ↦ s ∈ ({.inr v} : Finset _)).card ≤ 1 := by
      refine Finset.card_le_one.2 fun v hv v' hv' ↦ ?_
      have h2 := Finset.mem_singleton.1 (Finset.mem_filter.1 hv).2
      have h3 := Finset.mem_singleton.1 (Finset.mem_filter.1 hv').2
      exact Sum.inr_injective (h2.symm.trans h3)
    refine (Finset.card_le_card (t := (Finset.univ.filter fun p ↦ s ∈ S p).disjSum
      (Finset.univ.filter fun v : V ↦ s ∈ ({.inr v} : Finset _))) ?_).trans ?_
    · rintro (p | v) hp
      · exact Finset.inl_mem_disjSum.2 (Finset.mem_filter.2
          ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩)
      · exact Finset.inr_mem_disjSum.2 (Finset.mem_filter.2
          ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩)
    · rw [Finset.card_disjSum]
      exact add_le_add (hX.degree_le s) h1
  edist_le := by
    rintro (p | v)
    · exact hX.edist_le p
    · intro s hs s' hs'
      rw [Finset.mem_singleton.1 hs, Finset.mem_singleton.1 hs', SimpleGraph.edist_self]
      exact zero_le

variable (b bm β t M M₁ X X') in
/-- All bounded terms: the terms `β_p X_p + h.c.`, `t_e X_e + h.c.` and the masses. -/
def allTerm (p : (Pq ⊕ E) ⊕ V) :
    ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  hermitianTerm (Sum.elim (Sum.elim β t) (fun _ ↦ ((M₁ / 2 : ℝ) : ℂ)) p)
    (Sum.elim X (massUnitary E b bm M₁ M) p) (Sum.elim X' (massUnitaryAdjoint E b bm M₁ M) p)

theorem sum_allTerm : ∑ p, allTerm b bm β t M M₁ X X' p =
    ∑ p, couplingTerm X X' β t p + ∑ v, hermitianTerm ((M₁ / 2 : ℝ) : ℂ)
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
/-- The masses commute with the gauge transformations. -/
theorem IsBoundedLatticeMatter.conj_gauge_massUnitary
    (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁) (g : V → G) (v : V) :
    LGT.conjAlgEquiv ℂ ((siteSystem b bm Λ matter).gauge g) (massUnitary E b bm M₁ M v) =
        massUnitary E b bm M₁ M v ∧
      LGT.conjAlgEquiv ℂ ((siteSystem b bm Λ matter).gauge g) (massUnitaryAdjoint E b bm M₁ M v) =
        massUnitaryAdjoint E b bm M₁ M v := by
  have key (F : ℝ → ℂ) : LGT.conjAlgEquiv ℂ ((siteSystem b bm Λ matter).gauge g)
      (matterAlg E b bm v (diagonalEnd bm fun μ ↦ F (M v μ))) =
        matterAlg E b bm v (diagonalEnd bm fun μ ↦ F (M v μ)) := by
    refine (GaugeSystem.conj_gauge_matterEmb _ g v _).trans ?_
    exact congrArg _ (conjAlgEquiv_apply_of_commute
      (commute_diagonalEnd_comp (h.mass_invariant v (g v)) F))
  exact ⟨key _, key fun r ↦ conj (massPhase M₁ r)⟩

/-- **The gauge transformations and the signs of the idle factors** are a family of symmetries of
the Hamiltonian with gauge-invariant close terms, for links and vertices with positions in the
plane, and for energies that the translations of a link preserve. -/
theorem IsBoundedLatticeMatter.isUnitaryProductFamily_of_translate
    (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hev : ∀ g g' k l, b.repr ((leftHom D g * rightHom D g') (b l)) k ≠ 0 → ev k = ev l)
    {f : κ → ℕ} {b₀ : ℕ}
    (hΛ : IsPlacement Λ pos b₀)
    (hX : IsGaugeCloseTerms b bm Λ matter o μ₀ pos f S X X' N N' k d R)
    (hfev : ∀ x y, ev x = ev y → f x = f y) {𝔅 : PlanarBounds} (hR : 2 ≤ 𝔅.R) (hn : 3 ≤ 𝔅.n) :
    IsUnitaryProductFamily (b.tensorProduct bm) 𝔅 pos (allTerm b bm β t M M₁ X X')
      (fun x : κ × m ↦ f x.1) (fun s x ↦ electricWeight a a₀ s * ev x.1 + 0)
      (symmetryFamily b bm Λ matter o μ₀) (symmetrySites Λ) := by
  have hX₁ := hX.toIsCloseTerms.add_mass (b := b) (bm := bm) M₁ M
  refine MatterSites.isUnitaryProductFamily_of_translate hl hr h.unitary hev (fun x y ↦ hfev _ _)
    (fun s x y hxy ↦ by simp only [hxy]) o μ₀ (fun g p ↦ ?_) (fun s p ↦ ?_)
    (fun w s hs s' hs' ↦ (hΛ.edist_symmetrySites_le w s hs s' hs').trans (by exact_mod_cast hR))
    fun s ↦ (card_symmetrySites_le s).trans hn
  · refine commute_gaugeL2_hermitianTerm hl hr h.unitary (hX₁.isSiteTerm p) _ g ?_ ?_
    · rcases p with p | v
      exacts [(hX.gauge g p).1, (h.conj_gauge_massUnitary g v).1]
    · rcases p with p | v
      exacts [(hX.gauge g p).2, (h.conj_gauge_massUnitary g v).2]
  · obtain ⟨h6, h7⟩ := isAdjoint_idleSign (b := b) (bm := bm) o μ₀ s
    refine commute_extendL2_hermitianTerm (hX₁.isSiteTerm p)
      (isL2Bounded_of_mem_isometrySubmonoid (h6.mem_isometrySubmonoid h7)) ?_ ?_ _
    · rcases p with p | v
      exacts [(hX.idle s p).1, (commute_idleSign o μ₀ s).2 v _]
    · rcases p with p | v
      exacts [(hX.idle s p).2, (commute_idleSign o μ₀ s).2 v _]

/-- **The gauge transformations and the signs of the idle factors** are a family of symmetries of
the Hamiltonian with gauge-invariant close terms, for links and vertices with positions in the
plane. -/
theorem IsBoundedLatticeMatter.isUnitaryProductFamily
    (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra D} (hT : IsColourBasis T)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) {f : κ → ℕ} {b₀ : ℕ}
    (hΛ : IsPlacement Λ pos b₀)
    (hX : IsGaugeCloseTerms b bm Λ matter o μ₀ pos f S X X' N N' k d R)
    (hfev : ∀ x y, ev x = ev y → f x = f y) {𝔅 : PlanarBounds} (hR : 2 ≤ 𝔅.R) (hn : 3 ≤ 𝔅.n) :
    IsUnitaryProductFamily (b.tensorProduct bm) 𝔅 pos (allTerm b bm β t M M₁ X X')
      (fun x : κ × m ↦ f x.1) (fun s x ↦ electricWeight a a₀ s * ev x.1 + 0)
      (symmetryFamily b bm Λ matter o μ₀) (symmetrySites Λ) :=
  h.isUnitaryProductFamily_of_translate hl hr (eq_of_translate_ne_zero hT hev) hΛ hX hfev hR hn

omit [Fintype Pq] in
/-- The idle factors of the vertices in a physical state. -/
theorem fst_eq_of_mem_physicalSubspace {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ψ ∈ physicalSubspace b bm Λ matter o μ₀) {k : E ⊕ V → κ × m}
    (hk : ψ k ≠ 0) (v : V) : (k (.inr v)).1 = o := by
  by_contra h0
  refine hk (hψ.2 k (.inr v) ?_)
  simp only [idleValue, Sum.elim_inr, ite_eq_right h0]
  norm_num

/-- **The ground state for the Hamiltonian with idle factors**, on a subspace of the physical
states. The mass is a part of the bounded terms, and the idle factors have an energy that vanishes
on the physical states. -/
theorem IsBoundedLatticeMatter.isGappedGroundStateOn
    (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁)
    (hev0 : ev o = 0) {K : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × m))}
    (hK : K ≤ physicalSubspace b bm Λ matter o μ₀) {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ Δ : ℝ}
    (hΩ : IsGappedGroundStateOn K (latticeEnergy ev a M) (∑ p, couplingTerm X X' β t p) Ω E₀ Δ) :
    IsGappedGroundStateOn K
      (fun k ↦ ∑ s, (electricWeight a a₀ s * ev (k s).1 + 0))
        (∑ p, allTerm b bm β t M M₁ X X' p) Ω E₀ Δ := by
  rw [sum_allTerm]
  refine hΩ.of_diagonal (g := fun k ↦ ∑ v, M v (k (.inr v)).2) (fun ψ k ↦ ?_) fun ψ hψ k hk ↦ ?_
  · rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ ↦ hermitianTerm_massUnitary_apply h.mass_le v ψ k
  · rw [Fintype.sum_sum_type, latticeEnergy]
    have h1 : ∑ v, (electricWeight a a₀ (.inr v) * ev (k (.inr v)).1 + 0) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by
        rw [fst_eq_of_mem_physicalSubspace (hK hψ) hk v, hev0, mul_zero, add_zero]
    rw [h1]
    simp [electricWeight]

end Planar

/-! ### The theorems for a compact matrix group -/

section Theorems

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- **A gap on the physical states is a gap on the invariant functions of a planar Hamiltonian**,
for links and vertices with positions in the plane. There is a height of the states of a link, given
by `C > 0`, with the following property. For all numbers `b₀`, `N'`, `k`, `d ≥ 2` and `R ≥ 2`, all
bounds `0 < a₀ ≤ a₁`, `B`, `M₁` and every `ε` there are bounds `𝔅` of range `R` and a height `m₀` as
follows. Let the links and vertices of a finite lattice have positions with at most `b₀` at a
position (`LGT.YangMills.MatterLattice.IsPlacement`), let the couplings and the matter satisfy the
bounds (`LGT.YangMills.MatterLattice.IsBoundedLatticeMatter`), let the terms be gauge invariant and
close (`LGT.YangMills.MatterSites.IsGaugeCloseTerms`), and let `Ω` be a normalized eigenvector in
the space of the physical states, with a gap `Δ` on the physical states and with `P(ev(k_e) > ε) ≤
1/4` for every link. Then the Hamiltonian is planar with the bounds `𝔅`, the gauge transformations
and the signs of the idle factors are a planar symmetry, `Ω` has the gap `Δ` on the invariant
functions, and the height of every site is larger than `m₀` with probability at most `1/4`. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_planar_of_placed [Finite m]
    [DecidableEq κ] [DecidableEq m]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) :
    ∃ C : ℝ, 0 < C ∧ IsUnitaryLink b (fun k ↦ casimirHeight C (ev k)) (linkU D) (linkUrev D) ∧
      ∀ (b₀ N' k d R : ℕ), 2 ≤ d → 2 ≤ R → ∀ {a₀ a₁ B M₁ : ℝ}, 0 < a₀ → a₀ ≤ a₁ → 0 ≤ B → ∀ ε : ℝ,
      ∃ (𝔅 : PlanarBounds) (m₀ : ℕ), 𝔅.R = R ∧ ∀ {V E Pq : Type*} [DecidableEq V] [DecidableEq E]
      [Fintype V] [Fintype E] [Fintype Pq] [Nonempty V] {Λ : Lattice V E}
      {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ}
      {t : E → ℂ} {M : V → m → ℝ} {S : Pq ⊕ E → Finset (E ⊕ V)}
      {X X' : Pq ⊕ E → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)}
      {Ω : ConfigL2 (E ⊕ V) (κ × m)}
      {E₀ Δ : ℝ}, IsPlacement Λ pos b₀ → IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ →
      IsGaugeCloseTerms b bm Λ matter o μ₀ pos (fun k ↦ casimirHeight C (ev k)) S X X'
        (Fintype.card n) N' k d R →
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀)
        (latticeEnergy ev a M) (∑ p, couplingTerm X X' β t p) Ω E₀ Δ →
      (∀ e : E, ‖cut {k : E ⊕ V → κ × m | ε < ev (k (.inl e)).1} Ω‖ ^ 2 ≤ 1 / 4) →
      IsPlanarHamiltonian 𝔅 pos (allTerm b bm β t M M₁ X X')
          (Sum.elim S fun v ↦ {.inr v}) (fun x : κ × m ↦ casimirHeight C (ev x.1))
          (fun s x ↦ electricWeight a a₀ s * ev x.1 + 0) (o, μ₀) ∧
        (∀ p, HasSiteProducts (Sum.elim S (fun v ↦ {.inr v}) p)
          (allTerm b bm β t M M₁ X X' p) (max B M₁) (2 * max N' 1)) ∧
        IsPlanarSymmetry 𝔅 pos (allTerm b bm β t M M₁ X X')
          (fun x : κ × m ↦ casimirHeight C (ev x.1))
          (fun s x ↦ electricWeight a a₀ s * ev x.1 + 0)
          (factorMatrices (b.tensorProduct bm) (symmetryFamily b bm Λ matter o μ₀))
          (symmetrySites Λ) ∧
        IsGappedGroundStateOn (invariantSubspace (fun x : κ × m ↦ casimirHeight C (ev x.1))
            (factorMatrices (b.tensorProduct bm)
              (symmetryFamily b bm Λ matter o μ₀)))
          (fun k ↦ ∑ s, (electricWeight a a₀ s * ev (k s).1 + 0))
          (∑ p, allTerm b bm β t M M₁ X X' p) Ω E₀ Δ ∧
        ∀ s, ‖cut {k : E ⊕ V → κ × m | m₀ < casimirHeight C (ev (k s).1)} Ω‖ ^ 2 ≤
          1 / 4 := by
  classical
  have _ := Fintype.ofFinite m
  have hev (k : κ) : 0 ≤ ev k :=
    casimir_eigenvalue_nonneg hD hU μ hTh hb.haarInner_eq hb.casimir_eq k
  obtain ⟨C₁, hC₁, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₁ hb.casimir_eq hCD
  refine ⟨C₁, hC₁, hf, fun b₀ N' k d R hd hR {a₀ a₁ B M₁} ha₀ ha₁ hB ε ↦ ?_⟩
  obtain ⟨Z, hZ⟩ := exists_sum_exp_casimir_le μ hD hU hT ha₀
  have hZ' := hZ hb.haarInner_eq hb.casimir_eq
  have hB' : 0 ≤ max B M₁ := hB.trans (le_max_left _ _)
  refine ⟨matterBounds b₀ (max (Fintype.card n) 1) (Fintype.card m) (d + 1) R hC₁ ha₀ ha₁ hB'
    (M₁ := 0) le_rfl Z, casimirHeight C₁ ε, rfl, ?_⟩
  intro V E Pq _ _ _ _ _ _ Λ Λ' pos matter a β t M S X X' Ω E₀ Δ hΛ h hX₀ hΩ hε
  have _ : Nonempty m := ⟨μ₀⟩
  have hX := hX₀.toIsCloseTerms.add_mass (b := b) (bm := bm) M₁ M
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hP := isPlanarHamiltonian_of_isCloseTerms hΛ.card_pos_le (μ₀ := μ₀)
    (w := electricWeight a a₀)
    (r := fun _ _ ↦ 0) (by
      rintro (e | x)
      exacts [⟨h.le_electric e, h.electric_le e⟩, ⟨le_rfl, ha₁⟩])
    (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) (fun _ ↦ rfl) h.norm_coupling_le hev hb.ev_vacuum hC₁ ha₀ ha₁ hB'
    le_rfl hX hZ'
  have hfam := h.isUnitaryProductFamily (o := o) (μ₀ := μ₀) hl hr hT hb.casimir_eq hΛ hX₀
    (fun x y hxy ↦ by simp only [hxy])
    (𝔅 := matterBounds b₀ (max (Fintype.card n) 1) (Fintype.card m) (d + 1) R hC₁ ha₀ ha₁ hB'
      (M₁ := 0) le_rfl Z) hR (by simp only [matterBounds]; omega)
  have hK : invariantSubspace (fun x : κ × m ↦ casimirHeight C₁ (ev x.1))
      (factorMatrices (b.tensorProduct bm) (symmetryFamily b bm Λ matter o μ₀)) =
        physicalSubspace b bm Λ matter o μ₀ :=
    SetLike.ext fun ψ ↦ (hfam.mem_invariantSubspace_iff hP).trans
      (mem_physicalSubspace_iff hl hr h.unitary o μ₀).symm
  have hΩ' := h.isGappedGroundStateOn hb.ev_vacuum le_rfl hΩ
  rw [← hK] at hΩ'
  refine ⟨hP, fun p ↦ ?_, hfam.isPlanarSymmetry hP, hΩ', fun s ↦ ?_⟩
  · exact ((hX.isSiteTerm p).hasSiteProducts _).mono subset_rfl (h.norm_coupling_le p) le_rfl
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

/-- **The area law for gauge-invariant close terms on a lattice that is placed in the plane**, from
a gap on the physical states and `P(ev(k_e) > ε) ≤ 1/4` for every link. For every set `A` of
positions the entropy of the links and the vertices with positions in `A` is at most `C |∂A|`, and
`C` does not depend on the lattice, the region, the positions or the terms. The height of the states
of a link does not depend on the bounds. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_configEntropy_le_closeTerms_of_placed [Finite m]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ IsUnitaryLink b (fun k ↦ casimirHeight C₁ (ev k)) (linkU D) (linkUrev D) ∧
      ∀ (b₀ N' k d R : ℕ), 2 ≤ d → 2 ≤ R →
      ∀ {a₀ a₁ B M₁ Δ : ℝ}, 0 < a₀ → a₀ ≤ a₁ → 0 ≤ B → 0 < Δ → ∀ ε : ℝ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {V E Pq : Type} [DecidableEq V] [DecidableEq E]
      [Fintype V] [Fintype E] [Fintype Pq] [Nonempty V] {Λ : Lattice V E}
      {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ}
      {t : E → ℂ} {M : V → m → ℝ} {S : Pq ⊕ E → Finset (E ⊕ V)}
      {X X' : Pq ⊕ E → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)}
      {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ},
      (planeDomainGraph Λ').Preconnected → IsPlacement Λ pos b₀ →
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ →
      IsGaugeCloseTerms b bm Λ matter o μ₀ pos (fun k ↦ casimirHeight C₁ (ev k)) S X X'
        (Fintype.card n) N' k d R →
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀)
        (latticeEnergy ev a M) (∑ p, couplingTerm X X' β t p) Ω E₀ Δ →
      (∀ e : E, ‖cut {k : E ⊕ V → κ × m | ε < ev (k (.inl e)).1} Ω‖ ^ 2 ≤ 1 / 4) →
      ∀ A : Finset ↥Λ', configEntropy Ω (sitesOver pos A) ≤
        ENNReal.ofReal (C * (edgeBoundary (planeDomainGraph Λ') A).card) := by
  classical
  obtain ⟨C₁, hC₁, hf, H₁⟩ := hb.exists_planar_of_placed hT hTh bm μ₀
  refine ⟨C₁, hC₁, hf, fun b₀ N' k d R hd hR {a₀ a₁ B M₁ Δ} ha₀ ha₁ hB hΔ ε ↦ ?_⟩
  obtain ⟨𝔅, m₀, -, H₁⟩ := H₁ b₀ N' k d R hd hR (M₁ := M₁) ha₀ ha₁ hB ε
  obtain ⟨C, hC, H⟩ := exists_configEntropy_le_of_height_le 𝔅 (max B M₁) (2 * max N' 1) hΔ m₀
  refine ⟨C, hC, ?_⟩
  intro V E Pq _ _ _ _ _ _ Λ Λ' pos matter a β t M S X X' Ω E₀ hconn hΛ h hX hΩ hε A
  obtain ⟨hP, hprod, hU, hΩ', h0⟩ := H₁ hΛ h hX hΩ hε
  exact H hconn hP hprod hU hΩ' h0 A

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
  obtain ⟨C₁, -, hf, H⟩ := hb.exists_configEntropy_le_closeTerms_of_placed hT hTh bm μ₀
  obtain ⟨C, hC, H⟩ := H b₀ (loopProducts (Fintype.card n)) 4 (d + 2) 2 (by omega) le_rfl (M₁ := M₁)
    ha₀ ha₁ hB hΔ ε
  exact ⟨C, hC, fun hconn hΛ h hΩ hε A ↦ H hconn hΛ.toIsPlacement h
    ((hΛ.isGaugeCloseTerms h.unitary hf o μ₀).mono_degree (Nat.le_succ _)) hΩ hε A⟩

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
