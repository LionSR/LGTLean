/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.NeutralNetPart
import LGTLean.Gauge.Lattices.CentredCube
import LGTLean.Models.YangMills.OrientedGeometry

/-!
# The plaquettes and hops of `ℤ^D` and of the tori in a centred cube

The lattice `ℤ^D` is `LGT.hypercubicTorus 0 D`, so the couplings of quarks on `ℤ^D` and on the
tori are treated together, with the numbering of the vertices by growing cubes
(`LGT.exists_cubeRank`).

* `LGT.YangMills.MatterSites.latticeTerm_extend`: **the terms of a cube** in the torus of period `L`
  or in `ℤ^D` map the extended states of the cube to the extensions of their images under the terms
  of the cube, which do not depend on `L`. With this numbering the strings of the vertices of a cube
  stay in the cube, so that nothing is assumed on the configuration outside.
* `LGT.YangMills.MatterSites.latticeTerm_mem_neutralNet`: the terms of `ℤ^D` are operators of the
  net of the neutral gauge-invariant operators, on their links and vertices.
* `LGT.YangMills.MatterSites.ncard_latticeSites_le`, `LGT.YangMills.MatterSites.siteNorm_le`: every
  site is in a bounded number of terms, and the sites of a term are close to its base point.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

/-! ### Strings of a numbering -/

section Rank

variable {V V' : Type*}

/-- The vertices with a smaller number. -/
def rankStrings (r : V ↪ ℕ) (v : V) : Finset V :=
  (Finset.range (r v)).preimage r r.injective.injOn

@[simp]
theorem mem_rankStrings {r : V ↪ ℕ} {v w : V} : w ∈ rankStrings r v ↔ r w < r v := by
  simp [rankStrings]

theorem rankStrings_eq_rankBelow [Fintype V] (r : V ↪ ℕ) : rankStrings r = rankBelow r :=
  funext fun v ↦ Finset.ext fun w ↦ by simp [rankBelow]

theorem notMem_rankStrings (r : V ↪ ℕ) (v : V) : v ∉ rankStrings r v := by simp

theorem mem_rankStrings_iff_notMem (r : V ↪ ℕ) (v w : V) (h : v ≠ w) :
    w ∈ rankStrings r v ↔ v ∉ rankStrings r w := by
  have := r.injective.ne h
  simp only [mem_rankStrings, not_lt]
  omega

/-- The strings of a part that contains with a vertex all vertices with a smaller number. -/
theorem rankStrings_map {r : V ↪ ℕ} {iV : V' ↪ V} {v : V'}
    (h : ∀ w, r w < r (iV v) → w ∈ Set.range iV) :
    rankStrings r (iV v) = (rankStrings (iV.trans r) v).map iV := by
  ext w
  rw [mem_rankStrings, Finset.mem_map]
  constructor
  · intro hw
    obtain ⟨w', rfl⟩ := h w hw
    exact ⟨w', mem_rankStrings.2 hw, rfl⟩
  · rintro ⟨w', hw', rfl⟩
    exact (mem_rankStrings (r := iV.trans r)).1 hw'

end Rank

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem FermionFock

variable {L k d : ℕ}

/-- The links and vertices of the torus of period `L`, or of `ℤ^d` for `L = 0`. -/
abbrev TorusSite (L d : ℕ) : Type := (Fin d → ZMod L) × Fin d ⊕ (Fin d → ZMod L)

/-- The plaquettes and hops of the torus of period `L`, or of `ℤ^d` for `L = 0`. -/
abbrev TorusTerm (L d : ℕ) : Type := PlaquetteIndex L d ⊕ (Fin d → ZMod L) × Fin d

/-- The links and vertices of the cube. -/
abbrev CubeSite (k d : ℕ) : Type := HypercubicOpenLink (2 * k + 1) d ⊕ (Fin d → Fin (2 * k + 1))

/-- The plaquettes and hops of the cube. -/
abbrev CubeTerm (k d : ℕ) : Type := CentredPlaquette k d ⊕ HypercubicOpenLink (2 * k + 1) d

/-- The cube in the torus of period `L`. -/
abbrev cubeSite (h : CubeFits k L) : CubeSite k d ↪ TorusSite L d :=
  siteEmb (centredVertex h) (centredLink h)

/-- The terms of the cube in the torus of period `L`. -/
def cubeTerm (h : CubeFits k L) : CubeTerm k d ↪ TorusTerm L d :=
  (centredPlaquette h).sumMap (centredLink h)

/-- The base point of a site: the start of a link, and the vertex itself. -/
def siteBase : TorusSite L d → Fin d → ZMod L := Sum.elim Prod.fst id

/-- The base point of a term. -/
def termBase : TorusTerm L d → Fin d → ZMod L := Sum.elim Prod.fst Prod.fst

/-- The links and vertices of a term. -/
abbrev latticeSites (L d : ℕ) : TorusTerm L d → Finset (TorusSite L d) :=
  fermionSites (hypercubicSquares L d)

/-- The cube is a part of the lattice. -/
theorem isSublattice_cube (h : CubeFits k L) :
    IsSublattice (hypercubicTorus L d) (hypercubicOpen (2 * k + 1) d) (centredVertex h)
      (centredLink h) where
  src _ := rfl
  dst e := (centredVertex_step h e.val.1 e.property).symm

theorem exists_cubeSite (h : CubeFits k L) {c : TorusSite L d}
    (hc : cubeNorm (siteBase c) + 1 ≤ k) :
    ∃ c', cubeSite h c' = c := by
  rcases c with ⟨v, μ⟩ | v
  · have h1 := natAbs_le_cubeNorm v μ
    have h2 : cubeNorm v + 1 ≤ k := hc
    obtain ⟨e, he⟩ := exists_centredLink h (v := v) (μ := μ) (by omega) (by omega)
    exact ⟨.inl e, congrArg Sum.inl he⟩
  · obtain ⟨x, hx⟩ := exists_centredVertex h (v := v) (Nat.le_of_succ_le hc)
    exact ⟨.inr x, congrArg Sum.inr hx⟩

/-- The sites of a region in a cube. -/
theorem exists_cubeRegion (Y : Finset (TorusSite 0 d)) {m : ℕ}
    (hY : ∀ c ∈ Y, cubeNorm (siteBase c) ≤ m) (hk : m + 1 ≤ k) :
    ∃ Y' : Finset (CubeSite k d), Y'.map (cubeSite cubeFits_zero) = Y := by
  classical
  refine ⟨Y.preimage _ (cubeSite cubeFits_zero).injective.injOn, ?_⟩
  ext c
  rw [Finset.mem_map]
  constructor
  · rintro ⟨c', hc', rfl⟩
    exact Finset.mem_preimage.1 hc'
  · intro hc
    obtain ⟨c', rfl⟩ := exists_cubeSite (k := k) cubeFits_zero (c := c) (by have := hY c hc; omega)
    exact ⟨c', Finset.mem_preimage.2 hc, rfl⟩

theorem exists_cubeTerm (h : CubeFits k L) {i : TorusTerm L d}
    (hi : cubeNorm (termBase i) + 1 ≤ k) :
    ∃ i', cubeTerm h i' = i := by
  rcases i with p | ⟨v, μ⟩
  · obtain ⟨q, hq⟩ := exists_centredPlaquette h hi
    exact ⟨.inl q, congrArg Sum.inl hq⟩
  · have h1 := natAbs_le_cubeNorm v μ
    have h2 : cubeNorm v + 1 ≤ k := hi
    obtain ⟨e, he⟩ := exists_centredLink h (v := v) (μ := μ) (by omega) (by omega)
    exact ⟨.inr e, congrArg Sum.inr he⟩

/-! ### The sites of a term -/

theorem siteBase_of_mem {i : TorusTerm L d} {c : TorusSite L d} (hc : c ∈ latticeSites L d i) :
    siteBase c = termBase i ∨ ∃ μ, siteBase c = termBase i + Pi.single μ 1 := by
  rcases i with ⟨v, q⟩ | ⟨v, μ⟩
  · obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hc
    change e ∈ (hypercubicPlaquette v q.val.1 q.val.2).links at he
    rw [links_hypercubicPlaquette] at he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    exacts [.inl rfl, .inr ⟨_, rfl⟩, .inr ⟨_, rfl⟩, .inl rfl]
  · change c ∈ hopSites (hypercubicTorus L d) (v, μ) at hc
    simp only [hopSites, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    exacts [.inl rfl, .inl rfl, .inr ⟨_, rfl⟩]

theorem siteNorm_le {i : TorusTerm L d} {c : TorusSite L d} (hc : c ∈ latticeSites L d i) :
    cubeNorm (siteBase c) ≤ cubeNorm (termBase i) + 1 ∧
      cubeNorm (termBase i) ≤ cubeNorm (siteBase c) + 1 := by
  rcases siteBase_of_mem hc with h | ⟨μ, h⟩
  · rw [h]
    omega
  · rw [h]
    exact ⟨cubeNorm_add_single_le _ μ, cubeNorm_le_add_single _ μ⟩

theorem card_latticeSites_le (i : TorusTerm L d) : (latticeSites L d i).card ≤ 4 := by
  rcases i with ⟨v, q⟩ | e
  · change ((hypercubicPlaquette v q.val.1 q.val.2).links.map _).card ≤ 4
    rw [Finset.card_map, links_hypercubicPlaquette]
    exact Finset.card_le_four
  · exact Finset.card_le_three.trans (by norm_num)

theorem latticeSites_nonempty (i : TorusTerm L d) : (latticeSites L d i).Nonempty := by
  rcases i with ⟨v, q⟩ | e
  · change ((hypercubicPlaquette v q.val.1 q.val.2).links.map _).Nonempty
    rw [Finset.map_nonempty, links_hypercubicPlaquette]
    exact Finset.insert_nonempty _ _
  · exact ⟨_, Finset.mem_insert_self _ _⟩

/-- A bound of the number of the terms that contain a site, for all periods. -/
def termDegree (d : ℕ) : ℕ := (d + 1) * Fintype.card ({μν : Fin d × Fin d // μν.1 < μν.2} ⊕ Fin d)

/-- The terms that contain a site are among finitely many. -/
theorem exists_latticeTerms (c : TorusSite L d) :
    ∃ T : Finset (TorusTerm L d), (∀ i, c ∈ latticeSites L d i → i ∈ T) ∧
      T.card ≤ termDegree d := by
  classical
  let W : Finset (Fin d → ZMod L) :=
    insert (siteBase c) (Finset.univ.image fun μ ↦ siteBase c - Pi.single μ 1)
  let φ : (Fin d → ZMod L) × ({μν : Fin d × Fin d // μν.1 < μν.2} ⊕ Fin d) → TorusTerm L d :=
    fun x ↦ Sum.elim (fun q ↦ .inl (x.1, q)) (fun μ ↦ .inr (x.1, μ)) x.2
  refine ⟨(W ×ˢ Finset.univ).image φ, fun i hi ↦ ?_, ?_⟩
  · have h1 : termBase i ∈ W := by
      rcases siteBase_of_mem hi with h | ⟨μ, h⟩
      · exact Finset.mem_insert.2 (.inl h.symm)
      · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨μ, Finset.mem_univ μ, ?_⟩)
        rw [h, add_sub_cancel_right]
    rcases i with ⟨v, q⟩ | ⟨v, μ⟩
    · exact Finset.mem_image.2 ⟨(v, .inl q), Finset.mk_mem_product h1 (Finset.mem_univ _), rfl⟩
    · exact Finset.mem_image.2 ⟨(v, .inr μ), Finset.mk_mem_product h1 (Finset.mem_univ _), rfl⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, termDegree, Finset.card_univ]
    refine Nat.mul_le_mul_right _ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_))
    exact Finset.card_image_le.trans (by simp)

theorem finite_latticeSites (c : TorusSite L d) : {i | c ∈ latticeSites L d i}.Finite := by
  obtain ⟨T, hT, -⟩ := exists_latticeTerms c
  exact T.finite_toSet.subset fun i hi ↦ hT i hi

theorem ncard_latticeSites_le (c : TorusSite L d) :
    {i | c ∈ latticeSites L d i}.ncard ≤ termDegree d := by
  obtain ⟨T, hT, h⟩ := exists_latticeTerms c
  refine (Set.ncard_le_ncard (fun i hi ↦ hT i hi) T.finite_toSet).trans ?_
  rwa [Set.ncard_coe_finset]

instance : IsLocallyFinite (latticeSites L d) := ⟨finite_latticeSites⟩

/-- Every vertex belongs to finitely many links. -/
theorem finite_links_hypercubicTorus (v : Fin d → ZMod L) :
    {e | (hypercubicTorus L d).src e = v ∨ (hypercubicTorus L d).dst e = v}.Finite := by
  classical
  refine ((Finset.univ.image fun μ : Fin d ↦ (v, μ)) ∪
    Finset.univ.image fun μ : Fin d ↦ (v - Pi.single μ 1, μ)).finite_toSet.subset ?_
  rintro ⟨w, μ⟩ (h | h)
  · obtain rfl : w = v := h
    exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ μ)))
  · have h1 : w + Pi.single μ 1 = v := h
    refine Finset.mem_coe.2 (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨μ, Finset.mem_univ μ, ?_⟩))
    rw [← h1, add_sub_cancel_right]

/-! ### The terms -/

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {o : κ} {f : κ → ℕ}

variable (b) in
/-- **The plaquettes and hops of quarks** on the torus of period `L` or on `ℤ^d`, with the
Jordan–Wigner strings of the numbering `r` of the vertices. -/
def latticeTerm (L d : ℕ) (r : (Fin d → ZMod L) ↪ ℕ) (β : PlaquetteIndex L d → ℂ)
    (t : (Fin d → ZMod L) × Fin d → ℂ) (i : TorusTerm L d) :
    ConfigL2 (TorusSite L d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite L d) (κ × Finset n) :=
  stringCoupling b (FermionFock.basis n) (hypercubicTorus L d)
    (fun _ ↦ FermionFock.matter D) (fun _ ↦ FermionFock.parity) (rankStrings r)
      (hypercubicSquares L d) β t i

variable (b) in
/-- The plaquettes and hops of the cube. -/
def boxTerm (k d : ℕ) (r : (Fin d → Fin (2 * k + 1)) ↪ ℕ) (β : CentredPlaquette k d → ℂ)
    (t : HypercubicOpenLink (2 * k + 1) d → ℂ) (i : CubeTerm k d) :
    ConfigL2 (CubeSite k d) (κ × Finset n) →L[ℂ] ConfigL2 (CubeSite k d) (κ × Finset n) :=
  stringCoupling b (FermionFock.basis n) (hypercubicOpen (2 * k + 1) d)
    (fun _ ↦ FermionFock.matter D) (fun _ ↦ FermionFock.parity) (rankStrings r)
      (hypercubicOpenSquares (2 * k + 1) d) β t i

/-- On a torus these are the terms of `LGT.YangMills.MatterSites.quarkTerm`. -/
theorem latticeTerm_eq_quarkTerm [NeZero L] (r : (Fin d → ZMod L) ↪ ℕ)
    (β : PlaquetteIndex L d → ℂ) (t : (Fin d → ZMod L) × Fin d → ℂ) (i : TorusTerm L d) :
    latticeTerm b L d r β t i =
      quarkTerm b (hypercubicTorus L d) (hypercubicSquares L d) β t r i := by
  rw [latticeTerm, rankStrings_eq_rankBelow, quarkTerm, fermionCoupling_eq_stringCoupling]

theorem boxTerm_eq_quarkTerm (r : (Fin d → Fin (2 * k + 1)) ↪ ℕ) (β : CentredPlaquette k d → ℂ)
    (t : HypercubicOpenLink (2 * k + 1) d → ℂ) (i : CubeTerm k d) : boxTerm b k d r β t i =
      quarkTerm b (hypercubicOpen (2 * k + 1) d) (hypercubicOpenSquares (2 * k + 1) d) β t r i := by
  rw [boxTerm, rankStrings_eq_rankBelow, quarkTerm, fermionCoupling_eq_stringCoupling]

section Terms

variable (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
  {r : (Fin d → ZMod L) ↪ ℕ} (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w)
  {β : PlaquetteIndex L d → ℂ} {t : (Fin d → ZMod L) × Fin d → ℂ}

include hr in
/-- The strings of the vertices of a cube stay in the cube. -/
theorem mem_range_centredVertex (h : CubeFits k L) {v w : Fin d → ZMod L} (hv : cubeNorm v ≤ k)
    (hw : r w < r v) : w ∈ Set.range (centredVertex h) :=
  exists_centredVertex h (le_of_not_gt fun h1 ↦ (hr v w (hv.trans_lt h1)).not_gt hw)

include hU hUl

theorem isSelfAdjoint_latticeTerm (i : TorusTerm L d) :
    IsSelfAdjoint (latticeTerm b L d r β t i) :=
  (MatterLattice.isFermionMatter_fock_lattice hU).isSelfAdjoint_stringCoupling hUl
    (notMem_rankStrings r) i

theorem norm_latticeTerm_le {θ : ℝ} (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ e, ‖t e‖ ≤ θ)
    (i : TorusTerm L d) : ‖latticeTerm b L d r β t i‖ ≤ 2 * θ * Fintype.card n :=
  (MatterLattice.isFermionMatter_fock_lattice hU).norm_stringCoupling_le hUl
    (notMem_rankStrings r) hβ ht i

/-- The terms are even operators on their sites. -/
theorem latticeTerm_mem_stringRegion (i : TorusTerm L d) : latticeTerm b L d r β t i ∈
    stringRegion (vertexParity (E := (Fin d → ZMod L) × Fin d) (κ := κ) (fockSign _ n) ∅)
      (vertexStrings _ (rankStrings r)) (latticeSites L d i) :=
  (MatterLattice.isFermionMatter_fock_lattice hU).stringCoupling_mem_stringRegion
    (fun _ ↦ by simp) hUl (notMem_rankStrings r) i

include hr in
/-- **The terms of a cube** act on the extended states as those of the cube. -/
theorem latticeTerm_extend (h : CubeFits k L) (y : TorusSite L d → κ × Finset n)
    (i : CubeTerm k d) : Extends (cubeSite h) y (latticeTerm b L d r β t (cubeTerm h i))
      (boxTerm b k d ((centredVertex h).trans r) (fun p ↦ β (centredPlaquette h p))
        (fun e ↦ t (centredLink h e)) i) :=
  (MatterLattice.isFermionMatter_fock_lattice hU).stringCoupling_extend hUl (isSublattice_cube h)
    (steps_hypercubicSquares_cube h) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun v w hw hw' ↦ (hw' (mem_range_centredVertex hr h (cubeNorm_centredVertex_le h v)
      (mem_rankStrings.1 hw))).elim)
    (fun v w ↦ by rw [mem_rankStrings, mem_rankStrings]; rfl) (notMem_rankStrings r) i

end Terms

/-! ### The terms of the infinite lattice in the net -/

/-- A configuration is the extension of its restriction. -/
theorem extendEmb_comp {𝔼 𝔼' σ : Type*} (φ : 𝔼' ↪ 𝔼) (z : 𝔼 → σ) : extendEmb φ z (z ∘ φ) = z :=
  funext fun e ↦ by
    by_cases he : ∃ c, φ c = e
    · obtain ⟨c, rfl⟩ := he
      exact extendEmb_apply φ z _ c
    · exact extendEmb_apply_of_notMem φ z _ he

/-- The terms of a finite lattice conserve the idle factors. -/
theorem idleValue_eq_of_quarkTerm_ne_zero {V E P : Type*} [DecidableEq V] [DecidableEq E]
    [Fintype V] [Fintype E] {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}
    {t : E → ℂ} (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hUl : IsUnitaryLink b f (linkU D) (linkUrev D)) (r : V ↪ ℕ) {i : P ⊕ E}
    {x z : E ⊕ V → κ × Finset n} (h : quarkTerm b Λ plaq β t r i (ketL2 z) x ≠ 0) (c : E ⊕ V) :
    idleValue o ∅ c x = idleValue o ∅ c z := by
  have h1 := DFunLike.congr_fun ((MatterLattice.isFermionMatter_fock_lattice (V := V)
    hU).commute_idleSign hUl (Λ := Λ) (plaq := plaq) (β := β) (t := t) r o ∅ c i).eq (ketL2 z)
  have h2 : extendL2 (configBasisL2 (E ⊕ V) (κ × Finset n))
      (idleSign b (FermionFock.basis n) o ∅ c) (ketL2 z) = idleValue o ∅ c z • ketL2 z :=
    lp.ext (funext fun k ↦ by
      rw [extendL2_idleSign_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
      by_cases hk : k = z
      · rw [hk]
      · rw [ite_eq_right hk, mul_zero, mul_zero])
  have h3 := congrArg (fun φ : ConfigL2 (E ⊕ V) (κ × Finset n) ↦ φ x) h1
  simp only [mul_apply_eq_comp, h2, map_smul, extendL2_idleSign_apply] at h3
  exact mul_right_cancel₀ h h3

/-- **The plaquettes and hops of `ℤ^d` are neutral gauge-invariant operators on their links and
vertices.** -/
theorem latticeTerm_mem_neutralNet (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hUl : IsUnitaryLink b f (linkU D) (linkUrev D))
    {r : (Fin d → ZMod 0) ↪ ℕ} (hrank : ∀ v w, cubeNorm v < cubeNorm w → r v < r w)
    {β : PlaquetteIndex 0 d → ℂ} {t : (Fin d → ZMod 0) × Fin d → ℂ} (i : TorusTerm 0 d) :
    latticeTerm b 0 d r β t i ∈ (neutralNet b (hypercubicTorus 0 d)
      (mem_rankStrings_iff_notMem r) o).region (latticeSites 0 d i) := by
  classical
  refine (mem_neutralNet _).2 ⟨latticeTerm_mem_stringRegion hU hUl i, fun Z g hg ↦ ?_,
    fun q hq x z hxz ↦ ?_⟩
  · -- a cube that contains the sites of `Z` and the term
    obtain ⟨m, hm⟩ : ∃ m, m = (Z.sup fun c ↦ cubeNorm (siteBase c)) + cubeNorm (termBase i) + 1 :=
      ⟨_, rfl⟩
    have hfit : CubeFits m 0 := cubeFits_zero
    obtain ⟨i', rfl⟩ := exists_cubeTerm hfit (i := i) (by omega)
    obtain ⟨Z', hZ'⟩ := exists_cubeRegion (k := m) Z (m := Z.sup fun c ↦ cubeNorm (siteBase c))
      (fun _ hc ↦ Finset.le_sup (f := fun c : TorusSite 0 d ↦ cubeNorm (siteBase c)) hc) (by omega)
    have hsub := isSublattice_cube (d := d) hfit
    refine ext_of_extend (φ := cubeSite hfit) fun y f ↦ ?_
    have h1 := (latticeTerm_extend (b := b) hU hUl hrank (β := β) (t := t) hfit y i').apply
    have h2 := siteGauge_extend hl hr hU (b := b) (Λ := hypercubicTorus 0 d)
      (Λ' := hypercubicOpen (2 * m + 1) d) y (Z := Z') g fun e _ ↦ ⟨hsub.src e, hsub.dst e⟩
    have h3 : siteGauge b (hypercubicOpen (2 * m + 1) d) Z' (fun v ↦ g (centredVertex hfit v)) =
        gaugeL2 b (FermionFock.basis n) (hypercubicOpen (2 * m + 1) d)
          (fun _ ↦ FermionFock.matter D) fun v ↦ g (centredVertex hfit v) := by
      rw [siteGauge_eq_univ fun c hc ↦ ?_, siteGauge_univ]
      rw [← gaugeFactor_siteEmb (Λ := hypercubicTorus 0 d) (iE := centredLink hfit) g
        fun e _ ↦ ⟨hsub.src e, hsub.dst e⟩]
      exact hg _ fun h ↦ hc (by
        rw [← hZ'] at h
        exact (Finset.mem_map' _).1 h)
    have h4 := (MatterLattice.isFermionMatter_fock_lattice
      (V := Fin d → Fin (2 * m + 1)) hU).commute_gaugeL2 hUl (Λ := hypercubicOpen (2 * m + 1) d)
        (plaq := hypercubicOpenSquares (2 * m + 1) d) ((centredVertex hfit).trans r)
          (β := fun p ↦ β (centredPlaquette hfit p)) (t := fun e ↦ t (centredLink hfit e)) hl hr
            (fun v ↦ g (centredVertex hfit v)) i'
    rw [hZ', h3] at h2
    change siteGauge b _ Z g (latticeTerm b 0 d r β t _ (extendL2ᵢ _ y f)) =
      latticeTerm b 0 d r β t _ (siteGauge b _ Z g (extendL2ᵢ _ y f))
    rw [h1, h2, h2, h1, boxTerm_eq_quarkTerm]
    exact congrArg _ (DFunLike.congr_fun h4.eq f)
  · -- the labels in a cube that contains the term
    obtain ⟨m, hm⟩ : ∃ m, m = cubeNorm (termBase i) + 1 := ⟨_, rfl⟩
    have hfit : CubeFits m 0 := cubeFits_zero
    obtain ⟨i', rfl⟩ := exists_cubeTerm hfit (i := i) (by omega)
    have h1 := (latticeTerm_extend (b := b) hU hUl hrank (β := β) (t := t) hfit z i').apply
      (ketL2 (z ∘ cubeSite hfit))
    have h2 : extendL2ᵢ (cubeSite hfit) z (ketL2 (z ∘ cubeSite hfit)) = ketL2 z := by
      change embedL2 (extendEmb (cubeSite hfit) z) _ = _
      rw [embedL2_ketL2, extendEmb_comp]
    rw [h2] at h1
    rw [h1, boxTerm_eq_quarkTerm] at hxz
    by_cases hx : x ∈ Set.range (extendEmb (cubeSite hfit) z)
    swap
    · exact (hxz (embedL2_apply_of_notMem _ _ fun a ha ↦ hx ⟨a, ha⟩)).elim
    obtain ⟨a, rfl⟩ := hx
    have h3 : quarkTerm b (hypercubicOpen (2 * m + 1) d) (hypercubicOpenSquares (2 * m + 1) d)
        (fun p ↦ β (centredPlaquette hfit p)) (fun e ↦ t (centredLink hfit e))
          ((centredVertex hfit).trans r) i' (ketL2 (z ∘ cubeSite hfit)) a ≠ 0 := by
      have h4 := embedL2_apply_map (extendEmb (cubeSite hfit) z)
        (quarkTerm b (hypercubicOpen (2 * m + 1) d) (hypercubicOpenSquares (2 * m + 1) d)
          (fun p ↦ β (centredPlaquette hfit p)) (fun e ↦ t (centredLink hfit e))
            ((centredVertex hfit).trans r) i' (ketL2 (z ∘ cubeSite hfit))) a
      rw [← h4]
      exact hxz
    rcases hq with rfl | ⟨c, rfl⟩
    · have h4 := tailEnergy_siteQuarks_sub (iV := centredVertex hfit) (iE := centredLink hfit) z a
        (z ∘ cubeSite hfit)
      have h5 : totalNumber Finset.card a = totalNumber Finset.card (z ∘ cubeSite hfit) :=
        fermionCount_of_quarkTerm_ne_zero hU _ hUl i' h3
      rw [h5, sub_self, extendEmb_comp] at h4
      exact sub_eq_zero.1 h4
    · by_cases hc : ∃ c', cubeSite hfit c' = c
      · obtain ⟨c', rfl⟩ := hc
        have h4 := idleValue_siteEmb (o := o) (iV := centredVertex hfit) (iE := centredLink hfit) z
        have h5 := h4 (z ∘ cubeSite hfit) c'
        rw [extendEmb_comp] at h5
        rw [idleLabel, idleLabel, h4 a c', h5, idleValue_eq_of_quarkTerm_ne_zero hU hUl _ h3 c']
      · have h4 := extendEmb_apply_of_notMem (cubeSite hfit) z a hc
        rw [idleLabel, idleLabel]
        have h5 : idleValue o ∅ c (extendEmb (cubeSite hfit) z a) = idleValue o ∅ c z := by
          rcases c with e | v
          · change @ite ℂ ((extendEmb (cubeSite hfit) z a (.inl e)).2 = ∅)
              (Classical.propDecidable _) 1 (-1) =
                @ite ℂ ((z (.inl e)).2 = ∅) (Classical.propDecidable _) 1 (-1)
            rw [h4]
          · change @ite ℂ ((extendEmb (cubeSite hfit) z a (.inr v)).1 = o)
              (Classical.propDecidable _) 1 (-1) =
                @ite ℂ ((z (.inr v)).1 = o) (Classical.propDecidable _) 1 (-1)
            rw [h4]
        rw [h5]

end MatterSites

end YangMills

end LGT

end
