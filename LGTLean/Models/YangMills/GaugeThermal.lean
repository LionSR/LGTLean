/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionThermal
import LGTLean.Models.YangMills.GaugeAlgebraEntropy
import LGTLean.Models.YangMills.GaugeProductSymmetry
import LGTLean.Reduction.SymmetricThermalAreaLaw

/-!
# The thermal area law on the gauge-invariant states, at every coupling

Let `H = ∑_s u_s + ∑_p (β_p tr U_p + h.c.) + ∑_e (t_e ψ†_x U_e ψ_y + h.c.)` be the Hamiltonian of a
group of `N × N` matrices with canonical fermions, with energies `u_s ≥ 0` of the links and vertices
that are not bounded (`LGTLean/Models/YangMills/FermionThermal.lean`), and let `ρ` be its Gibbs
state **on the physical states** (`LGT.YangMills.MatterSites.physicalSubspace`): the functions that
are invariant under all gauge transformations, with the idle factors of the sites in their idle
states.

**The regions.** The region of a set `A` of vertices consists of the vertices of `A` and *all links
with an end in `A`* (`LGT.YangMills.MatterSites.touchingSites`). The other sites are the vertices
outside `A` and the links between them. A gauge transformation at a vertex of `A` acts on the region
only. One at another vertex acts on the region only through the links with one end in `A`, the
*cut links* (`LGT.YangMills.MatterSites.cutLinks`).

**The theorem** (`LGT.YangMills.MatterSites.IsFermionMatter.thermal_physical_siteEntropy_add_le`).
If `|β_p|, |t_e| ≤ B`, then at every inverse temperature `β₀ > 0`

`S(ρ_A) + S(ρ_{Aᶜ}) ≤ S(ρ) + 4 β₀ N B |∂A| + 2 S(ρ_{cut links})`,

with `∂A` the plaquettes and hopping terms that act on sites of both parts. The last term is the
effect of the Gauss law at the cut. It is bounded by the mean electric energy of the cut links
(`LGT.siteEntropy_le_of_energy`).
-/

open ManyBody Matrix LGT.LocalCutoff LGT.FluxTail
open scoped InnerProductSpace TensorProduct lp ENNReal

noncomputable section

namespace ManyBody

/-- **The products of a unitary operator on the sites of `F` and one on the sites of `F'`**, for two
disjoint sets of sites. The statement belongs in QICLean. -/
def partProducts {𝔼 κ : Type*} {F F' : Finset 𝔼} (h : Disjoint F F') :
    Submonoid (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) where
  carrier := {U | ∃ U₁ ∈ (configNet 𝔼 κ).region F, U₁ ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∧
    ∃ U₂ ∈ (configNet 𝔼 κ).region F', U₂ ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) ∧
      U = U₁ * U₂}
  one_mem' := ⟨1, one_mem _, one_mem _, 1, one_mem _, one_mem _, (mul_one 1).symm⟩
  mul_mem' := by
    rintro _ _ ⟨U₁, hU₁, hU₁', U₂, hU₂, hU₂', rfl⟩ ⟨W₁, hW₁, hW₁', W₂, hW₂, hW₂', rfl⟩
    refine ⟨U₁ * W₁, mul_mem hU₁ hW₁, mul_mem hU₁' hW₁', U₂ * W₂, mul_mem hU₂ hW₂,
      mul_mem hU₂' hW₂', ?_⟩
    have h1 := (configNet 𝔼 κ).commute_of_disjoint h hW₁ hU₂
    rw [mul_assoc, ← mul_assoc U₂, ← h1.eq, mul_assoc, mul_assoc]

theorem mem_partProducts_of_mem {𝔼 κ : Type*} {F F' : Finset 𝔼} (h : Disjoint F F') {s : 𝔼}
    (hs : s ∈ F ∨ s ∈ F') {U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hU : U ∈ (configNet 𝔼 κ).region {s})
    (hU' : U ∈ unitary (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) : U ∈ partProducts (κ := κ) h := by
  rcases hs with hs | hs
  · exact ⟨U, (configNet 𝔼 κ).mono (Finset.singleton_subset_iff.2 hs) hU, hU', 1, one_mem _,
      one_mem _, (mul_one U).symm⟩
  · exact ⟨1, one_mem _, one_mem _, U, (configNet 𝔼 κ).mono (Finset.singleton_subset_iff.2 hs) hU,
      hU', (one_mul U).symm⟩

end ManyBody

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E P : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

local notation "𝐒" => siteSystem b bm Λ matter

/-! ### The region of a set of vertices -/

/-- **The vertices of `A` and all links with an end in `A`.** -/
def touchingSites (Λ : Lattice V E) (A : Finset V) : Finset (E ⊕ V) :=
  (Finset.univ.filter fun e ↦ Λ.src e ∈ A ∨ Λ.dst e ∈ A).disjSum A

/-- **The cut links**: those with one end in `A` and one outside. -/
def cutLinks (Λ : Lattice V E) (A : Finset V) : Finset E :=
  Finset.univ.filter fun e ↦ (Λ.src e ∈ A ∨ Λ.dst e ∈ A) ∧ (Λ.src e ∉ A ∨ Λ.dst e ∉ A)

omit [DecidableEq E] in
@[simp]
theorem inl_mem_touchingSites {A : Finset V} {e : E} :
    .inl e ∈ touchingSites Λ A ↔ Λ.src e ∈ A ∨ Λ.dst e ∈ A := by
  simp [touchingSites]

omit [DecidableEq E] in
@[simp]
theorem inr_mem_touchingSites {A : Finset V} {v : V} : .inr v ∈ touchingSites Λ A ↔ v ∈ A := by
  simp [touchingSites]

omit [DecidableEq E] in
theorem cutLinks_subset (A : Finset V) :
    (cutLinks Λ A).map Function.Embedding.inl ⊆ touchingSites Λ A := fun s hs ↦ by
  obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hs
  exact inl_mem_touchingSites.2 (Finset.mem_filter.1 he).2.1

/-! ### The symmetries -/

/-- The sign of an idle factor multiplies every component by its value. -/
theorem idleSignL2_apply (o : κ) (μ₀ : m) (s : E ⊕ V) (ψ : ConfigL2 (E ⊕ V) (κ × m))
    (k : E ⊕ V → κ × m) :
    extendL2 𝐁 (idleSign b bm o μ₀ s) ψ k = idleValue o μ₀ s k * ψ k := by
  have h3 : idleSign b bm o μ₀ s = diagonalEnd 𝐁 (idleValue o μ₀ s) :=
    (𝐁).ext fun k ↦ by rw [idleSign_basis, diagonalEnd_basis]
  rw [h3]
  exact extendL2_diagonalEnd_apply (C := 1) zero_le_one (fun k ↦ by
    rcases idleValue_cases o μ₀ s k with h | h <;> simp [h]) ψ k

theorem isL2Bounded_idleSign (o : κ) (μ₀ : m) (s : E ⊕ V) :
    IsL2Bounded 𝐁 (idleSign b bm o μ₀ s) 1 :=
  isL2Bounded_of_mem_isometrySubmonoid
    ((isAdjoint_idleSign o μ₀ s).1.mem_isometrySubmonoid (isAdjoint_idleSign o μ₀ s).2)

variable (b bm Λ matter) in
/-- **The symmetries that define the physical states**: the gauge transformations at the vertices
and the signs of the idle factors, as operators on the square-summable functions. -/
def physicalSymmetries (o : κ) (μ₀ : m) :
    Set (ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)) :=
  {U | (∃ v g, U = gaugeL2 b bm Λ matter (Pi.mulSingle v g)) ∨
    ∃ s, U = extendL2 𝐁 (idleSign b bm o μ₀ s)}

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))

include hl hr hM

theorem mem_physicalSubspace_iff_symmetries (o : κ) (μ₀ : m) {ψ : ConfigL2 (E ⊕ V) (κ × m)} :
    ψ ∈ physicalSubspace b bm Λ matter o μ₀ ↔
      ∀ U ∈ physicalSymmetries b bm Λ matter o μ₀, U ψ = ψ := by
  rw [mem_physicalSubspace_iff hl hr hM]
  constructor
  · rintro h _ (⟨v, g, rfl⟩ | ⟨s, rfl⟩)
    · have h0 := gauge_mem_symmetryFamily (b := b) (bm := bm) (Λ := Λ) (matter := matter) o μ₀ v g
      exact h (.inl v) (((𝐒).gauge (Pi.mulSingle v g)).val,
        gaugeFactor Λ matter (Pi.mulSingle v g)) h0
    · exact h (.inr s) (idleSign b bm o μ₀ s, Pi.mulSingle s (idleFactor b bm o μ₀ s))
        (Set.mem_singleton _)
  · rintro h (v | s) a ha
    · obtain ⟨g, rfl⟩ := ha
      exact h _ (.inl ⟨v, g, rfl⟩)
    · obtain rfl := ha
      exact h _ (.inr ⟨s, rfl⟩)

theorem star_mem_physicalSymmetries (o : κ) (μ₀ : m) :
    ∀ U ∈ physicalSymmetries b bm Λ matter o μ₀,
      star U ∈ physicalSymmetries b bm Λ matter o μ₀ := by
  rintro _ (⟨v, g, rfl⟩ | ⟨s, rfl⟩)
  · refine .inl ⟨v, g⁻¹, ?_⟩
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_gaugeL2 hl hr hM, ← Pi.mulSingle_inv]
  · exact .inr ⟨s, (isAdjoint_idleSign o μ₀ s).1.star_extendL2 (isL2Bounded_idleSign o μ₀ s)
      (isL2Bounded_idleSign o μ₀ s)⟩

/-- **A gauge transformation at a vertex outside `A`** is a product of a unitary operator on the cut
links and one on the sites outside the region of `A`. -/
theorem vertexGaugeL2_mem_partProducts {A : Finset V} {v : V} (hv : v ∉ A) (g : G)
    (hdis : Disjoint ((cutLinks Λ A).map Function.Embedding.inl) (touchingSites Λ A)ᶜ) :
    gaugeL2 b bm Λ matter (Pi.mulSingle v g) ∈ partProducts (κ := κ × m) hdis := by
  let N : Submonoid (Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)) :=
    { carrier := {A' | A' ∈ isometrySubmonoid 𝐁 ∧ extendL2 𝐁 A' ∈ partProducts (κ := κ × m) hdis}
      one_mem' := ⟨one_mem _, by
        rw [extendL2_eq_of_toL2 (T := 1) .one fun _ ↦ rfl]
        exact one_mem _⟩
      mul_mem' := fun {A A'} hA hA' ↦ ⟨mul_mem hA.1 hA'.1, by
        rw [extendL2_mul zero_le_one (isL2Bounded_of_mem_isometrySubmonoid hA.1)
          (isL2Bounded_of_mem_isometrySubmonoid hA'.1)]
        exact mul_mem hA.2 hA'.2⟩ }
  have key : ∀ {s : E ⊕ V} {A₁ A₂ : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)},
      (s ∈ (cutLinks Λ A).map Function.Embedding.inl ∨ s ∈ (touchingSites Λ A)ᶜ) →
      A₁ ∈ isometrySubmonoid 𝐁 → A₂ ∈ isometrySubmonoid 𝐁 → A₁ * A₂ = 1 →
      extendL2 𝐁 A₁ ∈ (configNet (E ⊕ V) (κ × m)).region {s} →
      A₁ ∈ N := fun hs hA hA' h h' ↦
    ⟨hA, mem_partProducts_of_mem hdis hs h' (extendL2_mem_unitary hA hA' h)⟩
  have hlink : ∀ e g h, linkAlg V b bm e (leftHom D g * rightHom D h) ∈
      isometrySubmonoid 𝐁 := fun e g h ↦ by
    rw [map_mul]
    exact mul_mem ((isAdjoint_linkAlg e (hl g)).mem_isometrySubmonoid
        (by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]))
      ((isAdjoint_linkAlg e (hr h)).mem_isometrySubmonoid
        (by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]))
  have hvert : ∀ v g, matterAlg E b bm v ((matter v).charge g).val ∈
      isometrySubmonoid 𝐁 := fun v g ↦
    (isAdjoint_matterAlg v ((hM v).charge g)).mem_isometrySubmonoid
      (by rw [← map_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
        map_one])
  refine (gauge_mem_submonoid_of_factors (Λ := Λ) (matter := matter) N _
    (fun e ↦ ?_) fun w ↦ ?_).2
  · by_cases he : Λ.src e = v ∨ Λ.dst e = v
    · set g₁ := (Pi.mulSingle v g : V → G) (Λ.src e)
      set g₂ := (Pi.mulSingle v g : V → G) (Λ.dst e)
      refine key (s := .inl e) ?_ (hlink e g₁ g₂) (hlink e g₁⁻¹ g₂⁻¹) ?_ (extendL2_linkAlg_mem e
        (isL2Bounded_of_mem_isometrySubmonoid (hlink e g₁ g₂)))
      · by_cases h1 : Λ.src e ∈ A ∨ Λ.dst e ∈ A
        · refine .inl (Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ e, h1, ?_⟩))
          rcases he with he | he
          exacts [.inl (he ▸ hv), .inr (he ▸ hv)]
        · exact .inr (Finset.mem_compl.2 fun h2 ↦ h1 (inl_mem_touchingSites.1 h2))
      · rw [← map_mul, mul_assoc, ← mul_assoc (rightHom D g₂), ← (commute_leftHom_rightHom _ _).eq,
          mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one, ← map_mul, mul_inv_cancel,
          map_one, map_one]
    · push Not at he
      rw [Pi.mulSingle_eq_of_ne he.1, Pi.mulSingle_eq_of_ne he.2, map_one, map_one, one_mul,
        map_one]
      exact one_mem N
  · by_cases hw : w = v
    · subst hw
      rw [Pi.mulSingle_eq_same]
      refine key (s := .inr w) (.inr (Finset.mem_compl.2 fun h2 ↦ hv (inr_mem_touchingSites.1 h2)))
        (hvert w g) (hvert w g⁻¹) ?_ (extendL2_matterAlg_mem w
        (isL2Bounded_of_mem_isometrySubmonoid (hvert w g)))
      rw [← map_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, map_one]
    · rw [Pi.mulSingle_eq_of_ne hw, map_one, Units.val_one, map_one]
      exact one_mem N

/-- **The symmetries and the region of `A`**: each acts on the region only, or is a product of a
unitary operator on the cut links and one outside the region. -/
theorem physicalSymmetries_cases (o : κ) (μ₀ : m) (A : Finset V) :
    ∀ U ∈ physicalSymmetries b bm Λ matter o μ₀,
      U ∈ (configNet (E ⊕ V) (κ × m)).region (touchingSites Λ A) ∨
      ∃ U₁ ∈ (configNet (E ⊕ V) (κ × m)).region ((cutLinks Λ A).map Function.Embedding.inl),
        U₁ ∈ unitary (ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)) ∧
        ∃ U₂ ∈ (configNet (E ⊕ V) (κ × m)).region (touchingSites Λ A)ᶜ,
          U₂ ∈ unitary (ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)) ∧
            U = U₁ * U₂ := by
  have hdis : Disjoint ((cutLinks Λ A).map Function.Embedding.inl) (touchingSites Λ A)ᶜ :=
    disjoint_compl_right.mono_left (cutLinks_subset A)
  rintro _ (⟨v, g, rfl⟩ | ⟨s, rfl⟩)
  · by_cases hv : v ∈ A
    · refine .inl ((configNet (E ⊕ V) (κ × m)).mono ?_ (vertexGaugeL2_mem hl hr hM v g))
      intro s hs
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact inr_mem_touchingSites.2 hv
      · obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 hs
        refine inl_mem_touchingSites.2 ?_
        rcases (Finset.mem_filter.1 he).2 with h | h
        exacts [.inl (h ▸ hv), .inr (h ▸ hv)]
    · exact .inr (vertexGaugeL2_mem_partProducts hl hr hM hv g hdis)
  · have h1 : extendL2 𝐁 (idleSign b bm o μ₀ s) ∈ (configNet (E ⊕ V) (κ × m)).region {s} :=
      extendL2_siteAction_mem _ (isL2Bounded_idleSign o μ₀ s)
    by_cases hs : s ∈ touchingSites Λ A
    · exact .inl ((configNet (E ⊕ V) (κ × m)).mono (Finset.singleton_subset_iff.2 hs) h1)
    · have h2 := (isAdjoint_idleSign (b := b) (bm := bm) o μ₀ s).1.mem_isometrySubmonoid
        (isAdjoint_idleSign o μ₀ s).2
      exact .inr (mem_partProducts_of_mem hdis (.inr (Finset.mem_compl.2 hs)) h1
        (extendL2_mem_unitary h2 h2 (isAdjoint_idleSign o μ₀ s).2))

omit hl hr hM

/-- The symmetries conserve the energies of the sites, if the gauge transformations of a site do. -/
theorem physicalSymmetries_conserve (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hM : ∀ v, IsUnitaryMatter bm (matter v)) (o : κ) (μ₀ : m) {u : E ⊕ V → κ × m → ℝ}
    (hu : ∀ g s x y, gaugeMatrices b bm Λ matter g s x y ≠ 0 → u s x = u s y) :
    ∀ U ∈ physicalSymmetries b bm Λ matter o μ₀, ∀ x y s, u s (x s) ≠ u s (y s) →
      U (ketL2 y) x = 0 := by
  classical
  rintro _ (⟨v, g, rfl⟩ | ⟨t, rfl⟩) x y s hs
  · have h1 : gaugeL2 b bm Λ matter (Pi.mulSingle v g) (ketL2 y) x =
        ∏ s, gaugeMatrices b bm Λ matter (Pi.mulSingle v g) s (x s) (y s) := by
      rw [← toL2_configBasisL2, gaugeL2, extendL2_toL2 (isL2Bounded_gauge hl hr hM _), toL2_apply]
      exact isSiteProduct_gauge _ x y
    rw [h1]
    exact Finset.prod_eq_zero (Finset.mem_univ s) (not_not.1 fun h2 ↦ hs (hu _ _ _ _ h2))
  · rw [idleSignL2_apply, ketL2_apply, ite_eq_right (by rintro rfl; exact hs rfl), mul_zero]

/-! ### The area law -/

open Classical in
/-- The plaquettes and hopping terms that act on sites of the region of `A` and on others, for the
region with all links that touch `A`. -/
def touchingCrossingTerms (plaq : P → Σ x : V, Λ.Path x x) [Fintype P] (A : Finset V) :
    Finset (P ⊕ E) :=
  Finset.univ.filter fun p ↦
    ¬fermionSites plaq p ⊆ touchingSites Λ A ∧ ¬fermionSites plaq p ⊆ (touchingSites Λ A)ᶜ

namespace IsFermionMatter

variable {τ : V → Module.End ℂ Mm} {q : V → m → ℂ} {f : κ → ℕ}
  (h : IsFermionMatter bm matter τ q)

include h

/-- **The change of the order commutes with the symmetries.** -/
theorem commute_reorderL2_physicalSymmetries (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (r r' : V → ℕ) (o : κ) (μ₀ : m) :
    ∀ U ∈ physicalSymmetries b bm Λ matter o μ₀, ∀ x,
      U (reorderL2 b bm Λ matter τ r r' x) = reorderL2 b bm Λ matter τ r r' (U x) := by
  rintro _ (⟨v, g, rfl⟩ | ⟨s, rfl⟩) x
  · have h1 := commute_extendL2 (b := 𝐁)
      (isL2Bounded_reorderSign (b := b) (Λ := Λ) (matter := matter) h.mul_self h.isAdjoint_string
        r r') (isL2Bounded_gauge hl hr h.unitary (Pi.mulSingle v g))
      ((𝐒).commute_reorderSign_gauge h.string r r' (Pi.mulSingle v g))
    exact (DFunLike.congr_fun h1.eq x).symm
  · refine lp.ext (funext fun k ↦ ?_)
    rw [idleSignL2_apply, reorderL2_apply h.string_apply h.mul_self h.isAdjoint_string,
      reorderL2_apply h.string_apply h.mul_self h.isAdjoint_string, idleSignL2_apply]
    ring

variable (hU : IsUnitaryLink b f (linkU D) (linkUrev D))
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} [Fintype P] {η : Type*}
  {u : E ⊕ V → κ × m → ℝ} {β₀ : ℝ} {ψ : η → ConfigL2 (E ⊕ V) (κ × m)} {lam w : η → ℝ} {z : ℝ}

include hU

/-- **The thermal area law on the gauge-invariant states**, without a cutoff, at every coupling and
every temperature. Let `ψ_k` be an orthonormal basis of the physical states of eigenvectors of
`H = ∑_s u_s + ∑_p (β_p tr U_p + h.c.) + ∑_e (t_e ψ†_x U_e ψ_y + h.c.)`, `u_s ≥ 0`, with the Gibbs
weights at the inverse temperature `β₀ > 0`, and let `|β_p|, |t_e| ≤ B`. Let the energies be gauge
invariant, with finitely many states of a site below every energy. For every set `A` of vertices the
entropies of the region of `A` and of its complement add up to at most
`S(ρ) + 4 β₀ N B |∂A| + 2 S(ρ_F)`, with the cut links `F`. -/
theorem thermal_physical_siteEntropy_add_le (r : V ↪ ℕ)
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (o : κ) (μ₀ : m)
    (hψ : IsThermalFamily (fun k ↦ ∑ s, u s (k s))
      (∑ p, fermionCoupling b bm Λ matter τ r plaq β t p) β₀ ψ lam w z)
    (hψP : ∀ k, ψ k ∈ physicalSubspace b bm Λ matter o μ₀)
    (hψ1 : ∀ x ∈ physicalSubspace b bm Λ matter o μ₀,
      HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    (hu : ∀ s k, 0 ≤ u s k) (hfin : ∀ s E₀, {k | u s k ≤ E₀}.Finite)
    (hinv : ∀ g s x y, gaugeMatrices b bm Λ matter g s x y ≠ 0 → u s x = u s y)
    (hβ₀ : 0 < β₀) {B : ℝ} (hβ : ∀ p, ‖β p‖ ≤ B) (ht : ∀ e, ‖t e‖ ≤ B) (A : Finset V) :
    siteEntropy (reorderedFamily b bm Λ matter τ r A ψ) w (touchingSites Λ A) +
        siteEntropy (reorderedFamily b bm Λ matter τ r A ψ) w (touchingSites Λ A)ᶜ ≤
      ∑' k, ENNReal.ofReal (Real.negMulLog (w k)) +
        ENNReal.ofReal (4 * β₀ * Fintype.card n * B * (touchingCrossingTerms plaq A).card) +
          2 * siteEntropy (reorderedFamily b bm Λ matter τ r A ψ) w
            ((cutLinks Λ A).map Function.Embedding.inl) := by
  classical
  have h1 := h.isThermalFamily_reorder hU r A hψ
  have hR2 : ∀ x, reorderL2 b bm Λ matter τ r (firstRank r A)
      (reorderL2 b bm Λ matter τ r (firstRank r A) x) = x :=
    reorderL2_reorderL2 h.string_apply h.mul_self h.isAdjoint_string r (firstRank r A)
  have hRi : ∀ x y, ⟪reorderL2 b bm Λ matter τ r (firstRank r A) x,
      reorderL2 b bm Λ matter τ r (firstRank r A) y⟫_ℂ = ⟪x, y⟫_ℂ :=
    reorderL2_isometry h.string_apply h.mul_self h.isAdjoint_string r (firstRank r A)
  have hRc := h.commute_reorderL2_physicalSymmetries (b := b) (Λ := Λ) hl hr r (firstRank r A) o μ₀
  have h2 := h1.siteEntropy_add_le_of_symmetry (𝒰 := physicalSymmetries b bm Λ matter o μ₀)
    (fun k U hU ↦ by
      rw [reorderedFamily, hRc U hU,
        (mem_physicalSubspace_iff_symmetries hl hr h.unitary o μ₀).1 (hψP k) U hU])
    (fun Φ hΦ ↦ by
      have h3 := hψ1 (reorderL2 b bm Λ matter τ r (firstRank r A) Φ)
        ((mem_physicalSubspace_iff_symmetries hl hr h.unitary o μ₀).2 fun U hU ↦ by
          rw [hRc U hU, hΦ U hU])
      have h4 : ‖reorderL2 b bm Λ matter τ r (firstRank r A) Φ‖ ^ 2 = ‖Φ‖ ^ 2 := by
        have h5 := hRi Φ Φ
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h5
        exact_mod_cast h5
      rw [h4] at h3
      refine h3.congr_fun fun k ↦ ?_
      rw [← hRi (ψ k), hR2]
      rfl) hu hfin (physicalSymmetries_conserve hl hr h.unitary o μ₀ hinv)
    (fun p ↦ h.isSelfAdjoint hU (firstRank r A) p) hβ₀ (cutLinks_subset A)
    (star_mem_physicalSymmetries hl hr h.unitary o μ₀)
    (physicalSymmetries_cases hl hr h.unitary o μ₀ A)
    (C := touchingCrossingTerms plaq A) fun p hp ↦ by
      have h3 := h.fermionCoupling_mem_region' (β := β) (t := t) (plaq := plaq) hU
        (firstRank_lt r A) (S := touchingSites Λ A) (fun _ ↦ inr_mem_touchingSites) p
      by_cases h4 : fermionSites plaq p ⊆ touchingSites Λ A
      · exact .inl (h3.1 h4)
      · refine .inr (h3.2 ?_)
        by_contra h5
        exact hp (Finset.mem_filter.2 ⟨Finset.mem_univ p, h4, h5⟩)
  refine h2.trans (add_le_add (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)) le_rfl)
  have h3 := Finset.sum_le_card_nsmul (touchingCrossingTerms plaq A) _ _ fun p _ ↦
    h.norm_fermionCoupling_le' (Λ := Λ) (plaq := plaq) hU (firstRank r A) hβ ht p
  rw [nsmul_eq_mul] at h3
  calc _ ≤ 2 * β₀ * ((touchingCrossingTerms plaq A).card * (2 * Fintype.card n * B)) := by gcongr
    _ = _ := by ring

end IsFermionMatter

end MatterSites

end YangMills

end LGT

end
