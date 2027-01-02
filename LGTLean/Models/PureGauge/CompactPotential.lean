/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.LatticePotential
import LGTLean.Models.PureGauge.WeightedEnergy
import LGTLean.Reduction.PlacedL2

/-!
# The gauge theory of a compact group in two fields on an infinite lattice

Let `G` be a compact group with the Haar measure `μ`, `b_k`, `k ∈ κ`, a Hilbert basis of `L²(G)`,
and `B ⊆ G`. On the square-summable functions of the configurations `𝔼 → κ` of the links of an
infinite lattice (`LGT.CellSystem`) the energy

  `a Σ_e (1 - P_e) + c Σ_p (1 - w(g_p)) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`

is a potential (`LGT.CompactGroup.weightedPotential`). `P_e` is the projection on the functions that
do not depend on `U_e`, `w : G → [0, 1]` a weight and `g_p` the holonomy of the plaquette `p`,
`P'_e` the projection on the functions that vanish unless `U_e` is in `B`, and `R_v` that on the
functions without charge at `v`. Each of them acts on `L²` of finitely many links. If `w` is the
indicator of `B`, the magnetic term asks that `g_p` is in `B`
(`LGT.CompactGroup.compactPotential`).

`LGT.CompactGroup.totalOn_weightedPotential`: **on the states of a finite lattice that is placed in
the infinite one the operator of the potential is the energy `LGT.CompactGroup.weightedOp` of the
finite lattice**, in the coordinates of the basis.
-/

open Finset Function MeasureTheory ManyBody
open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace LGT.CompactGroup

open FluxTail GroupElement PlacedL2

/-! ### Operators on finitely many links -/

section Local

variable {G κ 𝔼 : Type*} [Group G] [MeasurableSpace G] {μ : Measure G} [IsProbabilityMeasure μ]
  (b : HilbertBasis κ ℂ (Lp ℂ 2 μ)) [DecidableEq 𝔼]

/-- A configuration of the links in `S` with the value one on the other links. -/
def extendOne (S : Finset 𝔼) (x : {e // e ∈ S} → G) (e : 𝔼) : G :=
  if h : e ∈ S then x ⟨e, h⟩ else 1

omit [MeasurableSpace G] in
theorem extendOne_apply {S : Finset 𝔼} (x : {e // e ∈ S} → G) (e : {e // e ∈ S}) :
    extendOne S x e = x e := dite_eq_left e.property

/-- **The projection on the functions that vanish outside of `A`**, for a condition `A` on the links
in `S`. -/
def conditionOp (S : Finset 𝔼) (A : Set (𝔼 → G)) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  placeOp (.subtype (· ∈ S)) (coordOp b {e // e ∈ S}
    (supportedL2 (Measure.pi fun _ ↦ μ) {x | extendOne S x ∈ A}).starProjection)

/-- **The multiplication by a weight** of the links in `S`. -/
def weightOp (S : Finset 𝔼) (φ : (𝔼 → G) → ℝ) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  placeOp (.subtype (· ∈ S)) (coordOp b {e // e ∈ S} (weightL2 _ fun x ↦ φ (extendOne S x)))

/-- The transformations of the links in `S`. -/
def actOnLinks {K : Type*} (S : Finset 𝔼) (f : K → (𝔼 → G) → 𝔼 → G) (k : K)
    (x : {e // e ∈ S} → G) (e : {e // e ∈ S}) : G := f k (extendOne S x) e

/-- **The projection on the functions that are invariant** under transformations of the links
in `S`. -/
def invariantOp {K : Type*} (S : Finset 𝔼) (f : K → (𝔼 → G) → 𝔼 → G)
    (hf : ∀ k, MeasurePreserving (actOnLinks S f k) (Measure.pi fun _ ↦ μ)
      (Measure.pi fun _ ↦ μ)) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  placeOp (.subtype (· ∈ S)) (coordOp b {e // e ∈ S} (invariantL2 hf).starProjection)

theorem invariantOp_congr {K : Type*} {S S' : Finset 𝔼} {f f' : K → (𝔼 → G) → 𝔼 → G} (hS : S = S')
    (hff : f = f') (hf : ∀ k, MeasurePreserving (actOnLinks S f k) (Measure.pi fun _ ↦ μ)
      (Measure.pi fun _ ↦ μ)) (hf' : ∀ k, MeasurePreserving (actOnLinks S' f' k)
        (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ)) :
    invariantOp b S f hf = invariantOp b S' f' hf' := by
  subst hS hff
  rfl

omit [Group G] [DecidableEq 𝔼] in
/-- The properties of a placed self-adjoint contraction. -/
theorem contraction_properties {E : Type*} [Fintype E] (η : E ↪ 𝔼)
    {T : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)}
    (hT : IsSelfAdjoint T) (hT1 : ‖T‖ ≤ 1) :
    star (placeOp η (coordOp b E T)) = placeOp η (coordOp b E T) ∧
      placeOp η (coordOp b E T) ∈ (configNet 𝔼 κ).region (univ.map η) ∧
        ‖placeOp η (coordOp b E T)‖ ≤ 1 := by
  refine ⟨?_, placeOp_mem_region _ _, (norm_placeOp_le _ _).trans
    ((NonUnitalStarAlgHom.norm_apply_le (coordOp b E) _).trans hT1)⟩
  rw [← map_star, ← map_star]
  congr 2

omit [Group G] [DecidableEq 𝔼] in
/-- The properties of a placed projection. -/
theorem projection_properties {E : Type*} [Fintype E] (η : E ↪ 𝔼)
    (N : Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ))) [N.HasOrthogonalProjection] :
    star (placeOp η (coordOp b E N.starProjection)) = placeOp η (coordOp b E N.starProjection) ∧
      placeOp η (coordOp b E N.starProjection) ∈ (configNet 𝔼 κ).region (univ.map η) ∧
        ‖placeOp η (coordOp b E N.starProjection)‖ ≤ 1 :=
  contraction_properties b η (isSelfAdjoint_starProjection N) N.starProjection_norm_le

omit [DecidableEq 𝔼] in
theorem map_subtype (S : Finset 𝔼) :
    univ.map (Embedding.subtype (· ∈ S) : {e // e ∈ S} ↪ 𝔼) = S := by
  ext e
  simp

variable {b}

theorem isLocalFamily_weightOp {ι : Type*} (S : ι → Finset 𝔼) (φ : ι → (𝔼 → G) → ℝ) :
    CellSystem.IsLocalFamily S fun i ↦ weightOp b (S i) (φ i) where
  star_eq i := (contraction_properties b _ (isSelfAdjoint_weightL2 _) (norm_weightL2_le _)).1
  mem_region i := by
    have h := (contraction_properties b (.subtype (· ∈ S i))
      (isSelfAdjoint_weightL2 fun x ↦ φ i (extendOne (S i) x)) (norm_weightL2_le _)).2.1
    rwa [map_subtype] at h
  norm_le i := (contraction_properties b _ (isSelfAdjoint_weightL2 _) (norm_weightL2_le _)).2.2

theorem isLocalFamily_conditionOp {ι : Type*} (S : ι → Finset 𝔼) (A : ι → Set (𝔼 → G)) :
    CellSystem.IsLocalFamily S fun i ↦ conditionOp b (S i) (A i) where
  star_eq i := (projection_properties b _ _).1
  mem_region i := by
    have h := (projection_properties b (.subtype (· ∈ S i))
      (supportedL2 (Measure.pi fun _ ↦ μ) {x | extendOne (S i) x ∈ A i})).2.1
    rwa [map_subtype] at h
  norm_le i := (projection_properties b _ _).2.2

theorem isLocalFamily_invariantOp {ι K : Type*} (S : ι → Finset 𝔼)
    (f : ι → K → (𝔼 → G) → 𝔼 → G) (hf : ∀ i k, MeasurePreserving (actOnLinks (S i) (f i) k)
      (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ)) :
    CellSystem.IsLocalFamily S fun i ↦ invariantOp b (S i) (f i) (hf i) where
  star_eq i := (projection_properties b _ _).1
  mem_region i := by
    have h := (projection_properties b (.subtype (· ∈ S i)) (invariantL2 (hf i))).2.1
    rwa [map_subtype] at h
  norm_le i := (projection_properties b _ _).2.2

variable {E : Type*} [Fintype E] {w : E ↪ 𝔼} {S : Finset 𝔼}

/-- The links in `S` as links of a finite lattice. -/
def linkIn (hS : S ⊆ univ.map w) : {e // e ∈ S} ↪ E :=
  ⟨fun e ↦ (mem_map.1 (hS e.property)).choose, fun e e' h ↦ Subtype.ext (by
    have h1 := (mem_map.1 (hS e.property)).choose_spec.2
    have h2 := (mem_map.1 (hS e'.property)).choose_spec.2
    rw [← h1, ← h2]
    exact congrArg w h)⟩

omit [DecidableEq 𝔼] in
theorem map_linkIn (hS : S ⊆ univ.map w) (e : {e // e ∈ S}) : w (linkIn hS e) = e :=
  (mem_map.1 (hS e.property)).choose_spec.2

omit [DecidableEq 𝔼] in
theorem linkIn_trans (hS : S ⊆ univ.map w) :
    (linkIn hS).trans w = Embedding.subtype (· ∈ S) :=
  Embedding.ext fun e ↦ map_linkIn hS e

omit [DecidableEq 𝔼] in
theorem mem_range_linkIn (hS : S ⊆ univ.map w) {e : E} :
    e ∈ Set.range (linkIn hS) ↔ w e ∈ S := by
  constructor
  · rintro ⟨e, rfl⟩
    rw [map_linkIn]
    exact e.property
  · exact fun h ↦ ⟨⟨w e, h⟩, w.injective (map_linkIn hS _)⟩

/-- **A condition on links of a finite lattice.** -/
theorem conditionOp_eq_placeOp (hS : S ⊆ univ.map w) {A : Set (𝔼 → G)} {A₀ : Set (E → G)}
    (hAm : MeasurableSet {x | extendOne S x ∈ A})
    (hA : ∀ x y : 𝔼 → G, (∀ e ∈ S, x e = y e) → (x ∈ A ↔ y ∈ A))
    (hA₀ : ∀ x : 𝔼 → G, x ∈ A ↔ x ∘ w ∈ A₀) : conditionOp b S A =
      placeOp w (coordOp b E (supportedL2 (Measure.pi fun _ ↦ μ) A₀).starProjection) := by
  have h1 : A₀ = {U | U ∘ linkIn hS ∈ {x | extendOne S x ∈ A}} := by
    ext U
    obtain ⟨x, rfl⟩ : ∃ x : 𝔼 → G, x ∘ w = U :=
      ⟨extend w U 1, funext fun e ↦ w.injective.extend_apply _ _ _⟩
    rw [← hA₀]
    refine hA _ _ fun e he ↦ ?_
    rw [extendOne_apply (S := S) _ ⟨e, he⟩]
    exact congrArg x (map_linkIn hS ⟨e, he⟩).symm
  rw [conditionOp, ← linkIn_trans hS, placeOp_trans, ← coordOp_supportedL2 b hAm, ← h1]

/-- **A weight of links of a finite lattice.** -/
theorem weightOp_eq_placeOp (hS : S ⊆ univ.map w) {φ : (𝔼 → G) → ℝ} {φ₀ : (E → G) → ℝ}
    (hφ : IsWeight fun x ↦ φ (extendOne S x)) (hφ₀ : IsWeight φ₀)
    (h1 : ∀ x y : 𝔼 → G, (∀ e ∈ S, x e = y e) → φ x = φ y) (h2 : ∀ x : 𝔼 → G, φ x = φ₀ (x ∘ w)) :
    weightOp b S φ = placeOp w (coordOp b E (weightL2 (Measure.pi fun _ ↦ μ) φ₀)) := by
  have key : ∀ U : E → G, φ (extendOne S (U ∘ linkIn hS)) = φ₀ U := fun U ↦ by
    obtain ⟨x, rfl⟩ : ∃ x : 𝔼 → G, x ∘ w = U :=
      ⟨extend w U 1, funext fun e ↦ w.injective.extend_apply _ _ _⟩
    rw [← h2]
    refine h1 _ _ fun e he ↦ ?_
    rw [extendOne_apply (S := S) _ ⟨e, he⟩]
    exact congrArg x (map_linkIn hS ⟨e, he⟩)
  rw [weightOp, ← linkIn_trans hS, placeOp_trans]
  congr 1
  refine (coordOp_eq_placeOp b (η := linkIn hS) (.id _) (.id _) (fun U ↦ rfl) (fun _ _ _ ↦ rfl)
    (φ := fun x ↦ (φ (extendOne S x) : ℂ)) (fun f ↦ coeFn_weightL2 hφ f) fun f ↦ ?_).symm
  filter_upwards [coeFn_weightL2 hφ₀ f] with U hU
  rw [hU, key]
  rfl

/-- **Transformations of links of a finite lattice.** -/
theorem invariantOp_eq_placeOp {K : Type*} (hS : S ⊆ univ.map w) {f : K → (𝔼 → G) → 𝔼 → G}
    (hf : ∀ k, MeasurePreserving (actOnLinks S f k) (Measure.pi fun _ ↦ μ)
      (Measure.pi fun _ ↦ μ)) {f₀ : K → (E → G) → E → G}
    (hf₀ : ∀ k, MeasurePreserving (f₀ k) (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ))
    (h1 : ∀ k (x y : 𝔼 → G), (∀ e ∈ S, x e = y e) → ∀ e ∈ S, f k x e = f k y e)
    (h2 : ∀ k (x : 𝔼 → G), f k x ∘ w = f₀ k (x ∘ w))
    (h3 : ∀ k (x : 𝔼 → G), ∀ e ∉ S, f k x e = x e) : invariantOp b S f hf =
      placeOp w (coordOp b E (invariantL2 hf₀).starProjection) := by
  have hx : ∀ U : E → G, ∃ x : 𝔼 → G, x ∘ w = U := fun U ↦
    ⟨extend w U 1, funext fun e ↦ w.injective.extend_apply _ _ _⟩
  rw [invariantOp, ← linkIn_trans hS, placeOp_trans, ← coordOp_invariantL2 b hf hf₀]
  · intro k U
    obtain ⟨x, rfl⟩ := hx U
    funext e
    rw [← h2]
    change f k x (w (linkIn hS e)) = f k (extendOne S _) e
    rw [map_linkIn]
    refine h1 k _ _ (fun e' he' ↦ ?_) e e.property
    rw [extendOne_apply (S := S) _ ⟨e', he'⟩]
    exact congrArg x (map_linkIn hS ⟨e', he'⟩).symm
  · intro k U e he
    obtain ⟨x, rfl⟩ := hx U
    rw [← h2]
    exact h3 k x _ fun h ↦ he ((mem_range_linkIn hS).2 h)

end Local

/-! ### The energy on an infinite lattice -/

section Lattice

variable {G κ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (b : HilbertBasis κ ℂ (Lp ℂ 2 μ))
  (w : G → ℝ) (B : Set G)
  {𝕍 𝔼 ℙ : Type*} [DecidableEq 𝕍] [DecidableEq 𝔼] (𝒮 : CellSystem 𝕍 𝔼 ℙ)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [BorelSpace G] in
theorem measurable_extendOne (S : Finset 𝔼) : Measurable (extendOne (G := G) S) :=
  measurable_pi_iff.2 fun e ↦ by
    by_cases h : e ∈ S
    · simpa only [extendOne, h, dite_true] using measurable_pi_apply (⟨e, h⟩ : {e // e ∈ S})
    · simpa only [extendOne, h, dite_false] using measurable_const

omit [SecondCountableTopology G] in
theorem measurePreserving_link (e : 𝔼) (k : G) :
    MeasurePreserving (actOnLinks {e} (fun (k : G) (x : 𝔼 → G) ↦ Pi.mulSingle e k * x) k)
      (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) := by
  have h1 : actOnLinks {e} (fun (k : G) (x : 𝔼 → G) ↦ Pi.mulSingle e k * x) k =
      fun x ↦ (fun _ ↦ k) * x := by
    funext x e'
    have h2 : (e' : 𝔼) = e := mem_singleton.1 e'.property
    change (Pi.mulSingle e k : 𝔼 → G) e' * extendOne {e} x e' = k * x e'
    rw [extendOne_apply, h2, Pi.mulSingle_eq_same]
  rw [h1]
  exact measurePreserving_mul_left _ _

/-- The links in `S` as a lattice, with all vertices. -/
def starLattice (S : Finset 𝔼) : Lattice 𝕍 {e // e ∈ S} where
  src e := 𝒮.graph.src e
  dst e := 𝒮.graph.dst e

omit [SecondCountableTopology G] in
theorem measurePreserving_star (v : 𝕍) (k : G) :
    MeasurePreserving (actOnLinks (𝒮.linksAt v) (fun (k : G) (x : 𝔼 → G) ↦
      gaugeAct (Λ := 𝒮.graph) (Pi.mulSingle v k) x) k)
        (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) := by
  have h1 : actOnLinks (𝒮.linksAt v) (fun (k : G) (x : 𝔼 → G) ↦
      gaugeAct (Λ := 𝒮.graph) (Pi.mulSingle v k) x) k =
        gaugeAct (Λ := starLattice 𝒮 (𝒮.linksAt v)) (Pi.mulSingle v k) := by
    funext x e
    change _ * extendOne _ x e * _ = _
    rw [extendOne_apply]
    rfl
  rw [h1]
  exact measurePreserving_gaugeAct μ _ _

/-- The projection on the functions that do not depend on the link `e`. -/
def latticeFluxFree (e : 𝔼) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  invariantOp b {e} (fun (k : G) (x : 𝔼 → G) ↦ Pi.mulSingle e k * x) (measurePreserving_link e)

/-- The multiplication by the weight `w` of the holonomy of `p`. -/
def latticeWeight (p : ℙ) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  weightOp b (𝒮.plaq p).2.links fun x ↦ w ((𝒮.plaq p).2.holonomy x)

/-- The projection on the functions that vanish unless the holonomy of `p` is in `B`. -/
def latticeFlat (p : ℙ) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  latticeWeight b (B.indicator fun _ ↦ 1) 𝒮 p

/-- The projection on the functions without charge at `v`. -/
def latticeChargeFree (v : 𝕍) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  invariantOp b (𝒮.linksAt v) (fun (k : G) (x : 𝔼 → G) ↦
    gaugeAct (Λ := 𝒮.graph) (Pi.mulSingle v k) x) (measurePreserving_star 𝒮 v)

omit [SecondCountableTopology G] in
theorem latticeChargeFree_mem_region (v : 𝕍) :
    latticeChargeFree b 𝒮 v ∈ (configNet 𝔼 κ).region (𝒮.linksAt v) :=
  (isLocalFamily_invariantOp (b := b) 𝒮.linksAt (fun v (k : G) (x : 𝔼 → G) ↦
    gaugeAct (Λ := 𝒮.graph) (Pi.mulSingle v k) x) (measurePreserving_star 𝒮)).mem_region v

/-- The projection on the functions that vanish unless `U_e` is in `B`. -/
def latticeAligned (e : 𝔼) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  conditionOp b {e} {x : 𝔼 → G | x e ∈ B}

/-- **The potential of the theory in two fields of a compact group**, with the weight `w` on the
plaquettes. -/
def weightedPotential [DecidableEq ℙ] (a c J h : ℝ) :
    Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  𝒮.familyPotential (latticeFluxFree b) (latticeWeight b w 𝒮) (latticeChargeFree b 𝒮)
    (latticeAligned b B) a c J h

/-- **The potential of the theory in two fields of a compact group**, with the condition that the
holonomy of a plaquette is in `B`. -/
def compactPotential [DecidableEq ℙ] (a c J h : ℝ) :
    Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  weightedPotential b (B.indicator fun _ ↦ 1) B 𝒮 a c J h

variable {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {plaq : P → Σ x, Λ.Path x x} {𝒮} {B} {w} (W : Placement G Λ plaq 𝒮)

omit [DecidableEq 𝕍] [DecidableEq V] [SecondCountableTopology G] in
theorem latticeFluxFree_link (e : E) : latticeFluxFree b (W.link e) =
    placeOp W.link (coordOp b E (fluxFree μ e).starProjection) := by
  refine invariantOp_eq_placeOp (singleton_subset_iff.2 (mem_map_of_mem _ (mem_univ e))) _ _
    (fun k x y h e' he' ↦ ?_) (fun k x ↦ funext fun e' ↦ ?_) fun k x e' he' ↦ ?_
  · rw [Pi.mul_apply, Pi.mul_apply, h e' he']
  · rw [comp_apply, Pi.mul_apply, Pi.mul_apply, comp_apply]
    congr 1
    simp only [Pi.mulSingle_apply, W.link.injective.eq_iff]
  · rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne fun h ↦ he' (mem_singleton.2 h), one_mul]

omit [DecidableEq 𝕍] [DecidableEq V] [DecidableEq E] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [BorelSpace G] [μ.IsMulLeftInvariant] in
theorem latticeAligned_link (hB : MeasurableSet B) (e : E) : latticeAligned b B (W.link e) =
    placeOp W.link (coordOp b E (nearlyAligned μ B e).starProjection) :=
  conditionOp_eq_placeOp (singleton_subset_iff.2 (mem_map_of_mem _ (mem_univ e)))
    ((measurable_extendOne _) (measurable_pi_apply (W.link e) hB))
    (fun x y h ↦ by
      change x (W.link e) ∈ B ↔ y (W.link e) ∈ B
      rw [h _ (mem_singleton_self _)])
    fun _ ↦ Iff.rfl

omit [DecidableEq 𝕍] [DecidableEq V] [DecidableEq E] [CompactSpace G]
  [μ.IsMulLeftInvariant] in
theorem latticeWeight_square (hw : IsWeight w) (p : P) : latticeWeight b w 𝒮 (W.square p) =
    placeOp W.link (coordOp b E (holonomyWeight μ Λ plaq w p)) :=
  weightOp_eq_placeOp ((W.mem_square _).1 (mem_map_of_mem _ (mem_univ p)))
    (hw.comp ((measurable_holonomy _).comp (measurable_extendOne _)))
    (hw.comp (measurable_holonomy _)) (fun x y h ↦ congrArg w
      ((𝒮.plaq (W.square p)).2.holonomy_congr fun e he ↦ h e (by
        rw [Lattice.Path.links_eq_toFinset_linkList, List.mem_toFinset]
        exact he))) fun x ↦ congrArg w (W.holonomy_eq _ _)

omit [DecidableEq 𝕍] [DecidableEq V] [DecidableEq E] [CompactSpace G]
  [μ.IsMulLeftInvariant] in
theorem latticeFlat_square (hB : MeasurableSet B) (p : P) : latticeFlat b B 𝒮 (W.square p) =
    placeOp W.link (coordOp b E (nearlyFlat μ Λ plaq B p).starProjection) := by
  rw [latticeFlat, latticeWeight_square b W (isWeight_indicator hB), holonomyWeight_indicator hB]

omit [DecidableEq E] [SecondCountableTopology G] in
theorem latticeChargeFree_vertex (v : V) : latticeChargeFree b 𝒮 (W.vertex v) =
    placeOp W.link (coordOp b E (chargeFree μ Λ v).starProjection) := by
  refine invariantOp_eq_placeOp ((W.mem_vertex _).1 (mem_map_of_mem _ (mem_univ v))) _ _
    (fun k x y h e he ↦ by simp only [gaugeAct, h e he]) (fun k x ↦ funext fun e ↦ ?_)
      fun k x e he ↦ ?_
  · simp only [comp_apply, gaugeAct, W.src_link, W.dst_link, Pi.mulSingle_apply,
      W.vertex.injective.eq_iff]
  · rw [𝒮.mem_linksAt, not_or] at he
    simp only [gaugeAct, Pi.mulSingle_eq_of_ne he.1, Pi.mulSingle_eq_of_ne he.2, one_mul, inv_one,
      mul_one]

omit [CompactSpace G] [SecondCountableTopology G] [IsTopologicalGroup G] [TopologicalSpace G]
  [BorelSpace G] [μ.IsMulLeftInvariant] [Group G] [DecidableEq E] in
/-- The energies of the cells in coordinates. -/
theorem sum_one_sub_coordOp {ι : Type*} [Fintype ι] (x : ℝ)
    (T : ι → Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :
    ∑ i, (x : ℂ) • (1 - coordOp b E (T i)) = coordOp b E ((x : ℂ) • ∑ i, (1 - T i)) := by
  have h1 := map_smul (StarAlgHom.ofClass (coordOp b E)) (x : ℂ) (∑ i, (1 - T i))
  refine Eq.trans ?_ h1.symm
  rw [map_sum, smul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [map_sub, map_one]
  rfl

omit [CompactSpace G] [SecondCountableTopology G] [IsTopologicalGroup G] [TopologicalSpace G]
  [BorelSpace G] [μ.IsMulLeftInvariant] [Group G] [DecidableEq 𝔼] [DecidableEq E] in
/-- The same for placed operators. -/
theorem sum_one_sub_placeOp (η : E ↪ 𝔼) {ι : Type*} [Fintype ι] (x : ℝ)
    (T : ι → Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)) :
    ∑ i, (x : ℂ) • (1 - placeOp η (coordOp b E (T i))) =
      placeOp η (coordOp b E ((x : ℂ) • ∑ i, (1 - T i))) := by
  rw [← sum_one_sub_coordOp, map_sum]
  exact sum_congr rfl fun i _ ↦ by rw [map_smul, map_sub, map_one]

/-- **The operator of the potential in the region of a finite lattice** is the energy of this
lattice, in the coordinates of the basis and placed in the infinite lattice. -/
theorem totalOn_weightedPotential [DecidableEq ℙ] (hw : IsWeight w) (hB : MeasurableSet B)
    (hv : ∀ v, (𝒮.linksAt v).Nonempty) (hp : ∀ p, (𝒮.plaq p).2.links.Nonempty) (a c J h : ℝ) :
    Potential.totalOn (univ.map W.link) (weightedPotential b w B 𝒮 a c J h) =
      placeOp W.link (coordOp b E (weightedOp μ Λ plaq w B a c J h)) := by
  rw [weightedPotential, W.totalOn_familyPotential hv hp]
  simp only [latticeFluxFree_link, latticeAligned_link b W hB, latticeWeight_square b W hw,
    latticeChargeFree_vertex, sum_one_sub_placeOp]
  have h1 : ∀ S T, placeOp W.link (coordOp b E (S + T)) =
      placeOp W.link (coordOp b E S) + placeOp W.link (coordOp b E T) :=
    map_add ((placeOp W.link).comp (StarAlgHom.ofClass (coordOp b E)))
  rw [weightedOp, h1, h1, h1]
  rfl

/-- The same for the condition that the holonomy of a plaquette is in `B`. -/
theorem totalOn_compactPotential [DecidableEq ℙ] (hB : MeasurableSet B)
    (hv : ∀ v, (𝒮.linksAt v).Nonempty) (hp : ∀ p, (𝒮.plaq p).2.links.Nonempty) (a c J h : ℝ) :
    Potential.totalOn (univ.map W.link) (compactPotential b B 𝒮 a c J h) =
      placeOp W.link (coordOp b E (twoFieldOp μ Λ plaq B a c J h)) := by
  rw [compactPotential, totalOn_weightedPotential b W (isWeight_indicator hB) hB hv hp,
    weightedOp_indicator hB]

end Lattice

end LGT.CompactGroup

end
