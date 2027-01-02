/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupMatter
import LGTLean.Models.YangMills.MatterLatticeMeanEnergy
import LGTLean.Reduction.ConfigClusteringOn

/-!
# Exponential clustering with dynamical matter, without a cutoff

Let `H = ∑_e a_e E_e² + ∑_x M_x + ∑_p (β_p tr W_p + h.c.) + ∑_e (t_e ψ†_x U_e ψ_y + h.c.)` be the
Hamiltonian of a compact matrix group with matter that commutes at different vertices, on a finite
lattice of any shape and dimension. Let `Ω` be a ground state with a gap `Δ` **on the
gauge-invariant states**. Then for a **gauge-invariant** bounded operator `B` on the sites with
`d = 0` and any bounded operator `X` on the sites `Z` with `d ≥ r ≥ 1`

`|⟨Ω, B X Ω⟩ - ⟨Ω, B Ω⟩ ⟨Ω, X Ω⟩| ≤ C (|Z| + 1) ‖B‖ ‖X‖ e^{-κ₀ r}`

(`LGT.YangMills.IsLinkBasis.exists_clustering_matter`), with `C` and `κ₀ > 0` that depend on `Δ`, on
the bound of the couplings `β_p`, `t_e`, on the number of terms at a site and on the dimension of
the representation. **The masses and the electric couplings do not enter**, in any way.

For the operators `ψ†_x U(path) ψ_y` (`LGT.YangMills.MatterSites.meson`) this is the exponential
decay of the meson correlations, `LGT.YangMills.IsLinkBasis.exists_meson_correlation_le`.

A theorem for arbitrary gauge-invariant terms on the sites is
`LGT.YangMills.IsLinkBasis.exists_clustering_of_terms`. It holds for every net whose operators leave
the other sites unchanged (`LGT.YangMills.IsLinkBasis.exists_clustering_of_net`), such as the even
operators of fermions.

**The gap is a hypothesis.** It may fail, for example for light matter.

The sites are the links and the vertices. All sites have the same states, a state of the gauge field
of a link and one of the matter of a vertex, with one of the two factors idle
(`LGTLean/Models/YangMills/MatterSites.lean`); a gauge-invariant operator here is one that commutes
with the gauge transformations and with the signs of the idle factors.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff Filter Topology
open scoped TensorProduct Matrix lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [Fintype V]
  [DecidableEq V] [Fintype E] [DecidableEq E]

/-! ### Gauge-invariant operators -/

/-- **A gauge-invariant operator**: it commutes with the gauge transformations and with the signs of
the idle factors. -/
structure IsPhysicalOperator (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm)
    (Λ : Lattice V E) (matter : V → Matter D (Module.End ℂ Mm)) (o : κ) (μ₀ : m)
    (B : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)) : Prop where
  /-- It commutes with the gauge transformations. -/
  gauge : ∀ g, Commute (gaugeL2 b bm Λ matter g) B
  /-- It commutes with the signs of the idle factors. -/
  idle : ∀ s, Commute (extendL2 (configBasisL2 (E ⊕ V) (κ × m)) (idleSign b bm o μ₀ s)) B

variable {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {o : κ} {μ₀ : m}

local notation "𝐒" => siteSystem b bm Λ matter

/-- A gauge-invariant operator preserves the physical states. -/
theorem IsPhysicalOperator.apply_mem
    {B : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
    (h : IsPhysicalOperator b bm Λ matter o μ₀ B) {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ψ ∈ physicalSubspace b bm Λ matter o μ₀) :
    B ψ ∈ physicalSubspace b bm Λ matter o μ₀ := by
  refine ⟨fun g ↦ ?_, fun k s hk ↦ eq_zero_of_idleSign (b := b) (bm := bm) ?_ hk⟩
  · have h1 := congrArg (fun A : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] _ ↦ A ψ) (h.gauge g).eq
    simp only [mul_apply_eq_comp] at h1
    rw [h1, hψ.1 g]
  · have h1 := congrArg (fun A : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] _ ↦ A ψ) (h.idle s).eq
    simp only [mul_apply_eq_comp] at h1
    rw [h1]
    congr 1
    refine lp.ext (funext fun l ↦ ?_)
    rw [extendL2_idleSign_apply]
    by_cases hl : idleValue o μ₀ s l = 1
    · rw [hl, one_mul]
    · rw [hψ.2 l s hl, mul_zero]

/-- The physical states are a closed subspace. -/
theorem isClosed_physicalSubspace :
    IsClosed (physicalSubspace b bm Λ matter o μ₀ : Set (ConfigL2 (E ⊕ V) (κ × m))) := by
  have h1 : (physicalSubspace b bm Λ matter o μ₀ : Set (ConfigL2 (E ⊕ V) (κ × m))) =
      (⋂ g, {ψ | gaugeL2 b bm Λ matter g ψ = ψ}) ∩
        ⋂ k, ⋂ s, ⋂ _ : idleValue o μ₀ s k ≠ 1, {ψ | ⟪ketL2 k, ψ⟫_ℂ = 0} := by
    ext ψ
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, inner_ketL2]
    rfl
  rw [h1]
  exact (isClosed_iInter fun g ↦ isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_iInter fun k ↦ isClosed_iInter fun s ↦ isClosed_iInter fun _ ↦
      isClosed_eq (by fun_prop) (by fun_prop))

instance : (physicalSubspace b bm Λ matter o μ₀).HasOrthogonalProjection :=
  have := (isClosed_physicalSubspace (b := b) (bm := bm) (Λ := Λ) (matter := matter) (o := o)
    (μ₀ := μ₀)).completeSpace_coe
  inferInstance

section Unitary

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) (hM : ∀ v, IsUnitaryMatter bm (matter v))

include hl hr hM

theorem IsPhysicalOperator.star
    {B : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
    (h : IsPhysicalOperator b bm Λ matter o μ₀ B) :
    IsPhysicalOperator b bm Λ matter o μ₀ (star B) where
  gauge g := by
    have h1 := (h.gauge g⁻¹).star_star
    rwa [ContinuousLinearMap.star_eq_adjoint (gaugeL2 b bm Λ matter g⁻¹),
      adjoint_gaugeL2 hl hr hM, inv_inv] at h1
  idle s := by
    have h1 := (h.idle s).star_star
    rwa [ContinuousLinearMap.star_eq_adjoint (extendL2 _ _),
      adjoint_extendL2 zero_le_one (isL2Bounded_idleSign o μ₀ s)
        (isAdjoint_idleSign o μ₀ s).1] at h1

/-- **A gauge-invariant operator commutes with the projection onto the physical states.** -/
theorem IsPhysicalOperator.commute_starProjection
    {B : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
    (h : IsPhysicalOperator b bm Λ matter o μ₀ B) :
    Commute (physicalSubspace b bm Λ matter o μ₀).starProjection B :=
  commute_starProjection_of_mapsTo (fun _ hψ ↦ h.apply_mem hψ)
    fun _ hψ ↦ (h.star hl hr hM).apply_mem hψ

/-- The bounded operator of a gauge-invariant algebraic operator is gauge invariant. -/
theorem isPhysicalOperator_extendL2 {A : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} {C : ℝ}
    (hA : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) A C)
    (hg : ∀ g, LGT.conjAlgEquiv ℂ ((𝐒).gauge g) A = A)
    (hi : ∀ s, Commute (idleSign b bm o μ₀ s) A) :
    IsPhysicalOperator b bm Λ matter o μ₀ (extendL2 (configBasisL2 (E ⊕ V) (κ × m)) A) where
  gauge g := commute_extendL2 (isL2Bounded_gauge hl hr hM g) hA
    (commute_of_conjAlgEquiv_apply_eq (hg g))
  idle s := commute_extendL2 (isL2Bounded_idleSign o μ₀ s) hA (hi s)

/-- The physical states are stable under the restriction to a set of configurations given by the
total energy. -/
theorem cut_latticeEnergy_mem_physicalSubspace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) {ev : κ → ℝ}
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (a : E → ℝ) {M : V → m → ℝ}
    (hmass : ∀ v g, Commute ((matter v).charge g).val (diagonalEnd bm fun μ ↦ (M v μ : ℂ))) (c : ℝ)
    {ψ : ConfigL2 (E ⊕ V) (κ × m)} (hψ : ψ ∈ physicalSubspace b bm Λ matter o μ₀) :
    cut {k | MatterLattice.latticeEnergy ev a M k = c} ψ ∈ physicalSubspace b bm Λ matter o μ₀ := by
  have h1 : {k : E ⊕ V → κ × m | MatterLattice.latticeEnergy ev a M k = c} = {k | ∑ s,
      ((Sum.elim a 0 : E ⊕ V → ℝ) s * ev (k s).1 +
        (Sum.elim (fun _ _ ↦ 0) M : E ⊕ V → m → ℝ) s (k s).2) = c} := by
    ext k
    simp [MatterLattice.latticeEnergy, Fintype.sum_sum_type]
  have h2 (g : V → G) := cut_gaugeL2 (Λ := Λ) (matter := matter) (bm := bm) hl hr hM hT hev
    (Sum.elim a 0) (Sum.elim (fun _ _ ↦ 0) M) hmass g c ψ
  refine ⟨fun g ↦ ?_, fun k s hk ↦ ?_⟩
  · have h3 := h2 g
    rw [hψ.1 g] at h3
    rw [h1]
    exact h3.symm
  · by_cases h : k ∈ {k | MatterLattice.latticeEnergy ev a M k = c}
    · rw [cut_apply_of_mem h, hψ.2 k s hk]
    · rw [cut_apply_of_notMem h]

end Unitary

/-! ### Mesons -/

variable (b bm Λ matter) in
/-- **The meson operator** `ψ†_x U(p) ψ_y` of a path `p` from `x` to `y`, as a bounded operator. -/
def meson {x y : V} (p : Λ.Path x y) :
    ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  extendL2 (configBasisL2 (E ⊕ V) (κ × m)) ((𝐒).hopping p)

/-- The sites of a meson: its ends and the links of the path. -/
def mesonSites {x y : V} (p : Λ.Path x y) : Finset (E ⊕ V) :=
  {.inr x, .inr y} ∪ p.links.map Function.Embedding.inl

section Meson

variable {f : κ → ℕ} (hU : IsUnitaryLink b f (linkU D) (linkUrev D))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))

include hU

omit [Fintype V] [Fintype E] in
private theorem isBoundedLocal_wilsonLine [Finite V] [Finite E] {x y : V} (p : Λ.Path x y) :
    ∀ i j, IsBoundedLocal (p.links.map Function.Embedding.inl) ((𝐒).wilsonLine p i j) := by
  have _ := Fintype.ofFinite V
  have _ := Fintype.ofFinite E
  have hlink {S : Finset (E ⊕ V)} {e : E} (he : Sum.inl e ∈ S) {A A' : Module.End ℂ (Space D)}
      (h : HasDefect b A A') : IsBoundedLocal S (linkAlg V b bm e A) :=
    ⟨1, zero_le_one, (h.map (b' := configBasisL2 (E ⊕ V) (κ × m)) (linkAlg V b bm e)
      fun h ↦ isAdjoint_linkAlg e h).isL2Bounded, (configNet _ _).mem_region_of_subset
        (Finset.singleton_subset_iff.2 he)
        (isProductSum_linkAlg (V := V) (bm := bm) e h).2.mem_region⟩
  induction p with
  | nil v =>
    intro i j
    rw [GaugeSystem.wilsonLine_nil, Matrix.one_apply]
    split_ifs
    exacts [.one, .zero]
  | forward e p ih =>
    intro i j
    rw [GaugeSystem.wilsonLine_forward, Matrix.mul_apply]
    refine .sum _ fun k _ ↦ .mul (hlink ?_ (.of_unitary hU.isAdjoint hU.inv_mul i k))
      ((ih k j).mono ?_)
    · simp [Lattice.Path.links]
    · exact Finset.map_subset_map.2 fun e' h ↦ by simp [Lattice.Path.links, h]
  | backward e p ih =>
    intro i j
    rw [GaugeSystem.wilsonLine_backward, Matrix.mul_apply]
    refine .sum _ fun k _ ↦ .mul (hlink ?_ (.of_unitary hU.symm.isAdjoint hU.mul_inv i k))
      ((ih k j).mono ?_)
    · simp [Lattice.Path.links]
    · exact Finset.map_subset_map.2 fun e' h ↦ by simp [Lattice.Path.links, h]

include hM

omit [Fintype V] [Fintype E] in
/-- **The meson operators are bounded by the dimension of the representation.** -/
theorem isL2Bounded_hopping {x y : V} (p : Λ.Path x y) :
    IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) ((𝐒).hopping p) (Fintype.card n) := by
  refine isL2Bounded_dotProduct_mulVec (isAdjoint_wilsonLine hU _)
    ((𝐒).wilsonLine_reverse_mul (fun _ ↦ gaugeLink_isInvertible D) _) (fun i ↦ ?_) fun i ↦ ?_
  · exact (((hM x).creation i).map (b' := configBasisL2 (E ⊕ V) (κ × m))
      (matterAlg E b bm x) (isAdjoint_matterAlg _)).isL2Bounded
  · exact (((hM y).annihilation i).map (b' := configBasisL2 (E ⊕ V) (κ × m))
      (matterAlg E b bm y) (isAdjoint_matterAlg _)).isL2Bounded

omit [Fintype V] [Fintype E] in
theorem norm_meson_le {x y : V} (p : Λ.Path x y) :
    ‖meson b bm Λ matter p‖ ≤ Fintype.card n :=
  norm_extendL2_le (Nat.cast_nonneg _) (isL2Bounded_hopping hU hM p)

omit [Fintype V] [Fintype E] in
/-- **A meson is an operator on its ends and on the links of its path.** -/
theorem meson_mem [Finite V] [Finite E] {x y : V} (p : Λ.Path x y) :
    meson b bm Λ matter p ∈ (configNet (E ⊕ V) (κ × m)).region (mesonSites p) := by
  have _ := Fintype.ofFinite V
  have _ := Fintype.ofFinite E
  have hmat {v : V} (hv : Sum.inr v ∈ mesonSites p) {A A' : Module.End ℂ Mm}
      (h : HasDefect bm A A') : IsBoundedLocal (mesonSites p) (matterAlg E b bm v A) :=
    ⟨1, zero_le_one, (h.map (b' := configBasisL2 (E ⊕ V) (κ × m)) (matterAlg E b bm v)
      (isAdjoint_matterAlg _)).isL2Bounded, (configNet _ _).mem_region_of_subset
        (Finset.singleton_subset_iff.2 hv)
        (isProductSum_matterAlg (E := E) (b := b) v h).2.mem_region⟩
  have h1 : IsBoundedLocal (mesonSites p) ((𝐒).hopping p) :=
    .sum _ fun i _ ↦ .mul (hmat (by simp [mesonSites]) ((hM x).creation i)) <|
      .sum _ fun j _ ↦ .mul ((isBoundedLocal_wilsonLine hU p i j).mono Finset.subset_union_right)
        (hmat (by simp [mesonSites]) ((hM y).annihilation j))
  obtain ⟨-, -, -, h2⟩ := h1
  exact h2

/-- **The meson operators are gauge invariant.** -/
theorem isPhysicalOperator_meson (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹)) {x y : V} (p : Λ.Path x y) :
    IsPhysicalOperator b bm Λ matter o μ₀ (meson b bm Λ matter p) := by
  refine isPhysicalOperator_extendL2 hl hr hM (isL2Bounded_hopping hU hM p)
    (fun g ↦ GaugeSystem.conj_gauge_hopping _ g p) fun s ↦ ?_
  obtain ⟨h1, h2⟩ := commute_idleSign (b := b) (bm := bm) o μ₀ s
  refine (Subalgebra.mem_centralizer_iff ℂ).1 (hopping_mem
    (𝔖 := Subalgebra.centralizer ℂ {idleSign b bm o μ₀ s}) (fun e A ↦ ?_) (fun v A ↦ ?_) p) _ rfl
  · exact (Subalgebra.mem_centralizer_iff ℂ).2 (by rintro _ rfl; exact (h1 e A).eq)
  · exact (Subalgebra.mem_centralizer_iff ℂ).2 (by rintro _ rfl; exact (h2 v A).eq)

end Meson

end MatterSites

open RepFunctions MatterSites MatterLattice

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} [Finite m] {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)}
  {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- **Exponential clustering from a gap on the gauge-invariant states, for arbitrary
gauge-invariant terms in a net.** For all `Δ > 0` and `v > 0` there are `C` and `κ₀ > 0` such that:
let `H = ∑_e a_e E_e² + ∑_x M_x + ∑_j F_j` on a finite lattice, with real `a_e`, gauge-invariant
real functions `M_x` of the state of the matter, and bounded self-adjoint gauge-invariant operators
`F_j` in the regions `S j` of a net `𝔄` whose operators leave the other sites unchanged
(`LGT.FluxTail.IsSiteNet`), such as the operators on the sites or the even operators of fermions,
with `v` at least the sum of `‖F_j‖` over the terms that meet a given one. Let `Ω` be a normalized
gauge-invariant ground state with **(hypothesis)** the gap `Δ` on the gauge-invariant states. Let
`d` change by at most one within the sites of a term. For a gauge-invariant `B` on sites with `d =
0` and any bounded `X` on sites `Z` with `d ≥ r ≥ 1`,
`|⟨Ω, B X Ω⟩ - ⟨Ω, B Ω⟩ ⟨Ω, X Ω⟩| ≤ C (|Z| + 1) ‖B‖ ‖X‖ e^{-κ₀ r}`. -/
theorem IsLinkBasis.exists_clustering_of_net (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m)
    {Δ v : ℝ} (hΔ : 0 < Δ) (hv0 : 0 < v) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] [Fintype J] {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}
      {𝔄 : LocalNet ℂ (E ⊕ V) (ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m))}
      {a : E → ℝ} {M : V → m → ℝ} {S : J → Finset (E ⊕ V)}
      {F : J → ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
      {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ}, IsSiteNet 𝔄 → (∀ x, IsUnitaryMatter bm (matter x)) →
      (∀ x g, Commute ((matter x).charge g).val (diagonalEnd bm fun ν ↦ (M x ν : ℂ))) →
      (∀ j, F j ∈ 𝔄.region (S j)) → (∀ j, IsSelfAdjoint (F j)) →
      (∀ j, IsPhysicalOperator b bm Λ matter o μ₀ (F j)) →
      (∀ j, ∑ k ∈ near S j, ‖F k‖ ≤ v) →
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ j, F j) Ω E₀ Δ →
      ∀ {d : E ⊕ V → ℕ}, (∀ j, ∀ x ∈ S j, ∀ y ∈ S j, d x ≤ d y + 1) →
      ∀ {Y Z : Finset (E ⊕ V)}, (∀ y ∈ Y, d y = 0) → ∀ {r : ℕ}, 1 ≤ r → (∀ z ∈ Z, r ≤ d z) →
      ∀ {B X : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)},
        B ∈ 𝔄.region Y → IsPhysicalOperator b bm Λ matter o μ₀ B →
        X ∈ 𝔄.region Z →
        ‖⟪Ω, (B * X) Ω⟫_ℂ - ⟪Ω, B Ω⟫_ℂ * ⟪Ω, X Ω⟫_ℂ‖ ≤
          C * (Z.card + 1) * ‖B‖ * ‖X‖ * Real.exp (-κ₀ * r) := by
  classical
  have _ := Fintype.ofFinite m
  have hl (g) := (hb.isAdjoint_translations g).1
  have hr (g) := (hb.isAdjoint_translations g).2
  have hev (k : κ) : 0 ≤ ev k :=
    casimir_eigenvalue_nonneg hD hU μ hTh hb.haarInner_eq hb.casimir_eq k
  obtain ⟨C, κ₀, hC, hκ₀, H⟩ := FluxTail.exists_clustering_on_net hΔ hv0
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro V E J _ _ _ _ _ Λ matter 𝔄 a M S F Ω E₀ h𝔄 hM hmass hF hFs hFp hv hΩ d hd Y Z hY r hr1
    hZ B X hB hBp hX
  set u : E ⊕ V → κ × m → ℝ := Sum.elim (fun e x ↦ a e * ev x.1) fun x y ↦ M x y.2 with hu
  have hen : latticeEnergy ev a M = fun k : E ⊕ V → κ × m ↦ ∑ s, u s (k s) := by
    funext k
    rw [Fintype.sum_sum_type]
    rfl
  rw [hen] at hΩ
  refine H (u := u) (K := physicalSubspace b bm Λ matter o μ₀) h𝔄 hF hFs hv
    (fun j ↦ (hFp j).commute_starProjection hl hr hM) (fun c ψ hψ ↦ ?_) (fun η hη ↦ ?_) hΩ hd hY hr1
    hZ hB (hBp.commute_starProjection hl hr hM) hX
  · have h1 := cut_latticeEnergy_mem_physicalSubspace hl hr hM hT hb.casimir_eq a hmass c hψ
    rwa [hen] at h1
  · -- the boxes of bounded electric energies
    have hlim := tendsto_cut_of_monotone (finite_energyBox (E := E) (V := V) (m := m) hb.finite)
      monotone_energyBox (exists_mem_energyBox hev) Ω
    obtain ⟨j, hj⟩ := (hlim.eventually (Metric.ball_mem_nhds Ω hη)).exists
    have hfin : {x : κ × m | ev x.1 ≤ j}.Finite :=
      ((hb.finite j).prod Set.finite_univ).subset fun x hx ↦ ⟨hx, Set.mem_univ _⟩
    have hbox : Set.range (boxConfig fun _ : E ⊕ V ↦ hfin.toFinset) = energyBox E V m ev j := by
      ext k
      constructor
      · rintro ⟨x, rfl⟩ s
        exact hfin.mem_toFinset.1 (x s).property
      · exact fun h ↦ ⟨fun s ↦ ⟨k s, hfin.mem_toFinset.2 (h s)⟩, rfl⟩
    refine ⟨fun _ ↦ hfin.toFinset, ?_, fun ψ hψ ↦ ?_⟩
    · rw [hbox, ← sub_cut_apply]
      exact mem_ball_iff_norm'.1 hj
    · rw [hbox]
      exact cut_energyBox_mem_physicalSubspace hl hr hM hT hb.casimir_eq j hψ

/-- **Exponential clustering from a gap on the gauge-invariant states, for arbitrary
gauge-invariant terms on the sites**: `LGT.YangMills.IsLinkBasis.exists_clustering_of_net` for the
net of the operators on tensor factors. -/
theorem IsLinkBasis.exists_clustering_of_terms (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m)
    {Δ v : ℝ} (hΔ : 0 < Δ) (hv0 : 0 < v) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ {V E J : Type*} [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] [Fintype J] {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}
      {a : E → ℝ} {M : V → m → ℝ} {S : J → Finset (E ⊕ V)}
      {F : J → ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)}
      {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ}, (∀ x, IsUnitaryMatter bm (matter x)) →
      (∀ x g, Commute ((matter x).charge g).val (diagonalEnd bm fun ν ↦ (M x ν : ℂ))) →
      (∀ j, F j ∈ (configNet (E ⊕ V) (κ × m)).region (S j)) → (∀ j, IsSelfAdjoint (F j)) →
      (∀ j, IsPhysicalOperator b bm Λ matter o μ₀ (F j)) →
      (∀ j, ∑ k ∈ near S j, ‖F k‖ ≤ v) →
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ j, F j) Ω E₀ Δ →
      ∀ {d : E ⊕ V → ℕ}, (∀ j, ∀ x ∈ S j, ∀ y ∈ S j, d x ≤ d y + 1) →
      ∀ {Y Z : Finset (E ⊕ V)}, (∀ y ∈ Y, d y = 0) → ∀ {r : ℕ}, 1 ≤ r → (∀ z ∈ Z, r ≤ d z) →
      ∀ {B X : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)},
        B ∈ (configNet (E ⊕ V) (κ × m)).region Y → IsPhysicalOperator b bm Λ matter o μ₀ B →
        X ∈ (configNet (E ⊕ V) (κ × m)).region Z →
        ‖⟪Ω, (B * X) Ω⟫_ℂ - ⟪Ω, B Ω⟫_ℂ * ⟪Ω, X Ω⟫_ℂ‖ ≤
          C * (Z.card + 1) * ‖B‖ * ‖X‖ * Real.exp (-κ₀ * r) := by
  obtain ⟨C, κ₀, hC, hκ₀, H⟩ := hb.exists_clustering_of_net hT hTh bm μ₀ hΔ hv0
  exact ⟨C, κ₀, hC, hκ₀, H isSiteNet_configNet⟩

/-- **Exponential clustering with dynamical matter that commutes at different vertices, without a
cutoff.** For all `Δ > 0`, `β₀` and `q` there are `C` and `κ₀ > 0` such that: on a finite lattice
with plaquettes of four different links and with at most `q` plaquettes and hopping terms at a link
or a vertex, let `|β_p|, |t_e| ≤ β₀`, and let `Ω` be a normalized gauge-invariant ground state of
`H = ∑_e a_e E_e² + ∑_x M_x + ∑_p (β_p tr W_p + h.c.) + ∑_e (t_e ψ†_x U_e ψ_y + h.c.)` with
**(hypothesis)** the gap `Δ` on the gauge-invariant states. Let `d` change by at most one between
two sites of a plaquette or of a hopping term. For a gauge-invariant `B` on sites with `d = 0` and
any bounded `X` on sites `Z` with `d ≥ r ≥ 1`,
`|⟨Ω, B X Ω⟩ - ⟨Ω, B Ω⟩ ⟨Ω, X Ω⟩| ≤ C (|Z| + 1) ‖B‖ ‖X‖ e^{-κ₀ r}`.
The constants do not depend on the masses and on the electric couplings, nor on their bounds. -/
theorem IsLinkBasis.exists_clustering_matter (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m)
    (q : ℕ) {β₀ Δ : ℝ} (hβ₀ : 0 ≤ β₀) (hΔ : 0 < Δ) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ {V E Pq : Type*} [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] [Fintype Pq] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ}
      {M : V → m → ℝ} {a₀ a₁ M₁ : ℝ} {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ},
      MatterLattice.IsSquareLattice Λ pl → IsBoundedLatticeMatter bm matter a β t M a₀ a₁ β₀ M₁ →
      (∀ s, (Finset.univ.filter fun p ↦ s ∈ fermionSites pl p).card ≤ q) →
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ p, latticeTerm b bm Λ pl matter β t p) Ω E₀ Δ →
      ∀ {d : E ⊕ V → ℕ}, (∀ p, ∀ x ∈ fermionSites pl p, ∀ y ∈ fermionSites pl p, d x ≤ d y + 1) →
      ∀ {Y Z : Finset (E ⊕ V)}, (∀ y ∈ Y, d y = 0) → ∀ {r : ℕ}, 1 ≤ r → (∀ z ∈ Z, r ≤ d z) →
      ∀ {B X : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)},
        B ∈ (configNet (E ⊕ V) (κ × m)).region Y → IsPhysicalOperator b bm Λ matter o μ₀ B →
        X ∈ (configNet (E ⊕ V) (κ × m)).region Z →
        ‖⟪Ω, (B * X) Ω⟫_ℂ - ⟪Ω, B Ω⟫_ℂ * ⟪Ω, X Ω⟫_ℂ‖ ≤
          C * (Z.card + 1) * ‖B‖ * ‖X‖ * Real.exp (-κ₀ * r) := by
  classical
  have hl (g) := (hb.isAdjoint_translations g).1
  have hr (g) := (hb.isAdjoint_translations g).2
  obtain ⟨C₀, hC₀, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₀ hb.casimir_eq hCD
  set τ : ℝ := 2 * Fintype.card n * β₀ with hτ
  have hτ0 : 0 ≤ τ := by positivity
  obtain ⟨C, κ₀, hC, hκ₀, H⟩ := hb.exists_clustering_of_terms hT hTh bm μ₀ hΔ
    (v := 4 * (q * τ) + 1) (by positivity)
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro V E Pq _ _ _ _ _ Λ pl matter a β t M a₀ a₁ M₁ Ω E₀ hΛ h hq hΩ d hd Y Z hY r hr1 hZ B X hB
    hBp hX
  have hterm (p) := isSiteTerm_loopEnd (bm := bm) hΛ hf h.unitary p
  have hnorm (p) : ‖latticeTerm b bm Λ pl matter β t p‖ ≤ τ := by
    refine ((hterm p).norm_le _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases p with p | e
    exacts [h.plaquette_le p, h.hopping_le e]
  refine H (S := fermionSites pl) h.unitary h.mass_invariant
    (fun p ↦ ((hterm p).hasSiteProducts _).mem_region) (fun p ↦ (hterm p).isSelfAdjoint _)
    (fun p ↦ ⟨fun g ↦ commute_gaugeL2_hermitianTerm hl hr h.unitary (hterm p) _ g
      (conj_gauge_loopEnd g p).1 (conj_gauge_loopEnd g p).2, fun s ↦
      commute_extendL2_hermitianTerm (hterm p) (isL2Bounded_idleSign o μ₀ s)
        (commute_idleSign_loopEnd o μ₀ s p).1 (commute_idleSign_loopEnd o μ₀ s p).2 _⟩)
    (fun p ↦ ?_) hΩ hd hY hr1 hZ hB hBp hX
  refine (sum_near_le_sum_sites (fun p ↦ norm_nonneg _) p).trans ?_
  have h1 (s : E ⊕ V) : ∑ k with s ∈ fermionSites pl k, ‖latticeTerm b bm Λ pl matter β t k‖ ≤
      q * τ := by
    refine (Finset.sum_le_card_nsmul _ _ τ fun k _ ↦ hnorm k).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hq s) hτ0
  refine (Finset.sum_le_card_nsmul _ _ _ fun s _ ↦ h1 s).trans ?_
  rw [nsmul_eq_mul]
  have h2 : ((fermionSites pl p).card : ℝ) ≤ 4 := by exact_mod_cast card_loopSites_le hΛ p
  have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ q * τ)
  linarith

/-- **Exponential decay of the meson correlations** from a gap on the gauge-invariant states, for
every mass and every electric coupling and without a cutoff. In the setting of
`LGT.YangMills.IsLinkBasis.exists_clustering_matter`, let `p` and `p'` be two paths of the lattice,
`d = 0` on the ends and the links of `p`, and `d ≥ r ≥ 1` on those of `p'`. The mesons
`ψ†_x U(p) ψ_y` satisfy
`|⟨M(p)† M(p')⟩ - ⟨M(p)†⟩ ⟨M(p')⟩| ≤ C (|p'| + 3) e^{-κ₀ r}`, `|p'|` the number of links of `p'`. -/
theorem IsLinkBasis.exists_meson_correlation_le (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m)
    (q : ℕ) {β₀ Δ : ℝ} (hβ₀ : 0 ≤ β₀) (hΔ : 0 < Δ) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧ ∀ {V E Pq : Type*} [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] [Fintype Pq] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ}
      {M : V → m → ℝ} {a₀ a₁ M₁ : ℝ} {Ω : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ},
      MatterLattice.IsSquareLattice Λ pl → IsBoundedLatticeMatter bm matter a β t M a₀ a₁ β₀ M₁ →
      (∀ s, (Finset.univ.filter fun p ↦ s ∈ fermionSites pl p).card ≤ q) →
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ p, latticeTerm b bm Λ pl matter β t p) Ω E₀ Δ →
      ∀ {d : E ⊕ V → ℕ}, (∀ p, ∀ x ∈ fermionSites pl p, ∀ y ∈ fermionSites pl p, d x ≤ d y + 1) →
      ∀ {x y x' y' : V} (p : Λ.Path x y) (p' : Λ.Path x' y'), (∀ s ∈ mesonSites p, d s = 0) →
      ∀ {r : ℕ}, 1 ≤ r → (∀ s ∈ mesonSites p', r ≤ d s) →
        ‖⟪meson b bm Λ matter p Ω, meson b bm Λ matter p' Ω⟫_ℂ -
          ⟪meson b bm Λ matter p Ω, Ω⟫_ℂ * ⟪Ω, meson b bm Λ matter p' Ω⟫_ℂ‖ ≤
          C * (p'.links.card + 3) * Real.exp (-κ₀ * r) := by
  classical
  have hl (g) := (hb.isAdjoint_translations g).1
  have hr (g) := (hb.isAdjoint_translations g).2
  obtain ⟨C₀, hC₀, hCD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have hf := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hC₀ hb.casimir_eq hCD
  obtain ⟨C, κ₀, hC, hκ₀, H⟩ := hb.exists_clustering_matter hT hTh bm μ₀ q hβ₀ hΔ
  refine ⟨C * (Fintype.card n + 1) ^ 2, κ₀, by positivity, hκ₀, ?_⟩
  intro V E Pq _ _ _ _ _ Λ pl matter a β t M a₀ a₁ M₁ Ω E₀ hΛ h hq hΩ d hd x y x' y' p p' hp r hr1
    hp'
  have h1 := H hΛ h hq hΩ hd hp hr1 hp' (B := star (meson b bm Λ matter p))
    (star_mem_configNet_region (meson_mem hf h.unitary p))
    ((isPhysicalOperator_meson hf h.unitary hl hr p).star hl hr h.unitary)
    (meson_mem hf h.unitary p')
  rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    LinearIsometryEquiv.norm_map] at h1
  refine h1.trans ?_
  have h2 : ((mesonSites p').card : ℝ) + 1 ≤ p'.links.card + 3 := by
    have h3 : (mesonSites p').card ≤ 2 + p'.links.card :=
      (Finset.card_union_le _ _).trans (by
        rw [Finset.card_map]
        exact Nat.add_le_add_right Finset.card_le_two _)
    have h4 : ((mesonSites p').card : ℝ) ≤ 2 + p'.links.card := by exact_mod_cast h3
    linarith
  have h5 {x y : V} (p : Λ.Path x y) : ‖meson b bm Λ matter p‖ ≤ Fintype.card n + 1 :=
    (norm_meson_le hf h.unitary p).trans (by linarith)
  calc _ ≤ C * (p'.links.card + 3) * (Fintype.card n + 1) * (Fintype.card n + 1) *
        Real.exp (-κ₀ * r) := by
        gcongr
        exacts [h5 p, h5 p']
    _ = _ := by ring

end YangMills

end LGT
