/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GaugeInvariantSector
import LGTLean.Models.YangMills.LatticeResolvent
import LGTLean.Models.YangMills.LocalCoreLimit
import LGTLean.Models.YangMills.PureGaugeLevels
import LGTLean.Models.YangMills.PureGenerator
import LGTLean.Net.NearlyInvariantVectors
import LGTLean.Reduction.ProductVacuum.ProductIsometryCommutator

/-!
# Gauge-invariant vectors of the infinite lattice and of the tori

Let `f` be a gauge-invariant vector of a torus, and let `Y` be an operator on finitely many links of
`ℤ^d` in the interior of the box that represents the torus. A gauge transformation of the torus
moves `Y f` by at most `‖[U_g, Y]‖ ‖f‖`, for one gauge transformation `U_g` of `ℤ^d`
(`LGT.YangMills.IsLinkBasis.norm_linksGauge_sub_le`): only the links of `Y` matter. If `Y` is close
to a gauge-invariant quasi-local operator, the commutators are small for all `g`, and `Y f` is close
to a gauge-invariant vector of the torus. So every vector of the gauge-invariant sector of the
infinite lattice is approximated by local operators `Y` whose vectors on all large tori are nearly
gauge invariant (`LGT.YangMills.IsLinkBasis.exists_near_invariant`).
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
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c)

section Lattice

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}

include hb in
/-- The gauge transformations of the vectors of a lattice and of their link functions. -/
theorem IsLinkBasis.linkFunctions_gaugeL2 (g : V → G) (f : ℓ²((V → Unit) × (E → κ), ℂ)) :
    linkFunctions o V E (gaugeL2 b Λ g f) = linksGaugeL2 b Λ g (linkFunctions o V E f) := by
  have h0 : ∀ x, linkFunctions o V E (toL2 (pureBasis b V E) x) = toL2 (configBasis b V E) x :=
    fun x ↦ lp.ext (funext fun k ↦ by
      have h1 := linkFunctions_apply o (toL2 (pureBasis b V E) x) (fun _ ↦ (), k)
      rw [h1, toL2_apply, toL2_apply, configBasis, Module.Basis.repr_reindex_apply]
      rfl)
  have key : (linkFunctions o V E).toContinuousLinearMap ∘L gaugeL2 b Λ g =
      linksGaugeL2 b Λ g ∘L (linkFunctions o V E).toContinuousLinearMap := by
    refine clm_ext_basis (pureBasis b V E) fun k ↦ ?_
    change linkFunctions o V E (gaugeL2 b Λ g (toL2 _ _)) =
      linksGaugeL2 b Λ g (linkFunctions o V E (toL2 _ _))
    rw [hb.gaugeL2_toL2, h0, h0, linksGaugeL2, extendL2_toL2 (isL2Bounded_linksGauge hb g)]
  exact DFunLike.congr_fun key f

end Lattice

variable {d : ℕ}

/-- **A gauge transformation of the torus on a local vector.** -/
theorem IsLinkBasis.norm_linksGauge_sub_le {L : ℕ} [NeZero L] {u : Fin d → ℤ}
    {B : Finset (IntLink d)} (hB : ∀ t ∈ B, InBox u L 1 t.1)
    {Y : ConfigL2 (IntLink d) κ →L[ℂ] ConfigL2 (IntLink d) κ}
    (hY : Y ∈ (configNet (IntLink d) κ).region B) (g : (Fin d → ZMod L) → G)
    {f : ℓ²(((Fin d → ZMod L) → Unit) × ((Fin d → ZMod L) × Fin d → κ), ℂ)}
    (hf : linkFunctions o _ _ f ∈ invariantLinks b (hypercubicTorus L d)) :
    ∃ (F : Finset (Fin d → ℤ)) (g' : (Fin d → ℤ) → G), (∀ y ∉ F, g' y = 1) ∧
      ‖linksGaugeL2 b (hypercubicTorus L d) g (linkFunctions o _ _
          (latticeOperator o (Fin d → ZMod L) (torusLinkEmb u L) Y f)) -
        linkFunctions o _ _ (latticeOperator o (Fin d → ZMod L) (torusLinkEmb u L) Y f)‖ ≤
        ‖hb.latticeGauge F g' * Y - Y * hb.latticeGauge F g'‖ * ‖f‖ := by
  classical
  set η := torusLinkEmb u L with hη
  set F : Finset (Fin d → ℤ) := B.image (fun t ↦ t.1) ∪ B.image fun t ↦ t.1 + Pi.single t.2 1
    with hF
  set g' : (Fin d → ℤ) → G := fun y ↦ if y ∈ F then g fun i ↦ ((y i - u i : ℤ) : ZMod L) else 1
    with hg'
  refine ⟨F, g', fun y hy ↦ ite_eq_right hy, ?_⟩
  -- the factors of the gauge transformation of the torus
  set w : IntLink d → Module.End ℂ (Space D) := Function.extend η (fun e ↦
    ((gaugeLink D).leftRight (g ((hypercubicTorus L d).src e), g ((hypercubicTorus L d).dst e)) :
      Module.End ℂ (Space D))) 1 with hw
  have hwη : ∀ e, w (η e) = ((gaugeLink D).leftRight (g ((hypercubicTorus L d).src e),
      g ((hypercubicTorus L d).dst e)) : Module.End ℂ (Space D)) := fun e ↦
    η.injective.extend_apply _ _ e
  have hwi : ∀ t f f', basisInner b (w t f) (w t f') = basisInner b f f' := fun t f f' ↦ by
    by_cases ht : ∃ e, η e = t
    · obtain ⟨e, rfl⟩ := ht
      rw [hwη, ← hb.haarInner_eq, ← hb.haarInner_eq, haarInner_leftRight μ hD hU,
        ← mul_apply_eq_comp, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
        one_apply_eq_self]
    · rw [hw, Function.extend_apply' _ _ _ ht]
      rfl
  set J := embedL2 (placeLinks o (Fin d → ZMod L) η) with hJ
  set Df : Finset (IntLink d) := Finset.univ.image η with hDf
  have hrange : ∀ t ∈ B, t ∈ Set.range η := fun t ht ↦
    mem_range_of_inBox (agreesOnBox_hypercubicTorus u L) (hB t ht)
  have hW : ∀ f, productIsometry Df hwi (J f) = J (gaugeL2 b (hypercubicTorus L d) g f) :=
    hb.productIsometry_embedL2 hwi hwη
      (fun t ht ↦ .inl (by
        obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 ht
        exact ⟨e, rfl⟩))
      fun e he ↦ absurd (Finset.mem_image_of_mem _ (Finset.mem_univ e)) he
  have hfix : gaugeL2 b (hypercubicTorus L d) g f = f := by
    refine (linkFunctions o _ _).injective ?_
    rw [hb.linkFunctions_gaugeL2]
    exact mem_invariantLinks.1 hf g
  have hYJ : ∀ f, J (latticeOperator o (Fin d → ZMod L) η Y f) = Y (J f) := fun f ↦
    embedL2_latticeOperator hrange hY f
  have h1 : ‖linksGaugeL2 b (hypercubicTorus L d) g (linkFunctions o _ _
      (latticeOperator o (Fin d → ZMod L) η Y f)) -
        linkFunctions o _ _ (latticeOperator o (Fin d → ZMod L) η Y f)‖ =
      ‖productIsometry Df hwi (Y (J f)) - Y (productIsometry Df hwi (J f))‖ := by
    rw [← hb.linkFunctions_gaugeL2, ← map_sub, LinearIsometry.norm_map, ← J.norm_map, map_sub,
      ← hW, hYJ, hW f, hfix]
  have hBD : B ⊆ Df := fun t ht ↦ by
    obtain ⟨e, he⟩ := hrange t ht
    exact Finset.mem_image.2 ⟨e, Finset.mem_univ _, he⟩
  have hBF : B ⊆ adjacentLinks F := fun t ht ↦ by
    by_contra h
    exact (notMem_of_notMem_adjacentLinks h).1
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht))
  have hcast : ∀ (x : Fin d → ZMod L), (fun i ↦ ((u i + ((x i).val : ℤ) - u i : ℤ) : ZMod L)) = x :=
    fun x ↦ funext fun i ↦ by simp
  have hww : ∀ t ∈ B, w t = linkGauge D g' t := fun t ht ↦ by
    obtain ⟨e, rfl⟩ := hrange t ht
    have e1 : g' (η e).1 = g ((hypercubicTorus L d).src e) := by
      have h2 : (η e).1 ∈ F := Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht)
      simp only [hg', ite_eq_left h2]
      exact congrArg g (hcast e.1)
    have e2 : g' ((η e).1 + Pi.single (η e).2 1) = g ((hypercubicTorus L d).dst e) := by
      have h2 : (η e).1 + Pi.single (η e).2 1 ∈ F :=
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, ht, rfl⟩)
      have h3 : (e.1 e.2).val + 1 < L := by
        have h4 := hB _ ht e.2
        change u e.2 + 1 ≤ u e.2 + ((e.1 e.2).val : ℤ) ∧
          u e.2 + ((e.1 e.2).val : ℤ) + 1 < u e.2 + L at h4
        omega
      simp only [hg', ite_eq_left h2]
      have h5 := torusLinkEmb_add_single (u := u) h3
      refine congrArg g ?_
      refine Eq.trans ?_ (hcast (e.1 + Pi.single e.2 1))
      funext i
      exact congrArg (fun z : ℤ ↦ ((z - u i : ℤ) : ZMod L)) (congrFun h5 i).symm
    rw [hwη, linkGauge, e1, e2]
  rw [h1, norm_commutator_productIsometry hwi (hb.basisInner_linkGauge g') hBD hBF hww hY]
  refine le_trans (le_of_eq ?_) ((ContinuousLinearMap.le_opNorm _ (J f)).trans_eq
    (by rw [J.norm_map]))
  rfl

/-- **The vectors of the gauge-invariant sector are approximated by local operators whose vectors on
all large tori are nearly gauge invariant.** -/
theorem IsLinkBasis.exists_near_invariant {a : ℝ} {β : ℂ} {ρ : ℝ}
    (hs : IsUniformStrongCoupling (Fintype.card n) d c a β ρ) {I : Type*} {l : Filter I}
    {P : I → ℕ} [∀ i, NeZero (P i)] {u : I → Fin d → ℤ}
    (hbox : ∀ y : Fin d → ℤ, ∀ m, ∀ᶠ i in l, InBox (u i) (P i) m y)
    {Ω : ∀ i, ℓ²(((Fin d → ZMod (P i)) → Unit) × ((Fin d → ZMod (P i)) × Fin d → κ), ℂ)}
    (hΩ : ∀ i, ‖Ω i‖ = 1)
    (hΩi : ∀ i, linkFunctions o _ _ (Ω i) ∈ invariantLinks b (hypercubicTorus (P i) d))
    {x : (hb.infiniteVolumeFunctional hs).GNS} (hx : x ∈ hb.gaugeInvariantSector hs) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ Y : localOperators d κ, ‖x - hb.localVacuumVector hs Y‖ ≤ ε ∧ ∀ᶠ i in l, ∃ w,
      linkFunctions o _ _ w ∈ invariantLinks b (hypercubicTorus (P i) d) ∧
        ‖localVector o (torusLinkEmb (u i) (P i)) (Ω i) Y - w‖ ≤ ε := by
  classical
  obtain ⟨_, ⟨X, hX, rfl⟩, hxX⟩ := Metric.mem_closure_iff.1 hx (ε / 2) (by positivity)
  obtain ⟨δ, hδ, hXδ⟩ := Metric.continuous_iff.1
    (continuous_gnsVector (hb.infiniteVolumeFunctional hs)) X (ε / 2) (by positivity)
  have hXq := X.property
  change X.val ∈ (configNet (IntLink d) κ).quasiLocal at hXq
  rw [← SetLike.mem_coe, LocalNet.coe_quasiLocal] at hXq
  obtain ⟨Y, hY, hXY⟩ := Metric.mem_closure_iff.1 hXq (min δ (ε / 2)) (by positivity)
  obtain ⟨B, hB⟩ := Set.mem_iUnion.1 hY
  let Y' : localOperators d κ := ⟨Y, mem_localOperators.2 ⟨B, hB⟩⟩
  refine ⟨Y', ?_, ?_⟩
  · have h1 := hXδ ⟨Y, LocalNet.region_le_quasiLocal _ _ hB⟩ (by
      rw [dist_comm]
      exact hXY.trans_le (min_le_left _ _))
    have h2 := (dist_triangle x (gnsVector (hb.infiniteVolumeFunctional hs) X)
      (hb.localVacuumVector hs Y')).trans (add_le_add hxX.le
        ((dist_comm _ _).trans_le h1.le))
    rw [dist_eq_norm] at h2
    linarith
  · filter_upwards [B.eventually_all.2 fun t _ ↦ hbox t.1 1] with i hi
    -- the gauge transformations of the torus move the vector little
    set f := linkFunctions o _ _ (localVector o (torusLinkEmb (u i) (P i)) (Ω i) Y') with hf
    have h1 : ∀ g, ‖linksGaugeL2 b (hypercubicTorus (P i) d) g f - f‖ ≤ ε := fun g ↦ by
      obtain ⟨F, g', hg', h2⟩ := hb.norm_linksGauge_sub_le hi hB g (hΩi i)
      refine h2.trans ?_
      rw [hΩ, mul_one]
      set W := hb.latticeGauge F g' with hW
      have h3 : W * Y - Y * W = W * (Y - X.val) - (Y - X.val) * W := by
        have h4 : W * X.val = X.val * W := (hb.mem_gaugeInvariantOperators.1 hX F g' hg').eq
        rw [mul_sub, sub_mul, h4]
        abel
      have h5 : ‖W‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
      have h6 : ‖Y - X.val‖ ≤ ε / 2 := by
        rw [← dist_eq_norm, dist_comm]
        exact hXY.le.trans (min_le_right _ _)
      rw [h3]
      refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
      nlinarith [norm_nonneg W, norm_nonneg (Y - X.val)]
    obtain ⟨z, hz, hzf⟩ := exists_invariant_of_near
      (U := fun g ↦ linksGaugeL2 b (hypercubicTorus (P i) d) g)
      (fun g x ↦ norm_linksGaugeL2 hb g x) (fun g h x ↦ linksGaugeL2_mul hb g h x) h1
    obtain ⟨w, hw⟩ := linkFunctions_surjective o (Fin d → ZMod (P i))
      ((Fin d → ZMod (P i)) × Fin d) z
    refine ⟨w, ?_, ?_⟩
    · rw [hw]
      exact mem_invariantLinks.2 hz
    · rw [← (linkFunctions o _ _).norm_map, map_sub, hw, norm_sub_rev]
      exact hzf

end YangMills

end LGT

end
