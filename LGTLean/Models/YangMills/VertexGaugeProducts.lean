/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PenaltyOperator
import LGTLean.Net.SiteProducts
import LGTLean.Reduction.ProductVacuum.ProductIsometry

/-!
# A gauge transformation at a vertex is one product over the links

On `ℓ²(E → κ)`, the square-summable functions of the configurations of the links in an orthonormal
eigenbasis of the electric energy of a link, the gauge transformation `Θ_v(h)` at the vertex `v` of
the pure theory of a compact gauge group

* belongs to the algebra of every set of links that contains the links at `v`
  (`LGT.YangMills.IsLinkBasis.vertexGaugeL2_mem`);
* is one product of contractions of the links, equal to `1` on the links that do not end at `v`
  (`LGT.YangMills.IsLinkBasis.hasSiteProducts_vertexGaugeL2`).

So the penalty for static charges at a vertex, `r Σ_{h ∈ s} (1 - (Θ_v(h) + Θ_v(h⁻¹))/2)`, is a sum
of at most `3 |s|` products with coefficients of modulus at most `|r|`
(`LGT.YangMills.IsLinkBasis.hasSiteProducts_vertexPenalty`). These numbers depend neither on the
lattice nor on a cutoff of the electric energy.
-/

open ManyBody MeasureTheory
open scoped TensorProduct Matrix lp

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {V E : Type*} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq E]

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A gauge transformation at `v` acts trivially on the links that do not end at `v`. -/
theorem vertexLink_eq_one (Λ : Lattice V E) {v : V} {e : E} (hs : Λ.src e ≠ v) (hd : Λ.dst e ≠ v)
    (g : G) : vertexLink (D := D) Λ v e g = 1 := by
  rw [vertexLink, Pi.mulSingle_eq_of_ne hs, Pi.mulSingle_eq_of_ne hd, map_one, map_one, one_mul]

/-- The matrix elements of a gauge transformation at a vertex. -/
theorem repr_vertexGauge_configBasis (Λ : Lattice V E) (v : V) (g : G) (x y : E → κ) :
    (configBasis b V E).repr (vertexGauge D Λ v g (configBasis b V E y)) x =
      ∏ e, b.repr (vertexLink Λ v e g (b (y e))) (x e) := by
  have h1 : (configBasis b V E).repr (vertexGauge D Λ v g (configBasis b V E y)) x =
      (pureBasis b V E).repr ((system Λ (noMatter V D)).gauge (Pi.mulSingle v g) |>.val
        (pureBasis b V E (default, y))) (default, x) := by
    rw [configBasis_apply, configBasis, Module.Basis.repr_reindex_apply]
    rfl
  rw [h1, repr_gauge_pureBasis]
  rfl

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c) (Λ : Lattice V E)

include hb

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The action of a gauge transformation on a link preserves the inner product. -/
theorem IsLinkBasis.basisInner_vertexLink (v : V) (g : G) (e : E) (f f' : Space D) :
    basisInner b (vertexLink Λ v e g f) (vertexLink Λ v e g f') = basisInner b f f' := by
  have _ : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  rw [← hb.haarInner_eq, ← hb.haarInner_eq, vertexLink, mul_apply_eq_comp, mul_apply_eq_comp,
    haarInner_leftHom, haarInner_rightHom]

theorem IsLinkBasis.vertexGaugeL2_ketL2_apply (v : V) (g : G) (x y : E → κ) :
    vertexGaugeL2 b Λ v g (ketL2 y) x = ∏ e, b.repr (vertexLink Λ v e g (b (y e))) (x e) := by
  rw [← toL2_basis_eq_ketL2 (b := configBasis b V E) y, vertexGaugeL2,
    extendL2_toL2 (hb.isL2Bounded_vertexGauge Λ v g), toL2_apply, repr_vertexGauge_configBasis]

/-- **The gauge transformation at `v` is an operator on the links at `v`.** -/
theorem IsLinkBasis.vertexGaugeL2_mem (v : V) (g : G) {S : Finset E}
    (hS : ∀ e, Λ.src e = v ∨ Λ.dst e = v → e ∈ S) :
    vertexGaugeL2 b Λ v g ∈ (configNet E κ).region S := by
  classical
  have h1 : vertexGaugeL2 b Λ v g = (productIsometry S (w := fun e ↦ vertexLink Λ v e g)
      (hb.basisInner_vertexLink Λ v g)).toContinuousLinearMap := by
    refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
    rw [hb.vertexGaugeL2_ketL2_apply, LinearIsometry.coe_toContinuousLinearMap,
      productIsometry_ketL2_apply]
    have h2 : ∀ e ∉ S, b.repr (vertexLink Λ v e g (b (y e))) (x e) =
        if x e = y e then 1 else 0 := fun e he ↦ by
      have h3 := not_or.1 (mt (hS e) he)
      rw [vertexLink_eq_one Λ h3.1 h3.2, one_apply_eq_self, Module.Basis.repr_self,
        Finsupp.single_apply]
      exact if_congr eq_comm rfl rfl
    split_ifs with h
    · refine (Finset.prod_subset (Finset.subset_univ S) fun e _ he ↦ ?_).symm
      rw [h2 e he, ite_eq_left (h e he)]
    · push Not at h
      obtain ⟨e, he, hne⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ e) (by rw [h2 e he, ite_eq_right hne])
  rw [h1]
  exact productIsometry_mem _

/-- **The gauge transformation at `v` is one product of contractions of the links at `v`.** -/
theorem IsLinkBasis.hasSiteProducts_vertexGaugeL2 (v : V) (g : G) {S : Finset E}
    (hS : ∀ e, Λ.src e = v ∨ Λ.dst e = v → e ∈ S) :
    HasSiteProducts S (vertexGaugeL2 b Λ v g) 1 1 := by
  have h1 : ∀ e, IsL2Bounded b (vertexLink Λ v e g) 1 := fun e f ↦ by
    refine le_of_eq ?_
    rw [one_mul, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_toL2, norm_sq_toL2,
      hb.basisInner_vertexLink]
  refine ⟨Unit, inferInstance, fun _ ↦ 1, fun _ e ↦ extendL2 b (vertexLink Λ v e g), by simp,
    by simp, fun _ e ↦ norm_extendL2_le zero_le_one (h1 e), fun _ e he ↦ ?_, fun x y ↦ ?_⟩
  · have h3 := not_or.1 (mt (hS e) he)
    dsimp only
    rw [vertexLink_eq_one Λ h3.1 h3.2]
    refine ext_ketL2 fun k ↦ ?_
    rw [← toL2_basis_eq_ketL2 (b := b), extendL2_toL2 (C := 1) fun f ↦ by simp]
    rfl
  · rw [hb.vertexGaugeL2_ketL2_apply, Fintype.sum_unique, one_mul]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    dsimp only
    rw [← toL2_basis_eq_ketL2 (b := b), extendL2_toL2 (h1 e), toL2_apply]

/-- **The penalty at a vertex is a sum of at most `3 |s|` products over the links at the vertex**,
with coefficients of modulus at most `|r|`. -/
theorem IsLinkBasis.hasSiteProducts_vertexPenalty (v : V) (s : Finset G) (r : ℝ) {S : Finset E}
    (hS : ∀ e, Λ.src e = v ∨ Λ.dst e = v → e ∈ S) :
    HasSiteProducts S ((r : ℂ) • ∑ h ∈ s, (1 - (1 / 2 : ℂ) •
      (vertexGaugeL2 b Λ v h + vertexGaugeL2 b Λ v h⁻¹))) |r| (s.card * 3) := by
  classical
  have h1 : HasSiteProducts S (1 : ConfigL2 E κ →L[ℂ] ConfigL2 E κ) 1 1 := by
    have h2 := hb.hasSiteProducts_vertexGaugeL2 Λ v 1 hS
    have h3 : vertexGaugeL2 b Λ v 1 = 1 := by
      refine ext_ketL2 fun k ↦ ?_
      rw [← toL2_basis_eq_ketL2 (b := configBasis b V E), vertexGaugeL2,
        extendL2_toL2 (hb.isL2Bounded_vertexGauge Λ v 1), map_one]
      rfl
    rwa [h3] at h2
  have h4 : ∀ h, HasSiteProducts S (-(1 / 2 : ℂ) • vertexGaugeL2 b Λ v h) 1 1 := fun h ↦
    ((hb.hasSiteProducts_vertexGaugeL2 Λ v h hS).smul _).mono subset_rfl (by norm_num) le_rfl
  have h5 := (HasSiteProducts.sum s fun h _ ↦ (h1.add (h4 h)).add (h4 h⁻¹)).smul (r : ℂ)
  rw [mul_one, Complex.norm_real, Real.norm_eq_abs] at h5
  convert h5 using 4 with h
  rw [neg_smul, neg_smul, smul_add, sub_eq_add_neg, neg_add, add_assoc]

end YangMills

end LGT
