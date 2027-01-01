/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PenaltyOperator
import LGTLean.Models.YangMills.VertexGaugeProducts
import LGTLean.Net.SiteProducts
import LGTLean.States.PEPS.GaugeInvariance

/-!
# The translations of a link on finitely many states

Let `s` be a finite set of states of a link that contains with a state all states of the same
electric energy. The left and the right translations of the group preserve the functions on `s`, and
act there by unitary matrices that depend continuously on the group element
(`LGT.YangMills.IsLinkBasis.exists_cutoffTranslations`). With these matrices a gauge transformation
of the vectors on `s` is that of `LGT.PEPS.gaugeOp`, which acts on the coefficients of a tensor
network (`LGT.YangMills.IsLinkBasis.forall_gaugeOp_iff`).

The matrices of a representation on an invariant set of basis vectors
(`LGT.YangMills.exists_cutoffRep`) mention no gauge theory; they belong in QICLean.
-/

open ManyBody Matrix MeasureTheory LGT.FluxTail
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

/-! ### Representations on finitely many basis vectors -/

section Cutoff

variable {G M κ : Type*} [Group G] [AddCommGroup M] [Module ℂ M] (b : Module.Basis κ ℂ M)
  (s : Finset κ)

/-- The matrix of an operator between the basis vectors in `s`. -/
def cutoffMatrix (A : Module.End ℂ M) : Matrix ↥s ↥s ℂ := .of fun i j ↦ b.repr (A (b j)) i

/-- If `B` preserves the span of the basis vectors in `s`, the matrices multiply. -/
theorem cutoffMatrix_mul (A : Module.End ℂ M) {B : Module.End ℂ M}
    (hB : ∀ j ∈ s, ∀ i ∉ s, b.repr (B (b j)) i = 0) :
    cutoffMatrix b s (A * B) = cutoffMatrix b s A * cutoffMatrix b s B := by
  classical
  ext i j
  have h1 : B (b j) = ∑ k ∈ s, b.repr (B (b j)) k • b k := by
    conv_lhs => rw [← b.linearCombination_repr (B (b j)), Finsupp.linearCombination_apply]
    refine Finsupp.sum_of_support_subset _ (fun k hk ↦ ?_) _ fun _ _ ↦ zero_smul _ _
    by_contra h
    exact Finsupp.mem_support_iff.1 hk (hB j j.property k h)
  rw [Matrix.mul_apply]
  change b.repr (A (B (b j))) i = ∑ k : ↥s, b.repr (A (b k)) i * b.repr (B (b j)) k
  conv_lhs => rw [h1]
  rw [map_sum, map_sum, Finsupp.finsetSum_apply, ← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]

/-- **A unitary representation on an invariant set of basis vectors**: it has unitary matrices that
depend continuously on the group element. -/
theorem exists_cutoffRep [DecidableEq κ] [TopologicalSpace G] (ρ : G →* Module.End ℂ M)
    (hs : ∀ g, ∀ j ∈ s, ∀ i ∉ s, b.repr (ρ g (b j)) i = 0) (hc : HasContinuousOrbits fun g ↦ ρ g)
    (hU : ∀ g, IsAdjoint b (ρ g) (ρ g⁻¹)) :
    ∃ W : G →* Matrix ↥s ↥s ℂ, (∀ g, W g = cutoffMatrix b s (ρ g)) ∧ Continuous W ∧
      ∀ g, W g ∈ unitaryGroup ↥s ℂ := by
  have h1 : cutoffMatrix b s (1 : Module.End ℂ M) = 1 := by
    ext i j
    simp only [cutoffMatrix, of_apply, one_apply_eq_self, b.repr_self, Finsupp.single_apply,
      Matrix.one_apply, Subtype.ext_iff, eq_comm]
  let W : G →* Matrix ↥s ↥s ℂ :=
    { toFun := fun g ↦ cutoffMatrix b s (ρ g)
      map_one' := by rw [map_one, h1]
      map_mul' := fun g h ↦ by rw [map_mul, cutoffMatrix_mul b s _ (hs h)] }
  refine ⟨W, fun g ↦ rfl, continuous_matrix fun i j ↦ ?_, fun g ↦ ?_⟩
  · obtain ⟨ν, _, u, z, h⟩ := hc (b j)
    have h2 : (fun g ↦ W g i j) = fun g ↦ ∑ k, u k g * b.repr (z k) i := by
      funext g
      change b.repr (ρ g (b j)) i = _
      rw [h g, map_sum, Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [h2]
    exact continuous_finsetSum _ fun k _ ↦ (u k).continuous.mul continuous_const
  · rw [mem_unitaryGroup_iff']
    have h2 : star (W g) = W g⁻¹ := by
      ext i j
      change star (b.repr (ρ g (b i)) j) = b.repr (ρ g⁻¹ (b j)) i
      rw [← basisInner_basis_right, hU g, basisInner_basis_left]
    rw [h2, ← map_mul, inv_mul_cancel, map_one]

end Cutoff

/-! ### The translations of a link -/

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}

omit [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
/-- An operator that commutes with the electric energy preserves the functions on `s`. -/
theorem IsLinkBasis.repr_eq_zero_of_commute [IsFiniteMeasure μ]
    (hb : IsLinkBasis μ hD hU T b ev o c) {s : Finset κ}
    (hs : ∀ k k', ev k = ev k' → k ∈ s → k' ∈ s) {A : Module.End ℂ (Space D)}
    (hA : Commute (casimir T) A) {j : κ} (hj : j ∈ s) {i : κ} (hi : i ∉ s) :
    b.repr (A (b j)) i = 0 := by
  by_contra h
  have h4 : casimir T (A (b j)) = (ev j : ℂ) • A (b j) := by
    rw [← mul_apply_eq_comp, hA.eq, mul_apply_eq_comp, hb.casimir_eq, map_smul]
  have h5 := repr_apply_of_eigenbasis b hb.casimir_eq (A (b j)) i
  rw [h4, map_smul, Finsupp.smul_apply, smul_eq_mul] at h5
  exact hi (hs j i (Complex.ofReal_injective (mul_right_cancel₀ h h5)) hj)

/-- **A set of states of a link is invariant** if its span is invariant under the left and the right
translations. -/
structure IsInvariantStates (b : Module.Basis κ ℂ (Space D)) (s : Finset κ) : Prop where
  /-- The left translations preserve the span. -/
  left : ∀ g, ∀ j ∈ s, ∀ i ∉ s, b.repr (leftHom D g (b j)) i = 0
  /-- The right translations preserve the span. -/
  right : ∀ g, ∀ j ∈ s, ∀ i ∉ s, b.repr (rightHom D g (b j)) i = 0

/-- A set of states that contains all states with the energies of its elements is invariant. -/
theorem IsLinkBasis.isInvariantStates [DecidableEq ι] (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) {s : Finset κ} (hs : ∀ k k', ev k = ev k' → k ∈ s → k' ∈ s) :
    IsInvariantStates b s where
  left g _ hj _ hi := hb.repr_eq_zero_of_commute hs (commute_casimir_leftHom hT g) hj hi
  right g _ hj _ hi := hb.repr_eq_zero_of_commute hs (commute_casimir_rightHom T g) hj hi

/-- A linear map that preserves the span of the basis vectors in `s`. -/
theorem repr_apply_eq_zero {b : Module.Basis κ ℂ (Space D)} {s : Finset κ}
    {A : Module.End ℂ (Space D)} (hA : ∀ j ∈ s, ∀ i ∉ s, b.repr (A (b j)) i = 0) {x : Space D}
    (hx : ∀ i ∉ s, b.repr x i = 0) : ∀ i ∉ s, b.repr (A x) i = 0 := fun i hi ↦ by
  rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  by_cases hj : j ∈ s
  · rw [hA j hj i hi, mul_zero]
  · rw [hx j hj, zero_mul]

/-- **The translations of a link on finitely many states.** Let the span of `s` be invariant under
the translations. The left and right translations act on the functions on `s` by
commuting continuous unitary representations `Lk` and `Rk` of the group. -/
theorem IsLinkBasis.exists_cutoffTranslations [DecidableEq ι] [DecidableEq κ]
    (hb : IsLinkBasis μ hD hU T b ev o c)
    {s : Finset κ} (hs : IsInvariantStates b s) :
    ∃ Lk Rk : G →* Matrix ↥s ↥s ℂ,
      (∀ g, Lk g = cutoffMatrix b s (leftHom D g)) ∧
      (∀ g, Rk g = cutoffMatrix b s (rightHom D g)) ∧ Continuous Lk ∧ Continuous Rk ∧
      (∀ g, Lk g ∈ unitaryGroup ↥s ℂ) ∧ (∀ g, Rk g ∈ unitaryGroup ↥s ℂ) ∧
      ∀ g h, Commute (Lk g) (Rk h) := by
  have hμ : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  have hl := hs.left
  have hr := hs.right
  obtain ⟨Lk, hL1, hL2, hL3⟩ := exists_cutoffRep b s (leftHom D) hl (hasContinuousOrbits_leftHom hD)
    fun g f f' ↦ by
      rw [← hb.haarInner_eq, ← hb.haarInner_eq, ← haarInner_leftHom μ hD hU g f,
        ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  obtain ⟨Rk, hR1, hR2, hR3⟩ := exists_cutoffRep b s (rightHom D) hr
    (hasContinuousOrbits_rightHom hD) fun g f f' ↦ by
      rw [← hb.haarInner_eq, ← hb.haarInner_eq, ← haarInner_rightHom μ hD hU g f,
        ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  refine ⟨Lk, Rk, hL1, hR1, hL2, hR2, hL3, hR3, fun g h ↦ ?_⟩
  rw [commute_iff_eq, hL1, hR1, ← cutoffMatrix_mul b s _ (hr h), ← cutoffMatrix_mul b s _ (hl g),
    (commute_leftHom_rightHom g h).eq]

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (Λ : Lattice V E)

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
/-- A gauge transformation acts on the vectors on `s` through the matrices of the translations. -/
theorem repr_gauge_configBasis [DecidableEq κ] {s : Finset κ} (hs : IsInvariantStates b s)
    {Lk Rk : G →* Matrix ↥s ↥s ℂ} (hLk : ∀ g, Lk g = cutoffMatrix b s (leftHom D g))
    (hRk : ∀ g, Rk g = cutoffMatrix b s (rightHom D g)) (k : V → G) (τ τ' : E → ↥s) :
    (configBasis b V E).repr (((system Λ (noMatter V D)).gauge k : Module.End ℂ _)
      (configBasis b V E fun e ↦ τ' e)) (fun e ↦ τ e) =
      ∏ e, (Lk (k (Λ.src e)) * Rk (k (Λ.dst e))) (τ e) (τ' e) := by
  have h1 : (configBasis b V E).repr (((system Λ (noMatter V D)).gauge k : Module.End ℂ _)
      (configBasis b V E fun e ↦ τ' e)) (fun e ↦ τ e) =
      (pureBasis b V E).repr (((system Λ (noMatter V D)).gauge k : Module.End ℂ _)
        (pureBasis b V E (default, fun e ↦ τ' e))) (default, fun e ↦ τ e) := by
    rw [configBasis_apply, configBasis, Module.Basis.repr_reindex_apply]
    rfl
  rw [h1, repr_gauge_pureBasis]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [hLk, hRk, ← cutoffMatrix_mul b s _ (hs.right _)]
  rfl

/-- **Gauge invariance of a vector on `s`** is that of its coefficients under the matrices of the
translations. -/
theorem IsLinkBasis.forall_gaugeOp_iff [DecidableEq ι] [DecidableEq κ]
    (hb : IsLinkBasis μ hD hU T b ev o c) {s : Finset κ} (hs : IsInvariantStates b s)
    {Lk Rk : G →* Matrix ↥s ↥s ℂ} (hLk : ∀ g, Lk g = cutoffMatrix b s (leftHom D g))
    (hRk : ∀ g, Rk g = cutoffMatrix b s (rightHom D g)) (χ : EuclideanSpace ℂ (E → ↥s)) :
    (∀ k, PEPS.gaugeOp Λ (fun _ ↦ (1 : G →* Matrix Unit Unit ℂ)) (fun _ ↦ Lk) (fun _ ↦ Rk) k
        (fun _ τ ↦ χ τ) = fun _ τ ↦ χ τ) ↔
      ∀ v g, vertexGaugeL2 b Λ v g (boxIncl (boxConfig fun _ : E ↦ s) χ) =
        boxIncl (boxConfig fun _ : E ↦ s) χ := by
  set x := ∑ τ : E → ↥s, χ τ • configBasis b V E (fun e ↦ τ e) with hx
  have hval : Function.Injective fun (τ : E → ↥s) e ↦ (τ e : κ) := boxConfig_injective
  have hx1 (τ : E → ↥s) : (configBasis b V E).repr x (fun e ↦ τ e) = χ τ := by
    rw [hx, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single τ]
    · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    · intro τ' _ h
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_of_ne' fun h' ↦ h (hval h'), smul_zero]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  have hx2 (y : E → κ) (hy : y ∉ Set.range (boxConfig fun _ : E ↦ s)) :
      (configBasis b V E).repr x y = 0 := by
    rw [hx, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun τ' _ ↦ ?_
    have h : (fun e ↦ (τ' e : κ)) ≠ y := fun h' ↦ hy ⟨τ', h'⟩
    rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne' h, smul_zero]
  have hL2 : boxIncl (boxConfig fun _ : E ↦ s) χ = toL2 (configBasis b V E) x := by
    ext y
    rw [toL2_apply]
    by_cases hy : y ∈ Set.range (boxConfig fun _ : E ↦ s)
    · obtain ⟨τ, rfl⟩ := hy
      rw [boxIncl_apply_self]
      exact (hx1 τ).symm
    · rw [hx2 y hy]
      exact Function.extend_apply' _ _ _ hy
  have h1 (k : V → G) (τ : E → ↥s) :
      PEPS.gaugeOp Λ (fun _ ↦ (1 : G →* Matrix Unit Unit ℂ)) (fun _ ↦ Lk) (fun _ ↦ Rk) k
        (fun _ τ ↦ χ τ) (fun _ ↦ ()) τ =
      (configBasis b V E).repr (((system Λ (noMatter V D)).gauge k : Module.End ℂ _) x)
        (fun e ↦ τ e) := by
    rw [PEPS.gaugeOp_eq_applyProduct, PEPS.applyProduct_apply, Fintype.sum_unique, hx, map_sum,
      map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun τ' _ ↦ ?_
    rw [map_smul, map_smul, Finsupp.smul_apply, repr_gauge_configBasis Λ hs hLk hRk,
      smul_eq_mul, mul_comm]
    simp
  have h2 (v : V) (g : G) : vertexGaugeL2 b Λ v g (boxIncl (boxConfig fun _ : E ↦ s) χ) =
      toL2 (configBasis b V E) (vertexGauge D Λ v g x) := by
    rw [hL2]
    exact extendL2_toL2 (hb.isL2Bounded_vertexGauge Λ v g) x
  simp only [h2]
  rw [hL2]
  constructor
  · intro h v g
    congr 1
    refine (configBasis b V E).repr.injective (Finsupp.ext fun y ↦ ?_)
    by_cases hy : y ∈ Set.range (boxConfig fun _ : E ↦ s)
    · obtain ⟨τ, rfl⟩ := hy
      have h3 := congrFun (congrFun (h (Pi.mulSingle v g)) fun _ ↦ ()) τ
      rw [h1] at h3
      exact h3.trans (hx1 τ).symm
    · rw [hx2 y hy, hx, map_sum, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun τ' _ ↦ ?_
      rw [map_smul, map_smul, Finsupp.smul_apply]
      refine smul_eq_zero_of_right _ ?_
      by_contra h3
      rw [repr_vertexGauge_configBasis] at h3
      refine hy ⟨fun e ↦ ⟨y e, by_contra fun h4 ↦ ?_⟩, rfl⟩
      refine Finset.prod_ne_zero_iff.1 h3 e (Finset.mem_univ e) ?_
      rw [vertexLink, mul_apply_eq_comp]
      refine repr_apply_eq_zero (hs.left _) (repr_apply_eq_zero (hs.right _) fun i hi ↦ ?_) _ h4
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne fun h5 ↦ hi (by
        rw [h5]
        exact (τ' e).property)]
  · intro h k
    have h3 : x ∈ (system Λ (noMatter V D)).physical :=
      (mem_physical_iff_vertexGauge Λ x).2 fun v g ↦ toL2_injective _ (h v g)
    funext σ τ
    rw [show σ = fun _ ↦ () from rfl, h1, (GaugeSystem.mem_physical_iff _ x).1 h3 k, hx1]

end YangMills

end LGT

end
