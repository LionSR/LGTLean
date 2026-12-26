/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PatternTorus
import LGTLean.Examples.TorusReflectedLoops
import LGTLean.Models.YangMills.LoopLaw
import LGTLean.Net.KernelSampling
import LGTLean.Net.KernelTorusOrder
import LGTLean.Reduction.ThermalCutoffLimit

/-!
# Reflection positivity of the law of the Polyakov loops

The pure gauge theory of a compact group of unitary matrices of **determinant one** on the torus
`(ℤ/L)^d`, `L > 2` even, **without a truncation of the links**, with

`H = a Σ_e E_e² + β Σ_p (tr U_p + h.c.)`, `a ≥ 0`, one real coefficient **`β ≤ 0`** of all squares.

The weight of the Polyakov loops `g : (ℤ/L)^d → G` at the inverse temperature `β₀` is
`Z(g) = Tr (e^{-β₀ H} Γ(g))` (`LGT.YangMills.loopPartition`). For every reflection `ϑ` of the torus
through the centres of links and at every temperature:

* `Z` is a positive definite kernel in the values of `g` on the two halves
  (`LGT.YangMills.IsPureThermal.sum_loopPartition_nonneg`);
* `∫ Z(g) F(g) F(g ∘ ϑ)‾ dg ≥ 0` for every bounded measurable function `F` of the loops in one half
  (`LGT.YangMills.IsPureThermal.integral_loopPartition_nonneg`). The reflection does not transform
  the group elements: there is no inverse and no complex conjugation.

On every finite lattice `Z` is continuous and bounded by the partition function without the Gauss
law (`LGT.YangMills.IsPureThermal.continuous_loopPartition`,
`LGT.YangMills.IsPureThermal.norm_loopPartition_le`).

`Z(g) ≥ 0` is **not** proved here. It is a hypothesis of
`LGT.YangMills.IsPureThermal.isReflectedLaw`, which puts these facts together in the form
`LGT.IsReflectedLaw`. Reflection positivity itself does not need it.

*Proof.* The matrices of the operators between the basis states with an electric energy of at most
`r` on every link are those of `LGTLean/Examples/TorusReflectedLoops.lean`, where the kernel is
positive definite. The limit `r → ∞` is `LGT.IsThermalFamily.nonneg_of_cutoffs`, and the integral is
a mean over independent samples of the loops (`LGT.integral_kernel_nonneg`).
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions LGT.ProductVacuum
open scoped Kronecker ComplexOrder InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open LatticeReflection

/-! ### The operators below the cutoff -/

section Box

variable {κ E : Type*}

variable (E) in
/-- **The configurations of the links below the cutoff** `ev k ≤ r`. -/
def linkBox (ev : κ → ℝ) (r : ℝ) : (E → {k // ev k ≤ r}) ↪ (E → κ) where
  toFun x e := x e
  inj' _ _ h := funext fun e ↦ Subtype.ext (congrFun h e)

@[simp]
theorem linkBox_apply (ev : κ → ℝ) (r : ℝ) (x : E → {k // ev k ≤ r}) (e : E) :
    linkBox E ev r x e = x e := rfl

variable [Fintype E] [DecidableEq E] {ev : κ → ℝ} {r : ℝ} [Fintype {k // ev k ≤ r}]

/-- The matrix of a product of operators on disjoint sets of links. -/
theorem compressMatrix_linkBox_mul {A A' : Finset E} (hA : Disjoint A A')
    {O O' : ConfigL2 E κ →L[ℂ] ConfigL2 E κ} (hO : O ∈ (configNet E κ).region A)
    (hO' : O' ∈ (configNet E κ).region A') : compressMatrix (linkBox E ev r) (O * O') =
      compressMatrix (linkBox E ev r) O * compressMatrix (linkBox E ev r) O' := by
  classical
  ext x y
  set w : E → {k // ev k ≤ r} := A.piecewise y x with hw
  have hw' : A.piecewise (linkBox E ev r y) (linkBox E ev r x) = linkBox E ev r w := by
    funext e
    by_cases he : e ∈ A <;> simp [hw, he]
  rw [compressMatrix_apply, configNet_mul_apply hA hO hO', hw', Matrix.mul_apply,
    Finset.sum_eq_single w]
  · rfl
  · intro v _ hv
    by_contra h0
    refine hv (funext fun e ↦ Subtype.ext ?_)
    have h1 := left_ne_zero_of_mul h0
    have h2 := right_ne_zero_of_mul h0
    rw [compressMatrix_apply] at h1 h2
    by_cases he : e ∈ A
    · rw [hw, Finset.piecewise_eq_of_mem _ _ _ he]
      by_contra h3
      exact h2 ((mem_configNet_region_iff.1 hO').1 _ _
        ⟨e, Finset.disjoint_left.1 hA he, h3⟩)
    · rw [hw, Finset.piecewise_eq_of_notMem _ _ _ he]
      by_contra h3
      exact h1 ((mem_configNet_region_iff.1 hO).1 _ _ ⟨e, he, fun h4 ↦ h3 h4.symm⟩)
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

end Box

section Gauge

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c₀) {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {Λ : Lattice V E}

omit [μ.IsOpenPosMeasure] in
include hb in
/-- A gauge transformation is an isometry. -/
theorem isL2Bounded_linksGauge (g : V → G) : IsL2Bounded (configBasis b V E)
    ((system Λ (noMatter V D)).gauge g : Module.End ℂ _) 1 := fun x ↦ by
  have hr := isMulRightInvariant_of_compactSpace μ
  have h1 : ∀ x, ‖toL2 (configBasis b V E) x‖ = ‖toL2 (pureBasis b V E) x‖ := fun x ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_toL2, norm_sq_toL2,
      basisInner_configBasis]
  rw [h1, h1, hb.norm_toL2_gauge, one_mul]

omit [μ.IsOpenPosMeasure] in
include hb in
/-- The matrix elements of a gauge transformation. -/
theorem linksGaugeL2_ketL2 (g : V → G) (x y : E → κ) : linksGaugeL2 b Λ g (ketL2 y) x =
    ∏ e, b.repr ((leftHom D (g (Λ.src e)) * rightHom D (g (Λ.dst e))) (b (y e))) (x e) := by
  classical
  rw [← toL2_basis_eq_ketL2 (b := configBasis b V E), linksGaugeL2,
    extendL2_toL2 (isL2Bounded_linksGauge hb g), toL2_apply, configBasis_apply, configBasis,
    Module.Basis.repr_reindex_apply]
  exact repr_gauge_pureBasis b g (default, y) (default, x)

end Gauge

section Operators

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {n : Type*} [Fintype n] [LinearOrder n]
  {D : G →* Matrix n n ℂ} {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D} {κ : Type*} [DecidableEq κ]
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c₀) {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {Λ : Lattice V E} {r : ℝ} [Fintype {k // ev k ≤ r}]

omit [Fintype {k // ev k ≤ r}] in
/-- **The matrix of a link variable.** -/
theorem compressMatrix_siteOperator {A : Matrix n n (Module.End ℂ (Space D))}
    (hA : IsIsometricMatrix b A) (e : E) (i j : n) :
    compressMatrix (linkBox E ev r) (siteOperator hA e i j) =
      oneSite e (boxMatrix b (ev · ≤ r) (A i j)) := by
  ext x y
  rw [compressMatrix_apply, oneSite, piKronecker_apply]
  by_cases h : ∀ s ≠ e, x s = y s
  · rw [siteOperator_apply hA e i j (x := linkBox E ev r x) (y := linkBox E ev r y)
        fun s hs ↦ congrArg Subtype.val (h s hs),
      Finset.prod_eq_single e (fun s _ hs ↦ by rw [ite_eq_right hs, h s hs, Matrix.one_apply_eq])
        fun h0 ↦ (h0 (Finset.mem_univ e)).elim, ite_eq_left rfl, boxMatrix_apply]
    rfl
  · push Not at h
    obtain ⟨s, hs, hne⟩ := h
    rw [siteOperator_apply_of_ne hA e i j ⟨s, hs, fun h0 ↦ hne (Subtype.ext h0)⟩,
      Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs, hne])]

/-- **The matrix of a Wilson line** along a path that follows no link twice. -/
theorem compressMatrix_lineOperator {v w : V} (p : Λ.Path v w)
    (hp : (p.steps.map Prod.fst).Nodup) (i j : n) :
    compressMatrix (linkBox E ev r) (hb.lineOperator p.steps i j) = linkLine b ev r p i j := by
  have hstep : ∀ (e : E) (s : Bool) {v w : V} (p : Λ.Path v w), e ∉ p.steps.map Prod.fst →
      (∀ i j, compressMatrix (linkBox E ev r) (hb.lineOperator p.steps i j) =
        linkLine b ev r p i j) → ∀ i j,
      compressMatrix (linkBox E ev r) (hb.lineOperator ((e, s) :: p.steps) i j) =
        ∑ k, oneSite e (boxMatrix b (ev · ≤ r) (stepMatrix D s i k)) * linkLine b ev r p k j := by
    intro e s v w p he ih i j
    rw [IsLinkBasis.lineOperator, List.map_cons, List.prod_cons, Matrix.mul_apply,
      compressMatrix_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← ih, ← compressMatrix_siteOperator (hb.isIsometricMatrix s)]
    refine compressMatrix_linkBox_mul (A := {e}) (A' := (p.steps.map Prod.fst).toFinset)
      (by simpa using he) (siteOperator_mem (hb.isIsometricMatrix s) _ _ _)
      (hb.lineOperator_mem (fun t ht ↦ ?_) _ _)
    exact List.mem_toFinset.2 (List.mem_map_of_mem ht)
  induction p generalizing i j with
  | nil v =>
    rw [Lattice.Path.steps, IsLinkBasis.lineOperator, List.map_nil, List.prod_nil,
      Matrix.one_apply, linkLine]
    by_cases hij : i = j
    · rw [ite_eq_left hij]
      ext x y
      simp [compressMatrix_apply, hij, ketL2_apply, Matrix.one_apply, funext_iff,
        Subtype.ext_iff]
    · rw [ite_eq_right hij]
      ext x y
      simp [compressMatrix_apply, hij]
  | forward e p ih =>
    rw [Lattice.Path.steps, List.map_cons, List.nodup_cons] at hp
    exact hstep e false p hp.1 (fun i j ↦ ih hp.2 i j) i j
  | backward e p ih =>
    rw [Lattice.Path.steps, List.map_cons, List.nodup_cons] at hp
    exact hstep e true p hp.1 (fun i j ↦ ih hp.2 i j) i j

/-- **The matrix of the magnetic energy** with one real coefficient. -/
theorem compressMatrix_magneticOperator (q : Σ x : V, Λ.Path x x)
    (hq : (q.2.steps.map Prod.fst).Nodup) (β : ℝ) :
    compressMatrix (linkBox E ev r) (hb.magneticOperator (β : ℂ) q.2.steps) =
      (β : ℂ) • linkSquare b ev r q := by
  have h1 : reverseSteps q.2.steps = q.2.reverse.steps := by
    rw [reverseSteps, Lattice.Path.steps_reverse]
  have h2 : (q.2.reverse.steps.map Prod.fst).Nodup := by
    rw [← h1, reverseSteps, List.map_reverse, List.map_map, List.nodup_reverse]
    exact hq
  have h3 : star (β : ℂ) = β := Complex.conj_ofReal β
  rw [IsLinkBasis.magneticOperator, h1, h3, compressMatrix_add_smul, ← smul_add, linkSquare,
    Finset.sum_add_distrib, IsLinkBasis.loopOperator, IsLinkBasis.loopOperator, Matrix.trace,
    Matrix.trace, compressMatrix_sum, compressMatrix_sum]
  congr 2
  · exact Finset.sum_congr rfl fun i _ ↦ compressMatrix_lineOperator hb q.2 hq i i
  · exact Finset.sum_congr rfl fun i _ ↦ compressMatrix_lineOperator hb q.2.reverse h2 i i

omit [Fintype {k // ev k ≤ r}] in
include hb in
/-- **The electric energy below the cutoff.** -/
theorem diagonal_linkBox_energy (a : E → ℝ) :
    diagonal (fun x ↦ ((∑ e, a e * ev (linkBox E ev r x e) : ℝ) : ℂ)) =
      loopEnergy b ev r T a := by
  have h1 : boxMatrix b (ev · ≤ r) (casimir T) =
      diagonal fun k : {k // ev k ≤ r} ↦ ((ev k : ℝ) : ℂ) := by
    ext k l
    rw [boxMatrix_apply, hb.casimir_eq, map_smul, Finsupp.smul_apply, b.repr_self,
      Finsupp.single_apply, diagonal_apply]
    by_cases hkl : k = l
    · simp [hkl]
    · have h2 : (l : κ) ≠ k := fun h ↦ hkl (Subtype.ext h.symm)
      simp [hkl, h2]
  have h2 : ∀ e : E, oneSite e (boxMatrix b (ev · ≤ r) (casimir T)) =
      diagonal fun x : E → {k // ev k ≤ r} ↦ ((ev (x e) : ℝ) : ℂ) := fun e ↦ by
    have h3 : (fun e' ↦ if e' = e then boxMatrix b (ev · ≤ r) (casimir T) else 1) =
        fun e' ↦ diagonal fun k : {k // ev k ≤ r} ↦
          if e' = e then ((ev k : ℝ) : ℂ) else 1 := by
      funext e'
      by_cases he : e' = e
      · simp [he, h1]
      · simp [he]
    rw [oneSite, h3, piKronecker_diagonal]
    congr 1
    funext x
    simp
  ext x y
  simp only [loopEnergy, h2, Matrix.sum_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp
  · simp [hxy]

omit [Fintype {k // ev k ≤ r}] [DecidableEq κ] [μ.IsOpenPosMeasure] in
include hb in
/-- **The matrix of a gauge transformation.** -/
theorem compressMatrix_linksGaugeL2 (g : V → G) :
    compressMatrix (linkBox E ev r) (linksGaugeL2 b Λ g) = loopGauge b ev r Λ.src Λ.dst g := by
  ext x y
  rw [compressMatrix_apply, linksGaugeL2_ketL2 hb, loopGauge, piKronecker_apply]
  rfl

end Operators

/-! ### Continuity of the weight -/

section Continuity

private theorem isClosed_continuous {X H : Type*} [TopologicalSpace X] [NormedAddCommGroup H]
    {F : H → X → ℂ} {C : ℝ} (hC : 0 ≤ C) (hF : ∀ u v x, ‖F u x - F v x‖ ≤ C * ‖u - v‖) :
    IsClosed {u | Continuous (F u)} := by
  refine isClosed_of_closure_subset fun u hu ↦ ?_
  refine continuous_of_uniform_approx_of_continuous fun U hU ↦ ?_
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
  obtain ⟨v, hv, huv⟩ := Metric.mem_closure_iff.1 hu (ε / (C + 1)) (by positivity)
  refine ⟨F v, hv, fun x ↦ hεU ?_⟩
  rw [dist_eq_norm] at huv ⊢
  refine (hF u v x).trans_lt ?_
  rw [lt_div_iff₀ (by positivity)] at huv
  nlinarith [norm_nonneg (u - v)]

/-- **A bounded family of operators with continuous matrix elements is weakly continuous.** -/
theorem continuous_inner_of_matrix {X Z : Type*} [TopologicalSpace X]
    {A : X → ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} (hA : ∀ x f, ‖A x f‖ ≤ ‖f‖)
    (h : ∀ i j, Continuous fun x ↦ A x (ketL2 j) i) (φ ψ : ℓ²(Z, ℂ)) :
    Continuous fun x ↦ ⟪φ, A x ψ⟫_ℂ := by
  classical
  have h1 : ∀ i (ψ : ℓ²(Z, ℂ)), Continuous fun x ↦ ⟪ketL2 i, A x ψ⟫_ℂ := fun i ψ ↦ by
    have hcl : IsClosed {ψ : ℓ²(Z, ℂ) | Continuous fun x ↦ ⟪ketL2 i, A x ψ⟫_ℂ} := by
      refine isClosed_continuous (F := fun ψ x ↦ ⟪ketL2 i, A x ψ⟫_ℂ) (C := ‖ketL2 i‖)
        (norm_nonneg _) fun u v x ↦ ?_
      rw [← inner_sub_right, ← map_sub]
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hA x _) (norm_nonneg _))
    refine hcl.mem_of_tendsto (hasSum_smul_ketL2 ψ) (Filter.Eventually.of_forall fun F ↦ ?_)
    change Continuous fun x ↦ ⟪ketL2 i, A x (∑ j ∈ F, ψ j • ketL2 j)⟫_ℂ
    simp only [map_sum, map_smul, inner_sum, inner_smul_right, inner_ketL2]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (h i j)
  have hcl : IsClosed {φ : ℓ²(Z, ℂ) | Continuous fun x ↦ ⟪φ, A x ψ⟫_ℂ} := by
    refine isClosed_continuous (F := fun φ x ↦ ⟪φ, A x ψ⟫_ℂ) (C := ‖ψ‖)
      (norm_nonneg _) fun u v x ↦ ?_
    rw [← inner_sub_left, mul_comm]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hA x _) (norm_nonneg _))
  refine hcl.mem_of_tendsto (hasSum_smul_ketL2 φ) (Filter.Eventually.of_forall fun F ↦ ?_)
  change Continuous fun x ↦ ⟪∑ i ∈ F, φ i • ketL2 i, A x ψ⟫_ℂ
  simp only [sum_inner, inner_smul_left]
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (h1 i ψ)

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}
  {hb : IsLinkBasis μ hD hU T b ev o c₀} {V E P η : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] [Fintype P] {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ}
  {β : P → ℂ} {β₀ : ℝ} {ψ : η → ConfigL2 E κ} {lam p : η → ℝ} {z : ℝ}

include hD in
theorem continuous_repr_leftHom_mul_rightHom (v w : V) (f : Space D) (k : κ) :
    Continuous fun g : V → G ↦ b.repr ((leftHom D (g v) * rightHom D (g w)) f) k := by
  obtain ⟨K, _, u, x, h⟩ := hasContinuousOrbits_rightHom hD f
  have h1 : ∀ g : V → G, b.repr ((leftHom D (g v) * rightHom D (g w)) f) k =
      ∑ j, u j (g w) * b.repr (leftHom D (g v) (x j)) k := fun g ↦ by
    rw [mul_apply_eq_comp, h]
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  simp only [h1]
  refine continuous_finsetSum _ fun j _ ↦ ((u j).continuous.comp (continuous_apply w)).mul ?_
  obtain ⟨K', _, u', x', h'⟩ := hasContinuousOrbits_leftHom hD (x j)
  have h2 : ∀ g : V → G, b.repr (leftHom D (g v) (x j)) k =
      ∑ i, u' i (g v) * b.repr (x' i) k := fun g ↦ by
    rw [h']
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  simp only [h2]
  exact continuous_finsetSum _ fun i _ ↦
    ((u' i).continuous.comp (continuous_apply v)).mul continuous_const

include hb in
theorem norm_linksGaugeL2_apply_le (g : V → G) (f : ConfigL2 E κ) :
    ‖linksGaugeL2 b Λ g f‖ ≤ ‖f‖ := by
  refine (denseRange_toL2 (configBasis b V E)).induction_on
    (p := fun f ↦ ‖linksGaugeL2 b Λ g f‖ ≤ ‖f‖) f
    (isClosed_le (linksGaugeL2 b Λ g).continuous.norm continuous_norm) fun x ↦ ?_
  have h1 := isL2Bounded_linksGauge (Λ := Λ) hb g
  rw [linksGaugeL2, extendL2_toL2 h1]
  simpa using h1 x

/-- **The weight of the Polyakov loops is continuous.** -/
theorem IsPureThermal.continuous_loopPartition (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z) :
    Continuous (loopPartition b Λ β₀ ψ lam) := by
  refine continuous_tsum (fun k ↦ continuous_const.mul (continuous_inner_of_matrix
    (norm_linksGaugeL2_apply_le (hb := hb)) (fun x y ↦ ?_) (ψ k) (ψ k))) h.thermal.summable_exp
      fun k g ↦ ?_
  · simp only [linksGaugeL2_ketL2 hb]
    exact continuous_finsetProd _ fun e _ ↦ continuous_repr_leftHom_mul_rightHom (hD := hD) _ _ _ _
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_of_le_one_right (Real.exp_pos _).le ((norm_inner_le_norm _ _).trans ?_)
    have h1 := norm_linksGaugeL2_apply_le (Λ := Λ) (hb := hb) g (ψ k)
    rw [h.thermal.orthonormal.1] at h1 ⊢
    rwa [one_mul]

/-- The weight is bounded by the partition function. -/
theorem IsPureThermal.norm_loopPartition_le (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z)
    (g : V → G) : ‖loopPartition b Λ β₀ ψ lam g‖ ≤ z := by
  refine (h.thermal.norm_twistedPartition_le _).trans
    (mul_le_of_le_one_right h.thermal.pos.le ?_)
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]
    exact norm_linksGaugeL2_apply_le (hb := hb) g f

end Continuity


/-! ### Reflection positivity on the torus -/

section Torus

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {n : Type*} [Fintype n] [LinearOrder n]
  {D : G →* Matrix n n ℂ} {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {κ η : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}
  {hb : IsLinkBasis μ hD hU T b ev o c₀} {d L : ℕ} [NeZero L] {a β β₀ : ℝ}
  {ψ : η → ConfigL2 ((Fin d → ZMod L) × Fin d) κ} {lam p : η → ℝ} {z : ℝ}

/-- **The weight of the Polyakov loops on the torus is a positive definite kernel** in the values on
the two halves, without a cutoff: for even `L > 2`, `a ≥ 0`, **`β ≤ 0`**, matrices of determinant
one and every temperature, `Σ_{j k} w_j w̄_k Z(g_j, g_k) ≥ 0`, where `(g, h)` has the values `g_x`
for `x` in the half `c + 1 ≤ x_i ≤ c + L/2` and `h_x` at the mirror image of `x`. -/
theorem IsPureThermal.sum_loopPartition_nonneg (h : IsPureThermal hb (hypercubicTorus L d)
      (hypercubicSquares L d) (fun _ ↦ a) (fun _ ↦ (β : ℂ)) β₀ ψ lam p z) (hc₀ : 0 ≤ c₀)
    (hT : IsColourBasis T) (hdet : ∀ g, (D g).det = 1) (hL : 2 ∣ L) (hL2 : 2 < L) (ha : 0 ≤ a)
    (hβ : β ≤ 0) (hβ₀ : 0 < β₀) (i : Fin d) (c : ZMod L) {m : Type*} [Fintype m] (w : m → ℂ)
    (g : m → HalfVertex (L := L) i c → G) :
    0 ≤ ∑ j, ∑ k, w j * star (w k) * loopPartition b (hypercubicTorus L d) β₀ ψ lam
      ((torusReflection i c hL).joinGauge (g j) (g k)) := by
  classical
  have : Fact (1 < L) := ⟨by omega⟩
  have hr := isMulRightInvariant_of_compactSpace μ
  obtain ⟨m', T', hTh, hT'⟩ := exists_isColourBasis hU
  have hb' : IsLinkBasis μ hD hU T' b ev o c₀ :=
    { hb with casimir_eq := fun k ↦ by rw [casimir_eq_casimir hT hT']; exact hb.casimir_eq k }
  have hev0 : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hc₀.trans (hb.le_ev k hk)
  set Γ := fun j k ↦ linksGaugeL2 b (hypercubicTorus L d)
    ((torusReflection i c hL).joinGauge (g j) (g k)) with hΓ
  -- the kernel as an expectation value
  have hsum : HasSum (fun k ↦ (p k : ℂ) * ⟪ψ k, (∑ j, ∑ k, (w j * star (w k)) • Γ j k) (ψ k)⟫_ℂ)
      ((z : ℂ)⁻¹ * ∑ j, ∑ k, w j * star (w k) * loopPartition b (hypercubicTorus L d) β₀ ψ lam
        ((torusReflection i c hL).joinGauge (g j) (g k))) := by
    have h1 : ∀ j k, HasSum (fun l ↦ (Real.exp (-(β₀ * lam l)) : ℂ) * ⟪ψ l, Γ j k (ψ l)⟫_ℂ)
        (loopPartition b (hypercubicTorus L d) β₀ ψ lam
          ((torusReflection i c hL).joinGauge (g j) (g k))) := fun j k ↦
      (h.thermal.summable_twistedPartition _).hasSum
    have h2 := (hasSum_sum fun j (_ : j ∈ Finset.univ) ↦ hasSum_sum
      fun k (_ : k ∈ Finset.univ) ↦ (h1 j k).mul_left (w j * star (w k))).mul_left ((z : ℂ)⁻¹)
    refine h2.congr_fun fun l ↦ ?_
    have h3 : (p l : ℂ) = (z : ℂ)⁻¹ * (Real.exp (-(β₀ * lam l)) : ℂ) := by
      rw [h.thermal.weight_eq]
      push_cast
      ring
    simp only [_root_.sum_apply, _root_.smul_apply, inner_sum, inner_smul_right, h3,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have key : 0 ≤ (z : ℂ)⁻¹ * ∑ j, ∑ k, w j * star (w k) *
      loopPartition b (hypercubicTorus L d) β₀ ψ lam
        ((torusReflection i c hL).joinGauge (g j) (g k)) := by
    refine h.thermal.nonneg_of_cutoffs
      (fun x ↦ Finset.sum_nonneg fun e _ ↦ mul_nonneg ha (hev0 _))
      (isSelfAdjoint_sum _ fun _ _ ↦ hb.isSelfAdjoint_magneticOperator _ _) hβ₀ (fun F ↦ ?_) hsum
    let r : ℝ := ∑ x ∈ F, ∑ e, ev (x e)
    let _ : Fintype {k // ev k ≤ r} := (hb.finite r).fintype
    refine ⟨_, inferInstance, inferInstance, linkBox _ ev r, 1, fun x hx _ ↦ ?_,
      isHermitian_one, Matrix.one_mul _, Commute.one_left _, fun k ↦ Matrix.one_mulVec _,
      fun f _ ↦ h.complete _, ?_⟩
    · refine ⟨fun e ↦ ⟨x e, ?_⟩, rfl⟩
      exact (Finset.single_le_sum (f := fun e ↦ ev (x e)) (fun _ _ ↦ hev0 _)
        (Finset.mem_univ e)).trans (Finset.single_le_sum
          (f := fun x : (Fin d → ZMod L) × Fin d → κ ↦ ∑ e, ev (x e))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hev0 _) hx)
    · have h1 := sum_trace_torusGauge_nonneg hb' hT' hTh hdet hL hL2 r a hβ hβ₀.le i c w g
      have h2 : diagonal (fun x ↦ ((∑ e, a * ev (linkBox ((Fin d → ZMod L) × Fin d) ev r x e) : ℝ) :
          ℂ)) + compressMatrix (linkBox _ ev r) (∑ q, hb.magneticOperator (β : ℂ)
            (hypercubicSquares L d q).2.steps) = loopEnergy b ev r T' (fun _ ↦ a) +
              (β : ℂ) • ∑ q, linkSquare b ev r (hypercubicSquares L d q) := by
        rw [diagonal_linkBox_energy hb' fun _ ↦ a, compressMatrix_sum, Finset.smul_sum]
        refine congrArg _ (Finset.sum_congr rfl fun q _ ↦ ?_)
        exact compressMatrix_magneticOperator hb _ (MatterSites.hypercubicSquares_nodup q).1 β
      have h3 : compressMatrix (linkBox _ ev r) (∑ j, ∑ k, (w j * star (w k)) • Γ j k) =
          ∑ j, ∑ k, (w j * star (w k)) • loopGauge b ev r (hypercubicTorus L d).src
            (hypercubicTorus L d).dst ((torusReflection i c hL).joinGauge (g j) (g k)) := by
        rw [compressMatrix_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [compressMatrix_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← compressMatrix_linksGaugeL2 hb]
        rfl
      rw [h2, h3, Matrix.one_mul]
      refine h1.trans_eq ?_
      simp only [Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, smul_eq_mul]
      rfl
  have hz : (z : ℂ) ≠ 0 := by exact_mod_cast h.thermal.pos.ne'
  have h4 := mul_nonneg (Complex.zero_le_real.2 h.thermal.pos.le) key
  rwa [mul_inv_cancel_left₀ hz] at h4

/-- **Reflection positivity of the law of the Polyakov loops.** For every bounded measurable
function `F` of the loops in the half `c + 1 ≤ x_i ≤ c + L/2`, the integral of
`Z(g) F(g) F(g ∘ ϑ)‾` is a nonnegative real number. -/
theorem IsPureThermal.integral_loopPartition_nonneg [SecondCountableTopology G]
    (h : IsPureThermal hb (hypercubicTorus L d) (hypercubicSquares L d) (fun _ ↦ a)
      (fun _ ↦ (β : ℂ)) β₀ ψ lam p z) (hc₀ : 0 ≤ c₀)
    (hT : IsColourBasis T) (hdet : ∀ g, (D g).det = 1) (hL : 2 ∣ L) (hL2 : 2 < L) (ha : 0 ≤ a)
    (hβ : β ≤ 0) (hβ₀ : 0 < β₀) (i : Fin d) (c : ZMod L) {F : ((Fin d → ZMod L) → G) → ℂ}
    (hF : Measurable F) (hFC : ∃ C, ∀ g, ‖F g‖ ≤ C)
    (hFl : ∀ g g', (∀ x ∈ halfTorus i c, g x = g' x) → F g = F g') :
    0 ≤ ∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g *
      (F g * star (F (g ∘ reflectPerm i c))) ∂Measure.pi (fun _ : Fin d → ZMod L ↦ μ) := by
  classical
  obtain ⟨C, hC⟩ := hFC
  set R := torusReflection i c hL with hR
  have hF2 : ∀ g₁ g₂ g₃ : HalfVertex (L := L) i c → G,
      F (R.joinGauge g₁ g₂) = F (R.joinGauge g₁ g₃) := fun g₁ g₂ g₃ ↦ hFl _ _ fun x hx ↦ by
    have h1 : x = R.vert (.inl ⟨x, hx⟩) := rfl
    rw [h1, joinGauge, joinGauge, Equiv.symm_apply_apply]
    rfl
  -- the loops of the two halves
  have hmp : MeasurePreserving (fun q : (HalfVertex (L := L) i c → G) × (HalfVertex i c → G) ↦
      R.joinGauge q.1 q.2) ((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ μ))
        (Measure.pi fun _ : Fin d → ZMod L ↦ μ) := by
    have h1 := measurePreserving_sumPiEquivProdPi_symm
      (X := fun _ : HalfVertex (L := L) i c ⊕ HalfVertex (L := L) i c ↦ G) fun _ ↦ μ
    have h2 := measurePreserving_piCongrLeft (α := fun _ : Fin d → ZMod L ↦ G) (fun _ ↦ μ) R.vert
    have h3 := h2.comp h1
    convert h3 using 1
    funext q x
    obtain ⟨v | v, rfl⟩ := R.vert.surjective x
    · simp only [Function.comp_apply, joinGauge, Equiv.symm_apply_apply]
      exact (Equiv.piCongrLeft_apply_apply (fun _ ↦ G) R.vert _ (.inl v)).symm
    · simp only [Function.comp_apply, joinGauge, Equiv.symm_apply_apply]
      exact (Equiv.piCongrLeft_apply_apply (fun _ ↦ G) R.vert _ (.inr v)).symm
  have hcont := h.continuous_loopPartition
  have hrefl : ∀ g₁ g₂ : HalfVertex (L := L) i c → G,
      F (R.joinGauge g₁ g₂ ∘ reflectPerm i c) = F (R.joinGauge g₂ g₂) := fun g₁ g₂ ↦
    hFl _ _ fun x hx ↦ by
      have h1 : x = R.vert (.inl ⟨x, hx⟩) := rfl
      have h2 : reflectPerm i c x = R.vert (.inr ⟨x, hx⟩) := rfl
      rw [Function.comp_apply, h2, joinGauge, Equiv.symm_apply_apply]
      conv_rhs => rw [h1, joinGauge, Equiv.symm_apply_apply]
      rfl
  have hmeas : Measurable fun g : (Fin d → ZMod L) → G ↦ loopPartition b (hypercubicTorus L d) β₀
      ψ lam g * (F g * star (F (g ∘ reflectPerm i c))) := by
    have h4 : Measurable fun g : (Fin d → ZMod L) → G ↦ g ∘ reflectPerm i c :=
      Measurable.of_eval fun x ↦ measurable_pi_apply (reflectPerm i c x)
    exact hcont.measurable.mul (hF.mul (continuous_star.measurable.comp (hF.comp h4)))
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable]
  have h5 := integral_kernel_nonneg (μ := Measure.pi fun _ : HalfVertex (L := L) i c ↦ μ)
    (K := fun g₁ g₂ ↦ loopPartition b (hypercubicTorus L d) β₀ ψ lam (R.joinGauge g₁ g₂))
    (hcont.measurable.comp hmp.measurable) (C := z)
    (fun g₁ g₂ ↦ h.norm_loopPartition_le _)
    (fun m w g ↦ h.sum_loopPartition_nonneg hc₀ hT hdet hL hL2 ha hβ hβ₀ i c w g)
    (F := fun g ↦ F (R.joinGauge g g))
    (hF.comp (hmp.measurable.comp (measurable_id.prodMk measurable_id))) (B := C) fun g ↦ hC _
  refine h5.trans_eq (integral_congr_ae (ae_of_all _ fun q ↦ ?_))
  simp only [hrefl]
  rw [hF2 q.1 q.2 q.1]
  ring

/-- **The law of the Polyakov loops is reflection positive** in the sense of
`LGT.IsReflectedLaw`, if it is nonnegative. -/
theorem IsPureThermal.isReflectedLaw [SecondCountableTopology G]
    (h : IsPureThermal hb (hypercubicTorus L d) (hypercubicSquares L d) (fun _ ↦ a)
      (fun _ ↦ (β : ℂ)) β₀ ψ lam p z) (hc₀ : 0 ≤ c₀)
    (hT : IsColourBasis T) (hdet : ∀ g, (D g).det = 1) (hL : 2 ∣ L) (hL2 : 2 < L) (ha : 0 ≤ a)
    (hβ : β ≤ 0) (hβ₀ : 0 < β₀)
    (hpos : ∀ g, 0 ≤ loopPartition b (hypercubicTorus L d) β₀ ψ lam g) :
    IsReflectedLaw μ fun g ↦ (loopPartition b (hypercubicTorus L d) β₀ ψ lam g).re where
  measurable := Complex.measurable_re.comp h.continuous_loopPartition.measurable
  bounded := ⟨z, fun g ↦ (Complex.abs_re_le_norm _).trans (h.norm_loopPartition_le g)⟩
  nonneg g := (Complex.le_def.1 (hpos g)).1
  reflection i c F hF hFC hFl := by
    have h1 := h.integral_loopPartition_nonneg hc₀ hT hdet hL hL2 ha hβ hβ₀ i c hF hFC hFl
    have h2 : ∀ g, ((loopPartition b (hypercubicTorus L d) β₀ ψ lam g).re : ℂ) =
        loopPartition b (hypercubicTorus L d) β₀ ψ lam g := fun g ↦
      Complex.ext rfl (Complex.le_def.1 (hpos g)).2
    simp only [h2]
    exact ⟨_, (Complex.le_def.1 h1).1, Complex.ext rfl (Complex.le_def.1 h1).2.symm⟩

end Torus

end YangMills

end LGT

end
