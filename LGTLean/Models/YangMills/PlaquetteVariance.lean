/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ChannelMass
import LGTLean.Models.YangMills.LoopHeights
import LGTLean.Realization.CompactSchur
import LGTLean.Rep.UnitaryTensorInvariants
import Mathlib.Analysis.CStarAlgebra.Unitary.Span

/-!
# The variance of a plaquette in the state without electric flux

Let `D` be a continuous unitary representation of a compact group with scalar commutant and without
invariant vectors, of dimension `N`, and `W = tr D(U_e^{±1} U_{e₁}^{±1} ⋯)` the Wilson loop of a
list of links in which the first link `e` occurs only once, such as a plaquette. In the state `|o⟩`
in which no link carries electric flux

`⟨o, W o⟩ = 0` and `‖W |o⟩‖² = 1`

(`LGT.YangMills.IsLinkBasis.inner_loopOperator_bare`,
`LGT.YangMills.IsLinkBasis.norm_loopOperator_bare`). Only the integral over the link `e` is
computed: `∫ D_{ij} = 0` and `∫ conj(D_{ij}) D_{kl} = δ_{ik} δ_{jl} / N`, and the product of the
other link variables is unitary.

So a plaquette creates a state from the interacting vacuum `Ω` for a sufficiently strong coupling:
`W Ω` is not a multiple of `Ω` if `96 e N² ρ < 1`
(`LGT.YangMills.IsLinkBasis.excitation_plaquette_ne_zero`), where `ρ` is the parameter of
`LGT.YangMills.IsUniformStrongCoupling`. This removes the hypothesis `B Ω ≠ ω(B) Ω` from the
theorems of `LGTLean/Models/YangMills/ChannelMass.lean` for `B = W`. The two hypotheses on `D` hold
for the defining representation of `SU(N)`, `N ≥ 2`
(`LGT.YangMills.mem_range_scalar_of_commute_specialUnitary`,
`LGT.YangMills.eq_zero_of_invariant_specialUnitary`).

**What is not claimed.** The constant `96 e N²` comes from the general estimate of the distance
between the vacuum and the state `|o⟩`, and is not optimal. Nothing is said about the mass in the
channel of the plaquette being the mass gap, about weak coupling or about the continuum limit.
-/

open Filter ManyBody MeasureTheory Topology
open scoped TensorProduct Matrix InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

/-! ### The defining representation of `SU(N)` -/

section SpecialUnitary

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator in
/-- **The commutant of `SU(N)` is the scalars.** -/
theorem mem_range_scalar_of_commute_specialUnitary {X : Matrix n n ℂ}
    (hX : ∀ g, specialUnitaryHom n g * X = X * specialUnitaryHom n g) :
    X ∈ Set.range (Matrix.scalar n) := by
  have h1 : ∀ U ∈ Matrix.unitaryGroup n ℂ, U * X = X * U := fun U hU ↦ by
    obtain ⟨c, W, hW, rfl⟩ := Matrix.exists_smul_mem_specialUnitaryGroup hU
    rw [Matrix.smul_mul, Matrix.mul_smul]
    exact congrArg (c • ·) (hX ⟨W, hW⟩)
  have h2 : ∀ M : Matrix n n ℂ, M * X = X * M := fun M ↦ by
    have hM : M ∈ Submodule.span ℂ (unitary (Matrix n n ℂ) : Set (Matrix n n ℂ)) := by
      rw [CStarAlgebra.span_unitary]
      exact Submodule.mem_top
    induction hM using Submodule.span_induction with
    | mem U hU => exact h1 U hU
    | zero => rw [zero_mul, mul_zero]
    | add A B _ _ hA hB => rw [add_mul, mul_add, hA, hB]
    | smul c A _ hA => rw [Matrix.smul_mul, Matrix.mul_smul, hA]
  exact Matrix.mem_range_scalar_of_commute_single fun i j _ ↦ h2 _

/-- **No vector is invariant under a unitary representation of dimension at least two** whose
commutant is the scalars. -/
theorem eq_zero_of_invariant [Nontrivial n] {G : Type*} [Group G] {D : G →* Matrix n n ℂ}
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hcomm : ∀ X : Matrix n n ℂ, (∀ g, D g * X = X * D g) → X ∈ Set.range (Matrix.scalar n))
    {v : n → ℂ} (hv : ∀ g, D g *ᵥ v = v) : v = 0 := by
  have h1 : ∀ g, star v ᵥ* D g = star v := fun g ↦ by
    have h2 : (D g)ᴴ *ᵥ v = v := by
      conv_lhs => rw [← hv g]
      rw [Matrix.mulVec_mulVec, ← Matrix.star_eq_conjTranspose,
        Matrix.mem_unitaryGroup_iff'.1 (hU g), Matrix.one_mulVec]
    have h3 := congrArg star h2
    rwa [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose] at h3
  obtain ⟨c, hc⟩ := hcomm (Matrix.vecMulVec v (star v)) fun g ↦ by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hv, h1]
  have h4 : ∀ i j, v i * star (v j) = if i = j then c else 0 := fun i j ↦ by
    have h5 := congrFun (congrFun hc i) j
    rw [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply] at h5
    exact h5.symm
  funext i
  obtain ⟨j, hj⟩ := exists_ne i
  have h5 := h4 j i
  rw [ite_eq_right hj, mul_eq_zero, star_eq_zero] at h5
  rcases h5 with h5 | h5
  · have h6 := h4 j j
    have h7 := h4 i i
    rw [h5, zero_mul, ite_eq_left rfl] at h6
    rw [ite_eq_left rfl, ← h6] at h7
    simpa using h7
  · exact h5

/-- **`SU(N)`, `N ≥ 2`, leaves no nonzero vector of `ℂ^N` invariant.** -/
theorem eq_zero_of_invariant_specialUnitary [Nontrivial n] {v : n → ℂ}
    (hv : ∀ g, specialUnitaryHom n g *ᵥ v = v) : v = 0 :=
  eq_zero_of_invariant specialUnitaryHom_mem_unitaryGroup
    (fun _ ↦ mem_range_scalar_of_commute_specialUnitary) hv

end SpecialUnitary

/-! ### The integrals over one link -/

section Link

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- The entries of the link variable of a step, as functions on the group. -/
private def stepCoeff (D : G →* Matrix n n ℂ) (r : Bool) (i j : n) : G → ℂ := fun g ↦
  if r then star (D g j i) else D g i j

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
private theorem stepMatrix_apply_val (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (r : Bool)
    (i j : n) (x : Space D) (g : G) :
    (stepMatrix D r i j x).val g = stepCoeff D r i j g * x.val g := by
  cases r
  · rfl
  · change D g⁻¹ i j * x.val g = _
    rw [Matrix.map_inv_apply_eq_star D (hU g)]
    rfl

/-- The constant function `b o` has absolute value one. -/
private theorem IsLinkBasis.exists_vacuum_eq (hb : IsLinkBasis μ hD hU T b ev o c) :
    ∃ z : ℂ, star z * z = 1 ∧ ∀ g, (b o).val g = z := by
  classical
  obtain ⟨z, hz⟩ := hb.vacuum
  have h1 : ∀ g, (b o).val g = z := fun g ↦ congrArg (fun x : Space D ↦ x.val g) hz
  refine ⟨z, ?_, h1⟩
  have h2 := hb.haarInner_eq (b o) (b o)
  rw [basisInner_basis, ite_eq_left rfl, RepFunctions.haarInner_eq] at h2
  simpa only [h1, integral_const, probReal_univ, one_smul] using h2

variable [μ.IsMulLeftInvariant]

include hD in
/-- The matrix elements of a representation without invariant vectors have the integral zero. -/
private theorem integral_stepCoeff (hinv : ∀ v : n → ℂ, (∀ g, D g *ᵥ v = v) → v = 0) (r : Bool)
    (i j : n) : ∫ g, stepCoeff D r i j g ∂μ = 0 := by
  have h1 : ∀ i j, ∫ g, D g i j ∂μ = 0 := fun i j ↦ by
    have h2 := CompactGroup.integral_mul_inv_of_forall_intertwine (μ := μ)
      (A := (1 : G →* Matrix Unit Unit ℂ)) (B := D) continuous_const hD (fun X hX ↦ ?_) i j () ()
    · simpa using h2
    · ext k u
      refine congrFun (hinv (fun k ↦ X k u) fun g ↦ funext fun k' ↦ ?_) k
      have h3 := congrFun (congrFun (hX g) k') u
      rw [MonoidHom.one_apply, Matrix.mul_one] at h3
      exact h3
  cases r
  · exact h1 i j
  · change ∫ g, star (D g j i) ∂μ = 0
    exact (integral_conj (𝕜 := ℂ)).trans ((congrArg _ (h1 j i)).trans (map_zero _))

include hD hU in
/-- The orthogonality relation of the matrix elements of a link variable. -/
private theorem integral_star_stepCoeff_mul
    (hcomm : ∀ X : Matrix n n ℂ, (∀ g, D g * X = X * D g) → X ∈ Set.range (Matrix.scalar n))
    (r : Bool) (i j k l : n) :
    ∫ g, star (stepCoeff D r i j g) * stepCoeff D r k l g ∂μ =
      if i = k ∧ j = l then (Fintype.card n : ℂ)⁻¹ else 0 := by
  have h1 := CompactGroup.integral_mul_star_self_of_forall_commute (μ := μ) hD hU hcomm
  cases r
  · change ∫ g, star (D g i j) * D g k l ∂μ = _
    simp only [mul_comm (star _)]
    rw [h1]
    simp only [eq_comm]
  · change ∫ g, star (star (D g j i)) * star (D g l k) ∂μ = _
    simp only [star_star]
    rw [h1]
    simp only [and_comm]

variable (hb : IsLinkBasis μ hD hU T b ev o c)
include hb

/-- A link variable applied to the state without flux is orthogonal to this state. -/
theorem IsLinkBasis.basisInner_stepMatrix_vacuum
    (hinv : ∀ v : n → ℂ, (∀ g, D g *ᵥ v = v) → v = 0) (r : Bool) (i j : n) :
    basisInner b (b o) (stepMatrix D r i j (b o)) = 0 := by
  obtain ⟨z, hz, h1⟩ := hb.exists_vacuum_eq
  rw [← hb.haarInner_eq, RepFunctions.haarInner_eq]
  simp only [stepMatrix_apply_val hU, h1]
  rw [show (fun g ↦ star z * (stepCoeff D r i j g * z)) = fun g ↦ stepCoeff D r i j g from
    funext fun g ↦ by linear_combination stepCoeff D r i j g * hz]
  exact integral_stepCoeff (hD := hD) hinv r i j

/-- The states created by the entries of a link variable from the state without flux are
orthogonal, with the squared norm `1 / N`. -/
theorem IsLinkBasis.basisInner_stepMatrix_stepMatrix
    (hcomm : ∀ X : Matrix n n ℂ, (∀ g, D g * X = X * D g) → X ∈ Set.range (Matrix.scalar n))
    (r : Bool) (i j k l : n) :
    basisInner b (stepMatrix D r i j (b o)) (stepMatrix D r k l (b o)) =
      if i = k ∧ j = l then (Fintype.card n : ℂ)⁻¹ else 0 := by
  obtain ⟨z, hz, h1⟩ := hb.exists_vacuum_eq
  rw [← hb.haarInner_eq, RepFunctions.haarInner_eq]
  simp only [stepMatrix_apply_val hU, h1]
  rw [show (fun g ↦ star (stepCoeff D r i j g * z) * (stepCoeff D r k l g * z)) =
    fun g ↦ star (stepCoeff D r i j g) * stepCoeff D r k l g from funext fun g ↦ by
      rw [star_mul']
      linear_combination star (stepCoeff D r i j g) * stepCoeff D r k l g * hz]
  exact integral_star_stepCoeff_mul (hD := hD) (hU := hU) hcomm r i j k l

end Link

/-! ### The Wilson loop in the state without flux -/

section Loop

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {𝔼 : Type*}
  (hb : IsLinkBasis μ hD hU T b ev o c)

/-- The matrix elements of `X† Y` in a basis vector. -/
theorem star_mul_apply_ketL2 (X Y : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (x y : 𝔼 → κ) :
    (star X * Y) (ketL2 y) x = ⟪X (ketL2 x), Y (ketL2 y)⟫_ℂ := by
  rw [← inner_ketL2]
  exact ContinuousLinearMap.adjoint_inner_right X _ _

/-- The scalar products of the images of basis vectors under a link variable. -/
theorem IsLinkBasis.inner_linkOperator_ketL2 (t : 𝔼 × Bool) (i j k m : n) (x y : 𝔼 → κ)
    [Decidable (∀ s ∉ ({t.1} : Finset 𝔼), x s = y s)] :
    ⟪hb.linkOperator t i j (ketL2 x), hb.linkOperator t k m (ketL2 y)⟫_ℂ =
      if ∀ s ∉ ({t.1} : Finset 𝔼), x s = y s then
        basisInner b (stepMatrix D t.2 i j (b (x t.1))) (stepMatrix D t.2 k m (b (y t.1)))
      else 0 := by
  classical
  refine (congrArg₂ (fun u v : ConfigL2 𝔼 κ ↦ ⟪u, v⟫_ℂ)
    (siteOperator_ketL2 (hb.isIsometricMatrix t.2) t.1 i j x)
    (siteOperator_ketL2 (hb.isIsometricMatrix t.2) t.1 k m y)).trans ?_
  rw [inner_productVector]
  simp only [Finset.prod_singleton]

/-- **The matrix of the link variables of a path is unitary**: `W† W = 1`. -/
theorem IsLinkBasis.conjTranspose_lineOperator_mul (l : List (𝔼 × Bool)) :
    (hb.lineOperator l).conjTranspose * hb.lineOperator l = 1 := by
  classical
  induction l with
  | nil =>
    rw [lineOperator, List.map_nil, List.prod_nil, Matrix.conjTranspose_one, one_mul]
  | cons t l ih =>
    have h1 : (hb.linkOperator t).conjTranspose * hb.linkOperator t = 1 := by
      ext1 j j'
      rw [Matrix.mul_apply]
      refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
      have h2 := (orthonormal_iff_ite.1 ((hb.isIsometricMatrix t.2).orthonormal t.1)) (j, x) (j', y)
      rw [PiLp.inner_apply] at h2
      have h3 : (∑ i, (hb.linkOperator t).conjTranspose j i * hb.linkOperator t i j')
          (ketL2 y) x = ∑ i, ⟪hb.linkOperator t i j (ketL2 x),
            hb.linkOperator t i j' (ketL2 y)⟫_ℂ := by
        rw [← inner_ketL2, _root_.sum_apply, inner_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_ketL2]
        exact star_mul_apply_ketL2 _ _ x y
      rw [h3]
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (h2.trans ?_)
      · exact congrArg₂ (fun u v : ConfigL2 𝔼 κ ↦ ⟪u, v⟫_ℂ)
          (siteOperator_ketL2 (hb.isIsometricMatrix t.2) t.1 i j x)
          (siteOperator_ketL2 (hb.isIsometricMatrix t.2) t.1 i j' y)
      · rw [Matrix.one_apply]
        by_cases hj : j = j'
        · subst hj
          rw [ite_eq_left rfl]
          change _ = (ketL2 y : ConfigL2 𝔼 κ) x
          rw [ketL2_apply]
          simp
        · rw [ite_eq_right hj, ite_eq_right fun h ↦ hj (Prod.ext_iff.1 h).1]
          rfl
    have h2 : hb.lineOperator (t :: l) = hb.linkOperator t * hb.lineOperator l := by
      rw [lineOperator, List.map_cons, List.prod_cons, lineOperator]
    rw [h2, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (hb.linkOperator t),
      h1, Matrix.one_mul, ih]

/-- **The columns of the product of the link variables of a path are isometries.** -/
theorem IsLinkBasis.sum_norm_sq_lineOperator (l : List (𝔼 × Bool)) (j : n) (x : ConfigL2 𝔼 κ) :
    ∑ k, ‖hb.lineOperator l k j x‖ ^ 2 = ‖x‖ ^ 2 := by
  have h2 := congrFun (congrFun (hb.conjTranspose_lineOperator_mul l) j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
  have h3 := congrArg (fun X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ (⟪x, X x⟫_ℂ).re) h2
  simp only [_root_.sum_apply, inner_sum, Complex.re_sum] at h3
  have h4 : ∀ k, (⟪x, ((hb.lineOperator l).conjTranspose j k * hb.lineOperator l k j) x⟫_ℂ).re =
      ‖hb.lineOperator l k j x‖ ^ 2 := fun k ↦ by
    have h5 : ⟪x, ((hb.lineOperator l).conjTranspose j k * hb.lineOperator l k j) x⟫_ℂ =
        ⟪hb.lineOperator l k j x, hb.lineOperator l k j x⟫_ℂ :=
      ContinuousLinearMap.adjoint_inner_right (hb.lineOperator l k j) _ _
    rw [h5]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [Finset.sum_congr rfl fun k _ ↦ h4 k] at h3
  exact h3.trans (inner_self_eq_norm_sq (𝕜 := ℂ) x)

/-- The entries of the product of the link variables of a path are contractions. -/
theorem IsLinkBasis.norm_lineOperator_le_one (l : List (𝔼 × Bool)) (i j : n) :
    ‖hb.lineOperator l i j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  rw [← hb.sum_norm_sq_lineOperator l j x]
  exact Finset.single_le_sum (f := fun k ↦ ‖hb.lineOperator l k j x‖ ^ 2)
    (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- **The norm of a Wilson loop is at most `N`.** -/
theorem IsLinkBasis.norm_loopOperator_le (l : List (𝔼 × Bool)) :
    ‖hb.loopOperator l‖ ≤ Fintype.card n := by
  refine (norm_sum_le_of_le _ fun i _ ↦ hb.norm_lineOperator_le_one l i i).trans ?_
  simp

/-- The expectation value of a product of operators on disjoint sets of links in a basis vector. -/
private theorem mul_apply_ketL2_self {A A' : Finset 𝔼} (hA : Disjoint A A')
    {O O' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hO : O ∈ (configNet 𝔼 κ).region A)
    (hO' : O' ∈ (configNet 𝔼 κ).region A') (x : 𝔼 → κ) :
    (O * O') (ketL2 x) x = O (ketL2 x) x * O' (ketL2 x) x := by
  classical
  rw [configNet_mul_apply hA hO hO', Finset.piecewise_same]

variable {t : 𝔼 × Bool} {l : List (𝔼 × Bool)}

/-- A Wilson loop by the entries of its first link. -/
theorem IsLinkBasis.loopOperator_cons :
    hb.loopOperator (t :: l) =
      ∑ p : n × n, hb.linkOperator t p.1 p.2 * hb.lineOperator l p.2 p.1 := by
  rw [Fintype.sum_prod_type, loopOperator, Matrix.trace, lineOperator, List.map_cons,
    List.prod_cons]
  exact Finset.sum_congr rfl fun i _ ↦ Matrix.mul_apply

variable [μ.IsMulLeftInvariant]

/-- **The expectation value of a Wilson loop in the state without flux is zero**, if its first link
occurs only once and the representation has no invariant vectors. -/
theorem IsLinkBasis.inner_loopOperator_bare
    (hinv : ∀ v : n → ℂ, (∀ g, D g *ᵥ v = v) → v = 0) (ht : t.1 ∉ l.map Prod.fst) :
    ⟪ketL2 fun _ ↦ o, hb.loopOperator (t :: l) (ketL2 fun _ ↦ o)⟫_ℂ = 0 := by
  classical
  rw [hb.loopOperator_cons, _root_.sum_apply, inner_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hS : hb.linkOperator t p.1 p.2 ∈ (configNet 𝔼 κ).region {t.1} :=
    siteOperator_mem (hb.isIsometricMatrix t.2) t.1 p.1 p.2
  rw [inner_ketL2, mul_apply_ketL2_self (A' := (l.map Prod.fst).toFinset)
    (Finset.disjoint_singleton_left.2 fun h ↦ ht (List.mem_toFinset.1 h)) hS
    (hb.lineOperator_mem (fun s hs ↦ List.mem_toFinset.2 (List.mem_map_of_mem hs)) p.2 p.1)]
  have h1 : hb.linkOperator t p.1 p.2 (ketL2 fun _ ↦ o) (fun _ ↦ o) = 0 := by
    refine (siteOperator_apply (hb.isIsometricMatrix t.2) t.1 p.1 p.2 fun _ _ ↦ rfl).trans ?_
    have h2 := hb.basisInner_stepMatrix_vacuum hinv t.2 p.1 p.2
    rwa [basisInner_apply, b.repr_self, Finsupp.sum_single_index (by simp), star_one, one_mul]
      at h2
  rw [h1, zero_mul]

/-- **A Wilson loop creates a unit vector from the state without flux**, if its first link occurs
only once and the commutant of the representation is the scalars. -/
theorem IsLinkBasis.norm_loopOperator_bare [Nonempty n]
    (hcomm : ∀ X : Matrix n n ℂ, (∀ g, D g * X = X * D g) → X ∈ Set.range (Matrix.scalar n))
    (ht : t.1 ∉ l.map Prod.fst) :
    ‖hb.loopOperator (t :: l) (ketL2 fun _ ↦ o)‖ = 1 := by
  classical
  set e : ConfigL2 𝔼 κ := ketL2 fun _ ↦ o with he
  set B := (l.map Prod.fst).toFinset with hB
  have hdis : Disjoint {t.1} B :=
    Finset.disjoint_singleton_left.2 fun h ↦ ht (List.mem_toFinset.1 h)
  have hS : ∀ i j, hb.linkOperator t i j ∈ (configNet 𝔼 κ).region {t.1} := fun i j ↦
    siteOperator_mem (hb.isIsometricMatrix t.2) t.1 i j
  have hR : ∀ i j, hb.lineOperator l i j ∈ (configNet 𝔼 κ).region B :=
    hb.lineOperator_mem fun s hs ↦ List.mem_toFinset.2 (List.mem_map_of_mem hs)
  -- the matrix elements of the link `t`
  have hlink : ∀ i j k m, (star (hb.linkOperator t i j) * hb.linkOperator t k m) e (fun _ ↦ o) =
      if i = k ∧ j = m then (Fintype.card n : ℂ)⁻¹ else 0 := fun i j k m ↦ by
    rw [he, star_mul_apply_ketL2, hb.inner_linkOperator_ketL2, ite_eq_left fun _ _ ↦ rfl]
    exact hb.basisInner_stepMatrix_stepMatrix hcomm t.2 i j k m
  -- the matrix elements of one product
  have hterm : ∀ p q : n × n,
      ⟪(hb.linkOperator t p.1 p.2 * hb.lineOperator l p.2 p.1) e,
        (hb.linkOperator t q.1 q.2 * hb.lineOperator l q.2 q.1) e⟫_ℂ =
      if p = q then (Fintype.card n : ℂ)⁻¹ *
        (star (hb.lineOperator l p.2 p.1) * hb.lineOperator l p.2 p.1) e (fun _ ↦ o) else 0 :=
    fun p q ↦ by
    have hc : Commute (star (hb.lineOperator l p.2 p.1))
        (star (hb.linkOperator t p.1 p.2) * hb.linkOperator t q.1 q.2) :=
      ((configNet 𝔼 κ).commute_of_disjoint hdis
        (mul_mem (star_mem_configNet_region (hS _ _)) (hS _ _))
        (star_mem_configNet_region (hR _ _))).symm
    have h1 : star (hb.linkOperator t p.1 p.2 * hb.lineOperator l p.2 p.1) *
        (hb.linkOperator t q.1 q.2 * hb.lineOperator l q.2 q.1) =
        (star (hb.linkOperator t p.1 p.2) * hb.linkOperator t q.1 q.2) *
          (star (hb.lineOperator l p.2 p.1) * hb.lineOperator l q.2 q.1) := by
      rw [star_mul, mul_assoc, ← mul_assoc _ _ (hb.lineOperator l q.2 q.1), ← mul_assoc, hc.eq,
        mul_assoc]
    rw [he, ← star_mul_apply_ketL2, h1, mul_apply_ketL2_self hdis
      (mul_mem (star_mem_configNet_region (hS _ _)) (hS _ _))
      (mul_mem (star_mem_configNet_region (hR _ _)) (hR _ _)), ← he, hlink]
    by_cases hpq : p = q
    · subst hpq
      simp
    · rw [ite_eq_right hpq, ite_eq_right fun h ↦ hpq (Prod.ext h.1 h.2), zero_mul]
  -- the other link variables are unitary
  have hsum : ∀ i, ∑ j, (star (hb.lineOperator l j i) * hb.lineOperator l j i) e (fun _ ↦ o) =
      1 := fun i ↦ by
    have h1 := congrFun (congrFun (hb.conjTranspose_lineOperator_mul l) i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have h2 := congrArg (fun X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦
      ⟪ketL2 fun _ ↦ o, X e⟫_ℂ) h1
    simp only [_root_.sum_apply, inner_sum, inner_ketL2] at h2
    refine h2.trans ?_
    change e (fun _ ↦ o) = 1
    rw [he, ketL2_apply, ite_eq_left rfl]
  have hN : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h2 : ⟪hb.loopOperator (t :: l) e, hb.loopOperator (t :: l) e⟫_ℂ = 1 := by
    rw [hb.loopOperator_cons, _root_.sum_apply, sum_inner]
    simp only [inner_sum, hterm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    simp only [hsum]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, inv_mul_cancel₀ hN]
  have h3 : ‖hb.loopOperator (t :: l) e‖ ^ 2 = 1 :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans (congrArg Complex.re h2)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h3

end Loop

/-! ### The vacuum at strong coupling -/

section Vacuum

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {d : ℕ} {a : ℝ} {β : ℂ} {ρ : ℝ}
  {f : κ → ℕ} (hb : IsLinkBasis ν hD hU T b ev o c)
  (hs : IsUniformStrongCoupling (Fintype.card n) d c a β ρ)
  (h : IsUnitaryLink b f (linkU D) (linkUrev D))

include h in
/-- **A Wilson loop creates a state from the interacting vacuum** at sufficiently strong coupling:
for a list of steps of which the first link occurs only once, on `m` links, `W Ω` is not a multiple
of `Ω` if `24 (√2 e^{1/4})^m N² ρ < 1`. -/
theorem IsLinkBasis.excitation_loop_ne_zero [Nonempty n]
    (hcomm : ∀ X : Matrix n n ℂ, (∀ g, D g * X = X * D g) → X ∈ Set.range (Matrix.scalar n))
    (hinv : ∀ v : n → ℂ, (∀ g, D g *ᵥ v = v) → v = 0) (hf : ∀ k, f k = 0 ↔ k = o)
    {t : IntLink d × Bool} {l : List (IntLink d × Bool)} (ht : t.1 ∉ l.map Prod.fst)
    (hρ : 24 * (√2 ^ (((t :: l).map Prod.fst).toFinset).card *
      Real.exp ((((t :: l).map Prod.fst).toFinset).card / 4)) * (Fintype.card n : ℝ) ^ 2 * ρ < 1) :
    hb.excitation hs (hb.quasiLocalLoop (t :: l)) ≠ 0 := by
  classical
  refine hb.excitation_ne_zero_of_bare hs h hf (A := ((t :: l).map Prod.fst).toFinset)
    (hb.loopOperator_mem fun _ hs ↦ List.mem_toFinset.2 (List.mem_map_of_mem hs)) ?_
  change 24 * _ * ‖hb.loopOperator (t :: l)‖ ^ 2 * ρ <
    ‖hb.loopOperator (t :: l) (ketL2 fun _ ↦ o)‖ ^ 2 -
      ‖⟪ketL2 fun _ ↦ o, hb.loopOperator (t :: l) (ketL2 fun _ ↦ o)⟫_ℂ‖ ^ 2
  rw [hb.norm_loopOperator_bare hcomm ht, hb.inner_loopOperator_bare hinv ht, norm_zero]
  have h1 := hb.norm_loopOperator_le (t :: l)
  have h2 := hs.pos
  refine lt_of_le_of_lt ?_ (hρ.trans_eq (by norm_num))
  gcongr

include h in
/-- **A plaquette creates a state from the interacting vacuum** of the Yang–Mills theory on `ℤ^d`,
if `96 e N² ρ < 1`: the vector `W Ω`, `W = tr U_p`, is not a multiple of `Ω`. The representation
has the scalars as commutant and no invariant vectors, and the state without flux is the only one of
height zero. -/
theorem IsLinkBasis.excitation_plaquette_ne_zero [Nonempty n]
    (hcomm : ∀ X : Matrix n n ℂ, (∀ g, D g * X = X * D g) → X ∈ Set.range (Matrix.scalar n))
    (hinv : ∀ v : n → ℂ, (∀ g, D g *ᵥ v = v) → v = 0) (hf : ∀ k, f k = 0 ↔ k = o)
    (y : Fin d → ℤ) {i j : Fin d} (hij : i ≠ j)
    (hρ : 96 * Real.exp 1 * (Fintype.card n : ℝ) ^ 2 * ρ < 1) :
    hb.excitation hs (hb.quasiLocalLoop (intPlaquetteSteps y i j)) ≠ 0 := by
  classical
  have h2 : ∀ k : Fin d, y + Pi.single k 1 ≠ y := fun k hk ↦ by
    have := congrFun hk k
    simp at this
  refine hb.excitation_loop_ne_zero hs h hcomm hinv hf ?_ ?_
  · simp [hij, (h2 j).symm]
  set m := (((intPlaquetteSteps y i j).map Prod.fst).toFinset).card with hm
  have hm4 : m ≤ 4 := (List.toFinset_card_le _).trans (by simp [intPlaquetteSteps])
  have h3 : √2 ^ m * Real.exp (m / 4) ≤ 4 * Real.exp 1 := by
    have h4 : (m : ℝ) ≤ 4 := by exact_mod_cast hm4
    have h5 : √2 ^ m ≤ √2 ^ 4 :=
      pow_le_pow_right₀ (Real.one_le_sqrt.2 (by norm_num)) hm4
    have h6 : √2 ^ 4 = 4 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [h6] at h5
    exact mul_le_mul h5 (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by norm_num)
  have h7 := hs.pos
  refine lt_of_le_of_lt ?_ hρ
  calc 24 * (√2 ^ m * Real.exp (m / 4)) * (Fintype.card n : ℝ) ^ 2 * ρ ≤
        24 * (4 * Real.exp 1) * (Fintype.card n : ℝ) ^ 2 * ρ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h3 (by norm_num)) (sq_nonneg _)) h7.le
    _ = _ := by ring

end Vacuum

end YangMills

end LGT

end
