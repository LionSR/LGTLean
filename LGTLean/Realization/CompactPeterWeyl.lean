/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Rep.MatrixRepresentation
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# The Peter–Weyl theorem

For a compact group `G` with normalized Haar measure `μ`, the matrix coefficients of the
irreducible continuous unitary matrix representations of `G` span a dense subspace of `L²(G, μ)`
(`LGT.CompactGroup.topologicalClosure_span_coeff`).

The proof is the classical one through compact operators. For a continuous function `k` with
`k(z⁻¹) = conj k(z)` the convolution `(T f)(x) = ∫ k(x y⁻¹) f(y) dμ(y)` is a compact self-adjoint
operator on `L²(G)` with values in the continuous functions, and commutes with the right
translations. Its eigenspaces for nonzero eigenvalues are therefore finite-dimensional spaces of
continuous functions, invariant under right translations, and such a space is spanned by matrix
coefficients of irreducible representations
(`LGT.CompactGroup.le_coeffSpan_of_forall_rightTranslate_mem`). A function `f` orthogonal to all
coefficients is thus orthogonal to all eigenspaces with nonzero eigenvalue, so `T f = 0`; the
value of `T f` at `1` is `⟨k, f⟩`, and the functions `k` span the continuous functions, which are
dense. No approximate identity, second countability or faithful representation is needed.

The file mentions no gauge theory and belongs in QICLean next to its representation theory; it is
stated here until the Fourier transform of a compact group
(`LGTLean/Realization/CompactFourier.lean`) moves there.

## Main definitions

* `LGT.CompactGroup.rightTranslate` — `(R_h φ)(x) = φ(x h)` on continuous functions.
* `LGT.CompactGroup.coeffSpan` — the span of the matrix coefficients of a family.

## Main results

* `LGT.CompactGroup.isCompactOperator_innerMap` — `f ↦ (x ↦ ⟪κ x, f⟫)` is compact for a continuous
  family `κ` of vectors of a Hilbert space over a compact space.
* `LGT.CompactGroup.le_coeffSpan_of_forall_rightTranslate_mem` — a finite-dimensional space of
  continuous functions invariant under right translations consists of matrix coefficients.
* `LGT.CompactGroup.eq_zero_of_forall_inner_coeff_eq_zero`,
  `LGT.CompactGroup.topologicalClosure_span_coeff` — **the Peter–Weyl theorem**.
-/

open MeasureTheory Matrix Module.End
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace LGT

namespace CompactGroup

/-! ### Compact operators with values in the continuous functions -/

section Compact

variable {X H : Type*} [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- The operator `f ↦ (x ↦ ⟪κ x, f⟫)` of a continuous family `κ` of vectors. -/
def innerMap (κ : C(X, H)) : H →L[ℂ] C(X, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ ⟪κ x, f⟫_ℂ, by fun_prop⟩
      map_add' := fun f g ↦ ContinuousMap.ext fun x ↦ inner_add_right _ _ _
      map_smul' := fun c f ↦ ContinuousMap.ext fun x ↦ inner_smul_right _ _ _ }
    ‖κ‖ fun f ↦ (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦
      (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (κ.norm_coe_le_norm x) (norm_nonneg _))

@[simp]
theorem innerMap_apply (κ : C(X, H)) (f : H) (x : X) : innerMap κ f x = ⟪κ x, f⟫_ℂ :=
  rfl

/-- **`f ↦ (x ↦ ⟪κ x, f⟫)` is a compact operator**, by the theorem of Arzelà and Ascoli: the images
of the unit ball are uniformly bounded, and equicontinuous because `κ` is continuous. -/
theorem isCompactOperator_innerMap (κ : C(X, H)) : IsCompactOperator (innerMap κ) := by
  let J := ContinuousMap.linearIsometryBoundedOfCompact X ℂ ℂ
  have hJ : IsCompactOperator (J ∘ innerMap κ) := by
    refine ⟨closure ((J ∘ innerMap κ) '' Metric.ball 0 1), ?_, ?_⟩
    · refine BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 ‖κ‖)
        (isCompact_closedBall 0 _) _ ?_ ?_
      · rintro _ x ⟨f, hf, rfl⟩
        rw [mem_closedBall_zero_iff]
        refine (norm_inner_le_norm (κ x) f).trans ?_
        have hf' : ‖f‖ ≤ 1 := (mem_ball_zero_iff.1 hf).le
        simpa using mul_le_mul (κ.norm_coe_le_norm x) hf' (norm_nonneg _) (norm_nonneg _)
      · intro x₀
        rw [Metric.equicontinuousAt_iff_right]
        intro ε hε
        filter_upwards [Metric.continuousAt_iff'.1 κ.continuous.continuousAt ε hε] with x hx
        rintro ⟨_, f, hf, rfl⟩
        change dist (⟪κ x₀, f⟫_ℂ) (⟪κ x, f⟫_ℂ) < ε
        rw [dist_comm, dist_eq_norm, ← inner_sub_left]
        refine (norm_inner_le_norm _ _).trans_lt ?_
        rw [dist_eq_norm] at hx
        refine lt_of_le_of_lt ?_ hx
        exact mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.1 hf).le
    · exact Filter.mem_of_superset (Metric.ball_mem_nhds 0 one_pos) fun f hf ↦
        subset_closure ⟨f, hf, rfl⟩
  have h := hJ.clm_comp (J.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  convert h using 1
  funext f
  exact (J.symm_apply_apply _).symm

end Compact

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-! ### Right translations -/

/-- The right translation `(R_h φ)(x) = φ(x h)` of continuous functions. -/
def rightTranslate (h : G) : C(G, ℂ) →ₗ[ℂ] C(G, ℂ) where
  toFun φ := φ.comp ⟨(· * h), continuous_mul_const h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem rightTranslate_apply (h : G) (φ : C(G, ℂ)) (x : G) : rightTranslate h φ x = φ (x * h) :=
  rfl

/-- `h ↦ R_h φ` is continuous for the uniform norm. -/
theorem continuous_rightTranslate (φ : C(G, ℂ)) : Continuous fun h : G ↦ rightTranslate h φ := by
  let F : C(G × G, ℂ) := ⟨fun p ↦ φ (p.2 * p.1), by fun_prop⟩
  exact F.curry.continuous

variable {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  (D : ∀ J, G →* Matrix (d J) (d J) ℂ) (hD : ∀ J, Continuous (D J))

/-- The matrix coefficient `g ↦ D_J(g)_{mn}` as a continuous function. -/
def coeffMap (J : ι) (m n : d J) : C(G, ℂ) :=
  ⟨fun g ↦ D J g m n, (hD J).matrix_elem m n⟩

omit [IsTopologicalGroup G] in
@[simp]
theorem coeffMap_apply (J : ι) (m n : d J) (g : G) : coeffMap D hD J m n g = D J g m n :=
  rfl

/-- The span of the matrix coefficients of a family of representations. -/
def coeffSpan : Submodule ℂ C(G, ℂ) :=
  Submodule.span ℂ (Set.range fun p : Σ J, d J × d J ↦ coeffMap D hD p.1 p.2.1 p.2.2)

omit [IsTopologicalGroup G] in
theorem coeffMap_mem_coeffSpan (J : ι) (m n : d J) : coeffMap D hD J m n ∈ coeffSpan D hD :=
  Submodule.subset_span ⟨⟨J, m, n⟩, rfl⟩

/-- The span of the matrix coefficients is invariant under right translations. -/
theorem rightTranslate_mem_coeffSpan (h : G) {φ : C(G, ℂ)} (hφ : φ ∈ coeffSpan D hD) :
    rightTranslate h φ ∈ coeffSpan D hD := by
  refine (Submodule.span_le (p := (coeffSpan D hD).comap (rightTranslate h))).2 ?_ hφ
  rintro _ ⟨⟨J, m, n⟩, rfl⟩
  have : rightTranslate h (coeffMap D hD J m n) = ∑ l, D J h l n • coeffMap D hD J m l := by
    ext x
    simp [Matrix.mul_apply, mul_comm]
  change rightTranslate h (coeffMap D hD J m n) ∈ coeffSpan D hD
  rw [this]
  exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (coeffMap_mem_coeffSpan D hD J m l)

/-- **The family contains every irreducible representation**: every irreducible continuous unitary
matrix representation is equivalent to a member of the family. Source: arXiv:1409.3085v2, lines
76–86, the representations `j` of a compact Lie group, "we restrict ourselves to unitary
representations". -/
def IsComplete : Prop :=
  ∀ (n : ℕ) (A : G →* Matrix (Fin n) (Fin n) ℂ), Continuous A →
    (∀ g, A g ∈ unitaryGroup (Fin n) ℂ) → (mulVecRepresentation A).IsIrreducible →
      ∃ J, Nonempty ((mulVecRepresentation A).Equiv (mulVecRepresentation (D J)))

/-- Functions that transform by a representation equivalent to a member of the family are
combinations of its matrix coefficients. -/
theorem mem_coeffSpan_of_equiv {n : Type*} [Fintype n] [DecidableEq n] {A : G →* Matrix n n ℂ}
    {φ : n → C(G, ℂ)} (hφ : ∀ h j, rightTranslate h (φ j) = ∑ i, A h i j • φ i) {J : ι}
    (e : (mulVecRepresentation A).Equiv (mulVecRepresentation (D J))) (j : n) :
    φ j ∈ coeffSpan D hD := by
  let T := LinearMap.toMatrix' e.toLinearEquiv.toLinearMap
  let T' := LinearMap.toMatrix' e.toLinearEquiv.symm.toLinearMap
  have hA : ∀ h, A h = T' * D J h * T := fun h ↦ by
    refine Matrix.toLin'.injective (LinearMap.ext fun v ↦ ?_)
    have h1 := e.toIntertwiningMap.isIntertwining _ _ h v
    simp only [Matrix.toLin'_mul, LinearMap.comp_apply, T, T', Matrix.toLin'_toMatrix',
      Matrix.toLin'_apply]
    apply e.toLinearEquiv.injective
    exact h1.trans (e.toLinearEquiv.apply_symm_apply _).symm
  have h : φ j = ∑ i, ∑ b, ∑ a, (φ i 1 * (T' i a * T b j)) • coeffMap D hD J a b := by
    ext h
    have h1 := congrArg (fun f : C(G, ℂ) ↦ f 1) (hφ h j)
    simp only [rightTranslate_apply, one_mul] at h1
    rw [h1]
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, hA, Matrix.mul_apply, coeffMap_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun a _ ↦ by ring
  rw [h]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun b _ ↦ Submodule.sum_mem _ fun a _ ↦
    Submodule.smul_mem _ _ (coeffMap_mem_coeffSpan D hD J a b)

/-! ### Finite-dimensional spaces invariant under right translations -/

section L2

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)

local notation "L²" => Lp ℂ 2 μ

/-- The inclusion of the continuous functions in `L²(G, μ)`. -/
abbrev toL2 [IsFiniteMeasure μ] : C(G, ℂ) →L[ℂ] Lp ℂ 2 μ :=
  ContinuousMap.toLp 2 μ ℂ

variable [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

/-- The normalized Haar measure of a compact group is right invariant: its image under a right
translation is a left-invariant probability measure. -/
instance isMulRightInvariant_of_isProbabilityMeasure : μ.IsMulRightInvariant where
  map_mul_right_eq_self h := by
    have := Measure.isHaarMeasure_map_mul_right μ h
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

/-- Right translations preserve the inner product of `L²(G)`. -/
theorem inner_toL2_rightTranslate (h : G) (φ ψ : C(G, ℂ)) :
    ⟪toL2 μ (rightTranslate h φ), toL2 μ (rightTranslate h ψ)⟫_ℂ = ⟪toL2 μ φ, toL2 μ ψ⟫_ℂ := by
  rw [ContinuousMap.inner_toLp, ContinuousMap.inner_toLp]
  exact integral_mul_right_eq_self (fun x ↦ ψ x * conj (φ x)) h

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem rightTranslate_inv_rightTranslate (h : G) (φ : C(G, ℂ)) :
    rightTranslate h (rightTranslate h⁻¹ φ) = φ := by
  ext x
  simp

include μ in
/-- **A minimal right-invariant space consists of matrix coefficients**: a nonzero
finite-dimensional space `S` of continuous functions invariant under right translations, without
smaller nonzero invariant subspace, lies in the span of the matrix coefficients of a complete
family. An orthonormal basis for the inner product of `L²(G)` turns the right translations on `S`
into an irreducible unitary matrix representation. -/
theorem le_coeffSpan_of_minimal (hcomp : IsComplete D) (S : Submodule ℂ C(G, ℂ))
    [FiniteDimensional ℂ S] (hS : ∀ h, ∀ φ ∈ S, rightTranslate h φ ∈ S) (hne : S ≠ ⊥)
    (hmin : ∀ S' ≤ S, (∀ h, ∀ φ ∈ S', rightTranslate h φ ∈ S') → S' = ⊥ ∨ S' = S) :
    S ≤ coeffSpan D hD := by
  let U : Submodule ℂ (Lp ℂ 2 μ) := S.map (toL2 μ).toLinearMap
  have hinj : Function.Injective (toL2 μ) := ContinuousMap.toLp_injective μ
  let eU : S ≃ₗ[ℂ] U := Submodule.equivMapOfInjective _ hinj S
  have : FiniteDimensional ℂ U := eU.finiteDimensional
  let b := stdOrthonormalBasis ℂ U
  let φ : Fin (Module.finrank ℂ U) → C(G, ℂ) := fun i ↦ (eU.symm (b i) : C(G, ℂ))
  have hφS : ∀ i, φ i ∈ S := fun i ↦ (eU.symm (b i)).2
  have hφb : ∀ i, toL2 μ (φ i) = (b i : Lp ℂ 2 μ) := fun i ↦
    congrArg Subtype.val (eU.apply_symm_apply (b i))
  have horth : ∀ i j, ⟪toL2 μ (φ i), toL2 μ (φ j)⟫_ℂ = if i = j then 1 else 0 := fun i j ↦ by
    rw [hφb, hφb, ← Submodule.coe_inner, orthonormal_iff_ite.1 b.orthonormal]
  -- the expansion of an element of `S` in the basis
  have hexp : ∀ ψ ∈ S, ψ = ∑ i, ⟪toL2 μ (φ i), toL2 μ ψ⟫_ℂ • φ i := fun ψ hψ ↦ by
    apply hinj
    have h := b.sum_repr (eU ⟨ψ, hψ⟩)
    have h' := congrArg (Subtype.val : U → Lp ℂ 2 μ) h
    simp only [Submodule.coe_sum, Submodule.coe_smul, b.repr_apply_apply, Submodule.coe_inner]
      at h'
    rw [map_sum]
    simp only [map_smul, hφb]
    exact h'.symm
  let A : G → Matrix (Fin (Module.finrank ℂ U)) (Fin (Module.finrank ℂ U)) ℂ :=
    fun h ↦ Matrix.of fun i j ↦ ⟪toL2 μ (φ i), toL2 μ (rightTranslate h (φ j))⟫_ℂ
  have hA : ∀ h j, rightTranslate h (φ j) = ∑ i, A h i j • φ i := fun h j ↦
    hexp _ (hS h _ (hφS j))
  let A' : G →* Matrix (Fin (Module.finrank ℂ U)) (Fin (Module.finrank ℂ U)) ℂ :=
    { toFun := A
      map_one' := by
        ext i j
        have : rightTranslate 1 (φ j) = φ j := by ext x; simp
        simp only [A, Matrix.of_apply, this, horth, Matrix.one_apply]
      map_mul' := fun g h ↦ by
        ext i j
        have : rightTranslate (g * h) (φ j) = ∑ k, A h k j • rightTranslate g (φ k) := by
          have h1 : rightTranslate (g * h) (φ j) = rightTranslate g (rightTranslate h (φ j)) := by
            ext x
            simp [mul_assoc]
          rw [h1, hA h j, map_sum]
          simp only [map_smul]
        simp only [Matrix.mul_apply, A, Matrix.of_apply, this, map_sum, map_smul, inner_sum,
          inner_smul_right]
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _ }
  have hAc : Continuous A' := continuous_matrix fun i j ↦
    Continuous.inner continuous_const ((toL2 μ).continuous.comp (continuous_rightTranslate (φ j)))
  have hAu : ∀ g, A' g ∈ unitaryGroup (Fin (Module.finrank ℂ U)) ℂ := fun g ↦ by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    have h := inner_toL2_rightTranslate μ g (φ i) (φ j)
    rw [horth, hA g i, hA g j] at h
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, horth,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply, ← h]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  -- a coefficient vector as an element of `S`
  let c : (Fin (Module.finrank ℂ U) → ℂ) →ₗ[ℂ] C(G, ℂ) := Fintype.linearCombination ℂ φ
  have hc : ∀ v, c v = ∑ i, v i • φ i := fun v ↦ Fintype.linearCombination_apply ℂ φ v
  have hcinj : Function.Injective c := by
    refine (injective_iff_map_eq_zero c).2 fun v hv ↦ funext fun i ↦ ?_
    have h := congrArg (fun ψ ↦ ⟪toL2 μ (φ i), toL2 μ ψ⟫_ℂ) hv
    simpa [hc, inner_sum, inner_smul_right, horth] using h
  have hcA : ∀ g v, c (A' g *ᵥ v) = rightTranslate g (c v) := fun g v ↦ by
    rw [hc, hc, map_sum]
    simp only [map_smul, hA, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct,
      Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [mul_comm]; rfl
  have hcS : LinearMap.range c = S := by
    refine le_antisymm ?_ fun ψ hψ ↦ ⟨_, (hc _).trans (hexp ψ hψ).symm⟩
    rintro _ ⟨v, rfl⟩
    rw [hc]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hφS i)
  have hirr : (mulVecRepresentation A').IsIrreducible := by
    refine { exists_pair_ne := ⟨⊥, ⊤, fun h ↦ hne ?_⟩, eq_bot_or_eq_top := fun P ↦ ?_ }
    · have h' : (⊥ : Submodule ℂ (Fin (Module.finrank ℂ U) → ℂ)) = ⊤ :=
        congrArg Subrepresentation.toSubmodule h
      rw [← hcS, LinearMap.range_eq_map, ← h', Submodule.map_bot]
    · have hP := hmin (P.toSubmodule.map c) (hcS ▸ LinearMap.map_le_range) (by
        rintro h _ ⟨v, hv, rfl⟩
        exact ⟨A' h *ᵥ v, P.apply_mem_toSubmodule h hv, hcA h v⟩)
      rcases hP with h | h
      · refine Or.inl (Subrepresentation.ext ?_)
        exact Submodule.map_injective_of_injective hcinj (h.trans (Submodule.map_bot c).symm)
      · refine Or.inr (Subrepresentation.ext ?_)
        refine Submodule.map_injective_of_injective hcinj ?_
        rw [h, ← hcS, LinearMap.range_eq_map]
        rfl
  obtain ⟨J, ⟨e⟩⟩ := hcomp _ A' hAc hAu hirr
  rw [← hcS]
  rintro _ ⟨v, rfl⟩
  rw [hc]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (mem_coeffSpan_of_equiv D hD (A := A') hA e i)

include μ in
/-- **A finite-dimensional space of continuous functions invariant under right translations
consists of matrix coefficients** of the irreducible representations: the orthogonal complement in
it of its part in the span of the coefficients is invariant, and a minimal invariant subspace of
that complement would lie in the span. -/
theorem le_coeffSpan_of_forall_rightTranslate_mem (hcomp : IsComplete D)
    (W : Submodule ℂ C(G, ℂ)) [FiniteDimensional ℂ W]
    (hW : ∀ h, ∀ φ ∈ W, rightTranslate h φ ∈ W) : W ≤ coeffSpan D hD := by
  have hinj : Function.Injective (toL2 μ) := ContinuousMap.toLp_injective μ
  let W₁ := W ⊓ coeffSpan D hD
  have hW₁ : ∀ h, ∀ φ ∈ W₁, rightTranslate h φ ∈ W₁ := fun h φ hφ ↦
    ⟨hW h φ hφ.1, rightTranslate_mem_coeffSpan D hD h hφ.2⟩
  let V := W.map (toL2 μ).toLinearMap
  let V₁ := W₁.map (toL2 μ).toLinearMap
  have : FiniteDimensional ℂ W₁ := Submodule.finiteDimensional_inf_left _ _
  have hV : V₁ ≤ V := Submodule.map_mono inf_le_left
  let C := W ⊓ V₁ᗮ.comap (toL2 μ).toLinearMap
  have hCinv : ∀ h, ∀ φ ∈ C, rightTranslate h φ ∈ C := by
    refine fun h φ hφ ↦ ⟨hW h φ hφ.1, (Submodule.mem_orthogonal _ _).2 ?_⟩
    rintro _ ⟨η, hη, rfl⟩
    have h1 := (Submodule.mem_orthogonal _ _).1 hφ.2 _ ⟨_, hW₁ h⁻¹ η hη, rfl⟩
    rw [← h1]
    refine Eq.trans ?_ (inner_toL2_rightTranslate μ h (rightTranslate h⁻¹ η) φ)
    rw [rightTranslate_inv_rightTranslate]
    rfl
  suffices hC : C = ⊥ by
    have h1 : V₁ᗮ ⊓ V = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 ?_
      rintro _ ⟨hψ, φ, hφ, rfl⟩
      have : φ ∈ C := ⟨hφ, hψ⟩
      rw [hC, Submodule.mem_bot] at this
      rw [this, map_zero]
    have h2 : V₁ = V := by
      have h3 := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hV
      rwa [h1, sup_bot_eq] at h3
    have h3 : W₁ = W := Submodule.map_injective_of_injective hinj h2
    exact h3 ▸ inf_le_right
  by_contra hC
  have : FiniteDimensional ℂ C := Submodule.finiteDimensional_inf_left _ _
  obtain ⟨S, ⟨hne, hSC, hS⟩, hmin⟩ := (measure fun S : Submodule ℂ C(G, ℂ) ↦
    Module.finrank ℂ S).wf.has_min
      {S | S ≠ ⊥ ∧ S ≤ C ∧ ∀ h, ∀ φ ∈ S, rightTranslate h φ ∈ S} ⟨C, hC, le_rfl, hCinv⟩
  have : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le hSC
  have hSN : S ≤ coeffSpan D hD := le_coeffSpan_of_minimal D hD μ hcomp S hS hne
    fun S' hS' hinv ↦ or_iff_not_imp_left.2 fun hne' ↦ Submodule.eq_of_le_of_finrank_le hS'
      (not_lt.1 (hmin S' ⟨hne', hS'.trans hSC, hinv⟩))
  refine hne ((Submodule.eq_bot_iff _).2 fun φ hφ ↦ hinj ?_)
  rw [map_zero]
  exact inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 (hSC hφ).2 _
    ⟨φ, ⟨(hSC hφ).1, hSN hφ⟩, rfl⟩)

/-! ### Convolution operators -/

/-- The vectors `y ↦ conj k(x y⁻¹)` of `L²(G)`, a continuous family in `x`. -/
def kernelVec (k : C(G, ℂ)) : C(G, Lp ℂ 2 μ) :=
  (⟨toL2 μ, (toL2 μ).continuous⟩ : C(C(G, ℂ), Lp ℂ 2 μ)).comp
    (ContinuousMap.curry ⟨fun p : G × G ↦ conj (k (p.1 * p.2⁻¹)), by fun_prop⟩)

/-- The convolution `(k * f)(x) = ∫ k(x y⁻¹) f(y) dμ(y)`, a continuous function for `f ∈ L²(G)`. -/
def conv (k : C(G, ℂ)) : Lp ℂ 2 μ →L[ℂ] C(G, ℂ) :=
  innerMap (kernelVec μ k)

omit [μ.IsHaarMeasure] in
theorem conv_toL2_apply (k φ : C(G, ℂ)) (x : G) :
    conv μ k (toL2 μ φ) x = ∫ y, φ y * k (x * y⁻¹) ∂μ := by
  change ⟪toL2 μ _, toL2 μ φ⟫_ℂ = _
  rw [ContinuousMap.inner_toLp]
  simp

/-- The convolution as an operator on `L²(G)`. -/
def convOp (k : C(G, ℂ)) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  toL2 μ ∘L conv μ k

omit [μ.IsHaarMeasure] in
theorem isCompactOperator_convOp (k : C(G, ℂ)) : IsCompactOperator (convOp μ k) :=
  (isCompactOperator_innerMap _).clm_comp (toL2 μ)

/-- The convolution by `k` is self-adjoint if `k(z⁻¹) = conj k(z)`. -/
theorem isSymmetric_convOp {k : C(G, ℂ)} (hk : ∀ z, k z⁻¹ = conj (k z)) :
    (convOp μ k).IsSymmetric := by
  intro f g
  change ⟪convOp μ k f, g⟫_ℂ = ⟪f, convOp μ k g⟫_ℂ
  refine DenseRange.induction_on₂ (p := fun f g ↦ ⟪convOp μ k f, g⟫_ℂ = ⟪f, convOp μ k g⟫_ℂ)
    (ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 2) (by simp)) (isClosed_eq (by fun_prop)
    (by fun_prop)) (fun φ ψ ↦ ?_) f g
  change ⟪toL2 μ (conv μ k (toL2 μ φ)), toL2 μ ψ⟫_ℂ = ⟪toL2 μ φ, toL2 μ (conv μ k (toL2 μ ψ))⟫_ℂ
  rw [ContinuousMap.inner_toLp, ContinuousMap.inner_toLp]
  simp only [conv_toL2_apply, ← integral_conj, ← integral_const_mul, ← integral_mul_const]
  rw [integral_integral_swap_of_hasCompactSupport (by fun_prop)
    (HasCompactSupport.of_compactSpace _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_))
  have : k (y * x⁻¹) = conj (k (x * y⁻¹)) := by rw [← hk]; simp
  simp only [map_mul, this]
  ring

/-- Convolution commutes with right translations. -/
theorem conv_toL2_rightTranslate (k φ : C(G, ℂ)) (h : G) :
    conv μ k (toL2 μ (rightTranslate h φ)) = rightTranslate h (conv μ k (toL2 μ φ)) := by
  ext x
  rw [rightTranslate_apply, conv_toL2_apply, conv_toL2_apply,
    ← integral_mul_right_eq_self (fun y ↦ φ y * k (x * h * y⁻¹)) h]
  simp [mul_assoc]

/-- An eigenvector of a convolution for a nonzero eigenvalue is a combination of matrix
coefficients. -/
theorem mem_map_coeffSpan_of_convOp_eq_smul (hcomp : IsComplete D) (k : C(G, ℂ)) {c : ℂ}
    (hc : c ≠ 0) {ψ : Lp ℂ 2 μ} (hψ : convOp μ k ψ = c • ψ) :
    ψ ∈ (coeffSpan D hD).map (toL2 μ).toLinearMap := by
  have hinj : Function.Injective (toL2 μ) := ContinuousMap.toLp_injective μ
  let W : Submodule ℂ C(G, ℂ) :=
    LinearMap.ker ((conv μ k ∘L toL2 μ).toLinearMap - c • LinearMap.id)
  have hW : ∀ φ, φ ∈ W ↔ conv μ k (toL2 μ φ) = c • φ := fun φ ↦ by
    simp [W, LinearMap.mem_ker, sub_eq_zero]
  have hE : ∀ φ : W, toL2 μ φ ∈ eigenspace (convOp μ k).toLinearMap c := fun φ ↦ by
    rw [mem_eigenspace_iff]
    change toL2 μ (conv μ k (toL2 μ φ)) = _
    rw [(hW φ).1 φ.2, map_smul]
  have := ContinuousLinearMap.finite_dimensional_eigenspace (isCompactOperator_convOp μ k) c hc
  have : FiniteDimensional ℂ W := by
    refine FiniteDimensional.of_injective
      (((toL2 μ).toLinearMap.comp W.subtype).codRestrict _ hE) fun φ φ' h ↦ ?_
    exact Subtype.ext (hinj (congrArg Subtype.val h))
  have hle := le_coeffSpan_of_forall_rightTranslate_mem D hD μ hcomp W fun h φ hφ ↦ by
    rw [hW] at hφ ⊢
    rw [conv_toL2_rightTranslate, hφ, map_smul]
  have h1 : toL2 μ (c⁻¹ • conv μ k ψ) = ψ := by
    rw [map_smul]
    change c⁻¹ • convOp μ k ψ = ψ
    rw [hψ, smul_smul, inv_mul_cancel₀ hc, one_smul]
  refine ⟨c⁻¹ • conv μ k ψ, hle ((hW _).2 ?_), h1⟩
  rw [h1, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-! ### The theorem -/

/-- **The Peter–Weyl theorem**: a function of `L²(G)` orthogonal to all matrix coefficients of the
irreducible unitary representations vanishes. -/
theorem eq_zero_of_forall_inner_coeff_eq_zero (hcomp : IsComplete D) {f : Lp ℂ 2 μ}
    (hf : ∀ J m n, ⟪toL2 μ (coeffMap D hD J m n), f⟫_ℂ = 0) : f = 0 := by
  have hf' : ∀ φ ∈ coeffSpan D hD, ⟪toL2 μ φ, f⟫_ℂ = 0 := fun φ hφ ↦ by
    induction hφ using Submodule.span_induction with
    | mem φ h => obtain ⟨p, rfl⟩ := h; exact hf _ _ _
    | zero => simp
    | add φ ψ _ _ h h' => rw [map_add, inner_add_left, h, h', add_zero]
    | smul c φ _ h => rw [map_smul, inner_smul_left, h, mul_zero]
  -- `f` is orthogonal to the functions with `k(z⁻¹) = conj k(z)`
  have hsymm : ∀ k : C(G, ℂ), (∀ z, k z⁻¹ = conj (k z)) → ⟪toL2 μ k, f⟫_ℂ = 0 := fun k hk ↦ by
    have hT := isSymmetric_convOp μ hk
    have h0 : convOp μ k f = 0 := by
      rw [← Submodule.mem_bot ℂ, ← ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
        (isCompactOperator_convOp μ k) hT, Submodule.mem_orthogonal]
      intro u hu
      induction hu using Submodule.iSup_induction' with
      | mem c u hu =>
        have hu' : convOp μ k u = c • u := mem_eigenspace_iff.1 hu
        have h1 : ⟪u, convOp μ k f⟫_ℂ = ⟪convOp μ k u, f⟫_ℂ := (hT u f).symm
        rw [h1, hu', inner_smul_left]
        by_cases hc : c = 0
        · simp [hc]
        · obtain ⟨φ, hφ, rfl⟩ := mem_map_coeffSpan_of_convOp_eq_smul D hD μ hcomp k hc hu'
          exact mul_eq_zero_of_right _ (hf' φ hφ)
      | zero => simp
      | add u v _ _ h h' => rw [inner_add_left, h, h', add_zero]
    have h1 : conv μ k f = 0 := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ
      (h0.trans (map_zero _).symm)
    have h2 : kernelVec μ k 1 = toL2 μ k := by
      refine congrArg (toL2 μ) (ContinuousMap.ext fun y ↦ ?_)
      change conj (k (1 * y⁻¹)) = k y
      rw [one_mul, hk, Complex.conj_conj]
    have h3 := congrArg (fun φ : C(G, ℂ) ↦ φ 1) h1
    change ⟪kernelVec μ k 1, f⟫_ℂ = 0 at h3
    rwa [h2] at h3
  have hall : ∀ k : C(G, ℂ), ⟪toL2 μ k, f⟫_ℂ = 0 := fun k ↦ by
    let k' : C(G, ℂ) := ⟨fun z ↦ conj (k z⁻¹), by fun_prop⟩
    have h1 := hsymm (k + k') fun z ↦ by simp [k', add_comm]
    have h2 := hsymm (Complex.I • (k - k')) fun z ↦ by simp [k']; ring
    rw [map_smul, inner_smul_left, map_sub, inner_sub_left] at h2
    rw [map_add, inner_add_left] at h1
    have h3 : ⟪toL2 μ k, f⟫_ℂ - ⟪toL2 μ k', f⟫_ℂ = 0 :=
      (mul_eq_zero.1 h2).resolve_left (by simp)
    linear_combination (h1 + h3) / 2
  have hdense : DenseRange (toL2 μ) := ContinuousMap.toLp_denseRange ℂ μ ℂ (by simp)
  exact hdense.eq_zero_of_inner_right ℂ fun φ ↦ hall φ

/-- **The Peter–Weyl theorem**: the span of the matrix coefficients of the irreducible unitary
representations is dense in `L²(G)`. -/
theorem topologicalClosure_span_coeff (hcomp : IsComplete D) :
    ((coeffSpan D hD).map (toL2 μ).toLinearMap).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  exact fun f hf ↦ eq_zero_of_forall_inner_coeff_eq_zero D hD μ hcomp fun J m n ↦
    (Submodule.mem_orthogonal _ _).1 hf _ ⟨_, coeffMap_mem_coeffSpan D hD J m n, rfl⟩

end L2

end CompactGroup

end LGT
