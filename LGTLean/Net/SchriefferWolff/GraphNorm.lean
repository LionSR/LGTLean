/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.Bimodule
import LGTLean.Net.KatoRellich

/-!
# The Schrieffer–Wolff transformation for operators from a domain to the space

Let `D` and `H` be complex Banach spaces and `ι : D → H` a bounded operator, in the examples the
inclusion of the domain of a closed operator with the graph norm. The bounded operators from `D` to
`H` contain the unbounded operator and all its relatively bounded perturbations. They are a
bimodule over the algebra of the pairs of bounded operators `S_D` on `D` and `S_H` on `H` with
`ι S_D = S_H ι` (`ManyBody.intertwinerAlgebra`): `S X = S_H ∘ X` and `X S = X ∘ S_D`. For `ι`
injective this is the algebra of the operators on `H` that map `D` to itself and are bounded for
both norms, and the norm is the larger of the two.

A solution of the commutator equation that maps `H` to `D` has both components
(`ManyBody.BlockSplitting.ofLift`): if `L̂ : B(D, H) → B(H, D)` and `𝒟` satisfy
`T (L̂ X) ι - ι (L̂ X) T = X - 𝒟 X`, then the theorems of `LGTLean.Net.SchriefferWolff.Bimodule`
apply with `ℓ = ‖ι‖ ‖L̂‖`.

For an operator `T` with a domain on `H`, a point `c` and a scale `s > 0`, the graph of
`(T - c) / s` (`ManyBody.scaledGraph`) is the domain with the norm
`max (‖x‖, ‖(T - c) x‖ / s)`. A linear map `V` of the domain with `‖V x‖ ≤ a ‖x‖ + b ‖(T - c) x‖` is
a bounded operator on this space with norm at most `a + b s` (`ManyBody.ofRelBounded`).

The file states no gauge theory and belongs in QICLean. The statements are not in the sources of
`LGTLean.Net.SchriefferWolff.Splitting`, which treat bounded operators.

## Main definitions

* `ManyBody.intertwinerAlgebra` — the algebra of the pairs of operators.
* `ManyBody.intertwinerOfLift` — the pair `(R ι, ι R)` for `R : H → D`.
* `ManyBody.BlockSplitting.ofLift` — the splitting.
* `ManyBody.scaledGraph`, `ManyBody.scaledIncl`, `ManyBody.scaledOp` — the domain of an operator
  as a Banach space, its inclusion, and the operator on it.
* `ManyBody.ofRelBounded`, `ManyBody.toDomainMap` — relatively bounded operators as bounded
  operators, and conversely.
-/

namespace ManyBody

/-! ### The algebra and the bimodule -/

section Algebra

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [NormedAddCommGroup H]
  [NormedSpace ℂ H]

/-- **The algebra of the operators that are bounded on `D` and on `H`**: the pairs `(S_D, S_H)`
with `ι S_D = S_H ι`, with the norm `max (‖S_D‖, ‖S_H‖)`. -/
def intertwinerAlgebra (ι : D →L[ℂ] H) : Subalgebra ℂ ((D →L[ℂ] D) × (H →L[ℂ] H)) where
  carrier := {S | ∀ x, ι (S.1 x) = S.2 (ι x)}
  mul_mem' {S S'} h h' x := (h _).trans (congrArg S.2 (h' x))
  add_mem' {S S'} h h' x := by
    change ι (S.1 x + S'.1 x) = S.2 (ι x) + S'.2 (ι x)
    rw [map_add, h, h']
  algebraMap_mem' c x := map_smul ι c x

variable {ι : D →L[ℂ] H}

namespace intertwinerAlgebra

/-- The operator `S_D` on `D`. -/
def onDomain : intertwinerAlgebra ι →ₐ[ℂ] (D →L[ℂ] D) :=
  (AlgHom.fst ℂ _ _).comp (intertwinerAlgebra ι).val

/-- The operator `S_H` on `H`. -/
def onSpace : intertwinerAlgebra ι →ₐ[ℂ] (H →L[ℂ] H) :=
  (AlgHom.snd ℂ _ _).comp (intertwinerAlgebra ι).val

theorem incl_onDomain (S : intertwinerAlgebra ι) (x : D) :
    ι (onDomain S x) = onSpace S (ι x) := S.property x

theorem norm_onDomain_le (S : intertwinerAlgebra ι) : ‖onDomain S‖ ≤ ‖S‖ := norm_fst_le S.val

theorem norm_onSpace_le (S : intertwinerAlgebra ι) : ‖onSpace S‖ ≤ ‖S‖ := norm_snd_le S.val

theorem isClosed_carrier :
    IsClosed (intertwinerAlgebra ι : Set ((D →L[ℂ] D) × (H →L[ℂ] H))) := by
  have h : (intertwinerAlgebra ι : Set ((D →L[ℂ] D) × (H →L[ℂ] H))) =
      ⋂ x : D, {S | ι (S.1 x) = S.2 (ι x)} := by
    ext S
    simp only [Set.mem_iInter]
    rfl
  rw [h]
  exact isClosed_iInter fun x ↦ isClosed_eq (by fun_prop) (by fun_prop)

instance [CompleteSpace D] [CompleteSpace H] : CompleteSpace (intertwinerAlgebra ι) :=
  isClosed_carrier.completeSpace_coe

/-- The left action `S X = S_H ∘ X`. -/
instance : Module (intertwinerAlgebra ι) (D →L[ℂ] H) where
  smul S X := onSpace S ∘L X
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := ContinuousLinearMap.comp_zero _
  smul_add _ := ContinuousLinearMap.comp_add _
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

/-- The right action `X S = X ∘ S_D`. -/
instance : Module (intertwinerAlgebra ι)ᵐᵒᵖ (D →L[ℂ] H) where
  smul S X := X ∘L onDomain S.unop
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ X := ContinuousLinearMap.comp_add X _ _
  zero_smul X := ContinuousLinearMap.comp_zero X

theorem smul_hom_apply (S : intertwinerAlgebra ι) (X : D →L[ℂ] H) (x : D) :
    (S • X) x = onSpace S (X x) := rfl

theorem op_smul_hom_apply (S : intertwinerAlgebra ι) (X : D →L[ℂ] H) (x : D) :
    (MulOpposite.op S • X) x = X (onDomain S x) := rfl

instance : IsBoundedSMul (intertwinerAlgebra ι) (D →L[ℂ] H) :=
  .of_norm_smul_le fun S _ ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_onSpace_le S) (norm_nonneg _))

instance : IsBoundedSMul (intertwinerAlgebra ι)ᵐᵒᵖ (D →L[ℂ] H) :=
  .of_norm_smul_le fun S _ ↦ (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (norm_onDomain_le S.unop) (norm_nonneg _)))

instance : SMulCommClass (intertwinerAlgebra ι) (intertwinerAlgebra ι)ᵐᵒᵖ (D →L[ℂ] H) :=
  ⟨fun _ _ _ ↦ rfl⟩

instance : IsScalarTower ℂ (intertwinerAlgebra ι) (D →L[ℂ] H) := ⟨fun _ _ _ ↦ rfl⟩

instance : IsScalarTower ℂ (intertwinerAlgebra ι)ᵐᵒᵖ (D →L[ℂ] H) :=
  ⟨fun c S X ↦ X.comp_smul c (onDomain S.unop)⟩

variable [CompleteSpace D] [CompleteSpace H]

theorem onSpace_exp (S : intertwinerAlgebra ι) :
    onSpace (NormedSpace.exp S) = NormedSpace.exp (onSpace S) := by
  let _ : NormedAlgebra ℚ (intertwinerAlgebra ι) := NormedAlgebra.restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp onSpace (continuous_snd.comp continuous_subtypeVal) S

theorem onDomain_exp (S : intertwinerAlgebra ι) :
    onDomain (NormedSpace.exp S) = NormedSpace.exp (onDomain S) := by
  let _ : NormedAlgebra ℚ (intertwinerAlgebra ι) := NormedAlgebra.restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (D →L[ℂ] D) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp onDomain (continuous_fst.comp continuous_subtypeVal) S

end intertwinerAlgebra

open intertwinerAlgebra

/-! ### Splittings from operators with values in the domain -/

/-- **The pair `(R ι, ι R)`** of an operator `R : H → D`. -/
def intertwinerOfLift (ι : D →L[ℂ] H) (R : H →L[ℂ] D) : intertwinerAlgebra ι :=
  ⟨(R ∘L ι, ι ∘L R), fun _ ↦ rfl⟩

theorem onDomain_intertwinerOfLift (R : H →L[ℂ] D) :
    onDomain (intertwinerOfLift ι R) = R ∘L ι := rfl

theorem onSpace_intertwinerOfLift (R : H →L[ℂ] D) :
    onSpace (intertwinerOfLift ι R) = ι ∘L R := rfl

theorem norm_intertwinerOfLift_le (R : H →L[ℂ] D) : ‖intertwinerOfLift ι R‖ ≤ ‖ι‖ * ‖R‖ :=
  max_le ((ContinuousLinearMap.opNorm_comp_le _ _).trans_eq (mul_comm _ _))
    (ContinuousLinearMap.opNorm_comp_le _ _)

namespace BlockSplitting

/-- **The splitting of `[T, ·]` on `B(D, H)` from a solution with values in `B(H, D)`**: linear maps
`𝒟` and `L̂` with `T (L̂ X) ι - ι (L̂ X) T = X - 𝒟 X`. -/
noncomputable def ofLift {T : D →L[ℂ] H} (𝒟 : (D →L[ℂ] H) →L[ℂ] (D →L[ℂ] H))
    (Lh : (D →L[ℂ] H) →L[ℂ] (H →L[ℂ] D))
    (h : ∀ X x, T (Lh X (ι x)) - ι (Lh X (T x)) = X x - 𝒟 X x) :
    BlockSplitting (bimoduleDerivation (A := intertwinerAlgebra ι) T) where
  diag := 𝒟
  prim := LinearMap.mkContinuous
    { toFun := fun X ↦ intertwinerOfLift ι (Lh X)
      map_add' := fun X Y ↦ Subtype.ext (Prod.ext (by ext; simp [intertwinerOfLift])
        (by ext; simp [intertwinerOfLift]))
      map_smul' := fun a X ↦ Subtype.ext (Prod.ext (by ext; simp [intertwinerOfLift])
        (by ext; simp [intertwinerOfLift])) }
    (‖ι‖ * ‖Lh‖) fun X ↦ (norm_intertwinerOfLift_le _).trans (by
      rw [mul_assoc]
      gcongr
      exact Lh.le_opNorm X)
  mem_graph X := mem_graph_bimoduleDerivation.mpr (ContinuousLinearMap.ext fun x ↦ h X x)

theorem ofLift_prim {T : D →L[ℂ] H} {𝒟 : (D →L[ℂ] H) →L[ℂ] (D →L[ℂ] H)}
    {Lh : (D →L[ℂ] H) →L[ℂ] (H →L[ℂ] D)}
    (h : ∀ X x, T (Lh X (ι x)) - ι (Lh X (T x)) = X x - 𝒟 X x) (X : D →L[ℂ] H) :
    (ofLift 𝒟 Lh h).prim X = intertwinerOfLift ι (Lh X) := rfl

end BlockSplitting

end Algebra

/-! ### The domain of an operator as a Banach space -/

section Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The domain of `T` with the norm `max (‖x‖, ‖(T - c) x‖ / s)`**: the pairs `(x, y)` with
`T x = c x + s y`, that is, the graph of `(T - c) / s`. -/
def scaledGraph (T : E →ₗ.[ℂ] E) (c s : ℂ) : Submodule ℂ (E × E) :=
  T.graph.comap ((LinearMap.fst ℂ E E).prod (c • LinearMap.fst ℂ E E + s • LinearMap.snd ℂ E E))

variable {T : E →ₗ.[ℂ] E} {c s : ℂ}

theorem mem_scaledGraph {z : E × E} : z ∈ scaledGraph T c s ↔ (z.1, c • z.1 + s • z.2) ∈ T.graph :=
  .rfl

theorem isClosed_scaledGraph (hT : T.IsClosed) : IsClosed (scaledGraph T c s : Set (E × E)) :=
  hT.preimage (f := fun z : E × E ↦ (z.1, c • z.1 + s • z.2)) (by fun_prop)

/-- The inclusion `(x, y) ↦ x` of the domain. -/
def scaledIncl (T : E →ₗ.[ℂ] E) (c s : ℂ) : scaledGraph T c s →L[ℂ] E :=
  ContinuousLinearMap.fst ℂ E E ∘L (scaledGraph T c s).subtypeL

theorem scaledIncl_apply (z : scaledGraph T c s) : scaledIncl T c s z = z.val.1 := rfl

theorem norm_scaledIncl_le : ‖scaledIncl T c s‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    rw [one_mul]
    exact norm_fst_le z.val

/-- The operator `T`, as a bounded operator on its domain with the graph norm. -/
def scaledOp (T : E →ₗ.[ℂ] E) (c s : ℂ) : scaledGraph T c s →L[ℂ] E :=
  (c • ContinuousLinearMap.fst ℂ E E + s • ContinuousLinearMap.snd ℂ E E) ∘L
    (scaledGraph T c s).subtypeL

theorem scaledOp_apply (z : scaledGraph T c s) :
    scaledOp T c s z = c • z.val.1 + s • z.val.2 := rfl

theorem mem_graph_scaledOp (z : scaledGraph T c s) :
    (scaledIncl T c s z, scaledOp T c s z) ∈ T.graph := z.property

theorem apply_scaledIncl (z : scaledGraph T c s) :
    ∃ h : z.val.1 ∈ T.domain, T ⟨z.val.1, h⟩ = scaledOp T c s z := by
  have h1 := LinearPMap.mem_domain_of_mem_graph (mem_graph_scaledOp z)
  exact ⟨h1, T.mem_graph_snd_inj (T.mem_graph ⟨_, h1⟩) (mem_graph_scaledOp z) rfl⟩

/-- The pair `(x, (T x - c x) / s)` of a vector `x` of the domain. -/
noncomputable def toScaledGraph (T : E →ₗ.[ℂ] E) (c : ℂ) {s : ℂ} (hs : s ≠ 0) :
    T.domain →ₗ[ℂ] scaledGraph T c s :=
  LinearMap.codRestrict _
    (T.domain.subtype.prod (s⁻¹ • (T.toFun - c • T.domain.subtype))) fun x ↦ by
      rw [mem_scaledGraph]
      change ((x : E), c • (x : E) + s • s⁻¹ • (T x - c • (x : E))) ∈ T.graph
      rw [smul_inv_smul₀ hs, add_sub_cancel]
      exact T.mem_graph x

theorem toScaledGraph_val (hs : s ≠ 0) (x : T.domain) :
    (toScaledGraph T c hs x).val = ((x : E), s⁻¹ • (T x - c • (x : E))) := rfl

theorem scaledIncl_toScaledGraph (hs : s ≠ 0) (x : T.domain) :
    scaledIncl T c s (toScaledGraph T c hs x) = x := rfl

theorem scaledOp_toScaledGraph (hs : s ≠ 0) (x : T.domain) :
    scaledOp T c s (toScaledGraph T c hs x) = T x := by
  rw [scaledOp_apply, toScaledGraph_val, smul_inv_smul₀ hs, add_sub_cancel]

theorem scaledGraph_ext (hs : s ≠ 0) {z z' : scaledGraph T c s} (h : z.val.1 = z'.val.1) :
    z = z' := by
  have h1 := T.mem_graph_snd_inj z.property z'.property h
  change c • z.val.1 + s • z.val.2 = c • z'.val.1 + s • z'.val.2 at h1
  rw [h, add_right_inj] at h1
  exact Subtype.ext (Prod.ext h (smul_right_injective E hs h1))

/-- **A relatively bounded operator as a bounded operator** on the domain with the graph norm. -/
noncomputable def ofRelBounded (T : E →ₗ.[ℂ] E) (c s : ℂ) (V : T.domain →ₗ[ℂ] E) {a b : ℝ}
    (hV : ∀ x, ‖V x‖ ≤ a * ‖(x : E)‖ + b * ‖T x - c • (x : E)‖) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    scaledGraph T c s →L[ℂ] E :=
  LinearMap.mkContinuous
    (V ∘ₗ (scaledIncl T c s).toLinearMap.codRestrict T.domain fun z ↦ (apply_scaledIncl z).choose)
    (a + b * ‖s‖) fun z ↦ by
      obtain ⟨h1, h2⟩ := apply_scaledIncl z
      refine (hV _).trans ?_
      change a * ‖z.val.1‖ + b * ‖T ⟨z.val.1, _⟩ - c • z.val.1‖ ≤ _
      rw [h2, scaledOp_apply, add_sub_cancel_left, norm_smul, add_mul, mul_assoc]
      gcongr
      exacts [norm_fst_le z.val, norm_snd_le z.val]

variable {V : T.domain →ₗ[ℂ] E} {a b : ℝ}
  (hV : ∀ x, ‖V x‖ ≤ a * ‖(x : E)‖ + b * ‖T x - c • (x : E)‖) (ha : 0 ≤ a) (hb : 0 ≤ b)

theorem ofRelBounded_apply (z : scaledGraph T c s) (h : z.val.1 ∈ T.domain) :
    ofRelBounded T c s V hV ha hb z = V ⟨z.val.1, h⟩ := rfl

theorem norm_ofRelBounded_le : ‖ofRelBounded T c s V hV ha hb‖ ≤ a + b * ‖s‖ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- An operator on the domain with the graph norm, as a linear map of the domain. -/
noncomputable def toDomainMap (c : ℂ) {s : ℂ} (hs : s ≠ 0) (K : scaledGraph T c s →L[ℂ] E) :
    T.domain →ₗ[ℂ] E := K.toLinearMap ∘ₗ toScaledGraph T c hs

theorem toDomainMap_apply (hs : s ≠ 0) (K : scaledGraph T c s →L[ℂ] E) (x : T.domain) :
    toDomainMap c hs K x = K (toScaledGraph T c hs x) := rfl

theorem norm_toDomainMap_le (hs : s ≠ 0) (K : scaledGraph T c s →L[ℂ] E) (x : T.domain) :
    ‖toDomainMap c hs K x‖ ≤ ‖K‖ * max ‖(x : E)‖ (‖s‖⁻¹ * ‖T x - c • (x : E)‖) := by
  rw [← norm_inv, ← norm_smul]
  exact K.le_opNorm _

theorem toDomainMap_ofRelBounded (hs : s ≠ 0) :
    toDomainMap c hs (ofRelBounded T c s V hV ha hb) = V := rfl

end Graph

/-! ### Transformations of the sums -/

section Transform

open intertwinerAlgebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {T : E →ₗ.[ℂ] E} {c s : ℂ}

/-- **The transformation on the domain.** If `U (T + V) = (T + K) U` in the bimodule of the
operators from the domain of `T` to the space, then `U` maps the domain of `T` to itself and
`U (T + V) x = (T + K) U x` there. -/
theorem mem_graph_addOn_of_smul_eq (hs : s ≠ 0) {V K : scaledGraph T c s →L[ℂ] E}
    {U : intertwinerAlgebra (scaledIncl T c s)}
    (hU : U • (scaledOp T c s + V) = MulOpposite.op U • (scaledOp T c s + K)) {x y : E}
    (h : (x, y) ∈ (addOn T (toDomainMap c hs V)).graph) :
    (onSpace U x, onSpace U y) ∈ (addOn T (toDomainMap c hs K)).graph := by
  obtain ⟨hx, rfl⟩ := mem_graph_addOn.mp h
  set z := toScaledGraph T c hs ⟨x, hx⟩ with hz
  have h1 : onSpace U (scaledOp T c s z + V z) =
      scaledOp T c s (onDomain U z) + K (onDomain U z) :=
    congrArg (fun Y : scaledGraph T c s →L[ℂ] E ↦ Y z) hU
  have h2 : (onDomain U z).val.1 = onSpace U x := incl_onDomain U z
  obtain ⟨h3, h4⟩ := apply_scaledIncl (onDomain U z)
  rw [scaledOp_toScaledGraph] at h1
  refine mem_graph_addOn.mpr ⟨h2 ▸ h3, ?_⟩
  rw [toDomainMap_apply, toDomainMap_apply, h1]
  have h5 : (⟨onSpace U x, h2 ▸ h3⟩ : T.domain) = ⟨(onDomain U z).val.1, h3⟩ :=
    Subtype.ext h2.symm
  rw [h5, h4]
  congr 2
  exact scaledGraph_ext hs rfl

end Transform

end ManyBody
