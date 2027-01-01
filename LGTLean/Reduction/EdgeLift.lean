/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PositionParity
import LGTLean.Reduction.SiteProductSymmetry
import LGTLean.Reduction.SiteTerms

/-!
# Operators on the sites as operators on the sites and the edges

An operator `X` on the configurations `S → α` of the sites acts on the configurations
`S ⊕ F → α × Bool` of the sites and the edges with qubits: it changes the states of the sites and
leaves the qubits and the states of the edges (`LGT.PositionParity.liftEnd`).

* It is an algebra homomorphism that preserves adjoints and norms
  (`LGT.PositionParity.isL2Bounded_liftEnd`).
* It commutes with the embeddings `k ↦ (k, ε)` (`LGT.PositionParity.extendL2_liftEnd_embedL2`).
* A product of operators `A_s` of the sites is mapped to the product of the `A_s ⊗ 1`
  (`LGT.PositionParity.isSiteProduct_liftEnd`), and a term made of operators on single sites to one
  (`LGT.PositionParity.isSiteTerm_liftEnd`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace PositionParity

variable {S α F : Type*}

/-- The data of a configuration that the operators of the sites do not change. -/
abbrev Frame (S α F : Type*) : Type _ := (S → Bool) × (F → α × Bool)

/-- The configurations of the sites and edges, as the states of the sites and the other data. -/
def frameEquiv : (S ⊕ F → α × Bool) ≃ Frame S α F × (S → α) where
  toFun K := ((fun s ↦ (K (.inl s)).2, fun f ↦ K (.inr f)), fun s ↦ (K (.inl s)).1)
  invFun p := Sum.elim (fun s ↦ (p.2 s, p.1.1 s)) p.1.2
  left_inv K := funext fun s ↦ by rcases s with s | f <;> rfl
  right_inv p := rfl

/-- The configurations with given data of the frame. -/
def frameEmb (r : Frame S α F) : (S → α) ↪ (S ⊕ F → α × Bool) where
  toFun k := frameEquiv.symm (r, k)
  inj' _ _ h := (Prod.mk.inj (frameEquiv.symm.injective h)).2

theorem frameEmb_eq_iff {r r' : Frame S α F} {k k' : S → α} :
    frameEmb r k = frameEmb r' k' ↔ r = r' ∧ k = k' :=
  frameEquiv.symm.injective.eq_iff.trans Prod.mk_inj

theorem frameEmb_frameEquiv (K : S ⊕ F → α × Bool) :
    frameEmb (frameEquiv K).1 (frameEquiv K).2 = K :=
  frameEquiv.symm_apply_apply K

theorem addEdges_eq_frameEmb (o : α) (ε : F → Bool) :
    addEdges (S := S) o ε = frameEmb (fun _ ↦ false, fun f ↦ (o, ε f)) :=
  rfl

/-! ### The operators -/

local notation "𝐁" => configBasisL2 S α

local notation "𝐂" => configBasisL2 (S ⊕ F) (α × Bool)

/-- `|k⟩ ↦ |r, k⟩` on the finitely supported functions. -/
def frameEnd (r : Frame S α F) : ((S → α) →₀ ℂ) →ₗ[ℂ] ((S ⊕ F → α × Bool) →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ (frameEmb r)

theorem frameEnd_basis (r : Frame S α F) (k : S → α) : frameEnd r (𝐁 k) = 𝐂 (frameEmb r k) := by
  rw [configBasisL2_apply, configBasisL2_apply]
  exact Finsupp.mapDomain_single

/-- **The operator `X` of the sites** on the configurations of the sites and the edges. -/
def liftEnd (F : Type*) (X : Module.End ℂ ((S → α) →₀ ℂ)) :
    Module.End ℂ ((S ⊕ F → α × Bool) →₀ ℂ) :=
  (configBasisL2 (S ⊕ F) (α × Bool)).constr ℂ fun K ↦
    frameEnd (frameEquiv K).1 (X (𝐁 (frameEquiv K).2))

variable {X Y X' : Module.End ℂ ((S → α) →₀ ℂ)}

/-- **`X` acts on the states of the sites.** -/
theorem liftEnd_frameEnd (r : Frame S α F) (x : (S → α) →₀ ℂ) :
    liftEnd F X (frameEnd r x) = frameEnd r (X x) := by
  have h1 : liftEnd F X ∘ₗ frameEnd r = frameEnd r ∘ₗ X := (𝐁).ext fun k ↦ by
    rw [LinearMap.comp_apply, frameEnd_basis, liftEnd, Module.Basis.constr_basis]
    have h2 : frameEquiv (frameEmb r k) = (r, k) := frameEquiv.apply_symm_apply _
    rw [h2]
    rfl
  exact LinearMap.congr_fun h1 x

theorem end_ext {T T' : Module.End ℂ ((S ⊕ F → α × Bool) →₀ ℂ)}
    (h : ∀ r k, T (frameEnd r (𝐁 k)) = T' (frameEnd r (𝐁 k))) : T = T' :=
  (𝐂).ext fun K ↦ by
    have h1 := h (frameEquiv K).1 (frameEquiv K).2
    rwa [frameEnd_basis, frameEmb_frameEquiv] at h1

theorem liftEnd_mul : liftEnd F (X * Y) = liftEnd F X * liftEnd F Y :=
  end_ext fun r k ↦ by
    rw [mul_apply_eq_comp, liftEnd_frameEnd, liftEnd_frameEnd, liftEnd_frameEnd, mul_apply_eq_comp]

theorem liftEnd_one : liftEnd F (1 : Module.End ℂ ((S → α) →₀ ℂ)) = 1 :=
  end_ext fun r k ↦ by rw [liftEnd_frameEnd]; rfl

theorem liftEnd_add : liftEnd F (X + Y) = liftEnd F X + liftEnd F Y :=
  end_ext fun r k ↦ by
    rw [LinearMap.add_apply, liftEnd_frameEnd, liftEnd_frameEnd, liftEnd_frameEnd,
      LinearMap.add_apply, map_add]

theorem liftEnd_smul (z : ℂ) : liftEnd F (z • X) = z • liftEnd F X :=
  end_ext fun r k ↦ by
    rw [LinearMap.smul_apply, liftEnd_frameEnd, liftEnd_frameEnd, LinearMap.smul_apply, map_smul]

theorem _root_.Commute.liftEnd (h : Commute X Y) : Commute (liftEnd F X) (liftEnd F Y) := by
  rw [Commute, SemiconjBy, ← liftEnd_mul, ← liftEnd_mul, h.eq]

open Classical in
theorem repr_liftEnd (K J : S ⊕ F → α × Bool) : (𝐂).repr (liftEnd F X (𝐂 K)) J =
    if (frameEquiv J).1 = (frameEquiv K).1 then
      (𝐁).repr (X (𝐁 (frameEquiv K).2)) (frameEquiv J).2 else 0 := by
  rw [liftEnd, Module.Basis.constr_basis, frameEnd]
  change Finsupp.mapDomain _ _ J = _
  split_ifs with h
  · conv_lhs => rw [← frameEmb_frameEquiv J, h]
    exact Finsupp.mapDomain_apply_of_injective (frameEmb _).injective _ _
  · refine Finsupp.mapDomain_of_notMem_range _ _ fun ⟨k, hk⟩ ↦ h ?_
    rw [← hk]
    have h1 := frameEquiv.apply_symm_apply ((frameEquiv K).1, k)
    exact (congrArg Prod.fst h1 :)

theorem isAdjoint_liftEnd (h : IsAdjoint 𝐁 X X') : IsAdjoint 𝐂 (liftEnd F X) (liftEnd F X') := by
  classical
  refine isAdjoint_iff.2 fun K J ↦ ?_
  rw [repr_liftEnd, repr_liftEnd]
  by_cases h1 : (frameEquiv J).1 = (frameEquiv K).1
  · rw [ite_eq_left h1, ite_eq_left h1.symm]
    exact isAdjoint_iff.1 h _ _
  · rw [ite_eq_right h1, ite_eq_right fun h2 ↦ h1 h2.symm, star_zero]

/-! ### The square-summable functions -/

theorem toL2_frameEnd (r : Frame S α F) (x : (S → α) →₀ ℂ) :
    toL2 𝐂 (frameEnd r x) = embedL2 (frameEmb r) (toL2 𝐁 x) := by
  have h1 : (toL2 𝐂) ∘ₗ frameEnd r = (embedL2 (frameEmb r)).toLinearMap ∘ₗ toL2 𝐁 :=
    (𝐁).ext fun k ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, frameEnd_basis, toL2_configBasisL2,
        toL2_configBasisL2, LinearIsometry.coe_toLinearMap, embedL2_ketL2]
  exact LinearMap.congr_fun h1 x

/-- The ranges of embeddings with disjoint images are orthogonal. -/
theorem orthogonalFamily_embedL2 {R A C : Type*} (j : R → A ↪ C)
    (hj : ∀ r r', r ≠ r' → ∀ a a', j r a ≠ j r' a') :
    OrthogonalFamily ℂ (fun _ : R ↦ ℓ²(A, ℂ)) fun r ↦ embedL2 (j r) := by
  intro r r' hr x y
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun c ↦ ?_).trans tsum_zero
  by_cases hc : ∃ a, j r a = c
  · obtain ⟨a, rfl⟩ := hc
    rw [embedL2_apply_of_notMem (j r') y fun a' h ↦ hj r r' hr a a' h.symm, inner_zero_right]
  · rw [embedL2_apply_of_notMem (j r) x (not_exists.1 hc), inner_zero_left]

/-- **The norm is not increased.** -/
theorem isL2Bounded_liftEnd {C : ℝ} (hC : 0 ≤ C) (h : IsL2Bounded 𝐁 X C) :
    IsL2Bounded 𝐂 (liftEnd F X) C := by
  classical
  intro x
  -- the components of `x` for the data of the frame
  let c : Frame S α F → ((S → α) →₀ ℂ) := fun r ↦ Finsupp.comapDomain (frameEmb r) x
    (frameEmb r).injective.injOn
  let R : Finset (Frame S α F) := x.support.image fun K ↦ (frameEquiv K).1
  have hx : x = ∑ r ∈ R, frameEnd r (c r) := by
    refine Finsupp.ext fun K ↦ ?_
    have h1 : ∀ r, frameEnd r (c r) K = if r = (frameEquiv K).1 then x K else 0 := fun r ↦ by
      split_ifs with hr
      · subst hr
        have h2 := Finsupp.mapDomain_apply_of_injective (frameEmb (frameEquiv K).1).injective
          (c (frameEquiv K).1) (frameEquiv K).2
        refine (congrArg _ (frameEmb_frameEquiv K).symm).trans (h2.trans ?_)
        change x (frameEmb (frameEquiv K).1 (frameEquiv K).2) = _
        rw [frameEmb_frameEquiv]
      · refine Finsupp.mapDomain_of_notMem_range _ _ fun ⟨k, hk⟩ ↦ hr ?_
        rw [← hk]
        exact (congrArg Prod.fst (frameEquiv.apply_symm_apply (r, k))).symm
    rw [Finsupp.finsetSum_apply, Finset.sum_congr rfl fun r _ ↦ h1 r, Finset.sum_ite_eq']
    split_ifs with hK
    · rfl
    · by_contra h0
      exact hK (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 h0))
  have hO := orthogonalFamily_embedL2 (frameEmb (S := S) (α := α) (F := F))
    fun r r' hr a a' h ↦ hr (frameEmb_eq_iff.1 h).1
  have h1 : ‖toL2 𝐂 x‖ ^ 2 = ∑ r ∈ R, ‖toL2 𝐁 (c r)‖ ^ 2 := by
    conv_lhs => rw [hx]
    rw [map_sum, Finset.sum_congr rfl fun r _ ↦ toL2_frameEnd r (c r)]
    exact hO.norm_sum (fun r ↦ toL2 𝐁 (c r)) R
  have h2 : ‖toL2 𝐂 (liftEnd F X x)‖ ^ 2 = ∑ r ∈ R, ‖toL2 𝐁 (X (c r))‖ ^ 2 := by
    conv_lhs => rw [hx]
    rw [map_sum, map_sum, Finset.sum_congr rfl fun r _ ↦ by
      rw [liftEnd_frameEnd, toL2_frameEnd r (X (c r))]]
    exact hO.norm_sum (fun r ↦ toL2 𝐁 (X (c r))) R
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [h2, mul_pow, h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h _) 2

/-- **The operator commutes with the embeddings of the configurations of the sites.** -/
theorem extendL2_liftEnd_embedL2 {C : ℝ} (hC : 0 ≤ C) (h : IsL2Bounded 𝐁 X C) (r : Frame S α F)
    (ψ : ConfigL2 S α) : extendL2 𝐂 (liftEnd F X) (embedL2 (frameEmb r) ψ) =
      embedL2 (frameEmb r) (extendL2 𝐁 X ψ) := by
  refine (denseRange_toL2 𝐁).induction_on (p := fun ψ ↦ extendL2 𝐂 (liftEnd F X)
    (embedL2 (frameEmb r) ψ) = embedL2 (frameEmb r) (extendL2 𝐁 X ψ)) ψ
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
  rw [← toL2_frameEnd, extendL2_toL2 (isL2Bounded_liftEnd hC h), extendL2_toL2 h,
    ← toL2_frameEnd, liftEnd_frameEnd]

theorem raisesBy_liftEnd {f : α → ℕ} {N : ℕ} (h : ∀ s, RaisesBy 𝐁 (fun k ↦ f (k s)) N X)
    (y : S ⊕ F) : RaisesBy 𝐂 (fun K ↦ f (K y).1) N (liftEnd F X) := by
  classical
  intro K J hJ
  rw [repr_liftEnd] at hJ
  obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 hJ
  rcases y with s | g
  · exact h s _ _ h2
  · have h3 : J (.inr g) = K (.inr g) := congrFun (congrArg Prod.snd h1) g
    simp only [h3]
    exact Nat.le_add_right _ _

/-! ### Products over the sites -/

section Products

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (B : Module.Basis α ℂ M)

/-- **The basis of the states of a site with a qubit.** -/
def qubitBasis : Module.Basis (α × Bool) ℂ (M ⊗[ℂ] (Bool →₀ ℂ)) :=
  B.tensorProduct Finsupp.basisSingleOne

variable {B}

open Classical in
theorem repr_rTensor (A : Module.End ℂ M) (l l' : α × Bool) :
    (qubitBasis B).repr (A.rTensor (Bool →₀ ℂ) (qubitBasis B l)) l' =
      if l'.2 = l.2 then B.repr (A (B l.1)) l'.1 else 0 := by
  rw [qubitBasis, Module.Basis.tensorProduct_apply, LinearMap.rTensor_tmul]
  have h1 := Module.Basis.tensorProduct_repr_tmul_apply B (Finsupp.basisSingleOne (R := ℂ))
    (A (B l.1)) (Finsupp.basisSingleOne (R := ℂ) l.2) l'.1 l'.2
  refine h1.trans ?_
  rw [Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  by_cases h : l'.2 = l.2
  · rw [ite_eq_left h, ite_eq_left h.symm, one_mul]
  · rw [ite_eq_right h, ite_eq_right fun h2 ↦ h h2.symm, zero_mul]

/-- The factors `A_s ⊗ 1` on the sites, and `1` on the edges. -/
def liftFactors (F : Type*) (A : S → Module.End ℂ M) :
    S ⊕ F → Module.End ℂ (M ⊗[ℂ] (Bool →₀ ℂ)) :=
  Sum.elim (fun s ↦ (A s).rTensor _) fun _ ↦ 1

variable [Fintype S] [Fintype F]

/-- **A product of operators of the sites** is mapped to the product of the `A_s ⊗ 1`. -/
theorem isSiteProduct_liftEnd {A : S → Module.End ℂ M} (h : IsSiteProduct B X A) :
    IsSiteProduct (qubitBasis B) (liftEnd F X) (liftFactors F A) := fun J K ↦ by
  classical
  rw [repr_liftEnd, h, Fintype.prod_sum_type]
  simp only [liftFactors, Sum.elim_inl, Sum.elim_inr, repr_rTensor, one_apply_eq_self,
    Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h1 : (frameEquiv J).1 = (frameEquiv K).1
  · have h2 : ∀ s, (J (.inl s)).2 = (K (.inl s)).2 := fun s ↦ congrFun (congrArg Prod.fst h1) s
    have h3 : ∀ f, K (.inr f) = J (.inr f) := fun f ↦ (congrFun (congrArg Prod.snd h1) f).symm
    rw [ite_eq_left h1, Finset.prod_eq_one fun f _ ↦ ite_eq_left (h3 f), mul_one]
    exact Finset.prod_congr rfl fun s _ ↦ (ite_eq_left (h2 s)).symm
  · rw [ite_eq_right h1]
    by_cases h2 : ∀ s, (J (.inl s)).2 = (K (.inl s)).2
    · obtain ⟨f, hf⟩ : ∃ f, K (.inr f) ≠ J (.inr f) := by
        by_contra! h3
        exact h1 (Prod.ext (funext h2) (funext fun f ↦ (h3 f).symm))
      rw [Finset.prod_eq_zero (i := f) (Finset.mem_univ f) (ite_eq_right hf), mul_zero]
    · obtain ⟨s, hs⟩ := not_forall.1 h2
      rw [Finset.prod_eq_zero (i := s) (Finset.mem_univ s) (ite_eq_right hs), zero_mul]

end Products

/-- The states of a site with a given qubit. -/
def qubitEmb (t : Bool) : α ↪ α × Bool := ⟨fun a ↦ (a, t), fun _ _ h ↦ (Prod.mk.inj h).1⟩

/-- The operator `T ⊗ 1` on the square-summable functions of the states of a site with a qubit. -/
def qubitLift (T : ℓ²(α, ℂ) →L[ℂ] ℓ²(α, ℂ)) : ℓ²(α × Bool, ℂ) →L[ℂ] ℓ²(α × Bool, ℂ) :=
  ∑ t : Bool, (embedL2 (qubitEmb t)).toContinuousLinearMap ∘L T ∘L
    ContinuousLinearMap.adjoint (embedL2 (qubitEmb t)).toContinuousLinearMap

theorem sum_embedL2_adjoint (φ : ℓ²(α × Bool, ℂ)) :
    ∑ t : Bool, embedL2 (qubitEmb t)
      (ContinuousLinearMap.adjoint (embedL2 (qubitEmb t)).toContinuousLinearMap φ) = φ := by
  refine lp.ext (funext fun l ↦ ?_)
  obtain ⟨a, t⟩ := l
  rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single t (fun t' _ ht ↦ ?_) (by simp)]
  · exact (embedL2_apply_map (qubitEmb t) _ a).trans (inner_embedL2_ketL2 (qubitEmb t) a φ)
  · exact embedL2_apply_of_notMem _ _ fun a' h ↦ ht (Prod.mk.inj h).2

theorem orthogonalFamily_qubitEmb :
    OrthogonalFamily ℂ (fun _ : Bool ↦ ℓ²(α, ℂ)) fun t ↦ embedL2 (qubitEmb (α := α) t) :=
  orthogonalFamily_embedL2 _ fun _ _ h _ _ h' ↦ h (Prod.mk.inj h').2

theorem norm_qubitLift_le {T : ℓ²(α, ℂ) →L[ℂ] ℓ²(α, ℂ)} (hT : ‖T‖ ≤ 1) : ‖qubitLift T‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ ?_
  have hO := orthogonalFamily_qubitEmb (α := α)
  set c : Bool → ℓ²(α, ℂ) := fun t ↦
    ContinuousLinearMap.adjoint (embedL2 (qubitEmb t)).toContinuousLinearMap φ with hc
  have h1 : ‖φ‖ ^ 2 = ∑ t, ‖c t‖ ^ 2 := by
    conv_lhs => rw [← sum_embedL2_adjoint φ]
    exact hO.norm_sum c Finset.univ
  have h2 : ‖qubitLift T φ‖ ^ 2 = ∑ t, ‖T (c t)‖ ^ 2 := by
    rw [qubitLift, _root_.sum_apply]
    exact hO.norm_sum (fun t ↦ T (c t)) Finset.univ
  rw [one_mul]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [h1, h2]
  refine Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  exact (T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hT)

theorem qubitLift_one : qubitLift (1 : ℓ²(α, ℂ) →L[ℂ] ℓ²(α, ℂ)) = 1 :=
  ContinuousLinearMap.ext fun φ ↦ by
    rw [qubitLift, _root_.sum_apply]
    exact sum_embedL2_adjoint φ

theorem qubitLift_ketL2 (T : ℓ²(α, ℂ) →L[ℂ] ℓ²(α, ℂ)) (l l' : α × Bool) :
    qubitLift T (ketL2 l) l' = if l'.2 = l.2 then T (ketL2 l.1) l'.1 else 0 := by
  classical
  obtain ⟨a', t'⟩ := l'
  have h1 : ContinuousLinearMap.adjoint (embedL2 (qubitEmb t')).toContinuousLinearMap (ketL2 l) =
      if t' = l.2 then ketL2 l.1 else 0 := by
    refine lp.ext (funext fun a ↦ ?_)
    rw [inner_embedL2_ketL2, ketL2_apply]
    split_ifs with h2 h3 h3
    · have h4 : a = l.1 := congrArg Prod.fst h2
      rw [ketL2_apply, ite_eq_left h4]
    · exact absurd (congrArg Prod.snd h2) h3
    · have h4 : a ≠ l.1 := fun h4 ↦ h2 (Prod.ext h4 h3)
      rw [ketL2_apply, ite_eq_right h4]
    · rfl
  rw [qubitLift, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply,
    Finset.sum_eq_single t' (fun t _ ht ↦ ?_) (by simp)]
  · refine (embedL2_apply_map (qubitEmb t') _ a').trans ?_
    change T (ContinuousLinearMap.adjoint (embedL2 (qubitEmb t')).toContinuousLinearMap
      (ketL2 l)) a' = _
    rw [h1]
    by_cases h2 : t' = l.2
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2, map_zero]
      rfl
  · exact embedL2_apply_of_notMem _ _ fun a h ↦ ht (Prod.mk.inj h).2

section Terms

variable [Fintype S] [Fintype F] {A : Finset S} {N : ℕ} {C : ℝ}

theorem isProductSum_liftEnd (h : IsProductSum A X N) :
    IsProductSum (A.map (Function.Embedding.inl (β := F))) (liftEnd F X) N := by
  classical
  obtain ⟨⟨C, hC, h1⟩, ι, _, z, K, hN, hz, hK, hK', hO⟩ := h
  have h2 := isL2Bounded_liftEnd (F := F) hC h1
  refine ⟨⟨C, hC, h2⟩, ι, inferInstance, z,
    fun a ↦ Sum.elim (fun s ↦ qubitLift (K a s)) fun _ ↦ 1, hN, hz, ?_, ?_, fun J L ↦ ?_⟩
  · rintro a (s | f)
    exacts [norm_qubitLift_le (hK a s), ContinuousLinearMap.norm_id_le]
  · rintro a (s | f) hs
    · change qubitLift (K a s) = 1
      rw [hK' a s fun h ↦ hs (Finset.mem_map_of_mem _ h), qubitLift_one]
    · rfl
  · rw [← toL2_configBasisL2, extendL2_toL2 h2, toL2_apply, repr_liftEnd]
    have h3 := hO (frameEquiv J).2 (frameEquiv L).2
    rw [← toL2_configBasisL2, extendL2_toL2 h1, toL2_apply] at h3
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, qubitLift_ketL2,
      one_apply_eq_self, ketL2_apply]
    split_ifs with h4
    · have h5 : ∀ s, (J (.inl s)).2 = (L (.inl s)).2 := fun s ↦ congrFun (congrArg Prod.fst h4) s
      have h6 : ∀ f, J (.inr f) = L (.inr f) := fun f ↦ congrFun (congrArg Prod.snd h4) f
      rw [h3]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1
      refine Eq.trans ?_ (congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun s _ ↦ (ite_eq_left (h5 s)).symm)
        (Finset.prod_eq_one fun f _ ↦ ite_eq_left (h6 f)).symm)
      exact (mul_one _).symm
    · refine (Finset.sum_eq_zero fun a _ ↦ ?_).symm
      by_cases h5 : ∀ s, (J (.inl s)).2 = (L (.inl s)).2
      · obtain ⟨f, hf⟩ : ∃ f, J (.inr f) ≠ L (.inr f) := by
          by_contra! h6
          exact h4 (Prod.ext (funext h5) (funext h6))
        rw [Finset.prod_eq_zero (s := (Finset.univ : Finset F)) (Finset.mem_univ f)
          (ite_eq_right hf), mul_zero, mul_zero]
      · obtain ⟨s, hs⟩ := not_forall.1 h5
        rw [Finset.prod_eq_zero (s := (Finset.univ : Finset S)) (Finset.mem_univ s)
          (ite_eq_right hs), zero_mul, mul_zero]

/-- **A term made of operators on single sites** remains one. -/
theorem isSiteTerm_liftEnd {f : α → ℕ} (h : IsSiteTerm f A X X' C N) :
    IsSiteTerm (fun l : α × Bool ↦ f l.1) (A.map (Function.Embedding.inl (β := F)))
      (liftEnd F X) (liftEnd F X') C N where
  isAdjoint := isAdjoint_liftEnd h.isAdjoint
  nonneg := h.nonneg
  isL2Bounded := isL2Bounded_liftEnd h.nonneg h.isL2Bounded
  products := isProductSum_liftEnd h.products
  products_adjoint := isProductSum_liftEnd h.products_adjoint
  raisesBy := raisesBy_liftEnd h.raisesBy
  raisesBy_adjoint := raisesBy_liftEnd h.raisesBy_adjoint

end Terms

end PositionParity

end LGT

end
