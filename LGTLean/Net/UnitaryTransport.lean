/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.EssentialSelfAdjoint
import LGTLean.Net.Leakage.Monomial
import LGTLean.Net.SquareSummable

/-!
# Unitary equivalence of unbounded operators from relations on finite combinations

Let `J : M → 𝓗` have a dense range and let `Ψ : M → 𝓗` be linear. For an operator `A` on `M` with
the formal adjoint `A⁺`, the relation `A Ψ = Ψ A'` need not make sense, since the vectors `Ψ y` are
not in the range of `J`. Its weak form

`⟨J (A⁺ x), Ψ y⟩ = ⟨J x, Ψ (A' y)⟩` for all `x`, `y` in `M`

(`ManyBody.Intertwines`) involves elements of `M` only, and is compatible with sums and products.
If `T` and `T'` are operators on `M` whose closures are self-adjoint, and a unitary `W` satisfies
the weak form of `T W = W T'`, then `W` maps the closure of `T'` to that of `T`
(`ManyBody.Intertwines.mem_graph_iff`). No estimate of the vectors `W J y` is needed.

The second part extends a unitary of `ℓ²(N)` to `ℓ²(R × N)`, by the identity on the first factor
(`ManyBody.amplify`), together with its weak relations.

This file mentions no gauge theory and belongs in QICLean. The statements are not taken from a
source.

## Main definitions

* `ManyBody.Intertwines` — the weak form of `A Ψ = Ψ A'`.
* `ManyBody.amplify` — the product of the identity and a unitary.
-/

open LGT
open scoped lp InnerProductSpace

noncomputable section

namespace ManyBody

/-! ### The weak form of an intertwining relation -/

section Intertwines

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
  {M : Type*} [AddCommGroup M] [Module ℂ M] {J Ψ : M →ₗ[ℂ] 𝓗}

/-- **The weak form of the relation `A Ψ = Ψ A'`**, for the formal adjoint `A⁺` of `A`:
`⟨J (A⁺ x), Ψ y⟩ = ⟨J x, Ψ (A' y)⟩` for all `x` and `y`. -/
def Intertwines (J Ψ : M →ₗ[ℂ] 𝓗) (Aadj A' : Module.End ℂ M) : Prop :=
  ∀ x y, ⟪J (Aadj x), Ψ y⟫_ℂ = ⟪J x, Ψ (A' y)⟫_ℂ

namespace Intertwines

variable {A B A' B' : Module.End ℂ M}

theorem add (hA : Intertwines J Ψ A A') (hB : Intertwines J Ψ B B') :
    Intertwines J Ψ (A + B) (A' + B') := fun x y ↦ by
  simp only [LinearMap.add_apply, map_add, inner_add_left, inner_add_right, hA x y, hB x y]

theorem smul (hA : Intertwines J Ψ A A') (z : ℂ) : Intertwines J Ψ (star z • A) (z • A') :=
  fun x y ↦ by
    simp only [LinearMap.smul_apply, map_smul, inner_smul_left, inner_smul_right, hA x y]
    rw [Complex.star_def, Complex.conj_conj]

theorem ofReal_smul (hA : Intertwines J Ψ A A') (z : ℝ) :
    Intertwines J Ψ ((z : ℂ) • A) ((z : ℂ) • A') := by
  simpa using hA.smul (z : ℂ)

theorem mul (hA : Intertwines J Ψ A A') (hB : Intertwines J Ψ B B') :
    Intertwines J Ψ (B * A) (A' * B') := fun x y ↦ by
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hB, hA]

theorem sum {ι : Type*} {s : Finset ι} {A A' : ι → Module.End ℂ M}
    (h : ∀ i ∈ s, Intertwines J Ψ (A i) (A' i)) :
    Intertwines J Ψ (∑ i ∈ s, A i) (∑ i ∈ s, A' i) := fun x y ↦ by
  simp only [LinearMap.sum_apply, map_sum, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun i hi ↦ h i hi x y

/-- The relation can be checked on bases. -/
theorem of_basis {κ κ' : Type*} (b : Module.Basis κ ℂ M) (b' : Module.Basis κ' ℂ M)
    (h : ∀ k l, ⟪J (A (b k)), Ψ (b' l)⟫_ℂ = ⟪J (b k), Ψ (A' (b' l))⟫_ℂ) :
    Intertwines J Ψ A A' := fun x y ↦ by
  induction b.mem_span x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    induction b'.mem_span y using Submodule.span_induction with
    | mem y hy => obtain ⟨l, rfl⟩ := hy; exact h k l
    | zero => simp
    | add y z _ _ hy hz => simp only [map_add, inner_add_right, hy, hz]
    | smul a y _ hy => simp only [map_smul, inner_smul_right, hy]
  | zero => simp
  | add x z _ _ hx hz => simp only [map_add, inner_add_left, hx, hz]
  | smul a x _ hx => simp only [map_smul, inner_smul_left, hx]

variable [CompleteSpace 𝓗] {T T' : Module.End ℂ M}

/-- If `T Ψ = Ψ T'` weakly and the closure of `T` is self-adjoint, then the vectors `Ψ y` are in the
domain of the closure. -/
theorem mem_graph (h : Intertwines J Ψ T T') (hJ : DenseRange J)
    (hsym : ∀ x y, ⟪J (T x), J y⟫_ℂ = ⟪J x, J (T y)⟫_ℂ)
    (hT : IsSelfAdjoint (operatorOn J T).closure) (y : M) :
    (Ψ y, Ψ (T' y)) ∈ (operatorOn J T).closure.graph := by
  rw [hT.mem_graph_iff_inner]
  intro p q hpq
  rw [← (isClosable_operatorOn hJ hsym).graph_closure_eq_closure_graph,
    graph_operatorOn_of_symm hJ hsym] at hpq
  refine closure_minimal (s := (LinearMap.range (J.prod (J ∘ₗ T)) : Set (𝓗 × 𝓗)))
    (t := {p | ⟪p.2, Ψ y⟫_ℂ = ⟪p.1, Ψ (T' y)⟫_ℂ}) ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) hpq
  rintro _ ⟨x, rfl⟩
  exact h x y

/-- **Unitary equivalence from the weak relation.** Let `T` and `T'` be symmetric with self-adjoint
closures, and let the unitary `W` satisfy `T W = W T'` in the weak form. Then `W` maps the closure
of `T'` to the closure of `T`. -/
theorem mem_graph_iff {W : 𝓗 ≃ₗᵢ[ℂ] 𝓗}
    (h : Intertwines J (W.toLinearIsometry.toLinearMap ∘ₗ J) T T')
    (hJ : DenseRange J) (hsym : ∀ x y, ⟪J (T x), J y⟫_ℂ = ⟪J x, J (T y)⟫_ℂ)
    (hsym' : ∀ x y, ⟪J (T' x), J y⟫_ℂ = ⟪J x, J (T' y)⟫_ℂ)
    (hT : IsSelfAdjoint (operatorOn J T).closure) (hT' : IsSelfAdjoint (operatorOn J T').closure)
    {p q : 𝓗} :
    (p, q) ∈ (operatorOn J T').closure.graph ↔ (W p, W q) ∈ (operatorOn J T).closure.graph := by
  have h1 : ∀ {p q : 𝓗}, (p, q) ∈ (operatorOn J T').closure.graph →
      (W p, W q) ∈ (operatorOn J T).closure.graph := fun {p q} hpq ↦ by
    rw [← (isClosable_operatorOn hJ hsym').graph_closure_eq_closure_graph,
      graph_operatorOn_of_symm hJ hsym'] at hpq
    refine closure_minimal (s := (LinearMap.range (J.prod (J ∘ₗ T')) : Set (𝓗 × 𝓗)))
      (t := {p | (W p.1, W p.2) ∈ (operatorOn J T).closure.graph}) ?_
      (hT.isClosed.preimage (by fun_prop)) hpq
    rintro _ ⟨x, rfl⟩
    exact h.mem_graph hJ hsym hT x
  refine ⟨h1, fun hpq ↦ hT'.mem_graph_iff_inner.mpr fun x y hxy ↦ ?_⟩
  have h2 := hT.mem_graph_iff_inner.mp hpq _ _ (h1 hxy)
  rwa [W.inner_map_map, W.inner_map_map] at h2

end Intertwines

end Intertwines

/-! ### The product of the identity and a unitary -/

section Amplify

variable {κ R N : Type*} (e : κ ≃ R × N)

theorem summable_norm_sq (x : ℓ²(κ, ℂ)) : Summable fun p ↦ ‖x p‖ ^ 2 := by
  simpa using (memℓp_gen_iff (p := 2) (by simp)).mp (lp.memℓp x)

theorem norm_sq_eq_tsum (x : ℓ²(κ, ℂ)) : ‖x‖ ^ 2 = ∑' p, ‖x p‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := 2) (by simp) x

theorem memℓp_two_of_summable {f : κ → ℂ} (h : Summable fun p ↦ ‖f p‖ ^ 2) : Memℓp f 2 :=
  memℓp_gen (by simpa using h)

/-- The part of a square-summable function on `R × N` with the first variable equal to `r`. -/
def sliceL2 (r : R) : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(N, ℂ) where
  toFun x := ⟨fun n ↦ x (e.symm (r, n)), memℓp_two_of_summable
    ((summable_norm_sq x).comp_injective (e.symm.injective.comp (Prod.mk_right_injective r)))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sliceL2_apply (r : R) (x : ℓ²(κ, ℂ)) (n : N) : sliceL2 e r x n = x (e.symm (r, n)) := rfl

theorem hasSum_norm_sliceL2_sq (x : ℓ²(κ, ℂ)) :
    HasSum (fun r ↦ ‖sliceL2 e r x‖ ^ 2) (‖x‖ ^ 2) := by
  have h1 : Summable fun p : R × N ↦ ‖x (e.symm p)‖ ^ 2 :=
    (summable_norm_sq x).comp_injective e.symm.injective
  have h2 := h1.hasSum.prod_fiberwise fun r ↦ (summable_norm_sq (sliceL2 e r x)).hasSum
  simp only [← norm_sq_eq_tsum] at h2
  rwa [e.symm.tsum_eq fun p ↦ ‖x p‖ ^ 2, ← norm_sq_eq_tsum] at h2

variable (U : ℓ²(N, ℂ) →ₗᵢ[ℂ] ℓ²(N, ℂ))

theorem summable_amplify (x : ℓ²(κ, ℂ)) :
    Summable fun p ↦ ‖U (sliceL2 e (e p).1 x) (e p).2‖ ^ 2 := by
  have h1 : Summable fun p : R × N ↦ ‖U (sliceL2 e p.1 x) p.2‖ ^ 2 := by
    rw [summable_prod_of_nonneg fun p ↦ sq_nonneg _]
    refine ⟨fun r ↦ summable_norm_sq (U (sliceL2 e r x)), ?_⟩
    have h2 : ∀ r, ∑' n, ‖U (sliceL2 e r x) n‖ ^ 2 = ‖sliceL2 e r x‖ ^ 2 := fun r ↦ by
      rw [← norm_sq_eq_tsum, U.norm_map]
    simp only [h2]
    exact (hasSum_norm_sliceL2_sq e x).summable
  exact h1.comp_injective e.injective

/-- The product of the identity and an isometry, as a linear map. -/
def amplifyLinear : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ) where
  toFun x := ⟨fun p ↦ U (sliceL2 e (e p).1 x) (e p).2,
    memℓp_two_of_summable (summable_amplify e U x)⟩
  map_add' x y := lp.ext (funext fun p ↦ by
    change U (sliceL2 e (e p).1 (x + y)) (e p).2 = _
    rw [map_add, map_add, lp.coeFn_add, lp.coeFn_add]
    rfl)
  map_smul' z x := lp.ext (funext fun p ↦ by
    change U (sliceL2 e (e p).1 (z • x)) (e p).2 = _
    rw [map_smul, map_smul, lp.coeFn_smul, lp.coeFn_smul]
    rfl)

theorem sliceL2_amplifyLinear (r : R) (x : ℓ²(κ, ℂ)) :
    sliceL2 e r (amplifyLinear e U x) = U (sliceL2 e r x) :=
  lp.ext (funext fun n ↦ by
    change U (sliceL2 e (e (e.symm (r, n))).1 x) (e (e.symm (r, n))).2 = _
    rw [e.apply_symm_apply])

theorem ext_sliceL2 {x y : ℓ²(κ, ℂ)} (h : ∀ r, sliceL2 e r x = sliceL2 e r y) : x = y :=
  lp.ext (funext fun p ↦ by
    have h1 := congrArg (fun z : ℓ²(N, ℂ) ↦ z (e p).2) (h (e p).1)
    simpa [sliceL2_apply] using h1)

/-- **The product of the identity of `ℓ²(R)` and a unitary of `ℓ²(N)`** on `ℓ²(κ)`, for an
identification of `κ` with `R × N`. -/
def amplify (U : ℓ²(N, ℂ) ≃ₗᵢ[ℂ] ℓ²(N, ℂ)) : ℓ²(κ, ℂ) ≃ₗᵢ[ℂ] ℓ²(κ, ℂ) where
  toLinearEquiv := .ofLinearMap (amplifyLinear e U.toLinearIsometry)
    (amplifyLinear e U.symm.toLinearIsometry)
    (LinearMap.ext fun x ↦ ext_sliceL2 e fun r ↦ by simp [sliceL2_amplifyLinear])
    (LinearMap.ext fun x ↦ ext_sliceL2 e fun r ↦ by simp [sliceL2_amplifyLinear])
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      ((hasSum_norm_sliceL2_sq e _).unique ?_)
    convert hasSum_norm_sliceL2_sq e x using 3 with r
    exact (congrArg norm (sliceL2_amplifyLinear e _ r x)).trans (U.norm_map _)

variable (U : ℓ²(N, ℂ) ≃ₗᵢ[ℂ] ℓ²(N, ℂ))

theorem amplify_apply (x : ℓ²(κ, ℂ)) (p : κ) :
    amplify e U x p = U (sliceL2 e (e p).1 x) (e p).2 := rfl

variable {M L : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup L] [Module ℂ L]
  (b : Module.Basis κ ℂ M) (c : Module.Basis N ℂ L)

theorem inner_toL2_basis (k : κ) (ψ : ℓ²(κ, ℂ)) : ⟪toL2 b (b k), ψ⟫_ℂ = ψ k := by
  classical
  rw [lp.inner_eq_tsum, tsum_eq_single k fun j hj ↦ ?_]
  · simp
  · simp [Finsupp.single_eq_of_ne hj]

open Classical in
theorem sliceL2_toL2_basis (r : R) (q : κ) :
    sliceL2 e r (toL2 b (b q)) = if (e q).1 = r then toL2 c (c (e q).2) else 0 := by
  refine lp.ext (funext fun n ↦ ?_)
  rw [sliceL2_apply, toL2_apply, b.repr_self, Finsupp.single_apply, Equiv.eq_symm_apply]
  by_cases h : (e q).1 = r
  · simp [h, Finsupp.single_apply, Prod.ext_iff]
  · simp [h, Prod.ext_iff]

/-- The vector on the line `{r} × N` given by a vector `x`. -/
def fiberMap (r : R) : L →ₗ[ℂ] M := c.constr ℂ fun n ↦ b (e.symm (r, n))

theorem fiberMap_basis (r : R) (n : N) : fiberMap e b c r (c n) = b (e.symm (r, n)) :=
  c.constr_basis ℂ _ n

open Classical in
theorem sliceL2_fiberMap (r r' : R) (x : L) :
    sliceL2 e r (toL2 b (fiberMap e b c r' x)) = if r' = r then toL2 c x else 0 := by
  induction c.mem_span x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    rw [fiberMap_basis, sliceL2_toL2_basis e b c, e.apply_symm_apply]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]; split_ifs <;> simp
  | smul z x _ hx => simp only [map_smul, hx]; split_ifs <;> simp

open Classical in
theorem inner_fiberMap (r r' : R) (x y : L) :
    ⟪toL2 b (fiberMap e b c r x), amplify e U (toL2 b (fiberMap e b c r' y))⟫_ℂ =
      if r' = r then ⟪toL2 c x, U (toL2 c y)⟫_ℂ else 0 := by
  induction c.mem_span x using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    rw [fiberMap_basis, inner_toL2_basis, amplify_apply, e.apply_symm_apply,
      sliceL2_fiberMap e b c, inner_toL2_basis]
    split_ifs <;> simp
  | zero => simp
  | add x z _ _ hx hz => simp only [map_add, inner_add_left, hx, hz]; split_ifs <;> simp
  | smul z x _ hx => simp only [map_smul, inner_smul_left, hx]; split_ifs <;> simp

variable {U}

/-- **Operators on the second factor**: a weak relation of `U` gives one of `amplify e U`. -/
theorem Intertwines.amplify {A A' : Module.End ℂ L}
    (h : Intertwines (toL2 c) (U.toLinearIsometry.toLinearMap ∘ₗ toL2 c) A A')
    {B B' : Module.End ℂ M} (hB : ∀ r x, B (fiberMap e b c r x) = fiberMap e b c r (A x))
    (hB' : ∀ r x, B' (fiberMap e b c r x) = fiberMap e b c r (A' x)) :
    Intertwines (toL2 b) ((amplify e U).toLinearIsometry.toLinearMap ∘ₗ toL2 b) B B' := by
  classical
  refine .of_basis b b fun k l ↦ ?_
  have h1 : ∀ k, b k = fiberMap e b c (e k).1 (c (e k).2) := fun k ↦ by
    rw [fiberMap_basis, Prod.mk.eta, e.symm_apply_apply]
  rw [h1 k, h1 l, hB, hB']
  refine (inner_fiberMap e U b c _ _ _ _).trans (Eq.trans ?_ (inner_fiberMap e U b c _ _ _ _).symm)
  exact ite_congr rfl (fun _ ↦ h _ _) fun _ ↦ rfl

/-- **Operators on the first factor** commute with `amplify e U`: monomial operators that change
only the first variable, with coefficients that depend only on it. -/
theorem IsAdjointPair.intertwines_amplify {A B : Module.End ℂ M} {a a' : κ → ℂ} {σ σ' : κ → κ}
    (h : IsAdjointPair b A B a a' σ σ') (h1 : ∀ k, (e (σ k)).2 = (e k).2)
    (h1' : ∀ k, (e (σ' k)).2 = (e k).2)
    (h2 : ∀ k l, (e k).1 = (e l).1 → a k = a l ∧ (e (σ k)).1 = (e (σ l)).1)
    (h2' : ∀ k l, (e k).1 = (e l).1 → a' k = a' l ∧ (e (σ' k)).1 = (e (σ' l)).1) :
    Intertwines (toL2 b) ((amplify e U).toLinearIsometry.toLinearMap ∘ₗ toL2 b) B A := by
  classical
  let c : Module.Basis N ℂ (N →₀ ℂ) := Finsupp.basisSingleOne
  have h3 : ∀ k l, ⟪toL2 b (b k), amplify e U (toL2 b (b l))⟫_ℂ =
      if (e l).1 = (e k).1 then U (toL2 c (c (e l).2)) (e k).2 else 0 := fun k l ↦ by
    rw [inner_toL2_basis, amplify_apply, sliceL2_toL2_basis e b c]
    split_ifs <;> simp
  refine .of_basis b b fun k l ↦ ?_
  change ⟪toL2 b (B (b k)), amplify e U (toL2 b (b l))⟫_ℂ =
    ⟪toL2 b (b k), amplify e U (toL2 b (A (b l)))⟫_ℂ
  simp only [h.right, h.left, map_smul, inner_smul_left, inner_smul_right, h3, h1, h1']
  by_cases hk : a' k = 0
  · by_cases hl : a l = 0
    · simp [hk, hl]
    · have h8 : (e (σ l)).1 ≠ (e k).1 := by
        intro h4
        have h5 := (h2' _ _ h4).1
        rw [(h.left_inv l hl).2, hk] at h5
        exact hl (star_eq_zero.mp h5)
      simp [h8, hk]
  · obtain ⟨h4, h5⟩ := h.right_inv k hk
    by_cases h6 : (e l).1 = (e (σ' k)).1
    · have h7 := h2 _ _ h6
      rw [ite_eq_left h6, ite_eq_left (h7.2.trans (by rw [h4])), h7.1, h5]
      rfl
    · by_cases hl : a l = 0
      · simp [h6, hl]
      · rw [ite_eq_right h6, ite_eq_right, mul_zero, mul_zero]
        intro h7
        have h8 := (h2' _ _ h7).2
        rw [(h.left_inv l hl).1] at h8
        exact h6 h8

end Amplify

end ManyBody

end
