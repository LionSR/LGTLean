/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BlockSchurTest
import LGTLean.Net.CompactResolvent
import LGTLean.Net.SchriefferWolff.UnboundedOperator

/-!
# The self-adjoint operator `Σ_j f_j P_j` of a resolution of the identity

Let `P_j`, `j ∈ κ`, be a resolution of the identity on a Hilbert space
(`ManyBody.IsProjectionFamily`) and `f : κ → ℝ` any function. The operator `Σ_j f_j P_j` has the
graph `{(x, y) | P_j y = f_j P_j x for all j}` (`ManyBody.IsProjectionFamily.diagonal`). It is
self-adjoint (`ManyBody.IsProjectionFamily.isSelfAdjoint_diagonal`), it commutes with every bounded
operator that commutes with the projections, and on a vector with finitely many nonzero components
it is the finite sum. A self-adjoint operator whose graph is contained in that of `Σ_j f_j P_j` is
equal to it, and the closure of the restriction to a dense subspace of the domain that the
projections preserve is `Σ_j f_j P_j` (`ManyBody.IsProjectionFamily.closure_eq_diagonal`).

If `P^e_j` are finitely many resolutions of the identity that commute with one another, the products
`∏_e P^e_{j e}` form a resolution of the identity indexed by the functions `j`
(`ManyBody.IsProjectionFamily.pi`), and `Σ_e Σ_J f^e_J P^e_J` is the operator of the function
`Σ_e f^e_{j e}` of `j`.

For the projections onto the lines of a Hilbert basis, the operator is the multiplication of the
coordinates by `f`, as in `ManyBody.diagonalOperator`.

This file mentions no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.IsProjectionFamily.diagonal` — the operator `Σ_j f_j P_j`.
* `ManyBody.IsProjectionFamily.jointProj` — the products `∏_e P^e_{j e}`.
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {κ : Type*}

namespace IsProjectionFamily

section Diagonal

variable {P : κ → E →L[ℂ] E} (hP : IsProjectionFamily P) (f : κ → ℝ)

include hP in
/-- Two vectors with the same components are equal. -/
theorem ext_apply {x y : E} (h : ∀ j, P j x = P j y) : x = y :=
  sub_eq_zero.1 (hP.eq_zero fun j ↦ by rw [map_sub, h, sub_self])

/-- **The operator `Σ_j f_j P_j`** of a resolution of the identity, with its maximal domain. The
argument `hP` is not used in the graph; it makes the graph that of an operator. -/
def diagonal (_ : IsProjectionFamily P) : E →ₗ.[ℂ] E :=
  Submodule.toLinearPMap
    { carrier := {z | ∀ j, P j z.2 = (f j : ℂ) • P j z.1}
      zero_mem' := fun j ↦ by simp
      add_mem' := fun {z w} hz hw j ↦ by
        change P j (z.2 + w.2) = (f j : ℂ) • P j (z.1 + w.1)
        rw [map_add, map_add, hz, hw, smul_add]
      smul_mem' := fun a z hz j ↦ by
        change P j (a • z.2) = (f j : ℂ) • P j (a • z.1)
        rw [map_smul, map_smul, hz, smul_comm] }

variable {f}

theorem mem_graph_diagonal {x y : E} :
    (x, y) ∈ (hP.diagonal f).graph ↔ ∀ j, P j y = (f j : ℂ) • P j x := by
  rw [diagonal, Submodule.toLinearPMap_graph_eq]
  · rfl
  · rintro ⟨x, y⟩ h (rfl : x = 0)
    exact hP.eq_zero fun j ↦ (h j).trans (by rw [map_zero, smul_zero])

/-- On the range of `P_j` the operator is the number `f_j`. -/
theorem apply_mem_graph_diagonal (j : κ) (x : E) :
    (P j x, (f j : ℂ) • P j x) ∈ (hP.diagonal f).graph :=
  hP.mem_graph_diagonal.2 fun k ↦ by
    rcases eq_or_ne k j with rfl | h
    · rw [map_smul]
    · rw [map_smul, hP.apply_apply_of_ne h, smul_zero, smul_zero]

/-- **On a vector with finitely many nonzero components the operator is the finite sum.** -/
theorem sum_mem_graph_diagonal {x : E} {s : Finset κ} (hs : ∀ j, j ∉ s → P j x = 0) :
    (x, ∑ j ∈ s, (f j : ℂ) • P j x) ∈ (hP.diagonal f).graph := by
  have h1 : x = ∑ j ∈ s, P j x := (hP.hasSum x).unique (hasSum_sum_of_ne_finset_zero hs)
  have h2 := Submodule.sum_mem _ fun j (_ : j ∈ s) ↦ hP.apply_mem_graph_diagonal (f := f) j x
  convert h2 using 1
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum, ← h1]
  · rw [Prod.snd_sum]

/-- A linear map that commutes with the projections preserves the domain and commutes with the
operator. -/
theorem map_mem_graph_diagonal {B : E →ₗ[ℂ] E} (hB : ∀ j v, P j (B v) = B (P j v)) {x y : E}
    (h : (x, y) ∈ (hP.diagonal f).graph) : (B x, B y) ∈ (hP.diagonal f).graph := by
  rw [mem_graph_diagonal] at h ⊢
  intro j
  rw [hB, hB, h, map_smul]

variable (f) in
theorem dense_domain_diagonal : Dense ((hP.diagonal f).domain : Set E) := fun x ↦
  mem_closure_of_tendsto (hP.hasSum x) (.of_forall fun _ ↦
    Submodule.sum_mem _ fun j _ ↦
      LinearPMap.mem_domain_of_mem_graph (hP.apply_mem_graph_diagonal (f := f) j x))

variable (f) in
/-- **The operator `Σ_j f_j P_j` is self-adjoint**, for every real function `f`. -/
theorem isSelfAdjoint_diagonal : IsSelfAdjoint (hP.diagonal f) := by
  refine LinearPMap.eq_of_eq_graph (Submodule.ext ?_)
  rintro ⟨x, y⟩
  change _ ∈ ((hP.diagonal f).adjoint).graph ↔ _
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (hP.dense_domain_diagonal f),
    Submodule.mem_adjoint_iff]
  constructor
  · intro h
    rw [mem_graph_diagonal]
    intro j
    refine ext_inner_left ℂ fun u ↦ ?_
    have h1 := h _ _ (hP.apply_mem_graph_diagonal (f := f) j u)
    rw [inner_smul_left, Complex.conj_ofReal, sub_eq_zero, hP.inner_apply, hP.inner_apply] at h1
    rw [inner_smul_right, h1]
  · intro h u w huw
    rw [mem_graph_diagonal] at h huw
    rw [sub_eq_zero]
    have h1 : ∀ a b : E, HasSum (fun j ↦ ⟪P j a, P j b⟫_ℂ) ⟪a, b⟫_ℂ := fun a b ↦ by
      have h2 := (innerSL ℂ a).hasSum (hP.hasSum b)
      simp only [innerSL_apply_apply] at h2
      refine h2.congr_fun fun j ↦ ?_
      rw [hP.inner_apply, hP.apply_apply]
    refine (h1 w x).unique ((h1 u y).congr_fun fun j ↦ ?_)
    rw [h, huw, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- A self-adjoint operator contained in `Σ_j f_j P_j` is equal to it. -/
theorem eq_diagonal_of_graph_le {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)
    (h : A.graph ≤ (hP.diagonal f).graph) : A = hP.diagonal f := by
  refine LinearPMap.eq_of_eq_graph (le_antisymm h fun p hp ↦ ?_)
  rw [hA.mem_graph_iff_inner]
  exact fun x y hxy ↦ (hP.isSelfAdjoint_diagonal f).mem_graph_iff_inner.mp hp x y (h hxy)

theorem isClosed_diagonal : (hP.diagonal f).IsClosed :=
  (hP.isSelfAdjoint_diagonal f).isClosed

/-- **A core of `Σ_j f_j P_j`**: an operator contained in it, with a dense domain that the
projections preserve, has `Σ_j f_j P_j` as its closure. -/
theorem closure_eq_diagonal {A : E →ₗ.[ℂ] E} (h : A.graph ≤ (hP.diagonal f).graph)
    (hd : Dense (A.domain : Set E)) (hs : ∀ j, ∀ x ∈ A.domain, P j x ∈ A.domain) :
    A.closure = hP.diagonal f := by
  have hcl : A.IsClosable := hP.isClosed_diagonal.isClosable.leIsClosable
    (LinearPMap.le_of_le_graph h)
  refine LinearPMap.eq_of_eq_graph ?_
  rw [← hcl.graph_closure_eq_closure_graph]
  refine le_antisymm (Submodule.topologicalClosure_minimal _ h hP.isClosed_diagonal) ?_
  rintro ⟨x, y⟩ hxy
  -- the values of `A` on the ranges of the projections
  have h1 : ∀ j, ∀ x ∈ A.domain, (P j x, (f j : ℂ) • P j x) ∈ A.graph := fun j x hx ↦ by
    obtain ⟨z, hz⟩ := LinearPMap.mem_domain_iff.1 (hs j x hx)
    have h2 := (hP.diagonal f).mem_graph_snd_inj (h hz) (hP.apply_mem_graph_diagonal (f := f) j x)
      rfl
    rwa [← h2]
  have h2 : ∀ j x, (P j x, (f j : ℂ) • P j x) ∈ A.graph.topologicalClosure := fun j x ↦ by
    have h3 : Continuous fun x ↦ (P j x, (f j : ℂ) • P j x) := by fun_prop
    exact map_mem_closure (s := (A.domain : Set E)) (t := (A.graph : Set (E × E)))
      (f := fun x ↦ (P j x, (f j : ℂ) • P j x)) h3 (hd x) fun x hx ↦ h1 j x hx
  have h4 : HasSum (fun j ↦ (P j x, (f j : ℂ) • P j x)) (x, y) := by
    refine (hP.hasSum x).prodMk ?_
    simpa only [← hP.mem_graph_diagonal.1 hxy] using hP.hasSum y
  exact A.graph.isClosed_topologicalClosure.mem_of_tendsto h4
    (.of_forall fun s ↦ Submodule.sum_mem _ fun j _ ↦ h2 j x)

/-- **An algebraic core**: if `T` on a space `M`, embedded densely by `J`, acts as `Σ_j f_j P_j` and
the projections preserve the range of `J`, then the closure of `T` is `Σ_j f_j P_j`. -/
theorem closure_operatorOn_eq_diagonal {M : Type*} [AddCommGroup M] [Module ℂ M] {J : M →ₗ[ℂ] E}
    {T : Module.End ℂ M} (h : ∀ x, (J x, J (T x)) ∈ (hP.diagonal f).graph) (hd : DenseRange J)
    (hs : ∀ j x, P j (J x) ∈ LinearMap.range J) :
    (operatorOn J T).closure = hP.diagonal f := by
  have hg : (operatorOn J T).graph = LinearMap.range (J.prod (J ∘ₗ T)) := by
    refine Submodule.toLinearPMap_graph_eq _ ?_
    rintro _ ⟨x, rfl⟩ hx
    exact (hP.diagonal f).graph_fst_eq_zero_snd (h x) hx
  have hdom : ∀ x, x ∈ (operatorOn J T).domain ↔ x ∈ LinearMap.range J := fun x ↦ by
    rw [LinearPMap.mem_domain_iff, hg]
    exact ⟨fun ⟨_, z, hz⟩ ↦ ⟨z, congrArg Prod.fst hz⟩, fun ⟨z, hz⟩ ↦ ⟨J (T z), z, by
      rw [← hz]; rfl⟩⟩
  refine hP.closure_eq_diagonal ?_ (hd.mono ?_) fun j x hx ↦ (hdom _).2 ?_
  · rw [hg]
    rintro _ ⟨x, rfl⟩
    exact h x
  · rintro _ ⟨x, rfl⟩
    exact (hdom _).2 ⟨x, rfl⟩
  · obtain ⟨z, rfl⟩ := (hdom _).1 hx
    exact hs j z

end Diagonal

/-! ### Commuting resolutions of the identity -/

section Joint

variable {I : Type*} [Fintype I] {P : I → κ → E →L[ℂ] E}

omit [CompleteSpace E] [Fintype I] in
private theorem pairwise_commute (hc : ∀ i i', i ≠ i' → ∀ J J', Commute (P i J) (P i' J'))
    (s : Finset I) (j : I → κ) :
    (s : Set I).Pairwise fun i i' ↦ Commute (P i (j i)) (P i' (j i')) :=
  fun i _ i' _ h ↦ hc i i' h _ _

variable (P) in
/-- **The products `∏_i P^i_{j i}`** of the projections of commuting resolutions of the
identity. -/
def jointProj (hc : ∀ i i', i ≠ i' → ∀ J J', Commute (P i J) (P i' J')) (j : I → κ) : E →L[ℂ] E :=
  Finset.univ.noncommProd (fun i ↦ P i (j i)) (pairwise_commute hc _ j)

variable (hP : ∀ i, IsProjectionFamily (P i))
  (hc : ∀ i i', i ≠ i' → ∀ J J', Commute (P i J) (P i' J'))
include hP

omit [CompleteSpace E] hP in
/-- What commutes with all the projections commutes with their products. -/
theorem commute_jointProj {B : E →L[ℂ] E} (hB : ∀ i J, Commute B (P i J)) (j : I → κ) :
    Commute B (jointProj P hc j) :=
  Finset.noncommProd_commute _ _ _ _ fun i _ ↦ hB i _

omit [CompleteSpace E] hP in
/-- A subspace that all the projections preserve is preserved by their products. -/
theorem jointProj_mem {K : Submodule ℂ E} (hK : ∀ i J, ∀ x ∈ K, P i J x ∈ K) (j : I → κ) :
    ∀ x ∈ K, jointProj P hc j x ∈ K :=
  Finset.noncommProd_induction _ _ _ (fun A : E →L[ℂ] E ↦ ∀ x ∈ K, A x ∈ K)
    (fun _ _ hA hB x hx ↦ hA _ (hB x hx)) (fun _ hx ↦ hx) fun i _ ↦ hK i _

theorem jointProj_mul (j : I → κ) (i : I) : jointProj P hc j * P i (j i) = jointProj P hc j := by
  classical
  rw [jointProj, ← Finset.noncommProd_erase_mul _ (Finset.mem_univ i) (fun i ↦ P i (j i)),
    mul_assoc, ((hP i).isStarProjection _).isIdempotentElem.eq]

theorem mul_jointProj (j : I → κ) (i : I) : P i (j i) * jointProj P hc j = jointProj P hc j := by
  classical
  rw [jointProj, ← Finset.mul_noncommProd_erase _ (Finset.mem_univ i) (fun i ↦ P i (j i)),
    ← mul_assoc, ((hP i).isStarProjection _).isIdempotentElem.eq]

/-- **The products of commuting resolutions of the identity are a resolution of the identity.** -/
theorem pi : IsProjectionFamily (jointProj P hc) where
  isStarProjection j := by
    classical
    have key : ∀ s : Finset I, IsStarProjection (s.noncommProd (fun i ↦ P i (j i))
        (pairwise_commute hc s j)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.noncommProd_empty]
        exact .one _
      | insert a s ha ih =>
        rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
        exact ((hP a).isStarProjection _).mul ih (Finset.noncommProd_commute _ _ _ _ fun i hi ↦
          hc a i (ne_of_mem_of_not_mem hi ha).symm _ _)
    exact key Finset.univ
  mul_eq_zero {j k} h := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [← jointProj_mul hP hc j i, ← mul_jointProj hP hc k i, mul_assoc,
      ← mul_assoc (P i (j i)), (hP i).mul_eq_zero hi, zero_mul, mul_zero]
  eq_zero {x} h := by
    classical
    have key : ∀ s : Finset I, (∀ j, s.noncommProd (fun i ↦ P i (j i))
        (pairwise_commute hc s j) x = 0) → x = 0 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty =>
        intro h
        by_cases hj : Nonempty (I → κ)
        · simpa using h hj.some
        · obtain ⟨⟨i⟩, hκ⟩ : Nonempty I ∧ IsEmpty κ := by simpa using hj
          exact (hP i).eq_zero isEmptyElim
      | insert a s ha ih =>
        refine fun h ↦ ih fun j ↦ (hP a).eq_zero fun J ↦ ?_
        have h1 := h (Function.update j a J)
        rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, mul_apply_eq_comp,
          Function.update_self] at h1
        rw [← h1]
        congr 2
        exact Finset.noncommProd_congr rfl (fun i hi ↦ by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]) _
    exact key Finset.univ h

/-- **The sum of the operators of commuting resolutions of the identity** is contained in the
operator of the joint resolution with the sum of the functions. -/
theorem sum_mem_graph_diagonal_pi {f : I → κ → ℝ} {x : E} {y : I → E}
    (h : ∀ i, (x, y i) ∈ ((hP i).diagonal (f i)).graph) :
    (x, ∑ i, y i) ∈ ((pi hP hc).diagonal fun j ↦ ∑ i, f i (j i)).graph := by
  rw [mem_graph_diagonal]
  intro j
  have h1 : ∀ i, jointProj P hc j (y i) = (f i (j i) : ℂ) • jointProj P hc j x := fun i ↦ by
    have h2 := (mem_graph_diagonal _).1 (h i) (j i)
    rw [← jointProj_mul hP hc j i, mul_apply_eq_comp, h2, map_smul, mul_apply_eq_comp]
  rw [map_sum, Finset.sum_congr rfl fun i _ ↦ h1 i, ← Finset.sum_smul]
  push_cast
  rfl

end Joint

end IsProjectionFamily

end ManyBody

end
