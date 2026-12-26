/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.TensorNetwork.SiteExpectations

/-!
# Transfer operators of a tensor network on an arbitrary graph

A tensor network of operators consists of an operator `a x` at every vertex `x`, acting on the
sites that sit at `x`, and an operator `q e` on every bond `e`, acting on the sites `legs e`; a bond
may join any number of vertices. Its contraction is `τ(∏_x a_x ∏_e q_e)` for a functional `τ`
invariant under the averages over the sites, such as a trace.

Let `S` be a set of vertices. The bonds *inside* `S` are those all of whose legs sit in `S`, and the
*boundary* of `S` consists of the sites at vertices of `S` that are legs of other bonds. The
*environment* of `S` is the average of `∏_{x ∈ S} a_x ∏_{e inside S} q_e` over all sites that are
not in the boundary. For `S ⊆ S'` the **transfer operator** from `S` to `S'` is the linear map

`X ↦ ε_{∂S'}(X ∏_{x ∈ S' ∖ S} a_x ∏_{e inside S', not inside S} q_e)`.

This file proves that it carries the environment of `S` to that of `S'`
(`ManyBody.TensorNetwork.transfer_environment`), that transfer operators compose
(`ManyBody.TensorNetwork.transfer_transfer`), and hence that the contraction is the product of the
transfer operators along any increasing sequence of sets of vertices
(`ManyBody.TensorNetwork.apply_sweep`). For the rows of a square lattice this is the row-to-row
transfer matrix. Nothing is assumed about the graph or the sequence: the sets may grow by one vertex
at a time, and on a torus the boundary of a set of rows consists of its two edges.

The operators of different vertices commute, those of different bonds commute, and `a x` commutes
with `q e` if no leg of `e` sits at `x`; the operators need not commute otherwise. This is the
situation of fermionic networks built from even operators.

Classical labels on the bonds, over which the contraction is summed, are sites of
`ManyBody.SiteExpectations.withLabels`; matrix product operators inserted in the network are of
this form.

This file mentions no gauge theory; it belongs in QICLean.

Source for the row-to-row case: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`,
`transfer`, `contract-transfer` and `corr` (lines 1227–1250).

## Main definitions

* `ManyBody.TensorNetwork` — a network of operators.
* `ManyBody.TensorNetwork.boundary`, `ManyBody.TensorNetwork.environment`,
  `ManyBody.TensorNetwork.transfer`, `ManyBody.TensorNetwork.sweep`.
-/

noncomputable section

namespace ManyBody

/-- **A tensor network of operators**: an operator at every vertex and on every bond, on the sites
of the vertex and on the legs of the bond, commuting where they have no site in common. -/
structure TensorNetwork {𝕜 J 𝒜 : Type*} [CommSemiring 𝕜] [Semiring 𝒜] [Algebra 𝕜 𝒜]
    (ε : SiteExpectations 𝕜 J 𝒜) (V L : Type*) where
  /-- The vertex at which a site sits. -/
  vertexOf : J → V
  /-- The sites on which the operator of a bond acts. -/
  legs : L → Set J
  /-- The operator of a vertex. -/
  a : V → 𝒜
  /-- The operator of a bond. -/
  q : L → 𝒜
  /-- The operator of a vertex acts on the sites of the vertex. -/
  a_mem : ∀ x, a x ∈ ε.supported (vertexOf ⁻¹' {x})
  /-- The operator of a bond acts on the legs of the bond. -/
  q_mem : ∀ e, q e ∈ ε.supported (legs e)
  /-- The operators of the vertices commute. -/
  commute_a : ∀ x y, Commute (a x) (a y)
  /-- The operators of the bonds commute. -/
  commute_q : ∀ e e', Commute (q e) (q e')
  /-- The operator of a vertex commutes with that of a bond with no leg at the vertex. -/
  commute_a_q : ∀ x e, Disjoint (legs e) (vertexOf ⁻¹' {x}) → Commute (a x) (q e)

namespace TensorNetwork

variable {𝕜 J 𝒜 V L : Type*} [CommSemiring 𝕜] [Semiring 𝒜] [Algebra 𝕜 𝒜]
  {ε : SiteExpectations 𝕜 J 𝒜} (N : TensorNetwork ε V L)

/-- The product of the operators of a set of vertices, in any order. -/
def vertexProd (S : Finset V) : 𝒜 :=
  S.noncommProd N.a fun x _ y _ _ ↦ N.commute_a x y

/-- The product of the operators of a set of bonds, in any order. -/
def bondProd (T : Finset L) : 𝒜 :=
  T.noncommProd N.q fun e _ e' _ _ ↦ N.commute_q e e'

theorem vertexProd_mem (S : Finset V) : N.vertexProd S ∈ ε.supported (N.vertexOf ⁻¹' S) :=
  Submonoid.noncommProd_mem (ε.supported _).toSubmonoid _ _ _ fun x hx ↦
    SiteExpectations.supported_mono (Set.preimage_mono (by simpa using hx)) (N.a_mem x)

theorem bondProd_mem {T : Finset L} {R : Set J} (h : ∀ e ∈ T, N.legs e ⊆ R) :
    N.bondProd T ∈ ε.supported R :=
  Submonoid.noncommProd_mem (ε.supported _).toSubmonoid _ _ _ fun e he ↦
    SiteExpectations.supported_mono (h e he) (N.q_mem e)

theorem commute_bondProd_vertexProd {T : Finset L} {S : Finset V}
    (h : ∀ e ∈ T, ∀ x ∈ S, Disjoint (N.legs e) (N.vertexOf ⁻¹' {x})) :
    Commute (N.bondProd T) (N.vertexProd S) :=
  Finset.noncommProd_commute _ _ _ _ fun x hx ↦ (Finset.noncommProd_commute _ _ _ _ fun e he ↦
    N.commute_a_q x e (h e he x hx)).symm

theorem vertexProd_union [DecidableEq V] {S S' : Finset V} (h : Disjoint S S') :
    N.vertexProd (S ∪ S') = N.vertexProd S * N.vertexProd S' :=
  Finset.noncommProd_union_of_disjoint h N.a fun x _ y _ _ ↦ N.commute_a x y

theorem bondProd_union [DecidableEq L] {T T' : Finset L} (h : Disjoint T T') :
    N.bondProd (T ∪ T') = N.bondProd T * N.bondProd T' :=
  Finset.noncommProd_union_of_disjoint h N.q fun x _ y _ _ ↦ N.commute_q x y

variable [Fintype L]

open Classical in
/-- **The bonds inside a set of vertices**: those all of whose legs sit in the set. -/
def bondsInside (S : Finset V) : Finset L :=
  Finset.univ.filter fun e ↦ N.legs e ⊆ N.vertexOf ⁻¹' S

theorem mem_bondsInside {S : Finset V} {e : L} :
    e ∈ N.bondsInside S ↔ N.legs e ⊆ N.vertexOf ⁻¹' S := by
  simp [bondsInside]

theorem bondsInside_mono {S S' : Finset V} (h : S ⊆ S') : N.bondsInside S ⊆ N.bondsInside S' :=
  fun _ he ↦ N.mem_bondsInside.mpr ((N.mem_bondsInside.mp he).trans
    (Set.preimage_mono (Finset.coe_subset.mpr h)))

@[simp]
theorem bondsInside_univ [Fintype V] : N.bondsInside Finset.univ = Finset.univ := by
  ext e
  simp [mem_bondsInside]

/-- **The boundary of a set of vertices**: the sites at vertices of the set that are legs of a bond
not inside the set. -/
def boundary (S : Finset V) : Set J :=
  {j | N.vertexOf j ∈ S ∧ ∃ e ∉ N.bondsInside S, j ∈ N.legs e}

@[simp]
theorem boundary_univ [Fintype V] : N.boundary Finset.univ = ∅ := by
  simp [boundary]

@[simp]
theorem boundary_empty : N.boundary ∅ = ∅ := by
  simp [boundary]

variable [Fintype J]

/-- **The environment of a set of vertices**: the product of the operators of its vertices and of
the bonds inside it, averaged over all sites that are not in the boundary. -/
def environment (S : Finset V) : 𝒜 :=
  ε.expectation (N.boundary S) (N.vertexProd S * N.bondProd (N.bondsInside S))

open Classical in
/-- **The transfer operator** from a set `S` of vertices to a set `S'`: multiply by the operators of
the new vertices and of the new bonds and average over the sites outside the boundary of `S'`.
Source, for the rows of a square lattice: arXiv:1607.08115, `transfer`, lines 1229–1233. -/
def transfer (S S' : Finset V) : Module.End 𝕜 𝒜 :=
  ε.expectation (N.boundary S') ∘ₗ LinearMap.mulRight 𝕜
    (N.vertexProd (S' \ S) * N.bondProd (N.bondsInside S' \ N.bondsInside S))

open Classical in
theorem transfer_apply (S S' : Finset V) (X : 𝒜) :
    N.transfer S S' X = ε.expectation (N.boundary S')
      (X * (N.vertexProd (S' \ S) * N.bondProd (N.bondsInside S' \ N.bondsInside S))) :=
  rfl

/-- **The boundary of `S` is all that the transfer operator from `S` sees**: an operator of the
sites in `S` may be averaged over the sites that are not in the boundary. -/
theorem transfer_expectation {S S' : Finset V} (h : S ⊆ S') {X : 𝒜}
    (hX : X ∈ ε.supported (N.vertexOf ⁻¹' S)) :
    N.transfer S S' (ε.expectation (N.boundary S) X) = N.transfer S S' X := by
  classical
  refine SiteExpectations.expectation_expectation_mul
    (M := N.vertexOf ⁻¹' ↑(S' \ S) ∪ {j | ∃ e ∉ N.bondsInside S, j ∈ N.legs e}) hX
    (mul_mem (SiteExpectations.supported_mono Set.subset_union_left (N.vertexProd_mem _))
      (SiteExpectations.supported_mono Set.subset_union_right (N.bondProd_mem fun e he j hj ↦
        ⟨e, (Finset.mem_sdiff.mp he).2, hj⟩))) ?_ ?_
  · rintro j ⟨hj, hj' | hj'⟩
    · exact absurd hj (Finset.mem_sdiff.mp hj').2
    · exact ⟨hj, hj'⟩
  · rintro j ⟨hj, -, e, he, hje⟩
    exact ⟨hj, e, fun h' ↦ he (N.bondsInside_mono h h'), hje⟩

omit [Fintype J] in
open Classical in
/-- The operators of the vertices and bonds added from `S` to `S''` are those added from `S` to `S'`
and those added from `S'` to `S''`. -/
theorem vertexProd_mul_bondProd {S S' S'' : Finset V} (h : S ⊆ S') (h' : S' ⊆ S'') :
    N.vertexProd (S' \ S) * N.bondProd (N.bondsInside S' \ N.bondsInside S) *
        (N.vertexProd (S'' \ S') * N.bondProd (N.bondsInside S'' \ N.bondsInside S')) =
      N.vertexProd (S'' \ S) * N.bondProd (N.bondsInside S'' \ N.bondsInside S) := by
  have hc : Commute (N.bondProd (N.bondsInside S' \ N.bondsInside S))
      (N.vertexProd (S'' \ S')) := by
    refine N.commute_bondProd_vertexProd fun e he x hx ↦ Set.disjoint_left.mpr fun j hj hjx ↦ ?_
    have h1 := N.mem_bondsInside.mp (Finset.mem_sdiff.mp he).1 hj
    exact (Finset.mem_sdiff.mp hx).2 ((show N.vertexOf j = x from hjx) ▸ h1)
  have h1 : S'' \ S = (S' \ S) ∪ (S'' \ S') := by
    rw [Finset.union_comm]
    exact (Finset.sdiff_union_sdiff_cancel h' h).symm
  have h2 : N.bondsInside S'' \ N.bondsInside S =
      (N.bondsInside S' \ N.bondsInside S) ∪ (N.bondsInside S'' \ N.bondsInside S') := by
    rw [Finset.union_comm]
    exact (Finset.sdiff_union_sdiff_cancel (N.bondsInside_mono h') (N.bondsInside_mono h)).symm
  rw [h1, h2, N.vertexProd_union (Finset.disjoint_sdiff.mono_left Finset.sdiff_subset),
    N.bondProd_union (Finset.disjoint_sdiff.mono_left Finset.sdiff_subset)]
  simp only [mul_assoc]
  rw [← mul_assoc (N.bondProd _) (N.vertexProd _), hc.eq, mul_assoc]

/-- **Transfer operators compose**: on the operators of the boundary of `S`, the transfer from `S`
to `S'` followed by that from `S'` to `S''` is the transfer from `S` to `S''`. -/
theorem transfer_transfer {S S' S'' : Finset V} (h : S ⊆ S') (h' : S' ⊆ S'') {X : 𝒜}
    (hX : X ∈ ε.supported (N.boundary S)) :
    N.transfer S' S'' (N.transfer S S' X) = N.transfer S S'' X := by
  classical
  have hX' : X * (N.vertexProd (S' \ S) * N.bondProd (N.bondsInside S' \ N.bondsInside S)) ∈
      ε.supported (N.vertexOf ⁻¹' S') :=
    mul_mem (SiteExpectations.supported_mono (show N.boundary S ⊆ N.vertexOf ⁻¹' S' from
      fun j hj ↦ h hj.1) hX)
      (mul_mem (SiteExpectations.supported_mono
        (Set.preimage_mono (Finset.coe_subset.mpr Finset.sdiff_subset)) (N.vertexProd_mem _))
        (N.bondProd_mem fun e he ↦ N.mem_bondsInside.mp (Finset.mem_sdiff.mp he).1))
  rw [N.transfer_apply S S', N.transfer_expectation h' hX', transfer_apply, transfer_apply,
    mul_assoc, N.vertexProd_mul_bondProd h h']

/-- The environment of `S` is supported on the boundary of `S`. -/
theorem environment_mem (S : Finset V) : N.environment S ∈ ε.supported (N.boundary S) :=
  SiteExpectations.expectation_mem_supported _ _

theorem transfer_mem (S S' : Finset V) (X : 𝒜) :
    N.transfer S S' X ∈ ε.supported (N.boundary S') :=
  SiteExpectations.expectation_mem_supported _ _

/-- **The transfer operator from `S` to `S'` carries the environment of `S` to that of `S'`.**
Source, for the rows of a square lattice: arXiv:1607.08115, `contract-transfer`,
lines 1242–1244. -/
theorem transfer_environment {S S' : Finset V} (h : S ⊆ S') :
    N.transfer S S' (N.environment S) = N.environment S' := by
  classical
  have hX : N.vertexProd S * N.bondProd (N.bondsInside S) ∈ ε.supported (N.vertexOf ⁻¹' S) :=
    mul_mem (N.vertexProd_mem S) (N.bondProd_mem fun e he ↦ N.mem_bondsInside.mp he)
  have hc : Commute (N.bondProd (N.bondsInside S)) (N.vertexProd (S' \ S)) := by
    refine N.commute_bondProd_vertexProd fun e he x hx ↦ Set.disjoint_left.mpr fun j hj hjx ↦ ?_
    exact (Finset.mem_sdiff.mp hx).2
      ((show N.vertexOf j = x from hjx) ▸ N.mem_bondsInside.mp he hj)
  rw [environment, N.transfer_expectation h hX, transfer_apply, environment]
  congr 1
  rw [mul_assoc, ← mul_assoc (N.bondProd _) (N.vertexProd _), hc.eq, mul_assoc, ← mul_assoc,
    ← N.vertexProd_union Finset.disjoint_sdiff, ← N.bondProd_union Finset.disjoint_sdiff,
    Finset.union_sdiff_of_subset h, Finset.union_sdiff_of_subset (N.bondsInside_mono h)]

/-- **The product of the transfer operators** along a sequence of sets of vertices. -/
def sweep (S : ℕ → Finset V) : ℕ → Module.End 𝕜 𝒜
  | 0 => 1
  | n + 1 => N.transfer (S n) (S (n + 1)) * sweep S n

@[simp]
theorem sweep_zero (S : ℕ → Finset V) : N.sweep S 0 = 1 :=
  rfl

theorem sweep_succ (S : ℕ → Finset V) (n : ℕ) :
    N.sweep S (n + 1) = N.transfer (S n) (S (n + 1)) * N.sweep S n :=
  rfl

/-- The transfer operators along an increasing sequence carry the environment of the first set to
that of the last. -/
theorem sweep_environment {S : ℕ → Finset V} (h : Monotone S) (n : ℕ) :
    N.sweep S n (N.environment (S 0)) = N.environment (S n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sweep_succ, mul_apply_eq_comp, ih, N.transfer_environment (h (Nat.le_succ n))]

variable [Fintype V]

/-- **The contraction of a tensor network is the product of the transfer operators** along any
increasing sequence of sets of vertices that ends with all vertices:
`τ(∏_x a_x ∏_e q_e) = τ(𝒯_{n-1} ⋯ 𝒯_0 (environment of S 0))` for a functional invariant under the
averages over the sites. Source, for the rows of a square lattice: arXiv:1607.08115,
`contract-transfer`, lines 1242–1244. -/
theorem apply_sweep {M : Type*} [AddCommMonoid M] [Module 𝕜 M] {τ : 𝒜 →ₗ[𝕜] M}
    (hτ : ∀ i X, τ (ε.single i X) = τ X) {S : ℕ → Finset V} (h : Monotone S) {n : ℕ}
    (hn : S n = Finset.univ) :
    τ (N.sweep S n (N.environment (S 0))) =
      τ (N.vertexProd Finset.univ * N.bondProd Finset.univ) := by
  rw [N.sweep_environment h, hn, environment, SiteExpectations.apply_expectation hτ,
    bondsInside_univ]

end TensorNetwork

end ManyBody

end
