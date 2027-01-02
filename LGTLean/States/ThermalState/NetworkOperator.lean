/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.ManyBody.Sites.Support
import TNLean.Network.DependentBond.DependentDiagonalContraction
import TNLean.Network.DependentBond.DependentNetworkColumn

/-!
# Operators given by a tensor network on a graph

Let `E` be the links of a finite directed graph with vertices `V`, let a finite set `I` of sites be
placed on the vertices by a map `pos : I → V`, and let `X i` be the basis states of the site `i`. An
operator on the system of the sites is given by a *tensor network on the graph with bond dimension
at most `D`* (`TNLean.Network.IsNetworkOperator`) if its matrix elements are the contraction of
tensors at the vertices, one virtual index with at most `D` values for each link; the physical
indices of the tensor at `v` are the rows and columns of the sites at `v`. On a square lattice this
is a projected entangled pair operator, on a chain a matrix product operator. Several links between
two vertices are allowed. The contraction is that of
`TNLean.Network.DependentBondNetwork.network`.

## Main results

* `TNLean.Network.isNetworkOperator_of_vertexModel` — **vertex models are tensor networks**: a sum
  over states of the vertices, of a product of weights of the vertices, restricted by the condition
  that the two ends of every link agree on a label of the link, is a tensor network, and the bond
  dimension is the number of the labels which occur.
* `TNLean.Network.IsNetworkOperator.mul`, `.pow`, `.smul` — products of networks: the bond
  dimensions multiply.
* `TNLean.Network.isNetworkOperator_diagonal_of_forall` — the projection to the configurations which
  obey a condition at every vertex, on the sites at the vertex and on the labels sent to it along
  its incoming links.
* `TNLean.Network.IsNetworkOperator.submatrix` — a change of the basis states of every site.

All statements are elementary, and none of them mentions a gauge theory; the file moves to TNLean.
Networks for operators at positive temperature are due to M. B. Hastings, arXiv:cond-mat/0508554;
products of layers of such networks are used in A. Molnar, N. Schuch, F. Verstraete, J. I. Cirac,
arXiv:1406.2973.
-/

open Finset Matrix TNLean.Network.DependentBondNetwork

noncomputable section

namespace TNLean.Network

variable {V E I : Type*} [Fintype V] [Fintype E] [DecidableEq E]
  (tail head : E → V) (pos : I → V) (X : I → Type*)

/-- The basis states of the sites at the vertex `v`. -/
abbrev SitesAt (v : V) := (i : {i // pos i = v}) → X i

variable {X}

/-- The operator `ρ` on the system of the sites `I` is **given by a tensor network on the graph**
with the links `E`, with bond dimension at most `D`: there are tensors at the vertices, with one
virtual index for every end of a link at the vertex and with the rows and columns of the sites at
the vertex as physical indices, whose contraction along the links is the matrix element
`⟨x|ρ|y⟩`. -/
def IsNetworkOperator (D : ℝ) (ρ : Matrix ((i : I) → X i) ((i : I) → X i) ℂ) : Prop :=
  ∃ (n : E → ℕ) (A : (v : V) → LocalConfig tail head (fun e ↦ Fin (n e)) v →
      SitesAt pos X v × SitesAt pos X v → ℂ),
    (∀ e, (n e : ℝ) ≤ D) ∧ ∀ x y, ρ x y =
      operatorNetworkMatrix tail head (fun e ↦ Fin (n e)) A (fun _ ↦ 1)
        (fun _ i ↦ x i) fun _ i ↦ y i

variable {tail head pos}

/-- The contraction of a network as a sum over one label for each link. -/
theorem operatorNetworkMatrix_one_eq_sum {B : E → Type*} [∀ e, Fintype (B e)]
    [∀ e, DecidableEq (B e)] {Out In : V → Type*}
    (A : (v : V) → LocalConfig tail head B v → Out v × In v → ℂ) (x : ∀ v, Out v) (y : ∀ v, In v) :
    operatorNetworkMatrix tail head B A (fun _ ↦ 1) x y =
      ∑ η : (e : E) → B e, ∏ v, A v (fun p ↦ η p.val.1) (x v, y v) :=
  sum_identityWeight_mul B fun β ↦ ∏ v, A v (endpointSiteEquiv tail head B β v) (x v, y v)

/-- A sum over one label for each link of a product over the vertices is a tensor network. The
labels may be taken from arbitrary finite types. -/
theorem isNetworkOperator_of_sum {B : E → Type*} [∀ e, Fintype (B e)] {D : ℝ}
    (hD : ∀ e, (Fintype.card (B e) : ℝ) ≤ D)
    (A : (v : V) → LocalConfig tail head B v → SitesAt pos X v × SitesAt pos X v → ℂ)
    {ρ : Matrix ((i : I) → X i) ((i : I) → X i) ℂ}
    (h : ∀ x y, ρ x y = ∑ η : (e : E) → B e,
      ∏ v, A v (fun p ↦ η p.val.1) (fun i ↦ x i, fun i ↦ y i)) :
    IsNetworkOperator tail head pos D ρ := by
  classical
  let f (e : E) : B e ≃ Fin (Fintype.card (B e)) := Fintype.equivFin _
  refine ⟨fun e ↦ Fintype.card (B e), fun v η p ↦ A v (fun q ↦ (f q.val.1).symm (η q)) p, hD,
    fun x y ↦ ?_⟩
  rw [h, operatorNetworkMatrix_one_eq_sum, ← (Equiv.piCongrRight f).sum_comp]
  simp

theorem IsNetworkOperator.exists_sum {D : ℝ} {ρ : Matrix ((i : I) → X i) ((i : I) → X i) ℂ}
    (h : IsNetworkOperator tail head pos D ρ) :
    ∃ (n : E → ℕ) (A : (v : V) → LocalConfig tail head (fun e ↦ Fin (n e)) v →
        SitesAt pos X v × SitesAt pos X v → ℂ),
      (∀ e, (n e : ℝ) ≤ D) ∧ ∀ x y, ρ x y = ∑ η : (e : E) → Fin (n e),
        ∏ v, A v (fun p ↦ η p.val.1) (fun i ↦ x i, fun i ↦ y i) := by
  obtain ⟨n, A, hD, h⟩ := h
  exact ⟨n, A, hD, fun x y ↦ by rw [h, operatorNetworkMatrix_one_eq_sum]⟩

theorem IsNetworkOperator.mono {D D' : ℝ} {ρ : Matrix ((i : I) → X i) ((i : I) → X i) ℂ}
    (h : IsNetworkOperator tail head pos D ρ) (hD : D ≤ D') :
    IsNetworkOperator tail head pos D' ρ :=
  let ⟨n, A, h1, h2⟩ := h
  ⟨n, A, fun e ↦ (h1 e).trans hD, h2⟩

/-! ### Vertex models -/

/-- **Vertex models are tensor networks.** Every vertex `v` has a finite set `S v` of states, of
which its first end reads a label `s e` and its second end a label `t e` on every link `e`. The sum
over the states of the vertices for which the two labels of every link agree, of the product of
weights `w v` of the vertices, is a tensor network. The bond dimension of a link is the number of
the labels `𝓑 e` which occur in configurations with nonzero weights. -/
theorem isNetworkOperator_of_vertexModel [DecidableEq V] {S : V → Type*} [∀ v, Fintype (S v)]
    {B : E → Type*} [∀ e, DecidableEq (B e)] (s : (e : E) → S (tail e) → B e)
    (t : (e : E) → S (head e) → B e)
    (w : (v : V) → S v → SitesAt pos X v × SitesAt pos X v → ℂ) (𝓑 : (e : E) → Finset (B e))
    (h𝓑 : ∀ e σ p, w (tail e) σ p ≠ 0 → s e σ ∈ 𝓑 e) {D : ℝ} (hD : ∀ e, ((𝓑 e).card : ℝ) ≤ D)
    {ρ : Matrix ((i : I) → X i) ((i : I) → X i) ℂ}
    (h : ∀ x y, ρ x y = ∑ σ : (v : V) → S v, if ∀ e, s e (σ (tail e)) = t e (σ (head e)) then
      ∏ v, w v (σ v) (fun i ↦ x i, fun i ↦ y i) else 0) :
    IsNetworkOperator tail head pos D ρ := by
  classical
  -- the condition that the state `σ` of the vertex `v` has the labels `η` on the ends at `v`
  let c (v : V) (η : LocalConfig tail head (fun e ↦ 𝓑 e) v) (σ : S v) : Prop :=
    (∀ (e : E) (he : tail e = v), (η ⟨(e, false), he⟩ : B e) = s e (he ▸ σ)) ∧
      ∀ (e : E) (he : head e = v), (η ⟨(e, true), he⟩ : B e) = t e (he ▸ σ)
  refine isNetworkOperator_of_sum (B := fun e ↦ 𝓑 e) (fun e ↦ by simpa using hD e)
    (fun v η p ↦ ∑ σ, if c v η σ then w v σ p else 0) fun x y ↦ ?_
  simp only [Fintype.prod_sum]
  rw [Finset.sum_comm, h]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have h1 (η : (e : E) → 𝓑 e) : (∏ v, if c v (fun p ↦ η p.val.1) (σ v) then
      w v (σ v) (fun i ↦ x i, fun i ↦ y i) else 0) =
      if (∀ e, (η e : B e) = s e (σ (tail e))) ∧ ∀ e, (η e : B e) = t e (σ (head e)) then
        ∏ v, w v (σ v) (fun i ↦ x i, fun i ↦ y i) else 0 := by
    have h2 : (∀ v, c v (fun p ↦ η p.val.1) (σ v)) ↔
        (∀ e, (η e : B e) = s e (σ (tail e))) ∧ ∀ e, (η e : B e) = t e (σ (head e)) := by
      refine ⟨fun h2 ↦ ⟨fun e ↦ (h2 _).1 e rfl, fun e ↦ (h2 _).2 e rfl⟩, fun h2 v ↦ ⟨?_, ?_⟩⟩
      · rintro e rfl
        exact h2.1 e
      · rintro e rfl
        exact h2.2 e
    split_ifs with h3
    · exact Finset.prod_congr rfl fun v _ ↦ ite_eq_left (h2.2 h3 v)
    · obtain ⟨v, hv⟩ := not_forall.1 fun h4 ↦ h3 (h2.1 h4)
      exact Finset.prod_eq_zero (mem_univ v) (ite_eq_right hv)
  simp only [h1]
  split_ifs with h2
  · by_cases h3 : ∏ v, w v (σ v) (fun i ↦ x i, fun i ↦ y i) = 0
    · simp [h3]
    · have h4 (e : E) : s e (σ (tail e)) ∈ 𝓑 e :=
        h𝓑 e _ _ (Finset.prod_ne_zero_iff.1 h3 _ (mem_univ _))
      rw [Finset.sum_eq_single (fun e ↦ ⟨_, h4 e⟩)]
      · exact (ite_eq_left ⟨fun _ ↦ rfl, h2⟩).symm
      · exact fun η _ hη ↦ ite_eq_right fun h5 ↦ hη (funext fun e ↦ Subtype.ext (h5.1 e))
      · exact fun h5 ↦ absurd (mem_univ _) h5
  · exact (Finset.sum_eq_zero fun η _ ↦ ite_eq_right fun h3 ↦
      h2 fun e ↦ (h3.1 e).symm.trans (h3.2 e)).symm

/-! ### Products -/

/-- The configurations of the sites are the families of configurations at the vertices. -/
def sitesAtEquiv (pos : I → V) (X : I → Type*) : ((i : I) → X i) ≃ ((v : V) → SitesAt pos X v) where
  toFun x _ i := x i
  invFun z i := z (pos i) ⟨i, rfl⟩
  left_inv _ := rfl
  right_inv z := by
    funext v ⟨i, hi⟩
    subst hi
    rfl

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)]

/-- **The product of two networks** on the same graph is a network, and the bond dimensions
multiply. -/
theorem IsNetworkOperator.mul {D D' : ℝ} {ρ ρ' : Matrix ((i : I) → X i) ((i : I) → X i) ℂ}
    (h : IsNetworkOperator tail head pos D ρ) (h' : IsNetworkOperator tail head pos D' ρ') :
    IsNetworkOperator tail head pos (D * D') (ρ * ρ') := by
  classical
  obtain ⟨n, A, hn, h⟩ := h.exists_sum
  obtain ⟨n', A', hn', h'⟩ := h'.exists_sum
  refine isNetworkOperator_of_sum (B := fun e ↦ Fin (n e) × Fin (n' e))
    (fun e ↦ ?_) (fun v η p ↦ ∑ z : SitesAt pos X v,
      A v (fun q ↦ (η q).1) (p.1, z) * A' v (fun q ↦ (η q).2) (z, p.2)) fun x y ↦ ?_
  · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact mul_le_mul (hn e) (hn' e) (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (hn e))
  · let E₁ : ((e : E) → Fin (n e) × Fin (n' e)) ≃ ((e : E) → Fin (n e)) × ((e : E) → Fin (n' e)) :=
      { toFun := fun η ↦ (fun e ↦ (η e).1, fun e ↦ (η e).2)
        invFun := fun p e ↦ (p.1 e, p.2 e)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    simp only [Fintype.prod_sum]
    rw [Matrix.mul_apply, Finset.sum_comm, ← (sitesAtEquiv pos X).sum_comp]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [h, h', Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← E₁.sum_comp]
    exact Finset.sum_congr rfl fun η _ ↦ by rw [← Finset.prod_mul_distrib]; rfl

omit [DecidableEq I] [∀ i, Fintype (X i)] in
/-- The identity is a network of bond dimension one. -/
theorem isNetworkOperator_one [∀ i, DecidableEq (X i)] :
    IsNetworkOperator tail head pos 1 (1 : Matrix ((i : I) → X i) ((i : I) → X i) ℂ) := by
  classical
  refine isNetworkOperator_of_sum (B := fun _ ↦ Unit) (by simp)
    (fun v _ p ↦ if p.1 = p.2 then 1 else 0) fun x y ↦ ?_
  rw [Fintype.sum_unique, Fintype.prod_boole, Matrix.one_apply]
  congr 1
  exact propext (((sitesAtEquiv pos X).apply_eq_iff_eq (x := x) (y := y)).symm.trans funext_iff)

/-- **A power of a network** is a network. -/
theorem IsNetworkOperator.pow [∀ i, DecidableEq (X i)] {D : ℝ}
    {ρ : Matrix ((i : I) → X i) ((i : I) → X i) ℂ} (h : IsNetworkOperator tail head pos D ρ)
    (m : ℕ) : IsNetworkOperator tail head pos (D ^ m) (ρ ^ m) := by
  induction m with
  | zero => simpa using isNetworkOperator_one
  | succ m ih => simpa only [pow_succ] using ih.mul h

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)] in
/-- A multiple of a network is a network: the factor is absorbed into one tensor. -/
theorem IsNetworkOperator.smul [Nonempty V] {D : ℝ}
    {ρ : Matrix ((i : I) → X i) ((i : I) → X i) ℂ} (h : IsNetworkOperator tail head pos D ρ)
    (c : ℂ) : IsNetworkOperator tail head pos D (c • ρ) := by
  classical
  obtain ⟨n, A, hn, h⟩ := h.exists_sum
  let v₀ : V := Classical.arbitrary V
  refine isNetworkOperator_of_sum (B := fun e ↦ Fin (n e)) (by simpa using hn)
    (fun v η p ↦ (if v = v₀ then c else 1) * A v η p) fun x y ↦ ?_
  simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', mem_univ, ite_true]
  rw [← Finset.mul_sum, ← h]
  rfl

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (X i)] in
/-- **A change of the basis states of every site**, by maps from one set of basis states to
another, takes networks to networks. -/
theorem IsNetworkOperator.submatrix {D : ℝ} {ρ : Matrix ((i : I) → X i) ((i : I) → X i) ℂ}
    (h : IsNetworkOperator tail head pos D ρ) {Y : I → Type*} (f : (i : I) → Y i → X i) :
    IsNetworkOperator tail head pos D (ρ.submatrix (fun y i ↦ f i (y i)) fun y i ↦ f i (y i)) := by
  obtain ⟨n, A, hn, h⟩ := h.exists_sum
  exact isNetworkOperator_of_sum (B := fun e ↦ Fin (n e)) (by simpa using hn)
    (fun v η p ↦ A v η (fun i ↦ f i (p.1 i), fun i ↦ f i (p.2 i))) fun x y ↦ h _ _

/-! ### Local constraints -/

omit [DecidableEq I] [∀ i, Fintype (X i)] in
/-- **The projection to the solutions of a local constraint is a network.** Let the sites at the
first end of every link `e` determine a label `f e` of the link, and let the condition `c v` at the
vertex `v` involve the sites at `v` and the labels of the links which end at `v`. The projection to
the configurations which obey the conditions at all vertices is a network with the number of the
labels as its bond dimension. In a lattice gauge theory the condition is Gauss' law, and the label
is the electric flux of the link. -/
theorem isNetworkOperator_diagonal_of_forall [∀ i, DecidableEq (X i)] {F : Type*} [Fintype F]
    (f : (e : E) → SitesAt pos X (tail e) → F)
    (c : (v : V) → SitesAt pos X v → ({e // head e = v} → F) → Prop) (Q : ((i : I) → X i) → Prop)
    [DecidablePred Q] (hQ : ∀ x, Q x ↔ ∀ v, c v (fun i ↦ x i) fun e ↦ f e.val fun i ↦ x i) :
    IsNetworkOperator tail head pos (Fintype.card F)
      (diagonal fun x ↦ if Q x then (1 : ℂ) else 0) := by
  classical
  refine isNetworkOperator_of_sum (B := fun _ ↦ F) (fun _ ↦ le_rfl) (fun v η p ↦
    if p.1 = p.2 ∧ (∀ (e : E) (he : tail e = v), η ⟨(e, false), he⟩ = f e fun i ↦ p.1 ⟨i.val,
      i.property.trans he⟩) ∧ c v p.1 (fun e ↦ η ⟨(e.val, true), e.property⟩)
        then 1 else 0) fun x y ↦ ?_
  simp only [Fintype.prod_boole]
  have h1 (η : E → F) : (∀ v, (fun i ↦ x i : SitesAt pos X v) = (fun i ↦ y i : SitesAt pos X v) ∧
      (∀ (e : E) (_ : tail e = v), η e = f e fun i ↦ x i) ∧
        c v (fun i ↦ x i) fun e ↦ η e.val) ↔ (x = y ∧ Q x) ∧ η = fun e ↦ f e fun i ↦ x i := by
    constructor
    · intro h
      have h2 : η = fun e ↦ f e fun i ↦ x i := funext fun e ↦ (h _).2.1 e rfl
      refine ⟨⟨funext fun i ↦ congrFun (h (pos i)).1 ⟨i, rfl⟩, (hQ x).2 fun v ↦ ?_⟩, h2⟩
      have h3 := (h v).2.2
      rwa [h2] at h3
    · rintro ⟨⟨rfl, h2⟩, rfl⟩ v
      exact ⟨rfl, fun _ _ ↦ rfl, (hQ x).1 h2 v⟩
  calc (diagonal fun x ↦ if Q x then (1 : ℂ) else 0) x y = if x = y ∧ Q x then 1 else 0 := by
        rw [diagonal_apply, ite_and]
    _ = ∑ η : E → F, if (x = y ∧ Q x) ∧ η = fun e ↦ f e fun i ↦ x i then (1 : ℂ) else 0 := by
        simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq', mem_univ, ite_true,
          Finset.sum_const_zero]
    _ = _ := Finset.sum_congr rfl fun η _ ↦ by
        rw [if_congr (h1 η).symm rfl rfl]

end TNLean.Network
