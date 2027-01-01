/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CellLadder
import LGTLean.Net.DeterminantState
import LGTLean.Net.SparseGraph
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Cell scars from a pair of orthogonal subspaces

Let `U` and `W` be subspaces of `ℂ^A`, orthogonal for the bilinear form `Σ_a x_a y_a` and of the
same dimension `n`, and suppose that every cell contains the support of a nonzero vector of `U` or
of `W`. The determinant state `Φ(σ) = det (Σ_a s_a(σ) u_i(a) w_j(a))` of bases `u` of `U` and `w` of
`W` is then a cell scar with the eigenvalue `|A| - 2n`. It is not zero if there are `n` points of
`A` that determine the vectors of `U` and those of `W`. By the spin ladder of
`LGTLean/Net/CellLadder.lean` there are then cell scars with all eigenvalues `|A| - 2n - 2k`,
`0 ≤ k ≤ |A| - 2n` (`ManyBody.cellScars_ne_bot_of_orthogonal`).

Such pairs come from cell complexes. For a complex with edges `A` let `U` be the space of the
coboundaries of the vertices, and let `W` contain the boundaries of the faces and consist of cycles;
the cells are the stars of the vertices and the boundaries of the faces. For a connected graph on a
closed orientable surface of genus `g`, with as many faces as vertices, `U` and the space of the
boundaries have the dimension `|V| - 1`, the points are the edges of a common spanning tree of the
graph and of its dual, and the eigenvalue is `|E| - 2 (|V| - 1) = 2g`
(`ManyBody.DualPair.cellScars_ne_bot`). If moreover the graph is sparse, the nonnegative eigenvalues
of cell scars are exactly the even numbers up to `2g` (`ManyBody.DualPair.cellScars_ne_bot_iff`).
The square lattice on a torus has `g = 1`; its state is the one of
`LGTLean/Models/QuantumLink/Triplet.lean`. The surface enters only through the orthogonality of the
two incidence matrices, and the genus only through `|E| - 2 (|V| - 1)`.

The file mentions no gauge theory and is to be moved to QICLean.

## Main definitions

* `ManyBody.DualPair` — a graph and its dual, with orthogonal incidence matrices.

## Main results

* `ManyBody.detState_mem_cellScars`, `ManyBody.detState_ne_zero`,
  `ManyBody.cellScars_ne_bot_of_orthogonal`.
* `ManyBody.DualPair.cellScars_ne_bot`, `ManyBody.DualPair.cellScars_ne_bot_iff`.
-/

open Finset Matrix

noncomputable section

namespace ManyBody

variable {A : Type*} [DecidableEq A] [Fintype A] {ι : Type*} {cell : ι → Finset A}

section Families

variable {I : Type*} [Fintype I] [DecidableEq I] {u v : I → A → ℂ}

/-- A determinant state vanishes on the configurations that are constant on the support of a
combination of the first family. -/
private theorem detState_eq_zero_of_support (h : ∀ i j, ∑ a, u i a * v j a = 0) {c σ : Finset A}
    {w : I → ℂ} (hw : w ≠ 0) (hc : ∀ a ∉ c, ∑ i, w i * u i a = 0) (hσ : Disjoint c σ ∨ c ⊆ σ) :
    detState u v σ = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, ∀ a ∈ c, spin σ a = t := by
    rcases hσ with hσ | hσ
    · exact ⟨-1, fun a ha ↦ ite_eq_right (disjoint_left.mp hσ ha)⟩
    · exact ⟨1, fun a ha ↦ ite_eq_left (hσ ha)⟩
  refine detState_eq_zero_of_row hw fun j ↦ ?_
  have h1 : ∑ a, (∑ i, w i * u i a) * v j a = 0 := by
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun i _ ↦ ?_
    simp only [mul_assoc, ← mul_sum, h, mul_zero]
  rw [← mul_zero t, ← h1, mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ c
  · rw [ht a ha]
  · rw [hc a ha, zero_mul, mul_zero, mul_zero]

/-- **The determinant state of two orthogonal families is a cell scar** with the eigenvalue
`|A| - 2 |I|`, if every cell contains the support of a combination, with coefficients that are not
all zero, of one of the families. -/
theorem detState_mem_cellScars (h : ∀ i j, ∑ a, u i a * v j a = 0)
    (hcell : ∀ b, ∃ w : I → ℂ, w ≠ 0 ∧
      ((∀ a ∉ cell b, ∑ i, w i * u i a = 0) ∨ ∀ a ∉ cell b, ∑ i, w i * v i a = 0)) :
    detState u v ∈ cellScars cell ((Fintype.card A : ℂ) - 2 * Fintype.card I) := by
  refine ⟨flipSum_detState u v, fun b σ hσ ↦ ?_⟩
  obtain ⟨w, hw, hc | hc⟩ := hcell b
  · exact detState_eq_zero_of_support h hw hc hσ
  · rw [detState_comm]
    refine detState_eq_zero_of_support (fun i j ↦ ?_) hw hc hσ
    rw [← h j i]
    exact sum_congr rfl fun a _ ↦ mul_comm _ _

/-- **The amplitude of the determinant state on `|I|` spins up** is, up to a power of two, the
product of a minor of each family. -/
theorem detState_map (h : ∀ i j, ∑ a, u i a * v j a = 0) (e : I ↪ A) :
    detState u v (univ.map e) = 2 ^ Fintype.card I *
      ((Matrix.of fun i j ↦ u i (e j)).det * (Matrix.of fun i j ↦ v i (e j)).det) := by
  rw [detState_eq h, ← det_transpose (Matrix.of fun i j ↦ v i (e j)), ← det_mul]
  congr 2
  ext i j
  simp [Matrix.mul_apply]

theorem detState_ne_zero (h : ∀ i j, ∑ a, u i a * v j a = 0) (e : I ↪ A)
    (hu : (Matrix.of fun i j ↦ u i (e j)).det ≠ 0) (hv : (Matrix.of fun i j ↦ v i (e j)).det ≠ 0) :
    detState u v ≠ 0 := fun h0 ↦ by
  have h1 := detState_map h e
  rw [h0, Pi.zero_apply] at h1
  exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (mul_ne_zero hu hv) h1.symm

end Families

/-! ### Orthogonal subspaces -/

omit [DecidableEq A] [Fintype A] in
/-- The minor of a basis of a subspace on points that determine its vectors. -/
private theorem det_ne_zero_of_determined {n : ℕ} {U : Submodule ℂ (A → ℂ)}
    (b : Module.Basis (Fin n) ℂ U) (e : Fin n ↪ A) (h : ∀ x ∈ U, (∀ j, x (e j) = 0) → x = 0) :
    (Matrix.of fun i j ↦ (b i).val (e j)).det ≠ 0 := by
  intro h0
  obtain ⟨w, hw, h1⟩ := exists_vecMul_eq_zero_iff.mpr h0
  have h2 : ∑ i, w i • b i = 0 := Subtype.ext (h _ (Subtype.property _) fun j ↦ by
    have h3 := congrFun h1 j
    simpa [vecMul, dotProduct, Finset.sum_apply] using h3)
  exact hw (funext fun i ↦ Fintype.linearIndependent_iff.mp b.linearIndependent w h2 i)

/-- **Cell scars from two orthogonal subspaces.** Let `U` and `W` be orthogonal subspaces of `ℂ^A`
of dimension `n` such that every cell contains the support of a nonzero vector of one of them. If
the values at `n` points determine the vectors of `U` and those of `W`, then there is a cell scar
with every eigenvalue `|A| - 2n - 2k`, `0 ≤ k ≤ |A| - 2n`. -/
theorem cellScars_ne_bot_of_orthogonal {n : ℕ} {U W : Submodule ℂ (A → ℂ)}
    (hU : Module.finrank ℂ U = n) (hW : Module.finrank ℂ W = n)
    (h : ∀ x ∈ U, ∀ y ∈ W, ∑ a, x a * y a = 0)
    (hcell : ∀ b, ∃ x : A → ℂ, x ≠ 0 ∧ (x ∈ U ∨ x ∈ W) ∧ ∀ a ∉ cell b, x a = 0)
    (e : Fin n ↪ A) (heU : ∀ x ∈ U, (∀ j, x (e j) = 0) → x = 0)
    (heW : ∀ x ∈ W, (∀ j, x (e j) = 0) → x = 0) :
    2 * n ≤ Fintype.card A ∧ ∀ k ≤ Fintype.card A - 2 * n,
      cellScars cell ((Fintype.card A : ℂ) - 2 * n - 2 * k) ≠ ⊥ := by
  let b := Module.finBasisOfFinrankEq ℂ U hU
  let b' := Module.finBasisOfFinrankEq ℂ W hW
  have h1 : ∀ i j, ∑ a, (b i).val a * (b' j).val a = 0 := fun i j ↦
    h _ (b i).property _ (b' j).property
  have h2 := detState_ne_zero (u := fun i ↦ (b i).val) (v := fun i ↦ (b' i).val) h1 e
    (det_ne_zero_of_determined b e heU) (det_ne_zero_of_determined b' e heW)
  -- the coefficients of a vector
  have hcoef {U : Submodule ℂ (A → ℂ)} (b : Module.Basis (Fin n) ℂ U) {x : A → ℂ} (hx : x ∈ U)
      (h0 : x ≠ 0) : ∃ w : Fin n → ℂ, w ≠ 0 ∧ ∀ a, ∑ i, w i * (b i).val a = x a := by
    refine ⟨b.repr ⟨x, hx⟩, fun h3 ↦ h0 ?_, fun a ↦ ?_⟩
    · have h4 : b.repr ⟨x, hx⟩ = 0 := DFunLike.coe_injective h3
      exact congrArg Subtype.val (b.repr.map_eq_zero_iff.mp h4)
    · have h3 := congrFun (congrArg U.subtype (b.sum_repr ⟨x, hx⟩)) a
      rw [map_sum, Finset.sum_apply] at h3
      exact h3
  have h3 : detState (fun i ↦ (b i).val) (fun i ↦ (b' i).val) ∈
      cellScars cell ((Fintype.card A : ℂ) - 2 * Fintype.card (Fin n)) := by
    refine detState_mem_cellScars h1 fun c ↦ ?_
    obtain ⟨x, hx0, hx | hx, hxc⟩ := hcell c
    · obtain ⟨w, hw, h4⟩ := hcoef b hx hx0
      exact ⟨w, hw, .inl fun a ha ↦ (h4 a).trans (hxc a ha)⟩
    · obtain ⟨w, hw, h4⟩ := hcoef b' hx hx0
      exact ⟨w, hw, .inr fun a ha ↦ (h4 a).trans (hxc a ha)⟩
  obtain ⟨σ, hσ⟩ := Function.ne_iff.mp h2
  have h4 := card_le_of_detState_ne_zero h1 hσ
  have h5 := card_compl_add_card σ
  rw [Fintype.card_fin] at h3 h4
  have h6 : 2 * n ≤ Fintype.card A := by omega
  refine ⟨h6, fun k hk ↦ ?_⟩
  have h7 : ((Fintype.card A - 2 * n : ℕ) : ℂ) = (Fintype.card A : ℂ) - 2 * n := by
    push_cast [Nat.cast_sub h6]
    ring
  rw [← h7]
  refine cellScars_ne_bot_of_le ?_ hk
  rw [h7]
  exact (Submodule.ne_bot_iff _).mpr ⟨_, h3, h2⟩

/-! ### Graphs on surfaces -/

namespace SpinGraph

variable {V : Type*} (G : SpinGraph V A)

/-- **The coboundary** of a function on the vertices, a function on the edges. -/
def coboundary : (V → ℂ) →ₗ[ℂ] (A → ℂ) where
  toFun c a := c (G.src a) - c (G.dst a)
  map_add' c c' := by
    funext a
    simp only [Pi.add_apply]
    ring
  map_smul' z c := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

omit [DecidableEq A] [Fintype A] in
theorem coboundary_apply (c : V → ℂ) (a : A) : G.coboundary c a = c (G.src a) - c (G.dst a) :=
  rfl

/-- **The edges in `D` connect all vertices**: a function on the vertices that has the same value at
the two ends of every edge in `D` is constant. -/
def Connects (D : Finset A) : Prop :=
  ∀ c : V → ℂ, (∀ a ∈ D, c (G.src a) = c (G.dst a)) → ∀ x y, c x = c y

variable {G} [Fintype V]

omit [DecidableEq A] [Fintype A] in
/-- The space of the coboundaries of a connected graph has the dimension `|V| - 1`. -/
theorem Connects.finrank_range {D : Finset A} (hD : G.Connects D) [Nonempty V] :
    Module.finrank ℂ (LinearMap.range G.coboundary) + 1 = Fintype.card V := by
  have h1 := LinearMap.finrank_range_add_finrank_ker G.coboundary
  rw [Module.finrank_fintype_fun_eq_card] at h1
  have h2 : Module.finrank ℂ (LinearMap.ker G.coboundary) = 1 := by
    refine finrank_eq_one_iff'.mpr ⟨⟨fun _ ↦ 1, ?_⟩, fun h ↦ ?_, fun c ↦ ?_⟩
    · rw [LinearMap.mem_ker]
      funext a
      simp [coboundary_apply]
    · have := congrFun (congrArg Subtype.val h) (Classical.arbitrary V)
      simp at this
    · refine ⟨c.val (Classical.arbitrary V), Subtype.ext (funext fun x ↦ ?_)⟩
      have h3 := hD c.val (fun a _ ↦ sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp c.property) a))
        (Classical.arbitrary V) x
      simpa using h3
  rw [h2] at h1
  exact h1

omit [DecidableEq A] [Fintype A] [Fintype V] in
/-- A coboundary that vanishes on connecting edges is zero. -/
theorem Connects.eq_zero {D : Finset A} (hD : G.Connects D) {x : A → ℂ}
    (hx : x ∈ LinearMap.range G.coboundary) (h : ∀ a ∈ D, x a = 0) : x = 0 := by
  obtain ⟨c, rfl⟩ := hx
  have h1 := hD c fun a ha ↦ sub_eq_zero.mp (h a ha)
  funext a
  rw [coboundary_apply, h1 _ (G.dst a), sub_self, Pi.zero_apply]

omit [DecidableEq A] [Fintype V] in
/-- The coboundary of a vertex is a nonzero vector supported on its star. -/
theorem Connects.exists_star [DecidableEq V] [Nontrivial V] {D : Finset A} (hD : G.Connects D)
    (v : V) : G.coboundary (Pi.single v 1) ≠ 0 ∧
      ∀ a ∉ G.star v, G.coboundary (Pi.single v 1) a = 0 := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := exists_ne v
    have h1 := hD (Pi.single v 1) (fun a _ ↦ sub_eq_zero.mp (congrFun h a)) v w
    simp [hw] at h1
  · intro a ha
    rw [mem_star, not_or] at ha
    simp [coboundary_apply, ha.1, ha.2]

end SpinGraph

/-- **A graph and its dual**: two graphs, on the vertices `V` and on the faces `F`, with the same
edges, such that the coboundary of a vertex is orthogonal to that of a face. For a graph on a closed
oriented surface, `dual` connects the two faces at an edge, directed consistently, and the
coboundary of a face in it is its boundary in the graph. -/
structure DualPair (V F A : Type*) [DecidableEq V] [DecidableEq F] [Fintype A] where
  /-- The graph. -/
  graph : SpinGraph V A
  /-- The dual graph. -/
  dual : SpinGraph F A
  /-- The boundary of a face is a cycle. -/
  orthogonal : ∀ v f, ∑ a, graph.coboundary (Pi.single v 1) a *
    dual.coboundary (Pi.single f 1) a = 0

namespace DualPair

variable {V F : Type*} [DecidableEq V] [DecidableEq F] [Fintype V] [Fintype F]
  (P : DualPair V F A)

/-- **The cells**: the stars of the vertices and the boundaries of the faces. -/
def cells : V ⊕ F → Finset A :=
  Sum.elim P.graph.star P.dual.star

omit [DecidableEq A] [Fintype V] [Fintype F] in
theorem sum_coboundary_mul [Finite V] [Finite F] (c : V → ℂ) (c' : F → ℂ) :
    ∑ a, P.graph.coboundary c a * P.dual.coboundary c' a = 0 := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite F
  have h1 : P.graph.coboundary c = ∑ v, c v • P.graph.coboundary (Pi.single v 1) := by
    conv_lhs => rw [pi_eq_sum_univ' c]
    simp only [map_sum, map_smul]
  have h2 : P.dual.coboundary c' = ∑ f, c' f • P.dual.coboundary (Pi.single f 1) := by
    conv_lhs => rw [pi_eq_sum_univ' c']
    simp only [map_sum, map_smul]
  rw [h1, h2]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun v _ ↦ ?_
  rw [sum_comm]
  refine sum_eq_zero fun f _ ↦ ?_
  have h3 := P.orthogonal v f
  calc _ = ∑ a, c v * c' f * (P.graph.coboundary (Pi.single v 1) a *
        P.dual.coboundary (Pi.single f 1) a) := sum_congr rfl fun a _ ↦ by ring
    _ = 0 := by rw [← mul_sum, h3, mul_zero]

/-- **Cell scars of a graph on a surface.** Let the graph have as many faces as vertices, at least
two, and let `|V| - 1` edges form a spanning tree of the graph and of its dual. Then there are cell
scars with all eigenvalues `m - 2k`, `0 ≤ k ≤ m`, where `m = |E| - 2 (|V| - 1)`; this is `2g` for a
graph on a closed orientable surface of genus `g` whose faces are discs. -/
theorem cellScars_ne_bot [Nontrivial V] [Nontrivial F] (hVF : Fintype.card F = Fintype.card V)
    {D : Finset A} (hD : #D + 1 = Fintype.card V) (hV : P.graph.Connects D)
    (hF : P.dual.Connects D) {m : ℕ} (hm : m + 2 * Fintype.card V = Fintype.card A + 2) :
    ∀ k ≤ m, cellScars P.cells ((m : ℂ) - 2 * k) ≠ ⊥ := by
  have h1 := hV.finrank_range
  have h2 := hF.finrank_range
  let e : Fin #D ↪ A := D.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he (a : A) (ha : a ∈ D) : ∃ j, e j = a := ⟨D.equivFin ⟨a, ha⟩, by simp [e]⟩
  obtain ⟨h3, h4⟩ := cellScars_ne_bot_of_orthogonal (cell := P.cells) (n := #D)
    (U := LinearMap.range P.graph.coboundary) (W := LinearMap.range P.dual.coboundary)
    (by omega) (by omega) (by
      rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩
      exact P.sum_coboundary_mul c c') (by
      rintro (v | f)
      · obtain ⟨h5, h6⟩ := hV.exists_star v
        exact ⟨_, h5, .inl ⟨_, rfl⟩, h6⟩
      · obtain ⟨h5, h6⟩ := hF.exists_star f
        exact ⟨_, h5, .inr ⟨_, rfl⟩, h6⟩) e
    (fun x hx h ↦ hV.eq_zero hx fun a ha ↦ by
      obtain ⟨j, rfl⟩ := he a ha
      exact h j)
    fun x hx h ↦ hF.eq_zero hx fun a ha ↦ by
      obtain ⟨j, rfl⟩ := he a ha
      exact h j
  intro k hk
  have h5 := h4 k (by omega)
  have h6 : (Fintype.card A : ℂ) - 2 * (#D : ℂ) = m := by
    have h7 : (m : ℂ) + 2 * (#D : ℂ) = Fintype.card A := by
      exact_mod_cast (by omega : m + 2 * #D = Fintype.card A)
    linear_combination -h7
  rwa [h6] at h5

/-- **The eigenvalues of the cell scars of a sparse graph on a surface.** Under the assumptions of
`ManyBody.DualPair.cellScars_ne_bot` and for a sparse graph, a natural number `j` is the eigenvalue
of a cell scar if and only if `j ≤ m` and `m - j` is even. The negative eigenvalues are given by
`ManyBody.finrank_cellScars_neg`. -/
theorem cellScars_ne_bot_iff [Nontrivial V] [Nontrivial F]
    (hVF : Fintype.card F = Fintype.card V) {D : Finset A} (hD : #D + 1 = Fintype.card V)
    (hV : P.graph.Connects D) (hF : P.dual.Connects D) (hG : P.graph.IsSparse) {m : ℕ}
    (hm : m + 2 * Fintype.card V = Fintype.card A + 2) (j : ℕ) :
    cellScars P.cells (j : ℂ) ≠ ⊥ ↔ ∃ k, j + 2 * k = m := by
  constructor
  · intro h
    obtain ⟨ψ, hψ, hne⟩ := (Submodule.ne_bot_iff _).mp h
    obtain ⟨k, -, hk⟩ := exists_eq_of_flipSum_eq hψ.1 hne
    have h1 : j + 2 * k = Fintype.card A := by
      have h2 : ((j + 2 * k : ℕ) : ℂ) = (Fintype.card A : ℕ) := by
        push_cast
        linear_combination hk
      exact Nat.cast_injective h2
    have h2 : ¬Fintype.card A + 2 < j + 2 * Fintype.card V := fun h2 ↦
      h (SpinGraph.cellScars_eq_bot hG (fun v ↦ ⟨.inl v, rfl⟩) h2)
    exact ⟨k + 1 - Fintype.card V, by omega⟩
  · rintro ⟨k, rfl⟩
    have h1 := P.cellScars_ne_bot hVF hD hV hF hm k (by omega)
    convert h1 using 2
    push_cast
    ring

end DualPair

end ManyBody

end
