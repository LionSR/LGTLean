/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Linking of clusters, and the rank of open plaquettes and links

A complex with finite sets of links `K`, plaquettes `Q` and cubes `W`, over a field `k`. Its map
`∂ : (Q → k) → (K → k)` has as its kernel the functions `g(b p) - g(a p)`, `g` a function on `W`,
where the plaquette `p` lies between the cubes `a p` and `b p`: a closed surface bounds a volume.
One element of `W` may stand for the exterior.

For a set `ω` of closed plaquettes, a graph on `W`, and a set `E` of open links:

* `LGT.Linking.cycles`: the cycles of the graph `ω`; `LGT.Linking.unlinked`: the chains `∂ S` that
  are not linked with any of them, that is `Σ_p S_p c_p = 0` for all cycles `c`.
* `LGT.Linking.unlinked_eq_map`: **`∂ S` is unlinked with the cycles of `ω` if and only if it is the
  boundary of a chain of open plaquettes.**
* `LGT.Linking.finrank_openSpan_add`: **the rank** of the boundaries of the open plaquettes together
  with the open links is `|P| + |E| - (k(ω) - k₀) - dim {Γ on E, unlinked}`, `k(ω)` the number of
  clusters of `ω` and `k₀` that of all plaquettes.
* `LGT.Linking.single_mem_openSpan_iff`: when a link is in their span.
* `LGT.Linking.finrank_openSpan_union`: **the factorization**: for two parts without a common vertex
  and without links between them the rank is additive.

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

namespace Linking

variable {k : Type*} [Field k]

/-! ### Functions on a finite set -/

section Functions

variable {ι : Type*}

variable (k) in
/-- The functions that vanish outside `A`. -/
def supportedOn (A : Set ι) : Submodule k (ι → k) where
  carrier := {f | ∀ i, i ∉ A → f i = 0}
  zero_mem' _ _ := rfl
  add_mem' hf hg i hi := by rw [Pi.add_apply, hf i hi, hg i hi, add_zero]
  smul_mem' c f hf i hi := by rw [Pi.smul_apply, hf i hi, smul_zero]

theorem mem_supportedOn {A : Set ι} {f : ι → k} :
    f ∈ supportedOn k A ↔ ∀ i, i ∉ A → f i = 0 := Iff.rfl

theorem supportedOn_mono {A B : Set ι} (h : A ⊆ B) : supportedOn k A ≤ supportedOn k B :=
  fun _ hf i hi ↦ hf i fun g ↦ hi (h g)

open Classical in
/-- The part of a function on a set. -/
def cut (A : Set ι) : (ι → k) →ₗ[k] (ι → k) where
  toFun f i := if i ∈ A then f i else 0
  map_add' f g := by
    funext i
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c f := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

theorem cut_of_mem {A : Set ι} (f : ι → k) {i : ι} (h : i ∈ A) : cut A f i = f i := ite_eq_left h

theorem cut_of_notMem {A : Set ι} (f : ι → k) {i : ι} (h : i ∉ A) : cut A f i = 0 :=
  ite_eq_right h

theorem cut_mem (A : Set ι) (f : ι → k) : cut A f ∈ supportedOn k A := fun _ hi ↦
  cut_of_notMem f hi

theorem cut_add_cut {A B : Set ι} (h : Disjoint A B) {f : ι → k} (hf : f ∈ supportedOn k (A ∪ B)) :
    cut A f + cut B f = f := by
  funext i
  rw [Pi.add_apply]
  by_cases hA : i ∈ A
  · rw [cut_of_mem f hA, cut_of_notMem f (Set.disjoint_left.1 h hA), add_zero]
  · by_cases hB : i ∈ B
    · rw [cut_of_notMem f hA, cut_of_mem f hB, zero_add]
    · rw [cut_of_notMem f hA, cut_of_notMem f hB, add_zero, hf i fun g ↦ g.elim hA hB]

variable [Fintype ι]

theorem finrank_supportedOn (A : Finset ι) : Module.finrank k (supportedOn k (A : Set ι)) = #A := by
  classical
  let e : supportedOn k (A : Set ι) ≃ₗ[k] (A → k) :=
    { toFun := fun f i ↦ f.val i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun g ↦ ⟨fun i ↦ if h : i ∈ A then g ⟨i, h⟩ else 0, fun i hi ↦
        dite_eq_right fun g ↦ hi (mem_coe.2 g)⟩
      left_inv := fun f ↦ Subtype.ext (funext fun i ↦ by
        by_cases h : i ∈ A
        · simp [h]
        · simp [h, f.property i fun g ↦ h (mem_coe.1 g)])
      right_inv := fun g ↦ funext fun i ↦ by simp }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- The functions that are orthogonal to all elements of a subspace. -/
def perp (N : Submodule k (ι → k)) : Submodule k (ι → k) where
  carrier := {f | ∀ c ∈ N, c ⬝ᵥ f = 0}
  zero_mem' _ _ := dotProduct_zero _
  add_mem' hf hg c hc := by rw [dotProduct_add, hf c hc, hg c hc, add_zero]
  smul_mem' a f hf c hc := by rw [dotProduct_smul, hf c hc, smul_zero]

theorem mem_perp {N : Submodule k (ι → k)} {f : ι → k} : f ∈ perp N ↔ ∀ c ∈ N, c ⬝ᵥ f = 0 :=
  Iff.rfl

theorem perp_perp (N : Submodule k (ι → k)) : perp (perp N) = N := by
  classical
  let B : LinearMap.BilinForm k (ι → k) := dotProductBilin k k
  have hs : B.IsSymm := ⟨fun f g ↦ dotProduct_comm f g⟩
  have h1 : ∀ N, B.orthogonal N = perp N := fun N ↦ Submodule.ext fun f ↦ Iff.rfl
  have hn : B.Nondegenerate := by
    constructor <;>
    · intro f hf
      funext i
      have := hf (Pi.single i 1)
      simpa [B, dotProductBilin] using this
  rw [← h1, ← h1]
  exact LinearMap.BilinForm.orthogonal_orthogonal hn hs.isRefl N

theorem perp_anti {N N' : Submodule k (ι → k)} (h : N ≤ N') : perp N' ≤ perp N :=
  fun _ hf c hc ↦ hf c (h hc)

theorem perp_sup (N N' : Submodule k (ι → k)) : perp (N ⊔ N') = perp N ⊓ perp N' := by
  refine le_antisymm (le_inf (perp_anti le_sup_left) (perp_anti le_sup_right)) fun f hf c hc ↦ ?_
  obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Submodule.mem_sup.1 hc
  rw [add_dotProduct, hf.1 c₁ h₁, hf.2 c₂ h₂, add_zero]

theorem perp_supportedOn (A : Set ι) : perp (supportedOn k A) = supportedOn k Aᶜ := by
  classical
  refine Submodule.ext fun f ↦ ⟨fun hf i hi ↦ ?_, fun hf c hc ↦ sum_eq_zero fun i _ ↦ ?_⟩
  · have hi : i ∈ A := not_not.1 hi
    have h1 := hf (Pi.single i 1) fun j hj ↦ Pi.single_eq_of_ne (fun g ↦ hj (by rwa [g])) _
    simpa using h1
  · by_cases hi : i ∈ A
    · rw [hf i fun g ↦ g hi, mul_zero]
    · rw [hc i hi, zero_mul]

end Functions

/-- The dimension of an image. -/
theorem finrank_map_add {M M' : Type*} [AddCommGroup M] [Module k M] [FiniteDimensional k M]
    [AddCommGroup M'] [Module k M'] (f : M →ₗ[k] M') (N : Submodule k M) :
    Module.finrank k (N.map f) + Module.finrank k ↥(LinearMap.ker f ⊓ N) = Module.finrank k N := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict N)
  rw [LinearMap.range_domRestrict] at h1
  have h2 : LinearMap.ker (f.domRestrict N) = (LinearMap.ker f ⊓ N).comap N.subtype := by
    ext x
    simp [LinearMap.domRestrict]
  rwa [h2, (Submodule.comapSubtypeEquivOfLe inf_le_right).finrank_eq] at h1

/-! ### Graphs -/

section Graph

variable {ι X : Type*} (a b : ι → X)

/-- The difference of a function at the two ends of the edges. -/
def diff : (X → k) →ₗ[k] (ι → k) where
  toFun g i := g (b i) - g (a i)
  map_add' f g := by funext i; simp only [Pi.add_apply]; ring
  map_smul' c f := by funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem diff_apply (g : X → k) (i : ι) : diff a b g i = g (b i) - g (a i) := rfl

/-- The vertices of the edges in `A`. -/
def ends (A : Set ι) : Set X := {x | ∃ i ∈ A, a i = x ∨ b i = x}

/-- The clusters of the graph with the edges in `A`; a vertex without an edge is a cluster. -/
def Cluster (A : Set ι) : Type _ := Quot fun x y : X ↦ ∃ i ∈ A, a i = x ∧ b i = y

/-- The number of clusters. -/
def clusters (A : Set ι) : ℕ := Nat.card (Cluster a b A)

/-- The functions that are constant on the clusters. -/
def constantOn (A : Set ι) : Submodule k (X → k) :=
  Submodule.comap (diff a b) (supportedOn k Aᶜ)

theorem mem_constantOn {A : Set ι} {g : X → k} :
    g ∈ constantOn a b A ↔ ∀ i ∈ A, g (a i) = g (b i) := by
  refine ⟨fun h i hi ↦ (sub_eq_zero.1 (h i fun g ↦ g hi)).symm, fun h i hi ↦ ?_⟩
  rw [diff_apply, h i (not_not.1 hi), sub_self]

theorem finrank_constantOn [Finite X] (A : Set ι) :
    Module.finrank k (constantOn (k := k) a b A) = clusters a b A := by
  classical
  have : Finite (Cluster a b A) := Quot.finite _
  have := Fintype.ofFinite (Cluster a b A)
  let e : constantOn (k := k) a b A ≃ₗ[k] (Cluster a b A → k) :=
    { toFun := fun g ↦ Quot.lift g.val fun x y ⟨i, hi, hx, hy⟩ ↦ by
        rw [← hx, ← hy]
        exact (mem_constantOn a b).1 g.property i hi
      map_add' := fun _ _ ↦ funext fun x ↦ Quot.inductionOn x fun _ ↦ rfl
      map_smul' := fun _ _ ↦ funext fun x ↦ Quot.inductionOn x fun _ ↦ rfl
      invFun := fun g ↦ ⟨fun x ↦ g (Quot.mk _ x), (mem_constantOn a b).2 fun i hi ↦
        congrArg g (Quot.sound ⟨i, hi, rfl, rfl⟩)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ funext fun x ↦ Quot.inductionOn x fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, clusters, Nat.card_eq_fintype_card]

variable [Fintype ι]

variable (k) in
/-- The cycles of the graph with the edges in `A`. -/
def cycles (A : Set ι) : Submodule k (ι → k) :=
  supportedOn k A ⊓ perp (LinearMap.range (diff (k := k) a b))

theorem mem_cycles {A : Set ι} {c : ι → k} : c ∈ cycles k a b A ↔
    c ∈ supportedOn k A ∧ ∀ g : X → k, diff a b g ⬝ᵥ c = 0 := by
  rw [cycles, Submodule.mem_inf, mem_perp]
  exact and_congr_right fun _ ↦ ⟨fun h g ↦ h _ ⟨g, rfl⟩, by rintro h _ ⟨g, rfl⟩; exact h g⟩

theorem cycles_mono {A B : Set ι} (h : A ⊆ B) : cycles k a b A ≤ cycles k a b B :=
  inf_le_inf_right _ (supportedOn_mono h)

theorem perp_cycles (A : Set ι) :
    perp (cycles k a b A) = supportedOn k Aᶜ ⊔ LinearMap.range (diff a b) := by
  rw [← perp_perp (supportedOn k Aᶜ ⊔ LinearMap.range (diff a b)), perp_sup, perp_supportedOn,
    compl_compl, cycles]

/-- **A cycle in two parts without a common vertex** is a sum of cycles in the parts. -/
theorem cut_mem_cycles {A B : Set ι} (hV : Disjoint (ends a b A) (ends a b B)) {c : ι → k}
    (hc : c ∈ cycles k a b (A ∪ B)) : cut A c ∈ cycles k a b A := by
  classical
  rw [mem_cycles] at hc ⊢
  refine ⟨cut_mem A c, fun g ↦ ?_⟩
  have h1 := hc.2 fun x ↦ if x ∈ ends a b A then g x else 0
  rw [← h1]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hA : i ∈ A
  · rw [cut_of_mem c hA, diff_apply, diff_apply, ite_eq_left ⟨i, hA, .inr rfl⟩,
      ite_eq_left ⟨i, hA, .inl rfl⟩]
  · rw [cut_of_notMem c hA, mul_zero]
    by_cases hB : i ∈ B
    · rw [diff_apply, ite_eq_right fun h ↦ Set.disjoint_left.1 hV h ⟨i, hB, .inr rfl⟩,
        ite_eq_right fun h ↦ Set.disjoint_left.1 hV h ⟨i, hB, .inl rfl⟩, sub_self, zero_mul]
    · rw [hc.1 i fun h ↦ h.elim hA hB, mul_zero]

omit [Fintype ι] in
/-- The rank of a graph, the number of vertices minus that of the clusters, is additive for two
parts without a common vertex. -/
theorem clusters_union [Fintype X] {A B : Set ι} (hV : Disjoint (ends a b A) (ends a b B)) :
    clusters a b (A ∪ B) + Fintype.card X = clusters a b A + clusters a b B := by
  classical
  have h1 : constantOn (k := ℚ) a b (A ∪ B) = constantOn a b A ⊓ constantOn a b B := by
    ext g
    simp only [Submodule.mem_inf, mem_constantOn, Set.mem_union]
    exact ⟨fun h ↦ ⟨fun i hi ↦ h i (.inl hi), fun i hi ↦ h i (.inr hi)⟩,
      fun h i hi ↦ hi.elim (h.1 i) (h.2 i)⟩
  have h2 : constantOn (k := ℚ) a b A ⊔ constantOn a b B = ⊤ := by
    refine eq_top_iff.2 fun g _ ↦ Submodule.mem_sup.2
      ⟨fun x ↦ if x ∈ ends a b A then 0 else g x, (mem_constantOn a b).2 fun i hi ↦ ?_,
        fun x ↦ if x ∈ ends a b A then g x else 0, (mem_constantOn a b).2 fun i hi ↦ ?_, ?_⟩
    · rw [ite_eq_left ⟨i, hi, .inl rfl⟩, ite_eq_left ⟨i, hi, .inr rfl⟩]
    · rw [ite_eq_right fun h ↦ Set.disjoint_left.1 hV h ⟨i, hi, .inl rfl⟩,
        ite_eq_right fun h ↦ Set.disjoint_left.1 hV h ⟨i, hi, .inr rfl⟩]
    · funext x
      simp only [Pi.add_apply]
      split_ifs <;> simp
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (constantOn (k := ℚ) a b A)
    (constantOn a b B)
  rw [← h1, h2, finrank_top, Module.finrank_fintype_fun_eq_card, finrank_constantOn,
    finrank_constantOn, finrank_constantOn] at h3
  omega

/-! ### Chains with a given boundary -/

/-- Two vertices are joined by an edge in `F`. -/
def Joined (F : Set ι) (x y : X) : Prop := ∃ i ∈ F, a i = x ∧ b i = y ∨ a i = y ∧ b i = x

variable {a b} in
theorem Joined.mono {F F' : Set ι} (h : F ⊆ F') {x y : X} (hx : Joined a b F x y) :
    Joined a b F' x y := by
  obtain ⟨i, hi, h1⟩ := hx
  exact ⟨i, h hi, h1⟩

/-- A path gives a chain. -/
theorem exists_path_chain {F : Set ι} {x y : X}
    (h : Relation.ReflTransGen (Joined a b F) x y) :
    ∃ p ∈ supportedOn k F, ∀ g : X → k, diff a b g ⬝ᵥ p = g y - g x := by
  classical
  induction h with
  | refl => exact ⟨0, zero_mem _, fun g ↦ by rw [dotProduct_zero, sub_self]⟩
  | tail _ h ih =>
    obtain ⟨p, hp, h1⟩ := ih
    obtain ⟨i, hi, h2⟩ := h
    have hs : ∀ u : k, Pi.single i u ∈ supportedOn k F := fun u j hj ↦
      Pi.single_eq_of_ne (fun g ↦ hj (by rwa [g])) _
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨p + Pi.single i 1, add_mem hp (hs 1), fun g ↦ ?_⟩
      rw [dotProduct_add, h1, dotProduct_single, mul_one, diff_apply]
      ring
    · refine ⟨p + Pi.single i (-1), add_mem hp (hs _), fun g ↦ ?_⟩
      rw [dotProduct_add, h1, dotProduct_single, diff_apply]
      ring

/-- **A chain of points with the sum zero in a connected set** is a boundary. -/
theorem exists_chain_of_sum_eq_zero [Fintype X] {F : Set ι} {Y : Set X}
    (hY : ∀ x ∈ Y, ∀ y ∈ Y, Relation.ReflTransGen (Joined a b F) x y) {β : X → k}
    (hβ : ∀ x, x ∉ Y → β x = 0) (h0 : ∑ x, β x = 0) :
    ∃ e ∈ supportedOn k F, ∀ g : X → k, diff a b g ⬝ᵥ e = ∑ x, β x * g x := by
  classical
  rcases Y.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · refine ⟨0, zero_mem _, fun g ↦ ?_⟩
    rw [dotProduct_zero, sum_eq_zero fun y _ ↦ by rw [hβ y (Set.notMem_empty y), zero_mul]]
  have h1 : ∀ y, ∃ p ∈ supportedOn k F, y ∈ Y → ∀ g : X → k, diff a b g ⬝ᵥ p = g y - g x :=
    fun y ↦ by
      by_cases hy : y ∈ Y
      · obtain ⟨p, hp, h⟩ := exists_path_chain a b (k := k) (hY x hx y hy)
        exact ⟨p, hp, fun _ ↦ h⟩
      · exact ⟨0, zero_mem _, fun g ↦ (hy g).elim⟩
  choose p hp hpy using h1
  refine ⟨∑ y, β y • p y, Submodule.sum_mem _ fun y _ ↦ Submodule.smul_mem _ _ (hp y),
    fun g ↦ ?_⟩
  have h2 : ∀ y, diff a b g ⬝ᵥ (β y • p y) = β y * g y - β y * g x := fun y ↦ by
    rw [dotProduct_smul, smul_eq_mul]
    by_cases hy : y ∈ Y
    · rw [hpy y hy, mul_sub]
    · rw [hβ y hy, zero_mul, zero_mul, zero_mul, sub_self]
  rw [dotProduct_sum, sum_congr rfl fun y _ ↦ h2 y, sum_sub_distrib, ← sum_mul, h0, zero_mul,
    sub_zero]

/-- **A chain with its boundary in a connected set** has the same boundary as a chain in this
set. -/
theorem exists_chain_eq_boundary [Fintype X] {F : Set ι} {Y : Set X}
    (hY : ∀ x ∈ Y, ∀ y ∈ Y, Relation.ReflTransGen (Joined a b F) x y) {c : ι → k}
    (hc : ∀ g : X → k, (∀ y ∈ Y, g y = 0) → diff a b g ⬝ᵥ c = 0) :
    ∃ e ∈ supportedOn k F, ∀ g : X → k, diff a b g ⬝ᵥ e = diff a b g ⬝ᵥ c := by
  classical
  have h1 : ∀ g : X → k, diff a b g ⬝ᵥ c = ∑ x, (diff a b (Pi.single x (1 : k)) ⬝ᵥ c) * g x :=
    fun g ↦ by
      conv_lhs => rw [pi_eq_sum_univ' g, map_sum, sum_dotProduct]
      refine sum_congr rfl fun x _ ↦ ?_
      have h2 : (fun j ↦ if x = j then (1 : k) else 0) = Pi.single x 1 := funext fun j ↦ by
        rw [Pi.single_apply]
        exact if_congr eq_comm rfl rfl
      rw [map_smul, smul_dotProduct, smul_eq_mul, mul_comm, ← h2]
  obtain ⟨e, he, h⟩ := exists_chain_of_sum_eq_zero a b hY
    (β := fun x ↦ diff a b (Pi.single x (1 : k)) ⬝ᵥ c) (fun x hx ↦ hc _ fun y hy ↦
      Pi.single_eq_of_ne (fun g : y = x ↦ hx (g ▸ hy)) _) (by
        have h2 := h1 fun _ ↦ 1
        simp only [mul_one] at h2
        rw [← h2, show diff a b (fun _ : X ↦ (1 : k)) = 0 from funext fun i ↦ sub_self _,
          zero_dotProduct])
  exact ⟨e, he, fun g ↦ (h g).trans (h1 g).symm⟩

/-- **Attached clusters.** Let `E j` be sets of edges without common vertices, and let the vertices
that `E j` has in common with `B` be connected in `B ∩ D j`, where `D j` contains `E j`. Then a
cycle in the union of `B` and of the sets `E j` is a sum of cycles in `B` and in the sets `D j`. -/
theorem cycles_attached_le [Fintype X] {κ : Type*} (J : Finset κ) (B : Set ι) {E D : κ → Set ι}
    (hE : ∀ j ∈ J, E j ⊆ D j)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (ends a b (E i)) (ends a b (E j)))
    (hB : ∀ j ∈ J, ∀ x ∈ ends a b B ∩ ends a b (E j), ∀ y ∈ ends a b B ∩ ends a b (E j),
      Relation.ReflTransGen (Joined a b (B ∩ D j)) x y) :
    cycles k a b (B ∪ ⋃ j ∈ J, E j) ≤ cycles k a b B ⊔ ⨆ j ∈ J, cycles k a b (D j) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact (cycles_mono a b (by simp)).trans le_sup_left
  | insert i J _ ih =>
    intro c hc
    have hJ : ∀ j ∈ J, j ∈ insert i J := fun j hj ↦ mem_insert_of_mem hj
    have ih := ih (fun j hj ↦ hE j (hJ j hj))
      (fun j hj j' hj' ↦ hd j (hJ j hj) j' (hJ j' hj')) fun j hj ↦ hB j (hJ j hj)
    have hi := mem_insert_self i J
    rw [mem_cycles] at hc
    -- the part on `E i` has its boundary in `B`
    have hcut : ∀ g : X → k, (∀ y ∈ ends a b B ∩ ends a b (E i), g y = 0) →
        diff a b g ⬝ᵥ cut (E i) c = 0 := fun g hg ↦ by
      have h1 := hc.2 fun x ↦ if x ∈ ends a b (E i) then g x else 0
      rw [← h1]
      refine sum_congr rfl fun l _ ↦ ?_
      by_cases hl : l ∈ E i
      · rw [cut_of_mem c hl, diff_apply, diff_apply, ite_eq_left ⟨l, hl, .inr rfl⟩,
          ite_eq_left ⟨l, hl, .inl rfl⟩]
      · rw [cut_of_notMem c hl, mul_zero]
        by_cases hcl : c l = 0
        · rw [hcl, mul_zero]
        · have h2 : ∀ x, a l = x ∨ b l = x →
              (if x ∈ ends a b (E i) then g x else 0) = 0 := fun x hx ↦ by
            by_cases hxi : x ∈ ends a b (E i)
            · rw [ite_eq_left hxi]
              have h3 : l ∈ B ∪ ⋃ j ∈ insert i J, E j := by
                by_contra h
                exact hcl (hc.1 l h)
              rcases h3 with h3 | h3
              · exact hg x ⟨⟨l, h3, hx⟩, hxi⟩
              · simp only [Set.mem_iUnion] at h3
                obtain ⟨j, hj, hlj⟩ := h3
                have hij : i ≠ j := fun h ↦ hl (h ▸ hlj)
                exact (Set.disjoint_left.1 (hd i hi j hj hij) hxi ⟨l, hlj, hx⟩).elim
            · exact ite_eq_right hxi
          rw [diff_apply, h2 _ (.inl rfl), h2 _ (.inr rfl), sub_zero, zero_mul]
    obtain ⟨e, he, heq⟩ := exists_chain_eq_boundary a b (hB i hi) hcut
    have h1 : cut (E i) c - e ∈ cycles k a b (D i) := by
      refine (mem_cycles _ _).2 ⟨sub_mem (supportedOn_mono (hE i hi) (cut_mem _ _))
        (supportedOn_mono Set.inter_subset_right he), fun g ↦ ?_⟩
      rw [dotProduct_sub, heq, sub_self]
    have h2 : c - (cut (E i) c - e) ∈ cycles k a b (B ∪ ⋃ j ∈ J, E j) := by
      refine (mem_cycles _ _).2 ⟨fun l hl ↦ ?_, fun g ↦ ?_⟩
      · have h3 : e l = 0 := he l fun h ↦ hl (.inl h.1)
        rw [Pi.sub_apply, Pi.sub_apply, h3, sub_zero]
        by_cases hli : l ∈ E i
        · rw [cut_of_mem c hli, sub_self]
        · rw [cut_of_notMem c hli, sub_zero]
          refine hc.1 l fun h ↦ hl ?_
          refine h.imp id fun h ↦ ?_
          simp only [Set.mem_iUnion] at h ⊢
          obtain ⟨j, hj, hlj⟩ := h
          exact ⟨j, (mem_insert.1 hj).resolve_left fun g ↦ hli (g ▸ hlj), hlj⟩
      · rw [dotProduct_sub, hc.2, ((mem_cycles _ _).1 h1).2, sub_zero]
    rw [← sub_add_cancel c (cut (E i) c - e)]
    have h3 : ⨆ j ∈ J, cycles k a b (D j) ≤ ⨆ j ∈ insert i J, cycles k a b (D j) :=
      iSup₂_le fun j hj ↦ le_iSup₂_of_le j (hJ j hj) le_rfl
    have h4 : cycles k a b (D i) ≤ ⨆ j ∈ insert i J, cycles k a b (D j) :=
      le_iSup₂_of_le i hi le_rfl
    exact add_mem (sup_le_sup_left h3 _ (ih h2)) (Submodule.mem_sup_right (h4 h1))

end Graph

/-! ### The complex -/

section Complex

variable {K Q W : Type*} [Fintype K] [Fintype Q] [Fintype W] (d : (Q → k) →ₗ[k] (K → k))
  (a b : Q → W)

/-- The span of the boundaries of the open plaquettes and of the open links. -/
def openSpan (P : Set Q) (E : Set K) : Submodule k (K → k) :=
  (supportedOn k P).map d ⊔ supportedOn k E

/-- **The chains that are not linked with the cycles of `ω`**: the boundaries of the chains that are
orthogonal to these cycles. -/
def unlinked (ω : Set Q) : Submodule k (K → k) := (perp (cycles k a b ω)).map d

variable {d a b} (hker : LinearMap.ker d = LinearMap.range (diff (k := k) a b))
include hker

/-- **The linking does not depend on the surface**: if `∂ S` is unlinked, `S` is orthogonal to the
cycles. -/
theorem map_mem_unlinked_iff {ω : Set Q} {S : Q → k} :
    d S ∈ unlinked d a b ω ↔ ∀ c ∈ cycles k a b ω, c ⬝ᵥ S = 0 := by
  refine ⟨fun ⟨S', hS', h⟩ c hc ↦ ?_, fun h ↦ ⟨S, h, rfl⟩⟩
  have h1 : S - S' ∈ LinearMap.range (diff (k := k) a b) := by
    rw [← hker, LinearMap.mem_ker, map_sub, h, sub_self]
  have h2 : (S - S') ⬝ᵥ c = 0 := hc.2 _ h1
  rw [dotProduct_comm, dotProduct_sub, hS' c hc, sub_zero] at h2
  exact h2

/-- **A chain is unlinked with the closed plaquettes if and only if it is the boundary of open
ones.** -/
theorem unlinked_eq_map (ω : Set Q) : unlinked d a b ω = (supportedOn k ωᶜ).map d := by
  rw [unlinked, perp_cycles, Submodule.map_sup, ← hker, sup_eq_left]
  rintro _ ⟨S, hS, rfl⟩
  rw [LinearMap.mem_ker.1 hS]
  exact zero_mem _

/-- The dimension of the boundaries of the open plaquettes. -/
theorem finrank_map_supportedOn [DecidableEq Q] (ω : Finset Q) :
    Module.finrank k ((supportedOn k (ω : Set Q)ᶜ).map d) + clusters a b (ω : Set Q) =
      #ωᶜ + clusters a b (Set.univ : Set Q) := by
  have h1 := finrank_map_add d (supportedOn k (ω : Set Q)ᶜ)
  have h2 := finrank_map_add (diff (k := k) a b) (constantOn a b (ω : Set Q))
  have h3 : (constantOn (k := k) a b (ω : Set Q)).map (diff a b) =
      LinearMap.ker d ⊓ supportedOn k (ω : Set Q)ᶜ := by
    rw [constantOn, Submodule.map_comap_eq, hker]
  have h4 : LinearMap.ker (diff (k := k) a b) ⊓ constantOn a b (ω : Set Q) =
      constantOn a b (Set.univ : Set Q) := by
    ext g
    rw [Submodule.mem_inf, LinearMap.mem_ker, mem_constantOn, mem_constantOn]
    refine ⟨fun h i _ ↦ (sub_eq_zero.1 (congrFun h.1 i)).symm, fun h ↦ ⟨funext fun i ↦ ?_,
      fun i _ ↦ h i trivial⟩⟩
    rw [diff_apply, h i trivial, sub_self]
    rfl
  rw [h3, h4, finrank_constantOn, finrank_constantOn] at h2
  rw [← coe_compl, finrank_supportedOn, coe_compl] at h1
  omega

/-- **The rank of the open plaquettes and links**: the numbers of both, minus the number of clusters
of the closed plaquettes more than those of all plaquettes, minus the dimension of the chains of
open links that are not linked with the closed plaquettes. -/
theorem finrank_openSpan_add [DecidableEq Q] (ω : Finset Q) (E : Finset K) :
    Module.finrank k (openSpan d (ω : Set Q)ᶜ (E : Set K)) + clusters a b (ω : Set Q) +
      Module.finrank k ↥(unlinked d a b (ω : Set Q) ⊓ supportedOn k (E : Set K)) =
        #ωᶜ + #E + clusters a b (Set.univ : Set Q) := by
  have h1 := finrank_map_supportedOn hker ω
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq ((supportedOn k (ω : Set Q)ᶜ).map d)
    (supportedOn k (E : Set K))
  rw [← unlinked_eq_map hker] at h2 h1
  rw [openSpan, ← unlinked_eq_map hker]
  rw [finrank_supportedOn] at h2
  omega

/-- **When a link is in the span**: there is a chain through it, with all other links open, that is
not linked with the closed plaquettes. -/
theorem single_mem_openSpan_iff [DecidableEq K] {ω : Set Q} {E : Set K} {e : K} (he : e ∉ E) :
    Pi.single e 1 ∈ openSpan d ωᶜ E ↔
      ∃ Γ ∈ unlinked d a b ω ⊓ supportedOn k (insert e E), Γ e = 1 := by
  rw [openSpan, ← unlinked_eq_map hker, Submodule.mem_sup]
  constructor
  · rintro ⟨Γ, hΓ, z, hz, h⟩
    refine ⟨Γ, ⟨hΓ, fun i hi ↦ ?_⟩, ?_⟩
    · have h1 := congrFun h i
      rwa [Pi.add_apply, hz i fun g ↦ hi (.inr g), add_zero,
        Pi.single_eq_of_ne fun g ↦ hi (.inl g)] at h1
    · have h1 := congrFun h e
      rwa [Pi.add_apply, hz e he, add_zero, Pi.single_eq_same] at h1
  · rintro ⟨Γ, ⟨hΓ, hE⟩, h⟩
    refine ⟨Γ, hΓ, Pi.single e 1 - Γ, fun i hi ↦ ?_, add_sub_cancel _ _⟩
    rw [Pi.sub_apply]
    by_cases hie : i = e
    · rw [hie, Pi.single_eq_same, h, sub_self]
    · rw [Pi.single_eq_of_ne hie, hE i fun g ↦ g.elim hie hi, sub_self]

/-! ### The factorization -/

variable {V : Type*} {s t : K → V}
  (hrange : LinearMap.range d = cycles k s t (Set.univ : Set K))
include hrange

omit hker in
theorem unlinked_inf_le_cycles (ω : Set Q) (E : Set K) :
    unlinked d a b ω ⊓ supportedOn k E ≤ cycles k s t E := fun Γ h ↦ by
  have h1 : Γ ∈ LinearMap.range d := by
    obtain ⟨S, -, hS⟩ := h.1
    exact ⟨S, hS⟩
  rw [hrange] at h1
  exact ⟨h.2, h1.2⟩

omit hker in
theorem exists_eq_of_mem_cycles {E : Set K} {Γ : K → k} (h : Γ ∈ cycles k s t E) :
    ∃ S, d S = Γ := by
  have h1 : Γ ∈ LinearMap.range d := hrange ▸ cycles_mono s t (Set.subset_univ E) h
  exact h1

/-- The chains in two parts that are not linked with each other. -/
theorem unlinked_union {ω₁ ω₂ : Set Q} {E₁ E₂ : Set K} (hω : Disjoint (ends a b ω₁) (ends a b ω₂))
    (hE : Disjoint (ends s t E₁) (ends s t E₂)) (h₁₂ : cycles k s t E₁ ≤ unlinked d a b ω₂)
    (h₂₁ : cycles k s t E₂ ≤ unlinked d a b ω₁) :
    unlinked d a b (ω₁ ∪ ω₂) ⊓ supportedOn k (E₁ ∪ E₂) =
      (unlinked d a b ω₁ ⊓ supportedOn k E₁) ⊔ (unlinked d a b ω₂ ⊓ supportedOn k E₂) := by
  have hdE : Disjoint E₁ E₂ := Set.disjoint_left.2 fun i h h' ↦
    Set.disjoint_left.1 hE ⟨i, h, .inl rfl⟩ ⟨i, h', .inl rfl⟩
  have hdω : Disjoint ω₁ ω₂ := Set.disjoint_left.2 fun i h h' ↦
    Set.disjoint_left.1 hω ⟨i, h, .inl rfl⟩ ⟨i, h', .inl rfl⟩
  refine le_antisymm (fun Γ h ↦ ?_) (sup_le (fun Γ h ↦ ?_) fun Γ h ↦ ?_)
  · have hc := unlinked_inf_le_cycles hrange _ _ h
    have hc₁ := cut_mem_cycles s t hE hc
    have hc₂ := cut_mem_cycles s t hE.symm (by rwa [Set.union_comm])
    have hsum := cut_add_cut hdE h.2
    obtain ⟨S₁, hS₁⟩ := exists_eq_of_mem_cycles hrange hc₁
    obtain ⟨S₂, hS₂⟩ := exists_eq_of_mem_cycles hrange hc₂
    have h1 : ∀ c ∈ cycles k a b (ω₁ ∪ ω₂), c ⬝ᵥ (S₁ + S₂) = 0 :=
      (map_mem_unlinked_iff hker).1 (by rw [map_add, hS₁, hS₂, hsum]; exact h.1)
    refine Submodule.mem_sup.2 ⟨_, ⟨?_, cut_mem _ _⟩, _, ⟨?_, cut_mem _ _⟩, hsum⟩
    · rw [← hS₁]
      refine (map_mem_unlinked_iff hker).2 fun c hc ↦ ?_
      have h2 := h1 c (cycles_mono a b Set.subset_union_left hc)
      have h3 := h₂₁ hc₂
      rw [← hS₂, map_mem_unlinked_iff hker] at h3
      rwa [dotProduct_add, h3 c hc, add_zero] at h2
    · rw [← hS₂]
      refine (map_mem_unlinked_iff hker).2 fun c hc ↦ ?_
      have h2 := h1 c (cycles_mono a b Set.subset_union_right hc)
      have h3 := h₁₂ hc₁
      rw [← hS₁, map_mem_unlinked_iff hker] at h3
      rwa [dotProduct_add, h3 c hc, zero_add] at h2
  · refine ⟨?_, supportedOn_mono Set.subset_union_left h.2⟩
    have h3 := h₁₂ (unlinked_inf_le_cycles hrange _ _ h)
    obtain ⟨S, -, rfl⟩ := id h.1
    rw [map_mem_unlinked_iff hker] at h3
    refine (map_mem_unlinked_iff hker).2 fun c hc ↦ ?_
    rw [← cut_add_cut hdω hc.1, add_dotProduct, h3 _ (cut_mem_cycles a b hω.symm
      (by rwa [Set.union_comm])), (map_mem_unlinked_iff hker).1 h.1 _ (cut_mem_cycles a b hω hc),
      add_zero]
  · refine ⟨?_, supportedOn_mono Set.subset_union_right h.2⟩
    have h3 := h₂₁ (unlinked_inf_le_cycles hrange _ _ h)
    obtain ⟨S, -, rfl⟩ := id h.1
    rw [map_mem_unlinked_iff hker] at h3
    refine (map_mem_unlinked_iff hker).2 fun c hc ↦ ?_
    rw [← cut_add_cut hdω hc.1, add_dotProduct, h3 _ (cut_mem_cycles a b hω hc),
      (map_mem_unlinked_iff hker).1 h.1 _ (cut_mem_cycles a b hω.symm (by rwa [Set.union_comm])),
      add_zero]

/-- **The factorization of the rank.** Let the closed plaquettes and the open links have two parts
without a common vertex, and let no cycle of one part of the links be linked with the closed
plaquettes of the other part. Then the rank is additive, up to that without any closed plaquette
and open link. So a weight `x ^ rank` with factors for the elements is a product. -/
theorem finrank_openSpan_union [DecidableEq Q] [DecidableEq K] {ω₁ ω₂ : Finset Q}
    {E₁ E₂ : Finset K} (hω : Disjoint (ends a b (ω₁ : Set Q)) (ends a b ω₂))
    (hE : Disjoint (ends s t (E₁ : Set K)) (ends s t E₂))
    (h₁₂ : cycles k s t (E₁ : Set K) ≤ unlinked d a b ω₂)
    (h₂₁ : cycles k s t (E₂ : Set K) ≤ unlinked d a b ω₁) :
    Module.finrank k (openSpan d ((ω₁ ∪ ω₂ : Finset Q) : Set Q)ᶜ ((E₁ ∪ E₂ : Finset K) : Set K)) +
      Module.finrank k (openSpan d Set.univ (∅ : Set K)) =
        Module.finrank k (openSpan d (ω₁ : Set Q)ᶜ (E₁ : Set K)) +
          Module.finrank k (openSpan d (ω₂ : Set Q)ᶜ (E₂ : Set K)) := by
  have hdE : Disjoint E₁ E₂ := Finset.disjoint_left.2 fun i h h' ↦
    Set.disjoint_left.1 hE ⟨i, h, .inl rfl⟩ ⟨i, h', .inl rfl⟩
  have hdω : Disjoint ω₁ ω₂ := Finset.disjoint_left.2 fun i h h' ↦
    Set.disjoint_left.1 hω ⟨i, h, .inl rfl⟩ ⟨i, h', .inl rfl⟩
  have g := finrank_openSpan_add hker (ω₁ ∪ ω₂) (E₁ ∪ E₂)
  have g₀ := finrank_openSpan_add hker ∅ (∅ : Finset K)
  have g₁ := finrank_openSpan_add hker ω₁ E₁
  have g₂ := finrank_openSpan_add hker ω₂ E₂
  have hcl := clusters_union a b hω
  have hu := unlinked_union hker hrange hω hE h₁₂ h₂₁
  rw [← coe_union, ← coe_union] at hu
  have hinf : (unlinked d a b (ω₁ : Set Q) ⊓ supportedOn k (E₁ : Set K)) ⊓
      (unlinked d a b (ω₂ : Set Q) ⊓ supportedOn k (E₂ : Set K)) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun f hf ↦ funext fun i ↦ ?_
    by_cases hi : i ∈ E₁
    · exact hf.2.2 i fun h ↦ Finset.disjoint_left.1 hdE hi (mem_coe.1 h)
    · exact hf.1.2 i fun h ↦ hi (mem_coe.1 h)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (unlinked d a b (ω₁ : Set Q) ⊓ supportedOn k (E₁ : Set K))
    (unlinked d a b (ω₂ : Set Q) ⊓ supportedOn k (E₂ : Set K))
  rw [hinf, finrank_bot, add_zero, ← hu] at hdim
  have h0 : supportedOn k ((∅ : Finset K) : Set K) = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun f hf ↦ funext fun i ↦ hf i (by simp)
  have hW : clusters a b ((∅ : Finset Q) : Set Q) = Fintype.card W := by
    have h1 : constantOn (k := k) a b ((∅ : Finset Q) : Set Q) = ⊤ :=
      eq_top_iff.2 fun g _ ↦ (mem_constantOn a b).2 fun i hi ↦ absurd hi (by simp)
    rw [← finrank_constantOn (k := k), h1, finrank_top, Module.finrank_fintype_fun_eq_card]
  rw [hW, h0, inf_bot_eq, finrank_bot, add_zero, coe_empty, Set.compl_empty, coe_empty] at g₀
  rw [card_compl, card_union_of_disjoint hdω, card_union_of_disjoint hdE] at g
  rw [card_compl] at g₁ g₂ g₀
  rw [card_empty, card_empty] at g₀
  rw [← coe_union] at hcl
  have c1 := card_le_univ (ω₁ ∪ ω₂)
  rw [card_union_of_disjoint hdω] at c1
  omega

/-- **A link of one part** is in the span if and only if it is in the span of its part. -/
theorem single_mem_openSpan_union_iff [DecidableEq K] {ω₁ ω₂ : Set Q} {E₁ E₂ : Set K} {e : K}
    (he : e ∉ E₂) (hω : Disjoint (ends a b ω₁) (ends a b ω₂))
    (hE : Disjoint (ends s t E₁) (ends s t (insert e E₂)))
    (h₁₂ : cycles k s t E₁ ≤ unlinked d a b ω₂)
    (h₂₁ : cycles k s t (insert e E₂) ≤ unlinked d a b ω₁) :
    Pi.single e 1 ∈ openSpan d (ω₁ ∪ ω₂)ᶜ (E₁ ∪ E₂) ↔ Pi.single e 1 ∈ openSpan d ω₂ᶜ E₂ := by
  have he₁ : e ∉ E₁ := fun h ↦
    Set.disjoint_left.1 hE ⟨e, h, .inl rfl⟩ ⟨e, Set.mem_insert _ _, .inl rfl⟩
  rw [single_mem_openSpan_iff hker (by rintro (h | h); exacts [he₁ h, he h]),
    single_mem_openSpan_iff hker he, ← Set.union_insert, unlinked_union hker hrange hω hE h₁₂ h₂₁]
  constructor
  · rintro ⟨Γ, hΓ, h⟩
    obtain ⟨Γ₁, h₁, Γ₂, h₂, rfl⟩ := Submodule.mem_sup.1 hΓ
    refine ⟨Γ₂, h₂, ?_⟩
    rwa [Pi.add_apply, h₁.2 e he₁, zero_add] at h
  · rintro ⟨Γ, hΓ, h⟩
    exact ⟨Γ, Submodule.mem_sup_right hΓ, h⟩

end Complex

end Linking

end LGT
