/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BoxCells
import LGTLean.Net.ClusterGrowth
import LGTLean.Net.ShellComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Clusters of independent links in a box, uniformly in the time step

The links of the box of `LGTLean/Net/CubicCells.lean` are open independently. The direction `τ` is
the time, with `m` steps for a unit of time. A link in time is closed with the probability
`tanh (J / m)`, a link in space is open with the probability `1 - exp (-2 λ / m)`. A block is a unit
cell of space times a unit of time. All bounds are uniform in the box and in `m`.

* `LGT.CubicCells.exists_blocksMet_moment`: **for `16 λ₀ < J` the number of the blocks that are met
  by the clusters of a set `S` of blocks has an exponential moment, at most `C ^ #S`**, for all
  `0 ≤ λ ≤ λ₀` and `m ≥ m₀`.
* `LGT.CubicCells.sum_spaceLinks_nonempty_le`: **the probability that these clusters contain an open
  link in space is at most `1536 λ (1 + 1 / J) #S`**, for all `λ ≥ 0`, `J > 0` and `m ≥ 4 J`.

*Proof.* The exploration of `LGTLean/Net/ClusterGrowth.lean`. A vertex that is reached through a
link in time continues in one direction only. The function `g * exp (r * j / m)`, with `j` the
number of steps since the last end of a unit of time, is a bound for such a vertex when
`g (r + 8 λ (u (g e^r)² - 1)) (1 + J / m) ≤ J (g - 1)` (`isBound_of`), where `u` is the weight of a
link in space. A block that is met contains a vertex of the cluster that is in `S`, or at the end of
a unit of time, or at an open link in space (`exists_reason`).

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset LGT.SpinClusters LGT.ClusterGrowth

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.CubicCells

variable {n : Fin 3 → ℕ} (τ : Fin 3) (m : ℕ)

/-! ### Blocks -/

/-- The side of a block: `m` steps in time and one step in space. -/
def blockSide (i : Fin 3) : ℕ := if i = τ then m else 1

/-- The vertices in the closed block with the lowest corner `b`, in units of the sides. -/
def blockVertices (b : Fin 3 → ℕ) : Finset (BoxVertex n) :=
  {x | ∀ i, blockSide τ m i * b i ≤ (x i : ℕ) ∧ (x i : ℕ) ≤ blockSide τ m i * (b i + 1)}

/-- The vertices in a set of blocks. -/
def blocksVertices (S : Finset (Fin 3 → ℕ)) : Finset (BoxVertex n) :=
  S.biUnion (blockVertices τ m)

/-- The blocks of the box that contain a vertex of the cluster of the blocks in `S`. -/
def blocksMet (S : Finset (Fin 3 → ℕ)) (O : Finset (BoxLink n)) : Finset (Fin 3 → ℕ) :=
  {b ∈ Fintype.piFinset fun i ↦ range (n i + 1) |
    ∃ x ∈ cluster linkSrc linkDst (blocksVertices τ m S) O, x ∈ blockVertices τ m b}

/-- The open links in space in the cluster of the blocks in `S`. -/
def spaceLinks (S : Finset (Fin 3 → ℕ)) (O : Finset (BoxLink n)) : Finset (BoxLink n) :=
  {l ∈ O | l.val.2 ≠ τ ∧ linkSrc l ∈ cluster linkSrc linkDst (blocksVertices τ m S) O}

variable {τ m}

theorem mem_blockVertices {b : Fin 3 → ℕ} {x : BoxVertex n} : x ∈ blockVertices τ m b ↔
    ∀ i, blockSide τ m i * b i ≤ (x i : ℕ) ∧ (x i : ℕ) ≤ blockSide τ m i * (b i + 1) := by
  simp [blockVertices]

theorem blockSide_pos (hm : 0 < m) (i : Fin 3) : 0 < blockSide τ m i := by
  unfold blockSide
  split_ifs
  exacts [hm, one_pos]

/-- The coordinates of the blocks that contain a vertex. -/
theorem mem_of_mem_blockVertices (hm : 0 < m) {b : Fin 3 → ℕ} {x : BoxVertex n}
    (h : x ∈ blockVertices τ m b) (i : Fin 3) :
    b i = (x i : ℕ) / blockSide τ m i ∨ b i = (x i : ℕ) / blockSide τ m i - 1 := by
  obtain ⟨h1, h2⟩ := mem_blockVertices.1 h i
  have h0 := blockSide_pos (τ := τ) hm i
  have h3 : b i ≤ (x i : ℕ) / blockSide τ m i := (Nat.le_div_iff_mul_le h0).2 (by rwa [mul_comm])
  have h4 : (x i : ℕ) / blockSide τ m i ≤ b i + 1 := by
    refine (Nat.div_le_div_right h2).trans ?_
    rw [Nat.mul_div_cancel_left _ h0]
  omega

/-- A vertex is in at most eight blocks. -/
theorem card_blocks_le (hm : 0 < m) (A : Finset (Fin 3 → ℕ)) (x : BoxVertex n) :
    #{b ∈ A | x ∈ blockVertices τ m b} ≤ 8 := by
  have h1 : {b ∈ A | x ∈ blockVertices τ m b} ⊆ Fintype.piFinset fun i ↦
      ({(x i : ℕ) / blockSide τ m i, (x i : ℕ) / blockSide τ m i - 1} : Finset ℕ) := fun b hb ↦ by
    refine Fintype.mem_piFinset.2 fun i ↦ ?_
    rw [mem_insert, mem_singleton]
    exact mem_of_mem_blockVertices hm (mem_filter.1 hb).2 i
  refine (card_le_card h1).trans ?_
  rw [Fintype.card_piFinset]
  exact (prod_le_prod fun i _ ↦ card_le_two).trans (by simp)

/-- A block has a common vertex with at most 27 blocks. -/
theorem card_neighbours_le (hm : 0 < m) (A : Finset (Fin 3 → ℕ)) (b : Fin 3 → ℕ) :
    #{b' ∈ A | ∃ x : BoxVertex n, x ∈ blockVertices τ m b ∧ x ∈ blockVertices τ m b'} ≤ 27 := by
  have h1 : {b' ∈ A | ∃ x : BoxVertex n, x ∈ blockVertices τ m b ∧ x ∈ blockVertices τ m b'} ⊆
      Fintype.piFinset fun i ↦ Icc (b i - 1) (b i + 1) := fun b' hb ↦ by
    obtain ⟨-, x, h1, h2⟩ := mem_filter.1 hb
    refine Fintype.mem_piFinset.2 fun i ↦ mem_Icc.2 ?_
    have h3 := mem_of_mem_blockVertices hm h1 i
    have h4 := mem_of_mem_blockVertices hm h2 i
    omega
  refine (card_le_card h1).trans ?_
  rw [Fintype.card_piFinset]
  refine (prod_le_prod (g := fun _ ↦ 3) fun i _ ↦ ?_).trans (by simp)
  rw [Nat.card_Icc]
  omega

/-- **Why a block is met**: the cluster has a vertex in the block that is in `S`, or at the end of a
unit of time, or that is an end of an open link in space. -/
theorem exists_reason {S : Finset (Fin 3 → ℕ)} {O : Finset (BoxLink n)} {b : Fin 3 → ℕ}
    {x : BoxVertex n} (hx : x ∈ cluster linkSrc linkDst (blocksVertices τ m S) O)
    (hb : x ∈ blockVertices τ m b) :
    ∃ y ∈ cluster linkSrc linkDst (blocksVertices τ m S) O, y ∈ blockVertices τ m b ∧
      (y ∈ blocksVertices τ m S ∨ m ∣ (y τ : ℕ) ∨
        ∃ l ∈ O, l.val.2 ≠ τ ∧ (linkSrc l = y ∨ linkDst l = y)) := by
  obtain ⟨z, hz, h⟩ := mem_cluster.1 hx
  induction h with
  | refl => exact ⟨z, hx, hb, .inl hz⟩
  | @tail y x hy h ih =>
    have hyc : y ∈ cluster linkSrc linkDst (blocksVertices τ m S) O := mem_cluster.2 ⟨z, hz, hy⟩
    obtain ⟨l, hl, h⟩ := h
    by_cases hτ : l.val.2 = τ
    · by_cases hyb : y ∈ blockVertices τ m b
      · exact ih hyc hyb
      · refine ⟨x, hx, hb, .inr (.inl ?_)⟩
        have h1 : ∀ i, i ≠ τ → (y i : ℕ) = x i := fun i hi ↦ by
          have h2 : (linkDst l) i = (linkSrc l) i := Function.update_of_ne (hτ ▸ hi) _ _
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [h2]
        have h2 : ((linkDst l) τ : ℕ) = (linkSrc l) τ + 1 := by
          subst hτ
          simp [linkDst, linkSrc, boxShift]
        have h3 := mem_blockVertices.1 hb
        rw [mem_blockVertices, not_forall] at hyb
        obtain ⟨i, hi⟩ := hyb
        obtain rfl : i = τ := by
          by_contra g
          exact hi (h1 i g ▸ h3 i)
        have h4 := h3 i
        rw [blockSide, ite_eq_left rfl] at hi h4
        have h5 : (x i : ℕ) = m * b i ∨ (x i : ℕ) = m * (b i + 1) := by
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
        rcases h5 with h5 | h5 <;> rw [h5] <;> exact dvd_mul_right _ _
    · refine ⟨x, hx, hb, .inr (.inr ⟨l, hl, hτ, ?_⟩)⟩
      rcases h with ⟨-, h⟩ | ⟨h, -⟩
      exacts [.inr h, .inl h]

/-- **The number of the blocks that are met.** -/
theorem card_blocksMet_le (hm : 0 < m) (S : Finset (Fin 3 → ℕ)) (O : Finset (BoxLink n)) :
    #(blocksMet τ m S O) ≤ 27 * #S +
      (8 * #{x ∈ cluster linkSrc linkDst (blocksVertices τ m S) O | m ∣ (x τ : ℕ)} +
        16 * #(spaceLinks τ m S O)) := by
  classical
  set A : Finset (Fin 3 → ℕ) := Fintype.piFinset fun i ↦ range (n i + 1)
  set C := cluster linkSrc linkDst (blocksVertices τ m S) O with hC
  have h1 : blocksMet τ m S O ⊆
      (S.biUnion fun b ↦ {b' ∈ A | ∃ x : BoxVertex n, x ∈ blockVertices τ m b ∧
        x ∈ blockVertices τ m b'}) ∪
      ((({x ∈ C | m ∣ (x τ : ℕ)} : Finset (BoxVertex n)).biUnion fun x ↦
        {b ∈ A | x ∈ blockVertices τ m b}) ∪
      (spaceLinks τ m S O).biUnion fun l ↦
        {b ∈ A | linkSrc l ∈ blockVertices τ m b} ∪ {b ∈ A | linkDst l ∈ blockVertices τ m b}) := by
    intro b hb
    obtain ⟨hbA, x, hx, hxb⟩ := mem_filter.1 hb
    obtain ⟨y, hy, hyb, h | h | ⟨l, hl, hlτ, h⟩⟩ := exists_reason hx hxb
    · obtain ⟨b₀, hb₀, h⟩ := mem_biUnion.1 h
      exact mem_union_left _ (mem_biUnion.2 ⟨b₀, hb₀, mem_filter.2 ⟨hbA, y, h, hyb⟩⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_biUnion.2
        ⟨y, mem_filter.2 ⟨hy, h⟩, mem_filter.2 ⟨hbA, hyb⟩⟩))
    · have hs : linkSrc l ∈ C := by
        rcases h with h | h
        · exact h ▸ hy
        · exact mem_cluster_of_step hy ⟨l, hl, .inr ⟨rfl, h⟩⟩
      refine mem_union_right _ (mem_union_right _ (mem_biUnion.2
        ⟨l, mem_filter.2 ⟨hl, hlτ, hs⟩, ?_⟩))
      rcases h with rfl | rfl
      · exact mem_union_left _ (mem_filter.2 ⟨hbA, hyb⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hbA, hyb⟩)
  refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add ?_
    ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))))
  · exact (card_biUnion_le_card_mul _ _ 27 fun b _ ↦ card_neighbours_le hm A b).trans_eq
      (mul_comm _ _)
  · exact (card_biUnion_le_card_mul _ _ 8 fun x _ ↦ card_blocks_le hm A x).trans_eq (mul_comm _ _)
  · refine (card_biUnion_le_card_mul _ _ 16 fun l _ ↦ ?_).trans_eq (mul_comm _ _)
    exact (card_union_le _ _).trans
      (Nat.add_le_add (card_blocks_le hm A _) (card_blocks_le hm A _))

/-- The number of vertices in a set of blocks. -/
theorem card_blocksVertices_le (S : Finset (Fin 3 → ℕ)) :
    #(blocksVertices (n := n) τ m S) ≤ 4 * (m + 1) * #S := by
  refine (card_biUnion_le_card_mul _ _ (4 * (m + 1)) fun b _ ↦ ?_).trans_eq (mul_comm _ _)
  have h1 : #(blockVertices (n := n) τ m b) ≤ #(Fintype.piFinset fun i ↦
      Icc (blockSide τ m i * b i) (blockSide τ m i * (b i + 1))) :=
    card_le_card_of_injOn (fun x i ↦ (x i : ℕ)) (fun x hx ↦ Fintype.mem_piFinset.2 fun i ↦
      mem_Icc.2 (mem_blockVertices.1 hx i)) fun x _ y _ h ↦ funext fun i ↦ Fin.ext (congrFun h i)
  refine h1.trans_eq ?_
  rw [Fintype.card_piFinset]
  have h2 : ∀ i, #(Icc (blockSide τ m i * b i) (blockSide τ m i * (b i + 1))) =
      blockSide τ m i + 1 := fun i ↦ by
    rw [Nat.card_Icc, mul_add, mul_one]
    omega
  rw [prod_congr rfl fun i _ ↦ h2 i, Fin.prod_univ_three]
  simp only [blockSide]
  fin_cases τ <;> simp <;> ring

/-- The number of vertices in a set of blocks at the ends of their units of time. -/
theorem card_blocksEnds_le (S : Finset (Fin 3 → ℕ)) :
    #(S.biUnion fun b ↦ ({x ∈ blockVertices (n := n) τ m b |
      (x τ : ℕ) = m * b τ ∨ (x τ : ℕ) = m * (b τ + 1)})) ≤ 8 * #S := by
  refine (card_biUnion_le_card_mul _ _ 8 fun b _ ↦ ?_).trans_eq (mul_comm _ _)
  have h1 : #{x ∈ blockVertices (n := n) τ m b |
      (x τ : ℕ) = m * b τ ∨ (x τ : ℕ) = m * (b τ + 1)} ≤ #(Fintype.piFinset fun i ↦
      ({blockSide τ m i * b i, blockSide τ m i * (b i + 1)} : Finset ℕ)) := by
    refine card_le_card_of_injOn (fun x i ↦ (x i : ℕ))
      (fun x hx ↦ Fintype.mem_piFinset.2 fun i ↦ ?_)
        fun x _ y _ h ↦ funext fun i ↦ Fin.ext (congrFun h i)
    obtain ⟨hx, h2⟩ := mem_filter.1 hx
    have h3 := mem_blockVertices.1 hx i
    rw [mem_insert, mem_singleton]
    by_cases hi : i = τ
    · subst hi
      rwa [blockSide, ite_eq_left rfl]
    · rw [blockSide, ite_eq_right hi] at h3 ⊢
      dsimp only
      omega
  refine h1.trans ?_
  rw [Fintype.card_piFinset]
  exact (prod_le_prod fun i _ ↦ card_le_two).trans (by simp)

/-! ### The links at a vertex -/

/-- The direction of a link at `v`, and whether `v` is its first vertex. -/
def linkKey (v : BoxVertex n) (l : BoxLink n) : Fin 3 × Bool := (l.val.2, decide (linkSrc l = v))

theorem linkSrc_ne_linkDst (l : BoxLink n) : linkSrc l ≠ linkDst l := fun h ↦ by
  have h1 := congrArg (fun x : BoxVertex n ↦ (x l.val.2 : ℕ)) h
  simp [linkSrc, linkDst, boxShift] at h1

theorem linkDst_injective {l l' : BoxLink n} (h : linkDst l = linkDst l')
    (h' : l.val.2 = l'.val.2) : l = l' := by
  have h1 := vertexPoint_linkDst l
  rw [h, vertexPoint_linkDst, h'] at h1
  exact cellPoint_injective (Prod.ext (add_right_cancel h1).symm h')

theorem linkKey_injOn {v : BoxVertex n} {l l' : BoxLink n} (h : linkSrc l = v ∨ linkDst l = v)
    (h' : linkSrc l' = v ∨ linkDst l' = v) (hk : linkKey v l = linkKey v l') : l = l' := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj hk
  rw [decide_eq_decide] at h2
  by_cases hs : linkSrc l = v
  · exact Subtype.ext (Prod.ext (hs.trans (h2.1 hs).symm) h1)
  · exact linkDst_injective ((h.resolve_left hs).trans
      (h'.resolve_left fun g ↦ hs (h2.2 g)).symm) h1

theorem prod_at_vertex_le {v : BoxVertex n} {f : BoxLink n → ℝ} {F : Fin 3 × Bool → ℝ}
    (hf : ∀ l, 1 ≤ f l) (hf1 : ∀ l, linkSrc l ≠ v → linkDst l ≠ v → f l = 1) (hF : ∀ k, 1 ≤ F k)
    (hfF : ∀ l, linkSrc l = v ∨ linkDst l = v → f l ≤ F (linkKey v l)) (A : Finset (BoxLink n))
    {T : Finset (Fin 3 × Bool)}
    (hT : ∀ l ∈ A, linkSrc l = v ∨ linkDst l = v → linkKey v l ∈ T) :
    ∏ l ∈ A, f l ≤ ∏ k ∈ T, F k := by
  classical
  rw [← prod_filter_of_ne (p := fun l ↦ linkSrc l = v ∨ linkDst l = v) fun l _ h ↦ by
    by_contra g
    rw [not_or] at g
    exact h (hf1 l g.1 g.2)]
  calc _ ≤ ∏ l ∈ A with linkSrc l = v ∨ linkDst l = v, F (linkKey v l) :=
        prod_le_prod₀ (fun l _ ↦ zero_le_one.trans (hf l)) fun l hl ↦ hfF l (mem_filter.1 hl).2
    _ = ∏ k ∈ ({l ∈ A | linkSrc l = v ∨ linkDst l = v}).image (linkKey v), F k :=
        (prod_image fun l hl l' hl' h ↦
          linkKey_injOn (mem_filter.1 hl).2 (mem_filter.1 hl').2 h).symm
    _ ≤ _ := prod_le_prod_of_subset_of_one_le₀ (image_subset_iff.2 fun l hl ↦
        hT l (mem_filter.1 hl).1 (mem_filter.1 hl).2) (fun k _ ↦ zero_le_one.trans (hF k))
          fun k _ _ ↦ hF k

/-! ### The first step from a set of blocks -/

/-- A link in time with one end in a set of blocks begins at the end of a unit of time. -/
theorem mem_blocksEnds {S : Finset (Fin 3 → ℕ)} {x y : BoxVertex n}
    (hx : x ∈ blocksVertices τ m S) (hy : y ∉ blocksVertices τ m S) (h : ∀ i, i ≠ τ → y i = x i)
    (h' : (y τ : ℕ) = x τ + 1 ∨ (x τ : ℕ) = y τ + 1) :
    x ∈ S.biUnion fun b ↦ ({x ∈ blockVertices (n := n) τ m b |
      (x τ : ℕ) = m * b τ ∨ (x τ : ℕ) = m * (b τ + 1)}) := by
  obtain ⟨b, hb, hxb⟩ := mem_biUnion.1 hx
  refine mem_biUnion.2 ⟨b, hb, mem_filter.2 ⟨hxb, ?_⟩⟩
  have hyb : y ∉ blockVertices τ m b := fun g ↦ hy (mem_biUnion.2 ⟨b, hb, g⟩)
  rw [mem_blockVertices, not_forall] at hyb
  obtain ⟨i, hi⟩ := hyb
  have h3 := mem_blockVertices.1 hxb
  obtain rfl : i = τ := by
    by_contra g
    exact hi (h i g ▸ h3 i)
  have h4 := h3 i
  rw [blockSide, ite_eq_left rfl] at hi h4
  omega

/-- The number of links at a set of vertices. -/
theorem card_links_le (A : Finset (BoxLink n)) (U X : Finset (BoxVertex n))
    (h : ∀ l ∈ A, linkSrc l ∈ U ∧ linkSrc l ∈ X ∨ linkSrc l ∉ U ∧ linkDst l ∈ X) :
    #A ≤ 6 * #X := by
  classical
  refine (card_le_card_of_injOn (t := X ×ˢ (univ : Finset (Fin 3 × Bool))) (fun l ↦
    if linkSrc l ∈ U then (linkSrc l, (l.val.2, true)) else (linkDst l, (l.val.2, false)))
    (fun l hl ↦ ?_) fun l _ l' _ hll ↦ ?_).trans_eq ?_
  · dsimp only
    rcases h l hl with h | h
    · rw [ite_eq_left h.1]
      exact mem_product.2 ⟨h.2, mem_univ _⟩
    · rw [ite_eq_right h.1]
      exact mem_product.2 ⟨h.2, mem_univ _⟩
  · dsimp only at hll
    split_ifs at hll with h1 h2 h2
    · obtain ⟨g1, g2⟩ := Prod.mk.inj hll
      exact Subtype.ext (Prod.ext g1 (Prod.mk.inj g2).1)
    · simp at hll
    · simp at hll
    · obtain ⟨g1, g2⟩ := Prod.mk.inj hll
      exact linkDst_injective g1 (Prod.mk.inj g2).1
  · rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-! ### The supersolution -/

/-- The number of steps since the last end of a unit of time, on the way up. -/
def rise (m t : ℕ) : ℕ := if t % m = 0 then m else t % m

/-- The number of steps since the last end of a unit of time, on the way down. -/
def fall (m t : ℕ) : ℕ := if t % m = 0 then m else m - t % m

theorem rise_succ (hm : 0 < m) (t : ℕ) :
    rise m (t + 1) = if t % m = 0 then 1 else rise m t + 1 := by
  have h1 := Nat.mod_lt t hm
  have h2 : t % m + 1 = m → (t + 1) % m = 0 := fun h ↦ by rw [← Nat.mod_add_mod, h, Nat.mod_self]
  have h3 : t % m + 1 ≠ m → (t + 1) % m = t % m + 1 := fun h ↦ by
    rw [← Nat.mod_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  unfold rise
  split_ifs <;> omega

theorem fall_pred (hm : 0 < m) (t : ℕ) :
    fall m t = if (t + 1) % m = 0 then 1 else fall m (t + 1) + 1 := by
  have h1 := Nat.mod_lt t hm
  have h2 : t % m + 1 = m → (t + 1) % m = 0 := fun h ↦ by rw [← Nat.mod_add_mod, h, Nat.mod_self]
  have h3 : t % m + 1 ≠ m → (t + 1) % m = t % m + 1 := fun h ↦ by
    rw [← Nat.mod_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  unfold fall
  split_ifs <;> omega

theorem rise_le (hm : 0 < m) (t : ℕ) : rise m t ≤ m ∧ fall m t ≤ m := by
  have h1 := Nat.mod_lt t hm
  unfold rise fall
  constructor <;> split_ifs <;> omega

variable (τ m) in
/-- The probabilities: links in time are closed with the probability `δ`, links in space are open
with the probability `q`. -/
def linkProb (δ q : ℝ) (l : BoxLink n) : ℝ := if l.val.2 = τ then 1 - δ else q

variable (τ m) in
/-- The weight of a vertex: a factor `e ^ r` at the ends of the units of time. -/
def vertexWeight (r : ℝ) (x : BoxVertex n) : ℝ := if m ∣ (x τ : ℕ) then Real.exp r else 1

variable (τ) in
/-- The weight of an open link: a factor for the links in space. -/
def linkWeight (u : ℝ) (l : BoxLink n) : ℝ := if l.val.2 = τ then 1 else u

variable (τ m) in
/-- The bound for a cluster from the vertex `v` that is reached through the link `l`. -/
def arrival (g r : ℝ) (v : BoxVertex n) (l : BoxLink n) : ℝ :=
  if l.val.2 = τ then
    g * Real.exp (r * ((if linkDst l = v then rise m (v τ) else fall m (v τ) : ℕ) : ℝ) / m)
  else (g * Real.exp r) ^ 2

/-- **The parameters**: `g` bounds a cluster from a line in time in one direction. -/
structure IsBound (m : ℕ) (δ q g r u : ℝ) : Prop where
  pos : 0 < m
  δ_nonneg : 0 ≤ δ
  δ_le : δ ≤ 1
  q_nonneg : 0 ≤ q
  q_le : q ≤ 1
  one_le_g : 1 ≤ g
  r_nonneg : 0 ≤ r
  one_le_u : 1 ≤ u
  step : (δ + (1 - δ) * (g * Real.exp (r / m))) *
    (1 - q + q * u * (g * Real.exp r) ^ 2) ^ 4 ≤ g

namespace IsBound

variable {δ q g r u : ℝ} (H : IsBound m δ q g r u)
include H

theorem one_le_M : 1 ≤ g * Real.exp r :=
  one_le_mul_of_one_le_of_one_le H.one_le_g (Real.one_le_exp H.r_nonneg)

theorem one_le_Q : 1 ≤ 1 - q + q * u * (g * Real.exp r) ^ 2 := by
  have h1 : 1 ≤ u * (g * Real.exp r) ^ 2 :=
    one_le_mul_of_one_le_of_one_le H.one_le_u (one_le_pow₀ H.one_le_M)
  have h2 := mul_le_mul_of_nonneg_left h1 H.q_nonneg
  rw [← mul_assoc] at h2
  linarith

theorem line_mem (j : ℕ) (hj : j ≤ m) :
    1 ≤ g * Real.exp (r * j / m) ∧ g * Real.exp (r * j / m) ≤ g * Real.exp r := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 H.pos
  have hj' : (j : ℝ) ≤ m := Nat.cast_le.2 hj
  have h0 := H.r_nonneg
  refine ⟨one_le_mul_of_one_le_of_one_le H.one_le_g (Real.one_le_exp (by positivity)),
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (zero_le_one.trans H.one_le_g)⟩
  rw [div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left hj' h0

/-- The factor of the next link of a line. -/
theorem mix_mem {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ g * Real.exp r) :
    1 ≤ δ + (1 - δ) * x ∧ δ + (1 - δ) * x ≤ g * Real.exp r := by
  have h1 := sub_nonneg.2 H.δ_le
  have h2 := mul_le_mul_of_nonneg_left hx h1
  have h3 := mul_le_mul_of_nonneg_left hx' h1
  have h4 := mul_le_mul_of_nonneg_left H.one_le_M H.δ_nonneg
  constructor <;> nlinarith

/-- One step of a line. -/
theorem step_mul {c : ℝ} (hc : 1 ≤ c) :
    (δ + (1 - δ) * (g * (c * Real.exp (r / m)))) *
      (1 - q + q * u * (g * Real.exp r) ^ 2) ^ 4 ≤ g * c := by
  have hQ : 0 ≤ (1 - q + q * u * (g * Real.exp r) ^ 2) ^ 4 :=
    pow_nonneg (zero_le_one.trans H.one_le_Q) 4
  have h1 : δ + (1 - δ) * (g * (c * Real.exp (r / m))) ≤
      c * (δ + (1 - δ) * (g * Real.exp (r / m))) := by
    have := mul_le_mul_of_nonneg_right hc H.δ_nonneg
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 hQ
  have h3 := mul_le_mul_of_nonneg_left H.step (zero_le_one.trans hc)
  linarith

theorem line_step {j j' t : ℕ} (hj' : j' = if t % m = 0 then 1 else j + 1)
    (h0 : t % m = 0 → j = m) :
    (if m ∣ t then Real.exp r else 1) * ((δ + (1 - δ) * (g * Real.exp (r * j' / m))) *
      (1 - q + q * u * (g * Real.exp r) ^ 2) ^ 4) ≤ g * Real.exp (r * j / m) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 H.pos
  have hr := H.r_nonneg
  by_cases ht : t % m = 0
  · rw [ite_eq_left (Nat.dvd_of_mod_eq_zero ht), hj', ite_eq_left ht, h0 ht, Nat.cast_one, mul_one,
      mul_div_cancel_right₀ _ hm.ne']
    exact (mul_le_mul_of_nonneg_left H.step (Real.exp_nonneg r)).trans_eq (mul_comm _ _)
  · rw [ite_eq_right fun h ↦ ht (Nat.mod_eq_zero_of_dvd h), hj', ite_eq_right ht, one_mul]
    have h1 := H.step_mul (Real.one_le_exp (x := r * j / m) (by positivity))
    rwa [← Real.exp_add, show r * j / m + r / m = r * ((j + 1 : ℕ) : ℝ) / m by
      push_cast; ring] at h1

/-- The factor of a link at `v`. -/
theorem edgeFactor_singleton (v : BoxVertex n) (l : BoxLink n) :
    edgeFactor linkSrc linkDst (linkProb τ δ q) (linkWeight τ u) (arrival τ m g r) {v} l =
      if linkSrc l = v then (if l.val.2 = τ then
        δ + (1 - δ) * (g * Real.exp (r * (rise m (v τ + 1) : ℕ) / m))
          else 1 - q + q * u * (g * Real.exp r) ^ 2)
      else if linkDst l = v then (if l.val.2 = τ then
        δ + (1 - δ) * (g * Real.exp (r * (fall m (v τ - 1) : ℕ) / m))
          else 1 - q + q * u * (g * Real.exp r) ^ 2)
      else 1 := by
  have hne := linkSrc_ne_linkDst l
  have hd : l.val.2 = τ → ((linkDst l) τ : ℕ) = (linkSrc l) τ + 1 := by
    rintro rfl
    simp [linkDst, linkSrc, boxShift]
  by_cases hs : linkSrc l = v
  · have h1 : linkDst l ≠ v := fun h ↦ hne (hs.trans h.symm)
    rw [edgeFactor, ite_eq_left (mem_singleton.2 hs), ite_eq_right (by rwa [mem_singleton]),
      ite_eq_left hs]
    by_cases hτ : l.val.2 = τ
    · simp only [linkProb, linkWeight, arrival, hτ, ite_true]
      rw [hd hτ, hs]
      ring
    · simp only [linkProb, linkWeight, arrival, hτ, ite_false]
  · rw [edgeFactor, ite_eq_right (by rwa [mem_singleton]), ite_eq_right hs]
    by_cases ht : linkDst l = v
    · rw [ite_eq_left (mem_singleton.2 ht), ite_eq_left ht]
      by_cases hτ : l.val.2 = τ
      · have h1 : (linkSrc l τ : ℕ) = v τ - 1 := by
          rw [← ht, hd hτ, Nat.add_sub_cancel]
        simp only [linkProb, linkWeight, arrival, hτ, ite_true, hne.symm, ite_false]
        rw [h1]
        ring
      · simp only [linkProb, linkWeight, arrival, hτ, ite_false]
    · rw [ite_eq_right (by rwa [mem_singleton]), ite_eq_right ht]

theorem arrival_mem (v : BoxVertex n) (l : BoxLink n) : 1 ≤ arrival τ m g r v l := by
  unfold arrival
  split_ifs
  exacts [(H.line_mem _ (rise_le H.pos _).1).1, (H.line_mem _ (rise_le H.pos _).2).1,
    one_le_pow₀ H.one_le_M]

theorem linkProb_mem (l : BoxLink n) : 0 ≤ linkProb τ δ q l ∧ linkProb τ δ q l ≤ 1 := by
  have h1 := H.δ_nonneg
  have h2 := H.δ_le
  unfold linkProb
  split_ifs
  exacts [⟨by linarith, by linarith⟩, ⟨H.q_nonneg, H.q_le⟩]

theorem one_le_linkWeight (l : BoxLink n) : 1 ≤ linkWeight τ u l := by
  unfold linkWeight
  split_ifs
  exacts [le_rfl, H.one_le_u]

theorem one_le_vertexWeight (x : BoxVertex n) : 1 ≤ vertexWeight τ m r x := by
  unfold vertexWeight
  split_ifs
  exacts [Real.one_le_exp H.r_nonneg, le_rfl]

/-- **The supersolution.** -/
theorem mul_prod_le (v : BoxVertex n) (f : BoxLink n) (hf : linkSrc f = v ∨ linkDst f = v) :
    vertexWeight τ m r v * ∏ l ∈ univ.erase f, edgeFactor linkSrc linkDst (linkProb τ δ q)
      (linkWeight τ u) (arrival τ m g r) {v} l ≤ arrival τ m g r v f := by
  classical
  set Q := 1 - q + q * u * (g * Real.exp r) ^ 2 with hQ
  have hQ1 : 1 ≤ Q := H.one_le_Q
  set a := δ + (1 - δ) * (g * Real.exp (r * (rise m (v τ + 1) : ℕ) / m)) with ha
  -- there is no link downwards at the time zero
  set j' : ℕ := if (v τ : ℕ) = 0 then 1 else fall m (v τ - 1) with hj'
  have hjm : j' ≤ m := by
    have := (rise_le H.pos (v τ - 1)).2
    have := H.pos
    rw [hj']
    split_ifs <;> omega
  set b := δ + (1 - δ) * (g * Real.exp (r * j' / m)) with hb
  have ha1 := H.mix_mem (H.line_mem _ (rise_le H.pos (v τ + 1)).1).1
    (H.line_mem _ (rise_le H.pos (v τ + 1)).1).2
  have hb1 := H.mix_mem (H.line_mem _ hjm).1 (H.line_mem _ hjm).2
  rw [← ha] at ha1
  rw [← hb] at hb1
  let F : Fin 3 × Bool → ℝ := fun k ↦ if k.1 = τ then (if k.2 then a else b) else Q
  have hF : ∀ k, 1 ≤ F k := fun k ↦ by
    dsimp only [F]
    split_ifs
    exacts [ha1.1, hb1.1, hQ1]
  have hFu : ∏ k, F k = a * b * Q ^ 4 := by
    rw [Fintype.prod_prod_type, Fin.prod_univ_three]
    simp only [Fintype.prod_bool, F]
    clear_value a b
    fin_cases τ <;> simp <;> ring
  have hfac := fun l ↦ H.edgeFactor_singleton (τ := τ) v l
  have h1 : ∀ T : Finset (Fin 3 × Bool), (∀ l ∈ univ.erase f, linkSrc l = v ∨ linkDst l = v →
      linkKey v l ∈ T) → ∏ l ∈ univ.erase f, edgeFactor linkSrc linkDst (linkProb τ δ q)
        (linkWeight τ u) (arrival τ m g r) {v} l ≤ ∏ k ∈ T, F k := fun T hT ↦ by
    refine prod_at_vertex_le (fun l ↦ one_le_edgeFactor (fun l ↦ (H.linkProb_mem l).1)
      H.one_le_linkWeight H.arrival_mem _ l) (fun l h h' ↦ ?_) hF (fun l hl ↦ ?_) _ hT
    · rw [hfac, ite_eq_right h, ite_eq_right h']
    · rw [hfac]
      by_cases hs : linkSrc l = v
      · simp only [F, linkKey, hs, decide_true, ite_true]
        exact le_rfl
      · have hd := hl.resolve_left hs
        simp only [F, linkKey, hs, hd, decide_false, ite_true, ite_false, Bool.false_eq_true]
        by_cases hτ : l.val.2 = τ
        · have h0 : (v τ : ℕ) ≠ 0 := by
            subst hτ
            rw [← hd]
            simp [linkDst, boxShift]
          rw [ite_eq_left hτ, ite_eq_left hτ, hb, hj', ite_eq_right h0]
        · rw [ite_eq_right hτ, ite_eq_right hτ]
  have hw := H.one_le_vertexWeight (τ := τ) v
  have hw0 := zero_le_one.trans hw
  -- the two directions of a line
  have up : vertexWeight τ m r v * (a * Q ^ 4) ≤ g * Real.exp (r * (rise m (v τ) : ℕ) / m) :=
    H.line_step (rise_succ H.pos _) fun h ↦ ite_eq_left h
  have down : vertexWeight τ m r v * (b * Q ^ 4) ≤
      g * Real.exp (r * (fall m (v τ) : ℕ) / m) := by
    refine H.line_step ?_ fun h ↦ ite_eq_left h
    rcases Nat.eq_zero_or_pos (v τ : ℕ) with h0 | h0
    · rw [hj', h0, ite_eq_left rfl, ite_eq_left (Nat.zero_mod m)]
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt h0
      rw [zero_add] at ht
      rw [hj', ite_eq_right h0.ne', ht, Nat.add_sub_cancel, fall_pred H.pos]
  have hkey : ∀ l ∈ univ.erase f, linkSrc l = v ∨ linkDst l = v →
      linkKey v l ∈ univ.erase (linkKey v f) := fun l hl h ↦ mem_erase.2
    ⟨fun g ↦ (mem_erase.1 hl).1 (linkKey_injOn h hf g), mem_univ _⟩
  have hera := mul_prod_erase univ F (mem_univ (linkKey v f))
  rw [hFu] at hera
  by_cases hτ : f.val.2 = τ
  · by_cases hs : linkSrc f = v
    · have hd : linkDst f ≠ v := fun h ↦ linkSrc_ne_linkDst f (hs.trans h.symm)
      have hk : F (linkKey v f) = a := by simp only [F, linkKey, hτ, hs, decide_true, ite_true]
      rw [hk, mul_assoc] at hera
      have h2 := mul_left_cancel₀ (zero_lt_one.trans_le ha1.1).ne' hera
      refine (mul_le_mul_of_nonneg_left ((h1 _ hkey).trans_eq h2) hw0).trans ?_
      rw [arrival, ite_eq_left hτ, ite_eq_right hd]
      exact down
    · have hd := hf.resolve_left hs
      have hk : F (linkKey v f) = b := by
        simp only [F, linkKey, hτ, hs, decide_false, ite_true, Bool.false_eq_true, ite_false]
      rw [hk, mul_comm a b, mul_assoc] at hera
      have h2 := mul_left_cancel₀ (zero_lt_one.trans_le hb1.1).ne' hera
      refine (mul_le_mul_of_nonneg_left ((h1 _ hkey).trans_eq h2) hw0).trans ?_
      rw [arrival, ite_eq_left hτ, ite_eq_left hd]
      exact up
  · refine (mul_le_mul_of_nonneg_left ((h1 univ fun _ _ _ ↦ mem_univ _).trans_eq hFu) hw0).trans ?_
    rw [arrival, ite_eq_right hτ]
    have h2 := up.trans (H.line_mem _ (rise_le H.pos (v τ)).1).2
    have h3 := mul_le_mul h2 hb1.2 (zero_le_one.trans hb1.1) (zero_le_one.trans H.one_le_M)
    calc _ = vertexWeight τ m r v * (a * Q ^ 4) * b := by ring
      _ ≤ _ := h3
      _ = _ := by ring

/-- **The exponential moments of the cluster of a set of blocks.** -/
theorem sum_growth_le_pow (S : Finset (Fin 3 → ℕ)) :
    ∑ O, bernoulli (linkProb τ δ q) O * growth linkSrc linkDst (vertexWeight τ m r)
      (linkWeight τ u) (blocksVertices (n := n) τ m S) O ≤
        (Real.exp r ^ 8 * (g * Real.exp r) ^ 48 *
          (1 - q + q * u * (g * Real.exp r) ^ 2) ^ (24 * (m + 1))) ^ #S := by
  classical
  set U := blocksVertices (n := n) τ m S with hU
  set X := S.biUnion fun b ↦ ({x ∈ blockVertices (n := n) τ m b |
      (x τ : ℕ) = m * b τ ∨ (x τ : ℕ) = m * (b τ + 1)}) with hX
  set Q := 1 - q + q * u * (g * Real.exp r) ^ 2 with hQ
  set M := g * Real.exp r with hM
  have hQ1 : 1 ≤ Q := H.one_le_Q
  have hM1 : 1 ≤ M := H.one_le_M
  have hXc : #X ≤ 8 * #S := card_blocksEnds_le S
  have hUc : #U ≤ 4 * (m + 1) * #S := card_blocksVertices_le S
  refine (sum_growth_le (fun l ↦ (H.linkProb_mem l).1) H.one_le_linkWeight H.arrival_mem
    (fun l ↦ (H.linkProb_mem l).2) H.one_le_vertexWeight linkSrc_ne_linkDst H.mul_prod_le
      U).trans ?_
  -- the vertices
  have h1 : ∏ x ∈ U, vertexWeight τ m r x ≤ Real.exp r ^ (8 * #S) := by
    simp only [vertexWeight]
    rw [prod_ite, prod_const, prod_const_one, mul_one]
    refine pow_le_pow_right₀ (Real.one_le_exp H.r_nonneg)
      (le_trans (card_le_card fun x hx ↦ ?_) hXc)
    obtain ⟨hx, t, ht⟩ := mem_filter.1 hx
    obtain ⟨b, hb, hxb⟩ := mem_biUnion.1 hx
    refine mem_biUnion.2 ⟨b, hb, mem_filter.2 ⟨hxb, ?_⟩⟩
    have h2 := mem_blockVertices.1 hxb τ
    rw [blockSide, ite_eq_left rfl, ht] at h2
    have h3 := le_of_mul_le_mul_left h2.1 H.pos
    have h4 := le_of_mul_le_mul_left h2.2 H.pos
    rw [ht]
    rcases (show t = b τ ∨ t = b τ + 1 by omega) with h | h
    exacts [.inl (by rw [h]), .inr (by rw [h])]
  -- the links
  let P₁ : BoxLink n → Prop := fun l ↦ l.val.2 = τ ∧
    (linkSrc l ∈ U ∧ linkDst l ∉ U ∨ linkSrc l ∉ U ∧ linkDst l ∈ U)
  let P₂ : BoxLink n → Prop := fun l ↦ linkSrc l ∈ U ∨ linkDst l ∈ U
  have h2 : ∀ l, edgeFactor linkSrc linkDst (linkProb τ δ q) (linkWeight τ u) (arrival τ m g r) U l
      ≤ (if P₁ l then M else 1) * if P₂ l then Q else 1 := fun l ↦ by
    have hl : ∀ v, 1 - (1 - δ) + (1 - δ) * 1 * arrival τ m g r v l ≤ M ∨ l.val.2 ≠ τ := fun v ↦ by
      by_cases hτ : l.val.2 = τ
      · left
        rw [arrival, ite_eq_left hτ]
        have h3 : (if linkDst l = v then rise m (v τ) else fall m (v τ)) ≤ m := by
          split_ifs
          exacts [(rise_le H.pos _).1, (rise_le H.pos _).2]
        have h4 := (H.mix_mem (H.line_mem _ h3).1 (H.line_mem _ h3).2).2
        linarith
      · exact .inr hτ
    have hMQ : M ≤ M * Q := le_mul_of_one_le_right (zero_le_one.trans hM1) hQ1
    by_cases hτ : l.val.2 = τ
    · have hl := fun v ↦ (hl v).resolve_right (not_not.2 hτ)
      by_cases hs : linkSrc l ∈ U <;> by_cases ht : linkDst l ∈ U <;>
        simp only [edgeFactor, P₁, P₂, hs, ht, hτ, linkProb, linkWeight, ite_true, ite_false,
          not_true, not_false_eq_true, and_true, and_false, or_true, or_false, one_mul, mul_one,
          le_refl]
      · linarith
      · exact (le_of_eq (by ring)).trans ((hl _).trans hMQ)
      · exact (le_of_eq (by ring)).trans ((hl _).trans hMQ)
    · have h5 : 1 - q + q * u ≤ Q := by
        have h6 : 1 ≤ M ^ 2 := one_le_pow₀ hM1
        have h7 := mul_le_mul_of_nonneg_left h6
          (mul_nonneg H.q_nonneg (zero_le_one.trans H.one_le_u))
        rw [hQ]
        linarith
      by_cases hs : linkSrc l ∈ U <;> by_cases ht : linkDst l ∈ U <;>
        simp only [edgeFactor, P₁, P₂, hs, ht, hτ, linkProb, linkWeight, arrival, ite_true,
          ite_false, false_and, or_true, or_false, one_mul, le_refl]
      · exact h5
      · exact le_rfl
      · exact le_rfl
  have h3 : ∏ l, edgeFactor linkSrc linkDst (linkProb τ δ q) (linkWeight τ u) (arrival τ m g r) U l
      ≤ M ^ (48 * #S) * Q ^ (24 * (m + 1) * #S) := by
    refine (prod_le_prod₀ (fun l _ ↦ zero_le_one.trans (one_le_edgeFactor
      (fun l ↦ (H.linkProb_mem l).1) H.one_le_linkWeight H.arrival_mem _ l))
        fun l _ ↦ h2 l).trans ?_
    rw [prod_mul_distrib, prod_ite, prod_ite]
    simp only [prod_const, one_pow, mul_one]
    refine mul_le_mul (pow_le_pow_right₀ hM1 ?_) (pow_le_pow_right₀ hQ1 ?_)
      (pow_nonneg (zero_le_one.trans hQ1) _) (pow_nonneg (zero_le_one.trans hM1) _)
    · refine (card_links_le _ U X fun l hl ↦ ?_).trans
        ((Nat.mul_le_mul_left 6 hXc).trans_eq (by ring))
      obtain ⟨-, hτ, h⟩ := mem_filter.1 hl
      have e1 : ∀ i, i ≠ τ → linkDst l i = linkSrc l i := fun i hi ↦
        Function.update_of_ne (hτ ▸ hi) _ _
      have e2 : (linkDst l τ : ℕ) = linkSrc l τ + 1 := by
        subst hτ
        simp [linkDst, linkSrc, boxShift]
      rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact .inl ⟨h, mem_blocksEnds h h' e1 (.inl e2)⟩
      · exact .inr ⟨h, mem_blocksEnds h' h (fun i hi ↦ (e1 i hi).symm) (.inr e2)⟩
    · refine (card_links_le _ U U fun l hl ↦ ?_).trans
        ((Nat.mul_le_mul_left 6 hUc).trans_eq (by ring))
      by_cases hs : linkSrc l ∈ U
      · exact .inl ⟨hs, hs⟩
      · exact .inr ⟨hs, (mem_filter.1 hl).2.resolve_left hs⟩
  refine (mul_le_mul h1 h3 (prod_nonneg fun l _ ↦ zero_le_one.trans (one_le_edgeFactor
    (fun l ↦ (H.linkProb_mem l).1) H.one_le_linkWeight H.arrival_mem _ l))
      (pow_nonneg (Real.exp_nonneg r) _)).trans_eq ?_
  clear_value M Q
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  ring

end IsBound

/-! ### Blocks and links in space -/

/-- The weight of a cluster counts the ends of the units of time and the links in space. -/
theorem le_growth (r : ℝ) {u : ℝ} (hu : 1 ≤ u) (S : Finset (Fin 3 → ℕ))
    (O : Finset (BoxLink n)) :
    Real.exp r ^ #{x ∈ cluster linkSrc linkDst (blocksVertices τ m S) O | m ∣ (x τ : ℕ)} *
      u ^ #(spaceLinks τ m S O) ≤ growth linkSrc linkDst (vertexWeight τ m r) (linkWeight τ u)
        (blocksVertices τ m S) O := by
  classical
  rw [growth]
  have h1 : ∏ x ∈ cluster linkSrc linkDst (blocksVertices (n := n) τ m S) O, vertexWeight τ m r x =
      Real.exp r ^ #{x ∈ cluster linkSrc linkDst (blocksVertices τ m S) O | m ∣ (x τ : ℕ)} := by
    simp only [vertexWeight]
    rw [prod_ite, prod_const, prod_const_one, mul_one]
  rw [h1]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Real.exp_nonneg r) _)
  have h2 : u ^ #(spaceLinks τ m S O) = ∏ l ∈ spaceLinks τ m S O, linkWeight τ u l := by
    rw [← prod_const]
    exact prod_congr rfl fun l hl ↦ (ite_eq_right (mem_filter.1 hl).2.1).symm
  rw [h2]
  have h3 : ∀ l : BoxLink n, 1 ≤ linkWeight τ u l := fun l ↦ by
    unfold linkWeight
    split_ifs
    exacts [le_rfl, hu]
  exact prod_le_prod_of_subset_of_one_le₀ (fun l hl ↦ mem_filter.2
    ⟨(mem_filter.1 hl).1, .inl (mem_filter.1 hl).2.2⟩) (fun l _ ↦ zero_le_one.trans (h3 l))
      fun l _ _ ↦ h3 l

theorem IsBound.sum_exp_blocksMet_le {δ q g r κ : ℝ} (H : IsBound m δ q g r (Real.exp r))
    (hκ : 0 ≤ κ) (hκr : 16 * κ ≤ r) (S : Finset (Fin 3 → ℕ)) :
    ∑ O : Finset (BoxLink n), bernoulli (linkProb τ δ q) O * Real.exp (κ * #(blocksMet τ m S O)) ≤
      (Real.exp (27 * κ) * (Real.exp r ^ 8 * (g * Real.exp r) ^ 48 *
        (1 - q + q * Real.exp r * (g * Real.exp r) ^ 2) ^ (24 * (m + 1)))) ^ #S := by
  have h1 : ∀ O : Finset (BoxLink n), Real.exp (κ * #(blocksMet τ m S O)) ≤
      Real.exp (27 * κ) ^ #S * growth linkSrc linkDst (vertexWeight τ m r)
        (linkWeight τ (Real.exp r)) (blocksVertices τ m S) O := fun O ↦ by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_growth r H.one_le_u S O)
      (pow_nonneg (Real.exp_nonneg _) _))
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add,
      ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 : (#(blocksMet τ m S O) : ℝ) ≤ 27 * #S +
        (8 * #{x ∈ cluster linkSrc linkDst (blocksVertices τ m S) O | m ∣ (x τ : ℕ)} +
          16 * #(spaceLinks τ m S O)) := by exact_mod_cast card_blocksMet_le H.pos S O
    have h3 := mul_le_mul_of_nonneg_left h2 hκ
    have h4 : (0 : ℝ) ≤ #{x ∈ cluster linkSrc linkDst (blocksVertices (n := n) τ m S) O |
      m ∣ (x τ : ℕ)} := Nat.cast_nonneg _
    have h5 : (0 : ℝ) ≤ #(spaceLinks τ m S O) := Nat.cast_nonneg _
    have h6 := mul_le_mul_of_nonneg_right hκr h4
    have h7 := mul_le_mul_of_nonneg_right hκr h5
    have h8 := mul_nonneg hκ h4
    linarith
  calc _ ≤ ∑ O : Finset (BoxLink n), Real.exp (27 * κ) ^ #S * (bernoulli (linkProb τ δ q) O *
        growth linkSrc linkDst (vertexWeight τ m r) (linkWeight τ (Real.exp r))
          (blocksVertices τ m S) O) := sum_le_sum fun O _ ↦ by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (h1 O) (bernoulli_nonneg (fun l ↦ (H.linkProb_mem l).1)
          (fun l ↦ (H.linkProb_mem l).2) O)
    _ ≤ _ := by
        rw [← mul_sum, mul_pow (Real.exp (27 * κ))]
        exact mul_le_mul_of_nonneg_left (H.sum_growth_le_pow S)
          (pow_nonneg (Real.exp_nonneg _) _)

theorem IsBound.sum_spaceLinks_le {δ q g : ℝ} (H : IsBound m δ q g 0 2)
    (S : Finset (Fin 3 → ℕ)) :
    ∑ O : Finset (BoxLink n), (if (spaceLinks τ m S O).Nonempty then
      bernoulli (linkProb τ δ q) O else 0) ≤
        (g ^ 48 * (1 - q + q * 2 * g ^ 2) ^ (24 * (m + 1))) ^ #S - 1 := by
  have h1 := H.sum_growth_le_pow (n := n) (τ := τ) S
  simp only [Real.exp_zero, one_pow, one_mul, mul_one] at h1
  refine le_trans ?_ (sub_le_sub_right h1 1)
  rw [← sum_bernoulli (linkProb (n := n) τ δ q), ← sum_sub_distrib]
  refine sum_le_sum fun O _ ↦ ?_
  have h2 := bernoulli_nonneg (p := linkProb (n := n) τ δ q) (fun l ↦ (H.linkProb_mem l).1)
    (fun l ↦ (H.linkProb_mem l).2) O
  have h3 := le_growth (τ := τ) (m := m) 0 (one_le_two (α := ℝ)) S O
  rw [Real.exp_zero, one_pow, one_mul] at h3
  split_ifs with h
  · have h4 : (2 : ℝ) ≤ 2 ^ #(spaceLinks τ m S O) :=
      le_self_pow₀ one_le_two (card_pos.2 h).ne'
    have h5 := mul_le_mul_of_nonneg_left (h4.trans h3) h2
    linarith
  · have h4 : (1 : ℝ) ≤ 2 ^ #(spaceLinks τ m S O) := one_le_pow₀ one_le_two
    have h5 := mul_le_mul_of_nonneg_left (h4.trans h3) h2
    linarith

/-! ### The couplings -/

theorem div_le_tanh {y : ℝ} (hy : 0 ≤ y) : y / (1 + y) ≤ Real.tanh y := by
  have h1 := Real.add_one_le_exp y
  have h2 := Real.exp_pos y
  have h3 := Real.exp_pos (-y)
  have h4 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h5 := Real.add_one_le_exp (2 * y)
  have h6 : Real.exp (2 * y) = Real.exp y * Real.exp y := by rw [← Real.exp_add]; ring_nf
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, div_div_div_cancel_right₀ two_ne_zero,
    div_le_div_iff₀ (by linarith) (by linarith)]
  have h7 : (2 * y + 1) * Real.exp (-y) ≤ Real.exp y := by
    calc _ ≤ Real.exp (2 * y) * Real.exp (-y) := mul_le_mul_of_nonneg_right h5 h3.le
      _ = _ := by rw [h6, mul_assoc, h4, mul_one]
  linarith

/-- The factor of a link in space. -/
theorem space_le {lam D : ℝ} (hD : 0 ≤ D) (m : ℕ) :
    1 + (1 - Real.exp (-(2 * lam / m))) * D ≤ Real.exp (2 * lam * D / m) := by
  have h1 := Real.add_one_le_exp (-(2 * lam / m))
  have h2 := Real.add_one_le_exp (2 * lam * D / m)
  have h3 : (1 - Real.exp (-(2 * lam / m))) * D ≤ 2 * lam / m * D :=
    mul_le_mul_of_nonneg_right (by linarith) hD
  have h4 : 2 * lam / m * D = 2 * lam * D / m := by ring
  linarith

/-- **When the parameters are a bound**, for links in time that are closed with the probability
`tanh (J / m)` and links in space that are open with the probability `1 - exp (-2 λ / m)`. -/
theorem isBound_of {J lam g r u : ℝ} (hm : 0 < m) (hJ : 0 < J) (hl : 0 ≤ lam) (hg : 1 ≤ g)
    (hr : 0 ≤ r) (hu : 1 ≤ u)
    (h : g * (r + 8 * lam * (u * (g * Real.exp r) ^ 2 - 1)) * (1 + J / m) ≤ J * (g - 1)) :
    IsBound m (Real.tanh (J / m)) (1 - Real.exp (-(2 * lam / m))) g r u := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hy : 0 ≤ J / m := by positivity
  have hδ := div_le_tanh hy
  have hδ0 : 0 ≤ Real.tanh (J / m) := (by positivity : 0 ≤ J / m / (1 + J / m)).trans hδ
  have hδ1 : Real.tanh (J / m) ≤ 1 := (Real.tanh_lt_one _).le
  have hq : Real.exp (-(2 * lam / m)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hM : 1 ≤ g * Real.exp r := one_le_mul_of_one_le_of_one_le hg (Real.one_le_exp hr)
  refine ⟨hm, hδ0, hδ1, sub_nonneg.2 hq, sub_le_self _ (Real.exp_nonneg _), hg, hr, hu, ?_⟩
  set D := u * (g * Real.exp r) ^ 2 - 1 with hD
  have hD0 : 0 ≤ D := sub_nonneg.2 (one_le_mul_of_one_le_of_one_le hu (one_le_pow₀ hM))
  set s := r + 8 * lam * D with hs
  set δ := Real.tanh (J / m) with hδd
  have h1 : (1 - (1 - Real.exp (-(2 * lam / m))) + (1 - Real.exp (-(2 * lam / m))) * u *
      (g * Real.exp r) ^ 2) ^ 4 ≤ Real.exp (8 * lam * D / m) := by
    have h2 := space_le (lam := lam) hD0 m
    have h3 : 0 ≤ (1 - Real.exp (-(2 * lam / m))) * D := mul_nonneg (sub_nonneg.2 hq) hD0
    calc _ = (1 + (1 - Real.exp (-(2 * lam / m))) * D) ^ 4 := by rw [hD]; ring
      _ ≤ Real.exp (2 * lam * D / m) ^ 4 := pow_le_pow_left₀ (by linarith) h2 4
      _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have he : 1 ≤ Real.exp (r / m) := Real.one_le_exp (by positivity)
  have h4 : δ + (1 - δ) * (g * Real.exp (r / m)) ≤ (g - δ * (g - 1)) * Real.exp (r / m) := by
    have := mul_le_mul_of_nonneg_left he hδ0
    linarith
  have h5 : g - δ * (g - 1) ≤ g * Real.exp (-(s / m)) := by
    have h6 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(s / m))) (zero_le_one.trans hg)
    have h7 : g * (s / m) ≤ δ * (g - 1) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hδ (sub_nonneg.2 hg))
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      calc g * (s / m) * (1 + J / m) = g * s * (1 + J / m) / m := by ring
        _ ≤ J * (g - 1) / m := div_le_div_of_nonneg_right h hm'.le
        _ = _ := by ring
    linarith
  have h8 : 0 ≤ g - δ * (g - 1) := by nlinarith
  calc _ ≤ (g - δ * (g - 1)) * Real.exp (r / m) * Real.exp (8 * lam * D / m) :=
        mul_le_mul h4 h1 (by positivity) (by positivity)
    _ ≤ g * Real.exp (-(s / m)) * Real.exp (r / m) * Real.exp (8 * lam * D / m) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 (Real.exp_nonneg _))
          (Real.exp_nonneg _)
    _ = g := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add,
          show -(s / m) + (r / m + 8 * lam * D / m) = 0 by rw [hs]; ring, Real.exp_zero, mul_one]

/-- The factor of the links in space at a block is bounded uniformly in the time step. -/
theorem space_pow_le {lam D : ℝ} (hl : 0 ≤ lam) (hD : 0 ≤ D) (hm : 0 < m) :
    (1 + (1 - Real.exp (-(2 * lam / m))) * D) ^ (24 * (m + 1)) ≤ Real.exp (96 * lam * D) := by
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hq : Real.exp (-(2 * lam / m)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have h3 : 0 ≤ (1 - Real.exp (-(2 * lam / m))) * D := mul_nonneg (sub_nonneg.2 hq) hD
  refine (pow_le_pow_left₀ (by linarith) (space_le hD m) _).trans ?_
  rw [← Real.exp_natCast_mul]
  refine Real.exp_le_exp.2 ?_
  push_cast
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  have h4 : 0 ≤ lam * D := mul_nonneg hl hD
  nlinarith

/-- **Lemma 9 (i), exponential moments.** Let `16 λ₀ < J`. The number of the blocks that are met by
the clusters of a set `S` of blocks has an exponential moment that is bounded by `C ^ #S`,
uniformly in the box, in `0 ≤ λ ≤ λ₀` and in the number `m ≥ m₀` of steps for a unit of time. -/
theorem exists_blocksMet_moment {J lam₀ : ℝ} (hl₀ : 0 ≤ lam₀) (hJ : 16 * lam₀ < J) :
    ∃ κ > 0, ∃ C : ℝ, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ lam, 0 ≤ lam → lam ≤ lam₀ → ∀ (n : Fin 3 → ℕ)
      (τ : Fin 3) (S : Finset (Fin 3 → ℕ)),
      ∑ O : Finset (BoxLink n), bernoulli
        (linkProb τ (Real.tanh (J / m)) (1 - Real.exp (-(2 * lam / m)))) O *
          Real.exp (κ * #(blocksMet τ m S O)) ≤ C ^ #S := by
  have hJ0 : 0 < J := by linarith
  -- the bound for a line
  obtain ⟨x, hx0, hx⟩ : ∃ x > 0, (1 + x) * (0 + 8 * lam₀ * ((1 + x) ^ 2 - 1)) < J * x := by
    refine ⟨min 1 ((J - 16 * lam₀) / (4 * J)), lt_min one_pos (div_pos (by linarith) (by linarith)),
      ?_⟩
    set x := min 1 ((J - 16 * lam₀) / (4 * J)) with hx
    have h0 : 0 < x := lt_min one_pos (div_pos (by linarith) (by linarith))
    have h1 : x ≤ 1 := min_le_left _ _
    have h2 : x * (4 * J) ≤ J - 16 * lam₀ :=
      (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
    have h3 : (1 + x) * (8 * lam₀ * (2 + x)) < J := by
      have h4 : lam₀ * x ^ 2 ≤ lam₀ * x := mul_le_mul_of_nonneg_left (by nlinarith) hl₀
      have h5 : 16 * (lam₀ * x) ≤ J * x := by nlinarith
      nlinarith
    have h4 := mul_lt_mul_of_pos_right h3 h0
    linarith
  -- a small weight of the ends of the units of time
  let φ : ℝ → ℝ := fun r ↦ (1 + x) *
    (r + 8 * lam₀ * (Real.exp r * ((1 + x) * Real.exp r) ^ 2 - 1))
  have hφ : Continuous φ := by fun_prop
  have hφ0 : φ 0 < J * x := by
    simp only [φ, Real.exp_zero, mul_one, one_mul]
    exact hx
  obtain ⟨r, hr, hr0⟩ : ∃ r, φ r < J * x ∧ 0 < r := by
    have h1 := (hφ.tendsto 0).eventually (gt_mem_nhds hφ0)
    exact ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0))).exists
  -- many steps
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, ∀ m ≥ m₀, φ r * (1 + J / m) ≤ J * x := by
    have h1 : Filter.Tendsto (fun m : ℕ ↦ φ r * (1 + J / m)) Filter.atTop (nhds (φ r * (1 + 0))) :=
      ((tendsto_const_div_atTop_nhds_zero_nat J).const_add 1).const_mul _
    rw [add_zero, mul_one] at h1
    obtain ⟨m₀, h⟩ := Filter.eventually_atTop.1 (h1.eventually (gt_mem_nhds hr))
    exact ⟨m₀, fun m hm ↦ (h m hm).le⟩
  set M := (1 + x) * Real.exp r with hM
  set D := Real.exp r * M ^ 2 - 1 with hD
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp hr0.le)
  have hD0 : 0 ≤ D :=
    sub_nonneg.2 (one_le_mul_of_one_le_of_one_le (Real.one_le_exp hr0.le) (one_le_pow₀ hM1))
  refine ⟨r / 16, by positivity, Real.exp (27 * (r / 16)) * (Real.exp r ^ 8 * M ^ 48 *
    Real.exp (96 * lam₀ * D)), max m₀ 1, fun m hm lam hl hll n τ S ↦ ?_⟩
  have hm1 : 0 < m := (le_max_right m₀ 1).trans hm
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm1
  have H : IsBound m (Real.tanh (J / m)) (1 - Real.exp (-(2 * lam / m))) (1 + x) r
      (Real.exp r) := by
    refine isBound_of hm1 hJ0 hl (by linarith) hr0.le (Real.one_le_exp hr0.le) ?_
    rw [add_sub_cancel_left]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hll (by norm_num)) hD0) r)
        (by linarith)) (by positivity)) (hm₀ m ((le_max_left m₀ 1).trans hm))
  refine (H.sum_exp_blocksMet_le (κ := r / 16) (by positivity) (by linarith) S).trans ?_
  have hQ := H.one_le_Q
  refine pow_le_pow_left₀ (by positivity) ?_ _
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  have h1 := space_pow_le hl hD0 hm1
  refine le_trans (le_of_eq ?_) (h1.trans (Real.exp_le_exp.2 ?_))
  · congr 1
    rw [hD]
    ring
  · exact mul_le_mul_of_nonneg_right (by linarith) hD0

/-- The case of few links in space. -/
theorem sum_spaceLinks_le_exp {J lam : ℝ} (hJ : 0 < J) (hl : 0 ≤ lam) {m : ℕ} (hm : 0 < m)
    (hmJ : 4 * J ≤ m) (n : Fin 3 → ℕ) (τ : Fin 3) (S : Finset (Fin 3 → ℕ))
    (h : 768 * (lam / J) ≤ 1) :
    ∑ O : Finset (BoxLink n), (if (spaceLinks τ m S O).Nonempty then bernoulli
      (linkProb τ (Real.tanh (J / m)) (1 - Real.exp (-(2 * lam / m)))) O else 0) ≤
        Real.exp (768 * lam * (1 + 1 / J) * #S) - 1 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hlJ : 0 ≤ lam / J := by positivity
  set x := 16 * (lam / J) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 16 := by linarith
  have hJx : J * x = 16 * lam := by rw [hx]; field_simp
  set D := 2 * (1 + x) ^ 2 - 1 with hD
  have hD0 : 0 ≤ D := by nlinarith
  have hD1 : D ≤ 1.26 := by nlinarith
  have H : IsBound m (Real.tanh (J / m)) (1 - Real.exp (-(2 * lam / m))) (1 + x) 0 2 := by
    refine isBound_of hm hJ hl (by linarith) le_rfl one_le_two ?_
    rw [Real.exp_zero, mul_one, ← hD, add_sub_cancel_left, zero_add, hJx]
    have h1 : 1 + J / m ≤ 5 / 4 := by
      have : J / m ≤ 1 / 4 := by rw [div_le_iff₀ hm']; linarith
      linarith
    have h2 : (1 + x) * D ≤ 1.34 := by nlinarith
    have h3 : (1 + x) * D * (1 + J / m) ≤ 1.34 * (5 / 4) :=
      mul_le_mul h2 h1 (by positivity) (by norm_num)
    calc _ = 8 * lam * ((1 + x) * D * (1 + J / m)) := by ring
      _ ≤ 8 * lam * (1.34 * (5 / 4)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ _ := by linarith
  refine (H.sum_spaceLinks_le S).trans (sub_le_sub_right ?_ 1)
  have h1 := space_pow_le hl hD0 hm
  have h2 : (1 + x) ^ 48 ≤ Real.exp (48 * x) := by
    have := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) 48
    rw [← Real.exp_natCast_mul] at this
    push_cast at this
    rwa [add_comm x 1] at this
  have h4 : 1 - (1 - Real.exp (-(2 * lam / m))) + (1 - Real.exp (-(2 * lam / m))) * 2 *
      (1 + x) ^ 2 = 1 + (1 - Real.exp (-(2 * lam / m))) * D := by rw [hD]; ring
  have h5 : 1 ≤ 1 + (1 - Real.exp (-(2 * lam / m))) * D := by
    have := H.q_nonneg
    have := mul_nonneg this hD0
    linarith
  rw [h4]
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul h2 h1 (by positivity)
    (Real.exp_nonneg _)) _).trans ?_
  rw [← Real.exp_add, ← Real.exp_natCast_mul]
  refine Real.exp_le_exp.2 ?_
  rw [mul_comm (#S : ℝ)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h6 : 96 * lam * D ≤ 96 * lam * 1.26 := mul_le_mul_of_nonneg_left hD1 (by positivity)
  have h7 : 768 * lam * (1 + 1 / J) = 768 * (lam / J) + 768 * lam := by ring
  rw [h7, hx]
  linarith
/-- **Lemma 9 (i), links in space.** The probability that the cluster of a set `S` of blocks
contains an open link in space is at most `1536 λ (1 + 1 / J) #S`, for all `λ ≥ 0`, all boxes and
all numbers `m ≥ 4 J` of steps for a unit of time. -/
theorem sum_spaceLinks_nonempty_le {J lam : ℝ} (hJ : 0 < J) (hl : 0 ≤ lam) {m : ℕ} (hm : 0 < m)
    (hmJ : 4 * J ≤ m) (n : Fin 3 → ℕ) (τ : Fin 3) {S : Finset (Fin 3 → ℕ)} (hS : S.Nonempty) :
    ∑ O : Finset (BoxLink n), (if (spaceLinks τ m S O).Nonempty then bernoulli
      (linkProb τ (Real.tanh (J / m)) (1 - Real.exp (-(2 * lam / m)))) O else 0) ≤
        1536 * lam * (1 + 1 / J) * #S := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hS1 : (1 : ℝ) ≤ #S := Nat.one_le_cast.2 (card_pos.2 hS)
  have hlJ : 0 ≤ lam / J := by positivity
  set y := 768 * lam * (1 + 1 / J) * #S with hy
  have hy0 : 0 ≤ y := by positivity
  have hyJ : 768 * (lam / J) ≤ y := by
    have h1 : 768 * (lam / J) ≤ 768 * lam * (1 + 1 / J) := by
      have : 768 * lam * (1 + 1 / J) = 768 * (lam / J) + 768 * lam := by ring
      linarith
    exact h1.trans (le_mul_of_one_le_right (by positivity) hS1)
  have hgoal : 1536 * lam * (1 + 1 / J) * #S = 2 * y := by rw [hy]; ring
  rw [hgoal]
  by_cases hy1 : 1 < y
  · -- a probability is at most one
    have hq : Real.exp (-(2 * lam / m)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have hδ0 : 0 ≤ Real.tanh (J / m) :=
      (by positivity : 0 ≤ J / m / (1 + J / m)).trans (div_le_tanh (by positivity))
    have hp : ∀ l : BoxLink n,
        0 ≤ linkProb τ (Real.tanh (J / m)) (1 - Real.exp (-(2 * lam / m))) l ∧
          linkProb τ (Real.tanh (J / m)) (1 - Real.exp (-(2 * lam / m))) l ≤ 1 := fun l ↦ by
      have := (Real.tanh_lt_one (J / m)).le
      have := Real.exp_nonneg (-(2 * lam / m))
      unfold linkProb
      split_ifs <;> constructor <;> linarith
    refine le_trans ?_ (show (1 : ℝ) ≤ 2 * y from one_le_two.trans (by linarith only [hy1]))
    refine le_trans (sum_le_sum fun O _ ↦ ?_) (sum_bernoulli
      (linkProb (n := n) τ (Real.tanh (J / m)) (1 - Real.exp (-(2 * lam / m))))).le
    split_ifs
    exacts [le_rfl, bernoulli_nonneg (fun l ↦ (hp l).1) (fun l ↦ (hp l).2) O]
  · have hy1 := not_lt.1 hy1
    refine (sum_spaceLinks_le_exp hJ hl hm hmJ n τ S (hyJ.trans hy1)).trans ?_
    rw [← hy]
    have h8 := Real.abs_exp_sub_one_sub_id_le (x := y) (by rwa [abs_of_nonneg hy0])
    have h9 := (abs_le.1 h8).2
    nlinarith

end LGT.CubicCells
