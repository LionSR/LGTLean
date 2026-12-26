/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecificLimits.Normed
import LGTLean.Net.BadShell
import LGTLean.Net.BoxLinkSteps

/-!
# Blocks of a box, and the steps of a chain by clusters of links

The data for `LGT.Clusters.IsBad` (`LGTLean/Net/BadShell.lean`) in the box of
`LGTLean/Net/CubicCells.lean`, with `m` steps in the direction `τ` for a unit of time.

* `LGT.CubicCells.Block n` — blocks, with the distance `LGT.CubicCells.blockDist`;
  `LGT.CubicCells.vertexBlock` and `LGT.CubicCells.cubeBlock` — the block of a vertex and of a cube.
* `LGT.CubicCells.plaqEnds`, `LGT.CubicCells.blockCubes`, `LGT.CubicCells.plaqBlocks` — the closed
  plaquettes as bonds between cubes, the cubes in a block, and the blocks of the cubes at a set of
  plaquettes. These are `S₁`, `b` and `T`.
* `LGT.CubicCells.spaceLinkSet`, `LGT.CubicCells.hullBlocks`, `LGT.CubicCells.IsLong` — the links in
  space, the blocks in the hull of a set of links, and sets of links with two vertices at a distance
  of at least `w`. These are `L`, `H` and `Long`; `S₂` is `LGT.CubicCells.linkEnds`.

Results, for every set of allowed links and uniformly in the box and in `m`:

* `LGT.CubicCells.sum_hull_step_le` — **the hull of the cluster of a link `ℓ` in space contains the
  blocks `y` and `z` with a probability of at most
  `c ℓ e^{-κ/2 (d(y, ρ ℓ) + d(ρ ℓ, z))}`**, `c ℓ = 6 q e^{3κ}`, `ρ ℓ` the block of `ℓ`.
* `LGT.CubicCells.sum_stepWeight_le` — the sum of `c ℓ` over the links of a block is at most
  `24 s e^{3κ}`.
* `LGT.CubicCells.sum_exp_blockDist_le` — the sum of `e^{-a d(x, y)}` over all blocks `y` is at most
  `(2 / (1 - e^{-a/3}))³`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Clusters

noncomputable section

namespace LGT.CubicCells

variable {n : Fin 3 → ℕ} {τ : Fin 3} {m : ℕ}

/-! ### Blocks -/

/-- The blocks, with room for all of them; a block is given by its lowest corner. -/
abbrev Block (n : Fin 3 → ℕ) := (i : Fin 3) → Fin (n i + 1)

/-- The coordinates of a block. -/
def blockPos (b : Block n) (i : Fin 3) : ℝ := ((b i : ℕ) : ℝ)

/-- The maximum distance of two blocks. -/
def blockDist (b b' : Block n) : ℝ := dist (blockPos b) (blockPos b')

theorem blockDist_triangle (x y z : Block n) : blockDist x z ≤ blockDist x y + blockDist y z :=
  dist_triangle _ _ _

theorem blockDist_self (x : Block n) : blockDist x x = 0 := dist_self _

theorem blockDist_comm (x y : Block n) : blockDist x y = blockDist y x := dist_comm _ _

variable (τ m) in
/-- The block of a vertex. -/
def vertexBlock (x : BoxVertex n) : Block n := fun i ↦
  ⟨(x i : ℕ) / blockSide τ m i, (Nat.div_le_self _ _).trans_lt (x i).isLt⟩

variable (τ m) in
/-- The block of a cube. -/
def cubeBlock (c : BoxCube n) : Block n := fun i ↦
  ⟨(c i : ℕ) / blockSide τ m i,
    (Nat.div_le_self _ _).trans_lt ((c i).isLt.trans (Nat.lt_succ_self _))⟩

/-- A vertex is in its block. -/
theorem vertexPos_mem (hm : 0 < m) (x : BoxVertex n) (i : Fin 3) :
    blockPos (vertexBlock τ m x) i ≤ vertexPos τ m x i ∧
      vertexPos τ m x i < blockPos (vertexBlock τ m x) i + 1 := by
  have h0 := blockSide_pos (τ := τ) hm i
  have h0' : (0 : ℝ) < blockSide τ m i := Nat.cast_pos.2 h0
  constructor
  · exact Nat.cast_div_le
  · rw [vertexPos, div_lt_iff₀ h0']
    have h1 := Nat.lt_mul_of_div_lt (Nat.lt_succ_self ((x i : ℕ) / blockSide τ m i)) h0
    change ((x i : ℕ) : ℝ) < (((x i : ℕ) / blockSide τ m i : ℕ) + 1 : ℝ) * _
    calc ((x i : ℕ) : ℝ) < ((blockSide τ m i * ((x i : ℕ) / blockSide τ m i).succ : ℕ) : ℝ) := by
          exact_mod_cast h1.trans_eq (mul_comm _ _)
      _ = _ := by push_cast; ring

/-! ### The closed plaquettes -/

open scoped Classical in
/-- The two cubes at a plaquette. -/
def plaqEnds (p : BoxPlaq n) : Finset (Option (BoxCube n)) := {plaqSrc p, plaqDst p}

open scoped Classical in
variable (τ m) in
/-- The cubes in a block. -/
def blockCubes (b : Block n) : Finset (Option (BoxCube n)) :=
  univ.filter fun q ↦ ∃ c, q = some c ∧ cubeBlock τ m c = b

variable (τ m) in
/-- The blocks of the cubes at a set of plaquettes. -/
def plaqBlocks (K : Finset (BoxPlaq n)) : Set (Block n) :=
  {b | ∃ p ∈ K, ∃ c, some c ∈ plaqEnds p ∧ cubeBlock τ m c = b}

theorem plaqBlocks_empty : plaqBlocks τ m (∅ : Finset (BoxPlaq n)) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, hp, _⟩ ↦ notMem_empty _ hp

theorem plaqBlocks_mono : Monotone (plaqBlocks (n := n) τ m) := fun _ _ h _ ⟨p, hp, h1⟩ ↦
  ⟨p, h hp, h1⟩

/-! ### The open links -/

/-- The links in space. -/
def spaceLinkSet (n : Fin 3 → ℕ) (τ : Fin 3) : Set (BoxLink n) := {l | l.val.2 ≠ τ}

/-- `x` is a vertex of one of the links. -/
def IsEnd (K : Finset (BoxLink n)) (x : BoxVertex n) : Prop := ∃ l ∈ K, x ∈ linkEnds l

variable (τ m) in
/-- The blocks in the hull of a set of links, with one more block below in every direction: a
plaquette of the hull has a side there. -/
def hullBlocks (K : Finset (BoxLink n)) : Set (Block n) :=
  {b | ∀ i, (∃ x, IsEnd K x ∧ (vertexBlock τ m x i : ℕ) ≤ b i + 1) ∧
    ∃ x, IsEnd K x ∧ (b i : ℕ) ≤ vertexBlock τ m x i}

variable (τ m) in
/-- The set of links has two vertices at a distance of at least `w`. -/
def IsLong (w : ℝ) (K : Finset (BoxLink n)) : Prop :=
  ∃ x y, IsEnd K x ∧ IsEnd K y ∧ w ≤ dist (vertexPos τ m x) (vertexPos τ m y)

theorem IsEnd.mono {K K' : Finset (BoxLink n)} (h : K ⊆ K') {x : BoxVertex n} (hx : IsEnd K x) :
    IsEnd K' x := by
  obtain ⟨l, hl, h1⟩ := hx
  exact ⟨l, h hl, h1⟩

theorem hullBlocks_mono : Monotone (hullBlocks (n := n) τ m) := fun _ _ h _ hb i ↦ by
  obtain ⟨⟨x, hx, h1⟩, y, hy, h2⟩ := hb i
  exact ⟨⟨x, hx.mono h, h1⟩, y, hy.mono h, h2⟩

theorem IsLong.mono {w : ℝ} (K K' : Finset (BoxLink n)) (h : K ⊆ K') (hK : IsLong τ m w K) :
    IsLong τ m w K' := by
  obtain ⟨x, y, hx, hy, h1⟩ := hK
  exact ⟨x, y, hx.mono h, hy.mono h, h1⟩

/-- The vertices of a cluster are connected. -/
theorem reach_of_isEnd {O : Finset (BoxLink n)} {b : Finset (BoxVertex n)} {x : BoxVertex n}
    (h : IsEnd (cluster linkEnds O b) x) : Reach linkEnds O b x := by
  obtain ⟨l, hl, hx⟩ := h
  obtain ⟨h1, v, hv, h2⟩ := mem_cluster.1 hl
  exact .step h2 h1 hv hx

/-- **A block in the hull is not farther away than a vertex**, up to two blocks. -/
theorem exists_far_vertex (hm : 0 < m) {K : Finset (BoxLink n)} {b : Block n}
    (hb : b ∈ hullBlocks τ m K) (u : BoxVertex n) :
    ∃ x, IsEnd K x ∧ blockDist b (vertexBlock τ m u) - 2 ≤
      dist (vertexPos τ m u) (vertexPos τ m x) := by
  -- the coordinate with the largest difference
  obtain ⟨i, -, hi⟩ := exists_max_image univ
    (fun i ↦ dist (blockPos b i) (blockPos (vertexBlock τ m u) i)) univ_nonempty
  have h1 : blockDist b (vertexBlock τ m u) ≤
      dist (blockPos b i) (blockPos (vertexBlock τ m u) i) :=
    (dist_pi_le_iff dist_nonneg).2 fun j ↦ hi j (mem_univ j)
  obtain ⟨⟨x, hx, hxb⟩, y, hy, hyb⟩ := hb i
  have hu := vertexPos_mem (τ := τ) hm u i
  have hxb' : blockPos (vertexBlock τ m x) i ≤ blockPos b i + 1 := by
    unfold blockPos; exact_mod_cast hxb
  have hyb' : blockPos b i ≤ blockPos (vertexBlock τ m y) i := Nat.cast_le.2 hyb
  have hx' := vertexPos_mem (τ := τ) hm x i
  have hy' := vertexPos_mem (τ := τ) hm y i
  rw [Real.dist_eq] at h1
  rcases le_total (blockPos (vertexBlock τ m u) i) (blockPos b i) with h2 | h2
  · refine ⟨y, hy, ?_⟩
    have h3 := dist_le_pi_dist (vertexPos τ m u) (vertexPos τ m y) i
    rw [Real.dist_eq, abs_sub_comm] at h3
    rw [abs_of_nonneg (sub_nonneg.2 h2)] at h1
    have h4 := le_abs_self (vertexPos τ m y i - vertexPos τ m u i)
    linarith
  · refine ⟨x, hx, ?_⟩
    have h3 := dist_le_pi_dist (vertexPos τ m u) (vertexPos τ m x) i
    rw [Real.dist_eq] at h3
    rw [abs_of_nonpos (sub_nonpos.2 h2)] at h1
    have h4 := le_abs_self (vertexPos τ m u i - vertexPos τ m x i)
    linarith

/-! ### The steps by clusters of links -/

/-- The block of a link. -/
def linkBlock (τ : Fin 3) (m : ℕ) (l : BoxLink n) : Block n := vertexBlock τ m (linkSrc l)

/-- The weight of a link in the bound for a step. -/
def stepWeight (τ : Fin 3) (κ q : ℝ) (l : BoxLink n) : ℝ :=
  if l.val.2 = τ then 0 else 6 * q * Real.exp (3 * κ)

theorem stepWeight_nonneg {κ q : ℝ} (hq : 0 ≤ q) (l : BoxLink n) : 0 ≤ stepWeight τ κ q l := by
  unfold stepWeight
  split_ifs
  exacts [le_rfl, by positivity]

theorem linkOdds_nonneg {δ q : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hq : 0 ≤ q) (hq1 : q < 1)
    (l : BoxLink n) : 0 ≤ linkOdds τ δ q l :=
  div_nonneg (linkProb_nonneg' hδ1 hq l) (by linarith [linkProb_lt_one (τ := τ) hδ hq1 l])

open scoped Classical in
/-- **A step by the hull of a cluster of links.** This is the hypothesis `hg₂` of
`LGT.Clusters.sum_isBad_le`. -/
theorem sum_hull_step_le (hm : 0 < m) {J s κ q : ℝ} (hJ : 0 < J) (hs : 0 ≤ s) (hκ : 0 ≤ κ)
    (hκJ : κ ≤ J) (hq : 0 ≤ q) (hq1 : q < 1) (hqs : q ≤ 2 * (1 / m * s))
    (hsmall : 24 * (Real.exp κ * s) * (1 + (J - κ)) ≤ J - κ) (y : Block n) (ℓ : BoxLink n)
    (z : Block n) (D : Finset (BoxLink n)) :
    ∑ O ∈ D.powerset with Meets linkEnds (linkEnds ℓ) (fun K ↦ ℓ ∈ K ∧ ℓ ∈ spaceLinkSet n τ ∧
        y ∈ hullBlocks τ m K ∧ z ∈ hullBlocks τ m K) (cluster linkEnds O (linkEnds ℓ)),
      oddsWeight (linkOdds τ (Real.tanh (1 / m * J)) q) O ≤
      stepWeight τ κ q ℓ * Real.exp (-(κ / 2 * (blockDist y (linkBlock τ m ℓ) +
        blockDist (linkBlock τ m ℓ) z))) *
        ∑ O ∈ D.powerset, oddsWeight (linkOdds τ (Real.tanh (1 / m * J)) q) O := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hδ : 0 < Real.tanh (1 / m * J) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.cosh_pos _)
  have hw := oddsWeight_nonneg (linkOdds_nonneg (n := n) (τ := τ) hδ (Real.tanh_lt_one _).le hq hq1)
  by_cases hℓ : ℓ.val.2 = τ
  · rw [sum_eq_zero fun O hO ↦ ?_, stepWeight, ite_eq_left hℓ, zero_mul, zero_mul]
    obtain ⟨-, v, -, -, h1, -⟩ := mem_filter.1 hO
    exact absurd hℓ h1
  set R : ℝ := (blockDist y (linkBlock τ m ℓ) + blockDist (linkBlock τ m ℓ) z) / 2 - 2 with hR
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun O hO ↦ ?_) fun O _ _ ↦ hw O)
    ((sum_link_reach_le hm hJ hs hκ hκJ hq hq1 hqs hsmall D hℓ R).trans (le_of_eq ?_))
  · obtain ⟨h0, v, hv, h1, -, h2, h3⟩ := mem_filter.1 hO
    rw [cluster_cluster_of_mem hv] at h1 h2 h3
    obtain ⟨x, hx, hx'⟩ := exists_far_vertex hm h2 (linkSrc ℓ)
    obtain ⟨x', hx₁, hx₁'⟩ := exists_far_vertex hm h3 (linkSrc ℓ)
    refine mem_filter.2 ⟨h0, (mem_cluster.1 h1).1, ?_⟩
    have h4 : blockDist z (vertexBlock τ m (linkSrc ℓ)) = blockDist (linkBlock τ m ℓ) z :=
      blockDist_comm _ _
    have h5 : blockDist y (vertexBlock τ m (linkSrc ℓ)) = blockDist y (linkBlock τ m ℓ) := rfl
    rw [h5] at hx'
    rw [h4] at hx₁'
    rcases le_total (blockDist y (linkBlock τ m ℓ)) (blockDist (linkBlock τ m ℓ) z) with h | h
    · exact ⟨x', by rw [Set.mem_ofPred_eq]; linarith, (Reach.start hv).trans (reach_of_isEnd hx₁)⟩
    · exact ⟨x, by rw [Set.mem_ofPred_eq]; linarith, (Reach.start hv).trans (reach_of_isEnd hx)⟩
  · rw [stepWeight, ite_eq_right hℓ, mul_assoc (6 * q) (Real.exp (3 * κ)), ← Real.exp_add]
    congr 3
    rw [hR]
    ring

/-- The number of the links in space in a block. -/
theorem card_blockLinks_le (hm : 0 < m) (u : Block n) :
    ((univ : Finset (BoxLink n)).filter fun l ↦
      linkBlock τ m l = u ∧ l.val.2 ≠ τ).card ≤ 2 * m := by
  have h1 := card_le_card_of_injOn (s := (univ : Finset (BoxLink n)).filter fun l ↦
      linkBlock τ m l = u ∧ l.val.2 ≠ τ) (t := (univ.erase τ : Finset (Fin 3)) ×ˢ range m)
    (fun l ↦ (l.val.2, (l.val.1 τ : ℕ) % m))
    (fun l hl ↦ mem_coe.2 (mem_product.2 ⟨mem_erase.2 ⟨(mem_filter.1 hl).2.2, mem_univ _⟩,
      mem_range.2 (Nat.mod_lt _ hm)⟩)) fun l hl l' hl' h ↦ by
      have h2 := (mem_filter.1 hl).2.1
      have h3 := (mem_filter.1 hl').2.1
      obtain ⟨h4, h5⟩ := Prod.mk.inj h
      refine Subtype.ext (Prod.ext (funext fun i ↦ Fin.ext ?_) h4)
      have h6 : (l.val.1 i : ℕ) / blockSide τ m i = (l'.val.1 i : ℕ) / blockSide τ m i := by
        have := congrArg (fun b : Block n ↦ (b i : ℕ)) (h2.trans h3.symm)
        exact this
      by_cases hi : i = τ
      · subst hi
        rw [blockSide, ite_eq_left rfl] at h6
        rw [← Nat.div_add_mod (l.val.1 i : ℕ) m, ← Nat.div_add_mod (l'.val.1 i : ℕ) m, h6, h5]
      · rwa [blockSide, ite_eq_right hi, Nat.div_one, Nat.div_one] at h6
  rwa [card_product, card_erase_of_mem (mem_univ τ), card_univ, Fintype.card_fin, card_range] at h1

/-- **The sum of the weights over the links of a block.** This is the hypothesis `hε`. -/
theorem sum_stepWeight_le (hm : 0 < m) {s κ q : ℝ} (hq : 0 ≤ q) (hqs : q ≤ 2 * (1 / m * s))
    (u : Block n) : ∑ l with linkBlock τ m l = u, stepWeight τ κ q l ≤
      24 * s * Real.exp (3 * κ) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 : ∑ l with linkBlock τ m l = u, stepWeight τ κ q l =
      ∑ l : BoxLink n with linkBlock τ m l = u ∧ l.val.2 ≠ τ, 6 * q * Real.exp (3 * κ) := by
    rw [← filter_filter, sum_filter (s := univ.filter _)]
    exact sum_congr rfl fun l _ ↦ by unfold stepWeight; split_ifs <;> simp_all
  rw [h1, sum_const, nsmul_eq_mul]
  have h2 := card_blockLinks_le (τ := τ) hm u
  have h3 : (((univ : Finset (BoxLink n)).filter fun l ↦
      linkBlock τ m l = u ∧ l.val.2 ≠ τ).card : ℝ) ≤ 2 * m := by exact_mod_cast h2
  calc _ ≤ 2 * (m : ℝ) * (6 * (2 * (1 / m * s)) * Real.exp (3 * κ)) :=
        mul_le_mul h3 (by gcongr) (by positivity) (by positivity)
    _ = _ := by field_simp; ring

/-! ### The sum over the blocks -/

/-- The sum over a line. -/
theorem sum_exp_abs_le {a : ℝ} (ha : 0 < a) (N : ℕ) (x : Fin N) :
    ∑ y : Fin N, Real.exp (-(a * |((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)|)) ≤ 2 / (1 - Real.exp (-a)) := by
  have hr0 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
  have hr1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hgeom : ∀ A : Finset ℕ, ∑ k ∈ A, Real.exp (-a) ^ k ≤ (1 - Real.exp (-a))⁻¹ := fun A ↦
    ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum A fun k _ ↦ pow_nonneg hr0 k).trans
      (tsum_geometric_of_lt_one hr0 hr1).le
  have hterm : ∀ y : Fin N, Real.exp (-(a * |((x : ℕ) : ℝ) - ((y : ℕ) : ℝ)|)) =
      Real.exp (-a) ^ ((x : ℕ) - (y : ℕ) + ((y : ℕ) - (x : ℕ))) := fun y ↦ by
    rw [← Real.exp_natCast_mul]
    congr 1
    rcases le_total (x : ℕ) (y : ℕ) with h | h
    · have h' : ((x : ℕ) : ℝ) ≤ (y : ℕ) := by exact_mod_cast h
      rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.2 h')]
      ring
    · have h' : ((y : ℕ) : ℝ) ≤ (x : ℕ) := by exact_mod_cast h
      rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.2 h')]
      ring
  simp only [hterm]
  rw [← sum_filter_add_sum_filter_not univ fun y : Fin N ↦ (x : ℕ) ≤ (y : ℕ)]
  have h1 : ∑ y ∈ univ.filter (fun y : Fin N ↦ (x : ℕ) ≤ (y : ℕ)),
      Real.exp (-a) ^ ((x : ℕ) - (y : ℕ) + ((y : ℕ) - (x : ℕ))) ≤ (1 - Real.exp (-a))⁻¹ := by
    refine le_trans (le_of_eq ?_) (hgeom (image (fun y : Fin N ↦ (y : ℕ) - (x : ℕ))
      (univ.filter fun y : Fin N ↦ (x : ℕ) ≤ (y : ℕ))))
    rw [sum_image fun y hy y' hy' h ↦ Fin.ext (by
      have := (mem_filter.1 hy).2; have := (mem_filter.1 hy').2; omega)]
    exact sum_congr rfl fun y hy ↦ by
      rw [Nat.sub_eq_zero_of_le (mem_filter.1 hy).2, zero_add]
  have h2 : ∑ y ∈ univ.filter (fun y : Fin N ↦ ¬(x : ℕ) ≤ (y : ℕ)),
      Real.exp (-a) ^ ((x : ℕ) - (y : ℕ) + ((y : ℕ) - (x : ℕ))) ≤ (1 - Real.exp (-a))⁻¹ := by
    refine le_trans (le_of_eq ?_) (hgeom (image (fun y : Fin N ↦ (x : ℕ) - (y : ℕ))
      (univ.filter fun y : Fin N ↦ ¬(x : ℕ) ≤ (y : ℕ))))
    rw [sum_image fun y hy y' hy' h ↦ Fin.ext (by
      have := (mem_filter.1 hy).2; have := (mem_filter.1 hy').2; omega)]
    exact sum_congr rfl fun y hy ↦ by
      rw [Nat.sub_eq_zero_of_le (not_le.1 (mem_filter.1 hy).2).le, add_zero]
  rw [div_eq_mul_inv, two_mul]
  exact add_le_add h1 h2

/-- **The sum over all blocks.** This is the hypothesis `hM`. -/
theorem sum_exp_blockDist_le {a : ℝ} (ha : 0 < a) (x : Block n) :
    ∑ y, Real.exp (-(a * blockDist x y)) ≤ (2 / (1 - Real.exp (-(a / 3)))) ^ 3 := by
  have h1 : ∀ y : Block n, Real.exp (-(a * blockDist x y)) ≤
      ∏ i, Real.exp (-(a / 3 * |((x i : ℕ) : ℝ) - ((y i : ℕ) : ℝ)|)) := fun y ↦ by
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.2 ?_
    have h2 : ∀ i, a / 3 * |((x i : ℕ) : ℝ) - ((y i : ℕ) : ℝ)| ≤ a / 3 * blockDist x y := fun i ↦ by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have := dist_le_pi_dist (blockPos x) (blockPos y) i
      rwa [Real.dist_eq] at this
    rw [Fin.sum_univ_three]
    linarith [h2 0, h2 1, h2 2]
  calc _ ≤ ∑ y : Block n, ∏ i, Real.exp (-(a / 3 * |((x i : ℕ) : ℝ) - ((y i : ℕ) : ℝ)|)) :=
        sum_le_sum fun y _ ↦ h1 y
    _ = ∏ i, ∑ k : Fin (n i + 1), Real.exp (-(a / 3 * |((x i : ℕ) : ℝ) - ((k : ℕ) : ℝ)|)) :=
        (Fintype.prod_sum fun i (k : Fin (n i + 1)) ↦
          Real.exp (-(a / 3 * |((x i : ℕ) : ℝ) - ((k : ℕ) : ℝ)|))).symm
    _ ≤ ∏ _i : Fin 3, 2 / (1 - Real.exp (-(a / 3))) :=
        prod_le_prod₀ (fun i _ ↦ sum_nonneg fun k _ ↦ (Real.exp_pos _).le)
          fun i _ ↦ sum_exp_abs_le (by linarith) _ _
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

end LGT.CubicCells

end
