/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.StrictConfinement.StrongFragmentation
import LGTLean.Models.TileChain.Fragments

/-!
# The largest fragment of the tile chain

For the open four-tile chain of length `ℓ`, arXiv:2602.10205v1, `RK_models.tex`:

* the positions of the tiles `T`, the conserved quantities that the source names, have the
  Fibonacci number `F_{ℓ+1}` of values (`card_tPositions`), against `2^ℓ` fragments
  (`card_fragment`). The source counts these values in lines 1353-1370;
* **a fragment without tiles `T` is the largest one** (`Fragment.exists_isTFree_dim_le`). The source
  states this in line 886 without a proof;
* the space has the dimension `c_ℓ` with `c_{ℓ+2} = 2 c_{ℓ+1} + 2 c_ℓ` (`card_tiling`), at least
  `(√3 - 1) (1 + √3)^ℓ`, and every fragment has at most `(1 + √2)^ℓ` states (`Fragment.dim_le`).
  So its part of the space is at most `((1 + √2) / (1 + √3))^ℓ / (√3 - 1)`, which is exponentially
  small (`Fragment.dim_div_le`). The source states this in line 157;
* the largest fragment has at least `(√2 - 1) (1 + √2)^ℓ / (ℓ + 1)` states (`exists_le_dim`), so that
  the growth `∼ 2.41^ℓ` of line 1179 is correct.
-/

open Finset

namespace LGT.TileChain

open Tile

/-! ### Arrangements with given labels -/

theorem len_eq_zero {w : List Tile} : len w = 0 ↔ w = [] := by
  rcases w with _ | ⟨_ | _ | _, w⟩ <;> simp [Tile.length]

/-- The arrangements of length `n` in which the labels of the long tiles are in `K`. -/
def words (K : Finset Bool) : ℕ → Finset (List Tile)
  | 0 => {[]}
  | 1 => {[A], [B]}
  | n + 2 => (words K (n + 1)).image (A :: ·) ∪ (words K (n + 1)).image (B :: ·) ∪
      (K ×ˢ words K n).image fun p ↦ long p.1 :: p.2

theorem mem_words {K : Finset Bool} {n : ℕ} {w : List Tile} :
    w ∈ words K n ↔ len w = n ∧ ∀ b, long b ∈ w → b ∈ K := by
  induction n using words.induct generalizing w with
  | case1 =>
    simp only [words, mem_singleton, len_eq_zero]
    constructor
    · rintro rfl; simp
    · exact And.left
  | case2 =>
    rcases w with _ | ⟨_ | _ | b, w⟩
    · simp [words]
    · simp only [words, mem_insert, mem_singleton, List.cons.injEq, true_and, reduceCtorEq,
        false_and, or_false, len_cons, Tile.length, Nat.add_eq_left, len_eq_zero]
      constructor
      · rintro rfl; simp
      · exact And.left
    · simp only [words, mem_insert, mem_singleton, List.cons.injEq, true_and, reduceCtorEq,
        false_and, false_or, len_cons, Tile.length, Nat.add_eq_left, len_eq_zero]
      constructor
      · rintro rfl; simp
      · exact And.left
    · simp only [words, mem_insert, mem_singleton, List.cons.injEq, reduceCtorEq, false_and,
        or_self, false_iff, not_and, len_cons, Tile.length]
      omega
  | case3 n ih1 ih2 =>
    rcases w with _ | ⟨_ | _ | b, w⟩
    · simp [words]
    · simp only [words, mem_union, mem_image, List.cons.injEq, true_and, exists_eq_right,
        reduceCtorEq, false_and, and_false, exists_false, or_false, len_cons, Tile.length, ih1,
        List.mem_cons, false_or]
      exact and_congr_left fun _ ↦ by omega
    · simp only [words, mem_union, mem_image, List.cons.injEq, true_and, exists_eq_right,
        reduceCtorEq, false_and, and_false, exists_false, or_false, false_or, len_cons,
        Tile.length, ih1, List.mem_cons]
      exact and_congr_left fun _ ↦ by omega
    · simp only [words, mem_union, mem_image, List.cons.injEq, reduceCtorEq, false_and, and_false,
        exists_false, false_or, mem_product, Prod.exists, long.injEq, ih2, len_cons, Tile.length,
        List.mem_cons]
      constructor
      · rintro ⟨b, w, ⟨hb, h1, h2⟩, rfl, rfl⟩
        refine ⟨by omega, ?_⟩
        rintro c (rfl | hc)
        exacts [hb, h2 c hc]
      · rintro ⟨h1, h2⟩
        exact ⟨b, w, ⟨h2 b (.inl rfl), by omega, fun c hc ↦ h2 c (.inr hc)⟩, rfl, rfl⟩

/-- The recursion for the number of arrangements, with `|K|` kinds of long tiles. -/
theorem card_words_add_two (K : Finset Bool) (n : ℕ) :
    (words K (n + 2)).card = 2 * (words K (n + 1)).card + K.card * (words K n).card := by
  rw [words, card_union_of_disjoint, card_union_of_disjoint,
    card_image_of_injective _ List.cons_injective, card_image_of_injective _ List.cons_injective,
    card_image_of_injective, card_product]
  · ring
  · rintro ⟨b, w⟩ ⟨b', w'⟩ h
    simpa using h
  · simp only [disjoint_left, mem_image, not_exists, not_and]
    rintro _ ⟨v, _, rfl⟩ u _
    simp
  · simp only [disjoint_left, mem_union, mem_image, not_exists, not_and]
    rintro _ (⟨v, _, rfl⟩ | ⟨v, _, rfl⟩) u _ <;> simp

/-- An upper bound for the growth of the recursion. -/
theorem card_words_le {K : Finset Bool} {x : ℝ} (hx : 2 ≤ x) (h : x ^ 2 = 2 * x + K.card) (n : ℕ) :
    ((words K n).card : ℝ) ≤ x ^ n := by
  induction n using words.induct with
  | case1 => simp [words]
  | case2 => simpa [words] using hx
  | case3 n ih1 ih2 =>
    rw [card_words_add_two]
    push_cast
    calc 2 * ((words K (n + 1)).card : ℝ) + K.card * (words K n).card
        ≤ 2 * x ^ (n + 1) + K.card * x ^ n := by gcongr
      _ = x ^ n * (2 * x + K.card) := by ring
      _ = x ^ (n + 2) := by rw [← h]; ring

/-- A lower bound for the growth of the recursion. -/
theorem le_card_words {K : Finset Bool} {x c : ℝ} (hc : c ≤ 1) (hcx : c * x ≤ 2)
    (h : x ^ 2 = 2 * x + K.card) (n : ℕ) : c * x ^ n ≤ (words K n).card := by
  induction n using words.induct with
  | case1 => simpa [words] using hc
  | case2 => simpa [words] using hcx
  | case3 n ih1 ih2 =>
    rw [card_words_add_two]
    push_cast
    calc c * x ^ (n + 2) = c * x ^ n * (2 * x + K.card) := by rw [← h]; ring
      _ = 2 * (c * x ^ (n + 1)) + K.card * (c * x ^ n) := by ring
      _ ≤ _ := by gcongr

/-- The number of tilings, with the recursion `card_words_add_two`. -/
theorem card_tiling (ℓ : ℕ) : Nat.card (Tiling ℓ) = (words univ ℓ).card := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ by simp [mem_words])

instance (ℓ : ℕ) : Finite (Tiling ℓ) :=
  Finite.of_injective (β := words univ ℓ)
    (fun w ↦ ⟨w.val, mem_words.2 ⟨w.property, fun _ _ ↦ mem_univ _⟩⟩)
    fun _ _ h ↦ Subtype.ext (congrArg (fun x : words univ ℓ ↦ x.val) h)

/-! ### The positions of the tiles `T` -/

/-- The positions of the tiles `T`: `true` for a tile `T`, `false` for each other site. -/
def tPositions : List Tile → List Bool
  | [] => []
  | A :: w => false :: tPositions w
  | B :: w => false :: tPositions w
  | long false :: w => false :: false :: tPositions w
  | long true :: w => true :: tPositions w

theorem Move.tPositions_eq {w w' : List Tile} (h : Move w w') : tPositions w = tPositions w' := by
  induction h with
  | ab w => rfl
  | ba w => rfl
  | cons a _ ih => rcases a with _ | _ | _ | _ <;> simp [tPositions, ih]

/-- The positions of the tiles `T` are the same in a fragment. -/
theorem tPositions_eq_of_reachable {ℓ : ℕ} {w w' : Tiling ℓ} (h : (moveGraph ℓ).Reachable w w') :
    tPositions w.val = tPositions w'.val := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h _ ih => exact (h.elim (fun h ↦ h.tPositions_eq) fun h ↦ h.tPositions_eq.symm).trans ih

/-- **The positions of the tiles `T` have `F_{ℓ+1}` values**, of the order `1.62^ℓ`. These are the
values of the conserved quantities that the source counts. -/
theorem card_tPositions (ℓ : ℕ) :
    (Set.range fun w : Tiling ℓ ↦ tPositions w.val).ncard = Nat.fib (ℓ + 1) := by
  rw [← StrictConfinement.card_tilings, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Set.mem_range, Subtype.exists, exists_prop, mem_coe]
  constructor
  · rintro ⟨w, rfl, rfl⟩
    induction w using tPositions.induct with
    | case1 => simp [tPositions, StrictConfinement.tilings]
    | case2 w ih =>
      rw [tPositions, len_cons, show A.length = 1 from rfl, add_comm]
      exact StrictConfinement.false_cons_mem_tilings ih
    | case3 w ih =>
      rw [tPositions, len_cons, show B.length = 1 from rfl, add_comm]
      exact StrictConfinement.false_cons_mem_tilings ih
    | case4 w ih =>
      rw [tPositions, len_cons, show (long false).length = 2 from rfl, add_comm]
      exact StrictConfinement.false_cons_mem_tilings (StrictConfinement.false_cons_mem_tilings ih)
    | case5 w ih =>
      rw [tPositions, len_cons, show (long true).length = 2 from rfl, add_comm]
      exact mem_union_right _ (mem_image_of_mem _ ih)
  · induction ℓ using StrictConfinement.tilings.induct generalizing p with
    | case1 =>
      intro h
      rw [StrictConfinement.tilings, mem_singleton] at h
      exact ⟨[], rfl, h.symm⟩
    | case2 =>
      intro h
      rw [StrictConfinement.tilings, mem_singleton] at h
      exact ⟨[A], rfl, h.symm⟩
    | case3 n ih1 ih2 =>
      intro h
      rw [StrictConfinement.tilings, mem_union, mem_image, mem_image] at h
      rcases h with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
      · obtain ⟨w, h1, rfl⟩ := ih1 v hv
        exact ⟨A :: w, by simp [Tile.length, h1]; omega, rfl⟩
      · obtain ⟨w, h1, rfl⟩ := ih2 v hv
        exact ⟨long true :: w, by simp [Tile.length, h1]; omega, rfl⟩

/-! ### Fragments without tiles `T` -/

/-- Replace every `T` by `S`. -/
def symmetrize : List Tile → List Tile
  | [] => []
  | long _ :: w => long false :: symmetrize w
  | a :: w => a :: symmetrize w

theorem len_symmetrize (w : List Tile) : len (symmetrize w) = len w := by
  induction w with
  | nil => rfl
  | cons a w ih => rcases a with _ | _ | _ <;> simp [symmetrize, Tile.length, ih]

theorem Move.symmetrize {w w' : List Tile} (h : Move w w') :
    Move (symmetrize w) (symmetrize w') := by
  induction h with
  | ab w => exact .ab _
  | ba w => exact .ba _
  | cons a _ ih => rcases a with _ | _ | _ <;> exact .cons _ ih

theorem not_mem_symmetrize (w : List Tile) : long true ∉ TileChain.symmetrize w := by
  induction w with
  | nil => simp [TileChain.symmetrize]
  | cons a w ih => rcases a with _ | _ | _ <;> simp [TileChain.symmetrize, ih]

/-- A tiling is determined by the positions of the tiles `T` and the tiling with `S` in their place.
-/
theorem eq_of_symmetrize_eq {w w' : List Tile} (h : tPositions w = tPositions w')
    (h' : TileChain.symmetrize w = TileChain.symmetrize w') : w = w' := by
  induction w generalizing w' with
  | nil => rcases w' with _ | ⟨_ | _ | _, w'⟩ <;> simp [TileChain.symmetrize] at h' ⊢
  | cons a w ih =>
    rcases a with _ | _ | _ | _ <;> rcases w' with _ | ⟨_ | _ | _ | _, w'⟩ <;>
      simp only [TileChain.symmetrize, tPositions, List.cons.injEq, reduceCtorEq, true_and,
        false_and, Bool.false_eq_true, Bool.true_eq_false] at h h' ⊢ <;>
      exact ih h h'

/-- The replacement of `T` by `S` as a map of graphs. -/
def symmetrizeHom (ℓ : ℕ) : moveGraph ℓ →g moveGraph ℓ where
  toFun w := ⟨symmetrize w.val, (len_symmetrize _).trans w.property⟩
  map_rel' h := h.imp Move.symmetrize Move.symmetrize

/-- The number of tilings in a fragment, the dimension of the corresponding space. -/
noncomputable def Fragment.dim {ℓ : ℕ} (F : Fragment ℓ) : ℕ := Nat.card F.supp

/-- The tilings in the fragment have no tiles `T`. -/
def Fragment.IsTFree {ℓ : ℕ} (F : Fragment ℓ) : Prop := ∀ w ∈ F.supp, long true ∉ w.val

theorem Move.mem_iff {w w' : List Tile} (h : Move w w') : long true ∈ w ↔ long true ∈ w' := by
  induction h with
  | ab w => simp
  | ba w => simp
  | cons a _ ih => simp [ih]

theorem mem_iff_of_reachable {ℓ : ℕ} {w w' : Tiling ℓ} (h : (moveGraph ℓ).Reachable w w') :
    long true ∈ w.val ↔ long true ∈ w'.val := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h _ ih => exact (h.elim (fun h ↦ h.mem_iff) fun h ↦ h.mem_iff.symm).trans ih

/-- **A fragment without tiles `T` is the largest one**: every fragment has at most as many states
as some fragment without tiles `T`. -/
theorem Fragment.exists_isTFree_dim_le {ℓ : ℕ} (F : Fragment ℓ) :
    ∃ G : Fragment ℓ, G.IsTFree ∧ F.dim ≤ G.dim := by
  induction F using SimpleGraph.ConnectedComponent.ind with
  | h w =>
    refine ⟨(moveGraph ℓ).connectedComponentMk (symmetrizeHom ℓ w), fun v hv ↦ ?_, ?_⟩
    · rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hv
      rw [mem_iff_of_reachable hv]
      exact not_mem_symmetrize _
    · refine Nat.card_le_card_of_injective (fun v ↦ ⟨symmetrizeHom ℓ v.val, ?_⟩) ?_
      · have hv := v.property
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq] at hv ⊢
        exact hv.map (symmetrizeHom ℓ)
      · intro v v' h
        have hv := SimpleGraph.ConnectedComponent.exact (v.property.trans v'.property.symm)
        have h1 := congrArg (fun x ↦ x.val.val) h
        exact Subtype.ext (Subtype.ext (eq_of_symmetrize_eq (tPositions_eq_of_reachable hv) h1))

/-! ### The dimensions -/

theorem dim_le_card_words {ℓ : ℕ} (F : Fragment ℓ) : F.dim ≤ (words {false} ℓ).card := by
  obtain ⟨G, hG, h⟩ := F.exists_isTFree_dim_le
  refine h.trans ?_
  rw [Fragment.dim, Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn Subtype.val (fun w hw ↦ mem_words.2 ⟨w.property, ?_⟩)
    Subtype.val_injective.injOn (finite_toSet _)
  rintro (_ | _) hb
  · simp
  · exact absurd hb (hG w hw)

theorem sqrt_two_growth : (1 + √2) ^ 2 = 2 * (1 + √2) + (({false} : Finset Bool).card : ℝ) := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  simp only [card_singleton, Nat.cast_one]
  linear_combination this

theorem sqrt_three_growth : (1 + √3) ^ 2 = 2 * (1 + √3) + ((univ : Finset Bool).card : ℝ) := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  simp only [card_univ, Fintype.card_bool, Nat.cast_ofNat]
  linear_combination this

/-- Every fragment has at most `(1 + √2)^ℓ` states. -/
theorem Fragment.dim_le {ℓ : ℕ} (F : Fragment ℓ) : (F.dim : ℝ) ≤ (1 + √2) ^ ℓ :=
  (Nat.cast_le.2 (dim_le_card_words F)).trans
    (card_words_le (by linarith [Real.one_le_sqrt.2 (show (1 : ℝ) ≤ 2 by norm_num)])
      sqrt_two_growth ℓ)

theorem one_lt_sqrt_three : 1 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)

theorem sqrt_three_le_two : √3 ≤ 2 := Real.sqrt_le_iff.2 (by norm_num)

/-- The space has at least the dimension `(√3 - 1) (1 + √3)^ℓ`. -/
theorem le_card_tiling (ℓ : ℕ) : (√3 - 1) * (1 + √3) ^ ℓ ≤ Nat.card (Tiling ℓ) := by
  rw [card_tiling]
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  exact le_card_words (by linarith [sqrt_three_le_two]) (by nlinarith)
    sqrt_three_growth ℓ

/-- **The part of the space in any one fragment is exponentially small.** -/
theorem Fragment.dim_div_le {ℓ : ℕ} (F : Fragment ℓ) :
    (F.dim : ℝ) / Nat.card (Tiling ℓ) ≤ ((1 + √2) / (1 + √3)) ^ ℓ / (√3 - 1) := by
  have h1 : 0 < √3 - 1 := by linarith [one_lt_sqrt_three]
  have h2 : (0 : ℝ) < (1 + √3) ^ ℓ := by positivity
  calc (F.dim : ℝ) / Nat.card (Tiling ℓ) ≤ (1 + √2) ^ ℓ / ((√3 - 1) * (1 + √3) ^ ℓ) :=
        div_le_div₀ (by positivity) F.dim_le (by positivity) (le_card_tiling ℓ)
    _ = _ := by rw [div_pow]; field_simp

theorem growth_div_lt_one : (1 + √2) / (1 + √3) < 1 := by
  rw [div_lt_one (by positivity)]
  linarith [Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 2 by norm_num) (show (2 : ℝ) < 3 by norm_num)]

theorem insertB_replicate (p q : ℕ) : insertB (List.replicate p A ++ List.replicate q B) =
    List.replicate p A ++ List.replicate (q + 1) B := by
  induction p with
  | zero => cases q <;> rfl
  | succ p ih => simp only [List.replicate_succ, List.cons_append, insertB] at ih ⊢; rw [ih]

/-- The normal form of a tiling without tiles `T`. -/
theorem exists_normal_eq {w : List Tile} (h : long true ∉ w) :
    ∃ p q, p + q = len w ∧ normal w = List.replicate p A ++ List.replicate q B := by
  induction w using normal.induct with
  | case1 => exact ⟨0, 0, rfl, rfl⟩
  | case2 w ih =>
    obtain ⟨p, q, h1, h2⟩ := ih (by simpa using h)
    exact ⟨p + 1, q, by simp [Tile.length]; omega, by simp [normal, h2, List.replicate_succ]⟩
  | case3 w ih =>
    obtain ⟨p, q, h1, h2⟩ := ih (by simpa using h)
    exact ⟨p, q + 1, by simp [Tile.length]; omega, by rw [normal, h2, insertB_replicate]⟩
  | case4 w ih =>
    obtain ⟨p, q, h1, h2⟩ := ih (by simpa using h)
    exact ⟨p + 1, q + 1, by simp [Tile.length]; omega, by
      rw [normal, h2, insertB_replicate]; simp [List.replicate_succ]⟩
  | case5 w ih => simp at h

/-- **The largest fragment has at least `(√2 - 1) (1 + √2)^ℓ / (ℓ + 1)` states.** -/
theorem exists_le_dim (ℓ : ℕ) :
    ∃ F : Fragment ℓ, (√2 - 1) * (1 + √2) ^ ℓ ≤ (ℓ + 1) * F.dim := by
  set S := words {false} ℓ with hS
  have hT {w : List Tile} (hw : w ∈ S) : long true ∉ w := fun h ↦ by
    simpa using (mem_words.1 hw).2 _ h
  have hle : (√2 - 1) * (1 + √2) ^ ℓ ≤ S.card := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h3 : √2 ≤ 2 := Real.sqrt_le_iff.2 (by norm_num)
    exact le_card_words (by linarith) (by nlinarith) sqrt_two_growth ℓ
  have hpos : 0 < (√2 - 1) * (1 + √2) ^ ℓ := by
    have : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    exact mul_pos (by linarith) (by positivity)
  have hmaps : ∀ w ∈ S, (normal w).count A ∈ range (ℓ + 1) := by
    intro w hw
    obtain ⟨p, q, h1, h2⟩ := exists_normal_eq (hT hw)
    rw [(mem_words.1 hw).1] at h1
    rw [mem_range, h2]
    simp [List.count_replicate]
    omega
  obtain ⟨k, -, hk⟩ := exists_max_image (range (ℓ + 1))
    (fun k ↦ (S.filter fun w ↦ (normal w).count A = k).card) ⟨0, mem_range.2 (Nat.succ_pos _)⟩
  have hcard : S.card ≤ (ℓ + 1) * (S.filter fun w ↦ (normal w).count A = k).card := by
    rw [card_eq_sum_card_fiberwise hmaps]
    exact (sum_le_card_nsmul _ _ _ hk).trans (by rw [card_range, smul_eq_mul])
  have hS0 : 0 < S.card := by exact_mod_cast hpos.trans_le hle
  obtain ⟨v, hv⟩ := card_pos.1 (Nat.pos_of_mul_pos_left (hS0.trans_le hcard))
  rw [mem_filter] at hv
  let v' : Tiling ℓ := ⟨v, (mem_words.1 hv.1).1⟩
  refine ⟨(moveGraph ℓ).connectedComponentMk v', hle.trans ?_⟩
  have hdim : (S.filter fun w ↦ (normal w).count A = k).card ≤
      Fragment.dim ((moveGraph ℓ).connectedComponentMk v') := by
    rw [Fragment.dim, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_le_card_of_injective (fun w ↦ ⟨⟨w.val, ?_⟩, ?_⟩) ?_
    · exact (mem_words.1 (mem_filter.1 w.property).1).1
    · obtain ⟨hw1, hw2⟩ := mem_filter.1 w.property
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
        reachable_iff]
      obtain ⟨p, q, h1, h2⟩ := exists_normal_eq (hT hw1)
      obtain ⟨p', q', h1', h2'⟩ := exists_normal_eq (hT hv.1)
      rw [(mem_words.1 hw1).1] at h1
      rw [(mem_words.1 hv.1).1] at h1'
      have e1 := hw2
      have e2 := hv.2
      rw [h2] at e1
      rw [h2'] at e2
      simp only [List.count_append, List.count_replicate, beq_self_eq_true, ite_true,
        beq_iff_eq, reduceCtorEq, ite_false, add_zero] at e1 e2
      change normal w.val = normal v
      rw [h2, h2', show p = p' by omega, show q = q' by omega]
    · intro w w' h
      exact Subtype.ext (congrArg (fun x ↦ x.val.val) h)
  exact_mod_cast hcard.trans (Nat.mul_le_mul_left _ hdim)

end LGT.TileChain
