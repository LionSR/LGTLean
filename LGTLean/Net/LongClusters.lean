/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ShellBlocks

/-!
# Long clusters of independent links are rare

The links of a box are open independently, with the probabilities of
`LGTLean/Net/BoxLinkSteps.lean`: `1 - tanh (J / m)` in time and `q ≤ 2 s / m` in space.

* `LGT.CubicCells.column_of_reach` — a cluster without a link in space is a segment in time: the
  links between two of its vertices are open.
* `LGT.CubicCells.sum_isLong_le` — **let `w ≥ W + 1`, `W ≥ 1` an integer. Some cluster of the
  allowed links has two vertices at a distance of at least `w` with a probability of at most
  `N (24 s e^{κ (1 - w/2)} + e^{-J W})`**, `N` the number of the blocks with an allowed link. This
  is the hypothesis `hδ₁` of `LGT.Clusters.sum_isBad_le`. *Proof:* a cluster with a link in space
  reaches the distance `w/2` from this link; a cluster without one contains all links in time over
  one point during `W` units of time.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Clusters

noncomputable section

namespace LGT.CubicCells

variable {n : Fin 3 → ℕ} {τ : Fin 3} {m : ℕ}

/-! ### Segments in time -/

/-- The coordinates of the two vertices of a link. -/
theorem coord_of_mem_linkEnds {l : BoxLink n} {v : BoxVertex n} (hv : v ∈ linkEnds l) :
    (∀ i, i ≠ l.val.2 → v i = l.val.1 i) ∧
      ((v l.val.2 : ℕ) = l.val.1 l.val.2 ∨ (v l.val.2 : ℕ) = l.val.1 l.val.2 + 1) := by
  rcases mem_linkEnds.1 hv with rfl | rfl
  · exact ⟨fun _ _ ↦ rfl, .inl rfl⟩
  · refine ⟨fun i hi ↦ ?_, .inr ?_⟩
    · simp [linkDst, boxShift, Function.update_of_ne hi]
    · simp [linkDst, boxShift]

/-- **A cluster without links in space is a segment in time.** -/
theorem column_of_reach {O : Finset (BoxLink n)} {x z : BoxVertex n}
    (hO : ∀ l ∈ cluster linkEnds O {x}, l.val.2 = τ) (h : Reach linkEnds O {x} z) :
    (∀ i, i ≠ τ → z i = x i) ∧ ∀ l : BoxLink n, l.val.2 = τ → (∀ i, i ≠ τ → l.val.1 i = x i) →
      min (x τ : ℕ) (z τ) ≤ l.val.1 τ → (l.val.1 τ : ℕ) < max (x τ : ℕ) (z τ) → l ∈ O := by
  induction h with
  | start hv =>
    rw [mem_singleton.1 hv]
    refine ⟨fun _ _ ↦ rfl, fun l _ _ h1 h2 ↦ ?_⟩
    rw [min_self] at h1
    rw [max_self] at h2
    omega
  | @step u v e hu he hue hve ih =>
    obtain ⟨h1, h2⟩ := ih
    have heτ : e.val.2 = τ := hO e (mem_cluster.2 ⟨he, u, hue, hu⟩)
    obtain ⟨h3, h4⟩ := coord_of_mem_linkEnds hue
    obtain ⟨h5, h6⟩ := coord_of_mem_linkEnds hve
    rw [heτ] at h3 h4 h5 h6
    refine ⟨fun i hi ↦ (h5 i hi).trans ((h3 i hi).symm.trans (h1 i hi)), fun l hl hlx h7 h8 ↦ ?_⟩
    by_cases hle : (l.val.1 τ : ℕ) = e.val.1 τ
    · -- the link of the step
      have h9 : l = e := by
        refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (hl.trans heτ.symm))
        by_cases hi : i = τ
        · subst hi; exact Fin.ext hle
        · rw [hlx i hi, ← h1 i hi, h3 i hi]
      exact h9 ▸ he
    · refine h2 l hl hlx ?_ ?_ <;> omega

variable (τ m) in
/-- The links in time over the block `b` during `W` units of time. -/
def columnLinks (W : ℕ) (b : BoxVertex n) : Finset (BoxLink n) :=
  univ.filter fun l ↦ l.val.2 = τ ∧ (∀ i, i ≠ τ → (l.val.1 i : ℕ) = b i) ∧
    m * b τ ≤ (l.val.1 τ : ℕ) ∧ (l.val.1 τ : ℕ) < m * (b τ + W)

/-- The number of these links, if the segment is in the box. -/
theorem le_card_columnLinks {W : ℕ} {b : BoxVertex n} (h : m * (b τ + W) ≤ n τ) :
    m * W ≤ (columnLinks (n := n) τ m W b).card := by
  have h1 : ∀ k ∈ range (m * W), m * b τ + k < n τ := fun k hk ↦ by
    have := mem_range.1 hk
    rw [mul_add] at h
    omega
  have h2 := card_le_card_of_injOn (s := (range (m * W)).attach) (t := columnLinks (n := n) τ m W b)
    (fun k ↦ ⟨(Function.update b τ ⟨m * b τ + k.val, (h1 k.val k.property).trans
      (Nat.lt_succ_self _)⟩, τ), by simpa using h1 k.val k.property⟩)
    (fun k _ ↦ by
      have h3 := mem_range.1 k.property
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, rfl, fun i hi ↦ ?_, ?_, ?_⟩)
      · simp [Function.update_of_ne hi]
      · simp
      · simp only [Function.update_self]
        rw [mul_add]
        omega)
    fun k _ k' _ h3 ↦ by
      have h4 := congrArg (fun l : BoxLink n ↦ (l.val.1 τ : ℕ)) h3
      simp only [Function.update_self] at h4
      exact Subtype.ext (by omega)
  rwa [card_attach, card_range] at h2

/-! ### Two kinds of long clusters -/

/-- **A long cluster** has a link in space and reaches far from it, or it contains all links in time
over a block during `W` units of time. -/
theorem exists_of_isLong (hm : 0 < m) {w : ℝ} {W : ℕ} (hW : 1 ≤ W) (hw : (W : ℝ) + 1 ≤ w)
    {O : Finset (BoxLink n)} {v : BoxVertex n} (h : IsLong τ m w (cluster linkEnds O {v})) :
    (∃ ℓ ∈ O, ℓ.val.2 ≠ τ ∧ ∃ z ∈ {z | w / 2 ≤ dist (vertexPos τ m (linkSrc ℓ))
      (vertexPos τ m z)}, Reach linkEnds O (linkEnds ℓ) z) ∨
    ∃ ℓ ∈ O, m * (linkBlock τ m ℓ τ + W) ≤ n τ ∧ columnLinks τ m W (linkBlock τ m ℓ) ⊆ O := by
  obtain ⟨x, y, hx, hy, hxy⟩ := h
  have hx' := reach_of_isEnd hx
  have hy' := reach_of_isEnd hy
  by_cases hs : ∃ ℓ ∈ cluster linkEnds O {v}, ℓ.val.2 ≠ τ
  · obtain ⟨ℓ, hℓ, hℓτ⟩ := hs
    obtain ⟨hℓO, u, hu, h1⟩ := mem_cluster.1 hℓ
    refine .inl ⟨ℓ, hℓO, hℓτ, ?_⟩
    have h2 := dist_triangle_left (vertexPos τ m x) (vertexPos τ m y) (vertexPos τ m (linkSrc ℓ))
    have h3 : ∀ z, Reach linkEnds O {v} z → Reach linkEnds O (linkEnds ℓ) z := fun z hz ↦
      (Reach.start hu).trans (h1.symm.trans hz)
    rcases le_total (w / 2) (dist (vertexPos τ m (linkSrc ℓ)) (vertexPos τ m x)) with h4 | h4
    · exact ⟨x, h4, h3 x hx'⟩
    · refine ⟨y, ?_, h3 y hy'⟩
      rw [Set.mem_ofPred_eq]
      linarith
  · push Not at hs
    right
    -- the two vertices in the order of time
    have key : ∀ x y, Reach linkEnds O {v} x → Reach linkEnds O {v} y →
        w ≤ dist (vertexPos τ m x) (vertexPos τ m y) → (x τ : ℕ) ≤ y τ →
        ∃ ℓ ∈ O, m * (linkBlock τ m ℓ τ + W) ≤ n τ ∧
          columnLinks τ m W (linkBlock τ m ℓ) ⊆ O := by
      intro x y hx hy hxy hle
      have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
      obtain ⟨h1, h2⟩ := column_of_reach (τ := τ) (x := x) (z := y)
        (fun l hl ↦ hs l (by rwa [cluster_congr hx])) (hx.symm.trans hy)
      rw [min_eq_left hle, max_eq_right hle] at h2
      -- the difference of the times
      have h3 : (x τ : ℕ) + m * (W + 1) ≤ y τ := by
        have h4 : dist (vertexPos τ m x) (vertexPos τ m y) ≤ ((y τ : ℕ) - (x τ : ℕ) : ℝ) / m := by
          have h5 : (0 : ℝ) ≤ ((y τ : ℕ) - (x τ : ℕ) : ℝ) / m :=
            div_nonneg (sub_nonneg.2 (Nat.cast_le.2 hle)) hm0.le
          refine (dist_pi_le_iff h5).2 fun i ↦ ?_
          by_cases hi : i = τ
          · subst hi
            rw [vertexPos, vertexPos, blockSide, ite_eq_left rfl, Real.dist_eq, abs_sub_comm,
              ← sub_div, abs_of_nonneg h5]
          · rw [vertexPos, vertexPos, h1 i hi, dist_self]
            exact h5
        have h5 := (hw.trans hxy).trans h4
        rw [le_div_iff₀ hm0] at h5
        have h6 : ((x τ : ℕ) : ℝ) + m * (W + 1) ≤ (y τ : ℕ) := by linarith
        exact_mod_cast h6
      -- the first full unit of time
      set k := ((x τ : ℕ) + m - 1) / m with hk
      have hk1 : (x τ : ℕ) ≤ m * k := by
        have := Nat.lt_mul_div_succ ((x τ : ℕ) + m - 1) hm
        rw [← hk, mul_add, mul_one] at this
        omega
      have hk2 : m * k ≤ (x τ : ℕ) + m - 1 := Nat.mul_div_le _ _
      have hyn : (y τ : ℕ) ≤ n τ := Nat.lt_succ_iff.1 (y τ).isLt
      rw [mul_add, mul_one] at h3
      have hWm : m ≤ m * W := Nat.le_mul_of_pos_right m hW
      have hkn : m * k < n τ := by omega
      let ℓ : BoxLink n := ⟨(Function.update x τ ⟨m * k, hkn.trans (Nat.lt_succ_self _)⟩, τ), by
        simpa using hkn⟩
      have hℓ1 : (ℓ.val.1 τ : ℕ) = m * k := by simp [ℓ]
      have hℓ2 : ∀ i, i ≠ τ → ℓ.val.1 i = x i := fun i hi ↦ by simp [ℓ, Function.update_of_ne hi]
      have hb1 : (linkBlock τ m ℓ τ : ℕ) = k := by
        change (ℓ.val.1 τ : ℕ) / blockSide τ m τ = k
        rw [hℓ1, blockSide, ite_eq_left rfl, Nat.mul_div_cancel_left _ hm]
      have hb2 : ∀ i, i ≠ τ → (linkBlock τ m ℓ i : ℕ) = x i := fun i hi ↦ by
        change (ℓ.val.1 i : ℕ) / blockSide τ m i = x i
        rw [hℓ2 i hi, blockSide, ite_eq_right hi, Nat.div_one]
      refine ⟨ℓ, h2 ℓ rfl hℓ2 (hℓ1 ▸ hk1) (by rw [hℓ1]; omega), ?_, fun l hl ↦ ?_⟩
      · rw [hb1, mul_add]
        omega
      · obtain ⟨-, h4, h5, h6, h7⟩ := mem_filter.1 hl
        rw [hb1] at h6 h7
        rw [mul_add] at h7
        exact h2 l h4 (fun i hi ↦ Fin.ext ((h5 i hi).trans (hb2 i hi))) (by omega) (by omega)
    rcases le_total (x τ : ℕ) (y τ) with h1 | h1
    · exact key x y hx' hy' hxy h1
    · exact key y x hy' hx' (by rwa [dist_comm]) h1

/-! ### The probability -/

theorem one_sub_tanh_le (y : ℝ) : 1 - Real.tanh y ≤ Real.exp (-y) := by
  have h2 := Real.cosh_pos y
  have h3 : 1 - Real.tanh y = Real.exp (-y) / Real.cosh y := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_sub_sinh]
    field_simp
  rw [h3]
  exact div_le_self (Real.exp_pos _).le (Real.one_le_cosh _)

/-- The links in time over a block during `W` units of time are rarely all open. -/
theorem prod_columnLinks_le (hm : 0 < m) {J q : ℝ} (hJ : 0 < J) {W : ℕ} {b : BoxVertex n}
    (h : m * (b τ + W) ≤ n τ) :
    ∏ l ∈ columnLinks (n := n) τ m W b, linkProb τ (Real.tanh (1 / m * J)) q l ≤
      Real.exp (-(J * W)) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 : ∀ l ∈ columnLinks (n := n) τ m W b,
      linkProb τ (Real.tanh (1 / m * J)) q l = 1 - Real.tanh (1 / m * J) := fun l hl ↦ by
    rw [linkProb, ite_eq_left (mem_filter.1 hl).2.1]
  rw [prod_congr rfl h1, prod_const]
  have h2 : 0 ≤ 1 - Real.tanh (1 / m * J) := sub_nonneg.2 (Real.tanh_lt_one _).le
  have h3 : 1 - Real.tanh (1 / m * J) ≤ 1 := by
    have : 0 ≤ Real.tanh (1 / m * J) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.2 (by positivity)) (Real.cosh_pos _).le
    linarith
  calc _ ≤ (1 - Real.tanh (1 / m * J)) ^ (m * W) := pow_le_pow_of_le_one h2 h3
        (le_card_columnLinks h)
    _ ≤ Real.exp (-(1 / m * J)) ^ (m * W) := pow_le_pow_left₀ h2 (one_sub_tanh_le _) _
    _ = _ := by
        rw [← Real.exp_natCast_mul]
        congr 1
        push_cast
        field_simp

open scoped Classical in
/-- **Long clusters are rare.** See the module docstring. -/
theorem sum_isLong_le (hm : 0 < m) {J s κ q : ℝ} (hJ : 0 < J) (hs : 0 ≤ s) (hκ : 0 ≤ κ)
    (hκJ : κ ≤ J) (hq : 0 ≤ q) (hq1 : q < 1) (hqs : q ≤ 2 * (1 / m * s))
    (hsmall : 24 * (Real.exp κ * s) * (1 + (J - κ)) ≤ J - κ) {w : ℝ} {W : ℕ} (hW : 1 ≤ W)
    (hw : (W : ℝ) + 1 ≤ w) (D : Finset (BoxLink n)) :
    ∑ O ∈ D.powerset with ∃ v, IsLong τ m w (cluster linkEnds O {v}),
      oddsWeight (linkOdds τ (Real.tanh (1 / m * J)) q) O ≤
      (D.image (linkBlock τ m)).card *
        (24 * s * Real.exp (κ * (1 - w / 2)) + Real.exp (-(J * W))) *
        ∑ O ∈ D.powerset, oddsWeight (linkOdds τ (Real.tanh (1 / m * J)) q) O := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hδ : 0 < Real.tanh (1 / m * J) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.cosh_pos _)
  have hδ1 : Real.tanh (1 / m * J) ≤ 1 := (Real.tanh_lt_one _).le
  have hwt := oddsWeight_nonneg (linkOdds_nonneg (n := n) (τ := τ) hδ hδ1 hq hq1)
  set f := oddsWeight (linkOdds (n := n) τ (Real.tanh (1 / m * J)) q) with hf
  set Z := ∑ O ∈ D.powerset, f O with hZ
  have hZ0 : 0 ≤ Z := sum_nonneg fun O _ ↦ hwt O
  set B := D.image (linkBlock τ m) with hB
  set A₁ : BoxLink n → Finset (BoxLink n) → Prop := fun ℓ O ↦ ℓ ∈ O ∧ ∃ z ∈ {z | w / 2 ≤
    dist (vertexPos τ m (linkSrc ℓ)) (vertexPos τ m z)}, Reach linkEnds O (linkEnds ℓ) z with hA₁
  set A₂ : BoxVertex n → Finset (BoxLink n) → Prop := fun b O ↦
    m * (b τ + W) ≤ n τ ∧ columnLinks τ m W b ⊆ O with hA₂
  -- the union bound
  have h1 : ∑ O ∈ D.powerset with ∃ v, IsLong τ m w (cluster linkEnds O {v}), f O ≤
      ∑ ℓ ∈ D with ℓ.val.2 ≠ τ, ∑ O ∈ D.powerset with A₁ ℓ O, f O +
        ∑ b ∈ B, ∑ O ∈ D.powerset with A₂ b O, f O := by
    simp only [sum_filter (s := D.powerset)]
    rw [sum_comm, sum_comm (s := B), ← sum_add_distrib]
    refine sum_le_sum fun O hO ↦ ?_
    have hOD := mem_powerset.1 hO
    have g1 : ∀ ℓ, 0 ≤ if A₁ ℓ O then f O else 0 := fun ℓ ↦ by
      split_ifs; exacts [hwt O, le_rfl]
    have g2 : ∀ b, 0 ≤ if A₂ b O then f O else 0 := fun b ↦ by
      split_ifs; exacts [hwt O, le_rfl]
    have g3 := sum_nonneg fun ℓ (_ : ℓ ∈ D.filter fun ℓ ↦ ℓ.val.2 ≠ τ) ↦ g1 ℓ
    have g4 := sum_nonneg fun b (_ : b ∈ B) ↦ g2 b
    split_ifs with h
    · obtain ⟨v, hv⟩ := h
      rcases exists_of_isLong hm hW hw hv with ⟨ℓ, hℓ, hℓτ, h2⟩ | ⟨ℓ, hℓ, h2⟩
      · have h3 := single_le_sum (fun ℓ _ ↦ g1 ℓ) (mem_filter.2 ⟨hOD hℓ, hℓτ⟩ :
          ℓ ∈ D.filter fun ℓ ↦ ℓ.val.2 ≠ τ)
        rw [ite_eq_left (show A₁ ℓ O from ⟨hℓ, h2⟩)] at h3
        linarith
      · have h3 := single_le_sum (fun b _ ↦ g2 b) (mem_image_of_mem (linkBlock τ m) (hOD hℓ))
        rw [ite_eq_left (show A₂ (linkBlock τ m ℓ) O from h2)] at h3
        linarith
    · exact add_nonneg g3 g4
  -- clusters with a link in space
  have h2 : ∑ ℓ ∈ D with ℓ.val.2 ≠ τ, ∑ O ∈ D.powerset with A₁ ℓ O, f O ≤
      B.card * (24 * s * Real.exp (κ * (1 - w / 2))) * Z := by
    set c := 6 * q * Real.exp (κ * (1 - w / 2)) * Z with hc
    have hc0 : 0 ≤ c := by positivity
    calc _ ≤ ∑ ℓ ∈ D with ℓ.val.2 ≠ τ, c := sum_le_sum fun ℓ hℓ ↦
          sum_link_reach_le hm hJ hs hκ hκJ hq hq1 hqs hsmall D (mem_filter.1 hℓ).2 (w / 2)
      _ = ∑ b ∈ B, ∑ ℓ ∈ (D.filter fun ℓ ↦ ℓ.val.2 ≠ τ) with linkBlock τ m ℓ = b, c :=
          (sum_fiberwise_of_maps_to (fun ℓ hℓ ↦
            mem_image_of_mem _ (mem_filter.1 hℓ).1) _).symm
      _ ≤ ∑ _b ∈ B, 2 * m * c := sum_le_sum fun b _ ↦ by
          rw [sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ hc0
          have h3 : ((D.filter fun ℓ ↦ ℓ.val.2 ≠ τ).filter fun ℓ ↦ linkBlock τ m ℓ = b).card ≤
              2 * m := by
            refine le_trans (card_le_card fun ℓ hℓ ↦ ?_) (card_blockLinks_le (τ := τ) hm b)
            obtain ⟨h4, h5⟩ := mem_filter.1 hℓ
            exact mem_filter.2 ⟨mem_univ ℓ, h5, (mem_filter.1 h4).2⟩
          exact_mod_cast h3
      _ = B.card * (2 * m * (6 * q)) * (Real.exp (κ * (1 - w / 2)) * Z) := by
          rw [sum_const, nsmul_eq_mul, hc]
          ring
      _ ≤ B.card * (24 * s) * (Real.exp (κ * (1 - w / 2)) * Z) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
            (by positivity)
          calc 2 * (m : ℝ) * (6 * q) ≤ 2 * m * (6 * (2 * (1 / m * s))) := by gcongr
            _ = 24 * s := by field_simp; ring
      _ = _ := by ring
  -- segments in time
  have h3 : ∑ b ∈ B, ∑ O ∈ D.powerset with A₂ b O, f O ≤ B.card * Real.exp (-(J * W)) * Z := by
    rw [mul_assoc, ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun b _ ↦ ?_
    by_cases hb : m * (b τ + W) ≤ n τ
    · have h4 := sum_subset_oddsWeight_le (linkProb_nonneg' (n := n) (τ := τ) hδ1 hq)
        (linkProb_lt_one hδ hq1) D (columnLinks τ m W b)
      simp only [hA₂, hb, true_and]
      exact h4.trans (mul_le_mul_of_nonneg_right (prod_columnLinks_le hm hJ hb) hZ0)
    · simp only [hA₂, hb, false_and, filter_false, sum_empty]
      positivity
  calc _ ≤ _ := h1
    _ ≤ _ := add_le_add h2 h3
    _ = _ := by ring

end LGT.CubicCells

end
