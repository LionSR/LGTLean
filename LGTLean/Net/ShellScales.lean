/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CubicOscillation
import LGTLean.Net.GoodShell
import LGTLean.Net.ShellBlocks
import LGTLean.Net.ShellIteration

/-!
# The influence of the surface of a box, from one scale

The iteration of `LGTLean/Net/ShellIteration.lean` for the cells of a box. Around a cell with the
corner `x` the sub-box `K_j` reaches `2 ^ j s` blocks to each side, and `d` is the distance of the
corner from the surface of the box, in blocks.

* `LGT.CubicCells.openProb_sub_le_exp_depth`: **let `p ≤ p'` be equal at all cells that are not
  links in the surface. There are `θ₀, K > 0` and `s₀`, which depend on `C₀`, `c₀` and `C₁` only,
  such that for `0 < θ ≤ θ₀`, `s ≥ s₀` and `φ K s³ e^{K θ s} ≤ 1`**

  `P'(i open) - P(i open) ≤ (e^{θ (s + 1)} + 2 e^{c₀ s / 2}) c i e^{-θ d(i)}`.

* `LGT.CubicCells.factor_openProb_sub_le_exp_depth`: the same for the random clusters with any
  factor for which good shells decouple the elements inside (`LGT.CubicCells.GoodShellsDecouple`).

The hypotheses are the influence `c i φ` of the outside of the smallest sub-box `K_0`, a bound
`C₀ k³ e^{-c₀ k}` for the probability that a shell of the width `k` is not good, and a bound `C₁`
for the sum of `c` over the cells of a block. That a good shell decouples is proved in
`LGTLean/Net/GoodShell.lean`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Filter Topology LGT.SpinClusters

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.CubicCells

/-! ### The numbers -/

/-- The bound for the probability that a shell of the width `k` is not good. -/
def shellBound (C₀ c₀ k : ℝ) : ℝ := min 1 (C₀ * k ^ 3 * Real.exp (-(c₀ * k)))

theorem shellBound_nonneg {C₀ c₀ k : ℝ} (hC : 0 ≤ C₀) (hk : 0 ≤ k) : 0 ≤ shellBound C₀ c₀ k :=
  le_min zero_le_one (by positivity)

/-- **The products of the bounds** for the shells of the widths `2 ^ i s`. -/
theorem prod_shellBound_le {C₀ c₀ : ℝ} (hC : 0 ≤ C₀) (hc : 0 < c₀) : ∃ s₀ : ℕ, ∀ s ≥ s₀, ∀ j : ℕ,
    ∏ i ∈ range j, shellBound C₀ c₀ (2 ^ i * s) ≤ Real.exp (-(c₀ / 2 * ((2 ^ j - 1) * s))) := by
  have h1 : Tendsto (fun x : ℝ ↦ C₀ * (x ^ 3 * Real.exp (-(c₀ / 2 * x)))) atTop (𝓝 (C₀ * 0)) := by
    refine Tendsto.const_mul _ ?_
    have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
    have h3 := (h2.comp (tendsto_id.const_mul_atTop (half_pos hc))).const_mul ((c₀ / 2) ^ 3)⁻¹
    rw [mul_zero] at h3
    refine h3.congr fun x ↦ ?_
    simp only [Function.comp, id, mul_pow]
    field_simp
  rw [mul_zero] at h1
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (h1.eventually (ge_mem_nhds one_pos))
  refine ⟨⌈x₀⌉₊, fun s hs j ↦ ?_⟩
  have hs' : x₀ ≤ s := (Nat.le_ceil x₀).trans (Nat.cast_le.2 hs)
  have h2 : ∀ i : ℕ, shellBound C₀ c₀ (2 ^ i * s) ≤ Real.exp (-(c₀ / 2 * (2 ^ i * s))) := fun i ↦ by
    have h3 : x₀ ≤ 2 ^ i * s :=
      hs'.trans (le_mul_of_one_le_left (Nat.cast_nonneg s) (one_le_pow₀ one_le_two))
    have h4 := hx₀ _ h3
    refine (min_le_right _ _).trans ?_
    rw [show -(c₀ * (2 ^ i * (s : ℝ))) = -(c₀ / 2 * (2 ^ i * s)) + -(c₀ / 2 * (2 ^ i * s)) by ring,
      Real.exp_add, ← mul_assoc]
    refine mul_le_of_le_one_left (Real.exp_nonneg _) ?_
    rwa [mul_assoc]
  refine (prod_le_prod₀ (fun i _ ↦ shellBound_nonneg hC (by positivity)) fun i _ ↦ h2 i).trans ?_
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.2 (le_of_eq ?_)
  rw [sum_neg_distrib, ← mul_sum, ← sum_mul]
  have h3 := geom_sum_eq (x := (2 : ℝ)) (by norm_num) j
  rw [h3]
  norm_num

/-- **The sum over the shells.** -/
theorem exists_sum_shells_le {c : ℝ} (hc : 0 < c) : ∃ G : ℝ, 0 < G ∧ ∀ θ, 0 ≤ θ → θ ≤ c / 4 →
    ∀ s : ℕ, 1 ≤ s → ∀ N : ℕ, ∑ j ∈ range N, Real.exp (-(c * ((2 ^ j - 1) * s))) *
      ((2 ^ j * s) ^ 3 * Real.exp (θ * (2 * (2 ^ j * s)))) ≤ G * s ^ 3 * Real.exp (2 * θ * s) := by
  let g : ℕ → ℝ := fun k ↦ (k : ℝ) ^ 3 * Real.exp (-(c / 2) * k) * Real.exp (c / 2)
  have hg0 : ∀ k, 0 ≤ g k := fun k ↦ by positivity
  have hg : Summable fun j : ℕ ↦ g (2 ^ j) :=
    ((Real.summable_pow_mul_exp_neg_nat_mul 3 (half_pos hc)).mul_right _).comp_injective
      (Nat.pow_right_injective le_rfl)
  refine ⟨∑' j : ℕ, g (2 ^ j) + 1, add_pos_of_nonneg_of_pos (tsum_nonneg fun j ↦ hg0 _) one_pos,
    fun θ hθ hθc s hs N ↦ ?_⟩
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
  have h1 : ∀ j : ℕ, Real.exp (-(c * ((2 ^ j - 1) * s))) *
      ((2 ^ j * s) ^ 3 * Real.exp (θ * (2 * (2 ^ j * s)))) ≤
        g (2 ^ j) * (s ^ 3 * Real.exp (2 * θ * s)) := fun j ↦ by
    have hy : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    have h2 : -(c * ((2 ^ j - 1) * s)) + θ * (2 * (2 ^ j * s)) ≤
        -(c / 2) * 2 ^ j + c / 2 + 2 * θ * s := by
      have h3 : 0 ≤ ((2 : ℝ) ^ j - 1) * s := mul_nonneg (by linarith) (by linarith)
      have h4 : (2 : ℝ) ^ j - 1 ≤ (2 ^ j - 1) * s := le_mul_of_one_le_right (by linarith) hs1
      have h5 := mul_le_mul_of_nonneg_right hθc h3
      have h6 := mul_le_mul_of_nonneg_left h4 (half_pos hc).le
      nlinarith
    calc _ = (2 ^ j) ^ 3 * s ^ 3 *
          Real.exp (-(c * ((2 ^ j - 1) * s)) + θ * (2 * (2 ^ j * s))) := by
          rw [Real.exp_add]; ring
      _ ≤ (2 ^ j) ^ 3 * s ^ 3 * Real.exp (-(c / 2) * 2 ^ j + c / 2 + 2 * θ * s) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) (by positivity)
      _ = _ := by
          simp only [g]
          rw [Real.exp_add, Real.exp_add]
          push_cast
          ring
  calc _ ≤ ∑ j ∈ range N, g (2 ^ j) * (s ^ 3 * Real.exp (2 * θ * s)) := sum_le_sum fun j _ ↦ h1 j
    _ = (∑ j ∈ range N, g (2 ^ j)) * (s ^ 3 * Real.exp (2 * θ * s)) := (sum_mul _ _ _).symm
    _ ≤ (∑' j : ℕ, g (2 ^ j) + 1) * (s ^ 3 * Real.exp (2 * θ * s)) :=
        mul_le_mul_of_nonneg_right ((hg.sum_le_tsum _ fun j _ ↦ hg0 _).trans (by linarith))
          (by positivity)
    _ = _ := by ring

/-! ### The cells around a cell -/

variable {n : Fin 3 → ℕ}

/-- The lowest corner of a cell. -/
def cellCorner : BoxPlaq n ⊕ BoxLink n → BoxVertex n
  | .inl p => p.val.1
  | .inr l => l.val.1

section

variable (τ : Fin 3) (m : ℕ)

/-- The lower corner of the sub-box with `k` blocks to each side of a vertex. -/
def ballLo (x : BoxVertex n) (k : ℕ) (j : Fin 3) : ℕ := x j - blockSide τ m j * k

/-- The upper corner of the sub-box with `k` blocks to each side of a vertex. -/
def ballHi (x : BoxVertex n) (k : ℕ) (j : Fin 3) : ℕ := x j + blockSide τ m j * k

/-- The sub-box with `k` blocks to each side of a vertex is in the interior of the box. -/
def IsDeep (x : BoxVertex n) (k : ℕ) : Prop :=
  ∀ j, blockSide τ m j * k < (x j : ℕ) ∧ (x j : ℕ) + blockSide τ m j * k < n j

/-- The distance of a vertex from the surface of the box, in blocks. -/
def depth (x : BoxVertex n) : ℝ :=
  univ.inf' univ_nonempty fun j ↦
    min ((x j : ℕ) : ℝ) ((n j : ℝ) - ((x j : ℕ) : ℝ)) / blockSide τ m j

end

variable {τ : Fin 3} {m : ℕ}

theorem lt_depth_iff (hm : 0 < m) {x : BoxVertex n} {k : ℕ} :
    (k : ℝ) < depth τ m x ↔ IsDeep τ m x k := by
  rw [depth, lt_inf'_iff]
  refine ⟨fun h j ↦ ?_, fun h j _ ↦ ?_⟩
  · have h1 := h j (mem_univ j)
    have h0 : (0 : ℝ) < blockSide τ m j := Nat.cast_pos.2 (blockSide_pos hm j)
    rw [lt_div_iff₀ h0, lt_min_iff, lt_sub_iff_add_lt] at h1
    have h2 : ((k * blockSide τ m j : ℕ) : ℝ) < ((x j : ℕ) : ℝ) := by push_cast; exact h1.1
    have h3 : ((k * blockSide τ m j + (x j : ℕ) : ℕ) : ℝ) < (n j : ℝ) := by push_cast; exact h1.2
    rw [Nat.cast_lt] at h2 h3
    rw [mul_comm]
    exact ⟨h2, by omega⟩
  · have h0 : (0 : ℝ) < blockSide τ m j := Nat.cast_pos.2 (blockSide_pos hm j)
    obtain ⟨h1, h2⟩ := h j
    rw [mul_comm] at h1 h2
    rw [lt_div_iff₀ h0, lt_min_iff, lt_sub_iff_add_lt]
    constructor
    · exact_mod_cast h1
    · rw [add_comm]
      exact_mod_cast h2

theorem depth_nonneg (x : BoxVertex n) : 0 ≤ depth τ m x := by
  rw [depth, le_inf'_iff]
  intro j _
  have h1 : ((x j : ℕ) : ℝ) ≤ n j := Nat.cast_le.2 (Nat.lt_succ_iff.1 (x j).isLt)
  exact div_nonneg (le_min (Nat.cast_nonneg _) (sub_nonneg.2 h1)) (Nat.cast_nonneg _)

/-- The distance from the surface changes by at most the distance of the vertices. -/
theorem depth_le_add (hm : 0 < m) {x y : BoxVertex n} {k : ℕ}
    (h : ∀ j, ballLo τ m x k j ≤ (y j : ℕ) ∧ (y j : ℕ) ≤ ballHi τ m x k j) :
    depth τ m x - k ≤ depth τ m y := by
  rw [depth, depth, le_inf'_iff]
  intro j _
  have h0 : (0 : ℝ) < blockSide τ m j := Nat.cast_pos.2 (blockSide_pos hm j)
  rw [sub_le_iff_le_add]
  refine (inf'_le _ (mem_univ j)).trans ?_
  obtain ⟨h1, h2⟩ := h j
  simp only [ballLo, ballHi] at h1 h2
  have h3 : ((x j : ℕ) : ℝ) ≤ (y j : ℕ) + blockSide τ m j * k := by
    exact_mod_cast (show (x j : ℕ) ≤ y j + blockSide τ m j * k by omega)
  have h4 : ((y j : ℕ) : ℝ) ≤ (x j : ℕ) + blockSide τ m j * k := by exact_mod_cast h2
  rw [div_le_iff₀ h0, add_mul, div_mul_cancel₀ _ h0.ne']
  have h5 := min_le_left ((x j : ℕ) : ℝ) ((n j : ℝ) - ((x j : ℕ) : ℝ))
  have h6 := min_le_right ((x j : ℕ) : ℝ) ((n j : ℝ) - ((x j : ℕ) : ℝ))
  rw [← sub_le_iff_le_add]
  exact le_min (by linarith) (by linarith)

theorem cellsIn_mono {lo hi lo' hi' : Fin 3 → ℕ} (h : ∀ j, lo' j ≤ lo j) (h' : ∀ j, hi j ≤ hi' j) :
    cellsIn (n := n) lo hi ⊆ cellsIn lo' hi' := by
  rintro (p | l) he
  · exact mem_cellsIn_inl.2 fun j ↦ by
      have := mem_cellsIn_inl.1 he j; have := h j; have := h' j; omega
  · exact mem_cellsIn_inr.2 fun j ↦ by
      have := mem_cellsIn_inr.1 he j; have := h j; have := h' j; omega

theorem corner_of_mem_cellsIn {lo hi : Fin 3 → ℕ} {i : BoxPlaq n ⊕ BoxLink n}
    (h : i ∈ cellsIn lo hi) (j : Fin 3) :
    lo j ≤ (cellCorner i j : ℕ) ∧ (cellCorner i j : ℕ) ≤ hi j := by
  rcases i with p | l
  · have := mem_cellsIn_inl.1 h j
    exact ⟨this.1, (Nat.le_add_right _ _).trans this.2⟩
  · have := mem_cellsIn_inr.1 h j
    exact ⟨this.1, (Nat.le_add_right _ _).trans this.2⟩

variable (τ m) in
/-- The cells of the sub-box with `k` blocks to each side of a vertex. -/
def ballCells (x : BoxVertex n) (k : ℕ) : Finset (BoxPlaq n ⊕ BoxLink n) :=
  cellsIn (ballLo τ m x k) (ballHi τ m x k)

theorem ballCells_mono (x : BoxVertex n) {k k' : ℕ} (h : k ≤ k') :
    ballCells τ m x k ⊆ ballCells τ m x k' := by
  have h1 := fun j ↦ Nat.mul_le_mul_left (blockSide τ m j) h
  exact cellsIn_mono (fun j ↦ Nat.sub_le_sub_left (h1 j) _) fun j ↦ Nat.add_le_add_left (h1 j) _

theorem mem_ballCells_self (hm : 0 < m) {k : ℕ} (hk : 0 < k) (i : BoxPlaq n ⊕ BoxLink n) :
    i ∈ ballCells τ m (cellCorner i) k := by
  have h1 : ∀ j, 1 ≤ blockSide τ m j * k := fun j ↦ Nat.mul_pos (blockSide_pos hm j) hk
  rcases i with p | l
  · refine mem_cellsIn_inl.2 fun j ↦ ⟨Nat.sub_le _ _, ?_⟩
    have := h1 j
    change (p.val.1 j : ℕ) + _ ≤ (p.val.1 j : ℕ) + _
    split_ifs <;> omega
  · refine mem_cellsIn_inr.2 fun j ↦ ⟨Nat.sub_le _ _, ?_⟩
    have := h1 j
    change (l.val.1 j : ℕ) + _ ≤ (l.val.1 j : ℕ) + _
    split_ifs <;> omega

/-- A sub-box in the interior contains no link in the surface. -/
theorem not_isBoundaryCell_of_isDeep {x : BoxVertex n} {k : ℕ} (hx : IsDeep τ m x k)
    {i : BoxPlaq n ⊕ BoxLink n} (hi : i ∈ ballCells τ m x k) : ¬IsBoundaryCell i := by
  rcases i with p | l
  · exact fun h ↦ h
  · rintro ⟨j, hj, h⟩
    have h1 := corner_of_mem_cellsIn hi j
    have h2 := hx j
    simp only [cellCorner, ballLo, ballHi] at h1
    omega

theorem isDeep_mono {x : BoxVertex n} {k k' : ℕ} (h : k ≤ k') (hx : IsDeep τ m x k') :
    IsDeep τ m x k := fun j ↦ by
  have h1 := Nat.mul_le_mul_left (blockSide τ m j) h
  have h2 := hx j
  omega

open scoped Classical in
/-- **The sum over the cells of a sub-box**, from the sums over the blocks. -/
theorem sum_ballCells_le (hm : 0 < m) {c : BoxPlaq n ⊕ BoxLink n → ℝ} (hc : ∀ i, 0 ≤ c i) {C₁ : ℝ}
    (hC₁ : ∀ b : BoxVertex n, ∑ i with vertexBlock τ m (cellCorner i) = b ∧ ¬IsBoundaryCell i, c i ≤
        C₁)
    {x : BoxVertex n} {k : ℕ} (hx : IsDeep τ m x k) :
    ∑ i ∈ ballCells τ m x k, c i ≤ (2 * k + 1) ^ 3 * C₁ := by
  have hC₁0 : 0 ≤ C₁ := (sum_nonneg fun i _ ↦ hc i).trans (hC₁ (vertexBlock τ m x))
  let B : Finset (BoxVertex n) := {b | ∀ j, (x j : ℕ) / blockSide τ m j ≤ b j + k ∧
    (b j : ℕ) ≤ (x j : ℕ) / blockSide τ m j + k}
  have hB : ∀ i ∈ ballCells τ m x k, vertexBlock τ m (cellCorner i) ∈ B := fun i hi ↦ by
    refine mem_filter.2 ⟨mem_univ _, fun j ↦ ?_⟩
    have h0 := blockSide_pos (τ := τ) hm j
    obtain ⟨h1, h2⟩ := corner_of_mem_cellsIn hi j
    simp only [ballLo, ballHi] at h1 h2
    change _ ≤ (cellCorner i j : ℕ) / _ + k ∧ (cellCorner i j : ℕ) / _ ≤ _
    constructor
    · rw [← Nat.add_mul_div_left _ _ h0]
      exact Nat.div_le_div_right (by omega)
    · rw [← Nat.add_mul_div_left _ _ h0]
      exact Nat.div_le_div_right h2
  have hcard : #B ≤ (2 * k + 1) ^ 3 := by
    refine (card_le_card_of_injOn (t := Fintype.piFinset fun j : Fin 3 ↦
      Icc ((x j : ℕ) / blockSide τ m j - k) ((x j : ℕ) / blockSide τ m j + k))
        (fun b j ↦ (b j : ℕ)) (fun b hb ↦ Fintype.mem_piFinset.2 fun j ↦ mem_Icc.2 ?_)
          fun b _ b' _ h ↦ funext fun j ↦ Fin.ext (congrFun h j)).trans ?_
    · have h1 := (mem_filter.1 hb).2 j
      dsimp only
      omega
    · rw [Fintype.card_piFinset]
      refine (prod_le_prod (g := fun _ ↦ 2 * k + 1) fun j _ ↦ ?_).trans (by simp)
      rw [Nat.card_Icc]
      omega
  calc ∑ i ∈ ballCells τ m x k, c i
      = ∑ b ∈ B, ∑ i ∈ ballCells τ m x k with vertexBlock τ m (cellCorner i) = b, c i :=
        (sum_fiberwise_of_maps_to hB _).symm
    _ ≤ ∑ _b ∈ B, C₁ := sum_le_sum fun b _ ↦ (sum_le_sum_of_subset_of_nonneg (fun i hi ↦ by
        obtain ⟨h1, h2⟩ := mem_filter.1 hi
        exact mem_filter.2 ⟨mem_univ _, h2, not_isBoundaryCell_of_isDeep hx h1⟩)
          fun i _ _ ↦ hc i).trans (hC₁ b)
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hC₁0
        exact_mod_cast hcard

/-! ### The iteration -/

/-- **Good shells decouple** the elements inside from those outside, for the random clusters with
the factor `f` and any probabilities. -/
def GoodShellsDecouple (f : ClusterFactor (BoxPlaq n ⊕ BoxLink n)) : Prop :=
  ∀ lo hi lo' hi' : Fin 3 → ℕ, (∀ j, hi' j ≤ n j) → (∀ j, lo' j < lo j ∧ hi j < hi' j) →
    ∀ (p : BoxPlaq n ⊕ BoxLink n → ℝ), ∀ i ∈ cellsIn lo hi, ∀ η η',
      η ∩ (cellsIn lo' hi' \ cellsIn lo hi) ∈ goodShells lo hi lo' hi' →
      η ∩ (cellsIn lo' hi' \ cellsIn lo hi) = η' ∩ (cellsIn lo' hi' \ cellsIn lo hi) →
        FactorClusters.openProb f (outerValues (cellsIn lo hi) p η) i =
          FactorClusters.openProb f (outerValues (cellsIn lo hi) p η') i

open scoped Classical in
/-- **The influence of the surface decays exponentially**, for any factor `f` for which good shells
decouple the elements inside. See the module docstring. -/
theorem factor_openProb_sub_le_exp_depth {C₀ c₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hc₀ : 0 < c₀)
    (hC₁0 : 0 ≤ C₁) :
    ∃ θ₀ > 0, ∃ K > 0, ∃ s₀ : ℕ, ∀ θ, 0 < θ → θ ≤ θ₀ → ∀ s ≥ s₀, ∀ φ, 0 ≤ φ →
      φ * (K * s ^ 3 * Real.exp (K * θ * s)) ≤ 1 →
      ∀ (n : Fin 3 → ℕ) (τ : Fin 3) (m : ℕ), 0 < m →
      ∀ f : ClusterFactor (BoxPlaq n ⊕ BoxLink n), GoodShellsDecouple f →
      ∀ p p' c : BoxPlaq n ⊕ BoxLink n → ℝ,
      (∀ e, 0 ≤ p e) → (∀ e, p' e ≤ 1) → (∀ e, p e ≤ p' e) →
      (∀ e, ¬IsBoundaryCell e → p' e = p e) → (∀ i, 0 ≤ c i) →
      (∀ i, FactorClusters.openProb f p' i - FactorClusters.openProb f p i ≤ c i) →
      (∀ b : BoxVertex n, ∑ i with vertexBlock τ m (cellCorner i) = b ∧ ¬IsBoundaryCell i, c i ≤ C₁)
          →
      -- the influence of the outside of the smallest sub-box
      (∀ i, IsDeep τ m (cellCorner i) s → ∀ η η', η ⊆ η' →
        FactorClusters.openProb f (outerValues (ballCells τ m (cellCorner i) s) p η') i -
          FactorClusters.openProb f (outerValues (ballCells τ m (cellCorner i) s) p η) i ≤
            c i * φ) →
      -- the probability that a shell is not good
      (∀ (x : BoxVertex n) (k : ℕ), s ≤ k → IsDeep τ m x (2 * k) → ∀ η,
        FactorClusters.mean f (outerValues (ballCells τ m x (2 * k)) p η) (fun O ↦
          if O ∩ (ballCells τ m x (2 * k) \ ballCells τ m x k) ∈ goodShells (ballLo τ m x k)
            (ballHi τ m x k) (ballLo τ m x (2 * k)) (ballHi τ m x (2 * k)) then 0 else 1) ≤
          shellBound C₀ c₀ k) →
      ∀ i, FactorClusters.openProb f p' i - FactorClusters.openProb f p i ≤
        (Real.exp (θ * (s + 1)) + 2 * Real.exp (c₀ / 2 * s)) * c i *
          Real.exp (-(θ * depth τ m (cellCorner i))) := by
  obtain ⟨s₁, hs₁⟩ := prod_shellBound_le hC₀ hc₀
  obtain ⟨G, hG, hsum⟩ := exists_sum_shells_le (half_pos hc₀)
  refine ⟨c₀ / 8, by positivity, 2 * (125 * C₁ * G) + 2, by positivity, max s₁ 1,
    fun θ hθ hθ₀ s hs φ hφ hφK n τ m hm f hf p p' c hp hp1 hpp' hpe hc hqc hC₁ hosc hbad i ↦ ?_⟩
  have hs1 : 1 ≤ s := (le_max_right _ _).trans hs
  have hsr : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs1
  set K := 2 * (125 * C₁ * G) + 2 with hK
  have hK2 : 2 ≤ K := by have : 0 ≤ C₁ * G := mul_nonneg hC₁0 hG.le; linarith
  have hS := hs₁ s ((le_max_left _ _).trans hs)
  -- the number of the shells
  let N : BoxPlaq n ⊕ BoxLink n → ℕ := fun i ↦
    Nat.findGreatest (fun k ↦ ((2 ^ k * s : ℕ) : ℝ) < depth τ m (cellCorner i)) (n 0)
  have hND : ∀ i, (s : ℝ) + 1 ≤ depth τ m (cellCorner i) →
      IsDeep τ m (cellCorner i) (2 ^ N i * s) := fun i hi ↦ by
    refine (lt_depth_iff hm).1 (Nat.findGreatest_spec (P := fun k ↦
      ((2 ^ k * s : ℕ) : ℝ) < depth τ m (cellCorner i)) (Nat.zero_le _) ?_)
    rw [pow_zero, one_mul]
    linarith
  have hNd : ∀ i, depth τ m (cellCorner i) ≤ 2 * (2 ^ N i * s) := fun i ↦ by
    rw [← mul_assoc, ← pow_succ']
    by_contra h
    have h1 : ((2 ^ (N i + 1) * s : ℕ) : ℝ) < depth τ m (cellCorner i) := by
      push_cast
      exact not_le.1 h
    have h2 : N i + 1 ≤ n 0 := by
      have h3 := ((lt_depth_iff hm).1 h1 0).1
      have h4 := Nat.lt_two_pow_self (n := N i + 1)
      have h5 := Nat.le_mul_of_pos_left (2 ^ (N i + 1) * s) (blockSide_pos (τ := τ) hm 0)
      have h6 := Nat.le_mul_of_pos_right (2 ^ (N i + 1)) hs1
      have h7 := (cellCorner i 0).isLt
      omega
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) h2 h1
  have hdeep : ∀ i, (s : ℝ) + 1 ≤ depth τ m (cellCorner i) → ∀ j ≤ N i,
      IsDeep τ m (cellCorner i) (2 ^ j * s) := fun i hi j hj ↦
    isDeep_mono (Nat.mul_le_mul_right s (Nat.pow_le_pow_right two_pos hj)) (hND i hi)
  have hsucc : ∀ j, 2 ^ (j + 1) * s = 2 * (2 ^ j * s) := fun j ↦ by rw [pow_succ]; ring
  have key := FactorClusters.openProb_sub_le_exp (f := f) (p := p) (p' := p') (c := c)
    (d := fun i ↦ depth τ m (cellCorner i)) (ε := fun j ↦ shellBound C₀ c₀ (2 ^ j * s))
    (r := fun j ↦ 2 * (2 ^ j * s)) (W := fun j ↦ 125 * C₁ * (2 ^ j * s) ^ 3) (n := N)
    (K := fun i j ↦ ballCells τ m (cellCorner i) (2 ^ j * s))
    (Q := fun i j ↦ ballCells τ m (cellCorner i) (2 ^ (j + 1) * s) \
      ballCells τ m (cellCorner i) (2 ^ j * s))
    (good := fun i j ↦ goodShells (ballLo τ m (cellCorner i) (2 ^ j * s))
      (ballHi τ m (cellCorner i) (2 ^ j * s)) (ballLo τ m (cellCorner i) (2 ^ (j + 1) * s))
        (ballHi τ m (cellCorner i) (2 ^ (j + 1) * s)))
    (φ := φ) (θ := θ) (D := s + 1) (C := Real.exp (c₀ / 2 * s)) (N := n 0) hp hp1 hpp' hφ hθ.le hc
    (fun j ↦ shellBound_nonneg hC₀ (by positivity)) (fun j ↦ by positivity)
    (fun i ↦ depth_nonneg _) (fun i ↦ Nat.findGreatest_le _) hqc
    (fun i hi e he ↦ hpe e (not_isBoundaryCell_of_isDeep (hND i hi) he))
    (fun i hi η η' h ↦ by
      have h1 := hosc i (by simpa using hdeep i hi 0 (Nat.zero_le _)) η η' h
      simpa only [pow_zero, one_mul] using h1)
    (fun i hi j hj ↦ ballCells_mono _
      (Nat.mul_le_mul_right s (Nat.pow_le_pow_right two_pos (Nat.le_succ j))))
    (fun i hi j hj ↦ sdiff_disjoint) ?_ ?_ ?_ ?_ ?_ ?_ i
  · refine key.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hc i))
      (Real.exp_nonneg _))
    refine max_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_of_le (Real.exp_nonneg _) ?_)
    have h1 : φ ≤ 1 := by
      refine le_trans (le_mul_of_one_le_right hφ ?_) hφK
      have h2 : (1 : ℝ) ≤ s ^ 3 := one_le_pow₀ hsr
      have h3 : 1 ≤ Real.exp (K * θ * s) := Real.one_le_exp (by positivity)
      nlinarith [mul_le_mul h2 h3 zero_le_one (by positivity)]
    have := Real.exp_pos (c₀ / 2 * s)
    nlinarith
  · -- good shells decouple
    intro i hi j hj η η' h1 h2
    have h3 := hdeep i hi (j + 1) hj
    refine hf _ _ _ _ (fun a ↦ (h3 a).2.le) (fun a ↦ ?_) p _
      (mem_ballCells_self hm (by positivity) i) _ _ h1 h2
    have h4 := h3 a
    have h5 : blockSide τ m a * (2 ^ j * s) < blockSide τ m a * (2 ^ (j + 1) * s) := by
      rw [hsucc]
      have := Nat.mul_pos (blockSide_pos (τ := τ) hm a) (show 0 < 2 ^ j * s by positivity)
      nlinarith
    simp only [ballLo, ballHi]
    omega
  · intro i hi j hj η
    have h1 := hbad (cellCorner i) (2 ^ j * s) (Nat.le_mul_of_pos_left s (by positivity))
      (hsucc j ▸ hdeep i hi (j + 1) hj) η
    simp only [← hsucc] at h1
    push_cast at h1
    exact h1
  · intro i hi j hj k hk
    have h1 := depth_le_add hm (corner_of_mem_cellsIn (mem_sdiff.1 hk).1)
    rw [hsucc] at h1
    push_cast at h1
    exact h1
  · intro i hi j hj
    refine (sum_le_sum_of_subset_of_nonneg sdiff_subset fun k _ _ ↦ hc k).trans
      ((sum_ballCells_le hm hc hC₁ (hdeep i hi (j + 1) hj)).trans ?_)
    rw [hsucc]
    have h1 : (1 : ℝ) ≤ 2 ^ j * s := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hsr
    have h2 : (2 * ((2 * (2 ^ j * s) : ℕ) : ℝ) + 1) ^ 3 ≤ (5 * (2 ^ j * s)) ^ 3 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      push_cast
      linarith
    exact (mul_le_mul_of_nonneg_right h2 hC₁0).trans (le_of_eq (by ring))
  · intro i hi
    refine (hS (N i)).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h1 := hNd i
    have h2 := mul_le_mul_of_nonneg_left h1 hθ.le
    have h3 : θ * (2 * (2 ^ N i * s)) ≤ c₀ / 8 * (2 * (2 ^ N i * s)) :=
      mul_le_mul_of_nonneg_right hθ₀ (by positivity)
    have h4 : 0 ≤ c₀ * (2 ^ N i * s) := by positivity
    linarith
  · -- the sum over the shells
    have h1 := hsum θ hθ.le (by linarith) s hs1 (n 0)
    have h2 : ∑ j ∈ range (n 0), (∏ i ∈ range j, shellBound C₀ c₀ (2 ^ i * s)) *
        (125 * C₁ * (2 ^ j * s) ^ 3 * Real.exp (θ * (2 * (2 ^ j * s)))) ≤
          125 * C₁ * (G * s ^ 3 * Real.exp (2 * θ * s)) := by
      refine le_trans (sum_le_sum fun j _ ↦ ?_)
        (mul_sum (range (n 0)) _ (125 * C₁) ▸ mul_le_mul_of_nonneg_left h1 (by positivity))
      refine (mul_le_mul_of_nonneg_right (hS j) (by positivity)).trans (le_of_eq (by ring))
    have h3 : Real.exp (2 * θ * s) ≤ Real.exp (K * θ * s) := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK2 hθ.le) (by positivity))
    have h4 : 125 * C₁ * (G * s ^ 3 * Real.exp (2 * θ * s)) ≤
        K * s ^ 3 * Real.exp (K * θ * s) / 2 := by
      have h5 : 125 * C₁ * G ≤ K / 2 := by linarith
      calc _ = 125 * C₁ * G * (s ^ 3 * Real.exp (2 * θ * s)) := by ring
        _ ≤ K / 2 * (s ^ 3 * Real.exp (K * θ * s)) :=
            mul_le_mul h5 (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
              (by positivity)
        _ = _ := by ring
    have h5 := mul_le_mul_of_nonneg_left (h2.trans h4) hφ
    linarith

open scoped Classical in
/-- **The influence of the surface decays exponentially.** See the module docstring. -/
theorem openProb_sub_le_exp_depth {C₀ c₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hc₀ : 0 < c₀) (hC₁0 : 0 ≤ C₁) :
    ∃ θ₀ > 0, ∃ K > 0, ∃ s₀ : ℕ, ∀ θ, 0 < θ → θ ≤ θ₀ → ∀ s ≥ s₀, ∀ φ, 0 ≤ φ →
      φ * (K * s ^ 3 * Real.exp (K * θ * s)) ≤ 1 →
      ∀ (n : Fin 3 → ℕ) (τ : Fin 3) (m : ℕ), 0 < m → ∀ p p' c : BoxPlaq n ⊕ BoxLink n → ℝ,
      (∀ e, 0 ≤ p e) → (∀ e, p' e ≤ 1) → (∀ e, p e ≤ p' e) →
      (∀ e, ¬IsBoundaryCell e → p' e = p e) → (∀ i, 0 ≤ c i) →
      (∀ i, openProb (boxSet n) p' i - openProb (boxSet n) p i ≤ c i) →
      (∀ b : BoxVertex n, ∑ i with vertexBlock τ m (cellCorner i) = b ∧ ¬IsBoundaryCell i, c i ≤ C₁)
          →
      -- the influence of the outside of the smallest sub-box
      (∀ i, IsDeep τ m (cellCorner i) s → ∀ η η', η ⊆ η' →
        openProb (boxSet n) (outerValues (ballCells τ m (cellCorner i) s) p η') i -
          openProb (boxSet n) (outerValues (ballCells τ m (cellCorner i) s) p η) i ≤ c i * φ) →
      -- the probability that a shell is not good
      (∀ (x : BoxVertex n) (k : ℕ), s ≤ k → IsDeep τ m x (2 * k) → ∀ η,
        mean (boxSet n) (outerValues (ballCells τ m x (2 * k)) p η) (fun O ↦
          if O ∩ (ballCells τ m x (2 * k) \ ballCells τ m x k) ∈ goodShells (ballLo τ m x k)
            (ballHi τ m x k) (ballLo τ m x (2 * k)) (ballHi τ m x (2 * k)) then 0 else 1) ≤
          shellBound C₀ c₀ k) →
      ∀ i, openProb (boxSet n) p' i - openProb (boxSet n) p i ≤
        (Real.exp (θ * (s + 1)) + 2 * Real.exp (c₀ / 2 * s)) * c i *
          Real.exp (-(θ * depth τ m (cellCorner i))) := by
  obtain ⟨θ₀, hθ₀, K, hK, s₀, H⟩ := factor_openProb_sub_le_exp_depth hC₀ hc₀ hC₁0
  exact ⟨θ₀, hθ₀, K, hK, s₀, fun θ hθ hθ' s hs φ hφ hφK n τ m hm ↦
    H θ hθ hθ' s hs φ hφ hφK n τ m hm (rankFactor (boxSet n))
      fun _ _ _ _ hn hK p _ hi _ _ ↦ openProb_congr_of_isGood hn hK p hi⟩

end LGT.CubicCells
