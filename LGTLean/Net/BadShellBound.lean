/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BadShellLaw
import LGTLean.Net.LongClusters

/-!
# Bad shells are rare

The random clusters of the plaquettes and links of a box, with `m` steps in the time direction `τ`
for a unit of time. Links in time are open with the probability parameter `1 - tanh (J / m)`, links
in space with `r ≤ 2 s / m`, and plaquettes with `q p`, where `1 - q p ≥ e^{-β/m}` for the
plaquettes with the normal direction `τ`.

* `LGT.CubicCells.HasFreeDecay`, `LGT.CubicCells.HasWiredDecay` — the decay of the correlations of
  the dual Ising model in a sub-box, with free boundary, and with one vertex for everything outside.
  **They are hypotheses here.**
* `LGT.CubicCells.exists_notGood_le`, and `LGT.CubicCells.exists_notGood_le_of_isBox` for a box
  inside of a larger system — **for `J > 0`, `β ≥ 0` and rates of decay `C₀`, `κ₁ > 0` there are
  `s₀ > 0`, `C` and `c > 0` such that for `0 ≤ s ≤ s₀` the shell between two sub-boxes
  `K ⊂ K'` with the width `N` in units of blocks is not good with a probability of at most
  `C N³ e^{-c N}`, given any values of all elements outside of `K'`.** The constants do not depend
  on `m`, on the box, on the sub-boxes, or on `N`; the side of `K'` is at most `A N` blocks.

* `LGT.CubicCells.exists_badDual_le` — the common part of the proof, for any weight of the closed
  plaquettes with a bound for joined sets of cubes (`LGT.CubicCells.HasJoinBound`). The Ising case
  is one instance; `LGTLean/Net/GroupBadShell.lean` has that for every finite abelian group.

This is the hypothesis `hbad` of `LGT.SpinClusters.openProb_sub_le_exp`, up to the two hypotheses on
the dual correlations.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.Ising LGT.Clusters LGT.SpinClusters

noncomputable section

namespace LGT.CubicCells

variable {n : Fin 3 → ℕ}

/-- **Decay with free boundary** in the sub-box with the corners `lo`, `hi`, in units of blocks. -/
def HasFreeDecay (τ : Fin 3) (m : ℕ) (lo hi : Fin 3 → ℕ) (q : BoxPlaq n → ℝ) (C₀ κ : ℝ) : Prop :=
  ∀ c c' : BoxCube n, InBox lo hi c → InBox lo hi c' → c ≠ c' →
    coupledMean (subEnds lo hi) (dualCoupling q (innerPlaqs n lo hi)) (spin {some c, some c'}) ≤
      C₀ * Real.exp (-(κ * blockDist (cubeBlock τ m c) (cubeBlock τ m c')))

/-- **Decay from the outside** of the sub-box: `r > 0` is a lower bound for the distance, in blocks,
of the cube from the outside. -/
def HasWiredDecay (τ : Fin 3) (m : ℕ) (lo hi : Fin 3 → ℕ) (q : BoxPlaq n → ℝ) (C₀ κ : ℝ) : Prop :=
  ∀ (c : BoxCube n) (r : ℕ), 0 < r → (∀ j, lo j / blockSide τ m j + r ≤ cubeBlock τ m c j ∧
      (cubeBlock τ m c j : ℕ) + r ≤ hi j / blockSide τ m j) →
    coupledMean (subEnds lo hi) (dualCoupling q (plaqSet n lo hi)) (spin {none, some c}) ≤
      C₀ * Real.exp (-(κ * r))

/-- The decay from the outside, with the distance in steps: the rounding to blocks costs a factor
`e^κ`. -/
theorem HasWiredDecay.of_steps {τ : Fin 3} {m : ℕ} (hm : 0 < m) {lo hi : Fin 3 → ℕ}
    {q : BoxPlaq n → ℝ} {C₀ κ : ℝ}
    (h : ∀ (c : BoxCube n) (r : ℕ), (∀ j, lo j + blockSide τ m j * r ≤ c j ∧
        (c j : ℕ) + blockSide τ m j * r < hi j) →
      coupledMean (subEnds lo hi) (dualCoupling q (plaqSet n lo hi)) (spin {none, some c}) ≤
        C₀ * Real.exp (-(κ * r))) :
    HasWiredDecay τ m lo hi q (C₀ * Real.exp κ) κ := fun c r hr hc ↦ by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  refine (h c r fun j ↦ ?_).trans (le_of_eq ?_)
  · have h0 := blockSide_pos (τ := τ) hm j
    obtain ⟨h1, h2⟩ := hc j
    have h3 : (cubeBlock τ m c j : ℕ) = c j / blockSide τ m j := rfl
    rw [h3] at h1 h2
    have e1 := Nat.div_add_mod (c j : ℕ) (blockSide τ m j)
    have e2 := Nat.mod_lt (c j : ℕ) h0
    have e3 := Nat.div_add_mod (lo j) (blockSide τ m j)
    have e4 := Nat.mod_lt (lo j) h0
    have e5 := Nat.mul_div_le (hi j) (blockSide τ m j)
    have e6 := Nat.mul_le_mul_left (blockSide τ m j) h1
    have e7 := Nat.mul_le_mul_left (blockSide τ m j) h2
    rw [Nat.succ_eq_add_one, mul_add, mul_add, mul_one] at e6 e7
    constructor <;> omega
  · rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

/-! ### The blocks of a sub-box -/

/-- The blocks between two corners. -/
def blocksIn (τ : Fin 3) (m : ℕ) (lo hi : Fin 3 → ℕ) : Finset (BoxVertex n) :=
  univ.filter fun b ↦ ∀ j, lo j / blockSide τ m j ≤ b j ∧ (b j : ℕ) ≤ hi j / blockSide τ m j

theorem card_blocksIn_le {τ : Fin 3} {m a : ℕ} {lo hi : Fin 3 → ℕ}
    (h : ∀ j, hi j / blockSide τ m j ≤ lo j / blockSide τ m j + a) :
    (blocksIn (n := n) τ m lo hi).card ≤ (a + 1) ^ 3 := by
  have h1 := card_le_card_of_injOn (s := blocksIn (n := n) τ m lo hi)
    (t := Fintype.piFinset fun j ↦ Finset.Icc (lo j / blockSide τ m j) (hi j / blockSide τ m j))
    (fun b j ↦ (b j : ℕ)) (fun b hb ↦ mem_coe.2 (Fintype.mem_piFinset.2 fun j ↦
      Finset.mem_Icc.2 ((mem_filter.1 hb).2 j)))
    fun b _ b' _ h ↦ funext fun j ↦ Fin.ext (congrFun h j)
  refine h1.trans ?_
  rw [Fintype.card_piFinset]
  calc _ ≤ ∏ _j : Fin 3, (a + 1) := prod_le_prod fun j _ ↦ by
        rw [Nat.card_Icc]
        have := h j
        omega
    _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]

/-- The data of a shell with a width of at least `2 R + 2 ρ + 4` blocks. -/
structure IsWide (τ : Fin 3) (m ρ R : ℕ) (n lo hi lo' hi' : Fin 3 → ℕ) : Prop where
  le : ∀ j, lo j ≤ hi j
  le_box : ∀ j, hi' j ≤ n j
  lower : ∀ j, lo' j / blockSide τ m j + (2 * R + 2 * ρ + 4) ≤ lo j / blockSide τ m j
  upper : ∀ j, hi j / blockSide τ m j + (2 * R + 2 * ρ + 4) ≤ hi' j / blockSide τ m j

theorem IsWide.lt {τ : Fin 3} {m ρ R : ℕ} {lo hi lo' hi' : Fin 3 → ℕ}
    (h : IsWide τ m ρ R n lo hi lo' hi') (j : Fin 3) : lo' j < hi' j := by
  have h1 := h.lower j
  have h2 := h.upper j
  have h3 := Nat.div_le_div_right (c := blockSide τ m j) (h.le j)
  by_contra h4
  have h5 := Nat.div_le_div_right (c := blockSide τ m j) (not_lt.1 h4)
  omega

/-- The blocks near `K` are inside `K'`, with a distance of `R + ρ + 2`. -/
theorem IsWide.mem_near {τ : Fin 3} {m ρ R : ℕ} {lo hi lo' hi' : Fin 3 → ℕ}
    (h : IsWide τ m ρ R n lo hi lo' hi') {y : BoxVertex n} (hy : y ∈ nearBlocks τ m lo hi (ρ + 2 +
        R))
    (j : Fin 3) : lo' j / blockSide τ m j + (R + ρ + 2) ≤ y j ∧
      (y j : ℕ) + (R + ρ + 2) ≤ hi' j / blockSide τ m j := by
  have h1 := h.lower j
  have h2 := h.upper j
  have h3 := (mem_filter.1 hy).2 j
  omega

/-! ### The explicit bound -/

/-- The bound for the sum over all blocks. -/
def blockSum (κ : ℝ) : ℝ := (2 / (1 - Real.exp (-(κ / 2 / 3)))) ^ 3

theorem blockSum_nonneg {κ : ℝ} (hκ : 0 ≤ κ) : 0 ≤ blockSum κ := by
  have h1 : Real.exp (-(κ / 2 / 3)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  exact pow_nonneg (div_nonneg zero_le_two (by linarith)) 3

/-- The cubes of the blocks near `K` are in `K'`. -/
theorem IsWide.inBox {τ : Fin 3} {m ρ R : ℕ} {lo hi lo' hi' : Fin 3 → ℕ}
    (hwide : IsWide τ m ρ R n lo hi lo' hi') (c : BoxCube n)
    (hc : cubeBlock τ m c ∈ nearBlocks τ m lo hi (ρ + 2 + R)) : InBox lo' hi' c := fun j ↦ by
    obtain ⟨h1, h2⟩ := hwide.mem_near hc j
    have h3 : (cubeBlock τ m c j : ℕ) = c j / blockSide τ m j := rfl
    rw [h3] at h1 h2
    constructor
    · by_contra h4
      have := Nat.div_le_div_right (c := blockSide τ m j) (not_le.1 h4).le
      omega
    · by_contra h4
      have := Nat.div_le_div_right (c := blockSide τ m j) (not_lt.1 h4)
      omega

/-- The blocks that are not near `K` have the distance `R` from those that are nearer. -/
theorem le_blockDist_of_near {τ : Fin 3} {m a R : ℕ} {lo hi : Fin 3 → ℕ} (hR : 0 < R)
    {x y : BoxVertex n} (hx : x ∈ nearBlocks τ m lo hi a) (hy : y ∉ nearBlocks τ m lo hi (a + R)) :
    (R : ℝ) ≤ blockDist x y := by
  by_contra h1
  have h2 := (blockDist_lt_iff hR).1 (not_le.1 h1)
  refine hy (mem_filter.2 ⟨mem_univ _, fun j ↦ ?_⟩)
  have h3 := (mem_filter.1 hx).2 j
  have h4 := h2 j
  omega

open scoped Classical in
/-- `LGT.Clusters.sum_isBad_le` for the blocks of the box, with the steps by links and plaquettes as
hypotheses. The weights are variables here. -/
private theorem sum_isBadDual_aux {τ : Fin 3} {m ρ R : ℕ} {lo hi lo' hi' : Fin 3 → ℕ}
    (hR : 0 < R) {w₁ : Finset (BoxPlaq n) → ℝ} {w₂ : Finset (BoxLink n) → ℝ}
    (hw₁ : ∀ O, 0 ≤ w₁ O) (hw₂ : ∀ O, 0 ≤ w₂ O) (hm₁ : IsMultiplicative (subEnds lo' hi') w₁)
    (hm₂ : IsMultiplicative linkEnds w₂) {c : BoxLink n → ℝ} (hc : ∀ l, 0 ≤ c l)
    {C κ ε δ₁ δ₂ : ℝ} (hC : 0 ≤ C) (hκ : 0 < κ)
    (hg₁ : ∀ x y, ∀ D ⊆ innerPlaqs n lo' hi', ∑ O ∈ D.powerset with
      Meets (subEnds lo' hi') (subBlock τ m lo' hi' x) (fun K ↦ y ∈ plaqBlocks τ m K)
        (cluster (subEnds lo' hi') O (subBlock τ m lo' hi' x)), w₁ O ≤
          C * Real.exp (-(κ * blockDist x y)) * ∑ O ∈ D.powerset, w₁ O)
    (hg₂ : ∀ y ℓ z, ∀ D ⊆ linkSet n lo' hi', ∑ O ∈ D.powerset with
      Meets linkEnds (linkEnds ℓ) (fun K ↦ ℓ ∈ K ∧ ℓ ∈ spaceLinkSet n τ ∧ y ∈ hullBlocks τ m K ∧
        z ∈ hullBlocks τ m K) (cluster linkEnds O (linkEnds ℓ)), w₂ O ≤
          c ℓ * Real.exp (-(κ * (blockDist y (linkBlock τ m ℓ) + blockDist (linkBlock τ m ℓ) z))) *
            ∑ O ∈ D.powerset, w₂ O)
    (hε : ∀ u, ∑ l with linkBlock τ m l = u, c l ≤ ε) (hε0 : 0 ≤ ε)
    (hsmall : C * ε * blockSum κ ^ 3 ≤ 1 / 2)
    (hδ₁ : ∑ O ∈ (linkSet n lo' hi').powerset with ∃ v, IsLong τ m ρ (cluster linkEnds O {v}),
      w₂ O ≤ δ₁ * ∑ O ∈ (linkSet n lo' hi').powerset, w₂ O)
    (hδ₂ : ∑ O ∈ (plaqSet n lo' hi').powerset with ∃ y ∈ nearBlocks τ m lo hi (ρ + 2 + R),
      ∃ v ∈ subBlock τ m lo' hi' y, Reach (subEnds lo' hi') O {none} v, w₁ O ≤
        δ₂ * ∑ O ∈ (plaqSet n lo' hi').powerset, w₁ O) :
    ∑ O₁ ∈ (plaqSet n lo' hi').powerset, ∑ O₂ ∈ (linkSet n lo' hi').powerset with
        IsBadDual τ m ρ R lo hi lo' hi' O₁ O₂, w₁ O₁ * w₂ O₂ ≤
      (δ₁ + δ₂ + (C * blockSum κ * (nearBlocks (n := n) τ m lo hi (ρ + 2 + R)).card +
        2 * (nearBlocks (n := n) τ m lo hi (ρ + 2)).card) * Real.exp (-(κ / 2 * R))) *
      ((∑ O ∈ (plaqSet n lo' hi').powerset, w₁ O) *
        ∑ O ∈ (linkSet n lo' hi').powerset, w₂ O) := by
  have hM : ∀ x : BoxVertex n, ∑ y, Real.exp (-((κ - κ / 2) * blockDist x y)) ≤ blockSum κ :=
    fun x ↦ by
      have h1 := sum_exp_blockDist_le (by linarith : 0 < κ / 2) x
      rwa [(by ring : κ - κ / 2 = κ / 2)]
  have hr : ∀ C ⊆ plaqSet n lo' hi',
      away (subEnds lo' hi') (plaqSet n lo' hi') C {none} ⊆ innerPlaqs n lo' hi' :=
    fun C _ ↦ away_subset_innerPlaqs subset_rfl
  have key := sum_isBad_le (Long := IsLong τ m ρ) hw₁ hw₂ hm₁ hm₂ plaqBlocks_empty hr
    blockDist_triangle blockDist_self hc hC (by linarith : 0 ≤ κ / 2) hg₁ hg₂
    (fun u ↦ by convert hε u) hε0 hM
    (blockSum_nonneg hκ.le) hsmall (fun x hx y hy ↦ le_blockDist_of_near hR hx hy)
    (δ₁ := δ₁) (δ₂ := δ₂) (by convert hδ₁) (by convert hδ₂)
  convert key
  exact Iff.rfl

/-- Decay with free boundary, for the numbers `T` of `LGT.CubicCells.HasJoinBound`. -/
def JoinFreeDecay (τ : Fin 3) (m : ℕ) (lo hi : Fin 3 → ℕ)
    (T : Finset (BoxPlaq n) → Option (BoxCube n) → Option (BoxCube n) → ℝ) (C₀ κ : ℝ) : Prop :=
  ∀ c c' : BoxCube n, InBox lo hi c → InBox lo hi c' → c ≠ c' →
    T (innerPlaqs n lo hi) (some c) (some c') ≤
      C₀ * Real.exp (-(κ * blockDist (cubeBlock τ m c) (cubeBlock τ m c')))

/-- Decay from the outside, for these numbers. -/
def JoinWiredDecay (τ : Fin 3) (m : ℕ) (lo hi : Fin 3 → ℕ)
    (T : Finset (BoxPlaq n) → Option (BoxCube n) → Option (BoxCube n) → ℝ) (C₀ κ : ℝ) : Prop :=
  ∀ (c : BoxCube n) (r : ℕ), 0 < r → (∀ j, lo j / blockSide τ m j + r ≤ cubeBlock τ m c j ∧
      (cubeBlock τ m c j : ℕ) + r ≤ hi j / blockSide τ m j) →
    T (plaqSet n lo hi) none (some c) ≤ C₀ * Real.exp (-(κ * r))

open scoped Classical in
/-- **The event of a bad shell for the product law**, for any weight of the closed plaquettes with a
bound for joined sets. -/
theorem sum_isBadDual_of_joinBound {τ : Fin 3} {m ρ R W : ℕ} {lo hi lo' hi' : Fin 3 → ℕ}
    (hm : 0 < m) (hR : 0 < R) (hW : 1 ≤ W) (hWρ : W + 1 ≤ ρ)
    (hwide : IsWide τ m ρ R n lo hi lo' hi')
    {J s κ r β C₀ : ℝ} (hJ : 0 < J) (hs : 0 ≤ s) (hκ : 0 < κ) (hκJ : 2 * κ ≤ J) (hr : 0 ≤ r)
    (hr1 : r < 1) (hrs : r ≤ 2 * (1 / m * s))
    (hsmall : 24 * (Real.exp (2 * κ) * s) * (1 + (J - 2 * κ)) ≤ J - 2 * κ)
    {w : Finset (BoxPlaq n) → ℝ} (hw : ∀ O, 0 ≤ w O)
    (hmul : IsMultiplicative (subEnds lo' hi') w)
    {t : BoxPlaq n → ℝ} {T : Finset (BoxPlaq n) → Option (BoxCube n) → Option (BoxCube n) → ℝ}
    (hsets : HasJoinBound lo' hi' w t T) (hβ : 0 ≤ β)
    (hqt : ∀ p : BoxPlaq n, p.val.2 = τ → Real.exp (-(β / m)) ≤ t p) (hC₀ : 0 ≤ C₀)
    (hfree : JoinFreeDecay τ m lo' hi' T C₀ κ) (hwired : JoinWiredDecay τ m lo' hi' T C₀ κ)
    (hsmall' : (1 + C₀ * Real.exp (2 * β)) * (24 * s * Real.exp (2 * (2 * κ))) *
      blockSum κ ^ 3 ≤ 1 / 2) :
    ∑ O₁ ∈ (plaqSet n lo' hi').powerset, ∑ O₂ ∈ (linkSet n lo' hi').powerset with
        IsBadDual τ m ρ R lo hi lo' hi' O₁ O₂,
        w O₁ *
          oddsWeight (linkOdds τ (Real.tanh (1 / m * J)) r) O₂ ≤
      (((linkSet n lo' hi').image (linkBlock τ m)).card *
          (24 * s * Real.exp (2 * κ * (1 - ρ / 2)) + Real.exp (-(J * W))) +
        (nearBlocks (n := n) τ m lo hi (ρ + 2 + R)).card *
          (C₀ * Real.exp (-(κ * (R + ρ + 2 : ℕ))) * Real.exp β) +
        ((1 + C₀ * Real.exp (2 * β)) * blockSum κ *
          (nearBlocks (n := n) τ m lo hi (ρ + 2 + R)).card +
          2 * (nearBlocks (n := n) τ m lo hi (ρ + 2)).card) * Real.exp (-(κ / 2 * R))) *
      ((∑ O ∈ (plaqSet n lo' hi').powerset, w O) *
        ∑ O ∈ (linkSet n lo' hi').powerset,
          oddsWeight (linkOdds τ (Real.tanh (1 / m * J)) r) O) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hδ : 0 < Real.tanh (1 / m * J) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.cosh_pos _)
  have hodd := linkOdds_nonneg (n := n) (τ := τ) hδ (Real.tanh_lt_one _).le hr hr1
  have hne₂ : ∀ l : BoxLink n, (linkEnds l).Nonempty := fun l ↦ ⟨_, mem_insert_self _ _⟩
  refine sum_isBadDual_aux hR hw
    (oddsWeight_nonneg hodd) hmul
    (isMultiplicative_oddsWeight hne₂ _) (stepWeight_nonneg (τ := τ) (κ := 2 * κ) hr)
    (by positivity) hκ
    (fun x y D hD ↦ sum_plaq_step_of_joinBound hm hw hsets hβ hqt hC₀ hfree x y hD)
    (fun y ℓ z D _ ↦ ?_) (fun u ↦ ?_) ?_ hsmall' ?_ ?_
  · have h1 := sum_hull_step_le (τ := τ) hm hJ hs (by linarith : 0 ≤ 2 * κ) hκJ hr hr1 hrs hsmall
      y ℓ z D
    rwa [mul_div_cancel_left₀ κ two_ne_zero] at h1
  · exact sum_stepWeight_le hm hr hrs u
  · positivity
  · have h1 := sum_isLong_le (τ := τ) hm hJ hs (by linarith : 0 ≤ 2 * κ) hκJ hr hr1 hrs hsmall hW
      (w := ρ) (by exact_mod_cast hWρ) (linkSet n lo' hi')
    convert h1
  · have h1 := sum_outside_of_joinBound hm hw hsets hβ hqt (by positivity) hwide.inBox
      fun c hc ↦ hwired c (R + ρ + 2) (by omega) fun j ↦ hwide.mem_near hc j
    convert h1

/-- The bound with the numbers of the blocks inserted. -/
private theorem badDual_numbers {τ : Fin 3} {m ρ R W a : ℕ} {lo hi lo' hi' : Fin 3 → ℕ}
    (hwide : IsWide τ m ρ R n lo hi lo' hi')
    (ha : ∀ j, hi' j / blockSide τ m j ≤ lo' j / blockSide τ m j + a)
    {J s κ β C₀ : ℝ} (hs : 0 ≤ s) (hκ : 0 < κ) (hC₀ : 0 ≤ C₀) :
    open scoped Classical in
    (((linkSet n lo' hi').image (linkBlock τ m)).card *
          (24 * s * Real.exp (2 * κ * (1 - ρ / 2)) + Real.exp (-(J * W))) +
        (nearBlocks (n := n) τ m lo hi (ρ + 2 + R)).card *
          (C₀ * Real.exp (-(κ * (R + ρ + 2 : ℕ))) * Real.exp β) +
        ((1 + C₀ * Real.exp (2 * β)) * blockSum κ *
          (nearBlocks (n := n) τ m lo hi (ρ + 2 + R)).card +
          2 * (nearBlocks (n := n) τ m lo hi (ρ + 2)).card) * Real.exp (-(κ / 2 * R))) ≤
      (a + 1) ^ 3 * (24 * s * Real.exp (2 * κ * (1 - ρ / 2)) + Real.exp (-(J * W)) +
        C₀ * Real.exp (-(κ * (R + ρ + 2 : ℕ))) * Real.exp β +
        ((1 + C₀ * Real.exp (2 * β)) * blockSum κ + 2) * Real.exp (-(κ / 2 * R))) := by
  classical
  -- the numbers of blocks
  have hB := card_blocksIn_le (n := n) ha
  have hY : (nearBlocks (n := n) τ m lo hi (ρ + 2 + R)).card ≤ (a + 1) ^ 3 :=
    (card_le_card fun y hy ↦ mem_filter.2 ⟨mem_univ _, fun j ↦ by
      have := hwide.mem_near hy j
      omega⟩).trans hB
  have hX : (nearBlocks (n := n) τ m lo hi (ρ + 2)).card ≤ (a + 1) ^ 3 :=
    (card_le_card fun y hy ↦ mem_filter.2 ⟨mem_univ _, fun j ↦ by
      have := (mem_filter.1 hy).2 j
      omega⟩).trans hY
  have hL : ((linkSet n lo' hi').image (linkBlock τ m)).card ≤ (a + 1) ^ 3 :=
    (card_le_card fun b hb ↦ by
      obtain ⟨l, hl, rfl⟩ := mem_image.1 hb
      have h2 := mem_linkSet.1 hl
      refine mem_filter.2 ⟨mem_univ _, fun j ↦ ?_⟩
      have h3 := h2 j
      exact ⟨Nat.div_le_div_right h3.1, Nat.div_le_div_right (by
        have : (l.val.1 j : ℕ) ≤ hi' j := by omega
        exact this)⟩).trans hB
  have hY' : ((nearBlocks (n := n) τ m lo hi (ρ + 2 + R)).card : ℝ) ≤ (a + 1) ^ 3 := by
    exact_mod_cast hY
  have hX' : ((nearBlocks (n := n) τ m lo hi (ρ + 2)).card : ℝ) ≤ (a + 1) ^ 3 := by
    exact_mod_cast hX
  have hL' : (((linkSet n lo' hi').image (linkBlock τ m)).card : ℝ) ≤ (a + 1) ^ 3 := by
    exact_mod_cast hL
  have hM := blockSum_nonneg hκ.le
  calc _ ≤ ((a : ℝ) + 1) ^ 3 *
          (24 * s * Real.exp (2 * κ * (1 - ρ / 2)) + Real.exp (-(J * W))) +
        ((a : ℝ) + 1) ^ 3 * (C₀ * Real.exp (-(κ * (R + ρ + 2 : ℕ))) * Real.exp β) +
        ((1 + C₀ * Real.exp (2 * β)) * blockSum κ * ((a : ℝ) + 1) ^ 3 +
          2 * ((a : ℝ) + 1) ^ 3) * Real.exp (-(κ / 2 * R)) := by gcongr
    _ = _ := by ring

/-! ### The choice of the constants -/

/-- The numbers in the bound for a shell of the width `N`, with `ρ` about `N / 8`. -/
private theorem shell_numbers {J β C₀ κ M s B : ℝ} {A N ρ : ℕ} (hκ : 0 < κ) (hκJ : 4 * κ ≤ J)
    (hC₀ : 0 ≤ C₀) (hM : 0 ≤ M) (hs1 : s ≤ 1) (hB : 0 ≤ B) (hρ2 : 2 ≤ ρ)
    (hN : 1 ≤ N) (hNρ : N ≤ 8 * ρ + 8) :
    ((A * N : ℕ) + 1 : ℝ) ^ 3 * (24 * s * Real.exp (2 * κ * (1 - ρ / 2)) +
        Real.exp (-(J * (ρ - 1 : ℕ))) + C₀ * Real.exp (-(κ * (ρ + ρ + 2 : ℕ))) * Real.exp β +
        (B * M + 2) * Real.exp (-(κ / 2 * ρ))) ≤
      (A + 1 : ℝ) ^ 3 * ((24 * Real.exp (2 * κ) + Real.exp J + C₀ * Real.exp β + (B * M + 2)) *
        Real.exp κ) * N ^ 3 * Real.exp (-(κ / 2 / 8 * N)) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set G : ℝ := 24 * Real.exp (2 * κ) + Real.exp J + C₀ * Real.exp β + (B * M + 2) with hG
  have hG0 : 0 ≤ G := by positivity
  have hρ2' : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ2
  have hρ1 : ((ρ - 1 : ℕ) : ℝ) = ρ - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hρ0 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
  have hρN : (N : ℝ) / 8 - 1 ≤ ρ := by
    have h3 : (N : ℝ) ≤ 8 * ρ + 8 := by exact_mod_cast hNρ
    linarith
  set x : ℝ := Real.exp (-(κ / 2 * ρ)) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have e1 : 24 * s * Real.exp (2 * κ * (1 - ρ / 2)) ≤ 24 * Real.exp (2 * κ) * x := by
    have h2 : Real.exp (2 * κ * (1 - ρ / 2)) ≤ Real.exp (2 * κ) * x := by
      rw [hx, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith
    calc _ ≤ 24 * 1 * (Real.exp (2 * κ) * x) := by gcongr
      _ = _ := by ring
  have e2 : Real.exp (-(J * (ρ - 1 : ℕ))) ≤ Real.exp J * x := by
    rw [hρ1, hx, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have e3 : C₀ * Real.exp (-(κ * (ρ + ρ + 2 : ℕ))) * Real.exp β ≤ C₀ * Real.exp β * x := by
    have h2 : Real.exp (-(κ * (ρ + ρ + 2 : ℕ))) ≤ x := by
      rw [hx]
      refine Real.exp_le_exp.2 ?_
      push_cast
      nlinarith
    calc _ ≤ C₀ * x * Real.exp β := by gcongr
      _ = _ := by ring
  have e4 : x ≤ Real.exp κ * Real.exp (-(κ / 2 / 8 * N)) := by
    rw [hx, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have e5 : ((A * N : ℕ) + 1 : ℝ) ^ 3 ≤ (A + 1 : ℝ) ^ 3 * (N : ℝ) ^ 3 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    push_cast
    linarith
  calc _ ≤ ((A * N : ℕ) + 1 : ℝ) ^ 3 * (G * x) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hG]
        linarith
    _ ≤ (A + 1 : ℝ) ^ 3 * (N : ℝ) ^ 3 *
          (G * (Real.exp κ * Real.exp (-(κ / 2 / 8 * N)))) := by gcongr
    _ = _ := by ring

open scoped Classical in
/-- **Bad shells are rare for the product law**, for any weight of the closed plaquettes with a
bound for joined sets; and the bound is at least one for the smallest shells. The constants depend
on `J`, `β`, `C₀`, `κ₁` and `A` only. -/
theorem exists_badDual_le {J β C₀ κ₁ : ℝ} (hJ : 0 < J) (hβ : 0 ≤ β) (hC₀ : 0 ≤ C₀)
    (hκ₁ : 0 < κ₁) (A : ℕ) : ∃ s₀ C c : ℝ, 0 < s₀ ∧ 0 < C ∧ 0 < c ∧
      (∀ N : ℕ, 0 < N → N < 16 → 1 ≤ C * N ^ 3 * Real.exp (-(c * N))) ∧
      ∀ (n lo hi lo' hi' : Fin 3 → ℕ) (τ : Fin 3) (m N : ℕ), 0 < m → 16 ≤ N →
      (∀ j, lo j ≤ hi j) → (∀ j, hi' j ≤ n j) →
      (∀ j, lo' j / blockSide τ m j + N ≤ lo j / blockSide τ m j) →
      (∀ j, hi j / blockSide τ m j + N ≤ hi' j / blockSide τ m j) →
      (∀ j, hi' j / blockSide τ m j ≤ lo' j / blockSide τ m j + A * N) →
      ∀ s ∈ Set.Icc 0 s₀, ∀ r : ℝ, 0 ≤ r → r < 1 → r ≤ 2 * (1 / m * s) →
      ∀ w : Finset (BoxPlaq n) → ℝ, (∀ O, 0 ≤ w O) → IsMultiplicative (subEnds lo' hi') w →
      ∀ (t : BoxPlaq n → ℝ) (T : Finset (BoxPlaq n) → Option (BoxCube n) → Option (BoxCube n) → ℝ),
      HasJoinBound lo' hi' w t T →
      (∀ p : BoxPlaq n, p.val.2 = τ → Real.exp (-(β / m)) ≤ t p) →
      JoinFreeDecay τ m lo' hi' T C₀ κ₁ → JoinWiredDecay τ m lo' hi' T C₀ κ₁ →
      ∑ O₁ ∈ (plaqSet n lo' hi').powerset, ∑ O₂ ∈ (linkSet n lo' hi').powerset with
          IsBadDual τ m (N / 8) (N / 8) lo hi lo' hi' O₁ O₂,
          w O₁ * oddsWeight (linkOdds τ (Real.tanh (1 / m * J)) r) O₂ ≤
        C * N ^ 3 * Real.exp (-(c * N)) *
          ((∑ O ∈ (plaqSet n lo' hi').powerset, w O) * ∑ O ∈ (linkSet n lo' hi').powerset,
            oddsWeight (linkOdds τ (Real.tanh (1 / m * J)) r) O) := by
  set κ : ℝ := min κ₁ (J / 4) with hκdef
  have hκ : 0 < κ := lt_min hκ₁ (by linarith)
  have hκκ : κ ≤ κ₁ := min_le_left _ _
  have hκJ : 4 * κ ≤ J := by have := min_le_right κ₁ (J / 4); linarith
  set M := blockSum κ with hM
  have hM0 : 0 ≤ M := blockSum_nonneg hκ.le
  set B : ℝ := 1 + C₀ * Real.exp (2 * β) with hB
  have hB0 : 0 < B := by positivity
  -- the constant in the bound
  set G : ℝ := 24 * Real.exp (2 * κ) + Real.exp J + C₀ * Real.exp β + (B * M + 2) with hG
  have hG1 : 1 ≤ G := by
    have h1 : 0 ≤ 24 * Real.exp (2 * κ) + Real.exp J + C₀ * Real.exp β + B * M := by positivity
    rw [hG]
    linarith
  set a₁ : ℝ := (J - 2 * κ) / (24 * Real.exp (2 * κ) * (1 + (J - 2 * κ))) with ha₁
  set a₂ : ℝ := 1 / (2 * (B * (24 * Real.exp (2 * (2 * κ))) * M ^ 3 + 1)) with ha₂
  have hJκ : 0 < J - 2 * κ := by linarith
  have hd₁ : 0 < 24 * Real.exp (2 * κ) * (1 + (J - 2 * κ)) := by positivity
  have hd₂ : 0 < 2 * (B * (24 * Real.exp (2 * (2 * κ))) * M ^ 3 + 1) := by positivity
  have hc : 0 < κ / 2 / 8 := by linarith
  refine ⟨min 1 (min a₁ a₂), (A + 1 : ℝ) ^ 3 * (G * Real.exp κ), κ / 2 / 8,
    lt_min one_pos (lt_min (div_pos hJκ hd₁) (div_pos one_pos hd₂)), by positivity, hc,
      fun N hN hN16 ↦ ?_, ?_⟩
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : 1 ≤ Real.exp κ * Real.exp (-(κ / 2 / 8 * N)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h2 : (N : ℝ) ≤ 16 := by exact_mod_cast hN16.le
      nlinarith
    have h2 : (1 : ℝ) ≤ (A + 1 : ℝ) ^ 3 := one_le_pow₀ (by
      have := Nat.cast_nonneg (α := ℝ) A
      linarith)
    have h3 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN1
    calc (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
      _ ≤ (A + 1 : ℝ) ^ 3 * G * (N : ℝ) ^ 3 * (Real.exp κ * Real.exp (-(κ / 2 / 8 * N))) := by
          gcongr
      _ = _ := by ring
  intro n lo hi lo' hi' τ m N hm hN hle hbox hlower hupper hA s hs r hr hr1 hrs w hw hmul t T hsets
    hqt hfree hwired
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hs1 : s ≤ 1 := hs.2.trans (min_le_left _ _)
  have hsa₁ : s ≤ a₁ := hs.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsa₂ : s ≤ a₂ := hs.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  set ρ := N / 8 with hρ
  have hρ2 : 2 ≤ ρ := by omega
  have hwide : IsWide τ m ρ ρ n lo hi lo' hi' :=
    ⟨hle, hbox, fun j ↦ by have := hlower j; omega, fun j ↦ by have := hupper j; omega⟩
  have hfree' : JoinFreeDecay τ m lo' hi' T C₀ κ := fun c c' h1 h2 h3 ↦
    (hfree c c' h1 h2 h3).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (neg_le_neg (mul_le_mul_of_nonneg_right hκκ dist_nonneg))) hC₀)
  have hwired' : JoinWiredDecay τ m lo' hi' T C₀ κ := fun c k hk h1 ↦
    (hwired c k hk h1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (neg_le_neg (mul_le_mul_of_nonneg_right hκκ (Nat.cast_nonneg k)))) hC₀)
  have hsm₁ : 24 * (Real.exp (2 * κ) * s) * (1 + (J - 2 * κ)) ≤ J - 2 * κ := by
    have h1 := (le_div_iff₀ hd₁).1 hsa₁
    linarith
  have hsm₂ : B * (24 * s * Real.exp (2 * (2 * κ))) * M ^ 3 ≤ 1 / 2 := by
    have h1 := (le_div_iff₀ hd₂).1 hsa₂
    have h2 := hs.1
    nlinarith
  have hw0 : 0 ≤ (∑ O ∈ (plaqSet n lo' hi').powerset, w O) * ∑ O ∈ (linkSet n lo' hi').powerset,
      oddsWeight (linkOdds τ (Real.tanh (1 / m * J)) r) O := by
    have hδ : 0 < Real.tanh (1 / m * J) := by
      have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.cosh_pos _)
    exact mul_nonneg (sum_nonneg fun O _ ↦ hw O) (sum_nonneg fun O _ ↦
      oddsWeight_nonneg (linkOdds_nonneg hδ (Real.tanh_lt_one _).le hr hr1) O)
  have h1 := sum_isBadDual_of_joinBound (W := ρ - 1) hm (by omega) (by omega) (by omega) hwide hJ
    hs.1 hκ (by linarith) hr hr1 hrs hsm₁ hw hmul hsets hβ hqt hC₀ hfree' hwired' hsm₂
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hw0)
  refine (badDual_numbers hwide hA hs.1 hκ hC₀).trans ?_
  exact shell_numbers hκ hκJ hC₀ hM0 hs1 hB0.le hρ2 (by omega) (by omega)

/-- **Bad shells are rare**, for a box inside of a larger system, with any values of all elements of
the system outside of `K'`. See the module docstring. -/
theorem exists_notGood_le_of_isBox {J β C₀ κ₁ : ℝ} (hJ : 0 < J) (hβ : 0 ≤ β) (hC₀ : 0 ≤ C₀)
    (hκ₁ : 0 < κ₁) (A : ℕ) : ∃ s₀ C c : ℝ, 0 < s₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (n lo hi lo' hi' : Fin 3 → ℕ) (V E : Type) [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] (S : E → Finset V) (ι : BoxLink n ↪ V) (j : BoxPlaq n ⊕ BoxLink n ↪ E),
      IsBox (boxSet n) S ι j → ∀ (τ : Fin 3) (m N : ℕ), 0 < m → 0 < N →
      (∀ j, lo j ≤ hi j) → (∀ j, hi' j ≤ n j) →
      (∀ j, lo' j / blockSide τ m j + N ≤ lo j / blockSide τ m j) →
      (∀ j, hi j / blockSide τ m j + N ≤ hi' j / blockSide τ m j) →
      (∀ j, hi' j / blockSide τ m j ≤ lo' j / blockSide τ m j + A * N) →
      ∀ s ∈ Set.Icc 0 s₀, ∀ r : ℝ, 0 ≤ r → r < 1 → r ≤ 2 * (1 / m * s) →
      ∀ P : E → ℝ, (∀ e, 0 ≤ P e) → (∀ e, P e ≤ 1) →
      ∀ q : BoxPlaq n → ℝ, (∀ p, 0 < q p) → (∀ p, q p ≤ 1) →
      (∀ p ∈ plaqsIn lo' hi', P (j (.inl p)) = q p) →
      (∀ l ∈ linksIn lo' hi', P (j (.inr l)) = linkProb τ (Real.tanh (1 / m * J)) r l) →
      (∀ p : BoxPlaq n, p.val.2 = τ → Real.exp (-(β / m)) ≤ 1 - q p) →
      HasFreeDecay τ m lo' hi' q C₀ κ₁ → HasWiredDecay τ m lo' hi' q C₀ κ₁ →
      ∀ η : Finset E, open scoped Classical in
        mean S (outerValues ((cellsIn lo' hi').map j) P η) (fun O ↦
          if innerPart j O ∩ (cellsIn lo' hi' \ cellsIn lo hi) ∈ goodShells lo hi lo' hi' then 0
            else 1) ≤
        C * N ^ 3 * Real.exp (-(c * N)) := by
  obtain ⟨s₀, C, c, hs₀, hC, hc, hsmall, H⟩ := exists_badDual_le hJ hβ hC₀ hκ₁ A
  refine ⟨s₀, C, c, hs₀, hC, hc, ?_⟩
  intro n lo hi lo' hi' V E _ _ _ _ S ι j hbox' τ m N hm hN hle hbox hlower hupper hA s hs r hr
    hr1 hrs P hP0 hP1 q hq0 hq1 hPq hPl hqt hfree hwired η
  classical
  by_cases hN16 : N < 16
  · -- small shells: the bound is at least one
    have hδ0 := outerValues_nonneg ((cellsIn (n := n) lo' hi').map j) hP0 η
    have hδ1 := outerValues_le_one ((cellsIn (n := n) lo' hi').map j) hP1 η
    refine ((SpinClusters.mean_mono (G := fun _ ↦ 1) hδ0 hδ1 fun O ↦ ?_).trans
      (SpinClusters.mean_const hδ0 hδ1 1).le).trans (hsmall N hN hN16)
    split_ifs <;> norm_num
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hδ : 0 < Real.tanh (1 / m * J) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.cosh_pos _)
  have hwide : IsWide τ m (N / 8) (N / 8) n lo hi lo' hi' :=
    ⟨hle, hbox, fun j ↦ by have := hlower j; omega, fun j ↦ by have := hupper j; omega⟩
  have hne₁ : ∀ p : BoxPlaq n, (subEnds lo' hi' p).Nonempty := fun p ↦ ⟨_, mem_insert_self _ _⟩
  have h2 := H n lo hi lo' hi' τ m N hm (not_lt.1 hN16) hle hbox hlower hupper hA s hs r hr hr1 hrs
    _ (clusterWeight_nonneg (closedOdds_nonneg hq0 hq1)) (isMultiplicative_clusterWeight hne₁ _)
    _ _ (hasJoinBound_ising hwide.lt hbox hq0 hq1) hqt hfree hwired
  have h1 := mean_notGood_le hbox' hm (by omega) hle hbox hwide.lt hwide.lower hwide.upper hP0 hP1
    hq0 hq1 hPq (linkProb_nonneg' (Real.tanh_lt_one _).le hr) (linkProb_lt_one hδ hr1) hPl
    (by convert h2 <;> rfl) η
  convert h1

/-- **Bad shells are rare**, for the box itself. See the module docstring. -/
theorem exists_notGood_le {J β C₀ κ₁ : ℝ} (hJ : 0 < J) (hβ : 0 ≤ β) (hC₀ : 0 ≤ C₀) (hκ₁ : 0 < κ₁)
    (A : ℕ) : ∃ s₀ C c : ℝ, 0 < s₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (n lo hi lo' hi' : Fin 3 → ℕ) (τ : Fin 3) (m N : ℕ), 0 < m → 0 < N →
      (∀ j, lo j ≤ hi j) → (∀ j, hi' j ≤ n j) →
      (∀ j, lo' j / blockSide τ m j + N ≤ lo j / blockSide τ m j) →
      (∀ j, hi j / blockSide τ m j + N ≤ hi' j / blockSide τ m j) →
      (∀ j, hi' j / blockSide τ m j ≤ lo' j / blockSide τ m j + A * N) →
      ∀ s ∈ Set.Icc 0 s₀, ∀ r : ℝ, 0 ≤ r → r < 1 → r ≤ 2 * (1 / m * s) →
      ∀ P : BoxPlaq n ⊕ BoxLink n → ℝ, (∀ e, 0 ≤ P e) → (∀ e, P e ≤ 1) →
      ∀ q : BoxPlaq n → ℝ, (∀ p, 0 < q p) → (∀ p, q p ≤ 1) →
      (∀ p ∈ plaqsIn lo' hi', P (.inl p) = q p) →
      (∀ l ∈ linksIn lo' hi', P (.inr l) = linkProb τ (Real.tanh (1 / m * J)) r l) →
      (∀ p : BoxPlaq n, p.val.2 = τ → Real.exp (-(β / m)) ≤ 1 - q p) →
      HasFreeDecay τ m lo' hi' q C₀ κ₁ → HasWiredDecay τ m lo' hi' q C₀ κ₁ →
      ∀ η : Finset (BoxPlaq n ⊕ BoxLink n), open scoped Classical in
        mean (boxSet n) (outerValues (cellsIn lo' hi') P η) (fun O ↦
          if O ∩ (cellsIn lo' hi' \ cellsIn lo hi) ∈ goodShells lo hi lo' hi' then 0 else 1) ≤
        C * N ^ 3 * Real.exp (-(c * N)) := by
  obtain ⟨s₀, C, c, hs₀, hC, hc, H⟩ := exists_notGood_le_of_isBox hJ hβ hC₀ hκ₁ A
  refine ⟨s₀, C, c, hs₀, hC, hc, fun n lo hi lo' hi' τ m N hm hN hle hbox hlower hupper hA s hs r hr
    hr1 hrs P hP0 hP1 q hq0 hq1 hPq hPl hqt hfree hwired η ↦ ?_⟩
  have h1 := H n lo hi lo' hi' _ _ (boxSet n) (.refl _) (.refl _) (isBox_refl n) τ m N hm hN hle
    hbox hlower hupper hA s hs r hr hr1 hrs P hP0 hP1 q hq0 hq1 hPq hPl hqt hfree hwired η
  rw [map_refl] at h1
  refine le_trans (le_of_eq ?_) h1
  refine congrArg _ (funext fun O ↦ ?_)
  rw [innerPart_refl]

end LGT.CubicCells

end
