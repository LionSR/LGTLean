/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SpaceTimeOrder
import LGTLean.Examples.Z2Square.ClassicalModel
import LGTLean.Net.ShellScales
import LGTLean.Net.OneScale

/-!
# The estimate in one box from one scale

The estimate `LGT.Z2.HasBoxDecay` of `LGTLean/Examples/Z2Square/ClassicalModel.lean` for the
classical model of the toric code in two fields, from two statements about boxes of one size
(section 4.5 of `docs/conjectures/z2_phase_diagram.md`). The model has spins `±1` on the links of
a cubic box in space and time, with the time step `1/(m + 1)`, couplings of the plaquettes (from
`κ` and `b`) and of the single links (from `J` and the second field, here `s ∈ (0, λ]`).
Plaquettes and links are called cells. In the random cluster representation every cell is open or
closed. `HasBoxDecay κ b J h` says that, for second fields in `[0, h]`, all large `R` and infinitely
many `m`, the mean of the link in the middle of a box changes by at most `C e^{-cR}` between free
and fixed links at the boundary, `R` the distance to it. The shell between the boxes with `k` and
`2k` blocks to each side of a vertex is good if its configuration decouples the inside from the
outside (`LGT.CubicCells.goodShells`).

* `LGT.Z2.HasRareBadShells`: a shell is not good with exponentially small probability (Lemma 15).
* `LGT.Z2.HasSmallOscillation`: the influence of the surface of a box of the side `2 k` on the
  cell in its middle is at most `C (λ k³ + k³ e^{-c k})` (Lemma 17).
* `LGT.Z2.exists_hasCellDecay`: both together imply that the influence of the boundary on any cell
  of any box decays exponentially with the depth of the cell, for all small `λ > 0`.
* `LGT.Z2.exists_hasBoxDecay`: **both together imply `HasBoxDecay` for all small `λ ≥ 0`**; in
  `LGT.Z2.exists_hasBoxDecay_uniform` the interval is the same for all smaller electric couplings.
* `LGT.Z2.exists_twoFieldOrder_of_shells`: **so they imply the four levels in the two fields for
  every `a < l |β|`, every `J > 0` and all small `λ`.**

**Neither of the two statements is proved here.** So this file is a reduction. They are proved in
`LGT.Z2.exists_hasRareBadShells` and `LGT.Z2.hasSmallOscillation`, and the theorem without
hypotheses is `LGT.Z2.exists_uniformTwoFieldOrder`
(`LGTLean/Examples/Z2Square/TwoFieldOrder.lean`).

*Proof.* `LGT.CubicCells.openProb_sub_le_exp_depth` for the probabilities of the open elements,
with the weights `t (1 - t)`. The probability that a link is open gives its mean if its coupling
is not zero. The case `λ = 0` is the limit `λ → 0` at a fixed time step, since the constants do
not depend on `λ`.

## Main definitions

* `LGT.Z2.boxProb`, `LGT.Z2.cellWeight` — the probabilities of open cells with free links, and the
  weight `t (1 - t)` of a cell.
* `LGT.Z2.HasRareBadShells`, `LGT.Z2.HasSmallOscillation`, `LGT.Z2.HasCellDecay`.
-/

open Finset Filter Topology LGT.Ising LGT.SpinClusters LGT.CubicCells

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

/-! ### The sub-boxes as boxes -/

section

variable {n : Fin 3 → ℕ} {τ : Fin 3} {m : ℕ}

/-- The sides of the sub-box with `k` blocks to each side of a vertex. -/
def ballSides (τ : Fin 3) (m k : ℕ) (j : Fin 3) : ℕ := 2 * (blockSide τ m j * k)

/-- A sub-box with `k` blocks to each side of a vertex lies in the box if the vertex has depth
`k`. -/
theorem ballLo_add_le {x : BoxVertex n} {k : ℕ} (hx : IsDeep τ m x k) (j : Fin 3) :
    ballLo τ m x k j + ballSides τ m k j ≤ n j := by
  have := hx j
  simp only [ballLo, ballSides]
  omega

/-- The cells of a sub-box are those of a smaller box. -/
theorem ballCells_eq_map {x : BoxVertex n} {k : ℕ} (hx : IsDeep τ m x k) :
    ballCells τ m x k = univ.map (subCell (s := ballSides τ m k) (ballLo τ m x k)
      (ballLo_add_le hx)) := by
  have hs : ∀ j, ballHi τ m x k j = ballLo τ m x k j + ballSides τ m k j := fun j ↦ by
    have := hx j
    simp only [ballLo, ballHi, ballSides]
    omega
  ext e
  rw [Finset.mem_map]
  constructor
  · intro he
    rcases e with p | l
    · have hp := mem_cellsIn_inl.1 he
      have hb : ∀ j, (p.val.1 j : ℕ) - ballLo τ m x k j < ballSides τ m k j + 1 := fun j ↦ by
        have h1 := hp j
        have h2 := hs j
        omega
      obtain ⟨h1, h2, -⟩ := fin_ne p.val.2
      refine ⟨.inl ⟨(fun j ↦ ⟨_, hb j⟩, p.val.2), ?_, ?_⟩, mem_univ _, congrArg Sum.inl
        (Subtype.ext (Prod.ext (funext fun j ↦ Fin.ext ?_) rfl))⟩
      · have h3 := hp (p.val.2 + 1)
        have h4 := hs (p.val.2 + 1)
        rw [ite_eq_right h1] at h3
        dsimp only
        omega
      · have h3 := hp (p.val.2 + 2)
        have h4 := hs (p.val.2 + 2)
        rw [ite_eq_right h2] at h3
        dsimp only
        omega
      · have h3 := (hp j).1
        exact Nat.add_sub_cancel' h3
    · have hl := mem_cellsIn_inr.1 he
      have hb : ∀ j, (l.val.1 j : ℕ) - ballLo τ m x k j < ballSides τ m k j + 1 := fun j ↦ by
        have h1 := hl j
        have h2 := hs j
        omega
      refine ⟨.inr ⟨(fun j ↦ ⟨_, hb j⟩, l.val.2), ?_⟩, mem_univ _, congrArg Sum.inr
        (Subtype.ext (Prod.ext (funext fun j ↦ Fin.ext ?_) rfl))⟩
      · have h3 := hl l.val.2
        have h4 := hs l.val.2
        rw [ite_eq_left rfl] at h3
        dsimp only
        omega
      · have h3 := (hl j).1
        exact Nat.add_sub_cancel' h3
  · rintro ⟨e', -, rfl⟩
    rcases e' with p | l
    · refine mem_cellsIn_inl.2 fun j ↦ ?_
      have h1 := hs j
      have h2 := (p.val.1 j).isLt
      have h3 := p.property.1
      have h4 := p.property.2
      change ballLo τ m x k j ≤ ballLo τ m x k j + (p.val.1 j : ℕ) ∧
        ballLo τ m x k j + (p.val.1 j : ℕ) + (if j = p.val.2 then 0 else 1) ≤ _
      rcases fin_cases_of p.val.2 j with rfl | rfl | rfl <;> split_ifs <;> omega
    · refine mem_cellsIn_inr.2 fun j ↦ ?_
      have h1 := hs j
      have h2 := (l.val.1 j).isLt
      have h3 := l.property
      change ballLo τ m x k j ≤ ballLo τ m x k j + (l.val.1 j : ℕ) ∧
        ballLo τ m x k j + (l.val.1 j : ℕ) + (if j = l.val.2 then 1 else 0) ≤ _
      split_ifs with h
      · subst h; omega
      · omega

end

/-! ### Means of products of spins -/

section

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] {S : E → Finset V}

/-- For couplings in `[0, 1]` the mean of a product of spins is at most one. -/
theorem coupledMean_spin_le_one {t : E → ℝ} (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1)
    (A : Finset V) : coupledMean S t (spin A) ≤ 1 := by
  rw [coupledMean, div_le_one (sum_coupledWeight_pos ht ht1)]
  refine sum_le_sum fun σ _ ↦ ?_
  refine mul_le_of_le_one_left (coupledWeight_nonneg ht ht1 σ) ?_
  rcases spin_eq A σ with h | h
  · exact h.le
  · rw [h]
    norm_num

/-- The mean is continuous in the couplings. -/
theorem continuousAt_coupledMean {t : ℝ → E → ℝ} {x : ℝ} (ht : ∀ e, ContinuousAt (t · e) x)
    (h0 : ∀ e, 0 ≤ t x e) (h1 : ∀ e, t x e ≤ 1) (f : (V → ℤˣ) → ℝ) :
    ContinuousAt (fun y ↦ coupledMean S (t y) f) x := by
  have hw : ∀ σ, ContinuousAt (fun y ↦ coupledWeight S (t y) σ) x := fun σ ↦
    tendsto_finsetProd _ fun e _ ↦ ((ht e).mul continuousAt_const).const_add 1
  exact (tendsto_finsetSum _ fun σ _ ↦ (hw σ).const_mul (f σ)).div
    (tendsto_finsetSum _ fun σ _ ↦ hw σ) (sum_coupledWeight_pos h0 h1).ne'

end

/-! ### The weights of the cells -/

section

variable {n : Fin 3 → ℕ} {tp tl : Fin 3 → ℝ}

open scoped Classical in
/-- The bound for the influence of the surface on a cell: `t (1 - t)`, and one for the links in the
surface. -/
def cellWeight (n : Fin 3 → ℕ) (tp tl : Fin 3 → ℝ) (i : BoxPlaq n ⊕ BoxLink n) : ℝ :=
  if IsBoundaryCell i then 1 else freeCoupling n tp tl i * (1 - freeCoupling n tp tl i)

variable (hp : ∀ k, 0 ≤ tp k) (hp1 : ∀ k, tp k ≤ 1) (hl : ∀ i, 0 ≤ tl i) (hl1 : ∀ i, tl i ≤ 1)

/-- The couplings with free links at the boundary are at most those with fixed links. -/
include hl1 in
theorem freeCoupling_le_fixed (i : BoxPlaq n ⊕ BoxLink n) :
    freeCoupling n tp tl i ≤ fixedCoupling n tp tl i := by
  rcases i with p | l
  · exact le_rfl
  · change tl l.val.2 ≤ if IsBoundary l then 1 else tl l.val.2
    split_ifs
    exacts [hl1 _, le_rfl]

/-- Away from the boundary the couplings with free and with fixed links agree. -/
theorem fixedCoupling_eq {i : BoxPlaq n ⊕ BoxLink n} (hi : ¬IsBoundaryCell i) :
    fixedCoupling n tp tl i = freeCoupling n tp tl i := by
  rcases i with p | l
  exacts [rfl, ite_eq_right hi]

include hp hp1 hl hl1

theorem cellWeight_nonneg (i : BoxPlaq n ⊕ BoxLink n) : 0 ≤ cellWeight n tp tl i := by
  unfold cellWeight
  split_ifs
  · exact zero_le_one
  · exact mul_nonneg (freeCoupling_nonneg hp hl i)
      (sub_nonneg.2 ((freeCoupling_le_fixed hl1 i).trans (fixedCoupling_le_one hp1 hl1 i)))

/-- The probability that a cell is open changes by at most the weight of the cell between free and
fixed links at the surface. -/
theorem openProb_sub_le_cellWeight (i : BoxPlaq n ⊕ BoxLink n) :
    openProb (boxSet n) (couplingProb (fixedCoupling n tp tl)) i -
      openProb (boxSet n) (couplingProb (freeCoupling n tp tl)) i ≤ cellWeight n tp tl i := by
  have h0 := freeCoupling_nonneg (n := n) hp hl
  have h1 := freeCoupling_le_fixed (n := n) (tp := tp) hl1
  have h2 := fixedCoupling_le_one (n := n) hp1 hl1
  have h0' := fun e ↦ (h0 e).trans (h1 e)
  have h1' := fun e ↦ (h1 e).trans (h2 e)
  have hm1 := coupledMean_spin_le_one (S := boxSet n) h0' h2 (boxSet n i)
  have hm0 := coupledMean_nonneg (S := boxSet n) h0 h1' (isPositive_spin (boxSet n i))
  have hm1' := coupledMean_nonneg (S := boxSet n) h0' h2 (isPositive_spin (boxSet n i))
  unfold cellWeight
  rw [openProb_eq h0' h2, openProb_eq h0 h1']
  have ht := h0' i
  have ht1 := h2 i
  split_ifs with hb
  · have h3 : fixedCoupling n tp tl i / (1 + fixedCoupling n tp tl i) *
        (1 + coupledMean (boxSet n) (fixedCoupling n tp tl) (spin (boxSet n i))) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by linarith)]
      nlinarith
    have h4 : 0 ≤ freeCoupling n tp tl i / (1 + freeCoupling n tp tl i) *
        (1 + coupledMean (boxSet n) (freeCoupling n tp tl) (spin (boxSet n i))) :=
      mul_nonneg (div_nonneg (h0 i) (by linarith [h0 i])) (by linarith)
    linarith
  · have h3 := coupledMean_field_sub_le_mul (S := boxSet n) h0 h1 h2 (fixedCoupling_eq hb)
    have hu : ∀ t : BoxPlaq n ⊕ BoxLink n → ℝ, (∀ e, 0 ≤ t e) → (∀ e, t e ≤ 1) →
        ∀ e, 0 ≤ Function.update t i 0 e ∧ Function.update t i 0 e ≤ 1 := fun t h h' e ↦ by
      rw [Function.update_apply]
      split_ifs
      exacts [⟨le_rfl, zero_le_one⟩, ⟨h e, h' e⟩]
    have h4 := coupledMean_spin_le_one (S := boxSet n) (fun e ↦ (hu _ h0' h2 e).1)
      (fun e ↦ (hu _ h0' h2 e).2) (boxSet n i)
    have h5 := coupledMean_nonneg (S := boxSet n) (fun e ↦ (hu _ h0 h1' e).1)
      (fun e ↦ (hu _ h0 h1' e).2) (isPositive_spin (boxSet n i))
    rw [fixedCoupling_eq hb] at ht ht1 ⊢
    set t := freeCoupling n tp tl i
    have h6 : 0 < 1 + t := by linarith
    have h7 : 0 ≤ 1 - t ^ 2 := by nlinarith
    have h8 := h3.trans (mul_le_mul_of_nonneg_left
      (show _ - _ ≤ (1 : ℝ) by linarith) h7)
    rw [← mul_sub, div_mul_eq_mul_div, div_le_iff₀ h6]
    have h9 := mul_le_mul_of_nonneg_left h8 ht
    calc _ ≤ t * ((1 - t ^ 2) * 1) := le_trans (le_of_eq (by ring)) h9
      _ = _ := by ring

end

/-! ### The two hypotheses -/

/-- The probabilities of the open elements in a box, with free links. -/
def boxProb (n : Fin 3 → ℕ) (κ b J s : ℝ) (m : ℕ) : BoxPlaq n ⊕ BoxLink n → ℝ :=
  couplingProb (freeCoupling n (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b))
    (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s)))

open scoped Classical in
/-- For `m ∈ M`, `s ∈ (0, h]` and `k ≥ s₁` the shell between the sub-boxes with `k` and `2k` blocks
is not good with a probability of at most `min (1, C₀ k³ e^{-c₀ k})`, for any values outside. -/
def RareBadShellsWith (C₀ c₀ : ℝ) (s₁ : ℕ) (M : Set ℕ) (κ b J h : ℝ) : Prop :=
  ∀ m ∈ M, ∀ s ∈ Set.Ioc 0 h, ∀ (n : Fin 3 → ℕ)
    (x : BoxVertex n) (k : ℕ), s₁ ≤ k → IsDeep 2 (m + 1) x (2 * k) → ∀ η,
      SpinClusters.mean (boxSet n) (outerValues (ballCells 2 (m + 1) x (2 * k))
        (boxProb n κ b J s m) η) (fun O ↦
          if O ∩ (ballCells 2 (m + 1) x (2 * k) \ ballCells 2 (m + 1) x k) ∈
            goodShells (ballLo 2 (m + 1) x k) (ballHi 2 (m + 1) x k) (ballLo 2 (m + 1) x (2 * k))
              (ballHi 2 (m + 1) x (2 * k)) then 0 else 1) ≤ shellBound C₀ c₀ k

/-- **Shells that are not good are rare** (Lemma 15 of section 4.5 of
`docs/conjectures/z2_phase_diagram.md`), for the numbers `m + 1` of steps for a unit of time with
`m ∈ M`, for the second field in `(0, h]`, for shells in any box and with any values outside. This
is a hypothesis here, proved in `LGT.Z2.exists_hasRareBadShells`. -/
def HasRareBadShells (M : Set ℕ) (κ b J h : ℝ) : Prop :=
  ∃ C₀ c₀ : ℝ, 0 ≤ C₀ ∧ 0 < c₀ ∧ ∃ s₁ : ℕ, RareBadShellsWith C₀ c₀ s₁ M κ b J h

/-- The influence of the surface of a box of one size, with given constants. -/
def SmallOscillationWith (C c : ℝ) (k₁ : ℕ) (M : Set ℕ) (κ b J h : ℝ) : Prop :=
  ∀ k ≥ k₁, ∀ m ∈ M, ∀ s ∈ Set.Ioc 0 h,
    ∀ i : BoxPlaq (ballSides 2 (m + 1) k) ⊕ BoxLink (ballSides 2 (m + 1) k),
      (∀ j, (cellCorner i j : ℕ) = blockSide 2 (m + 1) j * k) →
        oscillation (boxSet (ballSides 2 (m + 1) k))
          (freeCoupling _ (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b))
            (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s)))
          (fixedCoupling _ (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b))
            (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s))) i ≤
              C * (s * k ^ 3 + k ^ 3 * Real.exp (-(c * k)))

/-- **The influence of the surface of a box of one size** (Lemma 17 of section 4.5 of
`docs/conjectures/z2_phase_diagram.md`): on a cell with its corner in the middle of the box, with
`k` blocks to each side. This is a hypothesis here, proved in `LGT.Z2.hasSmallOscillation`. -/
def HasSmallOscillation (M : Set ℕ) (κ b J h : ℝ) : Prop :=
  ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∃ k₁ : ℕ, SmallOscillationWith C c k₁ M κ b J h

/-! ### The weights in a block -/

/-- The weight `t (1 - t)` of a cell is at most `2κ + b + 2J + s`, hence of the order of the time
step. -/
theorem mul_one_sub_le {κ b J s : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hs : 0 ≤ s)
    {n : Fin 3 → ℕ} (i : BoxPlaq n ⊕ BoxLink n) :
    freeCoupling n (plaqCoupling κ b) (linkCoupling J s) i *
      (1 - freeCoupling n (plaqCoupling κ b) (linkCoupling J s) i) ≤ 2 * κ + b + 2 * J + s := by
  have he : ∀ x : ℝ, 0 ≤ x → Real.exp (-(2 * x)) * (1 - Real.exp (-(2 * x))) ≤ 2 * x :=
    fun x hx ↦ by
      have h1 := Real.add_one_le_exp (-(2 * x))
      have h2 : Real.exp (-(2 * x)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h3 := Real.exp_pos (-(2 * x))
      nlinarith
  have ht : ∀ x : ℝ, 0 ≤ x → Real.tanh x * (1 - Real.tanh x) ≤ x := fun x hx ↦ by
    have h1 : 0 ≤ Real.tanh x := (plaqCoupling_mem le_rfl hx 2).1
    have h2 : Real.tanh x ≤ x := GroupElement.tanh_le_self hx
    nlinarith
  rcases i with ⟨⟨x, k⟩, hp⟩ | ⟨⟨x, k⟩, hl⟩
  · change plaqCoupling κ b k * (1 - plaqCoupling κ b k) ≤ _
    fin_cases k
    · exact (he κ hκ).trans (by linarith)
    · exact (he κ hκ).trans (by linarith)
    · exact (ht b hb).trans (by linarith)
  · change linkCoupling J s k * (1 - linkCoupling J s k) ≤ _
    fin_cases k
    · exact (ht s hs).trans (by linarith)
    · exact (ht s hs).trans (by linarith)
    · exact (he J hJ).trans (by linarith)

open scoped Classical in
/-- At most `6 m` cells outside the surface have their corner in a given block. -/
theorem card_blockCells_le {n : Fin 3 → ℕ} {m : ℕ} (hm : 0 < m) (B : BoxVertex n) :
    #{i : BoxPlaq n ⊕ BoxLink n | vertexBlock 2 m (cellCorner i) = B ∧ ¬IsBoundaryCell i} ≤
      6 * m := by
  let f : BoxPlaq n ⊕ BoxLink n → (Fin 2 × Fin 3) × ℕ := fun i ↦
    ((i.elim (fun p ↦ (0, p.val.2)) fun l ↦ (1, l.val.2)), (cellCorner i 2 : ℕ) % m)
  refine (card_le_card_of_injOn (t := (univ : Finset (Fin 2 × Fin 3)) ×ˢ range m) f
    (fun i _ ↦ mem_product.2 ⟨mem_univ _, mem_range.2 (Nat.mod_lt _ hm)⟩)
      fun i hi i' hi' h ↦ ?_).trans (by simp)
  have h1 := (mem_filter.1 hi).2.1.trans (mem_filter.1 hi').2.1.symm
  obtain ⟨h2, h3⟩ := Prod.mk.inj h
  have hc : cellCorner i = cellCorner i' := funext fun j ↦ Fin.ext (by
    have h4 : (cellCorner i j : ℕ) / blockSide 2 m j = (cellCorner i' j : ℕ) / blockSide 2 m j :=
      congrArg Fin.val (congrFun h1 j)
    by_cases hj : j = 2
    · subst hj
      rw [blockSide, ite_eq_left rfl] at h4
      rw [← Nat.div_add_mod (cellCorner i 2 : ℕ) m, ← Nat.div_add_mod (cellCorner i' 2 : ℕ) m, h4,
        h3]
    · rwa [blockSide, ite_eq_right hj, Nat.div_one, Nat.div_one] at h4)
  rcases i with p | l <;> rcases i' with p' | l'
  · exact congrArg Sum.inl (Subtype.ext (Prod.ext hc (Prod.mk.inj h2).2))
  · exact absurd (Prod.mk.inj h2).1 (by simp)
  · exact absurd (Prod.mk.inj h2).1 (by simp)
  · exact congrArg Sum.inr (Subtype.ext (Prod.ext hc (Prod.mk.inj h2).2))

/-! ### The estimate in one box -/

/-- The middle of the box has at least the distance `R` from the surface. -/
theorem le_depth_boxCenter (R m : ℕ) : (R : ℝ) ≤ depth 2 (m + 1) (boxCenter R m) := by
  rw [depth, le_inf'_iff]
  intro j _
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  fin_cases j
  · change (R : ℝ) ≤ min (R : ℝ) (((2 * R : ℕ) : ℝ) - R) / ((1 : ℕ) : ℝ)
    rw [Nat.cast_one, div_one]
    push_cast
    exact le_min le_rfl (by linarith)
  · change (R : ℝ) ≤ min (R : ℝ) (((2 * R : ℕ) : ℝ) - R) / ((1 : ℕ) : ℝ)
    rw [Nat.cast_one, div_one]
    push_cast
    exact le_min le_rfl (by linarith)
  · change (R : ℝ) ≤ min ((R * (m + 1) : ℕ) : ℝ) (((2 * R * (m + 1) : ℕ) : ℝ) -
      ((R * (m + 1) : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ)
    push_cast
    rw [le_div_iff₀ hm]
    exact le_min le_rfl (by linarith)

/-- **The influence of the outside of a sub-box**: if the influence of the surface of the box of `k`
blocks on the cells in its middle is at most `φ`, the cells outside of the sub-box around a cell
change the probability that the cell is open by at most `φ` times its weight. -/
theorem openProb_ballCells_sub_le {κ b J s : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hs : 0 ≤ s) {n : Fin 3 → ℕ} {m k : ℕ} (hm : 0 < m) (hk : 0 < k) {φ : ℝ}
    (hφ : ∀ i : BoxPlaq (ballSides 2 m k) ⊕ BoxLink (ballSides 2 m k),
      (∀ j, (cellCorner i j : ℕ) = blockSide 2 m j * k) →
        oscillation (boxSet (ballSides 2 m k))
          (freeCoupling _ (plaqCoupling κ b) (linkCoupling J s))
          (fixedCoupling _ (plaqCoupling κ b) (linkCoupling J s)) i ≤ φ)
    (i : BoxPlaq n ⊕ BoxLink n) (hi : IsDeep 2 m (cellCorner i) k)
    (η η' : Finset (BoxPlaq n ⊕ BoxLink n)) :
    openProb (boxSet n) (outerValues (ballCells 2 m (cellCorner i) k)
        (couplingProb (freeCoupling n (plaqCoupling κ b) (linkCoupling J s))) η') i -
      openProb (boxSet n) (outerValues (ballCells 2 m (cellCorner i) k)
        (couplingProb (freeCoupling n (plaqCoupling κ b) (linkCoupling J s))) η) i ≤
      cellWeight n (plaqCoupling κ b) (linkCoupling J s) i * φ := by
  have hself := mem_ballCells_self (τ := 2) hm hk i
  have hnb := not_isBoundaryCell_of_isDeep hi hself
  have hs0 : ∀ j, 0 < blockSide 2 m j * k := fun j ↦ Nat.mul_pos (blockSide_pos hm j) hk
  rw [ballCells_eq_map hi, Finset.mem_map] at hself
  obtain ⟨i', -, hi'⟩ := hself
  -- the corner of the cell in the smaller box
  have hc : ∀ j, (cellCorner i' j : ℕ) = blockSide 2 m j * k := fun j ↦ by
    have h1 : (cellCorner i j : ℕ) = ballLo 2 m (cellCorner i) k j + cellCorner i' j := by
      have h3 : ∀ i', (cellCorner (subCell (s := ballSides 2 m k) (ballLo 2 m (cellCorner i) k)
          (ballLo_add_le hi) i') j : ℕ) = ballLo 2 m (cellCorner i) k j + cellCorner i' j :=
        fun i' ↦ by rcases i' with p | l <;> rfl
      rw [← h3, hi']
    have h2 := hi j
    simp only [ballLo] at h1
    omega
  have hnb' : ¬IsBoundaryCell i' := by
    rcases i' with p | l
    · exact fun h ↦ h
    · rintro ⟨j, -, h⟩
      have h1 := hc j
      have h2 := hs0 j
      simp only [cellCorner] at h1
      simp only [ballSides] at h
      omega
  have h1 := openProb_sub_le (tp := plaqCoupling κ b) (tl := linkCoupling J s)
    (fun k ↦ (plaqCoupling_mem hκ hb k).1) (fun k ↦ (plaqCoupling_mem hκ hb k).2)
    (fun k ↦ (linkCoupling_mem hJ hs k).1) (fun k ↦ (linkCoupling_mem hJ hs k).2) _
    (ballLo_add_le hi) hnb' η η'
  rw [← ballCells_eq_map hi, hi'] at h1
  have h2 : freeCoupling (ballSides 2 m k) (plaqCoupling κ b) (linkCoupling J s) i' =
      freeCoupling n (plaqCoupling κ b) (linkCoupling J s) i := by
    rw [← hi']
    rcases i' with p | l <;> rfl
  rw [h2] at h1
  refine h1.trans ?_
  rw [cellWeight, ite_eq_right hnb]
  refine mul_le_mul_of_nonneg_left (hφ i' hc) (mul_nonneg ?_ (sub_nonneg.2 ?_))
  · exact freeCoupling_nonneg (fun k ↦ (plaqCoupling_mem hκ hb k).1)
      (fun k ↦ (linkCoupling_mem hJ hs k).1) i
  · exact (freeCoupling_le_fixed (fun k ↦ (linkCoupling_mem hJ hs k).2) i).trans
      (fixedCoupling_le_one (fun k ↦ (plaqCoupling_mem hκ hb k).2)
        (fun k ↦ (linkCoupling_mem hJ hs k).2) i)

/-- For positive constants there are a rate `θ ≤ θ₀`, a scale `k ≥ k₀` and an interval `(0, h']`,
`h' ≤ h`, of the second field with `C (h' k³ + k³ e^{-ck}) K k³ e^{Kθk} ≤ 1`. -/
theorem exists_scale {C c K θ₀ h : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hK : 0 < K) (hθ₀ : 0 < θ₀)
    (hh : 0 < h) (k₀ : ℕ) : ∃ θ, 0 < θ ∧ θ ≤ θ₀ ∧ ∃ k ≥ k₀, ∃ h', 0 < h' ∧ h' ≤ h ∧
      C * (h' * k ^ 3 + k ^ 3 * Real.exp (-(c * k))) *
        (K * k ^ 3 * Real.exp (K * θ * k)) ≤ 1 := by
  set θ := min θ₀ (c / (2 * K)) with hθ
  have hθ0 : 0 < θ := lt_min hθ₀ (by positivity)
  have hKθ : K * θ ≤ c / 2 := by
    have := mul_le_mul_of_nonneg_left (min_le_right θ₀ (c / (2 * K))) hK.le
    refine this.trans (le_of_eq ?_)
    field_simp
  have h1 : Tendsto (fun k : ℕ ↦ C * K * ((k : ℝ) ^ 6 * Real.exp (-(c / 2) * k))) atTop
      (𝓝 (C * K * 0)) :=
    (Real.summable_pow_mul_exp_neg_nat_mul 6 (half_pos hc)).tendsto_atTop_zero.const_mul _
  rw [mul_zero] at h1
  obtain ⟨k, hk, hk'⟩ :=
    ((h1.eventually (ge_mem_nhds (half_pos one_pos))).and (eventually_ge_atTop k₀)).exists
  set A := C * k ^ 3 * (K * k ^ 3 * Real.exp (K * θ * k)) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨θ, hθ0, min_le_left _ _, k, hk', min h (1 / (2 * (A + 1))),
    lt_min hh (by positivity), min_le_left _ _, ?_⟩
  have h2 : min h (1 / (2 * (A + 1))) * A ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hA0).trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have h3 : C * (k ^ 3 * Real.exp (-(c * k))) * (K * k ^ 3 * Real.exp (K * θ * k)) ≤ 1 / 2 := by
    refine le_trans ?_ hk
    have h4 : Real.exp (-(c * k)) * Real.exp (K * θ * k) ≤ Real.exp (-(c / 2) * k) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_right hKθ (Nat.cast_nonneg (α := ℝ) k)
      linarith
    calc _ = C * K * k ^ 6 * (Real.exp (-(c * k)) * Real.exp (K * θ * k)) := by ring
      _ ≤ C * K * k ^ 6 * Real.exp (-(c / 2) * k) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  calc _ = min h (1 / (2 * (A + 1))) * A +
        C * (k ^ 3 * Real.exp (-(c * k))) * (K * k ^ 3 * Real.exp (K * θ * k)) := by rw [hA]; ring
    _ ≤ 1 := by linarith

/-- The influence of the boundary on every cell of every box, with given constants. -/
def CellDecayWith (C θ : ℝ) (M : Set ℕ) (κ b J h : ℝ) : Prop :=
  ∀ m ∈ M, ∀ s ∈ Set.Ioc 0 h, ∀ (n : Fin 3 → ℕ) (i : BoxPlaq n ⊕ BoxLink n),
    openProb (boxSet n) (couplingProb (fixedCoupling n
        (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b))
        (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s)))) i -
      openProb (boxSet n) (boxProb n κ b J s m) i ≤
        C * cellWeight n (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b))
          (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s)) i *
            Real.exp (-(θ * depth 2 (m + 1) (cellCorner i)))

/-- **The influence of the boundary decays with the depth of the cell**: for every box and every
cell, the probability that the cell is open changes by at most `C w e^{-θ d}` between free and fixed
links at the boundary, `w` the weight of the cell and `d` its depth. -/
def HasCellDecay (M : Set ℕ) (κ b J h : ℝ) : Prop :=
  ∃ C θ : ℝ, 0 ≤ C ∧ 0 < θ ∧ CellDecayWith C θ M κ b J h

/-- **The decay for every cell and all `κ ≤ κ₀`**, from the two hypotheses: the interval of the
second field and the constants depend only on `κ₀`, on the other couplings and on the constants in
the hypotheses. -/
theorem exists_hasCellDecay_uniform {κ₀ b J h C₀ c₀ C c : ℝ} (hκ₀ : 0 ≤ κ₀) (hb : 0 ≤ b)
    (hJ : 0 ≤ J) (hh : 0 < h) (hC₀ : 0 ≤ C₀) (hc₀ : 0 < c₀) (hC : 0 ≤ C) (hc : 0 < c) (s₁ k₁ : ℕ) :
    ∃ h', 0 < h' ∧ h' ≤ h ∧ ∃ C' θ : ℝ, 0 ≤ C' ∧ 0 < θ ∧ ∀ κ ∈ Set.Icc 0 κ₀, ∀ M : Set ℕ,
      RareBadShellsWith C₀ c₀ s₁ M κ b J h → SmallOscillationWith C c k₁ M κ b J h →
        CellDecayWith C' θ M κ b J h' := by
  classical
  set w := 2 * κ₀ + b + 2 * J + h with hw
  have hw0 : 0 ≤ w := by positivity
  obtain ⟨θ₀, hθ₀, K, hK, s₀, key⟩ :=
    openProb_sub_le_exp_depth (C₁ := 6 * w) hC₀ hc₀ (by positivity)
  obtain ⟨θ, hθ, hθ', k, hk, h', hh', hh'h, hφ⟩ :=
    exists_scale hC hc hK hθ₀ hh (max (max s₀ s₁) (max k₁ 1))
  have hks₀ : s₀ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hks₁ : s₁ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hkk₁ : k₁ ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hk0 : 0 < k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  set φ := C * (h' * k ^ 3 + k ^ 3 * Real.exp (-(c * k))) with hφd
  have hφ0 : 0 ≤ φ := by positivity
  set C' := Real.exp (θ * (k + 1)) + 2 * Real.exp (c₀ / 2 * k) with hC'
  have hC'0 : 0 ≤ C' := by positivity
  refine ⟨h', hh', hh'h, C', θ, hC'0, hθ, fun κ ⟨hκ, hκκ⟩ M hbad hosc m hm s ⟨hs0, hsh⟩ n e ↦ ?_⟩
  set Δ : ℝ := 1 / ((m : ℝ) + 1) with hΔ
  have hΔ0 : 0 < Δ := by positivity
  have hsh' := hsh.trans hh'h
  have hpc := plaqCoupling_mem (mul_nonneg hΔ0.le hκ) (mul_nonneg hΔ0.le hb)
  have hlc := linkCoupling_mem (mul_nonneg hΔ0.le hJ) (mul_nonneg hΔ0.le hs0.le)
  have h0 := freeCoupling_nonneg (n := n) (fun k ↦ (hpc k).1) fun k ↦ (hlc k).1
  have h1 := freeCoupling_le_fixed (n := n) (tp := plaqCoupling (Δ * κ) (Δ * b))
    fun k ↦ (hlc k).2
  have h2 := fixedCoupling_le_one (n := n) (fun k ↦ (hpc k).2) fun k ↦ (hlc k).2
  have h0' := fun e ↦ (h0 e).trans (h1 e)
  have h1' := fun e ↦ (h1 e).trans (h2 e)
  refine key θ hθ hθ' k hks₀ φ hφ0 hφ (n) 2 (m + 1) (Nat.succ_pos m)
    (couplingProb (freeCoupling _ (plaqCoupling (Δ * κ) (Δ * b))
      (linkCoupling (Δ * J) (Δ * s))))
    (couplingProb (fixedCoupling _ (plaqCoupling (Δ * κ) (Δ * b))
      (linkCoupling (Δ * J) (Δ * s))))
    (cellWeight _ (plaqCoupling (Δ * κ) (Δ * b)) (linkCoupling (Δ * J) (Δ * s)))
    (couplingProb_nonneg h0 h1') (couplingProb_le_one h0' h2) (fun e ↦ ?_)
    (fun e he ↦ by rw [couplingProb, couplingProb, fixedCoupling_eq he])
    (cellWeight_nonneg (fun k ↦ (hpc k).1) (fun k ↦ (hpc k).2) (fun k ↦ (hlc k).1)
      fun k ↦ (hlc k).2)
    (openProb_sub_le_cellWeight (fun k ↦ (hpc k).1) (fun k ↦ (hpc k).2) (fun k ↦ (hlc k).1)
      fun k ↦ (hlc k).2) (fun B ↦ ?_)
    (fun i hi η η' _ ↦ openProb_ballCells_sub_le (mul_nonneg hΔ0.le hκ) (mul_nonneg hΔ0.le hb)
      (mul_nonneg hΔ0.le hJ) (mul_nonneg hΔ0.le hs0.le) (Nat.succ_pos m) hk0 (fun i hi ↦
        (hosc k hkk₁ m hm s ⟨hs0, hsh'⟩ i hi).trans (mul_le_mul_of_nonneg_left
          (add_le_add_left (mul_le_mul_of_nonneg_right hsh (by positivity)) _) hC)) i hi η η')
    (fun x k' hk' hx η ↦ hbad m hm s ⟨hs0, hsh'⟩ _ x k' (hks₁.trans hk') hx η) e
  · have h4 := h0 e
    have h5 := h1 e
    rw [couplingProb, couplingProb, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  · -- the sum of the weights in a block
    have h4 : ∀ i ∈ ({i | vertexBlock 2 (m + 1) (cellCorner i) = B ∧ ¬IsBoundaryCell i} :
        Finset (BoxPlaq (n) ⊕ BoxLink (n))),
        cellWeight _ (plaqCoupling (Δ * κ) (Δ * b)) (linkCoupling (Δ * J) (Δ * s)) i ≤ Δ * w :=
      fun i hi ↦ by
        rw [cellWeight, ite_eq_right (mem_filter.1 hi).2.2]
        refine (mul_one_sub_le (mul_nonneg hΔ0.le hκ) (mul_nonneg hΔ0.le hb)
          (mul_nonneg hΔ0.le hJ) (mul_nonneg hΔ0.le hs0.le) i).trans ?_
        have := mul_le_mul_of_nonneg_left hsh' hΔ0.le
        have := mul_le_mul_of_nonneg_left hκκ hΔ0.le
        rw [hw]
        linarith
    refine (sum_le_card_nsmul _ _ _ h4).trans ?_
    rw [nsmul_eq_mul]
    have h5 := card_blockCells_le (Nat.succ_pos m) B
    have h6 : (#{i : BoxPlaq (n) ⊕ BoxLink (n) |
        vertexBlock 2 (m + 1) (cellCorner i) = B ∧ ¬IsBoundaryCell i} : ℝ) ≤ 6 * (m + 1) := by
      exact_mod_cast h5
    refine (mul_le_mul_of_nonneg_right h6 (mul_nonneg hΔ0.le hw0)).trans (le_of_eq ?_)
    rw [hΔ]
    field_simp

/-- **The estimate in one box for all `κ ≤ κ₀`**, from the two hypotheses for infinitely many time
steps: the interval of the second field depends only on `κ₀`, on the other couplings and on the
constants in the hypotheses. -/
theorem exists_hasBoxDecay_uniform {κ₀ b J h C₀ c₀ C c : ℝ} (hκ₀ : 0 ≤ κ₀) (hb : 0 ≤ b)
    (hJ : 0 ≤ J) (hh : 0 < h) (hC₀ : 0 ≤ C₀) (hc₀ : 0 < c₀) (hC : 0 ≤ C) (hc : 0 < c) (s₁ k₁ : ℕ) :
    ∃ h', 0 < h' ∧ h' ≤ h ∧ ∀ κ ∈ Set.Icc 0 κ₀, ∀ M : Set ℕ, (∃ᶠ m in atTop, m ∈ M) →
      RareBadShellsWith C₀ c₀ s₁ M κ b J h → SmallOscillationWith C c k₁ M κ b J h →
        HasBoxDecay κ b J h' := by
  classical
  obtain ⟨h', hh', hh'h, C', θ, hC'0, hθ, key⟩ :=
    exists_hasCellDecay_uniform hκ₀ hb hJ hh hC₀ hc₀ hC hc s₁ k₁
  refine ⟨h', hh', hh'h, fun κ hκκ M hM hbad hosc ↦
    ⟨C', θ, hθ, 0, fun R hR _ s hs d ↦ hM.mono fun m hm ↦ ?_⟩⟩
  have hκ : 0 ≤ κ := hκκ.1
  set Δ : ℝ := 1 / ((m : ℝ) + 1) with hΔ
  have hΔ0 : 0 < Δ := by positivity
  set e : BoxPlaq (boxSides R m) ⊕ BoxLink (boxSides R m) := .inr (centerLink hR m d) with he
  -- the difference of the two means, as a function of the second field
  let D : ℝ → ℝ := fun s ↦ coupledMean (boxSet (boxSides R m)) (fixedCoupling (boxSides R m)
      (plaqCoupling (Δ * κ) (Δ * b)) (linkCoupling (Δ * J) (Δ * s))) (spin {centerLink hR m d}) -
    coupledMean (boxSet (boxSides R m)) (freeCoupling (boxSides R m)
      (plaqCoupling (Δ * κ) (Δ * b)) (linkCoupling (Δ * J) (Δ * s))) (spin {centerLink hR m d})
  have hpc := plaqCoupling_mem (mul_nonneg hΔ0.le hκ) (mul_nonneg hΔ0.le hb)
  have hpos : ∀ s, 0 < s → s ≤ h' → D s ≤ C' * Real.exp (-(θ * R)) := fun s hs0 hsh ↦ by
    have hsh' := hsh.trans hh'h
    have hlc := linkCoupling_mem (mul_nonneg hΔ0.le hJ) (mul_nonneg hΔ0.le hs0.le)
    have h0 := freeCoupling_nonneg (n := boxSides R m) (fun k ↦ (hpc k).1) fun k ↦ (hlc k).1
    have h1 := freeCoupling_le_fixed (n := boxSides R m) (tp := plaqCoupling (Δ * κ) (Δ * b))
      fun k ↦ (hlc k).2
    have h2 := fixedCoupling_le_one (n := boxSides R m) (fun k ↦ (hpc k).2) fun k ↦ (hlc k).2
    have h0' := fun e ↦ (h0 e).trans (h1 e)
    have h1' := fun e ↦ (h1 e).trans (h2 e)
    have hnb : ¬IsBoundaryCell e := by
      rintro ⟨j, -, h⟩
      have hR' : 0 < R * (m + 1) := by positivity
      fin_cases j
      · change R = 0 ∨ R = 2 * R at h; omega
      · change R = 0 ∨ R = 2 * R at h; omega
      · change R * (m + 1) = 0 ∨ R * (m + 1) = 2 * R * (m + 1) at h
        rw [mul_assoc] at h
        omega
    have h3 := key κ hκκ M hbad hosc m hm s ⟨hs0, hsh⟩ (boxSides R m) e
    rw [boxProb] at h3
    -- from the probability to the mean
    rw [openProb_eq h0' h2, openProb_eq h0 h1', fixedCoupling_eq hnb, ← mul_sub, cellWeight,
      ite_eq_right hnb] at h3
    set t := freeCoupling (boxSides R m) (plaqCoupling (Δ * κ) (Δ * b))
      (linkCoupling (Δ * J) (Δ * s)) e with ht
    have ht0 : 0 < t := by
      have h4 : t = Real.tanh (Δ * s) := by cases d <;> rfl
      rw [h4, Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.2 (by positivity)) (Real.cosh_pos _)
    have ht1 : t ≤ 1 := h1' e
    have h5 : Real.exp (-(θ * depth 2 (m + 1) (cellCorner e))) ≤ Real.exp (-(θ * R)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (le_depth_boxCenter R m) hθ.le))
    have h6 : t / (1 + t) * D s ≤ C' * (t * (1 - t)) * Real.exp (-(θ * R)) := by
      refine le_trans (le_of_eq ?_) (h3.trans (mul_le_mul_of_nonneg_left h5
        (mul_nonneg hC'0 (mul_nonneg ht0.le (by linarith)))))
      change _ = t / (1 + t) * (1 + _ - (1 + _))
      rw [add_sub_add_left_eq_sub]
      rfl
    have h7 : D s ≤ C' * ((1 - t) * (1 + t)) * Real.exp (-(θ * R)) := by
      have h8 : 0 < t / (1 + t) := by positivity
      refine le_of_mul_le_mul_left (h6.trans (le_of_eq ?_)) h8
      field_simp
    refine h7.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC'0 ?_)
      (Real.exp_nonneg _))
    nlinarith
  rcases hs.1.eq_or_lt with h0 | h0
  · -- no second field: the limit
    rw [← h0]
    have hlc := linkCoupling_mem (mul_nonneg hΔ0.le hJ) (mul_nonneg hΔ0.le (le_refl (0 : ℝ)))
    have hl : ∀ i, ContinuousAt (fun s ↦ linkCoupling (Δ * J) (Δ * s) i) 0 := fun i ↦ by
      have h1 : Continuous fun s : ℝ ↦ Real.tanh (Δ * s) := by
        simp only [Real.tanh_eq_sinh_div_cosh]
        exact (Real.continuous_sinh.comp (by fun_prop)).div
          (Real.continuous_cosh.comp (by fun_prop)) fun s ↦ (Real.cosh_pos _).ne'
      fin_cases i
      exacts [h1.continuousAt, h1.continuousAt, continuousAt_const]
    have h1 : ContinuousAt D 0 := by
      refine (continuousAt_coupledMean (fun e ↦ ?_) (fun e ↦ ?_) (fun e ↦ ?_) _).sub
        (continuousAt_coupledMean (fun e ↦ ?_) (fun e ↦ ?_) (fun e ↦ ?_) _)
      · rcases e with p | l
        · exact continuousAt_const
        · by_cases hl' : IsBoundary l
          · simp only [fixedCoupling, hl', ite_true]
            exact continuousAt_const
          · simp only [fixedCoupling, hl', ite_false]
            exact hl _
      · exact (freeCoupling_nonneg (fun k ↦ (hpc k).1) (fun k ↦ (hlc k).1) e).trans
          (freeCoupling_le_fixed (fun k ↦ (hlc k).2) e)
      · exact fixedCoupling_le_one (fun k ↦ (hpc k).2) (fun k ↦ (hlc k).2) e
      · rcases e with p | l
        exacts [continuousAt_const, hl _]
      · exact freeCoupling_nonneg (fun k ↦ (hpc k).1) (fun k ↦ (hlc k).1) e
      · exact (freeCoupling_le_fixed (fun k ↦ (hlc k).2) e).trans
          (fixedCoupling_le_one (fun k ↦ (hpc k).2) (fun k ↦ (hlc k).2) e)
    refine le_of_tendsto (h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
    filter_upwards [Ioc_mem_nhdsGT hh'] with s hs
    exact hpos s hs.1 hs.2
  · exact hpos s h0 hs.2

/-- **The decay for every cell**, from the two hypotheses, for all small values of the second
field. -/
theorem exists_hasCellDecay {M : Set ℕ} {κ b J h : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hh : 0 < h) (hbad : HasRareBadShells M κ b J h) (hosc : HasSmallOscillation M κ b J h) :
    ∃ h', 0 < h' ∧ h' ≤ h ∧ HasCellDecay M κ b J h' := by
  obtain ⟨C₀, c₀, hC₀, hc₀, s₁, hbad⟩ := hbad
  obtain ⟨C, c, hC, hc, k₁, hosc⟩ := hosc
  obtain ⟨h', h1, h2, C', θ, hC', hθ, h3⟩ :=
    exists_hasCellDecay_uniform hκ hb hJ hh hC₀ hc₀ hC hc s₁ k₁
  exact ⟨h', h1, h2, C', θ, hC', hθ, h3 κ ⟨hκ, le_rfl⟩ M hbad hosc⟩

/-- **The estimate in one box**, from the two hypotheses for infinitely many time steps: it holds
for all small values of the second field, zero included. -/
theorem exists_hasBoxDecay {M : Set ℕ} (hM : ∃ᶠ m in atTop, m ∈ M) {κ b J h : ℝ} (hκ : 0 ≤ κ)
    (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 < h) (hbad : HasRareBadShells M κ b J h)
    (hosc : HasSmallOscillation M κ b J h) : ∃ h', 0 < h' ∧ h' ≤ h ∧ HasBoxDecay κ b J h' := by
  obtain ⟨C₀, c₀, hC₀, hc₀, s₁, hbad⟩ := hbad
  obtain ⟨C, c, hC, hc, k₁, hosc⟩ := hosc
  obtain ⟨h', h1, h2, h3⟩ := exists_hasBoxDecay_uniform hκ hb hJ hh hC₀ hc₀ hC hc s₁ k₁
  exact ⟨h', h1, h2, h3 κ ⟨hκ, le_rfl⟩ M hM hbad hosc⟩

/-- **The second field up to the critical point, from the two hypotheses on shells.** `l` is the
critical value of the `ℤ₂` gauge theory. The hypotheses `LGT.Z2.HasRareBadShells` and
`LGT.Z2.HasSmallOscillation`, for infinitely many time steps, are not proved here; the theorem
without them is `LGT.Z2.exists_uniformTwoFieldOrder`. -/
theorem exists_twoFieldOrder_of_shells : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
      (a < l * |β| → ∀ J h : ℝ, 0 < J → 0 < h → ∀ M : Set ℕ, (∃ᶠ m in atTop, m ∈ M) →
        HasRareBadShells M a (2 * |β|) J h → HasSmallOscillation M a (2 * |β|) J h →
          ∃ h', 0 < h' ∧ h' ≤ h ∧ HasTwoFieldOrder a (2 * |β|) J h') := by
  obtain ⟨l, hl, H⟩ := exists_twoFieldOrder_of_boxDecay
  refine ⟨l, hl, fun ha hβ ↦ ⟨(H ha hβ).1, fun h1 J h hJ hh M hM hbad hosc ↦ ?_⟩⟩
  obtain ⟨h', hh', hh'h, h2⟩ :=
    exists_hasBoxDecay hM ha.le (by positivity) hJ.le hh hbad hosc
  exact ⟨h', hh', hh'h, (H ha hβ).2 h1 J h' hJ hh'.le h2⟩

end LGT.Z2
