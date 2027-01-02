/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.BlockMesh
import LGTLean.Examples.IsingBoundary.BlockSpin
import LGTLean.Examples.IsingCriticalFlux

/-!
# An even spectral gap forces long-range order

On a torus of width at least 4R, choose a time J ≥ 1 and
R large compared with aJ + abJ². When the finite criterion fails,
there is a two-time spin correlation at least 1/(1024R²).
The Griffiths inequality bounds its square by a two-time correlation
of two even observables. Hence either the even gap is small or
*every* equal-time spin pair is correlated by at least 1/(2048R²).

All quantities in this argument refer to the same finite torus. In
particular, no estimate on the rate of decay of the order parameter
at criticality is needed.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement Z2

variable {L : ℕ} [NeZero L] {a b β g : ℝ} {R J : ℕ}

local notation "D" => boxSites L 0 (3 * R)
local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

private theorem capacity {x y a b r j : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 < r) (hj : 1 ≤ j) (h₁ : 12 * a * j ≤ r) (h₂ : 1728 * a * b * j ^ 2 ≤ r)
    (he : r ^ 3 / 2 ≤ 4 * (2 * j + 1) * a * x + 2 * r * y)
    (hx : x ≤ y + 2 * b * j * (3 * r) ^ 2) :
    81 / 1024 * r ^ 2 < y := by
  by_contra! h
  have hj' : 0 ≤ j := by linarith
  have hy : 0 ≤ 81 / 1024 * r ^ 2 + 2 * b * j * (3 * r) ^ 2 := by positivity
  have h₃ : 4 * (2 * j + 1) * a ≤ 12 * a * j := by
    linarith only [mul_le_mul_of_nonneg_left hj ha]
  have h₄ := mul_le_mul_of_nonneg_left (hx.trans (add_le_add_left h _))
    (show 0 ≤ 4 * (2 * j + 1) * a by positivity)
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_right h₃ hy)
  linarith only [he, h₅, mul_le_mul_of_nonneg_left h hr.le,
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg r), mul_le_mul_of_nonneg_right h₂ (sq_nonneg r),
    pow_pos hr 3]

/-- At time J one spin correlation must still be appreciable. -/
theorem exists_large_groundTwo (ha : 0 ≤ a) (hβ : β < 0) (hno : ¬ HasFiniteCriterion a β)
    (hb : b = -(2 * β)) {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (hJ : 0 < J) (hr : 0 < R) (hl : 4 * R ≤ L)
    (h₁ : 12 * a * J ≤ R) (h₂ : 1728 * a * b * J ^ 2 ≤ R) :
    ∃ p q : 𝕍, 1 / (1024 * (R : ℝ) ^ 2) < groundTwo L a b i J (oneSign p) (oneSign q) := by
  have hb' : 0 < b := by linarith
  have he := block_ground ha hβ hl hJ hno hb hi
  have hx := sum_groundPair_le (a := a) hb'.le D i (Nat.cast_nonneg J)
  have hd : ((D).card : ℝ) = (3 * (R : ℝ)) ^ 2 := by
    rw [card_boxSites 0 (by omega : 3 * R ≤ L), Nat.sub_zero]
    push_cast
    rfl
  rw [hd] at hx
  have hj : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hy := capacity ha hb'.le (Nat.cast_pos.mpr hr) hj h₁ h₂ he hx
  by_contra! h
  have hu := sum_le_sum (s := D) fun p _ ↦ sum_le_sum (s := D) fun q _ ↦ h p q
  simp only [sum_const, nsmul_eq_mul, hd] at hu
  exact hy.not_ge (hu.trans (le_of_eq (by field_simp; ring)))

/-- For each pair, the error left after using the even gap is an
exponential in J. The chosen sites x,y need not be in the test block. -/
theorem groundTwo_sq_le_pair (ha : 0 ≤ a) (hb : 0 < b) (hgap : HasEvenGap L a b g)
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (hJ : 0 < J) (p q x y : 𝕍) :
    groundTwo L a b i J (oneSign p) (oneSign q) ^ 2 ≤
      groundPair L a b i x y ^ 2 + Real.exp (-(g * J)) := by
  rw [groundTwo_shift hb hi hJ]
  let d := q - p
  refine (sq_groundTwo_le ha hb hi hJ d x y).trans ?_
  have h := hgap.groundTwo_le hb hi (Nat.cast_nonneg J) (Φ := pairSign x y)
    (Ψ := pairSign (d + x) (d + y)) (pairSign_flipAll x y)
    (fun U ↦ (sq_pairSign _ _ U).le) fun U ↦ (sq_pairSign _ _ U).le
  have he : groundPair L a b i (d + x) (d + y) = groundPair L a b i x y := by
    rw [add_comm d x, add_comm d y]
    exact groundPair_symm hb hi (Equiv.addRight d) (isingPotential_add a d) x y
  rw [sq]
  refine le_trans ?_ (le_of_eq (congrArg (fun z ↦ groundPair L a b i x y * z +
    Real.exp (-(g * J))) he))
  exact h

/-- A finite quantitative alternative for *each* pair on the torus. -/
theorem order_of_even_gap (ha : 0 ≤ a) (hβ : β < 0) (hno : ¬ HasFiniteCriterion a β)
    (hb : b = -(2 * β)) {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (hJ : 0 < J) (hr : 0 < R) (hl : 4 * R ≤ L)
    (h₁ : 12 * a * J ≤ R) (h₂ : 1728 * a * b * J ^ 2 ≤ R)
    (hg : HasEvenGap L a b g) (ht : Real.exp (-(g * J)) ≤ (1 / (2048 * (R : ℝ) ^ 2)) ^ 2)
    (x y : 𝕍) : 1 / (2048 * (R : ℝ) ^ 2) < groundPair L a b i x y := by
  obtain ⟨p, q, hpq⟩ := exists_large_groundTwo ha hβ hno hb hi hJ hr hl h₁ h₂
  have hb' : 0 < b := by linarith
  have h := (pow_lt_pow_left₀ hpq (by positivity) (by decide : (2 : ℕ) ≠ 0)).trans_le
    (groundTwo_sq_le_pair ha hb' hg hi hJ p q x y)
  have he : 1 / (1024 * (R : ℝ) ^ 2) = 2 * (1 / (2048 * (R : ℝ) ^ 2)) := by
    field_simp
    ring
  rw [he] at h
  by_contra! hcon
  have hu := pow_le_pow_left₀ (groundPair_nonneg ha hb' hi x y) hcon 2
  linarith only [hu, h, ht, sq_nonneg (1 / (2048 * (R : ℝ) ^ 2))]

/-- At a prescribed positive spectral width one can fix the spatial
and temporal scales independently of the size of the torus. -/
theorem exists_block_scale (a b : ℝ) (hg : 0 < g) :
    ∃ J R : ℕ, 0 < J ∧ 0 < R ∧ 12 * a * J ≤ R ∧ 1728 * a * b * J ^ 2 ≤ R ∧
      Real.exp (-(g * J)) ≤ (1 / (2048 * (R : ℝ) ^ 2)) ^ 2 := by
  obtain ⟨J, ht, h₁, h₂, hj⟩ :=
    ((eventually_pow_mul_exp_lt 12 hg (by norm_num : (0 : ℝ) < 1 / 4194304)).and
      ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (12 * a))).and
        ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1728 * a * b))).and
          (eventually_ge_atTop 1)))).exists
  have hj' : (1 : ℝ) ≤ J := by exact_mod_cast hj
  let R := J ^ 3
  have hr : 0 < R := by unfold R; positivity
  have h₁' : 12 * a * J ≤ R := by
    rw [show (R : ℝ) = J ^ 3 by unfold R; push_cast; rfl]
    have h₃ : (J : ℝ) ^ 2 ≤ J ^ 3 := pow_le_pow_right₀ hj' (by norm_num)
    exact le_trans (by rw [sq]; gcongr) h₃
  have h₂' : 1728 * a * b * J ^ 2 ≤ R := by
    rw [show (R : ℝ) = J ^ 3 by unfold R; push_cast; rfl]
    linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg (J : ℝ))]
  have ht' : Real.exp (-(g * J)) ≤ (1 / (2048 * (R : ℝ) ^ 2)) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    unfold R
    push_cast
    linarith only [ht]
  exact ⟨J, R, hj, hr, h₁', h₂', ht'⟩

/-- A fixed positive even gap forces positive magnetization squared,
uniformly on all sufficiently large tori with that gap. -/
theorem uniform_order_of_even_gap (ha : 0 ≤ a) (hβ : β < 0) (hno : ¬ HasFiniteCriterion a β)
    (hb : b = -(2 * β)) (hg : 0 < g) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], HasEvenGap L a b g →
      ∀ i, (∀ j, (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenvalues j ≤
        (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenvalues i) →
        ∀ x y, ε < groundPair L a b i x y := by
  obtain ⟨J, R, hj, hr, h₁', h₂', ht'⟩ := exists_block_scale a b hg
  refine ⟨1 / (2048 * (R : ℝ) ^ 2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4 * R)] with L hl _ hgap i hi x y
  exact order_of_even_gap ha hβ hno hb hi hj hr hl h₁' h₂' hgap ht' x y

end LGT.Ising.Boundary
