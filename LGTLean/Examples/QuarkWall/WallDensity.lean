/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkWall.WallConfigurations
import LGTLean.Examples.QuarkWall.NumberProfile

/-!
# The local half-baryon charge

On a positive-mass site `x` label the cell from `x` to the next positive site `σ x`
by its left endpoint. Count the intervening negative site in full and the two
endpoints with weight one half. Subtract the crystal density of three halves of a
baryon per cell. In an ideal wall configuration the only nonzero excess is on the
exceptional cell, and equals plus or minus one half.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff
open scoped lp InnerProductSpace

noncomputable section

namespace LGT.YangMills.MatterSites

variable {V E κ n : Type*} [DecidableEq V] {s : V → Bool} {σ : Equiv.Perm V}
  {N : ℕ} {b : Bool} {c : {v // s v = false} → V → ℕ}

/-- The ideal occupation numbers for a wall at any specified free bond.
The parameter `b` records whether the two exceptional sites are full. -/
structure IsWallShape (N : ℕ) (s : V → Bool) (σ : V → V) (b : Bool)
    (c : {v // s v = false} → V → ℕ) : Prop where
  full : ∀ i v, s v = true → c i v = N
  values : ∀ i v, c i v = 0 ∨ c i v = N
  defect : ∀ i, c i i = (if b then N else 0) ∧ c i (σ i) = (if b then N else 0)
  elsewhere : ∀ i v, s v = false → v ≠ i.val → c i v + c i (σ v) = N

/-- The order table of the energy-minimizing fillings has the wall at its label. -/
theorem IsOneWallFamily.shape [Fintype V] [Fintype E] {Λ : Lattice V E}
    {h W g : ℝ} {M : ℕ} {p : {v // s v = false} → V → Bool}
    (hp : IsOneWallFamily Λ s σ h W g M p) (hσ : ∀ x, s (σ x) = s x) (N : ℕ) :
    IsWallShape N s σ (decide (W < h)) (occupationTable N s p) := by
  refine ⟨fun i x hx ↦ by simp [occupationTable, hx], fun i x ↦ ?_, fun i ↦ ?_,
    fun i x hx hne ↦ ?_⟩
  · unfold occupationTable
    split_ifs
    exacts [.inr rfl, .inl rfl]
  · simp only [occupationTable, hσ, i.property, Bool.false_or, (hp.wall i).1, (hp.wall i).2,
      and_self]
  · simp only [occupationTable, hσ, hx, Bool.false_or, hp.alternating i x hx hne]
    cases p i x <;> simp

/-- Baryon excess in a cell, with half weights at the left and right sites. -/
def cellCharge (N : ℕ) (x z y : V) (k : V → ℕ) : ℝ :=
  ((k x : ℝ) + 2 * k z + k y - 3 * N) / (2 * N)

/-- The classical cell charge is supported on just one bond. -/
theorem IsWallShape.charge {σ : V → V} (hc : IsWallShape N s σ b c) (hN : 0 < N)
    (i j : {v // s v = false}) {z : V} (hz : s z = true) :
    cellCharge N j.val z (σ j) (c i) = if i = j then (if b then 1 / 2 else -1 / 2) else 0 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  unfold cellCharge
  rw [hc.full i z hz]
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl, (hc.defect i).1, (hc.defect i).2]
    split_ifs <;> push_cast <;> field_simp <;> ring
  · have h' : (c i j : ℝ) + c i (σ j) = N := by
      exact_mod_cast hc.elsewhere i j j.property (fun e ↦ he (Subtype.ext e.symm))
    rw [ite_eq_right he, show (c i j : ℝ) + 2 * N + c i (σ j) - 3 * N = 0 by linarith,
      zero_div]

omit [DecidableEq V] in
private theorem centered_cellCharge_le (x z y : V) {k : V → ℕ} (hk : ∀ i, k i ≤ N) :
    |cellCharge N x z y k + 1 / 2| ≤ 1 := by
  by_cases hn : N = 0
  · simp [hn, cellCharge]
    norm_num
  have hp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hle (i : V) : (k i : ℝ) ≤ N := by exact_mod_cast hk i
  simp only [cellCharge, abs_le]
  constructor
  · rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) (k x), Nat.cast_nonneg (α := ℝ) (k z),
      Nat.cast_nonneg (α := ℝ) (k y)]
  · rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
    linarith [hle x, hle z, hle y]

/-- The diagonal observable of the excess baryon number in a cell. -/
def cellChargeOp [Fintype n] (x z y : V) :
    ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
  mulOp (fun a ↦ cellCharge (Fintype.card n) x z y fun w ↦ (a (.inr w)).2.card) 2 fun a ↦ by
    have H := centered_cellCharge_le x z y (N := Fintype.card n)
      (k := fun w ↦ (a (.inr w)).2.card) (fun _ ↦ Finset.card_le_univ _)
    rw [abs_le] at H ⊢
    constructor <;> linarith

omit [DecidableEq V] in
/-- The cell charge compresses to the signed half of a rank-one projection.
The estimate is uniform over the two wave packets and the ring length.
Adding one half to the observable brings its values into `[-1, 1]`. -/
theorem IsNumberProfile.cell_matrix [Fintype V] [Fintype n] {σ : V → V}
    {Ψ φ : {v // s v = false} → ConfigL2 (E ⊕ V) (κ × Finset n)} {u v : ℝ}
    (h : IsNumberProfile c Ψ φ u v) (hc : IsWallShape (Fintype.card n) s σ b c)
    (hn : 0 < Fintype.card n) (hu : 0 ≤ u) (j : {v // s v = false}) {z : V}
    (hz : s z = true) (a d : {v // s v = false} → ℂ)
    (ha : ∑ i, ‖a i‖ ^ 2 = 1) (hd : ∑ i, ‖d i‖ ^ 2 = 1) :
    ‖⟪∑ i, a i • φ i, cellChargeOp j.val z (σ j) (∑ i, d i • φ i)⟫_ℂ -
      starRingEnd ℂ (a j) * (d j * (if b then 1 / 2 else -1 / 2))‖ ≤ 3 * u + v := by
  classical
  let S : Finset V := {j.val, z, σ j}
  let g := cellCharge (Fintype.card n) j.val z (σ j)
  let f := fun k ↦ g k + 1 / 2
  have hf : ∀ k, (∀ w, k w ≤ Fintype.card n) → |f k| ≤ 1 := fun _ hk ↦
    centered_cellCharge_le _ _ _ hk
  have hl : ∀ k k' : V → ℕ, (∀ w ∈ S, k w = k' w) → f k = f k' := fun k k' hkk ↦ by
    unfold f g cellCharge
    rw [hkk j.val (by simp [S]), hkk z (by simp [S]), hkk (σ j) (by simp [S])]
  let A : ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
    cellChargeOp j.val z (σ j) + (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ _
  have hA : ∀ ψ x, A ψ x = (f fun w ↦ (x (.inr w)).2.card : ℂ) * ψ x := by
    intro ψ x
    simp only [A, cellChargeOp, add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
      lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulOp_apply,
      f, g, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      add_mul]
  have h1 := h.near S f hf hl A hA a d ha hd
  have hS : S.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_two))
  have hs : u * S.card + v ≤ 3 * u + v := by
    have h3 : (S.card : ℝ) ≤ 3 := by exact_mod_cast hS
    linarith [mul_le_mul_of_nonneg_left h3 hu]
  have hsum : ∑ i, starRingEnd ℂ (a i) * (d i * (f (c i) : ℂ)) =
      starRingEnd ℂ (a j) * (d j * (if b then 1 / 2 else -1 / 2)) +
        1 / 2 * ∑ i, starRingEnd ℂ (a i) * d i := by
    have he : ∑ i, starRingEnd ℂ (a i) * (d i * (g (c i) : ℂ)) =
        starRingEnd ℂ (a j) * (d j * (if b then 1 / 2 else -1 / 2)) := by
      rw [Finset.sum_eq_single j]
      · rw [show g (c j) = (if b then 1 / 2 else -1 / 2) by simp [g, hc.charge hn j j hz]]
        split_ifs <;> push_cast <;> rfl
      · intro i _ hij
        simp [g, hc.charge hn i j hz, hij]
      · simp
    rw [← he, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold f
    push_cast
    ring
  simp only [A, add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
    inner_add_right, inner_smul_right, h.orthonormal.inner_sum, hsum,
    add_sub_add_right_eq_sub] at h1
  exact h1.trans hs

omit [DecidableEq V] in
/-- The mean excess charge is half the probability of finding the wall at
this cell, with the sign determined by which pair of sites is exceptional. -/
theorem IsNumberProfile.cell [Fintype V] [Fintype n] {σ : V → V}
    {Ψ φ : {v // s v = false} → ConfigL2 (E ⊕ V) (κ × Finset n)} {u v : ℝ}
    (h : IsNumberProfile c Ψ φ u v) (hc : IsWallShape (Fintype.card n) s σ b c)
    (hn : 0 < Fintype.card n) (hu : 0 ≤ u) (j : {v // s v = false}) {z : V}
    (hz : s z = true) (a : {v // s v = false} → ℂ) (ha : ∑ i, ‖a i‖ ^ 2 = 1) :
    ‖⟪∑ i, a i • φ i, cellChargeOp j.val z (σ j) (∑ i, a i • φ i)⟫_ℂ -
      ((‖a j‖ ^ 2 : ℝ) : ℂ) * (if b then 1 / 2 else -1 / 2)‖ ≤ 3 * u + v := by
  have H := h.cell_matrix hc hn hu j hz a a ha ha
  rwa [← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq] at H

end LGT.YangMills.MatterSites
