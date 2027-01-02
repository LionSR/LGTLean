/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkWall.WallConfigurations
import LGTLean.Examples.QuarkWall.NumberProfile

/-!
# The fractional charge of a wall

On a ring let the vertices with `s v = true` be filled with `N` fermions, and let the vertices
with `s v = false`, called free, have `0` or `N` fermions, alternating along the ring except at
one bond `(i, σ i)`, whose ends are both empty or both full. Here `σ` maps a free vertex to the
next one. This is the wall at the position `i`, and `IsWallShape` describes the occupation numbers
`c i`.

To a cell, consisting of a free vertex `x`, the filled vertex `z` after it and the next free
vertex `y = σ x`, assign the charge

`(k_x + 2 k_z + k_y - 3N) / (2N)`.

It is the excess of the baryon number over that of the alternating filling, with weight one half
for the two end vertices, and with `N` fermions counted as one baryon. In the configuration `c i`
it is `±1/2` in the cell of the wall, `+` for a full and `-` for an empty wall, and zero in every
other cell.

Let `φ_i` be an orthonormal family of quantum states which has these occupation numbers up to
small errors `u ≥ 0` and `v` (`LGT.YangMills.MatterSites.IsNumberProfile`). Then the operator of the
cell charge at `j` acts on the span of the `φ_i` as `±1/2` times the projection onto `φ_j`, up to
an error `3u + v` in norm.

## Main definitions

* `LGT.YangMills.MatterSites.IsWallShape`: the occupation numbers.
* `LGT.YangMills.MatterSites.cellCharge`, `LGT.YangMills.MatterSites.cellChargeOp`: the charge of
  a cell.

## Main results

* `LGT.YangMills.MatterSites.IsWallShape.charge`: the charge in the classical configurations.
* `LGT.YangMills.MatterSites.IsNumberProfile.cell_matrix`,
  `LGT.YangMills.MatterSites.IsNumberProfile.cell`: the charge in the quantum states.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff
open scoped lp InnerProductSpace

noncomputable section

namespace LGT.YangMills.MatterSites

variable {V E κ n : Type*} [DecidableEq V] {s : V → Bool} {σ : Equiv.Perm V}
  {N : ℕ} {b : Bool} {c : {v // s v = false} → V → ℕ}

/-- The occupation numbers `c i` with a wall at the free vertex `i`: `N` at the vertices with
`s v = true`, and `0` or `N` at the free ones, alternating along `σ` except that `i` and `σ i` are
both full if `b = true` and both empty if `b = false`. -/
structure IsWallShape (N : ℕ) (s : V → Bool) (σ : V → V) (b : Bool)
    (c : {v // s v = false} → V → ℕ) : Prop where
  /-- The vertices with `s v = true` have occupation `N`. -/
  full : ∀ i v, s v = true → c i v = N
  /-- Every occupation number is `0` or `N`. -/
  values : ∀ i v, c i v = 0 ∨ c i v = N
  /-- The two vertices `i` and `σ i` are both full or both empty. -/
  defect : ∀ i, c i i = (if b then N else 0) ∧ c i (σ i) = (if b then N else 0)
  /-- At every other free vertex `v`, exactly one of `v` and `σ v` is full. -/
  elsewhere : ∀ i v, s v = false → v ≠ i.val → c i v + c i (σ v) = N

/-- The occupation numbers of a family of fillings with one wall, `IsOneWallFamily`, have the form
`IsWallShape`, with a full wall for `h > W` and an empty one for `h < W`. -/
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

/-- The excess of the baryon number in the cell with the free ends `x`, `y` and the vertex `z`
between them: `(k_x + 2 k_z + k_y - 3N) / (2N)`. -/
def cellCharge (N : ℕ) (x z y : V) (k : V → ℕ) : ℝ :=
  ((k x : ℝ) + 2 * k z + k y - 3 * N) / (2 * N)

/-- In the configuration with the wall at `i`, the charge of the cell at `j` is `1/2` (full wall)
or `-1/2` (empty wall) for `i = j` and zero for `i ≠ j`. -/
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

/-- The cell charge as a multiplication operator on the square-summable functions of the
configurations. -/
def cellChargeOp [Fintype n] (x z y : V) :
    ConfigL2 (E ⊕ V) (κ × Finset n) →L[ℂ] ConfigL2 (E ⊕ V) (κ × Finset n) :=
  mulOp (fun a ↦ cellCharge (Fintype.card n) x z y fun w ↦ (a (.inr w)).2.card) 2 fun a ↦ by
    have H := centered_cellCharge_le x z y (N := Fintype.card n)
      (k := fun w ↦ (a (.inr w)).2.card) (fun _ ↦ Finset.card_le_univ _)
    rw [abs_le] at H ⊢
    constructor <;> linarith

omit [DecidableEq V] in
/-- Let the orthonormal family `φ` have the occupation numbers `c i` of a wall, with errors `u ≥ 0`
and `v`. For unit vectors `a`, `d` of coefficients, the matrix element of the cell charge at `j`
between `∑_i a_i φ_i` and `∑_i d_i φ_i` differs from `±(1/2) conj a_j d_j` by at most `3u + v`,
with the sign `+` for a full and `-` for an empty wall. -/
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
/-- Under the same hypotheses the mean of the cell charge at `j` in the state `∑_i a_i φ_i`
differs by at most `3u + v` from `±1/2` times the probability `|a_j|²` of the wall at `j`. -/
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
