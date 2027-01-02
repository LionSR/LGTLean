/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.LayerKernel

/-!
# The infrared bound for neighbouring variables on a cycle

Let `u_0, …, u_{L−1}` be variables in a finite set `S`, arranged on a cycle, with the weight
`∏_j d(u_j) K(u_j, u_{j+1})`, where `d ≥ 0` and `K(x, y) = ∑_s κ(x, s) κ(y, s) ≥ 0`. Assume
`LGT.IsLinearKernel K κ φ ζ Λ`: for the weights `κ(x, s) κ(y, s)` on `s`, the function `ζ(s)` has
the mean `φ(x) + φ(y)` and a variance at most `Λ`. Then for every `L` and every `z` the average of
`(φ(u_z) − φ(u_{z+1}))²` is at most `Λ`.

After the bond between `z` and `z + 1` is cut, the sum over the other variables is an entry of the
matrix `(D K)ⁿ D` with `n = L − 1` and `D = diag d`. This matrix is positive semidefinite for every
`n`, so `L` may be odd.

## Main results

* `LGT.IsLinearKernel.cycle_bound`: the bound for one bond of a cycle.
-/

open Matrix Finset

noncomputable section

namespace LGT.IsLinearKernel

variable {S U : Type*} [Fintype S] [DecidableEq S] [Fintype U]
  {K : S → S → ℝ} {κ : S → U → ℝ} {φ : S → ℝ} {ζ : U → ℝ} {Λ : ℝ}
  {d : S → ℝ}

private theorem path_pos {A : Matrix S S ℝ} (ha : A.PosSemidef) (hd : ∀ x, 0 ≤ d x)
    (n : ℕ) : ((diagonal d * A) ^ n * diagonal d).PosSemidef := by
  let D := diagonal d
  have hp : D.PosSemidef := .diagonal hd
  have hd' : Dᴴ = D := hp.isHermitian
  have ha' : Aᴴ = A := ha.isHermitian
  change ((D * A) ^ n * D).PosSemidef
  induction n using Nat.twoStepInduction with
  | zero => simpa only [pow_zero, Matrix.one_mul] using hp
  | one => simpa only [pow_one, hd'] using ha.mul_mul_conjTranspose_same D
  | more n ih _ =>
    have he := ih.mul_mul_conjTranspose_same (D * A)
    rw [conjTranspose_mul, ha', hd'] at he
    rw [pow_succ', pow_succ]
    simpa only [Matrix.mul_assoc] using he

private theorem path_nonneg (hk : ∀ x y, 0 ≤ K x y) (hd : ∀ x, 0 ≤ d x)
    (n : ℕ) (x y : S) : 0 ≤ ((diagonal d * of K) ^ n * diagonal d) x y := by
  induction n generalizing x y with
  | zero =>
    rw [pow_zero, Matrix.one_mul, diagonal_apply]
    split <;> first | exact hd _ | exact le_rfl
  | succ n ih =>
    rw [pow_succ', Matrix.mul_assoc, Matrix.mul_apply]
    exact sum_nonneg fun u _ ↦ by
      rw [diagonal_mul, of_apply]
      exact mul_nonneg (mul_nonneg (hd _) (hk _ _)) (ih _ _)

omit [DecidableEq S] in
private theorem shift_cycle {L : ℕ} [NeZero L] (z : ZMod L) (A F : S → S → ℝ) :
    (∑ u : ZMod L → S, F (u z) (u (z + 1)) * ∏ j, A (u j) (u (j + 1))) =
      ∑ u : ZMod L → S, F (u 0) (u 1) * ∏ j, A (u j) (u (j + 1)) := by
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.subRight z) (Equiv.refl S)) _ _ fun u ↦ ?_
  have he (j) : Equiv.arrowCongr (Equiv.subRight z) (Equiv.refl S) u j = u (j + z) := rfl
  simp only [he, zero_add, add_comm 1 z]
  refine congrArg (_ * ·) ?_
  exact Fintype.prod_equiv (Equiv.subRight z) _ _ fun j ↦ by
    simp only [Equiv.subRight_apply, sub_add_cancel, add_right_comm (j - z) 1]

private theorem open_cycle (n : ℕ) (F : S → S → ℝ)
    (hs : ((diagonal d * of K) ^ n * diagonal d).IsHermitian) :
    (∑ u : ZMod (n + 1) → S, F (u 0) (u 1) *
      ∏ j, (d (u j) * K (u j) (u (j + 1)))) =
    ∑ x, ∑ y, K x y * ((diagonal d * of K) ^ n * diagonal d) x y * F x y := by
  let D := diagonal d
  let A := D * of K
  let B : Matrix S S ℝ := of fun x y ↦ K x y * F x y
  let C (i : ℕ) := if i = 0 then D * B else A
  have he : ((List.range (n + 1)).map C).prod = D * B * A ^ n := by
    have hc : C ∘ Nat.succ = fun _ ↦ A := funext fun _ ↦ by simp [C]
    rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map, hc,
      List.map_const', List.prod_replicate, List.length_range]
    rfl
  have hp (u : Fin (n + 1) → S) (i : Fin (n + 1)) :
      C i (u i) (u (i + 1)) =
        (if i = 0 then F (u 0) (u 1) else 1) * (d (u i) * K (u i) (u (i + 1))) := by
    by_cases h : i = 0
    · subst i
      simp only [C, Fin.val_zero, ite_true, zero_add, D, B, diagonal_mul, of_apply]
      ring
    have hi : i.val ≠ 0 := fun h' ↦ h (Fin.val_eq_zero_iff.mp h')
    simp only [C, ite_eq_right hi, ite_eq_right h, A, D, diagonal_mul, of_apply, one_mul]
  have hl := Ising.trace_prod_range n C
  rw [he] at hl
  simp only [hp, prod_mul_distrib, prod_ite_eq' univ (0 : Fin (n + 1)),
    ite_eq_left (mem_univ _)] at hl
  change (∑ u : Fin (n + 1) → S, F (u 0) (u 1) *
    ∏ j, (d (u j) * K (u j) (u (j + 1)))) = _
  simp only [prod_mul_distrib]
  rw [← hl, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, trace]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine sum_congr rfl fun y _ ↦ ?_
  have hy : (A ^ n * D) y x = (A ^ n * D) x y := by
    simpa only [conjTranspose_apply, star_trivial] using congrArg (fun M ↦ M x y)
      (show (A ^ n * D)ᴴ = A ^ n * D from hs)
  rw [hy]
  simp only [B, of_apply]
  ring

end LGT.IsLinearKernel

namespace LGT.IsLinearKernel

variable {S U : Type*} [Fintype S] [Fintype U]
  {K : S → S → ℝ} {κ : S → U → ℝ} {φ : S → ℝ} {ζ : U → ℝ} {Λ : ℝ} {d : S → ℝ}

/-- **Infrared bound for one bond.** On a cycle of any length `L`, with the weight
`∏_j d(u_j) K(u_j, u_{j+1})` and `d ≥ 0`, the average of `(φ(u_z) − φ(u_{z+1}))²` is at most `Λ`.
The bound is stated without division by the total weight. -/
theorem cycle_bound (hK : IsLinearKernel K κ φ ζ Λ) (hd : ∀ x, 0 ≤ d x)
    {L : ℕ} [NeZero L] (z : ZMod L) :
    (∑ u : ZMod L → S, (φ (u z) - φ (u (z + 1))) ^ 2 *
      ∏ j, (d (u j) * K (u j) (u (j + 1)))) ≤
      Λ * ∑ u : ZMod L → S, ∏ j, (d (u j) * K (u j) (u (j + 1))) := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  have hk : (of K).PosSemidef := by
    have he : of K = of κ * (of κ)ᴴ := by
      ext x y
      simpa only [Matrix.mul_apply, conjTranspose_apply, star_trivial, of_apply] using
        (hK.factor x y).symm
    rw [he]
    exact posSemidef_self_mul_conjTranspose _
  have hp := path_pos hk hd n
  let F (x y : S) := (φ x - φ y) ^ 2
  have he := shift_cycle z (fun x y ↦ d x * K x y) F
  have h₀ := open_cycle n (fun _ _ ↦ 1) hp.isHermitian
  simp only [one_mul, mul_one] at h₀
  rw [he, open_cycle n F hp.isHermitian, h₀]
  exact hK.cut_bound hp (path_nonneg hK.nonneg hd n)

end LGT.IsLinearKernel
