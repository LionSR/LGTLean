/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingEvenGap

/-!
# The even gap is attained

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue. `HasEvenGap L a b d` means that `⟨f, M f⟩ ≤ (Λ − d) ‖f‖²` for every real
function `f` that is even, i.e. invariant under the flip `Z2.flipAll` of all spins, and orthogonal
to an eigenvector for the largest eigenvalue `Λ` of `M`.

For `b > 0` and `L ≥ 2` there is a largest constant `d` for which `HasEvenGap L a b d` holds. It is
positive, and `Λ − d` is the eigenvalue of a nonzero even eigenfunction. The eigenbasis of `M`
provided by the spectral theorem may mix parities in a degenerate eigenspace, so one considers all
its vectors, other than the ground state, with a nonzero even part. There is such a vector, since
for `L ≥ 2` the constant function and a product of two spins are linearly independent even
functions. The even part is then itself an eigenfunction.

## Main results

* `LGT.Ising.Boundary.exists_even_first`: existence of the first even excitation.
-/

open Filter Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement Z2 FieldResponse

variable {L : ℕ} [NeZero L] {a b : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

private theorem even_coeff {f : 𝕌 → ℝ} (hf : ∀ U, f (flipAll U) = f U) (i : 𝕌)
    (hz : (fun U ↦ (𝕄).eigenfunction i U + (𝕄).eigenfunction i (flipAll U)) = 0) :
    (𝕄).realCoefficient f i = 0 := by
  let v := (𝕄).eigenfunction i
  have he (U) : v (flipAll U) = -v U := eq_neg_of_add_eq_zero_left
    ((add_comm _ _).trans (congrFun hz U))
  have h := sum_flipAll fun U ↦ v U * f U
  simp only [he, hf, neg_mul, sum_neg_distrib] at h
  change ∑ U, v U * f U = 0
  linarith

private theorem even_other (a b : ℝ) (hl : 2 ≤ L) (i : 𝕌) :
    ∃ j, j ≠ i ∧ (fun U ↦
      (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenfunction j U +
      (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenfunction j (flipAll U)) ≠ 0 := by
  by_contra! h
  let M := isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
  have he (f : 𝕌 → ℝ) (hf : ∀ U, f (flipAll U) = f U) (U) :
      f U = M.realCoefficient f i * M.eigenfunction i U := by
    rw [M.eq_sum_realCoefficient f U]
    refine sum_eq_single_of_mem i (mem_univ _) fun j _ hj ↦ ?_
    have hz : M.realCoefficient f j = 0 := even_coeff hf j (h j hj)
    rw [hz, zero_mul]
  have hc := he (fun _ ↦ 1) (fun _ ↦ rfl)
  let p : 𝕍 := 0
  let q : 𝕍 := fun _ ↦ (1 : ℕ)
  have hq : q ≠ p := by
    intro heq
    have hh := congrArg ZMod.val (congrFun heq 0)
    change ((1 : ℕ) : ZMod L).val = (0 : ZMod L).val at hh
    rw [ZMod.val_natCast_of_lt hl, ZMod.val_zero] at hh
    contradiction
  let U : 𝕌 := 1
  have hc' : M.realCoefficient (fun _ ↦ 1) i ≠ 0 := by
    intro hz
    have h₁ := hc U
    rw [hz, zero_mul] at h₁
    exact one_ne_zero h₁
  have hv : M.eigenfunction i (flipSpin p U) = M.eigenfunction i U :=
    mul_left_cancel₀ hc' ((hc _).symm.trans (hc _))
  have hh := he (pairSign p q) (pairSign_flipAll p q)
  have hd : pairSign p q (flipSpin p U) = -pairSign p q U := by
    rw [pairSign, pairSign, flipSpin, Function.update_self, Function.update_of_ne hq,
      signR_ofAdd_mul, neg_mul]
  have hu := hh (flipSpin p U)
  rw [hv, ← hh U, hd] at hu
  have hz : pairSign p q U = 0 := by linarith
  have := sq_pairSign p q U
  simp [hz] at this

/-- Let `b > 0` and `L ≥ 2`, and let `Λ` be the largest eigenvalue of `M`. There is `d > 0` such
that `HasEvenGap L a b d` holds and `Λ − d` is an eigenvalue of `M` with a nonzero eigenfunction
that is even under the flip of all spins. -/
theorem exists_even_first (hb : 0 < b) (hl : 2 ≤ L) {i : 𝕌}
    (hi : ∀ k, (𝕄).eigenvalues k ≤ (𝕄).eigenvalues i) :
    ∃ d : ℝ, 0 < d ∧ HasEvenGap L a b d ∧
      ∃ f : 𝕌 → ℝ, f ≠ 0 ∧ (∀ U, f (flipAll U) = f U) ∧
        periodicMatrix L a b *ᵥ f = ((𝕄).eigenvalues i - d) • f := by
  classical
  let M := (𝕄)
  let e (j : 𝕌) (U : 𝕌) := M.eigenfunction j U + M.eigenfunction j (flipAll U)
  let S := univ.filter fun j ↦ j ≠ i ∧ e j ≠ 0
  have hs : S.Nonempty := by
    obtain ⟨j, hj, hj'⟩ := even_other a b hl i
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj, hj'⟩⟩
  obtain ⟨j, hj, hmax⟩ := S.exists_max_image M.eigenvalues hs
  obtain ⟨hne, hj'⟩ := (mem_filter.mp hj).2
  have ht := (twistedMatrix_top _ a hb hi).1
  refine ⟨M.eigenvalues i - M.eigenvalues j, sub_pos.mpr (ht j hne), ?_,
    e j, hj', fun U ↦ by simp only [e, flipAll_flipAll, add_comm], ?_⟩
  · intro l hl' f hf ho
    have he : l = i := by
      by_contra h
      exact (ht l h).not_ge (hl' i)
    subst l
    change form (periodicMatrix L a b) f ≤
      (M.eigenvalues i - (M.eigenvalues i - M.eigenvalues j)) * ∑ U, f U ^ 2
    rw [sub_sub_cancel, form, M.sum_mul_mulVec, M.sum_sq, mul_sum]
    refine sum_le_sum fun k _ ↦ ?_
    by_cases hk : k = i
    · subst k
      simp [ho]
    by_cases hz : e k = 0
    · have h₁ : M.realCoefficient f k = 0 := even_coeff hf k hz
      simp [h₁]
    exact mul_le_mul_of_nonneg_right (hmax k (mem_filter.mpr ⟨mem_univ _, hk, hz⟩)) (sq_nonneg _)
  rw [sub_sub_cancel]
  have he : e j = M.eigenfunction j + fun U ↦ M.eigenfunction j (flipAll U) := rfl
  have h₁ : periodicMatrix L a b *ᵥ M.eigenfunction j =
      M.eigenvalues j • M.eigenfunction j := M.mulVec_eigenfunction j
  funext U
  rw [he, mulVec_add, Pi.add_apply, mulVec_flipAll, h₁]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add]

end LGT.Ising.Boundary
