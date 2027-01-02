/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.FieldSize

/-!
# Translation invariance of the magnetization in a longitudinal field

Let `V = (ℤ/L)²` be the periodic square (`Fin 2 → ZMod L`), with `2L²` bonds joining each `x` to
`x + e₁` and `x + e₂`. A spin configuration is `U : V → ℤ₂`, with signs `Z_x(U) = sgn (U x) = ±1`.
The transverse-field Ising Hamiltonian is `H = a ∑_{⟨x,y⟩} (1 − Z_x Z_y) + b ∑_x (1 − X_x)`, where
`X_x` flips the spin at `x`, `a` is the bond coupling and `b` the transverse field. The library
works with the real symmetric matrix `M = −H`, `LGT.Ising.periodicMatrix L a b` (by definition
`twistedMatrix (fun _ ↦ 1) a b`), so the ground states of `H` are the eigenvectors of `M` for its
largest eigenvalue. In a longitudinal field `u` the matrix is `M_u = M + u S`, where `S = ∑_x Z_x`
(`addField M spinTotal u`). `fieldDensity L a b u j = L⁻² ⟨v_j, S v_j⟩` is the magnetization per
site in the normalized eigenvector `v_j` of `M_u`.

For `b > 0` the largest eigenvalue of `M_u` is simple, and hence its eigenvector is invariant under
translations up to a factor. The magnetization per site is therefore the expectation of a single
spin, `⟨v, Z_0 v⟩`. This relates the density, which occurs in energy estimates, to the local
observable that defines the residual magnetization.

## Main results

* `LGT.Ising.Boundary.field_simple`: the largest eigenvalue in a field is simple.
* `LGT.Ising.Boundary.field_site`: the density is the expectation of the spin at the origin.
-/

open LGT.GroupElement (sgn)
open Filter Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement Z2 FieldResponse

variable {L : ℕ} [NeZero L] {a b u : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
local notation "ℍ" => isHermitian_addField (𝕄) spinTotal

/-- For `b > 0` and every real field `u`, the largest eigenvalue of `M + u S` is simple. -/
theorem field_simple (hb : 0 < b) {i : 𝕌}
    (hi : ∀ k, (ℍ u).eigenvalues k ≤ (ℍ u).eigenvalues i) :
    ∀ k, k ≠ i → (ℍ u).eigenvalues k < (ℍ u).eigenvalues i := by
  have he (U U' : 𝕌) (hne : U ≠ U') : addField (periodicMatrix L a b) spinTotal u U U' =
      periodicMatrix L a b U U' := by
    rw [addField, Matrix.add_apply, Matrix.smul_apply, diagonal_apply_ne _ hne, smul_zero, add_zero]
  refine (ℍ u).eigenvalue_lt_of_connected (fun U U' h ↦ ?_) ?_ hi
  · exact (twistedMatrix_nonneg _ _ hb.le _ _ h).trans_eq (he U U' h).symm
  intro Z U₀ h₀ hc
  exact twistedMatrix_connected _ a hb Z U₀ h₀ fun U hU U' hh hne ↦
    hc U hU U' (hh.trans_eq (he U U' hne).symm) hne

private theorem translated_action (p : 𝕍) (a b u : ℝ) (v : 𝕌 → ℝ) (U : 𝕌) :
    (addField (periodicMatrix L a b) spinTotal u *ᵥ
      fun W ↦ v (W ∘ Equiv.addRight p)) U =
    (addField (periodicMatrix L a b) spinTotal u *ᵥ v) (U ∘ Equiv.addRight p) := by
  have he : spinTotal (U ∘ Equiv.addRight p) = spinTotal U :=
    Equiv.sum_comp (Equiv.addRight p) (fun x ↦ sgn (U x))
  rw [field_action, field_action, he]
  have h := isingPotential_add a p U
  change isingPotential (fun _ ↦ 1) a (U ∘ Equiv.addRight p) = _ at h
  rw [h]
  exact congrArg (fun z ↦ -(b * z) + (isingPotential (fun _ ↦ 1) a U +
    u * spinTotal U) * v (U ∘ Equiv.addRight p)) (flip_sum (Equiv.addRight p).toEmbedding v U)

/-- For `b > 0`, the magnetization per site in the normalized ground state `v` in the field `u` is
the expectation `⟨v, Z_0 v⟩` of the spin at the origin. -/
theorem field_site (hb : 0 < b) {i : 𝕌}
    (hi : ∀ k, (ℍ u).eigenvalues k ≤ (ℍ u).eigenvalues i) :
    fieldDensity L a b u i = ∑ U, oneSign 0 U * ((ℍ u).eigenfunction i U) ^ 2 := by
  let M := (ℍ u)
  let v := M.eigenfunction i
  have hn : ∑ U, v U ^ 2 = 1 := by simpa only [v, sq, ite_true] using M.sum_eigenfunction_mul i i
  have he (p : 𝕍) : ∑ U, oneSign p U * v U ^ 2 = ∑ U, oneSign 0 U * v U ^ 2 := by
    let P : Equiv.Perm (𝕌) := (Equiv.addRight p).symm.arrowCongr (Equiv.refl _)
    let w := fun U ↦ v (P U)
    have hw : addField (periodicMatrix L a b) spinTotal u *ᵥ w = M.eigenvalues i • w := by
      funext U
      exact (translated_action p a b u v U).trans
        (congrFun (M.mulVec_eigenfunction i) (P U))
    have hc : ∀ U, w U = M.realCoefficient w i * v U := M.eq_of_le_energy
      (field_simple hb hi) (f := w) (by
        change _ ≤ ∑ U, w U * (addField (periodicMatrix L a b) spinTotal u *ᵥ w) U
        rw [hw, mul_sum]
        exact le_of_eq (sum_congr rfl fun _ _ ↦ by rw [Pi.smul_apply, smul_eq_mul]; ring))
    have hc' : M.realCoefficient w i ^ 2 = 1 := by
      have hh : ∑ U, w U ^ 2 = 1 := (Equiv.sum_comp P fun U ↦ v U ^ 2).trans hn
      simpa only [hc, mul_pow, ← mul_sum, hn, mul_one] using hh
    conv_rhs => rw [← Equiv.sum_comp P fun U ↦ oneSign 0 U * v U ^ 2]
    refine sum_congr rfl fun U _ ↦ ?_
    have h₁ : v (P U) ^ 2 = v U ^ 2 := by
      change w U ^ 2 = _
      rw [hc, mul_pow, hc', one_mul]
    rw [h₁]
    have h₂ : oneSign 0 (P U) = oneSign p U := by
      change sgn (U (0 + p)) = _
      rw [zero_add]
      rfl
    rw [h₂]
  change (∑ U, spinTotal U * v U ^ 2) / L ^ 2 = _
  have hs : ∑ U, spinTotal U * v U ^ 2 = ∑ p : 𝕍, ∑ U, oneSign p U * v U ^ 2 := by
    rw [sum_comm]
    simp only [spinTotal, oneSign, sum_mul]
  have := NeZero.pos L
  rw [hs, sum_congr rfl fun p _ ↦ he p, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, mul_div_cancel_left₀ _ (by
      positivity)]

end LGT.Ising.Boundary
