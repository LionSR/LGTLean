/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Winding.Translation
import LGTLean.Net.BlockShift

/-!
# Translation invariance of the distribution of spins away from the seams

Consider the ground state `ψ` of the transverse-field Ising model on the torus `(ℤ/L)²` with field
`b > 0` and periodic or antiperiodic boundary conditions in each direction. In an antiperiodic
direction the invariant translations flip the spins that cross the seam. As long as the
coordinates `0 ≤ p_μ < L` of the sites considered do not pass `L - 1`, no sign occurs. We prove:
for every `q` there is a permutation `T` of the configurations which preserves `ψ`, with
`(T x)_p = x_{p+q}` for all sites `p` with `p_μ + q_μ < L`.

Hence the joint distribution under `ψ²` of the averages of the spins over two squares of side `n`,
at `q` and at `q + y`, is the same as at `0` and at `y`, provided `q_μ + y_μ + n ≤ L` in both
directions.

## Main results

* `LGT.Ising.exists_unwrapped_translate`: the permutation `T`.
* `LGT.Ising.sum_average_translate`: invariance of the joint distribution of two averages.
-/

open LGT.GroupElement (sgn)
open Matrix Finset

noncomputable section

namespace LGT.Ising

open GroupElement Z2

local notation "ℤ₂" => Multiplicative (ZMod 2)
variable {L n : ℕ} [NeZero L] {s : Fin 2 → ℤˣ} {a b : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝒮" => (Fin 2 → ZMod L) → ℤ₂

/-- Let the powers `T^k`, `k < L`, of a permutation translate the spins on the line `p_μ = 0`
without a sign. Then `(T^n x)_p = x_{p + n e_μ}` for every site with `p_μ + n < L`. -/
theorem nowrap_of_axis (μ : Fin 2) {T : Equiv.Perm 𝒮}
    (haxis : ∀ (z : 𝒮) (p : 𝕍), p μ = 0 → ∀ {k : ℕ}, k < L →
      T^[k] z p = z (p + Pi.single μ (k : ZMod L)))
    (x : 𝒮) (p : 𝕍) (hp : (p μ).val + n < L) :
    T^[n] x p = x (p + Pi.single μ (n : ZMod L)) := by
  let q := p - Pi.single μ (p μ)
  have hq : q μ = 0 := by simp [q]
  have h := haxis x q hq hp
  rw [Function.iterate_add_apply, haxis _ q hq (p μ).val_lt,
    ZMod.natCast_zmod_val, Nat.cast_add, ZMod.natCast_zmod_val, Pi.single_add, ← add_assoc,
    show q + Pi.single μ (p μ) = p from sub_add_cancel _ _] at h
  exact h

/-- The `n`-th power of the signed translation in the direction `μ` acts without a sign at the
sites `p` with `p_μ + n < L`. -/
theorem signedTranslation_nowrap (μ : Fin 2) (x : 𝒮) (p : 𝕍)
    (hp : (p μ).val + n < L) :
    (signedTranslation L μ)^[n] x p = x (p + Pi.single μ (n : ZMod L)) :=
  nowrap_of_axis μ (signedTranslation_axis μ) x p hp

/-- If the boundary condition in the direction `μ` is periodic, the ordinary translations in this
direction leave the matrix of the Hamiltonian invariant. -/
theorem plain_translate (μ : Fin 2) (hs : s μ ≠ -1) (t : ZMod L) :
    ∃ T : Equiv.Perm 𝒮, (∀ x p, T x p = x (p + Pi.single μ t)) ∧
      ∀ x y, twistedMatrix (torusSign s) a b (T x) (T y) =
        twistedMatrix (torusSign s) a b x y := by
  let d : 𝕍 := Pi.single μ t
  let T : Equiv.Perm 𝒮 := (Equiv.addRight d).symm.arrowCongr (Equiv.refl ℤ₂)
  have ht (x p) : T x p = x (p + d) := rfl
  have he (p : 𝕍) (ν : Fin 2) : torusSign s (p + d, ν) = torusSign s (p, ν) := by
    by_cases h : ν = μ
    · simp [torusSign, h, hs]
    simp [torusSign, d, Pi.single_eq_of_ne h]
  have hv (x) : isingPotential (torusSign s) a (T x) = isingPotential (torusSign s) a x := by
    unfold isingPotential
    congr 2
    refine Fintype.sum_equiv ((Equiv.addRight d).prodCongr (Equiv.refl (Fin 2))) _ _ ?_
    rintro ⟨p, ν⟩
    simp only [Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_addRight, Equiv.refl_apply, he, ht]
    rw [add_right_comm p d]
  have hf (x p) : T (flipSpin (p + d) x) = flipSpin p (T x) := by
    funext q
    rw [ht, flipSpin, flipSpin]
    by_cases h : q = p
    · simp [h, ht]
    rw [Function.update_of_ne (show q + d ≠ p + d from fun he ↦ h (add_right_cancel he)),
      Function.update_of_ne h, ht]
  let M := twistedMatrix (l := L) (torusSign s) a b
  have hcomm (f : 𝒮 → ℝ) (x) : (M *ᵥ f) (T x) = (M *ᵥ (f ∘ T)) x := by
    unfold M
    rw [twistedMatrix_mulVec_real, twistedMatrix_mulVec_real, hv]
    simp only [Function.comp_apply]
    congr 3
    refine Fintype.sum_equiv (Equiv.addRight d) _ _ fun p ↦ ?_
    simp only [Equiv.coe_addRight, hf]
  refine ⟨T, ht, fun x y ↦ ?_⟩
  simpa [M, mulVec, dotProduct, T.injective.eq_iff] using hcomm (fun z ↦ if z = T y then 1 else 0) x

variable {i : (Fin 2 → ZMod L) → ℤ₂} (hb : 0 < b)
  (hi : ∀ j, (isHermitian_twistedMatrix (l := L) (torusSign s) a b).eigenvalues j ≤
    (isHermitian_twistedMatrix (torusSign s) a b).eigenvalues i)

include hb hi

private theorem axis_translate (μ : Fin 2) (m : ℕ) :
    ∃ T : Equiv.Perm 𝒮,
      (∀ x, (isHermitian_twistedMatrix (torusSign s) a b).eigenfunction i (T x) =
        (isHermitian_twistedMatrix (torusSign s) a b).eigenfunction i x) ∧
      (∀ x p, (p μ).val + m < L → T x p = x (p + Pi.single μ (m : ZMod L))) := by
  by_cases hs : s μ = -1
  · let T := signedTranslation L μ
    refine ⟨Equiv.ofBijective (T^[m]) (T.bijective.iterate m), ?_,
      fun x p hp ↦ signedTranslation_nowrap μ x p hp⟩
    intro x
    change (isHermitian_twistedMatrix (torusSign s) a b).eigenfunction i (T^[m] x) = _
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have h := twistedEigenstate_signedTranslation μ hs hb hi (T^[m] x)
      exact (Complex.ofReal_injective h).trans ih
  obtain ⟨T, ht, hm⟩ := plain_translate (a := a) (b := b) μ hs (m : ZMod L)
  refine ⟨T, ?_, fun x p _ ↦ ht x p⟩
  exact (isHermitian_twistedMatrix (l := L) (torusSign s) a b).top_comp_eq
    (twistedMatrix_top _ a hb hi).1 (twistedMatrix_nonneg _ a hb.le) _ hm

/-- For every `q` there is a permutation `T` of the spin configurations that preserves the ground
state and satisfies `(T x)_p = x_{p+q}` for all sites `p` with `p_μ + q_μ < L` in both directions.
-/
theorem exists_unwrapped_translate (q : 𝕍) :
    ∃ T : Equiv.Perm 𝒮,
      (∀ x, (isHermitian_twistedMatrix (torusSign s) a b).eigenfunction i (T x) =
        (isHermitian_twistedMatrix (torusSign s) a b).eigenfunction i x) ∧
      (∀ x p, (∀ μ, (p μ).val + (q μ).val < L) → T x p = x (p + q)) := by
  obtain ⟨T, ht, ht'⟩ := axis_translate hb hi 0 (q 0).val
  obtain ⟨U, hu, hu'⟩ := axis_translate hb hi 1 (q 1).val
  refine ⟨U.trans T, fun x ↦ (ht (U x)).trans (hu x), ?_⟩
  intro x p hp
  rw [Equiv.trans_apply, ht' _ _ (hp 0), hu' _ _ (by simpa using hp 1),
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_assoc]
  congr 2
  funext μ
  fin_cases μ <;> simp

/-- Let `q_μ + y_μ + n ≤ L` in both directions. Then the averages of the spins over the squares of
side `n` at `q` and `q + y` have the same joint distribution in the ground state as those at `0`
and `y`. -/
theorem sum_average_translate (q y : 𝕍)
    (h : ∀ μ, (q μ).val + (y μ).val + n ≤ L) (F : ℝ → ℝ → ℝ) :
    ∑ x, (isHermitian_twistedMatrix (torusSign s) a b).eigenfunction i x ^ 2 *
      F (Block.average n q (sgn ∘ x)) (Block.average n (q + y) (sgn ∘ x)) =
    ∑ x, (isHermitian_twistedMatrix (torusSign s) a b).eigenfunction i x ^ 2 *
      F (Block.average n 0 (sgn ∘ x)) (Block.average n y (sgn ∘ x)) := by
  obtain ⟨T, ht, hs⟩ := exists_unwrapped_translate hb hi q
  refine Fintype.sum_equiv T _ _ fun x ↦ ?_
  have he (u : 𝕍) (hu : ∀ μ, (q μ).val + (u μ).val + n ≤ L) :
      Block.average n (q + u) (sgn ∘ x) = Block.average n u (sgn ∘ T x) := by
    unfold Block.average
    congr 1
    refine sum_congr rfl fun j hj ↦ sum_congr rfl fun k hk ↦ ?_
    rw [add_comm q, Block.shift_add, Function.comp_apply, Function.comp_apply, hs]
    intro μ
    have hh : ((![j, k] : Fin 2 → ZMod L) μ).val < n := by
      have hj' := mem_range.mp hj
      have hk' := mem_range.mp hk
      have hu' := hu μ
      fin_cases μ <;> simp [ZMod.val_natCast_of_lt (show j < L by omega),
        ZMod.val_natCast_of_lt (show k < L by omega), hj', hk']
    unfold Block.shift
    rw [Pi.add_apply, ZMod.val_add_of_lt (by have := hu μ; omega)]
    have := hu μ
    omega
  have h₀ := he 0 (by intro μ; simp; have := h μ; omega)
  rw [add_zero] at h₀
  rw [ht, h₀, he y h]

end LGT.Ising
