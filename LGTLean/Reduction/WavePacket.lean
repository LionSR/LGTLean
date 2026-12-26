/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Wave packets on a finite abelian group

Let `g_x`, `x ∈ A`, be vectors of a Hilbert space whose scalar products are invariant under the
translations of the finite abelian group `A`, and let `y_x` be vectors with
`∑_x χ(x) y_x = e(χ) ∑_x χ(x) g_x` for every character `χ` of `A`: the images of the `g_x` under an
operator with the eigenvalues `e(χ)`. If `|e(χ) - λ|² ≤ ε + C ∑_μ |χ(v_μ) - ω_μ|²` for all `χ`, then
the wave packet `∑_x φ(x) g_x` is an approximate eigenvector with the eigenvalue `λ`, if `φ(x)` is
nearly a plane wave with the factors `ω_μ` under the translations by `v_μ`
(`LGT.norm_wavePacket_sq_le`). The bound does not depend on the size of `A`.
-/

open Finset
open scoped InnerProductSpace

noncomputable section

namespace LGT

variable {A : Type*} [AddCommGroup A]

theorem conj_mul_addChar [Finite A] (χ : AddChar A ℂ) (x y : A) :
    starRingEnd ℂ (χ x) * χ y = χ (y - x) := by
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, neg_add_eq_sub]

variable [Fintype A]

/-- The Fourier coefficient of a function on a finite abelian group. -/
def charSum (φ : A → ℂ) (χ : AddChar A ℂ) : ℂ := ∑ x, starRingEnd ℂ (χ x) * φ x

/-- **Fourier inversion.** -/
theorem sum_charSum_mul (φ : A → ℂ) (y : A) :
    ∑ χ : AddChar A ℂ, charSum φ χ * χ y = Fintype.card A * φ y := by
  classical
  have h1 : ∀ χ : AddChar A ℂ, charSum φ χ * χ y = ∑ x, χ (y - x) * φ x := fun χ ↦ by
    rw [charSum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← conj_mul_addChar]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, AddChar.sum_apply_eq_ite, sub_eq_zero]
  rw [Finset.sum_eq_single y]
  · simp
  · intro x _ hx
    rw [ite_eq_right hx.symm, zero_mul]
  · simp

/-- **Plancherel's identity.** -/
theorem sum_norm_charSum_sq (φ : A → ℂ) :
    ∑ χ : AddChar A ℂ, ‖charSum φ χ‖ ^ 2 = Fintype.card A * ∑ x, ‖φ x‖ ^ 2 := by
  have h1 : ((∑ χ : AddChar A ℂ, ‖charSum φ χ‖ ^ 2 : ℝ) : ℂ) =
      ((Fintype.card A * ∑ x, ‖φ x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have h2 : ∀ χ : AddChar A ℂ, (‖charSum φ χ‖ : ℂ) ^ 2 =
        ∑ y, charSum φ χ * χ y * starRingEnd ℂ (φ y) := fun χ ↦ by
      rw [← Complex.mul_conj']
      conv_lhs => rw [charSum, map_sum, ← charSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [map_mul, Complex.conj_conj, mul_assoc]
    simp_rw [h2]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_charSum_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [mul_assoc, Complex.mul_conj']
  exact_mod_cast h1

/-- The Fourier coefficients of a translated function. -/
theorem charSum_translate_sub (φ : A → ℂ) (v : A) (ω : ℂ) (χ : AddChar A ℂ) :
    charSum (fun x ↦ φ (x - v) - starRingEnd ℂ ω * φ x) χ =
      starRingEnd ℂ (χ v - ω) * charSum φ χ := by
  have h1 : ∑ x, starRingEnd ℂ (χ x) * φ (x - v) = starRingEnd ℂ (χ v) * charSum φ χ := by
    rw [← Equiv.sum_comp (Equiv.addRight v), charSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Equiv.coe_addRight, add_sub_cancel_right, AddChar.map_add_eq_mul, map_mul]
    ring
  rw [charSum]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, h1, map_sub, sub_mul]
  congr 1
  rw [charSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {g y : A → H}

/-- Plane waves with different characters are orthogonal. -/
theorem inner_sum_addChar_eq_zero (hg : ∀ v x x', ⟪g (x + v), g (x' + v)⟫_ℂ = ⟪g x, g x'⟫_ℂ)
    {χ χ' : AddChar A ℂ} (h : χ ≠ χ') :
    ⟪∑ x, χ x • g x, ∑ x, χ' x • g x⟫_ℂ = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, χ v ≠ χ' v := by
    by_contra! h'
    exact h (DFunLike.ext _ _ h')
  have h1 : ∀ ψ : AddChar A ℂ, ∑ x, ψ x • g x = ψ v • ∑ x, ψ x • g (x + v) := fun ψ ↦ by
    rw [← Equiv.sum_comp (Equiv.addRight v), Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Equiv.coe_addRight, AddChar.map_add_eq_mul, smul_smul, mul_comm]
  have h2 : ⟪∑ x, χ x • g (x + v), ∑ x, χ' x • g (x + v)⟫_ℂ =
      ⟪∑ x, χ x • g x, ∑ x, χ' x • g x⟫_ℂ := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hg]
  have h3 := congrArg₂ (fun u w ↦ ⟪u, w⟫_ℂ) (h1 χ) (h1 χ')
  rw [inner_smul_left, inner_smul_right, h2, ← mul_assoc] at h3
  have h4 : starRingEnd ℂ (χ v) * χ' v ≠ 1 := fun h5 ↦ hv <| by
    have h6 : χ v * starRingEnd ℂ (χ v) = 1 := by
      rw [mul_comm, conj_mul_addChar, sub_self, AddChar.map_zero_eq_one]
    calc χ v = χ v * (starRingEnd ℂ (χ v) * χ' v) := by rw [h5, mul_one]
      _ = χ' v := by rw [← mul_assoc, h6, one_mul]
  by_contra h5
  exact h4 (mul_right_cancel₀ h5 (h3.symm.trans (one_mul _).symm))

/-- The norm of a sum of orthogonal vectors. -/
theorem norm_sum_smul_sq_of_orthogonal {I : Type*} [Fintype I] {G : I → H}
    (hG : ∀ i j, i ≠ j → ⟪G i, G j⟫_ℂ = 0) (c : I → ℂ) :
    ‖∑ i, c i • G i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 * ‖G i‖ ^ 2 := by
  classical
  have h1 : ⟪∑ i, c i • G i, ∑ i, c i • G i⟫_ℂ = ∑ i, ((‖c i‖ ^ 2 * ‖G i‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, ← mul_assoc,
        Complex.conj_mul']
      push_cast
      rfl
    · intro j _ hj
      rw [inner_smul_left, inner_smul_right, hG i j hj.symm, mul_zero, mul_zero]
    · simp
  rw [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_sum] at h1
  exact Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans h1)

/-- **A wave packet is an approximate eigenvector**, with an error that does not depend on the size
of the group. -/
theorem norm_wavePacket_sq_le {M : Type*} [Fintype M]
    (hg : ∀ v x x', ⟪g (x + v), g (x' + v)⟫_ℂ = ⟪g x, g x'⟫_ℂ) {B : ℝ}
    (hgB : ∀ φ : A → ℂ, ‖∑ x, φ x • g x‖ ^ 2 ≤ B * ∑ x, ‖φ x‖ ^ 2) {e : AddChar A ℂ → ℂ}
    (hy : ∀ χ : AddChar A ℂ, ∑ x, χ x • y x = e χ • ∑ x, χ x • g x) {z : ℂ} {ε C : ℝ}
    {v : M → A} {ω : M → ℂ}
    (he : ∀ χ : AddChar A ℂ, ‖e χ - z‖ ^ 2 ≤ ε + C * ∑ μ, ‖χ (v μ) - ω μ‖ ^ 2) (φ : A → ℂ) :
    ‖∑ x, φ x • (y x - z • g x)‖ ^ 2 ≤ B * (ε * ∑ x, ‖φ x‖ ^ 2 +
      C * ∑ μ, ∑ x, ‖φ (x - v μ) - starRingEnd ℂ (ω μ) * φ x‖ ^ 2) := by
  have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 Fintype.card_pos
  have h1 : (Fintype.card A : ℂ) • ∑ x, φ x • (y x - z • g x) =
      ∑ χ : AddChar A ℂ, (charSum φ χ * (e χ - z)) • ∑ x, χ x • g x := by
    have h2 : ∀ χ : AddChar A ℂ, (charSum φ χ * (e χ - z)) • ∑ x, χ x • g x =
        ∑ x, (charSum φ χ * χ x) • (y x - z • g x) := fun χ ↦ by
      rw [mul_smul, sub_smul, ← hy, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      module
    simp_rw [h2]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, sum_charSum_mul]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_smul]
  have h3 := norm_sum_smul_sq_of_orthogonal
    (G := fun χ : AddChar A ℂ ↦ ∑ x, χ x • g x)
    (fun χ χ' h ↦ inner_sum_addChar_eq_zero hg h) fun χ ↦ charSum φ χ * (e χ - z)
  rw [← h1, norm_smul, Complex.norm_natCast, mul_pow] at h3
  have h4 : ∀ χ : AddChar A ℂ, ‖∑ x, χ x • g x‖ ^ 2 ≤ B * Fintype.card A := fun χ ↦ by
    refine (hgB χ).trans (le_of_eq ?_)
    simp [AddChar.norm_apply]
  have h5 : ∀ μ, ∑ χ : AddChar A ℂ, ‖charSum φ χ‖ ^ 2 * ‖χ (v μ) - ω μ‖ ^ 2 =
      Fintype.card A * ∑ x, ‖φ (x - v μ) - starRingEnd ℂ (ω μ) * φ x‖ ^ 2 := fun μ ↦ by
    rw [← sum_norm_charSum_sq]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [charSum_translate_sub, norm_mul, RCLike.norm_conj, mul_pow, mul_comm]
  have h6 : (Fintype.card A : ℝ) ^ 2 * ‖∑ x, φ x • (y x - z • g x)‖ ^ 2 ≤
      (Fintype.card A : ℝ) ^ 2 * (B * (ε * ∑ x, ‖φ x‖ ^ 2 +
        C * ∑ μ, ∑ x, ‖φ (x - v μ) - starRingEnd ℂ (ω μ) * φ x‖ ^ 2)) := by
    rw [h3]
    calc _ ≤ ∑ χ : AddChar A ℂ, ‖charSum φ χ‖ ^ 2 *
          (ε + C * ∑ μ, ‖χ (v μ) - ω μ‖ ^ 2) * (B * Fintype.card A) := by
          refine Finset.sum_le_sum fun χ _ ↦ ?_
          rw [norm_mul, mul_pow]
          exact mul_le_mul (mul_le_mul_of_nonneg_left (he χ) (sq_nonneg _)) (h4 χ) (sq_nonneg _)
            (mul_nonneg (sq_nonneg _) ((sq_nonneg _).trans (he χ)))
      _ = (B * Fintype.card A) * (ε * ∑ χ : AddChar A ℂ, ‖charSum φ χ‖ ^ 2 +
          C * ∑ μ, ∑ χ : AddChar A ℂ, ‖charSum φ χ‖ ^ 2 * ‖χ (v μ) - ω μ‖ ^ 2) := by
          rw [Finset.sum_comm (s := (Finset.univ : Finset M)), Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          rw [← Finset.mul_sum]
          ring
      _ = _ := by
          simp_rw [h5]
          rw [sum_norm_charSum_sq, ← Finset.mul_sum]
          ring
  exact le_of_mul_le_mul_left h6 (by positivity)

/-! ### Plane waves on a box of a torus -/

section Box

variable {P : ℕ} [NeZero P] {N : ℕ} {ω : ℂ}

/-- The sequence `ω^n` for `0 ≤ n < N`, and zero otherwise, on the ring of length `P`. -/
def boxWave (N : ℕ) (ω : ℂ) (n : ZMod P) : ℂ := if n.val < N then ω ^ n.val else 0

theorem sum_norm_boxWave_sq (hN : N ≤ P) (hω : ‖ω‖ = 1) :
    ∑ n : ZMod P, ‖boxWave N ω n‖ ^ 2 = N := by
  have h1 : ∀ n : ZMod P, ‖boxWave N ω n‖ ^ 2 = if n.val < N then 1 else 0 := fun n ↦ by
    rw [boxWave]
    split_ifs <;> simp [hω]
  simp_rw [h1]
  rw [Finset.sum_boole]
  have h2 : (Finset.univ.filter fun n : ZMod P ↦ n.val < N).card = (Finset.range N).card := by
    refine Finset.card_nbij (fun n ↦ n.val) (fun n hn ↦ ?_) (fun n _ n' _ h ↦ ?_) fun k hk ↦ ?_
    · exact Finset.mem_coe.2 (Finset.mem_range.2 (Finset.mem_filter.1 hn).2)
    · exact ZMod.val_injective P h
    · have hk' := Finset.mem_range.1 (Finset.mem_coe.1 hk)
      have h3 : ((k : ZMod P)).val = k := ZMod.val_cast_of_lt (hk'.trans_le hN)
      exact ⟨k, by simp [h3, hk'], h3⟩
  rw [h2, Finset.card_range]

theorem sum_norm_boxWave_sub_sq_le (hN : N < P) (hω : ‖ω‖ = 1) :
    ∑ n : ZMod P, ‖boxWave N ω (n - 1) - starRingEnd ℂ ω * boxWave N ω n‖ ^ 2 ≤ 2 := by
  have hωω : starRingEnd ℂ ω * ω = 1 := by rw [Complex.conj_mul', hω]; simp
  have hv : ∀ n : ZMod P, n ≠ 0 → n.val = (n - 1).val + 1 := fun n hn ↦ by
    have h1 : 1 ≤ n.val := Nat.one_le_iff_ne_zero.2 fun h ↦ hn ((ZMod.val_eq_zero n).1 h)
    have h2 := ZMod.val_lt n
    have h3 : n - 1 = ((n.val - 1 : ℕ) : ZMod P) := by
      rw [Nat.cast_sub h1, ZMod.natCast_zmod_val, Nat.cast_one]
    rw [h3, ZMod.val_cast_of_lt (by omega)]
    omega
  have hle : ∀ n : ZMod P, ‖boxWave N ω n‖ ≤ 1 := fun n ↦ by
    rw [boxWave]
    split_ifs <;> simp [hω]
  have h1 : ∀ n : ZMod P, ‖boxWave N ω (n - 1) - starRingEnd ℂ ω * boxWave N ω n‖ ^ 2 ≤
      if n ∈ ({0, (N : ZMod P)} : Finset (ZMod P)) then 1 else 0 := fun n ↦ by
    have hle' : ‖boxWave N ω n‖ ≤ 1 := hle n
    by_cases hn : n = 0
    · subst hn
      have h2 : boxWave N ω ((0 : ZMod P) - 1) = 0 := by
        rw [boxWave, ite_eq_right]
        have h3 : (0 : ZMod P) - 1 = ((P - 1 : ℕ) : ZMod P) := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one]
        rw [h3, ZMod.val_cast_of_lt (by omega)]
        omega
      rw [h2, zero_sub, norm_neg, norm_mul, RCLike.norm_conj, hω, one_mul,
        ite_eq_left (Finset.mem_insert_self _ _)]
      exact pow_le_one₀ (norm_nonneg _) hle'
    · have h2 := hv n hn
      rcases lt_trichotomy n.val N with h3 | h3 | h3
      · have h4 : boxWave N ω (n - 1) - starRingEnd ℂ ω * boxWave N ω n = 0 := by
          rw [boxWave, boxWave, ite_eq_left (by omega), ite_eq_left h3, h2, pow_succ]
          linear_combination -(ω ^ (n - 1).val) * hωω
        rw [h4, norm_zero]
        split_ifs <;> simp
      · have h4 : n = (N : ZMod P) := by rw [← h3, ZMod.natCast_zmod_val]
        rw [ite_eq_left (by rw [h4]; simp), show boxWave N ω n = 0 by
          rw [boxWave, ite_eq_right (by omega)], mul_zero, sub_zero]
        exact pow_le_one₀ (norm_nonneg _) (hle _)
      · rw [show boxWave N ω n = 0 by rw [boxWave, ite_eq_right (by omega)],
          show boxWave N ω (n - 1) = 0 by rw [boxWave, ite_eq_right (by omega)]]
        simp only [mul_zero, sub_zero, norm_zero]
        split_ifs <;> simp
  refine (Finset.sum_le_sum fun n _ ↦ h1 n).trans ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.card_le_two

variable {D : ℕ} {ω : Fin D → ℂ}

/-- **A plane wave on a box** with side length `N` of the torus of period `P`. -/
def boxPacket (N : ℕ) (ω : Fin D → ℂ) (x : Fin D → ZMod P) : ℂ := ∏ μ, boxWave N (ω μ) (x μ)

private theorem sum_prod_eq (f : Fin D → ZMod P → ℝ) :
    ∑ x : Fin D → ZMod P, ∏ μ, f μ (x μ) = ∏ μ, ∑ n, f μ n := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem sum_norm_boxPacket_sq (hN : N ≤ P) (hω : ∀ μ, ‖ω μ‖ = 1) :
    ∑ x : Fin D → ZMod P, ‖boxPacket N ω x‖ ^ 2 = (N : ℝ) ^ D := by
  simp_rw [boxPacket, norm_prod, ← Finset.prod_pow]
  rw [sum_prod_eq fun μ n ↦ ‖boxWave N (ω μ) n‖ ^ 2]
  simp_rw [sum_norm_boxWave_sq hN (hω _)]
  simp

/-- The box has few points at its boundary. -/
theorem sum_norm_boxPacket_sub_sq_le (hN : N < P) (hω : ∀ μ, ‖ω μ‖ = 1) (μ : Fin D) :
    ∑ x : Fin D → ZMod P, ‖boxPacket N ω (x - Pi.single μ 1) -
      starRingEnd ℂ (ω μ) * boxPacket N ω x‖ ^ 2 ≤ 2 * (N : ℝ) ^ (D - 1) := by
  classical
  let f : Fin D → ZMod P → ℂ := fun ν n ↦ if ν = μ then
    boxWave N (ω ν) (n - 1) - starRingEnd ℂ (ω ν) * boxWave N (ω ν) n else boxWave N (ω ν) n
  have h1 : ∀ x : Fin D → ZMod P, boxPacket N ω (x - Pi.single μ 1) -
      starRingEnd ℂ (ω μ) * boxPacket N ω x = ∏ ν, f ν (x ν) := fun x ↦ by
    rw [boxPacket, boxPacket, ← Finset.mul_prod_erase _ _ (Finset.mem_univ μ),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ μ),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ μ)]
    have h2 : ∏ ν ∈ Finset.univ.erase μ, boxWave N (ω ν)
        ((x - Pi.single μ 1 : Fin D → ZMod P) ν) =
          ∏ ν ∈ Finset.univ.erase μ, boxWave N (ω ν) (x ν) :=
      Finset.prod_congr rfl fun ν hν ↦ by
        rw [Pi.sub_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hν), sub_zero]
    have h3 : ∏ ν ∈ Finset.univ.erase μ, f ν (x ν) =
        ∏ ν ∈ Finset.univ.erase μ, boxWave N (ω ν) (x ν) :=
      Finset.prod_congr rfl fun ν hν ↦ ite_eq_right (Finset.ne_of_mem_erase hν)
    have h4 : f μ (x μ) = boxWave N (ω μ) (x μ - 1) -
        starRingEnd ℂ (ω μ) * boxWave N (ω μ) (x μ) := ite_eq_left rfl
    rw [h2, h3, h4, Pi.sub_apply, Pi.single_eq_same]
    ring
  simp_rw [h1, norm_prod, ← Finset.prod_pow]
  rw [sum_prod_eq fun ν n ↦ ‖f ν n‖ ^ 2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ μ)]
  have h5 : ∏ ν ∈ Finset.univ.erase μ, ∑ n, ‖f ν n‖ ^ 2 = (N : ℝ) ^ (D - 1) := by
    rw [Finset.prod_congr rfl fun ν hν ↦ ?_, Finset.prod_const (N : ℝ),
      Finset.card_erase_of_mem (Finset.mem_univ μ), Finset.card_univ, Fintype.card_fin]
    simp only [f, ite_eq_right (Finset.ne_of_mem_erase hν)]
    exact sum_norm_boxWave_sq hN.le (hω ν)
  rw [h5]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  simp only [f, ite_true]
  exact sum_norm_boxWave_sub_sq_le hN (hω μ)

/-- A sum over a box as a sum with a fixed number of terms. -/
theorem sum_boxPacket_smul {E : Type*} [AddCommGroup E] [Module ℂ E] (hN : N ≤ P)
    (g : (Fin D → ZMod P) → E) : ∑ x : Fin D → ZMod P, boxPacket N ω x • g x =
      ∑ z : Fin D → Fin N, (∏ μ, ω μ ^ (z μ).val) • g fun μ ↦ ((z μ).val : ZMod P) := by
  have hval : ∀ (z : Fin D → Fin N) μ, (((z μ).val : ℕ) : ZMod P).val = (z μ).val := fun z μ ↦
    ZMod.val_cast_of_lt ((z μ).isLt.trans_le hN)
  refine (Fintype.sum_of_injective (fun (z : Fin D → Fin N) μ ↦ (((z μ).val : ℕ) : ZMod P))
    (fun z z' h ↦ ?_) _ _ (fun x hx ↦ ?_) fun z ↦ ?_).symm
  · funext μ
    have h1 := congrArg ZMod.val (congrFun h μ)
    dsimp only at h1
    rw [hval, hval] at h1
    exact Fin.ext h1
  · obtain ⟨μ, hμ⟩ : ∃ μ, ¬ (x μ).val < N := by
      by_contra! h
      exact hx ⟨fun μ ↦ ⟨(x μ).val, h μ⟩, funext fun μ ↦ ZMod.natCast_zmod_val _⟩
    rw [boxPacket, Finset.prod_eq_zero (Finset.mem_univ μ) (ite_eq_right hμ), zero_smul]
  · congr 1
    refine Finset.prod_congr rfl fun μ _ ↦ ?_
    rw [boxWave, hval, ite_eq_left (z μ).isLt]

end Box

end LGT

end
