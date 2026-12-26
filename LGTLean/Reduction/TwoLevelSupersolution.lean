/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.TwoLevelOscillation

/-!
# An upper bound of the splitting of two levels by a supersolution

Let `H` be a real symmetric matrix with nonpositive elements outside the diagonal, with a ground
state `φ` that has the same weight at two sites `S` and `B`. Let `f` be nonnegative, `f S = 1`, and
`(H - E) f ≥ 0` at all sites except `S` and `B`. Then the splitting of the two lowest levels is
bounded by the flow of `f` into `B` (`LGT.TwoLevel.splitting_le_of_supersolution`).

The trial state for the next level is the minimum of `f` and `φ / φ_S`. It is a supersolution as
well, and it is compared with `φ` itself, which solves the equation. The operator is not inverted.

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset Matrix

namespace LGT

namespace TwoLevel

variable {X : Type*} [Fintype X] [DecidableEq X] {H : Matrix X X ℝ}

/-- **The splitting is bounded by the flow of a supersolution.** -/
theorem splitting_le_of_supersolution (hH : H.IsSymm) (hneg : ∀ x y, x ≠ y → H x y ≤ 0)
    {E E' : ℝ} {φ : X → ℝ} (hφ : IsGroundState H E φ) (h0 : ∀ x, 0 < φ x)
    (hnext : ∀ y : X → ℝ, φ ⬝ᵥ y = 0 → E' * (y ⬝ᵥ y) ≤ y ⬝ᵥ H *ᵥ y) (hle : E ≤ E') {S B : X}
    (hne : S ≠ B) (heq : φ S = φ B) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hfS : f S = 1)
    (hfB : f B < 1) (hsuper : ∀ x, x ≠ S → x ≠ B → E * f x ≤ (H *ᵥ f) x) :
    (E' - E) * (1 - f B) ≤ 2 * ∑ z ∈ univ.erase B, -H B z * f z := by
  set w := φ S with hw
  have hw0 : 0 < w := h0 S
  set g : X → ℝ := fun x ↦ φ x / w with hg
  have hg0 : ∀ x, 0 < g x := fun x ↦ div_pos (h0 x) hw0
  have hgE : ∀ x, (H *ᵥ g) x = E * g x := fun x ↦ by
    have h1 : g = w⁻¹ • φ := funext fun x ↦ by simp [hg, div_eq_inv_mul]
    rw [h1, mulVec_smul, hφ.eigen]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  set y : X → ℝ := fun x ↦ min (g x) (f x) with hy
  have hyS : y S = 1 := by simp [hy, hg, hfS, ← hw, div_self hw0.ne']
  have hyB : y B = f B := by
    simp only [hy, hg, ← heq, div_self hw0.ne']
    exact min_eq_right hfB.le
  have hy0 : ∀ x, 0 ≤ y x := fun x ↦ le_min (hg0 x).le (hf x)
  -- the minimum is a supersolution
  have hmul : ∀ (v : X → ℝ) x, (H *ᵥ v) x = H x x * v x + ∑ z ∈ univ.erase x, H x z * v z :=
    fun v x ↦ (add_sum_erase _ (fun z ↦ H x z * v z) (mem_univ x)).symm
  have hmono : ∀ {v : X → ℝ} x, (∀ z, y z ≤ v z) →
      ∑ z ∈ univ.erase x, H x z * v z ≤ ∑ z ∈ univ.erase x, H x z * y z := fun {v} x hv ↦
    sum_le_sum fun z hz ↦ mul_le_mul_of_nonpos_left (hv z) (hneg x z (ne_of_mem_erase hz).symm)
  have hys : ∀ x, x ≠ S → x ≠ B → 0 ≤ (H *ᵥ y) x - E * y x := fun x hx hx' ↦ by
    rcases le_total (g x) (f x) with h | h
    · have h1 : y x = g x := min_eq_left h
      have h2 := hgE x
      have h3 := hmono (v := g) x fun z ↦ min_le_left _ _
      rw [hmul] at h2 ⊢
      rw [h1]
      linarith
    · have h1 : y x = f x := min_eq_right h
      have h2 := hsuper x hx hx'
      have h3 := hmono (v := f) x fun z ↦ min_le_right _ _
      rw [hmul] at h2 ⊢
      rw [h1]
      linarith
  -- the energy of the trial state
  set R : X → ℝ := fun x ↦ (H *ᵥ y) x - E * y x with hR
  have hsplit : ∀ G : X → ℝ, ∑ x, G x = G S + (G B + ∑ x ∈ (univ.erase S).erase B, G x) :=
    fun G ↦ by
      rw [← add_sum_erase _ _ (mem_univ S),
        ← add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ B⟩)]
  have hgR : ∑ x, g x * R x = 0 := by
    have h1 : g ⬝ᵥ H *ᵥ y = E * (g ⬝ᵥ y) := by
      rw [dotProduct_mulVec_symm hH, dotProduct, dotProduct, mul_sum]
      exact sum_congr rfl fun x _ ↦ by rw [hgE]; ring
    simp only [dotProduct] at h1
    simp only [hR, mul_sub, sum_sub_distrib]
    rw [h1, mul_sum]
    exact sub_eq_zero.2 (sum_congr rfl fun x _ ↦ by ring)
  have hgS : g S = 1 := by simp [hg, ← hw, div_self hw0.ne']
  have hgB : g B = 1 := by simp [hg, ← heq, div_self hw0.ne']
  have hyR : ∑ x, y x * R x ≤ (1 - f B) * -R B := by
    have h1 : ∑ x ∈ (univ.erase S).erase B, y x * R x ≤ ∑ x ∈ (univ.erase S).erase B, g x * R x :=
      sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_right (min_le_left _ _)
        (hys x (ne_of_mem_erase (mem_of_mem_erase hx)) (ne_of_mem_erase hx))
    rw [hsplit, hgS, hgB] at hgR
    rw [hsplit, hyS, hyB]
    linarith
  have hEB : E ≤ H B B := by
    have h1 := hφ.le (Pi.single B 1)
    rwa [single_dotProduct, Pi.single_eq_same, one_mul, mul_one, mulVec_single_one,
      single_dotProduct, one_mul] at h1
  have hRB : -R B ≤ ∑ z ∈ univ.erase B, -H B z * f z := by
    have h1 := hmono (v := f) B fun z ↦ min_le_right _ _
    have h2 := mul_nonneg (sub_nonneg.2 hEB) (hy0 B)
    simp only [hR, hmul, neg_mul, sum_neg_distrib]
    linarith
  -- the trial state is far from the ground state
  set o := φ ⬝ᵥ y with ho
  have h1 : (E' - E) * (y ⬝ᵥ y - o ^ 2) ≤ ∑ x, y x * R x := by
    have h2 := hnext (y + (-o) • φ) (by
      rw [dotProduct_add, dotProduct_smul, hφ.normalized, smul_eq_mul, ← ho]
      ring)
    have h3 : φ ⬝ᵥ H *ᵥ y = E * o := by
      rw [dotProduct_mulVec_symm hH, hφ.eigen, dotProduct_smul, dotProduct_comm y, smul_eq_mul]
    have h4 : φ ⬝ᵥ H *ᵥ φ = E := by
      rw [hφ.eigen, dotProduct_smul, hφ.normalized, smul_eq_mul, mul_one]
    have h5 : ∑ x, y x * R x = y ⬝ᵥ H *ᵥ y - E * (y ⬝ᵥ y) := by
      simp only [hR, mul_sub, sum_sub_distrib, dotProduct, mul_sum]
      exact congrArg _ (sum_congr rfl fun x _ ↦ by ring)
    rw [form_add hH, self_add, hφ.normalized, ← ho, h3, h4] at h2
    rw [h5]
    linarith
  have h2 : (1 - f B) ^ 2 / 2 ≤ y ⬝ᵥ y - o ^ 2 := by
    have h3 : y ⬝ᵥ y - o ^ 2 = ∑ x, (y x - o * φ x) ^ 2 := by
      have h4 := self_add y φ (-o)
      rw [hφ.normalized, ← ho] at h4
      have h5 : (y + -o • φ) ⬝ᵥ (y + -o • φ) = ∑ x, (y x - o * φ x) ^ 2 := by
        rw [dotProduct]
        refine sum_congr rfl fun x _ ↦ ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [← h5, h4]
      ring
    have h4 : 0 ≤ ∑ x ∈ (univ.erase S).erase B, (y x - o * φ x) ^ 2 :=
      sum_nonneg fun x _ ↦ sq_nonneg _
    rw [h3, hsplit, hyS, hyB, ← heq]
    nlinarith [sq_nonneg ((1 - o * w) + (f B - o * w))]
  have hG := sub_nonneg.2 hle
  have hb : 0 < 1 - f B := by linarith
  have h3 : (1 - f B) * ((E' - E) * (1 - f B)) ≤
      (1 - f B) * (2 * ∑ z ∈ univ.erase B, -H B z * f z) := by
    have h4 := mul_le_mul_of_nonneg_left h2 hG
    have h5 := mul_le_mul_of_nonneg_left hRB hb.le
    nlinarith
  exact le_of_mul_le_mul_left h3 hb

end TwoLevel

end LGT
