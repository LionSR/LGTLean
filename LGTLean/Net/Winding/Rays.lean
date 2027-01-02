/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.Multiples
import Mathlib.Algebra.Module.Prod

/-!
# The number of distinct multiples of vectors in the plane

For `u ∈ ℝ²` and `K ∈ ℕ` let `ray u K = {u, 2u, …, Ku}`. For distinct nonzero vectors `u_i ∈ ℝ²`
and natural numbers `K_i`, `i` in a finite set `I`, we prove

`(∑_i K_i²)^{1/2} ≤ 14 |⋃_i ray u_i K_i|`.

If `ray u K` and `ray v M` have a common point, then `r u = s v` for coprime positive integers
`r`, `s`. The common points are multiples of `r u`, so that there are at most `min (K/r, M/s)` of
them. For fixed `u` the vector `v` is determined by `(r, s)`. These are the hypotheses of
`LGT.Winding.sqrt_sum_sq_le_biUnion`.

## Main results

* `LGT.Winding.sqrt_sum_sq_le_rays`: the inequality above.
-/

open Finset
noncomputable section

namespace LGT.Winding

variable {J : Type*} {K M r s : ℕ} {u v : ℝ × ℝ}

private theorem nat_mul_injective (hu : u ≠ 0) : Function.Injective fun k : ℕ ↦ k • u := by
  intro k l he
  have h : (k : ℝ) • u = (l : ℝ) • u := by simpa only [Nat.cast_smul_eq_nsmul] using he
  exact_mod_cast smul_left_injective ℝ hu h

/-- The set `{u, 2u, …, Ku}` of multiples of the vector `u`. -/
def ray (u : ℝ × ℝ) (K : ℕ) : Finset (ℝ × ℝ) :=
  (Icc 1 K).image (fun k ↦ k • u)

private theorem ray_inter_le (hu : u ≠ 0) (hr : 0 < r)
    (hc : Nat.Coprime r s) (he : r • u = s • v) :
    #(ray u K ∩ ray v M) * r ≤ K := by
  have hs : ray u K ∩ ray v M ⊆ (Icc 1 (K / r)).image (fun k ↦ (k * r) • u) := by
    intro x hx
    obtain ⟨hk, hl⟩ := mem_inter.mp hx
    obtain ⟨k, hk, hx⟩ := mem_image.mp hk
    obtain ⟨l, _, hl⟩ := mem_image.mp hl
    have h₁ : k * s = l * r := by
      apply nat_mul_injective hu
      dsimp only
      rw [mul_comm k, mul_smul, hx, ← hl, mul_smul, he, smul_comm]
    have hd : r ∣ k := hc.dvd_of_dvd_mul_right (by rw [h₁]; exact dvd_mul_left _ _)
    have h₂ : 0 < k := (mem_Icc.mp hk).1
    have h₃ : k / r ≤ K / r := (Nat.le_div_iff_mul_le hr).mpr
      (by rw [Nat.div_mul_cancel hd]; exact (mem_Icc.mp hk).2)
    exact mem_image.mpr ⟨k / r, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₂ hd) hr, h₃⟩,
      by rw [Nat.div_mul_cancel hd, hx]⟩
  apply (Nat.le_div_iff_mul_le hr).mp
  exact (card_le_card hs).trans (card_image_le.trans_eq (by simp [Nat.card_Icc]))

private theorem exists_ray_ratio (h : 0 < #(ray u K ∩ ray v M)) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ Nat.Coprime r s ∧ r • u = s • v := by
  obtain ⟨x, hx⟩ := card_pos.mp h
  obtain ⟨hk, hl⟩ := mem_inter.mp hx
  obtain ⟨k, hk, hx⟩ := mem_image.mp hk
  obtain ⟨l, hl, hy⟩ := mem_image.mp hl
  have hk' : 0 < k := (mem_Icc.mp hk).1
  have hl' : 0 < l := (mem_Icc.mp hl).1
  have hg := Nat.gcd_pos_of_pos_left l hk'
  refine ⟨k / k.gcd l, l / k.gcd l, Nat.div_gcd_pos_of_pos_left _ hk',
    Nat.div_gcd_pos_of_pos_right _ hl', Nat.coprime_div_gcd_div_gcd hg, ?_⟩
  apply (nsmul_right_inj hg.ne').mp
  rw [← mul_smul, ← mul_smul, Nat.mul_div_cancel' (Nat.gcd_dvd_left k l),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right k l), hx, hy]

/-- For distinct nonzero vectors `u_i ∈ ℝ²`, `i ∈ I`, the union of the sets
`{u_i, 2u_i, …, K_i u_i}` has at least `(∑_i K_i²)^{1/2} / 14` elements. -/
theorem sqrt_sum_sq_le_rays (I : Finset J) (K : J → ℕ) (u : J → ℝ × ℝ)
    (h : Set.InjOn u I) (hn : ∀ i ∈ I, u i ≠ 0) :
    Real.sqrt (∑ i ∈ I, (K i : ℝ) ^ 2) ≤ 14 * #(I.biUnion fun i ↦ ray (u i) (K i)) := by
  refine sqrt_sum_sq_le_biUnion I K _ ?_ ?_
  · intro i hi
    rw [ray, card_image_of_injOn (nat_mul_injective (hn i hi)).injOn]
    simp [Nat.card_Icc]
  intro i hi
  have ha (j) (hj : 0 < #(ray (u i) (K i) ∩ ray (u j) (K j))) := exists_ray_ratio hj
  choose! r s hr hs hc he using ha
  refine ⟨r, s, ?_, ?_⟩
  · intro j hj l hl hjl
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hjl
    exact h hj.1 hl.1 ((nsmul_right_inj (hs j hj.2).ne').mp (by
      rw [← he j hj.2, h₁, h₂, he l hl.2]))
  intro j hj hq
  refine ⟨hr j hq, hs j hq, ray_inter_le (hn i hi) (hr j hq) (hc j hq) (he j hq), ?_⟩
  rw [inter_comm]
  exact ray_inter_le (hn j hj) (hs j hq) (hc j hq).symm (he j hq).symm

end LGT.Winding
