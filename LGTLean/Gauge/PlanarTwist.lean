/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.PlanarStrip

/-!
# Changing the plaquettes of a rectangle by a constant group element

A planar chart `C` of size `M × N` (`LGT.PlanarChart`, `LGTLean/Gauge/PlanarChart.lean`) gives the
horizontal links `C.h i j` and the vertical links `C.v i j` of an `M × N` rectangle of plaquettes in
a lattice. Let `z` be an element of the group `G` with `z^(mn) = 1`. This file constructs a
configuration that is `1` except on the links inside an `m × n` rectangle and has the holonomy `z`
around each of its `mn` plaquettes; all entries are powers of `z`, so `G` may be any group.

Let `G` be commutative. Then multiplication by this configuration multiplies the plaquettes of the
rectangle by `z` and does not change the others. More generally, any holonomies `D p` with the
product `1` are attained by links inside the rectangle. If `x` and `y` are two configurations and
`z^(mn)` is the product over the rectangle of the plaquettes of `x⁻¹ y`, there is an `r` with
`x r = y` outside the rectangle and the holonomy `z` around each of its plaquettes.

## Main definitions

* `LGT.PlanarChart.faceHom`: the holonomy of a plaquette as a homomorphism.

## Main results

* `LGT.PlanarChart.exists_uniform_twist`, `LGT.PlanarChart.exists_plaquettes`.
* `LGT.PlanarChart.exists_region_shift`, `LGT.PlanarChart.exists_rectangle_shift`,
  `LGT.PlanarChart.exists_strip_shift`.
-/

noncomputable section

open Finset

namespace LGT.PlanarChart

open HeatBath

variable {E G : Type*} {W : (E → G) → ℝ} {w : G → ℝ} {M N i j m n : ℕ}

section Group

variable [Group G] (C : PlanarChart W w M N) [DecidableEq E]

/-- For prescribed values `H` and `V` on the horizontal and vertical links of a rectangle that are
`1` on its boundary, there is a configuration with these values that is `1` on all links outside the
interior. The boundary links need not be different from each other. -/
theorem assign_region (hi : i + m ≤ M) (hj : j + n ≤ N) (H V : ℕ → ℕ → G)
    (hH : ∀ k t, i ≤ k → k < i + m → t = j ∨ t = j + n → H k t = 1)
    (hV : ∀ k t, j ≤ t → t < j + n → k = i ∨ k = i + m → V k t = 1) :
    ∃ y : E → G, AgreeOff (C.region i (i + m) j (j + n)) 1 y ∧
      (∀ k t, i ≤ k → k < i + m → j ≤ t → t ≤ j + n → y (C.h k t) = H k t) ∧
      (∀ k t, i ≤ k → k ≤ i + m → j ≤ t → t < j + n → y (C.v k t) = V k t) := by
  let A := C.region i (i + m) j (j + n)
  have h (e : E) : ∃ g : G, (e ∉ A → g = 1) ∧
      (∀ k t, i ≤ k → k < i + m → j ≤ t → t ≤ j + n → C.h k t = e → g = H k t) ∧
      (∀ k t, i ≤ k → k ≤ i + m → j ≤ t → t < j + n → C.v k t = e → g = V k t) := by
    by_cases he : e ∈ A
    · rcases C.exists_of_mem_region he with ⟨u, v, h, rfl⟩ | ⟨u, v, h, rfl⟩
      · refine ⟨H u v, fun h ↦ (h he).elim, ?_, ?_⟩
        · intro k t _ hk _ ht h'
          obtain ⟨rfl, rfl⟩ := C.h_inj (hk.trans_le hi) (ht.trans hj)
            (by omega) (by omega) (by omega) h'
          rfl
        · intro k t _ hk _ ht h'
          exact (C.v_ne_h (hk.trans hi) (ht.trans_le hj) (by omega)
            (by omega) (by omega) h').elim
      · refine ⟨V u v, fun h ↦ (h he).elim, ?_, ?_⟩
        · intro k t _ hk _ ht h'
          exact (C.h_ne_v (hk.trans_le hi) (ht.trans hj) (by omega)
            (by omega) (by omega) h').elim
        · intro k t _ hk _ ht h'
          obtain ⟨rfl, rfl⟩ := C.v_inj (hk.trans hi) (ht.trans_le hj)
            (by omega) (by omega) (by omega) h'
          rfl
    · refine ⟨1, fun _ ↦ rfl, ?_, ?_⟩
      · intro k t hk₀ hk ht₀ ht h'
        unfold A at he
        rw [← h', C.h_mem_region hi hj (hk.trans_le hi) (ht.trans hj)] at he
        exact (hH k t hk₀ hk (by omega)).symm
      · intro k t hk₀ hk ht₀ ht h'
        unfold A at he
        rw [← h', C.v_mem_region hi hj (hk.trans hi) (ht.trans_le hj)] at he
        exact (hV k t ht₀ ht (by omega)).symm
  choose y hy using h
  exact ⟨y, fun e he ↦ ((hy e).1 he).symm, fun k t h₁ h₂ h₃ h₄ ↦
    (hy _).2.1 k t h₁ h₂ h₃ h₄ rfl, fun k t h₁ h₂ h₃ h₄ ↦
    (hy _).2.2 k t h₁ h₂ h₃ h₄ rfl⟩

/-- If `z^(mn) = 1`, some configuration is `1` except on the links inside the `m × n` rectangle and
has the holonomy `z` around each of its plaquettes. -/
theorem exists_uniform_twist (hi : i + m ≤ M) (hj : j + n ≤ N) {z : G}
    (hz : z ^ (m * n) = 1) :
    ∃ y : E → G, AgreeOff (C.region i (i + m) j (j + n)) 1 y ∧
      ∀ p ∈ Ico i (i + m) ×ˢ Ico j (j + n), planarHolonomy C.h C.v y p.1 p.2 = z := by
  let H (_ t : ℕ) := if t < j + n then z ^ (t - j) else 1
  let V (k t : ℕ) := if t + 1 = j + n then (z ^ n) ^ (i + m - k) else 1
  have hH (k t) (_ : i ≤ k) (_ : k < i + m) (h : t = j ∨ t = j + n) : H k t = 1 := by
    rcases h with rfl | rfl <;> simp [H]
  have hV (k t) (_ : j ≤ t) (_ : t < j + n) (h : k = i ∨ k = i + m) : V k t = 1 := by
    rcases h with rfl | rfl <;> simp [V, ← pow_mul, mul_comm n m, hz]
  obtain ⟨y, hy, h₁, h₂⟩ := C.assign_region hi hj H V hH hV
  refine ⟨y, hy, ?_⟩
  rintro ⟨k, t⟩ hp
  simp only [mem_product, mem_Ico] at hp
  obtain ⟨⟨hk₀, hk⟩, ht₀, ht⟩ := hp
  change planarHolonomy C.h C.v y k t = z
  rw [planarHolonomy, h₁ k t hk₀ hk ht₀ ht.le, h₂ k t hk₀ hk.le ht₀ ht,
    h₁ k (t + 1) hk₀ hk (by omega) ht, h₂ (k + 1) t (by omega) hk ht₀ ht]
  rcases Nat.eq_or_lt_of_le ht with h | h
  · change t + 1 = j + n at h
    have hpow : (z ^ n) ^ (i + m - k) = z ^ n * (z ^ n) ^ (i + m - (k + 1)) := by
      rw [show i + m - k = i + m - (k + 1) + 1 by omega, pow_succ']
    simp only [H, V, ht, h, lt_self_iff_false, ↓reduceIte, hpow, mul_one]
    rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one,
      show n = t - j + 1 by omega, pow_succ, inv_mul_cancel_left]
  · simp [H, V, h.ne, h, ht, show t + 1 - j = t - j + 1 by omega, pow_succ]

end Group

section Commutative

variable [CommGroup G] (C : PlanarChart W w M N)

/-- For a commutative group, the holonomy around the plaquette `p` of the chart as a homomorphism
from the configurations to the group. -/
def faceHom (p : ℕ × ℕ) : (E → G) →* G where
  toFun x := planarHolonomy C.h C.v x p.1 p.2
  map_one' := by simp [planarHolonomy]
  map_mul' x y := by
    simp only [planarHolonomy, Pi.mul_apply, mul_inv]
    ac_rfl

theorem continuous_faceHom [TopologicalSpace G] [IsTopologicalGroup G] (p : ℕ × ℕ) :
    Continuous (C.faceHom p) := by
  change Continuous fun x ↦ planarHolonomy C.h C.v x p.1 p.2
  unfold planarHolonomy
  fun_prop

/-- For `N ≥ 2` the holonomy around a plaquette of the chart takes every value. -/
theorem surjective_faceHom (hN : 2 ≤ N) (p : ℕ × ℕ) (hp : p ∈ range M ×ˢ range N) :
    Function.Surjective (C.faceHom p) := by
  classical
  obtain ⟨i, j⟩ := p
  simp only [mem_product, mem_range] at hp
  obtain ⟨hi, hj⟩ := hp
  intro z
  change ∃ y, planarHolonomy C.h C.v y i j = z
  rcases Nat.eq_zero_or_pos j with rfl | hj₀
  · have h₁ : C.h i 0 ≠ C.h i 1 := fun he ↦
      Nat.zero_ne_one (C.h_inj hi hj.le hi (by omega) hN he).2
    refine ⟨Function.update 1 (C.h i 1) z, ?_⟩
    simp [planarHolonomy, h₁, C.v_ne_h hi.le hj hi (by omega) hN,
      C.v_ne_h hi hj hi (by omega) hN]
  · have h₁ : C.h i (j + 1) ≠ C.h i j := fun he ↦
      Nat.succ_ne_self _ (C.h_inj hi hj hi hj₀ hj he).2
    refine ⟨Function.update 1 (C.h i j) z⁻¹, ?_⟩
    simp [planarHolonomy, h₁, C.v_ne_h hi.le hj hi hj₀ hj, C.v_ne_h hi hj hi hj₀ hj]

variable [DecidableEq E]

/-- For a commutative group and elements `D p` with the product `1` over an `m × n` rectangle, some
configuration is `1` except on the links inside the rectangle and has the holonomy `D p` around each
plaquette `p` of it. -/
theorem exists_plaquettes (hi : i + m ≤ M) (hj : j + n ≤ N) (D : ℕ × ℕ → G)
    (hD : ∏ p ∈ Ico i (i + m) ×ˢ Ico j (j + n), D p = 1) :
    ∃ y : E → G, AgreeOff (C.region i (i + m) j (j + n)) 1 y ∧
      ∀ p ∈ Ico i (i + m) ×ˢ Ico j (j + n), C.faceHom p y = D p := by
  let F (k t : ℕ) := ∏ s ∈ Ico j t, D (k, s)
  let H (k t : ℕ) := if t < j + n then F k t else 1
  let R (k : ℕ) := ∏ s ∈ Ico k (i + m), F s (j + n)
  let V (k t : ℕ) := if t + 1 = j + n then R k else 1
  have hH (k t : ℕ) (_ : i ≤ k) (_ : k < i + m) (h : t = j ∨ t = j + n) : H k t = 1 := by
    rcases h with rfl | rfl <;> simp [H, F]
  have hV (k t : ℕ) (_ : j ≤ t) (_ : t < j + n) (h : k = i ∨ k = i + m) : V k t = 1 := by
    have hr : R i = 1 := by rw [prod_product] at hD; exact hD
    rcases h with rfl | rfl
    · simp [V, hr]
    simp [V, R]
  obtain ⟨y, hy, h₁, h₂⟩ := C.assign_region hi hj H V hH hV
  refine ⟨y, hy, ?_⟩
  rintro ⟨k, t⟩ hp
  simp only [mem_product, mem_Ico] at hp
  obtain ⟨⟨hk₀, hk⟩, ht₀, ht⟩ := hp
  change planarHolonomy C.h C.v y k t = _
  rw [planarHolonomy, h₁ k t hk₀ hk ht₀ ht.le, h₂ k t hk₀ hk.le ht₀ ht,
    h₁ k (t + 1) hk₀ hk (by omega) ht, h₂ (k + 1) t (by omega) hk ht₀ ht]
  have hs : F k (t + 1) = F k t * D (k, t) := prod_Ico_succ_top ht₀ _
  rcases Nat.eq_or_lt_of_le ht with h | h
  · change t + 1 = j + n at h
    have hr : R k = F k (j + n) * R (k + 1) := prod_eq_prod_Ico_succ_bot hk _
    rw [h] at hs
    simp only [H, V, ht, h, lt_self_iff_false, ↓reduceIte, hr, hs, mul_one]
    rw [← mul_assoc, mul_inv_cancel_right, inv_mul_cancel_left]
  · simp [H, V, ht, h, h.ne, hs]

/-- Let `x`, `y` be configurations in a commutative group, and let `z^(mn)` be the product of the
holonomies of `x⁻¹ y` over the plaquettes of an `m × n` rectangle. Then there is an `r` such that
`x r` and `y` agree except on the links inside the rectangle, and the holonomy of `r` around each
plaquette of the rectangle is `z`. -/
theorem exists_region_shift (hi : i + m ≤ M) (hj : j + n ≤ N) (x y : E → G) {z : G}
    (hz : z ^ (m * n) = ∏ p ∈ Ico i (i + m) ×ˢ Ico j (j + n), C.faceHom p (x⁻¹ * y)) :
    ∃ r : E → G, AgreeOff (C.region i (i + m) j (j + n)) y (x * r) ∧
      ∀ p ∈ Ico i (i + m) ×ˢ Ico j (j + n), C.faceHom p r = z := by
  let D (p : ℕ × ℕ) := (C.faceHom p (x⁻¹ * y))⁻¹ * z
  have hD : ∏ p ∈ Ico i (i + m) ×ˢ Ico j (j + n), D p = 1 := by
    unfold D
    rw [prod_mul_distrib, prod_inv_distrib, prod_const, card_product, Nat.card_Ico, Nat.card_Ico,
      Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, hz, inv_mul_cancel]
  obtain ⟨u, hu, hs⟩ := C.exists_plaquettes hi hj D hD
  refine ⟨x⁻¹ * y * u, fun e he ↦ ?_, fun p hp ↦ ?_⟩
  · rw [← mul_assoc, mul_inv_cancel_left, Pi.mul_apply, ← hu e he, Pi.one_apply, mul_one]
  rw [map_mul, hs p hp]
  exact (mul_inv_cancel_left ..)

/-- If `z^(mn) = 1` in a commutative group, some configuration, equal to `1` except on the links
inside the rectangle, has the holonomy `z` around each plaquette of the rectangle and `1` around the
other plaquettes of the chart. -/
theorem exists_rectangle_shift (hi : i + m ≤ M) (hj : j + n ≤ N) {z : G}
    (hz : z ^ (m * n) = 1) :
    ∃ y : E → G, AgreeOff (C.region i (i + m) j (j + n)) 1 y ∧
      ∀ p ∈ range M ×ˢ range N,
        C.faceHom p y = if p ∈ Ico i (i + m) ×ˢ Ico j (j + n) then z else 1 := by
  obtain ⟨y, hy, h⟩ := C.exists_uniform_twist hi hj hz
  refine ⟨y, hy, fun p hp ↦ ?_⟩
  split
  · exact h p ‹_›
  · rename_i hn
    simp only [mem_product, mem_range, mem_Ico] at hp hn
    rw [← map_one (C.faceHom p)]
    exact C.planarHolonomy_congr hi hj hp.1 hp.2 (by omega) hy.symm

/-- The case of a column of `n` plaquettes: if `z^n` is the holonomy of `x⁻¹ y` around the column,
there is an `r` such that `x r` and `y` agree except on the links inside the column, and the
holonomy of `r` around each plaquette of the column is `z`. -/
theorem exists_strip_shift (hi : i < M) (hj : j + n ≤ N) (x y : E → G) {z : G}
    (hz : z ^ n = C.stripHol (x⁻¹ * y) i j n) :
    ∃ r : E → G, AgreeOff (C.strip i j n) y (x * r) ∧
      ∀ p ∈ ({i} : Finset ℕ) ×ˢ Ico j (j + n), C.faceHom p r = z := by
  classical
  obtain ⟨r, hr, hs⟩ := C.fill_strip hi hj (x⁻¹ * y) (List.replicate n z)
    List.length_replicate ((List.prod_replicate ..).trans hz)
  refine ⟨r, fun e he ↦ ?_, ?_⟩
  · rw [Pi.mul_apply, ← hr e he, Pi.mul_apply, Pi.inv_apply, mul_inv_cancel_left]
  let f : G → ℝ := fun t ↦ if t = z then 0 else 1
  have hf (g a : G) : f (a * g * a⁻¹) = f g := by rw [mul_comm a, mul_inv_cancel_right]
  have he := hs f hf
  rw [List.map_replicate, List.sum_replicate, show f z = 0 by simp [f], smul_zero] at he
  have hf₀ (g) : 0 ≤ f g := by unfold f; split <;> norm_num
  rintro ⟨u, t⟩ hp
  obtain ⟨rfl, ht⟩ : u = i ∧ t ∈ Ico j (j + n) := by
    simpa only [mem_product, mem_singleton] using hp
  have h := (sum_eq_zero_iff_of_nonneg (fun _ _ ↦ hf₀ _)).mp he t ht
  simpa [f, faceHom] using h

end Commutative

end LGT.PlanarChart
