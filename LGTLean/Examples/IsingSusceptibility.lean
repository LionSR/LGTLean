/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingFieldTrace

/-!
# The susceptibility if the finite criterion fails

If the finite criterion for the decay of the correlations (`LGT.GroupElement.HasFiniteCriterion`)
fails at `(a, β)`, the sum of the correlations of one spin on `(ℤ/L)² × ℤ/N`, `N = T (m + 1)`, with
all others is at least `(m + 1) K/(8 a + 4)`, `K` the integral part of `L/2`, `T ≥ 2 K`, for small
time steps `1/(m + 1)` (`LGT.Ising.exists_le_susceptibility`).

*Proof.* The sum over the links that leave a box, `φ(S)`, is at least `1/2` for all boxes around one
point. The sum over boxes with `K` different sides in space and `K (m + 1)` sides in time counts
every link a bounded number of times. This is the argument for the divergence of the susceptibility
at the critical point of H. Duminil-Copin and V. Tassion, as described in the module
`LGTLean/Net/IsingSimonLieb.lean` for the classical model.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Filter

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

open GroupElement

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → ℕ} [∀ i, NeZero (M i)]

/-- The box around the point with the coordinates `c_i` with the sides `2 r_i + 1`. -/
def centredBox (M : ι → ℕ) [∀ i, NeZero (M i)] (c r : ι → ℕ) : Finset (Box M) :=
  univ.filter fun v ↦ ∀ i, (v i).val ≤ c i + r i ∧ c i ≤ (v i).val + r i

theorem centredBox_step {c r : ι → ℕ} (hr : ∀ i, r i < c i) (hM : ∀ i, 2 * c i ≤ M i) {v : Box M}
    (hv : v ∈ centredBox M c r) (i : ι) :
    (v + Pi.single i 1 ∉ centredBox M c r → (v i).val = c i + r i) ∧
      (v - Pi.single i 1 ∉ centredBox M c r → (v i).val + r i = c i) := by
  have h1 := (mem_filter.1 hv).2
  have hi := h1 i
  have h2 := hr i
  have h3 := hM i
  constructor
  · intro h
    by_contra hne
    refine h (mem_filter.2 ⟨mem_univ _, fun j ↦ ?_⟩)
    rw [Pi.add_apply]
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same, val_add_one (by omega)]
      omega
    · rw [Pi.single_eq_of_ne hj, add_zero]
      exact h1 j
  · intro h
    by_contra hne
    refine h (mem_filter.2 ⟨mem_univ _, fun j ↦ ?_⟩)
    rw [Pi.sub_apply]
    by_cases hj : j = i
    · subst hj
      have h4 : (v j - 1).val + 1 = (v j).val := by
        have h5 : v j - 1 = (((v j).val - 1 : ℕ) : ZMod (M j)) := by
          rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one]
        rw [h5, ZMod.val_natCast_of_lt (by omega)]
        omega
      rw [Pi.single_eq_same]
      omega
    · rw [Pi.single_eq_of_ne hj, sub_zero]
      exact h1 j

/-- The exit weight of a box in terms of the correlations on the torus. -/
theorem exitWeight_centredBox_le {t : ι → ℝ} (ht0 : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i < 1)
    {c r : ι → ℕ} (hr : ∀ i, r i < c i) (hM : ∀ i, 2 * c i ≤ M i) (x₀ : Box M) :
    exitWeight M t (centredBox M c r) x₀ ≤ ∑ v, ∑ i,
      ((if (v i).val = c i + r i then 1 else 0) + if (v i).val + r i = c i then 1 else 0) * t i *
        mean (bsrc M) (bdst M) (dirCoupling M t) fun σ ↦ spin {x₀} σ * spin {v} σ := by
  classical
  set S := centredBox M c r with hS
  set G : Box M → ℝ := fun v ↦ mean (bsrc M) (bdst M) (dirCoupling M t)
    fun σ ↦ spin {x₀} σ * spin {v} σ with hG
  have hG0 : ∀ v, 0 ≤ G v := fun v ↦ mean_nonneg (fun e ↦ ht0 e.2) (fun e ↦ (ht1 e.2).le)
    ((isPositive_spin _).mul (isPositive_spin _))
  have h1 : exitWeight M t S x₀ ≤ ∑ e ∈ leaving (bsrc M) (bdst M) S,
      (fun v i ↦ t i * G v) (inEnd (bsrc M) (bdst M) S e) e.2 := by
    refine sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left ?_ (ht0 e.2)
    refine mean_mono (fun e ↦ ?_) (fun e ↦ ?_) (fun e ↦ ht1 e.2)
      ((isPositive_spin _).mul (isPositive_spin _)) <;> unfold Ising.inner <;> split_ifs
    exacts [ht0 e.2, le_rfl, le_rfl, ht0 e.2]
  rw [sum_leaving_box S fun v i ↦ t i * G v] at h1
  have hterm : ∀ v i, 0 ≤ t i * G v := fun v i ↦ mul_nonneg (ht0 i) (hG0 v)
  refine h1.trans ?_
  refine (sum_le_sum fun v hv ↦ sum_le_sum fun i _ ↦ ?_).trans
    (sum_le_univ_sum_of_nonneg fun v ↦ sum_nonneg fun i _ ↦ ?_)
  · obtain ⟨h2, h3⟩ := centredBox_step hr hM hv i
    rw [mul_assoc, add_mul]
    refine add_le_add ?_ ?_
    · by_cases h : v + Pi.single i 1 ∈ S
      · rw [ite_eq_left h]
        exact mul_nonneg (by split_ifs <;> norm_num) (hterm v i)
      · rw [ite_eq_right h, ite_eq_left (h2 h), one_mul]
    · by_cases h : v - Pi.single i 1 ∈ S
      · rw [ite_eq_left h]
        exact mul_nonneg (by split_ifs <;> norm_num) (hterm v i)
      · rw [ite_eq_right h, ite_eq_left (h3 h), one_mul]
  · rw [mul_assoc]
    refine mul_nonneg ?_ (hterm v i)
    split_ifs <;> norm_num

/-- **All boxes together.** If the exit weights of the boxes with sides `k < K` in space and `j < J`
in time are at least `1/2`, the correlations of the centre sum up to a large number. -/
theorem le_susceptibility_of_exitWeight {l N K J : ℕ} [NeZero l] [NeZero N] (hK : 2 * K ≤ l)
    (hJ : 2 * J ≤ N) {w y : ℝ} (hw : 0 ≤ w) (hw1 : w < 1) (hy : 0 ≤ y) (x₀ : Box (sides l N))
    (h : ∀ k < K, ∀ j < J, 1 / 2 ≤ exitWeight (sides l N) (spaceTime (Real.tanh y) w)
      (centredBox (sides l N) (sides K J) (sides k j)) x₀) :
    K * J / 2 ≤ (4 * J * Real.tanh y + 2 * K) * susceptibility l N w y x₀ := by
  classical
  set t := spaceTime (Real.tanh y) w with ht
  set G : Box (sides l N) → ℝ := fun v ↦ mean (bsrc _) (bdst _) (dirCoupling (sides l N) t)
    fun σ ↦ spin {x₀} σ * spin {v} σ with hG
  have ht0 : ∀ i, 0 ≤ t i := fun i ↦ (spaceTime_mem hw hw1 hy i).1
  have ht1 : ∀ i, t i < 1 := fun i ↦ (spaceTime_mem hw hw1 hy i).2
  have hG0 : ∀ v, 0 ≤ G v := fun v ↦ mean_nonneg (fun e ↦ ht0 e.2) (fun e ↦ (ht1 e.2).le)
    ((isPositive_spin _).mul (isPositive_spin _))
  -- the number of boxes for one coordinate
  have hone : ∀ (n c R : ℕ), ∑ k ∈ range R, (((if n = c + k then 1 else 0) : ℝ) +
      if n + k = c then 1 else 0) ≤ 2 := fun n c R ↦ by
    rw [sum_add_distrib]
    have h1 : ∑ k ∈ range R, (if n = c + k then (1 : ℝ) else 0) ≤ 1 := by
      have h2 : ∀ k, (if n = c + k then (1 : ℝ) else 0) ≤ if n - c = k then 1 else 0 := fun k ↦ by
        split_ifs <;> first | omega | norm_num
      refine (sum_le_sum fun k _ ↦ h2 k).trans ?_
      rw [sum_ite_eq]
      split_ifs <;> norm_num
    have h3 : ∑ k ∈ range R, (if n + k = c then (1 : ℝ) else 0) ≤ 1 := by
      have h2 : ∀ k, (if n + k = c then (1 : ℝ) else 0) ≤ if c - n = k then 1 else 0 := fun k ↦ by
        split_ifs <;> first | omega | norm_num
      refine (sum_le_sum fun k _ ↦ h2 k).trans ?_
      rw [sum_ite_eq]
      split_ifs <;> norm_num
    linarith
  have h1 : (K * J : ℝ) / 2 = ∑ _k ∈ range K, ∑ _j ∈ range J, (1 / 2 : ℝ) := by
    rw [sum_const, sum_const, card_range, card_range, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [h1]
  refine (sum_le_sum fun k hk ↦ sum_le_sum fun j hj ↦ (h k (mem_range.1 hk) j
    (mem_range.1 hj)).trans
      (exitWeight_centredBox_le ht0 ht1 (fun i ↦ ?_) (fun i ↦ ?_) x₀)).trans ?_
  · rcases i with - | i
    exacts [mem_range.1 hj, mem_range.1 hk]
  · rcases i with - | i
    exacts [hJ, hK]
  -- exchange the sums
  have h2 : ∀ k j, ∑ v : Box (sides l N), ∑ i : Option (Fin 2),
      ((if (v i).val = sides K J i + sides k j i then 1 else 0) +
        if (v i).val + sides k j i = sides K J i then 1 else 0) * t i * G v =
      ∑ v : Box (sides l N), G v * ((((if (v none).val = J + j then 1 else 0) +
        if (v none).val + j = J then 1 else 0) * w) + ∑ μ : Fin 2,
          (((if (v (some μ)).val = K + k then 1 else 0) +
            if (v (some μ)).val + k = K then 1 else 0) * Real.tanh y)) := fun k j ↦ by
    refine sum_congr rfl fun v _ ↦ ?_
    rw [Fintype.sum_option, mul_add, mul_sum]
    refine congrArg₂ _ (mul_comm _ _) (sum_congr rfl fun μ _ ↦ mul_comm _ _)
  have h3 : ∑ k ∈ range K, ∑ j ∈ range J, ∑ v : Box (sides l N), ∑ i : Option (Fin 2),
      ((if (v i).val = sides K J i + sides k j i then 1 else 0) +
        if (v i).val + sides k j i = sides K J i then 1 else 0) * t i * G v =
      ∑ v : Box (sides l N), G v * (K * ((∑ j ∈ range J, ((if (v none).val = J + j then 1 else 0) +
        if (v none).val + j = J then 1 else 0)) * w) + J * ∑ μ : Fin 2,
          ((∑ k ∈ range K, ((if (v (some μ)).val = K + k then 1 else 0) +
            if (v (some μ)).val + k = K then 1 else 0)) * Real.tanh y)) := by
    simp only [h2]
    rw [sum_congr rfl fun k _ ↦ sum_comm, sum_comm]
    refine sum_congr rfl fun v _ ↦ ?_
    have h4 : ∀ (A : ℕ → ℝ) (B : Fin 2 → ℕ → ℝ) (g y : ℝ), ∑ k ∈ range K, ∑ j ∈ range J,
        g * (A j * w + ∑ μ, B μ k * y) =
          g * (K * ((∑ j ∈ range J, A j) * w) + J * ∑ μ, (∑ k ∈ range K, B μ k) * y) :=
      fun A B g y ↦ by
        simp only [Fin.sum_univ_two, ← mul_sum, sum_add_distrib, ← sum_mul, sum_const, card_range,
          nsmul_eq_mul]
        ring
    exact h4 (fun j ↦ (if (v none).val = J + j then 1 else 0) +
      if (v none).val + j = J then 1 else 0)
        (fun μ k ↦ (if (v (some μ)).val = K + k then 1 else 0) +
          if (v (some μ)).val + k = K then 1 else 0) (G v) (Real.tanh y)
  refine (le_of_eq h3).trans ?_
  rw [susceptibility, mul_sum]
  refine sum_le_sum fun v _ ↦ ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (hG0 v)
  have hty : 0 ≤ Real.tanh y := tanh_nonneg hy
  have h4 := mul_le_mul_of_nonneg_right (hone (v none).val J J) hw
  have h5 := fun μ : Fin 2 ↦ mul_le_mul_of_nonneg_right (hone (v (some μ)).val K K) hty
  have h6 := mul_le_mul_of_nonneg_left (add_le_add (h5 0) (h5 1)) (Nat.cast_nonneg (α := ℝ) J)
  have h7 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) K)
  have h8 : (K : ℝ) * (2 * w) ≤ 2 * K := by nlinarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  rw [Fin.sum_univ_two]
  linarith

/-- **The susceptibility is large if the criterion fails.** -/
theorem exists_le_susceptibility {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0)
    (h : ¬ HasFiniteCriterion a β) (l T : ℕ) [NeZero l] [NeZero T] (hT : 2 * (l / 2) ≤ T) :
    ∀ᶠ m : ℕ in atTop, ∃ u, (m + 1) * ((l / 2 : ℕ) / (8 * a + 4)) ≤
      susceptibility l (T * (m + 1)) (stepTime (-(2 * β)) m) (a / (m + 1)) u := by
  have hb : 0 < -(2 * β) := by linarith
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne l)
  obtain ⟨R, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne T)
  set K := (M + 1) / 2 with hK
  have h1 : ∀ᶠ m : ℕ in atTop, ¬ ∃ S : Finset (Box (sides (M + 1) ((R + 1) * (m + 1)))),
      Disjoint S (walls _) ∧ ∃ x₀ ∈ S, exitWeight _ (stepPlane a β m) S x₀ ≤ 1 / 2 :=
    not_frequently.1 fun h2 ↦ h ⟨M, R, h2⟩
  refine h1.mono fun m hm ↦ ?_
  have hm0 : (0 : ℝ) < m + 1 := by positivity
  have hy : 0 ≤ a / ((m : ℝ) + 1) := by positivity
  set J := K * (m + 1) with hJ
  set N := (R + 1) * (m + 1) with hN
  have hJN : 2 * J ≤ N := by
    rw [hJ, hN, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hT
  have hKM : 2 * K ≤ M + 1 := Nat.mul_div_le _ _
  set x₀ : Box (sides (M + 1) N) := fun i ↦ ((sides K J i : ℕ) : ZMod (sides (M + 1) N i)) with hx₀
  refine ⟨x₀, ?_⟩
  have hsus : 0 ≤ susceptibility (M + 1) N (stepTime (-(2 * β)) m) (a / (m + 1)) x₀ :=
    sum_nonneg fun v _ ↦ mean_nonneg
      (fun e ↦ (spaceTime_mem (stepTime_pos _ m).le (stepTime_lt_one hb m) hy e.2).1)
      (fun e ↦ (spaceTime_mem (stepTime_pos _ m).le (stepTime_lt_one hb m) hy e.2).2.le)
      ((isPositive_spin _).mul (isPositive_spin _))
  have h2 := le_susceptibility_of_exitWeight hKM hJN (stepTime_pos (-(2 * β)) m).le
    (stepTime_lt_one hb m) hy x₀ fun k hk j hj ↦ by
      by_contra! h3
      have hr : ∀ i, sides k j i < sides K J i := fun i ↦ by
        rcases i with - | i
        exacts [hj, hk]
      have h2M : ∀ i, 2 * sides K J i ≤ sides (M + 1) N i := fun i ↦ by
        rcases i with - | i
        exacts [hJN, hKM]
      refine hm ⟨centredBox _ (sides K J) (sides k j), disjoint_left.2 fun v hv hv' ↦ ?_, x₀,
        mem_filter.2 ⟨mem_univ _, fun i ↦ ?_⟩, by rw [stepPlane_eq]; exact h3.le⟩
      · obtain ⟨i, hi⟩ := (mem_filter.1 hv').2
        have h4 := ((mem_filter.1 hv).2 i).2
        have h5 := hr i
        rw [hi, ZMod.val_zero] at h4
        omega
      · have h4 : (x₀ i).val = sides K J i :=
          ZMod.val_natCast_of_lt (by have := hr i; have := h2M i; omega)
        rw [h4]
        omega
  set χ := susceptibility (M + 1) N (stepTime (-(2 * β)) m) (a / (m + 1)) x₀ with hχ
  have htanh : Real.tanh (a / (m + 1)) ≤ a / (m + 1) := tanh_le_self hy
  rcases Nat.eq_zero_or_pos K with hK0 | hK0
  · rw [hK0, Nat.cast_zero, zero_div, mul_zero]
    exact hsus
  have hK0' : (0 : ℝ) < K := Nat.cast_pos.2 hK0
  have hJr : (J : ℝ) = K * (m + 1) := by rw [hJ]; push_cast; ring
  have h3 : (4 * J * Real.tanh (a / (m + 1)) + 2 * K) ≤ K * (4 * a + 2) := by
    have h4 : 4 * (J : ℝ) * Real.tanh (a / (m + 1)) ≤ 4 * J * (a / (m + 1)) :=
      mul_le_mul_of_nonneg_left htanh (by positivity)
    have h5 : 4 * (J : ℝ) * (a / (m + 1)) = 4 * K * a := by rw [hJr]; field_simp
    linarith
  have h4 := h2.trans (mul_le_mul_of_nonneg_right h3 hsus)
  rw [hJr] at h4
  have h5 : (m + 1) * ((K : ℝ) / (8 * a + 4)) = (m + 1) * K / (8 * a + 4) := by ring
  rw [h5, div_le_iff₀ (by positivity)]
  have h6 : (K : ℝ) * ((m + 1) * K) ≤ K * (χ * (8 * a + 4)) := by linarith
  exact le_of_mul_le_mul_left h6 hK0'

end LGT.Ising

end
