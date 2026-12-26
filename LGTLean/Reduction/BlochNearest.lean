/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochMatrix

/-!
# Hopping between nearest neighbours, and the energies of plane waves

* `LGT.blochMatrix_nearest`: if the hopping matrix `t` has the value `m` on the diagonal, `h`
  between nearest neighbours of the torus and zero otherwise, then its matrix at the momentum `k` is
  `m + 2 h ∑_μ cos k_μ`.
* `LGT.norm_blochMatrix_sub_nearest_le`: the same with an error, if `t` is such a matrix up to an
  error that decays exponentially.
* `LGT.abs_blochMatrix_sub_zero_le`: if in addition the matrix is real, then the energy at a real
  momentum `k` differs from that at `k = 0` by `-2 h ∑_μ (1 - cos k_μ)`, up to an error that is
  proportional to `∑_μ (1 - cos k_μ)`. So for `h < 0` and a small error the minimum lies exactly at
  `k = 0`.
* `LGT.exists_eq_of_mem_span`: an eigenvector in the span of finitely many eigenvectors has one of
  their eigenvalues.
* `LGT.exists_addChar_sum`: a character of the torus with the same momentum in all directions.
-/

open Finset ManyBody
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

variable {L D : ℕ} {Q : Type*}

theorem momentumPairing_single [NeZero L] (hL : 3 ≤ L) (k : Fin D → ℂ) (μ : Fin D) :
    momentumPairing k (Pi.single μ 1 : Fin D → ZMod L) = k μ := by
  have h1 : (1 : ZMod L).valMinAbs = 1 := by
    have h := ZMod.valMinAbs_natCast_of_le_half (n := L) (a := 1) (by omega)
    simpa using h
  rw [momentumPairing, Finset.sum_eq_single μ]
  · rw [Pi.single_eq_same, h1, Int.cast_one, mul_one]
  · intro ν _ hν
    rw [Pi.single_eq_of_ne hν, ZMod.valMinAbs_zero, Int.cast_zero, mul_zero]
  · simp

theorem momentumPairing_neg_single [NeZero L] (hL : 3 ≤ L) (k : Fin D → ℂ) (μ : Fin D) :
    momentumPairing k (-Pi.single μ 1 : Fin D → ZMod L) = -k μ := by
  have h1 : (1 : ZMod L).valMinAbs = 1 := by
    have h := ZMod.valMinAbs_natCast_of_le_half (n := L) (a := 1) (by omega)
    simpa using h
  have h0 : 2 * (1 : ZMod L).val ≠ L := by
    have : Fact (1 < L) := ⟨by omega⟩
    rw [ZMod.val_one]
    omega
  have h2 : (-1 : ZMod L).valMinAbs = -1 := by
    rw [ZMod.valMinAbs_neg_of_ne_half h0, h1]
  rw [momentumPairing, Finset.sum_eq_single μ]
  · rw [Pi.neg_apply, Pi.single_eq_same, h2]
    push_cast
    ring
  · intro ν _ hν
    rw [Pi.neg_apply, Pi.single_eq_of_ne hν, neg_zero, ZMod.valMinAbs_zero, Int.cast_zero, mul_zero]
  · simp

/-- The two phases of the neighbours in one direction add up to `2 cos k_μ`. -/
theorem blochPhase_single_add [NeZero L] (hL : 3 ≤ L) (k : Fin D → ℂ) (μ : Fin D) :
    blochPhase k (Pi.single μ 1 : Fin D → ZMod L) +
      blochPhase k (-Pi.single μ 1 : Fin D → ZMod L) =
      2 * Complex.cos (k μ) := by
  rw [blochPhase, blochPhase, neg_neg, momentumPairing_single hL, momentumPairing_neg_single hL,
    Complex.cos, mul_neg, neg_neg, mul_comm Complex.I, neg_mul]
  ring

/-- The displacements of the nearest neighbours are different. -/
private theorem neighbours_ne [NeZero L] (hL : 3 ≤ L) (μ ν : Fin D) :
    (Pi.single μ 1 : Fin D → ZMod L) ≠ -Pi.single ν 1 ∧
      ((Pi.single μ 1 : Fin D → ZMod L) = Pi.single ν 1 → μ = ν) ∧
      (Pi.single μ 1 : Fin D → ZMod L) ≠ 0 := by
  have : Fact (1 < L) := ⟨by omega⟩
  have h2 : (1 : ZMod L) + 1 ≠ 0 := fun h ↦ by
    have h1 : ((2 : ℕ) : ZMod L) = 0 := by push_cast; rw [← h]; norm_num
    have h3 := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 L).1 h1)
    omega
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := congrFun h μ
    rw [Pi.single_eq_same, Pi.neg_apply] at h1
    by_cases hμ : μ = ν
    · rw [hμ, Pi.single_eq_same] at h1
      exact h2 (by nth_rewrite 1 [h1]; exact neg_add_cancel _)
    · rw [Pi.single_eq_of_ne hμ, neg_zero] at h1
      exact one_ne_zero h1
  · by_contra hμ
    have h1 := congrFun h μ
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hμ] at h1
    exact one_ne_zero h1
  · have h1 := congrFun h μ
    rw [Pi.single_eq_same, Pi.zero_apply] at h1
    exact one_ne_zero h1

open Classical in
/-- **Hopping between nearest neighbours**: `m + 2 h ∑_μ cos k_μ`. -/
theorem blochMatrix_nearest [NeZero L] (hL : 3 ≤ L)
    {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {m h : ℂ} {q : Q}
    (ht : ∀ z, t (z, q) (0, q) = if z = 0 then m else
      if ∃ μ : Fin D, z = Pi.single μ 1 ∨ z = -Pi.single μ 1 then h else 0) (k : Fin D → ℂ) :
    blochMatrix t k q q = m + 2 * h * ∑ μ, Complex.cos (k μ) := by
  have h1 : ∀ z, t (z, q) (0, q) = (if z = 0 then m else 0) +
      ∑ μ : Fin D, ((if z = Pi.single μ 1 then h else 0) +
        if z = -Pi.single μ 1 then h else 0) := fun z ↦ by
    rw [ht]
    by_cases h0 : z = 0
    · rw [ite_eq_left h0, ite_eq_left h0, Finset.sum_eq_zero, add_zero]
      intro μ _
      have h2 := (neighbours_ne hL μ μ).2.2
      rw [ite_eq_right fun h ↦ h2 (h.symm.trans h0), ite_eq_right fun h ↦ h2 (by
        rw [h0] at h; exact neg_eq_zero.1 h.symm), add_zero]
    rw [ite_eq_right h0, ite_eq_right h0, zero_add]
    split_ifs with h2
    · obtain ⟨μ, rfl | rfl⟩ := h2
      · rw [Finset.sum_eq_single μ, ite_eq_left rfl, ite_eq_right (neighbours_ne hL μ μ).1,
          add_zero]
        · intro ν _ hν
          rw [ite_eq_right fun h ↦ hν ((neighbours_ne hL μ ν).2.1 h).symm,
            ite_eq_right (neighbours_ne hL μ ν).1, add_zero]
        · simp
      · rw [Finset.sum_eq_single μ, ite_eq_left rfl,
          ite_eq_right (neighbours_ne hL μ μ).1.symm, zero_add]
        · intro ν _ hν
          rw [ite_eq_right fun h ↦ hν ((neighbours_ne hL μ ν).2.1 (neg_injective h)).symm,
            ite_eq_right (neighbours_ne hL ν μ).1.symm, add_zero]
        · simp
    · refine (Finset.sum_eq_zero fun μ _ ↦ ?_).symm
      rw [ite_eq_right fun h ↦ h2 ⟨μ, .inl h⟩, ite_eq_right fun h ↦ h2 ⟨μ, .inr h⟩, add_zero]
  have h3 : blochMatrix t k q q = ∑ z, blochPhase k z * t (z, q) (0, q) := rfl
  have h4 : blochPhase k (0 : Fin D → ZMod L) = 1 := by simp [blochPhase, momentumPairing]
  have h5 : ∀ (y : Fin D → ZMod L) (w : ℂ), ∑ z, blochPhase k z * (if z = y then w else 0) =
      blochPhase k y * w := fun y w ↦ by
    simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h6 : ∀ z, blochPhase k z * t (z, q) (0, q) = blochPhase k z * (if z = 0 then m else 0) +
      ∑ μ : Fin D, (blochPhase k z * (if z = Pi.single μ 1 then h else 0) +
        blochPhase k z * if z = -Pi.single μ 1 then h else 0) := fun z ↦ by
    rw [h1, mul_add, Finset.mul_sum]
    simp_rw [mul_add]
  rw [h3, Finset.sum_congr rfl fun z _ ↦ h6 z, Finset.sum_add_distrib, h5, h4, one_mul,
    Finset.sum_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_add_distrib, h5, h5, ← add_mul, blochPhase_single_add hL]
  ring

open Classical in
/-- **Hopping between nearest neighbours up to an error**, on a strip of complex momenta. -/
theorem norm_blochMatrix_sub_nearest_le [NeZero L] (hL : 3 ≤ L)
    {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {m h : ℂ} {M c : ℝ} (hc : 0 < c)
    (ht : ∀ i j, ‖t i j - (if i = j then m else if i.2 = j.2 ∧ ∃ μ : Fin D,
      i.1 = j.1 + Pi.single μ 1 ∨ j.1 = i.1 + Pi.single μ 1 then h else 0)‖ ≤
      M * Real.exp (-(c * (hypercubicNeighbours L D).dist i.1 j.1)))
    {k : Fin D → ℂ} (hk : ∑ μ, |(k μ).im| ≤ c / 2) (q : Q) :
    ‖blochMatrix t k q q - (m + 2 * h * ∑ μ, Complex.cos (k μ))‖ ≤ M * distanceSum D (c / 2) := by
  have : Fact (1 < L) := ⟨by omega⟩
  set t₀ : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ := .of fun i j ↦
    if i = j then m else if i.2 = j.2 ∧ ∃ μ : Fin D,
      i.1 = j.1 + Pi.single μ 1 ∨ j.1 = i.1 + Pi.single μ 1 then h else 0 with ht₀
  have h1 : blochMatrix t₀ k q q = m + 2 * h * ∑ μ, Complex.cos (k μ) := by
    refine blochMatrix_nearest hL (fun z ↦ ?_) k
    have h2 : (((z, q) : (Fin D → ZMod L) × Q) = (0, q)) ↔ z = 0 := by
      rw [Prod.mk.injEq]
      exact and_iff_left rfl
    have h3 : (True ∧ ∃ μ : Fin D, z = 0 + Pi.single μ 1 ∨ 0 = z + Pi.single μ 1) ↔
        ∃ μ : Fin D, z = Pi.single μ 1 ∨ z = -Pi.single μ 1 := by
      rw [true_and]
      refine exists_congr fun μ ↦ or_congr (by rw [zero_add]) ?_
      rw [eq_comm, add_eq_zero_iff_eq_neg]
    rw [ht₀, Matrix.of_apply]
    simp only [h2, h3]
  have h4 : blochMatrix t k q q - blochMatrix t₀ k q q =
      blochMatrix (t - t₀) k q q - if q = q then 0 else 0 := by
    have h5 : ∀ s : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ,
        blochMatrix s k q q = ∑ z, blochPhase k z * s (z, q) (0, q) := fun s ↦ rfl
    rw [ite_self, sub_zero, h5, h5, h5, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Matrix.sub_apply, mul_sub]
  rw [← h1, h4]
  refine norm_blochMatrix_sub_le hc (fun i j ↦ ?_) hk q q
  rw [ite_self, sub_zero]
  exact ht i j

/-! ### Real hopping matrices, and the minimum at the momentum zero -/

theorem abs_sin_int_mul_le (n : ℤ) (x : ℝ) : |Real.sin (n * x)| ≤ |(n : ℝ)| * |Real.sin x| := by
  have h1 : ∀ n : ℕ, |Real.sin (n * x)| ≤ n * |Real.sin x| := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [add_mul, one_mul, Real.sin_add, add_mul, one_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
      · exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih
      · exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using h1 m
  · simpa [Real.sin_neg] using h1 m

theorem abs_sin_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    |Real.sin (∑ i ∈ s, f i)| ≤ ∑ i ∈ s, |Real.sin (f i)| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Real.sin_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    · exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans ih

/-- `1 - cos (∑ n_μ k_μ) ≤ D r² ∑ (1 - cos k_μ)` for integers `|n_μ| ≤ r`. -/
theorem one_sub_cos_sum_le (k : Fin D → ℝ) (n : Fin D → ℤ) {r : ℝ} (hn : ∀ μ, |(n μ : ℝ)| ≤ r) :
    1 - Real.cos (∑ μ, k μ * n μ) ≤ D * r ^ 2 * ∑ μ, (1 - Real.cos (k μ)) := by
  have h1 : ∀ y : ℝ, 1 - Real.cos y = 2 * |Real.sin (y / 2)| ^ 2 := fun y ↦ by
    have h2 := Real.cos_two_mul (y / 2)
    rw [mul_div_cancel₀ y two_ne_zero] at h2
    have h3 := Real.sin_sq_add_cos_sq (y / 2)
    rw [sq_abs]
    linarith
  have h2 : |Real.sin ((∑ μ, k μ * n μ) / 2)| ≤ ∑ μ, r * |Real.sin (k μ / 2)| := by
    have h3 : (∑ μ, k μ * n μ) / 2 = ∑ μ, (n μ : ℝ) * (k μ / 2) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun μ _ ↦ by ring
    rw [h3]
    exact (abs_sin_sum_le _ _).trans (Finset.sum_le_sum fun μ _ ↦
      (abs_sin_int_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hn μ) (abs_nonneg _)))
  have h3 : (∑ μ, r * |Real.sin (k μ / 2)|) ^ 2 ≤ D * ∑ μ, (r * |Real.sin (k μ / 2)|) ^ 2 := by
    have h4 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun μ : Fin D ↦
      r * |Real.sin (k μ / 2)|)
    rwa [Finset.card_univ, Fintype.card_fin] at h4
  rw [h1]
  simp_rw [h1]
  refine (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) h2 2).trans h3)
    zero_le_two).trans (le_of_eq ?_)
  simp_rw [mul_pow]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- The real part of the phase at a real momentum. -/
theorem one_sub_re_blochPhase_mem [NeZero L] [Fact (1 < L)] (k : Fin D → ℝ) (z : Fin D → ZMod L) :
    0 ≤ 1 - (blochPhase (fun μ ↦ (k μ : ℂ)) z).re ∧
      1 - (blochPhase (fun μ ↦ (k μ : ℂ)) z).re ≤
        D * ((hypercubicNeighbours L D).dist 0 z : ℝ) ^ 2 * ∑ μ, (1 - Real.cos (k μ)) := by
  have h1 : ∀ z : Fin D → ZMod L, momentumPairing (fun μ ↦ (k μ : ℂ)) z =
      ((∑ μ, k μ * ((z μ).valMinAbs : ℝ) : ℝ) : ℂ) := fun z ↦ by
    rw [momentumPairing]
    push_cast
    rfl
  have h2 : (blochPhase (fun μ ↦ (k μ : ℂ)) z).re =
      (Real.cos (∑ μ, k μ * ((z μ).valMinAbs : ℝ)) +
        Real.cos (∑ μ, k μ * (((-z) μ).valMinAbs : ℝ))) / 2 := by
    have h3 : ∀ y : ℝ, (Complex.exp (Complex.I * y)).re = Real.cos y := fun y ↦ by
      rw [mul_comm, Complex.exp_ofReal_mul_I_re]
    have h4 : -(Complex.I * ((∑ μ, k μ * ((z μ).valMinAbs : ℝ) : ℝ) : ℂ)) =
        Complex.I * ((-∑ μ, k μ * ((z μ).valMinAbs : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    have h5 : ∀ w : ℂ, (w / 2).re = w.re / 2 := fun w ↦ by
      rw [← Complex.ofReal_ofNat, Complex.div_ofReal_re]
    rw [blochPhase, h1, h1, h4, h5, Complex.add_re, h3, h3, Real.cos_neg]
  have h3 : ∀ z' : Fin D → ZMod L, (hypercubicNeighbours L D).dist 0 z' =
      (hypercubicNeighbours L D).dist 0 z →
      1 - Real.cos (∑ μ, k μ * ((z' μ).valMinAbs : ℝ)) ≤
        D * ((hypercubicNeighbours L D).dist 0 z : ℝ) ^ 2 * ∑ μ, (1 - Real.cos (k μ)) :=
    fun z' hz' ↦ one_sub_cos_sum_le k (fun μ ↦ (z' μ).valMinAbs) fun μ ↦ by
      rw [← hz']
      have h := abs_valMinAbs_le_dist z' μ
      rw [SimpleGraph.dist_comm] at h
      have h' : (((z' μ).valMinAbs.natAbs : ℕ) : ℝ) ≤ ((hypercubicNeighbours L D).dist 0 z' : ℝ) :=
        Nat.cast_le.2 h
      rwa [Nat.cast_natAbs, Int.cast_abs] at h'
  have h4 : (hypercubicNeighbours L D).dist 0 (-z) = (hypercubicNeighbours L D).dist 0 z := by
    have h5 := dist_hypercubicNeighbours_add (0 : Fin D → ZMod L) (-z) z
    rw [zero_add, neg_add_cancel, SimpleGraph.dist_comm] at h5
    exact h5.symm
  rw [h2]
  refine ⟨?_, ?_⟩
  · linarith [Real.cos_le_one (∑ μ, k μ * ((z μ).valMinAbs : ℝ)),
      Real.cos_le_one (∑ μ, k μ * (((-z) μ).valMinAbs : ℝ))]
  · linarith [h3 z rfl, h3 (-z) h4]

theorem sq_mul_exp_neg_le {c : ℝ} (hc : 0 < c) (r : ℝ) (hr : 0 ≤ r) :
    r ^ 2 * Real.exp (-(c * r)) ≤ 8 / c ^ 2 * Real.exp (-(c / 2 * r)) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ c / 2 * r)
  have h2 : Real.exp (-(c / 2 * r)) = Real.exp (c / 2 * r) * Real.exp (-(c * r)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h2, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have h3 : 0 ≤ c / 2 * r := by positivity
  nlinarith

open Classical in
/-- **A real hopping matrix between nearest neighbours up to an error**: the energy at the real
momentum `k` is that at zero minus `2 h ∑_μ (1 - cos k_μ)`, up to an error that vanishes at `k = 0`
in the same way. -/
theorem abs_blochMatrix_sub_zero_le [NeZero L] (hL : 3 ≤ L)
    {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ} {m h M c : ℝ} (hc : 0 < c)
    (htr : ∀ i j, (t i j).im = 0)
    (ht : ∀ i j, ‖t i j - (if i = j then (m : ℂ) else if i.2 = j.2 ∧ ∃ μ : Fin D,
      i.1 = j.1 + Pi.single μ 1 ∨ j.1 = i.1 + Pi.single μ 1 then (h : ℂ) else 0)‖ ≤
      M * Real.exp (-(c * (hypercubicNeighbours L D).dist i.1 j.1))) (k : Fin D → ℝ) (q : Q) :
    |(blochMatrix t (fun μ ↦ (k μ : ℂ)) q q).re - (blochMatrix t 0 q q).re +
        2 * h * ∑ μ, (1 - Real.cos (k μ))| ≤
      8 / c ^ 2 * D * M * distanceSum D (c / 2) * ∑ μ, (1 - Real.cos (k μ)) := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hM : 0 ≤ M := by
    have h := (norm_nonneg _).trans (ht (0, q) (0, q))
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  have hS : 0 ≤ ∑ μ, (1 - Real.cos (k μ)) :=
    Finset.sum_nonneg fun μ _ ↦ sub_nonneg.2 (Real.cos_le_one _)
  set t₀ : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ := .of fun i j ↦
    if i = j then (m : ℂ) else if i.2 = j.2 ∧ ∃ μ : Fin D,
      i.1 = j.1 + Pi.single μ 1 ∨ j.1 = i.1 + Pi.single μ 1 then (h : ℂ) else 0 with ht₀
  -- the energy difference of a real matrix
  have key : ∀ s : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ,
      (∀ i j, (s i j).im = 0) → (blochMatrix s (fun μ ↦ (k μ : ℂ)) q q).re -
        (blochMatrix s 0 q q).re =
          -∑ z, (s (z, q) (0, q)).re * (1 - (blochPhase (fun μ ↦ (k μ : ℂ)) z).re) := fun s hs ↦ by
    have h1 : ∀ k, (blochMatrix s k q q).re = ∑ z, (blochPhase k z).re * (s (z, q) (0, q)).re :=
      fun k ↦ by
        change (∑ z, blochPhase k z * s (z, q) (0, q)).re = _
        rw [Complex.re_sum]
        exact Finset.sum_congr rfl fun z _ ↦ by rw [Complex.mul_re, hs, mul_zero, sub_zero]
    have h2 : ∀ z : Fin D → ZMod L, (blochPhase 0 z).re = 1 := fun z ↦ by
      simp [blochPhase, momentumPairing]
    rw [h1, h1, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [h2]; ring
  have hnear : ∀ k, blochMatrix t₀ k q q = m + 2 * h * ∑ μ, Complex.cos (k μ) := fun k ↦ by
    have h1 := norm_blochMatrix_sub_nearest_le (t := t₀) (m := (m : ℂ)) (h := (h : ℂ)) (M := 0)
      (k := k) (c := 2 * ∑ μ, |(k μ).im| + 1) hL (by positivity) (fun i j ↦ by
        rw [ht₀, Matrix.of_apply, sub_self, norm_zero, zero_mul]) (by linarith) q
    rw [zero_mul] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  have h0 : (blochMatrix t₀ (fun μ ↦ (k μ : ℂ)) q q).re - (blochMatrix t₀ 0 q q).re =
      -(2 * h * ∑ μ, (1 - Real.cos (k μ))) := by
    rw [hnear, hnear]
    simp only [Pi.zero_apply, Complex.cos_zero, ← Complex.ofReal_cos]
    rw [Finset.sum_sub_distrib]
    norm_cast
    ring
  have htr₀ : ∀ i j, (t₀ i j).im = 0 := fun i j ↦ by
    rw [ht₀, Matrix.of_apply]
    split_ifs <;> simp
  rw [key t htr]
  rw [key t₀ htr₀] at h0
  have h1 : -∑ z, (t (z, q) (0, q)).re * (1 - (blochPhase (fun μ ↦ (k μ : ℂ)) z).re) +
      2 * h * ∑ μ, (1 - Real.cos (k μ)) =
        -∑ z, (t (z, q) (0, q) - t₀ (z, q) (0, q)).re *
          (1 - (blochPhase (fun μ ↦ (k μ : ℂ)) z).re) := by
    have h2 : ∑ z, (t (z, q) (0, q) - t₀ (z, q) (0, q)).re *
        (1 - (blochPhase (fun μ ↦ (k μ : ℂ)) z).re) =
          ∑ z, (t (z, q) (0, q)).re * (1 - (blochPhase (fun μ ↦ (k μ : ℂ)) z).re) -
            ∑ z, (t₀ (z, q) (0, q)).re * (1 - (blochPhase (fun μ ↦ (k μ : ℂ)) z).re) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ by rw [Complex.sub_re, sub_mul]
    rw [h2]
    linarith
  rw [h1, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ z : Fin D → ZMod L, 8 / c ^ 2 * D * M * (∑ μ, (1 - Real.cos (k μ))) *
        Real.exp (-(c / 2 * (hypercubicNeighbours L D).dist 0 z)) := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        obtain ⟨h2, h3⟩ := one_sub_re_blochPhase_mem k z
        rw [abs_mul, abs_of_nonneg h2]
        have h4 := (Complex.abs_re_le_norm _).trans (ht (z, q) (0, q))
        rw [SimpleGraph.dist_comm] at h4
        have h5 := sq_mul_exp_neg_le hc _
          (Nat.cast_nonneg (α := ℝ) ((hypercubicNeighbours L D).dist 0 z))
        refine (mul_le_mul h4 h3 h2 (by positivity)).trans ?_
        have h6 : 0 ≤ M * D * ∑ μ, (1 - Real.cos (k μ)) := by positivity
        have h7 := mul_le_mul_of_nonneg_left h5 h6
        refine (le_of_eq ?_).trans (h7.trans (le_of_eq ?_)) <;> ring
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        refine (mul_le_mul_of_nonneg_left (sum_exp_neg_dist_le (by positivity) 0)
          (by positivity)).trans (le_of_eq (by ring))

/-- **An eigenvector in the span of finitely many eigenvectors** has one of their eigenvalues. The
operator is `d + T` with an unbounded diagonal part `d`. -/
theorem exists_eq_of_mem_span {X I : Type*} [Finite I] {d : X → ℂ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    {Ψ : I → ℓ²(X, ℂ)} {E : I → ℂ} (hΨ : Orthonormal ℂ Ψ)
    (hE : ∀ i x, d x * Ψ i x + T (Ψ i) x = E i * Ψ i x) {w : ℓ²(X, ℂ)} {ε : ℂ}
    (hw : w ∈ Submodule.span ℂ (Set.range Ψ)) (h0 : w ≠ 0)
    (hε : ∀ x, d x * w x + T w x = ε * w x) : ∃ i, ε = E i := by
  cases nonempty_fintype I
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hw
  have h1 : ∑ i, (c i * (E i - ε)) • Ψ i = 0 := by
    refine lp.ext (funext fun x ↦ ?_)
    have h2 := hε x
    have h3 : ∀ (e : I → ℂ), (∑ i, e i • Ψ i : ℓ²(X, ℂ)) x = ∑ i, e i * Ψ i x := fun e ↦ by
      rw [lp.coeFn_sum, Finset.sum_apply]
      rfl
    have h4 : T (∑ i, c i • Ψ i) x = ∑ i, c i * T (Ψ i) x := by
      rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
      rfl
    rw [h3, h4, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib] at h2
    rw [h3]
    change _ = (0 : ℂ)
    rw [← sub_eq_zero.2 h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    linear_combination -(c i) * hE i x
  have h5 := Fintype.linearIndependent_iff.1 hΨ.linearIndependent _ h1
  by_contra! h6
  refine h0 (Finset.sum_eq_zero fun i _ ↦ ?_)
  rw [(mul_eq_zero.1 (h5 i)).resolve_right fun h ↦ h6 i (sub_eq_zero.1 h).symm, zero_smul]

/-- A character of the torus with the momentum `2 π n / L` in every direction. -/
theorem exists_addChar_sum [NeZero L] (n : ℤ) : ∃ χ : AddChar (Fin D → ZMod L) ℂ,
    ∀ μ, χ (Pi.single μ 1) = Complex.exp (Complex.I * ((2 * Real.pi * n / L : ℝ) : ℂ)) := by
  classical
  let φ : (Fin D → ZMod L) →+ ZMod L :=
    { toFun := fun z ↦ n * ∑ μ, z μ
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib, mul_add] }
  refine ⟨(ZMod.stdAddChar (N := L)).compAddMonoidHom φ, fun μ ↦ ?_⟩
  have h1 : φ (Pi.single μ 1) = ((n : ℤ) : ZMod L) := by
    change (n : ZMod L) * ∑ ν, (Pi.single μ 1 : Fin D → ZMod L) ν = _
    rw [Finset.sum_pi_single', ite_eq_left (Finset.mem_univ _), mul_one]
  rw [AddChar.compAddMonoidHom_apply, h1, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

end LGT

end
