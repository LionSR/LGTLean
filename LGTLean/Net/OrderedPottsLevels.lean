/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CutBoxes
import LGTLean.Net.PottsLevels
import LGTLean.Net.PottsSiteMeans

/-!
# `q` levels of the quantum Potts model on the ordered side

The quantum Potts model of a finite abelian group `K` with `q` elements on the torus `(ℤ/M)^d`,
`X = α Σ_e 1{s_{src e} = s_{dst e}} + β Σ_y E_y`, `α, β > 0` (`LGT.SpaceTime.pottsMatrix`), on all
functions of the spins.

* `LGT.SpaceTime.RejoinedAgree`: the assumption. For every `0 < β' ≤ β`, on the tori with `M` and
  with `k M` units of time, `k ≤ 3`, the probabilities that the ends of a bond in time are joined by
  the other bonds differ by at most `C M^p e^{-c M}`, for infinitely many numbers of time steps.
* `LGT.SpaceTime.abs_sum_exp_bondMatrix_sub_le`: without the site term the trace of
  `e^{k M (X - Λ)}`, `Λ = α d M^d`, is `q` up to `q (exp(q d M^d e^{-M α}) - 1)`.
* `LGT.SpaceTime.RejoinedAgree.exists_levels`: **there are `Δ, c' > 0` such that for all large `M`
  the matrix `X` has exactly `q` eigenvalues within `e^{-c' M}` of a number `E`, all others are at
  most `E - Δ`, and `tr e^{M (X - E)} ≤ q + e^{-c' M}`.** The numbers `Δ`, `c'` can be chosen for
  all smaller `β` at the same time.

*Proof.* As for `LGT.SpaceTime.HasDecay.exists_levels`, but one begins at `β = 0`, where the lowest
energy belongs to the `q` constant functions of space. The mean of the site term
depends little on the time (`LGT.SpaceTime.abs_siteMean_sub_le`), so the traces at the times `M`,
`2 M` and `3 M` remain those of `q` levels (`LGT.TraceSpectrum.exists_levels_of_mean`).

**What is assumed.** `RejoinedAgree` is a hypothesis in this file. It follows from the decay of bad
chains, `LGT.SpaceTime.BadDecays.rejoinedAgree` (`LGTLean/Net/RejoinedDecay.lean`). This file
mentions no gauge theory. It moves to QICLean together with `LGTLean/Net/RandomCluster.lean`.
-/

open Finset Filter Matrix LGT.PottsTrace LGT.RandomCluster LGT.HomogeneousClusters
open scoped Topology Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

variable {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K] {d M : ℕ} [NeZero M] {α β : ℝ}

/-! ### The model without the site term -/

/-- Spins that are equal at neighbours are constant. -/
theorem eq_zero_of_neighbours {s : (Fin d → ZMod M) → K}
    (h : ∀ e : (Fin d → ZMod M) × Fin d, s e.1 = s (torusDst e)) (v : Fin d → ZMod M) :
    s v = s 0 := by
  have h1 : ∀ (v : Fin d → ZMod M) (i : Fin d) (n : ℕ), s (v + Pi.single i (n : ZMod M)) = s v :=
    fun v i n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, Pi.single_add, ← add_assoc, ← ih]
        exact (h (v + Pi.single i (n : ZMod M), i)).symm
  have h2 : ∀ I : Finset (Fin d), s (∑ i ∈ I, Pi.single i (v i)) = s 0 := fun I ↦ by
    induction I using Finset.induction_on with
    | empty => simp
    | insert i I hi ih =>
      rw [sum_insert hi, add_comm, ← ih, ← ZMod.natCast_zmod_val (v i), h1]
  rw [← h2 univ, univ_sum_single]

/-- The spins that are equal at the bonds in `I`. -/
def equalOn (I : Finset ((Fin d → ZMod M) × Fin d)) : Subgroup ((Fin d → ZMod M) → K) :=
  comp (fun e : (Fin d → ZMod M) × Fin d ↦ constOn K {e.1, torusDst e}) ⊤ I

theorem mem_equalOn {I : Finset ((Fin d → ZMod M) × Fin d)} {s : (Fin d → ZMod M) → K} :
    s ∈ equalOn I ↔ ∀ e ∈ I, s e.1 = s (torusDst e) := by
  rw [equalOn, mem_comp]
  refine ⟨fun h e he ↦ h.2 e he _ (by simp) _ (by simp), fun h ↦ ⟨Subgroup.mem_top s,
    fun e he u hu v hv ↦ ?_⟩⟩
  have h1 := h e he
  rcases mem_insert.1 hu with rfl | hu <;> rcases mem_insert.1 hv with rfl | hv
  · rfl
  · rw [mem_singleton.1 hv, h1]
  · rw [mem_singleton.1 hu, h1]
  · rw [mem_singleton.1 hu, mem_singleton.1 hv]

theorem card_equalOn_univ : Nat.card (equalOn (K := K) (d := d) (M := M) univ) =
    Fintype.card K := by
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr ⟨fun s ↦ s.val 0, fun k ↦ ⟨fun _ ↦ k, mem_equalOn.2 fun _ _ ↦ rfl⟩,
    fun s ↦ Subtype.ext (funext fun v ↦ ?_), fun k ↦ rfl⟩
  exact (eq_zero_of_neighbours (fun e ↦ mem_equalOn.1 s.property e (mem_univ e)) v).symm

theorem card_equalOn_le (I : Finset ((Fin d → ZMod M) × Fin d)) :
    Nat.card (equalOn (K := K) (univ \ I)) ≤ Fintype.card K ^ #I * Fintype.card K := by
  have h1 := card_comp_le_pow (K := fun e : (Fin d → ZMod M) × Fin d ↦ constOn K {e.1, torusDst e})
    (D := ⊤) (Q := Fintype.card K) (fun e ↦ by
      rw [← Nat.card_eq_fintype_card]
      exact index_constOn_le (u := e.1) (v := torusDst e) fun x hx ↦ by simpa using hx) I (univ \ I)
  rw [union_sdiff_of_subset (subset_univ I)] at h1
  exact h1.trans (le_of_eq (by rw [← card_equalOn_univ (K := K) (d := d) (M := M)]; rfl))

/-- The sum over the spins with the factor `y` for each unequal pair of neighbours. -/
theorem sum_prod_unequal_le {y : ℝ} (hy : 0 ≤ y) :
    ∑ s : (Fin d → ZMod M) → K, ∏ e : (Fin d → ZMod M) × Fin d,
      (if s e.1 = s (torusDst e) then 1 else y) ≤
        Fintype.card K * (1 + Fintype.card K * y) ^ (M ^ d * d) := by
  classical
  have h1 : ∀ s : (Fin d → ZMod M) → K, ∏ e : (Fin d → ZMod M) × Fin d,
      (if s e.1 = s (torusDst e) then 1 else y) ≤
        ∑ I : Finset ((Fin d → ZMod M) × Fin d), y ^ #I * if s ∈ equalOn (univ \ I) then 1 else 0 :=
    fun s ↦ by
      refine (prod_le_prod₀ (g := fun e : (Fin d → ZMod M) × Fin d ↦
        y + if s e.1 = s (torusDst e) then 1 else 0) (fun e _ ↦ by split_ifs <;> simp [hy])
          fun e _ ↦ by split_ifs <;> simp [hy]).trans
          (le_of_eq ?_)
      rw [prod_add, powerset_univ]
      refine sum_congr rfl fun I _ ↦ ?_
      rw [prod_const, prod_ite_zero, prod_const_one]
      refine congrArg _ ?_
      by_cases h : s ∈ equalOn (univ \ I)
      · rw [ite_eq_left h, ite_eq_left (mem_equalOn.1 h)]
      · rw [ite_eq_right h, ite_eq_right (mt mem_equalOn.2 h)]
  refine (sum_le_sum fun s _ ↦ h1 s).trans ?_
  rw [sum_comm]
  have h2 : ∀ I : Finset ((Fin d → ZMod M) × Fin d), ∑ s : (Fin d → ZMod M) → K,
      y ^ #I * (if s ∈ equalOn (univ \ I) then (1 : ℝ) else 0) ≤
        Fintype.card K * (Fintype.card K * y) ^ #I := fun I ↦ by
    rw [← mul_sum, sum_boole]
    have h3 : (#(univ.filter fun s : (Fin d → ZMod M) → K ↦ s ∈ equalOn (univ \ I)) : ℝ) ≤
        Fintype.card K ^ #I * Fintype.card K := by
      have h4 := card_equalOn_le (K := K) I
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h4
      exact_mod_cast h4
    calc _ ≤ y ^ #I * (Fintype.card K ^ #I * Fintype.card K : ℝ) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by rw [mul_pow]; ring
  refine (sum_le_sum fun I _ ↦ h2 I).trans (le_of_eq ?_)
  rw [← mul_sum]
  congr 1
  have h3 := prod_one_add (f := fun _ ↦ (Fintype.card K : ℝ) * y)
    (univ : Finset ((Fin d → ZMod M) × Fin d))
  rw [prod_const, card_univ, Fintype.card_prod, card_space, Fintype.card_fin, powerset_univ] at h3
  rw [h3]
  exact sum_congr rfl fun I _ ↦ (prod_const _).symm

theorem bondInd_one (e : (Fin d → ZMod M) × Fin d) (s : (Fin d → ZMod M) → K) :
    bondInd (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) torusDst (spaceTwist (1 : Fin d → K)) e s =
      if s e.1 = s (torusDst e) then 1 else 0 := by
  simp [bondInd, spaceTwist]

/-- The traces without the site term are nearly those of `q` levels. -/
theorem abs_sum_exp_bondMatrix_sub_le (hα : 0 < α)
    (hA : (α • bondMatrix (M := M) (1 : Fin d → K)).IsHermitian) {k : ℕ} (hk : 1 ≤ k) :
    |∑ i, Real.exp (k * (M : ℝ) * (hA.eigenvalues i - α * (M ^ d * d))) - (Fintype.card K : ℕ)| ≤
      Fintype.card K *
        (Real.exp (M ^ d * d * (Fintype.card K * Real.exp (-(M * α)))) - 1) := by
  classical
  set u : ℝ := k * M with hu
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  set y := Real.exp (-(u * α)) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hN : (Fintype.card ((Fin d → ZMod M) × Fin d) : ℝ) = M ^ d * d := by
    rw [Fintype.card_prod, card_space, Fintype.card_fin]
    push_cast
    rfl
  have h1 : ∑ i, Real.exp (u * (hA.eigenvalues i - α * (M ^ d * d))) =
      ∑ s : (Fin d → ZMod M) → K, ∏ e : (Fin d → ZMod M) × Fin d,
        (if s e.1 = s (torusDst e) then 1 else y) := by
    have h2 : ∑ i, Real.exp (u * hA.eigenvalues i) = ∑ s : (Fin d → ZMod M) → K,
        Real.exp (u * (α * ∑ e : (Fin d → ZMod M) × Fin d,
          if s e.1 = s (torusDst e) then 1 else 0)) := by
      have h3 : u • α • bondMatrix (M := M) (1 : Fin d → K) = diagonal fun s ↦
          u * (α * ∑ e : (Fin d → ZMod M) × Fin d, if s e.1 = s (torusDst e) then 1 else 0) := by
        rw [bondMatrix, bondSum, ← diagonal_smul, ← diagonal_smul]
        congr 1
        funext s
        simp only [Pi.smul_apply, smul_eq_mul, bondInd_one]
      rw [← hA.trace_exp_smul, h3, Matrix.exp_diagonal, trace_diagonal]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
    have h3 : ∀ x : ℝ, Real.exp (u * (x - α * (M ^ d * d))) =
        Real.exp (-(u * (α * (M ^ d * d)))) * Real.exp (u * x) := fun x ↦ by
      rw [← Real.exp_add]
      congr 1
      ring
    simp only [h3]
    rw [← mul_sum, h2, mul_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    have h4 : ∀ e : (Fin d → ZMod M) × Fin d, (if s e.1 = s (torusDst e) then 1 else y) =
        Real.exp (u * α * (if s e.1 = s (torusDst e) then 1 else 0) - u * α) := fun e ↦ by
      split_ifs
      · simp
      · rw [hy]
        congr 1
        ring
    simp only [h4]
    rw [← Real.exp_sum, ← Real.exp_add, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hN,
      ← mul_sum]
    congr 1
    ring
  rw [h1, abs_of_nonneg]
  · have h2 := sum_prod_unequal_le (K := K) (d := d) (M := M) hy0.le
    have h3 : y ≤ Real.exp (-(M * α)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [hu, mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hk'
    have h4 : (1 + Fintype.card K * y) ^ (M ^ d * d) ≤
        Real.exp (M ^ d * d * (Fintype.card K * Real.exp (-(M * α)))) := by
      have h5 : 1 + Fintype.card K * y ≤ Real.exp (Fintype.card K * Real.exp (-(M * α))) := by
        refine le_trans ?_ (Real.add_one_le_exp _)
        have := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) (Fintype.card K))
        linarith
      refine (pow_le_pow_left₀ (by positivity) h5 _).trans (le_of_eq ?_)
      rw [← Real.exp_natCast_mul]
      push_cast
      rfl
    have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (Fintype.card K))
    linarith
  · -- the constant functions
    rw [sub_nonneg]
    have h2 : ∑ s ∈ univ.filter (fun s : (Fin d → ZMod M) → K ↦ s ∈ equalOn univ),
        ∏ e : (Fin d → ZMod M) × Fin d, (if s e.1 = s (torusDst e) then 1 else y) =
          Fintype.card K := by
      rw [sum_congr rfl fun s hs ↦ prod_eq_one fun e _ ↦
        ite_eq_left (mem_equalOn.1 (mem_filter.1 hs).2 e (mem_univ e)), sum_const, nsmul_eq_mul,
        mul_one, ← card_equalOn_univ (K := K) (d := d) (M := M), Nat.card_eq_fintype_card,
        Fintype.card_subtype]
    rw [← h2]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s _ _ ↦
      prod_nonneg fun e _ ↦ by split_ifs <;> positivity

/-! ### The mean of the site term -/

variable (K d) in
/-- **The assumption**: for all smaller `β`, the ends of a bond in time are joined by the other
bonds with nearly the same probability on the tori with `M` and with `k M` units of time. See the
module docstring. -/
def RejoinedAgree (α β : ℝ) : Prop := ∃ (C c : ℝ) (p M₀ : ℕ), 0 < c ∧ ∀ β' ∈ Set.Ioc 0 β,
  ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ (k : ℕ) [NeZero k], k ≤ 3 → ∃ᶠ m : ℕ in atTop,
    ∀ (x : Vertex d M (k * M * (m + 1))) (x' : Vertex d M (M * (m + 1))),
      |rejoinedProb K (Fintype.card K) α β' ((m : ℝ) + 1) (x, none) -
        rejoinedProb K (Fintype.card K) α β' ((m : ℝ) + 1) (x', none)| ≤
          C * M ^ p * Real.exp (-(c * M))

/-- The mean of the site term depends little on the time, for all smaller `β`. -/
theorem abs_perturbedMean_site_sub_le (hα : 0 < α) (hβ : 0 < β) {k : ℕ} [NeZero k] {ε : ℝ}
    (H : ∀ β' ∈ Set.Ioc 0 β, ∃ᶠ m : ℕ in atTop,
      ∀ (x : Vertex d M (k * M * (m + 1))) (x' : Vertex d M (M * (m + 1))),
        |rejoinedProb K (Fintype.card K) α β' ((m : ℝ) + 1) (x, none) -
          rejoinedProb K (Fintype.card K) α β' ((m : ℝ) + 1) (x', none)| ≤ ε)
    {s : ℝ} (hs : s ∈ Set.Icc 0 β) :
    |TraceSpectrum.perturbedMean (α • bondMatrix (M := M) (1 : Fin d → K)) (siteSum _ K)
        (k * (M : ℝ)) s -
      TraceSpectrum.perturbedMean (α • bondMatrix (M := M) (1 : Fin d → K)) (siteSum _ K) M s| ≤
        M ^ d * ε := by
  have key : ∀ s ∈ Set.Ioc 0 β,
      |TraceSpectrum.perturbedMean (α • bondMatrix (M := M) (1 : Fin d → K)) (siteSum _ K)
          (k * (M : ℝ)) s -
        TraceSpectrum.perturbedMean (α • bondMatrix (M := M) (1 : Fin d → K)) (siteSum _ K) M s| ≤
          M ^ d * ε := fun s hs ↦ by
    have h1 := abs_siteMean_sub_le (K := K) (d := d) (M := M) (k := k * M) (k' := M) hα hs.1
      ((H s hs).mono fun m hm v ↦ hm _ _)
    push_cast at h1
    exact h1
  rcases hs.1.eq_or_lt with rfl | hs0
  · have hcont : ∀ u : ℝ, Continuous fun s : ℝ ↦ TraceSpectrum.perturbedMean
        (α • bondMatrix (M := M) (1 : Fin d → K)) (siteSum _ K) u s := fun u ↦ by
      have h1 : Continuous fun s : ℝ ↦ NormedSpace.exp
          (u • (α • bondMatrix (M := M) (1 : Fin d → K) + s • siteSum _ K)) := by
        let _ : NormedAlgebra ℚ (Matrix ((Fin d → ZMod M) → K) ((Fin d → ZMod M) → K) ℝ) :=
          NormedAlgebra.restrictScalars ℚ ℝ _
        exact NormedSpace.exp_continuous.comp (by fun_prop)
      exact Continuous.div (continuous_const.matrix_mul h1).matrix_trace h1.matrix_trace
        fun s ↦ (trace_exp_pottsMatrix_pos 1 α s u).ne'
    have hlim : Tendsto (fun s : ℝ ↦ |TraceSpectrum.perturbedMean
        (α • bondMatrix (M := M) (1 : Fin d → K)) (siteSum _ K) (k * (M : ℝ)) s -
          TraceSpectrum.perturbedMean (α • bondMatrix (M := M) (1 : Fin d → K)) (siteSum _ K) M s|)
            (𝓝[>] 0) (𝓝 _) :=
      (((hcont _).sub (hcont _)).abs.tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioc_mem_nhdsGT hβ] with s hs
    exact key s hs
  · exact key s ⟨hs0, hs.2⟩

/-! ### The levels -/

theorem abs_le_of_abs_one_sub_exp {x r : ℝ} (hr : r ≤ 1 / 2) (h : |1 - Real.exp x| ≤ r) :
    |x| ≤ 2 * r := by
  have hr0 : 0 ≤ r := (abs_nonneg _).trans h
  rw [abs_le] at h ⊢
  constructor
  · have h11 := Real.one_sub_inv_le_log_of_pos (Real.exp_pos x)
    rw [Real.log_exp] at h11
    have h12 : (Real.exp x)⁻¹ ≤ 1 + 2 * r := by
      rw [inv_le_comm₀ (Real.exp_pos x) (by positivity)]
      refine le_trans ?_ (show 1 - r ≤ Real.exp x by linarith)
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith
    linarith
  · linarith [Real.add_one_le_exp x]

/-- **`q` levels and a gap below them.** See the module docstring. -/
theorem RejoinedAgree.exists_levels (H : RejoinedAgree K d α β) (hα : 0 < α) :
    ∃ Δ c' : ℝ, 0 < Δ ∧ 0 < c' ∧ ∃ M₀ : ℕ, ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ b ∈ Set.Ioc 0 β,
      ∃ (E : ℝ) (S : Finset ((Fin d → ZMod M) → K)), S.card = Fintype.card K ∧
        (∀ i ∈ S, |(isHermitian_pottsMatrix (M := M) (1 : Fin d → K) α b).eigenvalues i - E| ≤
          Real.exp (-(c' * M))) ∧
        (∀ i ∉ S, (isHermitian_pottsMatrix (M := M) (1 : Fin d → K) α b).eigenvalues i ≤ E - Δ) ∧
        ∑ i, Real.exp (M * ((isHermitian_pottsMatrix (M := M) (1 : Fin d → K) α b).eigenvalues i -
          E)) ≤ Fintype.card K + Real.exp (-(c' * M)) := by
  obtain ⟨C, c, p, M₁, hc, H⟩ := H
  have hq : (1 : ℝ) ≤ Fintype.card K := Nat.one_le_cast.2 Fintype.card_pos
  set q : ℝ := (Fintype.card K : ℝ) with hqdef
  set b₀ := min c α / 2 with hb
  have hm : 0 < min c α := lt_min hc hα
  have hb0 : 0 < b₀ := by positivity
  have hb1 : b₀ < c := lt_of_lt_of_le (half_lt_self hm) (min_le_left _ _)
  have hb2 : b₀ < α := lt_of_lt_of_le (half_lt_self hm) (min_le_right _ _)
  have e1 := eventually_mul_pow_le hb2 (q * (d * q)) d
  have e2 := eventually_mul_pow_le hb1 ((q + 1) * (3 * |β| * |C|)) (d + p + 1)
  have e3 := eventually_mul_pow_le hb0 400 0
  have e4 := eventually_mul_pow_le (show b₀ / 4 < b₀ / 2 by linarith) 12 0
  have e5 := eventually_mul_pow_le (show b₀ / 2 < b₀ by linarith) 64 0
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (e1.and (e2.and (e3.and (e4.and e5))))
  refine ⟨b₀ / 2, b₀ / 4, by positivity, by positivity, max (max M₀ M₁) 1, fun M _ hM b hbβ ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hM₀ M ((le_max_left _ _).trans ((le_max_left _ _).trans hM))
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (le_max_right _ _).trans hM
  have hM0 : (0 : ℝ) < M := by linarith
  simp only [pow_zero, mul_one, zero_mul, neg_zero, Real.exp_zero] at h3 h4 h5
  set y := Real.exp (-(b₀ * M)) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hexp : ∀ x, 0 ≤ x → x ≤ 1 → Real.exp x - 1 ≤ 2 * x := fun x hx hxy ↦ by
    have h7 := Real.abs_exp_sub_one_le (x := x) (by rwa [abs_of_nonneg hx])
    rw [abs_of_nonneg hx] at h7
    linarith [le_abs_self (Real.exp x - 1)]
  have hA : (α • bondMatrix (M := M) (1 : Fin d → K)).IsHermitian :=
    (isHermitian_bondMatrix 1).smul (IsSelfAdjoint.all α)
  set ε : ℝ := M ^ d * (|C| * M ^ p * Real.exp (-(c * M))) with hε
  have hε0 : 0 ≤ ε := by positivity
  -- the two errors
  have h6 : q * (Real.exp (M ^ d * d * (q * Real.exp (-(M * α)))) - 1) ≤ 2 * y := by
    set x := M ^ d * d * (q * Real.exp (-(M * α))) with hx
    have hx0 : 0 ≤ x := by positivity
    have h7 : q * x ≤ y := le_trans (le_of_eq (by rw [hx, mul_comm (M : ℝ) α]; ring)) h1
    have h8 := mul_le_mul_of_nonneg_left (hexp x hx0 (by nlinarith)) (by linarith : 0 ≤ q)
    linarith
  have h7 : 2 * y + (q + 2 * y) * (Real.exp (3 * M * b * ε) - 1) ≤ 4 * y := by
    set x := 3 * M * b * ε with hx
    have hx0 : 0 ≤ x := by have := hbβ.1.le; positivity
    have h8 : (q + 1) * x ≤ y := by
      refine le_trans ?_ h2
      have h9 : b ≤ |β| := hbβ.2.trans (le_abs_self β)
      calc (q + 1) * (3 * M * b * ε) ≤ (q + 1) * (3 * M * |β| * ε) := by gcongr
        _ = _ := by rw [hε]; ring
    have h9 := mul_le_mul (show q + 2 * y ≤ q + 1 by linarith) (hexp x hx0 (by nlinarith))
      (sub_nonneg.2 (Real.one_le_exp hx0)) (by linarith)
    linarith
  obtain ⟨Λ, S, hS, hnear, hfar, hpow⟩ := TraceSpectrum.exists_levels_of_mean hA
    (isHermitian_siteSum (K := K) (d := d) (M := M)) (T := M) (x := b) (ε := ε)
    (Λ := α * (M ^ d * d)) (δ := 2 * y) (δ' := 4 * y) (m := Fintype.card K) hM0.le hbβ.1.le hε0
    (fun k hk _ ↦ (abs_sum_exp_bondMatrix_sub_le hα hA hk).trans h6)
    (fun k hk hk3 s hs ↦ by
      have : NeZero k := ⟨by omega⟩
      refine abs_perturbedMean_site_sub_le hα hbβ.1 (fun β' hβ' ↦ ?_) hs
      refine (H β' ⟨hβ'.1, hβ'.2.trans hbβ.2⟩ M ((le_max_right _ _).trans
        ((le_max_left _ _).trans hM)) k hk3).mono fun m hm x x' ↦ (hm x x').trans ?_
      gcongr
      exact le_abs_self C) h7 (by linarith)
  change ∀ i ∈ S, (1 - Real.exp (M * (isHermitian_pottsMatrix (M := M)
    (1 : Fin d → K) α b).eigenvalues i - Λ)) ^ 2 ≤ 8 * (4 * y) at hnear
  change ∀ i ∉ S, Real.exp (M * (isHermitian_pottsMatrix (M := M)
    (1 : Fin d → K) α b).eigenvalues i - Λ) ≤ 16 * (4 * y) at hfar
  change ∀ k : ℕ, 1 ≤ k → k ≤ 3 → |∑ i, Real.exp (M * (isHermitian_pottsMatrix (M := M)
    (1 : Fin d → K) α b).eigenvalues i - Λ) ^ k - (Fintype.card K : ℕ)| ≤ 4 * y at hpow
  set hX := isHermitian_pottsMatrix (M := M) (1 : Fin d → K) α b
  have hyc : 12 * y ≤ Real.exp (-(b₀ / 4 * M)) := by
    refine le_trans ?_ h4
    gcongr
    linarith
  refine ⟨Λ / M, S, hS, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · set x := M * hX.eigenvalues i - Λ with hx
    set w := Real.exp (-(b₀ / 2 * M)) with hw
    have hw0 : 0 < w := Real.exp_pos _
    have hw2 : w ^ 2 = y := by
      rw [hw, hy, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have h9 : |1 - Real.exp x| ≤ 6 * w := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, hw2]
      linarith [hnear i hi]
    have hw1 : 6 * w ≤ 1 / 2 := by
      refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
      rw [mul_pow, hw2]
      linarith
    have h10 := abs_le_of_abs_one_sub_exp hw1 h9
    have h11 : hX.eigenvalues i - Λ / M = x / M := by
      rw [hx]
      field_simp
    rw [h11, abs_div, abs_of_pos hM0]
    exact (div_le_self (abs_nonneg x) hM1).trans (h10.trans (by linarith))
  · have h9 := (hfar i hi).trans (show 16 * (4 * y) ≤ Real.exp (-(b₀ / 2 * M)) by linarith)
    rw [Real.exp_le_exp] at h9
    have h10 : hX.eigenvalues i * M ≤ (Λ / M - b₀ / 2) * M := by
      rw [sub_mul, div_mul_cancel₀ _ hM0.ne']
      linarith
    exact le_of_mul_le_mul_right h10 hM0
  · have h9 := (abs_le.1 (hpow 1 le_rfl (by norm_num))).2
    simp only [pow_one] at h9
    have h10 : ∀ i, M * (hX.eigenvalues i - Λ / M) = M * hX.eigenvalues i - Λ := fun i ↦ by
      field_simp
    simp only [h10]
    linarith

end LGT.SpaceTime

end
