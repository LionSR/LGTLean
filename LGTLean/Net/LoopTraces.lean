/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CoverPaths
import LGTLean.Net.TwistedPottsLevels

/-!
# Loops around the torus and the levels of the Potts model with twists

The quantum Potts model of a finite abelian group `K` on the torus `(ℤ/M)^d` with the twists `γ`,
`X_γ = α Σ_e 1{…} + β Σ_y E_y` (`LGT.SpaceTime.pottsMatrix`), and its functions that are invariant
under the global group.

* `Matrix.IsHermitian.le_trace_mul_exp`, `Matrix.IsHermitian.trace_mul_exp_le`: the trace of
  `e^{k X}` over the invariant functions lies between `e^{k λ}`, `λ` the largest invariant
  eigenvalue, and `e^{k λ} + D e^{k (λ - g)}`, `D` the dimension, if it is simple and `g` is the
  gap below it.
* `LGT.SpaceTime.prob_noSpins_le`: the probability that no spins fit to the open bonds with the
  twist `γ` in space, for any twist in time, is at most the difference of the traces for `1` and `γ`
  over the invariant functions, each multiplied by `|K|`, divided by the trace.
* `LGT.SpaceTime.eventually_prob_loop_le`: **if `λ_1` and `λ_γ` are eigenvalues of `X_1` and `X_γ`
  with invariant eigenvectors, and the other invariant eigenvalues of `X_1` are at most `λ_1 - g`,
  then for all large `m` the probability of an open loop around the torus in a direction `i` with
  `γ_i ≠ 1` is at most `q (1 + D e^{-k g} - e^{-k |λ_1 - λ_γ|}) + ε`** on the torus with `k` units
  of time.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset Filter Matrix LGT.PottsTrace
open scoped Topology Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace Matrix.IsHermitian

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {H P : Matrix Y Y ℝ} (hH : H.IsHermitian) {q : ℝ}

theorem sum_dotProduct_eigenfunction_sq (r : Y → ℝ) :
    ∑ i, (r ⬝ᵥ hH.eigenfunction i) ^ 2 = r ⬝ᵥ r := by
  have h1 : ∀ i, (r ⬝ᵥ hH.eigenfunction i) ^ 2 =
      ∑ U, ∑ U', r U * r U' * (hH.eigenfunction i U * hH.eigenfunction i U') := fun i ↦ by
    rw [sq, dotProduct, sum_mul_sum]
    exact sum_congr rfl fun U _ ↦ sum_congr rfl fun U' _ ↦ by ring
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun U _ ↦ ?_
  rw [sum_comm]
  simp only [← mul_sum, hH.sum_eigenfunction_mul', mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
    ite_true]

theorem dotProduct_eigenfunction_self (i : Y) :
    hH.eigenfunction i ⬝ᵥ hH.eigenfunction i = 1 := by
  have h1 := hH.sum_eigenfunction_mul i i
  rwa [ite_eq_left rfl] at h1

theorem dotProduct_mulVec_comm {A : Matrix Y Y ℝ} (hA : A.IsHermitian) (f g : Y → ℝ) :
    f ⬝ᵥ (A *ᵥ g) = (A *ᵥ f) ⬝ᵥ g := by
  have h1 : Aᵀ = A := by
    have h2 := hA.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h2
  rw [dotProduct_mulVec, ← mulVec_transpose, h1]

/-- An eigenvector is orthogonal to those of other eigenvalues. -/
theorem eigenvalues_eq_of_dotProduct_ne {r : Y → ℝ} {lam : ℝ} (hr : H *ᵥ r = lam • r) {i : Y}
    (h : r ⬝ᵥ hH.eigenfunction i ≠ 0) : hH.eigenvalues i = lam := by
  have h1 := dotProduct_mulVec_comm hH r (hH.eigenfunction i)
  rw [hr, hH.mulVec_eigenfunction, dotProduct_smul, smul_dotProduct] at h1
  exact mul_right_cancel₀ h h1

section Projection

variable (hP : P.IsHermitian) (hP2 : P * P = q • P) (hq : 0 < q)

include hP hP2

theorem mul_element_self (i : Y) : q * hH.element P i i =
    (P *ᵥ hH.eigenfunction i) ⬝ᵥ (P *ᵥ hH.eigenfunction i) := by
  rw [← dotProduct_mulVec_comm hP, mulVec_mulVec, hP2, smul_mulVec, dotProduct_smul, smul_eq_mul]
  rfl

include hq

theorem element_nonneg (i : Y) : 0 ≤ hH.element P i i := by
  have h1 := hH.mul_element_self hP hP2 i
  have h2 : 0 ≤ (P *ᵥ hH.eigenfunction i) ⬝ᵥ (P *ᵥ hH.eigenfunction i) :=
    sum_nonneg fun _ _ ↦ mul_self_nonneg _
  exact nonneg_of_mul_nonneg_right (h1 ▸ h2) hq

/-- The Cauchy–Schwarz inequality with an invariant vector. -/
theorem le_element {r : Y → ℝ} (hr : P *ᵥ r = q • r) (hr1 : r ⬝ᵥ r = 1) (i : Y) :
    q * (r ⬝ᵥ hH.eigenfunction i) ^ 2 ≤ hH.element P i i := by
  have h1 := sum_mul_sq_le_sq_mul_sq univ r (P *ᵥ hH.eigenfunction i)
  have h2 : ∑ U, r U * (P *ᵥ hH.eigenfunction i) U = q * (r ⬝ᵥ hH.eigenfunction i) := by
    have h3 := dotProduct_mulVec_comm hP r (hH.eigenfunction i)
    rw [hr, smul_dotProduct] at h3
    exact h3
  have h3 : ∑ U, r U ^ 2 = 1 := by
    rw [← hr1]
    exact sum_congr rfl fun U _ ↦ sq _
  have h4 : ∑ U, (P *ᵥ hH.eigenfunction i) U ^ 2 = q * hH.element P i i := by
    rw [hH.mul_element_self hP hP2]
    exact sum_congr rfl fun U _ ↦ sq _
  rw [h2, h3, h4, one_mul, mul_pow, sq q, mul_assoc] at h1
  exact le_of_mul_le_mul_left h1 hq

theorem element_le (i : Y) : hH.element P i i ≤ q := by
  have h0 := hH.element_nonneg hP hP2 hq i
  have h1 := sum_mul_sq_le_sq_mul_sq univ (hH.eigenfunction i) (P *ᵥ hH.eigenfunction i)
  have h2 : ∑ U, hH.eigenfunction i U ^ 2 = 1 := by
    rw [← hH.dotProduct_eigenfunction_self i]
    exact sum_congr rfl fun U _ ↦ sq _
  have h4 : ∑ U, (P *ᵥ hH.eigenfunction i) U ^ 2 = q * hH.element P i i := by
    rw [hH.mul_element_self hP hP2]
    exact sum_congr rfl fun U _ ↦ sq _
  rw [h2, h4, one_mul] at h1
  change hH.element P i i ^ 2 ≤ _ at h1
  by_contra h3
  nlinarith [not_le.1 h3]

include hH in
/-- **The trace over the invariant functions from below.** -/
theorem le_trace_mul_exp {r : Y → ℝ} (hr : P *ᵥ r = q • r) (hr1 : r ⬝ᵥ r = 1) {lam : ℝ}
    (hHr : H *ᵥ r = lam • r) (k : ℝ) :
    q * Real.exp (k * lam) ≤ (P * NormedSpace.exp (k • H)).trace := by
  rw [hH.trace_mul_exp_smul, ← mul_one (q * _), ← hr1, ← hH.sum_dotProduct_eigenfunction_sq,
    mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have h1 := hH.le_element hP hP2 hq hr hr1 i
  by_cases h : r ⬝ᵥ hH.eigenfunction i = 0
  · rw [h]
    have := mul_nonneg (Real.exp_pos (k * hH.eigenvalues i)).le (hH.element_nonneg hP hP2 hq i)
    simpa using this
  · rw [hH.eigenvalues_eq_of_dotProduct_ne hHr h, mul_comm q, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

include hH in
/-- **The trace over the invariant functions from above**, with a gap below a simple eigenvalue. -/
theorem trace_mul_exp_le (hcomm : H * P = P * H) {r : Y → ℝ} (hr : P *ᵥ r = q • r)
    (hr1 : r ⬝ᵥ r = 1) {lam g : ℝ} (hHr : H *ᵥ r = lam • r)
    (huniq : ∀ (u : Y → ℝ) (x : ℝ), P *ᵥ u = q • u → H *ᵥ u = x • u → lam - g < x →
      ∃ c : ℝ, u = c • r) {k : ℝ} (hk : 0 ≤ k) :
    (P * NormedSpace.exp (k • H)).trace ≤
      q * Real.exp (k * lam) + q * Fintype.card Y * Real.exp (k * (lam - g)) := by
  have h1 : ∀ i, Real.exp (k * hH.eigenvalues i) * hH.element P i i ≤
      q * Real.exp (k * lam) * (r ⬝ᵥ hH.eigenfunction i) ^ 2 +
        q * Real.exp (k * (lam - g)) := fun i ↦ by
    have h0 := hH.element_nonneg hP hP2 hq i
    have h2 : 0 ≤ q * Real.exp (k * lam) * (r ⬝ᵥ hH.eigenfunction i) ^ 2 :=
      mul_nonneg (mul_nonneg hq.le (Real.exp_pos _).le) (sq_nonneg _)
    have h2' : 0 ≤ q * Real.exp (k * (lam - g)) := mul_nonneg hq.le (Real.exp_pos _).le
    rcases le_or_gt (hH.eigenvalues i) (lam - g) with h3 | h3
    · have h4 : Real.exp (k * hH.eigenvalues i) * hH.element P i i ≤
          Real.exp (k * (lam - g)) * q :=
        mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h3 hk))
          (hH.element_le hP hP2 hq i) h0 (Real.exp_pos _).le
      linarith
    · obtain ⟨c, hc⟩ := huniq (P *ᵥ hH.eigenfunction i) (hH.eigenvalues i)
        (by rw [mulVec_mulVec, hP2, smul_mulVec])
        (by rw [mulVec_mulVec, hcomm, ← mulVec_mulVec, hH.mulVec_eigenfunction, mulVec_smul]) h3
      have h4 : c = q * (r ⬝ᵥ hH.eigenfunction i) := by
        have h5 := dotProduct_mulVec_comm hP r (hH.eigenfunction i)
        rwa [hr, hc, dotProduct_smul, smul_dotProduct, hr1, smul_eq_mul, mul_one, smul_eq_mul]
          at h5
      have h5 : hH.element P i i = q * (r ⬝ᵥ hH.eigenfunction i) ^ 2 := by
        have h6 := hH.mul_element_self hP hP2 i
        rw [hc, dotProduct_smul, smul_dotProduct, hr1, smul_eq_mul, smul_eq_mul, mul_one, h4] at h6
        refine mul_left_cancel₀ hq.ne' (h6.trans ?_)
        ring
      by_cases h : r ⬝ᵥ hH.eigenfunction i = 0
      · rw [h5, h]
        simpa using h2'
      · rw [h5, hH.eigenvalues_eq_of_dotProduct_ne hHr h]
        linarith
  rw [hH.trace_mul_exp_smul]
  refine (sum_le_sum fun i _ ↦ h1 i).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, hH.sum_dotProduct_eigenfunction_sq, hr1, mul_one, sum_const,
    card_univ, nsmul_eq_mul]
  ring

end Projection

end Matrix.IsHermitian

namespace LGT.SpaceTime

variable {d M : ℕ} [NeZero M] {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]

/-! ### The invariant functions -/

/-- The sum over the global group, `|K|` times the projection on the invariant functions. -/
def globalSum (d M : ℕ) [NeZero M] (K : Type*) [CommGroup K] [Fintype K] [DecidableEq K] :
    Matrix ((Fin d → ZMod M) → K) ((Fin d → ZMod M) → K) ℝ :=
  ∑ k : K, shiftOperator (fun _ ↦ 1) fun _ ↦ k

theorem shiftOperator_one_mulVec (t : (Fin d → ZMod M) → K) (f : ((Fin d → ZMod M) → K) → ℝ)
    (s : (Fin d → ZMod M) → K) : (shiftOperator (fun _ ↦ 1) t *ᵥ f) s = f (s * t⁻¹) := by
  simp only [mulVec, dotProduct, shiftOperator, of_apply, ite_mul, one_mul, zero_mul]
  rw [sum_eq_single (s * t⁻¹) (fun s' _ hs ↦ ite_eq_right fun h ↦ hs (by rw [h,
    mul_inv_cancel_right])) fun h ↦ (h (mem_univ _)).elim,
    ite_eq_left (inv_mul_cancel_right _ _).symm]

theorem globalSum_mulVec (f : ((Fin d → ZMod M) → K) → ℝ) (s : (Fin d → ZMod M) → K) :
    (globalSum d M K *ᵥ f) s = ∑ k : K, f (fun v ↦ s v * k) := by
  rw [globalSum, sum_mulVec, Finset.sum_apply]
  simp only [shiftOperator_one_mulVec]
  exact Fintype.sum_equiv (Equiv.inv K) _ _ fun k ↦ rfl

theorem globalSum_mulVec_of_invariant {f : ((Fin d → ZMod M) → K) → ℝ}
    (hf : ∀ (k : K) s, f (fun v ↦ k * s v) = f s) :
    globalSum d M K *ᵥ f = (Fintype.card K : ℝ) • f := by
  funext s
  rw [globalSum_mulVec, sum_congr rfl fun k _ ↦ (by
    simp only [mul_comm _ k]
    exact hf k s : f (fun v ↦ s v * k) = f s), sum_const, card_univ, nsmul_eq_mul, Pi.smul_apply,
    smul_eq_mul]

/-- The functions of the form `Σ_k f(k ·)` are invariant. -/
theorem invariant_of_globalSum {f : ((Fin d → ZMod M) → K) → ℝ}
    (hf : globalSum d M K *ᵥ f = (Fintype.card K : ℝ) • f) (k : K) (s : (Fin d → ZMod M) → K) :
    f (fun v ↦ k * s v) = f s := by
  have hq : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have h1 := congrFun hf (fun v ↦ k * s v)
  have h2 := congrFun hf s
  rw [globalSum_mulVec, Pi.smul_apply, smul_eq_mul] at h1 h2
  refine mul_left_cancel₀ hq (h1.symm.trans (Eq.trans ?_ h2))
  refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun l ↦ congrArg f (funext fun v ↦ ?_)
  change k * s v * l = s v * (k * l)
  rw [mul_comm k, mul_assoc]

theorem isHermitian_globalSum : (globalSum d M K).IsHermitian := by
  ext s s'
  rw [conjTranspose_apply, star_trivial, globalSum, Matrix.sum_apply, Matrix.sum_apply]
  refine Fintype.sum_equiv (Equiv.inv K) _ _ fun k ↦ ?_
  simp only [shiftOperator, of_apply, Equiv.inv_apply]
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro rfl
    funext v
    simp
  · rintro rfl
    funext v
    simp

theorem ext_mulVec {A B : Matrix ((Fin d → ZMod M) → K) ((Fin d → ZMod M) → K) ℝ}
    (h : ∀ f, A *ᵥ f = B *ᵥ f) : A = B := by
  ext s s'
  have h1 := congrFun (h (Pi.single s' 1)) s
  simpa using h1

theorem globalSum_mul_self :
    globalSum d M K * globalSum d M K = (Fintype.card K : ℝ) • globalSum d M K := by
  refine ext_mulVec fun f ↦ ?_
  rw [← mulVec_mulVec, smul_mulVec]
  refine globalSum_mulVec_of_invariant fun k s ↦ ?_
  rw [globalSum_mulVec, globalSum_mulVec]
  refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun l ↦ congrArg f (funext fun v ↦ ?_)
  change k * s v * l = s v * (k * l)
  rw [mul_comm k, mul_assoc]

theorem pottsMatrix_mul_globalSum (γ : Fin d → K) (α β : ℝ) :
    pottsMatrix γ α β * globalSum d M K = globalSum d M K * pottsMatrix γ α β := by
  refine ext_mulVec fun f ↦ funext fun s ↦ ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, globalSum_mulVec]
  simp only [mulVec, dotProduct]
  have h1 : ∀ s', (∑ s'', globalSum d M K s' s'' * f s'') = ∑ k : K, f (fun v ↦ s' v * k) :=
    fun s' ↦ globalSum_mulVec f s'
  simp only [h1, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ Equiv.mulRight k) _ _ fun s' ↦ ?_
  have h2 := TwistedPotts.pottsMatrix_mul γ α β k s s'
  simp only [mul_comm k] at h2
  rw [← h2]
  rfl

/-! ### The number of the twists in time -/

section Clusters

variable {T : ℕ} [NeZero T]

/-- The number of the spins with a twist in time is that without one, if there are any. -/
theorem card_slitSpins_eq {γ : Fin d → K} {t : (Fin d → ZMod M) → K} {O : Finset (Bond d M T)}
    (h : (slitSpins γ t O).Nonempty) : (slitSpins γ t O).card =
      Nat.card (LGT.RandomCluster.comp (fun e ↦ LGT.HomogeneousClusters.constOn K (ends e))
        (LGT.HomogeneousClusters.constOn K ∅) O) := by
  classical
  refine le_antisymm (card_slitSpins_le γ t O) ?_
  obtain ⟨g₀, h₀⟩ := h
  have h2 := (mem_filter.1 h₀).2
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_le_card_of_injective (fun g ↦ (⟨g.val * g₀, mem_filter.2 ⟨mem_univ _,
    fun e he ↦ ?_⟩⟩ : slitSpins γ t O)) fun g g' h ↦
      Subtype.ext (mul_right_cancel (congrArg Subtype.val h))
  have h3 := isTwisted_one.2 g.property e he
  have h4 := h2 e he
  rw [twist_one, mul_one] at h3
  unfold IsSlit at h4 ⊢
  split_ifs at h4 ⊢ with h5
  · rw [Pi.mul_apply, Pi.mul_apply, h3, h4, mul_assoc]
  · rw [Pi.mul_apply, Pi.mul_apply, h3, ← h4, mul_assoc]

/-- The quotient of two solutions. -/
theorem slitSpins_div {γ : Fin d → K} {k k' : K} {O : Finset (Bond d M T)}
    (h : (slitSpins γ (fun _ ↦ k) O).Nonempty) (h' : (slitSpins γ (fun _ ↦ k') O).Nonempty) :
    (slitSpins (1 : Fin d → K) (fun _ ↦ k / k') O).Nonempty := by
  classical
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  have h1 := (mem_filter.1 hg).2
  have h2 := (mem_filter.1 hg').2
  refine ⟨g / g', mem_filter.2 ⟨mem_univ _, fun e he ↦ ?_⟩⟩
  have h3 := h1 e he
  have h4 := h2 e he
  unfold IsSlit at h3 h4 ⊢
  split_ifs at h3 h4 ⊢ with h5
  · rw [Pi.div_apply, Pi.div_apply, h3, h4, mul_div_mul_comm]
  · rw [Pi.div_apply, Pi.div_apply, twist_one, mul_one, ← h3, ← h4, mul_div_mul_right_eq_div]

theorem slitSpins_one_nonempty (O : Finset (Bond d M T)) :
    (slitSpins (1 : Fin d → K) (fun _ ↦ 1) O).Nonempty := by
  classical
  refine ⟨1, mem_filter.2 ⟨mem_univ _, fun e _ ↦ ?_⟩⟩
  unfold IsSlit
  split_ifs <;> simp [twist_one]

open scoped Classical in
/-- **The number of the twists in time that fit** is that for the trivial twist in space, or
zero. -/
theorem ite_noSpins_le (γ : Fin d → K) (O : Finset (Bond d M T)) :
    (if ∀ k : K, slitSpins γ (fun _ ↦ k) O = ∅ then (1 : ℝ) else 0) ≤
      ∑ k : K, (if (slitSpins (1 : Fin d → K) (fun _ ↦ k) O).Nonempty then (1 : ℝ) else 0) -
        ∑ k : K, if (slitSpins γ (fun _ ↦ k) O).Nonempty then (1 : ℝ) else 0 := by
  split_ifs with h
  · have h1 : ∀ k : K, ¬(slitSpins γ (fun _ ↦ k) O).Nonempty := fun k ↦
      not_nonempty_iff_eq_empty.2 (h k)
    simp only [h1, ite_false, sum_const_zero, sub_zero]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun k _ ↦ by split_ifs <;> norm_num)
      (mem_univ (1 : K)))
    rw [ite_eq_left (slitSpins_one_nonempty O)]
  · push Not at h
    obtain ⟨k₀, h₀⟩ := h
    rw [sub_nonneg, ← Equiv.sum_comp (Equiv.divRight k₀)
      fun k : K ↦ if (slitSpins (1 : Fin d → K) (fun _ ↦ k) O).Nonempty then (1 : ℝ) else 0]
    refine sum_le_sum fun k _ ↦ ?_
    by_cases h1 : (slitSpins γ (fun _ ↦ k) O).Nonempty
    · rw [ite_eq_left h1, ite_eq_left (show (slitSpins (1 : Fin d → K)
        (fun _ ↦ Equiv.divRight k₀ k) O).Nonempty from slitSpins_div h1 h₀)]
    · rw [ite_eq_right h1]
      split_ifs <;> norm_num

open scoped Classical in
/-- The sums over the spins as probabilities. -/
theorem slitSum_one_div (γ : Fin d → K) (k : K) {α β τ : ℝ} (hβ : 0 < β)
    (hτ : 0 < τ) : slitSum T γ (fun _ ↦ 1) (fun _ : Fin d → ZMod M ↦ k) α β τ /
      pathSum (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) torusDst (spaceTwist (1 : Fin d → K)) T
        (fun _ ↦ 1) (α / τ) (β / τ) = prob (M := M) (T := T) K (Fintype.card K) α β τ
          fun O ↦ (slitSpins γ (fun _ ↦ k) O).Nonempty := by
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  rw [slitSum_eq γ _ _ hβ hτ, pathSum_twist 1 hβ hτ, mul_div_mul_left _ _ (by positivity), prob,
    LGT.DecisionTree.mean]
  simp only [isCompatible_one, ite_true, one_mul, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  refine sum_congr rfl fun O _ ↦ ?_
  split_ifs with h
  · rw [card_slitSpins_eq h, one_mul]
    rfl
  · rw [not_nonempty_iff_eq_empty.1 h]
    simp

/-- **No spins for any twist in time.** -/
theorem prob_noSpins_le (γ : Fin d → K) {α β τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) :
    prob (M := M) (T := T) K (Fintype.card K) α β τ
        (fun O ↦ ∀ k : K, slitSpins γ (fun _ ↦ k) O = ∅) ≤
      (∑ k : K, slitSum T (1 : Fin d → K) (fun _ ↦ 1) (fun _ : Fin d → ZMod M ↦ k) α β τ -
        ∑ k : K, slitSum T γ (fun _ ↦ 1) (fun _ : Fin d → ZMod M ↦ k) α β τ) /
          pathSum (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) torusDst (spaceTwist (1 : Fin d → K)) T
            (fun _ ↦ 1) (α / τ) (β / τ) := by
  classical
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  rw [sub_div, sum_div, sum_div]
  simp only [slitSum_one_div _ _ hβ hτ, prob]
  rw [← mean_sum univ, ← mean_sum univ]
  have h1 : ∀ f g : Finset (Bond d M T) → ℝ, ∀ μ : Finset (Bond d M T) → ℝ,
      LGT.DecisionTree.mean μ f - LGT.DecisionTree.mean μ g =
        LGT.DecisionTree.mean μ fun O ↦ f O - g O := fun f g μ ↦ by
    simp only [LGT.DecisionTree.mean, sub_mul, sum_sub_distrib, sub_div]
  rw [h1]
  refine LGT.DecisionTree.mean_mono (LGT.HomogeneousClusters.clusterWeight_pos
    (odds_pos hq hα hβ hτ) ∅) fun O ↦ ?_
  convert ite_noSpins_le γ O

end Clusters

/-! ### The limit -/

theorem tendsto_slitSum (γ : Fin d → K) (α β : ℝ) (t : (Fin d → ZMod M) → K) (k : ℕ) [NeZero k] :
    Tendsto (fun m : ℕ ↦ slitSum (k * (m + 1)) γ (fun _ ↦ 1) t α β ((m : ℝ) + 1)) atTop
      (𝓝 (shiftOperator (fun _ ↦ 1) t *
        NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) γ α β)).trace) := by
  have h1 := tendsto_pow_exp (F := fun t ↦ stepMatrix
    (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) torusDst (spaceTwist γ) (t * α) (t * β))
      (by simp only [zero_mul, stepMatrix_zero]) (hasDerivAt_stepMatrix _ _ _ α β) k
  have h2 : Continuous fun A : Matrix ((Fin d → ZMod M) → K) ((Fin d → ZMod M) → K) ℝ ↦
      (shiftOperator (fun _ ↦ 1) t * A).trace :=
    (continuous_const.matrix_mul continuous_id).matrix_trace
  refine ((h2.tendsto _).comp h1).congr fun m ↦ ?_
  simp only [Function.comp_apply, slitSum, div_eq_inv_mul]

theorem tendsto_sum_slitSum (γ : Fin d → K) (α β : ℝ) (k : ℕ) [NeZero k] :
    Tendsto (fun m : ℕ ↦ ∑ l : K, slitSum (k * (m + 1)) γ (fun _ ↦ 1)
      (fun _ : Fin d → ZMod M ↦ l) α β ((m : ℝ) + 1)) atTop
        (𝓝 (globalSum d M K * NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) γ α β)).trace) := by
  rw [globalSum, Matrix.sum_mul, trace_sum]
  exact tendsto_finsetSum _ fun l _ ↦ tendsto_slitSum γ α β _ k

/-- **Loops around the torus are improbable** if the largest invariant eigenvalues with and without
a twist are close and there is a gap. -/
theorem eventually_prob_loop_le {γ : Fin d → K} {i : Fin d} (hγ : γ i ≠ 1) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {r rγ : ((Fin d → ZMod M) → K) → ℝ} {lam lamγ g : ℝ}
    (hr : ∀ (k : K) s, r (fun v ↦ k * s v) = r s) (hr0 : r ≠ 0)
    (hrγ : ∀ (k : K) s, rγ (fun v ↦ k * s v) = rγ s) (hrγ0 : rγ ≠ 0)
    (hX : pottsMatrix 1 α β *ᵥ r = lam • r) (hXγ : pottsMatrix γ α β *ᵥ rγ = lamγ • rγ)
    (huniq : ∀ (u : ((Fin d → ZMod M) → K) → ℝ) (x : ℝ), (∀ (k : K) s, u (fun v ↦ k * s v) = u s) →
      pottsMatrix 1 α β *ᵥ u = x • u → lam - g < x → ∃ c : ℝ, u = c • r)
    (k : ℕ) [NeZero k] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, prob (M := M) (T := k * (m + 1)) K (Fintype.card K) α β ((m : ℝ) + 1)
      (fun O ↦ Joined O Set.univ 0 (axis i M)) ≤
        Fintype.card K * (1 + (Fintype.card K : ℝ) ^ (M ^ d) * Real.exp (-(k * g)) -
          Real.exp (-(k * |lam - lamγ|))) + ε := by
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  -- normalized vectors
  have hnorm : ∀ r : ((Fin d → ZMod M) → K) → ℝ, r ≠ 0 → ∃ c : ℝ, c ≠ 0 ∧
      (c • r) ⬝ᵥ (c • r) = 1 := fun r hr ↦ by
    have h1 : 0 < r ⬝ᵥ r := by
      obtain ⟨s, hs⟩ := Function.ne_iff.1 hr
      exact sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨s, mem_univ s, mul_self_pos.2 hs⟩
    refine ⟨(√(r ⬝ᵥ r))⁻¹, inv_ne_zero (Real.sqrt_ne_zero'.2 h1), ?_⟩
    rw [dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul, ← mul_inv,
      Real.mul_self_sqrt h1.le, inv_mul_cancel₀ h1.ne']
  obtain ⟨c, hc, hc1⟩ := hnorm r hr0
  obtain ⟨c', hc', hc1'⟩ := hnorm rγ hrγ0
  have hH := isHermitian_pottsMatrix (M := M) (1 : Fin d → K) α β
  have hHγ := isHermitian_pottsMatrix (M := M) γ α β
  have hup := hH.trace_mul_exp_le isHermitian_globalSum globalSum_mul_self hq
    (pottsMatrix_mul_globalSum 1 α β) (r := c • r)
    (by rw [mulVec_smul, globalSum_mulVec_of_invariant hr, smul_comm]) hc1 (lam := lam) (g := g)
    (by rw [mulVec_smul, hX, smul_comm]) (fun u x hu hx hlt ↦ by
      obtain ⟨c₁, h1⟩ := huniq u x (invariant_of_globalSum hu) hx hlt
      exact ⟨c₁ * c⁻¹, by rw [h1, smul_smul, inv_mul_cancel_right₀ hc]⟩) hk
  have hlow := hHγ.le_trace_mul_exp isHermitian_globalSum globalSum_mul_self hq (r := c' • rγ)
    (by rw [mulVec_smul, globalSum_mulVec_of_invariant hrγ, smul_comm]) hc1' (lam := lamγ)
    (by rw [mulVec_smul, hXγ, smul_comm]) k
  -- the full trace
  have hfull : Real.exp (k * lam) ≤
      (NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace := by
    have h1 := hH.le_trace_mul_exp (P := 1) (q := 1) isHermitian_one
      (by rw [mul_one, one_smul]) one_pos (r := c • r) (by rw [one_mulVec, one_smul]) hc1
      (lam := lam) (by rw [mulVec_smul, hX, smul_comm]) k
    rwa [one_mul, one_mul] at h1
  -- the limit
  have hlim := ((tendsto_sum_slitSum (M := M) (1 : Fin d → K) α β k).sub
    (tendsto_sum_slitSum (M := M) γ α β k)).div (tendsto_trace_one (M := M) (1 : Fin d → K) α β k)
      (trace_exp_pottsMatrix_pos (M := M) (1 : Fin d → K) α β k).ne'
  have hbound : ((globalSum d M K * NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) 1 α β)).trace -
      (globalSum d M K * NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) γ α β)).trace) /
        (NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace ≤
      Fintype.card K * (1 + (Fintype.card K : ℝ) ^ (M ^ d) * Real.exp (-(k * g)) -
          Real.exp (-(k * |lam - lamγ|))) := by
    have hZ := trace_exp_pottsMatrix_pos (M := M) (1 : Fin d → K) α β k
    have hcard : (Fintype.card ((Fin d → ZMod M) → K) : ℝ) = (Fintype.card K : ℝ) ^ (M ^ d) := by
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      push_cast
      rfl
    have h1 : Real.exp (k * (lam - g)) = Real.exp (k * lam) * Real.exp (-(k * g)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h2 : Real.exp (k * lam) * Real.exp (-(k * |lam - lamγ|)) ≤ Real.exp (k * lamγ) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (le_abs_self (lam - lamγ)) hk
      linarith
    have h3 : Real.exp (-(k * |lam - lamγ|)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hk (abs_nonneg _)))
    have h4 : 0 ≤ (Fintype.card K : ℝ) ^ (M ^ d) * Real.exp (-(k * g)) := by positivity
    rw [hcard, h1] at hup
    rw [div_le_iff₀ hZ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hfull (mul_nonneg hq.le (by linarith)))
    have h5 := mul_le_mul_of_nonneg_left h2 hq.le
    nlinarith
  filter_upwards [hlim.eventually (gt_mem_nhds (lt_of_le_of_lt hbound (lt_add_of_pos_right _ hε)))]
    with m hm
  refine (prob_mono hq hα hβ (by positivity) fun O h ↦ slitSpins_eq_empty (γ := γ) hγ h).trans
    ((prob_noSpins_le γ hα hβ (by positivity)).trans hm.le)

end LGT.SpaceTime

end
