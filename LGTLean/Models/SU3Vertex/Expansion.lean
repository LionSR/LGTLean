/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.Invariant
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Harmonic representatives and naive kets

The weight of a polynomial at a trivalent `SU(3)` vertex records the numbers `p_I`, `q_I` of bosons
of each species on each leg. A function `T_s^k F(N)` of the pairings of definite weight agrees,
modulo the ideal of the traces, with a harmonic function of the same kind, and with a combination
of the naive kets with these labels.

## Main results

* `LGT.SU3Vertex.ket_mem_harmonic`, `LGT.SU3Vertex.ket_sub_mem` — a naive ket is harmonic, and
  agrees with a product of pairings and determinants modulo the ideal of the traces.
* `LGT.SU3Vertex.exists_harmonic_sub_mem` — the harmonic representative.
* `LGT.SU3Vertex.exists_sector_sub_mem` — the expansion in naive kets.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT

namespace SU3Vertex

/-! ### Naive kets -/

/-- The product of pairings and determinants that corresponds to a naive ket. -/
def ketProduct (n : Fin 3 → Fin 3 → ℕ) (s : Bool) (t : ℕ) : Fock :=
  pair false 0 1 ^ n 0 1 * (pair false 1 2 ^ n 1 2 * (pair false 2 0 ^ n 2 0 *
    (pair false 1 0 ^ n 1 0 * (pair false 2 1 ^ n 2 1 * (pair false 0 2 ^ n 0 2 *
      (triple s ^ t * 1))))))

theorem linkCreate_pow_mem_harmonic (I J : Fin 3) (m : ℕ) {p : Fock} (hp : p ∈ harmonic) :
    (linkCreate I J ^ m) p ∈ harmonic := by
  induction m with
  | zero => simpa using hp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact linkCreate_mem_harmonic I J ih

theorem linkCreate_pow_sub_mem (I J : Fin 3) (m : ℕ) {p q : Fock} (h : p - q ∈ traceIdeal) :
    (linkCreate I J ^ m) p - pair false I J ^ m * q ∈ traceIdeal := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
    exact linkCreate_sub_mem_of_sub_mem I J ih

theorem one_mem_harmonic : (1 : Fock) ∈ harmonic := by
  rw [mem_harmonic]
  intro I
  simp [trace_apply]

theorem tripleCreate_pow_mem_harmonic (s : Bool) (m : ℕ) {p : Fock} (hp : p ∈ harmonic) :
    (tripleCreate s ^ m) p ∈ harmonic := by
  induction m with
  | zero => simpa using hp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact tripleCreate_mem_harmonic s ih

theorem tripleCreate_pow_sub_mem (s : Bool) (m : ℕ) {p q : Fock} (h : p - q ∈ traceIdeal) :
    (tripleCreate s ^ m) p - triple s ^ m * q ∈ traceIdeal := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
    exact tripleCreate_sub_mem_of_sub_mem s ih

theorem ket_mem_harmonic (n : Fin 3 → Fin 3 → ℕ) (s : Bool) (t : ℕ) : ket n s t ∈ harmonic := by
  simp only [ket, mul_apply_eq_comp]
  exact linkCreate_pow_mem_harmonic _ _ _ <| linkCreate_pow_mem_harmonic _ _ _ <|
    linkCreate_pow_mem_harmonic _ _ _ <| linkCreate_pow_mem_harmonic _ _ _ <|
    linkCreate_pow_mem_harmonic _ _ _ <| linkCreate_pow_mem_harmonic _ _ _ <|
    tripleCreate_pow_mem_harmonic _ _ one_mem_harmonic

theorem ket_sub_mem (n : Fin 3 → Fin 3 → ℕ) (s : Bool) (t : ℕ) :
    ket n s t - ketProduct n s t ∈ traceIdeal := by
  simp only [ket, mul_apply_eq_comp, ketProduct]
  exact linkCreate_pow_sub_mem _ _ _ <| linkCreate_pow_sub_mem _ _ _ <|
    linkCreate_pow_sub_mem _ _ _ <| linkCreate_pow_sub_mem _ _ _ <|
    linkCreate_pow_sub_mem _ _ _ <| linkCreate_pow_sub_mem _ _ _ <|
    tripleCreate_pow_sub_mem _ _ (by rw [sub_self]; exact zero_mem _)

theorem sector_le_harmonic (w : Bool × Fin 3 → ℕ) : sector w ≤ harmonic :=
  Submodule.span_le.mpr fun _ ⟨n, s, t, _, h⟩ ↦ h ▸ ket_mem_harmonic n s t

/-! ### Weights -/

/-- The weight of a mode: one boson of its species on its leg. -/
def wt (m : Mode) : Bool × Fin 3 → ℕ := Pi.single (m.1, m.2.1) 1

theorem isWeightedHomogeneous_X_mul_pderiv {i j : Mode} (hij : wt i = wt j) {p : Fock}
    {w : Bool × Fin 3 → ℕ} (hp : IsWeightedHomogeneous wt p w) :
    IsWeightedHomogeneous wt (X i * pderiv j p) w := by
  rw [p.as_sum, map_sum, Finset.mul_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun α hα ↦ ?_
  rw [pderiv_monomial, X, monomial_mul_monomial, one_mul]
  by_cases h0 : α j = 0
  · rw [h0, Nat.cast_zero, mul_zero, monomial_zero]
    exact isWeightedHomogeneous_zero _ _ _
  · refine isWeightedHomogeneous_monomial _ _ _ ?_
    have h1 : α - Finsupp.single j 1 + Finsupp.single j 1 = α :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h0))
    have h2 := congrArg (Finsupp.weight wt) h1
    rw [map_add, Finsupp.weight_single, hp (mem_support_iff.mp hα)] at h2
    rw [map_add, Finsupp.weight_single, hij, add_comm, h2]

theorem isWeightedHomogeneous_pair_mul_trace (I : Fin 3) {p : Fock} {w : Bool × Fin 3 → ℕ}
    (hp : IsWeightedHomogeneous wt p w) :
    IsWeightedHomogeneous wt (pair false I I * trace I p) w := by
  rw [trace_apply, pair, Finset.sum_mul]
  refine IsWeightedHomogeneous.sum _ _ _ fun c _ ↦ ?_
  rw [Finset.mul_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d _ ↦ ?_
  have h := isWeightedHomogeneous_X_mul_pderiv (i := (false, I, c)) (j := (false, I, d)) rfl
    (isWeightedHomogeneous_X_mul_pderiv (i := (true, I, c)) (j := (true, I, d)) rfl hp)
  have h' := pderiv_not_X true I d I c (pderiv (true, I, d) p)
  rw [Bool.not_true] at h'
  rwa [h', ← mul_assoc] at h

theorem isWeightedHomogeneous_triple_mul_tripleDeriv (s : Bool) {p : Fock} {w : Bool × Fin 3 → ℕ}
    (hp : IsWeightedHomogeneous wt p w) :
    IsWeightedHomogeneous wt (triple s * tripleDeriv s p) w := by
  have hX : ∀ (I J c d : Fin 3) (q : Fock), I ≠ J →
      pderiv (s, I, c) (X (s, J, d) * q) = X (s, J, d) * pderiv (s, I, c) q := fun I J c d q h ↦ by
    rw [Derivation.leibniz, pderiv_X_eq, ite_eq_right (by simp [h]), smul_zero, add_zero,
      smul_eq_mul]
  rw [triple, tripleDeriv, Finset.sum_mul]
  refine IsWeightedHomogeneous.sum _ _ _ fun τ _ ↦ ?_
  rw [Finset.mul_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun ρ _ ↦ ?_
  have h := isWeightedHomogeneous_X_mul_pderiv (i := (s, 0, τ 0)) (j := (s, 0, ρ 0)) rfl
    (isWeightedHomogeneous_X_mul_pderiv (i := (s, 1, τ 1)) (j := (s, 1, ρ 1)) rfl
      (isWeightedHomogeneous_X_mul_pderiv (i := (s, 2, τ 2)) (j := (s, 2, ρ 2)) rfl hp))
  rw [hX 1 2 _ _ _ (by decide), hX 0 1 _ _ _ (by decide), hX 0 2 _ _ _ (by decide)] at h
  rw [smul_mul_smul_comm, smul_eq_C_mul]
  refine IsWeightedHomogeneous.C_mul ?_ _
  convert h using 1
  ring

theorem weightedHomogeneousSubmodule_le (w : Bool × Fin 3 → ℕ) :
    weightedHomogeneousSubmodule ℂ wt w ≤ restrictTotalDegree Mode ℂ (∑ x, w x) := by
  intro p hp
  rw [mem_restrictTotalDegree]
  refine Finset.sup_le fun α hα ↦ ?_
  have h := hp (mem_support_iff.mp hα)
  have h1 : ∀ x, w x = ∑ m, α m * wt m x := fun x ↦ by
    rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_apply]
    rfl
  simp only [h1]
  rw [Finset.sum_comm, Finsupp.sum_fintype _ _ (by simp)]
  exact (Finset.sum_congr rfl fun m _ ↦ by rw [← Finset.mul_sum]; simp [wt]).le

instance finiteDimensional_weight (w : Bool × Fin 3 → ℕ) :
    FiniteDimensional ℂ (weightedHomogeneousSubmodule ℂ wt w : Submodule ℂ Fock) :=
  Submodule.finiteDimensional_of_le (weightedHomogeneousSubmodule_le w)

/-! ### Harmonic representatives -/

/-- **The harmonic representative.** -/
theorem exists_harmonic_sub_mem {s : Bool} {k : ℕ} {w : Bool × Fin 3 → ℕ} {u : Fock}
    (hu : u ∈ pairFunctions s k) (hw : IsWeightedHomogeneous wt u w) :
    ∃ h ∈ pairFunctions s k, IsWeightedHomogeneous wt h w ∧ h ∈ harmonic ∧
      u - h ∈ traceIdeal := by
  let V : Submodule ℂ Fock := weightedHomogeneousSubmodule ℂ wt w ⊓
    (pairFunctions s k ⊓ traceIdeal.restrictScalars ℂ)
  have : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le inf_le_left
  let y : Fock := V.starProjection u
  have hy : y ∈ V := V.starProjection_apply_mem u
  have hh : IsWeightedHomogeneous wt (u - y) w := hw.sub hy.1
  have hh' : u - y ∈ pairFunctions s k := sub_mem hu hy.2.1
  refine ⟨u - y, hh', hh, mem_harmonic.mpr fun I ↦ ?_, by rw [sub_sub_cancel]; exact hy.2.2⟩
  have hz : pair false I I * trace I (u - y) ∈ V :=
    ⟨isWeightedHomogeneous_pair_mul_trace I hh,
      pair_mul_mem_pairFunctions I (trace_mem_pairFunctions I hh'), pair_mul_mem I _⟩
  have := V.sub_starProjection_mem_orthogonal u _ hz
  rw [inner_pair_mul] at this
  exact inner_self_eq_zero.mp this

/-! ### Expansion in naive kets -/

theorem isWeightedHomogeneous_pair (I J : Fin 3) :
    IsWeightedHomogeneous wt (pair false I J) (Pi.single (false, I) 1 + Pi.single (true, J) 1) :=
  IsWeightedHomogeneous.sum _ _ _ fun c _ ↦
    (isWeightedHomogeneous_X ℂ wt (false, I, c)).mul (isWeightedHomogeneous_X ℂ wt (true, J, c))

theorem isWeightedHomogeneous_triple (s : Bool) : IsWeightedHomogeneous wt (triple s)
    (Pi.single (s, 0) 1 + (Pi.single (s, 1) 1 + Pi.single (s, 2) 1)) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun τ _ ↦ ?_
  rw [smul_eq_C_mul]
  exact IsWeightedHomogeneous.C_mul ((isWeightedHomogeneous_X ℂ wt (s, 0, τ 0)).mul
    ((isWeightedHomogeneous_X ℂ wt (s, 1, τ 1)).mul (isWeightedHomogeneous_X ℂ wt (s, 2, τ 2)))) _

/-- The product of a naive ket has the labels of the ket as its weight. -/
theorem isWeightedHomogeneous_ketProduct (n : Fin 3 → Fin 3 → ℕ) (s : Bool) (t : ℕ) :
    IsWeightedHomogeneous wt (ketProduct n s t) (label n s t) := by
  have h := ((isWeightedHomogeneous_pair 0 1).pow (n 0 1)).mul
    (((isWeightedHomogeneous_pair 1 2).pow (n 1 2)).mul
    (((isWeightedHomogeneous_pair 2 0).pow (n 2 0)).mul
    (((isWeightedHomogeneous_pair 1 0).pow (n 1 0)).mul
    (((isWeightedHomogeneous_pair 2 1).pow (n 2 1)).mul
    (((isWeightedHomogeneous_pair 0 2).pow (n 0 2)).mul
    (((isWeightedHomogeneous_triple s).pow t).mul (isWeightedHomogeneous_one ℂ wt)))))))
  refine Eq.subst (motive := fun w ↦ IsWeightedHomogeneous wt _ w) ?_ h
  have he : ∀ I : Fin 3, Finset.univ.erase I = if I = 0 then {1, 2} else if I = 1 then {0, 2}
      else {0, 1} := by decide
  funext ⟨r, I⟩
  cases s <;> cases r <;> fin_cases I <;> simp [label, he] <;> ring

/-- A monomial in the pairings of a species, times a power of its determinant, is in the ideal
of the traces or is the product of a naive ket. -/
theorem pairEval_monomial (s : Bool) (k : ℕ) (m : Fin 3 × Fin 3 →₀ ℕ) :
    triple s ^ k * pairEval s (monomial m 1) ∈ traceIdeal ∨
      ∃ n, triple s ^ k * pairEval s (monomial m 1) = ketProduct n s k := by
  have hm : pairEval s (monomial m 1) = ∏ I, ∏ J, pair s I J ^ m (I, J) := by
    rw [pairEval, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp),
      Fintype.prod_prod_type]
  by_cases h : ∃ I, m (I, I) ≠ 0
  · left
    obtain ⟨I, hI⟩ := h
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hI
    rw [hm]
    refine Ideal.mul_mem_left _ _ ?_
    refine Ideal.mem_of_dvd _ ?_ (pair_mul_mem I 1)
    rw [mul_one]
    refine Dvd.dvd.trans ?_ (Finset.dvd_prod_of_mem (fun I ↦ ∏ J, pair s I J ^ m (I, J))
      (Finset.mem_univ I))
    refine Dvd.dvd.trans ?_ (Finset.dvd_prod_of_mem (fun J ↦ pair s I J ^ m (I, J))
      (Finset.mem_univ I))
    have : pair false I I = pair s I I := by
      cases s
      · rfl
      · exact pair_comm _ _ _
    rw [this, hj]
    exact dvd_pow_self _ (Nat.succ_ne_zero _)
  · right
    push Not at h
    rw [hm]
    cases s
    · refine ⟨fun I J ↦ m (I, J), ?_⟩
      simp only [Fin.prod_univ_three, h, pow_zero, ketProduct]
      ring
    · refine ⟨fun I J ↦ m (J, I), ?_⟩
      simp only [Fin.prod_univ_three, h, pow_zero, ketProduct, pair_comm true, Bool.not_true]
      ring

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
/-- **The expansion in naive kets**, modulo the ideal of the traces. -/
theorem exists_sector_sub_mem {s : Bool} {k : ℕ} {w : Bool × Fin 3 → ℕ} {u : Fock}
    (hu : u ∈ pairFunctions s k) (hw : IsWeightedHomogeneous wt u w) :
    ∃ v ∈ sector w, u - v ∈ traceIdeal := by
  classical
  obtain ⟨F, rfl⟩ := mem_pairFunctions.mp hu
  suffices H : ∀ F, ∃ v ∈ sector w,
      weightedHomogeneousComponent wt w (triple s ^ k * pairEval s F) - v ∈ traceIdeal by
    simpa only [hw.weightedHomogeneousComponent_same] using H F
  clear hw hu F
  intro F
  induction F using MvPolynomial.induction_on' with
  | add F G hF hG =>
    obtain ⟨v, hv, hv'⟩ := hF
    obtain ⟨v₁, hv₁, hv₁'⟩ := hG
    refine ⟨v + v₁, add_mem hv hv₁, ?_⟩
    rw [map_add, mul_add, map_add, add_sub_add_comm]
    exact add_mem hv' hv₁'
  | monomial m a =>
    have ha : triple s ^ k * pairEval s (monomial m a) =
        a • (triple s ^ k * pairEval s (monomial m 1)) := by
      rw [← mul_smul_comm, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
    rw [ha, map_smul]
    suffices H : ∃ v ∈ sector w,
        weightedHomogeneousComponent wt w (triple s ^ k * pairEval s (monomial m 1)) - v ∈
          traceIdeal by
      obtain ⟨v, hv, hv'⟩ := H
      refine ⟨a • v, Submodule.smul_mem _ _ hv, ?_⟩
      rw [← smul_sub]
      exact Submodule.smul_of_tower_mem _ _ hv'
    rcases pairEval_monomial s k m with h | ⟨n, h⟩
    · refine ⟨0, zero_mem _, ?_⟩
      rw [sub_zero]
      refine weightedHomogeneousComponent_mem_of_mem ℂ wt ?_ h w
      exact Ideal.homogeneous_span _ _ fun _ ⟨I, hI⟩ ↦ hI ▸ ⟨_, isWeightedHomogeneous_pair I I⟩
    · rw [h]
      by_cases hl : label n s k = w
      · refine ⟨ket n s k, Submodule.subset_span ⟨n, s, k, hl, rfl⟩, ?_⟩
        rw [weightedHomogeneousComponent_eq_self (hl ▸ isWeightedHomogeneous_ketProduct n s k),
          ← neg_sub]
        exact neg_mem (ket_sub_mem n s k)
      · refine ⟨0, zero_mem _, ?_⟩
        rw [(isWeightedHomogeneous_ketProduct n s k).weightedHomogeneousComponent_ne w
          (Ne.symm hl), sub_zero]
        exact zero_mem _

end SU3Vertex

end LGT
