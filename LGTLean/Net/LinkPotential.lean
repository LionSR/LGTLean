/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PositiveEigenvector

/-!
# Means over single links and a potential

On the real functions of the configurations `h : E → G`, `E` and `G` finite sets, let

`K = a Σ_e P_e + U`, `a > 0`,

`P_e` the mean over the values of the link `e` and `U` a function.

* `LGT.LinkPotential.exists_isTop`: `K` has a positive eigenvector.
* `LGT.LinkPotential.IsTop.le_of_op_le`, `LGT.LinkPotential.IsTop.ge_of_le_op`: if `Φ > 0` and
  `K Φ ≤ μ Φ`, its eigenvalue is at most `μ`; and if `μ Φ ≤ K Φ` it is at least `μ`. So pointwise
  estimates with one positive function bound the eigenvalue on both sides.
* `LGT.LinkPotential.IsTop.tile`: **disjoint blocks of links.** If `E` contains `|T|` disjoint
  copies of `E'` and `U` is, up to `C`, the sum of the potentials `U'` of the copies, then

  `|T| l' + a (|E| - |T| |E'|) ≤ l ≤ |T| l' + a (|E| - |T| |E'|) + C`.

  The positive function is the product of those of the blocks.

The file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Function

noncomputable section

namespace LGT.LinkPotential

variable {G E : Type*} [Fintype G] [Fintype E] [DecidableEq E]

/-- The exchange of the value of a link with a new one. -/
def swapLink (e : E) : (E → G) × G ≃ (E → G) × G where
  toFun q := (update q.1 e q.2, q.1 e)
  invFun q := (update q.1 e q.2, q.1 e)
  left_inv q := by simp
  right_inv q := by simp

theorem sum_update {M : Type*} [AddCommMonoid M] (e : E) (F : (E → G) → (E → G) → M) :
    ∑ g, ∑ h : G, F g (update g e h) = ∑ g, ∑ h : G, F (update g e h) g := by
  classical
  rw [← Fintype.sum_prod_type' (f := fun g h ↦ F g (update g e h)),
    ← Fintype.sum_prod_type' (f := fun g h ↦ F (update g e h) g)]
  refine Fintype.sum_equiv (swapLink e) _ _ fun q ↦ ?_
  simp [swapLink]

/-- The mean over the values of one link. -/
def mean (e : E) (f : (E → G) → ℝ) (h : E → G) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ g, f (update h e g)

/-- The operator `a Σ_e P_e + U`. -/
def op (a : ℝ) (U : (E → G) → ℝ) (f : (E → G) → ℝ) (h : E → G) : ℝ :=
  a * ∑ e, mean e f h + U h * f h

/-- `φ` is a positive eigenvector with the eigenvalue `l`. -/
structure IsTop (a : ℝ) (U : (E → G) → ℝ) (l : ℝ) (φ : (E → G) → ℝ) : Prop where
  pos : ∀ h, 0 < φ h
  op_eq : ∀ h, op a U φ h = l * φ h

theorem sum_mul_mean (e : E) (f f' : (E → G) → ℝ) :
    ∑ h, f h * mean e f' h = ∑ h, f' h * mean e f h := by
  simp only [mean, mul_sum]
  rw [sum_update e fun h h' ↦ f h * ((Fintype.card G : ℝ)⁻¹ * f' h')]
  exact sum_congr rfl fun h _ ↦ sum_congr rfl fun g _ ↦ by ring

/-- **The operator is symmetric.** -/
theorem sum_mul_op (a : ℝ) (U f f' : (E → G) → ℝ) :
    ∑ h, f h * op a U f' h = ∑ h, f' h * op a U f h := by
  have h1 : ∀ f f' : (E → G) → ℝ, ∑ h, f h * op a U f' h =
      a * ∑ e, ∑ h, f h * mean e f' h + ∑ h, U h * (f h * f' h) := fun f f' ↦ by
    rw [sum_comm, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [op, ← mul_sum]
    ring
  rw [h1, h1]
  simp only [sum_mul_mean _ f f', mul_comm (f _) (f' _)]

/-- **A positive eigenvector.** -/
theorem exists_isTop [Nonempty G] {a : ℝ} (ha : 0 < a) (U : (E → G) → ℝ) :
    ∃ l φ, IsTop a U l φ := by
  classical
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  set M : Matrix (E → G) (E → G) ℝ := .of fun h h' ↦
    a * ∑ e, (Fintype.card G : ℝ)⁻¹ * ∑ g, (if update h e g = h' then 1 else 0) +
      if h = h' then U h else 0 with hMd
  have hmul : ∀ f h, (Matrix.mulVec M f) h = op a U f h := fun f h ↦ by
    simp only [Matrix.mulVec, dotProduct, hMd, Matrix.of_apply, add_mul, sum_add_distrib, op, mean,
      ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    congr 1
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun g _ ↦ ?_
    rw [sum_eq_single (update h e g) (fun h' _ hne ↦ by rw [ite_eq_right hne.symm]; ring)
      fun h ↦ absurd (mem_univ _) h, ite_eq_left rfl]
    ring
  have hoff : ∀ h h', h ≠ h' → M h h' =
      a * ∑ e, (Fintype.card G : ℝ)⁻¹ * ∑ g, (if update h e g = h' then 1 else 0) :=
    fun h h' hne ↦ by
      rw [hMd, Matrix.of_apply, ite_eq_right hne, add_zero]
  have hM : M.IsHermitian := by
    ext h h'
    rw [Matrix.conjTranspose_apply, star_trivial]
    have h1 := sum_mul_op a U (Pi.single h' 1) (Pi.single h 1)
    simp only [← hmul, Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply, ite_mul,
      one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at h1
    exact h1
  obtain ⟨l, φ, hφ, h1⟩ := PositiveEigenvector.exists_pos hM
    (fun h h' hne ↦ by
      rw [hoff h h' hne]
      refine mul_nonneg ha.le (sum_nonneg fun e _ ↦ mul_nonneg (by positivity)
        (sum_nonneg fun g _ ↦ by split_ifs <;> norm_num)))
    (fun Z hZ hcl ↦ by
      -- one link after the other
      have hstep : ∀ h ∈ Z, ∀ e g, update h e g ∈ Z := fun h hh e g ↦ by
        by_cases hne : h = update h e g
        · rwa [← hne]
        refine hcl h hh _ hne ?_
        rw [hoff _ _ hne]
        refine mul_pos ha (sum_pos' (fun e _ ↦ mul_nonneg (by positivity)
          (sum_nonneg fun g _ ↦ by split_ifs <;> norm_num)) ⟨e, mem_univ e, mul_pos (by positivity)
            (sum_pos' (fun g _ ↦ by split_ifs <;> norm_num) ⟨g, mem_univ g, ?_⟩)⟩)
        rw [ite_eq_left rfl]
        exact one_pos
      obtain ⟨h₀, h0⟩ := hZ
      refine Set.eq_univ_of_forall fun h ↦ ?_
      have h2 : ∀ s : Finset E, (fun e ↦ if e ∈ s then h e else h₀ e) ∈ Z := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simpa using h0
        | insert e s he ih =>
          convert hstep _ ih e (h e) using 1
          funext e'
          by_cases h3 : e' = e
          · subst h3; simp
          · simp [h3]
      simpa using h2 univ)
  exact ⟨l, φ, hφ, fun h ↦ by rw [← hmul, h1]; rfl⟩

namespace IsTop

variable {a l μ : ℝ} {U φ Φ : (E → G) → ℝ}

theorem sum_mul_eq (hφ : IsTop a U l φ) (Φ : (E → G) → ℝ) :
    ∑ h, φ h * op a U Φ h = l * ∑ h, φ h * Φ h := by
  rw [sum_mul_op, mul_sum]
  exact sum_congr rfl fun h _ ↦ by rw [hφ.op_eq]; ring

/-- A bound of the eigenvalue from below. -/
theorem ge_of_le_op (hφ : IsTop a U l φ) (hΦ : ∀ h, 0 ≤ Φ h) (hΦ0 : ∃ h, Φ h ≠ 0)
    (h : ∀ h, μ * Φ h ≤ op a U Φ h) : μ ≤ l := by
  obtain ⟨h₀, h0⟩ := hΦ0
  have hs : 0 < ∑ h, φ h * Φ h := sum_pos' (fun h _ ↦ mul_nonneg (hφ.pos h).le (hΦ h))
    ⟨h₀, mem_univ _, mul_pos (hφ.pos _) ((hΦ _).lt_of_ne' h0)⟩
  refine le_of_mul_le_mul_right ?_ hs
  rw [← hφ.sum_mul_eq, mul_sum]
  exact sum_le_sum fun h' _ ↦ by nlinarith [mul_le_mul_of_nonneg_left (h h') (hφ.pos h').le]

/-- A bound of the eigenvalue from above. -/
theorem le_of_op_le [Nonempty G] (hφ : IsTop a U l φ) (hΦ : ∀ h, 0 < Φ h)
    (h : ∀ h, op a U Φ h ≤ μ * Φ h) : l ≤ μ := by
  have hs : 0 < ∑ h, φ h * Φ h := sum_pos (fun h _ ↦ mul_pos (hφ.pos h) (hΦ h)) univ_nonempty
  refine le_of_mul_le_mul_right ?_ hs
  rw [← hφ.sum_mul_eq, mul_sum]
  exact sum_le_sum fun h' _ ↦ by nlinarith [mul_le_mul_of_nonneg_left (h h') (hφ.pos h').le]

/-- The eigenvalue is unique. -/
theorem unique [Nonempty G] {l' : ℝ} {φ' : (E → G) → ℝ} (hφ : IsTop a U l φ)
    (hφ' : IsTop a U l' φ') : l = l' :=
  le_antisymm (hφ.le_of_op_le hφ'.pos fun h ↦ (hφ'.op_eq h).le)
    (hφ'.le_of_op_le hφ.pos fun h ↦ (hφ.op_eq h).le)

/-- A nonnegative eigenvector with a zero vanishes: the zero spreads along single links. -/
theorem _root_.LGT.LinkPotential.eq_zero_of_nonneg [Nonempty G] {l : ℝ} {f : (E → G) → ℝ}
    (ha : 0 < a) (hf : ∀ h, op a U f h = l * f h) (h0 : ∀ h, 0 ≤ f h) {h₀ : E → G} (hz : f h₀ = 0) :
    f = 0 := by
  classical
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hstep : ∀ h, f h = 0 → ∀ e g, f (update h e g) = 0 := fun h hh e g ↦ by
    have h1 := hf h
    rw [op, hh, mul_zero, mul_zero, add_zero, mul_eq_zero, or_iff_right ha.ne'] at h1
    have h2 := (sum_eq_zero_iff_of_nonneg fun e _ ↦ mul_nonneg (inv_pos.2 hq).le
      (sum_nonneg fun g _ ↦ h0 (update h e g))).1 h1 e (mem_univ e)
    have h3 := (mul_eq_zero.1 h2).resolve_left (inv_pos.2 hq).ne'
    exact (sum_eq_zero_iff_of_nonneg fun g _ ↦ h0 (update h e g)).1 h3 g (mem_univ g)
  funext h
  have h2 : ∀ s : Finset E, f (fun e ↦ if e ∈ s then h e else h₀ e) = 0 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | insert e s he ih =>
      convert hstep _ ih e (h e) using 2
      funext e'
      by_cases h3 : e' = e
      · subst h3; simp
      · simp [h3]
  simpa using h2 univ

/-- **The eigenvalue with a positive eigenvector is simple.** -/
theorem eq_mul [Nonempty G] (hφ : IsTop a U l φ) (ha : 0 < a) {f : (E → G) → ℝ}
    (hf : ∀ h, op a U f h = l * f h) : ∃ c : ℝ, ∀ h, f h = c * φ h := by
  classical
  obtain ⟨h₀, hmin⟩ := Finite.exists_min fun h ↦ f h / φ h
  refine ⟨f h₀ / φ h₀, fun h ↦ ?_⟩
  have h1 : (fun h ↦ f h - f h₀ / φ h₀ * φ h) = 0 :=
    eq_zero_of_nonneg (U := U) (l := l) ha (fun h ↦ by
      have h2 := hf h
      have h3 := hφ.op_eq h
      have h4 : ∀ e, mean e (fun h ↦ f h - f h₀ / φ h₀ * φ h) h =
          mean e f h - f h₀ / φ h₀ * mean e φ h := fun e ↦ by
        simp only [mean, sum_sub_distrib, ← mul_sum]
        ring
      rw [op] at h2 h3 ⊢
      simp only [h4, sum_sub_distrib, ← mul_sum]
      linear_combination h2 - f h₀ / φ h₀ * h3)
      (fun h ↦ sub_nonneg.2 ((le_div_iff₀ (hφ.pos h)).1 (hmin h))) (h₀ := h₀)
      (by rw [div_mul_cancel₀ _ (hφ.pos h₀).ne', sub_self])
  exact sub_eq_zero.1 (congrFun h1 h)

/-- **Disjoint blocks of links.** -/
theorem tile [Nonempty G] {T E' : Type*} [Fintype T] [Fintype E'] [DecidableEq E']
    (hφ : IsTop a U l φ) {U' φ' : (E' → G) → ℝ} {l' C : ℝ} (hφ' : IsTop a U' l' φ')
    {j : T × E' → E} (hj : Injective j)
    (h1 : ∀ h, ∑ t, U' (fun e ↦ h (j (t, e))) ≤ U h)
    (h2 : ∀ h, U h ≤ ∑ t, U' (fun e ↦ h (j (t, e))) + C) :
    Fintype.card T * l' + a * (Fintype.card E - Fintype.card T * Fintype.card E') ≤ l ∧
      l ≤ Fintype.card T * l' + a * (Fintype.card E - Fintype.card T * Fintype.card E') + C := by
  classical
  have hq : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set Φ : (E → G) → ℝ := fun h ↦ ∏ t, φ' fun e ↦ h (j (t, e)) with hΦ
  have hpos : ∀ h, 0 < Φ h := fun h ↦ prod_pos fun t _ ↦ hφ'.pos _
  -- a link outside the blocks
  have hout : ∀ e ∉ univ.map ⟨j, hj⟩, ∀ h, mean e Φ h = Φ h := fun e he h ↦ by
    have h3 : ∀ g, Φ (update h e g) = Φ h := fun g ↦ prod_congr rfl fun t _ ↦ by
      congr 1
      funext e'
      exact update_of_ne (fun h4 ↦ he (mem_map.2 ⟨(t, e'), mem_univ _, h4⟩)) _ _
    rw [mean, sum_congr rfl fun g _ ↦ h3 g, sum_const, card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ hq]
  -- a link in a block
  have hin : ∀ t e h, mean (j (t, e)) Φ h =
      mean e φ' (fun e ↦ h (j (t, e))) * ∏ s ∈ univ.erase t, φ' fun e ↦ h (j (s, e)) :=
    fun t e h ↦ by
      have h3 : ∀ g, Φ (update h (j (t, e)) g) = φ' (update (fun e ↦ h (j (t, e))) e g) *
          ∏ s ∈ univ.erase t, φ' fun e ↦ h (j (s, e)) := fun g ↦ by
        simp only [hΦ]
        rw [← mul_prod_erase univ _ (mem_univ t)]
        congr 1
        · congr 1
          funext e'
          by_cases h4 : e' = e
          · subst h4; simp
          · rw [update_of_ne h4, update_of_ne fun h5 ↦ h4 (congrArg Prod.snd (hj h5))]
        · refine prod_congr rfl fun s hs ↦ ?_
          congr 1
          funext e'
          exact update_of_ne (fun h5 ↦ ne_of_mem_erase hs (congrArg Prod.fst (hj h5))) _ _
      rw [mean, sum_congr rfl fun g _ ↦ h3 g, ← sum_mul, mean, mul_assoc]
  have hop : ∀ h, op a U Φ h = (Fintype.card T * l' +
      a * (Fintype.card E - Fintype.card T * Fintype.card E') +
        (U h - ∑ t, U' fun e ↦ h (j (t, e)))) * Φ h := fun h ↦ by
    have h3 : ∑ e, mean e Φ h = ∑ t, ∑ e, mean (j (t, e)) Φ h +
        (Fintype.card E - Fintype.card T * Fintype.card E') * Φ h := by
      rw [← sum_add_sum_compl (univ.map ⟨j, hj⟩), sum_map, Fintype.sum_prod_type]
      congr 1
      rw [sum_congr rfl fun e he ↦ hout e (mem_compl.1 he) h, sum_const, nsmul_eq_mul, card_compl,
        card_map, card_univ, Fintype.card_prod, Nat.cast_sub, Nat.cast_mul]
      rw [← Fintype.card_prod]
      exact Fintype.card_le_of_injective j hj
    have h4 : ∀ t, a * ∑ e, mean (j (t, e)) Φ h = (l' - U' fun e ↦ h (j (t, e))) * Φ h :=
      fun t ↦ by
        have h5 := hφ'.op_eq fun e ↦ h (j (t, e))
        have h6 : Φ h = φ' (fun e ↦ h (j (t, e))) *
          ∏ s ∈ univ.erase t, φ' fun e ↦ h (j (s, e)) := (mul_prod_erase univ _ (mem_univ t)).symm
        rw [sum_congr rfl fun e _ ↦ hin t e h, ← sum_mul, h6, ← mul_assoc, ← mul_assoc]
        congr 1
        rw [op] at h5
        linarith
    rw [op, h3, mul_add, mul_sum, sum_congr rfl fun t _ ↦ h4 t, ← sum_mul, sum_sub_distrib,
      sum_const, card_univ, nsmul_eq_mul]
    ring
  constructor
  · refine hφ.ge_of_le_op (fun h ↦ (hpos h).le) 
      ((inferInstance : Nonempty (E → G)).elim fun h ↦ ⟨h, (hpos h).ne'⟩) fun h ↦ ?_
    rw [hop]
    exact mul_le_mul_of_nonneg_right (by linarith [h1 h]) (hpos h).le
  · refine hφ.le_of_op_le hpos fun h ↦ ?_
    rw [hop]
    exact mul_le_mul_of_nonneg_right (by linarith [h2 h]) (hpos h).le

end IsTop

end LGT.LinkPotential

end
