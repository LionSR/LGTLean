/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LinkStep

/-!
# Variables with different rates and a potential

For a finite set `E` of variables with values in a finite set `G`, rates `z e > 0` and a real
function `U` of the configurations, `LGT.VariableRates.op` is the operator

`Σ_e z e P_e + U`,

with `P_e f` the mean of `f` over the values of the variable `e` (`LGT.LinkPotential.mean`). For
equal rates this is `LGT.LinkPotential.op` (`LGT.VariableRates.op_const`).

* `LGT.VariableRates.exists_isTop`: it has a positive eigenvector.
* `LGT.VariableRates.IsTop.ge_of_le_op`, `LGT.VariableRates.IsTop.le_of_op_le`: pointwise estimates
  with one positive function bound the eigenvalue on both sides; so it is unique
  (`LGT.VariableRates.IsTop.unique`).
* `LGT.VariableRates.IsTop.tile`: disjoint blocks of variables.
* `LGT.VariableRates.eventually_step`: short steps in time act on the positive eigenvector nearly as
  exponentials.

The proofs are those of `LGTLean/Net/LinkPotential.lean` and `LGTLean/Net/LinkStep.lean`, which have
one rate. The file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Function Filter Topology

noncomputable section

namespace LGT.VariableRates

open LinkPotential (mean sum_mul_mean)

variable {G E : Type*} [Fintype G] [Fintype E] [DecidableEq E]

/-- The operator `Σ_e z e P_e + U`. -/
def op (z : E → ℝ) (U : (E → G) → ℝ) (f : (E → G) → ℝ) (h : E → G) : ℝ :=
  ∑ e, z e * mean e f h + U h * f h

theorem op_const (a : ℝ) (U f : (E → G) → ℝ) : op (fun _ ↦ a) U f = LinkPotential.op a U f := by
  funext h
  rw [op, LinkPotential.op, mul_sum]

/-- `φ` is a positive eigenvector with the eigenvalue `l`. -/
structure IsTop (z : E → ℝ) (U : (E → G) → ℝ) (l : ℝ) (φ : (E → G) → ℝ) : Prop where
  pos : ∀ h, 0 < φ h
  op_eq : ∀ h, op z U φ h = l * φ h

/-- **The operator is symmetric.** -/
theorem sum_mul_op (z : E → ℝ) (U f f' : (E → G) → ℝ) :
    ∑ h, f h * op z U f' h = ∑ h, f' h * op z U f h := by
  have h1 : ∀ f f' : (E → G) → ℝ, ∑ h, f h * op z U f' h =
      ∑ e, z e * ∑ h, f h * mean e f' h + ∑ h, U h * (f h * f' h) := fun f f' ↦ by
    simp only [mul_sum]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [op, mul_add, mul_sum]
    refine congrArg₂ (· + ·) (sum_congr rfl fun e _ ↦ by ring) (by ring)
  rw [h1, h1]
  simp only [sum_mul_mean _ f f', mul_comm (f _) (f' _)]

/-- **A positive eigenvector.** -/
theorem exists_isTop [Nonempty G] {z : E → ℝ} (hz : ∀ e, 0 < z e) (U : (E → G) → ℝ) :
    ∃ l φ, IsTop z U l φ := by
  classical
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  set M : Matrix (E → G) (E → G) ℝ := .of fun h h' ↦
    ∑ e, z e * ((Fintype.card G : ℝ)⁻¹ * ∑ g, (if update h e g = h' then 1 else 0)) +
      if h = h' then U h else 0 with hMd
  have hmul : ∀ f h, (Matrix.mulVec M f) h = op z U f h := fun f h ↦ by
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
      ∑ e, z e * ((Fintype.card G : ℝ)⁻¹ * ∑ g, (if update h e g = h' then 1 else 0)) :=
    fun h h' hne ↦ by
      rw [hMd, Matrix.of_apply, ite_eq_right hne, add_zero]
  have hterm : ∀ (h h' : E → G) (e : E), 0 ≤ z e *
      ((Fintype.card G : ℝ)⁻¹ * ∑ g, (if update h e g = h' then (1 : ℝ) else 0)) := fun h h' e ↦
    mul_nonneg (hz e).le (mul_nonneg (by positivity)
      (sum_nonneg fun g _ ↦ by split_ifs <;> norm_num))
  have hM : M.IsHermitian := by
    ext h h'
    rw [Matrix.conjTranspose_apply, star_trivial]
    have h1 := sum_mul_op z U (Pi.single h' 1) (Pi.single h 1)
    simp only [← hmul, Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply, ite_mul,
      one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true] at h1
    exact h1
  obtain ⟨l, φ, hφ, h1⟩ := PositiveEigenvector.exists_pos hM
    (fun h h' hne ↦ by
      rw [hoff h h' hne]
      exact sum_nonneg fun e _ ↦ hterm h h' e)
    (fun Z hZ hcl ↦ by
      -- one variable after the other
      have hstep : ∀ h ∈ Z, ∀ e g, update h e g ∈ Z := fun h hh e g ↦ by
        by_cases hne : h = update h e g
        · rwa [← hne]
        refine hcl h hh _ hne ?_
        rw [hoff _ _ hne]
        refine sum_pos' (fun e _ ↦ hterm h _ e) ⟨e, mem_univ e, mul_pos (hz e)
          (mul_pos (by positivity)
            (sum_pos' (fun g _ ↦ by split_ifs <;> norm_num) ⟨g, mem_univ g, ?_⟩))⟩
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

variable {l μ : ℝ} {z : E → ℝ} {U φ Φ : (E → G) → ℝ}

theorem sum_mul_eq (hφ : IsTop z U l φ) (Φ : (E → G) → ℝ) :
    ∑ h, φ h * op z U Φ h = l * ∑ h, φ h * Φ h := by
  rw [sum_mul_op, mul_sum]
  exact sum_congr rfl fun h _ ↦ by rw [hφ.op_eq]; ring

/-- A bound of the eigenvalue from below. -/
theorem ge_of_le_op (hφ : IsTop z U l φ) (hΦ : ∀ h, 0 ≤ Φ h) (hΦ0 : ∃ h, Φ h ≠ 0)
    (h : ∀ h, μ * Φ h ≤ op z U Φ h) : μ ≤ l := by
  obtain ⟨h₀, h0⟩ := hΦ0
  have hs : 0 < ∑ h, φ h * Φ h := sum_pos' (fun h _ ↦ mul_nonneg (hφ.pos h).le (hΦ h))
    ⟨h₀, mem_univ _, mul_pos (hφ.pos _) ((hΦ _).lt_of_ne' h0)⟩
  refine le_of_mul_le_mul_right ?_ hs
  rw [← hφ.sum_mul_eq, mul_sum]
  exact sum_le_sum fun h' _ ↦ by nlinarith [mul_le_mul_of_nonneg_left (h h') (hφ.pos h').le]

/-- A bound of the eigenvalue from above. -/
theorem le_of_op_le [Nonempty G] (hφ : IsTop z U l φ) (hΦ : ∀ h, 0 < Φ h)
    (h : ∀ h, op z U Φ h ≤ μ * Φ h) : l ≤ μ := by
  have hs : 0 < ∑ h, φ h * Φ h := sum_pos (fun h _ ↦ mul_pos (hφ.pos h) (hΦ h)) univ_nonempty
  refine le_of_mul_le_mul_right ?_ hs
  rw [← hφ.sum_mul_eq, mul_sum]
  exact sum_le_sum fun h' _ ↦ by nlinarith [mul_le_mul_of_nonneg_left (h h') (hφ.pos h').le]

/-- The eigenvalue is unique. -/
theorem unique [Nonempty G] {l' : ℝ} {φ' : (E → G) → ℝ} (hφ : IsTop z U l φ)
    (hφ' : IsTop z U l' φ') : l = l' :=
  le_antisymm (hφ.le_of_op_le hφ'.pos fun h ↦ (hφ'.op_eq h).le)
    (hφ'.le_of_op_le hφ.pos fun h ↦ (hφ.op_eq h).le)

/-- The rates and the potential may be scaled together. -/
theorem scale (hφ : IsTop z U l φ) (c : ℝ) :
    IsTop (fun e ↦ c * z e) (fun h ↦ c * U h) (c * l) φ := by
  refine ⟨hφ.pos, fun h ↦ ?_⟩
  rw [mul_assoc, ← hφ.op_eq h, op, op, mul_add, mul_sum]
  exact congrArg₂ (· + ·) (sum_congr rfl fun e _ ↦ mul_assoc _ _ _) (mul_assoc _ _ _)

/-- **Disjoint blocks of variables.** `z'` are the rates in a block. -/
theorem tile [Nonempty G] {T E' : Type*} [Fintype T] [Fintype E'] [DecidableEq E']
    (hφ : IsTop z U l φ) {U' φ' : (E' → G) → ℝ} {z' : E' → ℝ} {l' C : ℝ}
    (hφ' : IsTop z' U' l' φ') {j : T × E' → E} (hj : Injective j) (hz : ∀ t e, z (j (t, e)) = z' e)
    (h1 : ∀ h, ∑ t, U' (fun e ↦ h (j (t, e))) ≤ U h)
    (h2 : ∀ h, U h ≤ ∑ t, U' (fun e ↦ h (j (t, e))) + C) :
    Fintype.card T * l' + (∑ e, z e - Fintype.card T * ∑ e, z' e) ≤ l ∧
      l ≤ Fintype.card T * l' + (∑ e, z e - Fintype.card T * ∑ e, z' e) + C := by
  classical
  have hq : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set Φ : (E → G) → ℝ := fun h ↦ ∏ t, φ' fun e ↦ h (j (t, e)) with hΦ
  have hpos : ∀ h, 0 < Φ h := fun h ↦ prod_pos fun t _ ↦ hφ'.pos _
  -- a variable outside the blocks
  have hout : ∀ e ∉ univ.map ⟨j, hj⟩, ∀ h, mean e Φ h = Φ h := fun e he h ↦ by
    have h3 : ∀ g, Φ (update h e g) = Φ h := fun g ↦ prod_congr rfl fun t _ ↦ by
      congr 1
      funext e'
      exact update_of_ne (fun h4 ↦ he (mem_map.2 ⟨(t, e'), mem_univ _, h4⟩)) _ _
    rw [mean, sum_congr rfl fun g _ ↦ h3 g, sum_const, card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ hq]
  -- a variable in a block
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
  have hop : ∀ h, op z U Φ h = (Fintype.card T * l' + (∑ e, z e - Fintype.card T * ∑ e, z' e) +
      (U h - ∑ t, U' fun e ↦ h (j (t, e)))) * Φ h := fun h ↦ by
    have hzs : ∑ e ∈ (univ.map ⟨j, hj⟩)ᶜ, z e = ∑ e, z e - Fintype.card T * ∑ e, z' e := by
      rw [eq_sub_iff_add_eq', ← sum_add_sum_compl (univ.map ⟨j, hj⟩), sum_map,
        Fintype.sum_prod_type]
      simp only [Embedding.coeFn_mk, hz, sum_const, card_univ, nsmul_eq_mul]
    have h3 : ∑ e, z e * mean e Φ h = ∑ t, ∑ e, z' e * mean (j (t, e)) Φ h +
        (∑ e, z e - Fintype.card T * ∑ e, z' e) * Φ h := by
      rw [← sum_add_sum_compl (univ.map ⟨j, hj⟩), sum_map, Fintype.sum_prod_type, ← hzs, sum_mul]
      refine congrArg₂ (· + ·) (sum_congr rfl fun t _ ↦ sum_congr rfl fun e _ ↦ ?_)
        (sum_congr rfl fun e he ↦ by rw [hout e (mem_compl.1 he) h])
      rw [Embedding.coeFn_mk, hz]
    have h4 : ∀ t, ∑ e, z' e * mean (j (t, e)) Φ h = (l' - U' fun e ↦ h (j (t, e))) * Φ h :=
      fun t ↦ by
        have h5 := hφ'.op_eq fun e ↦ h (j (t, e))
        have h6 : Φ h = φ' (fun e ↦ h (j (t, e))) *
          ∏ s ∈ univ.erase t, φ' fun e ↦ h (j (s, e)) := (mul_prod_erase univ _ (mem_univ t)).symm
        rw [sum_congr rfl fun e _ ↦ by rw [hin t e h, ← mul_assoc], ← sum_mul, h6, ← mul_assoc]
        congr 1
        rw [op] at h5
        linarith
    rw [op, h3, sum_congr rfl fun t _ ↦ h4 t, ← sum_mul, sum_sub_distrib,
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

/-! ### Short steps -/

section Step

variable [DecidableEq G]

/-- A step in time. -/
def step (z : E → ℝ) (U : (E → G) → ℝ) (s : ℝ) (f : (E → G) → ℝ) (h : E → G) : ℝ :=
  Real.exp (s * U h) *
    ∑ h', (∏ e, (s * (z e / Fintype.card G) + if h' e = h e then 1 else 0)) * f h'

theorem step_zero (z : E → ℝ) (U f : (E → G) → ℝ) : step z U 0 f = f := by
  funext h
  have h1 : ∀ h' : E → G, (∏ e, ((0 : ℝ) * (z e / Fintype.card G) + if h' e = h e then 1 else 0)) =
      if h' = h then 1 else 0 := fun h' ↦ by
    simp only [zero_mul, zero_add, Finset.prod_ite_zero, prod_const_one, mem_univ, true_imp_iff,
      funext_iff]
  simp only [step, h1]
  simp

/-- **The derivative of a step.** -/
theorem hasDerivAt_step (z : E → ℝ) (U f : (E → G) → ℝ) (h : E → G) :
    HasDerivAt (fun s ↦ step z U s f h) (op z U f h) 0 := by
  set c : E → ℝ := fun e ↦ z e / (Fintype.card G : ℝ) with hc
  have h1 : ∀ h' : E → G, HasDerivAt
      (fun s : ℝ ↦ (∏ e, (s * c e + if h' e = h e then 1 else 0)) * f h')
      ((∑ e, (∏ e' ∈ univ.erase e, ((0 : ℝ) * c e' + if h' e' = h e' then 1 else 0)) • c e) *
        f h') 0 :=
    fun h' ↦ (HasDerivAt.fun_finsetProd fun e _ ↦
      ((hasDerivAt_mul_const (c e)).add_const _)).mul_const _
  have h2 := HasDerivAt.fun_sum fun h' (_ : h' ∈ (univ : Finset (E → G))) ↦ h1 h'
  have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp (s * U h)) (Real.exp (0 * U h) * U h) 0 :=
    (hasDerivAt_mul_const (U h)).exp
  refine (h3.mul h2).congr_deriv ?_
  have h4 : ∑ h', (∏ e, ((0 : ℝ) * c e + if h' e = h e then 1 else 0)) * f h' = f h := by
    have := congrFun (step_zero z U f) h
    rwa [step, zero_mul, Real.exp_zero, one_mul] at this
  have h5 : ∑ h' : E → G, (∑ e, (∏ e' ∈ univ.erase e, ((0 : ℝ) * c e' +
      if h' e' = h e' then 1 else 0)) • c e) * f h' = ∑ e, z e * mean e f h := by
    simp only [zero_mul, zero_add, smul_eq_mul, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [mean, ← LinkStep.sum_erase, mul_sum, mul_sum]
    refine sum_congr rfl fun h' _ ↦ ?_
    rw [hc]
    ring
  rw [h4, h5, op]
  simp
  ring

/-- **Short steps act on the positive eigenvector nearly as exponentials.** -/
theorem eventually_step {l ε : ℝ} {z : E → ℝ} {U φ : (E → G) → ℝ} (hφ : IsTop z U l φ)
    (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ h, Real.exp (s * (l - ε)) * φ h ≤ step z U s φ h ∧
      step z U s φ h ≤ Real.exp (s * (l + ε)) * φ h := by
  refine eventually_all.2 fun h ↦ ?_
  have h1 := hasDerivAt_step z U φ h
  rw [hφ.op_eq] at h1
  have h2 : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (s * x) * φ h) (x * φ h) 0 := fun x ↦ by
    simpa using ((hasDerivAt_mul_const (x := (0 : ℝ)) x).exp).mul_const (φ h)
  have h3 := hφ.pos h
  have h0 : step z U 0 φ h = φ h := congrFun (step_zero z U φ) h
  have h4 := LinkStep.eventually_pos (h1.sub (h2 (l - ε))) (by simp [h0]) (by nlinarith)
  have h5 := LinkStep.eventually_pos ((h2 (l + ε)).sub h1) (by simp [h0]) (by nlinarith)
  filter_upwards [h4, h5] with s hs hs'
  exact ⟨(sub_pos.1 hs).le, (sub_pos.1 hs').le⟩

end Step

end LGT.VariableRates

end
