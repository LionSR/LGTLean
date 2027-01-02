/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.VariableRates

/-!
# Variables with a symmetric kernel for the new value

For finitely many variables `e` with values in a finite set `G`, rates `z e`, a matrix `K e` on `G`
for every variable and a real function `U` of the configurations, `LGT.KernelRates.op` is the
operator

`Σ_e z e K_e + U`, `(K_e f)(h) = Σ_g K e (h e) g f(h with the value g at e)`.

* `LGT.KernelRates.op_const`: for the matrix with all entries `1 / |G|` this is
  `LGT.VariableRates.op`.
* `LGT.KernelRates.sum_mul_mean`: a symmetric matrix gives a symmetric operator.
* `LGT.KernelRates.IsTop.sum_mul_op_le`: **the eigenvalue with a positive eigenvector bounds the
  quadratic form**, for symmetric matrices with entries `≥ 0`.
* `LGT.KernelRates.exists_isTop`: a positive eigenvector, for matrices with entries `> 0`.
* `LGT.KernelRates.IsTop.tile_le`: disjoint blocks of variables, for stochastic matrices.
* `LGT.KernelRates.eventually_step`: short steps in time act on the positive eigenvector nearly as
  exponentials.
-/

open Finset Function Filter Topology

noncomputable section

namespace LGT.KernelRates

variable {G E : Type*} [Fintype G] [Fintype E] [DecidableEq E]

/-- The mean over the values of one variable, with a matrix. -/
def mean (K : G → G → ℝ) (e : E) (f : (E → G) → ℝ) (h : E → G) : ℝ :=
  ∑ g, K (h e) g * f (update h e g)

/-- The operator `Σ_e z e K_e + U`. -/
def op (z : E → ℝ) (K : E → G → G → ℝ) (U f : (E → G) → ℝ) (h : E → G) : ℝ :=
  ∑ e, z e * mean (K e) e f h + U h * f h

/-- `φ` is a positive eigenvector with the eigenvalue `l`. -/
structure IsTop (z : E → ℝ) (K : E → G → G → ℝ) (U : (E → G) → ℝ) (l : ℝ) (φ : (E → G) → ℝ) :
    Prop where
  pos : ∀ h, 0 < φ h
  op_eq : ∀ h, op z K U φ h = l * φ h

omit [Fintype E] in
theorem mean_const (e : E) (f : (E → G) → ℝ) :
    mean (fun _ _ ↦ (Fintype.card G : ℝ)⁻¹) e f = VariableRates.mean e f := by
  funext h
  rw [mean, VariableRates.mean, mul_sum]

/-- **The uniform choice of the new values.** -/
theorem op_const (z : E → ℝ) (U f : (E → G) → ℝ) :
    op z (fun _ _ _ ↦ (Fintype.card G : ℝ)⁻¹) U f = VariableRates.op z U f := by
  funext h
  simp only [op, VariableRates.op, mean_const]

/-- **The symmetry.** -/
theorem sum_mul_mean {K : G → G → ℝ} (hK : ∀ x y, K x y = K y x) (e : E) (f f' : (E → G) → ℝ) :
    ∑ h, f h * mean K e f' h = ∑ h, f' h * mean K e f h := by
  have h1 := VariableRates.sum_update e fun h h' : E → G ↦ f h * (K (h e) (h' e) * f' h')
  simp only [update_self] at h1
  simp only [mean, mul_sum]
  rw [h1]
  exact sum_congr rfl fun h _ ↦ sum_congr rfl fun g _ ↦ by rw [hK]; ring

/-- The quadratic form. -/
theorem sum_mul_op_eq (z : E → ℝ) (K : E → G → G → ℝ) (U f f' : (E → G) → ℝ) :
    ∑ h, f h * op z K U f' h =
      ∑ e, z e * ∑ h, f h * mean (K e) e f' h + ∑ h, U h * (f h * f' h) := by
  simp only [op, mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm]
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)
    (sum_congr rfl fun _ _ ↦ by ring)

/-- **The quadratic form is at most the eigenvalue** with a positive eigenvector. -/
theorem IsTop.sum_mul_op_le {z : E → ℝ} {K : E → G → G → ℝ} {U φ : (E → G) → ℝ} {l : ℝ}
    (hφ : IsTop z K U l φ) (hz : ∀ e, 0 ≤ z e) (hK : ∀ e x y, K e x y = K e y x)
    (hK0 : ∀ e x y, 0 ≤ K e x y) (f : (E → G) → ℝ) :
    ∑ x, f x * op z K U f x ≤ l * ∑ x, f x ^ 2 := by
  set w : (E → G) → ℝ := fun x ↦ f x ^ 2 / φ x with hw
  have hamgm : ∀ x y, f x * f y ≤ (w x * φ y + φ x * w y) / 2 := fun x y ↦ by
    have h1 := hφ.pos x
    have h2 := hφ.pos y
    have h3 : (w x * φ y + φ x * w y) / 2 - f x * f y =
        (f x * φ y - f y * φ x) ^ 2 / (2 * (φ x * φ y)) := by
      rw [hw]; field_simp; ring
    have h4 : 0 ≤ (f x * φ y - f y * φ x) ^ 2 / (2 * (φ x * φ y)) := by positivity
    linarith
  have hmean : ∀ e, ∑ x, f x * mean (K e) e f x ≤ ∑ x, w x * mean (K e) e φ x := fun e ↦ by
    have h1 : ∀ x, f x * mean (K e) e f x ≤
        (w x * mean (K e) e φ x + φ x * mean (K e) e w x) / 2 := fun x ↦ by
      simp only [mean, mul_sum]
      rw [← sum_add_distrib, sum_div]
      refine sum_le_sum fun g _ ↦ ?_
      have h3 := mul_le_mul_of_nonneg_left (hamgm x (update x e g)) (hK0 e (x e) g)
      linarith
    refine (sum_le_sum fun x _ ↦ h1 x).trans (le_of_eq ?_)
    rw [← sum_div, sum_add_distrib, sum_mul_mean (hK e) e φ w]
    ring
  have h2 : ∀ x, w x * φ x = f x * f x := fun x ↦ by
    have := (hφ.pos x).ne'
    rw [hw]; field_simp
  calc _ = _ := sum_mul_op_eq z K U f f
    _ ≤ ∑ e, z e * ∑ x, w x * mean (K e) e φ x + ∑ x, U x * (w x * φ x) := by
        simp only [h2]
        exact add_le_add_left (sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (hmean e) (hz e)) _
    _ = ∑ x, w x * op z K U φ x := (sum_mul_op_eq z K U w φ).symm
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [hφ.op_eq, mul_left_comm, h2, sq]

/-- The operator is symmetric. -/
theorem sum_mul_op (z : E → ℝ) {K : E → G → G → ℝ} (hK : ∀ e x y, K e x y = K e y x)
    (U f f' : (E → G) → ℝ) : ∑ h, f h * op z K U f' h = ∑ h, f' h * op z K U f h := by
  rw [sum_mul_op_eq, sum_mul_op_eq]
  simp only [sum_mul_mean (hK _) _ f f', mul_comm (f _) (f' _)]

/-- **A positive eigenvector.** -/
theorem exists_isTop [Nonempty G] {z : E → ℝ} (hz : ∀ e, 0 < z e) {K : E → G → G → ℝ}
    (hK : ∀ e x y, K e x y = K e y x) (hK0 : ∀ e x y, 0 < K e x y) (U : (E → G) → ℝ) :
    ∃ l φ, IsTop z K U l φ := by
  classical
  set M : Matrix (E → G) (E → G) ℝ := .of fun h h' ↦
    ∑ e, z e * ∑ g, K e (h e) g * (if update h e g = h' then 1 else 0) +
      if h = h' then U h else 0 with hMd
  have hmul : ∀ f h, (Matrix.mulVec M f) h = op z K U f h := fun f h ↦ by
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
      ∑ e, z e * ∑ g, K e (h e) g * (if update h e g = h' then 1 else 0) :=
    fun h h' hne ↦ by
      rw [hMd, Matrix.of_apply, ite_eq_right hne, add_zero]
  have hterm : ∀ (h h' : E → G) (e : E), 0 ≤ z e *
      ∑ g, K e (h e) g * (if update h e g = h' then (1 : ℝ) else 0) := fun h h' e ↦
    mul_nonneg (hz e).le (sum_nonneg fun g _ ↦ mul_nonneg (hK0 _ _ _).le
      (by split_ifs <;> norm_num))
  have hM : M.IsHermitian := by
    ext h h'
    rw [Matrix.conjTranspose_apply, star_trivial]
    have h1 := sum_mul_op z hK U (Pi.single h' 1) (Pi.single h 1)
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
          (sum_pos' (fun g _ ↦ mul_nonneg (hK0 _ _ _).le (by split_ifs <;> norm_num))
            ⟨g, mem_univ g, ?_⟩)⟩
        rw [ite_eq_left rfl, mul_one]
        exact hK0 _ _ _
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

/-- A bound of the eigenvalue from below. -/
theorem IsTop.ge_of_le_op {z : E → ℝ} {K : E → G → G → ℝ} {U φ Φ : (E → G) → ℝ} {l μ : ℝ}
    (hφ : IsTop z K U l φ) (hK : ∀ e x y, K e x y = K e y x) (hΦ : ∀ h, 0 ≤ Φ h)
    (hΦ0 : ∃ h, Φ h ≠ 0) (h : ∀ h, μ * Φ h ≤ op z K U Φ h) : μ ≤ l := by
  obtain ⟨h₀, h0⟩ := hΦ0
  have hs : 0 < ∑ h, φ h * Φ h := sum_pos' (fun h _ ↦ mul_nonneg (hφ.pos h).le (hΦ h))
    ⟨h₀, mem_univ _, mul_pos (hφ.pos _) ((hΦ _).lt_of_ne' h0)⟩
  have h1 : ∑ h, φ h * op z K U Φ h = l * ∑ h, φ h * Φ h := by
    rw [sum_mul_op z hK, mul_sum]
    exact sum_congr rfl fun h _ ↦ by rw [hφ.op_eq]; ring
  refine le_of_mul_le_mul_right ?_ hs
  rw [← h1, mul_sum]
  exact sum_le_sum fun h' _ ↦ by nlinarith [mul_le_mul_of_nonneg_left (h h') (hφ.pos h').le]

/-- **Disjoint blocks of variables.** `z'` are the rates in a block, and `K'` the
matrices. -/
theorem IsTop.tile_le [Nonempty G] {T E' : Type*} [Fintype T] [Fintype E'] [DecidableEq E']
    {z : E → ℝ} {K : E → G → G → ℝ}
    {U φ : (E → G) → ℝ} {l : ℝ} (hφ : IsTop z K U l φ) (hK : ∀ e x y, K e x y = K e y x)
    (hK1 : ∀ e x, ∑ y, K e x y = 1) {U' φ' : (E' → G) → ℝ} {z' : E' → ℝ} {K' : E' → G → G → ℝ}
    {l' : ℝ} (hφ' : IsTop z' K' U' l' φ') {j : T × E' → E} (hj : Injective j)
    (hz : ∀ t e, z (j (t, e)) = z' e)
    (hKj : ∀ t e, K (j (t, e)) = K' e)
    (h1 : ∀ h, ∑ t, U' (fun e ↦ h (j (t, e))) ≤ U h) :
    Fintype.card T * l' + (∑ e, z e - Fintype.card T * ∑ e, z' e) ≤ l := by
  classical
  set Φ : (E → G) → ℝ := fun h ↦ ∏ t, φ' fun e ↦ h (j (t, e)) with hΦ
  have hpos : ∀ h, 0 < Φ h := fun h ↦ prod_pos fun t _ ↦ hφ'.pos _
  -- a variable outside the blocks
  have hout : ∀ e ∉ univ.map ⟨j, hj⟩, ∀ h, mean (K e) e Φ h = Φ h := fun e he h ↦ by
    have h3 : ∀ g, Φ (update h e g) = Φ h := fun g ↦ prod_congr rfl fun t _ ↦ by
      congr 1
      funext e'
      exact update_of_ne (fun h4 ↦ he (mem_map.2 ⟨(t, e'), mem_univ _, h4⟩)) _ _
    rw [mean, sum_congr rfl fun g _ ↦ by rw [h3 g], ← sum_mul, hK1, one_mul]
  -- a variable in a block
  have hin : ∀ t e h, mean (K (j (t, e))) (j (t, e)) Φ h =
      mean (K' e) e φ' (fun e ↦ h (j (t, e))) * ∏ s ∈ univ.erase t, φ' fun e ↦ h (j (s, e)) :=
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
      rw [mean, sum_congr rfl fun g _ ↦ by rw [h3 g, ← mul_assoc], ← sum_mul, mean, hKj]
  have hop : ∀ h, op z K U Φ h = (Fintype.card T * l' + (∑ e, z e - Fintype.card T * ∑ e, z' e) +
      (U h - ∑ t, U' fun e ↦ h (j (t, e)))) * Φ h := fun h ↦ by
    have hzs : ∑ e ∈ (univ.map ⟨j, hj⟩)ᶜ, z e = ∑ e, z e - Fintype.card T * ∑ e, z' e := by
      rw [eq_sub_iff_add_eq', ← sum_add_sum_compl (univ.map ⟨j, hj⟩), sum_map,
        Fintype.sum_prod_type]
      simp only [Embedding.coeFn_mk, hz, sum_const, card_univ, nsmul_eq_mul]
    have h3 : ∑ e, z e * mean (K e) e Φ h = ∑ t, ∑ e, z' e * mean (K (j (t, e))) (j (t, e)) Φ h +
        (∑ e, z e - Fintype.card T * ∑ e, z' e) * Φ h := by
      rw [← sum_add_sum_compl (univ.map ⟨j, hj⟩), sum_map, Fintype.sum_prod_type, ← hzs, sum_mul]
      refine congrArg₂ (· + ·) (sum_congr rfl fun t _ ↦ sum_congr rfl fun e _ ↦ ?_)
        (sum_congr rfl fun e he ↦ by rw [hout e (mem_compl.1 he) h])
      rw [Embedding.coeFn_mk, hz]
    have h4 : ∀ t, ∑ e, z' e * mean (K (j (t, e))) (j (t, e)) Φ h =
        (l' - U' fun e ↦ h (j (t, e))) * Φ h :=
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
  refine hφ.ge_of_le_op hK (fun h ↦ (hpos h).le)
    ((inferInstance : Nonempty (E → G)).elim fun h ↦ ⟨h, (hpos h).ne'⟩) fun h ↦ ?_
  rw [hop]
  exact mul_le_mul_of_nonneg_right (by linarith [h1 h]) (hpos h).le

/-- **The quadratic form of a stochastic matrix** on functions `f ≥ 0`. -/
theorem sum_mul_mean_mem {K : G → G → ℝ} (hK : ∀ x y, K x y = K y x) (hK0 : ∀ x y, 0 ≤ K x y)
    (hK1 : ∀ x, ∑ y, K x y = 1) (e : E) {f : (E → G) → ℝ} (hf : ∀ h, 0 ≤ f h) :
    ∑ h, f h * mean K e f h ∈ Set.Icc 0 (∑ h, f h ^ 2) := by
  refine ⟨sum_nonneg fun h _ ↦ mul_nonneg (hf h) (sum_nonneg fun g _ ↦
    mul_nonneg (hK0 _ _) (hf _)), ?_⟩
  have h1 : ∑ h, (1 : ℝ) * mean K e (fun h ↦ f h ^ 2) h = ∑ h, f h ^ 2 := by
    rw [sum_mul_mean hK e (fun _ ↦ 1)]
    simp [mean, hK1]
  have h2 : ∀ h, f h * mean K e f h ≤ (f h ^ 2 + 1 * mean K e (fun h ↦ f h ^ 2) h) / 2 := fun h ↦ by
    have h3 : f h ^ 2 = ∑ g, K (h e) g * f h ^ 2 := by rw [← sum_mul, hK1, one_mul]
    rw [h3, mean, mean, one_mul, mul_sum, ← sum_add_distrib, sum_div]
    refine sum_le_sum fun g _ ↦ ?_
    nlinarith [mul_nonneg (hK0 (h e) g) (sq_nonneg (f h - f (update h e g)))]
  refine (sum_le_sum fun h _ ↦ h2 h).trans (le_of_eq ?_)
  rw [← sum_div, sum_add_distrib, h1]
  ring

/-- The rates and the potential may be scaled together. -/
theorem IsTop.scale {z : E → ℝ} {K : E → G → G → ℝ} {U φ : (E → G) → ℝ} {l : ℝ}
    (hφ : IsTop z K U l φ) (c : ℝ) :
    IsTop (fun e ↦ c * z e) K (fun h ↦ c * U h) (c * l) φ := by
  refine ⟨hφ.pos, fun h ↦ ?_⟩
  rw [mul_assoc, ← hφ.op_eq h, op, op, mul_add, mul_sum]
  exact congrArg₂ (· + ·) (sum_congr rfl fun e _ ↦ mul_assoc _ _ _) (mul_assoc _ _ _)

/-! ### Short steps -/

section Step

variable [DecidableEq G]

/-- A step in time. -/
def step (z : E → ℝ) (K : E → G → G → ℝ) (U : (E → G) → ℝ) (s : ℝ) (f : (E → G) → ℝ)
    (h : E → G) : ℝ :=
  Real.exp (s * U h) *
    ∑ h', (∏ e, (s * (z e * K e (h e) (h' e)) + if h' e = h e then 1 else 0)) * f h'

theorem step_zero (z : E → ℝ) (K : E → G → G → ℝ) (U f : (E → G) → ℝ) : step z K U 0 f = f := by
  funext h
  have h1 : ∀ h' : E → G,
      (∏ e, ((0 : ℝ) * (z e * K e (h e) (h' e)) + if h' e = h e then 1 else 0)) =
        if h' = h then 1 else 0 := fun h' ↦ by
    simp only [zero_mul, zero_add, Finset.prod_ite_zero, prod_const_one, mem_univ, true_imp_iff,
      funext_iff]
  simp only [step, h1]
  simp

/-- **The derivative of a step.** -/
theorem hasDerivAt_step (z : E → ℝ) (K : E → G → G → ℝ) (U f : (E → G) → ℝ) (h : E → G) :
    HasDerivAt (fun s ↦ step z K U s f h) (op z K U f h) 0 := by
  set c : (E → G) → E → ℝ := fun h' e ↦ z e * K e (h e) (h' e) with hc
  have h1 : ∀ h' : E → G, HasDerivAt
      (fun s : ℝ ↦ (∏ e, (s * c h' e + if h' e = h e then 1 else 0)) * f h')
      ((∑ e, (∏ e' ∈ univ.erase e, ((0 : ℝ) * c h' e' + if h' e' = h e' then 1 else 0)) • c h' e) *
        f h') 0 :=
    fun h' ↦ (HasDerivAt.fun_finsetProd fun e _ ↦
      ((hasDerivAt_mul_const (c h' e)).add_const _)).mul_const _
  have h2 := HasDerivAt.fun_sum fun h' (_ : h' ∈ (univ : Finset (E → G))) ↦ h1 h'
  have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp (s * U h)) (Real.exp (0 * U h) * U h) 0 :=
    (hasDerivAt_mul_const (U h)).exp
  refine (h3.mul h2).congr_deriv ?_
  have h4 : ∑ h', (∏ e, ((0 : ℝ) * c h' e + if h' e = h e then 1 else 0)) * f h' = f h := by
    have := congrFun (step_zero z K U f) h
    rwa [step, zero_mul, Real.exp_zero, one_mul] at this
  have h5 : ∑ h' : E → G, (∑ e, (∏ e' ∈ univ.erase e, ((0 : ℝ) * c h' e' +
      if h' e' = h e' then 1 else 0)) • c h' e) * f h' = ∑ e, z e * mean (K e) e f h := by
    simp only [zero_mul, zero_add, smul_eq_mul, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun e _ ↦ ?_
    have h6 := VariableRates.sum_erase e (fun h' ↦ K e (h e) (h' e) * f h') h
    simp only [update_self] at h6
    rw [mean, ← h6, mul_sum]
    refine sum_congr rfl fun h' _ ↦ ?_
    rw [hc]
    ring
  rw [h4, h5, op]
  simp
  ring

/-- **Short steps act on the positive eigenvector nearly as exponentials.** -/
theorem eventually_step {l ε : ℝ} {z : E → ℝ}
    {K : E → G → G → ℝ} {U φ : (E → G) → ℝ} (hφ : IsTop z K U l φ)
    (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ h, Real.exp (s * (l - ε)) * φ h ≤ step z K U s φ h ∧
      step z K U s φ h ≤ Real.exp (s * (l + ε)) * φ h := by
  refine eventually_all.2 fun h ↦ ?_
  have h1 := hasDerivAt_step z K U φ h
  rw [hφ.op_eq] at h1
  have h2 : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (s * x) * φ h) (x * φ h) 0 := fun x ↦ by
    simpa using ((hasDerivAt_mul_const (x := (0 : ℝ)) x).exp).mul_const (φ h)
  have h3 := hφ.pos h
  have h0 : step z K U 0 φ h = φ h := congrFun (step_zero z K U φ) h
  have h4 := VariableRates.eventually_pos (h1.sub (h2 (l - ε))) (by simp [h0]) (by nlinarith)
  have h5 := VariableRates.eventually_pos ((h2 (l + ε)).sub h1) (by simp [h0]) (by nlinarith)
  filter_upwards [h4, h5] with s hs hs'
  exact ⟨(sub_pos.1 hs).le, (sub_pos.1 hs').le⟩

end Step

end LGT.KernelRates

end
