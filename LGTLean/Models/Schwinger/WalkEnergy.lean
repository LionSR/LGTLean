/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Lowest energies compared through walks

A system on a finite set of configurations consists of a symmetric hopping relation, with
amplitude `-w ≤ 0`, and a potential. This file compares the lowest energies of two pairs of
systems. Suppose that for every length there is an injective map from the walks of the first pair
to the walks of the second one, in which one member of the pair hops or both stay in every step.
If it maps steps without a hop to steps without a hop, where the potential is lower by at least
`g`, and hops to hops, then `e₃ + e₄ + g ≤ e₁ + e₂` (`LGT.WalkEnergy.energy_add_le_of_form`,
`LGT.WalkEnergy.energy_add_le_form`).

The proof compares the growth of the sums over all walks, the sums of all entries of the powers
of `c - H₁ ⊗ 1 - 1 ⊗ H₂`.
-/

open Matrix Finset

noncomputable section

namespace LGT

namespace WalkEnergy

/-! ### Growth of the powers of a symmetric matrix -/

section Growth

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The sum of all products of entries of `M` along walks of `k` steps. -/
def walkSum (M : Matrix ι ι ℝ) (k : ℕ) : ℝ :=
  ∑ z : Fin (k + 1) → ι, ∏ t : Fin k, M (z t.castSucc) (z t.succ)

theorem sum_walk (M : Matrix ι ι ℝ) (k : ℕ) (f : ι → ℝ) :
    ∑ z : Fin (k + 1) → ι, f (z 0) * ∏ t : Fin k, M (z t.castSucc) (z t.succ) =
      f ⬝ᵥ (M ^ k *ᵥ 1) := by
  induction k generalizing f with
  | zero =>
    rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp [dotProduct]
  | succ k ih =>
    rw [← (Fin.consEquiv fun _ ↦ ι).sum_comp, Fintype.sum_prod_type_right, pow_succ',
      ← mulVec_mulVec, dotProduct_mulVec, ← ih]
    refine sum_congr rfl fun z _ ↦ ?_
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.prod_univ_succ, Fin.castSucc_zero,
      Fin.cons_succ, ← Fin.succ_castSucc, vecMul, dotProduct, sum_mul]
    exact sum_congr rfl fun p _ ↦ by ring

theorem walkSum_eq (M : Matrix ι ι ℝ) (k : ℕ) : walkSum M k = 1 ⬝ᵥ (M ^ k *ᵥ 1) := by
  rw [← sum_walk]
  simp [walkSum]

/-- For symmetric `M`, `⟨x, M^{2j} x⟩ = ‖M^j x‖²`. -/
theorem dotProduct_pow_two_mul {M : Matrix ι ι ℝ} (hM : M.IsSymm) (j : ℕ) (x : ι → ℝ) :
    x ⬝ᵥ (M ^ (2 * j) *ᵥ x) = (M ^ j *ᵥ x) ⬝ᵥ (M ^ j *ᵥ x) := by
  rw [two_mul, pow_add, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, (hM.pow j).eq]

omit [DecidableEq κ] in
/-- If `0 ≤ B ≤ b`, then `‖B y‖² ≤ b² ‖y‖²`. -/
theorem norm_mulVec_le {B : Matrix κ κ ℝ} (hB : B.IsSymm) {b : ℝ} (hb : 0 < b)
    (h0 : ∀ y, 0 ≤ y ⬝ᵥ (B *ᵥ y)) (h1 : ∀ y, y ⬝ᵥ (B *ᵥ y) ≤ b * (y ⬝ᵥ y)) (y : κ → ℝ) :
    (B *ᵥ y) ⬝ᵥ (B *ᵥ y) ≤ b ^ 2 * (y ⬝ᵥ y) := by
  have hs : ∀ u v : κ → ℝ, u ⬝ᵥ (B *ᵥ v) = (B *ᵥ u) ⬝ᵥ v := by
    intro u v
    rw [dotProduct_mulVec, ← mulVec_transpose, hB.eq]
  have h2 := h0 (b • y - B *ᵥ y)
  have h3 := h1 (B *ᵥ y)
  have h4 : (b • y - B *ᵥ y) ⬝ᵥ (B *ᵥ (b • y - B *ᵥ y)) =
      b ^ 2 * (y ⬝ᵥ (B *ᵥ y)) - 2 * b * ((B *ᵥ y) ⬝ᵥ (B *ᵥ y)) +
        (B *ᵥ y) ⬝ᵥ (B *ᵥ (B *ᵥ y)) := by
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hs y (B *ᵥ y)]
    ring
  rw [h4] at h2
  have h5 : b * ((B *ᵥ y) ⬝ᵥ (B *ᵥ y)) ≤ b * (b * (y ⬝ᵥ (B *ᵥ y))) := by linarith
  have h6 := le_of_mul_le_mul_left h5 hb
  have h7 := mul_le_mul_of_nonneg_left (h1 y) hb.le
  linarith

theorem walkSum_le {B : Matrix κ κ ℝ} (hB : B.IsSymm) {b : ℝ} (hb : 0 < b)
    (h0 : ∀ y, 0 ≤ y ⬝ᵥ (B *ᵥ y)) (h1 : ∀ y, y ⬝ᵥ (B *ᵥ y) ≤ b * (y ⬝ᵥ y)) (j : ℕ) :
    walkSum B (2 * j) ≤ b ^ (2 * j) * Fintype.card κ := by
  rw [walkSum_eq, dotProduct_pow_two_mul hB]
  induction j with
  | zero => simp [dotProduct]
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec]
    refine (norm_mulVec_le hB hb h0 h1 _).trans ?_
    refine (mul_le_mul_of_nonneg_left ih (sq_nonneg b)).trans (le_of_eq ?_)
    ring

/-- Jensen's inequality for powers of two. -/
theorem pow_le_dotProduct_pow {A : Matrix ι ι ℝ} (hA : A.IsSymm) {x : ι → ℝ}
    (hx : x ⬝ᵥ x = 1) (h0 : 0 ≤ x ⬝ᵥ (A *ᵥ x)) (i : ℕ) :
    (x ⬝ᵥ (A *ᵥ x)) ^ 2 ^ i ≤ x ⬝ᵥ (A ^ 2 ^ i *ᵥ x) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : (x ⬝ᵥ (A ^ 2 ^ i *ᵥ x)) ^ 2 ≤
        (A ^ 2 ^ i *ᵥ x) ⬝ᵥ (A ^ 2 ^ i *ᵥ x) := by
      have h2 := sum_mul_sq_le_sq_mul_sq univ x (A ^ 2 ^ i *ᵥ x)
      have h3 : ∑ p, x p ^ 2 = 1 := by simpa [dotProduct, sq] using hx
      rw [h3, one_mul] at h2
      simpa [dotProduct, sq] using h2
    rw [show 2 ^ (i + 1) = 2 * 2 ^ i by ring, dotProduct_pow_two_mul hA, mul_comm, pow_mul]
    exact (pow_le_pow_left₀ (by positivity) ih 2).trans h1

theorem pow_nonneg_entries {A : Matrix ι ι ℝ} (hA : ∀ p q, 0 ≤ A p q) (k : ℕ) (p q : ι) :
    0 ≤ (A ^ k) p q := by
  induction k generalizing p q with
  | zero => rw [pow_zero, Matrix.one_apply]; positivity
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact sum_nonneg fun r _ ↦ mul_nonneg (ih p r) (hA r q)

theorem dotProduct_pow_le_walkSum {A : Matrix ι ι ℝ} (hA : ∀ p q, 0 ≤ A p q) {x : ι → ℝ}
    (hx : x ⬝ᵥ x = 1) (k : ℕ) : x ⬝ᵥ (A ^ k *ᵥ x) ≤ walkSum A k := by
  have h1 : ∀ p, |x p| ≤ 1 := by
    intro p
    have h2 : x p * x p ≤ 1 := hx ▸ single_le_sum (f := fun p ↦ x p * x p)
      (fun _ _ ↦ mul_self_nonneg _) (mem_univ p)
    exact abs_le_one_iff_mul_self_le_one.mpr h2
  rw [walkSum_eq]
  simp only [dotProduct, mulVec, mul_sum, Pi.one_apply, one_mul, mul_one]
  refine sum_le_sum fun p _ ↦ sum_le_sum fun q _ ↦ ?_
  have h3 := pow_nonneg_entries hA k p q
  have h4 : x p * x q ≤ 1 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul (h1 p) (h1 q) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  nlinarith

/-- **Comparison of growth**: if the walk sums of `A ≥ 0` are at most those of `B`, and
`0 ≤ B ≤ b`, then `A ≤ b` as a quadratic form. -/
theorem rayleigh_le_of_walkSum_le {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : A.IsSymm)
    (hA0 : ∀ p q, 0 ≤ A p q) (hB : B.IsSymm) {b : ℝ} (hb : 0 < b)
    (h0 : ∀ y, 0 ≤ y ⬝ᵥ (B *ᵥ y)) (h1 : ∀ y, y ⬝ᵥ (B *ᵥ y) ≤ b * (y ⬝ᵥ y))
    (h : ∀ k, walkSum A k ≤ walkSum B k) {x : ι → ℝ} (hx : x ⬝ᵥ x = 1) :
    x ⬝ᵥ (A *ᵥ x) ≤ b := by
  by_contra hlt
  push Not at hlt
  set a := x ⬝ᵥ (A *ᵥ x) with ha
  have hr : 1 < a / b := (one_lt_div hb).mpr hlt
  have key : ∀ i : ℕ, (a / b) ^ (i + 1) ≤ Fintype.card κ := by
    intro i
    have h2 : (a / b) ^ (i + 1) ≤ (a / b) ^ 2 ^ (i + 1) :=
      pow_le_pow_right₀ hr.le Nat.lt_two_pow_self.le
    refine h2.trans ?_
    rw [div_pow, div_le_iff₀ (by positivity)]
    refine (pow_le_dotProduct_pow hA hx (hb.trans hlt).le (i + 1)).trans ?_
    refine (dotProduct_pow_le_walkSum hA0 hx _).trans ((h _).trans ?_)
    rw [show 2 ^ (i + 1) = 2 * 2 ^ i by ring, mul_comm (_ : ℝ)]
    exact walkSum_le hB hb h0 h1 _
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hr).comp (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨i, hi⟩ := (ht.eventually_gt_atTop (Fintype.card κ : ℝ)).exists
  exact absurd (key i) (not_le.mpr hi)

end Growth

/-! ### Systems -/

/-- A system: a symmetric hopping relation without fixed points and a potential on a finite set
of configurations. -/
structure System (α : Type*) where
  /-- The hopping relation. -/
  hop : α → α → Prop
  symm : ∀ a b, hop a b → hop b a
  irrefl : ∀ a, ¬ hop a a
  /-- The potential. -/
  V : α → ℝ

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

open Classical in
/-- The energy `Σ V ψ² - w Σ ψ(a) ψ(b)` of `ψ`, the second sum over the pairs `a, b` that differ
by a hop. -/
def System.form (X : System α) (w : ℝ) (ψ : α → ℝ) : ℝ :=
  ∑ a, X.V a * ψ a ^ 2 - w * ∑ a, ∑ b, if X.hop a b then ψ a * ψ b else 0

/-- The lowest energy. -/
def System.energy (X : System α) (w : ℝ) : ℝ :=
  sInf {E | ∃ ψ : α → ℝ, ∑ a, ψ a ^ 2 = 1 ∧ E = X.form w ψ}

theorem System.abs_form_le (X : System α) (w : ℝ) (ψ : α → ℝ) :
    |X.form w ψ| ≤ (∑ a, |X.V a| + |w| * Fintype.card α) * ∑ a, ψ a ^ 2 := by
  classical
  have h1 : |∑ a, X.V a * ψ a ^ 2| ≤ (∑ a, |X.V a|) * ∑ a, ψ a ^ 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun a _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg (ψ a))]
    exact mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun a ↦ |X.V a|) (fun _ _ ↦ abs_nonneg _) (mem_univ a)) (sq_nonneg _)
  have h2 : |∑ a, ∑ b, if X.hop a b then ψ a * ψ b else 0| ≤
      Fintype.card α * ∑ a, ψ a ^ 2 := by
    calc |∑ a, ∑ b, if X.hop a b then ψ a * ψ b else 0|
        ≤ ∑ a, ∑ b, (ψ a ^ 2 + ψ b ^ 2) * (1 / 2) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ ↦ ?_)
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ ↦ ?_)
          split_ifs
          · rw [abs_le]
            constructor <;> nlinarith [sq_nonneg (ψ a + ψ b), sq_nonneg (ψ a - ψ b)]
          · rw [abs_zero]
            positivity
      _ = Fintype.card α * ∑ a, ψ a ^ 2 := by
          simp only [← sum_mul, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
          ring
  rw [System.form, add_mul]
  refine (abs_sub _ _).trans (add_le_add h1 ?_)
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)

theorem System.form_smul (X : System α) (w r : ℝ) (ψ : α → ℝ) :
    X.form w (fun a ↦ r * ψ a) = r ^ 2 * X.form w ψ := by
  classical
  simp only [System.form, mul_sub, mul_sum]
  congr 1
  · exact sum_congr rfl fun a _ ↦ by ring
  · refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> ring

theorem System.bddBelow (X : System α) (w : ℝ) :
    BddBelow {E | ∃ ψ : α → ℝ, ∑ a, ψ a ^ 2 = 1 ∧ E = X.form w ψ} := by
  refine ⟨-(∑ a, |X.V a| + |w| * Fintype.card α), ?_⟩
  rintro E ⟨ψ, hψ, rfl⟩
  have h := X.abs_form_le w ψ
  rw [hψ, mul_one] at h
  exact (abs_le.mp h).1

theorem System.energy_mul_le (X : System α) (w : ℝ) (ψ : α → ℝ) :
    X.energy w * ∑ a, ψ a ^ 2 ≤ X.form w ψ := by
  rcases (sum_nonneg fun a _ ↦ sq_nonneg (ψ a) : 0 ≤ ∑ a, ψ a ^ 2).eq_or_lt with h | h
  · have h1 := X.abs_form_le w ψ
    rw [← h, mul_zero, abs_nonpos_iff] at h1
    rw [← h, h1, mul_zero]
  · set n := ∑ a, ψ a ^ 2
    have h1 : (√n)⁻¹ ^ 2 = n⁻¹ := by rw [inv_pow, Real.sq_sqrt h.le]
    have h2 : X.energy w ≤ X.form w fun a ↦ (√n)⁻¹ * ψ a := by
      refine csInf_le (X.bddBelow w) ⟨_, ?_, rfl⟩
      simp only [mul_pow, h1, ← mul_sum]
      exact inv_mul_cancel₀ h.ne'
    rw [X.form_smul, h1, ← div_eq_inv_mul, le_div_iff₀ h] at h2
    exact h2

/-! ### Pairs of systems -/

/-- One of the two systems hops. -/
def PairHop (X : System α) (Y : System β) (p q : α × β) : Prop :=
  (X.hop p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ Y.hop p.2 q.2)

omit [Fintype α] [Fintype β] in
theorem PairHop.ne {X : System α} {Y : System β} {p q : α × β} (h : PairHop X Y p q) :
    p ≠ q := by
  rintro rfl
  rcases h with h | h
  · exact X.irrefl _ h.1
  · exact Y.irrefl _ h.2

open Classical in
/-- The matrix of `c - H₁ ⊗ 1 - 1 ⊗ H₂`. -/
def pairMatrix (X : System α) (Y : System β) (w c : ℝ) : Matrix (α × β) (α × β) ℝ :=
  fun p q ↦ if p = q then c - X.V p.1 - Y.V p.2 else if PairHop X Y p q then w else 0

omit [Fintype α] [Fintype β] in
theorem pairMatrix_isSymm (X : System α) (Y : System β) (w c : ℝ) :
    (pairMatrix X Y w c).IsSymm := by
  ext p q
  have h : PairHop X Y q p ↔ PairHop X Y p q := by
    constructor <;>
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact .inl ⟨X.symm _ _ h1, h2.symm⟩
      · exact .inr ⟨h1.symm, Y.symm _ _ h2⟩
  rw [transpose_apply, pairMatrix, pairMatrix]
  by_cases hpq : p = q
  · subst hpq; rfl
  · by_cases hh : PairHop X Y p q
    · simp only [hpq, Ne.symm hpq, ite_false, hh, h.mpr hh]
    · simp only [hpq, Ne.symm hpq, ite_false, hh, mt h.mp hh]

/-- The quadratic form of the pair in terms of those of the two systems. -/
theorem dotProduct_pairMatrix (X : System α) (Y : System β) (w c : ℝ) (Ψ : α × β → ℝ) :
    Ψ ⬝ᵥ (pairMatrix X Y w c *ᵥ Ψ) = c * ∑ p, Ψ p ^ 2 -
      ∑ b, X.form w (fun a ↦ Ψ (a, b)) - ∑ a, Y.form w (fun b ↦ Ψ (a, b)) := by
  classical
  have h1 : ∀ p q, Ψ p * (pairMatrix X Y w c p q * Ψ q) =
      (if p = q then (c - X.V p.1 - Y.V p.2) * Ψ p ^ 2 else 0) +
        ((if p.2 = q.2 then (if X.hop p.1 q.1 then w * (Ψ p * Ψ q) else 0) else 0) +
          if p.1 = q.1 then (if Y.hop p.2 q.2 then w * (Ψ p * Ψ q) else 0) else 0) := by
    intro p q
    rw [pairMatrix]
    by_cases hpq : p = q
    · subst hpq
      simp only [ite_true, X.irrefl, Y.irrefl, ite_false, add_zero]
      ring
    · simp only [hpq, ite_false, zero_add, PairHop]
      by_cases h2 : p.2 = q.2
      · have h3 : p.1 ≠ q.1 := fun h ↦ hpq (Prod.ext h h2)
        by_cases h4 : X.hop p.1 q.1 <;> simp [h2, h3, h4]
        ring
      · by_cases h3 : p.1 = q.1
        · by_cases h4 : Y.hop p.2 q.2 <;> simp [h2, h3, h4]
          ring
        · simp [h2, h3]
  simp only [dotProduct, mulVec, mul_sum, h1, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  have h2 : ∑ p : α × β, ∑ q : α × β,
      (if p.2 = q.2 then (if X.hop p.1 q.1 then w * (Ψ p * Ψ q) else 0) else 0) =
      ∑ b, w * ∑ a, ∑ a', if X.hop a a' then Ψ (a, b) * Ψ (a', b) else 0 := by
    simp only [Fintype.sum_prod_type, sum_ite_eq, mem_univ, ite_true, mul_sum, mul_ite, mul_zero]
    exact sum_comm
  have h3 : ∑ p : α × β, ∑ q : α × β,
      (if p.1 = q.1 then (if Y.hop p.2 q.2 then w * (Ψ p * Ψ q) else 0) else 0) =
      ∑ a, w * ∑ b, ∑ b', if Y.hop b b' then Ψ (a, b) * Ψ (a, b') else 0 := by
    simp only [Fintype.sum_prod_type_right, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun b' _ ↦ ?_
    simp
  have h4 : ∑ p : α × β, (c - X.V p.1 - Y.V p.2) * Ψ p ^ 2 = ∑ p, c * Ψ p ^ 2 -
      ∑ b, ∑ a, X.V a * Ψ (a, b) ^ 2 - ∑ a, ∑ b, Y.V b * Ψ (a, b) ^ 2 := by
    rw [sum_comm (γ := β)]
    simp only [← Fintype.sum_prod_type', ← sum_sub_distrib]
    exact sum_congr rfl fun p _ ↦ by ring
  rw [h2, h3, h4]
  simp only [System.form, sum_sub_distrib]
  ring

/-- **Comparison of two pairs of systems by an injective map of walks.** -/
theorem energy_add_le_form {X₁ : System α} {X₂ : System β} {X₃ : System γ} {X₄ : System δ}
    [Nonempty γ] [Nonempty δ] {w g : ℝ} (hw : 0 ≤ w)
    (h : ∀ k : ℕ, ∃ Φ : (Fin (k + 1) → α × β) → Fin (k + 1) → γ × δ,
      Set.InjOn Φ {z | ∀ t : Fin k, z t.castSucc = z t.succ ∨
        PairHop X₁ X₂ (z t.castSucc) (z t.succ)} ∧
      ∀ z, (∀ t : Fin k, z t.castSucc = z t.succ ∨ PairHop X₁ X₂ (z t.castSucc) (z t.succ)) →
        ∀ t : Fin k,
          (z t.castSucc = z t.succ → Φ z t.castSucc = Φ z t.succ ∧
            X₃.V (Φ z t.castSucc).1 + X₄.V (Φ z t.castSucc).2 + g ≤
              X₁.V (z t.castSucc).1 + X₂.V (z t.castSucc).2) ∧
          (PairHop X₁ X₂ (z t.castSucc) (z t.succ) →
            PairHop X₃ X₄ (Φ z t.castSucc) (Φ z t.succ)))
    {ψ : α → ℝ} {φ : β → ℝ} (hψ : ∑ a, ψ a ^ 2 = 1) (hφ : ∑ b, φ b ^ 2 = 1) :
    X₃.energy w + X₄.energy w + g ≤ X₁.form w ψ + X₂.form w φ := by
  classical
  -- a constant that makes everything nonnegative
  obtain ⟨K, hK⟩ : ∃ K : ℝ, (∀ p : α × β, X₁.V p.1 + X₂.V p.2 ≤ K) ∧
      (∀ p : γ × δ, X₃.V p.1 + X₄.V p.2 ≤ K) := by
    obtain ⟨K₁, h₁⟩ := (Set.finite_range fun p : α × β ↦ X₁.V p.1 + X₂.V p.2).bddAbove
    obtain ⟨K₂, h₂⟩ := (Set.finite_range fun p : γ × δ ↦ X₃.V p.1 + X₄.V p.2).bddAbove
    exact ⟨max K₁ K₂, fun p ↦ (h₁ ⟨p, rfl⟩).trans (le_max_left _ _),
      fun p ↦ (h₂ ⟨p, rfl⟩).trans (le_max_right _ _)⟩
  set K₃ := ∑ a, |X₃.V a| + |w| * Fintype.card γ
  set K₄ := ∑ a, |X₄.V a| + |w| * Fintype.card δ
  obtain ⟨c, hc1, hc2, hc3, hc4⟩ : ∃ c : ℝ, K ≤ c ∧ K ≤ c + g ∧ K₃ + K₄ ≤ c ∧
      X₃.energy w + X₄.energy w < c := by
    refine ⟨|K| + |g| + |K₃ + K₄| + |X₃.energy w + X₄.energy w| + 1, ?_, ?_, ?_, ?_⟩ <;>
    linarith [le_abs_self K, neg_abs_le g, le_abs_self (K₃ + K₄), abs_nonneg K, abs_nonneg g,
      abs_nonneg (K₃ + K₄), abs_nonneg (X₃.energy w + X₄.energy w),
      le_abs_self (X₃.energy w + X₄.energy w)]
  have slices : ∀ Ψ : γ × δ → ℝ, ∑ b, ∑ a, Ψ (a, b) ^ 2 = Ψ ⬝ᵥ Ψ ∧
      ∑ a, ∑ b, Ψ (a, b) ^ 2 = Ψ ⬝ᵥ Ψ ∧ ∑ p, Ψ p ^ 2 = Ψ ⬝ᵥ Ψ := by
    intro Ψ
    refine ⟨?_, ?_, ?_⟩ <;> simp only [dotProduct, ← sq]
    · rw [Fintype.sum_prod_type_right]
    · rw [Fintype.sum_prod_type]
  have main := rayleigh_le_of_walkSum_le (A := pairMatrix X₁ X₂ w (c + g))
    (B := pairMatrix X₃ X₄ w c) (b := c - X₃.energy w - X₄.energy w)
    (x := fun p ↦ ψ p.1 * φ p.2) (pairMatrix_isSymm _ _ _ _) ?_ (pairMatrix_isSymm _ _ _ _)
    (by linarith) ?_ ?_ ?_ ?_
  · rw [dotProduct_pairMatrix] at main
    have e1 : ∑ p : α × β, (ψ p.1 * φ p.2) ^ 2 = 1 := by
      simp only [mul_pow, Fintype.sum_prod_type, ← mul_sum, hφ, mul_one, hψ]
    have e2 : ∑ b, X₁.form w (fun a ↦ ψ a * φ b) = X₁.form w ψ := by
      simp only [mul_comm (ψ _), X₁.form_smul, ← sum_mul, hφ, one_mul]
    have e3 : ∑ a, X₂.form w (fun b ↦ ψ a * φ b) = X₂.form w φ := by
      simp only [X₂.form_smul, ← sum_mul, hψ, one_mul]
    simp only [e1, e2, e3] at main
    linarith
  · intro p q
    rw [pairMatrix]
    split_ifs
    · linarith [hK.1 p]
    · exact hw
    · exact le_rfl
  · intro Ψ
    obtain ⟨s1, s2, s3⟩ := slices Ψ
    have a1 : ∑ b, X₃.form w (fun a ↦ Ψ (a, b)) ≤ K₃ * (Ψ ⬝ᵥ Ψ) := by
      rw [← s1, mul_sum]
      exact sum_le_sum fun b _ ↦ (le_abs_self _).trans (X₃.abs_form_le w _)
    have a2 : ∑ a, X₄.form w (fun b ↦ Ψ (a, b)) ≤ K₄ * (Ψ ⬝ᵥ Ψ) := by
      rw [← s2, mul_sum]
      exact sum_le_sum fun a _ ↦ (le_abs_self _).trans (X₄.abs_form_le w _)
    have a3 : 0 ≤ Ψ ⬝ᵥ Ψ := by
      rw [← s3]
      exact sum_nonneg fun p _ ↦ sq_nonneg _
    rw [dotProduct_pairMatrix, s3]
    nlinarith
  · intro Ψ
    obtain ⟨s1, s2, s3⟩ := slices Ψ
    have a1 : X₃.energy w * (Ψ ⬝ᵥ Ψ) ≤ ∑ b, X₃.form w (fun a ↦ Ψ (a, b)) := by
      rw [← s1, mul_sum]
      exact sum_le_sum fun b _ ↦ X₃.energy_mul_le w _
    have a2 : X₄.energy w * (Ψ ⬝ᵥ Ψ) ≤ ∑ a, X₄.form w (fun b ↦ Ψ (a, b)) := by
      rw [← s2, mul_sum]
      exact sum_le_sum fun a _ ↦ X₄.energy_mul_le w _
    rw [dotProduct_pairMatrix, s3]
    linarith
  · -- the comparison of the walk sums
    intro k
    obtain ⟨Φ, hinj, hΦ⟩ := h k
    set W := {z : Fin (k + 1) → α × β | ∀ t : Fin k, z t.castSucc = z t.succ ∨
      PairHop X₁ X₂ (z t.castSucc) (z t.succ)} with hW
    have hpos : ∀ p q, 0 ≤ pairMatrix X₃ X₄ w c p q := by
      intro p q
      rw [pairMatrix]
      split_ifs
      · linarith [hK.2 p]
      · exact hw
      · exact le_rfl
    calc walkSum (pairMatrix X₁ X₂ w (c + g)) k
        = ∑ z ∈ univ.filter (· ∈ W),
            ∏ t : Fin k, pairMatrix X₁ X₂ w (c + g) (z t.castSucc) (z t.succ) := by
          rw [walkSum]
          refine (sum_filter_of_ne fun z _ hz ↦ ?_).symm
          intro t
          by_contra hcon
          push Not at hcon
          refine hz (prod_eq_zero (mem_univ t) ?_)
          rw [pairMatrix, ite_eq_right hcon.1, ite_eq_right hcon.2]
      _ ≤ ∑ z ∈ univ.filter (· ∈ W),
            ∏ t : Fin k, pairMatrix X₃ X₄ w c (Φ z t.castSucc) (Φ z t.succ) := by
          refine sum_le_sum fun z hz ↦ prod_le_prod₀ (fun t _ ↦ ?_) fun t _ ↦ ?_
          · rw [pairMatrix]
            split_ifs
            · linarith [hK.1 (z t.castSucc)]
            · exact hw
            · exact le_rfl
          · have hz' : z ∈ W := (mem_filter.mp hz).2
            have h1 := hΦ z hz' t
            rcases hz' t with h2 | h2
            · obtain ⟨h3, h4⟩ := h1.1 h2
              rw [pairMatrix, pairMatrix, ite_eq_left h2, ite_eq_left h3]
              linarith
            · have h3 := h1.2 h2
              rw [pairMatrix, pairMatrix, ite_eq_right h2.ne, ite_eq_right h3.ne, ite_eq_left h2,
                ite_eq_left h3]
      _ = ∑ z ∈ (univ.filter (· ∈ W)).image Φ,
            ∏ t : Fin k, pairMatrix X₃ X₄ w c (z t.castSucc) (z t.succ) := by
          rw [sum_image]
          intro z hz z' hz' hzz
          exact hinj (mem_filter.mp hz).2 (mem_filter.mp hz').2 hzz
      _ ≤ walkSum (pairMatrix X₃ X₄ w c) k :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ ↦
            prod_nonneg fun t _ ↦ hpos _ _
  · simp only [dotProduct, ← sq, mul_pow, Fintype.sum_prod_type, ← mul_sum, hφ, mul_one, hψ]

theorem System.energies_nonempty [Nonempty α] (X : System α) (w : ℝ) :
    {E | ∃ ψ : α → ℝ, ∑ a, ψ a ^ 2 = 1 ∧ E = X.form w ψ}.Nonempty := by
  classical
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨_, Pi.single a 1, by simp [Pi.single_apply], rfl⟩

/-- A bound on the energies of all normalized states bounds the lowest energies. -/
theorem energy_add_le_of_form [Nonempty α] [Nonempty β] {X₁ : System α} {X₂ : System β}
    {w e : ℝ} (h : ∀ (ψ : α → ℝ) (φ : β → ℝ), ∑ a, ψ a ^ 2 = 1 → ∑ b, φ b ^ 2 = 1 →
      e ≤ X₁.form w ψ + X₂.form w φ) : e ≤ X₁.energy w + X₂.energy w := by
  rw [← sub_le_iff_le_add]
  refine le_csInf (X₁.energies_nonempty w) ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  refine le_csInf (X₂.energies_nonempty w) ?_
  rintro _ ⟨φ, hφ, rfl⟩
  linarith [h ψ φ hψ hφ]

omit [Fintype α] [Fintype β] in
/-- Isomorphic systems have the same lowest energy. -/
theorem System.energy_congr [Fintype α] [Fintype β] (X : System α) (Y : System β) (w : ℝ)
    (e : α ≃ β) (hh : ∀ a b, X.hop a b ↔ Y.hop (e a) (e b)) (hV : ∀ a, X.V a = Y.V (e a)) :
    X.energy w = Y.energy w := by
  classical
  have key : ∀ φ : β → ℝ, X.form w (fun a ↦ φ (e a)) = Y.form w φ := by
    intro φ
    simp only [System.form]
    rw [← e.sum_comp fun b ↦ Y.V b * φ b ^ 2, ← e.sum_comp fun b ↦ ∑ b', _]
    simp only [hV]
    congr 2
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← e.sum_comp]
    refine sum_congr rfl fun b _ ↦ ?_
    by_cases h : X.hop a b
    · rw [ite_eq_left h, ite_eq_left ((hh a b).mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt (hh a b).mpr h)]
  rw [System.energy, System.energy]
  congr 1
  ext E
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    refine ⟨fun b ↦ ψ (e.symm b), ?_, ?_⟩
    · rw [← hψ, ← e.sum_comp]
      simp
    · rw [← key]
      simp
  · rintro ⟨φ, hφ, rfl⟩
    exact ⟨fun a ↦ φ (e a), by rw [← hφ, ← e.sum_comp], (key φ).symm⟩

end WalkEnergy

end LGT

end
