/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Adjoint
import LGTLean.Net.ProductFormula.MomentGrowth

/-!
# Trotter errors for an unbounded energy of charges

Let `H = D + ∑_a T_a` on the square-summable functions of a set of configurations, where

* `D = ∑_i F_i(q_i)` is a sum of functions, bounded or not, of integer charges `q_i` of the
  configurations, and
* the terms `T_a` are symmetric, bounded by `c_a`, and change every charge by at most one; only the
  terms `a ∈ r_i` change the charge `q_i` (`ManyBody.ChargeSteps`).

In a lattice gauge theory `D` is the electric energy with the masses, the charges are the fluxes of
the links and the occupations of the sites, and the terms are the loops and the hopping terms. This
file bounds the error of the product formulas over `D` and `B = ∑_a T_a`, for every state in the
domain of `D` and without a cutoff. Let `h_i = (F_i(n + 1) - F_i(n - 1)) / 2` be the central
difference, let `σ_i` bound half the second difference `(F_i(n + 1) - 2 F_i(n) + F_i(n - 1)) / 2`,
and let `χ_i = ∑_{a ∈ r_i} c_a`, the constant that also governs the leakage of the charge `q_i`. For
`F_i = (g²/2) n²` one has `h_i = g² n` and `σ_i = g² / 2`.

* First order (`ManyBody.ChargeSteps.norm_lieStep_iterate_sub_le`): the error of `N` steps is at
  most `∑_i χ_i (‖h_i(q_i) ψ‖ + σ_i (1 + 2 χ_i |t|) ‖ψ‖) t² / (2 N)`.
* Second order (`ManyBody.ChargeSteps.norm_strangStep_iterate_sub_le`): the error is of order
  `|t|³ / N²`, with a constant that is a sum over the charges of `χ_i` times moments of `h_i(q_i)`
  of order at most two.

Both constants are sums over the charges of quantities of one charge. For a state whose moments of
each charge are bounded they are proportional to the number of charges, and not to its square.

The double commutator `[B, [D, B]]` need not be bounded: a hopping term does not commute with the
loops around its link, and their commutator is multiplied by the flux. It is bounded relative to the
charges, which suffices.

This file mentions no gauge theory and belongs in QICLean.
-/

open LGT ManyBody.UnitaryFlow
open scoped lp

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M} {ω : κ → ℝ}
  {I τ : Type*} [Fintype τ]

/-- **The terms `T` change the charges `q` by at most one**, and only the terms in `r i` change the
charge `q i`. -/
structure ChargeSteps (b : Module.Basis κ ℂ M) (T : τ → Module.End ℂ M) (q : I → κ → ℤ)
    (r : I → Finset τ) : Prop where
  /-- Every term changes every charge by at most one. -/
  isStep : ∀ a i, IsStep b (q i) (T a)
  /-- The terms outside `r i` do not change the charge `q i`. -/
  eq_of_notMem : ∀ i, ∀ a ∉ r i, ∀ k j, b.repr (T a (b k)) j ≠ 0 → q i j = q i k

variable {H : Module.End ℂ M} {T : τ → Module.End ℂ M} {c : τ → ℝ}

/-- The matrix elements of a symmetric term are symmetric. -/
theorem IsDiagonalAddTerms.repr_ne_zero_symm (h : IsDiagonalAddTerms b H ω T c) {a : τ} {k j : κ}
    (hj : b.repr (T a (b k)) j ≠ 0) : b.repr (T a (b j)) k ≠ 0 := fun h0 ↦ hj (by
  rw [← basisInner_basis_left, ← h.symm, ← star_basisInner, basisInner_basis_left, h0, star_zero])

/-- **A height is a charge**: if the symmetric terms in `r i` raise the height `f i` by at most one
and the others do not raise it, then they change it by at most one, and not at all. -/
theorem IsDiagonalAddTerms.chargeSteps_of_isHeight (h : IsDiagonalAddTerms b H ω T c)
    {f : I → κ → ℕ} {r : I → Finset τ} (hf : ∀ i, IsHeight b T (f i) (r i)) :
    ChargeSteps b T (fun i k ↦ (f i k : ℤ)) r := by
  have h1 : ∀ i, ∀ a ∉ r i, ∀ k j, b.repr (T a (b k)) j ≠ 0 → f i j = f i k := fun i a ha k j hj ↦
    le_antisymm ((hf i).le_of_notMem a ha k j hj)
      ((hf i).le_of_notMem a ha j k (h.repr_ne_zero_symm hj))
  refine ⟨fun a i k j hj ↦ ?_, fun i a ha k j hj ↦ by exact_mod_cast h1 i a ha k j hj⟩
  by_cases ha : a ∈ r i
  · have h2 := (hf i).le_of_mem a ha k j hj
    have h3 := (hf i).le_of_mem a ha j k (h.repr_ne_zero_symm hj)
    rw [abs_le]
    omega
  · rw [h1 i a ha k j hj]; simp

omit [Fintype τ] in
/-- **Charges from heights**: if for every `n` the distance of the charge `q i` to `n` is raised by
the terms in `r i` by at most one, and not by the others, then the terms in `r i` change the charge
by at most one, and the others do not change it. -/
theorem chargeSteps_of_isHeight_natAbs {q : I → κ → ℤ} {r : I → Finset τ}
    (hf : ∀ i (n : ℤ), IsHeight b T (fun k ↦ (q i k - n).natAbs) (r i)) : ChargeSteps b T q r := by
  have h1 : ∀ i, ∀ a ∉ r i, ∀ k j, b.repr (T a (b k)) j ≠ 0 → q i j = q i k := by
    intro i a ha k j hj
    have := (hf i (q i k)).le_of_notMem a ha k j hj
    omega
  refine ⟨fun a i k j hj ↦ ?_, h1⟩
  by_cases ha : a ∈ r i
  · have := (hf i (q i k)).le_of_mem a ha k j hj
    rw [abs_le]
    omega
  · rw [h1 i a ha k j hj]; simp

namespace ChargeSteps

variable [Fintype I] {q : I → κ → ℤ} {r : I → Finset τ} (hs : ChargeSteps b T q r)
  (hH : IsDiagonalAddTerms b H ω T c) {F : I → ℤ → ℝ} (hω : ∀ k, ω k = ∑ i, F i (q i k))
  {σ : I → ℝ} (hσ : ∀ i n, |halfSecondDiff (F i) n| ≤ σ i)

/-! ### Commutators on the span of the basis -/

section Commutators

/-- The moment `‖h_i(q_i) φ‖` of the central difference `h_i` of `F_i`. -/
private def mom (b : Module.Basis κ ℂ M) (q : I → κ → ℤ) (F : I → ℤ → ℝ) (i : I) (φ : M) : ℝ :=
  ‖toL2 b (diagonalEnd b (fun k ↦ (centralDiff (F i) (q i k) : ℂ)) φ)‖

/-- The moment `‖h_i(q_i)² φ‖`. -/
private def mom2 (b : Module.Basis κ ℂ M) (q : I → κ → ℤ) (F : I → ℤ → ℝ) (i : I) (φ : M) : ℝ :=
  ‖toL2 b (diagonalEnd b (fun k ↦ ((centralDiff (F i) (q i k) ^ 2 : ℝ) : ℂ)) φ)‖

omit [Fintype τ] [Fintype I] in
private theorem mom_apply_le (hs : ChargeSteps b T q r) (hσ : ∀ i n, |halfSecondDiff (F i) n| ≤ σ i)
    {a : τ} {C : ℝ} (hT : IsL2Bounded b (T a) C) (i : I) (φ : M) :
    mom b q F i (T a φ) ≤ C * (mom b q F i φ + 2 * σ i * ‖toL2 b φ‖) := by
  have h1 := (hs.isStep a i).isL2Bounded_lie hT (F := centralDiff (F i))
    (abs_centralDiff_add_one_sub_le (hσ i)) φ
  set G := diagonalEnd b fun k ↦ (centralDiff (F i) (q i k) : ℂ) with hG
  have h2 : G (T a φ) = T a (G φ) + ⁅G, T a⁆ φ := by
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      add_sub_cancel]
  change ‖toL2 b (G (T a φ))‖ ≤ _
  rw [h2, map_add]
  refine (norm_add_le _ _).trans ((add_le_add (hT (G φ)) h1).trans_eq ?_)
  change C * mom b q F i φ + _ = _
  ring

omit [Fintype I] in
private theorem mom_mul_le (i j : I) (φ : M) :
    ‖toL2 b (diagonalEnd b (fun k ↦
      ((centralDiff (F j) (q j k) * centralDiff (F i) (q i k) : ℝ) : ℂ)) φ)‖ ≤
      (mom2 b q F i φ + mom2 b q F j φ) / 2 := by
  have h1 : (diagonalEnd b fun k ↦ (((centralDiff (F i) (q i k) ^ 2 +
      centralDiff (F j) (q j k) ^ 2) / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) •
      ((diagonalEnd b fun k ↦ ((centralDiff (F i) (q i k) ^ 2 : ℝ) : ℂ)) +
        diagonalEnd b fun k ↦ ((centralDiff (F j) (q j k) ^ 2 : ℝ) : ℂ)) := b.ext fun k ↦ by
    rw [LinearMap.smul_apply, LinearMap.add_apply, diagonalEnd_basis, diagonalEnd_basis,
      diagonalEnd_basis, ← add_smul, smul_smul]
    congr 1
    push_cast
    ring
  refine (norm_toL2_diagonalEnd_mono (g := fun k ↦ (((centralDiff (F i) (q i k) ^ 2 +
      centralDiff (F j) (q j k) ^ 2) / 2 : ℝ) : ℂ)) (fun k ↦ ?_) φ).trans ?_
  · rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ _ / 2), ← sq_abs (centralDiff (F i) _),
      ← sq_abs (centralDiff (F j) _)]
    linarith [sq_nonneg (|centralDiff (F i) (q i k)| - |centralDiff (F j) (q j k)|)]
  · rw [h1, LinearMap.smul_apply, map_smul, norm_smul, Complex.norm_real, LinearMap.add_apply,
      map_add, Real.norm_of_nonneg (by norm_num)]
    calc _ ≤ 1 / 2 * (mom2 b q F i φ + mom2 b q F j φ) := by gcongr; exact norm_add_le _ _
      _ = _ := by ring

include hs hω

/-- `[D, B] = ∑_i ∑_{a ∈ r_i} [F_i(q_i), T_a]`. -/
theorem lie_diagonalEnd_sum : ⁅diagonalEnd b fun k ↦ (ω k : ℂ), ∑ a, T a⁆ =
    ∑ i, ∑ a ∈ r i, ⁅diagonalEnd b fun k ↦ (F i (q i k) : ℂ), T a⁆ := by
  have h1 : (fun k ↦ (ω k : ℂ)) = fun k ↦ ∑ i, (F i (q i k) : ℂ) := funext fun k ↦ by
    rw [hω]; push_cast; rfl
  rw [h1, diagonalEnd_sum, ProductFormula.finset_sum_lie]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ProductFormula.lie_finset_sum]
  exact (Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦
    lie_diagonalEnd_eq_zero (hs.eq_of_notMem i a ha) (F i)).symm

variable (hc : ∀ a, 0 ≤ c a) (hT : ∀ a, IsL2Bounded b (T a) (c a))

include hσ hc hT

private theorem norm_lie_le (φ : M) :
    ‖toL2 b (⁅diagonalEnd b fun k ↦ (ω k : ℂ), ∑ a, T a⁆ φ)‖ ≤
      ∑ i, (∑ a ∈ r i, c a) * (mom b q F i φ + σ i * ‖toL2 b φ‖) := by
  rw [hs.lie_diagonalEnd_sum hω, LinearMap.sum_apply, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [LinearMap.sum_apply, map_sum, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦
    (hs.isStep a i).norm_lie_diagonalEnd_le (hc a) (hT a) (hσ i) φ)

private theorem norm_lie_lie_le [DecidableEq τ] {L : ℕ} {s : ℝ}
    (hL : ∀ a, (Finset.univ.filter fun i ↦ a ∈ r i).card ≤ L)
    (hsσ : ∀ a, ∑ i with a ∈ r i, σ i ≤ s) (φ : M) :
    ‖toL2 b (⁅diagonalEnd b fun k ↦ (ω k : ℂ), ⁅diagonalEnd b fun k ↦ (ω k : ℂ), ∑ a, T a⁆⁆ φ)‖ ≤
      ∑ i, (∑ a ∈ r i, c a) * (L * mom2 b q F i φ + 2 * s * mom b q F i φ +
        s * σ i * ‖toL2 b φ‖) := by
  have hσ0 : ∀ i, 0 ≤ σ i := fun i ↦ (abs_nonneg _).trans (hσ i 0)
  have hm : ∀ i, 0 ≤ mom b q F i φ := fun i ↦ norm_nonneg _
  have hm2 : ∀ i, 0 ≤ mom2 b q F i φ := fun i ↦ norm_nonneg _
  -- the double commutator with the charges `i` and `j` of the term `a`
  set X : τ → I → I → ℝ := fun a i j ↦ c a * ((mom2 b q F i φ + mom2 b q F j φ) / 2 +
    σ j * mom b q F i φ + σ i * mom b q F j φ + σ i * σ j * ‖toL2 b φ‖) with hX
  have h1 : (fun k ↦ (ω k : ℂ)) = fun k ↦ ∑ i, (F i (q i k) : ℂ) := funext fun k ↦ by
    rw [hω]; push_cast; rfl
  have h2 : ∀ i, ∀ a, ⁅diagonalEnd b fun k ↦ (ω k : ℂ),
      ⁅diagonalEnd b fun k ↦ (F i (q i k) : ℂ), T a⁆⁆ =
        ∑ j with a ∈ r j, ⁅diagonalEnd b fun k ↦ (F j (q j k) : ℂ),
          ⁅diagonalEnd b fun k ↦ (F i (q i k) : ℂ), T a⁆⁆ := by
    intro i a
    rw [h1, diagonalEnd_sum, ProductFormula.finset_sum_lie]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
      lie_diagonalEnd_eq_zero (fun k l hl ↦ ?_) (F j)).symm
    rw [repr_lie_diagonalEnd] at hl
    exact hs.eq_of_notMem j a (by simpa using hj) k l (right_ne_zero_of_mul hl)
  have h3 : ‖toL2 b (⁅diagonalEnd b fun k ↦ (ω k : ℂ),
      ⁅diagonalEnd b fun k ↦ (ω k : ℂ), ∑ a, T a⁆⁆ φ)‖ ≤
      ∑ i, ∑ a ∈ r i, ∑ j with a ∈ r j, X a i j := by
    rw [hs.lie_diagonalEnd_sum hω, ProductFormula.lie_finset_sum, LinearMap.sum_apply, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [ProductFormula.lie_finset_sum, LinearMap.sum_apply, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [h2, LinearMap.sum_apply, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    refine ((hs.isStep a i).norm_lie_lie_diagonalEnd_le (hs.isStep a j) (hc a) (hT a) (hσ i)
      (hσ j) φ).trans (mul_le_mul_of_nonneg_left ?_ (hc a))
    change _ + σ j * mom b q F i φ + σ i * mom b q F j φ + _ ≤ _
    gcongr
    exact mom_mul_le i j φ
  -- exchange the sums over the charges and the terms
  have h4 : ∀ Y : I → τ → ℝ, ∑ i, ∑ a ∈ r i, Y i a = ∑ a, ∑ i with a ∈ r i, Y i a := fun Y ↦
    Finset.sum_comm' (by simp)
  refine h3.trans ?_
  simp only [Finset.sum_mul]
  rw [h4, h4]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  set S := Finset.univ.filter fun i ↦ a ∈ r i with hS
  have h5 : ∑ i ∈ S, ∑ j ∈ S, X a i j = ∑ i ∈ S, c a * (S.card * mom2 b q F i φ +
      2 * (∑ j ∈ S, σ j) * mom b q F i φ + (∑ j ∈ S, σ j) * σ i * ‖toL2 b φ‖) := by
    simp only [hX, ← Finset.mul_sum]
    congr 1
    simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, nsmul_eq_mul, mul_assoc]
    ring
  rw [h5]
  have h6 : (S.card : ℝ) ≤ L := by exact_mod_cast hL a
  have h7 := hsσ a
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hc a)
  have := hm i; have := hm2 i; have := hσ0 i
  gcongr

private theorem norm_lie_sum_lie_le {rel : τ → Finset τ} {g : ℝ}
    (hcomm : ∀ a, ∀ a' ∉ rel a, Commute (T a') (T a) ∧ ∀ i, a ∈ r i → a' ∉ r i)
    (hg : ∀ a, ∑ a' ∈ rel a, c a' ≤ g) (φ : M) :
    ‖toL2 b (⁅∑ a, T a, ⁅diagonalEnd b fun k ↦ (ω k : ℂ), ∑ a, T a⁆⁆ φ)‖ ≤
      2 * g * ∑ i, (∑ a ∈ r i, c a) * (mom b q F i φ + 2 * σ i * ‖toL2 b φ‖) := by
  have hσ0 : ∀ i, 0 ≤ σ i := fun i ↦ (abs_nonneg _).trans (hσ i 0)
  have hm : ∀ i φ, 0 ≤ mom b q F i φ := fun i φ ↦ norm_nonneg _
  rw [hs.lie_diagonalEnd_sum hω, ProductFormula.lie_finset_sum, LinearMap.sum_apply, map_sum,
    Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [ProductFormula.lie_finset_sum, LinearMap.sum_apply, map_sum, Finset.sum_mul, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
  set Y := ⁅diagonalEnd b fun k ↦ (F i (q i k) : ℂ), T a⁆ with hY
  have h1 : ⁅∑ a, T a, Y⁆ = ∑ a' ∈ rel a, ⁅T a', Y⁆ := by
    rw [ProductFormula.finset_sum_lie]
    refine (Finset.sum_subset (Finset.subset_univ _) fun a' _ ha' ↦ ?_).symm
    obtain ⟨h2, h3⟩ := hcomm a a' ha'
    have h4 := lie_diagonalEnd_eq_zero (hs.eq_of_notMem i a' (h3 i ha)) (F i)
    rw [hY, ProductFormula.ring_lie_comm, ProductFormula.ring_lie_lie_eq_zero_of_commute
      (commute_iff_lie_eq.2 h4) h2.symm, neg_zero]
  have h2 : ∀ a', ‖toL2 b (⁅T a', Y⁆ φ)‖ ≤
      2 * c a' * (c a * (mom b q F i φ + 2 * σ i * ‖toL2 b φ‖)) := fun a' ↦ by
    have hYb : ∀ φ, ‖toL2 b (Y φ)‖ ≤ c a * (mom b q F i φ + σ i * ‖toL2 b φ‖) := fun φ ↦
      (hs.isStep a i).norm_lie_diagonalEnd_le (hc a) (hT a) (hσ i) φ
    rw [Ring.lie_def, LinearMap.sub_apply, map_sub, mul_apply_eq_comp, mul_apply_eq_comp]
    have h5 := mom_apply_le hs hσ (hT a') i φ
    have := hc a; have := hc a'; have := hσ0 i; have := hm i φ
    calc _ ≤ c a' * (c a * (mom b q F i φ + σ i * ‖toL2 b φ‖)) +
          c a * (c a' * (mom b q F i φ + 2 * σ i * ‖toL2 b φ‖) + σ i * (c a' * ‖toL2 b φ‖)) := by
          refine (norm_sub_le _ _).trans (add_le_add ((hT a' _).trans ?_) ((hYb _).trans ?_))
          · exact mul_le_mul_of_nonneg_left (hYb φ) (hc a')
          · gcongr
            exact hT a' φ
      _ = _ := by ring
  rw [h1, LinearMap.sum_apply, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a' _ ↦ h2 a').trans ?_)
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have := hc a; have := hσ0 i; have := hm i φ
  gcongr
  exact hg a

end Commutators

/-! ### The product formulas -/

section Main

variable {α A : ℝ} (hα : 0 ≤ α) (hA : 0 ≤ A)
  (hrel : ∀ i k, centralDiff (F i) (q i k) ^ 2 ≤ α * |ω k| + A)

variable (b ω q F) in
/-- **The moment `‖h_i(q_i) x‖`** of a state `x` in the domain of `ω`, where `h_i` is the central
difference of `F_i`. -/
def moment (i : I) (x : (diagonalFlow ω).generatorGraph) : ℝ :=
  ‖graphMul b ω (fun k ↦ centralDiff (F i) (q i k)) x‖

variable (b ω q F) in
/-- **The second moment `‖h_i(q_i)² x‖`** of a state `x` in the domain of `ω`. -/
def moment₂ (i : I) (x : (diagonalFlow ω).generatorGraph) : ℝ :=
  ‖graphMul b ω (fun k ↦ centralDiff (F i) (q i k) ^ 2) x‖

omit [Fintype I] in
include hrel in
private theorem abs_centralDiff_le (i : I) (k : κ) :
    |centralDiff (F i) (q i k)| ≤ α * |ω k| + (A + 1) := by
  have h1 := hrel i k
  rw [← sq_abs] at h1
  nlinarith [sq_nonneg (|centralDiff (F i) (q i k)| - 1), abs_nonneg (centralDiff (F i) (q i k))]

omit [Fintype I] in
include hrel in
private theorem abs_centralDiff_sq_le (i : I) (k : κ) :
    |centralDiff (F i) (q i k) ^ 2| ≤ α * |ω k| + (A + 1) := by
  rw [abs_of_nonneg (sq_nonneg _)]
  linarith [hrel i k]

omit [Fintype I] in
include hα hA hrel in
/-- **The moments of a finite superposition** are computed on the span of the basis. -/
theorem moment_toGraph {D : Module.End ℂ M}
    (hD : (diagonalFlow ω).IsInvariantCore (toL2 b) D) (i : I) (φ : M) :
    moment b ω q F i (hD.toGraph φ) =
      ‖toL2 b (diagonalEnd b (fun k ↦ (centralDiff (F i) (q i k) : ℂ)) φ)‖ := by
  rw [moment, graphMul_toGraph hα (by linarith) (abs_centralDiff_le hrel i)]

omit [Fintype I] in
include hα hA hrel in
theorem moment₂_toGraph {D : Module.End ℂ M}
    (hD : (diagonalFlow ω).IsInvariantCore (toL2 b) D) (i : I) (φ : M) :
    moment₂ b ω q F i (hD.toGraph φ) =
      ‖toL2 b (diagonalEnd b (fun k ↦ ((centralDiff (F i) (q i k) ^ 2 : ℝ) : ℂ)) φ)‖ := by
  rw [moment₂, graphMul_toGraph hα (by linarith) (abs_centralDiff_sq_le hrel i)]

include hs hH hσ

omit [Fintype I] hσ in
private theorem hasChargeRate (i : I) :
    HasChargeRate b (q i) (∑ a, T a) (∑ a ∈ r i, c a) :=
  hasChargeRate_sum (r i) (fun a _ ↦ hs.isStep a i) (fun a _ ↦ hH.bounded a) (hs.eq_of_notMem i)

include hα hA hrel

omit [Fintype I] in
/-- **Growth of the first moment of a charge**, in the interaction picture of the product formula:
at most `2 σ_i χ_i` in a unit of time. -/
theorem moment_le (i : I) (x z : (diagonalFlow ω).generatorGraph) (s ρ u : ℝ)
    (hz : boundedFlow (extendL2 b (∑ a, T a)) (hH.isSymmetric_sum _) u z.val.1 = diagonalFlow ω ρ
      ((diagonalFlow ω).perturb (extendL2 b (∑ a, T a)) (hH.isSymmetric_sum _) s x.val.1)) :
    moment b ω q F i z ≤ moment b ω q F i x +
      2 * σ i * (∑ a ∈ r i, c a) * (|s| + |u|) * ‖x.val.1‖ :=
  norm_graphMul_perturb_le (hs.hasChargeRate hH i) (hH.isL2Bounded_sum _)
    (abs_centralDiff_add_one_sub_le (hσ i)) (hH.isSymmetric_sum _) (hH.sum_nonneg _) hα
    (by linarith) (abs_centralDiff_le hrel i) x z s ρ u hz

omit [Fintype I] in
/-- **Growth of the second moment of a charge.** -/
theorem moment₂_le (i : I) (x z : (diagonalFlow ω).generatorGraph) (s : ℝ)
    (hz : z.val.1 = (diagonalFlow ω).perturb (extendL2 b (∑ a, T a)) (hH.isSymmetric_sum _) s
      x.val.1) :
    moment₂ b ω q F i z ≤ moment₂ b ω q F i x +
      2 * (2 * σ i * ∑ a ∈ r i, c a) * |s| * moment b ω q F i x +
        ((2 * σ i * (∑ a ∈ r i, c a) * |s|) ^ 2 +
          2 * σ i * (2 * σ i * ∑ a ∈ r i, c a) * |s|) * ‖x.val.1‖ :=
  norm_graphMul_sq_perturb_le (hs.hasChargeRate hH i) (hH.isL2Bounded_sum _)
    (abs_centralDiff_add_one_sub_le (hσ i)) (hH.isSymmetric_sum _) (hH.sum_nonneg _) hα
    (by linarith) (abs_centralDiff_le hrel i) (abs_centralDiff_sq_le hrel i) x z s hz

include hω

/-- The commutator `[D, B]` on the domain of `D`. -/
private theorem exists_isCommutator : ∃ C : (diagonalFlow ω).generatorGraph →L[ℂ] ℓ²(κ, ℂ),
    (diagonalFlow ω).IsCommutator (extendL2 b (∑ a, T a)) C ∧
      (∀ m, C ((isInvariantCore_diagonalEnd b ω).toGraph m) =
        -Complex.I • toL2 b (⁅diagonalEnd b fun k ↦ (ω k : ℂ), ∑ a, T a⁆ m)) ∧
      ∀ z, ‖C z‖ ≤ ∑ i, (∑ a ∈ r i, c a) * (moment b ω q F i z + σ i * ‖z.val.1‖) := by
  set hD := isInvariantCore_diagonalEnd b ω
  have hσ0 : ∀ i, 0 ≤ σ i := fun i ↦ (abs_nonneg _).trans (hσ i 0)
  have hχ : ∀ i, 0 ≤ ∑ a ∈ r i, c a := fun i ↦ hH.sum_nonneg _
  have h1 : ∀ m, ‖toL2 b (⁅diagonalEnd b fun k ↦ (ω k : ℂ), ∑ a, T a⁆ m)‖ ≤
      ∑ i, (∑ a ∈ r i, c a) * (moment b ω q F i (hD.toGraph m) +
        σ i * ‖(hD.toGraph m).val.1‖) := fun m ↦ by
    simp only [moment_toGraph hα hA hrel hD, hD.toGraph_fst]
    exact hs.norm_lie_le hω hσ hH.nonneg hH.bounded m
  set R := ∑ i, (∑ a ∈ r i, c a) *
    (‖graphMul b ω (fun k ↦ centralDiff (F i) (q i k))‖ + σ i) with hR
  have h2 : ∀ m, ‖toL2 b (⁅diagonalEnd b fun k ↦ (ω k : ℂ), ∑ a, T a⁆ m)‖ ≤
      R * ‖toL2 b m‖ + R * ‖toL2 b (diagonalEnd b (fun k ↦ (ω k : ℂ)) m)‖ := fun m ↦ by
    refine (h1 m).trans ?_
    rw [← mul_add, hR, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_assoc, add_mul]
    have h3 : ‖hD.toGraph m‖ ≤ ‖toL2 b m‖ + ‖toL2 b (diagonalEnd b (fun k ↦ (ω k : ℂ)) m)‖ := by
      refine max_le ?_ ?_
      · exact le_add_of_nonneg_right (norm_nonneg _)
      · refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (norm_nonneg _))
        change ‖(hD.toGraph m).val.2‖ = _
        rw [hD.toGraph_snd, norm_smul, norm_neg, Complex.norm_I, one_mul]
    have := hχ i; have := hσ0 i
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (hχ i)
    · exact ((graphMul b ω _).le_opNorm _).trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (hσ0 i)
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hχ i)
    (add_nonneg (norm_nonneg _) (hσ0 i))
  obtain ⟨C, hC, hC', -⟩ := hD.exists_isCommutator (extendL2_toL2 (hH.isL2Bounded_sum _)) hR0 hR0 h2
  exact ⟨C, hC, hC', hD.norm_commutator_le hC' (by unfold moment; fun_prop) h1⟩

variable {U : UnitaryFlow ℓ²(κ, ℂ)} (hU : IsGeneratedBy b U H)

include hU

/-- **The first-order product formula for an unbounded energy of charges.** Let
`H = D + ∑_a T_a` with `D = ∑_i F_i(q_i)`, where the terms change the charges `q_i` by at most one,
and only the terms in `r_i` change `q_i`. With `χ_i = ∑_{a ∈ r_i} c_a`, with the central difference
`h_i` of `F_i`, and with half its second difference at most `σ_i`, for every `x` in the domain of
`D`

`‖(e^{-itD/N} e^{-itB/N})^N x - e^{-itH} x‖ ≤
  ∑_i χ_i (‖h_i(q_i) x‖ + σ_i (1 + 2 χ_i |t|) ‖x‖) t² / (2 N)`. -/
theorem norm_lieStep_iterate_sub_le (x : (diagonalFlow ω).generatorGraph) (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖(fun y ↦ diagonalFlow ω (t / N) (boundedFlow (extendL2 b (∑ a, T a)) (hH.isSymmetric_sum _)
        (t / N) y))^[N] x.val.1 - U t x.val.1‖ ≤
      (∑ i, (∑ a ∈ r i, c a) * (moment b ω q F i x +
        σ i * (1 + 2 * (∑ a ∈ r i, c a) * |t|) * ‖x.val.1‖)) / 2 * (|t| ^ 2 / N) := by
  have hσ0 : ∀ i, 0 ≤ σ i := fun i ↦ (abs_nonneg _).trans (hσ i 0)
  have hχ : ∀ i, 0 ≤ ∑ a ∈ r i, c a := fun i ↦ hH.sum_nonneg _
  rw [hU.eq_perturb hH.apply_basis' (hH.isL2Bounded_sum _) (hH.isSymmetric_sum _)]
  obtain ⟨C, hC, -, h1⟩ := hs.exists_isCommutator hH hω hσ hα hA hrel
  refine (diagonalFlow ω).norm_lieStep_iterate_sub_perturb_le _ _ t (fun ρ s hst ↦ ?_) hN
  obtain ⟨w, hw, -⟩ := exists_perturb_mem_generatorGraph (hH.isSymmetric_sum Finset.univ)
    x.property s
  set y : (diagonalFlow ω).generatorGraph := ⟨_, hw⟩ with hy
  refine (hC.norm_conj_sub_le (fun ρ z ↦ ?_) h1 y ρ).trans ?_
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [moment, graphMul_applyGraph hα (by linarith) (abs_centralDiff_le hrel i),
      LinearIsometry.norm_map]
    congr 3
    exact LinearIsometry.norm_map _ _
  · refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left ?_ (hχ i)) (abs_nonneg _)
    have h2 := hs.moment_le hH hσ hα hA hrel i x y s 0 0 (by
      rw [UnitaryFlow.map_zero, UnitaryFlow.map_zero])
    have h3 : ‖y.val.1‖ = ‖x.val.1‖ := LinearIsometry.norm_map _ _
    rw [h3]
    have := hσ0 i; have := hχ i
    calc _ ≤ moment b ω q F i x + 2 * σ i * (∑ a ∈ r i, c a) * (|t| + |0|) * ‖x.val.1‖ +
          σ i * ‖x.val.1‖ := by
          refine add_le_add_left (h2.trans ?_) _
          gcongr
      _ = _ := by rw [abs_zero]; ring

/-- **The symmetric second-order product formula for an unbounded energy of charges.** In the
notation of `ManyBody.ChargeSteps.norm_lieStep_iterate_sub_le`, let a term change at most `L`
charges, with the sum of their `σ_i` at most `s`, and let the terms that share a charge with a term
or do not commute with it have total norm at most `g`. For every `x` in the domain of `D`

`‖(e^{-itD/2N} e^{-itB/N} e^{-itD/2N})^N x - e^{-itH} x‖ ≤ (K₂ / 12 + K₁ / 24) |t|³ / N²`

with
* `K₂ = 2 g ∑_i χ_i (‖h_i(q_i) x‖ + 2 σ_i (1 + 2 χ_i |t|) ‖x‖)`,
* `K₁ = ∑_i χ_i (L m_i + 2 s (‖h_i(q_i) x‖ + 2 σ_i χ_i |t| ‖x‖) + s σ_i ‖x‖)`,
* `m_i = ‖h_i(q_i)² x‖ + 4 σ_i χ_i |t| ‖h_i(q_i) x‖ + 4 σ_i² χ_i |t| (χ_i |t| + 1) ‖x‖`. -/
theorem norm_strangStep_iterate_sub_le [DecidableEq τ] {L : ℕ} {s : ℝ}
    (hL : ∀ a, (Finset.univ.filter fun i ↦ a ∈ r i).card ≤ L)
    (hsσ : ∀ a, ∑ i with a ∈ r i, σ i ≤ s) (hs0 : 0 ≤ s) {rel : τ → Finset τ} {g : ℝ}
    (hcomm : ∀ a, ∀ a' ∉ rel a, Commute (T a') (T a) ∧ ∀ i, a ∈ r i → a' ∉ r i)
    (hg : ∀ a, ∑ a' ∈ rel a, c a' ≤ g) (hg0 : 0 ≤ g)
    (x : (diagonalFlow ω).generatorGraph) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖(fun y ↦ diagonalFlow ω (t / N / 2) (boundedFlow (extendL2 b (∑ a, T a))
        (hH.isSymmetric_sum _) (t / N) (diagonalFlow ω (t / N / 2) y)))^[N] x.val.1 -
          U t x.val.1‖ ≤
      ((2 * g * ∑ i, (∑ a ∈ r i, c a) * (moment b ω q F i x +
          2 * σ i * (1 + 2 * (∑ a ∈ r i, c a) * |t|) * ‖x.val.1‖)) / 12 +
        (∑ i, (∑ a ∈ r i, c a) *
          (L * (moment₂ b ω q F i x + 4 * σ i * (∑ a ∈ r i, c a) * |t| * moment b ω q F i x +
              4 * σ i ^ 2 * (∑ a ∈ r i, c a) * |t| * ((∑ a ∈ r i, c a) * |t| + 1) * ‖x.val.1‖) +
            2 * s * (moment b ω q F i x + 2 * σ i * (∑ a ∈ r i, c a) * |t| * ‖x.val.1‖) +
            s * σ i * ‖x.val.1‖)) / 24) * (|t| ^ 3 / N ^ 2) := by
  have hσ0 : ∀ i, 0 ≤ σ i := fun i ↦ (abs_nonneg _).trans (hσ i 0)
  have hχ : ∀ i, 0 ≤ ∑ a ∈ r i, c a := fun i ↦ hH.sum_nonneg _
  set hD := isInvariantCore_diagonalEnd b ω
  rw [hU.eq_perturb hH.apply_basis' (hH.isL2Bounded_sum _) (hH.isSymmetric_sum _)]
  obtain ⟨C, hC, hC', -⟩ := hs.exists_isCommutator hH hω hσ hα hA hrel
  -- the bounds of the double commutators on the domain
  set p₂ : (diagonalFlow ω).generatorGraph → ℝ := fun z ↦ 2 * g * ∑ i, (∑ a ∈ r i, c a) *
    (moment b ω q F i z + 2 * σ i * ‖z.val.1‖) with hp₂
  set p₁ : (diagonalFlow ω).generatorGraph → ℝ := fun z ↦ ∑ i, (∑ a ∈ r i, c a) *
    (L * moment₂ b ω q F i z + 2 * s * moment b ω q F i z + s * σ i * ‖z.val.1‖) with hp₁
  have hpV : ∀ ρ z, p₁ ((diagonalFlow ω).applyGraph ρ z) = p₁ z := fun ρ z ↦ by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : ‖((diagonalFlow ω).applyGraph ρ z).val.1‖ = ‖z.val.1‖ :=
      LinearIsometry.norm_map _ _
    rw [h1, moment, moment₂, graphMul_applyGraph hα (by linarith) (abs_centralDiff_le hrel i),
      graphMul_applyGraph hα (by linarith) (abs_centralDiff_sq_le hrel i),
      LinearIsometry.norm_map, LinearIsometry.norm_map]
    rfl
  refine hC.norm_strangStep_iterate_sub_perturb_le _
    (hD.norm_lie_commutator_le (extendL2_toL2 (hH.isL2Bounded_sum _)) hC hC' (p := p₂)
      (by rw [hp₂]; unfold moment; fun_prop) fun m ↦ ?_)
    (fun z ρ ↦ hD.norm_conj_commutator_sub_le hC' (p := p₁)
      (by rw [hp₁]; unfold moment moment₂; fun_prop) hpV (fun m ↦ ?_) ρ z)
    hpV x.property t (fun z v hv hz ↦ ?_) (fun z v ρ u hv hu hz ↦ ?_) hN
  · simp only [hp₂, moment_toGraph hα hA hrel hD, hD.toGraph_fst]
    exact hs.norm_lie_sum_lie_le hω hσ hH.nonneg hH.bounded hcomm hg m
  · simp only [hp₁, moment_toGraph hα hA hrel hD, moment₂_toGraph hα hA hrel hD, hD.toGraph_fst]
    exact hs.norm_lie_lie_le hω hσ hH.nonneg hH.bounded hL hsσ m
  · refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hχ i)
    have h1 := hs.moment_le hH hσ hα hA hrel i x z v 0 0 (by
      rw [UnitaryFlow.map_zero, UnitaryFlow.map_zero, hz])
    have h2 := hs.moment₂_le hH hσ hα hA hrel i x z v hz
    have h3 : ‖z.val.1‖ = ‖x.val.1‖ := by rw [hz]; exact LinearIsometry.norm_map _ _
    have := hσ0 i; have := hχ i
    have hm : 0 ≤ moment b ω q F i x := norm_nonneg _
    rw [abs_zero, add_zero] at h1
    have h4 : moment b ω q F i z ≤ moment b ω q F i x +
        2 * σ i * (∑ a ∈ r i, c a) * |t| * ‖x.val.1‖ := h1.trans (by gcongr)
    have h5 : moment₂ b ω q F i z ≤ moment₂ b ω q F i x +
        4 * σ i * (∑ a ∈ r i, c a) * |t| * moment b ω q F i x +
          4 * σ i ^ 2 * (∑ a ∈ r i, c a) * |t| * ((∑ a ∈ r i, c a) * |t| + 1) * ‖x.val.1‖ := by
      refine h2.trans ?_
      calc _ ≤ moment₂ b ω q F i x +
            2 * (2 * σ i * ∑ a ∈ r i, c a) * |t| * moment b ω q F i x +
              ((2 * σ i * (∑ a ∈ r i, c a) * |t|) ^ 2 +
                2 * σ i * (2 * σ i * ∑ a ∈ r i, c a) * |t|) * ‖x.val.1‖ := by gcongr
        _ = _ := by ring
    rw [h3]
    gcongr
  · have h3 : ‖z.val.1‖ = ‖x.val.1‖ := by
      rw [← LinearIsometry.norm_map (boundedFlow (extendL2 b (∑ a, T a))
        (hH.isSymmetric_sum _) u), hz, LinearIsometry.norm_map, LinearIsometry.norm_map]
    simp only [hp₂]
    rw [h3]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left ?_ (hχ i)) (by positivity)
    have := hσ0 i; have := hχ i
    calc _ ≤ moment b ω q F i x + 2 * σ i * (∑ a ∈ r i, c a) * (|t| + |t|) * ‖x.val.1‖ +
          2 * σ i * ‖x.val.1‖ := by
          refine add_le_add_left ((hs.moment_le hH hσ hα hA hrel i x z v ρ u hz).trans ?_) _
          gcongr
      _ = _ := by ring

end Main

end ChargeSteps

end ManyBody

end
