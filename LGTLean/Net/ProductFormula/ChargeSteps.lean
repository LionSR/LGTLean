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

* `D = ∑_i E_i` is a sum of real functions of the configurations, bounded or not, in general
  functions of charges, and
* the terms `T_a` are symmetric and bounded by `c_a`, and only the terms `a ∈ r_i` change `E_i`,
  with a derivative `h_i` and a curvature `σ_i` (`ManyBody.IsEnergyStep`, `ManyBody.ChargeSteps`).

There are two families of examples. If `E_i = a_i q_i² + a'_i q_i + a''_i` for a real charge `q_i`
that the terms change by at most `m_i`, then `h_i = m_i (2 a_i q_i + a'_i)` and `σ_i = m_i² |a_i|`
(`ManyBody.chargeSteps_quadratic`). The charge need not be an integer, so that background fields and
the weights of a compact group are included. If `E_i = F_i(q_i)` for an integer charge that the
terms change by at most one, then `h_i` is the central difference `(F_i(n + 1) - F_i(n - 1)) / 2`
and `σ_i` bounds half the second difference (`ManyBody.chargeSteps_int`). In a lattice gauge theory
`D` is the electric energy with the masses, the charges are the fluxes of the links and the
occupations of the sites, and the terms are the loops and the hopping terms.

This file bounds the error of the product formulas over `D` and `B = ∑_a T_a`, for every state in
the domain of `D` and without a cutoff. Let `χ_i = ∑_{a ∈ r_i} c_a`, the constant that also governs
the leakage of the charge `q_i`.

* First order (`ManyBody.ChargeSteps.norm_lieStep_iterate_sub_le`): the error of `N` steps is at
  most `∑_i χ_i (‖h_i ψ‖ + σ_i (1 + 2 χ_i |t|) ‖ψ‖) t² / (2 N)`.
* Second order (`ManyBody.ChargeSteps.norm_strangStep_iterate_sub_le`): the error is of order
  `|t|³ / N²`, with a constant that is a sum over `i` of `χ_i` times moments of `h_i` of order at
  most two.

Both constants are sums over `i` of quantities of one charge. For a state whose moments of each
charge are bounded they are proportional to the number of charges, and not to its square.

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

/-- **An energy of charges and terms that change them by bounded amounts.** The energies `E i` have
the derivatives `h i` and the curvatures `σ i` along the terms in `r i`
(`ManyBody.IsEnergyStep`), and the other terms change neither `E i` nor `h i`. -/
structure ChargeSteps (b : Module.Basis κ ℂ M) (T : τ → Module.End ℂ M) (E h : I → κ → ℝ)
    (σ : I → ℝ) (r : I → Finset τ) : Prop where
  /-- The curvatures are nonnegative. -/
  nonneg : ∀ i, 0 ≤ σ i
  /-- The terms in `r i` change the energy `E i` with the derivative `h i`. -/
  step : ∀ i, ∀ a ∈ r i, IsEnergyStep b (E i) (h i) (σ i) (T a)
  /-- The terms outside `r i` do not change `E i` and `h i`. -/
  eq_of_notMem : ∀ i, ∀ a ∉ r i, ∀ k j, b.repr (T a (b k)) j ≠ 0 → E i j = E i k ∧ h i j = h i k

variable {H : Module.End ℂ M} {T : τ → Module.End ℂ M} {c : τ → ℝ}

omit [Fintype τ] in
/-- **Quadratic energies of real charges** `E_i = a_i q_i² + a'_i q_i + a''_i`, for charges `q_i`
that the terms in `r i` change by at most `m_i`. The derivative is `m_i (2 a_i q_i + a'_i)` and the
curvature `m_i² |a_i|`. -/
theorem chargeSteps_quadratic {q : I → κ → ℝ} {r : I → Finset τ} {m : I → ℝ} (hm : ∀ i, 0 < m i)
    (hq : ∀ i, ∀ a ∈ r i, IsStep b (q i) (m i) (T a))
    (h0 : ∀ i, ∀ a ∉ r i, ∀ k j, b.repr (T a (b k)) j ≠ 0 → q i j = q i k) (a a' a'' : I → ℝ) :
    ChargeSteps b T (fun i k ↦ a i * q i k ^ 2 + a' i * q i k + a'' i)
      (fun i k ↦ m i * (2 * a i * q i k + a' i)) (fun i ↦ m i ^ 2 * |a i|) r where
  nonneg i := by positivity
  step i t ht := isEnergyStep_quadratic (hm i) (hq i t ht) _ _ _
  eq_of_notMem i t ht k j hj := by rw [h0 i t ht k j hj]; exact ⟨rfl, rfl⟩

omit [Fintype τ] in
/-- **Functions of integer charges** `E_i = F_i(q_i)`, for charges `q_i` that the terms in `r i`
change by at most one. The derivative is the central difference, and the curvature bounds half the
second difference. -/
theorem chargeSteps_int {q : I → κ → ℤ} {r : I → Finset τ}
    (hq : ∀ i, ∀ a ∈ r i, ∀ k j, b.repr (T a (b k)) j ≠ 0 → |q i j - q i k| ≤ 1)
    (h0 : ∀ i, ∀ a ∉ r i, ∀ k j, b.repr (T a (b k)) j ≠ 0 → q i j = q i k) {F : I → ℤ → ℝ}
    {σ : I → ℝ} (hσ : ∀ i n, |halfSecondDiff (F i) n| ≤ σ i) :
    ChargeSteps b T (fun i k ↦ F i (q i k)) (fun i k ↦ centralDiff (F i) (q i k)) σ r where
  nonneg i := (abs_nonneg _).trans (hσ i 0)
  step i t ht := isEnergyStep_int (hq i t ht) (hσ i)
  eq_of_notMem i t ht k j hj := by rw [h0 i t ht k j hj]; exact ⟨rfl, rfl⟩

omit [Fintype τ] in
/-- **Charges from heights**: if for every `n` the distance of the charge `q` to `n` is raised by
the terms in `s` by at most one, and not by the others, then the terms in `s` change the charge by
at most one, and the others do not change it. -/
theorem abs_sub_le_of_isHeight_natAbs {q : κ → ℤ} {s : Finset τ}
    (hf : ∀ n : ℤ, IsHeight b T (fun k ↦ (q k - n).natAbs) s) :
    (∀ a ∈ s, ∀ k j, b.repr (T a (b k)) j ≠ 0 → |q j - q k| ≤ 1) ∧
      ∀ a ∉ s, ∀ k j, b.repr (T a (b k)) j ≠ 0 → q j = q k := by
  refine ⟨fun a ha k j hj ↦ ?_, fun a ha k j hj ↦ ?_⟩
  · have := (hf (q k)).le_of_mem a ha k j hj
    rw [abs_le]
    omega
  · have := (hf (q k)).le_of_notMem a ha k j hj
    omega

/-- **The unitary group of a sum of bounded terms** is the only one that the sum generates. -/
theorem IsDiagonalAddTerms.eq_boundedFlow (h : IsDiagonalAddTerms b H ω T c)
    {W : UnitaryFlow ℓ²(κ, ℂ)} (hW : IsGeneratedBy b W (∑ a, T a)) :
    W = boundedFlow (extendL2 b (∑ a, T a)) (h.isSymmetric_sum _) := by
  have h1 : IsDiagonalAddTerms b (∑ a, T a) 0 T c :=
    { h with apply_basis := fun k ↦ by rw [LinearMap.sum_apply]; simp }
  rw [hW.eq_perturb h1.apply_basis' (h1.isL2Bounded_sum _) (h1.isSymmetric_sum _)]
  have h2 : diagonalFlow (0 : κ → ℝ) = trivialFlow ℓ²(κ, ℂ) := by
    refine UnitaryFlow.ext fun t x ↦ lp.ext (funext fun k ↦ ?_)
    rw [diagonalFlow_apply]
    simp [trivialFlow]
  rw [h2]
  rfl

namespace ChargeSteps

variable [Fintype I] {E h : I → κ → ℝ} {σ : I → ℝ} {r : I → Finset τ}
  (hs : ChargeSteps b T E h σ r) (hH : IsDiagonalAddTerms b H ω T c) (hω : ∀ k, ω k = ∑ i, E i k)

omit [Fintype τ] [Fintype I] in
include hs in
/-- Every term changes every energy as in `ManyBody.IsEnergyStep`. -/
theorem isEnergyStep (i : I) (a : τ) : IsEnergyStep b (E i) (h i) (σ i) (T a) := by
  by_cases ha : a ∈ r i
  · exact hs.step i a ha
  · exact isEnergyStep_of_eq (hs.nonneg i) (fun k j hj ↦ (hs.eq_of_notMem i a ha k j hj).1)
      fun k j hj ↦ (hs.eq_of_notMem i a ha k j hj).2

/-! ### Commutators on the span of the basis -/

section Commutators

/-- The moment `‖h_i φ‖`. -/
private def mom (b : Module.Basis κ ℂ M) (h : I → κ → ℝ) (i : I) (φ : M) : ℝ :=
  ‖toL2 b (diagonalEnd b (fun k ↦ (h i k : ℂ)) φ)‖

/-- The moment `‖h_i² φ‖`. -/
private def mom2 (b : Module.Basis κ ℂ M) (h : I → κ → ℝ) (i : I) (φ : M) : ℝ :=
  ‖toL2 b (diagonalEnd b (fun k ↦ ((h i k ^ 2 : ℝ) : ℂ)) φ)‖

omit [Fintype τ] [Fintype I] in
private theorem mom_apply_le (hs : ChargeSteps b T E h σ r)
    {a : τ} {C : ℝ} (hC : 0 ≤ C) (hT : IsL2Bounded b (T a) C) (i : I) (φ : M) :
    mom b h i (T a φ) ≤ C * (mom b h i φ + 2 * σ i * ‖toL2 b φ‖) := by
  have hσ := hs.nonneg i
  have h1 := (hs.isEnergyStep i a).isStep.isL2Bounded_lie (by positivity) hC hT φ
  set G := diagonalEnd b fun k ↦ (h i k : ℂ) with hG
  have h2 : G (T a φ) = T a (G φ) + ⁅G, T a⁆ φ := by
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      add_sub_cancel]
  change ‖toL2 b (G (T a φ))‖ ≤ _
  rw [h2, map_add]
  refine (norm_add_le _ _).trans ((add_le_add (hT (G φ)) h1).trans_eq ?_)
  change C * mom b h i φ + _ = _
  ring

omit [Fintype I] in
private theorem mom_mul_le (i j : I) (φ : M) :
    ‖toL2 b (diagonalEnd b (fun k ↦
      ((h j k * h i k : ℝ) : ℂ)) φ)‖ ≤
      (mom2 b h i φ + mom2 b h j φ) / 2 := by
  have h1 : (diagonalEnd b fun k ↦ (((h i k ^ 2 +
      h j k ^ 2) / 2 : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) •
      ((diagonalEnd b fun k ↦ ((h i k ^ 2 : ℝ) : ℂ)) +
        diagonalEnd b fun k ↦ ((h j k ^ 2 : ℝ) : ℂ)) := b.ext fun k ↦ by
    rw [LinearMap.smul_apply, LinearMap.add_apply, diagonalEnd_basis, diagonalEnd_basis,
      diagonalEnd_basis, ← add_smul, smul_smul]
    congr 1
    push_cast
    ring
  refine (norm_toL2_diagonalEnd_mono (g := fun k ↦ (((h i k ^ 2 +
      h j k ^ 2) / 2 : ℝ) : ℂ)) (fun k ↦ ?_) φ).trans ?_
  · rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ _ / 2), ← sq_abs (h i _),
      ← sq_abs (h j _)]
    linarith [sq_nonneg (|h i k| - |h j k|)]
  · rw [h1, LinearMap.smul_apply, map_smul, norm_smul, Complex.norm_real, LinearMap.add_apply,
      map_add, Real.norm_of_nonneg (by norm_num)]
    calc _ ≤ 1 / 2 * (mom2 b h i φ + mom2 b h j φ) := by gcongr; exact norm_add_le _ _
      _ = _ := by ring

include hs hω

/-- `[D, B] = ∑_i ∑_{a ∈ r_i} [F_i(q_i), T_a]`. -/
theorem lie_diagonalEnd_sum : ⁅diagonalEnd b fun k ↦ (ω k : ℂ), ∑ a, T a⁆ =
    ∑ i, ∑ a ∈ r i, ⁅diagonalEnd b fun k ↦ (E i k : ℂ), T a⁆ := by
  have h1 : (fun k ↦ (ω k : ℂ)) = fun k ↦ ∑ i, (E i k : ℂ) := funext fun k ↦ by
    rw [hω]; push_cast; rfl
  rw [h1, diagonalEnd_sum, ProductFormula.finset_sum_lie]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ProductFormula.lie_finset_sum]
  exact (Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦
    lie_diagonalEnd_eq_zero fun k j hj ↦ (hs.eq_of_notMem i a ha k j hj).1).symm

variable (hc : ∀ a, 0 ≤ c a) (hT : ∀ a, IsL2Bounded b (T a) (c a))

include hc hT

private theorem norm_lie_le (φ : M) :
    ‖toL2 b (⁅diagonalEnd b fun k ↦ (ω k : ℂ), ∑ a, T a⁆ φ)‖ ≤
      ∑ i, (∑ a ∈ r i, c a) * (mom b h i φ + σ i * ‖toL2 b φ‖) := by
  rw [hs.lie_diagonalEnd_sum hω, LinearMap.sum_apply, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [LinearMap.sum_apply, map_sum, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦
    (hs.isEnergyStep i a).norm_lie_diagonalEnd_le (hs.nonneg i) (hc a) (hT a) φ)

private theorem norm_lie_lie_le [DecidableEq τ] {L : ℕ} {s : ℝ}
    (hL : ∀ a, (Finset.univ.filter fun i ↦ a ∈ r i).card ≤ L)
    (hsσ : ∀ a, ∑ i with a ∈ r i, σ i ≤ s) (φ : M) :
    ‖toL2 b (⁅diagonalEnd b fun k ↦ (ω k : ℂ), ⁅diagonalEnd b fun k ↦ (ω k : ℂ), ∑ a, T a⁆⁆ φ)‖ ≤
      ∑ i, (∑ a ∈ r i, c a) * (L * mom2 b h i φ + 2 * s * mom b h i φ +
        s * σ i * ‖toL2 b φ‖) := by
  have hσ0 := hs.nonneg
  have hm : ∀ i, 0 ≤ mom b h i φ := fun i ↦ norm_nonneg _
  have hm2 : ∀ i, 0 ≤ mom2 b h i φ := fun i ↦ norm_nonneg _
  -- the double commutator with the charges `i` and `j` of the term `a`
  set X : τ → I → I → ℝ := fun a i j ↦ c a * ((mom2 b h i φ + mom2 b h j φ) / 2 +
    σ j * mom b h i φ + σ i * mom b h j φ + σ i * σ j * ‖toL2 b φ‖) with hX
  have h1 : (fun k ↦ (ω k : ℂ)) = fun k ↦ ∑ i, (E i k : ℂ) := funext fun k ↦ by
    rw [hω]; push_cast; rfl
  have h2 : ∀ i, ∀ a, ⁅diagonalEnd b fun k ↦ (ω k : ℂ),
      ⁅diagonalEnd b fun k ↦ (E i k : ℂ), T a⁆⁆ =
        ∑ j with a ∈ r j, ⁅diagonalEnd b fun k ↦ (E j k : ℂ),
          ⁅diagonalEnd b fun k ↦ (E i k : ℂ), T a⁆⁆ := by
    intro i a
    rw [h1, diagonalEnd_sum, ProductFormula.finset_sum_lie]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦
      lie_diagonalEnd_eq_zero fun k l hl ↦ ?_).symm
    rw [repr_lie_diagonalEnd] at hl
    exact (hs.eq_of_notMem j a (by simpa using hj) k l (right_ne_zero_of_mul hl)).1
  have h3 : ‖toL2 b (⁅diagonalEnd b fun k ↦ (ω k : ℂ),
      ⁅diagonalEnd b fun k ↦ (ω k : ℂ), ∑ a, T a⁆⁆ φ)‖ ≤
      ∑ i, ∑ a ∈ r i, ∑ j with a ∈ r j, X a i j := by
    rw [hs.lie_diagonalEnd_sum hω, ProductFormula.lie_finset_sum, LinearMap.sum_apply, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [ProductFormula.lie_finset_sum, LinearMap.sum_apply, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [h2, LinearMap.sum_apply, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    refine ((hs.isEnergyStep i a).norm_lie_lie_diagonalEnd_le (hs.isEnergyStep j a) (hs.nonneg i)
      (hs.nonneg j) (hc a) (hT a) φ).trans (mul_le_mul_of_nonneg_left ?_ (hc a))
    change _ + σ j * mom b h i φ + σ i * mom b h j φ + _ ≤ _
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
  have h5 : ∑ i ∈ S, ∑ j ∈ S, X a i j = ∑ i ∈ S, c a * (S.card * mom2 b h i φ +
      2 * (∑ j ∈ S, σ j) * mom b h i φ + (∑ j ∈ S, σ j) * σ i * ‖toL2 b φ‖) := by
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
      2 * g * ∑ i, (∑ a ∈ r i, c a) * (mom b h i φ + 2 * σ i * ‖toL2 b φ‖) := by
  have hσ0 := hs.nonneg
  have hm : ∀ i φ, 0 ≤ mom b h i φ := fun i φ ↦ norm_nonneg _
  rw [hs.lie_diagonalEnd_sum hω, ProductFormula.lie_finset_sum, LinearMap.sum_apply, map_sum,
    Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [ProductFormula.lie_finset_sum, LinearMap.sum_apply, map_sum, Finset.sum_mul, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
  set Y := ⁅diagonalEnd b fun k ↦ (E i k : ℂ), T a⁆ with hY
  have h1 : ⁅∑ a, T a, Y⁆ = ∑ a' ∈ rel a, ⁅T a', Y⁆ := by
    rw [ProductFormula.finset_sum_lie]
    refine (Finset.sum_subset (Finset.subset_univ _) fun a' _ ha' ↦ ?_).symm
    obtain ⟨h2, h3⟩ := hcomm a a' ha'
    have h4 := lie_diagonalEnd_eq_zero fun k j hj ↦ (hs.eq_of_notMem i a' (h3 i ha) k j hj).1
    rw [hY, ProductFormula.ring_lie_comm, ProductFormula.ring_lie_lie_eq_zero_of_commute
      (commute_iff_lie_eq.2 h4) h2.symm, neg_zero]
  have h2 : ∀ a', ‖toL2 b (⁅T a', Y⁆ φ)‖ ≤
      2 * c a' * (c a * (mom b h i φ + 2 * σ i * ‖toL2 b φ‖)) := fun a' ↦ by
    have hYb : ∀ φ, ‖toL2 b (Y φ)‖ ≤ c a * (mom b h i φ + σ i * ‖toL2 b φ‖) := fun φ ↦
      (hs.isEnergyStep i a).norm_lie_diagonalEnd_le (hs.nonneg i) (hc a) (hT a) φ
    rw [Ring.lie_def, LinearMap.sub_apply, map_sub, mul_apply_eq_comp, mul_apply_eq_comp]
    have h5 := mom_apply_le hs (hc a') (hT a') i φ
    have := hc a; have := hc a'; have := hσ0 i; have := hm i φ
    calc _ ≤ c a' * (c a * (mom b h i φ + σ i * ‖toL2 b φ‖)) +
          c a * (c a' * (mom b h i φ + 2 * σ i * ‖toL2 b φ‖) + σ i * (c a' * ‖toL2 b φ‖)) := by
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
  (hrel : ∀ i k, h i k ^ 2 ≤ α * |ω k| + A)

variable (b ω h) in
/-- **The moment `‖h_i x‖`** of the derivative `h_i` of the energy `E_i`, for a state `x` in the
domain of `ω`. -/
def moment (i : I) (x : (diagonalFlow ω).generatorGraph) : ℝ :=
  ‖graphMul b ω (h i) x‖

variable (b ω h) in
/-- **The second moment `‖h_i² x‖`** of a state `x` in the domain of `ω`. -/
def moment₂ (i : I) (x : (diagonalFlow ω).generatorGraph) : ℝ :=
  ‖graphMul b ω (fun k ↦ h i k ^ 2) x‖

/-! ### The constants of the product formulas -/

section Constants

variable {χ χ' : I → ℝ}

variable (b ω h σ χ) in
/-- **The constant of the first-order formula**,
`(1/2) ∑_i χ_i (‖h_i x‖ + σ_i (1 + 2 χ_i |t|) ‖x‖)`. -/
def lieConstant (x : (diagonalFlow ω).generatorGraph) (t : ℝ) : ℝ :=
  (∑ i, χ i * (moment b ω h i x + σ i * (1 + 2 * χ i * |t|) * ‖x.val.1‖)) / 2

variable (b ω h σ χ) in
/-- **The constant of the symmetric second-order formula**, `K₂ / 12 + K₁ / 24` with
* `K₂ = 2 g ∑_i χ_i (‖h_i x‖ + 2 σ_i (1 + 2 χ_i |t|) ‖x‖)`,
* `K₁ = ∑_i χ_i (L m_i + 2 s (‖h_i x‖ + 2 σ_i χ_i |t| ‖x‖) + s σ_i ‖x‖)`,
* `m_i = ‖h_i² x‖ + 4 σ_i χ_i |t| ‖h_i x‖ + 4 σ_i² χ_i |t| (χ_i |t| + 1) ‖x‖`. -/
def strangConstant (L : ℕ) (s g : ℝ) (x : (diagonalFlow ω).generatorGraph) (t : ℝ) : ℝ :=
  (2 * g * ∑ i, χ i * (moment b ω h i x + 2 * σ i * (1 + 2 * χ i * |t|) * ‖x.val.1‖)) / 12 +
    (∑ i, χ i * (L * (moment₂ b ω h i x + 4 * σ i * χ i * |t| * moment b ω h i x +
        4 * σ i ^ 2 * χ i * |t| * (χ i * |t| + 1) * ‖x.val.1‖) +
      2 * s * (moment b ω h i x + 2 * σ i * χ i * |t| * ‖x.val.1‖) + s * σ i * ‖x.val.1‖)) / 24

variable (hσ : ∀ i, 0 ≤ σ i) (h0 : ∀ i, 0 ≤ χ i) (hχ : ∀ i, χ i ≤ χ' i)
include hσ h0 hχ

theorem lieConstant_mono (x : (diagonalFlow ω).generatorGraph) (t : ℝ) :
    lieConstant b ω h σ χ x t ≤ lieConstant b ω h σ χ' x t := by
  have h1 : ∀ i, 0 ≤ moment b ω h i x := fun _ ↦ norm_nonneg _
  have h2 := fun i ↦ (h0 i).trans (hχ i)
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) zero_le_two
  have := hσ i; have := h0 i; have := hχ i; have := h1 i; have := h2 i
  refine mul_le_mul (hχ i) ?_ (by positivity) (h2 i)
  gcongr

theorem strangConstant_mono {L : ℕ} {s g : ℝ} (hs : 0 ≤ s) (hg : 0 ≤ g)
    (x : (diagonalFlow ω).generatorGraph) (t : ℝ) :
    strangConstant b ω h σ χ L s g x t ≤ strangConstant b ω h σ χ' L s g x t := by
  have h1 : ∀ i, 0 ≤ moment b ω h i x := fun _ ↦ norm_nonneg _
  have h2 : ∀ i, 0 ≤ moment₂ b ω h i x := fun _ ↦ norm_nonneg _
  have h3 := fun i ↦ (h0 i).trans (hχ i)
  refine add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)) (by norm_num))
    (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num))
  all_goals
    have := hσ i; have := h0 i; have := hχ i; have := h1 i; have := h2 i; have := h3 i
    refine mul_le_mul (hχ i) ?_ (by positivity) (h3 i)
    gcongr

end Constants

omit [Fintype I] in
include hrel in
private theorem abs_deriv_le (i : I) (k : κ) :
    |h i k| ≤ α * |ω k| + (A + 1) := by
  have h1 := hrel i k
  rw [← sq_abs] at h1
  nlinarith [sq_nonneg (|h i k| - 1), abs_nonneg (h i k)]

omit [Fintype I] in
include hrel in
private theorem sq_abs_le (i : I) (k : κ) :
    |h i k ^ 2| ≤ α * |ω k| + (A + 1) := by
  rw [abs_of_nonneg (sq_nonneg _)]
  linarith [hrel i k]

omit [Fintype I] in
include hα hA hrel in
/-- The moments do not change under the evolution generated by `ω`. -/
theorem moment_applyGraph (i : I) (ρ : ℝ) (z : (diagonalFlow ω).generatorGraph) :
    moment b ω h i ((diagonalFlow ω).applyGraph ρ z) = moment b ω h i z := by
  rw [moment, graphMul_applyGraph hα (by linarith) (abs_deriv_le hrel i), LinearIsometry.norm_map]
  rfl

omit [Fintype I] in
include hα hA hrel in
theorem moment₂_applyGraph (i : I) (ρ : ℝ) (z : (diagonalFlow ω).generatorGraph) :
    moment₂ b ω h i ((diagonalFlow ω).applyGraph ρ z) = moment₂ b ω h i z := by
  rw [moment₂, graphMul_applyGraph hα (by linarith) (sq_abs_le hrel i), LinearIsometry.norm_map]
  rfl

omit [Fintype I] in
include hα hA hrel in
/-- **The moments of a finite superposition** are computed on the span of the basis. -/
theorem moment_toGraph {D : Module.End ℂ M}
    (hD : (diagonalFlow ω).IsInvariantCore (toL2 b) D) (i : I) (φ : M) :
    moment b ω h i (hD.toGraph φ) =
      ‖toL2 b (diagonalEnd b (fun k ↦ (h i k : ℂ)) φ)‖ := by
  rw [moment, graphMul_toGraph hα (by linarith) (abs_deriv_le hrel i)]

omit [Fintype I] in
include hα hA hrel in
theorem moment₂_toGraph {D : Module.End ℂ M}
    (hD : (diagonalFlow ω).IsInvariantCore (toL2 b) D) (i : I) (φ : M) :
    moment₂ b ω h i (hD.toGraph φ) =
      ‖toL2 b (diagonalEnd b (fun k ↦ ((h i k ^ 2 : ℝ) : ℂ)) φ)‖ := by
  rw [moment₂, graphMul_toGraph hα (by linarith) (sq_abs_le hrel i)]

include hs hH

omit [Fintype I] in
private theorem hasRate (i : I) : HasRate b (h i) (∑ a, T a) (2 * σ i) (∑ a ∈ r i, c a) :=
  hasRate_sum (mul_nonneg zero_le_two (hs.nonneg i)) (r i) (fun a _ ↦ (hs.isEnergyStep i a).isStep)
    (fun a _ ↦ hH.nonneg a) (fun a _ ↦ hH.bounded a)
    fun a ha k j hj ↦ (hs.eq_of_notMem i a ha k j hj).2

include hα hA hrel

omit [Fintype I] in
/-- **Growth of the first moment of a derivative**, in the interaction picture of the product
formula: at most `2 σ_i χ_i` in a unit of time. -/
theorem moment_le (i : I) (x z : (diagonalFlow ω).generatorGraph) (s ρ u : ℝ)
    (hz : boundedFlow (extendL2 b (∑ a, T a)) (hH.isSymmetric_sum _) u z.val.1 = diagonalFlow ω ρ
      ((diagonalFlow ω).perturb (extendL2 b (∑ a, T a)) (hH.isSymmetric_sum _) s x.val.1)) :
    moment b ω h i z ≤ moment b ω h i x +
      2 * σ i * (∑ a ∈ r i, c a) * (|s| + |u|) * ‖x.val.1‖ :=
  norm_graphMul_perturb_le (hs.hasRate hH i) (hH.isL2Bounded_sum _)
    (mul_nonneg zero_le_two (hs.nonneg i)) (hH.isSymmetric_sum _) (hH.sum_nonneg _) hα
    (by linarith) (abs_deriv_le hrel i) x z s ρ u hz

omit [Fintype I] in
/-- **Growth of the second moment of a derivative.** -/
theorem moment₂_le (i : I) (x z : (diagonalFlow ω).generatorGraph) (s : ℝ)
    (hz : z.val.1 = (diagonalFlow ω).perturb (extendL2 b (∑ a, T a)) (hH.isSymmetric_sum _) s
      x.val.1) :
    moment₂ b ω h i z ≤ moment₂ b ω h i x +
      2 * (2 * σ i * ∑ a ∈ r i, c a) * |s| * moment b ω h i x +
        ((2 * σ i * (∑ a ∈ r i, c a) * |s|) ^ 2 +
          2 * σ i * (2 * σ i * ∑ a ∈ r i, c a) * |s|) * ‖x.val.1‖ :=
  norm_graphMul_sq_perturb_le (hs.hasRate hH i) (hH.isL2Bounded_sum _)
    (mul_nonneg zero_le_two (hs.nonneg i)) (hH.isSymmetric_sum _) (hH.sum_nonneg _) hα
    (by linarith) (abs_deriv_le hrel i) (sq_abs_le hrel i) x z s hz

include hω

/-- The commutator `[D, B]` on the domain of `D`. -/
private theorem exists_isCommutator : ∃ C : (diagonalFlow ω).generatorGraph →L[ℂ] ℓ²(κ, ℂ),
    (diagonalFlow ω).IsCommutator (extendL2 b (∑ a, T a)) C ∧
      (∀ m, C ((isInvariantCore_diagonalEnd b ω).toGraph m) =
        -Complex.I • toL2 b (⁅diagonalEnd b fun k ↦ (ω k : ℂ), ∑ a, T a⁆ m)) ∧
      ∀ z, ‖C z‖ ≤ ∑ i, (∑ a ∈ r i, c a) * (moment b ω h i z + σ i * ‖z.val.1‖) := by
  set hD := isInvariantCore_diagonalEnd b ω
  have hσ0 := hs.nonneg
  have hχ : ∀ i, 0 ≤ ∑ a ∈ r i, c a := fun i ↦ hH.sum_nonneg _
  have h1 : ∀ m, ‖toL2 b (⁅diagonalEnd b fun k ↦ (ω k : ℂ), ∑ a, T a⁆ m)‖ ≤
      ∑ i, (∑ a ∈ r i, c a) * (moment b ω h i (hD.toGraph m) +
        σ i * ‖(hD.toGraph m).val.1‖) := fun m ↦ by
    simp only [moment_toGraph hα hA hrel hD, hD.toGraph_fst]
    exact hs.norm_lie_le hω hH.nonneg hH.bounded m
  set R := ∑ i, (∑ a ∈ r i, c a) *
    (‖graphMul b ω (h i)‖ + σ i) with hR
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

/-- **The commutators of the energy with the single terms.** There are operators `C_a` on the domain
of `D` that extend `-i [D, T_a]`, with
* `‖C_a z‖ ≤ c_a ∑_{i, a ∈ r_i} (‖h_i z‖ + σ_i ‖z‖)`, and
* `‖e^{-iρD} C_a e^{iρD} z - C_a z‖ ≤
  c_a ∑_{i, a ∈ r_i} (L ‖h_i² z‖ + 2 s ‖h_i z‖ + s σ_i ‖z‖) |ρ|`, if a term changes at most `L`
  energies, with the sum of their `σ_i` at most `s`. -/
theorem exists_isCommutator_term [DecidableEq τ] :
    ∃ C : τ → (diagonalFlow ω).generatorGraph →L[ℂ] ℓ²(κ, ℂ),
      (∀ a, (diagonalFlow ω).IsCommutator (extendL2 b (T a)) (C a)) ∧
      (∀ a z, ‖C a z‖ ≤ c a * ∑ i with a ∈ r i, (moment b ω h i z + σ i * ‖z.val.1‖)) ∧
      ∀ (L : ℕ) (s : ℝ), (∀ a, (Finset.univ.filter fun i ↦ a ∈ r i).card ≤ L) →
        (∀ a, ∑ i with a ∈ r i, σ i ≤ s) → ∀ a ρ z,
          ‖diagonalFlow ω ρ (C a ((diagonalFlow ω).applyGraph (-ρ) z)) - C a z‖ ≤
            (c a * ∑ i with a ∈ r i, (L * moment₂ b ω h i z + 2 * s * moment b ω h i z +
              s * σ i * ‖z.val.1‖)) * |ρ| := by
  set hD := isInvariantCore_diagonalEnd b ω
  -- the theory with the single term `a`
  set T₁ : τ → Unit → Module.End ℂ M := fun a _ ↦ T a with hT₁
  set r₁ : τ → I → Finset Unit := fun a i ↦ if a ∈ r i then Finset.univ else ∅ with hr₁
  have hs₁ : ∀ a, ChargeSteps b (T₁ a) E h σ (r₁ a) := fun a ↦
    ⟨hs.nonneg, fun i _ _ ↦ hs.isEnergyStep i a, fun i _ ha k j hj ↦ hs.eq_of_notMem i a
      (fun h1 ↦ ha (by simp [hr₁, h1])) k j hj⟩
  have hH₁ : ∀ a, IsDiagonalAddTerms b (diagonalEnd b (fun k ↦ (ω k : ℂ)) + T a) ω (T₁ a)
      fun _ ↦ c a := fun a ↦
    ⟨fun k ↦ by simp [hT₁, diagonalEnd_basis], fun _ ↦ hH.nonneg a, fun _ ↦ hH.bounded a,
      fun _ ↦ hH.symm a⟩
  have hsum : ∀ (a : τ) (X : I → ℝ), ∑ i, (∑ _x ∈ r₁ a i, c a) * X i =
      c a * ∑ i with a ∈ r i, X i := fun a X ↦ by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases ha : a ∈ r i <;> simp [hr₁, ha]
  have hmem : ∀ (a : τ) (x : Unit) (i : I), x ∈ r₁ a i ↔ a ∈ r i := fun a x i ↦ by
    by_cases ha : a ∈ r i <;> simp [hr₁, ha]
  have hT : ∀ a, ∑ x, T₁ a x = T a := fun a ↦ by simp [hT₁]
  have h1 : ∀ a, ∃ C : (diagonalFlow ω).generatorGraph →L[ℂ] ℓ²(κ, ℂ),
      (diagonalFlow ω).IsCommutator (extendL2 b (T a)) C ∧
        (∀ m, C (hD.toGraph m) = -Complex.I • toL2 b (⁅diagonalEnd b fun k ↦ (ω k : ℂ), T a⁆ m)) ∧
          ∀ z, ‖C z‖ ≤ c a * ∑ i with a ∈ r i, (moment b ω h i z + σ i * ‖z.val.1‖) := fun a ↦ by
    have h2 := (hs₁ a).exists_isCommutator (hH₁ a) hω hα hA hrel
    simpa only [hsum, hT] using h2
  choose C hC hC' hC₁ using h1
  refine ⟨C, hC, hC₁, fun L s hL hsσ a ρ z ↦ ?_⟩
  have h2 := fun m ↦ (hs₁ a).norm_lie_lie_le hω (hH₁ a).nonneg (hH₁ a).bounded (L := L) (s := s)
    (fun x ↦ by simpa only [hmem] using hL a) (fun x ↦ by simpa only [hmem] using hsσ a) m
  simp only [hsum, hT] at h2
  refine hD.norm_conj_commutator_sub_le (hC' a) (p := fun z ↦ c a * ∑ i with a ∈ r i,
    (L * moment₂ b ω h i z + 2 * s * moment b ω h i z + s * σ i * ‖z.val.1‖))
    (by unfold moment moment₂; fun_prop) (fun ρ z ↦ ?_) (fun m ↦ ?_) ρ z
  · simp only [moment_applyGraph hα hA hrel, moment₂_applyGraph hα hA hrel]
    congr 2; funext i; congr 2
    exact LinearIsometry.norm_map _ _
  · simp only [moment_toGraph hα hA hrel hD, moment₂_toGraph hα hA hrel hD, hD.toGraph_fst]
    exact h2 m

omit [Fintype I] hω in
/-- **A term changes the moment of a derivative by a bounded amount**:
`‖h_i T_a z‖ ≤ c_a (‖h_i z‖ + 2 σ_i ‖z‖)`. -/
theorem moment_term_le {a : τ} {C : (diagonalFlow ω).generatorGraph →L[ℂ] ℓ²(κ, ℂ)}
    (hC : (diagonalFlow ω).IsCommutator (extendL2 b (T a)) C) (i : I)
    (z : (diagonalFlow ω).generatorGraph) :
    moment b ω h i ⟨_, hC z⟩ ≤ c a * (moment b ω h i z + 2 * σ i * ‖z.val.1‖) := by
  set hD := isInvariantCore_diagonalEnd b ω
  have hcont : Continuous fun z : (diagonalFlow ω).generatorGraph ↦
      (⟨_, hC z⟩ : (diagonalFlow ω).generatorGraph) := Continuous.subtype_mk (by fun_prop) _
  unfold moment
  refine hD.denseRange_toGraph.induction_on (p := fun z ↦ ‖graphMul b ω (h i) ⟨_, hC z⟩‖ ≤
    c a * (‖graphMul b ω (h i) z‖ + 2 * σ i * ‖z.val.1‖)) z
    (isClosed_le (by fun_prop) (by fun_prop)) fun m ↦ ?_
  have h1 : (⟨_, hC (hD.toGraph m)⟩ : (diagonalFlow ω).generatorGraph) = hD.toGraph (T a m) :=
    graph_ext (((congrArg _ (hD.toGraph_fst m)).trans (extendL2_toL2 (hH.bounded a) m)).trans
      (hD.toGraph_fst _).symm)
  have h2 := mom_apply_le hs (hH.nonneg a) (hH.bounded a) i m
  have h3 := moment_toGraph hα hA hrel hD i
  unfold moment at h3
  rw [h1, h3, h3, hD.toGraph_fst]
  exact h2

variable {U : UnitaryFlow ℓ²(κ, ℂ)} (hU : IsGeneratedBy b U H)

include hU

/-- **The first-order product formula for an unbounded energy of charges.** Let
`H = D + ∑_a T_a` with `D = ∑_i E_i`, where the terms in `r_i` change the energy `E_i` with the
derivative `h_i` and the curvature `σ_i`, and the other terms do not change it, and let
`∑_{a ∈ r_i} c_a ≤ χ_i`. For every `x` in the domain of `D`

`‖(e^{-itD/N} e^{-itB/N})^N x - e^{-itH} x‖ ≤
  ∑_i χ_i (‖h_i x‖ + σ_i (1 + 2 χ_i |t|) ‖x‖) t² / (2 N)`. -/
theorem norm_lieStep_iterate_sub_le {χ : I → ℝ} (hχ₀ : ∀ i, ∑ a ∈ r i, c a ≤ χ i)
    (x : (diagonalFlow ω).generatorGraph) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖(fun y ↦ diagonalFlow ω (t / N) (boundedFlow (extendL2 b (∑ a, T a)) (hH.isSymmetric_sum _)
        (t / N) y))^[N] x.val.1 - U t x.val.1‖ ≤
      lieConstant b ω h σ χ x t * (|t| ^ 2 / N) := by
  have hσ0 := hs.nonneg
  have hχ : ∀ i, 0 ≤ ∑ a ∈ r i, c a := fun i ↦ hH.sum_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (lieConstant_mono hσ0 hχ hχ₀ x t) (by positivity))
  unfold lieConstant
  rw [hU.eq_perturb hH.apply_basis' (hH.isL2Bounded_sum _) (hH.isSymmetric_sum _)]
  obtain ⟨C, hC, -, h1⟩ := hs.exists_isCommutator hH hω hα hA hrel
  refine (diagonalFlow ω).norm_lieStep_iterate_sub_perturb_le _ _ t (fun ρ s hst ↦ ?_) hN
  obtain ⟨w, hw, -⟩ := exists_perturb_mem_generatorGraph (hH.isSymmetric_sum Finset.univ)
    x.property s
  set y : (diagonalFlow ω).generatorGraph := ⟨_, hw⟩ with hy
  refine (hC.norm_conj_sub_le (fun ρ z ↦ ?_) h1 y ρ).trans ?_
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [moment, graphMul_applyGraph hα (by linarith) (abs_deriv_le hrel i),
      LinearIsometry.norm_map]
    congr 3
    exact LinearIsometry.norm_map _ _
  · refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left ?_ (hχ i)) (abs_nonneg _)
    have h2 := hs.moment_le hH hα hA hrel i x y s 0 0 (by
      rw [UnitaryFlow.map_zero, UnitaryFlow.map_zero])
    have h3 : ‖y.val.1‖ = ‖x.val.1‖ := LinearIsometry.norm_map _ _
    rw [h3]
    have := hσ0 i; have := hχ i
    calc _ ≤ moment b ω h i x + 2 * σ i * (∑ a ∈ r i, c a) * (|t| + |0|) * ‖x.val.1‖ +
          σ i * ‖x.val.1‖ := by
          refine add_le_add_left (h2.trans ?_) _
          gcongr
      _ = _ := by rw [abs_zero]; ring

/-- **The symmetric second-order product formula for an unbounded energy of charges.** In the
notation of `ManyBody.ChargeSteps.norm_lieStep_iterate_sub_le`, let a term change at most `L`
charges, with the sum of their `σ_i` at most `s`, and let the terms that share a charge with a term
or do not commute with it have total norm at most `g`. For every `x` in the domain of `D`

`‖(e^{-itD/2N} e^{-itB/N} e^{-itD/2N})^N x - e^{-itH} x‖ ≤ (K₂ / 12 + K₁ / 24) |t|³ / N²`

with the constants of `ManyBody.ChargeSteps.strangConstant`. -/
theorem norm_strangStep_iterate_sub_le [DecidableEq τ] {χ : I → ℝ}
    (hχ₀ : ∀ i, ∑ a ∈ r i, c a ≤ χ i) {L : ℕ} {s : ℝ}
    (hL : ∀ a, (Finset.univ.filter fun i ↦ a ∈ r i).card ≤ L)
    (hsσ : ∀ a, ∑ i with a ∈ r i, σ i ≤ s) (hs0 : 0 ≤ s) {rel : τ → Finset τ} {g : ℝ}
    (hcomm : ∀ a, ∀ a' ∉ rel a, Commute (T a') (T a) ∧ ∀ i, a ∈ r i → a' ∉ r i)
    (hg : ∀ a, ∑ a' ∈ rel a, c a' ≤ g) (hg0 : 0 ≤ g)
    (x : (diagonalFlow ω).generatorGraph) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖(fun y ↦ diagonalFlow ω (t / N / 2) (boundedFlow (extendL2 b (∑ a, T a))
        (hH.isSymmetric_sum _) (t / N) (diagonalFlow ω (t / N / 2) y)))^[N] x.val.1 -
          U t x.val.1‖ ≤
      strangConstant b ω h σ χ L s g x t * (|t| ^ 3 / N ^ 2) := by
  have hσ0 := hs.nonneg
  have hχ : ∀ i, 0 ≤ ∑ a ∈ r i, c a := fun i ↦ hH.sum_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (strangConstant_mono hσ0 hχ hχ₀ hs0 hg0 x t) (by positivity))
  unfold strangConstant
  set hD := isInvariantCore_diagonalEnd b ω
  rw [hU.eq_perturb hH.apply_basis' (hH.isL2Bounded_sum _) (hH.isSymmetric_sum _)]
  obtain ⟨C, hC, hC', -⟩ := hs.exists_isCommutator hH hω hα hA hrel
  -- the bounds of the double commutators on the domain
  set p₂ : (diagonalFlow ω).generatorGraph → ℝ := fun z ↦ 2 * g * ∑ i, (∑ a ∈ r i, c a) *
    (moment b ω h i z + 2 * σ i * ‖z.val.1‖) with hp₂
  set p₁ : (diagonalFlow ω).generatorGraph → ℝ := fun z ↦ ∑ i, (∑ a ∈ r i, c a) *
    (L * moment₂ b ω h i z + 2 * s * moment b ω h i z + s * σ i * ‖z.val.1‖) with hp₁
  have hpV : ∀ ρ z, p₁ ((diagonalFlow ω).applyGraph ρ z) = p₁ z := fun ρ z ↦ by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : ‖((diagonalFlow ω).applyGraph ρ z).val.1‖ = ‖z.val.1‖ :=
      LinearIsometry.norm_map _ _
    rw [h1, moment, moment₂, graphMul_applyGraph hα (by linarith) (abs_deriv_le hrel i),
      graphMul_applyGraph hα (by linarith) (sq_abs_le hrel i),
      LinearIsometry.norm_map, LinearIsometry.norm_map]
    rfl
  refine hC.norm_strangStep_iterate_sub_perturb_le _
    (hD.norm_lie_commutator_le (extendL2_toL2 (hH.isL2Bounded_sum _)) hC hC' (p := p₂)
      (by rw [hp₂]; unfold moment; fun_prop) fun m ↦ ?_)
    (fun z ρ ↦ hD.norm_conj_commutator_sub_le hC' (p := p₁)
      (by rw [hp₁]; unfold moment moment₂; fun_prop) hpV (fun m ↦ ?_) ρ z)
    hpV x.property t (fun z v hv hz ↦ ?_) (fun z v ρ u hv hu hz ↦ ?_) hN
  · simp only [hp₂, moment_toGraph hα hA hrel hD, hD.toGraph_fst]
    exact hs.norm_lie_sum_lie_le hω hH.nonneg hH.bounded hcomm hg m
  · simp only [hp₁, moment_toGraph hα hA hrel hD, moment₂_toGraph hα hA hrel hD, hD.toGraph_fst]
    exact hs.norm_lie_lie_le hω hH.nonneg hH.bounded hL hsσ m
  · refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hχ i)
    have h1 := hs.moment_le hH hα hA hrel i x z v 0 0 (by
      rw [UnitaryFlow.map_zero, UnitaryFlow.map_zero, hz])
    have h2 := hs.moment₂_le hH hα hA hrel i x z v hz
    have h3 : ‖z.val.1‖ = ‖x.val.1‖ := by rw [hz]; exact LinearIsometry.norm_map _ _
    have := hσ0 i; have := hχ i
    have hm : 0 ≤ moment b ω h i x := norm_nonneg _
    rw [abs_zero, add_zero] at h1
    have h4 : moment b ω h i z ≤ moment b ω h i x +
        2 * σ i * (∑ a ∈ r i, c a) * |t| * ‖x.val.1‖ := h1.trans (by gcongr)
    have h5 : moment₂ b ω h i z ≤ moment₂ b ω h i x +
        4 * σ i * (∑ a ∈ r i, c a) * |t| * moment b ω h i x +
          4 * σ i ^ 2 * (∑ a ∈ r i, c a) * |t| * ((∑ a ∈ r i, c a) * |t| + 1) * ‖x.val.1‖ := by
      refine h2.trans ?_
      calc _ ≤ moment₂ b ω h i x +
            2 * (2 * σ i * ∑ a ∈ r i, c a) * |t| * moment b ω h i x +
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
    calc _ ≤ moment b ω h i x + 2 * σ i * (∑ a ∈ r i, c a) * (|t| + |t|) * ‖x.val.1‖ +
          2 * σ i * ‖x.val.1‖ := by
          refine add_le_add_left ((hs.moment_le hH hα hA hrel i x z v ρ u hz).trans ?_) _
          gcongr
      _ = _ := by ring

end Main

end ChargeSteps

end ManyBody

end
