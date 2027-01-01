/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.BoundedFlow
import LGTLean.Net.Leakage.StrongLimit
import LGTLean.Net.ProductFormula.StepGrowth

/-!
# The Trotter error of any order with unbounded energies

Let `H = ∑_i E_i + ∑_a T_a`, where the `E_i` are real functions of the configurations, bounded or
not, and the `T_a` are bounded symmetric operators with `‖T_a‖ ≤ c_a`. Let the terms be grouped into
any number of parts `H_κ` and let `𝒮` be a product formula of order `p ≥ 1` over the unitary groups
of the parts. The nested commutators of the terms are not bounded, but on a state `x` with moments
of order `p` they are, because `[E_i, T_a]` is bounded relative to a weight `w_i` that
varies slowly (`LGTLean/Net/ProductFormula/Weights.lean`).

`ManyBody.WeightedSteps` contains the hypotheses on the terms: a term `T_a` changes `E_i` by at most
the value of `w_i` at the initial configuration and `w_i` by at most `η_i`, where `2 η_i ≤ w_i`,
and it changes neither unless `a ∈ r_i`. The error of `N` steps
(`ManyBody.WeightedSteps.norm_sub_formula_pow_le`) is at most
`γ^{p+1}/(p+1) |t|^{p+1}/N^p e p! ∑_a 2 c_a (2 (2 g + δ_a))^p ‖x‖`,
where `‖w_i^p x‖ ≤ μ_i^p ‖x‖`, `∑_{b ~ a} c_b ≤ g`, and `δ_a` is a bound of the sums
`∑_{i : b ∈ r_i} 3 μ_i` for the terms `b` within `p` steps of `a`. The sum over `a` is extensive,
and its summands contain the moments near `a` alone. The other constants are `γ`, which belongs to
the formula, and `χ ≥ ∑_{a ∈ r_i} c_a`; the only relation with the time is
`γ |t| ((1 + ε)^p - 1) χ ≤ 1`, where `η_i ≤ ε w_i`. It ensures that the moments grow at most by the
factor `e` along the steps, and can always be satisfied by adding a constant to `w_i`.

*Proof.* If the `E_i` are bounded, the bound follows from the commutator expansion on a vector
(`ProductFormula.norm_productFormula_sub_exp_smul_le`), measured by the seminorm
`Y ↦ sup_z ‖Y z‖` over the vectors `z` whose moments are at most `e` times those of `x`. The bounds
of the `E_i` do not enter. The general case is the limit of clipped energies, which satisfy the
hypotheses with the same weights.

These statements mention no gauge theory and belong in QICLean.

*Sources.* The commutator expansion is that of Childs, Su, Tran, Wiebe and Zhu, arXiv:1912.08854,
`theory.tex`, `thm:trotter_error_comm_scaling`, for bounded operators. The error of product formulas
on states with moments, for unbounded operators, is not in the sources of this directory.
-/

open LGT NormedSpace ProductFormula Set
open scoped lp Nat

noncomputable section

namespace ManyBody

/-! ### Product formulas on states whose moments grow slowly -/

section Growth

local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    IsBoundedSMul (E →L[ℂ] E) E :=
  .of_norm_smul_le fun T y ↦ T.le_opNorm y

local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    IsScalarTower ℝ (E →L[ℂ] E) E :=
  ⟨fun _ _ _ ↦ rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {K Y J : Type*} [Fintype K] [DecidableEq K] [Fintype Y] {H : K → E →L[ℂ] E} {h : Y → E →L[ℂ] E}
  {grp : Y → K} {Φ : J → E → ℝ → Prop} {β : J → K → ℝ} {l : List (ℝ × K)} {γ : ℝ} {p : ℕ}

/-- **The error of one step of a product formula on a state, by a seminorm on states of slowly
growing moments.** Let `H_k` be bounded self-adjoint operators, sums of terms `h_y`, and let `𝒮` be
a product formula of order `p ≥ 1` for them, with `∑_{j : k_j = k} |a_j| ≤ γ`. Let `Φ_j z C` be
bounds of the vectors `z` that grow at most by the factor `e^{|s| β_{jk}}` under `e^{-isH_k}`, and
let `‖y‖ ≤ R`, `Φ_j y C_j` and `C_j e^{|τ| γ ∑_k β_{jk}} ≤ D_j`. Then
`‖𝒮(τ) y - e^{-iτH} y‖ ≤ γ^{p+1}/(p+1) |τ|^{p+1} B`, if `B` is a bound of the sum of the nested
commutators of the `h_y`, measured by the seminorm `sup_z ‖T z‖` over the vectors `z` with
`‖z‖ ≤ R` and `Φ_j z D_j` for all `j`. -/
theorem norm_productFormula_apply_sub_exp_le_of_growth (hH : ∀ k, IsSelfAdjoint (H k))
    (hHh : ∀ k, H k = ∑ y with grp y = k, h y) (hl : ∀ k, weight l k ≤ γ)
    (hp : 1 ≤ p) (hS : ∀ A : K → E →L[ℂ] E, IsOrder (productFormula A l) (∑ k, A k) p)
    (hβ : ∀ j k, 0 ≤ β j k) (hmono : ∀ j z C C', C ≤ C' → Φ j z C → Φ j z C')
    (hstep : ∀ j k (s : ℝ) z C, Φ j z C →
      Φ j (exp (s • (-Complex.I) • H k) z) (C * Real.exp (|s| * β j k)))
    {τ R : ℝ} {y : E} (hy : ‖y‖ ≤ R) {C D : J → ℝ} (hC : ∀ j, 0 ≤ C j) (hyΦ : ∀ j, Φ j y (C j))
    (hD : ∀ j, C j * Real.exp (|τ| * (γ * ∑ k, β j k)) ≤ D j) (hγ : 0 ≤ γ) {B : ℝ}
    (hB : ∀ ν : Seminorm ℝ (E →L[ℂ] E), (∀ T D', (∀ z, ‖z‖ ≤ R → (∀ j, Φ j z (D j)) →
      ‖T z‖ ≤ D') → ν T ≤ D') → ∑ y, nestedNorm ν (fun y ↦ (-Complex.I) • h y) (fun _ ↦ 1) p
        ((-Complex.I) • h y) ≤ B) :
    ‖productFormula (fun k ↦ (-Complex.I) • H k) l τ y - exp ((-Complex.I * τ) • ∑ k, H k) y‖ ≤
      γ ^ (p + 1) / (p + 1) * |τ| ^ (p + 1) * B := by
  set A : K → E →L[ℂ] E := fun k ↦ (-Complex.I) • H k with hA
  have hgr : ∀ k, ExpGrowth (A k) 0 := fun k ↦ expGrowth_neg_I_smul (hH k)
  have hgr' : ∀ X ∈ exponents A l, ExpGrowth X 0 := fun X hX ↦ by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hX
    simpa using (hgr y.2).smul y.1
  have hΛ0 : ∀ j, 0 ≤ γ * ∑ k, β j k := fun j ↦
    mul_nonneg hγ (Finset.sum_nonneg fun k _ ↦ hβ j k)
  -- the seminorm
  set Z : Set E := {z | ‖z‖ ≤ R ∧ ∀ j, Φ j z (D j)} with hZ
  have hZ0 : Z.Nonempty := ⟨y, hy, fun j ↦ hmono j _ _ _ ((le_mul_of_one_le_right (hC j)
    (Real.one_le_exp (mul_nonneg (abs_nonneg τ) (hΛ0 j)))).trans (hD j)) (hyΦ j)⟩
  have hZb : ∀ z ∈ Z, ‖z‖ ≤ R := fun z hz ↦ hz.1
  set ν : Seminorm ℝ (E →L[ℂ] E) := supSeminorm _ Z with hν
  have hνB : ∑ k, nestedNorm ν A (fun _ ↦ 1) p (A k) ≤ B := by
    have hAparts : A = fun k ↦ ∑ y with grp y = k, (-Complex.I) • h y := by
      funext k
      rw [hA, ← Finset.smul_sum, ← hHh]
    rw [hAparts]
    exact (sum_nestedNorm_parts_le ν (fun y ↦ (-Complex.I) • h y) grp p).trans
      (hB ν fun T D hT ↦ supSeminorm_le hZ0 hZb fun z hz ↦ hT z hz.1 hz.2)
  have h1 := norm_productFormula_sub_exp_smul_le (E := E) (ω := fun _ ↦ 0) (ν := ν)
    (y := y) (M := 1) (t := τ) hgr hl hp (hS A) ContinuousLinearMap.norm_id_le zero_le_one
    fun u hu ↦ by
      have h2 := pathBound_of_onPath (ν := ν) (t := τ * u) (r := exponents A l) (y := y)
        fun z hz T ↦ norm_smul_le_supSeminorm hZb T
          ⟨(hz.norm_le hgr').trans hy, fun j ↦ by
            refine hmono j _ _ _ (le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
              (mul_le_mul_of_nonneg_right ?_ (hΛ0 j))) (hC j)) (hD j))
              (hz.growth_le hl (hβ j) (hmono j) (hstep j) (hC j) (hyΦ j))
            rw [abs_mul, abs_of_nonneg hu.1]
            exact mul_le_of_le_one_right (abs_nonneg _) hu.2⟩
      have h3 : (l.map fun x ↦ |x.1| * (0 : ℝ)) = (exponents A l).map fun _ ↦ 0 := by
        rw [exponents, List.map_map]
        exact List.map_congr_left fun x _ ↦ mul_zero _
      rwa [h3]
  simp only [mul_zero, Finset.sum_const_zero, Real.exp_zero, mul_one] at h1
  have h4 : τ • ∑ k, A k = (-Complex.I * τ) • ∑ k, H k := by
    rw [hA, ← Finset.smul_sum, ← Complex.coe_smul, smul_smul, mul_comm]
  rw [h4] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hνB (by positivity))

end Growth

/-! ### Energies and terms with weights -/

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {I τ : Type*}

/-- A real diagonal operator is symmetric. -/
theorem basisInner_diagonalEnd (f : κ → ℝ) (x y : M) :
    basisInner b (diagonalEnd b (fun k ↦ (f k : ℂ)) x) y =
      basisInner b x (diagonalEnd b (fun k ↦ (f k : ℂ)) y) :=
  basisInner_apply_of_diagonal (diagonalEnd_basis _) x y

/-- **Energies and bounded terms with weights.** The bounded symmetric terms `T_a` change the
energies `E_i` by at most the weight `w_i` at the initial configuration, and the weight by at most
`η_i ≤ w_i / 2`; the terms outside `r_i` change neither. Terms that are not related by `rel` commute
and do not belong to the same `r_i`. -/
structure WeightedSteps (b : Module.Basis κ ℂ M) (T : τ → Module.End ℂ M) (c : τ → ℝ)
    (E w : I → κ → ℝ) (η : I → ℝ) (r : I → Finset τ) (rel : τ → τ → Prop) : Prop where
  /-- The bounds are nonnegative. -/
  nonneg : ∀ a, 0 ≤ c a
  /-- The terms are bounded. -/
  bounded : ∀ a, IsL2Bounded b (T a) (c a)
  /-- The terms are symmetric. -/
  symm : ∀ a x y, basisInner b (T a x) y = basisInner b x (T a y)
  /-- The changes of the weights. -/
  pos : ∀ i, 0 < η i
  /-- The weights are not small. -/
  two_mul_le : ∀ i k, 2 * η i ≤ w i k
  /-- A term changes an energy by at most the weight. -/
  step : ∀ i a k j, b.repr (T a (b k)) j ≠ 0 → |E i j - E i k| ≤ w i k
  /-- A term changes a weight by at most `η`. -/
  weight_step : ∀ i a, IsStep b (w i) (η i) (T a)
  /-- The terms outside `r i` change neither the energy nor the weight. -/
  eq_of_notMem : ∀ i, ∀ a ∉ r i, ∀ k j, b.repr (T a (b k)) j ≠ 0 → E i j = E i k ∧ w i j = w i k
  /-- Unrelated terms commute. -/
  commute : ∀ a a', ¬rel a a' → Commute (T a) (T a')
  /-- Unrelated terms do not change the same energy. -/
  notMem : ∀ a a', ¬rel a a' → ∀ i, a ∈ r i → a' ∉ r i

private theorem energyGrowth_nonneg {ε : ℝ} {p : ℕ} (hε : 0 ≤ ε) : 0 ≤ (1 + ε) ^ p - 1 :=
  sub_nonneg.2 (one_le_pow₀ (by linarith))

namespace WeightedSteps

variable {T : τ → Module.End ℂ M} {c : τ → ℝ} {E w : I → κ → ℝ} {η : I → ℝ} {r : I → Finset τ}
  {rel : τ → τ → Prop} (h : WeightedSteps b T c E w η r rel)
include h

theorem weight_pos (i : I) (k : κ) : 0 < w i k := by linarith [h.pos i, h.two_mul_le i k]

/-- Clipped energies satisfy the hypotheses with the same weights. -/
theorem clip (R : ℕ) :
    WeightedSteps b T c (fun i k ↦ ManyBody.clip R (E i k)) w η r rel where
  nonneg := h.nonneg
  bounded := h.bounded
  symm := h.symm
  pos := h.pos
  two_mul_le := h.two_mul_le
  step i a k j hj := (abs_clip_sub_le R _ _).trans (h.step i a k j hj)
  weight_step := h.weight_step
  eq_of_notMem i a ha k j hj := by
    obtain ⟨h1, h2⟩ := h.eq_of_notMem i a ha k j hj
    exact ⟨by rw [h1], h2⟩
  commute := h.commute
  notMem := h.notMem

/-! ### The growth of the moments -/

/-- The conjugation of a part with the power `w_i^p` of a weight. -/
theorem isL2Bounded_conj_part [∀ a i, Decidable (a ∈ r i)] {ε : ℝ} (hε : 0 ≤ ε)
    (hwε : ∀ i k, η i ≤ ε * w i k) (sD : Finset I) (sT : Finset τ) (i : I) (p : ℕ) :
    IsL2Bounded b ((diagonalEnd b fun k ↦ ((w i k ^ p : ℝ) : ℂ)) *
        (∑ i ∈ sD, (diagonalEnd b fun k ↦ (E i k : ℂ)) + ∑ a ∈ sT, T a) *
        (diagonalEnd b fun k ↦ (((w i k ^ p)⁻¹ : ℝ) : ℂ)) -
      (∑ i ∈ sD, (diagonalEnd b fun k ↦ (E i k : ℂ)) + ∑ a ∈ sT, T a))
      (((1 + ε) ^ p - 1) * ∑ a ∈ sT with a ∈ r i, c a) := by
  set G : Module.End ℂ M := diagonalEnd b fun k ↦ ((w i k ^ p : ℝ) : ℂ) with hG
  set Q : Module.End ℂ M := diagonalEnd b fun k ↦ (((w i k ^ p)⁻¹ : ℝ) : ℂ) with hQ
  have hw0 : ∀ k, w i k ^ p ≠ 0 := fun k ↦ (pow_pos (h.weight_pos i k) p).ne'
  have hGQ : G * Q = 1 := diagonalEnd_mul_inv hw0
  have h1 : ∀ j, G * (diagonalEnd b fun k ↦ (E j k : ℂ)) * Q =
      diagonalEnd b fun k ↦ (E j k : ℂ) := fun j ↦ by
    rw [(commute_diagonalEnd _ _ : Commute G _).eq, mul_assoc, hGQ, mul_one]
  have e : G * (∑ i ∈ sD, (diagonalEnd b fun k ↦ (E i k : ℂ)) + ∑ a ∈ sT, T a) * Q -
      (∑ i ∈ sD, (diagonalEnd b fun k ↦ (E i k : ℂ)) + ∑ a ∈ sT, T a) =
      ∑ a ∈ sT, (G * T a * Q - T a) := by
    rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_congr rfl fun j _ ↦ h1 j, add_sub_add_left_eq_sub, Finset.sum_sub_distrib]
  rw [e, Finset.mul_sum, Finset.sum_filter]
  refine IsL2Bounded.sum sT fun a _ ↦ ?_
  split_ifs with ha
  · exact isL2Bounded_conj_pow_sub (h.pos i) hε (h.nonneg a) (h.bounded a) (hwε i)
      (h.weight_step i a) p
  · have h2 : G * T a * Q - T a = 0 := by
      refine b.ext fun k ↦ b.ext_elem fun j ↦ ?_
      rw [LinearMap.sub_apply, map_sub, Finsupp.sub_apply, hQ, repr_mul_diagonalEnd, hG,
        repr_diagonalEnd_mul]
      by_cases hj : b.repr (T a (b k)) j = 0
      · simp [hj]
      · rw [(h.eq_of_notMem i a ha k j hj).2, mul_right_comm, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (hw0 k)]
        simp
    rw [h2]
    exact isL2Bounded_zero

/-! ### The nested commutators on states with moments -/

/-- The bounded parts of the Hamiltonian on the square-summable functions, multiplied by `-i`. -/
private theorem isRescaled_letter [∀ a i, Decidable (a ∈ r i)] (hEb : ∀ i, ∃ B, ∀ k, |E i k| ≤ B)
    {ε : ℝ} (hε : 0 ≤ ε) (hwε : ∀ i k, η i ≤ ε * w i k) {p : ℕ} (hp : (1 + ε) ^ p ≤ 2) {μ : I → ℝ}
    (hμ : ∀ i, 0 < μ i) (a : τ) (u : List I) :
    IsRescaled (fun i ↦ extendL2 b (invWeight b w μ i)) p
      (adWord (fun i ↦ (-Complex.I) • extendL2 b (diagonalEnd b fun k ↦ (E i k : ℂ))) u
        ((-Complex.I) • extendL2 b (T a))) u
      (2 * c a * (u.map fun i ↦ if a ∈ r i then 3 * μ i else 0).prod) := by
  rw [adWord_smul]
  refine IsRescaled.smul (isRescaled_adWord h.pos hμ h.two_mul_le (fun i ↦ h.weight_step i a)
    (h.nonneg a) (h.bounded a) (fun i k j hj ↦ ⟨h.step i a k j hj, fun ha ↦
      (h.eq_of_notMem i a ha k j hj).1⟩) hEb hε hwε hp u) ?_
  simp

/-- The commutators with an energy vanish unless the term belongs to it. -/
theorem adWord_eq_zero (hEb : ∀ i, ∃ B, ∀ k, |E i k| ≤ B) (a : τ) (u : List I)
    (hu : ∃ i ∈ u, a ∉ r i) :
    adWord (fun i ↦ (-Complex.I) • extendL2 b (diagonalEnd b fun k ↦ (E i k : ℂ))) u
        ((-Complex.I) • extendL2 b (T a)) = 0 := by
  have hc : ∀ i, a ∉ r i → Commute (extendL2 b (diagonalEnd b fun k ↦ (E i k : ℂ)))
      (extendL2 b (T a)) := fun i hi ↦ by
    obtain ⟨B, hB⟩ := hEb i
    have hD : IsL2Bounded b (diagonalEnd b fun k ↦ (E i k : ℂ)) |B| :=
      isL2Bounded_diagonalEnd (abs_nonneg _) fun k ↦ by
        rw [Complex.norm_real]; exact (hB k).trans (le_abs_self _)
    have h1 := lie_diagonalEnd_eq_zero (b := b) (T := T a) (f := E i)
      fun k j hj ↦ (h.eq_of_notMem i a hi k j hj).1
    rw [Ring.lie_def, sub_eq_zero] at h1
    change _ * _ = _ * _
    rw [← extendL2_mul (abs_nonneg _) hD (h.bounded a), ← extendL2_mul (h.nonneg a) (h.bounded a)
      hD, h1]
  have hDD : ∀ i j, Commute (extendL2 b (diagonalEnd b fun k ↦ (E i k : ℂ)))
      (extendL2 b (diagonalEnd b fun k ↦ (E j k : ℂ))) := fun i j ↦ by
    obtain ⟨B, hB⟩ := hEb i
    obtain ⟨B', hB'⟩ := hEb j
    have hD : ∀ i B, (∀ k, |E i k| ≤ B) →
        IsL2Bounded b (diagonalEnd b fun k ↦ (E i k : ℂ)) |B| := fun i B hB ↦
      isL2Bounded_diagonalEnd (abs_nonneg _) fun k ↦ by
        rw [Complex.norm_real]; exact (hB k).trans (le_abs_self _)
    change _ * _ = _ * _
    rw [← extendL2_mul (abs_nonneg _) (hD i B hB) (hD j B' hB'),
      ← extendL2_mul (abs_nonneg _) (hD j B' hB') (hD i B hB), (commute_diagonalEnd _ _).eq]
  induction u with
  | nil => simp at hu
  | cons i u ih =>
    rw [adWord_cons]
    by_cases hi : a ∈ r i
    · obtain ⟨i', hi', ha⟩ := hu
      rcases List.mem_cons.1 hi' with rfl | hi'
      · exact absurd hi ha
      · rw [ih ⟨i', hi', ha⟩, Ring.lie_def, mul_zero, zero_mul, sub_zero]
    · exact (commute_adWord (((hc i hi).smul_left _).smul_right _) fun j _ ↦
        ((hDD i j).smul_left _).smul_right _).lie_eq

/-- Unrelated terms commute with the dressed terms. -/
theorem commute_adWord_of_not_rel (hEb : ∀ i, ∃ B, ∀ k, |E i k| ≤ B) (a a' : τ)
    (ha : ¬rel a a') (u : List I) :
    Commute ((-Complex.I) • extendL2 b (T a'))
      (adWord (fun i ↦ (-Complex.I) • extendL2 b (diagonalEnd b fun k ↦ (E i k : ℂ))) u
        ((-Complex.I) • extendL2 b (T a))) := by
  classical
  by_cases hu : ∃ i ∈ u, a ∉ r i
  · rw [h.adWord_eq_zero hEb a u hu]
    exact Commute.zero_right _
  push Not at hu
  refine commute_adWord ?_ fun i hi ↦ ?_
  · refine ((?_ : Commute _ _).smul_left _).smul_right _
    change _ * _ = _ * _
    rw [← extendL2_mul (h.nonneg _) (h.bounded _) (h.bounded _),
      ← extendL2_mul (h.nonneg _) (h.bounded _) (h.bounded _), (h.commute a a' ha).eq]
  · have h1 := h.adWord_eq_zero hEb a' [i]
      ⟨i, List.mem_singleton_self i, h.notMem a a' ha i (hu i hi)⟩
    rw [adWord_cons, adWord_nil, Ring.lie_def, sub_eq_zero] at h1
    exact h1.symm

/-- **A bracket on a state with moments.** Let `‖z‖ ≤ C` and `‖w_i^p z‖ ≤ C μ_i^p` for the energies
that are changed by some term. A bracket with at most `p` letters `i` satisfies
`‖e z‖ ≤ C |e|`, where `|e|` is formed with the bounds `2 c_a` and `3 μ_i`. -/
theorem norm_eval_apply_le [∀ a i, Decidable (a ∈ r i)]
    (hEb : ∀ i, ∃ B, ∀ k, |E i k| ≤ B) {ε : ℝ} (hε : 0 ≤ ε) (hwε : ∀ i k, η i ≤ ε * w i k) {p : ℕ}
    (hp1 : 1 ≤ p) (hp : (1 + ε) ^ p ≤ 2) {μ : I → ℝ} (hμ : ∀ i, 0 < μ i) {z : ℓ²(κ, ℂ)} {C : ℝ}
    (hz : ‖z‖ ≤ C)
    (hm : ∀ i, (r i).Nonempty → MulNormLE (fun k ↦ w i k ^ p) (μ i ^ p * C) z)
    {d : τ → I → ℝ} (hd0 : ∀ a i, 0 ≤ d a i) (e : ProductFormula.Bracket τ I)
    (he : e.word.length ≤ p)
    (hd : ∀ a ∈ e.letters, ∀ i, d a i = if a ∈ r i then 3 * μ i else 0) :
    ‖(e.eval (fun a ↦ (-Complex.I) • extendL2 b (T a)) fun i ↦
      (-Complex.I) • extendL2 b (diagonalEnd b fun k ↦ (E i k : ℂ))) z‖ ≤
      C * e.bound (fun a ↦ 2 * c a) d := by
  have hC : 0 ≤ C := (norm_nonneg z).trans hz
  have hc2 : ∀ a, 0 ≤ 2 * c a := fun a ↦ mul_nonneg zero_le_two (h.nonneg a)
  have hB0 := ProductFormula.Bracket.bound_nonneg hc2 hd0 e
  rcases ProductFormula.Bracket.eval_eq_zero_or (s := fun a i ↦ a ∈ r i)
    (h.adWord_eq_zero hEb) e with h0 | h0
  · rw [h0, _root_.zero_apply, norm_zero]
    positivity
  have h1 := ProductFormula.Bracket.isRescaled_eval (N := p)
    (P := fun i ↦ extendL2 b (invWeight b w μ i)) (fun i j ↦ ?_) hc2 hd0 e fun a ha u ↦ by
      rw [show d a = fun i ↦ if a ∈ r i then 3 * μ i else 0 from funext (hd a ha)]
      exact h.isRescaled_letter hEb hε hwε hp hμ a u
  · obtain ⟨Y, hY, h2⟩ := h1 [] (by simpa using he)
    simp only [List.map_nil, List.prod_nil, mul_one, one_mul] at h2
    -- the state times the weights
    obtain ⟨y, hy, hyC⟩ := MulNormLE.prod_le (u := fun i k ↦ (μ i)⁻¹ * w i k) (x := z) (C := C)
      (fun i k ↦ mul_nonneg (inv_nonneg.2 (hμ i).le) (h.weight_pos i k).le) hp1 hz e.word he
      fun i hi ↦ by
        obtain ⟨a, -, ha⟩ := h0 i hi
        have h3 := (hm i ⟨a, ha⟩).const_mul (a := ((μ i)⁻¹) ^ p)
          (pow_nonneg (inv_nonneg.2 (hμ i).le) p)
        have h4 : (μ i)⁻¹ ^ p * (μ i ^ p * C) = C := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (hμ i).ne', one_pow, one_mul]
        rw [h4] at h3
        simpa only [mul_pow] using h3
    have hPy : ∀ (v : List I) (y : ℓ²(κ, ℂ)) k, ((v.map fun i ↦ extendL2 b (invWeight b w μ i)).prod
        y) k = ((v.map fun i ↦ μ i * (w i k)⁻¹).prod : ℝ) * y k := by
      intro v
      induction v with
      | nil => intro y k; simp
      | cons i v ih =>
        intro y k
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, mul_apply_eq_comp,
          invWeight, extendL2_diagonalEnd_apply (C := μ i * (2 * η i)⁻¹) (by
            have := hμ i; have := h.pos i; positivity) (fun k ↦ by
              have := hμ i
              have := h.pos i
              rw [Complex.norm_real, Real.norm_of_nonneg
                (mul_nonneg (hμ i).le (inv_nonneg.2 (h.weight_pos i k).le))]
              gcongr
              exact h.two_mul_le i k), ih]
        push_cast; ring
    have hzy : z = (e.word.map fun i ↦ extendL2 b (invWeight b w μ i)).prod y :=
      lp.ext (funext fun k ↦ by
        rw [hPy, hy, ← mul_assoc, ← Complex.ofReal_mul, ← List.prod_map_mul]
        have h5 : (e.word.map fun i ↦ μ i * (w i k)⁻¹ * ((μ i)⁻¹ * w i k)).prod = 1 := by
          refine List.prod_eq_one fun x hx ↦ ?_
          obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
          have := (hμ i).ne'
          have := (h.weight_pos i k).ne'
          field_simp
        rw [h5, Complex.ofReal_one, one_mul])
    have h6 := DFunLike.congr_fun h2 y
    rw [mul_apply_eq_comp, ← hzy] at h6
    rw [h6]
    refine (ContinuousLinearMap.le_of_opNorm_le _ hY y).trans ?_
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left hyC hB0
  · have hb : ∀ i, IsL2Bounded b (invWeight b w μ i) (μ i * (2 * η i)⁻¹) := fun i ↦ by
      have := hμ i
      have := h.pos i
      refine isL2Bounded_diagonalEnd (by positivity) fun k ↦ ?_
      rw [Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (hμ i).le (inv_nonneg.2 (h.weight_pos i k).le))]
      gcongr
      exact h.two_mul_le i k
    have hb0 : ∀ i, 0 ≤ μ i * (2 * η i)⁻¹ := fun i ↦ by
      have := hμ i; have := h.pos i; positivity
    change _ * _ = _ * _
    rw [← extendL2_mul (hb0 i) (hb i) (hb j), ← extendL2_mul (hb0 j) (hb j) (hb i),
      (commute_invWeight i j).eq]

/-! ### The error for bounded energies -/

variable {K : Type*} [DecidableEq K] (grpD : I → K) (grp : τ → K)

variable (b T E) in
omit h in
/-- The part `H_k` of the Hamiltonian that contains the energies `i` with `grpD i = k` and the terms
`a` with `grp a = k`. -/
def part [Fintype I] [Fintype τ] (k : K) : Module.End ℂ M :=
  ∑ i with grpD i = k, (diagonalEnd b fun j ↦ (E i j : ℂ)) + ∑ a with grp a = k, T a

variable [Fintype I] [Fintype τ]

theorem isL2Bounded_part (hEb : ∀ i, ∃ B, ∀ k, |E i k| ≤ B) (k : K) :
    (∃ C, 0 ≤ C ∧ IsL2Bounded b (part b T E grpD grp k) C) ∧
      IsSelfAdjoint (extendL2 b (part b T E grpD grp k)) ∧
      extendL2 b (part b T E grpD grp k) =
        ∑ y with Sum.elim grp grpD y = k, Sum.elim (fun a ↦ extendL2 b (T a))
          (fun i ↦ extendL2 b (diagonalEnd b fun j ↦ (E i j : ℂ))) y := by
  choose B hB using hEb
  have hD : ∀ i, IsL2Bounded b (diagonalEnd b fun k ↦ (E i k : ℂ)) |B i| := fun i ↦
    isL2Bounded_diagonalEnd (abs_nonneg _) fun k ↦ by
      rw [Complex.norm_real]; exact (hB i k).trans (le_abs_self _)
  have h1 := IsL2Bounded.sum {i | grpD i = k} fun i _ ↦ hD i
  have h2 := IsL2Bounded.sum {a | grp a = k} fun a _ ↦ h.bounded a
  have h3 : IsL2Bounded b (part b T E grpD grp k) _ := h1.add h2
  refine ⟨⟨_, add_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun a _ ↦ h.nonneg a), h3⟩, ?_, ?_⟩
  · refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (isSymmetric_extendL2 h3
      fun x y ↦ ?_)
    simp only [part, LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum, h.symm,
      basisInner_diagonalEnd]
  · rw [Finset.sum_filter, Fintype.sum_sum_type, add_comm]
    refine Eq.trans ?_ (congr_arg₂ (· + ·)
      ((extendL2_sum {i | grpD i = k} fun i _ ↦ hD i).trans (Finset.sum_filter _ _))
      ((extendL2_sum {a | grp a = k} fun a _ ↦ h.bounded a).trans (Finset.sum_filter _ _)))
    refine extendL2_eq_of_toL2 h3 fun y ↦ ?_
    rw [add_apply, extendL2_toL2 h1, extendL2_toL2 h2, part, LinearMap.add_apply, map_add]

variable [Fintype K] [∀ a i, Decidable (a ∈ r i)] [DecidableRel rel] {g χ ε γ : ℝ}
  {μ : I → ℝ} {δ : τ → ℝ} {l : List (ℝ × K)} {p : ℕ}

omit [DecidableEq K] in
/-- **The sum of the nested commutators of the energies and the terms.** Let the seminorm `ν` be at
most `M_a` times the formal bound for the brackets that grow from the term `a`: their letters are
within `p` steps of `a`, there are at most `p` energies, and the bound is formed with `2 c_b` and
with `3 μ_i` for the commutator of `E_i` with a term of `r_i`. Then the sum of `ν` over the nested
commutators of length `p + 1` of the elements `-iT_a` and `-iE_i` is at most
`p! ∑_a M_a 2 c_a (2 (2 g + δ_a))^p`. -/
theorem sum_nestedNorm_le (hEb : ∀ i, ∃ B, ∀ k, |E i k| ≤ B)
    (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hp1 : 1 ≤ p) (hμ : ∀ i, 0 < μ i)
    (hδ : ∀ a a', Near rel p a a' → ∑ i with a' ∈ r i, 3 * μ i ≤ δ a)
    {ν : Seminorm ℝ (ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ))} {m : τ → ℝ} (hm : ∀ a, 0 ≤ m a)
    (hν : ∀ (a : τ) (e : ProductFormula.Bracket τ I) (d : τ → I → ℝ), (∀ a i, 0 ≤ d a i) →
      (∀ a' ∈ e.letters, Near rel p a a' ∧ ∀ i, d a' i = if a' ∈ r i then 3 * μ i else 0) →
      e.word.length ≤ p → ν (e.eval (fun a ↦ (-Complex.I) • extendL2 b (T a)) fun i ↦
        (-Complex.I) • extendL2 b (diagonalEnd b fun k ↦ (E i k : ℂ))) ≤
          m a * e.bound (fun a ↦ 2 * c a) d) :
    ∑ y, nestedNorm ν (fun y ↦ (-Complex.I) • Sum.elim (fun a ↦ extendL2 b (T a))
        (fun i ↦ extendL2 b (diagonalEnd b fun j ↦ (E i j : ℂ))) y) (fun _ ↦ 1) p
        ((-Complex.I) • Sum.elim (fun a ↦ extendL2 b (T a))
          (fun i ↦ extendL2 b (diagonalEnd b fun j ↦ (E i j : ℂ))) y) ≤
      p ! * ∑ a, m a * (2 * c a * (2 * (2 * g + δ a)) ^ p) := by
  classical
  have hc2 : ∀ a, 0 ≤ 2 * c a := fun a ↦ mul_nonneg zero_le_two (h.nonneg a)
  let d : τ → τ → I → ℝ := fun a a' i ↦ if Near rel p a a' ∧ a' ∈ r i then 3 * μ i else 0
  have hd0 : ∀ a a' i, 0 ≤ d a a' i := fun a a' i ↦ by
    have := hμ i
    simp only [d]
    split_ifs <;> positivity
  have hdδ : ∀ a a', ∑ i, d a a' i ≤ δ a := fun a a' ↦ by
    have h0 : 0 ≤ δ a := (Finset.sum_nonneg fun i _ ↦ by have := hμ i; positivity).trans
      (hδ a a (near_self rel p a))
    by_cases hn : Near rel p a a'
    · simp only [d, hn, true_and]
      rw [← Finset.sum_filter]
      exact hδ a a' hn
    · simpa only [d, hn, false_and, ite_false, Finset.sum_const_zero] using h0
  have hsplit : (fun y : τ ⊕ I ↦ (-Complex.I) • Sum.elim (fun a ↦ extendL2 b (T a))
      (fun i ↦ extendL2 b (diagonalEnd b fun j ↦ (E i j : ℂ))) y) =
      Sum.elim (fun a ↦ (-Complex.I) • extendL2 b (T a))
        (fun i ↦ (-Complex.I) • extendL2 b (diagonalEnd b fun j ↦ (E i j : ℂ))) := by
    funext y; rcases y with a | i <;> rfl
  have key := sum_nestedNorm_le_of_seed (ν := ν) (M := m) (r := rel)
    (d := d) (δ := δ) (g := 2 * g) (Q := fun a n e ↦ Grown rel p a n e) hc2 hd0 hdδ
    (h.commute_adWord_of_not_rel hEb) (fun a ↦ ?_) (fun i j ↦ ?_) hm
    (fun a e he ↦ hν a e (d a) (hd0 a) (fun a' ha' ↦ ?_) (by simpa using he.2.2))
    (fun a n e a' he ha' ↦ he.lie ha') (fun a n e i he e' he' ↦ he.derive he') hp1
    fun a ↦ grown_term
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ ↦ ?_)) key
    rw [hsplit]
    exact congrArg _ (congrFun hsplit y)
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hg a) zero_le_two
  · obtain ⟨B, hB⟩ := hEb i
    obtain ⟨B', hB'⟩ := hEb j
    have hD : ∀ i B, (∀ k, |E i k| ≤ B) →
        IsL2Bounded b (diagonalEnd b fun k ↦ (E i k : ℂ)) |B| := fun i B hB ↦
      isL2Bounded_diagonalEnd (abs_nonneg _) fun k ↦ by
        rw [Complex.norm_real]; exact (hB k).trans (le_abs_self _)
    refine ((?_ : Commute _ _).smul_left _).smul_right _
    change _ * _ = _ * _
    rw [← extendL2_mul (abs_nonneg _) (hD i B hB) (hD j B' hB'),
      ← extendL2_mul (abs_nonneg _) (hD j B' hB') (hD i B hB), (commute_diagonalEnd _ _).eq]
  · have h5 : Near rel p a a' := by simpa using he.2.1 a' ha'
    exact ⟨h5, fun i ↦ by simp only [d, h5, true_and]⟩

section Step

omit h [AddCommGroup M] [Module ℂ M] [DecidableRel rel] [Fintype I] in
/-- The rates of growth of the parts add up to at most `((1 + ε)^p - 1) χ`. -/
theorem sum_growth_le (hχ : ∀ i, ∑ a ∈ r i, c a ≤ χ) (hε : 0 ≤ ε) (i : I) :
    ∑ k, ((1 + ε) ^ p - 1) * ∑ a ∈ {a | grp a = k} with a ∈ r i, c a ≤ ((1 + ε) ^ p - 1) * χ := by
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (energyGrowth_nonneg hε)
  have h1 : ∀ k, ∑ a ∈ {a | grp a = k} with a ∈ r i, c a =
      ∑ a ∈ r i with grp a = k, c a := fun k ↦
    Finset.sum_congr (by ext a; simp [and_comm]) fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl fun k _ ↦ h1 k, Finset.sum_fiberwise]
  exact hχ i

variable (hEb : ∀ i, ∃ B, ∀ k, |E i k| ≤ B) (hε : 0 ≤ ε) (hwε : ∀ i k, η i ≤ ε * w i k)
include hEb hε hwε

omit [DecidableRel rel] [Fintype K] in
/-- The growth of the moments under the evolution of a sum of energies and terms. -/
theorem mulNormLE_exp_part (k : K) (i : I) {β : ℝ}
    (hβ : ((1 + ε) ^ p - 1) * ∑ a ∈ {a | grp a = k} with a ∈ r i, c a ≤ β) (s : ℝ)
    {z : ℓ²(κ, ℂ)} {C : ℝ} (hz : MulNormLE (fun k ↦ w i k ^ p) C z) :
    MulNormLE (fun k ↦ w i k ^ p) (C * Real.exp (|s| * β))
      (exp (s • (-Complex.I) • extendL2 b (part b T E grpD grp k)) z) := by
  obtain ⟨⟨a, ha, hAb⟩, hsa, -⟩ := h.isL2Bounded_part grpD grp hEb k
  have hη := h.pos i
  refine (hz.exp (δ := (2 * η i) ^ p) (by positivity)
    (fun k ↦ pow_le_pow_left₀ (by positivity) (h.two_mul_le i k) p) ha hAb hsa
    (mul_nonneg (energyGrowth_nonneg hε) (Finset.sum_nonneg fun a _ ↦ h.nonneg a))
    (h.isL2Bounded_conj_part hε hwε {i | grpD i = k} {a | grp a = k} i p) s).mono ?_
  have := hz.nonneg
  gcongr

variable (hχ : ∀ i, ∑ a ∈ r i, c a ≤ χ) (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ)
include hχ hγ hl

omit [DecidableRel rel] [Fintype K] [∀ a i, Decidable (a ∈ r i)] in
/-- The growth of the moments in one step of a product formula. -/
theorem mulNormLE_productFormula [Finite K] (i : I) (s : ℝ) {z : ℓ²(κ, ℂ)} {C : ℝ}
    (hz : MulNormLE (fun k ↦ w i k ^ p) C z) :
    MulNormLE (fun k ↦ w i k ^ p) (C * Real.exp (|s| * (γ * (((1 + ε) ^ p - 1) * χ))))
      (productFormula (fun k ↦ (-Complex.I) • extendL2 b (part b T E grpD grp k)) l s z) := by
  classical
  cases nonempty_fintype K
  have hC := hz.nonneg
  refine ((onPath_end s (exponents _ l) z).growth_le hl
    (A := fun k ↦ (-Complex.I) • extendL2 b (part b T E grpD grp k)) (Φ := fun z C ↦
    MulNormLE (fun k ↦ w i k ^ p) C z)
    (β := fun k ↦ ((1 + ε) ^ p - 1) * ∑ a ∈ {a | grp a = k} with a ∈ r i, c a)
    (fun k ↦ mul_nonneg (energyGrowth_nonneg hε) (Finset.sum_nonneg fun a _ ↦ h.nonneg a))
    (fun z C C' hC h ↦ h.mono hC)
    (fun k s z C hz ↦ h.mulNormLE_exp_part grpD grp hEb hε hwε k i le_rfl s hz) hC hz).mono ?_
  have := sum_growth_le grp (p := p) hχ hε i
  gcongr

variable (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hp1 : 1 ≤ p) (hp : (1 + ε) ^ p ≤ 2)
  (hμ : ∀ i, 0 < μ i) (hδ : ∀ a a', Near rel p a a' → ∑ i with a' ∈ r i, 3 * μ i ≤ δ a)
  (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p)
include hg hp1 hp hμ hδ hS

/-- **The error of one step for bounded energies**, with constants that do not contain the bounds of
the energies. The moments of the state before the step are at most `C_i`, with
`C_i e^{|τ| γ ((1 + ε)^p - 1) χ} ≤ e μ_i^p R`. -/
theorem norm_productFormula_apply_sub_exp_le {τ' R : ℝ} {y : ℓ²(κ, ℂ)} (hy : ‖y‖ ≤ R) {C : I → ℝ}
    (hyC : ∀ i, (r i).Nonempty → MulNormLE (fun k ↦ w i k ^ p) (C i) y)
    (hD : ∀ i, (r i).Nonempty → C i * Real.exp (|τ'| * (γ * (((1 + ε) ^ p - 1) * χ))) ≤
      Real.exp 1 * (μ i ^ p * R)) :
    ‖productFormula (fun k ↦ (-Complex.I) • extendL2 b (part b T E grpD grp k)) l τ' y -
      exp ((-Complex.I * τ') • ∑ k, extendL2 b (part b T E grpD grp k)) y‖ ≤
        γ ^ (p + 1) / (p + 1) * |τ'| ^ (p + 1) *
          (Real.exp 1 * R * (p ! * ∑ a, 2 * c a * (2 * (2 * g + δ a)) ^ p)) := by
  have hR := (norm_nonneg y).trans hy
  refine norm_productFormula_apply_sub_exp_le_of_growth (J := {i // (r i).Nonempty})
    (h := Sum.elim (fun a ↦ extendL2 b (T a)) fun i ↦
      extendL2 b (diagonalEnd b fun j ↦ (E i j : ℂ))) (grp := Sum.elim grp grpD)
    (Φ := fun i z C ↦ MulNormLE (fun k ↦ w i k ^ p) C z)
    (β := fun i k ↦ ((1 + ε) ^ p - 1) * ∑ a ∈ {a | grp a = k} with a ∈ r i, c a)
    (C := fun i ↦ C i) (D := fun i ↦ Real.exp 1 * (μ i ^ p * R))
    (fun k ↦ (h.isL2Bounded_part grpD grp hEb k).2.1)
    (fun k ↦ (h.isL2Bounded_part grpD grp hEb k).2.2) hl hp1 hS
    (fun i k ↦ mul_nonneg (energyGrowth_nonneg hε) (Finset.sum_nonneg fun a _ ↦ h.nonneg a))
    (fun i z C C' hC h ↦ h.mono hC)
    (fun i k s z C hz ↦ h.mulNormLE_exp_part grpD grp hEb hε hwε k i le_rfl s hz) hy
    (fun i ↦ (hyC i i.property).nonneg) (fun i ↦ hyC i i.property) (fun i ↦ ?_) hγ fun ν hν ↦ ?_
  · refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (sum_growth_le grp hχ hε i) hγ) (abs_nonneg _)))
        (hyC i i.property).nonneg) (hD i i.property)
  · -- the nested commutators
    have key := h.sum_nestedNorm_le (ν := ν) (m := fun _ ↦ Real.exp 1 * R) hEb hg hp1 hμ hδ
      (fun _ ↦ by positivity) fun a e d hd0 hd he ↦ hν _ _ fun z hz1 hz2 ↦
        h.norm_eval_apply_le hEb hε hwε hp1 hp hμ (hz1.trans (le_mul_of_one_le_left
          hR (Real.one_le_exp zero_le_one))) (fun i hi ↦ (hz2 ⟨i, hi⟩).mono (le_of_eq
            (by ring))) hd0 e he fun a' ha' ↦ (hd a' ha').2
    rw [← Finset.mul_sum, mul_left_comm] at key
    exact key

/-- **The Trotter error of any order for bounded energies**, with constants that do not contain the
bounds of the energies. -/
private theorem norm_pow_sub_exp_le {t : ℝ} (ht : γ * |t| * (((1 + ε) ^ p - 1) * χ) ≤ 1) {N : ℕ}
    (hN : 0 < N) {x : ℓ²(κ, ℂ)}
    (hx : ∀ i, (r i).Nonempty → MulNormLE (fun k ↦ w i k ^ p) (μ i ^ p * ‖x‖) x) :
    ‖(productFormula (fun k ↦ (-Complex.I) • extendL2 b (part b T E grpD grp k)) l (t / N) ^ N) x -
      exp ((-Complex.I * t) • ∑ k, extendL2 b (part b T E grpD grp k)) x‖ ≤
        γ ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) *
          (Real.exp 1 * ‖x‖ * (p ! * ∑ a, 2 * c a * (2 * (2 * g + δ a)) ^ p)) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set θ := ((1 + ε) ^ p - 1) * χ with hθ
  have hsa := fun k ↦ (h.isL2Bounded_part grpD grp hEb k).2.1
  set G := ∑ k, extendL2 b (part b T E grpD grp k) with hG
  have hGs : IsSelfAdjoint G := isSelfAdjoint_sum _ fun k _ ↦ hsa k
  have key := norm_stepProd_apply_sub_le_of_growth (J := {i // (r i).Nonempty})
    (Φ := fun i z C ↦ MulNormLE (fun k ↦ w i k ^ p) C z) (N := N) (x := x)
    (S := fun _ ↦ productFormula (fun k ↦ (-Complex.I) • extendL2 b (part b T E grpD grp k)) l
      (t / N)) (V := fun _ ↦ exp ((-Complex.I * (t / N : ℝ)) • G))
    (Λ := fun _ ↦ |t / N| * (γ * θ)) (C := fun i ↦ μ i ^ p * ‖x‖)
    (fun _ ↦ norm_productFormula_apply_le hsa l _) (fun _ ↦ norm_exp_neg_I_mul_smul_apply_le hGs _)
    (fun i _ z C _ hz ↦ h.mulNormLE_productFormula grpD grp hEb hε hwε hχ hγ hl i _ hz)
    (fun i ↦ mul_nonneg (pow_nonneg (hμ i).le p) (norm_nonneg x)) (fun i ↦ hx i i.property)
    fun n hn y hy hyC ↦ h.norm_productFormula_apply_sub_exp_le grpD grp hEb hε hwε hχ hγ hl hg hp1
      hp hμ hδ hS hy (C := fun i ↦ μ i ^ p * ‖x‖ * Real.exp (n * (|t / N| * (γ * θ))))
      (fun i hi ↦ hyC ⟨i, hi⟩) fun i hi ↦ ?_
  · have h6 := exp_neg_I_mul_smul_pow G t hN
    simp only [stepProd_const] at key
    rw [h6] at key
    refine key.trans_eq ?_
    rw [abs_div, Nat.abs_cast, div_pow]
    field_simp
    ring
  · have hχ0 : 0 ≤ θ := mul_nonneg (energyGrowth_nonneg hε)
      ((Finset.sum_nonneg fun a _ ↦ h.nonneg a).trans (hχ i))
    rw [mul_assoc, ← Real.exp_add, mul_comm (Real.exp 1)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (mul_nonneg (pow_nonneg (hμ i).le p) (norm_nonneg x))
    have h4 : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
    calc n * (|t / N| * (γ * θ)) + |t / N| * (γ * θ) = (n + 1) * (|t / N| * (γ * θ)) := by ring
      _ ≤ N * (|t / N| * (γ * θ)) := by gcongr
      _ = γ * |t| * θ := by rw [abs_div, Nat.abs_cast]; field_simp
      _ ≤ 1 := ht

end Step

/-! ### The error for unbounded energies -/

omit [∀ a i, Decidable (a ∈ r i)] [DecidableRel rel] in
/-- **Clipped energies.** The product formula and the evolution are the limits, on every state, of
those for the clipped energies `max (-R) (min R E_i)`, whose parts are bounded. -/
theorem tendsto_clip_part {D : I → Module.End ℂ M}
    (hD : ∀ i k, D i (b k) = (E i k : ℂ) • b k) {W : K → UnitaryFlow ℓ²(κ, ℂ)}
    {U : UnitaryFlow ℓ²(κ, ℂ)} (hW : ∀ k, IsGeneratedBy b (W k)
      (∑ i with grpD i = k, D i + ∑ a with grp a = k, T a))
    (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a)) (l : List (ℝ × K)) (t s : ℝ) (N : ℕ)
    (x : ℓ²(κ, ℂ)) :
    Filter.Tendsto (fun R : ℕ ↦ exp ((-Complex.I * t) • ∑ k, extendL2 b
        (part b T (fun i k ↦ ManyBody.clip R (E i k)) grpD grp k)) x) Filter.atTop (nhds (U t x)) ∧
      Filter.Tendsto (fun R : ℕ ↦ (productFormula (fun k ↦ (-Complex.I) • extendL2 b
        (part b T (fun i k ↦ ManyBody.clip R (E i k)) grpD grp k)) l s ^ N) x) Filter.atTop
        (nhds ((UnitaryFlow.formula W l s ^ N) x)) := by
  let ER : ℕ → I → κ → ℝ := fun R i k ↦ ManyBody.clip R (E i k)
  let DR : ℕ → I → Module.End ℂ M := fun R i ↦ diagonalEnd b fun k ↦ (ER R i k : ℂ)
  have hDR : ∀ R i k, DR R i (b k) = (ManyBody.clip R (E i k) : ℂ) • b k := fun R i k ↦
    diagonalEnd_basis _ k
  have hTb : ∀ sT : Finset τ, IsL2Bounded b (∑ a ∈ sT, T a) (∑ a ∈ sT, c a) := fun sT ↦
    IsL2Bounded.sum sT fun a _ ↦ h.bounded a
  have hTs : ∀ (sT : Finset τ) x y,
      basisInner b ((∑ a ∈ sT, T a) x) y = basisInner b x ((∑ a ∈ sT, T a) y) := fun sT x y ↦ by
    simp only [LinearMap.sum_apply, map_sum, h.symm]
  -- the clipped parts and their unitary groups
  have hEb : ∀ R i, ∃ B, ∀ k, |ER R i k| ≤ B := fun R i ↦ ⟨R, fun k ↦ abs_clip_le R _⟩
  have hpart := fun R k ↦ (h.clip R).isL2Bounded_part grpD grp (hEb R) k
  let WR : ℕ → K → UnitaryFlow ℓ²(κ, ℂ) := fun R k ↦
    UnitaryFlow.ofBounded (extendL2 b (part b T (ER R) grpD grp k)) (hpart R k).2.1
  have hWR : ∀ R k, IsGeneratedBy b (WR R k)
      (∑ i with grpD i = k, DR R i + ∑ a with grp a = k, T a) := fun R k y ↦ by
    obtain ⟨⟨C, -, hC⟩, hsa, -⟩ := hpart R k
    have := UnitaryFlow.hasDerivAt_ofBounded _ hsa (toL2 b y)
    rwa [extendL2_toL2 hC] at this
  -- the sum of the clipped parts
  have hpartU := fun R ↦ (h.clip R).isL2Bounded_part (fun _ ↦ ()) (fun _ ↦ ()) (hEb R) ()
  let UR : ℕ → UnitaryFlow ℓ²(κ, ℂ) := fun R ↦
    UnitaryFlow.ofBounded (extendL2 b (part b T (ER R) (fun _ ↦ ()) (fun _ ↦ ()) ()))
      (hpartU R).2.1
  have hUR : ∀ R, IsGeneratedBy b (UR R) (∑ i, DR R i + ∑ a, T a) := fun R y ↦ by
    obtain ⟨⟨C, -, hC⟩, hsa, -⟩ := hpartU R
    have := UnitaryFlow.hasDerivAt_ofBounded _ hsa (toL2 b y)
    rw [extendL2_toL2 hC] at this
    have e : part b T (ER R) (fun _ ↦ ()) (fun _ ↦ ()) () = ∑ i, DR R i + ∑ a, T a := by
      simp only [part, Finset.filter_true, DR]
    exact e ▸ this
  have hsum : ∀ R, ∑ k, extendL2 b (part b T (ER R) grpD grp k) =
      extendL2 b (part b T (ER R) (fun _ ↦ ()) (fun _ ↦ ()) ()) := fun R ↦ by
    rw [(hpartU R).2.2]
    rw [Finset.sum_congr rfl fun k _ ↦ (hpart R k).2.2, Finset.sum_fiberwise]
    exact (Finset.sum_congr (Finset.filter_true_of_mem fun y _ ↦ by rcases y <;> rfl)
      fun _ _ ↦ rfl).symm
  have hlimU := IsGeneratedBy.tendsto_clip Finset.univ hD hDR (hTb _) (hTs _) hU hUR
  have hlimW : ∀ k t x, Filter.Tendsto (fun R ↦ WR R k t x) Filter.atTop (nhds (W k t x)) :=
    fun k ↦ IsGeneratedBy.tendsto_clip _ hD hDR (hTb _) (hTs _) (hW k) fun R ↦ hWR R k
  refine ⟨(hlimU t x).congr fun R ↦ by rw [hsum]; rfl,
    (UnitaryFlow.tendsto_formula_pow hlimW l s N x).congr fun R ↦ ?_⟩
  exact (UnitaryFlow.formula_pow_apply_eq (W := WR R) (S := ⊤)
    (A := fun k ↦ extendL2 b (part b T (ER R) grpD grp k)) (fun _ _ _ _ ↦ Submodule.mem_top)
    (fun k t y _ ↦ rfl) l s N (x := x) Submodule.mem_top).1

/-- **The Trotter error of any order with unbounded energies.** Let `H = ∑_i E_i + ∑_a T_a` with
real functions `E_i` of the configurations, bounded or not, and bounded symmetric terms, as in
`ManyBody.WeightedSteps`, let the terms be grouped into parts with the unitary groups `W_k`, and let
`𝒮` be a product formula of order `p ≥ 1` with `∑_{j : k_j = k} |a_j| ≤ γ` for every part. Let
`‖w_i^p x‖ ≤ μ_i^p ‖x‖` for every energy that is changed by some term, let
`∑_{i : b ∈ r_i} 3 μ_i ≤ δ_a` for the terms `b` within `p` steps of the term `a`, and let
`γ |t| ((1 + ε)^p - 1) χ ≤ 1`. Then
`‖e^{-itH} x - 𝒮(t/N)^N x‖ ≤
γ^{p+1}/(p+1) |t|^{p+1}/N^p e p! ∑_a 2 c_a (2 (2 g + δ_a))^p ‖x‖`. -/
theorem norm_sub_formula_pow_le {D : I → Module.End ℂ M}
    (hD : ∀ i k, D i (b k) = (E i k : ℂ) • b k) {W : K → UnitaryFlow ℓ²(κ, ℂ)}
    {U : UnitaryFlow ℓ²(κ, ℂ)} (hW : ∀ k, IsGeneratedBy b (W k)
      (∑ i with grpD i = k, D i + ∑ a with grp a = k, T a))
    (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a))
    (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hχ : ∀ i, ∑ a ∈ r i, c a ≤ χ) (hε : 0 ≤ ε)
    (hwε : ∀ i k, η i ≤ ε * w i k) (hp1 : 1 ≤ p) (hp : (1 + ε) ^ p ≤ 2) (hμ : ∀ i, 0 < μ i)
    (hδ : ∀ a a', Near rel p a a' → ∑ i with a' ∈ r i, 3 * μ i ≤ δ a) (hγ : 0 ≤ γ)
    (hl : ∀ k, weight l k ≤ γ) (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ),
      IsOrder (productFormula A l) (∑ k, A k) p) {t : ℝ}
    (ht : γ * |t| * (((1 + ε) ^ p - 1) * χ) ≤ 1) {N : ℕ} (hN : 0 < N) {x : ℓ²(κ, ℂ)}
    (hx : ∀ i, (r i).Nonempty → MulNormLE (fun k ↦ w i k ^ p) (μ i ^ p * ‖x‖) x) :
    ‖U t x - (UnitaryFlow.formula W l (t / N) ^ N) x‖ ≤
      γ ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) *
        (Real.exp 1 * (p ! * ∑ a, 2 * c a * (2 * (2 * g + δ a)) ^ p)) * ‖x‖ := by
  obtain ⟨h1, h2⟩ := h.tendsto_clip_part grpD grp hD hW hU l t (t / N) N x
  refine le_of_tendsto (h1.sub h2).norm (Filter.Eventually.of_forall fun R ↦ ?_)
  rw [norm_sub_rev]
  exact ((h.clip R).norm_pow_sub_exp_le grpD grp (fun i ↦ ⟨R, fun k ↦ abs_clip_le R _⟩) hε hwε hχ hγ
    hl hg hp1 hp hμ hδ hS ht hN hx).trans_eq (by ring)

end WeightedSteps

end ManyBody

end
