/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.HaarMoment
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The leading term of the `SU(N)` Weingarten function

For `s - r = N q` the integrals over `SU(N)` of `r` matrix elements of `U` and `s` of `U†` are
expressed in arXiv:1812.06069 by the function (equation `Wgn_SUN`)
`Wg^{N,q}(σ) = (1 / (r! (r + N q)!)) Σ_{λ ⊢ r} d(λ) d(λ + q^N) / s_λ(1^N) χ_λ(σ)`, `σ ∈ S_r`
(`LGT.OneLink.weingartenSU`). Section 2 ends with "a conjecture about large-`N` asymptotic
behaviour", equation `WgSUN_asymp`:

`Wg^{N,q}(σ) = (1 / (N^r (N!)^q)) (δ_{σ,1} + O(1/N))`.

* **The correct leading term** is
  `Wg^{N,q}(σ) = (1 / N^r) ∏_{j < q} (j! / (N + j)!) (δ_{σ,1} + O(1/N))` for all fixed `r`, `q` and
  `σ` (`LGT.OneLink.weingartenSU_asymptotics`).
* The printed formula therefore holds exactly for `q ≤ 1` (`LGT.OneLink.weingartenSU_printed_iff`).
  For `q ≥ 2` the quantity `N^r (N!)^q Wg^{N,q}(1)`, which should tend to one, tends to zero
  (`LGT.OneLink.tendsto_weingartenSU_one`).

The proof is a product formula: for `N ≥ r` the summand of `λ` is
`A_N(q) (d(λ) / r!) χ_λ(σ) ∏_i (q + N - i)! / (λ_i + q + N - i)!`, `i ≥ 1`, with
`A_N(q) = ∏_{j<q} j! / (N + j)!`, and `Σ_λ d(λ) χ_λ(σ) = r! δ_{σ,1}`.
-/

open Finset PermutationRepresentation TensorPower Filter Asymptotics

open scoped Nat Topology

namespace LGT.OneLink

variable {r : ℕ}

/-- The character `χ_λ(σ)` of the symmetric group. -/
noncomputable def symChar (l : IrrepLabel (Equiv.Perm (Fin r))) (σ : Equiv.Perm (Fin r)) : ℂ :=
  (IrrepLabel.block l (MonoidAlgebra.single σ 1)).trace

/-- **The `SU(N)` Weingarten function**, equation `Wgn_SUN` of arXiv:1812.06069. The sum is over
the partitions of `r` with at most `N` rows, `d(λ + q^N)` is `LGT.OneLink.dimSym` and `s_λ(1^N)`,
the dimension of the representation `λ` of `U(N)`, is the multiplicity of `λ` in `(ℂ^N)^{⊗r}`. -/
noncomputable def weingartenSU (N q : ℕ) (σ : Equiv.Perm (Fin r)) : ℂ :=
  open Classical in
  1 / ((r ! : ℂ) * (r + N * q)!) *
    ∑ l ∈ univ.filter fun l : IrrepLabel (Equiv.Perm (Fin r)) ↦ HasRows N l,
      (l.dim : ℂ) * (dimSym fun i ↦ part N l i + q : ℝ) / multiplicity (copyPerm (Fin N) r) l *
        symChar l σ

/-- `Σ_λ d(λ) χ_λ(σ) = r! δ_{σ,1}`. -/
theorem sum_dim_mul_symChar (σ : Equiv.Perm (Fin r)) :
    ∑ l : IrrepLabel (Equiv.Perm (Fin r)), (l.dim : ℂ) * symChar l σ =
      if σ = 1 then (r ! : ℂ) else 0 := by
  have h := trace_groupAlgebraRep (regular (Equiv.Perm (Fin r))) (MonoidAlgebra.single σ 1)
  rw [trace_groupAlgebraRep_regular] at h
  simp only [multiplicity_regular] at h
  calc _ = _ := sum_congr rfl fun l _ ↦ mul_comm _ _
    _ = _ := h.symm
    _ = _ := by
      rw [Fintype.card_perm, Fintype.card_fin, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hσ : σ = 1 <;> simp [hσ, eq_comm]

/-! ### The product formula -/

private noncomputable def vand (N : ℕ) : ℝ := ∏ i : Fin N, ∏ j ∈ Ioi i, ((j : ℕ) - (i : ℕ) : ℝ)

private theorem weylFormula_mul_vand {N : ℕ} (p : Fin N → ℕ) :
    Partition.weylFormula p * vand N =
      ∏ i : Fin N, ∏ j ∈ Ioi i, ((p i : ℝ) - p j + (j : ℕ) - (i : ℕ)) := by
  have h1 (F : Fin N → Fin N → ℝ) :
      ∏ ij ∈ Partition.rowPairs N, F ij.1 ij.2 = ∏ i, ∏ j ∈ Ioi i, F i j := by
    rw [prod_sigma', Partition.rowPairs]
    refine prod_nbij' (fun p ↦ ⟨p.1, p.2⟩) (fun p ↦ (p.1, p.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp; simpa using hp
    · rintro ⟨i, j⟩ hp; simpa using hp
    · intro p _; rfl
    · rintro ⟨i, j⟩ _; rfl
    · rintro ⟨i, j⟩ _; rfl
  rw [Partition.weylFormula, h1 fun i j ↦ ((Partition.shiftedPart p i : ℝ) -
    Partition.shiftedPart p j) / ((j : ℕ) - (i : ℕ) : ℝ), vand, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j hj ↦ ?_
  have h2 : (i : ℕ) < j := Fin.lt_def.mp (mem_Ioi.mp hj)
  have h3 : ((j : ℕ) - (i : ℕ) : ℝ) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast h2.ne'
  have hi := i.2
  have hj := j.2
  have e1 : ((N - 1 - (i : ℕ) : ℕ) : ℝ) = N - 1 - (i : ℕ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have e2 : ((N - 1 - (j : ℕ) : ℕ) : ℝ) = N - 1 - (j : ℕ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [div_mul_cancel₀ _ h3]
  simp only [Partition.shiftedPart]
  push_cast [e1, e2]
  ring

private theorem dimSym_add {N : ℕ} (p : Fin N → ℕ) (q : ℕ) :
    dimSym (fun i ↦ p i + q) = (∑ i, p i + N * q)! * (Partition.weylFormula p * vand N) /
      ∏ i : Fin N, ((p i + q + (N - 1 - i))! : ℝ) := by
  have h1 : ∑ i, (p i + q) = ∑ i, p i + N * q := by simp [sum_add_distrib]
  rw [dimSym, h1, weylFormula_mul_vand]
  congr 2
  refine prod_congr rfl fun i _ ↦ prod_congr rfl fun j _ ↦ ?_
  push_cast; ring

private theorem vand_eq (N q : ℕ) :
    vand N = coeffA N q * ∏ i : Fin N, ((q + (N - 1 - i))! : ℝ) := by
  have h1 := dimSym_add (0 : Fin N → ℕ) q
  have h2 := dimSym_eq (N := N) fun _ ↦ q
  have h3 : Partition.weylFormula (0 : Fin N → ℕ) = 1 := Partition.weylFormula_zero
  simp only [Pi.zero_apply, zero_add, sum_const_zero, h3, one_mul] at h1
  rw [h1] at h2
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have h4 : ((N * q)! : ℝ) ≠ 0 := by positivity
  have h5 : ∏ i : Fin N, ((q + (N - 1 - i))! : ℝ) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ by positivity
  rw [mul_div_assoc] at h2
  have h6 := mul_left_cancel₀ h4 h2
  rw [div_eq_iff h5] at h6
  exact h6

/-- The factor of a row of length `m` in position `i`. -/
private noncomputable def rowFactor (q i m N : ℕ) : ℝ :=
  (N : ℝ) ^ m * (q + (N - 1 - i))! / (m + q + (N - 1 - i))!

private theorem hasRows_of_le {N : ℕ} (hN : r ≤ N) (l : IrrepLabel (Equiv.Perm (Fin r))) :
    HasRows N l := fun _ ha ↦ labelPart_of_le l (hN.trans ha)

/-- The product formula for `N ≥ r`. -/
private theorem weingartenSU_eq {N : ℕ} (hN : r ≤ N) (q : ℕ) (σ : Equiv.Perm (Fin r)) :
    (N : ℂ) ^ r * weingartenSU N q σ = coeffA N q * (1 / (r ! : ℂ) *
      ∑ l : IrrepLabel (Equiv.Perm (Fin r)), (l.dim : ℂ) * symChar l σ *
        (∏ i ∈ range r, rowFactor q i (labelPart l i) N : ℝ)) := by
  classical
  rw [weingartenSU, filter_true_of_mem fun l _ ↦ hasRows_of_le hN l, ← mul_assoc, mul_sum, mul_sum,
    mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  have hl := hasRows_of_le hN l
  have hW := multiplicity_eq_weylFormula l hl
  have hW0 : Partition.weylFormula (part N l) ≠ 0 := by
    rw [← hW]; exact_mod_cast (multiplicity_pos hl).ne'
  have h5 : ∏ i : Fin N, ((part N l i + q + (N - 1 - i))! : ℝ) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ by positivity
  -- the product over the rows
  have h1 : ∏ i ∈ range r, rowFactor q i (labelPart l i) N =
      (N : ℝ) ^ r * (∏ i : Fin N, ((q + (N - 1 - i))! : ℝ)) /
        ∏ i : Fin N, ((part N l i + q + (N - 1 - i))! : ℝ) := by
    have h2 : ∏ i ∈ range r, rowFactor q i (labelPart l i) N =
        ∏ i ∈ range N, rowFactor q i (labelPart l i) N := by
      refine prod_subset (range_subset_range.mpr hN) fun i _ hi ↦ ?_
      rw [labelPart_of_le l (not_lt.mp fun h ↦ hi (mem_range.mpr h)), rowFactor, pow_zero, one_mul,
        zero_add]
      exact div_self (by positivity)
    rw [h2, ← Fin.prod_univ_eq_prod_range fun i ↦ rowFactor q i (labelPart l i) N]
    simp only [rowFactor]
    rw [prod_div_distrib, prod_mul_distrib, prod_pow_eq_pow_sum]
    congr 3
    exact sum_part hl
  have h3 : (dimSym fun i ↦ part N l i + q) = (r + N * q)! *
      (Partition.weylFormula (part N l) * (coeffA N q * ∏ i : Fin N, ((q + (N - 1 - i))! : ℝ))) /
        ∏ i : Fin N, ((part N l i + q + (N - 1 - i))! : ℝ) := by
    rw [dimSym_add, sum_part hl, vand_eq N q]
  have hWc : ((multiplicity (copyPerm (Fin N) r) l : ℕ) : ℂ) =
      ((Partition.weylFormula (part N l) : ℝ) : ℂ) := by rw [← hW]; simp
  have hW0c : ((Partition.weylFormula (part N l) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hW0
  rw [h1, h3, hWc]
  have h6 : (((r + N * q)! : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.factorial_pos _).ne'
  have h7 : ((r + N * q)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h8 : (r ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h9 : ((∏ i : Fin N, ((part N l i + q + (N - 1 - i))! : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast h5
  generalize (∏ i : Fin N, ((part N l i + q + (N - 1 - i))! : ℝ)) = A at *
  generalize (∏ i : Fin N, ((q + (N - 1 - i))! : ℝ)) = B at *
  push_cast
  field_simp

/-! ### Asymptotics -/

private theorem isBigO_mul {f g : ℕ → ℝ} (hf : (fun N ↦ f N - 1) =O[atTop] fun N : ℕ ↦ 1 / (N : ℝ))
    (hg : (fun N ↦ g N - 1) =O[atTop] fun N : ℕ ↦ 1 / (N : ℝ)) :
    (fun N ↦ f N * g N - 1) =O[atTop] fun N : ℕ ↦ 1 / (N : ℝ) := by
  have h1 : (fun N : ℕ ↦ 1 / (N : ℝ)) =O[atTop] fun _ ↦ (1 : ℝ) :=
    tendsto_one_div_atTop_nhds_zero_nat.isBigO_one ℝ
  have h2 := (hf.mul (hg.trans h1)).add (hf.add hg |>.congr_right fun N ↦ (mul_one _).symm)
  refine (h2.congr_right fun N ↦ mul_one _).congr_left fun N ↦ ?_
  ring

private theorem isBigO_div (a : ℝ) :
    (fun N : ℕ ↦ (N : ℝ) / (N + a) - 1) =O[atTop] fun N : ℕ ↦ 1 / (N : ℝ) := by
  refine IsBigO.of_bound (2 * |a|) ?_
  filter_upwards [eventually_ge_atTop (⌈2 * |a|⌉₊ + 1)] with N hN
  have h1 : 2 * |a| + 1 ≤ N := by
    calc 2 * |a| + 1 ≤ ⌈2 * |a|⌉₊ + 1 := by gcongr; exact Nat.le_ceil _
      _ ≤ N := by exact_mod_cast hN
  have h2 := neg_abs_le a
  have h3 := abs_nonneg a
  have hN0 : (0 : ℝ) < N := by linarith
  have h4 : (N : ℝ) / 2 ≤ N + a := by linarith
  have h5 : (0 : ℝ) < N + a := by linarith
  have h6 : (N : ℝ) / (N + a) - 1 = -a / (N + a) := by field_simp; ring
  have h7 : (0 : ℝ) < 1 / N := by positivity
  rw [h6, norm_div, norm_neg, Real.norm_of_nonneg h5.le, Real.norm_of_nonneg h7.le,
    Real.norm_eq_abs, div_le_iff₀ h5]
  calc |a| = 2 * |a| * (1 / N) * (N / 2) := by field_simp
    _ ≤ 2 * |a| * (1 / N) * (N + a) := by gcongr

private theorem isBigO_rowFactor (q i m : ℕ) :
    (fun N ↦ rowFactor q i m N - 1) =O[atTop] fun N : ℕ ↦ 1 / (N : ℝ) := by
  induction m with
  | zero =>
    refine (isBigO_zero (fun N : ℕ ↦ 1 / (N : ℝ)) atTop).congr_left fun N ↦ ?_
    rw [rowFactor, pow_zero, one_mul, zero_add, div_self (by positivity), sub_self]
  | succ m ih =>
    refine (isBigO_mul ih (isBigO_div (m + q - i))).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (i + 1)] with N hN
    have h1 : m + 1 + q + (N - 1 - i) = m + q + (N - 1 - i) + 1 := by ring
    have h2 : ((m + q + (N - 1 - i) + 1 : ℕ) : ℝ) = N + (m + q - i) := by
      have : ((N - 1 - i : ℕ) : ℝ) = N - 1 - i := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
      push_cast [this]; ring
    have h3 : (N + (m + q - i) : ℝ) ≠ 0 := by rw [← h2]; positivity
    rw [rowFactor, rowFactor, h1, Nat.factorial_succ, Nat.cast_mul, h2, pow_succ]
    field_simp

private theorem isBigO_prod (s : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i, (fun N ↦ f i N - 1) =O[atTop] fun N : ℕ ↦ 1 / (N : ℝ)) :
    (fun N ↦ ∏ i ∈ s, f i N - 1) =O[atTop] fun N : ℕ ↦ 1 / (N : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBigO_zero (fun N : ℕ ↦ 1 / (N : ℝ)) atTop
  | insert a s ha ih => simp only [prod_insert ha]; exact isBigO_mul (hf a) ih

private theorem prod_succ_add (N q : ℕ) :
    ∏ j ∈ range q, ((N + 1 + j : ℕ) : ℝ) = (q + N)! / N ! := by
  have h0 : (N ! : ℝ) ≠ 0 := by positivity
  induction q with
  | zero => simp [h0]
  | succ q ih =>
    have : q + 1 + N = q + N + 1 := by ring
    rw [prod_range_succ, ih, this, Nat.factorial_succ]
    push_cast; ring

/-- `A_N(q) = ∏_{j<q} j! / (N + j)!`. -/
theorem coeffA_eq_prod (N q : ℕ) :
    coeffA N q = ∏ j ∈ range q, ((j ! : ℝ) / (N + j)!) := by
  induction N with
  | zero =>
    rw [coeffA_eq, prod_range_zero]
    symm
    refine prod_eq_one fun j _ ↦ ?_
    rw [zero_add]; exact div_self (by positivity)
  | succ N ih =>
    have h1 := prod_succ_add N q
    rw [coeffA_succ, ih]
    have h2 (j : ℕ) : ((j ! : ℝ) / (N + 1 + j)!) = (j ! / (N + j)!) / ((N + 1 + j : ℕ) : ℝ) := by
      have : N + 1 + j = N + j + 1 := by ring
      rw [this, Nat.factorial_succ]; push_cast; field_simp
    rw [prod_congr rfl fun j _ ↦ h2 j, prod_div_distrib (g := fun j ↦ ((N + 1 + j : ℕ) : ℝ)), h1]
    have : (N ! : ℝ) ≠ 0 := by positivity
    field_simp

/-- **The leading term of the `SU(N)` Weingarten function** for fixed `r`, `q` and `σ ∈ S_r`:
`Wg^{N,q}(σ) = N^{-r} ∏_{j<q} (j! / (N + j)!) (δ_{σ,1} + O(1/N))`. -/
theorem weingartenSU_asymptotics (q : ℕ) (σ : Equiv.Perm (Fin r)) :
    (fun N : ℕ ↦ (N : ℂ) ^ r * (∏ j ∈ range q, ((N + j)! / j ! : ℂ)) * weingartenSU N q σ -
      if σ = 1 then 1 else 0) =O[atTop] fun N : ℕ ↦ 1 / (N : ℝ) := by
  have h1 : (fun N : ℕ ↦ 1 / (r ! : ℂ) * ∑ l : IrrepLabel (Equiv.Perm (Fin r)),
      (l.dim : ℂ) * symChar l σ * ((∏ i ∈ range r, rowFactor q i (labelPart l i) N - 1 : ℝ) : ℂ))
        =O[atTop] fun N : ℕ ↦ 1 / (N : ℝ) := by
    refine IsBigO.const_mul_left (IsBigO.fun_sum fun l _ ↦ IsBigO.const_mul_left ?_ _) _
    refine IsBigO.trans (isBigO_of_le _ fun N ↦ ?_)
      (isBigO_prod (range r) (fun i ↦ rowFactor q i (labelPart l i))
        fun i ↦ isBigO_rowFactor q i _)
    rw [Complex.norm_real]
  refine h1.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop r] with N hN
  have h2 := weingartenSU_eq hN q σ
  have h3 : (∏ j ∈ range q, ((N + j)! / j ! : ℂ)) * (coeffA N q : ℂ) = 1 := by
    rw [coeffA_eq_prod]
    push_cast
    rw [← prod_mul_distrib]
    refine prod_eq_one fun j _ ↦ ?_
    have a1 : ((N + j)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have a2 : (j ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    field_simp
  have h4 : (r ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h5 : (if σ = 1 then 1 else 0 : ℂ) = 1 / (r ! : ℂ) *
      ∑ l : IrrepLabel (Equiv.Perm (Fin r)), (l.dim : ℂ) * symChar l σ := by
    rw [sum_dim_mul_symChar]; split_ifs <;> simp [h4]
  rw [h5]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, mul_sub, mul_one, sum_sub_distrib]
  set S := ∑ l : IrrepLabel (Equiv.Perm (Fin r)), (l.dim : ℂ) * symChar l σ *
    ((∏ i ∈ range r, rowFactor q i (labelPart l i) N : ℝ) : ℂ)
  linear_combination (-(1 / (r ! : ℂ) * S)) * h3 -
    (∏ j ∈ range q, ((N + j)! / j ! : ℂ)) * h2

/-! ### The printed formula -/

/-- The quotient of the printed and the correct prefactor. -/
private noncomputable def ratio (N q : ℕ) : ℝ :=
  (N ! : ℝ) ^ q * ∏ j ∈ range q, ((j ! : ℝ) / (N + j)!)

private theorem ratio_eq (N q : ℕ) :
    ratio N q = ∏ j ∈ range q, ((N ! : ℝ) * j ! / (N + j)!) := by
  rw [ratio, ← card_range q, ← prod_const, card_range, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ ↦ by ring

private theorem tendsto_ratio_q {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun N ↦ ratio N q) atTop (𝓝 0) := by
  refine squeeze_zero (g := fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) (fun N ↦ ?_) (fun N ↦ ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [ratio_eq]; exact prod_nonneg fun j _ ↦ by positivity
  · rw [ratio_eq, ← mul_prod_erase _ _ (mem_range.mpr hq)]
    have h1 : (N ! : ℝ) * (1)! / (N + 1)! = 1 / ((N : ℝ) + 1) := by
      have : (N ! : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ N, Nat.factorial_one]; push_cast; field_simp
    rw [h1]
    refine mul_le_of_le_one_right (by positivity) (Finset.prod_le_one₀ (fun j _ ↦ by positivity)
      fun j _ ↦ ?_)
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add N j)

private theorem printed_eq (N q : ℕ) (σ : Equiv.Perm (Fin r)) :
    (N : ℂ) ^ r * (N ! : ℂ) ^ q * weingartenSU N q σ = (ratio N q : ℂ) *
      ((N : ℂ) ^ r * (∏ j ∈ range q, ((N + j)! / j ! : ℂ)) * weingartenSU N q σ) := by
  have h3 : (∏ j ∈ range q, ((N + j)! / j ! : ℂ)) * ∏ j ∈ range q, ((j ! : ℂ) / (N + j)!) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun j _ ↦ ?_
    have a1 : ((N + j)! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    have a2 : (j ! : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
    field_simp
  rw [ratio]
  push_cast
  linear_combination (-((N : ℂ) ^ r * (N ! : ℂ) ^ q * weingartenSU N q σ)) * h3

/-- **The printed formula fails for `q ≥ 2`**: `N^r (N!)^q Wg^{N,q}(1)`, which would tend to one by
equation `WgSUN_asymp` of arXiv:1812.06069, tends to zero. -/
theorem tendsto_weingartenSU_one {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun N : ℕ ↦ (N : ℂ) ^ r * (N ! : ℂ) ^ q *
      weingartenSU N q (1 : Equiv.Perm (Fin r))) atTop (𝓝 0) := by
  have h1 := (weingartenSU_asymptotics q (1 : Equiv.Perm (Fin r))).trans_tendsto
    tendsto_one_div_atTop_nhds_zero_nat
  simp only [ite_true] at h1
  have h2 := h1.add_const 1
  simp only [sub_add_cancel, zero_add] at h2
  have h3 := ((Complex.continuous_ofReal.tendsto 0).comp (tendsto_ratio_q hq)).mul h2
  simp only [Complex.ofReal_zero, zero_mul] at h3
  exact h3.congr fun N ↦ (printed_eq N q 1).symm

/-- **Equation `WgSUN_asymp` of arXiv:1812.06069 holds exactly for `q ≤ 1`**, for every `r`. -/
theorem weingartenSU_printed_iff (r q : ℕ) :
    (∀ σ : Equiv.Perm (Fin r), (fun N : ℕ ↦ (N : ℂ) ^ r * (N ! : ℂ) ^ q * weingartenSU N q σ -
      if σ = 1 then 1 else 0) =O[atTop] fun N : ℕ ↦ 1 / (N : ℝ)) ↔ q ≤ 1 := by
  constructor
  · intro H
    by_contra hq
    have h1 := (H 1).trans_tendsto tendsto_one_div_atTop_nhds_zero_nat
    simp only [ite_true] at h1
    have h2 := (tendsto_weingartenSU_one (r := r) (not_le.mp hq)).sub_const 1
    have h3 := tendsto_nhds_unique h1 h2
    simp at h3
  · intro hq σ
    refine (weingartenSU_asymptotics q σ).congr_left fun N ↦ ?_
    have h1 : ratio N q = 1 := by
      have h2 : (N ! : ℝ) ≠ 0 := by positivity
      interval_cases q <;> simp [ratio_eq, h2]
    rw [printed_eq, h1, Complex.ofReal_one, one_mul]

end LGT.OneLink
