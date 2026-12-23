/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PeriodicAverage
import LGTLean.Reduction.Digital.Trotter
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The second-order effective Hamiltonian of a sum of local terms, with an extensive error

Let `H = λ N + V` with `N = Σ_n h_n` a sum of commuting self-adjoint terms such that
`exp (2π i N) = 1` (integer eigenvalues), and `V = Σ_k V_k` a self-adjoint sum of local terms:
`V_k` commutes with `h_n` for `n ∉ Y_k`, and `V_k`, `h_n` (`n ∈ Y_k`) commute with `V_l`, `h_m`
(`m ∈ Y_l`) unless `l` is one of the at most `z` neighbours of `k`. Let `‖V_k‖ ≤ J`. This file
constructs a unitary `U` with
```
‖U H U* - (λ N + D + T₂)‖ ≤ |κ| z² s² J (44/3 + 64 z s),        s = π J / (2 λ),
```
where `|κ|` is the number of terms, `D` and `T₂` commute with `N`, `D = Σ_k 𝒟(V_k)` is the part
of `V` diagonal in `N`, and `T₂` is of second order, `‖T₂‖ ≤ 2 |κ| z s J`. For `z J ≤ λ` the error
is at most `300 |κ| z² J³ / λ²` (`norm_rotation_sub_le_cube`). The error for each term does not
depend on the number of terms, although `‖V‖` and the norm of the generator of `U` grow with it.

## The rotation

Let `𝒟` and `𝒮` be the maps of `LGT.PeriodicAverage`, `[𝒮(X), N] = 𝒟(X) - X`. The first
rotation has the generator `S = λ⁻¹ 𝒮(V) = Σ_k λ⁻¹ 𝒮(V_k)`, so that `[S, λ N] = D - V`, and
`e^S H e^{-S} = λ N + D + B + O(3)` with `B = ½ [S, V + D]`. The second rotation, with the
generator `S₂ = λ⁻¹ 𝒮(B)`, replaces `B` by its diagonal part `T₂ = 𝒟(B)`. The remainders of the
two expansions are nested commutators (`norm_exp_conj_sub_sum_le`, the Lagrange remainder of
`e^S X e^{-S}` for skew-adjoint `S`), and nested commutators of sums of local terms are bounded by
counting the terms that do not commute, never by the norms of the sums.

`𝒮` and `𝒟` are local: `𝒮(V_k)` belongs to the double commutant of `V_k` and the `h_n`,
`n ∈ Y_k` (`IsLocal`), so it commutes with every term `V_l`, `h_m` that is not a neighbour.

This file states no gauge theory, and belongs in QICLean (`QICLean/ManyBody/Hamiltonian/`, next to
the low-energy expansions there). It is stated here while its interface is settled against the
Gauss-law penalty (`LGTLean.Reduction.GaussPenaltyUniform`); the maps `𝒟`, `𝒮`, the expansion of
`e^S X e^{-S}` to any order and the predicate `IsLocal` serve the higher orders as well.

Source: the application is the effective Hamiltonian of arXiv:1503.02312, `eq:HG`, lines
1749–1760, which gives no error bound. The method is that of the local Schrieffer–Wolff
transformation of Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675, lines
1799–2145 (there attributed to Datta, Fernández and Fröhlich): a generator that is a sum of local
terms, `DFFR-method` (line 1889), each solving the commutator equation for one term of `V`, and
nested commutators bounded locally, `lemma:v` (line 1972). The theorem proved here is not one of
that paper, and differs from its Theorem `thm:local` (line 1937) as follows.

* **The unperturbed Hamiltonian.** There `H₀` is a sum of terms on single spins, and locality means
  acting on few spins. The Gauss generators are commuting terms of several links that overlap, so
  that theorem does not apply to a Gauss-law penalty. The single-spin structure is replaced by two
  hypotheses: `Σ_n h_n` has integer eigenvalues, so that the averages of `LGT.PeriodicAverage`
  solve the commutator equation, and every `V_k` commutes with all but the few `h_n`, `n ∈ Y_k`,
  so that these averages stay in the double commutant of `V_k` and the `h_n`, `n ∈ Y_k`.
* **The conclusion.** The paper compares ground-state energies, to any order `n`, with an error
  `O(N |ε|^{n+1})` and unspecified constants; the operator inequality for the truncated
  transformation is a step of its proof (`tr_error` and `deltap`, lines 1967–1986). Here that
  operator inequality is the statement, at second order only, with explicit constants. Ground-state
  energies, for which the paper needs in addition Lemma `lemma:new` (line 1557), are the subject of
  `LGTLean.Reduction.SchriefferWolffGround` and `LGTLean.Reduction.SchriefferWolffSpectrum`.

## Main definitions

* `LGT.SchriefferWolff.LocalTerms` — the locality hypotheses on the `h_n` and `V_k`.
* `LGT.SchriefferWolff.IsLocal` — membership in the double commutant of the terms in `F`.
* `LGT.SchriefferWolff.generator`, `LGT.SchriefferWolff.secondOrder`,
  `LGT.SchriefferWolff.rotation` — `S`, `T₂` and `U = e^{S₂} e^S`.

## Main results

* `LGT.SchriefferWolff.norm_exp_conj_sub_sum_le` — the remainder of `e^S X e^{-S}` at order `n`
  is at most `‖ad_S^n X‖ / n!`.
* `LGT.SchriefferWolff.rotation_mem_unitary`, `LGT.SchriefferWolff.commute_secondOrder`.
* `LGT.SchriefferWolff.LocalTerms.norm_rotation_sub_le`,
  `LGT.SchriefferWolff.LocalTerms.norm_rotation_sub_le_cube` — the extensive error.
-/

namespace LGT

namespace SchriefferWolff

open NormedSpace Set ProductFormula PeriodicAverage

open scoped Real

/-! ### The expansion of a conjugation -/

section Taylor

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- **The remainder of `e^{sx} c e^{-sx}` at order `n`**: if every `e^{ux}` is a contraction, then
`‖e^{sx} c e^{-sx} - Σ_{j < n} (s^j / j!) ad_x^j c‖ ≤ (s^n / n!) ‖ad_x^n c‖` for `s ≥ 0`. -/
theorem norm_exp_conj_sub_sum_le {x : A} (hx : ∀ u : ℝ, ‖exp (u • x)‖ ≤ 1) (n : ℕ) (c : A)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖exp (s • x) * c * exp ((-s) • x) -
        ∑ j ∈ Finset.range n, (s ^ j / j.factorial) • (fun y ↦ ⁅x, y⁆)^[j] c‖ ≤
      s ^ n / n.factorial * ‖(fun y ↦ ⁅x, y⁆)^[n] c‖ := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  induction n generalizing c s with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, one_mul, Function.iterate_zero, id_eq]
    calc ‖exp (s • x) * c * exp ((-s) • x)‖ ≤ ‖exp (s • x)‖ * ‖c‖ * ‖exp ((-s) • x)‖ :=
          norm_mul₃_le
      _ ≤ 1 * ‖c‖ * 1 := by
          gcongr
          exacts [hx _, hx _]
      _ = ‖c‖ := by ring
  | succ n ih =>
    have hd1 : ∀ u : ℝ, HasDerivAt (fun u : ℝ ↦ exp (u • x) * c * exp ((-u) • x))
        (exp (u • x) * ⁅x, c⁆ * exp ((-u) • x)) u := fun u ↦ by
      have h2 : HasDerivAt (fun u : ℝ ↦ exp ((-u) • x)) (-(x * exp ((-u) • x))) u := by
        have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) x (-u)).scomp u (hasDerivAt_neg u)
        rwa [neg_one_smul] at h
      refine (((hasDerivAt_exp_smul_const (𝕂 := ℝ) x u).mul_const c).mul h2).congr_deriv ?_
      rw [Ring.lie_def]
      noncomm_ring
    have hd2 : ∀ u : ℝ, HasDerivAt (fun u : ℝ ↦
        ∑ j ∈ Finset.range (n + 1), (u ^ j / j.factorial) • (fun y ↦ ⁅x, y⁆)^[j] c)
        (∑ j ∈ Finset.range n, (u ^ j / j.factorial) • (fun y ↦ ⁅x, y⁆)^[j] ⁅x, c⁆) u := fun u ↦ by
      simp only [Finset.sum_range_succ', pow_zero, Function.iterate_succ, Function.comp_apply]
      rw [← add_zero (∑ j ∈ Finset.range n, _)]
      refine (HasDerivAt.fun_sum fun j _ ↦ ?_).add (hasDerivAt_const u _)
      refine HasDerivAt.smul_const ?_ _
      have h := (hasDerivAt_pow (j + 1) u).div_const ((j + 1).factorial : ℝ)
      refine h.congr_deriv ?_
      have h1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, mul_div_mul_left _ _ h1]
    have hB : ∀ u : ℝ, HasDerivAt
        (fun u : ℝ ↦ u ^ (n + 1) / (n + 1).factorial * ‖(fun y ↦ ⁅x, y⁆)^[n + 1] c‖)
        (u ^ n / n.factorial * ‖(fun y ↦ ⁅x, y⁆)^[n] ⁅x, c⁆‖) u := fun u ↦ by
      have h := ((hasDerivAt_pow (n + 1) u).div_const ((n + 1).factorial : ℝ)).mul_const
        ‖(fun y ↦ ⁅x, y⁆)^[n + 1] c‖
      refine h.congr_deriv ?_
      have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, mul_div_mul_left _ _ h1]
      rfl
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := s)
      (fun u _ ↦ ((hd1 u).sub (hd2 u)).continuousAt.continuousWithinAt)
      (fun u _ ↦ ((hd1 u).sub (hd2 u)).hasDerivWithinAt) ?_ hB
      (fun u hu ↦ ih ⁅x, c⁆ hu.1) ⟨hs, le_rfl⟩
    simp [Finset.sum_range_succ']

/-- First order: `‖e^x c e^{-x} - c‖ ≤ ‖[x, c]‖`. -/
theorem norm_exp_conj_sub_one_le {x : A} (hx : ∀ u : ℝ, ‖exp (u • x)‖ ≤ 1) (c : A) :
    ‖exp x * c * exp (-x) - c‖ ≤ ‖⁅x, c⁆‖ := by
  simpa using norm_exp_conj_sub_sum_le hx 1 c zero_le_one

/-- Second order: `‖e^x c e^{-x} - (c + [x, c])‖ ≤ ½ ‖[x, [x, c]]‖`. -/
theorem norm_exp_conj_sub_two_le {x : A} (hx : ∀ u : ℝ, ‖exp (u • x)‖ ≤ 1) (c : A) :
    ‖exp x * c * exp (-x) - (c + ⁅x, c⁆)‖ ≤ 1 / 2 * ‖⁅x, ⁅x, c⁆⁆‖ := by
  simpa [Finset.sum_range_succ] using norm_exp_conj_sub_sum_le hx 2 c zero_le_one

/-- Third order: `‖e^x c e^{-x} - (c + [x, c] + ½ [x, [x, c]])‖ ≤ ⅙ ‖[x, [x, [x, c]]]‖`. -/
theorem norm_exp_conj_sub_three_le {x : A} (hx : ∀ u : ℝ, ‖exp (u • x)‖ ≤ 1) (c : A) :
    ‖exp x * c * exp (-x) - (c + ⁅x, c⁆ + (1 / 2 : ℝ) • ⁅x, ⁅x, c⁆⁆)‖ ≤
      1 / 6 * ‖⁅x, ⁅x, ⁅x, c⁆⁆⁆‖ := by
  have h := norm_exp_conj_sub_sum_le hx 3 c zero_le_one
  simpa [Finset.sum_range_succ, show Nat.factorial 3 = 6 from rfl] using h

end Taylor

/-! ### The two rotations -/

section Rotation

variable {A : Type*} [CStarAlgebra A]

/-- The generator `S = λ⁻¹ 𝒮(V)` of the first rotation: `[S, λ N] = 𝒟(V) - V`. -/
noncomputable def generator (N V : A) (lam : ℝ) : A :=
  lam⁻¹ • primitive N V

/-- The second-order terms after the first rotation, `B = ½ [S, V + 𝒟(V)]`. -/
noncomputable def pairTerm (N V W : A) (lam : ℝ) : A :=
  (1 / 2 : ℝ) • ⁅generator N V lam, W + average N W⁆

/-- **The second-order term of the effective Hamiltonian**, `T₂ = 𝒟(½ [S, V + 𝒟(V)])`. -/
noncomputable def secondOrder (N V : A) (lam : ℝ) : A :=
  average N (pairTerm N V V lam)

/-- The generator `S₂ = λ⁻¹ 𝒮(B)` of the second rotation. -/
noncomputable def secondGenerator (N V : A) (lam : ℝ) : A :=
  lam⁻¹ • primitive N (pairTerm N V V lam)

/-- **The unitary** `U = e^{S₂} e^S`. -/
noncomputable def rotation (N V : A) (lam : ℝ) : A :=
  exp (secondGenerator N V lam) * exp (generator N V lam)

variable {N V : A} {lam : ℝ}

theorem lie_generator (hper : exp ((2 * π) • (Complex.I • N)) = 1) (hl : lam ≠ 0) :
    ⁅generator N V lam, lam • N⁆ = average N V - V := by
  rw [generator, Ring.lie_def, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm lam,
    inv_mul_cancel₀ hl, one_smul, one_smul, ← Ring.lie_def, lie_primitive V hper]

theorem star_generator (hN : IsSelfAdjoint N) (hV : IsSelfAdjoint V) :
    star (generator N V lam) = -generator N V lam := by
  rw [generator, star_smul, star_primitive V hN, hV.star_eq, smul_neg, star_trivial]

theorem star_lie_of_skew {S X : A} (hS : star S = -S) (hX : IsSelfAdjoint X) :
    IsSelfAdjoint ⁅S, X⁆ := by
  rw [IsSelfAdjoint, Ring.lie_def, star_sub, star_mul, star_mul, hS, hX.star_eq]
  noncomm_ring

theorem isSelfAdjoint_average {X : A} (hN : IsSelfAdjoint N) (hX : IsSelfAdjoint X) :
    IsSelfAdjoint (average N X) := by
  rw [IsSelfAdjoint, star_average X hN, hX.star_eq]

theorem isSelfAdjoint_pairTerm (hN : IsSelfAdjoint N) (hV : IsSelfAdjoint V) :
    IsSelfAdjoint (pairTerm N V V lam) :=
  (IsSelfAdjoint.all _).smul
    (star_lie_of_skew (star_generator hN hV) (hV.add (isSelfAdjoint_average hN hV)))

/-- `T₂` is self-adjoint. -/
theorem isSelfAdjoint_secondOrder (hN : IsSelfAdjoint N) (hV : IsSelfAdjoint V) :
    IsSelfAdjoint (secondOrder N V lam) :=
  isSelfAdjoint_average hN (isSelfAdjoint_pairTerm hN hV)

/-- **`T₂` commutes with `N`.** -/
theorem commute_secondOrder (hper : exp ((2 * π) • (Complex.I • N)) = 1) :
    Commute N (secondOrder N V lam) :=
  commute_average_self _ hper

private theorem exp_mem_unitary_of_skew {S : A} (hS : star S = -S) (u : ℝ) :
    exp (u • S) ∈ unitary A := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hstar : star (exp (u • S)) = exp ((-u) • S) := by
    rw [star_exp, star_smul, hS, star_trivial, smul_neg, neg_smul]
  rw [Unitary.mem_iff, hstar]
  exact ⟨exp_neg_smul_mul_exp_smul _ _, exp_smul_mul_exp_neg_smul _ _⟩

private theorem norm_exp_le_of_skew {S : A} (hS : star S = -S) (u : ℝ) :
    ‖exp (u • S)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with _ | _
  · rw [Subsingleton.elim (exp (u • S)) 0, norm_zero]
    exact zero_le_one
  · exact (CStarRing.norm_of_mem_unitary (exp_mem_unitary_of_skew hS u)).le

theorem star_secondGenerator (hN : IsSelfAdjoint N) (hV : IsSelfAdjoint V) :
    star (secondGenerator N V lam) = -secondGenerator N V lam :=
  star_generator hN (isSelfAdjoint_pairTerm hN hV)

/-- **`U` is unitary.** -/
theorem rotation_mem_unitary (hN : IsSelfAdjoint N) (hV : IsSelfAdjoint V) :
    rotation N V lam ∈ unitary A := by
  have h1 := exp_mem_unitary_of_skew (star_generator (lam := lam) hN hV) 1
  have h2 := exp_mem_unitary_of_skew (star_secondGenerator (lam := lam) hN hV) 1
  rw [one_smul] at h1 h2
  exact mul_mem h2 h1

private theorem star_exp_of_skew {S : A} (hS : star S = -S) : star (exp S) = exp (-S) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [star_exp, hS]

/-- **The remainder of the two rotations** as nested commutators: with `S`, `S₂` the generators,
`D = 𝒟(V)`, `B = ½ [S, V + D]` and `T₂ = 𝒟(B)`,
`‖U (λ N + V) U* - (λ N + D + T₂)‖ ≤ ⅙ ‖[S, [S, D - V]]‖ + ½ ‖[S, [S, V]]‖ + ½ ‖[S₂, T₂ - B]‖
+ ‖[S₂, D]‖ + ‖[S₂, B]‖`. -/
theorem norm_rotation_sub_le_nested (hN : IsSelfAdjoint N) (hV : IsSelfAdjoint V)
    (hper : exp ((2 * π) • (Complex.I • N)) = 1) (hl : lam ≠ 0) :
    ‖rotation N V lam * (lam • N + V) * star (rotation N V lam) -
        (lam • N + average N V + secondOrder N V lam)‖ ≤
      1 / 6 * ‖⁅generator N V lam, ⁅generator N V lam, average N V - V⁆⁆‖ +
        1 / 2 * ‖⁅generator N V lam, ⁅generator N V lam, V⁆⁆‖ +
        1 / 2 * ‖⁅secondGenerator N V lam, secondOrder N V lam - pairTerm N V V lam⁆‖ +
        ‖⁅secondGenerator N V lam, average N V⁆‖ +
        ‖⁅secondGenerator N V lam, pairTerm N V V lam⁆‖ := by
  have hS := star_generator (lam := lam) hN hV
  have hS₂ := star_secondGenerator (lam := lam) hN hV
  have hlie : ⁅secondGenerator N V lam, lam • N⁆ = secondOrder N V lam - pairTerm N V V lam :=
    lie_generator hper hl
  have hlie₁ := lie_generator (V := V) hper hl
  have hU₂ := exp_mem_unitary_of_skew hS₂ 1
  rw [one_smul] at hU₂
  have hB : pairTerm N V V lam = (1 / 2 : ℝ) • ⁅generator N V lam, V + average N V⁆ := rfl
  rw [rotation, star_mul, star_exp_of_skew hS, star_exp_of_skew hS₂]
  set S := generator N V lam
  set S₂ := secondGenerator N V lam
  set D := average N V
  set B := pairTerm N V V lam
  set T := secondOrder N V lam
  have e1 := norm_exp_conj_sub_three_le (norm_exp_le_of_skew hS) (lam • N)
  have e2 := norm_exp_conj_sub_two_le (norm_exp_le_of_skew hS) V
  have e3 := norm_exp_conj_sub_two_le (norm_exp_le_of_skew hS₂) (lam • N)
  have e4 := norm_exp_conj_sub_one_le (norm_exp_le_of_skew hS₂) D
  have e5 := norm_exp_conj_sub_one_le (norm_exp_le_of_skew hS₂) B
  rw [hlie₁] at e1
  rw [hlie] at e3
  set R1 := exp S * (lam • N) * exp (-S) - (lam • N + (D - V) + (1 / 2 : ℝ) • ⁅S, D - V⁆)
    with hR1
  set R2 := exp S * V * exp (-S) - (V + ⁅S, V⁆) with hR2
  set R3 := exp S₂ * (lam • N) * exp (-S₂) - (lam • N + (T - B)) with hR3
  set R4 := exp S₂ * D * exp (-S₂) - D with hR4
  set R5 := exp S₂ * B * exp (-S₂) - B with hR5
  have h1 : exp S * (lam • N + V) * exp (-S) = lam • N + D + B + (R1 + R2) := by
    have hlin : (1 / 2 : ℝ) • ⁅S, D - V⁆ + ⁅S, V⁆ = B := by
      have ha : ⁅S, D - V⁆ = ⁅S, D⁆ - ⁅S, V⁆ := by simp only [Ring.lie_def]; noncomm_ring
      have hb : ⁅S, V + D⁆ = ⁅S, V⁆ + ⁅S, D⁆ := by simp only [Ring.lie_def]; noncomm_ring
      rw [hB, ha, hb]
      module
    rw [← hlin, hR1, hR2]
    noncomm_ring
  have h2 : exp S₂ * exp S * (lam • N + V) * (exp (-S) * exp (-S₂)) - (lam • N + D + T) =
      exp S₂ * (R1 + R2) * exp (-S₂) + (R3 + R4 + R5) := by
    calc _ = exp S₂ * (exp S * (lam • N + V) * exp (-S)) * exp (-S₂) - (lam • N + D + T) := by
          noncomm_ring
      _ = _ := by
          rw [h1, hR3, hR4, hR5]
          noncomm_ring
  have h3 : ‖exp S₂ * (R1 + R2) * exp (-S₂)‖ ≤ ‖R1‖ + ‖R2‖ := by
    rw [← star_exp_of_skew hS₂, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hU₂),
      CStarRing.norm_mem_unitary_mul _ hU₂]
    exact norm_add_le _ _
  rw [h2]
  have h4 := norm_add_le (exp S₂ * (R1 + R2) * exp (-S₂)) (R3 + R4 + R5)
  have h5 := norm_add₃_le (a := R3) (b := R4) (c := R5)
  linarith

end Rotation

/-! ### Local terms -/

section Local

variable {A : Type*} [CStarAlgebra A] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The local structure of `λ Σ_n h_n + Σ_k V_k`.** The `h_n` commute, are self-adjoint, and
their sum has integer eigenvalues, `exp (2π i Σ_n h_n) = 1`; `V_k` commutes with `h_n` for
`n ∉ Y_k`; the terms `k` and `l` have commuting `V_k`, `V_l` and disjoint `Y_k`, `Y_l` unless `l`
is one of the at most `z` neighbours `nb k` of `k` (`k` itself included when needed); the sum of
the `V_k` is self-adjoint (the single terms need not be), and `‖V_k‖ ≤ J`. -/
structure LocalTerms (h : ι → A) (V : κ → A) (Y : κ → Finset ι) (nb : κ → Finset κ) (z : ℕ)
    (J : ℝ) : Prop where
  /-- The terms of `N` are self-adjoint. -/
  isSelfAdjoint_h : ∀ n, IsSelfAdjoint (h n)
  /-- The terms of `N` commute. -/
  commute_h : ∀ m n, Commute (h m) (h n)
  /-- `N = Σ_n h_n` has integer eigenvalues. -/
  periodic : exp ((2 * π) • (Complex.I • ∑ n, h n)) = 1
  /-- `V` is self-adjoint. -/
  isSelfAdjoint_V : IsSelfAdjoint (∑ k, V k)
  /-- `V_k` changes only the terms `h_n` with `n ∈ Y_k`. -/
  commute_V_h : ∀ k, ∀ n ∉ Y k, Commute (V k) (h n)
  /-- Terms that are not neighbours commute. -/
  commute_V : ∀ k, ∀ l ∉ nb k, Commute (V k) (V l)
  /-- Terms that are not neighbours change different `h_n`. -/
  disjoint : ∀ k, ∀ l ∉ nb k, Disjoint (Y k) (Y l)
  /-- Neighbourhood is symmetric. -/
  symm : ∀ k l, l ∈ nb k → k ∈ nb l
  /-- A term has at most `z` neighbours. -/
  card_le : ∀ k, (nb k).card ≤ z
  /-- The strength of a term. -/
  norm_le : ∀ k, ‖V k‖ ≤ J

/-- **`X` belongs to the double commutant of the terms in `F`**: everything that commutes with
`V_k` and with `h_n`, `n ∈ Y_k`, for `k ∈ F`, commutes with `X`. -/
def IsLocal (h : ι → A) (V : κ → A) (Y : κ → Finset ι) (F : Finset κ) (X : A) : Prop :=
  ∀ Z : A, (∀ k ∈ F, Commute Z (V k)) → (∀ k ∈ F, ∀ n ∈ Y k, Commute Z (h n)) → Commute Z X

namespace IsLocal

variable {h : ι → A} {V : κ → A} {Y : κ → Finset ι} {F F' : Finset κ} {X X' : A}

omit [Fintype ι] [Fintype κ] in
theorem term {k : κ} : IsLocal h V Y {k} (V k) := fun _ hZ _ ↦ hZ k (Finset.mem_singleton_self k)

omit [Fintype ι] [Fintype κ] in
theorem mono (hX : IsLocal h V Y F X) (hF : F ⊆ F') : IsLocal h V Y F' X :=
  fun Z hZ hZ' ↦ hX Z (fun k hk ↦ hZ k (hF hk)) fun k hk ↦ hZ' k (hF hk)

omit [Fintype ι] [Fintype κ] in
theorem add (hX : IsLocal h V Y F X) (hX' : IsLocal h V Y F X') : IsLocal h V Y F (X + X') :=
  fun Z hZ hZ' ↦ (hX Z hZ hZ').add_right (hX' Z hZ hZ')

omit [Fintype ι] [Fintype κ] in
theorem sub (hX : IsLocal h V Y F X) (hX' : IsLocal h V Y F X') : IsLocal h V Y F (X - X') :=
  fun Z hZ hZ' ↦ (hX Z hZ hZ').sub_right (hX' Z hZ hZ')

omit [Fintype ι] [Fintype κ] in
theorem smul (hX : IsLocal h V Y F X) (c : ℝ) : IsLocal h V Y F (c • X) :=
  fun Z hZ hZ' ↦ (hX Z hZ hZ').smul_right c

omit [Fintype ι] [Fintype κ] in
theorem lie (hX : IsLocal h V Y F X) (hX' : IsLocal h V Y F X') : IsLocal h V Y F ⁅X, X'⁆ :=
  fun Z hZ hZ' ↦ ((hX Z hZ hZ').mul_right (hX' Z hZ hZ')).sub_right
    ((hX' Z hZ hZ').mul_right (hX Z hZ hZ'))

omit [Fintype κ] in
private theorem split (hc : ∀ m n, Commute (h m) (h n))
    (hV : ∀ k, ∀ n ∉ Y k, Commute (V k) (h n)) (hX : IsLocal h V Y F X) :
    ∃ M M' : A, ∑ n, h n = M + M' ∧ Commute M M' ∧ Commute X M' ∧
      ∀ Z : A, (∀ k ∈ F, ∀ n ∈ Y k, Commute Z (h n)) → Commute Z M := by
  classical
  refine ⟨∑ n ∈ F.biUnion Y, h n, ∑ n ∈ (F.biUnion Y)ᶜ, h n,
    (Finset.sum_add_sum_compl _ _).symm,
    Commute.sum_left _ _ _ fun m _ ↦ Commute.sum_right _ _ _ fun n _ ↦ hc m n,
    Commute.sum_right _ _ _ fun n hn ↦ (hX (h n) (fun k hk ↦ ?_) fun k _ m _ ↦ hc n m).symm,
    fun Z hZ ↦ Commute.sum_right _ _ _ fun n hn ↦ ?_⟩
  · refine (hV k n fun hkn ↦ ?_).symm
    exact Finset.mem_compl.mp hn (Finset.mem_biUnion.mpr ⟨k, hk, hkn⟩)
  · obtain ⟨k, hk, hkn⟩ := Finset.mem_biUnion.mp hn
    exact hZ k hk n hkn

omit [Fintype κ] in
/-- **`𝒟` is local.** -/
theorem average (hc : ∀ m n, Commute (h m) (h n)) (hV : ∀ k, ∀ n ∉ Y k, Commute (V k) (h n))
    (hX : IsLocal h V Y F X) : IsLocal h V Y F (average (∑ n, h n) X) := by
  obtain ⟨M, M', hM, hMM', hXM', hZM⟩ := split hc hV hX
  intro Z hZ hZ'
  rw [hM]
  exact commute_average hMM' hXM' (hX Z hZ hZ') (hZM Z hZ')

omit [Fintype κ] in
/-- **`𝒮` is local.** -/
theorem generator (hc : ∀ m n, Commute (h m) (h n)) (hV : ∀ k, ∀ n ∉ Y k, Commute (V k) (h n))
    (hX : IsLocal h V Y F X) (lam : ℝ) : IsLocal h V Y F (generator (∑ n, h n) X lam) := by
  obtain ⟨M, M', hM, hMM', hXM', hZM⟩ := split hc hV hX
  intro Z hZ hZ'
  rw [SchriefferWolff.generator, hM]
  exact (commute_primitive hMM' hXM' (hX Z hZ hZ') (hZM Z hZ')).smul_right _

end IsLocal

/-- Two sets of terms are adjacent when they contain neighbours. -/
def Adjacent (nb : κ → Finset κ) (F F' : Finset κ) : Prop :=
  ∃ k ∈ F, ∃ l ∈ F', l ∈ nb k

instance [DecidableEq κ] (nb : κ → Finset κ) (F F' : Finset κ) : Decidable (Adjacent nb F F') :=
  inferInstanceAs (Decidable (∃ k ∈ F, ∃ l ∈ F', l ∈ nb k))

/-- The pairs of neighbours. -/
def pairs [DecidableEq κ] (nb : κ → Finset κ) : Finset (κ × κ) :=
  Finset.univ.filter fun p ↦ p.2 ∈ nb p.1

theorem generator_sum (N : A) (V : κ → A) (lam : ℝ) :
    generator N (∑ k, V k) lam = ∑ k, generator N (V k) lam := by
  simp only [generator, map_sum, Finset.smul_sum]

theorem norm_generator_le {N X : A} (hN : IsSelfAdjoint N) {lam : ℝ} (hl : 0 < lam) {x : ℝ}
    (hx : ‖X‖ ≤ x) : ‖generator N X lam‖ ≤ π / (2 * lam) * x := by
  rw [generator, norm_smul, norm_inv, Real.norm_of_nonneg hl.le]
  have h := (norm_primitive_le X hN).trans (mul_le_mul_of_nonneg_left hx (by positivity))
  calc lam⁻¹ * ‖primitive N X‖ ≤ lam⁻¹ * (π / 2 * x) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hl.le)
    _ = π / (2 * lam) * x := by
        field_simp

theorem norm_lie_le_two_mul {x y : A} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖⁅x, y⁆‖ ≤ 2 * a * b := by
  rw [Ring.lie_def]
  refine (norm_mul_sub_mul_le x y).trans ?_
  have := mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg x).trans hx)
  linarith

namespace LocalTerms

variable {h : ι → A} {V : κ → A} {Y : κ → Finset ι} {nb : κ → Finset κ} {z : ℕ} {J : ℝ}
  (L : LocalTerms h V Y nb z J)
include L

theorem isSelfAdjoint_N : IsSelfAdjoint (∑ n, h n) :=
  isSelfAdjoint_sum _ fun n _ ↦ L.isSelfAdjoint_h n

/-- **Operators local on sets of terms without neighbours commute.** -/
theorem commute {F F' : Finset κ} {X X' : A} (hX : IsLocal h V Y F X)
    (hX' : IsLocal h V Y F' X') (hF : ¬Adjacent nb F F') : Commute X X' := by
  have hsep : ∀ k ∈ F, ∀ l ∈ F', l ∉ nb k := fun k hk l hl hkl ↦ hF ⟨k, hk, l, hl, hkl⟩
  refine hX' X (fun l hl ↦ (hX (V l) (fun k hk ↦ (L.commute_V k l (hsep k hk l hl)).symm)
    fun k hk n hn ↦ ?_).symm) fun l hl n hn ↦
      (hX (h n) (fun k hk ↦ ?_) fun k _ m _ ↦ L.commute_h n m).symm
  · exact L.commute_V_h l n
      (Finset.disjoint_left.mp (L.disjoint k l (hsep k hk l hl)) hn)
  · exact (L.commute_V_h k n
      (Finset.disjoint_right.mp (L.disjoint k l (hsep k hk l hl)) hn)).symm

theorem isLocal_average {F : Finset κ} {X : A} (hX : IsLocal h V Y F X) :
    IsLocal h V Y F (average (∑ n, h n) X) :=
  hX.average L.commute_h L.commute_V_h

theorem isLocal_generator {F : Finset κ} {X : A} (hX : IsLocal h V Y F X) (lam : ℝ) :
    IsLocal h V Y F (generator (∑ n, h n) X lam) :=
  hX.generator L.commute_h L.commute_V_h lam

variable [DecidableEq κ]

/-- The terms `B_{kl} = ½ [S_k, V_l + 𝒟(V_l)]` are local. -/
theorem isLocal_pairTerm (p : κ × κ) (lam : ℝ) :
    IsLocal h V Y {p.1, p.2} (pairTerm (∑ n, h n) (V p.1) (V p.2) lam) := by
  have h1 : IsLocal h V Y {p.1, p.2} (V p.1) := IsLocal.term.mono (by simp)
  have h2 : IsLocal h V Y {p.1, p.2} (V p.2) := IsLocal.term.mono (by simp)
  exact ((L.isLocal_generator h1 lam).lie (h2.add (L.isLocal_average h2))).smul _

/-- **The commutator of two sums of local terms**: a term of the first sum fails to commute with
at most `m` terms of the second. -/
theorem norm_lie_sum_le {α β : Type*} (s : Finset α) (t : Finset β) {a : α → A} {b : β → A}
    {F : α → Finset κ} {F' : β → Finset κ} (ha : ∀ i ∈ s, IsLocal h V Y (F i) (a i))
    (hb : ∀ j ∈ t, IsLocal h V Y (F' j) (b j)) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hax : ∀ i ∈ s, ‖a i‖ ≤ x) (hby : ∀ j ∈ t, ‖b j‖ ≤ y) {m : ℕ}
    (hm : ∀ i ∈ s, (t.filter fun j ↦ Adjacent nb (F i) (F' j)).card ≤ m) :
    ‖⁅∑ i ∈ s, a i, ∑ j ∈ t, b j⁆‖ ≤ s.card * m * (2 * x * y) := by
  rw [Ring.lie_def]
  refine (norm_sum_mul_sum_sub_le s t a b (fun i j ↦ Adjacent nb (F i) (F' j))
    fun i hi j hj hij ↦ L.commute (ha i hi) (hb j hj) hij).trans ?_
  calc ∑ i ∈ s, ∑ j ∈ t with Adjacent nb (F i) (F' j), 2 * ‖a i‖ * ‖b j‖
      ≤ ∑ i ∈ s, (m : ℝ) * (2 * x * y) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        calc _ ≤ ∑ j ∈ t with Adjacent nb (F i) (F' j), 2 * x * y := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have h1 := hax i hi
              have h2 := hby j (Finset.mem_filter.mp hj).1
              gcongr
          _ ≤ _ := by
              rw [Finset.sum_const, nsmul_eq_mul]
              gcongr
              exact hm i hi
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

theorem card_pairs_le : (pairs nb).card ≤ Fintype.card κ * z := by
  have h1 : (pairs nb).card = ∑ k, (nb k).card := by
    rw [pairs, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ∑ l, (if l ∈ nb k then 1 else 0) = _
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.card_eq_sum_ones]
  rw [h1]
  refine (Finset.sum_le_sum fun k _ ↦ L.card_le k).trans_eq ?_
  simp

theorem card_adjacent_single_le (p : κ × κ) :
    (Finset.univ.filter fun j : κ ↦ Adjacent nb {p.1, p.2} {j}).card ≤ 2 * z := by
  have hsub : (Finset.univ.filter fun j : κ ↦ Adjacent nb {p.1, p.2} {j}) ⊆
      nb p.1 ∪ nb p.2 := fun j hj ↦ by
    obtain ⟨k, hk, l, hl, hkl⟩ := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_singleton] at hl
    subst hl
    rw [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_union]
    rcases hk with rfl | rfl
    exacts [Or.inl hkl, Or.inr hkl]
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := L.card_le p.1
  have h3 := L.card_le p.2
  omega

theorem card_adjacent_pairs_le (p : κ × κ) :
    ((pairs nb).filter fun q ↦ Adjacent nb {p.1, p.2} {q.1, q.2}).card ≤ 4 * z ^ 2 := by
  have hM : (nb p.1 ∪ nb p.2).card ≤ 2 * z := by
    have h1 := Finset.card_union_le (nb p.1) (nb p.2)
    have h2 := L.card_le p.1
    have h3 := L.card_le p.2
    omega
  set M := nb p.1 ∪ nb p.2
  have hsub : ((pairs nb).filter fun q ↦ Adjacent nb {p.1, p.2} {q.1, q.2}) ⊆
      (M.biUnion fun k ↦ (nb k).image fun l ↦ (k, l)) ∪
        M.biUnion fun l ↦ (nb l).image fun k ↦ (k, l) := fun q hq ↦ by
    obtain ⟨hq1, k, hk, l, hl, hkl⟩ := Finset.mem_filter.mp hq
    have hq2 : q.2 ∈ nb q.1 := (Finset.mem_filter.mp hq1).2
    have hlM : l ∈ M := by
      rw [Finset.mem_insert, Finset.mem_singleton] at hk
      rw [Finset.mem_union]
      rcases hk with rfl | rfl
      exacts [Or.inl hkl, Or.inr hkl]
    rw [Finset.mem_insert, Finset.mem_singleton] at hl
    rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
    rcases hl with rfl | rfl
    · exact Or.inl ⟨q.1, hlM, Finset.mem_image.mpr ⟨q.2, hq2, rfl⟩⟩
    · exact Or.inr ⟨q.2, hlM, Finset.mem_image.mpr ⟨q.1, L.symm _ _ hq2, rfl⟩⟩
  have hb : ∀ f : κ → κ → κ × κ, (M.biUnion fun k ↦ (nb k).image (f k)).card ≤ 2 * z * z :=
    fun f ↦ (Finset.card_biUnion_le_card_mul _ _ z fun k _ ↦
      Finset.card_image_le.trans (L.card_le k)).trans (Nat.mul_le_mul_right z hM)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    ((add_le_add (hb fun k l ↦ (k, l)) (hb fun l k ↦ (k, l))).trans_eq ?_))
  ring

/-- **A commutator of two sums of one-term operators is a sum over the pairs of neighbours.** -/
theorem lie_sum_eq_sum_pairs {a b : κ → A} (ha : ∀ k, IsLocal h V Y {k} (a k))
    (hb : ∀ k, IsLocal h V Y {k} (b k)) :
    ⁅∑ k, a k, ∑ k, b k⁆ = ∑ p ∈ pairs nb, ⁅a p.1, b p.2⁆ := by
  have e : ⁅∑ k, a k, ∑ k, b k⁆ = ∑ p : κ × κ, ⁅a p.1, b p.2⁆ := by
    simp only [Ring.lie_def]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun i j ↦ b i * a j),
      ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_sub_distrib]
  rw [e, pairs]
  refine (Finset.sum_filter_of_ne fun p _ hp ↦ ?_).symm
  by_contra hpn
  refine hp (L.commute (ha p.1) (hb p.2) ?_).lie_eq
  rintro ⟨k, hk, l, hl, hkl⟩
  rw [Finset.mem_singleton] at hk hl
  exact hpn (hk ▸ hl ▸ hkl)

/-- **The second-order terms are a sum over the pairs of neighbours.** -/
theorem pairTerm_eq_sum (lam : ℝ) :
    pairTerm (∑ n, h n) (∑ k, V k) (∑ k, V k) lam =
      ∑ p ∈ pairs nb, pairTerm (∑ n, h n) (V p.1) (V p.2) lam := by
  simp only [pairTerm, generator_sum, map_sum, ← Finset.sum_add_distrib]
  rw [L.lie_sum_eq_sum_pairs (fun k ↦ L.isLocal_generator IsLocal.term lam)
    (fun k ↦ IsLocal.term.add (L.isLocal_average IsLocal.term)), Finset.smul_sum]

/-- `T₂` is the sum of the local terms `𝒟(B_{kl})` over the pairs of neighbours. -/
theorem secondOrder_eq_sum (lam : ℝ) :
    secondOrder (∑ n, h n) (∑ k, V k) lam =
      ∑ p ∈ pairs nb, average (∑ n, h n) (pairTerm (∑ n, h n) (V p.1) (V p.2) lam) := by
  rw [secondOrder, L.pairTerm_eq_sum, map_sum]

omit [DecidableEq κ] in
/-- `‖B_{kl}‖ ≤ 2 s J` with `s = π J / (2 λ)`. -/
theorem norm_pairTerm_le {lam : ℝ} (hl : 0 < lam) (p : κ × κ) :
    ‖pairTerm (∑ n, h n) (V p.1) (V p.2) lam‖ ≤ 2 * (π / (2 * lam) * J) * J := by
  have hN := L.isSelfAdjoint_N
  have h1 := norm_generator_le hN hl (L.norm_le p.1)
  have h2 : ‖V p.2 + average (∑ n, h n) (V p.2)‖ ≤ 2 * J := by
    have := norm_add_le (V p.2) (average (∑ n, h n) (V p.2))
    have := norm_average_le (V p.2) hN
    linarith [L.norm_le p.2]
  rw [pairTerm, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have h3 := norm_lie_le_two_mul h1 h2
  linarith

omit [DecidableEq κ] in
theorem nonneg (k : κ) : 0 ≤ J := (norm_nonneg _).trans (L.norm_le k)

omit [DecidableEq κ] in
/-- `‖T₂‖ ≤ 2 |κ| z s J` with `s = π J / (2 λ)`. -/
theorem norm_secondOrder_le {lam : ℝ} (hl : 0 < lam) :
    ‖secondOrder (∑ n, h n) (∑ k, V k) lam‖ ≤
      Fintype.card κ * z * (2 * (π / (2 * lam) * J) * J) := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · rw [L.secondOrder_eq_sum]
    simp [pairs]
  have hJ := L.nonneg k₀
  rw [L.secondOrder_eq_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ ↦
    (norm_average_le _ L.isSelfAdjoint_N).trans (L.norm_pairTerm_le hl p)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  gcongr
  exact_mod_cast L.card_pairs_le

omit [DecidableEq κ] in
/-- **The effective Hamiltonian with an extensive error.** For `λ > 0` and `s = π J / (2 λ)`, the
unitary `U = e^{S₂} e^S` satisfies
`‖U (λ N + V) U* - (λ N + 𝒟(V) + T₂)‖ ≤ |κ| z² s² J (44/3 + 64 z s)`, where `|κ|` is the number of
terms of `V`. Source: arXiv:1503.02312, lines 1749–1760. -/
theorem norm_rotation_sub_le {lam : ℝ} (hl : 0 < lam) :
    ‖rotation (∑ n, h n) (∑ k, V k) lam * (lam • ∑ n, h n + ∑ k, V k) *
          star (rotation (∑ n, h n) (∑ k, V k) lam) -
        (lam • ∑ n, h n + average (∑ n, h n) (∑ k, V k) +
          secondOrder (∑ n, h n) (∑ k, V k) lam)‖ ≤
      Fintype.card κ * z ^ 2 * (π / (2 * lam) * J) ^ 2 * J *
        (44 / 3 + 64 * (z * (π / (2 * lam) * J))) := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · have hz := norm_rotation_sub_le_nested L.isSelfAdjoint_N L.isSelfAdjoint_V L.periodic hl.ne'
    refine hz.trans ?_
    simp [generator, secondGenerator, secondOrder, pairTerm, Ring.lie_def]
  have hJ := L.nonneg k₀
  refine (norm_rotation_sub_le_nested L.isSelfAdjoint_N L.isSelfAdjoint_V L.periodic
    hl.ne').trans ?_
  have hN := L.isSelfAdjoint_N
  set N := ∑ n, h n
  set s := π / (2 * lam) * J with hs
  have hs0 : 0 ≤ s := by positivity
  set S : κ → A := fun k ↦ generator N (V k) lam with hS
  set b : κ × κ → A := fun p ↦ pairTerm N (V p.1) (V p.2) lam with hb
  have hSl : ∀ k, IsLocal h V Y {k} (S k) := fun k ↦ L.isLocal_generator IsLocal.term lam
  have hSn : ∀ k, ‖S k‖ ≤ s := fun k ↦ norm_generator_le hN hl (L.norm_le k)
  have hDl : ∀ k, IsLocal h V Y {k} (average N (V k)) := fun k ↦ L.isLocal_average IsLocal.term
  have hDn : ∀ k, ‖average N (V k)‖ ≤ J := fun k ↦
    (norm_average_le _ hN).trans (L.norm_le k)
  have hbl : ∀ p : κ × κ, IsLocal h V Y {p.1, p.2} (b p) := fun p ↦ L.isLocal_pairTerm p lam
  have hbn : ∀ p : κ × κ, ‖b p‖ ≤ 2 * s * J := fun p ↦ L.norm_pairTerm_le hl p
  have hcard : ((pairs nb).card : ℝ) ≤ Fintype.card κ * z := by exact_mod_cast L.card_pairs_le
  -- the double commutators with the first generator
  have hdouble : ∀ (X : κ → A) (x : ℝ), 0 ≤ x → (∀ k, IsLocal h V Y {k} (X k)) →
      (∀ k, ‖X k‖ ≤ x) →
      ‖⁅∑ k, S k, ⁅∑ k, S k, ∑ k, X k⁆⁆‖ ≤ Fintype.card κ * z * (2 * z) * (4 * s ^ 2 * x) := by
    intro X x hx hXl hXn
    rw [L.lie_sum_eq_sum_pairs hSl hXl]
    have hskew : ∀ a c : A, ‖⁅a, c⁆‖ = ‖⁅c, a⁆‖ := fun a c ↦ by
      rw [Ring.lie_def, Ring.lie_def, norm_sub_rev]
    rw [hskew]
    have h1 := L.norm_lie_sum_le (pairs nb) Finset.univ (a := fun p ↦ ⁅S p.1, X p.2⁆) (b := S)
      (F := fun p ↦ {p.1, p.2}) (F' := fun k ↦ {k})
      (fun p _ ↦ ((hSl p.1).mono (by simp)).lie ((hXl p.2).mono (by simp)))
      (fun k _ ↦ hSl k) (x := 2 * s * x) (by positivity) hs0
      (fun p _ ↦ norm_lie_le_two_mul (hSn p.1) (hXn p.2)) (fun k _ ↦ hSn k)
      (fun p _ ↦ L.card_adjacent_single_le p)
    refine h1.trans ?_
    push_cast
    calc (pairs nb).card * (2 * (z : ℝ)) * (2 * (2 * s * x) * s)
        ≤ Fintype.card κ * z * (2 * z) * (2 * (2 * s * x) * s) := by gcongr
      _ = _ := by ring
  have hgen : generator N (∑ k, V k) lam = ∑ k, S k := generator_sum N V lam
  have hD : average N (∑ k, V k) = ∑ k, average N (V k) := map_sum _ _ _
  have hB : pairTerm N (∑ k, V k) (∑ k, V k) lam = ∑ p ∈ pairs nb, b p := L.pairTerm_eq_sum lam
  have hT : secondOrder N (∑ k, V k) lam = ∑ p ∈ pairs nb, average N (b p) :=
    L.secondOrder_eq_sum lam
  have hS₂ : secondGenerator N (∑ k, V k) lam = ∑ p ∈ pairs nb, generator N (b p) lam := by
    rw [secondGenerator, hB, map_sum, Finset.smul_sum]
    rfl
  have hS₂l : ∀ p : κ × κ, IsLocal h V Y {p.1, p.2} (generator N (b p) lam) := fun p ↦
    L.isLocal_generator (hbl p) lam
  have hS₂n : ∀ p : κ × κ, ‖generator N (b p) lam‖ ≤ 2 * s ^ 2 := fun p ↦
    (norm_generator_le hN hl (hbn p)).trans_eq (by rw [hs]; ring)
  -- the five terms of the remainder
  have t1 : ‖⁅generator N (∑ k, V k) lam, ⁅generator N (∑ k, V k) lam,
      average N (∑ k, V k) - ∑ k, V k⁆⁆‖ ≤
        Fintype.card κ * z * (2 * z) * (4 * s ^ 2 * (2 * J)) := by
    rw [hgen, hD, ← Finset.sum_sub_distrib]
    exact hdouble _ (2 * J) (by positivity) (fun k ↦ (hDl k).sub IsLocal.term) fun k ↦
      (norm_sub_le _ _).trans (by linarith [hDn k, L.norm_le k])
  have t2 : ‖⁅generator N (∑ k, V k) lam, ⁅generator N (∑ k, V k) lam, ∑ k, V k⁆⁆‖ ≤
      Fintype.card κ * z * (2 * z) * (4 * s ^ 2 * J) := by
    rw [hgen]
    exact hdouble _ J hJ (fun k ↦ IsLocal.term) L.norm_le
  have t3 : ‖⁅secondGenerator N (∑ k, V k) lam, secondOrder N (∑ k, V k) lam -
      pairTerm N (∑ k, V k) (∑ k, V k) lam⁆‖ ≤
        Fintype.card κ * z * (4 * z ^ 2) * (2 * (2 * s ^ 2) * (4 * s * J)) := by
    rw [hS₂, hT, hB, ← Finset.sum_sub_distrib]
    have h1 := L.norm_lie_sum_le (pairs nb) (pairs nb) (a := fun p ↦ generator N (b p) lam)
      (b := fun p ↦ average N (b p) - b p) (F := fun p ↦ {p.1, p.2}) (F' := fun p ↦ {p.1, p.2})
      (fun p _ ↦ hS₂l p) (fun p _ ↦ (L.isLocal_average (hbl p)).sub (hbl p))
      (x := 2 * s ^ 2) (y := 4 * s * J) (by positivity) (by positivity) (fun p _ ↦ hS₂n p)
      (fun p _ ↦ (norm_sub_le _ _).trans
        (by linarith [hbn p, norm_average_le (b p) hN])) (fun p _ ↦ L.card_adjacent_pairs_le p)
    refine h1.trans ?_
    push_cast
    gcongr
  have t4 : ‖⁅secondGenerator N (∑ k, V k) lam, average N (∑ k, V k)⁆‖ ≤
      Fintype.card κ * z * (2 * z) * (2 * (2 * s ^ 2) * J) := by
    rw [hS₂, hD]
    have h1 := L.norm_lie_sum_le (pairs nb) Finset.univ (a := fun p ↦ generator N (b p) lam)
      (b := fun k ↦ average N (V k)) (F := fun p ↦ {p.1, p.2}) (F' := fun k ↦ {k})
      (fun p _ ↦ hS₂l p) (fun k _ ↦ hDl k)
      (x := 2 * s ^ 2) (y := J) (by positivity) hJ (fun p _ ↦ hS₂n p)
      (fun k _ ↦ hDn k) (fun p _ ↦ L.card_adjacent_single_le p)
    refine h1.trans ?_
    push_cast
    gcongr
  have t5 : ‖⁅secondGenerator N (∑ k, V k) lam, pairTerm N (∑ k, V k) (∑ k, V k) lam⁆‖ ≤
      Fintype.card κ * z * (4 * z ^ 2) * (2 * (2 * s ^ 2) * (2 * s * J)) := by
    rw [hS₂, hB]
    have h1 := L.norm_lie_sum_le (pairs nb) (pairs nb) (a := fun p ↦ generator N (b p) lam)
      (b := b) (F := fun p ↦ {p.1, p.2}) (F' := fun p ↦ {p.1, p.2})
      (fun p _ ↦ hS₂l p) (fun p _ ↦ hbl p)
      (x := 2 * s ^ 2) (y := 2 * s * J) (by positivity) (by positivity) (fun p _ ↦ hS₂n p)
      (fun p _ ↦ hbn p) (fun p _ ↦ L.card_adjacent_pairs_le p)
    refine h1.trans ?_
    push_cast
    gcongr
  calc _ ≤ 1 / 6 * (Fintype.card κ * z * (2 * z) * (4 * s ^ 2 * (2 * J))) +
        1 / 2 * (Fintype.card κ * z * (2 * z) * (4 * s ^ 2 * J)) +
        1 / 2 * (Fintype.card κ * z * (4 * z ^ 2) * (2 * (2 * s ^ 2) * (4 * s * J))) +
        Fintype.card κ * z * (2 * z) * (2 * (2 * s ^ 2) * J) +
        Fintype.card κ * z * (4 * z ^ 2) * (2 * (2 * s ^ 2) * (2 * s * J)) := by
        gcongr
    _ = _ := by ring

omit [DecidableEq κ] in
/-- **The error is `300 |κ| z² J³ / λ²`** when `z J ≤ λ`: the error for each term of `V` depends
only on the strength `J` and the number `z` of neighbours, not on the size of the system. Source:
arXiv:1503.02312, lines 1749–1760. -/
theorem norm_rotation_sub_le_cube {lam : ℝ} (hl : 0 < lam) (hzJ : z * J ≤ lam) :
    ‖rotation (∑ n, h n) (∑ k, V k) lam * (lam • ∑ n, h n + ∑ k, V k) *
          star (rotation (∑ n, h n) (∑ k, V k) lam) -
        (lam • ∑ n, h n + average (∑ n, h n) (∑ k, V k) +
          secondOrder (∑ n, h n) (∑ k, V k) lam)‖ ≤
      300 * Fintype.card κ * z ^ 2 * J ^ 3 / lam ^ 2 := by
  refine (L.norm_rotation_sub_le hl).trans ?_
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · simp
  have hJ := L.nonneg k₀
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have h1 : z * (π / (2 * lam) * J) ≤ 1.575 := by
    have : z * (π / (2 * lam) * J) = π / 2 * (z * J / lam) := by field_simp
    rw [this]
    have h2 : z * J / lam ≤ 1 := (div_le_one hl).mpr hzJ
    have h3 : 0 ≤ z * J / lam := by positivity
    nlinarith
  have h2 : (π / (2 * lam) * J) ^ 2 = π ^ 2 / 4 * (J ^ 2 / lam ^ 2) := by field_simp; ring
  have h3 : π ^ 2 / 4 ≤ 2.481 := by nlinarith
  rw [h2]
  calc Fintype.card κ * (z : ℝ) ^ 2 * (π ^ 2 / 4 * (J ^ 2 / lam ^ 2)) * J *
        (44 / 3 + 64 * (z * (π / (2 * lam) * J)))
      ≤ Fintype.card κ * (z : ℝ) ^ 2 * (2.481 * (J ^ 2 / lam ^ 2)) * J *
        (44 / 3 + 64 * 1.575) := by gcongr
    _ = (Fintype.card κ * (z : ℝ) ^ 2 * (J ^ 3 / lam ^ 2)) * (2.481 * (44 / 3 + 64 * 1.575)) := by
        ring
    _ ≤ (Fintype.card κ * (z : ℝ) ^ 2 * (J ^ 3 / lam ^ 2)) * 300 := by
        gcongr
        norm_num
    _ = _ := by ring

end LocalTerms

end Local

end SchriefferWolff

end LGT
