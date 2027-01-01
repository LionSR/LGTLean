/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.StrongCouplingQCD.HadronTrace

/-!
# Negative weights in two-flavor strong coupling lattice QCD

P. Pattanaik and W. Unger write lattice QCD with two flavors of staggered quarks, in the strong
coupling and continuous time limit, as a sum over configurations of pion exchanges between static
sites. arXiv:2212.11328, abstract (TeX lines 44–46): "We have extended this formalism to two
flavors, and after a resummation, there is no sign problem both for non-zero baryon and isospin
chemical potential." arXiv:2112.11875, TeX line 526: "Some matrix elements are negative, but in the
combination of a closed charged meson loop the total weight remains positive."

This file shows that there are configurations with negative weight for the gauge group `SU(3)` in
the chiral limit. The model of a site and its operators is that of
`LGTLean/Models/StrongCouplingQCD/HadronStates.lean`.

* `weight_exchanges`: two neighboring sites, one with baryon number one and one with baryon number
zero,   and four pion exchanges have the weight `-160/9` after the sum over all hadron states.
* `exists_path_neg`: so in every basis of the hadron states of the two sites there is a sequence of
  intermediate states with a negative product of matrix elements. No choice of basis and no
  resummation of hadron states makes all weights nonnegative.
* `summedWeight_neg`: the weight of these exchanges stays negative after the sum over the baryon
  numbers of both sites, for every baryon chemical potential with `10/9 ≤ exp(μ_B/T) ≤ 39`.

Without baryons all weights are nonnegative, and with baryons their sign is known; see
`LGTLean/Models/StrongCouplingQCD/SignRule.lean`.
-/

open Finset

namespace LGT.StrongCoupling

/-! ### Configurations and weights -/

section Weight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The exchange of a pion between two sites: the operator `E_{ab}` at `source` and `E_{ba}` at
`target`. -/
structure Exchange (V : Type*) where
  /-- The first site. -/
  source : V
  /-- The second site. -/
  target : V
  /-- The new flavor label at the first site. -/
  a : Fin 4
  /-- The old flavor label at the first site. -/
  b : Fin 4

/-- The flavor labels of the pion operators which a list of exchanges applies at a site. -/
def localOperators (l : List (Exchange V)) (x : V) : List (Fin 4 × Fin 4) :=
  l.flatMap fun e ↦ if e.source = x then [(e.a, e.b)] else if e.target = x then [(e.b, e.a)] else []

/-- **The weight of a configuration.** The site `x` has the baryon number `k x - 2`, and the
exchanges of the list take place in the order of time, the last one of the list first. The weight is
the trace over the hadron states of all sites of the product of the operators `J_{ab}(x) J_{ba}(y)`
with `J = E / √3`. It factors over the sites. -/
noncomputable def weight (k : V → ℕ) (l : List (Exchange V)) : ℂ :=
  (3 : ℂ)⁻¹ ^ l.length * ∏ x, LinearMap.trace ℂ _ (pionProduct (k x) (localOperators l x))

/-- The weight summed over the baryon numbers `-2, …, 2` of all sites, with `h = exp(μ_B/T)`. -/
noncomputable def summedWeight (h : ℝ) (l : List (Exchange V)) : ℂ :=
  ∑ k : V → Fin 5, (∏ x, (h : ℂ) ^ ((k x : ℤ) - 2)) * weight (fun x ↦ k x) l

end Weight

/-! ### The example -/

/-- Four pion exchanges between two sites. The labels `0, 1` are `u, d` and `2, 3` are `u', d'`. In
the order of time the first site is acted on by `E_{uu'}`, `E_{u'd}`, `E_{dd'}`, `E_{d'u}`. -/
def exchanges : List (Exchange (Fin 2)) :=
  [⟨0, 1, 3, 0⟩, ⟨0, 1, 1, 3⟩, ⟨0, 1, 2, 1⟩, ⟨0, 1, 0, 2⟩]

/-- Every exchange has one primed and one unprimed label, so it is the exchange of a pion. -/
theorem exchanges_pion : ∀ e ∈ exchanges, (e.a < 2) ≠ (e.b < 2) := by decide

theorem localOperators_zero :
    localOperators exchanges 0 = [(3, 0), (1, 3), (2, 1), (0, 2)] := by decide

theorem localOperators_one :
    localOperators exchanges 1 = [(0, 3), (3, 1), (1, 2), (2, 0)] := by decide

theorem isSinglet_zero : ∀ s ∈ neutralStates 0, isSinglet 0 (singletVector s) = true := by
  rw [← List.all_eq_true]; decide +kernel

theorem isSinglet_four : ∀ s ∈ neutralStates 4, isSinglet 4 (singletVector s) = true := by
  rw [← List.all_eq_true]; decide +kernel

/-- The traces at the first site, for the baryon numbers `-2, …, 2`. -/
def firstTraces : Fin 5 → ℤ := ![0, 1, -40, 36, 0]

/-- The traces at the second site, for the baryon numbers `-2, …, 2`. -/
def secondTraces : Fin 5 → ℤ := ![0, 36, -40, 1, 0]

theorem traceSum_first_zero : traceSum 0 [(3, 0), (1, 3), (2, 1), (0, 2)] = 0 := by decide +kernel

theorem traceSum_first_one : traceSum 1 [(3, 0), (1, 3), (2, 1), (0, 2)] = 1152 := by decide +kernel

theorem traceSum_first_two : traceSum 2 [(3, 0), (1, 3), (2, 1), (0, 2)] = -46080 := by
  decide +kernel

theorem traceSum_first_three : traceSum 3 [(3, 0), (1, 3), (2, 1), (0, 2)] = 41472 := by
  decide +kernel

theorem traceSum_first_four : traceSum 4 [(3, 0), (1, 3), (2, 1), (0, 2)] = 0 := by decide +kernel

theorem traceSum_second_zero : traceSum 0 [(0, 3), (3, 1), (1, 2), (2, 0)] = 0 := by decide +kernel

theorem traceSum_second_one : traceSum 1 [(0, 3), (3, 1), (1, 2), (2, 0)] = 41472 := by
  decide +kernel

theorem traceSum_second_two : traceSum 2 [(0, 3), (3, 1), (1, 2), (2, 0)] = -46080 := by
  decide +kernel

theorem traceSum_second_three : traceSum 3 [(0, 3), (3, 1), (1, 2), (2, 0)] = 1152 := by
  decide +kernel

theorem traceSum_second_four : traceSum 4 [(0, 3), (3, 1), (1, 2), (2, 0)] = 0 := by decide +kernel

/-- **The traces at the first site**: `0, 1, -40, 36, 0` for the baryon numbers `-2, …, 2`. -/
theorem trace_first (k : Fin 5) :
    LinearMap.trace ℂ _ (pionProduct k (localOperators exchanges 0)) = firstTraces k := by
  rw [localOperators_zero]
  fin_cases k
  · refine (trace_pionProduct isSinglet_zero _).trans ?_
    rw [traceSum_first_zero]; norm_num [firstTraces]
  · refine (trace_pionProduct isSinglet_one _).trans ?_
    rw [traceSum_first_one]; norm_num [firstTraces]
  · refine (trace_pionProduct isSinglet_two _).trans ?_
    rw [traceSum_first_two]; norm_num [firstTraces]
  · refine (trace_pionProduct isSinglet_three _).trans ?_
    rw [traceSum_first_three]; norm_num [firstTraces]
  · refine (trace_pionProduct isSinglet_four _).trans ?_
    rw [traceSum_first_four]; norm_num [firstTraces]

/-- **The traces at the second site**: `0, 36, -40, 1, 0` for the baryon numbers `-2, …, 2`. -/
theorem trace_second (k : Fin 5) :
    LinearMap.trace ℂ _ (pionProduct k (localOperators exchanges 1)) = secondTraces k := by
  rw [localOperators_one]
  fin_cases k
  · refine (trace_pionProduct isSinglet_zero _).trans ?_
    rw [traceSum_second_zero]; norm_num [secondTraces]
  · refine (trace_pionProduct isSinglet_one _).trans ?_
    rw [traceSum_second_one]; norm_num [secondTraces]
  · refine (trace_pionProduct isSinglet_two _).trans ?_
    rw [traceSum_second_two]; norm_num [secondTraces]
  · refine (trace_pionProduct isSinglet_three _).trans ?_
    rw [traceSum_second_three]; norm_num [secondTraces]
  · refine (trace_pionProduct isSinglet_four _).trans ?_
    rw [traceSum_second_four]; norm_num [secondTraces]

theorem weight_eq (k : Fin 2 → Fin 5) : weight (fun x ↦ k x) exchanges =
    (3 : ℂ)⁻¹ ^ 4 * (firstTraces (k 0) * secondTraces (k 1)) := by
  rw [weight, Fin.prod_univ_two, trace_first, trace_second]
  rfl

/-- **A negative weight.** The first site has baryon number one, the second baryon number zero. -/
theorem weight_exchanges : weight ![3, 2] exchanges = -(160 / 9) := by
  have h : (![3, 2] : Fin 2 → ℕ) = fun x ↦ ((![3, 2] : Fin 2 → Fin 5) x : ℕ) := by
    funext x; fin_cases x <;> rfl
  rw [h, weight_eq]
  norm_num [firstTraces, secondTraces]

/-- **The sum over the baryon numbers of both sites stays negative** for `10/9 ≤ exp(μ_B/T) ≤ 39`.
-/
theorem summedWeight_neg {h : ℝ} (h1 : 10 / 9 ≤ h) (h2 : h ≤ 39) :
    ∃ w : ℝ, summedWeight h exchanges = w ∧ w < 0 := by
  have h0 : 0 < h := by linarith
  refine ⟨(3⁻¹ ^ 4) * ((36 * h ^ 2 - 40 * h + 1) * (h ^ 2 - 40 * h + 36) / h ^ 2), ?_, ?_⟩
  · have hne : (h : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    unfold summedWeight
    simp only [weight_eq, Fin.prod_univ_two]
    rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 5)).symm, Fintype.sum_prod_type]
    simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_five, firstTraces, secondTraces]
    simp only [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four]
    push_cast
    norm_num [zpow_neg]
    field_simp
    ring
  · have h3 : 0 < 36 * h ^ 2 - 40 * h + 1 := by nlinarith
    have h4 : h ^ 2 - 40 * h + 36 < 0 := by nlinarith
    have h5 := mul_neg_of_pos_of_neg h3 h4
    have h6 : 0 < h ^ 2 := by positivity
    have := div_neg_of_neg_of_pos h5 h6
    have h7 : (0 : ℝ) < 3⁻¹ ^ 4 := by positivity
    exact mul_neg_of_pos_of_neg h7 this

/-! ### Every basis -/

/-- The trace of a product of four operators as a sum over closed sequences of basis states. -/
theorem trace_four {K ι : Type*} [AddCommGroup K] [Module ℂ K] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ K) (A B C D : Module.End ℂ K) :
    LinearMap.trace ℂ K (A * (B * (C * D))) = ∑ i : ι × ι × ι × ι,
      b.repr (A (b i.2.1)) i.1 * b.repr (B (b i.2.2.1)) i.2.1 *
        b.repr (C (b i.2.2.2)) i.2.2.1 * b.repr (D (b i.1)) i.2.2.2 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul,
    LinearMap.toMatrix_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, LinearMap.toMatrix_apply, mul_sum,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦
    sum_congr rfl fun l _ ↦ ?_
  ring

/-- **In every basis there is a negative path.** Choose any bases of the hadron states of the two
sites, with baryon number one and zero. Then there are intermediate states `i` at the first and `j`
at the second site for which the product of the matrix elements of the four exchanges has a negative
real part. -/
theorem exists_path_neg {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : Module.Basis ι ℂ (hadronStates 3)) (c : Module.Basis κ ℂ (hadronStates 2)) :
    ∃ (i : ι × ι × ι × ι) (j : κ × κ × κ × κ),
      ((b.repr (pionOn 3 3 0 (b i.2.1)) i.1 * b.repr (pionOn 3 1 3 (b i.2.2.1)) i.2.1 *
          b.repr (pionOn 3 2 1 (b i.2.2.2)) i.2.2.1 * b.repr (pionOn 3 0 2 (b i.1)) i.2.2.2) *
        (c.repr (pionOn 2 0 3 (c j.2.1)) j.1 * c.repr (pionOn 2 3 1 (c j.2.2.1)) j.2.1 *
          c.repr (pionOn 2 1 2 (c j.2.2.2)) j.2.2.1 * c.repr (pionOn 2 2 0 (c j.1)) j.2.2.2)).re
        < 0 := by
  by_contra hcon
  push Not at hcon
  have h1 := trace_first 3
  have h2 := trace_second 2
  rw [localOperators_zero] at h1
  rw [localOperators_one] at h2
  have h3 : pionProduct 3 [(3, 0), (1, 3), (2, 1), (0, 2)] =
      pionOn 3 3 0 * (pionOn 3 1 3 * (pionOn 3 2 1 * pionOn 3 0 2)) := by simp [pionProduct]
  have h4 : pionProduct 2 [(0, 3), (3, 1), (1, 2), (2, 0)] =
      pionOn 2 0 3 * (pionOn 2 3 1 * (pionOn 2 1 2 * pionOn 2 2 0)) := by simp [pionProduct]
  have e1 := trace_four (K := hadronStates 3) b (pionOn 3 3 0) (pionOn 3 1 3) (pionOn 3 2 1)
    (pionOn 3 0 2)
  have e2 := trace_four (K := hadronStates 2) c (pionOn 2 0 3) (pionOn 2 3 1) (pionOn 2 1 2)
    (pionOn 2 2 0)
  have h5 := e1.symm.trans ((congrArg (LinearMap.trace ℂ (hadronStates 3)) h3.symm).trans h1)
  have h6 := e2.symm.trans ((congrArg (LinearMap.trace ℂ (hadronStates 2)) h4.symm).trans h2)
  have h7 := congrArg Complex.re (congrArg₂ (· * ·) h5 h6)
  simp only [sum_mul_sum, Complex.re_sum] at h7
  have h8 := sum_nonneg fun i (_ : i ∈ univ) ↦ sum_nonneg fun j (_ : j ∈ univ) ↦ hcon i j
  rw [h7] at h8
  norm_num [firstTraces, secondTraces] at h8

end LGT.StrongCoupling
