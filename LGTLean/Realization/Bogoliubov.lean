/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MatrixSelfAdjoint
import LGTLean.Net.UnitaryTransport
import LGTLean.Realization.ChargedScalar
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The Bogoliubov transformation of two bosonic modes

For two bosonic modes `a` and `b` and real `c`, `s` with `c² - s² = 1`, that is, `c = ± cosh θ` and
`s = sinh θ`, there is a unitary operator `W` of the Hilbert space of square-summable functions of
the two occupations with

`a W = W (c a - s b†)`, `b W = W (c b - s a†)`

and the adjoint relations (`LGT.Boson.exists_unitary_isBogoliubov`). The relations are stated in the
weak form `ManyBody.Intertwines`, which involves finite combinations of the occupation states only
and passes to sums and products of the operators.

*Proof.* The state `Σ_n (-s / c)^n |n, n⟩` is annihilated by `c a + s b†` and `c b + s a†`; the
adjoint operators create from it the images of the occupation states, whose coefficients are square
summable against every power of the occupation. For the inner products of the images one needs that
`a` and `a†` are adjoint to each other on them; this follows from the essential self-adjointness of
`z a† + z* a` for `z = 1` and `z = i` (`LGT.Boson.isSelfAdjoint_closure_quadrature`). A linear map
that respects the adjoint relations multiplies all inner products by the same factor
(`LGT.Boson.inner_eq_of_inner_cr`), and the same statement for the adjoint of the map shows that it
is onto.

This file mentions no gauge theory and belongs in QICLean. The statements are not taken from a
source.

## Main definitions

* `LGT.Boson.IsBogoliubov` — the weak form of the four relations.

## Main results

* `LGT.Boson.exists_unitary_isBogoliubov` — the unitary.
* `LGT.Boson.IsBogoliubov.field`, `LGT.Boson.IsBogoliubov.quadratic` — the transformation of the
  field `a + b†` and of the quadratic Hamiltonians.
* `LGT.Boson.exists_bogoliubov_parameters` — the choice of `c` and `s` that removes the pair term.
-/

open ManyBody
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace Boson

/-- The occupation states as square-summable functions of the occupations. -/
abbrev fockL2 (ι : Type*) : Fock ι →ₗ[ℂ] ℓ²(ι → ℕ, ℂ) := toL2 Finsupp.basisSingleOne

section Form

variable {ι : Type*} [DecidableEq ι] {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

theorem single_eq_smul_cr {i : ι} {n : ι → ℕ} (h : n i ≠ 0) :
    (Finsupp.single n 1 : Fock ι) = (sq (n i))⁻¹ • cr i (Finsupp.single (n - e i) 1) := by
  have h1 : (n - e i) i + 1 = n i := by simp; omega
  rw [cr_single, sub_e_add_e h, h1, Finsupp.smul_single, mul_one, smul_eq_mul,
    inv_mul_cancel₀ (sq_ne_zero h)]

theorem inner_fockL2_cr (i : ι) (x y : Fock ι) :
    ⟪fockL2 ι (cr i x), fockL2 ι y⟫_ℂ = ⟪fockL2 ι x, fockL2 ι (an i y)⟫_ℂ := by
  rw [inner_toL2, inner_toL2, (isAdjointPair_cr_an i).basisInner_apply]

variable [Finite ι]

/-- **A linear map of the Fock space for which `a†_i` and `a_i` are adjoint to each other multiplies
all inner products by the same factor.** -/
theorem inner_eq_of_inner_cr {Ψ : Fock ι →ₗ[ℂ] 𝓗}
    (h : ∀ i x y, ⟪Ψ (cr i x), Ψ y⟫_ℂ = ⟪Ψ x, Ψ (an i y)⟫_ℂ) (x y : Fock ι) :
    ⟪Ψ x, Ψ y⟫_ℂ = ((‖Ψ (Finsupp.single 0 1)‖ ^ 2 : ℝ) : ℂ) * ⟪fockL2 ι x, fockL2 ι y⟫_ℂ := by
  cases nonempty_fintype ι
  set k : ℂ := ((‖Ψ (Finsupp.single 0 1)‖ ^ 2 : ℝ) : ℂ) with hk
  have h0 : ∀ i, an i (Finsupp.single 0 1) = (0 : Fock ι) := fun i ↦ by simp [an_single]
  -- the vacuum with an occupation state
  have h1 : ∀ m, ⟪Ψ (Finsupp.single 0 1), Ψ (Finsupp.single m 1)⟫_ℂ =
      k * ⟪fockL2 ι (Finsupp.single 0 1), fockL2 ι (Finsupp.single m 1)⟫_ℂ := fun m ↦ by
    by_cases hm : m = 0
    · subst hm
      have h2 : ⟪fockL2 ι (Finsupp.single 0 1), fockL2 ι (Finsupp.single 0 1)⟫_ℂ = 1 := by
        refine (inner_toL2_basis Finsupp.basisSingleOne 0 _).trans ?_
        simp
      rw [h2, mul_one, inner_self_eq_norm_sq_to_K, hk]
      norm_cast
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
      rw [single_eq_smul_cr hi]
      simp only [map_smul, inner_smul_right]
      rw [← inner_conj_symm, h, ← inner_conj_symm (fockL2 ι _), inner_fockL2_cr, h0]
      simp
  have h2 : ∀ (N : ℕ) (n m : ι → ℕ), ∑ i, n i = N →
      ⟪Ψ (Finsupp.single n 1), Ψ (Finsupp.single m 1)⟫_ℂ =
        k * ⟪fockL2 ι (Finsupp.single n 1), fockL2 ι (Finsupp.single m 1)⟫_ℂ := by
    intro N
    induction N with
    | zero =>
      intro n m hn
      have h3 : n = 0 := funext fun i ↦ (Finset.sum_eq_zero_iff.mp hn) i (Finset.mem_univ i)
      rw [h3, h1]
    | succ N ih =>
      intro n m hn
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hn.trans_ne N.succ_ne_zero)
      have h3 : ∑ j, (n - e i) j = N := by
        have h4 : ∑ j, n j = ∑ j, (n - e i) j + ∑ j, e i j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ (congrFun (sub_e_add_e hi) j).symm
        have h5 : ∑ j, e i j = 1 := by simp [e]
        omega
      rw [single_eq_smul_cr hi]
      simp only [map_smul, inner_smul_left]
      rw [h, inner_fockL2_cr, an_single]
      have h4 := ih (n - e i) (m - e i) h3
      have h5 : ∀ z : ℂ, (Finsupp.single (m - e i) z : Fock ι) = z • Finsupp.single (m - e i) 1 :=
        fun z ↦ by simp
      rw [h5]
      simp only [map_smul, inner_smul_right, h4]
      ring
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x z hx hz => simp only [map_add, inner_add_left, hx, hz, mul_add]
  | single n z =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y w hy hw => simp only [map_add, inner_add_right, hy, hw, mul_add]
    | single m w =>
      rw [← mul_one z, ← mul_one w, ← smul_eq_mul, ← smul_eq_mul, ← Finsupp.smul_single,
        ← Finsupp.smul_single]
      simp only [map_smul, inner_smul_left, inner_smul_right, h2 _ n m rfl]
      ring

/-- The closure of `z a†_i + z* a_i` is self-adjoint. -/
theorem isSelfAdjoint_closure_quadrature (i : ι) (z : ℂ) :
    IsSelfAdjoint (operatorOn (fockL2 ι) (z • cr i + star z • an i)).closure := by
  cases nonempty_fintype ι
  have h1 := isSelfAdjoint_closure_of_adjointPairs (ι := Unit) (ω := fun _ ↦ 0)
    (fun _ : ι → ℕ ↦ ()) (fun _ ↦ (isAdjointPair_cr_an i).smul z) (fun _ _ _ ↦ rfl)
    (fun n ↦ 1 + ∑ j, (n j : ℝ)) (fun n ↦ le_add_of_nonneg_right (by positivity)) (fun _ R ↦ ?_)
    (c := fun _ ↦ ‖z‖) (d := fun _ ↦ 1) (fun _ n _ ↦ ?_) fun _ n ↦ ?_
  · convert h1 using 3
    rw [Finset.univ_unique, Finset.sum_singleton, right_eq_add]
    exact Finsupp.basisSingleOne.ext fun n ↦ by
      rw [diagonalEnd_basis, Complex.ofReal_zero, zero_smul, LinearMap.zero_apply]
  · refine (Set.Finite.pi fun _ : ι ↦ Set.finite_Iic ⌊R⌋₊).subset fun n hn j _ ↦ Nat.le_floor ?_
    have h2 := Finset.single_le_sum (f := fun j ↦ (n j : ℝ)) (fun _ _ ↦ by positivity)
      (Finset.mem_univ j)
    have h3 := hn.2
    linarith
  · simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]
    simp [e, Pi.single_apply]
  · have h2 := Finset.single_le_sum (f := fun j ↦ (n j : ℝ)) (fun _ _ ↦ by positivity)
      (Finset.mem_univ i)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [sq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h3 := Nat.cast_nonneg (α := ℝ) (n i)
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    push_cast
    nlinarith

/-- **`a†_i` and `a_i` stay adjoint to each other** on the image of a map that intertwines them with
operators `A'` and `A`. -/
theorem inner_of_intertwines {Ψ : Fock ι →ₗ[ℂ] ℓ²(ι → ℕ, ℂ)} {i : ι} {A A' : Module.End ℂ (Fock ι)}
    (h1 : Intertwines (fockL2 ι) Ψ (cr i) A) (h2 : Intertwines (fockL2 ι) Ψ (an i) A')
    (x y : Fock ι) : ⟪Ψ (A' x), Ψ y⟫_ℂ = ⟪Ψ x, Ψ (A y)⟫_ℂ := by
  have h3 : ∀ z : ℂ, ⟪Ψ (z • A' x + star z • A x), Ψ y⟫_ℂ =
      ⟪Ψ x, Ψ (z • A' y + star z • A y)⟫_ℂ := fun z ↦ by
    have h4 : Intertwines (fockL2 ι) Ψ (z • cr i + star z • an i) (z • A' + star z • A) := by
      have h5 := (h2.smul z).add (h1.smul (star z))
      rwa [star_star, add_comm (star z • an i)] at h5
    have h6 : ∀ x y, ⟪fockL2 ι ((z • cr i + star z • an i) x), fockL2 ι y⟫_ℂ =
        ⟪fockL2 ι x, fockL2 ι ((z • cr i + star z • an i) y)⟫_ℂ := fun x y ↦ by
      have h7 := inner_fockL2_cr i y x
      rw [← inner_conj_symm, ← inner_conj_symm (fockL2 ι y), (starRingEnd ℂ).injective.eq_iff] at h7
      simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, inner_add_left,
        inner_add_right, inner_smul_left, inner_smul_right, inner_fockL2_cr, h7, Complex.star_def,
        Complex.conj_conj]
      ring
    have h8 := isSelfAdjoint_closure_quadrature i z
    exact h8.mem_graph_iff_inner.mp (h4.mem_graph (denseRange_toL2 _) h6 h8 y) _ _
      (h4.mem_graph (denseRange_toL2 _) h6 h8 x)
  have h4 := h3 1
  have h5 := h3 Complex.I
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    star_one, map_one, one_mul, Complex.star_def, Complex.conj_I, map_neg, neg_mul, neg_neg]
    at h4 h5
  have h6 := congrArg (Complex.I * ·) h5
  simp only [mul_add, mul_neg, ← mul_assoc, Complex.I_mul_I, neg_mul, one_mul, neg_neg] at h6
  linear_combination (h4 + h6) / 2

end Form

/-! ### The images of the occupation states -/

section Construction

/-- The vectors `x B^k / √(k!)` for a functional `x`: the states obtained from `x` by a creation
operator, whose transpose is `B`. -/
def ladder (B : Module.End ℂ (Fock Bool)) (x : Module.Dual ℂ (Fock Bool)) :
    ℕ → Module.Dual ℂ (Fock Bool)
  | 0 => x
  | k + 1 => (sq (k + 1))⁻¹ • ladder B x k ∘ₗ B

variable {B D : Module.End ℂ (Fock Bool)} (x : Module.Dual ℂ (Fock Bool))

theorem ladder_comp (k : ℕ) : ladder B x k ∘ₗ B = sq (k + 1) • ladder B x (k + 1) := by
  rw [ladder, smul_smul, mul_inv_cancel₀ (sq_ne_zero k.succ_ne_zero), one_smul]

theorem ladder_comp_of_commute (h : Commute B D) (k : ℕ) :
    ladder B x k ∘ₗ D = ladder B (x ∘ₗ D) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ladder, ladder, ← ih, LinearMap.smul_comp, LinearMap.comp_assoc, LinearMap.comp_assoc]
    exact congrArg (fun A ↦ (sq (k + 1))⁻¹ • ladder B x k ∘ₗ A) h.eq

theorem ladder_smul (z : ℂ) (k : ℕ) : ladder B (z • x) k = z • ladder B x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ladder, ladder, ih, LinearMap.smul_comp, smul_comm]

theorem ladder_comp_of_commutator (h : B * D = D * B + 1) (hx : x ∘ₗ D = 0) (k : ℕ) :
    ladder B x k ∘ₗ D = sq k • ladder B x (k - 1) := by
  induction k with
  | zero => rw [ladder, hx, sq_zero, zero_smul]
  | succ k ih =>
    have h1 : ladder B x k ∘ₗ D ∘ₗ B = (k : ℂ) • ladder B x k := by
      rw [← LinearMap.comp_assoc, ih, LinearMap.smul_comp]
      cases k with
      | zero => simp
      | succ k => rw [Nat.add_sub_cancel, ladder_comp, smul_smul, sq_mul_sq]
    have h2 : ladder B x k ∘ₗ B ∘ₗ D = ((k + 1 : ℕ) : ℂ) • ladder B x k := by
      change ladder B x k ∘ₗ (B * D) = _
      rw [h, LinearMap.comp_add]
      change ladder B x k ∘ₗ D ∘ₗ B + ladder B x k = _
      rw [h1]
      push_cast
      rw [add_smul, one_smul]
    rw [ladder, LinearMap.smul_comp, LinearMap.comp_assoc, h2, smul_smul, ← sq_mul_sq, ← mul_assoc,
      inv_mul_cancel₀ (sq_ne_zero k.succ_ne_zero), one_mul, Nat.add_sub_cancel]

/-- The number of particles in both modes. -/
def level (n : Bool → ℕ) : ℝ := n true + n false

theorem level_nonneg (n : Bool → ℕ) : 0 ≤ level n := by unfold level; positivity

theorem level_add_e (i : Bool) (n : Bool → ℕ) : level (n + e i) = level n + 1 := by
  cases i <;> simp [level] <;> ring

theorem le_level (i : Bool) (n : Bool → ℕ) : (n i : ℝ) ≤ level n := by
  cases i <;> simp [level]

theorem norm_sq_sq (k : ℕ) : ‖sq k‖ ^ 2 = k := by
  rw [← norm_pow, pow_two, sq_mul_sq, Complex.norm_natCast]

/-- The functionals on the Fock space whose coefficients are square summable against every power of
the occupation. -/
def momentSubmodule : Submodule ℂ (Module.Dual ℂ (Fock Bool)) where
  carrier := {x | ∀ k : ℕ, Summable fun n ↦ ‖x (Finsupp.single n 1)‖ ^ 2 * (1 + level n) ^ k}
  zero_mem' k := by simp
  add_mem' {x y} hx hy k := by
    refine .of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) ?_) (fun n ↦ ?_)
      (((hx k).add (hy k)).mul_left 2)
    · exact pow_nonneg (by linarith [level_nonneg n]) k
    · have h1 : 0 ≤ (1 + level n) ^ k := pow_nonneg (by linarith [level_nonneg n]) k
      rw [← add_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ h1
      have h2 := norm_add_le (x (Finsupp.single n 1)) (y (Finsupp.single n 1))
      rw [LinearMap.add_apply]
      nlinarith [sq_nonneg (‖x (Finsupp.single n 1)‖ - ‖y (Finsupp.single n 1)‖), norm_nonneg
        (x (Finsupp.single n 1) + y (Finsupp.single n 1))]
  smul_mem' z x hx k := by
    simpa only [LinearMap.smul_apply, norm_smul, mul_pow, mul_assoc] using
      (hx k).mul_left (‖z‖ ^ 2)

theorem comp_cr_mem {x : Module.Dual ℂ (Fock Bool)} (hx : x ∈ momentSubmodule) (i : Bool) :
    x ∘ₗ cr i ∈ momentSubmodule := fun k ↦ by
  refine .of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) ?_) (fun n ↦ ?_)
    ((hx (k + 1)).comp_injective (add_left_injective (e i)))
  · exact pow_nonneg (by linarith [level_nonneg n]) k
  · have h1 := level_nonneg n
    have h2 := le_level i n
    have h3 : (x ∘ₗ cr i) (Finsupp.single n 1) = sq (n i + 1) * x (Finsupp.single (n + e i) 1) := by
      rw [LinearMap.comp_apply, cr_single, ← smul_eq_mul (sq _), ← Finsupp.smul_single, map_smul,
        smul_eq_mul]
    rw [h3, norm_mul, mul_pow, norm_sq_sq, Function.comp_apply, level_add_e,
      pow_succ' (1 + (level n + 1)) k]
    have h4 : (1 + level n) ^ k ≤ (1 + (level n + 1)) ^ k := by gcongr; linarith
    push_cast
    calc _ = ‖x (Finsupp.single (n + e i) 1)‖ ^ 2 * ((n i + 1) * (1 + level n) ^ k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) h4 (by positivity)
        (by positivity)) (sq_nonneg _)

theorem comp_an_mem {x : Module.Dual ℂ (Fock Bool)} (hx : x ∈ momentSubmodule) (i : Bool) :
    x ∘ₗ an i ∈ momentSubmodule := fun k ↦ by
  have h3 : ∀ n, (x ∘ₗ an i) (Finsupp.single n 1) = sq (n i) * x (Finsupp.single (n - e i) 1) :=
    fun n ↦ by
      rw [LinearMap.comp_apply, an_single, ← smul_eq_mul (sq _), ← Finsupp.smul_single, map_smul,
        smul_eq_mul]
  refine ((add_left_injective (e i)).summable_iff fun n hn ↦ ?_).mp ?_
  · by_cases h0 : n i = 0
    · simp [h3, h0]
    · exact absurd ⟨n - e i, sub_e_add_e h0⟩ hn
  · refine .of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) ?_) (fun n ↦ ?_)
      ((hx (k + 1)).mul_left (2 ^ k))
    · exact pow_nonneg (by linarith [level_nonneg (n + e i)]) k
    · have h1 := level_nonneg n
      have h2 := le_level i n
      have h4 : (1 + (level n + 1)) ^ k ≤ 2 ^ k * (1 + level n) ^ k := by
        rw [← mul_pow]
        gcongr
        linarith
      rw [Function.comp_apply, h3, add_e_sub_e, norm_mul, mul_pow, norm_sq_sq, level_add_e,
        pow_succ' (1 + level n) k]
      simp only [Pi.add_apply, e_self, Nat.cast_add, Nat.cast_one]
      calc _ = ‖x (Finsupp.single n 1)‖ ^ 2 * ((n i + 1) * (1 + (level n + 1)) ^ k) := by ring
        _ ≤ ‖x (Finsupp.single n 1)‖ ^ 2 * ((1 + level n) * (2 ^ k * (1 + level n) ^ k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) h4 (by positivity) (by positivity))
            (sq_nonneg _)
        _ = _ := by ring

variable (c s : ℝ)

/-- The transpose of the creation operator `c a†_i + s a_{!i}`. -/
def raiseT (i : Bool) : Module.End ℂ (Fock Bool) := (c : ℂ) • an i + (s : ℂ) • cr !i

/-- The transpose of the annihilation operator `c a_i + s a†_{!i}`. -/
def lowerT (i : Bool) : Module.End ℂ (Fock Bool) := (c : ℂ) • cr i + (s : ℂ) • an !i

theorem an_mul_cr_self (i : Bool) : an i * cr i = cr i * an i + 1 := by
  rw [← sub_eq_iff_eq_add', an_mul_cr_sub_cr_mul_an, ite_eq_left rfl]

theorem commute_raiseT : Commute (raiseT c s true) (raiseT c s false) := by
  have h1 := an_mul_cr_self true
  have h2 := an_mul_cr_self false
  have h3 := an_mul_an true false
  have h4 := cr_mul_cr true false
  simp only [Commute, SemiconjBy, raiseT, Bool.not_true, Bool.not_false, add_mul, mul_add,
    smul_mul_smul_comm, h1, h2, h3, h4, smul_add]
  rw [mul_comm (s : ℂ) c]
  abel

theorem commute_raiseT_lowerT (i : Bool) : Commute (raiseT c s i) (lowerT c s !i) := by
  have h1 := an_mul_cr_of_ne (i := !i) (j := i) (by simp)
  have h2 := an_mul_an i i
  have h3 : cr (!i) * an i = an i * cr (!i) := h1.symm
  simp only [Commute, SemiconjBy, raiseT, lowerT, Bool.not_not, add_mul, mul_add,
    smul_mul_smul_comm, h3]
  rw [mul_comm (s : ℂ) c]
  abel

theorem raiseT_mul_lowerT (h : c ^ 2 - s ^ 2 = 1) (i : Bool) :
    raiseT c s i * lowerT c s i = lowerT c s i * raiseT c s i + 1 := by
  have h1 := an_mul_cr_self i
  have h2 := an_mul_cr_self (!i)
  have h3 := an_mul_an (!i) i
  have h4 := cr_mul_cr (!i) i
  have h5 : (c : ℂ) * c = s * s + 1 := by exact_mod_cast (by linarith : c * c = s * s + 1)
  simp only [raiseT, lowerT, add_mul, mul_add, smul_mul_smul_comm, h1, h2, h3, h4, smul_add, h5,
    add_smul, one_smul]
  rw [mul_comm (s : ℂ) c]
  abel

/-- The transformed state without particles, up to a factor. -/
def dressedVacuum : Module.Dual ℂ (Fock Bool) :=
  Finsupp.basisSingleOne.constr ℂ fun n ↦ if n true = n false then (-(s / c : ℂ)) ^ n true else 0

theorem dressedVacuum_single (n : Bool → ℕ) (z : ℂ) : dressedVacuum c s (Finsupp.single n z) =
    z * if n true = n false then (-(s / c : ℂ)) ^ n true else 0 := by
  have h1 := (Finsupp.basisSingleOne (R := ℂ)).constr_basis ℂ
    (fun n : Bool → ℕ ↦ if n true = n false then (-(s / c : ℂ)) ^ n true else 0) n
  rw [Finsupp.coe_basisSingleOne] at h1
  rw [← mul_one z, ← smul_eq_mul z 1, ← Finsupp.smul_single, map_smul, dressedVacuum, h1,
    smul_eq_mul, smul_eq_mul, mul_one]

theorem dressedVacuum_comp_lowerT (hc : c ≠ 0) (i : Bool) :
    dressedVacuum c s ∘ₗ lowerT c s i = 0 := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  refine Finsupp.basisSingleOne.ext fun n ↦ ?_
  rw [Finsupp.coe_basisSingleOne, LinearMap.comp_apply, lowerT, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, cr_single, an_single, map_add, map_smul, map_smul,
    dressedVacuum_single, dressedVacuum_single, LinearMap.zero_apply]
  cases i
  all_goals
    simp only [Bool.not_true, Bool.not_false, Pi.add_apply, Pi.sub_apply, e_self, ne_eq,
      reduceCtorEq, not_false_eq_true, e_of_ne, add_zero, tsub_zero, mul_one, smul_eq_mul]
  · rcases Nat.eq_zero_or_pos (n true) with h0 | h0
    · simp [h0]
    · by_cases h1 : n true = n false + 1
      · rw [ite_eq_left h1, ite_eq_left (by omega), h1, Nat.add_sub_cancel, pow_succ]
        field_simp
        ring
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
        ring
  · rcases Nat.eq_zero_or_pos (n false) with h0 | h0
    · simp [h0]
    · by_cases h1 : n true + 1 = n false
      · rw [ite_eq_left h1, ite_eq_left (by omega), ← h1, pow_succ]
        field_simp
        ring
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
        ring

theorem dressedVacuum_mem (h : c ^ 2 - s ^ 2 = 1) :
    dressedVacuum c s ∈ momentSubmodule := fun k ↦ by
  have hinj : Function.Injective fun (m : ℕ) (_ : Bool) ↦ m := fun m m' h ↦ congrFun h true
  refine (hinj.summable_iff fun n hn ↦ ?_).mp ?_
  · rw [dressedVacuum_single, ite_eq_right, mul_zero, norm_zero, zero_pow two_ne_zero, zero_mul]
    exact fun h1 ↦ hn ⟨n true, funext fun b ↦ by cases b <;> simp [h1]⟩
  · have hc : 0 < c ^ 2 := by nlinarith [sq_nonneg s]
    have hq : ‖(s / c) ^ 2‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_pow, div_lt_one hc]
      linarith
    have h1 := (summable_pow_mul_geometric_of_norm_lt_one k hq)
    have h2 : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ k * ((s / c) ^ 2) ^ m := by
      refine .of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
        ((h1.add (summable_geometric_of_norm_lt_one hq)).mul_left (2 ^ k))
      rw [← add_one_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        have h3 : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) ^ k := by positivity
        simp only [Nat.cast_zero, zero_add, one_pow] at h3 ⊢
        nlinarith
      · have h3 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        calc ((m : ℝ) + 1) ^ k ≤ (2 * m) ^ k := by gcongr; linarith
          _ = 2 ^ k * m ^ k := mul_pow _ _ _
          _ ≤ _ := by gcongr; linarith
    refine .of_nonneg_of_le (fun m ↦ mul_nonneg (sq_nonneg _) ?_) (fun m ↦ ?_) (h2.mul_left (2 ^ k))
    · exact pow_nonneg (by linarith [level_nonneg fun _ ↦ m]) k
    · have h3 : ‖dressedVacuum c s (Finsupp.single (fun _ ↦ m) 1)‖ ^ 2 = ((s / c) ^ 2) ^ m := by
        rw [dressedVacuum_single, ite_eq_left rfl, one_mul, norm_pow, norm_neg,
          ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, ← pow_mul, mul_comm, pow_mul,
          sq_abs]
      rw [Function.comp_apply, h3, ← mul_assoc, ← mul_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine pow_le_pow_left₀ (by linarith [level_nonneg fun _ ↦ m]) ?_ k
      simp only [level]
      linarith

/-- The images of the occupation states, up to a factor, as functionals on the Fock space. -/
def dressed : Fock Bool →ₗ[ℂ] Module.Dual ℂ (Fock Bool) :=
  Finsupp.basisSingleOne.constr ℂ fun n ↦
    ladder (raiseT c s true) (ladder (raiseT c s false) (dressedVacuum c s) (n false)) (n true)

theorem dressed_single (n : Bool → ℕ) (z : ℂ) : dressed c s (Finsupp.single n z) =
    z • ladder (raiseT c s true) (ladder (raiseT c s false) (dressedVacuum c s) (n false))
      (n true) := by
  have h1 := (Finsupp.basisSingleOne (R := ℂ)).constr_basis ℂ (fun n : Bool → ℕ ↦
    ladder (raiseT c s true) (ladder (raiseT c s false) (dressedVacuum c s) (n false)) (n true)) n
  rw [Finsupp.coe_basisSingleOne] at h1
  rw [← mul_one z, ← smul_eq_mul z 1, ← Finsupp.smul_single, map_smul, dressed, h1, smul_eq_mul,
    mul_one]

theorem dressed_cr (i : Bool) (y : Fock Bool) :
    dressed c s (cr i y) = dressed c s y ∘ₗ raiseT c s i := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, LinearMap.add_comp]
  | single n z =>
    rw [cr_single, dressed_single, dressed_single, LinearMap.smul_comp, mul_comm, mul_smul]
    refine congrArg _ ?_
    cases i
    · rw [ladder_comp_of_commute _ (commute_raiseT c s), ladder_comp, ladder_smul]
      simp
    · rw [ladder_comp]
      simp

theorem dressed_an (h : c ^ 2 - s ^ 2 = 1) (i : Bool) (y : Fock Bool) :
    dressed c s (an i y) = dressed c s y ∘ₗ lowerT c s i := by
  have hc : c ≠ 0 := fun h0 ↦ by rw [h0] at h; nlinarith [sq_nonneg s]
  have h1 : Commute (raiseT c s true) (lowerT c s false) := commute_raiseT_lowerT c s true
  have h2 : Commute (raiseT c s false) (lowerT c s true) := commute_raiseT_lowerT c s false
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, LinearMap.add_comp]
  | single n z =>
    rw [an_single, dressed_single, dressed_single, LinearMap.smul_comp, mul_comm, mul_smul]
    refine congrArg _ ?_
    cases i
    · rw [ladder_comp_of_commute _ h1,
        ladder_comp_of_commutator _ (raiseT_mul_lowerT c s h false)
          (dressedVacuum_comp_lowerT c s hc false), ladder_smul]
      simp
    · rw [ladder_comp_of_commutator _ (raiseT_mul_lowerT c s h true)]
      · simp
      · rw [ladder_comp_of_commute _ h2,
          dressedVacuum_comp_lowerT c s hc true, ← zero_smul ℂ (0 : Module.Dual ℂ (Fock Bool)),
          ladder_smul, zero_smul, zero_smul]

theorem dressed_mem (h : c ^ 2 - s ^ 2 = 1) (y : Fock Bool) :
    dressed c s y ∈ momentSubmodule := by
  have h1 : ∀ i x k, x ∈ momentSubmodule → ladder (raiseT c s i) x k ∈ momentSubmodule :=
    fun i x k hx ↦ by
      induction k with
      | zero => exact hx
      | succ k ih =>
        rw [ladder, raiseT, LinearMap.comp_add, LinearMap.comp_smul, LinearMap.comp_smul]
        exact Submodule.smul_mem _ _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (comp_an_mem ih _)) (Submodule.smul_mem _ _ (comp_cr_mem ih _)))
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | single n z =>
    rw [dressed_single]
    exact Submodule.smul_mem _ _ (h1 _ _ _ (h1 _ _ _ (dressedVacuum_mem c s h)))

/-- The images of the occupation states, up to a factor, as square-summable functions. -/
def dressedL2 (h : c ^ 2 - s ^ 2 = 1) : Fock Bool →ₗ[ℂ] ℓ²(Bool → ℕ, ℂ) where
  toFun y := ⟨fun n ↦ dressed c s y (Finsupp.single n 1),
    memℓp_two_of_summable (by simpa using dressed_mem c s h y 0)⟩
  map_add' x y := lp.ext (funext fun n ↦ by
    change dressed c s (x + y) _ = _
    rw [map_add]
    rfl)
  map_smul' z x := lp.ext (funext fun n ↦ by
    change dressed c s (z • x) _ = _
    rw [map_smul]
    rfl)

end Construction

/-! ### The unitary -/

section Unitary

/-- **The relations of the Bogoliubov transformation** in the weak form: `a_i Ψ = Ψ (c a_i - s
a†_{!i})` and `a†_i Ψ = Ψ (c a†_i - s a_{!i})` for the two modes `i`. -/
structure IsBogoliubov (c s : ℝ) (Ψ : Fock Bool →ₗ[ℂ] ℓ²(Bool → ℕ, ℂ)) : Prop where
  /-- The relation of the annihilation operator, whose adjoint is `cr i`. -/
  an_mul (i : Bool) : Intertwines (fockL2 Bool) Ψ (cr i) ((c : ℂ) • an i - (s : ℂ) • cr !i)
  /-- The relation of the creation operator, whose adjoint is `an i`. -/
  cr_mul (i : Bool) : Intertwines (fockL2 Bool) Ψ (an i) ((c : ℂ) • cr i - (s : ℂ) • an !i)

variable {c s : ℝ}

theorem intertwines_dressedL2 (h : c ^ 2 - s ^ 2 = 1) {A A' : Module.End ℂ (Fock Bool)}
    {σ : (Bool → ℕ) → Bool → ℕ} {a : (Bool → ℕ) → ℕ}
    (hA : ∀ n z, A (Finsupp.single n z) = Finsupp.single (σ n) (sq (a n) * z))
    (hA' : ∀ y, dressed c s (A' y) = dressed c s y ∘ₗ A) :
    Intertwines (fockL2 Bool) (dressedL2 c s h) A A' :=
  .of_basis Finsupp.basisSingleOne Finsupp.basisSingleOne fun n m ↦ by
    have h1 : A (Finsupp.basisSingleOne n) = sq (a n) • Finsupp.basisSingleOne (σ n) := by simp [hA]
    rw [h1, map_smul, inner_smul_left, inner_toL2_basis, inner_toL2_basis]
    change _ * dressed c s _ (Finsupp.single (σ n) 1) = dressed c s (A' _) (Finsupp.single n 1)
    rw [hA', LinearMap.comp_apply, hA, ← smul_eq_mul (sq _), ← Finsupp.smul_single, map_smul,
      smul_eq_mul]
    exact congrArg (· * _) (Complex.conj_ofReal _)

theorem isBogoliubov_dressedL2 (h : c ^ 2 - s ^ 2 = 1) :
    IsBogoliubov c s (dressedL2 c s h) := by
  have h5 : (c : ℂ) * c - s * s = 1 := by exact_mod_cast (by linarith : c * c - s * s = 1)
  have h6 : ∀ u : Module.Dual ℂ (Fock Bool), u = ((c : ℂ) * c) • u - ((s : ℂ) * s) • u := fun u ↦ by
    rw [← sub_smul, h5, one_smul]
  refine ⟨fun i ↦ intertwines_dressedL2 h (cr_single i) fun y ↦ ?_,
    fun i ↦ intertwines_dressedL2 h (an_single i) fun y ↦ ?_⟩
  all_goals
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_sub, map_smul,
      map_smul, dressed_an c s h, dressed_cr]
    simp only [raiseT, lowerT, Bool.not_not, LinearMap.comp_add, LinearMap.comp_smul, smul_add,
      smul_smul]
    rw [mul_comm (s : ℂ) c]
    refine Eq.trans ?_ (h6 _).symm
    abel

namespace IsBogoliubov

variable {Ψ : Fock Bool →ₗ[ℂ] ℓ²(Bool → ℕ, ℂ)}

/-- The creation and annihilation operators of the transformed modes are adjoint to each other. -/
theorem inner_cr (hΨ : IsBogoliubov c s Ψ) (h : c ^ 2 - s ^ 2 = 1) (i : Bool) (x y : Fock Bool) :
    ⟪Ψ (cr i x), Ψ y⟫_ℂ = ⟪Ψ x, Ψ (an i y)⟫_ℂ := by
  have h5 : (c : ℂ) * c - s * s = 1 := by exact_mod_cast (by linarith : c * c - s * s = 1)
  have h1 := inner_of_intertwines (hΨ.an_mul i) (hΨ.cr_mul i) x y
  have h2 := inner_of_intertwines (hΨ.an_mul !i) (hΨ.cr_mul !i) y x
  rw [← inner_conj_symm, ← inner_conj_symm (Ψ y), (starRingEnd ℂ).injective.eq_iff] at h2
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, Bool.not_not] at h1 h2
  linear_combination (c : ℂ) * h1 - (s : ℂ) * h2 - (⟪Ψ (cr i x), Ψ y⟫_ℂ - ⟪Ψ x, Ψ (an i y)⟫_ℂ) * h5

end IsBogoliubov

/-- **The Bogoliubov transformation of two modes.** For real `c` and `s` with `c² - s² = 1` there is
a unitary `W` with `a_i W = W (c a_i - s a†_{!i})` and `a†_i W = W (c a†_i - s a_{!i})`. -/
theorem exists_unitary_isBogoliubov (h : c ^ 2 - s ^ 2 = 1) :
    ∃ W : ℓ²(Bool → ℕ, ℂ) ≃ₗᵢ[ℂ] ℓ²(Bool → ℕ, ℂ),
      IsBogoliubov c s (W.toLinearIsometry.toLinearMap ∘ₗ fockL2 Bool) := by
  classical
  set Ψ := dressedL2 c s h with hΨdef
  have hΨ : IsBogoliubov c s Ψ := isBogoliubov_dressedL2 h
  have h0 : Ψ (Finsupp.single 0 1) ≠ 0 := fun h1 ↦ by
    have h2 : dressed c s (Finsupp.single 0 1) (Finsupp.single 0 1) = 0 :=
      congrArg (fun x : ℓ²(Bool → ℕ, ℂ) ↦ x 0) h1
    simp [dressed_single, ladder, dressedVacuum_single] at h2
  set k : ℝ := ‖Ψ (Finsupp.single 0 1)‖ with hk
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
  have h1 := inner_eq_of_inner_cr (hΨ.inner_cr h)
  -- the normalized images are orthonormal
  have h2 : Orthonormal ℂ fun n : Bool → ℕ ↦ (k : ℂ)⁻¹ • Ψ (Finsupp.single n 1) := by
    refine orthonormal_iff_ite.mpr fun n m ↦ ?_
    have h3 : ⟪fockL2 Bool (Finsupp.single n 1), fockL2 Bool (Finsupp.single m 1)⟫_ℂ =
        if n = m then 1 else 0 := by
      refine (inner_toL2_basis Finsupp.basisSingleOne n _).trans ?_
      simp [Finsupp.single_apply, eq_comm]
    rw [inner_smul_left, inner_smul_right, h1, h3, map_inv₀, Complex.conj_ofReal]
    push_cast
    rw [← hk]
    field_simp
  let W : ℓ²(Bool → ℕ, ℂ) →ₗᵢ[ℂ] ℓ²(Bool → ℕ, ℂ) := h2.orthogonalFamily.linearIsometry
  have hW : ∀ y, W (fockL2 Bool y) = (k : ℂ)⁻¹ • Ψ y := fun y ↦ by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, smul_add]
    | single n z =>
      have h3 : fockL2 Bool (Finsupp.single n z) = lp.single 2 n z :=
        lp.ext (funext fun m ↦ by
          simp [Finsupp.single_apply, lp.single_apply, Pi.single_apply, eq_comm])
      rw [h3]
      refine (h2.orthogonalFamily.linearIsometry_apply_single z).trans ?_
      rw [LinearIsometry.toSpanSingleton_apply, smul_comm, ← map_smul, Finsupp.smul_single,
        smul_eq_mul, mul_one]
  have hWB : IsBogoliubov c s (W.toLinearMap ∘ₗ fockL2 Bool) := by
    have h3 : ∀ {A A'}, Intertwines (fockL2 Bool) Ψ A A' →
        Intertwines (fockL2 Bool) (W.toLinearMap ∘ₗ fockL2 Bool) A A' := fun hA x y ↦ by
      change ⟪_, W (fockL2 Bool y)⟫_ℂ = ⟪_, W (fockL2 Bool _)⟫_ℂ
      rw [hW, hW, inner_smul_right, inner_smul_right, hA]
    exact ⟨fun i ↦ h3 (hΨ.an_mul i), fun i ↦ h3 (hΨ.cr_mul i)⟩
  -- the adjoint satisfies the relations of the inverse transformation
  set W' := ContinuousLinearMap.adjoint W.toContinuousLinearMap with hW'
  have hadj : ∀ x y, ⟪W' x, y⟫_ℂ = ⟪x, W y⟫_ℂ := fun x y ↦
    ContinuousLinearMap.adjoint_inner_left _ _ _
  have hadj' : ∀ x y, ⟪x, W' y⟫_ℂ = ⟪W x, y⟫_ℂ := fun x y ↦
    ContinuousLinearMap.adjoint_inner_right _ _ _
  have h5 : (c : ℂ) * c - s * s = 1 := by exact_mod_cast (by linarith : c * c - s * s = 1)
  have hB' : IsBogoliubov c (-s) (W'.toLinearMap ∘ₗ fockL2 Bool) := by
    have h3 : ∀ i x y, ⟪fockL2 Bool (cr i x), W (fockL2 Bool y)⟫_ℂ =
        c * ⟪fockL2 Bool x, W (fockL2 Bool (an i y))⟫_ℂ -
          s * ⟪fockL2 Bool x, W (fockL2 Bool (cr (!i) y))⟫_ℂ := fun i x y ↦ by
      refine (hWB.an_mul i x y).trans ?_
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, inner_sub_right,
        inner_smul_right]
      rfl
    have h4 : ∀ i x y, ⟪fockL2 Bool (an i x), W (fockL2 Bool y)⟫_ℂ =
        c * ⟪fockL2 Bool x, W (fockL2 Bool (cr i y))⟫_ℂ -
          s * ⟪fockL2 Bool x, W (fockL2 Bool (an (!i) y))⟫_ℂ := fun i x y ↦ by
      refine (hWB.cr_mul i x y).trans ?_
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, inner_sub_right,
        inner_smul_right]
      rfl
    refine ⟨fun i y x ↦ ?_, fun i y x ↦ ?_⟩
    all_goals
      change ⟪fockL2 Bool _, W' (fockL2 Bool x)⟫_ℂ = ⟪fockL2 Bool y, W' (fockL2 Bool _)⟫_ℂ
      rw [hadj', hadj', ← inner_conj_symm, ← inner_conj_symm (W _),
        (starRingEnd ℂ).injective.eq_iff]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, inner_sub_left,
        inner_smul_left, Complex.conj_ofReal, h3, h4, Bool.not_not, Complex.ofReal_neg,
        map_neg]
    · linear_combination -⟪fockL2 Bool x, W (fockL2 Bool (cr i y))⟫_ℂ * h5
    · linear_combination -⟪fockL2 Bool x, W (fockL2 Bool (an i y))⟫_ℂ * h5
  have h6 := inner_eq_of_inner_cr (hB'.inner_cr (by rw [neg_sq, h]))
  set l : ℂ := ((‖(W'.toLinearMap ∘ₗ fockL2 Bool) (Finsupp.single 0 1)‖ ^ 2 : ℝ) : ℂ) with hl
  -- hence `W W' = l`
  have h7 : ∀ x, W (W' x) = l • x := by
    have h8 : ∀ x y : Fock Bool, ⟪fockL2 Bool x, W (W' (fockL2 Bool y))⟫_ℂ =
        ⟪fockL2 Bool x, l • fockL2 Bool y⟫_ℂ := fun x y ↦ by
      rw [← hadj, inner_smul_right]
      exact h6 x y
    have hd : DenseRange (fockL2 Bool) := denseRange_toL2 _
    have h9 : (fun x ↦ W (W' x)) = fun x ↦ l • x :=
      hd.equalizer (W.continuous.comp W'.continuous) (continuous_id.const_smul l)
        (funext fun y ↦ hd.eq_of_inner_right ℂ fun x ↦ h8 x y)
    exact congrFun h9
  have hl0 : l ≠ 0 := fun h8 ↦ by
    have h9 : W (W' (W (fockL2 Bool (Finsupp.single 0 1)))) = 0 := by rw [h7, h8, zero_smul]
    have h10 : W' (W (fockL2 Bool (Finsupp.single 0 1))) = fockL2 Bool (Finsupp.single 0 1) :=
      ext_inner_right ℂ fun y ↦ by rw [hadj, W.inner_map_map]
    rw [h10, hW] at h9
    exact smul_ne_zero (inv_ne_zero hk0) h0 h9
  exact ⟨.ofSurjective W fun x ↦ ⟨l⁻¹ • W' x, by
    rw [map_smul, h7, smul_smul, inv_mul_cancel₀ hl0, one_smul]⟩, hWB⟩

namespace IsBogoliubov

variable {Ψ : Fock Bool →ₗ[ℂ] ℓ²(Bool → ℕ, ℂ)}

/-- The transformation of the field: `φ Ψ = (c - s) Ψ φ` for `φ = a + b†`. -/
theorem field (hΨ : IsBogoliubov c s Ψ) :
    Intertwines (fockL2 Bool) Ψ (cr true + an false)
      (((c - s : ℝ) : ℂ) • (an true + cr false)) := by
  convert (hΨ.an_mul true).add (hΨ.cr_mul false) using 1
  simp only [Bool.not_true, Bool.not_false]
  push_cast
  module

/-- The transformation of the adjoint of the field: `φ† Ψ = (c - s) Ψ φ†` for `φ = a + b†`. -/
theorem fieldAdjoint (hΨ : IsBogoliubov c s Ψ) :
    Intertwines (fockL2 Bool) Ψ (an true + cr false)
      (((c - s : ℝ) : ℂ) • (cr true + an false)) := by
  convert (hΨ.cr_mul true).add (hΨ.an_mul false) using 1
  simp only [Bool.not_true, Bool.not_false]
  push_cast
  module

/-- **The transformation of the quadratic Hamiltonians**
`A (a† a + b b†) + B (a† b† + b a)`, where `b b† = b† b + 1`: a Hamiltonian of the same form with
`(c² + s²) A - 2 c s B` and `(c² + s²) B - 2 c s A` in place of `A` and `B`. -/
theorem quadratic (hΨ : IsBogoliubov c s Ψ) (A B : ℝ) :
    Intertwines (fockL2 Bool) Ψ
      ((A : ℂ) • (cr true * an true + an false * cr false) +
        (B : ℂ) • (cr true * cr false + an false * an true))
      ((((c ^ 2 + s ^ 2) * A - 2 * c * s * B : ℝ) : ℂ) •
          (cr true * an true + an false * cr false) +
        (((c ^ 2 + s ^ 2) * B - 2 * c * s * A : ℝ) : ℂ) •
          (cr true * cr false + an false * an true)) := by
  have h1 := ((hΨ.cr_mul true).mul (hΨ.an_mul true)).add ((hΨ.an_mul false).mul (hΨ.cr_mul false))
  have h2 := ((hΨ.an_mul false).mul (hΨ.an_mul true)).add ((hΨ.cr_mul true).mul (hΨ.cr_mul false))
  convert (h1.ofReal_smul A).add (h2.ofReal_smul B) using 1
  simp only [Bool.not_true, Bool.not_false, sub_mul, mul_sub, smul_mul_smul_comm]
  push_cast
  module

/-- **The transformation preserves the charge** `n^a - n^b`: the image of an occupation state has
only components with the same charge. -/
theorem apply_eq_zero (hΨ : IsBogoliubov c s Ψ) (h : c ^ 2 - s ^ 2 = 1) {n m : Bool → ℕ}
    (hnm : (n true : ℤ) - n false ≠ m true - m false) : Ψ (Finsupp.single m 1) n = 0 := by
  have h5 : (c : ℂ) * c - s * s = 1 := by exact_mod_cast (by linarith : c * c - s * s = 1)
  have h1 : Intertwines (fockL2 Bool) Ψ (cr true * an true - an false * cr false)
      (cr true * an true - an false * cr false) := by
    convert ((hΨ.cr_mul true).mul (hΨ.an_mul true)).add
      (((hΨ.an_mul false).mul (hΨ.cr_mul false)).ofReal_smul (-1)) using 1
    · push_cast
      module
    · conv_lhs => rw [← one_smul ℂ (cr true * an true - an false * cr false), ← h5]
      simp only [Bool.not_true, Bool.not_false, sub_mul, mul_sub, smul_mul_smul_comm]
      push_cast
      module
  have h2 : ∀ n : Bool → ℕ, (cr true * an true - an false * cr false) (Finsupp.single n 1) =
      (((n true : ℤ) - n false - 1 : ℤ) : ℂ) • (Finsupp.single n 1 : Fock Bool) := fun n ↦ by
    rw [cr_mul_an, an_mul_cr, num, LinearMap.sub_apply, diagEnd_single, diagEnd_single,
      ← Finsupp.single_sub, Finsupp.smul_single]
    congr 1
    push_cast
    simp only [smul_eq_mul]
    ring
  have h3 := h1 (Finsupp.single n 1) (Finsupp.single m 1)
  have h4 := inner_toL2_basis (Finsupp.basisSingleOne (R := ℂ)) n (Ψ (Finsupp.single m 1))
  rw [Finsupp.coe_basisSingleOne] at h4
  rw [h2, h2, map_smul, map_smul, inner_smul_left, inner_smul_right, h4, map_intCast,
    ← sub_eq_zero, ← sub_mul] at h3
  refine (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr fun h6 ↦ hnm ?_)
  have h7 : (n true : ℤ) - n false - 1 = m true - m false - 1 := by exact_mod_cast h6
  linarith

/-- Functions of the charge `n^a - n^b` commute with the transformation. -/
theorem diagEnd_charge (hΨ : IsBogoliubov c s Ψ) (h : c ^ 2 - s ^ 2 = 1) (g : ℤ → ℝ) :
    Intertwines (fockL2 Bool) Ψ (diagEnd fun n ↦ (g (n true - n false) : ℂ))
      (diagEnd fun n ↦ (g (n true - n false) : ℂ)) := by
  refine .of_basis Finsupp.basisSingleOne Finsupp.basisSingleOne fun n m ↦ ?_
  have h1 : ∀ n : Bool → ℕ, diagEnd (fun n ↦ (g (n true - n false) : ℂ))
      (Finsupp.basisSingleOne n) = (g (n true - n false) : ℂ) • Finsupp.basisSingleOne n :=
    fun n ↦ by simp [diagEnd_single]
  rw [h1, h1, map_smul, map_smul, inner_smul_left, inner_smul_right, inner_toL2_basis,
    Complex.conj_ofReal]
  by_cases h2 : (n true : ℤ) - n false = m true - m false
  · rw [h2]
  · rw [Finsupp.coe_basisSingleOne, hΨ.apply_eq_zero h h2, mul_zero, mul_zero]

/-- The unitary maps the square-summable functions supported on a set of charges to such
functions. -/
theorem apply_eq_zero_of_forall {U : ℓ²(Bool → ℕ, ℂ) ≃ₗᵢ[ℂ] ℓ²(Bool → ℕ, ℂ)}
    (hU : IsBogoliubov c s (U.toLinearIsometry.toLinearMap ∘ₗ fockL2 Bool))
    (h : c ^ 2 - s ^ 2 = 1) {y : ℓ²(Bool → ℕ, ℂ)} {n : Bool → ℕ}
    (hy : ∀ m : Bool → ℕ, (m true : ℤ) - m false = n true - n false → y m = 0) : U y n = 0 := by
  rw [← inner_toL2_basis (Finsupp.basisSingleOne (R := ℂ)) n (U y), ← U.symm.inner_map_map,
    U.symm_apply_apply, lp.inner_eq_tsum]
  refine (tsum_congr fun m ↦ ?_).trans tsum_zero
  by_cases hm : (m true : ℤ) - m false = n true - n false
  · rw [hy m hm, inner_zero_right]
  · have h1 : U.symm (toL2 (Finsupp.basisSingleOne (R := ℂ)) (Finsupp.basisSingleOne n)) m = 0 := by
      rw [← inner_toL2_basis (Finsupp.basisSingleOne (R := ℂ)) m, ← U.inner_map_map,
        U.apply_symm_apply, ← inner_conj_symm, inner_toL2_basis, map_eq_zero]
      rw [Finsupp.coe_basisSingleOne]
      exact hU.apply_eq_zero h (Ne.symm hm)
    rw [h1, inner_zero_left]

end IsBogoliubov

/-- The factor `((A - B) / (A + B))^{1/4}` by which the field is multiplied when the Bogoliubov
transformation removes the pair term of `A (a† a + b† b + 1) + B (a† b† + b a)`. -/
def fieldFactor (A B : ℝ) : ℝ := √√((A - B) / (A + B))

theorem fieldFactor_nonneg (A B : ℝ) : 0 ≤ fieldFactor A B := Real.sqrt_nonneg _

/-- **The parameters that remove the pair term**, for `|B| < A`. -/
theorem exists_bogoliubov_parameters {A B : ℝ} (h : |B| < A) :
    ∃ c s : ℝ, c ^ 2 - s ^ 2 = 1 ∧ c - s = fieldFactor A B ∧
      (c ^ 2 + s ^ 2) * A - 2 * c * s * B = √(A ^ 2 - B ^ 2) ∧
        (c ^ 2 + s ^ 2) * B - 2 * c * s * A = 0 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have hm : 0 < A - B := by linarith
  have hp : 0 < A + B := by linarith
  set ρ := √((A - B) / (A + B)) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr (div_pos hm hp)
  have hρ2 : ρ ^ 2 * (A + B) = A - B := by
    rw [hρ, Real.sq_sqrt (div_pos hm hp).le, div_mul_cancel₀ _ hp.ne']
  have hσ0 : 0 < fieldFactor A B := Real.sqrt_pos.mpr hρ0
  have hσ2 : fieldFactor A B ^ 2 = ρ := Real.sq_sqrt hρ0.le
  set σ := fieldFactor A B
  have h3 : √(A ^ 2 - B ^ 2) = (A + B) * ρ := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by nlinarith) (by positivity)]
    linear_combination -(A + B) * hρ2
  have h4 : ((σ⁻¹ + σ) / 2) ^ 2 + ((σ⁻¹ - σ) / 2) ^ 2 = (ρ⁻¹ + ρ) / 2 := by
    rw [← hσ2]; ring
  have h5 : 2 * ((σ⁻¹ + σ) / 2) * ((σ⁻¹ - σ) / 2) = (ρ⁻¹ - ρ) / 2 := by
    rw [← hσ2]; ring
  refine ⟨(σ⁻¹ + σ) / 2, (σ⁻¹ - σ) / 2, ?_, by ring, ?_, ?_⟩
  · field_simp
    ring
  · rw [h4, h5, h3]
    field_simp
    linear_combination -hρ2
  · rw [h4, h5]
    field_simp
    linear_combination hρ2

end Unitary

end Boson

end LGT

end
