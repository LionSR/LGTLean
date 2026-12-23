/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FinsuppOperator
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bosonic modes

The Fock space of finitely many bosonic modes `i : ι` has the basis `|n⟩` of occupation numbers
`n : ι → ℕ`; it is realized as `(ι → ℕ) →₀ ℂ`. The creation and annihilation operators act by
`a†_i |n⟩ = √(n_i + 1) |n + e_i⟩` and `a_i |n⟩ = √n_i |n - e_i⟩`. This file proves the canonical
commutation relations and how functions of the occupation numbers move past `a_i` and `a†_i`.

These are the oscillators of the Schwinger representation and of the prepotential formulation
of `SU(2)` lattice gauge theory (Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 2056–2150).

## Main definitions

* `LGT.Boson.cr`, `LGT.Boson.an` — creation and annihilation operators.
* `LGT.Boson.num` — the number operator of a mode.

## Main results

* `LGT.Boson.cr_mul_an`, `LGT.Boson.an_mul_cr` — `a†_i a_i = n_i` and `a_i a†_i = n_i + 1`.
* `LGT.Boson.an_mul_cr_of_ne`, `LGT.Boson.cr_mul_cr`, `LGT.Boson.an_mul_an` — the other
  commutation relations.
* `LGT.Boson.diagEnd_mul_cr`, `LGT.Boson.diagEnd_mul_an` — moving functions of the occupation
  numbers past `a†_i` and `a_i`.
-/

noncomputable section

namespace LGT

namespace Boson

variable {ι : Type*} [DecidableEq ι]

/-- The Fock space of the modes `ι`. -/
abbrev Fock (ι : Type*) := (ι → ℕ) →₀ ℂ

/-- `√x` as a complex number. -/
def sq (x : ℕ) : ℂ :=
  (Real.sqrt x : ℂ)

@[simp]
theorem sq_zero : sq 0 = 0 := by
  simp [sq]

theorem sq_mul_sq (x : ℕ) : sq x * sq x = x := by
  rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  push_cast
  rfl

theorem sq_ne_zero {x : ℕ} (hx : x ≠ 0) : sq x ≠ 0 := by
  intro h
  have := sq_mul_sq x
  rw [h, zero_mul] at this
  exact hx (by exact_mod_cast this.symm)

/-- The occupation of one mode, `e_i`. -/
def e (i : ι) : ι → ℕ :=
  Pi.single i 1

@[simp]
theorem e_self (i : ι) : e i i = 1 := by
  simp [e]

@[simp]
theorem e_of_ne {i j : ι} (h : j ≠ i) : e i j = 0 := by
  simp [e, h]

/-- The creation operator `a†_i |n⟩ = √(n_i + 1) |n + e_i⟩`. -/
def cr (i : ι) : Module.End ℂ (Fock ι) :=
  shiftEnd ℂ (· + e i) * diagEnd fun n ↦ sq (n i + 1)

/-- The annihilation operator `a_i |n⟩ = √n_i |n - e_i⟩`. -/
def an (i : ι) : Module.End ℂ (Fock ι) :=
  shiftEnd ℂ (· - e i) * diagEnd fun n ↦ sq (n i)

/-- The number operator of a mode. -/
def num (i : ι) : Module.End ℂ (Fock ι) :=
  diagEnd fun n ↦ (n i : ℂ)

theorem cr_single (i : ι) (n : ι → ℕ) (z : ℂ) :
    cr i (Finsupp.single n z) = Finsupp.single (n + e i) (sq (n i + 1) * z) := by
  simp only [cr, Module.End.mul_apply, diagEnd_single, shiftEnd_single]

theorem an_single (i : ι) (n : ι → ℕ) (z : ℂ) :
    an i (Finsupp.single n z) = Finsupp.single (n - e i) (sq (n i) * z) := by
  simp only [an, Module.End.mul_apply, diagEnd_single, shiftEnd_single]

theorem sub_e_add_e {i : ι} {n : ι → ℕ} (h : n i ≠ 0) : n - e i + e i = n := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [Pi.add_apply, Pi.sub_apply, e_self]
    omega
  · simp [hj]

theorem add_e_sub_e (i : ι) (n : ι → ℕ) : n + e i - e i = n := by
  funext j
  simp

theorem sub_e_apply_of_ne {i j : ι} (h : j ≠ i) (n : ι → ℕ) : (n - e i) j = n j := by
  simp [h]

theorem add_e_apply_of_ne {i j : ι} (h : j ≠ i) (n : ι → ℕ) : (n + e i) j = n j := by
  simp [h]

/-- `(a†_i φ)(n) = √n_i φ(n - e_i)`. -/
theorem cr_apply (i : ι) (φ : Fock ι) (n : ι → ℕ) :
    cr i φ n = sq (n i) * φ (n - e i) := by
  induction φ using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply, mul_add]
  | single m z =>
    classical
    rw [cr_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : m + e i = n
    · subst h
      simp [add_e_sub_e]
    · rw [ite_eq_right h]
      by_cases h0 : n i = 0
      · simp [h0]
      · rw [ite_eq_right, mul_zero]
        rintro rfl
        exact h (sub_e_add_e h0)

/-- `(a_i φ)(n) = √(n_i + 1) φ(n + e_i)`. -/
theorem an_apply (i : ι) (φ : Fock ι) (n : ι → ℕ) :
    an i φ n = sq (n i + 1) * φ (n + e i) := by
  induction φ using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply, mul_add]
  | single m z =>
    classical
    rw [an_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : m = n + e i
    · subst h
      simp [add_e_sub_e]
    · rw [ite_eq_right h, mul_zero]
      by_cases h0 : m i = 0
      · simp [h0]
      · rw [ite_eq_right]
        rintro rfl
        exact h (sub_e_add_e h0).symm

/-- `a†_i a_i = n_i`. -/
theorem cr_mul_an (i : ι) : cr i * an i = num i :=
  Finsupp.lhom_ext fun n z ↦ by
    rw [Module.End.mul_apply, an_single, cr_single, num, diagEnd_single]
    by_cases h : n i = 0
    · simp [h]
    · rw [sub_e_add_e h]
      congr 1
      have h1 : (n - e i) i + 1 = n i := by simp; omega
      rw [h1, ← mul_assoc, sq_mul_sq]

/-- `a_i a†_i = n_i + 1`. -/
theorem an_mul_cr (i : ι) : an i * cr i = diagEnd fun n ↦ (n i : ℂ) + 1 :=
  Finsupp.lhom_ext fun n z ↦ by
    rw [Module.End.mul_apply, cr_single, an_single, diagEnd_single, add_e_sub_e]
    congr 1
    simp only [Pi.add_apply, e_self]
    rw [← mul_assoc, sq_mul_sq]
    push_cast
    ring

/-- `a_j a†_i = a†_i a_j` for `i ≠ j`. -/
theorem an_mul_cr_of_ne {i j : ι} (h : i ≠ j) : an j * cr i = cr i * an j :=
  Finsupp.lhom_ext fun n z ↦ by
    simp only [Module.End.mul_apply, cr_single, an_single]
    by_cases hn : n j = 0
    · have : (n + e i) j = 0 := by rw [add_e_apply_of_ne (Ne.symm h)]; exact hn
      simp [hn, this]
    · have hl : n + e i - e j = n - e j + e i := by
        funext k
        by_cases hk : k = j
        · subst hk
          simp only [Pi.add_apply, Pi.sub_apply, e_self, e_of_ne (Ne.symm h)]
          omega
        · by_cases hk' : k = i
          · subst hk'
            simp [hk]
          · simp [hk, hk']
      rw [hl, add_e_apply_of_ne (Ne.symm h), sub_e_apply_of_ne h]
      congr 1
      ring

/-- `a†_i a†_j = a†_j a†_i`. -/
theorem cr_mul_cr (i j : ι) : cr i * cr j = cr j * cr i := by
  by_cases h : i = j
  · rw [h]
  refine Finsupp.lhom_ext fun n z ↦ ?_
  simp only [Module.End.mul_apply, cr_single]
  rw [add_e_apply_of_ne h, add_e_apply_of_ne (Ne.symm h), add_right_comm]
  congr 1
  ring

/-- `a_i a_j = a_j a_i`. -/
theorem an_mul_an (i j : ι) : an i * an j = an j * an i := by
  by_cases h : i = j
  · rw [h]
  refine Finsupp.lhom_ext fun n z ↦ ?_
  simp only [Module.End.mul_apply, an_single]
  have hl : n - e j - e i = n - e i - e j := by
    funext k
    simp only [Pi.sub_apply]
    omega
  rw [sub_e_apply_of_ne h, sub_e_apply_of_ne (Ne.symm h), hl]
  congr 1
  ring

/-- Moving a function of the occupation numbers past `a†_i`. -/
theorem diagEnd_mul_cr (f : (ι → ℕ) → ℂ) (i : ι) :
    diagEnd f * cr i = cr i * diagEnd (fun n ↦ f (n + e i)) :=
  Finsupp.lhom_ext fun n z ↦ by
    simp only [Module.End.mul_apply, cr_single, diagEnd_single]
    congr 1
    ring

/-- Moving a function of the occupation numbers past `a_i`. -/
theorem diagEnd_mul_an (f : (ι → ℕ) → ℂ) (i : ι) :
    diagEnd f * an i = an i * diagEnd (fun n ↦ f (n - e i)) :=
  Finsupp.lhom_ext fun n z ↦ by
    simp only [Module.End.mul_apply, an_single, diagEnd_single]
    congr 1
    ring

omit [DecidableEq ι] in
theorem diagEnd_add (f g : (ι → ℕ) → ℂ) : diagEnd (f + g) = diagEnd f + diagEnd g :=
  Finsupp.lhom_ext fun n z ↦ by
    simp [diagEnd_single, add_mul, Finsupp.single_add]

/-- `a_j a†_i - a†_i a_j = δ_{ij}`. -/
theorem an_mul_cr_sub_cr_mul_an (i j : ι) :
    an j * cr i - cr i * an j = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl, an_mul_cr, cr_mul_an, num, ← sub_eq_zero, sub_sub, ← diagEnd_one,
      ← diagEnd_add, sub_eq_zero]
    rfl
  · rw [ite_eq_right h, an_mul_cr_of_ne h, sub_self]

/-- `[a†_p a_q, a†_r] = δ_{qr} a†_p`. -/
theorem crAn_mul_cr_sub (p q r : ι) :
    cr p * an q * cr r - cr r * (cr p * an q) = if q = r then cr p else 0 := by
  have h := an_mul_cr_sub_cr_mul_an r q
  have h' : an q * cr r = cr r * an q + if r = q then 1 else 0 := by rw [← h]; abel
  rw [mul_assoc, h', mul_add, ← mul_assoc, ← mul_assoc, cr_mul_cr p r]
  by_cases hqr : q = r
  · subst hqr
    simp
  · simp [hqr, Ne.symm hqr]

/-- `[a†_p a_q, a_r] = -δ_{pr} a_q`. -/
theorem crAn_mul_an_sub (p q r : ι) :
    cr p * an q * an r - an r * (cr p * an q) = if p = r then -an q else 0 := by
  have h := an_mul_cr_sub_cr_mul_an p r
  have h' : an r * cr p = cr p * an r + if p = r then 1 else 0 := by rw [← h]; abel
  rw [← mul_assoc, h', add_mul, mul_assoc, an_mul_an q r, ← mul_assoc]
  split_ifs <;> simp

/-- A function of the occupation numbers that `a†_p a_q` does not change commutes with it. -/
theorem diagEnd_mul_crAn (f : (ι → ℕ) → ℂ) (p q : ι)
    (hf : ∀ n : ι → ℕ, n q ≠ 0 → f (n - e q + e p) = f n) :
    diagEnd f * (cr p * an q) = cr p * an q * diagEnd f :=
  Finsupp.lhom_ext fun n z ↦ by
    simp only [Module.End.mul_apply, an_single, cr_single, diagEnd_single]
    by_cases h : n q = 0
    · simp [h]
    · rw [hf n h]
      ring_nf

section Bilinear

variable {κ : Type*} [Fintype κ]

/-- The bilinear `Σ_{ij} M_{ij} a†_{f i} a_{f j}` of the modes `f i`; for `M = σ_α / 2` these are
the generators of the Schwinger representation. -/
def bilin (f : κ → ι) (M : Matrix κ κ ℂ) : Module.End ℂ (Fock ι) :=
  ∑ i, ∑ j, M i j • (cr (f i) * an (f j))

theorem bilin_comm (f : κ → ι) (M : Matrix κ κ ℂ) (X : Module.End ℂ (Fock ι)) :
    bilin f M * X - X * bilin f M =
      ∑ i, ∑ j, M i j • (cr (f i) * an (f j) * X - X * (cr (f i) * an (f j))) := by
  simp only [bilin, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← Finset.sum_sub_distrib, smul_sub]

/-- `[B(M), a†_{f k}] = Σ_i M_{ik} a†_{f i}`. -/
theorem bilin_comm_cr {f : κ → ι} (hf : Function.Injective f) (M : Matrix κ κ ℂ) (k : κ) :
    bilin f M * cr (f k) - cr (f k) * bilin f M = ∑ i, M i k • cr (f i) := by
  classical
  rw [bilin_comm]
  simp only [crAn_mul_cr_sub, hf.eq_iff, smul_ite, smul_zero]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- `[B(M), a_{f k}] = -Σ_j M_{kj} a_{f j}`. -/
theorem bilin_comm_an {f : κ → ι} (hf : Function.Injective f) (M : Matrix κ κ ℂ) (k : κ) :
    bilin f M * an (f k) - an (f k) * bilin f M = -∑ j, M k j • an (f j) := by
  classical
  rw [bilin_comm]
  simp only [crAn_mul_an_sub, hf.eq_iff, smul_ite, smul_zero, smul_neg]
  rw [Finset.sum_eq_single k (fun i _ hi ↦ by simp [hi]) (by simp)]
  simp [Finset.sum_neg_distrib]

/-- `B(M)` commutes with `a†_r` for a mode `r` not among the `f i`. -/
theorem bilin_comm_cr_other (f : κ → ι) (M : Matrix κ κ ℂ) {r : ι} (hr : ∀ i, f i ≠ r) :
    bilin f M * cr r - cr r * bilin f M = 0 := by
  rw [bilin_comm]
  simp [crAn_mul_cr_sub, hr]

/-- `B(M)` commutes with `a_r` for a mode `r` not among the `f i`. -/
theorem bilin_comm_an_other (f : κ → ι) (M : Matrix κ κ ℂ) {r : ι} (hr : ∀ i, f i ≠ r) :
    bilin f M * an r - an r * bilin f M = 0 := by
  rw [bilin_comm]
  simp [crAn_mul_an_sub, hr]

/-- `B(M)` commutes with every function of the occupation numbers that its terms preserve. -/
theorem bilin_comm_diagEnd (f : κ → ι) (M : Matrix κ κ ℂ) (g : (ι → ℕ) → ℂ)
    (hg : ∀ i j (n : ι → ℕ), n (f j) ≠ 0 → g (n - e (f j) + e (f i)) = g n) :
    bilin f M * diagEnd g - diagEnd g * bilin f M = 0 := by
  rw [bilin_comm]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [diagEnd_mul_crAn g _ _ (hg i j), sub_self, smul_zero]

end Bilinear

end Boson

end LGT

end
