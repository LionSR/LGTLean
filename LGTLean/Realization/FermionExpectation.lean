/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.TensorNetwork.SiteExpectations
import LGTLean.Realization.FermionFockHilbert
import LGTLean.Realization.FermionFockModes
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Trace

/-!
# The partial trace over one fermion mode

The average over the mode `a` of an operator `X` on a fermionic Fock space is

`ε_a(X) = ½ (c†_a c_a X c†_a c_a + c_a c†_a X c_a c†_a + c†_a X c_a + c_a X c†_a)`

(`LGT.FermionFock.modeAverage`). It is the conditional expectation onto the operators that commute
with `c_a` and `c†_a` (`LGT.FermionFock.modeAverage_eq_self_iff`): the normalized partial trace over
the mode, with the signs of the fermions taken care of by the formula, so that no order of the
modes is chosen. The averages over different modes commute, they preserve the trace
(`LGT.FermionFock.trace_modeAverage`), and together they are commuting conditional expectations in
the sense of `ManyBody.SiteExpectations` (`LGT.FermionFock.modeExpectations`). The even operators of
a set `S` of modes are supported on `S`.

The file also records that the adjoint, for the inner product of the Fock space, preserves the
operators and the even operators of a set of modes.

This file mentions no gauge theory; it belongs in QICLean, with the Fock space.

Source: the partial traces over fermionic modes in Zohar, Wahl, Burrello and Cirac,
arXiv:1607.08115, `SU2PEPS.tex`, `transfer` (lines 1229–1233).
-/

open Matrix ManyBody
open scoped InnerProductSpace

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [DecidableEq n]

/-! ### The average over one mode -/

/-- The operators `c†c`, `cc†`, `c†`, `c` of a mode, whose products with their adjoints sum to
two. -/
private def krausOp (a : n) : Fin 4 → Module.End ℂ (Fock n) :=
  ![cdag a * c a, c a * cdag a, cdag a, c a]

private def krausAdj (a : n) : Fin 4 → Module.End ℂ (Fock n) :=
  ![cdag a * c a, c a * cdag a, c a, cdag a]

/-- **The average over the mode `a`**,
`½ (c†_a c_a X c†_a c_a + c_a c†_a X c_a c†_a + c†_a X c_a + c_a X c†_a)`. -/
def modeAverage (a : n) : Module.End ℂ (Module.End ℂ (Fock n)) :=
  (2⁻¹ : ℂ) • (LinearMap.mulLeftRight ℂ (cdag a * c a, cdag a * c a) +
    LinearMap.mulLeftRight ℂ (c a * cdag a, c a * cdag a) +
    LinearMap.mulLeftRight ℂ (cdag a, c a) + LinearMap.mulLeftRight ℂ (c a, cdag a))

theorem modeAverage_apply (a : n) (X : Module.End ℂ (Fock n)) :
    modeAverage a X = (2⁻¹ : ℂ) • (cdag a * c a * X * (cdag a * c a) +
      c a * cdag a * X * (c a * cdag a) + cdag a * X * c a + c a * X * cdag a) :=
  rfl

private theorem modeAverage_eq_sum (a : n) (X : Module.End ℂ (Fock n)) :
    modeAverage a X = (2⁻¹ : ℂ) • ∑ i, krausOp a i * X * krausAdj a i := by
  simp [modeAverage_apply, krausOp, krausAdj, Fin.sum_univ_four]

private theorem cdag_c_cdag (a : n) : cdag a * c a * cdag a = cdag a := by
  have h := c_cdag_self a
  rw [mul_assoc, eq_sub_of_add_eq h, mul_sub, mul_one, ← mul_assoc, cdag_mul_self, zero_mul,
    sub_zero]

private theorem c_cdag_c (a : n) : c a * cdag a * c a = c a := by
  have h := c_cdag_self a
  rw [eq_sub_of_add_eq h, sub_mul, one_mul, mul_assoc, c_mul_self, mul_zero, sub_zero]

/-- The average over a mode commutes with the annihilation operator of the mode. -/
theorem commute_c_modeAverage (a : n) (X : Module.End ℂ (Fock n)) :
    Commute (c a) (modeAverage a X) := by
  have hc := c_mul_self a
  have hd := cdag_mul_self a
  have h1 := cdag_c_cdag a
  have h2 := c_cdag_c a
  rw [modeAverage_apply]
  refine Commute.smul_right ?_ _
  change c a * _ = _ * c a
  have e1 : c a * (cdag a * c a * X * (cdag a * c a)) = c a * X * cdag a * c a := by
    simp only [← mul_assoc]
    rw [h2]
  have e2 : c a * (c a * cdag a * X * (c a * cdag a)) = 0 := by
    simp only [← mul_assoc]
    simp [hc]
  have e3 : c a * (cdag a * X * c a) = c a * cdag a * X * c a := by simp only [← mul_assoc]
  have e4 : c a * (c a * X * cdag a) = 0 := by
    simp only [← mul_assoc]
    simp [hc]
  have e5 : cdag a * c a * X * (cdag a * c a) * c a = 0 := by
    rw [mul_assoc _ (cdag a * c a), mul_assoc (cdag a) (c a) (c a), hc, mul_zero, mul_zero]
  have e6 : c a * cdag a * X * (c a * cdag a) * c a = c a * cdag a * X * c a := by
    rw [mul_assoc _ (c a * cdag a), h2]
  have e7 : cdag a * X * c a * c a = 0 := by rw [mul_assoc, hc, mul_zero]
  rw [mul_add, mul_add, mul_add, add_mul, add_mul, add_mul, e1, e2, e3, e4, e5, e6, e7]
  abel

/-- The average over a mode commutes with the creation operator of the mode. -/
theorem commute_cdag_modeAverage (a : n) (X : Module.End ℂ (Fock n)) :
    Commute (cdag a) (modeAverage a X) := by
  have hc := c_mul_self a
  have hd := cdag_mul_self a
  have h1 := cdag_c_cdag a
  have h2 := c_cdag_c a
  rw [modeAverage_apply]
  refine Commute.smul_right ?_ _
  change cdag a * _ = _ * cdag a
  have e1 : cdag a * (cdag a * c a * X * (cdag a * c a)) = 0 := by
    simp only [← mul_assoc]
    simp [hd]
  have e2 : cdag a * (c a * cdag a * X * (c a * cdag a)) = cdag a * X * c a * cdag a := by
    simp only [← mul_assoc]
    rw [h1]
  have e3 : cdag a * (cdag a * X * c a) = 0 := by
    simp only [← mul_assoc]
    simp [hd]
  have e4 : cdag a * (c a * X * cdag a) = cdag a * c a * X * cdag a := by simp only [← mul_assoc]
  have e5 : cdag a * c a * X * (cdag a * c a) * cdag a = cdag a * c a * X * cdag a := by
    rw [mul_assoc _ (cdag a * c a), h1]
  have e6 : c a * cdag a * X * (c a * cdag a) * cdag a = 0 := by
    rw [mul_assoc _ (c a * cdag a), mul_assoc (c a) (cdag a) (cdag a), hd, mul_zero, mul_zero]
  have e8 : c a * X * cdag a * cdag a = 0 := by rw [mul_assoc, hd, mul_zero]
  rw [mul_add, mul_add, mul_add, add_mul, add_mul, add_mul, e1, e2, e3, e4, e5, e6, e8]
  abel

private theorem sum_krausOp_mul (a : n) : ∑ i, krausOp a i * krausAdj a i = 2 := by
  have h1 : cdag a * c a * (cdag a * c a) = cdag a * c a := by
    rw [← mul_assoc, cdag_c_cdag]
  have h2 : c a * cdag a * (c a * cdag a) = c a * cdag a := by
    rw [← mul_assoc, c_cdag_c]
  simp only [Fin.sum_univ_four, krausOp, krausAdj, Matrix.cons_val, h1, h2]
  rw [add_comm (cdag a * c a), c_cdag_self, add_assoc, add_comm (cdag a * c a), c_cdag_self,
    one_add_one_eq_two]

private theorem sum_krausAdj_mul (a : n) : ∑ i, krausAdj a i * krausOp a i = 2 := by
  have h1 : cdag a * c a * (cdag a * c a) = cdag a * c a := by
    rw [← mul_assoc, cdag_c_cdag]
  have h2 : c a * cdag a * (c a * cdag a) = c a * cdag a := by
    rw [← mul_assoc, c_cdag_c]
  simp only [Fin.sum_univ_four, krausOp, krausAdj, Matrix.cons_val, h1, h2]
  rw [add_comm (cdag a * c a), c_cdag_self, add_assoc, c_cdag_self, one_add_one_eq_two]

/-- An operator that commutes with `c_a` and `c†_a` can be taken out of the average on the left. -/
private theorem modeAverage_mul_left {a : n} {Z : Module.End ℂ (Fock n)} (h1 : Commute (c a) Z)
    (h2 : Commute (cdag a) Z) (X : Module.End ℂ (Fock n)) :
    modeAverage a (Z * X) = Z * modeAverage a X := by
  have h : ∀ i, Commute (krausOp a i) Z := fun i ↦ by
    fin_cases i
    exacts [h2.mul_left h1, h1.mul_left h2, h2, h1]
  simp only [modeAverage_eq_sum, mul_smul_comm, Finset.mul_sum, ← mul_assoc, (h _).eq]

private theorem modeAverage_mul_right {a : n} {Z : Module.End ℂ (Fock n)} (h1 : Commute (c a) Z)
    (h2 : Commute (cdag a) Z) (X : Module.End ℂ (Fock n)) :
    modeAverage a (X * Z) = modeAverage a X * Z := by
  have h : ∀ i, Commute Z (krausAdj a i) := fun i ↦ by
    fin_cases i
    exacts [(h2.mul_left h1).symm, (h1.mul_left h2).symm, h1.symm, h2.symm]
  simp only [modeAverage_eq_sum, smul_mul_assoc, Finset.sum_mul, mul_assoc, (h _).eq]

private theorem modeAverage_one (a : n) : modeAverage a (1 : Module.End ℂ (Fock n)) = 1 := by
  rw [modeAverage_eq_sum]
  simp only [mul_one, sum_krausOp_mul]
  rw [show (2 : Module.End ℂ (Fock n)) = (2 : ℂ) • 1 by rw [two_smul, one_add_one_eq_two],
    smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- **The average over a mode fixes exactly the operators that commute with `c_a` and `c†_a`.** -/
theorem modeAverage_eq_self_iff {a : n} {X : Module.End ℂ (Fock n)} :
    modeAverage a X = X ↔ Commute (c a) X ∧ Commute (cdag a) X := by
  constructor
  · intro h
    rw [← h]
    exact ⟨commute_c_modeAverage a X, commute_cdag_modeAverage a X⟩
  · rintro ⟨h1, h2⟩
    simpa [modeAverage_one] using modeAverage_mul_left h1 h2 1

private theorem neg_mul_neg_mul {A : Type*} [Ring A] {K L K' L' : A} (X : A)
    (h : (K * L = L * K ∧ L' * K' = K' * L') ∨ (K * L = -(L * K) ∧ L' * K' = -(K' * L'))) :
    K * (L * X * L') * K' = L * (K * X * K') * L' := by
  have e1 : K * (L * X * L') * K' = K * L * X * (L' * K') := by simp only [mul_assoc]
  have e2 : L * (K * X * K') * L' = L * K * X * (K' * L') := by simp only [mul_assoc]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [e1, e2, h1, h2]
  simp only [neg_mul, mul_neg, neg_neg]

/-- **The averages over different modes commute.** -/
theorem commute_modeAverage (a b : n) : Commute (modeAverage a) (modeAverage b) := by
  by_cases hab : a = b
  · rw [hab]
  have cc : c a * c b = -(c b * c a) := eq_neg_of_add_eq_zero_left (c_c a b)
  have dd : cdag a * cdag b = -(cdag b * cdag a) := eq_neg_of_add_eq_zero_left (cdag_cdag a b)
  have cd : c a * cdag b = -(cdag b * c a) :=
    eq_neg_of_add_eq_zero_left (c_cdag_of_ne hab)
  have dc : cdag a * c b = -(c b * cdag a) := by
    rw [eq_neg_of_add_eq_zero_left (c_cdag_of_ne (Ne.symm hab)), neg_neg]
  -- the even operators of one mode commute with the operators of the other
  have ev : ∀ {x y z : Module.End ℂ (Fock n)}, x * z = -(z * x) → y * z = -(z * y) →
      Commute (x * y) z := fun {x y z} hx hy ↦ by
    change x * y * z = z * (x * y)
    rw [mul_assoc, hy, mul_neg, ← mul_assoc, hx, neg_mul, neg_neg, mul_assoc]
  have ev' : ∀ {x y z : Module.End ℂ (Fock n)}, z * x = -(x * z) → z * y = -(y * z) →
      Commute z (x * y) := fun {x y z} hx hy ↦ by
    refine (ev ?_ ?_).symm
    · rw [hx, neg_neg]
    · rw [hy, neg_neg]
  have h1 : ∀ i j, (krausOp a i * krausOp b j = krausOp b j * krausOp a i ∧
        krausAdj b j * krausAdj a i = krausAdj a i * krausAdj b j) ∨
      (krausOp a i * krausOp b j = -(krausOp b j * krausOp a i) ∧
        krausAdj b j * krausAdj a i = -(krausAdj a i * krausAdj b j)) := by
    have dc' : c b * cdag a = -(cdag a * c b) := by rw [dc, neg_neg]
    have cd' : cdag b * c a = -(c a * cdag b) := by rw [cd, neg_neg]
    have cc' : c b * c a = -(c a * c b) := by rw [cc, neg_neg]
    have dd' : cdag b * cdag a = -(cdag a * cdag b) := by rw [dd, neg_neg]
    intro i j
    fin_cases i <;> fin_cases j
    all_goals simp only [krausOp, krausAdj, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val]
    · exact .inl ⟨((ev dd cd).mul_right (ev dc cc)).eq, ((ev dd cd).mul_right (ev dc cc)).eq.symm⟩
    · exact .inl ⟨((ev dc cc).mul_right (ev dd cd)).eq, ((ev dc cc).mul_right (ev dd cd)).eq.symm⟩
    · exact .inl ⟨(ev dd cd).eq, (ev dc cc).eq.symm⟩
    · exact .inl ⟨(ev dc cc).eq, (ev dd cd).eq.symm⟩
    · exact .inl ⟨((ev cd dd).mul_right (ev cc dc)).eq, ((ev cd dd).mul_right (ev cc dc)).eq.symm⟩
    · exact .inl ⟨((ev cc dc).mul_right (ev cd dd)).eq, ((ev cc dc).mul_right (ev cd dd)).eq.symm⟩
    · exact .inl ⟨(ev cd dd).eq, (ev cc dc).eq.symm⟩
    · exact .inl ⟨(ev cc dc).eq, (ev cd dd).eq.symm⟩
    · exact .inl ⟨(ev' dd dc).eq, (ev' cd cc).eq.symm⟩
    · exact .inl ⟨(ev' dc dd).eq, (ev' cc cd).eq.symm⟩
    · exact .inr ⟨dd, cc'⟩
    · exact .inr ⟨dc, cd'⟩
    · exact .inl ⟨(ev' cd cc).eq, (ev' dd dc).eq.symm⟩
    · exact .inl ⟨(ev' cc cd).eq, (ev' dc dd).eq.symm⟩
    · exact .inr ⟨cd, dc'⟩
    · exact .inr ⟨cc, dd'⟩
  refine LinearMap.ext fun X ↦ ?_
  simp only [mul_apply_eq_comp, modeAverage_eq_sum, mul_smul_comm, smul_mul_assoc, Finset.mul_sum,
    Finset.sum_mul]
  rw [← Finset.smul_sum, ← Finset.smul_sum, Finset.sum_comm]
  refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_))
  exact neg_mul_neg_mul X (h1 i j)

variable (n) in
/-- **The averages over the modes of a Fock space as commuting conditional expectations.** -/
def modeExpectations : SiteExpectations ℂ n (Module.End ℂ (Fock n)) where
  single := modeAverage
  single_one := modeAverage_one
  single_single a X := modeAverage_eq_self_iff.mpr
    ⟨commute_c_modeAverage a X, commute_cdag_modeAverage a X⟩
  commute_single := commute_modeAverage
  single_mul_left _ _ X h :=
    modeAverage_mul_left (modeAverage_eq_self_iff.mp h).1 (modeAverage_eq_self_iff.mp h).2 X
  single_mul_right _ _ X h :=
    modeAverage_mul_right (modeAverage_eq_self_iff.mp h).1 (modeAverage_eq_self_iff.mp h).2 X

/-- An operator is supported on the modes `S` exactly if it commutes with `c_a` and `c†_a` for
every other mode. -/
theorem mem_supported_modeExpectations_iff {S : Set n} {X : Module.End ℂ (Fock n)} :
    X ∈ (modeExpectations n).supported S ↔ ∀ a ∉ S, Commute (c a) X ∧ Commute (cdag a) X :=
  forall₂_congr fun _ _ ↦ modeAverage_eq_self_iff

/-- **The even operators of a set of modes are supported on the set.** -/
theorem evenModeAlgebra_le_supported (S : Set n) :
    evenModeAlgebra S ≤ (modeExpectations n).supported S := fun X hX ↦ by
  refine mem_supported_modeExpectations_iff.mpr fun a ha ↦ ?_
  have hd : Disjoint S {a} := Set.disjoint_singleton_right.mpr ha
  exact ⟨(commute_of_mem_evenModeAlgebra hd hX (c_mem_modeAlgebra rfl)).symm,
    (commute_of_mem_evenModeAlgebra hd hX (cdag_mem_modeAlgebra rfl)).symm⟩

/-- **The average over a mode preserves the trace.** -/
theorem trace_modeAverage (a : n) (X : Module.End ℂ (Fock n)) :
    LinearMap.trace ℂ _ (modeAverage a X) = LinearMap.trace ℂ _ X := by
  have h : ∀ i, LinearMap.trace ℂ _ (krausOp a i * X * krausAdj a i) =
      LinearMap.trace ℂ _ (krausAdj a i * krausOp a i * X) := fun i ↦ by
    rw [LinearMap.trace_mul_comm, mul_assoc, ← mul_assoc]
  rw [modeAverage_eq_sum, map_smul, map_sum]
  simp only [h]
  rw [← map_sum, ← Finset.sum_mul, sum_krausAdj_mul, two_mul, map_add, ← two_smul ℂ, smul_smul]
  norm_num

/-! ### Adjoints -/

section Adjoint

variable [Fintype n]

open scoped FermionFock

omit [DecidableEq n] in
theorem star_eq_of_fockInner {A B : Module.End ℂ (Fock n)}
    (h : ∀ u v, fockInner n (A u) v = fockInner n u (B v)) : star A = B := by
  rw [LinearMap.star_eq_adjoint]
  exact ((LinearMap.eq_adjoint_iff B A).mpr fun u v ↦ by
    rw [inner_eq_fockInner, inner_eq_fockInner, ← star_fockInner, ← h, star_fockInner]).symm

@[simp]
theorem star_cdag (a : n) : star (cdag a : Module.End ℂ (Fock n)) = c a :=
  star_eq_of_fockInner fun u v ↦ fockInner_cdag_left a u v

@[simp]
theorem star_c (a : n) : star (c a : Module.End ℂ (Fock n)) = cdag a := by
  rw [← star_cdag, star_star]

omit [DecidableEq n] in
@[simp]
theorem star_parity : star (parity : Module.End ℂ (Fock n)) = parity :=
  star_eq_of_fockInner fun u v ↦ fockInner_parity_left u v

/-- `Λ(M)† = Λ(M†)`. -/
theorem star_secondQ (M : Matrix n n ℂ) :
    star (secondQ M : Module.End ℂ (Fock n)) = secondQ Mᴴ :=
  star_eq_of_fockInner fun u v ↦ fockInner_secondQ_left M u v

omit [DecidableEq n] in
/-- `⟨u, X v⟩ = ⟨X† u, v⟩`. -/
theorem fockInner_star_left (X : Module.End ℂ (Fock n)) (u v : Fock n) :
    fockInner n (star X u) v = fockInner n u (X v) := by
  rw [← inner_eq_fockInner, ← inner_eq_fockInner, LinearMap.star_eq_adjoint,
    LinearMap.adjoint_inner_left]

/-- The adjoint preserves the operators of a set of modes. -/
theorem star_mem_modeAlgebra {S : Set n} {X : Module.End ℂ (Fock n)} (hX : X ∈ modeAlgebra S) :
    star X ∈ modeAlgebra S := by
  induction hX using Algebra.adjoin_induction with
  | mem X hX =>
    rcases hX with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · rw [star_cdag]
      exact c_mem_modeAlgebra ha
    · rw [star_c]
      exact cdag_mem_modeAlgebra ha
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
    exact Subalgebra.smul_mem _ (one_mem _) _
  | add X Y _ _ hX hY =>
    rw [star_add]
    exact add_mem hX hY
  | mul X Y _ _ hX hY =>
    rw [star_mul]
    exact mul_mem hY hX

/-- The adjoint preserves the even operators of a set of modes. -/
theorem star_mem_evenModeAlgebra {S : Set n} {X : Module.End ℂ (Fock n)}
    (hX : X ∈ evenModeAlgebra S) : star X ∈ evenModeAlgebra S := by
  obtain ⟨h1, h2⟩ := mem_evenModeAlgebra_iff.mp hX
  refine mem_evenModeAlgebra_iff.mpr ⟨star_mem_modeAlgebra h1, ?_⟩
  have h := h2.star_star
  rwa [star_parity] at h

/-- **The vacuum expectation value as a trace**: `tr(X Ω) = ⟨1, X 1⟩` for the projector `Ω` onto the
vacuum. -/
theorem trace_mul_emptyProj_univ (X : Module.End ℂ (Fock n)) :
    LinearMap.trace ℂ _ (X * emptyProj Set.univ) = fockInner n 1 (X 1) := by
  have h : (emptyProj Set.univ : Module.End ℂ (Fock n)) =
      (fockInner n 1).smulRight (1 : Fock n) := by
    refine LinearMap.ext fun v ↦ ?_
    induction v using cdag_induction with
    | h1 => rw [emptyProj_vacuum, LinearMap.smulRight_apply, fockInner_one_one, one_smul]
    | hadd x y hx hy => rw [map_add, map_add, hx, hy]
    | hsmul z x hx => rw [map_smul, map_smul, hx]
    | hcdag a x _ =>
      rw [← mul_apply_eq_comp, emptyProj_mul_cdag (Set.mem_univ a), LinearMap.smulRight_apply,
        fockInner_one_cdag, zero_smul, LinearMap.zero_apply]
  have h' : X * (fockInner n 1).smulRight (1 : Fock n) = (fockInner n 1).smulRight (X 1) := by
    refine LinearMap.ext fun v ↦ ?_
    simp
  rw [h, h', LinearMap.trace_smulRight]

end Adjoint

end FermionFock

end LGT

end
