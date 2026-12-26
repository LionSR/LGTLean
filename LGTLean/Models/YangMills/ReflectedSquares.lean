/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ReflectedTrace

/-!
# The squares of a lattice with a reflection

A square with the links `e₁`, `e₂`, `e₃`, `e₄`, where the last two are run through backwards, gives
the operator `tr U₁ U₂ U₃† U₄†` (`LGT.YangMills.loopBox`), here below an energy cutoff. The same
square in the other orientation is `(e₄, e₃, e₂, e₁)`. For a lattice with a reflection this file
gives

* the mirror image of a square whose links keep their directions
  (`isReflected_loopBox_of_parallel`), and of one of which two opposite links are reversed
  (`isReflected_loopBox_of_flip`);
* the squares of the left and of the right half as operators of this half only
  (`halves_loopBox_left`, `halves_loopBox_right`);
* the squares through two cut links in the form `LGT.YangMills.LatticeReflection.squareBox` for
  which reflection positivity is proved, for both directions of the cut links
  (`halves_loopBox_cut`, `halves_loopBox_cut_dir`).
-/

open ManyBody Matrix LGT.RepFunctions LGT.FermionFock
open scoped Kronecker

noncomputable section

namespace LGT

namespace YangMills

open LatticeReflection

private theorem reverse_of_commute {R : Type*} [Monoid R] {a b c d : R} (hbc : Commute b c)
    (hbd : Commute b d) (hcd : Commute c d) : a * b * c * d = a * d * c * b := by
  rw [mul_assoc a b c, hbc.eq, mul_assoc, mul_assoc c b d, hbd.eq, ← mul_assoc c d b, hcd.eq,
    ← mul_assoc, ← mul_assoc]

private theorem reverse_four {R : Type*} [Monoid R] {a b c d : R} (hab : Commute a b)
    (hac : Commute a c) (had : Commute a d) (hbc : Commute b c) (hbd : Commute b d)
    (hcd : Commute c d) : a * b * c * d = d * c * b * a := by
  rw [reverse_of_commute hbc hbd hcd, mul_assoc, mul_assoc, ← mul_assoc d,
    ((had.mul_right hac).mul_right hab).eq]

private theorem isReflected_reverse_four {X : Type*} [Fintype X]
    {M a b c d a' b' c' d' : Matrix X X ℂ} (ha : IsReflected M a a') (hb : IsReflected M b b')
    (hc : IsReflected M c c') (hd : IsReflected M d d') (hab : Commute a' b') (hac : Commute a' c')
    (had : Commute a' d') (hbc : Commute b' c') (hbd : Commute b' d') (hcd : Commute c' d') :
    IsReflected M (a * b * c * d) (d' * c' * b' * a') := by
  classical
  rw [← reverse_four hab hac had hbc hbd hcd]
  exact ((ha.mul hb).mul hc).mul hd

private theorem isReflected_swap_four {X : Type*} [Fintype X]
    {M a b c d a' b' c' d' : Matrix X X ℂ} (ha : IsReflected M a a') (hb : IsReflected M b b')
    (hc : IsReflected M c c') (hd : IsReflected M d d') (hbc : Commute b' c')
    (hbd : Commute b' d') (hcd : Commute c' d') :
    IsReflected M (a * b * c * d) (a' * d' * c' * b') := by
  classical
  rw [← reverse_of_commute hbc hbd hcd]
  exact ((ha.mul hb).mul hc).mul hd

private theorem isReflected_swap_four' {X : Type*} [Fintype X]
    {M a b c d a' b' c' d' : Matrix X X ℂ} (ha : IsReflected M a a') (hb : IsReflected M b b')
    (hc : IsReflected M c c') (hd : IsReflected M d d') (hab : Commute a' b')
    (hac : Commute a' c') (hbc : Commute b' c') :
    IsReflected M (a * b * c * d) (c' * b' * a' * d') := by
  classical
  have h : c' * b' * a' = a' * b' * c' := by
    rw [mul_assoc, ← hab.eq, ← mul_assoc, ← hac.eq, mul_assoc, ← hbc.eq, mul_assoc]
  rw [h]
  exact ((ha.mul hb).mul hc).mul hd

private theorem isReflected_sum_four {n X : Type*} [Fintype n] [Fintype X] {M : Matrix X X ℂ}
    {F F' : n → n → n → n → Matrix X X ℂ} (h : ∀ i j k l, IsReflected M (F i j k l) (F' i j k l)) :
    IsReflected M (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) (∑ i, ∑ j, ∑ k, ∑ l, F' i j k l) :=
  .sum _ fun i _ ↦ .sum _ fun j _ ↦ .sum _ fun k _ ↦ .sum _ fun l _ ↦ h i j k l

private theorem sum_kron {ι X Y : Type*} (s : Finset ι) (f : ι → Matrix X X ℂ)
    (B : Matrix Y Y ℂ) : (∑ i ∈ s, f i) ⊗ₖ B = ∑ i ∈ s, f i ⊗ₖ B := by
  ext x y
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

private theorem kron_sum {ι X Y : Type*} (s : Finset ι) (f : ι → Matrix X X ℂ)
    (B : Matrix Y Y ℂ) : B ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, B ⊗ₖ f i := by
  ext x y
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

/-- The products of operators of the three parts in a square through the cut. -/
private theorem four_products {X K : Type*} [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K]
    (a b : Matrix X X ℂ) (k k' : Matrix K K ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ (k ⊗ₖ (1 : Matrix X X ℂ))) * (1 ⊗ₖ (1 ⊗ₖ b)) * (1 ⊗ₖ (k' ⊗ₖ 1)) *
        (a ⊗ₖ 1) = a ⊗ₖ ((k * k') ⊗ₖ b) ∧
      (a ⊗ₖ (1 : Matrix (K × X) (K × X) ℂ)) * ((1 : Matrix X X ℂ) ⊗ₖ (k ⊗ₖ (1 : Matrix X X ℂ))) *
        (1 ⊗ₖ (1 ⊗ₖ b)) * (1 ⊗ₖ (k' ⊗ₖ 1)) = a ⊗ₖ ((k * k') ⊗ₖ b) ∧
      ((1 : Matrix X X ℂ) ⊗ₖ (k ⊗ₖ (1 : Matrix X X ℂ))) * (a ⊗ₖ 1) * (1 ⊗ₖ (k' ⊗ₖ 1)) *
        (1 ⊗ₖ (1 ⊗ₖ b)) = a ⊗ₖ ((k * k') ⊗ₖ b) ∧
      ((1 : Matrix X X ℂ) ⊗ₖ ((1 : Matrix K K ℂ) ⊗ₖ b)) * (1 ⊗ₖ (k ⊗ₖ 1)) * (a ⊗ₖ 1) *
        (1 ⊗ₖ (k' ⊗ₖ 1)) = a ⊗ₖ ((k * k') ⊗ₖ b) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

private theorem sum_reindex_four {n M : Type*} [Fintype n] [AddCommMonoid M]
    (F : n → n → n → n → M) :
    (∑ i, ∑ j, ∑ k, ∑ l, F i l k j = ∑ i, ∑ j, ∑ k, ∑ l, F i j k l) ∧
      ∑ i, ∑ j, ∑ k, ∑ l, F j i l k = ∑ i, ∑ j, ∑ k, ∑ l, F i j k l := by
  constructor
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc _ = ∑ j, ∑ l, ∑ k, F i l k j := Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ l, ∑ j, ∑ k, F i l k j := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm

private theorem sum_perms {n M : Type*} [Fintype n] [AddCommMonoid M] (F : n → n → n → n → M) :
    (∑ i, ∑ j, ∑ k, ∑ l, F i j k l = ∑ i, ∑ l, ∑ j, ∑ k, F i j k l) ∧
      (∑ i, ∑ j, ∑ k, ∑ l, F i j k l = ∑ j, ∑ i, ∑ k, ∑ l, F i j k l) ∧
      (∑ i, ∑ j, ∑ k, ∑ l, F i j k l = ∑ k, ∑ j, ∑ l, ∑ i, F i j k l) ∧
      ∑ i, ∑ j, ∑ k, ∑ l, F i j k l = ∑ l, ∑ k, ∑ i, ∑ j, F i j k l := by
  have h1 : ∀ F : n → n → n → n → M, ∑ i, ∑ j, ∑ k, ∑ l, F i j k l =
      ∑ i, ∑ l, ∑ j, ∑ k, F i j k l := fun F ↦ Finset.sum_congr rfl fun i _ ↦ by
    calc _ = ∑ j, ∑ l, ∑ k, F i j k l := Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_comm
  refine ⟨h1 F, Finset.sum_comm, ?_, ?_⟩
  · calc _ = ∑ j, ∑ i, ∑ k, ∑ l, F i j k l := Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ i, ∑ l, F i j k l := Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ k, ∑ j, ∑ i, ∑ l, F i j k l := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  · calc _ = ∑ i, ∑ l, ∑ j, ∑ k, F i j k l := h1 F
      _ = ∑ l, ∑ i, ∑ j, ∑ k, F i j k l := Finset.sum_comm
      _ = ∑ l, ∑ i, ∑ k, ∑ j, F i j k l := Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm

private theorem sum_reindex_reverse {n M : Type*} [Fintype n] [AddCommMonoid M]
    (F : n → n → n → n → M) :
    ∑ i, ∑ j, ∑ k, ∑ l, F l k j i = ∑ i, ∑ j, ∑ k, ∑ l, F i j k l := by
  rw [(sum_perms fun i j k l ↦ F l k j i).2.2.2]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm

section Four

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ : Type*} [DecidableEq κ] (b : Module.Basis κ ℂ (Space D))
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} (ev : κ → ℝ) (r : ℝ) [Fintype {k // ev k ≤ r}]
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The link variable `U_{ij}` below the cutoff. -/
def upBox (V : Type*) [Fintype V] [DecidableEq V] (e : E) (i j : n) :
    Matrix ((V → Finset n) × (E → {k // ev k ≤ r})) ((V → Finset n) × (E → {k // ev k ≤ r})) ℂ :=
  linkPart ev r e (boxMatrix b (ev · ≤ r) (linkU D i j))

/-- The reversed link variable `(U†)_{ij}` below the cutoff. -/
def downBox (V : Type*) [Fintype V] [DecidableEq V] (e : E) (i j : n) :
    Matrix ((V → Finset n) × (E → {k // ev k ≤ r})) ((V → Finset n) × (E → {k // ev k ≤ r})) ℂ :=
  linkPart ev r e (boxMatrix b (ev · ≤ r) (linkUrev D i j))

/-- A summand of the trace of `U₁ U₂ U₃† U₄†`. -/
def fourTerm (V : Type*) [Fintype V] [DecidableEq V] (e₁ e₂ e₃ e₄ : E) (i j k l : n) :
    Matrix ((V → Finset n) × (E → {k // ev k ≤ r})) ((V → Finset n) × (E → {k // ev k ≤ r})) ℂ :=
  upBox b ev r V e₁ i j * upBox b ev r V e₂ j k * downBox b ev r V e₃ k l * downBox b ev r V e₄ l i

/-- **The trace of `U₁ U₂ U₃† U₄†`** below the cutoff. -/
def loopBox (V : Type*) [Fintype V] [DecidableEq V] (e₁ e₂ e₃ e₄ : E) :
    Matrix ((V → Finset n) × (E → {k // ev k ≤ r})) ((V → Finset n) × (E → {k // ev k ≤ r})) ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ l, fourTerm b ev r V e₁ e₂ e₃ e₄ i j k l

variable {b ev r}

/-- Operators of different links commute. -/
theorem commute_linkPart {e e' : E} (h : e ≠ e') (A B : Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ) :
    Commute (linkPart (V := V) (n := n) ev r e A) (linkPart ev r e' B) := by
  rw [linkPart, linkPart, Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul,
    piKronecker_mul, piKronecker_mul]
  refine congrArg _ (congrArg _ (funext fun x ↦ ?_))
  by_cases h1 : x = e
  · subst h1
    simp [h]
  · simp [h1]

theorem commute_upBox {e e' : E} (h : e ≠ e') (i j i' j' : n) :
    Commute (upBox b ev r V e i j) (upBox b ev r V e' i' j') ∧
      Commute (upBox b ev r V e i j) (downBox b ev r V e' i' j') ∧
      Commute (downBox b ev r V e i j) (upBox b ev r V e' i' j') ∧
      Commute (downBox b ev r V e i j) (downBox b ev r V e' i' j') :=
  ⟨commute_linkPart h _ _, commute_linkPart h _ _, commute_linkPart h _ _,
    commute_linkPart h _ _⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} (hT : IsColourBasis T)
  (hTh : ∀ a, (T a).val.IsHermitian) (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
  {rk : V → ℕ} {σ : E → Bool} {ζ : V → ℂ}

include hT hTh hev

/-- The mirror images of the link variables. -/
theorem isReflected_upBox (e : E) (i j : n) :
    IsReflected (mirrorHalfPhase b hU ev r rk σ ζ) (upBox b ev r V e i j)
        (if σ e then upBox b ev r V e j i else downBox b ev r V e j i) ∧
      IsReflected (mirrorHalfPhase b hU ev r rk σ ζ) (downBox b ev r V e i j)
        (if σ e then downBox b ev r V e j i else upBox b ev r V e j i) := by
  by_cases hσ : σ e = true
  · have h1 := isReflected_linkU (V := V) (hU := hU) (rk := rk) (r := r) (σ := σ) hT hTh hev e j i
    have h2 := isReflected_linkUrev (V := V) (hU := hU) (rk := rk) (r := r) (σ := σ) hT hTh hev
      e j i
    simp only [hσ, ite_true] at h1 h2 ⊢
    exact ⟨isReflected_linkPart_phase h1, isReflected_linkPart_phase h2⟩
  · have h1 := isReflected_linkUrev (V := V) (hU := hU) (rk := rk) (r := r) (σ := σ) hT hTh hev
      e j i
    have h2 := isReflected_linkU (V := V) (hU := hU) (rk := rk) (r := r) (σ := σ) hT hTh hev e j i
    simp only [hσ, ite_false, Bool.false_eq_true] at h1 h2 ⊢
    exact ⟨isReflected_linkPart_phase h1, isReflected_linkPart_phase h2⟩

/-- The mirror images of the link variables of a link that keeps its direction. -/
theorem isReflected_upBox_of_parallel {e : E} (he : σ e = false) (i j : n) :
    IsReflected (mirrorHalfPhase b hU ev r rk σ ζ) (upBox b ev r V e i j)
        (downBox b ev r V e j i) ∧
      IsReflected (mirrorHalfPhase b hU ev r rk σ ζ) (downBox b ev r V e i j)
        (upBox b ev r V e j i) := by
  have h := isReflected_upBox (V := V) (hU := hU) (rk := rk) (r := r) (σ := σ) (ζ := ζ) hT hTh hev
    e i j
  simpa only [he, Bool.false_eq_true, ite_false] using h

/-- The mirror images of the link variables of a link that is reversed. -/
theorem isReflected_upBox_of_flip {e : E} (he : σ e = true) (i j : n) :
    IsReflected (mirrorHalfPhase b hU ev r rk σ ζ) (upBox b ev r V e i j)
        (upBox b ev r V e j i) ∧
      IsReflected (mirrorHalfPhase b hU ev r rk σ ζ) (downBox b ev r V e i j)
        (downBox b ev r V e j i) := by
  have h := isReflected_upBox (V := V) (hU := hU) (rk := rk) (r := r) (σ := σ) (ζ := ζ) hT hTh hev
    e i j
  simpa only [he, ite_true] using h

/-- **The mirror image of a loop whose links keep their directions** is the reversed loop. -/
theorem isReflected_loopBox_of_parallel {e₁ e₂ e₃ e₄ : E} (h₁ : σ e₁ = false) (h₂ : σ e₂ = false)
    (h₃ : σ e₃ = false) (h₄ : σ e₄ = false) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄)
    (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄) (h34 : e₃ ≠ e₄) :
    IsReflected (mirrorHalfPhase b hU ev r rk σ ζ) (loopBox b ev r V e₁ e₂ e₃ e₄)
      (loopBox b ev r V e₄ e₃ e₂ e₁) := by
  have h : ∀ i j k l, IsReflected (mirrorHalfPhase b hU ev r rk σ ζ)
      (fourTerm b ev r V e₁ e₂ e₃ e₄ i j k l) (fourTerm b ev r V e₄ e₃ e₂ e₁ i l k j) := by
    intro i j k l
    have r1 := (isReflected_upBox_of_parallel (V := V) (hU := hU) (rk := rk) (r := r) (ζ := ζ)
      hT hTh hev h₁ i j).1
    have r2 := (isReflected_upBox_of_parallel (V := V) (hU := hU) (rk := rk) (r := r) (ζ := ζ)
      hT hTh hev h₂ j k).1
    have r3 := (isReflected_upBox_of_parallel (V := V) (hU := hU) (rk := rk) (r := r) (ζ := ζ)
      hT hTh hev h₃ k l).2
    have r4 := (isReflected_upBox_of_parallel (V := V) (hU := hU) (rk := rk) (r := r) (ζ := ζ)
      hT hTh hev h₄ l i).2
    exact isReflected_reverse_four r1 r2 r3 r4 (commute_linkPart h12 _ _) (commute_linkPart h13 _ _)
      (commute_linkPart h14 _ _) (commute_linkPart h23 _ _) (commute_linkPart h24 _ _)
      (commute_linkPart h34 _ _)
  have h1 := isReflected_sum_four h
  rwa [(sum_reindex_four (fourTerm b ev r V e₄ e₃ e₂ e₁)).1] at h1

/-- **The mirror image of a loop whose first and third links are reversed.** -/
theorem isReflected_loopBox_of_flip {e₁ e₂ e₃ e₄ : E} (h₁ : σ e₁ = true) (h₂ : σ e₂ = false)
    (h₃ : σ e₃ = true) (h₄ : σ e₄ = false) (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄) (h34 : e₃ ≠ e₄) :
    IsReflected (mirrorHalfPhase b hU ev r rk σ ζ) (loopBox b ev r V e₁ e₂ e₃ e₄)
      (loopBox b ev r V e₁ e₄ e₃ e₂) := by
  have h : ∀ i j k l, IsReflected (mirrorHalfPhase b hU ev r rk σ ζ)
      (fourTerm b ev r V e₁ e₂ e₃ e₄ i j k l) (fourTerm b ev r V e₁ e₄ e₃ e₂ j i l k) := by
    intro i j k l
    have r1 := (isReflected_upBox_of_flip (V := V) (hU := hU) (rk := rk) (r := r) (ζ := ζ)
      hT hTh hev h₁ i j).1
    have r2 := (isReflected_upBox_of_parallel (V := V) (hU := hU) (rk := rk) (r := r) (ζ := ζ)
      hT hTh hev h₂ j k).1
    have r3 := (isReflected_upBox_of_flip (V := V) (hU := hU) (rk := rk) (r := r) (ζ := ζ)
      hT hTh hev h₃ k l).2
    have r4 := (isReflected_upBox_of_parallel (V := V) (hU := hU) (rk := rk) (r := r) (ζ := ζ)
      hT hTh hev h₄ l i).2
    exact isReflected_swap_four r1 r2 r3 r4 (commute_linkPart h23 _ _) (commute_linkPart h24 _ _)
      (commute_linkPart h34 _ _)
  have h1 := isReflected_sum_four h
  rwa [(sum_reindex_four (fourTerm b ev r V e₁ e₄ e₃ e₂)).2] at h1

/-- **The mirror image of a loop whose second and fourth links are reversed.** -/
theorem isReflected_loopBox_of_flip' {e₁ e₂ e₃ e₄ : E} (h₁ : σ e₁ = false) (h₂ : σ e₂ = true)
    (h₃ : σ e₃ = false) (h₄ : σ e₄ = true) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    IsReflected (mirrorHalfPhase b hU ev r rk σ ζ) (loopBox b ev r V e₁ e₂ e₃ e₄)
      (loopBox b ev r V e₃ e₂ e₁ e₄) := by
  have h : ∀ i j k l, IsReflected (mirrorHalfPhase b hU ev r rk σ ζ)
      (fourTerm b ev r V e₁ e₂ e₃ e₄ i j k l) (fourTerm b ev r V e₃ e₂ e₁ e₄ l k j i) := by
    intro i j k l
    have r1 := (isReflected_upBox_of_parallel (V := V) (hU := hU) (rk := rk) (r := r) (ζ := ζ)
      hT hTh hev h₁ i j).1
    have r2 := (isReflected_upBox_of_flip (V := V) (hU := hU) (rk := rk) (r := r) (ζ := ζ)
      hT hTh hev h₂ j k).1
    have r3 := (isReflected_upBox_of_parallel (V := V) (hU := hU) (rk := rk) (r := r) (ζ := ζ)
      hT hTh hev h₃ k l).2
    have r4 := (isReflected_upBox_of_flip (V := V) (hU := hU) (rk := rk) (r := r) (ζ := ζ)
      hT hTh hev h₄ l i).2
    exact isReflected_swap_four' r1 r2 r3 r4 (commute_linkPart h12 _ _)
      (commute_linkPart h13 _ _) (commute_linkPart h23 _ _)
  have h1 := isReflected_sum_four h
  rwa [sum_reindex_reverse (fourTerm b ev r V e₃ e₂ e₁ e₄)] at h1

omit hT hTh hev [DecidableEq ι] [Fintype ι] in
/-- The loops preserve the number of fermions. -/
theorem commute_parity_loopBox (e₁ e₂ e₃ e₄ : E) :
    Commute (parityMatrix n V ⊗ₖ 1) (loopBox b ev r V e₁ e₂ e₃ e₄) := by
  have h : ∀ (e : E) (B : Matrix {k // ev k ≤ r} {k // ev k ≤ r} ℂ),
      Commute (parityMatrix n V ⊗ₖ 1) (linkPart (V := V) (n := n) ev r e B) := fun e B ↦ by
    rw [linkPart, Commute, SemiconjBy, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  exact Commute.sum_right _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦
    Commute.sum_right _ _ _ fun k _ ↦ Commute.sum_right _ _ _ fun l _ ↦
      (((h _ _).mul_right (h _ _)).mul_right (h _ _)).mul_right (h _ _)

end Four

/-! ### The squares in the two halves -/

section Halves

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ : Type*} [DecidableEq κ] {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {r : ℝ}
  [Fintype {k // ev k ≤ r}] {VT ET : Type*} {Λ : Lattice VT ET} {V C E : Type*}
  (R : LatticeReflection Λ V C E) [Fintype VT] [Fintype ET] [DecidableEq VT] [DecidableEq ET]
  [Fintype V] [Fintype C] [Fintype E] [DecidableEq V] [DecidableEq C] [DecidableEq E]

/-- **A square of the left half.** -/
theorem halves_loopBox_left (e₁ e₂ e₃ e₄ : E) :
    R.halves (loopBox b ev r VT (R.link (.inl e₁)) (R.link (.inl e₂)) (R.link (.inl e₃))
      (R.link (.inl e₄))) = loopBox b ev r V e₁ e₂ e₃ e₄ ⊗ₖ 1 := by
  have h : ∀ i j k l, R.halves (fourTerm b ev r VT (R.link (.inl e₁))
      (R.link (.inl e₂))
      (R.link (.inl e₃)) (R.link (.inl e₄)) i j k l) =
      fourTerm b ev r V e₁ e₂ e₃ e₄ i j k l ⊗ₖ 1 := fun i j k l ↦ by
    rw [fourTerm, map_mul, map_mul, map_mul]
    refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (R.halves_oneSite_left _ _) (R.halves_oneSite_left _ _))
        (R.halves_oneSite_left _ _)) (R.halves_oneSite_left _ _)).trans ?_
    simp only [← mul_kronecker_mul, Matrix.one_mul]
    simp only [fourTerm, upBox, downBox, linkPart, ← mul_kronecker_mul, Matrix.one_mul]
    rfl
  simp only [loopBox, map_sum, h, sum_kron]

/-- **A square of the right half.** -/
theorem halves_loopBox_right (e₁ e₂ e₃ e₄ : E) :
    R.halves (loopBox b ev r VT (R.link (.inr (.inr e₁))) (R.link (.inr (.inr e₂)))
      (R.link (.inr (.inr e₃))) (R.link (.inr (.inr e₄)))) =
        1 ⊗ₖ (1 ⊗ₖ loopBox b ev r V e₁ e₂ e₃ e₄) := by
  have h : ∀ i j k l, R.halves (fourTerm b ev r VT (R.link (.inr (.inr e₁)))
      (R.link (.inr (.inr e₂)))
      (R.link (.inr (.inr e₃)))
      (R.link (.inr (.inr e₄))) i j k l) =
      1 ⊗ₖ (1 ⊗ₖ fourTerm b ev r V e₁ e₂ e₃ e₄ i j k l) := fun i j k l ↦ by
    rw [fourTerm, map_mul, map_mul, map_mul]
    refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (R.halves_oneSite_right _ _) (R.halves_oneSite_right _ _))
        (R.halves_oneSite_right _ _)) (R.halves_oneSite_right _ _)).trans ?_
    simp only [← mul_kronecker_mul, Matrix.one_mul]
    simp only [fourTerm, upBox, downBox, linkPart, ← mul_kronecker_mul, Matrix.one_mul]
    rfl
  simp only [loopBox, map_sum, h, kron_sum]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem oneSite_mul_comm {S : Type*} [Fintype S] [DecidableEq S] {c c' : C} (h : c ≠ c')
    (A B : Matrix S S ℂ) : oneSite c A * oneSite c' B = oneSite c' B * oneSite c A := by
  rw [oneSite, oneSite, piKronecker_mul, piKronecker_mul]
  refine congrArg _ (funext fun x ↦ ?_)
  by_cases hx : x = c
  · subst hx
    simp [h]
  · simp [hx]

private theorem halves_fourTerm_cut_left (c c' : C) (e : E) (i j k l : n) :
    R.halves (fourTerm b ev r VT (R.link (.inr (.inl c))) (R.link (.inr (.inr e)))
      (R.link (.inr (.inl c'))) (R.link (.inl e)) i j k l) =
      downBox b ev r V e l i ⊗ₖ ((oneSite c (boxMatrix b (ev · ≤ r) (linkU D i j)) *
        oneSite c' (boxMatrix b (ev · ≤ r) (linkUrev D k l))) ⊗ₖ upBox b ev r V e j k) := by
  rw [fourTerm, map_mul, map_mul, map_mul]
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (R.halves_oneSite_cut _ _)
    (R.halves_oneSite_right _ _)) (R.halves_oneSite_cut _ _)) (R.halves_oneSite_left _ _)).trans ?_
  exact (four_products _ _ _ _).1

private theorem halves_fourTerm_cut_left' (c c' : C) (e : E) (i j k l : n) :
    R.halves (fourTerm b ev r VT (R.link (.inl e)) (R.link (.inr (.inl c')))
      (R.link (.inr (.inr e))) (R.link (.inr (.inl c))) i j k l) =
      upBox b ev r V e i j ⊗ₖ ((oneSite c' (boxMatrix b (ev · ≤ r) (linkU D j k)) *
        oneSite c (boxMatrix b (ev · ≤ r) (linkUrev D l i))) ⊗ₖ downBox b ev r V e k l) := by
  rw [fourTerm, map_mul, map_mul, map_mul]
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (R.halves_oneSite_left _ _)
    (R.halves_oneSite_cut _ _)) (R.halves_oneSite_right _ _)) (R.halves_oneSite_cut _ _)).trans ?_
  exact (four_products _ _ _ _).2.1

private theorem halves_fourTerm_cut_right {c c' : C} (hcc : c ≠ c') (e : E) (i j k l : n) :
    R.halves (fourTerm b ev r VT (R.link (.inr (.inl c))) (R.link (.inl e))
      (R.link (.inr (.inl c'))) (R.link (.inr (.inr e))) i j k l) =
      upBox b ev r V e j k ⊗ₖ ((oneSite c' (boxMatrix b (ev · ≤ r) (linkUrev D k l)) *
        oneSite c (boxMatrix b (ev · ≤ r) (linkU D i j))) ⊗ₖ downBox b ev r V e l i) := by
  rw [fourTerm, map_mul, map_mul, map_mul]
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (R.halves_oneSite_cut _ _)
    (R.halves_oneSite_left _ _)) (R.halves_oneSite_cut _ _)) (R.halves_oneSite_right _ _)).trans ?_
  rw [oneSite_mul_comm hcc.symm]
  exact (four_products _ _ _ _).2.2.1

private theorem halves_fourTerm_cut_right' {c c' : C} (hcc : c ≠ c') (e : E) (i j k l : n) :
    R.halves (fourTerm b ev r VT (R.link (.inr (.inr e))) (R.link (.inr (.inl c')))
      (R.link (.inl e)) (R.link (.inr (.inl c))) i j k l) =
      downBox b ev r V e k l ⊗ₖ ((oneSite c (boxMatrix b (ev · ≤ r) (linkUrev D l i)) *
        oneSite c' (boxMatrix b (ev · ≤ r) (linkU D j k))) ⊗ₖ upBox b ev r V e i j) := by
  rw [fourTerm, map_mul, map_mul, map_mul]
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (R.halves_oneSite_right _ _)
    (R.halves_oneSite_cut _ _)) (R.halves_oneSite_left _ _)) (R.halves_oneSite_cut _ _)).trans ?_
  rw [oneSite_mul_comm hcc]
  exact (four_products _ _ _ _).2.2.2

/-- **A square through two cut links that run from left to right**, in both orientations. -/
theorem halves_loopBox_cut {c c' : C} (hc : R.dir c = false) (hc' : R.dir c' = false) (e : E) :
    R.halves (loopBox b ev r VT (R.link (.inr (.inl c))) (R.link (.inr (.inr e)))
        (R.link (.inr (.inl c'))) (R.link (.inl e)) +
      loopBox b ev r VT (R.link (.inl e)) (R.link (.inr (.inl c'))) (R.link (.inr (.inr e)))
        (R.link (.inr (.inl c)))) = ∑ τ, squareBox b ev r V R.dir e c c' τ := by
  rw [map_add, Fintype.sum_bool, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [loopBox, map_sum, halves_fourTerm_cut_left']
    rw [(sum_perms _).2.1]
    simp only [squareBox, Fintype.sum_prod_type, squareLeft, squareRight, squareCut, outward,
      inward, hc, hc', ite_true, ite_false, Bool.false_eq_true]
    rfl
  · simp only [loopBox, map_sum, halves_fourTerm_cut_left]
    rw [(sum_perms _).1]
    simp only [squareBox, Fintype.sum_prod_type, squareLeft, squareRight, squareCut, outward,
      inward, hc, hc', ite_false, Bool.false_eq_true]
    rfl

/-- **A square through two cut links that run from right to left**, in both orientations. -/
theorem halves_loopBox_cut_dir {c c' : C} (hc : R.dir c = true) (hc' : R.dir c' = true)
    (hcc : c ≠ c') (e : E) :
    R.halves (loopBox b ev r VT (R.link (.inr (.inl c))) (R.link (.inl e))
        (R.link (.inr (.inl c'))) (R.link (.inr (.inr e))) +
      loopBox b ev r VT (R.link (.inr (.inr e))) (R.link (.inr (.inl c'))) (R.link (.inl e))
        (R.link (.inr (.inl c)))) = ∑ τ, squareBox b ev r V R.dir e c c' τ := by
  rw [map_add, Fintype.sum_bool]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp only [loopBox, map_sum, halves_fourTerm_cut_right R hcc]
    rw [(sum_perms _).2.2.1]
    simp only [squareBox, Fintype.sum_prod_type, squareLeft, squareRight, squareCut, outward,
      inward, hc, hc', ite_true]
    rfl
  · simp only [loopBox, map_sum, halves_fourTerm_cut_right' R hcc]
    rw [(sum_perms _).2.2.2]
    simp only [squareBox, Fintype.sum_prod_type, squareLeft, squareRight, squareCut, outward,
      inward, hc, hc', ite_true, ite_false, Bool.false_eq_true]
    rfl

end Halves

end YangMills

end LGT

end
