/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# The decoupling operators of `SU(N)` link integrals are linearly dependent

G. Gagliardi and W. Unger, arXiv:1911.08389, write the integral over a link of `q N + p` factors `U`
and `p` factors `U†` as a sum of products `∑_ρ (P^ρ)_i^l (P^ρ)_k^j`, up to a constant (TeX line
297). The decoupling operators (line 296) are
`(P^ρ)_i^l = ∑_π M(π) ε^{⊗q}_{i_α} δ_{i_β}^{l_π}`.
Here `ρ` consists of a partition `(α, β)` of the `q N + p` indices into `q` blocks of size `N` and a
rest of size `p`, and of a matrix element `M` of an irreducible representation of `S_p` with at most
`N` rows, times a constant. Line 455: "For SU(N) the situation is not completely clear as we could
not prove that the Decoupling Operators corresponding to the SU(N) contributions (non-zero q) are
independent. The question whether the complexity can be reduced using a different parameterization
is thus still open."

The operators are dependent, and the number of terms can be reduced:

* `not_linearIndependent`: for `N ≥ 2`, `q ≥ 1` and `(q, p) ≠ (1, 0)` the operators are linearly
  dependent, for every nonempty family of coefficients `M`.
* `exists_fewer_terms`: so the sum can be written with fewer decoupled terms.
* `isLeast_terms`: the smallest number of terms is the dimension of the span of the operators.
* `isLeast_terms_one`: for `q = p = 1` it is `N`, while there are `N + 1` operators
  (`card_partition_one`). For `SU(3)` these are `3` and `4`.

The relation (`sum_operator_moved`) exchanges the indices of a block with one more index. It holds
because a tensor that is antisymmetric in `N + 1` indices with `N` values vanishes.

**Scope restriction (the number for general `q, p`):** the smallest number of terms is computed for
`q = p = 1` only. That the sum over `ρ` is the integral over the link is a theorem of the source and
is not proved here. See `docs/conjectures/positivity_claims.md`.
-/

open Finset

namespace LGT.Decoupling

/-! ### The operators -/

/-- The totally antisymmetric tensor `ε_{t 0, …, t (N-1)}`. -/
def epsilon {N : ℕ} (t : Fin N → Fin N) : ℝ :=
  (Matrix.of fun r c ↦ if t r = c then (1 : ℝ) else 0).det

/-- The slots of the color indices in a product of `q` tensors `ε` and `p` factors `δ`. -/
abbrev Slot (N q p : ℕ) : Type := Fin q × Fin N ⊕ Fin p

/-- **The partitions `(α, β)`** of the `q N + p` color indices into `q` blocks `α_r` of size `N` and
the rest `β`. A partition is given by its enumeration in which the entries of every block and of
`β` are in increasing order, and the blocks are in the order of their largest entries. -/
def IsCanonical {N q p : ℕ} (e : Slot N q p ≃ Fin (q * N + p)) : Prop :=
  (∀ r, StrictMono fun c ↦ e (.inl (r, c))) ∧ (StrictMono fun k ↦ e (.inr k)) ∧
    ∀ r r' : Fin q, r < r' → ∀ c, ∃ c', e (.inl (r, c)) < e (.inl (r', c'))

/-- The type of the partitions `(α, β)`. -/
abbrev Partition (N q p : ℕ) : Type := {e : Slot N q p ≃ Fin (q * N + p) // IsCanonical e}

noncomputable instance (N q p : ℕ) : Fintype (Partition N q p) := by
  classical exact Subtype.fintype _

/-- **The decoupling operator** `(P^ρ)_i^l`, for the coefficients `M π`. -/
def operator {N q p : ℕ} (e : Slot N q p ≃ Fin (q * N + p)) (M : Equiv.Perm (Fin p) → ℝ)
    (x : (Fin (q * N + p) → Fin N) × (Fin p → Fin N)) : ℝ :=
  ∑ π, M π * ((∏ r, epsilon fun c ↦ x.1 (e (.inl (r, c)))) *
    ∏ k, if x.1 (e (.inr k)) = x.2 (π k) then (1 : ℝ) else 0)

/-! ### The relation -/

/-- An antisymmetric sum over `N + 1` indices with `N` values vanishes. -/
theorem sum_epsilon {N : ℕ} (j : Fin (N + 1) → Fin N) (g : Fin N → ℝ) :
    ∑ a : Fin (N + 1), (-1) ^ (a : ℕ) * (epsilon (j ∘ a.succAbove) * g (j a)) = 0 := by
  let A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    Matrix.of fun a ↦ Fin.cons (g (j a)) fun c ↦ if j a = c then 1 else 0
  have h1 : A.det = ∑ a : Fin (N + 1), (-1) ^ (a : ℕ) * (epsilon (j ∘ a.succAbove) * g (j a)) := by
    rw [Matrix.det_succ_column_zero]
    refine sum_congr rfl fun a _ ↦ ?_
    have : A.submatrix a.succAbove Fin.succ =
        Matrix.of fun r c ↦ if (j ∘ a.succAbove) r = c then (1 : ℝ) else 0 := by
      ext r c; simp [A]
    rw [this, epsilon]
    simp only [A, Matrix.of_apply, Fin.cons_zero]
    ring
  rw [← h1]
  -- the first column is a combination of the others
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨Fin.cons (-1) g, fun h ↦ ?_, ?_⟩
  · have := congrFun h 0
    simp at this
  · ext a
    simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The exchange of the last of `N + 1` positions with the position `a`; the others keep their
order. -/
def moveLast {N : ℕ} (a : Fin (N + 1)) : Equiv.Perm (Fin (N + 1)) :=
  (finSuccEquiv' (Fin.last N)).trans (finSuccEquiv' a).symm

theorem moveLast_last {N : ℕ} (a : Fin (N + 1)) : moveLast a (Fin.last N) = a := by
  simp [moveLast]

theorem moveLast_castSucc {N : ℕ} (a : Fin (N + 1)) (c : Fin N) :
    moveLast a c.castSucc = a.succAbove c := by
  have : finSuccEquiv' (Fin.last N) c.castSucc = some c := by
    rw [← Fin.succAbove_last_apply, finSuccEquiv'_succAbove]
  simp [moveLast, this]

/-- The enumeration `e` with the slots `s` permuted by `moveLast a`. -/
def moved {N q p : ℕ} (e : Slot N q p ≃ Fin (q * N + p)) (s : Fin (N + 1) ↪ Slot N q p)
    (a : Fin (N + 1)) : Slot N q p ≃ Fin (q * N + p) :=
  ((moveLast a).viaFintypeEmbedding s).trans e

theorem moved_apply {N q p : ℕ} (e : Slot N q p ≃ Fin (q * N + p)) (s : Fin (N + 1) ↪ Slot N q p)
    (a b : Fin (N + 1)) : moved e s a (s b) = e (s (moveLast a b)) := by
  simp [moved, Equiv.Perm.viaFintypeEmbedding_apply_image]

theorem moved_apply_of_notMem {N q p : ℕ} (e : Slot N q p ≃ Fin (q * N + p))
    (s : Fin (N + 1) ↪ Slot N q p) (a : Fin (N + 1)) {z : Slot N q p} (hz : z ∉ Set.range s) :
    moved e s a z = e z := by
  simp [moved, Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hz]

/-- The standard enumeration: first the blocks, then the rest. -/
def standard (N q p : ℕ) : Slot N q p ≃ Fin (q * N + p) :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

theorem standard_inl {N q p : ℕ} (r : Fin q) (c : Fin N) :
    (standard N q p (.inl (r, c)) : ℕ) = c + N * r := by simp [standard]

theorem standard_inr {N q p : ℕ} (k : Fin p) :
    (standard N q p (.inr k) : ℕ) = q * N + k := by simp [standard]

section Relation

variable {N q p : ℕ}

/-- The slots of the block `r` and one more slot `z`. -/
def blockWith (r : Fin q) (z : Slot N q p) (hz : ∀ c, z ≠ .inl (r, c)) :
    Fin (N + 1) ↪ Slot N q p where
  toFun := Fin.lastCases z fun c ↦ .inl (r, c)
  inj' := by
    intro a b
    refine Fin.lastCases ?_ (fun a ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b ↦ ?_) b
    · simp
    · simpa using fun h ↦ (hz b h).elim
    · simpa using fun h ↦ (hz a h.symm).elim
    · simp

variable (r : Fin q) (z : Slot N q p) (hz : ∀ c, z ≠ .inl (r, c))

theorem blockWith_last : blockWith r z hz (Fin.last N) = z :=
  Fin.lastCases_last (motive := fun _ ↦ Slot N q p)

theorem blockWith_castSucc (c : Fin N) : blockWith r z hz c.castSucc = .inl (r, c) :=
  Fin.lastCases_castSucc (motive := fun _ ↦ Slot N q p) c

theorem moved_block (e : Slot N q p ≃ Fin (q * N + p)) (a : Fin (N + 1)) (c : Fin N) :
    moved e (blockWith r z hz) a (.inl (r, c)) = e (blockWith r z hz (a.succAbove c)) := by
  rw [← blockWith_castSucc r z hz c, moved_apply, moveLast_castSucc]

theorem moved_extra (e : Slot N q p ≃ Fin (q * N + p)) (a : Fin (N + 1)) :
    moved e (blockWith r z hz) a z = e (blockWith r z hz a) := by
  have h := moved_apply e (blockWith r z hz) a (Fin.last N)
  rwa [moveLast_last, blockWith_last] at h

theorem moved_other (e : Slot N q p ≃ Fin (q * N + p)) (a : Fin (N + 1)) {w : Slot N q p}
    (h1 : w ≠ z) (h2 : ∀ c, w ≠ .inl (r, c)) : moved e (blockWith r z hz) a w = e w := by
  refine moved_apply_of_notMem _ _ _ ?_
  rintro ⟨b, rfl⟩
  revert h1 h2
  refine Fin.lastCases ?_ (fun c ↦ ?_) b
  · intro h1; exact (h1 (blockWith_last r z hz)).elim
  · intro _ h2; exact (h2 c (blockWith_castSucc r z hz c)).elim

/-- **The relation between the operators** in which the indices of a block and one more index are
exchanged. It holds for all coefficients `M`. -/
theorem sum_operator_moved (e : Slot N q p ≃ Fin (q * N + p)) (M : Equiv.Perm (Fin p) → ℝ)
    (x : (Fin (q * N + p) → Fin N) × (Fin p → Fin N)) :
    ∑ a : Fin (N + 1), (-1) ^ (a : ℕ) * operator (moved e (blockWith r z hz) a) M x = 0 := by
  let u (y : Fin N) (w : Slot N q p) : Fin N := if w = z then y else x.1 (e w)
  let g (y : Fin N) : ℝ := ∑ π, M π *
    ((∏ r' ∈ univ.erase r, epsilon fun c ↦ u y (.inl (r', c))) *
      ∏ k, if u y (.inr k) = x.2 (π k) then (1 : ℝ) else 0)
  rw [← sum_epsilon (fun b ↦ x.1 (e (blockWith r z hz b))) g]
  refine sum_congr rfl fun a _ ↦ ?_
  congr 1
  have hu (w : Slot N q p) (hw : ∀ c, w ≠ .inl (r, c)) :
      x.1 (moved e (blockWith r z hz) a w) = u (x.1 (e (blockWith r z hz a))) w := by
    by_cases h : w = z
    · subst h; simp [u, moved_extra]
    · simp [u, h, moved_other r z hz e a h hw]
  rw [operator, mul_sum]
  refine sum_congr rfl fun π _ ↦ ?_
  rw [← mul_prod_erase univ _ (mem_univ r)]
  have h1 : ∏ r' ∈ univ.erase r,
      epsilon (fun c ↦ x.1 (moved e (blockWith r z hz) a (.inl (r', c)))) =
      ∏ r' ∈ univ.erase r, epsilon fun c ↦ u (x.1 (e (blockWith r z hz a))) (.inl (r', c)) := by
    refine prod_congr rfl fun r' hr' ↦ ?_
    congr 1
    funext c
    exact hu _ fun c' h ↦ (mem_erase.mp hr').1 (Prod.mk.inj (Sum.inl.inj h)).1
  have h2 (k : Fin p) := hu (.inr k) fun c h ↦ by cases h
  simp only [h1, h2, moved_block]
  simp only [Function.comp_def]
  ring

/-- The operators of a family that contains the exchanged partitions are linearly dependent. -/
theorem not_linearIndependent_of_canonical {R : Type*} [Nonempty R]
    (M : R → Equiv.Perm (Fin p) → ℝ) (e : Slot N q p ≃ Fin (q * N + p))
    (hc : ∀ a, IsCanonical (moved e (blockWith r z hz) a)) :
    ¬ LinearIndependent ℝ fun ρ : Partition N q p × R ↦ operator ρ.1.1 (M ρ.2) := by
  intro h
  obtain ⟨r₀⟩ := ‹Nonempty R›
  let i (a : Fin (N + 1)) : Partition N q p × R := (⟨moved e (blockWith r z hz) a, hc a⟩, r₀)
  have hi : Function.Injective i := by
    intro a b hab
    have h1 : moved e (blockWith r z hz) a = moved e (blockWith r z hz) b :=
      congrArg (fun ρ ↦ ρ.1.1) hab
    have h2 := Equiv.congr_fun h1 z
    rw [moved_extra, moved_extra] at h2
    exact (blockWith r z hz).injective (e.injective h2)
  have h3 := Fintype.linearIndependent_iff.mp (h.comp i hi) (fun a ↦ (-1) ^ (a : ℕ)) (by
    funext x
    simpa [i, Finset.sum_apply] using sum_operator_moved r z hz e (M r₀) x) 0
  norm_num at h3

theorem succAbove_bounds (a : Fin (N + 1)) (c : Fin N) :
    (c : ℕ) ≤ a.succAbove c ∧ (a.succAbove c : ℕ) ≤ c + 1 := by
  unfold Fin.succAbove
  split_ifs <;> simp

end Relation

section Canonical

variable {N q p : ℕ}

/-- The exchange of an index of the last block with the first index of `β`. -/
theorem canonical_rest [NeZero p] (r : Fin q) (hr : (r : ℕ) + 1 = q) (a : Fin (N + 1)) :
    IsCanonical (moved (standard N q p)
      (blockWith r (.inr 0) fun _ h ↦ by cases h) a) := by
  have hz : ∀ c, (.inr 0 : Slot N q p) ≠ .inl (r, c) := fun _ h ↦ by cases h
  have hq : q * N = N * r + N := by
    calc q * N = (r + 1) * N := by rw [hr]
      _ = N * r + N := by ring
  have hs (b : Fin (N + 1)) : (standard N q p (blockWith r (.inr 0) hz b) : ℕ) = N * r + b := by
    refine Fin.lastCases ?_ (fun c ↦ ?_) b
    · rw [blockWith_last, standard_inr, hq]; simp
    · rw [blockWith_castSucc, standard_inl]; simp; ring
  have v1 (c : Fin N) : (moved (standard N q p) (blockWith r (.inr 0) hz) a (.inl (r, c)) : ℕ) =
      N * r + a.succAbove c := by rw [moved_block, hs]
  have v2 (r' : Fin q) (h : r' ≠ r) (c : Fin N) :
      (moved (standard N q p) (blockWith r (.inr 0) hz) a (.inl (r', c)) : ℕ) = c + N * r' := by
    rw [moved_other _ _ _ _ _ (by simp) (by simp [h]), standard_inl]
  have v3 : (moved (standard N q p) (blockWith r (.inr 0) hz) a (.inr 0) : ℕ) = N * r + a := by
    rw [moved_extra, hs]
  have v4 (k : Fin p) (h : k ≠ 0) :
      (moved (standard N q p) (blockWith r (.inr 0) hz) a (.inr k) : ℕ) = q * N + k := by
    rw [moved_other _ _ _ _ _ (by simp [h]) (by simp), standard_inr]
  refine ⟨fun r' ↦ ?_, ?_, fun r₁ r₂ h12 c ↦ ?_⟩
  · intro c c' hcc
    rw [Fin.lt_def]
    by_cases h : r' = r
    · subst h
      have := (Fin.strictMono_succAbove a) hcc
      rw [v1, v1]; have := Fin.lt_def.mp this; omega
    · rw [v2 r' h, v2 r' h]; have := Fin.lt_def.mp hcc; omega
  · intro k k' hkk
    rw [Fin.lt_def]
    have h' : k' ≠ 0 := by rintro rfl; exact absurd hkk (Fin.not_lt_zero _)
    have hlt := Fin.lt_def.mp hkk
    by_cases h : k = 0
    · subst h
      rw [v3, v4 k' h']; have := a.isLt; simp at hlt; omega
    · rw [v4 k h, v4 k' h']; omega
  · have hlt := Fin.lt_def.mp h12
    have hr2 := r₂.isLt
    refine ⟨c, ?_⟩
    rw [Fin.lt_def, v2 r₁ (by rintro rfl; omega)]
    have hm : N * r₁ + N ≤ N * r₂ := by
      calc N * r₁ + N = N * (r₁ + 1) := by ring
        _ ≤ N * r₂ := Nat.mul_le_mul_left _ hlt
    by_cases h : r₂ = r
    · subst h; rw [v1]; have := (succAbove_bounds a c).1; have := c.isLt; omega
    · rw [v2 r₂ h]; have := c.isLt; omega

/-- The exchange of an index of the last but one block with the first index of the last block. -/
theorem canonical_block [NeZero N] (hN : 2 ≤ N) (r r' : Fin q) (hr : (r : ℕ) + 1 = r')
    (hr' : (r' : ℕ) + 1 = q) (hz : ∀ c, (.inl (r', 0) : Slot N q p) ≠ .inl (r, c))
    (a : Fin (N + 1)) :
    IsCanonical (moved (standard N q p) (blockWith r (.inl (r', 0)) hz) a) := by
  have hne : r' ≠ r := by rintro rfl; omega
  have hs (b : Fin (N + 1)) :
      (standard N q p (blockWith r (.inl (r', 0)) hz b) : ℕ) = N * r + b := by
    refine Fin.lastCases ?_ (fun c ↦ ?_) b
    · rw [blockWith_last, standard_inl, ← hr]; simp; ring
    · rw [blockWith_castSucc, standard_inl]; simp; ring
  have v1 (c : Fin N) :
      (moved (standard N q p) (blockWith r (.inl (r', 0)) hz) a (.inl (r, c)) : ℕ) =
        N * r + a.succAbove c := by rw [moved_block, hs]
  have v2 (r₁ : Fin q) (h : r₁ ≠ r) (c : Fin N) (h' : r₁ ≠ r' ∨ c ≠ 0) :
      (moved (standard N q p) (blockWith r (.inl (r', 0)) hz) a (.inl (r₁, c)) : ℕ) =
        c + N * r₁ := by
    rw [moved_other _ _ _ _ _ (by simpa [or_iff_not_imp_left] using h') (by simp [h]),
      standard_inl]
  have v3 : (moved (standard N q p) (blockWith r (.inl (r', 0)) hz) a (.inl (r', 0)) : ℕ) =
      N * r + a := by rw [moved_extra, hs]
  have v4 (k : Fin p) :
      (moved (standard N q p) (blockWith r (.inl (r', 0)) hz) a (.inr k) : ℕ) = q * N + k := by
    rw [moved_other _ _ _ _ _ (by simp) (by simp), standard_inr]
  have hq : N * r' = N * r + N := by rw [← hr]; ring
  have ha := a.isLt
  refine ⟨fun r₁ ↦ ?_, ?_, fun r₁ r₂ h12 c ↦ ?_⟩
  · intro c c' hcc
    rw [Fin.lt_def]
    have hlt := Fin.lt_def.mp hcc
    have h0 : c' ≠ 0 := by rintro rfl; exact absurd hcc (Fin.not_lt_zero _)
    by_cases h : r₁ = r
    · subst h
      have := (Fin.strictMono_succAbove a) hcc
      rw [v1, v1]; have := Fin.lt_def.mp this; omega
    · rw [v2 r₁ h c' (.inr h0)]
      by_cases h1 : r₁ = r' ∧ c = 0
      · obtain ⟨rfl, rfl⟩ := h1
        rw [v3]; simp at hlt; omega
      · rw [v2 r₁ h c (by tauto)]; omega
  · intro k k' hkk
    rw [Fin.lt_def, v4, v4]; have := Fin.lt_def.mp hkk; omega
  · have hlt := Fin.lt_def.mp h12
    have hr2 := r₂.isLt
    have hm : N * r₁ + N ≤ N * r₂ := by
      calc N * r₁ + N = N * (r₁ + 1) := by ring
        _ ≤ N * r₂ := Nat.mul_le_mul_left _ hlt
    have hc := c.isLt
    -- the largest entry of the block `r₂`
    refine ⟨⟨N - 1, by omega⟩, ?_⟩
    have hl : (⟨N - 1, by omega⟩ : Fin N) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hr1 : r₁ ≠ r' := by rintro rfl; omega
    rw [Fin.lt_def]
    have hbig : N * r₂ + (N - 1) ≤
        (moved (standard N q p) (blockWith r (.inl (r', 0)) hz) a (.inl (r₂, ⟨N - 1, by omega⟩)) :
          ℕ) := by
      by_cases h : r₂ = r
      · subst h; rw [v1]; have := (succAbove_bounds a ⟨N - 1, by omega⟩).1; simp at this; omega
      · rw [v2 r₂ h _ (.inr hl)]; simp; omega
    refine lt_of_lt_of_le ?_ hbig
    by_cases h : r₁ = r
    · subst h; rw [v1]; have := (succAbove_bounds a c).2; omega
    · rw [v2 r₁ h c (.inl hr1)]; omega

/-- **The decoupling operators are linearly dependent** for `q ≥ 1`, except for `q = 1, p = 0`. The
family `M` of coefficients is arbitrary; in the source it consists of the matrix elements of the
irreducible representations of `S_p`. -/
theorem not_linearIndependent (hN : 2 ≤ N) (hq : 1 ≤ q) (hqp : 2 ≤ q ∨ 1 ≤ p)
    {R : Type*} [Nonempty R] (M : R → Equiv.Perm (Fin p) → ℝ) :
    ¬ LinearIndependent ℝ fun ρ : Partition N q p × R ↦ operator ρ.1.1 (M ρ.2) := by
  rcases hqp with h | h
  · have : NeZero N := ⟨by omega⟩
    have hz : ∀ c, (.inl (⟨q - 1, by omega⟩, 0) : Slot N q p) ≠ .inl (⟨q - 2, by omega⟩, c) := by
      intro c hc; simp at hc; omega
    exact not_linearIndependent_of_canonical _ _ hz M (standard N q p)
      (canonical_block hN _ _ (by simp; omega) (by simp; omega) hz)
  · have : NeZero p := ⟨by omega⟩
    exact not_linearIndependent_of_canonical ⟨q - 1, by omega⟩ (.inr 0) (fun _ h ↦ by cases h) M
      (standard N q p) (canonical_rest _ (by simp; omega))

end Canonical

/-! ### The number of terms -/

/-- **The smallest number of decoupled terms.** A sum `∑_i v_i(x) v_i(y)` of real functions can be
written as `∑_{s < r} A_s(x) B_s(y)` if and only if `r` is at least the dimension of the span of the
functions `v_i`. -/
theorem isLeast_terms {ι X : Type*} [Fintype ι] [Fintype X] (v : ι → X → ℝ) :
    IsLeast {r : ℕ | ∃ A B : Fin r → X → ℝ, ∀ x y, ∑ i, v i x * v i y = ∑ s, A s x * B s y}
      (Module.finrank ℝ (Submodule.span ℝ (Set.range v))) := by
  classical
  constructor
  · let W := Submodule.span ℝ (Set.range v)
    let b := Module.finBasis ℝ W
    let w (i : ι) : W := ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
    refine ⟨fun s ↦ (b s : X → ℝ), fun s y ↦ ∑ i, b.repr (w i) s * v i y, fun x y ↦ ?_⟩
    have h (i : ι) : v i x = ∑ s, b.repr (w i) s * (b s : X → ℝ) x := by
      have h1 : ((∑ s, b.repr (w i) s • b s : W) : X → ℝ) x = v i x := by rw [b.sum_repr]
      rw [← h1, Submodule.coe_sum, Finset.sum_apply]
      rfl
    calc ∑ i, v i x * v i y = ∑ i, ∑ s, b.repr (w i) s * (b s : X → ℝ) x * v i y := by
          refine sum_congr rfl fun i _ ↦ ?_
          rw [h i, sum_mul]
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun s _ ↦ ?_
          rw [mul_sum]
          exact sum_congr rfl fun i _ ↦ by ring
  · rintro r ⟨A, B, h⟩
    let V : Matrix ι X ℝ := Matrix.of v
    have h1 : V.transpose * V = (Matrix.of A).transpose * Matrix.of B := by
      ext x y
      simpa [Matrix.mul_apply, V] using h x y
    have h2 : V.rank = Module.finrank ℝ (Submodule.span ℝ (Set.range v)) :=
      Matrix.rank_eq_finrank_span_row V
    rw [← h2, ← Matrix.rank_transpose_mul_self, h1]
    refine (Matrix.rank_mul_le_left _ _).trans ?_
    simpa using Matrix.rank_le_card_width (Matrix.of A).transpose

/-- **Fewer terms suffice.** For `q ≥ 1`, except for `q = 1, p = 0`, the sum
`∑_ρ (P^ρ)_i^l (P^ρ)_k^j` can be written with fewer decoupled terms than there are operators. -/
theorem exists_fewer_terms {N q p : ℕ} (hN : 2 ≤ N) (hq : 1 ≤ q) (hqp : 2 ≤ q ∨ 1 ≤ p)
    {R : Type*} [Fintype R] [Nonempty R] (M : R → Equiv.Perm (Fin p) → ℝ) :
    ∃ r < Fintype.card (Partition N q p × R),
      ∃ A B : Fin r → (Fin (q * N + p) → Fin N) × (Fin p → Fin N) → ℝ, ∀ x y,
        ∑ ρ : Partition N q p × R, operator ρ.1.1 (M ρ.2) x * operator ρ.1.1 (M ρ.2) y =
          ∑ s, A s x * B s y := by
  classical
  refine ⟨_, lt_of_le_of_ne (finrank_range_le_card _) fun h ↦ ?_, (isLeast_terms _).1⟩
  exact not_linearIndependent hN hq hqp M (linearIndependent_iff_card_eq_finrank_span.mpr h.symm)

/-! ### The case `q = p = 1` -/

section One

variable {N : ℕ}

theorem epsilon_id : epsilon (id : Fin N → Fin N) = 1 := by
  have : (Matrix.of fun r c ↦ if (id r : Fin N) = c then (1 : ℝ) else 0) = 1 := by
    ext r c; simp [Matrix.one_apply]
  rw [epsilon, this, Matrix.det_one]

theorem epsilon_eq_zero {t : Fin N → Fin N} {r r' : Fin N} (hr : r ≠ r') (h : t r = t r') :
    epsilon t = 0 :=
  Matrix.det_zero_of_row_eq hr (by ext c; simp [h])

theorem extra_ne (r : Fin 1) (c : Fin N) : (.inr 0 : Slot N 1 1) ≠ .inl (r, c) := fun h ↦ by cases h

/-- The partition in which the index `a` belongs to `δ` and the others to `ε`. -/
def split (a : Fin (N + 1)) : Partition N 1 1 :=
  ⟨moved (standard N 1 1) (blockWith 0 (.inr 0) (extra_ne 0)) a, canonical_rest 0 rfl a⟩

theorem split_inr (a : Fin (N + 1)) : ((split a).1 (.inr 0) : ℕ) = a := by
  change (moved (standard N 1 1) (blockWith 0 (.inr 0) (extra_ne 0)) a (.inr 0) : ℕ) = a
  rw [moved_extra]
  refine Fin.lastCases ?_ (fun c ↦ ?_) a
  · rw [blockWith_last, standard_inr]; simp
  · rw [blockWith_castSucc, standard_inl]; simp

theorem split_inl (a : Fin (N + 1)) (c : Fin N) :
    ((split a).1 (.inl (0, c)) : ℕ) = a.succAbove c := by
  change (moved (standard N 1 1) (blockWith 0 (.inr 0) (extra_ne 0)) a (.inl (0, c)) : ℕ) = _
  rw [moved_block]
  refine Fin.lastCases ?_ (fun c ↦ ?_) (a.succAbove c)
  · rw [blockWith_last, standard_inr]; simp
  · rw [blockWith_castSucc, standard_inl]; simp

theorem split_bijective : Function.Bijective (split (N := N)) := by
  constructor
  · intro a b h
    refine Fin.ext ?_
    rw [← split_inr a, ← split_inr b, h]
  · intro e
    refine ⟨⟨e.1 (.inr 0), by have := (e.1 (.inr 0)).isLt; omega⟩, Subtype.ext ?_⟩
    generalize ha : (⟨e.1 (.inr 0), _⟩ : Fin (N + 1)) = a
    have h0 : (split a).1 (.inr 0) = e.1 (.inr 0) := Fin.ext (by rw [split_inr, ← ha])
    have hrange (e : Partition N 1 1) :
        Set.range (fun c ↦ e.1 (.inl (0, c))) = {e.1 (.inr 0)}ᶜ := by
      ext y
      simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨c, rfl⟩ h
        exact absurd (e.1.injective h) (by simp)
      · intro h
        obtain ⟨w, rfl⟩ := e.1.surjective y
        rcases w with ⟨r, c⟩ | k
        · exact ⟨c, by rw [Subsingleton.elim r 0]⟩
        · exact absurd (by rw [Subsingleton.elim k 0]) h
    have h1 := (StrictMono.range_inj_of_wellFoundedLT ((split a).2.1 0) (e.2.1 0)).mp (by
      rw [hrange, hrange, h0])
    refine Equiv.ext fun w ↦ ?_
    rcases w with ⟨r, c⟩ | k
    · rw [Subsingleton.elim r 0]; exact congrFun h1 c
    · rw [Subsingleton.elim k 0]; exact h0

/-- There are `N + 1` partitions for `q = p = 1`. -/
theorem card_partition_one : Fintype.card (Partition N 1 1) = N + 1 := by
  rw [← Fintype.card_of_bijective (split_bijective (N := N)), Fintype.card_fin]

/-- For `q = p = 1` the operators are `(P^a)_i^l = c ε_{i without i_a} δ_{i_a}^l`. -/
theorem operator_split (c : ℝ) (a : Fin (N + 1)) (t : Fin (N + 1) → Fin N) (l : Fin N) :
    operator (split a).1 (fun _ ↦ c) (fun k ↦ t ⟨k, by omega⟩, fun _ ↦ l) =
      c * (epsilon (t ∘ a.succAbove) * if t a = l then 1 else 0) := by
  have h1 (b : Fin N) : (⟨(split a).1 (.inl (0, b)), by omega⟩ : Fin (N + 1)) = a.succAbove b :=
    Fin.ext (split_inl a b)
  have h2 : (⟨(split a).1 (.inr 0), by omega⟩ : Fin (N + 1)) = a := Fin.ext (split_inr a)
  simp [operator, h1, h2, Function.comp_def]

/-- **The number of independent operators for `q = p = 1`** is `N`, one less than the number of the
operators. -/
theorem finrank_span_one (hN : 1 ≤ N) {c : ℝ} (hc : c ≠ 0) : Module.finrank ℝ (Submodule.span ℝ
    (Set.range fun ρ : Partition N 1 1 ↦ operator ρ.1 fun _ ↦ c)) = N := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  refine le_antisymm (Nat.lt_succ_iff.mp ?_) ?_
  · refine lt_of_lt_of_eq ?_ (card_partition_one (N := n + 1))
    refine lt_of_le_of_ne (finrank_range_le_card _) fun h ↦ ?_
    have h1 := linearIndependent_iff_card_eq_finrank_span.mpr h.symm
    have h2 := Fintype.linearIndependent_iff.mp (h1.comp split split_bijective.1)
      (fun a ↦ (-1) ^ (a : ℕ)) (by
        funext x
        simpa [split, Finset.sum_apply] using
          sum_operator_moved 0 (.inr 0) (extra_ne 0) (standard (n + 1) 1 1) (fun _ ↦ c) x) 0
    norm_num at h2
  · let f (b : Fin (n + 1)) := operator (split b.castSucc).1 fun _ ↦ c
    have hf : LinearIndependent ℝ f := by
      rw [Fintype.linearIndependent_iff]
      intro g hg b
      -- the value `n` occurs at the positions `b` and `n + 1`
      let t : Fin (n + 1 + 1) → Fin (n + 1) := b.castSucc.insertNth (Fin.last n) id
      have ht : t b.castSucc = Fin.last n := by simp [t]
      have ht' : t ∘ b.castSucc.succAbove = id := by ext x; simp [t]
      have hlast : t (Fin.last (n + 1)) = Fin.last n := by
        have h1 : b.castSucc.succAbove (Fin.last n) = Fin.last (n + 1) := by
          rw [Fin.succAbove_of_le_castSucc _ _ (by simpa using Fin.le_last b)]
          simp
        rw [← h1]; exact congrFun ht' _
      have h := congrFun hg (fun k ↦ t ⟨k, by omega⟩, fun _ ↦ Fin.last n)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, f, operator_split, Pi.zero_apply]
        at h
      rw [sum_eq_single b] at h
      · rw [ht', epsilon_id, ht] at h
        simpa [hc] using h
      · intro a _ hab
        obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq (y := a.castSucc) (x := b.castSucc)
          (fun h ↦ hab (Fin.castSucc_injective _ h).symm)
        obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq (y := a.castSucc) (x := Fin.last (n + 1))
          (Fin.castSucc_lt_last a).ne'
        rw [epsilon_eq_zero (r := x) (r' := y)]
        · simp
        · rintro rfl
          rw [hx] at hy
          exact (Fin.castSucc_lt_last b).ne hy
        · simp only [Function.comp_apply, hx, hy, ht, hlast]
      · simp
    have h1 := finrank_span_eq_card hf
    rw [Fintype.card_fin] at h1
    refine h1.symm.le.trans (Submodule.finrank_mono (Submodule.span_mono ?_))
    rintro _ ⟨b, rfl⟩
    exact ⟨split b.castSucc, rfl⟩

/-- **The smallest number of decoupled terms for `q = p = 1` is `N`**, while the source uses `N + 1`
operators (`card_partition_one`). For `SU(3)` it is `3` instead of `4`. -/
theorem isLeast_terms_one (hN : 1 ≤ N) {c : ℝ} (hc : c ≠ 0) :
    IsLeast {r : ℕ | ∃ A B : Fin r → (Fin (1 * N + 1) → Fin N) × (Fin 1 → Fin N) → ℝ, ∀ x y,
      ∑ ρ : Partition N 1 1, operator ρ.1 (fun _ ↦ c) x * operator ρ.1 (fun _ ↦ c) y =
        ∑ s, A s x * B s y} N := by
  have h := isLeast_terms fun ρ : Partition N 1 1 ↦ operator ρ.1 fun _ ↦ c
  rwa [finrank_span_one hN hc] at h

end One

end LGT.Decoupling
