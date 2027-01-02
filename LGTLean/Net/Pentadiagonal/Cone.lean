/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Pentadiagonal.System

/-!
# Coupled solutions with equal values at one position are strictly increasing

On the space of pairs of sequences on `0, …, n`, `weak n k` is the closed set of pairs for which
both sequences are nonnegative at `k`, have before `k` absolute values at most half the value at
`k`, and are nondecreasing from `k` to `n`. The set `strict n k` is given by the corresponding
strict inequalities; it is open.

Let the coefficients `P` satisfy `Certificate n μ k P`. Every nonzero solution in `weak n k` of the
coupled equations without the last rows, with equal values at `k` and deformation parameter
`θ ∈ [0, 1]`, lies in `strict n k`. At `θ = 0` every solution with nonnegative value at `k` lies in
`weak n k`. By continuation in `θ`, every nonzero solution of the original equations, `θ = 1`, with
nonnegative value at `k` lies in `strict n k` (`Coupled.mem_strict`). Such a sequence does not
satisfy the equation in the last row, so a solution of that equation too, with nonnegative value at
`k`, is zero (`Coupled.eq_zero_of_last`).

## Main definitions

* `ManyBody.Pentadiagonal.weak`, `ManyBody.Pentadiagonal.strict`.

## Main results

* `ManyBody.Pentadiagonal.Coupled.mem_strict`, `ManyBody.Pentadiagonal.Coupled.eq_zero_of_last`.
-/

open Set

noncomputable section

namespace ManyBody.Pentadiagonal

variable {n : ℕ} {k i : ℤ} {μ θ : ℝ} {P : Bool → Rows} {v : Pair n}

/-- The pairs of sequences that are both nonnegative at `k`, have before `k` absolute values at most
half the value at `k`, and are nondecreasing from `k` to `n`. -/
def weak (n : ℕ) (k : ℤ) : Set (Pair n) :=
  {v | ∀ b, Rising n k (extend v b)}

/-- The pairs of sequences that are both positive at `k`, have absolute values smaller than half
this value at `0, …, k - 1`, and are strictly increasing from `k` to `n`. -/
def strict (n : ℕ) (k : ℤ) : Set (Pair n) :=
  {v | ∀ b, 0 < extend v b k ∧
    (∀ i ∈ Finset.Ico 0 k, 2 * |extend v b i| < extend v b k) ∧
    (∀ i ∈ Finset.Ioc k (n : ℤ), 0 < diff (extend v b) i)}

private theorem cont (n : ℕ) (b : Bool) (i : ℤ) :
    Continuous fun v : Pair n ↦ extend v b i :=
  (entry n i).continuous_of_finiteDimensional.comp (continuous_apply b)

/-- The set given by the weak inequalities is closed. -/
theorem isClosed_weak (n : ℕ) (k : ℤ) : IsClosed (weak n k) := by
  have he : weak n k = {v : Pair n | ∀ b, 0 ≤ extend v b k ∧
      (∀ i, i < k → 2 * |extend v b i| ≤ extend v b k) ∧
      (∀ i : ℤ, k < i → i ≤ n → 0 ≤ diff (extend v b) i)} := by
    ext v
    exact forall_congr' fun _ ↦
      ⟨fun r ↦ ⟨r.nonneg, r.before, r.step⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩
  rw [he, ofPred_forall]
  refine isClosed_iInter fun b ↦ ?_
  rw [ofPred_and, ofPred_and]
  refine (isClosed_le continuous_const (cont n b k)).inter (IsClosed.inter ?_ ?_)
  · simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_le
      (continuous_const.mul (cont n b i).abs) (cont n b k)
  · simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const ((cont n b i).sub (cont n b (i - 1)))

/-- The set given by the strict inequalities is open. -/
theorem isOpen_strict (n : ℕ) (k : ℤ) : IsOpen (strict n k) := by
  rw [strict, ofPred_forall]
  refine isOpen_iInter_of_finite fun b ↦ ?_
  rw [ofPred_and, ofPred_and]
  refine (isOpen_lt continuous_const (cont n b k)).inter (IsOpen.inter ?_ ?_)
  · simp only [ofPred_forall]
    exact isOpen_biInter_finset fun i _ ↦ isOpen_lt
      (continuous_const.mul (cont n b i).abs) (cont n b k)
  · simp only [ofPred_forall]
    exact isOpen_biInter_finset fun i _ ↦ isOpen_lt continuous_const
      ((cont n b i).sub (cont n b (i - 1)))

/-- The strict inequalities imply the weak ones. -/
theorem strict_subset_weak (n : ℕ) (k : ℤ) : strict n k ⊆ weak n k := by
  intro v hv b
  obtain ⟨hb, hl, hr⟩ := hv b
  refine ⟨hb.le, ?_, fun i hi hi' ↦ (hr i (Finset.mem_Ioc.mpr ⟨hi, hi'⟩)).le⟩
  intro i hi
  rcases lt_or_ge i 0 with h | h
  · simpa [extend, entry_left _ h] using hb.le
  exact (hl i (Finset.mem_Ico.mpr ⟨h, hi⟩)).le

/-- For `θ ∈ [0, 1]`, a nonzero solution of the coupled equations that satisfies the weak
inequalities satisfies the strict ones. -/
theorem Coupled.strict_of_weak (s : Coupled n μ θ k P (extend v))
    (c : Certificate n μ k P) (ht : θ ∈ Icc (0 : ℝ) 1) (hne : v ≠ 0) (hv : v ∈ weak n k) :
    v ∈ strict n k := by
  obtain ⟨hk, hkn⟩ := c.range
  have hpos (b : Bool) : 0 < extend v b k := by
    refine lt_of_le_of_ne (hv b).nonneg ?_
    intro h
    have hz : extend v false k = 0 := by
      cases b
      · exact h.symm
      · exact s.eq.trans h.symm
    apply hne
    funext a i
    simpa [extend] using s.zero c ht.1 hv hz a (i : ℤ) (by omega)
  intro b
  refine ⟨hpos b, ?_, ?_⟩
  · intro i hi
    obtain ⟨hi₀, hik⟩ := Finset.mem_Ico.mp hi
    rw [s.same b]
    exact (s.other b).before_strict (c.regular _) hk hkn c.pos (fun h ↦ c.early h _) ht.1 ht.2
      (hv _) (s.same b).symm (hpos _) hi₀ hik
  · intro i hi
    obtain ⟨hik, hin⟩ := Finset.mem_Ioc.mp hi
    have hs := (s.partialRows b).strict_step (i := i - 1) (c.regular b) (hv b) ht.1 ht.2
      (by omega) (by omega) (c.regular _) (s.other b) (hv _) (c.bounds b) c.pos hk
      (fun h ↦ c.early h b k hk le_rfl) (s.same b) (hpos _) (by omega)
    simpa using hs

/-- For `θ = 1`, every nonzero solution of the coupled equations with nonnegative value at `k`
satisfies the strict inequalities. -/
theorem Coupled.mem_strict (s : Coupled n μ 1 k P (extend v))
    (c : Certificate n μ k P) (hne : v ≠ 0) (hp : 0 ≤ extend v false k) :
    v ∈ strict n k := by
  exact continue_kernel (system n μ k P) ((entry n k).comp (LinearMap.proj false))
    (dimension_lt n) (continuous_system n μ k P) (isClosed_weak n k) (isOpen_strict n k)
    (strict_subset_weak n k) (fun _ h ↦ (h false).1)
    (fun w h hw ↦ ((system_eq_zero w).mp h).initial c rfl hw)
    (fun _ ht w hn h hw ↦ ((system_eq_zero w).mp h).strict_of_weak c ht hn hw)
    hne ((system_eq_zero _).mpr s) hp

/-- For `θ = 1`, a solution of the coupled equations with nonnegative value at `k` that satisfies
the last row of the first equation vanishes. -/
theorem Coupled.eq_zero_of_last (s : Coupled n μ 1 k P (extend v))
    (c : Certificate n μ k P) (hp : 0 ≤ extend v false k)
    (hlast : Holds (P false) μ 1 (extend v false) (extend v true) n) :
    v = 0 := by
  by_contra hn
  have hs := s.mem_strict c hn hp
  have hw := strict_subset_weak n k hs
  have hkn := c.range.2.le
  exact (hw false).not_last (c.regular false) c.pos hkn (hs false).1
    ((hw true).nonneg.trans ((hw true).le hkn le_rfl)) hlast

end ManyBody.Pentadiagonal
