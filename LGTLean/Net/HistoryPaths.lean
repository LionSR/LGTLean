/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.HistorySum

/-!
# Histories of events as paths of a Markov kernel, and closed paths

A history of events (`LGT.EventHistory.History`) may be described by more variables than the values
of its links. Let `X` be the states, with a beginning `i g` for each configuration `g` of the links,
and a state `next s U` after the step `s`, and let `K U U'` be the sum of the weights of the steps
from `U` to `U'`.

* `LGT.EventHistory.sum_weight_path_le`: **the sum of the weights of the histories, with a
  nonnegative function of the path of the states, is at most the sum over all paths of the product
  of the numbers `K`**, if `i` is injective.
* `LGT.EventHistory.mul_sum_path_le_closed`: **from open to closed paths.** If all entries of
  `K ^ k` are at least `c ≥ 0`, then `c` times the sum over the paths with `n` steps is at most the
  sum over the closed paths with `n + k` steps.
-/

open Finset Matrix

noncomputable section

namespace LGT.EventHistory

section Lift

variable {E V C G K : Type*} {n : ℕ} {X : Type*} (i : (E → G) → X)
  (next : Step E V C G K → X → X)

/-- The events of one step of a history. -/
def History.step (h : History E V C G K n) (T : Fin n) : Step E V C G K :=
  (fun v ↦ h.turn v T, fun e ↦ h.new e T, fun c ↦ h.mark c T)

/-- **The path of the states.** -/
def path (h : History E V C G K n) : ℕ → X
  | 0 => i h.start
  | T + 1 => if hT : T < n then next (h.step ⟨T, hT⟩) (path h T) else path h T

theorem path_succ (h : History E V C G K n) (T : Fin n) :
    path i next h (T + 1) = next (h.step T) (path i next h T) := by
  rw [path, dite_eq_left T.isLt]

theorem path_snoc (h : History E V C G K n) (s : Step E V C G K) :
    ∀ T ≤ n, path i next (snoc h s) T = path i next h T
  | 0, _ => rfl
  | T + 1, hT => by
    have h1 := path_snoc h s T (Nat.le_of_succ_le hT)
    have h2 := path_succ i next (snoc h s) (Fin.castSucc ⟨T, hT⟩)
    have h3 := path_succ i next h ⟨T, hT⟩
    have h4 : (snoc h s).step (Fin.castSucc ⟨T, hT⟩) = h.step ⟨T, hT⟩ := by
      simp only [History.step, snoc, Fin.snoc_castSucc]
    rw [h4] at h2
    exact h2.trans ((congrArg _ h1).trans h3.symm)

theorem path_snoc_last (h : History E V C G K n) (s : Step E V C G K) :
    path i next (snoc h s) (n + 1) = next s (path i next h n) := by
  have h2 := path_succ i next (snoc h s) (Fin.last n)
  have h4 : (snoc h s).step (Fin.last n) = s := by
    simp only [History.step, snoc, Fin.snoc_last]
  rw [h4] at h2
  exact h2.trans (congrArg _ (path_snoc i next h s n le_rfl))

variable {i next} {𝓛 : Lines E V G K} {π : X → E → G}

/-- The values of the links are those of the state. -/
theorem proj_path (hi : ∀ g, π (i g) = g) (hn : ∀ s U, π (next s U) = s.next 𝓛 (π U))
    (h : History E V C G K n) : ∀ T, π (path i next h T) = fun e ↦ val 𝓛 h e T
  | 0 => hi _
  | T + 1 => by
    have h1 := proj_path hi hn h T
    by_cases hT : T < n
    · have h2 := path_succ i next h ⟨T, hT⟩
      dsimp only at h2
      rw [h2, hn, h1]
      funext e
      exact (val_succ 𝓛 h e ⟨T, hT⟩).symm
    · rw [path, dite_eq_right hT, h1]
      funext e
      rw [val, dite_eq_right hT]

variable [Fintype E] [Fintype V] [Fintype C] [Fintype G] [Fintype K] [DecidableEq E]
  [DecidableEq V] [DecidableEq C] [Fintype X] {sat : C → (E → G) → Prop}
  {w : StepFactors E V C G K} {k : X → X → ℝ}

open scoped Classical in
/-- **The sum over the histories as a sum over paths.** -/
theorem sum_weight_path_le (hi : ∀ g, π (i g) = g) (hn : ∀ s U, π (next s U) = s.next 𝓛 (π U))
    (hk : ∀ U U', 0 ≤ k U U') (hsum : ∀ (U : X) (f : X → ℝ),
      (∑ s : Step E V C G K, if s.Valid 𝓛 sat (π U) then w.prod s * f (next s U) else 0) =
        ∑ U', k U U' * f U') :
    ∀ (n : ℕ) (Φ : (Fin (n + 1) → X) → ℝ), (∀ γ, 0 ≤ Φ γ) →
      ∑ h : History E V C G K n, weight 𝓛 sat (w.toFactors n) h *
          Φ (fun T ↦ path i next h T) ≤
        ∑ γ : Fin (n + 1) → X, (∏ T : Fin n, k (γ T.castSucc) (γ T.succ)) * Φ γ := fun n ↦ by
  induction n with
  | zero =>
    intro Φ hΦ
    have hinj : Function.Injective fun h : History E V C G K 0 ↦
        (fun T ↦ path i next h T : Fin 1 → X) := fun h h' hh ↦ by
      have h1 : i h.start = i h'.start := congrFun hh 0
      have h2 : h.start = h'.start := by rw [← hi h.start, h1, hi]
      ext1 <;> funext x <;> try funext T
      · exact congrFun h2 x
      all_goals exact T.elim0
    calc _ = ∑ h : History E V C G K 0, Φ (fun T ↦ path i next h T) := by
          refine sum_congr rfl fun h _ ↦ ?_
          have h1 : Valid 𝓛 sat h := fun _ T ↦ T.elim0
          rw [weight, ite_eq_left h1]
          simp [Factors.prod, StepFactors.toFactors]
      _ = ∑ γ ∈ univ.image fun h : History E V C G K 0 ↦
            (fun T ↦ path i next h T : Fin 1 → X), Φ γ :=
          (sum_image fun h _ h' _ hh ↦ hinj hh).symm
      _ ≤ ∑ γ, Φ γ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun γ _ _ ↦ hΦ γ
      _ = _ := by simp
  | succ n ih =>
    intro Φ hΦ
    have h1 := ih (fun γ ↦ ∑ U, k (γ (Fin.last n)) U * Φ (Fin.snoc γ U))
      fun γ ↦ sum_nonneg fun U _ ↦ mul_nonneg (hk _ _) (hΦ _)
    refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
    · rw [← Equiv.sum_comp snocEquiv, Fintype.sum_prod_type]
      refine sum_congr rfl fun h _ ↦ ?_
      change ∑ s, weight 𝓛 sat (w.toFactors (n + 1)) (snoc h s) *
        Φ (fun T ↦ path i next (snoc h s) T) = _
      have h2 : ∀ s, (fun T : Fin (n + 1 + 1) ↦ path i next (snoc h s) T) =
          Fin.snoc (fun T : Fin (n + 1) ↦ path i next h T) (next s (path i next h n)) := fun s ↦ by
        funext T
        refine Fin.lastCases ?_ (fun T ↦ ?_) T
        · rw [Fin.snoc_last]
          exact path_snoc_last i next h s
        · rw [Fin.snoc_castSucc]
          exact path_snoc i next h s T (Nat.le_of_lt_succ T.isLt)
      have h3 := hsum (path i next h n) fun U ↦
        Φ (Fin.snoc (fun T : Fin (n + 1) ↦ path i next h T) U)
      change _ = weight 𝓛 sat (w.toFactors n) h * ∑ U, k (path i next h n) U *
        Φ (Fin.snoc (fun T : Fin (n + 1) ↦ path i next h T) U)
      rw [← h3, mul_sum]
      refine sum_congr rfl fun s _ ↦ ?_
      rw [h2, proj_path hi hn h n]
      simp only [weight, valid_snoc, prod_snoc]
      by_cases h4 : Valid 𝓛 sat h <;> by_cases h5 : s.Valid 𝓛 sat fun e ↦ val 𝓛 h e n
      · simp only [h4, h5, and_self, ite_true]
        ring
      all_goals simp [h4, h5]
    · rw [← Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (n + 1 + 1) ↦ X), Fintype.sum_prod_type_right]
      refine sum_congr rfl fun γ _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun U _ ↦ ?_
      change _ = (∏ T : Fin (n + 1), k ((Fin.snoc γ U : Fin (n + 1 + 1) → X) T.castSucc)
        ((Fin.snoc γ U : Fin (n + 1 + 1) → X) T.succ)) * Φ (Fin.snoc γ U)
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, ← Fin.castSucc_succ]
      ring

end Lift

/-! ### Closed paths -/

section Closed

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The sum over paths whose ends are joined by a matrix `M`; the function `Φ` looks at the first
`n` steps only. -/
theorem sum_path_join (k : Matrix X X ℝ) {n : ℕ} (Φ : (Fin (n + 1) → X) → ℝ) :
    ∀ (j : ℕ) (M : Matrix X X ℝ), ∑ γ : Fin (n + j + 1) → X,
      (∏ T : Fin (n + j), k (γ T.castSucc) (γ T.succ)) * M (γ (Fin.last _)) (γ 0) *
        Φ (fun T ↦ γ (Fin.castLE (by omega) T)) =
      ∑ γ : Fin (n + 1) → X, (∏ T : Fin n, k (γ T.castSucc) (γ T.succ)) *
        (k ^ j * M) (γ (Fin.last _)) (γ 0) * Φ γ := fun j ↦ by
  induction j with
  | zero =>
    intro M
    rw [pow_zero, one_mul]
    rfl
  | succ j ih =>
    intro M
    rw [pow_succ, mul_assoc, ← ih (k * M)]
    refine (Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (n + j + 1 + 1) ↦ X) _).symm.trans ?_
    rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun γ _ ↦ ?_
    have h1 : ∀ U, (∏ T : Fin (n + j + 1), k ((Fin.snoc γ U : Fin (n + j + 1 + 1) → X) T.castSucc)
        ((Fin.snoc γ U : Fin (n + j + 1 + 1) → X) T.succ)) =
        (∏ T : Fin (n + j), k (γ T.castSucc) (γ T.succ)) * k (γ (Fin.last _)) U := fun U ↦ by
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, ← Fin.castSucc_succ]
    have h2 : ∀ U, (fun T : Fin (n + 1) ↦ (Fin.snoc γ U : Fin (n + j + 1 + 1) → X)
        (Fin.castLE (by omega) T)) = fun T ↦ γ (Fin.castLE (by omega) T) :=
      fun U ↦ funext fun T ↦ by
      have h3 : (Fin.castLE (by omega) T : Fin (n + j + 1 + 1)) =
          Fin.castSucc (Fin.castLE (by omega) T : Fin (n + j + 1)) := rfl
      rw [h3, Fin.snoc_castSucc]
    have h3 : ∀ U, (Fin.snoc γ U : Fin (n + j + 1 + 1) → X) 0 = γ 0 := fun U ↦ by
      have h3 : (0 : Fin (n + j + 1 + 1)) = Fin.castSucc 0 := rfl
      rw [h3, Fin.snoc_castSucc]
    calc _ = ∑ U, (∏ T : Fin (n + j), k (γ T.castSucc) (γ T.succ)) * k (γ (Fin.last _)) U *
          M U (γ 0) * Φ (fun T ↦ γ (Fin.castLE (by omega) T)) := by
          refine sum_congr rfl fun U _ ↦ ?_
          have h4 := h1 U
          have h5 := h2 U
          have h6 := h3 U
          change (∏ T : Fin (n + j + 1), k ((Fin.snoc γ U : Fin (n + j + 1 + 1) → X) T.castSucc)
            ((Fin.snoc γ U : Fin (n + j + 1 + 1) → X) T.succ)) *
            M ((Fin.snoc γ U : Fin (n + j + 1 + 1) → X) (Fin.last _))
              ((Fin.snoc γ U : Fin (n + j + 1 + 1) → X) 0) *
            Φ (fun T : Fin (n + 1) ↦ (Fin.snoc γ U : Fin (n + j + 1 + 1) → X)
              (Fin.castLE (by omega) T)) = _
          rw [h4, h5, h6, Fin.snoc_last]
      _ = _ := by
          rw [Matrix.mul_apply, mul_sum, sum_mul]
          exact sum_congr rfl fun U _ ↦ by ring

/-- **From open to closed paths.** -/
theorem mul_sum_path_le_closed {k : Matrix X X ℝ} (hk : ∀ U U', 0 ≤ k U U') {n j R : ℕ} [NeZero R]
    (hR : R = n + j + 1) {c : ℝ} (hc : ∀ U U', c ≤ (k ^ (j + 1)) U U')
    {Φ : (Fin (n + 1) → X) → ℝ} (hΦ : ∀ γ, 0 ≤ Φ γ) :
    c * ∑ γ : Fin (n + 1) → X, (∏ T : Fin n, k (γ T.castSucc) (γ T.succ)) * Φ γ ≤
      ∑ s : ZMod R → X, (∏ t, k (s t) (s (t + 1))) * Φ (fun T ↦ s ((T : ℕ) : ZMod R)) := by
  subst hR
  have h1 : ∑ s : ZMod (n + j + 1) → X, (∏ t, k (s t) (s (t + 1))) *
      Φ (fun T ↦ s ((T : ℕ) : ZMod (n + j + 1))) = ∑ γ : Fin (n + j + 1) → X,
        (∏ T : Fin (n + j), k (γ T.castSucc) (γ T.succ)) * k (γ (Fin.last _)) (γ 0) *
          Φ (fun T ↦ γ (Fin.castLE (by omega) T)) := by
    change ∑ s : Fin (n + j + 1) → X, (∏ t : Fin (n + j + 1), k (s t) (s (t + 1))) * _ = _
    refine sum_congr rfl fun s _ ↦ ?_
    rw [Fin.prod_univ_castSucc]
    have h2 : Fin.last (n + j) + 1 = 0 := Fin.last_add_one _
    simp only [h2, Fin.coeSucc_eq_succ]
    congr 2
    funext T
    refine congrArg s (Fin.ext ?_)
    exact (ZMod.val_natCast (n + j + 1) T).trans (Nat.mod_eq_of_lt (by omega))
  rw [h1, sum_path_join k Φ j k, mul_sum]
  refine sum_le_sum fun γ _ ↦ ?_
  have h2 : 0 ≤ ∏ T : Fin n, k (γ T.castSucc) (γ T.succ) := prod_nonneg fun _ _ ↦ hk _ _
  have h3 := hc (γ (Fin.last _)) (γ 0)
  rw [pow_succ] at h3
  calc _ = (∏ T : Fin n, k (γ T.castSucc) (γ T.succ)) * Φ γ * c := by ring
    _ ≤ (∏ T : Fin n, k (γ T.castSucc) (γ T.succ)) * Φ γ * (k ^ j * k) (γ (Fin.last _)) (γ 0) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg h2 (hΦ γ))
    _ = _ := by ring

end Closed

end LGT.EventHistory

end
