/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.SpinHalfChain
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Basic

/-!
# The hops connect all paths of spins

The paths of spins of `N` vertices (`LGT.SpinHalfChain.IsPath`) start and end at the spin zero and
have no negative spin. A hop moves one fermion between neighbouring vertices.

* `LGT.SpinHalfChain.exists_step`: if a path has a vertex `k` with fewer than two fermions, and the
  next vertex is not empty, then a fermion can hop to `k`, except between two vertices that both
  raise or both lower the spin.
* `LGT.SpinHalfChain.eq_of_stuck`: two paths without such a hop, with the same number of fermions
  and the same vertices outside an interval, are equal.
* `LGT.SpinHalfChain.eq_of_closed`: **the hops in an interval connect all paths with the same
  number of fermions and the same vertices outside.**

The statements mention no gauge theory; the file moves to QICLean.
-/

namespace LGT

namespace SpinHalfChain

/-- A path of spins of `N` vertices from zero to zero without a negative spin. -/
structure IsPath (N : ℕ) (s : ℕ → Site) : Prop where
  empty : ∀ v, N ≤ v → s v = .empty
  nonneg : ∀ k ≤ N, 0 ≤ spin s k
  last : spin s N = 0

theorem finite_setOf_isPath (N : ℕ) : {s | IsPath N s}.Finite := by
  refine Set.Finite.of_injOn (f := fun s (i : Fin N) ↦ s i) (t := Set.univ)
    (fun _ _ ↦ Set.mem_univ _) (fun s hs s' hs' h ↦ ?_) Set.finite_univ
  funext v
  rcases Nat.lt_or_ge v N with hv | hv
  · exact congrFun h ⟨v, hv⟩
  · rw [hs.empty v hv, hs'.empty v hv]

variable {N l r : ℕ} {s s' : ℕ → Site}

theorem replace_of_ne {n : ℕ} {a b : Site} {v : ℕ} (h1 : v ≠ n) (h2 : v ≠ n + 1) :
    replace s n a b v = s v := by
  rw [replace, ite_eq_right h1, ite_eq_right h2]

theorem replace_left (n : ℕ) (a b : Site) : replace s n a b n = a := by
  rw [replace, ite_eq_left rfl]

theorem replace_right (n : ℕ) (a b : Site) : replace s n a b (n + 1) = b := by
  rw [replace, ite_eq_right (by omega), ite_eq_left rfl]

/-- The hop does not change the sum of the steps. -/
theorem step_add_step {d : ℤ} {a b a' b' : Site} (h : coef d a b a' b' ≠ 0) :
    a'.step + b'.step = a.step + b.step := by
  revert h
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [coef, Site.step]

/-- The hop moves one fermion. -/
theorem number_of_coef {d : ℤ} {a b a' b' : Site} (h : coef d a b a' b' ≠ 0) :
    a'.number = a.number + 1 ∧ b.number = b'.number + 1 := by
  revert h
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp [coef, Site.number]

theorem spin_replace_of_le {n k : ℕ} (a b : Site) (hk : k ≤ n) :
    spin (replace s n a b) k = spin s k :=
  spin_congr fun _ hv ↦ replace_of_ne (by omega) (by omega)

theorem spin_replace_of_lt {n k : ℕ} {a b : Site} (hk : n + 1 < k)
    (h : a.step + b.step = (s n).step + (s (n + 1)).step) :
    spin (replace s n a b) k = spin s k := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [spin_succ, spin_succ, spin_succ, spin_succ, replace_left, replace_right,
      spin_replace_of_le a b le_rfl]
    linarith
  | succ k hk ih => rw [spin_succ, spin_succ, ih, replace_of_ne (by omega) (by omega)]

/-- A path after a hop is a path if the spin between the two vertices is not negative. -/
theorem IsPath.replace (h : IsPath N s) {n : ℕ} (hn : n + 2 ≤ N) {a b : Site}
    (hab : a.step + b.step = (s n).step + (s (n + 1)).step) (h0 : 0 ≤ spin s n + a.step) :
    IsPath N (replace s n a b) where
  empty v hv := by rw [replace_of_ne (by omega) (by omega), h.empty v hv]
  nonneg k hk := by
    rcases Nat.lt_trichotomy k (n + 1) with h1 | rfl | h1
    · rw [spin_replace_of_le a b (by omega)]
      exact h.nonneg k hk
    · rw [spin_succ, spin_replace_of_le a b le_rfl, replace_left]
      exact h0
    · rw [spin_replace_of_lt h1 hab]
      exact h.nonneg k hk
  last := by rw [spin_replace_of_lt (by omega) hab, h.last]

/-- The number of fermions of a path. -/
def total (N : ℕ) (s : ℕ → Site) : ℕ := ∑ k ∈ Finset.range N, (s k).number

/-- The first moment of the positions of the fermions. -/
def moment (N : ℕ) (s : ℕ → Site) : ℕ := ∑ k ∈ Finset.range N, k * (s k).number

theorem sum_replace {n : ℕ} (hn : n + 2 ≤ N) (a b : Site) (f : ℕ → Site → ℕ) :
    ∑ k ∈ Finset.range N, f k (replace s n a b k) + (f n (s n) + f (n + 1) (s (n + 1))) =
      ∑ k ∈ Finset.range N, f k (s k) + (f n a + f (n + 1) b) := by
  have key : ∀ g : ℕ → ℕ, ∑ k ∈ Finset.range N, g k =
      ∑ k ∈ (Finset.range N).erase n |>.erase (n + 1), g k + (g n + g (n + 1)) := fun g ↦ by
    rw [← Finset.sum_erase_add _ g (Finset.mem_range.2 (by omega : n < N)),
      ← Finset.sum_erase_add _ g (Finset.mem_erase.2
        ⟨(by omega : n + 1 ≠ n), Finset.mem_range.2 (by omega : n + 1 < N)⟩)]
    ring
  rw [key, key fun k ↦ f k (s k), replace_left, replace_right]
  have h1 : ∑ k ∈ (Finset.range N).erase n |>.erase (n + 1), f k (replace s n a b k) =
      ∑ k ∈ (Finset.range N).erase n |>.erase (n + 1), f k (s k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      simp only [Finset.mem_erase] at hk
      rw [replace_of_ne hk.2.1 hk.1]
  rw [h1]
  ring

/-- **A step to the left**: if the vertex `k` has room, the next one is not empty, and they are not
both raising or both lowering, then a hop gives another path. -/
theorem exists_step (h : IsPath N s) {k : ℕ} (hk : k + 2 ≤ N) (h1 : s k ≠ .full)
    (h2 : s (k + 1) ≠ .empty) (h3 : s k = .empty ∨ s k ≠ s (k + 1)) :
    ∃ a b, coef (spin s k) (s k) (s (k + 1)) a b ≠ 0 ∧ IsPath N (replace s k a b) := by
  have h4 := h.nonneg k (by omega)
  have h5 := h.nonneg (k + 1) (by omega)
  have h6 := h.nonneg (k + 2) hk
  rw [spin_succ] at h6
  have h7 : (spin s k : ℝ) + 1 ≠ 0 := by exact_mod_cast (by omega : spin s k + 1 ≠ 0)
  have h8 : (spin s k : ℝ) + 2 ≠ 0 := by exact_mod_cast (by omega : spin s k + 2 ≠ 0)
  have key : ∀ a b, coef (spin s k) (s k) (s (k + 1)) a b ≠ 0 → 0 ≤ spin s k + a.step →
      ∃ a b, coef (spin s k) (s k) (s (k + 1)) a b ≠ 0 ∧ IsPath N (replace s k a b) :=
    fun a b hab h0 ↦ ⟨a, b, hab, h.replace hk (step_add_step hab) h0⟩
  rw [spin_succ] at h5 h6
  cases ha : s k <;> cases hb : s (k + 1) <;> simp only [ha, hb, Site.step, ne_eq, reduceCtorEq,
    not_true_eq_false, not_false_eq_true, or_true, or_self] at h1 h2 h3 h5 h6 key ⊢
  · exact key .up .empty (by simp [coef]) (by dsimp only; omega)
  · exact key .down .empty (by simp [coef]) (by dsimp only; omega)
  · exact key .up .down (by simpa [coef] using h7) (by dsimp only; omega)
  · exact key .full .empty (by simpa [coef] using h8) (by dsimp only; omega)
  · exact key .full .up (by simp [coef]) (by dsimp only; omega)
  · refine key .full .empty ?_ (by dsimp only; omega)
    simp only [coef, Int.cast_eq_zero]
    omega
  · exact key .full .down (by simp [coef]) (by dsimp only; omega)

/-- No fermion can hop to the left in the interval from `l` to `r`. -/
def IsStuck (l r : ℕ) (s : ℕ → Site) : Prop :=
  ∀ k, l ≤ k → k < r → s k ≠ .full → s (k + 1) ≠ .empty → s k ≠ .empty ∧ s k = s (k + 1)

/-- The number of fermions from `k` to `r`. -/
def tailNumber (r : ℕ) (s : ℕ → Site) (k : ℕ) : ℤ := ∑ j ∈ Finset.Ico k (r + 1), ((s j).number : ℤ)

/-- The change of the spin from `k` to `r`. -/
def tailStep (r : ℕ) (s : ℕ → Site) (k : ℕ) : ℤ := ∑ j ∈ Finset.Ico k (r + 1), (s j).step

theorem tailNumber_eq {k : ℕ} (hk : k ≤ r) :
    tailNumber r s k = (s k).number + tailNumber r s (k + 1) := by
  rw [tailNumber, Finset.sum_eq_sum_Ico_succ_bot (by omega), tailNumber]

theorem tailStep_eq {k : ℕ} (hk : k ≤ r) :
    tailStep r s k = (s k).step + tailStep r s (k + 1) := by
  rw [tailStep, Finset.sum_eq_sum_Ico_succ_bot (by omega), tailStep]

theorem abs_tailStep_le (k : ℕ) : |tailStep r s k| ≤ tailNumber r s k := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  cases s j <;> simp [Site.step, Site.number]

/-- The vertices after a vertex with fewer than two fermions in a stuck path. -/
theorem IsStuck.tail (h : IsStuck l r s) {k : ℕ} (hl : l ≤ k) (hk : k ≤ r) :
    (s k = .empty → tailNumber r s k = 0) ∧ (s k = .up → tailStep r s k = tailNumber r s k) ∧
      (s k = .down → -tailStep r s k = tailNumber r s k) := by
  induction hj : r - k generalizing k with
  | zero =>
    obtain rfl : k = r := by omega
    rw [tailNumber_eq le_rfl, tailStep_eq le_rfl]
    simp only [tailNumber, tailStep, Finset.Ico_self, Finset.sum_empty, add_zero]
    refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_, fun h1 ↦ ?_⟩ <;> simp [h1, Site.number, Site.step]
  | succ j ih =>
    obtain ⟨i1, i2, i3⟩ := ih (k := k + 1) (by omega) (by omega) (by omega)
    have h1 := h k hl (by omega)
    have h2 := abs_tailStep_le (r := r) (s := s) (k + 1)
    rw [abs_le] at h2
    rw [tailNumber_eq hk, tailStep_eq hk]
    cases ha : s k <;> cases hb : s (k + 1) <;>
      simp only [ha, hb, ne_eq, reduceCtorEq, not_true_eq_false, not_false_eq_true,
        and_false, forall_const, Site.number, Site.step, true_and, and_true, false_implies,
        Nat.cast_zero, Nat.cast_one] at h1 i1 i2 i3 ⊢ <;> omega

/-- The first vertex of the tail of a stuck path is determined by the two sums. -/
theorem IsStuck.eq_of_tail (h : IsStuck l r s) (h' : IsStuck l r s') {k : ℕ} (hl : l ≤ k)
    (hk : k ≤ r) (h1 : tailNumber r s k = tailNumber r s' k)
    (h2 : tailStep r s k = tailStep r s' k) : s k = s' k := by
  obtain ⟨i1, i2, i3⟩ := h.tail hl hk
  obtain ⟨j1, j2, j3⟩ := h'.tail hl hk
  have a1 := abs_le.1 (abs_tailStep_le (r := r) (s := s) (k + 1))
  have a2 := abs_le.1 (abs_tailStep_le (r := r) (s := s') (k + 1))
  rw [tailNumber_eq hk] at h1 i1 i2 i3
  rw [tailNumber_eq hk] at h1 j1 j2 j3
  rw [tailStep_eq hk] at h2 i2 i3
  rw [tailStep_eq hk] at h2 j2 j3
  cases ha : s k <;> cases hb : s' k <;>
    simp only [ha, hb, reduceCtorEq, forall_const, Site.number, Site.step, false_implies,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h1 h2 i1 i2 i3 j1 j2 j3 ⊢ <;> omega

/-- **Two stuck paths are equal** if they have the same number of fermions and the same vertices
outside the interval. -/
theorem eq_of_stuck (h : IsPath N s) (h' : IsPath N s') (hr : r < N) (hst : IsStuck l r s)
    (hst' : IsStuck l r s') (hout : ∀ k < N, k < l ∨ r < k → s k = s' k)
    (ht : total N s = total N s') : s = s' := by
  have key : ∀ k ≤ r + 1, ∀ j < k, s j = s' j := fun k ↦ by
    induction k with
    | zero => exact fun _ j hj ↦ absurd hj (by omega)
    | succ k ih =>
      intro hk j hj
      have ih := ih (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | rfl
      · exact ih j h1
      rcases Nat.lt_or_ge j l with h1 | h1
      · exact hout j (by omega) (.inl h1)
      have split : ∀ f : ℕ → ℤ, ∑ i ∈ Finset.range N, f i = ∑ i ∈ Finset.range j, f i +
          (∑ i ∈ Finset.Ico j (r + 1), f i + ∑ i ∈ Finset.Ico (r + 1) N, f i) := fun f ↦ by
        rw [Finset.sum_Ico_consecutive _ (by omega) (by omega), ← Finset.sum_range_add_sum_Ico _
          (by omega : j ≤ N)]
      have e1 : ∀ f : Site → ℤ, ∑ i ∈ Finset.range j, f (s i) = ∑ i ∈ Finset.range j, f (s' i) :=
        fun f ↦ Finset.sum_congr rfl fun i hi ↦ by rw [ih i (Finset.mem_range.1 hi)]
      have e2 : ∀ f : Site → ℤ, ∑ i ∈ Finset.Ico (r + 1) N, f (s i) =
          ∑ i ∈ Finset.Ico (r + 1) N, f (s' i) := fun f ↦ Finset.sum_congr rfl fun i hi ↦ by
        have := Finset.mem_Ico.1 hi
        rw [hout i this.2 (.inr (by omega))]
      refine hst.eq_of_tail hst' h1 (by omega) ?_ ?_
      · have h2 : ∑ i ∈ Finset.range N, ((s i).number : ℤ) =
            ∑ i ∈ Finset.range N, ((s' i).number : ℤ) := by exact_mod_cast ht
        rw [split, split fun i ↦ ((s' i).number : ℤ), e1 fun a ↦ (a.number : ℤ),
          e2 fun a ↦ (a.number : ℤ)] at h2
        exact add_right_cancel (add_left_cancel h2)
      · have h2 : ∑ i ∈ Finset.range N, (s i).step = ∑ i ∈ Finset.range N, (s' i).step :=
          h.last.trans h'.last.symm
        rw [split, split fun i ↦ (s' i).step, e1 Site.step, e2 Site.step] at h2
        exact add_right_cancel (add_left_cancel h2)
  funext v
  rcases Nat.lt_or_ge v N with hv | hv
  · rcases Nat.lt_or_ge r v with h1 | h1
    · exact hout v hv (.inr h1)
    · exact key (r + 1) le_rfl v (by omega)
  · rw [h.empty v hv, h'.empty v hv]

/-- The paths with `K` fermions and given vertices outside the interval from `l` to `r`. -/
def pathSet (N l r K : ℕ) (u : ℕ → Site) : Set (ℕ → Site) :=
  {s | IsPath N s ∧ total N s = K ∧ ∀ k < N, k < l ∨ r < k → s k = u k}

/-- **The hops in an interval connect the paths with the same number of fermions and the same
vertices outside.** A set of paths that is closed under the hops in both directions, and not empty,
contains all of them. -/
theorem eq_of_closed {K : ℕ} {u : ℕ → Site} (hr : r < N) {Z : Set (ℕ → Site)}
    (hZ : Z ⊆ pathSet N l r K u) (hne : Z.Nonempty)
    (hcl : ∀ s ∈ pathSet N l r K u, ∀ k, l ≤ k → k < r → ∀ a b,
      coef (spin s k) (s k) (s (k + 1)) a b ≠ 0 → replace s k a b ∈ pathSet N l r K u →
        (s ∈ Z ↔ replace s k a b ∈ Z)) :
    Z = pathSet N l r K u := by
  have hstep : ∀ s ∈ pathSet N l r K u, ¬IsStuck l r s → ∃ k a b, l ≤ k ∧ k < r ∧
      coef (spin s k) (s k) (s (k + 1)) a b ≠ 0 ∧ replace s k a b ∈ pathSet N l r K u ∧
        moment N (replace s k a b) < moment N s := fun s hs hst ↦ by
    simp only [IsStuck, not_forall] at hst
    obtain ⟨k, hlk, hkr, h1, h2, h3⟩ := hst
    have h3 : s k = .empty ∨ s k ≠ s (k + 1) := by tauto
    obtain ⟨a, b, hab, hp⟩ := exists_step hs.1 (by omega : k + 2 ≤ N) h1 h2 h3
    obtain ⟨n1, n2⟩ := number_of_coef hab
    refine ⟨k, a, b, hlk, hkr, hab, ⟨hp, ?_, fun j hj hj' ↦ ?_⟩, ?_⟩
    · have h4 := sum_replace (s := s) (by omega : k + 2 ≤ N) a b fun _ a ↦ a.number
      have h5 := hs.2.1
      simp only [total] at h5 ⊢
      omega
    · rw [replace_of_ne (by omega) (by omega)]
      exact hs.2.2 j hj hj'
    · have h4 := sum_replace (s := s) (by omega : k + 2 ≤ N) a b fun j a ↦ j * a.number
      simp only [n1, n2] at h4
      simp only [moment]
      nlinarith
  have hdown : ∀ s ∈ pathSet N l r K u, ∃ s₀ ∈ pathSet N l r K u, IsStuck l r s₀ ∧
      (s ∈ Z ↔ s₀ ∈ Z) := fun s ↦ by
    induction hm : moment N s using Nat.strong_induction_on generalizing s with
    | _ m ih =>
      intro hs
      by_cases hst : IsStuck l r s
      · exact ⟨s, hs, hst, Iff.rfl⟩
      · obtain ⟨k, a, b, h1, h2, h3, h4, h5⟩ := hstep s hs hst
        obtain ⟨s₀, i1, i2, i3⟩ := ih _ (hm ▸ h5) _ rfl h4
        exact ⟨s₀, i1, i2, (hcl s hs k h1 h2 a b h3 h4).trans i3⟩
  refine hZ.antisymm fun s hs ↦ ?_
  obtain ⟨z, hz⟩ := hne
  obtain ⟨s₀, i1, i2, i3⟩ := hdown s hs
  obtain ⟨z₀, j1, j2, j3⟩ := hdown z (hZ hz)
  have h1 : s₀ = z₀ := eq_of_stuck i1.1 j1.1 hr i2 j2
    (fun k hk hk' ↦ (i1.2.2 k hk hk').trans (j1.2.2 k hk hk').symm) (i1.2.1.trans j1.2.1.symm)
  rw [i3, h1, ← j3]
  exact hz

end SpinHalfChain

end LGT
