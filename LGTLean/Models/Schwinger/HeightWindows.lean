/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.HeightOrdering

/-!
# Chains of `N - 2`, `N - 1` and `N` sites

Let `F_b(x, y)` be the lowest energy of the height configurations of the staggered chain on `b`
sites from `x` to `y` (`LGT.HeightSystem.windowEnergy`), and `N = 2 k + 2`. The exchange of a
chain on `N - 1` sites with a translated one gives

* `windowEnergy_add_le` — `F_N(0, 0) + F_{N-2}(0, 0) ≤ 2 F_{N-1}(0, 0)`;
* `windowEnergy_add_add_le` — `F_N(0, 0) + F_{N-2}(0, 0) + J ≤ 2 F_{N-1}(0, -1)`.

The paper version is `docs/conjectures/charge_sector_ordering.md`, section 5, (e) and (f).
-/

open Finset

noncomputable section

namespace LGT

namespace HeightSystem

open HeightExchange WalkEnergy

variable {k : ℕ} {J w : ℝ}

instance (b : ℕ) (x : ℤ) : Nonempty (Conf (window k b) (endValue k x x)) :=
  ⟨⟨fun _ ↦ x, fun i j _ ↦ by
    rw [sub_self, lower]
    split_ifs <;> simp, fun j _ ↦ by simp [endValue]⟩⟩

instance (b : ℕ) (x : ℤ) : Nonempty (Conf (window' k b) (endValue' k x x)) :=
  ⟨⟨fun _ ↦ x, fun i j _ ↦ by
    rw [sub_self, lower]
    split_ifs <;> simp, fun j _ ↦ by simp [endValue']⟩⟩

/-- The chain on `b ≥ 2` sites has a configuration from `0` to `-1`. -/
theorem nonempty_window {b : ℕ} (hb : 2 ≤ b) :
    Nonempty (Conf (window k b) (endValue k 0 (-1))) := by
  refine ⟨⟨fun j ↦ if (j : ℕ) < 2 then 0 else -1, fun i j hij ↦ ?_, fun j hj ↦ ?_⟩⟩
  · simp only [lower]
    split_ifs <;> omega
  · simp only [window, endValue] at hj ⊢
    split_ifs <;> omega

/-- **(e)** `F_N(0, 0) + F_{N-2}(0, 0) ≤ 2 F_{N-1}(0, 0)`. On the first and on the last common
column the two paths may be equal; the exchange needs only that their difference does not change
its sign there. -/
theorem windowEnergy_add_le (hJ : 0 ≤ J) (hw : 0 ≤ w) (m : ℝ) :
    windowEnergy k (2 * k + 2) J w m 0 0 + windowEnergy k (2 * k) J w m 0 0 ≤
      2 * windowEnergy k (2 * k + 1) J w m 0 0 := by
  have key := energy_add_le (m := m) (u₁ := windowWeight k (2 * k + 1))
    (u₂ := windowWeight' k (2 * k + 2)) (u₃ := windowWeight k (2 * k + 2))
    (u₄ := windowWeight' k (2 * k + 1)) (F₁ := window k (2 * k + 1)) (F₂ := window' k (2 * k + 2))
    (F₃ := window k (2 * k + 2)) (F₄ := window' k (2 * k + 1))
    (f₁ := endValue k 0 0) (f₂ := endValue' k 0 0) (f₃ := endValue k 0 0)
    (f₄ := endValue' k 0 0) hJ hw (fun j ↦ (j : ℕ) = 1) 0 0 ?_ ?_
  · have key' : windowEnergy k (2 * k + 2) J w m 0 0 + windowEnergy' k (2 * k + 1) J w m 0 0 +
        J * ((0 : ℤ) : ℝ) ≤
      windowEnergy k (2 * k + 1) J w m 0 0 + windowEnergy' k (2 * k + 2) J w m 0 0 := key
    have e1 := windowEnergy'_neg (k := k) (b := 2 * k) (by omega) J w m 0 0
    have e2 := windowEnergy'_neg (k := k) (b := 2 * k + 1) (by omega) J w m 0 0
    rw [neg_zero] at e1 e2
    rw [e1, show 2 * k + 2 = 2 * k + 1 + 1 by ring, e2] at key'
    push_cast at key'
    linarith
  · intro P Q hsP _ hP hQ j hj
    have h1 := hsP 0 j (by simp [hj])
    have h2 := hP 0 (.inl rfl)
    have h3 := hQ j (.inl hj.le)
    simp only [endValue, endValue', lower, hj] at h1 h2 h3
    norm_num at h1 h2 h3
    omega
  · intro P Q P' Q' c hP hQ hs
    have p : ∀ j : Fin (2 * k + 3 + 1), (j : ℕ) = 0 ∨ 2 * k + 1 ≤ (j : ℕ) → P j = 0 := by
      intro j hj
      rw [hP j hj]
      simp [endValue]
    have q : ∀ j : Fin (2 * k + 3 + 1), (j : ℕ) ≤ 1 ∨ 2 * k + 2 ≤ (j : ℕ) → Q j = 0 := by
      intro j hj
      rw [hQ j hj]
      simp [endValue']
    have qn : 0 ≤ Q ⟨2 * k + 1, by omega⟩ := by
      have h1 := hs.steps₂ ⟨2 * k + 1, by omega⟩ ⟨2 * k + 2, by omega⟩ rfl
      rw [q ⟨2 * k + 2, by omega⟩ (.inr le_rfl)] at h1
      have h2 : ¬ (2 * k + 2) % 2 = 1 := by omega
      simp only [lower, h2, ite_false] at h1
      omega
    -- the columns `0`, `1` and those from `N - 1` on
    have hl : ∀ j : Fin (2 * k + 3 + 1), (j : ℕ) ≤ 1 → P' j = P j ∧ Q' j = 0 := by
      intro j hj
      by_cases hc : c j
      · have h1 := hs.on j hc
        rw [q j (.inl hj)] at h1
        omega
      · have h1 := hs.off j hc
        have h2 : P j = 0 := by
          by_cases h0 : (j : ℕ) = 0
          · exact p j (.inl h0)
          · have hj1 : (j : ℕ) = 1 := by omega
            have h3 : ¬ 0 < P j - Q j - 0 := fun h ↦ hc (hs.mem j hj1 h)
            have h4 := hs.steps₁ 0 j (by simp [hj1])
            rw [p 0 (.inl rfl)] at h4
            simp only [lower, hj1] at h4
            rw [q j (.inl hj)] at h3
            norm_num at h4
            omega
        rw [q j (.inl hj)] at h1
        omega
    have hr : ∀ j : Fin (2 * k + 3 + 1), 2 * k + 1 ≤ (j : ℕ) → P' j = Q j ∧ Q' j = 0 := by
      intro j hj
      have h1 := p j (.inr hj)
      have h2 : 0 ≤ Q j := by
        by_cases h : (j : ℕ) = 2 * k + 1
        · rwa [show j = ⟨2 * k + 1, by omega⟩ from Fin.ext h]
        · exact (q j (.inr (by omega))).ge
      have hc : ¬ c j := fun hc ↦ by
        have := hs.pos j hc
        omega
      have h3 := hs.off j hc
      omega
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
    · simp only [endValue, ite_self]
      rcases hj with hj | hj
      · rw [(hl j (by omega)).1, p j (.inl hj)]
      · rw [(hr j (by omega)).1, q j (.inr hj)]
    · simp only [endValue', ite_self]
      rcases hj with hj | hj
      · exact (hl j hj).2
      · exact (hr j hj).2
    · rw [add_zero, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun j _ ↦ ?_
      simp only [windowWeight, windowWeight']
      by_cases h1 : (j : ℕ) ≤ 1
      · rw [(hl j h1).1, (hl j h1).2, q j (.inl h1)]
        by_cases h2 : 2 * k + 1 ≤ (j : ℕ)
        · rw [p j (.inr h2)]
          simp
        · split_ifs <;> first | (exfalso; omega) | simp
      · by_cases h2 : 2 * k + 1 ≤ (j : ℕ)
        · rw [(hr j h2).1, (hr j h2).2, p j (.inr h2)]
          split_ifs <;> first | (exfalso; omega) | simp
        · have h3 := hs.sq_add_sq_le (.inl rfl) j
          split_ifs <;> first | (exfalso; omega) | linarith

/-- **(f)** `F_N(0, 0) + F_{N-2}(0, 0) + J ≤ 2 F_{N-1}(0, -1)` for `N ≥ 4`. -/
theorem windowEnergy_add_add_le (hk : 1 ≤ k) (hJ : 0 ≤ J) (hw : 0 ≤ w) (m : ℝ) :
    windowEnergy k (2 * k + 2) J w m 0 0 + windowEnergy k (2 * k) J w m 0 0 + J ≤
      2 * windowEnergy k (2 * k + 1) J w m 0 (-1) := by
  have n1 : Nonempty (Conf (window k (2 * k + 1)) (endValue k 0 (-1))) :=
    nonempty_window (by omega)
  have n2 : Nonempty (Conf (window' k (2 * k + 2)) (endValue' k 0 1)) := by
    simpa using (glideEquiv k (b := 2 * k + 1) (by omega) 0 (-1)).nonempty_congr.mp n1
  have key := energy_add_le (m := m) (u₁ := windowWeight' k (2 * k + 2))
    (u₂ := windowWeight k (2 * k + 1)) (u₃ := windowWeight k (2 * k + 2))
    (u₄ := windowWeight' k (2 * k + 1)) (F₁ := window' k (2 * k + 2)) (F₂ := window k (2 * k + 1))
    (F₃ := window k (2 * k + 2)) (F₄ := window' k (2 * k + 1))
    (f₁ := endValue' k 0 1) (f₂ := endValue k 0 (-1)) (f₃ := endValue k 0 0)
    (f₄ := endValue' k 0 0) hJ hw (fun j ↦ 2 * k + 2 ≤ (j : ℕ)) 1 1 ?_ ?_
  · have key' : windowEnergy k (2 * k + 2) J w m 0 0 + windowEnergy' k (2 * k + 1) J w m 0 0 +
        J * ((1 : ℤ) : ℝ) ≤
      windowEnergy' k (2 * k + 2) J w m 0 1 + windowEnergy k (2 * k + 1) J w m 0 (-1) := key
    have e1 := windowEnergy'_neg (k := k) (b := 2 * k) (by omega) J w m 0 0
    have e2 := windowEnergy'_neg (k := k) (b := 2 * k + 1) (by omega) J w m 0 (-1)
    rw [neg_zero] at e1
    rw [neg_zero, neg_neg] at e2
    rw [e1, show 2 * k + 2 = 2 * k + 1 + 1 by ring, e2] at key'
    push_cast at key'
    linarith
  · intro Q P _ _ hQ hP j hj
    rw [hQ j (.inr hj), hP j (.inr (by omega))]
    simp only [endValue, endValue']
    split_ifs <;> omega
  · intro Q P P' Q' c hQ hP hs
    have q0 : ∀ j : Fin (2 * k + 3 + 1), (j : ℕ) ≤ 1 → Q j = 0 := by
      intro j hj
      rw [hQ j (.inl hj)]
      simp [endValue', hj]
    have q1 : ∀ j : Fin (2 * k + 3 + 1), 2 * k + 2 ≤ (j : ℕ) → Q j = 1 := by
      intro j hj
      rw [hQ j (.inr hj)]
      exact ite_eq_right (by omega)
    have p0 : P 0 = 0 := by
      rw [hP 0 (.inl rfl)]
      rfl
    have p1 : ∀ j : Fin (2 * k + 3 + 1), 2 * k + 1 ≤ (j : ℕ) → P j = -1 := by
      intro j hj
      rw [hP j (.inr hj)]
      exact ite_eq_right (by omega)
    have qn : 1 ≤ Q ⟨2 * k + 1, by omega⟩ := by
      have h1 := hs.steps₁ ⟨2 * k + 1, by omega⟩ ⟨2 * k + 2, by omega⟩ rfl
      rw [q1 ⟨2 * k + 2, by omega⟩ le_rfl] at h1
      have h2 : ¬ (2 * k + 2) % 2 = 1 := by omega
      simp only [lower, h2, ite_false] at h1
      omega
    have hl : ∀ j : Fin (2 * k + 3 + 1), (j : ℕ) ≤ 1 → P' j = P j ∧ Q' j = 0 := by
      intro j hj
      have h1 : 0 ≤ P j := by
        by_cases h0 : (j : ℕ) = 0
        · rw [show j = 0 from Fin.ext h0, p0]
        · have hj1 : (j : ℕ) = 1 := by omega
          have h4 := hs.steps₂ 0 j (by simp [hj1])
          rw [p0] at h4
          simp only [lower, hj1] at h4
          norm_num at h4
          omega
      have h2 := q0 j hj
      have hc : ¬ c j := fun hc ↦ by
        have := hs.pos j hc
        omega
      have h3 := hs.off j hc
      omega
    have hr : ∀ j : Fin (2 * k + 3 + 1), 2 * k + 1 ≤ (j : ℕ) → P' j = Q j - 1 ∧ Q' j = 0 := by
      intro j hj
      have h1 := p1 j hj
      have hc : c j := by
        by_cases h : (j : ℕ) = 2 * k + 1
        · have h2 := q1 ⟨2 * k + 2, by omega⟩ le_rfl
          have h3 := p1 ⟨2 * k + 2, by omega⟩ (by simp only; omega)
          rw [show j = ⟨2 * k + 1, by omega⟩ from Fin.ext h] at h1 ⊢
          exact hs.near ⟨2 * k + 2, by omega⟩ _ (hs.mem _ le_rfl (by omega)) (.inr rfl)
            (by omega)
        · have h2 := q1 j (by omega)
          exact hs.mem j (by omega) (by omega)
      have h3 := hs.on j hc
      omega
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
    · simp only [endValue, ite_self]
      rcases hj with hj | hj
      · rw [(hl j (by omega)).1, show j = 0 from Fin.ext hj, p0]
      · rw [(hr j (by omega)).1, q1 j hj, sub_self]
    · simp only [endValue', ite_self]
      rcases hj with hj | hj
      · exact (hl j hj).2
      · exact (hr j hj).2
    · have h1 : ∀ j, windowWeight k (2 * k + 2) j * P' j ^ 2 +
          windowWeight' k (2 * k + 1) j * Q' j ^ 2 +
            (if j = ⟨2 * k + 1, by omega⟩ then 1 else 0) ≤
          windowWeight' k (2 * k + 2) j * Q j ^ 2 + windowWeight k (2 * k + 1) j * P j ^ 2 := by
        intro j
        simp only [windowWeight, windowWeight', Fin.ext_iff]
        by_cases h1 : (j : ℕ) ≤ 1
        · rw [(hl j h1).1, (hl j h1).2, q0 j h1]
          split_ifs <;> first | (exfalso; omega) | simp
        · by_cases h2 : (j : ℕ) = 2 * k + 1
          · rw [(hr j (by omega)).1, (hr j (by omega)).2]
            have h3 : 1 ≤ Q j := by rwa [show j = ⟨2 * k + 1, by omega⟩ from Fin.ext h2]
            split_ifs <;> first | (exfalso; omega) | nlinarith
          · have h3 := hs.sq_add_sq_le (.inr rfl) j
            split_ifs <;> first | (exfalso; omega) | linarith
      have h2 := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin (2 * k + 3 + 1)))) ↦ h1 j
      simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at h2
      linarith

end HeightSystem

end LGT

end
