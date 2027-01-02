/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.HeightOrdering

/-!
# Chains of `N - 2`, `N - 1` and `N` sites

Let `F_b(x, y)` be the lowest energy of the height configurations of the staggered chain on `b`
sites from `x` to `y` (`LGT.HeightSystem.windowEnergy`), and `n = 2 a + 1`. The exchange of a chain
on `n` sites with a translated one gives

* `windowEnergy_odd_nonpos` — `F_{n+1}(0, 0) + F_{n-1}(0, 0) + J x² ≤ 2 F_n(0, x)` for `x ≤ 0`;
* `windowEnergy_odd_pos` — `F_{n+1}(0, 0) + F_{n-1}(0, 0) + J ((x - 1)² - 1) ≤ 2 F_n(0, x)` for
  `x ≥ 1`.

With `N = 2 k + 2` and `n = N - 1` the first one is, for `x = 0` and `x = -1`,

* `windowEnergy_add_le` — `F_N(0, 0) + F_{N-2}(0, 0) ≤ 2 F_{N-1}(0, 0)`;
* `windowEnergy_add_add_le` — `F_N(0, 0) + F_{N-2}(0, 0) + J ≤ 2 F_{N-1}(0, -1)`.

The paper version is `docs/conjectures/charge_sector_ordering.md`, sections 5 and 7.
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

/-- **The chain on an odd number of sites that ends at `x ≤ 0`**:
`F_{n+1}(0, 0) + F_{n-1}(0, 0) + J x² ≤ 2 F_n(0, x)`, `n = 2 a + 1`. On the last common columns the
two paths may differ by exactly the shift; the exchange needs only that the excess is not
negative there. -/
theorem windowEnergy_odd_nonpos {a : ℕ} (ha : a ≤ k) {x : ℤ} (hx : x ≤ 0)
    (n1 : Nonempty (Conf (window k (2 * a + 1)) (endValue k 0 x))) (hJ : 0 ≤ J) (hw : 0 ≤ w)
    (m : ℝ) :
    windowEnergy k (2 * a + 2) J w m 0 0 + windowEnergy k (2 * a) J w m 0 0 + J * (x : ℝ) ^ 2 ≤
      2 * windowEnergy k (2 * a + 1) J w m 0 x := by
  have n2 : Nonempty (Conf (window' k (2 * a + 2)) (endValue' k 0 (-x))) := by
    simpa using (glideEquiv k (b := 2 * a + 1) (by omega) 0 x).nonempty_congr.mp n1
  have key := energy_add_le (m := m) (u₁ := windowWeight' k (2 * a + 2))
    (u₂ := windowWeight k (2 * a + 1)) (u₃ := windowWeight k (2 * a + 2))
    (u₄ := windowWeight' k (2 * a + 1)) (F₁ := window' k (2 * a + 2)) (F₂ := window k (2 * a + 1))
    (F₃ := window k (2 * a + 2)) (F₄ := window' k (2 * a + 1))
    (f₁ := endValue' k 0 (-x)) (f₂ := endValue k 0 x) (f₃ := endValue k 0 0)
    (f₄ := endValue' k 0 0) hJ hw (fun j ↦ 2 * a + 1 ≤ (j : ℕ)) (-x) (x ^ 2) ?_ ?_
  · have key' : windowEnergy k (2 * a + 2) J w m 0 0 + windowEnergy' k (2 * a + 1) J w m 0 0 +
        J * ((x ^ 2 : ℤ) : ℝ) ≤
      windowEnergy' k (2 * a + 2) J w m 0 (-x) + windowEnergy k (2 * a + 1) J w m 0 x := key
    have e1 := windowEnergy'_neg (k := k) (b := 2 * a) (by omega) J w m 0 0
    have e2 := windowEnergy'_neg (k := k) (b := 2 * a + 1) (by omega) J w m 0 x
    rw [neg_zero] at e1 e2
    rw [e1, show 2 * a + 2 = 2 * a + 1 + 1 by ring, e2] at key'
    push_cast at key'
    linarith
  · intro Q P hsQ _ hQ hP j hj
    have h1 : P j = x := by
      rw [hP j (.inr hj)]
      exact ite_eq_right (by omega)
    have h2 : -x ≤ Q j := by
      have h3 : ∀ i : Fin (2 * k + 3 + 1), 2 * a + 2 ≤ (i : ℕ) → Q i = -x := by
        intro i hi
        rw [hQ i (.inr hi)]
        exact ite_eq_right (by omega)
      by_cases h : (j : ℕ) = 2 * a + 1
      · have h4 := hsQ j ⟨2 * a + 2, by omega⟩ (by simp [h])
        rw [h3 ⟨2 * a + 2, by omega⟩ le_rfl] at h4
        have h5 : ¬ (2 * a + 2) % 2 = 1 := by omega
        simp only [lower, h5, ite_false] at h4
        omega
      · exact (h3 j (by omega)).ge
    omega
  · intro Q P P' Q' c hQ hP hs
    have q0 : ∀ j : Fin (2 * k + 3 + 1), (j : ℕ) ≤ 1 → Q j = 0 := by
      intro j hj
      rw [hQ j (.inl hj)]
      simp [endValue', hj]
    have q1 : ∀ j : Fin (2 * k + 3 + 1), 2 * a + 2 ≤ (j : ℕ) → Q j = -x := by
      intro j hj
      rw [hQ j (.inr hj)]
      exact ite_eq_right (by omega)
    have p0 : P 0 = 0 := by
      rw [hP 0 (.inl rfl)]
      rfl
    have p1 : ∀ j : Fin (2 * k + 3 + 1), 2 * a + 1 ≤ (j : ℕ) → P j = x := by
      intro j hj
      rw [hP j (.inr hj)]
      exact ite_eq_right (by omega)
    have qn : ∀ j : Fin (2 * k + 3 + 1), 2 * a + 1 ≤ (j : ℕ) → -x ≤ Q j := by
      intro j hj
      by_cases h : (j : ℕ) = 2 * a + 1
      · have h1 := hs.steps₁ j ⟨2 * a + 2, by omega⟩ (by simp [h])
        rw [q1 ⟨2 * a + 2, by omega⟩ le_rfl] at h1
        have h2 : ¬ (2 * a + 2) % 2 = 1 := by omega
        simp only [lower, h2, ite_false] at h1
        omega
      · exact (q1 j (by omega)).ge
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
    have hr : ∀ j : Fin (2 * k + 3 + 1), 2 * a + 1 ≤ (j : ℕ) → P' j = Q j + x ∧ Q' j = 0 := by
      intro j hj
      have h1 := p1 j hj
      have h2 := qn j hj
      by_cases hc : c j
      · have h3 := hs.on j hc
        omega
      · have h3 := hs.off j hc
        have h4 : ¬ 0 < Q j - P j - -x := fun h ↦ hc (hs.mem j hj h)
        omega
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
    · simp only [endValue, ite_self]
      rcases hj with hj | hj
      · rw [(hl j (by omega)).1, show j = 0 from Fin.ext hj, p0]
      · rw [(hr j (by omega)).1, q1 j hj, neg_add_cancel]
    · simp only [endValue', ite_self]
      rcases hj with hj | hj
      · exact (hl j hj).2
      · exact (hr j hj).2
    · have h1 : ∀ j, windowWeight k (2 * a + 2) j * P' j ^ 2 +
          windowWeight' k (2 * a + 1) j * Q' j ^ 2 +
            (if j = ⟨2 * a + 1, by omega⟩ then x ^ 2 else 0) ≤
          windowWeight' k (2 * a + 2) j * Q j ^ 2 + windowWeight k (2 * a + 1) j * P j ^ 2 := by
        intro j
        simp only [windowWeight, windowWeight', Fin.ext_iff]
        by_cases h2 : (j : ℕ) = 2 * a + 1
        · rw [(hr j (by omega)).1, (hr j (by omega)).2]
          have h3 := qn j (by omega)
          by_cases h4 : (j : ℕ) ≤ 1
          · have h5 := q0 j h4
            have h6 : x = 0 := by omega
            subst h6
            rw [h5]
            split_ifs <;> first | (exfalso; omega) | simp
          · split_ifs <;> first | (exfalso; omega) | nlinarith
        · by_cases h1 : (j : ℕ) ≤ 1
          · rw [(hl j h1).1, (hl j h1).2, q0 j h1]
            split_ifs <;> first | (exfalso; omega) | simp
          · have h3 := hs.sq_add_sq_le (by omega) j
            split_ifs <;> first | (exfalso; omega) | linarith
      have h2 := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin (2 * k + 3 + 1)))) ↦ h1 j
      simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at h2
      linarith

/-- **The chain on an odd number of sites that ends at `x ≥ 1`**:
`F_{n+1}(0, 0) + F_{n-1}(0, 0) + J ((x - 1)² - 1) ≤ 2 F_n(0, x)`, `n = 2 a + 1`. -/
theorem windowEnergy_odd_pos {a : ℕ} (ha : a ≤ k) {x : ℤ} (hx : 1 ≤ x)
    (n1 : Nonempty (Conf (window k (2 * a + 1)) (endValue k 0 x))) (hJ : 0 ≤ J) (hw : 0 ≤ w)
    (m : ℝ) :
    windowEnergy k (2 * a + 2) J w m 0 0 + windowEnergy k (2 * a) J w m 0 0 +
        J * (((x : ℝ) - 1) ^ 2 - 1) ≤
      2 * windowEnergy k (2 * a + 1) J w m 0 x := by
  have n2 : Nonempty (Conf (window' k (2 * a + 2)) (endValue' k 0 (-x))) := by
    simpa using (glideEquiv k (b := 2 * a + 1) (by omega) 0 x).nonempty_congr.mp n1
  have key := energy_add_le (m := m) (u₁ := windowWeight k (2 * a + 1))
    (u₂ := windowWeight' k (2 * a + 2)) (u₃ := windowWeight' k (2 * a + 1))
    (u₄ := windowWeight k (2 * a + 2)) (F₁ := window k (2 * a + 1)) (F₂ := window' k (2 * a + 2))
    (F₃ := window' k (2 * a + 1)) (F₄ := window k (2 * a + 2))
    (f₁ := endValue k 0 x) (f₂ := endValue' k 0 (-x)) (f₃ := endValue' k 0 0)
    (f₄ := endValue k 0 0) hJ hw (fun j ↦ 2 * a + 1 ≤ (j : ℕ)) x ((x - 1) ^ 2 - 1) ?_ ?_
  · have key' : windowEnergy' k (2 * a + 1) J w m 0 0 + windowEnergy k (2 * a + 2) J w m 0 0 +
        J * (((x - 1) ^ 2 - 1 : ℤ) : ℝ) ≤
      windowEnergy k (2 * a + 1) J w m 0 x + windowEnergy' k (2 * a + 2) J w m 0 (-x) := key
    have e1 := windowEnergy'_neg (k := k) (b := 2 * a) (by omega) J w m 0 0
    have e2 := windowEnergy'_neg (k := k) (b := 2 * a + 1) (by omega) J w m 0 x
    rw [neg_zero] at e1 e2
    rw [e1, show 2 * a + 2 = 2 * a + 1 + 1 by ring, e2] at key'
    push_cast at key'
    linarith
  · intro P Q _ hsQ hP hQ j hj
    have h1 : P j = x := by
      rw [hP j (.inr hj)]
      exact ite_eq_right (by omega)
    have h3 : ∀ i : Fin (2 * k + 3 + 1), 2 * a + 2 ≤ (i : ℕ) → Q i = -x := by
      intro i hi
      rw [hQ i (.inr hi)]
      exact ite_eq_right (by omega)
    by_cases h : (j : ℕ) = 2 * a + 1
    · have h4 := hsQ j ⟨2 * a + 2, by omega⟩ (by simp [h])
      rw [h3 ⟨2 * a + 2, by omega⟩ le_rfl] at h4
      have h5 : ¬ (2 * a + 2) % 2 = 1 := by omega
      simp only [lower, h5, ite_false] at h4
      omega
    · have h4 := h3 j (by omega)
      omega
  · intro P Q P' Q' c hP hQ hs
    have q0 : ∀ j : Fin (2 * k + 3 + 1), (j : ℕ) ≤ 1 → Q j = 0 := by
      intro j hj
      rw [hQ j (.inl hj)]
      simp [endValue', hj]
    have q1 : ∀ j : Fin (2 * k + 3 + 1), 2 * a + 2 ≤ (j : ℕ) → Q j = -x := by
      intro j hj
      rw [hQ j (.inr hj)]
      exact ite_eq_right (by omega)
    have p0 : P 0 = 0 := by
      rw [hP 0 (.inl rfl)]
      rfl
    have p1 : ∀ j : Fin (2 * k + 3 + 1), 2 * a + 1 ≤ (j : ℕ) → P j = x := by
      intro j hj
      rw [hP j (.inr hj)]
      exact ite_eq_right (by omega)
    have qn : ∀ j : Fin (2 * k + 3 + 1), 2 * a + 1 ≤ (j : ℕ) → Q j = -x ∨ Q j = -x + 1 := by
      intro j hj
      by_cases h : (j : ℕ) = 2 * a + 1
      · have h1 := hs.steps₂ j ⟨2 * a + 2, by omega⟩ (by simp [h])
        rw [q1 ⟨2 * a + 2, by omega⟩ le_rfl] at h1
        have h2 : ¬ (2 * a + 2) % 2 = 1 := by omega
        simp only [lower, h2, ite_false] at h1
        omega
      · exact .inl (q1 j (by omega))
    have hl : ∀ j : Fin (2 * k + 3 + 1), (j : ℕ) ≤ 1 → P' j = 0 ∧ Q' j = P j := by
      intro j hj
      have h1 : P j ≤ 1 := by
        by_cases h0 : (j : ℕ) = 0
        · rw [show j = 0 from Fin.ext h0, p0]
          norm_num
        · have hj1 : (j : ℕ) = 1 := by omega
          have h4 := hs.steps₁ 0 j (by simp [hj1])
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
    have hr : ∀ j : Fin (2 * k + 3 + 1), 2 * a + 1 ≤ (j : ℕ) → P' j = 0 ∧ Q' j = Q j + x := by
      intro j hj
      have h1 := p1 j hj
      have h2 := qn j hj
      by_cases hc : c j
      · have h3 := hs.on j hc
        omega
      · have h3 := hs.off j hc
        have h4 : ¬ 0 < P j - Q j - x := fun h ↦ hc (hs.mem j hj h)
        omega
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
    · simp only [endValue', ite_self]
      rcases hj with hj | hj
      · exact (hl j hj).1
      · exact (hr j hj).1
    · simp only [endValue, ite_self]
      rcases hj with hj | hj
      · rw [(hl j (by omega)).2, show j = 0 from Fin.ext hj, p0]
      · rw [(hr j (by omega)).2, q1 j hj, neg_add_cancel]
    · have h1 : ∀ j, windowWeight' k (2 * a + 1) j * P' j ^ 2 +
          windowWeight k (2 * a + 2) j * Q' j ^ 2 +
            (if j = ⟨2 * a + 1, by omega⟩ then (x - 1) ^ 2 - 1 else 0) ≤
          windowWeight k (2 * a + 1) j * P j ^ 2 + windowWeight' k (2 * a + 2) j * Q j ^ 2 := by
        intro j
        simp only [windowWeight, windowWeight', Fin.ext_iff]
        by_cases h2 : (j : ℕ) = 2 * a + 1
        · rw [(hr j (by omega)).1, (hr j (by omega)).2]
          have h3 := qn j (by omega)
          by_cases h4 : (j : ℕ) ≤ 1
          · have h5 := q0 j h4
            have h6 : x = 1 := by omega
            subst h6
            rw [h5]
            split_ifs <;> first | (exfalso; omega) | simp
          · rcases h3 with h3 | h3 <;> rw [h3] <;> split_ifs <;>
              first | (exfalso; omega) | nlinarith
        · by_cases h1 : (j : ℕ) ≤ 1
          · rw [(hl j h1).1, (hl j h1).2, q0 j h1]
            split_ifs <;> first | (exfalso; omega) | simp
          · have h3 := hs.sq_add_sq_le (by omega) j
            split_ifs <;> first | (exfalso; omega) | linarith
      have h2 := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin (2 * k + 3 + 1)))) ↦ h1 j
      simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at h2
      linarith

/-- **(e)** `F_N(0, 0) + F_{N-2}(0, 0) ≤ 2 F_{N-1}(0, 0)`. -/
theorem windowEnergy_add_le (hJ : 0 ≤ J) (hw : 0 ≤ w) (m : ℝ) :
    windowEnergy k (2 * k + 2) J w m 0 0 + windowEnergy k (2 * k) J w m 0 0 ≤
      2 * windowEnergy k (2 * k + 1) J w m 0 0 := by
  simpa using windowEnergy_odd_nonpos (le_refl k) (le_refl (0 : ℤ)) inferInstance hJ hw m

/-- **(f)** `F_N(0, 0) + F_{N-2}(0, 0) + J ≤ 2 F_{N-1}(0, -1)` for `N ≥ 4`. -/
theorem windowEnergy_add_add_le (hk : 1 ≤ k) (hJ : 0 ≤ J) (hw : 0 ≤ w) (m : ℝ) :
    windowEnergy k (2 * k + 2) J w m 0 0 + windowEnergy k (2 * k) J w m 0 0 + J ≤
      2 * windowEnergy k (2 * k + 1) J w m 0 (-1) := by
  simpa using windowEnergy_odd_nonpos (le_refl k) (x := -1) (by norm_num)
    (nonempty_window (by omega)) hJ hw m

end HeightSystem

end LGT

end
