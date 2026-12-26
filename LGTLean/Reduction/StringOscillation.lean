/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.StringBreaking
import LGTLean.Reduction.TwoLevelOscillation

/-!
# Strings that break and form again

The dynamics of the string of `LGT.StringBreaking.IsModel` near the resonance `2 M = k a`, for all
times.

* `LGT.StringBreaking.IsModel.exists_rabi`: **the formula of Rabi**. The probabilities of the string
  and of the broken string are those of two levels with a frequency `Ω` and a detuning `δ`, up to an
  error of the order `θ² / a²` that does not depend on the time, and `δ` is `2 M - k a` up to
  `θ² / a`.
* `LGT.StringBreaking.IsModel.exists_resonance`: the two levels at the resonance.
* `LGT.StringBreaking.IsModel.exists_oscillation`: **at the resonance the string breaks and forms
  again**, with the probabilities `sin² (Ω t)` and `cos² (Ω t)`, and

  `θ₀ (θ₀ / (5 M))^{k - 1} / (2 k) ≤ Ω ≤ 2 a (6 θ / (a - 12 θ))^k`.

Both bounds of `Ω` are of the order `k` in the hopping amplitude. The lower one has the mass `M`, of
the order `k a`, in the place of the energy `a` of one link in the upper one. The upper
bound with the mass needs more structure: `LGT.PairChain.exists_oscillation` for one colour and
`LGT.StripString.exists_oscillation` for any number of colours.

The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset Matrix

noncomputable section

namespace LGT

namespace StringBreaking

open TwoLevel

variable {X : Type*} [Fintype X] [DecidableEq X]
  {A n P : X → ℝ} {h : Matrix X X ℝ} {S B : X} {k : ℕ} {a θ : ℝ}

namespace IsModel

variable (hm : IsModel A n P h S B k a θ)
include hm

theorem ham_nonpos (M : ℝ) (x y : X) (hxy : x ≠ y) : ham A n h M x y ≤ 0 := by
  rw [ham_ne A n h M hxy]
  exact neg_nonpos.2 (hm.nonneg x y)

omit [Fintype X] [DecidableEq X] hm in
/-- The mass is positive near the resonance, and the constant of the form bound is of the second
order. -/
theorem constant_le (hk3 : 3 ≤ k) (ha : 0 < a) {M : ℝ} (hM : |2 * M - k * a| ≤ a / 4) :
    0 < M ∧ 8 * k * θ ^ 2 / M ≤ 18 * θ ^ 2 / a := by
  have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hka : 3 * a ≤ k * a := by gcongr
  obtain ⟨h1, h2⟩ := abs_le.1 hM
  have hM0 : 0 < M := by linarith
  refine ⟨hM0, ?_⟩
  rw [div_le_div_iff₀ hM0 ha]
  nlinarith [sq_nonneg θ]

/-- **The string and the broken string are two levels** near the resonance. -/
theorem exists_isTwoLevel (hk3 : 3 ≤ k) (ha : 0 < a) (hθ : 0 < θ) {M : ℝ}
    (hM : |2 * M - k * a| ≤ a / 4) {E : ℝ} {φ : X → ℝ} (hφ : IsGroundState (ham A n h M) E φ)
    (h0 : ∀ x, 0 < φ x) :
    ∃ E' φ', IsTwoLevel (ham A n h M) S B (18 * θ ^ 2 / a) (a / 2) E E' φ φ' := by
  obtain ⟨hM0, hκ⟩ := constant_le (θ := θ) hk3 ha hM
  set N := φ S ^ 2 + φ B ^ 2 with hN
  have hN0 : 0 < N := add_pos (pow_pos (h0 S) 2) (pow_pos (h0 B) 2)
  set v : X → ℝ := φ B • Pi.single S 1 - φ S • Pi.single B 1 with hv
  have hφv : φ ⬝ᵥ v = 0 := by
    simp only [hv, dotProduct_sub, dotProduct_smul, dotProduct_single, smul_eq_mul]
    ring
  have hvv : v ⬝ᵥ v = N := by
    simp only [hv, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      single_dotProduct, Pi.single_eq_same, Pi.single_eq_of_ne hm.ne, Pi.single_eq_of_ne hm.ne.symm,
      smul_eq_mul]
    ring
  obtain ⟨E', φ', hEE, hφ1, horth, heig, hmin⟩ := exists_next_eigenvector (hm.isSymm_ham M) hφ
    ⟨(√N)⁻¹ • v, by
      rw [smul_dotProduct, dotProduct_smul, hvv, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hN0.le, inv_mul_cancel₀ hN0.ne'],
      by rw [dotProduct_smul, hφv, smul_zero]⟩
  refine ⟨E', φ', hφ, h0 S, (h0 B).le, hφ1, horth, heig, hEE, hmin, hm.ne, ?_, by positivity,
    fun x ↦ A x + M * n x - M / 8 * P x, fun y ↦ ?_, hm.weight_string M, hm.weight_broken M,
    fun x hx hx' ↦ ?_⟩
  · rw [ham_ne A n h M hm.ne, hm.string_broken, neg_zero]
  · have h1 : 0 ≤ y ⬝ᵥ y := sum_nonneg fun x _ ↦ mul_self_nonneg _
    have h2 := mul_le_mul_of_nonneg_right hκ h1
    have h3 := hm.form_ge hM0 hθ y
    linarith
  · rw [hm.ham_string, hm.ham_broken]
    exact hm.gap (by rwa [abs_sub_comm]) hx hx'

omit [Fintype X] [DecidableEq X] hm in
theorem small (ha : 0 < a) (hθ : 0 < θ) (hθa : θ ≤ a / 20) : 4 * (18 * θ ^ 2 / a) ≤ a / 2 := by
  rw [← mul_div_assoc, div_le_iff₀ ha]
  nlinarith

omit [Fintype X] [DecidableEq X] hm in
theorem le_of_half_mul_le (ha : 0 < a) (hθ : 0 < θ) {e : ℝ}
    (h1 : a / 2 * e ≤ 2 * (18 * θ ^ 2 / a)) : e ≤ 72 * (θ / a) ^ 2 := by
  have h2 : 72 * (θ / a) ^ 2 * (a / 2) = 2 * (18 * θ ^ 2 / a) := by
    field_simp
    norm_num
  nlinarith

/-- **The formula of Rabi for a string near the resonance.** Let `k ≥ 3`, `θ ≤ a / 20` and
`|2 M - k a| ≤ a / 4`, and let the ground states vanish nowhere. There are a frequency `Ω ≥ 0` and a
detuning `δ` with `|δ - (2 M - k a)| ≤ 108 θ² / a` such that at every time the probability of the
broken string is `Ω² / (Ω² + δ² / 4) sin² (√(Ω² + δ² / 4) t)` up to `288 θ² / a²`, and that of the
string is one minus this up to `576 θ² / a²`. -/
theorem exists_rabi (hk3 : 3 ≤ k) (ha : 0 < a) (hθ : 0 < θ) (hθa : θ ≤ a / 20) {M : ℝ}
    (hM : |2 * M - k * a| ≤ a / 4)
    (hpos : ∀ {E : ℝ} {φ : X → ℝ}, IsGroundState (ham A n h M) E φ → (∀ x, 0 ≤ φ x) →
      ∀ x, 0 < φ x) :
    ∃ Ω δ : ℝ, 0 ≤ Ω ∧ |δ - (2 * M - k * a)| ≤ 108 * θ ^ 2 / a ∧ ∀ t : ℝ,
      |‖NormedSpace.exp ((t : ℂ) • (-Complex.I • (ham A n h M).map Complex.ofReal)) B S‖ ^ 2 -
        Ω ^ 2 / (Ω ^ 2 + δ ^ 2 / 4) * Real.sin (√(Ω ^ 2 + δ ^ 2 / 4) * t) ^ 2| ≤
          288 * (θ / a) ^ 2 ∧
      |‖NormedSpace.exp ((t : ℂ) • (-Complex.I • (ham A n h M).map Complex.ofReal)) S S‖ ^ 2 -
        (1 - Ω ^ 2 / (Ω ^ 2 + δ ^ 2 / 4) * Real.sin (√(Ω ^ 2 + δ ^ 2 / 4) * t) ^ 2)| ≤
          576 * (θ / a) ^ 2 := by
  have : Nonempty X := ⟨S⟩
  have hs := hm.isSymm_ham M
  obtain ⟨E, φ, hφ, h0⟩ := exists_isGroundState hs (hm.ham_nonpos M)
  have h0 := hpos hφ h0
  obtain ⟨E', φ', h2⟩ := hm.exists_isTwoLevel hk3 ha hθ hM hφ h0
  have he := le_of_half_mul_le ha hθ (h2.outside_le hs).1
  refine ⟨coupling S B E E' φ, detuning S B E E' φ, ?_, ?_, fun t ↦ ⟨?_, ?_⟩⟩
  · exact div_nonneg (mul_nonneg (sub_nonneg.2 h2.le) (mul_nonneg (h0 S).le (h0 B).le))
      h2.weight_pos.le
  · have h3 := h2.detuning_sub_le hs (small ha hθ hθa) (by
      rw [hm.ham_string, hm.ham_broken]
      linarith)
    rw [hm.ham_string, hm.ham_broken] at h3
    exact h3.trans (le_of_eq (by ring))
  · exact (h2.abs_transition_sub_le hs t).trans (by linarith)
  · exact (h2.abs_return_sub_le hs t).trans (by linarith)

/-- **The upper bound of the splitting.** Let the number `F` change by at most one with each hop,
from zero at the broken string to `k` at the string, `k` odd. If the ground state has the same
weight at both, the splitting is at most `3 a (6 θ / (a - 12 θ))^k`. -/
theorem splitting_le (hk3 : 3 ≤ k) (hk : k % 2 = 1) (ha : 0 < a) (hθ : 0 < θ) (hθa : θ ≤ a / 20)
    {M : ℝ} (hM : |2 * M - k * a| ≤ a / 4) {E E' : ℝ} {φ φ' : X → ℝ}
    (h2 : IsTwoLevel (ham A n h M) S B (18 * θ ^ 2 / a) (a / 2) E E' φ φ') (h0 : ∀ x, 0 ≤ φ x)
    (heq : φ S = φ B) {F : X → ℕ} (hFS : F S = k) (hFB : F B = 0)
    (hF : ∀ x y, h x y ≠ 0 → F x ≤ F y + 1) : E' - E ≤ 3 * a * (6 * θ / (a - 12 * θ)) ^ k := by
  have hs := hm.isSymm_ham M
  have hφ := h2.ground
  have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hka : 3 * a ≤ k * a := by gcongr
  obtain ⟨hM0, -⟩ := constant_le (θ := θ) hk3 ha hM
  obtain ⟨hM1, hM2⟩ := abs_le.1 hM
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
  set k : ℕ := 2 * m + 1 with hkm
  have hF' : ∀ x y, ham A n h M x y ≠ 0 → F x ≤ F y + 1 := fun x y hxy ↦ by
    by_cases hx : x = y
    · rw [hx]
      exact Nat.le_succ _
    · rw [ham_ne A n h M hx, neg_ne_zero] at hxy
      exact hF x y hxy
  have haθ : 0 < a - 12 * θ := by linarith
  set r := (a - 12 * θ) / (6 * θ) with hr
  have hrθ : r * θ = (a - 12 * θ) / 6 := by
    rw [hr]
    field_simp
  have hr1 : 1 ≤ r := by
    rw [hr, le_div_iff₀ (by positivity)]
    linarith
  set v : X → ℝ := fun x ↦ growth r k (F x) * φ x with hv
  set T := ∑ x, ∑ y, (if x = y then 0 else -ham A n h M x y) * (v x * v y) with hT
  have h3 : ∑ x, (ham A n h M x x - E) * v x ^ 2 ≤ (1 + r / 2) * T :=
    sum_growth_le hs (hm.ham_nonpos M) hφ.eigen h0 hF' hr1
  have hTh : T = ∑ x, ∑ y, h x y * (v x * v y) := by
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : x = y
    · rw [ite_eq_left hxy, ← hxy, hm.diag]
    · rw [ite_eq_right hxy, ham_ne A n h M hxy, neg_neg]
  -- the form bound with the constant of the weights
  set c := 1 + r / 2 with hc
  have hc0 : 0 < c := by positivity
  have hcθ : c * θ ≤ a / 12 := by
    rw [hc]
    linarith
  have h4 : c * T ≤ ∑ x, (M / 16 * P x + a / 4) * v x ^ 2 := by
    have h5 := hm.form (η := 16 * (c * θ) / M) (by positivity) v
    rw [← hTh] at h5
    refine (mul_le_mul_of_nonneg_left h5 hc0.le).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun x _ ↦ ?_
    have h6 : c * (θ * (16 * (c * θ) / M) * k) ≤ a / 4 := by
      rw [show c * (θ * (16 * (c * θ) / M) * k) = 16 * (c * θ) ^ 2 * k / M by ring,
        div_le_iff₀ hM0]
      have h7 : (c * θ) ^ 2 ≤ (a / 12) ^ 2 := pow_le_pow_left₀ (by positivity) hcθ 2
      have h8 : (0 : ℝ) ≤ k := by linarith
      nlinarith [mul_le_mul_of_nonneg_right h7 h8]
    have h7 : c * (θ / (16 * (c * θ) / M) * P x) = M / 16 * P x := by
      field_simp
    rw [← mul_assoc, mul_add c, h7]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  -- the weights at the two ends
  have hvS : v S = φ S := by simp [hv, growth, hFS]
  have hvB : v B = φ S := by simp [hv, growth, hFB, heq]
  have hw : 2 * φ S ^ 2 ≤ 1 := by
    have := sum_sq_le_one hφ.normalized hm.ne
    rw [← heq] at this
    linarith
  have hE : ∀ x, E ≤ ham A n h M x x := fun x ↦ by
    have h1 := hφ.le (Pi.single x 1)
    rwa [single_dotProduct, Pi.single_eq_same, one_mul, mul_one, mulVec_single_one,
      single_dotProduct, one_mul] at h1
  have hsplit : ∀ G : X → ℝ, ∑ x, G x = G S + (G B + ∑ x ∈ (univ.erase S).erase B, G x) :=
    fun G ↦ by
      rw [← add_sum_erase _ _ (mem_univ S),
        ← add_sum_erase _ _ (mem_erase.2 ⟨hm.ne.symm, mem_univ B⟩)]
  have h5 : c * T ≤ a / 2 := by
    set Q := ∑ x ∈ (univ.erase S).erase B, (M / 16 * P x + a / 4) * v x ^ 2 with hQ
    have h6 : 2 * Q ≤ ∑ x, (ham A n h M x x - E) * v x ^ 2 := by
      rw [hsplit, hQ, mul_sum]
      have h7 := mul_nonneg (sub_nonneg.2 (hE S)) (sq_nonneg (v S))
      have h8 := mul_nonneg (sub_nonneg.2 (hE B)) (sq_nonneg (v B))
      have h9 : ∑ x ∈ (univ.erase S).erase B, 2 * ((M / 16 * P x + a / 4) * v x ^ 2) ≤
          ∑ x ∈ (univ.erase S).erase B, (ham A n h M x x - E) * v x ^ 2 :=
        sum_le_sum fun x hx ↦ by
          have g1 := hm.gap (M := M) (by rwa [abs_sub_comm])
            (ne_of_mem_erase (mem_of_mem_erase hx)) (ne_of_mem_erase hx)
          have g2 := hE S
          rw [hm.ham_string] at g2
          have g3 := le_max_left ((k : ℝ) * a) (2 * M)
          rw [ham_self hm.diag, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith
    have h7 : ∑ x, (M / 16 * P x + a / 4) * v x ^ 2 = a / 2 * φ S ^ 2 + Q := by
      rw [hsplit, hm.pairs_string, hm.pairs_broken, hvS, hvB]
      ring
    rw [h7] at h4
    nlinarith
  have h6 := TwoLevel.splitting_le hs (hm.ham_nonpos M) hφ h0 h2.next h2.le hm.ne heq (m := m) hFS
    hFB hF' hr1
  change _ ≤ 2 * T / r ^ (2 * m) at h6
  have hr0 : 0 < r := by linarith
  have h7 : 2 * T ≤ 2 * a / r := by
    rw [le_div_iff₀ hr0]
    have hT0 : 0 ≤ T := by
      rw [hTh]
      exact sum_nonneg fun x _ ↦ sum_nonneg fun y _ ↦ mul_nonneg (hm.nonneg x y)
        (mul_nonneg (mul_nonneg (pow_pos hr0 _).le (h0 x)) (mul_nonneg (pow_pos hr0 _).le (h0 y)))
    rw [hc] at h5
    linarith
  have h8 : 2 * T / r ^ (2 * m) ≤ 2 * a * (6 * θ / (a - 12 * θ)) ^ k := by
    calc _ ≤ 2 * a / r / r ^ (2 * m) := by gcongr
      _ = 2 * a * (r⁻¹) ^ k := by
        rw [hkm, pow_succ, inv_pow]
        field_simp
      _ = _ := by rw [hr, inv_div]
  -- the overlap of the trial state with the ground state
  have h9 : (1 - 2 * φ S ^ 2) ^ 2 ≤ 1 / 3 := by
    have g1 := h2.one_sub_le_outside
    have g2 := (h2.outside_le hs).1
    have g3 := small ha hθ hθa
    rw [← heq] at g1
    have g4 : outside S B φ φ' ≤ 1 / 2 :=
      le_of_mul_le_mul_left (by linarith) (by positivity : 0 < a / 2)
    nlinarith
  have hG := sub_nonneg.2 h2.le
  nlinarith

/-- **The two levels at the resonance.** Let `k ≥ 3` and `θ ≤ a / 20`, let `k` steps with
amplitudes of at least `θ₀` lead from the string to the broken string, through configurations with
an energy of at most `k a + 4 M`, and let the ground states vanish nowhere. There is a mass `M` with
`|2 M - k a| ≤ 40 θ² / a` at which the ground state `φ` has the same weight at both, and with the
two lowest energies `E`, `E'` the string breaks and forms again with the frequency
`Ω = (E' - E) / 2 ≥ θ₀ (θ₀ / (5 M))^{k - 1} / (2 k)`, at all times up to an error of the second
order. -/
theorem exists_resonance (hk3 : 3 ≤ k) (ha : 0 < a) (hθ : 0 < θ)
    (hθa : θ ≤ a / 20) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) {p : ℕ → X} (hp : Set.InjOn p (Set.Iic k))
    (hpS : p 0 = S) (hpB : p k = B) (hstep : ∀ i < k, θ₀ ≤ h (p i) (p (i + 1)))
    (hdiag : ∀ {M : ℝ}, 0 ≤ M → ∀ i ≤ k, A (p i) + M * n (p i) ≤ k * a + 4 * M)
    (hpos : ∀ {M E : ℝ} {φ : X → ℝ}, IsGroundState (ham A n h M) E φ → (∀ x, 0 ≤ φ x) →
      ∀ x, 0 < φ x) :
    ∃ M E E' φ φ', |2 * M - k * a| ≤ 40 * θ ^ 2 / a ∧ |2 * M - k * a| ≤ a / 10 ∧
      IsTwoLevel (ham A n h M) S B (18 * θ ^ 2 / a) (a / 2) E E' φ φ' ∧ (∀ x, 0 < φ x) ∧
      φ S = φ B ∧ θ₀ * (θ₀ / (5 * M)) ^ (k - 1) / (2 * k) ≤ (E' - E) / 2 ∧ ∀ t : ℝ,
        |‖NormedSpace.exp ((t : ℂ) • (-Complex.I • (ham A n h M).map Complex.ofReal)) B S‖ ^ 2 -
          Real.sin ((E' - E) / 2 * t) ^ 2| ≤ 288 * (θ / a) ^ 2 ∧
        |‖NormedSpace.exp ((t : ℂ) • (-Complex.I • (ham A n h M).map Complex.ofReal)) S S‖ ^ 2 -
          Real.cos ((E' - E) / 2 * t) ^ 2| ≤ 576 * (θ / a) ^ 2 := by
  obtain ⟨M, E, φ, hMδ, hφ, h0, heq⟩ := hm.exists_equal_weights hk3 ha hθ hθa
  have hs := hm.isSymm_ham M
  have h0 := hpos hφ h0
  have hM' : |2 * M - k * a| ≤ a / 10 := hMδ.trans (by
    rw [div_le_iff₀ ha]
    nlinarith)
  have hM : |2 * M - k * a| ≤ a / 4 := by linarith
  obtain ⟨E', φ', h2⟩ := hm.exists_isTwoLevel hk3 ha hθ hM hφ h0
  have he := le_of_half_mul_le ha hθ (h2.outside_le hs).1
  obtain ⟨hM0, hκ⟩ := constant_le (θ := θ) hk3 ha hM
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hG := sub_nonneg.2 h2.le
  have hx := h0 S
  -- the two levels are in resonance
  have hδ : detuning S B E E' φ = 0 := by rw [detuning, heq]; simp
  have hΩ : coupling S B E E' φ = (E' - E) / 2 := by
    rw [coupling, ← heq]
    field_simp
    ring
  have hfac : ∀ t, coupling S B E E' φ ^ 2 /
      (coupling S B E E' φ ^ 2 + detuning S B E E' φ ^ 2 / 4) *
        Real.sin (√(coupling S B E E' φ ^ 2 + detuning S B E E' φ ^ 2 / 4) * t) ^ 2 =
          Real.sin ((E' - E) / 2 * t) ^ 2 := fun t ↦ by
    rw [h2.sqrt_sq_add_sq, hδ, hΩ]
    by_cases hz : E' - E = 0
    · simp [hz]
    · field_simp
      simp
  refine ⟨M, E, E', φ, φ', hMδ, hM', h2, h0, heq, ?_, fun t ↦ ⟨?_, ?_⟩⟩
  · have hdiff : 1 ≤ (φ' (p 0) - φ' (p k)) ^ 2 := by
      rw [hpS, hpB]
      obtain ⟨g1, g2, g3⟩ := outside_bounds hφ.normalized h2.normalized h2.orthogonal hm.ne
      have g4 := h2.one_sub_le_outside
      have g5 := (h2.outside_le hs).1
      have g6 := small ha hθ hθa
      rw [← heq] at g3 g4
      have g7 := (abs_le.1 (le_div_iff₀' two_pos |>.2 g3)).2
      have g8 : outside S B φ φ' ≤ 1 / 2 :=
        le_of_mul_le_mul_left (by linarith) (by positivity : 0 < a / 2)
      rw [outside] at g3 g7 g8 g4
      nlinarith
    have hsplit := splitting_ge hs hφ h0 (hm.ham_nonpos M) h2.eigen h2.normalized (k := k)
      (by omega) hp hθ₀ (R := 5 * M) (by positivity)
      (fun i hi ↦ by
        have h6 : p i ≠ p (i + 1) := fun h ↦ by
          have := hp (show i ≤ k by omega) (show i + 1 ≤ k by omega) h
          omega
        rw [ham_ne A n h M h6]
        exact neg_le_neg (hstep i hi))
      (fun i hi ↦ by
        have h3 := hdiag hM0.le i hi
        have h4 := (h2.outside_le hs).2
        have h5 := small ha hθ hθa
        obtain ⟨h6, h7⟩ := abs_le.1 hM
        have h8 : E' ≤ k * a + 2 * M - E := by
          have := h2.add_le hs
          rw [hm.ham_string, hm.ham_broken] at this
          linarith
        rw [hm.ham_string, hm.ham_broken] at h4
        have h9 : E' ≤ (k * a + 2 * M) / 2 + a / 4 := by
          have h10 := h2.next (φ B • Pi.single S 1 - φ S • Pi.single B 1) (by
            simp only [dotProduct_sub, dotProduct_smul, dotProduct_single, smul_eq_mul]
            ring)
          have hSB : ham A n h M S B = 0 := h2.uncoupled
          have hBS : ham A n h M B S = 0 := by rw [hs.apply]; exact hSB
          simp only [mulVec_sub, mulVec_smul, mulVec_single_one, sub_dotProduct, dotProduct_sub,
            smul_dotProduct, dotProduct_smul, single_dotProduct, Matrix.col_apply, hSB, hBS,
            hm.ham_string, hm.ham_broken, Pi.single_eq_same, Pi.single_eq_of_ne hm.ne,
            Pi.single_eq_of_ne hm.ne.symm, smul_eq_mul, ← heq] at h10
          have h11 : 0 < φ S ^ 2 := by positivity
          have h12 : φ S ^ 2 * (2 * E') ≤ φ S ^ 2 * (k * a + 2 * M) := by linarith
          have := le_of_mul_le_mul_left h12 h11
          linarith
        have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
        have hka : 3 * a ≤ k * a := by gcongr
        rw [ham_self hm.diag]
        linarith) (by rw [hpS, hpB]; exact heq)
    have hc0 : 0 < θ₀ * (θ₀ / (5 * M)) ^ (k - 1) := by positivity
    rw [div_le_iff₀ (by positivity)]
    have := le_mul_of_one_le_right hc0.le hdiff
    linarith
  · have h3 := h2.abs_transition_sub_le hs t
    rw [hfac] at h3
    linarith
  · have h3 := h2.abs_return_sub_le hs t
    rw [hfac, ← Real.cos_sq'] at h3
    linarith

/-- **At the resonance the string breaks and forms again.** Let `k ≥ 3` be odd and `θ ≤ a / 20`. Let
`k` steps with amplitudes of at least `θ₀` lead from the string to the broken string, through
configurations with an energy of at most `k a + 4 M`, let `F` change by at most one with each hop,
from `k` at the string to zero at the broken string, and let the ground states vanish nowhere. There
are a mass `M` with `|2 M - k a| ≤ 40 θ² / a` and a frequency `Ω` with

`θ₀ (θ₀ / (5 M))^{k - 1} / (2 k) ≤ Ω ≤ 2 a (6 θ / (a - 12 θ))^k`

such that at every time `t` the probability of the broken string is `sin² (Ω t)` up to
`288 θ² / a²`, and that of the string is `cos² (Ω t)` up to `576 θ² / a²`. -/
theorem exists_oscillation (hk3 : 3 ≤ k) (hk : k % 2 = 1) (ha : 0 < a) (hθ : 0 < θ)
    (hθa : θ ≤ a / 20) {θ₀ : ℝ} (hθ₀ : 0 < θ₀) {p : ℕ → X} (hp : Set.InjOn p (Set.Iic k))
    (hpS : p 0 = S) (hpB : p k = B) (hstep : ∀ i < k, θ₀ ≤ h (p i) (p (i + 1)))
    (hdiag : ∀ {M : ℝ}, 0 ≤ M → ∀ i ≤ k, A (p i) + M * n (p i) ≤ k * a + 4 * M) {F : X → ℕ}
    (hFS : F S = k) (hFB : F B = 0) (hF : ∀ x y, h x y ≠ 0 → F x ≤ F y + 1)
    (hpos : ∀ {M E : ℝ} {φ : X → ℝ}, IsGroundState (ham A n h M) E φ → (∀ x, 0 ≤ φ x) →
      ∀ x, 0 < φ x) :
    ∃ M Ω : ℝ, |2 * M - k * a| ≤ 40 * θ ^ 2 / a ∧
      θ₀ * (θ₀ / (5 * M)) ^ (k - 1) / (2 * k) ≤ Ω ∧
      Ω ≤ 2 * a * (6 * θ / (a - 12 * θ)) ^ k ∧ ∀ t : ℝ,
        |‖NormedSpace.exp ((t : ℂ) • (-Complex.I • (ham A n h M).map Complex.ofReal)) B S‖ ^ 2 -
          Real.sin (Ω * t) ^ 2| ≤ 288 * (θ / a) ^ 2 ∧
        |‖NormedSpace.exp ((t : ℂ) • (-Complex.I • (ham A n h M).map Complex.ofReal)) S S‖ ^ 2 -
          Real.cos (Ω * t) ^ 2| ≤ 576 * (θ / a) ^ 2 := by
  obtain ⟨M, E, E', φ, φ', h1, h2, h3, h0, heq, h4, h5⟩ :=
    hm.exists_resonance hk3 ha hθ hθa hθ₀ hp hpS hpB hstep hdiag hpos
  refine ⟨M, (E' - E) / 2, h1, h4, ?_, h5⟩
  have h6 := hm.splitting_le hk3 hk ha hθ hθa (h2.trans (by linarith)) h3 (fun x ↦ (h0 x).le) heq
    hFS hFB hF
  have h7 : 0 ≤ a * (6 * θ / (a - 12 * θ)) ^ k :=
    mul_nonneg ha.le (pow_nonneg (div_nonneg (by positivity) (by linarith)) _)
  linarith

end IsModel

end StringBreaking

end LGT

end
