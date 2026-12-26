/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.TwoLevelSurvival

/-!
# Strings that break at resonance

A finite set `X` of configurations has the energies `A x + M n x`, with the number `n x` of quarks
of the mass `M`, and hops with nonnegative amplitudes `h x y`. Two configurations are singled out: a
string `S` without quarks with the energy `k a`, and a broken string `B` with two quarks and no
other energy. Near the resonance `2 M = k a` all others are higher, and the hops are bounded, as a
form, by a part of the energy of the configurations with neighbouring quarks and a constant
(`LGT.StringBreaking.IsModel`).

* `LGT.StringBreaking.IsModel.exists_breaking`: **at resonance the string breaks**, if `k` steps
  connect it with the broken one, at a time of at most `π k / (θ₀ (θ₀ / (5 M))^{k - 1})`.
* `LGT.StringBreaking.IsModel.exists_equal_weights`: the mass at which this happens.
* `LGT.StringBreaking.IsModel.survival_ge`: **away from the resonance the string stays for all
  times**.

The bounds do not depend on the length `k`. The statements mention no gauge theory; the file moves
to QICLean.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace StringBreaking

open TwoLevel

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The Hamiltonian with the energies `A + M n` and the hops with the amplitudes `-h`. -/
def ham (A n : X → ℝ) (h : Matrix X X ℝ) (M : ℝ) : Matrix X X ℝ :=
  Matrix.of fun x y ↦ (if x = y then A x + M * n x else 0) - h x y

/-- **A string of the energy `k a` that breaks into two quarks.** `P` counts the neighbouring
quarks. -/
structure IsModel (A n P : X → ℝ) (h : Matrix X X ℝ) (S B : X) (k : ℕ) (a θ : ℝ) : Prop where
  symm : ∀ x y, h x y = h y x
  nonneg : ∀ x y, 0 ≤ h x y
  diag : ∀ x, h x x = 0
  ne : S ≠ B
  string_broken : h S B = 0
  energy_string : A S = k * a
  number_string : n S = 0
  pairs_string : P S = 0
  energy_broken : A B = 0
  number_broken : n B = 2
  pairs_broken : P B = 0
  form : ∀ {η : ℝ}, 0 < η → ∀ y : X → ℝ,
    ∑ x, ∑ z, h x z * (y x * y z) ≤ ∑ x, (θ / η * P x + θ * η * k) * y x ^ 2
  gap : ∀ {M : ℝ}, |k * a - 2 * M| ≤ a / 4 → ∀ {x}, x ≠ S → x ≠ B →
    max (k * a) (2 * M) + a / 2 ≤ A x + M * n x - M / 8 * P x
  above : ∀ {M Δ : ℝ}, 0 < Δ → Δ ≤ a / 4 → k * a + Δ ≤ 2 * M → ∀ {x}, x ≠ S →
    k * a + Δ ≤ A x + M * n x - M / 8 * P x

variable {A n P : X → ℝ} {h : Matrix X X ℝ} {S B : X} {k : ℕ} {a θ : ℝ}

theorem ham_self (hd : ∀ x, h x x = 0) (M : ℝ) (x : X) : ham A n h M x x = A x + M * n x := by
  simp [ham, hd]

variable (A n h) in
omit [Fintype X] in
theorem ham_ne (M : ℝ) {x y : X} (hxy : x ≠ y) : ham A n h M x y = -h x y := by
  simp [ham, hxy]

namespace IsModel

variable (hm : IsModel A n P h S B k a θ)
include hm

theorem isSymm_ham (M : ℝ) : (ham A n h M).IsSymm := by
  refine IsSymm.ext fun x y ↦ ?_
  by_cases hxy : x = y
  · rw [hxy]
  · rw [ham_ne A n h M hxy, ham_ne A n h M (Ne.symm hxy), hm.symm]

theorem ham_string (M : ℝ) : ham A n h M S S = k * a := by
  rw [ham_self hm.diag, hm.energy_string, hm.number_string, mul_zero, add_zero]

theorem ham_broken (M : ℝ) : ham A n h M B B = 2 * M := by
  rw [ham_self hm.diag, hm.energy_broken, hm.number_broken]
  ring

theorem weight_string (M : ℝ) : A S + M * n S - M / 8 * P S = ham A n h M S S := by
  rw [ham_self hm.diag, hm.pairs_string, mul_zero, sub_zero]

theorem weight_broken (M : ℝ) : A B + M * n B - M / 8 * P B = ham A n h M B B := by
  rw [ham_self hm.diag, hm.pairs_broken, mul_zero, sub_zero]

/-- **The form of the Hamiltonian** is at least the energy without a part of the mass of the
neighbouring quarks, minus `8 k θ² / M`. -/
theorem form_ge {M : ℝ} (hM : 0 < M) (hθ : 0 < θ) (y : X → ℝ) :
    ∑ x, (A x + M * n x - M / 8 * P x) * y x ^ 2 - 8 * k * θ ^ 2 / M * (y ⬝ᵥ y) ≤
      y ⬝ᵥ ham A n h M *ᵥ y := by
  have h1 := hm.form (η := 8 * θ / M) (by positivity) y
  have h2 : y ⬝ᵥ ham A n h M *ᵥ y = ∑ x, (A x + M * n x) * y x ^ 2 -
      ∑ x, ∑ z, h x z * (y x * y z) := by
    rw [dotProduct, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    have h3 : ∑ z, (if x = z then A x + M * n x else 0) * y z = (A x + M * n x) * y x := by simp
    simp only [mulVec, dotProduct, ham, of_apply, sub_mul, sum_sub_distrib]
    rw [h3, mul_sub, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun z _ ↦ by ring
  have h4 : ∑ x, (θ / (8 * θ / M) * P x + θ * (8 * θ / M) * k) * y x ^ 2 =
      ∑ x, M / 8 * P x * y x ^ 2 + 8 * k * θ ^ 2 / M * (y ⬝ᵥ y) := by
    rw [dotProduct, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    field_simp
  rw [h4] at h1
  rw [h2]
  have h5 : ∑ x, (A x + M * n x - M / 8 * P x) * y x ^ 2 =
      ∑ x, (A x + M * n x) * y x ^ 2 - ∑ x, M / 8 * P x * y x ^ 2 := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun x _ ↦ by ring
  rw [h5]
  linarith

/-- **The mass at which the two weights are equal**: there is a mass `M` with
`|2 M - k a| ≤ 40 θ² / a` and a nonnegative ground state with the same weight at the string and at
the broken string. -/
theorem exists_equal_weights (hk3 : 3 ≤ k) (ha : 0 < a) (hθ : 0 < θ) (hθa : θ ≤ a / 20) :
    ∃ M E φ, |2 * M - k * a| ≤ 40 * θ ^ 2 / a ∧ IsGroundState (ham A n h M) E φ ∧
      (∀ x, 0 ≤ φ x) ∧ φ S = φ B := by
  have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hka : 3 * a ≤ k * a := by gcongr
  set δ := 40 * θ ^ 2 / a with hδ
  have hδa : δ * a = 40 * θ ^ 2 := by rw [hδ]; field_simp
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ a / 10 := by
    rw [hδ, div_le_iff₀ ha]
    nlinarith
  have hneg : ∀ M, ∀ x y : X, x ≠ y → ham A n h M x y ≤ 0 := fun M x y hxy ↦ by
    rw [ham_ne A n h M hxy]
    exact neg_nonpos.2 (hm.nonneg x y)
  have : Nonempty X := ⟨S⟩
  have hSB := hm.ne
  have hdS := hm.ham_string
  have hdB := hm.ham_broken
  have hWS := hm.weight_string
  have hWB := hm.weight_broken
  -- near the resonance
  have hnear : ∀ {M}, |2 * M - k * a| ≤ δ → 0 < M ∧ 8 * k * θ ^ 2 / M ≤ 9 / 20 * δ ∧
      (∀ x, x ≠ S → x ≠ B →
        max (ham A n h M (S) (S))
          (ham A n h M (B) (B)) + a / 2 ≤ A x + M * n x - M / 8 * P x) := fun {M} hM ↦ by
    obtain ⟨h1, h2⟩ := abs_le.1 hM
    have hM0 : 0 < M := by linarith
    refine ⟨hM0, ?_, fun x hx hx' ↦ ?_⟩
    · rw [div_le_iff₀ hM0]
      have h3 : 8 * k * θ ^ 2 = k * a * δ / 5 := by
        rw [mul_assoc (k : ℝ), mul_comm a, hδa]
        ring
      have h4 : k * a ≤ 9 / 4 * M := by linarith
      rw [h3]
      nlinarith
    · rw [hdS, hdB]
      exact hm.gap (by rw [abs_sub_comm]; linarith) hx hx'
  -- the energy of the ground state
  have hle : ∀ {M E φ}, IsGroundState (ham A n h M) E φ → ∀ x, E ≤ ham A n h M x x :=
    fun {M E φ} hφ x ↦ by
    have h1 := hφ.le (Pi.single x 1)
    rwa [single_dotProduct, Pi.single_eq_same, one_mul, mul_one, mulVec_single_one,
      single_dotProduct, one_mul] at h1
  have hge : ∀ {M E φ}, |2 * M - k * a| ≤ δ → IsGroundState (ham A n h M) E φ →
      k * a * φ (S) ^ 2 + 2 * M * φ (B) ^ 2 +
        (max (k * a) (2 * M) + a / 2) * (1 - φ (S) ^ 2 - φ (B) ^ 2) -
          9 / 20 * δ ≤ E := fun {M E φ} hM hφ ↦ by
    obtain ⟨hM0, h1, h2⟩ := hnear hM
    have h3 := weight_le hSB (hm.form_ge hM0 hθ) (hWS M) (hWB M) h2
      hφ.normalized
    rw [hφ.eigen, dotProduct_smul, hφ.normalized, smul_eq_mul, mul_one, hdS, hdB] at h3
    linarith
  have hsum2 : ∀ {M E φ}, IsGroundState (ham A n h M) E φ →
      φ (S) ^ 2 + φ (B) ^ 2 ≤ 1 := fun {M E φ} hφ ↦ by
    rw [← hφ.normalized, dotProduct, ← add_sum_erase _ _ (mem_univ (S)),
      ← add_sum_erase _ _ (mem_erase.2 ⟨hSB.symm, mem_univ (B)⟩)]
    have : 0 ≤ ∑ x ∈ (univ.erase (S)).erase (B), φ x * φ x :=
      sum_nonneg fun x _ ↦ mul_self_nonneg _
    nlinarith
  have hcont : Continuous fun M ↦ ham A n h M := by
    refine continuous_matrix fun x y ↦ ?_
    simp only [ham, of_apply]
    split_ifs <;> fun_prop
  -- the mass at which the two weights are equal
  obtain ⟨M, hMI, E, φ, hφ, h0, heq⟩ := exists_isGroundState_eq (S := S)
    (B := B) hcont (fun M ↦ hm.isSymm_ham M) hneg
    (m₁ := (k * a - δ) / 2) (m₂ := (k * a + δ) / 2) (by linarith)
    (fun E φ hφ hpos ↦ by
      by_contra! h
      have h1 := hge (M := (k * a - δ) / 2) (by rw [abs_le]; constructor <;> linarith) hφ
      have h2 := hle hφ (B)
      have h3 := pow_lt_pow_left₀ h (hpos _) two_ne_zero
      have h4 := hsum2 hφ
      rw [hdB] at h2
      rw [max_eq_left (by linarith)] at h1
      nlinarith)
    (fun E φ hφ hpos ↦ by
      by_contra! h
      have h1 := hge (M := (k * a + δ) / 2) (by rw [abs_le]; constructor <;> linarith) hφ
      have h2 := hle hφ (S)
      have h3 := pow_lt_pow_left₀ h (hpos _) two_ne_zero
      have h4 := hsum2 hφ
      rw [hdS] at h2
      rw [max_eq_right (by linarith)] at h1
      nlinarith)
  have hM : |2 * M - k * a| ≤ δ := by
    rw [abs_le]
    constructor <;> linarith [hMI.1, hMI.2]
  exact ⟨M, E, φ, hM, hφ, h0, heq⟩

/-- **At resonance the string breaks.** Let `k ≥ 3` and `θ ≤ a / 20`, and let `k` steps with
amplitudes of at least `θ₀` lead from the string `S` to the broken string `B`, through
configurations with an energy of at most `k a + 4 M`. If the ground states vanish nowhere, there are
a mass `M` with `|2 M - k a| ≤ 40 θ² / a` and a time `0 < t ≤ π k / (θ₀ (θ₀ / (5 M))^{k - 1})` such
that the amplitude of the transition from `S` to `B` is at least `1 - 228 θ² / a²`. -/
theorem exists_breaking (hk3 : 3 ≤ k) (ha : 0 < a) (hθ : 0 < θ) (hθa : θ ≤ a / 20) {θ₀ : ℝ}
    (hθ₀ : 0 < θ₀) {p : ℕ → X} (hp : Set.InjOn p (Set.Iic k)) (hpS : p 0 = S) (hpB : p k = B)
    (hstep : ∀ i < k, θ₀ ≤ h (p i) (p (i + 1)))
    (hdiag : ∀ {M : ℝ}, 0 ≤ M → ∀ i ≤ k, A (p i) + M * n (p i) ≤ k * a + 4 * M)
    (hpos : ∀ {M E : ℝ} {φ : X → ℝ}, IsGroundState (ham A n h M) E φ → (∀ x, 0 ≤ φ x) →
      ∀ x, 0 < φ x) :
    ∃ M t : ℝ, |2 * M - k * a| ≤ 40 * θ ^ 2 / a ∧ 0 < t ∧
      t ≤ Real.pi * k / (θ₀ * (θ₀ / (5 * M)) ^ (k - 1)) ∧
      1 - 228 * (θ / a) ^ 2 ≤ ‖NormedSpace.exp ((t : ℂ) • (-Complex.I •
        (ham A n h M).map Complex.ofReal)) B S‖ := by
  have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hka : 3 * a ≤ k * a := by gcongr
  set δ := 40 * θ ^ 2 / a with hδ
  have hδa : δ * a = 40 * θ ^ 2 := by rw [hδ]; field_simp
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ a / 10 := by
    rw [hδ, div_le_iff₀ ha]
    nlinarith
  have hneg : ∀ M, ∀ x y : X, x ≠ y → ham A n h M x y ≤ 0 := fun M x y hxy ↦ by
    rw [ham_ne A n h M hxy]
    exact neg_nonpos.2 (hm.nonneg x y)
  have : Nonempty X := ⟨S⟩
  have hSB := hm.ne
  have hdS := hm.ham_string
  have hdB := hm.ham_broken
  have hWS := hm.weight_string
  have hWB := hm.weight_broken
  -- near the resonance
  have hnear : ∀ {M}, |2 * M - k * a| ≤ δ → 0 < M ∧ 8 * k * θ ^ 2 / M ≤ 9 / 20 * δ ∧
      (∀ x, x ≠ S → x ≠ B →
        max (ham A n h M (S) (S))
          (ham A n h M (B) (B)) + a / 2 ≤ A x + M * n x - M / 8 * P x) := fun {M} hM ↦ by
    obtain ⟨h1, h2⟩ := abs_le.1 hM
    have hM0 : 0 < M := by linarith
    refine ⟨hM0, ?_, fun x hx hx' ↦ ?_⟩
    · rw [div_le_iff₀ hM0]
      have h3 : 8 * k * θ ^ 2 = k * a * δ / 5 := by
        rw [mul_assoc (k : ℝ), mul_comm a, hδa]
        ring
      have h4 : k * a ≤ 9 / 4 * M := by linarith
      rw [h3]
      nlinarith
    · rw [hdS, hdB]
      exact hm.gap (by rw [abs_sub_comm]; linarith) hx hx'
  -- the energy of the ground state
  have hle : ∀ {M E φ}, IsGroundState (ham A n h M) E φ → ∀ x, E ≤ ham A n h M x x :=
    fun {M E φ} hφ x ↦ by
    have h1 := hφ.le (Pi.single x 1)
    rwa [single_dotProduct, Pi.single_eq_same, one_mul, mul_one, mulVec_single_one,
      single_dotProduct, one_mul] at h1
  have hge : ∀ {M E φ}, |2 * M - k * a| ≤ δ → IsGroundState (ham A n h M) E φ →
      k * a * φ (S) ^ 2 + 2 * M * φ (B) ^ 2 +
        (max (k * a) (2 * M) + a / 2) * (1 - φ (S) ^ 2 - φ (B) ^ 2) -
          9 / 20 * δ ≤ E := fun {M E φ} hM hφ ↦ by
    obtain ⟨hM0, h1, h2⟩ := hnear hM
    have h3 := weight_le hSB (hm.form_ge hM0 hθ) (hWS M) (hWB M) h2
      hφ.normalized
    rw [hφ.eigen, dotProduct_smul, hφ.normalized, smul_eq_mul, mul_one, hdS, hdB] at h3
    linarith
  have hsum2 : ∀ {M E φ}, IsGroundState (ham A n h M) E φ →
      φ (S) ^ 2 + φ (B) ^ 2 ≤ 1 := fun {M E φ} hφ ↦ by
    rw [← hφ.normalized, dotProduct, ← add_sum_erase _ _ (mem_univ (S)),
      ← add_sum_erase _ _ (mem_erase.2 ⟨hSB.symm, mem_univ (B)⟩)]
    have : 0 ≤ ∑ x ∈ (univ.erase (S)).erase (B), φ x * φ x :=
      sum_nonneg fun x _ ↦ mul_self_nonneg _
    nlinarith
  obtain ⟨M, E, φ, hM, hφ, h0, heq⟩ := hm.exists_equal_weights hk3 ha hθ hθa
  obtain ⟨hM0, h1, h2⟩ := hnear hM
  obtain ⟨hM1, hM2⟩ := abs_le.1 hM
  have hEge : k * a - 2 * δ ≤ E := by
    have h3 := hge hM hφ
    have h4 := hsum2 hφ
    have h5 := le_max_left (k * a) (2 * M)
    nlinarith [sq_nonneg (φ (B))]
  have hq : (|k * a - 2 * M| / 2 + 8 * k * θ ^ 2 / M) / (a / 2) ≤ 76 * (θ / a) ^ 2 := by
    rw [div_le_iff₀ (by positivity), abs_sub_comm]
    have h3 : 76 * (θ / a) ^ 2 * (a / 2) = 19 / 20 * δ := by
      rw [hδ]
      field_simp
      norm_num
    rw [h3]
    linarith
  have hθa' : (θ / a) ^ 2 ≤ (1 / 20) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [div_le_iff₀ ha]
    linarith
  obtain ⟨t, ht0, ht, hamp⟩ := exists_transition (hm.isSymm_ham M) hφ (hpos hφ h0) (hneg M) (k := k)
    (by omega) (p := p) hp hθ₀ (R := 5 * M) (by positivity)
    (fun i hi ↦ by
      have h6 : p i ≠ p (i + 1) := fun h ↦ by
        have := hp (show i ≤ k by omega) (show i + 1 ≤ k by omega) h
        omega
      rw [ham_ne A n h M h6]
      exact neg_le_neg (hstep i hi))
    (fun i hi ↦ by
      have h3 := hdiag hM0.le i hi
      rw [ham_self hm.diag]
      linarith) (by rw [hpS, hpB]; exact heq) (by
      rw [hpS, hpB, ham_ne A n h M hm.ne, hm.string_broken, neg_zero]) (g := a / 2) (by positivity)
    (κ := 8 * k * θ ^ 2 / M) (by positivity) (hm.form_ge hM0 hθ) (by rw [hpS]; exact hWS M)
    (by rw [hpB]; exact hWB M) (by rw [hpS, hpB]; exact h2) rfl
    (by rw [hpS, hpB, hdS, hdB]; exact hq.trans (by linarith))
  rw [hpS, hpB] at hamp
  refine ⟨M, t, hM, ht0, ht, le_trans ?_ hamp⟩
  rw [hdS, hdB]
  linarith

/-- **Away from the resonance the string stays for all times.** Let `k ≥ 3`, `0 < Δ ≤ a / 4`, and
`2 M ≥ k a + Δ` or `k a - a / 4 ≤ 2 M ≤ k a - Δ`. Then the amplitude to find the string unchanged is
at least `1 - 72 θ² / (a Δ)` at every time. -/
theorem survival_ge (hk3 : 3 ≤ k) (ha : 0 < a) (hθ : 0 < θ) {M Δ : ℝ} (hΔ : 0 < Δ)
    (hΔa : Δ ≤ a / 4)
    (hM : k * a + Δ ≤ 2 * M ∨ k * a - a / 4 ≤ 2 * M ∧ 2 * M ≤ k * a - Δ) (T : ℝ) :
    1 - 72 * (θ ^ 2 / (a * Δ)) ≤ ‖NormedSpace.exp ((T : ℂ) • (-Complex.I •
      (ham A n h M).map Complex.ofReal)) S S‖ := by
  have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hka : 3 * a ≤ k * a := by gcongr
  have hneg : ∀ x y : X, x ≠ y → ham A n h M x y ≤ 0 := fun x y hxy ↦ by
    rw [ham_ne A n h M hxy]
    exact neg_nonpos.2 (hm.nonneg x y)
  have hdS := hm.ham_string M
  have hdB := hm.ham_broken M
  have hM1 : 11 / 12 * (k * a) ≤ 2 * M := by rcases hM with h | h <;> linarith [h]
  have hM0 : 0 < M := by linarith
  have hκ : 8 * k * θ ^ 2 / M ≤ 18 * (θ ^ 2 / a) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hM0 ha]
    nlinarith [sq_nonneg θ]
  have hθ2 : 0 < θ ^ 2 / a := by positivity
  have hq : θ ^ 2 / (a * Δ) = θ ^ 2 / a / Δ := by rw [div_div]
  have hform := hm.form_ge hM0 hθ
  rw [hq]
  rcases hM with hM | ⟨hM2, hM3⟩
  · refine le_trans ?_ (lowest_survival_ge (hm.isSymm_ham M) hneg hΔ hform (hm.weight_string M)
      (fun x hx ↦ ?_) T)
    · have h1 : 8 * k * θ ^ 2 / M / Δ ≤ 18 * (θ ^ 2 / a) / Δ := by gcongr
      have h2 : 18 * (θ ^ 2 / a) / Δ = 18 * (θ ^ 2 / a / Δ) := by ring
      have h3 : 0 < θ ^ 2 / a / Δ := by positivity
      linarith
    · rw [hdS]
      exact hm.above hΔ hΔa hM hx
  · refine le_trans ?_ (next_survival_ge (hm.isSymm_ham M) hneg (κ := 8 * k * θ ^ 2 / M)
      (δ := k * a - 2 * M) (g := a / 2) (by positivity) (by linarith) (by positivity) hm.ne hform
        (hm.weight_string M)
      (hm.weight_broken M) (by rw [hdS, hdB]; ring)
        (by rw [ham_ne A n h M hm.ne, hm.string_broken, neg_zero]) (fun x hx hx' ↦ ?_) T)
    · have h1 : 8 * k * θ ^ 2 / M / (k * a - 2 * M) ≤ 18 * (θ ^ 2 / a) / Δ := by
        gcongr
        linarith
      have h2 : 2 * (8 * k * θ ^ 2 / M) / (a / 2) ≤ 18 * (θ ^ 2 / a) / Δ := by
        rw [div_le_div_iff₀ (by positivity) hΔ]
        nlinarith
      have h3 : 18 * (θ ^ 2 / a) / Δ = 18 * (θ ^ 2 / a / Δ) := by ring
      linarith
    · have h1 := hm.gap (M := M) (by rw [abs_le]; constructor <;> linarith) hx hx'
      rw [hdS]
      exact le_trans (by linarith [le_max_left ((k : ℝ) * a) (2 * M)]) h1

end IsModel

end StringBreaking

end LGT
