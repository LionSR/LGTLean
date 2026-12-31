/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingCriterionPhase
import LGTLean.Examples.IsingLowSpectrum
import LGTLean.Examples.IsingSusceptibility
import LGTLean.Examples.Z2Square.TopologicalOrder

/-!
# The first odd level of the quantum Ising model closes at the critical point

`H = a Σ_e (1 - σ_e σ_e') + b Σ_p (1 - F_p)`, `b = -2β > 0`, on the torus `(ℤ/L)²`, periodic.
Let `m` be a lower bound for the energy above the ground state of all states that are odd under the
flip of all spins (`LGT.Ising.HasOddGap`).

* If the finite criterion for the decay of the correlations fails at `(a, β)`, then
  `m² ⌊L/2⌋ ≤ 64 b (2 a + 1)` (`LGT.Ising.oddGap_sq_le_of_not`).
* **One sharp transition** (`LGT.Ising.exists_sharp_oddGap`): there is one `l ∈ (0, ∞)`, the
  critical value of the `ℤ₂` gauge theory, such that for `a < l |β|` there is an odd gap that is
  uniform in `L`, and for `a ≥ l |β|`, the critical point included, `m² ⌊L/2⌋ ≤ 64 b (2 a + 1)`:
  the first odd level tends to the ground state energy at least like `L^{-1/2}`.

*Proof.* With `S = Σ_p σ_p` and the ground state `ψ`, the energy of `S ψ` above that of `ψ` is
`⟨ψ, [S, [H, S]] ψ⟩/2 ≤ 2 b L²` (`LGT.Ising.sum_rule`), so `‖S ψ‖² ≤ 2 b L²/m`. Hence the static
susceptibility for a field that couples to `S` is at most of the order of `L² b/m²`
(`LGT.FieldResponse.response_le`). If the criterion fails, it is at least of the order of `L³`
(`LGT.Ising.exists_le_susceptibility`). At the critical point the bound follows from those for
larger `a`, since for fixed `L` the levels are continuous in `a` (`LGT.Ising.HasOddGap.mono`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open LGT.GroupElement (sgn)
open Finset Matrix Filter LGT.FieldResponse
open scoped Topology

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

open GroupElement Z2

local notation "ℤ₂" => Multiplicative (ZMod 2)

variable {l : ℕ} [NeZero l]

/-- The matrix `-H` of the periodic model. -/
abbrev periodicMatrix (l : ℕ) [NeZero l] (a b : ℝ) :
    Matrix ((Fin 2 → ZMod l) → ℤ₂) ((Fin 2 → ZMod l) → ℤ₂) ℝ := twistedMatrix (fun _ ↦ 1) a b

/-- **An odd gap**: with the largest eigenvalue `Λ` of `-H`, the energy of all states that are odd
under the flip of all spins is at least `m` above `-Λ`. -/
def HasOddGap (l : ℕ) [NeZero l] (a b m : ℝ) : Prop :=
  ∀ Λ : ℝ, IsGreatest (Set.range (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues)
    Λ → ∀ o : ((Fin 2 → ZMod l) → ℤ₂) → ℝ, (∀ U, o (flipAll U) = -o U) →
      form (periodicMatrix l a b) o ≤ (Λ - m) * ∑ U, o U ^ 2

/-! ### The flips -/

theorem flipSpin_flipSpin (p : Fin 2 → ZMod l) (U : (Fin 2 → ZMod l) → ℤ₂) :
    flipSpin p (flipSpin p U) = U := by
  have h : ∀ g : ℤ₂, Multiplicative.ofAdd 1 * (Multiplicative.ofAdd 1 * g) = g := by decide
  rw [flipSpin, flipSpin, Function.update_self, h, Function.update_idem, Function.update_eq_self]

theorem sum_flipSpin (p : Fin 2 → ZMod l) (f : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) :
    ∑ U, f (flipSpin p U) = ∑ U, f U :=
  Equiv.sum_comp (Function.Involutive.toPerm (flipSpin p) (flipSpin_flipSpin p)) f

theorem flipAll_flipAll (U : (Fin 2 → ZMod l) → ℤ₂) : flipAll (flipAll U) = U := by
  have h : ∀ g : ℤ₂, Multiplicative.ofAdd 1 * (Multiplicative.ofAdd 1 * g) = g := by decide
  exact funext fun p ↦ h (U p)

theorem signR_ofAdd_mul (g : ℤ₂) : sgn (Multiplicative.ofAdd 1 * g) = -sgn g := by
  have h4 : signEquiv (Multiplicative.ofAdd 1) = -1 := by decide
  rw [sgn, sgn, signEquiv_mul, h4]
  push_cast
  ring

theorem spinTotal_flipAll (U : (Fin 2 → ZMod l) → ℤ₂) : spinTotal (flipAll U) = -spinTotal U := by
  rw [spinTotal, spinTotal, ← sum_neg_distrib]
  exact sum_congr rfl fun p _ ↦ signR_ofAdd_mul _

theorem sq_spinTotal_sub (p : Fin 2 → ZMod l) (U : (Fin 2 → ZMod l) → ℤ₂) :
    (spinTotal U - spinTotal (flipSpin p U)) ^ 2 = 4 := by
  have h1 : spinTotal U - spinTotal (flipSpin p U) = 2 * sgn (U p) := by
    rw [spinTotal, spinTotal, ← sum_sub_distrib, sum_eq_single p]
    · rw [flipSpin, Function.update_self, signR_ofAdd_mul]
      ring
    · intro q _ hq
      rw [flipSpin, Function.update_of_ne hq, sub_self]
    · exact fun h ↦ (h (mem_univ _)).elim
  rw [h1]
  rcases GroupElement.sgn_eq (U p) with h | h <;> rw [h] <;> norm_num

theorem abs_spinTotal_le (U : (Fin 2 → ZMod l) → ℤ₂) : |spinTotal U| ≤ l ^ 2 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ p, |sgn (U p)| = 1 := fun p ↦ by
    rcases GroupElement.sgn_eq (U p) with h | h <;> rw [h] <;> norm_num
  simp only [h, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  push_cast
  exact le_rfl

/-- The action of the matrix on real functions. -/
theorem twistedMatrix_mulVec_real (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (κ b : ℝ)
    (f : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) (U : (Fin 2 → ZMod l) → ℤ₂) :
    (twistedMatrix J κ b *ᵥ f) U =
      -(b * ∑ p, (f U - f (flipSpin p U))) + isingPotential J κ U * f U := by
  have h1 := twistedMatrix_mulVec J κ b (fun U ↦ (f U : ℂ)) U
  have h2 : ((twistedMatrix J κ b).map ((↑) : ℝ → ℂ)).mulVec (fun U ↦ (f U : ℂ)) U =
      (((twistedMatrix J κ b *ᵥ f) U : ℝ) : ℂ) := by
    simp only [mulVec, dotProduct, Matrix.map_apply]
    push_cast
    rfl
  rw [h2] at h1
  exact_mod_cast h1

theorem twistedMatrix_flipSpin_pos (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (κ : ℝ) {b : ℝ}
    (hb : 0 < b) (p : Fin 2 → ZMod l) (U : (Fin 2 → ZMod l) → ℤ₂) :
    0 < twistedMatrix J κ b U (flipSpin p U) := by
  classical
  have hne : flipSpin p U ≠ U := fun h ↦ by
    have h1 := congrFun h p
    rw [flipSpin, Function.update_self] at h1
    revert h1
    generalize U p = g
    revert g
    decide
  have h1 := twistedMatrix_mulVec_real J κ b (fun W ↦ if W = flipSpin p U then 1 else 0) U
  have h2 : (twistedMatrix J κ b *ᵥ fun W ↦ if W = flipSpin p U then (1 : ℝ) else 0) U =
      twistedMatrix J κ b U (flipSpin p U) := by
    simp [mulVec, dotProduct]
  rw [h2] at h1
  rw [h1]
  simp only [ite_eq_right (Ne.symm hne), mul_zero, add_zero, zero_sub, sum_neg_distrib, mul_neg,
    neg_neg]
  refine mul_pos hb (sum_pos' (fun q _ ↦ by split_ifs <;> norm_num) ⟨p, mem_univ _, ?_⟩)
  rw [ite_eq_left rfl]
  exact one_pos

/-- The matrix connects all configurations, whatever the signs. -/
theorem twistedMatrix_connected (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (κ : ℝ) {b : ℝ} (hb : 0 < b)
    (Z : Set ((Fin 2 → ZMod l) → ℤ₂)) (U₀ : (Fin 2 → ZMod l) → ℤ₂) (hU₀ : U₀ ∈ Z)
    (hZ : ∀ U ∈ Z, ∀ U', 0 < twistedMatrix J κ b U U' → U ≠ U' → U' ∈ Z)
    (U : (Fin 2 → ZMod l) → ℤ₂) : U ∈ Z := by
  classical
  have hstep : ∀ p, ∀ W ∈ Z, flipSpin p W ∈ Z := fun p W hW ↦
    hZ W hW _ (twistedMatrix_flipSpin_pos J κ hb p W) fun h ↦ by
      have h2 := congrFun h p
      rw [flipSpin, Function.update_self] at h2
      revert h2
      generalize W p = g
      revert g
      decide
  have h2 : ∀ s : Finset (Fin 2 → ZMod l), (fun p ↦ if p ∈ s then U p else U₀ p) ∈ Z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hU₀
    | insert q s hq ih =>
      set W : (Fin 2 → ZMod l) → ℤ₂ := fun p ↦ if p ∈ s then U p else U₀ p with hW
      have h3 : (fun p ↦ if p ∈ insert q s then U p else U₀ p) = Function.update W q (U q) := by
        funext p
        by_cases hp : p = q
        · subst hp
          rw [Function.update_self, ite_eq_left (mem_insert_self _ _)]
        · rw [Function.update_of_ne hp, hW]
          simp only [mem_insert, hp, false_or]
      rw [h3]
      have h4 : ∀ g g' : ℤ₂, g = g' ∨ g = Multiplicative.ofAdd 1 * g' := by decide
      rcases h4 (U q) (W q) with h5 | h5
      · rw [h5, Function.update_eq_self]
        exact ih
      · rw [h5]
        exact hstep q W ih
  simpa using h2 univ

/-- **The ground state is unique** and invariant under the flip of all spins. -/
theorem twistedMatrix_top (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (κ : ℝ) {b : ℝ} (hb : 0 < b)
    {i₀ : (Fin 2 → ZMod l) → ℤ₂} (h₀ : ∀ i, (isHermitian_twistedMatrix J κ b).eigenvalues i ≤
      (isHermitian_twistedMatrix J κ b).eigenvalues i₀) :
    (∀ i, i ≠ i₀ → (isHermitian_twistedMatrix J κ b).eigenvalues i <
      (isHermitian_twistedMatrix J κ b).eigenvalues i₀) ∧
    ∀ U, (isHermitian_twistedMatrix J κ b).eigenfunction i₀ (flipAll U) =
      (isHermitian_twistedMatrix J κ b).eigenfunction i₀ U := by
  classical
  have hpos := twistedMatrix_nonneg J κ hb.le
  have h1 := (isHermitian_twistedMatrix J κ b).eigenvalue_lt_of_connected hpos
    (twistedMatrix_connected J κ hb) h₀
  exact ⟨h1, (isHermitian_twistedMatrix J κ b).top_comp_eq h1 hpos flipAll
    (twistedMatrix_flipAll J κ b)⟩

/-! ### The sum rule -/

/-- **The energy of `S ψ`** above that of the ground state `ψ`, for a function `S` that changes by
at most `c_p` if the spin at `p` is flipped. -/
theorem sum_rule_of_le (a : ℝ) {b : ℝ} (hb : 0 ≤ b) {Λ : ℝ}
    {v : ((Fin 2 → ZMod l) → ℤ₂) → ℝ} (hv : periodicMatrix l a b *ᵥ v = Λ • v)
    (hv1 : ∑ U, v U ^ 2 = 1) (S : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) (c : (Fin 2 → ZMod l) → ℝ)
    (hc : ∀ p U, (S U - S (flipSpin p U)) ^ 2 ≤ c p) :
    Λ * ∑ U, (S U * v U) ^ 2 - form (periodicMatrix l a b) (fun U ↦ S U * v U) ≤
      b / 2 * ∑ p, c p := by
  have h1 : Λ * ∑ U, (S U * v U) ^ 2 - form (periodicMatrix l a b) (fun U ↦ S U * v U) =
      b * ∑ p, ∑ U, S U * v U * v (flipSpin p U) * (S U - S (flipSpin p U)) := by
    rw [form, mul_sum, ← sum_sub_distrib, sum_comm, mul_sum]
    refine sum_congr rfl fun U _ ↦ ?_
    have h2 := congrFun hv U
    rw [twistedMatrix_mulVec_real, Pi.smul_apply, smul_eq_mul] at h2
    rw [twistedMatrix_mulVec_real]
    have h3 : Λ * (S U * v U) ^ 2 = S U ^ 2 * v U * (Λ * v U) := by ring
    rw [h3, ← h2]
    have h4 : ∑ p, S U * v U * v (flipSpin p U) * (S U - S (flipSpin p U)) =
          S U * v U * ∑ p, (S U * v U - S (flipSpin p U) *
            v (flipSpin p U)) - S U ^ 2 * v U * ∑ p, (v U - v (flipSpin p U)) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun p _ ↦ by ring
    rw [h4]
    ring
  rw [h1]
  have h2 : ∀ p, ∑ U, S U * v U * v (flipSpin p U) * (S U - S (flipSpin p U)) ≤ c p / 2 :=
    fun p ↦ by
      set A := ∑ U, S U * v U * v (flipSpin p U) * (S U - S (flipSpin p U)) with hA
      have h3 : A = ∑ U, S (flipSpin p U) * v (flipSpin p U) * v U *
          (S (flipSpin p U) - S U) := by
        rw [hA, ← sum_flipSpin p]
        simp only [flipSpin_flipSpin]
      have h4 : A + A = ∑ U, (S U - S (flipSpin p U)) ^ 2 * (v U * v (flipSpin p U)) := by
        nth_rw 2 [h3]
        rw [hA, ← sum_add_distrib]
        exact sum_congr rfl fun U _ ↦ by ring
      have h5 : ∑ U, (S U - S (flipSpin p U)) ^ 2 * (v U * v (flipSpin p U)) ≤
          ∑ U, c p / 2 * (v U ^ 2 + v (flipSpin p U) ^ 2) := by
        refine sum_le_sum fun U _ ↦ ?_
        have h6 : v U * v (flipSpin p U) ≤ (v U ^ 2 + v (flipSpin p U) ^ 2) / 2 := by
          nlinarith [sq_nonneg (v U - v (flipSpin p U))]
        have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg (S U - S (flipSpin p U)))
        have h8 := mul_le_mul_of_nonneg_right (hc p U)
          (by positivity : 0 ≤ (v U ^ 2 + v (flipSpin p U) ^ 2) / 2)
        linarith
      have h6 : ∑ U, c p / 2 * (v U ^ 2 + v (flipSpin p U) ^ 2) = c p := by
        rw [← mul_sum, sum_add_distrib, sum_flipSpin p fun U ↦ v U ^ 2, hv1]
        ring
      linarith
  have h3 := mul_le_mul_of_nonneg_left (sum_le_sum fun p (_ : p ∈ univ) ↦ h2 p) hb
  refine h3.trans (le_of_eq ?_)
  rw [← sum_div]
  ring

/-- The sum rule for the sum of all spins. -/
theorem sum_rule (a : ℝ) {b : ℝ} (hb : 0 ≤ b) {Λ : ℝ} {v : ((Fin 2 → ZMod l) → ℤ₂) → ℝ}
    (hv : periodicMatrix l a b *ᵥ v = Λ • v) (hv1 : ∑ U, v U ^ 2 = 1) :
    Λ * ∑ U, (spinTotal U * v U) ^ 2 -
      form (periodicMatrix l a b) (fun U ↦ spinTotal U * v U) ≤ 2 * b * l ^ 2 := by
  refine (sum_rule_of_le a hb hv hv1 spinTotal (fun _ ↦ 4) fun p U ↦
    (sq_spinTotal_sub p U).le).trans (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-! ### The bound where the criterion fails -/

/-- **The first odd level closes** where the finite criterion fails. -/
theorem oddGap_sq_le_of_not {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0) (h : ¬ HasFiniteCriterion a β)
    (l : ℕ) [NeZero l] {m : ℝ} (hm : 0 < m) (hgap : HasOddGap l a (-(2 * β)) m) :
    m ^ 2 * (l / 2 : ℕ) ≤ 64 * -(2 * β) * (2 * a + 1) := by
  classical
  set b := -(2 * β) with hbdef
  have hb : 0 < b := by rw [hbdef]; linarith
  have hM := isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max hM.eigenvalues
  obtain ⟨hlt, heven⟩ := twistedMatrix_top (l := l) (fun _ ↦ 1) a hb hi₀
  set Λ := hM.eigenvalues i₀ with hΛ
  have hodd := hgap Λ ⟨⟨i₀, rfl⟩, fun _ ⟨j, hj⟩ ↦ hj ▸ hi₀ j⟩
  -- a second level
  obtain ⟨G, hG0, hG⟩ : ∃ G : ℝ, 0 < G ∧ ∀ i, i ≠ i₀ → hM.eigenvalues i ≤ Λ - G := by
    by_cases hne : (univ.erase i₀).Nonempty
    · obtain ⟨j, hj, hmax⟩ := exists_max_image (univ.erase i₀) hM.eigenvalues hne
      refine ⟨Λ - hM.eigenvalues j, sub_pos.2 (hlt j (ne_of_mem_erase hj)), fun i hi ↦ ?_⟩
      rw [sub_sub_cancel]
      exact hmax i (mem_erase.2 ⟨hi, mem_univ i⟩)
    · exact ⟨1, one_pos, fun i hi ↦ (hne ⟨i, mem_erase.2 ⟨hi, mem_univ i⟩⟩).elim⟩
  set v := hM.eigenfunction i₀ with hv
  have hv1 : ∑ U, v U ^ 2 = 1 := by
    have h1 := hM.sum_eigenfunction_mul i₀ i₀
    rw [ite_eq_left rfl] at h1
    rw [← h1]
    exact sum_congr rfl fun U _ ↦ sq _
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne l))
  -- the sum rule
  have hB : ∑ U, (spinTotal U * v U) ^ 2 ≤ 2 * b * l ^ 2 / m := by
    have h1 := sum_rule a hb.le (hM.mulVec_eigenfunction i₀) hv1
    have h2 := hodd (fun U ↦ spinTotal U * v U) fun U ↦ by
      have h3 : v (flipAll U) = v U := heven U
      rw [spinTotal_flipAll, h3]
      ring
    rw [le_div_iff₀ hm]
    linarith
  have hT : NeZero (2 * (l / 2) + 1) := ⟨by omega⟩
  have h1 := response_le hM rfl hG0 hG (π := flipAll) (twistedMatrix_flipAll _ a b)
    flipAll_flipAll hm hodd (S := spinTotal) spinTotal_flipAll (s := (l : ℝ) ^ 2) abs_spinTotal_le
    (B := 2 * b * l ^ 2 / m) (by positivity) hB
    (χ := l ^ 2 * ((l / 2 : ℕ) / (8 * a + 4)) / 2) (2 * (l / 2) + 1) fun T hT h' _ ↦ by
      have : NeZero T := ⟨by omega⟩
      exact one_add_mul_trace_le ha hb T
        (exists_le_susceptibility ha hβ h l T (by omega)).frequently h'
  have h8 : 0 < 8 * a + 4 := by linarith
  have h2 : (l : ℝ) ^ 2 * ((l / 2 : ℕ) / (8 * a + 4)) / 2 =
      (l ^ 2 / (2 * (8 * a + 4) * m ^ 2)) * (m ^ 2 * (l / 2 : ℕ)) := by field_simp
  have h3 : 4 * (2 * b * (l : ℝ) ^ 2 / m) / m =
      (l ^ 2 / (2 * (8 * a + 4) * m ^ 2)) * (64 * b * (2 * a + 1)) := by
    field_simp
    ring
  rw [h2, h3] at h1
  exact le_of_mul_le_mul_left h1 (by positivity)

/-! ### The critical point -/

theorem form_le_top {a b Λ : ℝ} (hΛ : IsGreatest (Set.range
    (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues) Λ)
    (f : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) : form (periodicMatrix l a b) f ≤ Λ * ∑ U, f U ^ 2 := by
  obtain ⟨i₀, hi₀⟩ := hΛ.1
  have h1 := form_le (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b) (G := 0) hi₀
    (fun i _ ↦ by rw [sub_zero]; exact hΛ.2 ⟨i, rfl⟩) f
  rwa [zero_mul, sub_zero] at h1

/-- The energy of a function for two couplings. -/
theorem form_periodicMatrix_mono {a a' b : ℝ} (haa : a ≤ a')
    (f : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) :
    form (periodicMatrix l a' b) f ≤ form (periodicMatrix l a b) f ∧
      form (periodicMatrix l a b) f ≤ form (periodicMatrix l a' b) f +
        4 * l ^ 2 * (a' - a) * ∑ U, f U ^ 2 := by
  have h1 : ∀ U : (Fin 2 → ZMod l) → ℤ₂, 0 ≤ ∑ e : (Fin 2 → ZMod l) × Fin 2,
      (1 - sgnR ((fun _ ↦ 1 : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) e) *
        (sgn (U e.1) * sgn (U (e.1 + Pi.single e.2 1)))) ∧
      ∑ e : (Fin 2 → ZMod l) × Fin 2,
        (1 - sgnR ((fun _ ↦ 1 : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) e) *
          (sgn (U e.1) * sgn (U (e.1 + Pi.single e.2 1)))) ≤ 4 * l ^ 2 := fun U ↦ by
    have h2 : ∀ e : (Fin 2 → ZMod l) × Fin 2,
        0 ≤ 1 - sgnR ((fun _ ↦ 1 : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) e) *
          (sgn (U e.1) * sgn (U (e.1 + Pi.single e.2 1))) ∧
        1 - sgnR ((fun _ ↦ 1 : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) e) *
          (sgn (U e.1) * sgn (U (e.1 + Pi.single e.2 1))) ≤ 2 := fun e ↦ by
      have h3 : sgnR ((fun _ ↦ 1 : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) e) = 1 := by simp [sgnR]
      rw [h3]
      rcases GroupElement.sgn_eq (U e.1) with h | h <;>
        rcases GroupElement.sgn_eq (U (e.1 + Pi.single e.2 1)) with h' | h' <;> rw [h,
            h'] <;> norm_num
    refine ⟨sum_nonneg fun e _ ↦ (h2 e).1, (sum_le_sum fun e _ ↦ (h2 e).2).trans (le_of_eq ?_)⟩
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  have h2 : ∀ a, form (periodicMatrix l a b) f = ∑ U, f U * -(b * ∑ p, (f U - f (flipSpin p U))) -
      a * ∑ U, (∑ e : (Fin 2 → ZMod l) × Fin 2,
        (1 - sgnR ((fun _ ↦ 1 : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) e) *
          (sgn (U e.1) * sgn (U (e.1 + Pi.single e.2 1))))) * f U ^ 2 := fun a ↦ by
    rw [form, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun U _ ↦ ?_
    rw [twistedMatrix_mulVec_real, isingPotential]
    ring
  rw [h2 a, h2 a']
  set P := ∑ U, (∑ e : (Fin 2 → ZMod l) × Fin 2,
    (1 - sgnR ((fun _ ↦ 1 : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) e) *
      (sgn (U e.1) * sgn (U (e.1 + Pi.single e.2 1))))) * f U ^ 2 with hP
  have hP0 : 0 ≤ P := sum_nonneg fun U _ ↦ mul_nonneg (h1 U).1 (sq_nonneg _)
  have hP1 : P ≤ 4 * l ^ 2 * ∑ U, f U ^ 2 := by
    rw [hP, mul_sum]
    exact sum_le_sum fun U _ ↦ mul_le_mul_of_nonneg_right (h1 U).2 (sq_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left hP1 (sub_nonneg.2 haa)
  have h4 := mul_nonneg (sub_nonneg.2 haa) hP0
  constructor <;> linarith

/-- The odd gap at a slightly larger coupling. -/
theorem HasOddGap.mono {a a' b m : ℝ} (haa : a ≤ a') (h : HasOddGap l a b m) :
    HasOddGap l a' b (m - 4 * l ^ 2 * (a' - a)) := by
  intro Λ' hΛ' o ho
  have hM := isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b
  obtain ⟨i, hi⟩ := Finite.exists_max hM.eigenvalues
  have h1 := h (hM.eigenvalues i) ⟨⟨i, rfl⟩, fun _ ⟨j, hj⟩ ↦ hj ▸ hi j⟩ o ho
  have hv1 : ∑ U, hM.eigenfunction i U ^ 2 = 1 := by
    have h1 := hM.sum_eigenfunction_mul i i
    rw [ite_eq_left rfl] at h1
    rw [← h1]
    exact sum_congr rfl fun U _ ↦ sq _
  have h2 := (form_periodicMatrix_mono (l := l) (b := b) haa (hM.eigenfunction i)).2
  have h3 := form_le_top hΛ' (hM.eigenfunction i)
  have h4 := hM.energy_eigenfunction i
  rw [hv1, mul_one] at h2 h3 h4
  change form _ _ = _ at h4
  have h5 := (form_periodicMatrix_mono (l := l) (b := b) haa o).1
  have h6 : hM.eigenvalues i ≤ Λ' + 4 * l ^ 2 * (a' - a) := by linarith
  have h7 := mul_le_mul_of_nonneg_right h6 (sum_nonneg fun U _ ↦ sq_nonneg (o U) :
    0 ≤ ∑ U, o U ^ 2)
  linarith

/-- **The first odd level of the quantum Ising model**: one sharp transition, at the critical value
`l` of the `ℤ₂` gauge theory. For `a < l |β|` the odd states have a gap that is uniform in `L`. For
all `a ≥ l |β|` a gap `m` of the odd states on the torus of the side `L` satisfies
`m² ⌊L/2⌋ ≤ 64 b (2 a + 1)`, `b = 2 |β|`. -/
theorem exists_sharp_oddGap : ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (a < l₀ * |β| → HasBoundedEnergy a β ∧ ∃ g : ℝ, 0 < g ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L],
      L₀ ≤ L → HasOddGap L a (2 * |β|) g) ∧
    (l₀ * |β| < a → HasLinearEnergyLimit a β) ∧
    (l₀ * |β| ≤ a → ∀ (L : ℕ) [NeZero L] (m : ℝ), 0 < m → HasOddGap L a (2 * |β|) m →
      m ^ 2 * (L / 2 : ℕ) ≤ 64 * (2 * |β|) * (2 * a + 1)) := by
  obtain ⟨l₀, hl₀, h⟩ := exists_sharp_criterion
  refine ⟨l₀, hl₀, fun {a β} ha hβ ↦ ⟨fun h1 ↦ ?_, (h ha hβ).2, fun h1 L _ m hm hgap ↦ ?_⟩⟩
  · obtain ⟨hcrit, hbdd⟩ := (h ha hβ).1 h1
    refine ⟨hbdd, ?_⟩
    obtain ⟨C, c, g, hc, hg, L₀, hL₀⟩ := exists_low_spectrum ha.le hβ hcrit
    rw [abs_of_neg hβ, mul_neg]
    refine ⟨g, hg, L₀, fun L _ hL Λ hΛ o ho ↦ ?_⟩
    set b := -(2 * β) with hbdef
    have hb : 0 < b := by rw [hbdef]; linarith
    have h2 : ∀ J : (Fin 2 → ZMod L) × Fin 2 → ℤˣ, J = torusSign 1 →
        ∃ i₀, ∀ i, i ≠ i₀ → (isHermitian_twistedMatrix (l := L) J a b).eigenvalues i ≤ Λ - g := by
      rintro J rfl
      obtain ⟨i₀, -, -, h3⟩ := hL₀ L hL Λ hΛ 1
      exact ⟨i₀, h3⟩
    obtain ⟨i₀, hi₀⟩ := h2 (fun _ ↦ 1) torusSign_one.symm
    have hM := isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
    obtain ⟨j, hj⟩ := hΛ.1
    have hj0 : j = i₀ := by
      by_contra hne
      have h3 := hi₀ j hne
      rw [hj] at h3
      linarith
    subst hj0
    have heven := (twistedMatrix_top (l := L) (fun _ ↦ 1) a hb (i₀ := j) fun i ↦ by
      rw [hj]; exact hΛ.2 ⟨i, rfl⟩).2
    have h4 := form_le hM hj hi₀ o
    have h5 : hM.realCoefficient o j = 0 := by
      have h6 : hM.realCoefficient o j = -hM.realCoefficient o j := by
        conv_lhs => rw [Matrix.IsHermitian.realCoefficient, ← Equiv.sum_comp flipAll]
        rw [Matrix.IsHermitian.realCoefficient, ← sum_neg_distrib]
        refine sum_congr rfl fun U _ ↦ ?_
        rw [heven, ho]
        ring
      linarith
    rw [h5] at h4
    linarith
  · -- the couplings above
    rw [abs_of_neg hβ, mul_neg] at hgap ⊢
    set f : ℝ → ℝ := fun a' ↦ (m - 4 * L ^ 2 * (a' - a)) ^ 2 * (L / 2 : ℕ) with hf
    have hfc : Continuous f := by fun_prop
    have hgc : Continuous fun a' : ℝ ↦ 64 * -(2 * β) * (2 * a' + 1) := by fun_prop
    have h2 : ∀ᶠ a' in nhdsWithin a (Set.Ioi a), f a' ≤ 64 * -(2 * β) * (2 * a' + 1) := by
      have h3 : ∀ᶠ a' in nhdsWithin a (Set.Ioi a), 0 < m - 4 * L ^ 2 * (a' - a) := by
        have h4 : Continuous fun a' : ℝ ↦ m - 4 * L ^ 2 * (a' - a) := by fun_prop
        refine ((h4.tendsto a).eventually_const_lt ?_).filter_mono nhdsWithin_le_nhds
        simpa using hm
      filter_upwards [h3, self_mem_nhdsWithin] with a' h4 h5
      have h5' : a < a' := h5
      have ha' : 0 < a' := ha.trans h5'
      refine oddGap_sq_le_of_not ha'.le hβ (fun h6 ↦ ?_) L h4 (hgap.mono h5'.le)
      exact (h6.hasBoundedEnergy ha'.le hβ).not_hasLinearEnergyLimit
        ((h ha' hβ).2 (h1.trans_lt h5'))
    have h3 := le_of_tendsto_of_tendsto ((hfc.tendsto a).mono_left nhdsWithin_le_nhds)
      ((hgc.tendsto a).mono_left nhdsWithin_le_nhds) h2
    simpa [hf] using h3

end LGT.Ising

end
