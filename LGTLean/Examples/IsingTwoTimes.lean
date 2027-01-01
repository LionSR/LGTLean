/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingTorusOrder

/-!
# Correlations of the quantum Ising model at two times

For the periodic quantum Ising model on `(ℤ/L)²` with the matrix `-H`, the correlation of an
observable `Φ` at the time zero and an observable `Ψ` at the time `J` in the ground state `v`,

`⟨Φ v, e^{-J (H - E₀)} Ψ v⟩ = Σ_i e^{J (λ_i - Λ)} ⟨Φ v, e_i⟩ ⟨e_i, Ψ v⟩`

(`LGT.Ising.groundTwo`), is the limit of the correlations of the classical model with small time
steps, on a circle in time whose length tends to infinity afterwards
(`LGT.Ising.tendsto_pathTwo`, `LGT.Ising.tendsto_thermalTwo`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Matrix Filter LGT.FieldResponse
open scoped Topology Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

open GroupElement Z2

local notation "ℤ₂" => Multiplicative (ZMod 2)

/-! ### Products of matrices as sums over paths -/

section Paths

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {R : Type*} [CommSemiring R]

/-- The product of matrices `A_0 ⋯ A_n` as a sum over paths. -/
theorem prod_range_apply (n : ℕ) (A : ℕ → Matrix Y Y R) (x y : Y) :
    ((List.range (n + 1)).map A).prod x y = ∑ u : Fin (n + 1) → Y, if u 0 = x then
      (∏ i : Fin n, A i (u i.castSucc) (u i.succ)) * A n (u (Fin.last n)) y else 0 := by
  induction n generalizing A x with
  | zero =>
    symm
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Y) _ (fun z ↦ if z = x then A 0 z y else 0)
      fun u ↦ by simp [Equiv.funUnique]]
    simp
  | succ n ih =>
    set r : (Fin (n + 1) → Y) → R := fun u ↦
      (∏ i : Fin n, A (i + 1) (u i.castSucc) (u i.succ)) * A (n + 1) (u (Fin.last n)) y with hr
    have h1 : ((List.range (n + 1 + 1)).map A).prod x y =
        ∑ u : Fin (n + 1) → Y, A 0 x (u 0) * r u := by
      rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map, Matrix.mul_apply]
      simp only [ih, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ ↦ ?_
      rw [sum_eq_single (u 0) (fun z _ hz ↦ by rw [ite_eq_right hz.symm, mul_zero])
        fun h ↦ (h (mem_univ _)).elim, ite_eq_left rfl]
      rfl
    rw [h1]
    symm
    calc _ = ∑ p : Y × (Fin (n + 1) → Y), if p.1 = x then A 0 p.1 (p.2 0) * r p.2 else 0 := by
          refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 2) ↦ Y).symm _ _ fun u ↦ ?_
          obtain ⟨⟨a, w⟩, rfl⟩ := (Fin.consEquiv fun _ : Fin (n + 2) ↦ Y).surjective u
          rw [Equiv.symm_apply_apply]
          change (if (Fin.cons a w : Fin (n + 2) → Y) 0 = x then
            (∏ i : Fin (n + 1), A i ((Fin.cons a w : Fin (n + 2) → Y) i.castSucc)
              ((Fin.cons a w : Fin (n + 2) → Y) i.succ)) *
                A (n + 1) ((Fin.cons a w : Fin (n + 2) → Y) (Fin.last (n + 1))) y else 0) = _
          rw [Fin.cons_zero, Fin.prod_univ_succ, ← Fin.succ_last, Fin.cons_succ]
          simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc,
            mul_assoc, hr, Fin.val_zero, Fin.val_succ]
      _ = _ := by
          rw [Fintype.sum_prod_type, sum_eq_single x (fun z _ hz ↦ by simp [hz])
            fun h ↦ (h (mem_univ _)).elim]
          simp

theorem trace_prod_range (n : ℕ) (A : ℕ → Matrix Y Y R) :
    ((List.range (n + 1)).map A).prod.trace =
      ∑ u : Fin (n + 1) → Y, ∏ i : Fin (n + 1), A i (u i) (u (i + 1)) := by
  rw [trace]
  simp only [Matrix.diag_apply, prod_range_apply]
  rw [sum_comm]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [sum_ite_eq univ (u 0), ite_eq_left (mem_univ _), Fin.prod_univ_castSucc, Fin.last_add_one]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.coeSucc_eq_succ]

theorem prod_range_first (D S : Matrix Y Y R) (r : ℕ) :
    ((List.range (r + 1)).map fun i ↦ if i = 0 then D * S else S).prod = D * S ^ (r + 1) := by
  rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
  have h1 : ((fun i ↦ if i = 0 then D * S else S) ∘ Nat.succ) = fun _ ↦ S :=
    funext fun i ↦ by simp
  rw [h1, List.map_const', List.prod_replicate, List.length_range, ite_eq_left rfl, pow_succ',
    Matrix.mul_assoc]

/-- **Observables at two times** as a sum over closed paths. -/
theorem trace_two_times (Φ Ψ : Y → ℝ) (S : Matrix Y Y ℝ) {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    (diagonal Φ * S ^ k * diagonal Ψ * S ^ (n + 1 - k)).trace =
      ∑ u : Fin (n + 1) → Y, Φ (u 0) * Ψ (u ⟨k, by omega⟩) *
        ∏ i : Fin (n + 1), S (u i) (u (i + 1)) := by
  set A : ℕ → Matrix Y Y ℝ := fun i ↦
    if i = 0 then diagonal Φ * S else if i = k then diagonal Ψ * S else S with hA
  have h1 : ((List.range (n + 1)).map A).prod =
      diagonal Φ * S ^ k * diagonal Ψ * S ^ (n + 1 - k) := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    obtain ⟨r, hr⟩ : ∃ r, n + 1 = k' + 1 + (r + 1) := ⟨n - k' - 1, by omega⟩
    rw [hr, List.range_add, List.map_append, List.prod_append, List.map_map]
    have h2 : (List.range (k' + 1)).map A =
        (List.range (k' + 1)).map fun i ↦ if i = 0 then diagonal Φ * S else S := by
      refine List.map_congr_left fun i hi ↦ ?_
      have := List.mem_range.1 hi
      simp only [hA]
      rw [ite_eq_right (show ¬ i = k' + 1 by omega)]
    have h3 : (A ∘ fun x ↦ k' + 1 + x) = fun i ↦ if i = 0 then diagonal Ψ * S else S := by
      funext i
      simp only [hA, Function.comp_apply]
      rw [ite_eq_right (show ¬ k' + 1 + i = 0 by omega)]
      by_cases hi : i = 0
      · simp [hi]
      · rw [ite_eq_right (show ¬ k' + 1 + i = k' + 1 by omega), ite_eq_right hi]
    rw [h2, h3, prod_range_first, prod_range_first, Nat.succ_eq_add_one,
      show k' + 1 + (r + 1) - (k' + 1) = r + 1 by omega, ← Matrix.mul_assoc]
  rw [← h1, trace_prod_range]
  refine sum_congr rfl fun u _ ↦ ?_
  have h4 : ∀ i : Fin (n + 1), A i (u i) (u (i + 1)) = ((if i = 0 then Φ (u 0) else 1) *
      if i = ⟨k, by omega⟩ then Ψ (u ⟨k, by omega⟩) else 1) * S (u i) (u (i + 1)) := fun i ↦ by
    have h5 : (i : ℕ) = 0 ↔ i = 0 := by rw [← Fin.val_eq_val, Fin.val_zero]
    have h6 : (i : ℕ) = k ↔ i = ⟨k, by omega⟩ := by rw [← Fin.val_eq_val]
    simp only [hA, h5, h6]
    by_cases hi : i = 0
    · subst hi
      have h7 : ¬ (0 : Fin (n + 1)) = ⟨k, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h
        simp at this
        omega
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right h7, diagonal_mul, mul_one]
    · by_cases hi' : i = ⟨k, by omega⟩
      · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_left hi', ite_eq_left hi', diagonal_mul,
          one_mul]
        subst hi'
        rfl
      · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi', ite_eq_right hi', one_mul,
          one_mul]
  simp only [h4, prod_mul_distrib]
  rw [prod_ite_eq' univ (0 : Fin (n + 1)), prod_ite_eq' univ (⟨k, by omega⟩ : Fin (n + 1)),
    ite_eq_left (mem_univ _), ite_eq_left (mem_univ _)]

end Paths

variable {l : ℕ} [NeZero l]

/-! ### One step in time -/

/-- The matrix of one step in time, with the signs `J` of the links in space. -/
def signedStep (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (a b : ℝ) (m : ℕ) :
    Matrix ((Fin 2 → ZMod l) → ℤ₂) ((Fin 2 → ZMod l) → ℤ₂) ℝ :=
  .of fun U U' ↦ Real.exp (((m + 1 : ℕ) : ℝ)⁻¹ * isingPotential J a U) *
    ∏ p, ClassHeat.weight (ClassHeat.laplace (cyclicWeight 2)) (((m + 1 : ℕ) : ℝ)⁻¹ * b)
      (U p * (U' p)⁻¹)

/-- The matrix of one step in time for the periodic model. -/
abbrev stepMatrix (l : ℕ) [NeZero l] (a b : ℝ) (m : ℕ) :
    Matrix ((Fin 2 → ZMod l) → ℤ₂) ((Fin 2 → ZMod l) → ℤ₂) ℝ := signedStep (fun _ ↦ 1) a b m

/-- **The limit of the steps in a unit of time.** -/
theorem tendsto_signedStep (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (a b : ℝ) :
    Tendsto (fun m ↦ signedStep J a b m ^ (m + 1)) atTop
      (𝓝 (NormedSpace.exp (twistedMatrix J a b))) := by
  have h1 := IsReflectionPositive.tendsto_trotter
    (diagonal fun U : (Fin 2 → ZMod l) → ℤ₂ ↦ (isingPotential J a U : ℂ))
    (GroupFold.energy (ClassHeat.laplace (cyclicWeight 2)) b fun _ ↦ 0)
  have h2 : (diagonal fun U : (Fin 2 → ZMod l) → ℤ₂ ↦ (isingPotential J a U : ℂ)) +
      GroupFold.energy (ClassHeat.laplace (cyclicWeight 2)) b (fun _ ↦ 0) =
        (twistedMatrix J a b).map ((↑) : ℝ → ℂ) := by
    change _ = (GroupFold.realEnergy _ b _).map _
    rw [← GroupFold.energy_eq_map, GroupFold.energy, GroupFold.energy, add_comm]
    simp
  rw [h2] at h1
  have h3 : ∀ m : ℕ, (NormedSpace.exp (((m + 1 : ℕ) : ℂ)⁻¹ •
      diagonal fun U : (Fin 2 → ZMod l) → ℤ₂ ↦ (isingPotential J a U : ℂ)) *
        NormedSpace.exp (((m + 1 : ℕ) : ℂ)⁻¹ •
          GroupFold.energy (ClassHeat.laplace (cyclicWeight 2)) b fun _ ↦ 0)) =
      (signedStep J a b m).map ((↑) : ℝ → ℂ) := fun m ↦ by
    ext U U'
    rw [GroupFold.trotterStep_apply]
    rfl
  have h4 : ∀ m : ℕ, ((signedStep J a b m).map ((↑) : ℝ → ℂ)) ^ (m + 1) =
      (signedStep J a b m ^ (m + 1)).map ((↑) : ℝ → ℂ) := fun m ↦
    (map_pow (Complex.ofRealHom.mapMatrix (m := (Fin 2 → ZMod l) → ℤ₂)) _ _).symm
  replace h1 : Tendsto (fun m ↦ (signedStep J a b m ^ (m + 1)).map ((↑) : ℝ → ℂ)) atTop
      (𝓝 ((NormedSpace.exp (twistedMatrix J a b)).map ((↑) : ℝ → ℂ))) := by
    rw [← exp_map_ofReal]
    exact Tendsto.congr (fun m ↦ (congrArg (· ^ (m + 1)) (h3 m)).trans (h4 m)) h1
  have h5 : Continuous fun M : Matrix ((Fin 2 → ZMod l) → ℤ₂) ((Fin 2 → ZMod l) → ℤ₂) ℂ ↦
      M.map Complex.re := continuous_id.matrix_map Complex.continuous_re
  have h6 := (h5.tendsto _).comp h1
  have h7 : ∀ M : Matrix ((Fin 2 → ZMod l) → ℤ₂) ((Fin 2 → ZMod l) → ℤ₂) ℝ,
      (M.map ((↑) : ℝ → ℂ)).map Complex.re = M := fun M ↦ by
    ext U U'
    simp
  rw [h7] at h6
  exact h6.congr fun m ↦ h7 _

theorem tendsto_stepMatrix (a b : ℝ) : Tendsto (fun m ↦ stepMatrix l a b m ^ (m + 1)) atTop
    (𝓝 (NormedSpace.exp (periodicMatrix l a b))) := tendsto_signedStep _ a b

/-- The weight of a closed path of configurations. -/
theorem prod_stepMatrix (a b : ℝ) (m n : ℕ) (ω : (Fin 2 → ZMod l) → Fin (n + 1) → ℤ₂) :
    ∏ i : Fin (n + 1), stepMatrix l a b m (fun p ↦ ω p i) (fun p ↦ ω p (i + 1)) =
      stepFactor l (a / (m + 1)) ^ (n + 1) *
        pathWeight l n (stepTime b m) (a / (m + 1)) ω := by
  have ht : ∀ x : ℝ, ((m + 1 : ℕ) : ℝ)⁻¹ * x = x / (m + 1) := fun x ↦ by
    push_cast
    ring
  have h1 : ∀ z : ZMod (n + 1), stepMatrix l a b m (fun p ↦ ω p z)
      (fun p ↦ ω p (z + 1 : ZMod (n + 1))) =
      stepFactor l (a / (m + 1)) * ((∏ p, (1 + stepTime b m * pairValue n ω (p, z) (p, z + 1))) *
        ∏ e : (Fin 2 → ZMod l) × Fin 2, (1 + Real.tanh (a / (m + 1)) *
          pairValue n ω (e.1, z) (e.1 + Pi.single e.2 1, z))) := fun z ↦ by
    rw [stepMatrix, signedStep, Matrix.of_apply, exp_isingPotential]
    simp only [weight_two, ht]
    have h2 : sgnR 1 = 1 := by simp [sgnR]
    simp only [prod_mul_distrib, prod_const, card_univ, h2, one_mul, stepFactor, stepTime,
      pairValue, mul_pow]
    ring
  change ∏ z : ZMod (n + 1), _ = _
  refine (prod_congr rfl fun z _ ↦ h1 z).trans ?_
  rw [prod_mul_distrib, prod_const, card_univ, ZMod.card, prod_mul_distrib, pathWeight_eq_prod]
  congr 2
  exact prod_comm

/-! ### Two times in the classical model -/

/-- The correlation of `Φ` at the time zero and of `Ψ` after `k` steps. -/
def pathTwo (l n : ℕ) [NeZero l] (w y : ℝ) (k : Fin (n + 1))
    (Φ Ψ : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) : ℝ :=
  (∑ ω, pathWeight l n w y ω * (Φ (fun p ↦ ω p 0) * Ψ fun p ↦ ω p k)) / ∑ ω, pathWeight l n w y ω

theorem sum_pathWeight_two (a b : ℝ) (m : ℕ) {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (Φ Ψ : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) :
    stepFactor l (a / (m + 1)) ^ (n + 1) *
      ∑ ω, pathWeight l n (stepTime b m) (a / (m + 1)) ω *
        (Φ (fun p ↦ ω p 0) * Ψ fun p ↦ ω p ⟨k, by omega⟩) =
      (diagonal Φ * stepMatrix l a b m ^ k * diagonal Ψ *
        stepMatrix l a b m ^ (n + 1 - k)).trace := by
  rw [trace_two_times Φ Ψ _ hk hkn, mul_sum]
  refine Fintype.sum_equiv (Equiv.piComm fun _ _ ↦ ℤ₂) _ _ fun ω ↦ ?_
  have h1 := prod_stepMatrix (l := l) a b m n ω
  change _ = _ * ∏ i : Fin (n + 1), stepMatrix l a b m (fun p ↦ ω p i) (fun p ↦ ω p (i + 1))
  rw [h1]
  change _ = Φ (fun p ↦ ω p 0) * Ψ (fun p ↦ ω p ⟨k, _⟩) * _
  ring

/-- The correlation at two times on a circle of the length `T`. -/
def thermalTwo (l : ℕ) [NeZero l] (a b : ℝ) (T J : ℕ)
    (Φ Ψ : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) : ℝ :=
  (diagonal Φ * NormedSpace.exp (periodicMatrix l a b) ^ J * diagonal Ψ *
    NormedSpace.exp (periodicMatrix l a b) ^ (T - J)).trace /
      (NormedSpace.exp (periodicMatrix l a b) ^ T).trace

theorem exp_pow (a b : ℝ) (T : ℕ) : NormedSpace.exp (periodicMatrix l a b) ^ T =
    NormedSpace.exp ((T : ℝ) • periodicMatrix l a b) := by
  rw [Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul]

theorem trace_exp_pow_pos (a b : ℝ) (T : ℕ) :
    0 < (NormedSpace.exp (periodicMatrix l a b) ^ T).trace := by
  rw [exp_pow, (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).trace_exp_smul]
  exact sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty

/-- **The limit of small time steps**, at the integral times `J` and `T`. -/
theorem tendsto_pathTwo (a b : ℝ) {T J : ℕ} (hJ : 0 < J) (hJT : J < T)
    (Φ Ψ : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) :
    Tendsto (fun m ↦ pathTwo l (T * (m + 1) - 1) (stepTime b m) (a / (m + 1))
      ⟨J * (m + 1), by
        have := Nat.mul_lt_mul_of_pos_right hJT (by omega : 0 < m + 1)
        omega⟩ Φ Ψ) atTop (𝓝 (thermalTwo l a b T J Φ Ψ)) := by
  have hT : 0 < T := hJ.trans hJT
  have h1 := tendsto_stepMatrix (l := l) a b
  have hcont : Continuous fun M : Matrix ((Fin 2 → ZMod l) → ℤ₂) ((Fin 2 → ZMod l) → ℤ₂) ℝ ↦
      (diagonal Φ * M ^ J * diagonal Ψ * M ^ (T - J)).trace := by
        exact (((continuous_const.mul (continuous_id.pow J)).mul continuous_const).mul
          (continuous_id.pow (T - J))).matrix_trace
  have hcont' : Continuous fun M : Matrix ((Fin 2 → ZMod l) → ℤ₂) ((Fin 2 → ZMod l) → ℤ₂) ℝ ↦
      (M ^ T).trace := (continuous_id.pow T).matrix_trace
  have h2 := (hcont.tendsto _).comp h1
  have h3 := (hcont'.tendsto _).comp h1
  refine (h2.div h3 (trace_exp_pow_pos a b T).ne').congr fun m ↦ ?_
  have hlt := Nat.mul_lt_mul_of_pos_right hJT (by omega : 0 < m + 1)
  have hk : 0 < J * (m + 1) := Nat.mul_pos hJ (Nat.succ_pos m)
  have h4 := sum_pathWeight_two (l := l) a b m hk
    (show J * (m + 1) ≤ T * (m + 1) - 1 by omega) Φ Ψ
  have h5 := sum_pathWeight_two (l := l) a b m hk
    (show J * (m + 1) ≤ T * (m + 1) - 1 by omega) (fun _ ↦ 1) fun _ ↦ 1
  simp only [diagonal_one, one_mul, mul_one, ← pow_add] at h5
  have h6 : J * (m + 1) + (T * (m + 1) - 1 + 1 - J * (m + 1)) = (m + 1) * T := by
    rw [time_eq hT, Nat.add_sub_cancel' hlt.le, mul_comm]
  have h7 : T * (m + 1) - 1 + 1 - J * (m + 1) = (m + 1) * (T - J) := by
    rw [time_eq hT, Nat.mul_sub, mul_comm T, mul_comm J]
  rw [h6] at h5
  rw [h7] at h4
  rw [pathTwo, ← mul_div_mul_left _ _ (pow_pos (stepFactor_pos (l := l) (a / ((m : ℝ) + 1)))
    (T * (m + 1) - 1 + 1)).ne', h5]
  rw [Pi.div_apply]
  refine congrArg₂ (· / ·) ?_ ?_
  · refine Eq.trans ?_ h4.symm
    simp only [Function.comp_apply, ← pow_mul]
    rw [mul_comm (m + 1) J]
  · simp only [Function.comp_apply, ← pow_mul]

/-! ### Two times in the ground state -/

/-- **The correlation at two times in the ground state**, `⟨Φ v, e^{-J (H - E₀)} Ψ v⟩`. -/
def groundTwo (l : ℕ) [NeZero l] (a b : ℝ) (i₀ : (Fin 2 → ZMod l) → ℤ₂) (J : ℝ)
    (Φ Ψ : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) : ℝ :=
  ∑ i, Real.exp (J * ((isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i -
      (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i₀)) *
    ((isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).realCoefficient (fun U ↦ Φ U *
        (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenfunction i₀ U) i *
      (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).realCoefficient (fun U ↦ Ψ U *
        (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenfunction i₀ U) i)

theorem trace_two_exp (a b s t : ℝ) (Φ Ψ : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) :
    (diagonal Φ * NormedSpace.exp (s • periodicMatrix l a b) * diagonal Ψ *
      NormedSpace.exp (t • periodicMatrix l a b)).trace =
      ∑ j, Real.exp (t * (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues j) *
        ∑ i, Real.exp (s * (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i) *
          ((isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).realCoefficient (fun U ↦ Φ U *
            (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenfunction j U) i *
          (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).realCoefficient (fun U ↦ Ψ U *
            (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenfunction j U) i) := by
  have hM := isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b
  have h1 : (diagonal Φ * NormedSpace.exp (s • periodicMatrix l a b) * diagonal Ψ *
      NormedSpace.exp (t • periodicMatrix l a b)).trace =
      ∑ U, ∑ U', ∑ j, ∑ i, Real.exp (t * hM.eigenvalues j) * (Real.exp (s * hM.eigenvalues i) *
        ((hM.eigenfunction i U * (Φ U * hM.eigenfunction j U)) *
          (hM.eigenfunction i U' * (Ψ U' * hM.eigenfunction j U')))) := by
    rw [trace]
    refine sum_congr rfl fun U _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine sum_congr rfl fun U' _ ↦ ?_
    rw [mul_diagonal, diagonal_mul, hM.exp_smul_apply, hM.exp_smul_apply, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_sum, sum_mul, sum_mul]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [h1]
  have h2 : ∀ U, ∑ U', ∑ j, ∑ i, Real.exp (t * hM.eigenvalues j) *
      (Real.exp (s * hM.eigenvalues i) * ((hM.eigenfunction i U * (Φ U * hM.eigenfunction j U)) *
        (hM.eigenfunction i U' * (Ψ U' * hM.eigenfunction j U')))) =
      ∑ j, ∑ i, ∑ U', Real.exp (t * hM.eigenvalues j) *
      (Real.exp (s * hM.eigenvalues i) * ((hM.eigenfunction i U * (Φ U * hM.eigenfunction j U)) *
        (hM.eigenfunction i U' * (Ψ U' * hM.eigenfunction j U')))) := fun U ↦ by
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ sum_comm
  rw [sum_congr rfl fun U _ ↦ h2 U, sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.IsHermitian.realCoefficient]
  rw [sum_mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun U _ ↦ ?_
  rw [mul_sum, mul_sum]

/-- **The limit of a long circle.** -/
theorem tendsto_thermalTwo {a b : ℝ} (hb : 0 < b) {i₀ : (Fin 2 → ZMod l) → ℤ₂}
    (hi₀ : ∀ i, (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i ≤
      (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b).eigenvalues i₀) (J : ℕ)
    (Φ Ψ : ((Fin 2 → ZMod l) → ℤ₂) → ℝ) :
    Tendsto (fun T : ℕ ↦ thermalTwo l a b T J Φ Ψ) atTop
      (𝓝 (groundTwo l a b i₀ J Φ Ψ)) := by
  classical
  have hM := isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a b
  have hlt := (twistedMatrix_top (l := l) (fun _ ↦ 1) a hb hi₀).1
  set Λ := hM.eigenvalues i₀ with hΛ
  -- weights on the levels
  have key : ∀ c : ((Fin 2 → ZMod l) → ℤ₂) → ℝ, Tendsto (fun t : ℕ ↦
      ∑ j, Real.exp (t * (hM.eigenvalues j - Λ)) * c j) atTop (𝓝 (c i₀)) := fun c ↦ by
    have h2 : c i₀ = ∑ i, (if i = i₀ then (1 : ℝ) else 0) * c i := by simp
    rw [h2]
    refine tendsto_finsetSum _ fun i _ ↦ Tendsto.mul_const _ ?_
    by_cases hi : i = i₀
    · subst hi
      simp [hΛ]
    · rw [ite_eq_right hi]
      have h3 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 (hlt i hi)))
      refine h3.congr fun t ↦ ?_
      simp only [Function.comp_apply]
      congr 1
      ring
  set C : ((Fin 2 → ZMod l) → ℤ₂) → ℝ := fun j ↦ ∑ i, Real.exp (J * (hM.eigenvalues i - Λ)) *
    (hM.realCoefficient (fun U ↦ Φ U * hM.eigenfunction j U) i *
      hM.realCoefficient (fun U ↦ Ψ U * hM.eigenfunction j U) i) with hC
  have h1 := (key C).comp (tendsto_sub_atTop_nat J)
  have h2 := key fun _ ↦ 1
  have h3 := h1.div h2 one_ne_zero
  rw [div_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop J] with T hT
  have hE : Real.exp (-(T * Λ)) ≠ 0 := (Real.exp_pos _).ne'
  rw [thermalTwo, exp_pow, exp_pow, exp_pow, trace_two_exp, hM.trace_exp_smul,
    ← mul_div_mul_left _ _ hE, Pi.div_apply, Function.comp_apply]
  congr 1
  · rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [hC]
    dsimp only
    rw [mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have h4 : Real.exp ((T - J : ℕ) * (hM.eigenvalues j - Λ)) *
        Real.exp (J * (hM.eigenvalues i - Λ)) = Real.exp (-(T * Λ)) *
          (Real.exp ((T - J : ℕ) * hM.eigenvalues j) * Real.exp (J * hM.eigenvalues i)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Nat.cast_sub hT]
      congr 1
      ring
    linear_combination (hM.realCoefficient (fun U ↦ Φ U * hM.eigenfunction j U) i *
      hM.realCoefficient (fun U ↦ Ψ U * hM.eigenfunction j U) i) * h4
  · rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_one, ← Real.exp_add]
    congr 1
    ring

end LGT.Ising

end
