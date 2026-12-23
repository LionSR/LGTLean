/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.Iteration
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The local Schrieffer–Wolff transformation with an exponentially small remainder

Let `N` be an element of a Banach algebra whose commutator equation is solved locally with the
constant `c` (`ManyBody.CommutatorSolution`), `H` a potential on an arbitrary finite set of sites,
`D = 𝒟(H)`, `V = H - D`, and `0 ≤ κ' < κ₀`. With the energy
```
λ₀ = 40 c e^{-κ'} (‖D‖_{κ₀} + ‖V‖_{κ₀}) / (κ₀ - κ')
```
the transformation of `LGTLean.Net.LocalSchriefferWolff.Iteration` satisfies, for every `n ≥ 1`
and every `λ ≥ n λ₀`,
```
Y (λ N + H) Y⁻¹ = λ N + D̂ + V̂,    [D̂, N] = 0,
‖V̂‖_{κ'} ≤ 2^{-n} ‖V‖_{κ₀},    ‖D̂ - D‖_{κ'} ≤ λ₀ / (2 λ) ‖V‖_{κ₀},
‖Y Φ Y⁻¹ - Φ‖_{κ'} ≤ λ₀ / λ ‖Φ‖_{κ₀}    for every potential Φ.
```
The largest admissible `n` is `⌊λ / λ₀⌋`, so that the remainder is at most
`2 e^{-(ln 2) λ / λ₀} ‖V‖_{κ₀}`: exponentially small in `λ`, with constants independent of the
number of sites, of the geometry and of the norms of the terms of `N`.

**Comparison with the source** (arXiv:1509.05386, `thm: mainstatic`, lines 777–813). There
`ν₀ = 54 π κ₀⁻² (‖D‖ + 2 ‖V‖)`, `n_* = ⌊(ν / ν₀) / (1 + ln (ν / ν₀))³⌋ - 2`, the factor is
`(2 / 3)^{n_*}`, the final decay rate is `κ₀ / (1 + log (n_* + 1))`, `ν ≥ 9 π ‖V‖ / κ₀` is a
further condition, and the constants of the other two bounds are not specified. For
`c = π / 2` and `κ' = κ₀ / 2`, `λ₀ = 40 π e^{-κ₀ / 2} κ₀⁻¹ (‖D‖ + ‖V‖)` is smaller than `ν₀`, since
`e^{-x} < 1 / (e x)`; there is no logarithm; and the decay rate does not tend to zero. The gain
has two reasons: the commutator bound without the factor `1 / κ'`
(`LGTLean.Net.LocalSchriefferWolff.Exponential`), and decay rates chosen for the given number of
steps, `κ_1 = (κ₀ + κ') / 2` followed by equal steps, in place of one sequence for all `n`. The
first step alone takes half of the rate, which makes `D̂ - D` and `Y - 1` of order `1 / λ`.

This file mentions no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.LocalSplitting.scale` — the energy `λ₀`.
* `ManyBody.LocalSplitting.IsStar` — `𝒟`, `𝒮` are compatible with an adjoint.

## Main results

* `ManyBody.LocalSplitting.schedule_decayRate` — the choice of the decay rates.
* `ManyBody.LocalSplitting.localNorm_offDiagPot_le_half_pow`,
  `ManyBody.LocalSplitting.localNorm_diagPot_sub_le_scale`,
  `ManyBody.LocalSplitting.localNorm_conjRotation_sub_le_scale` — the three bounds.
* `ManyBody.LocalSplitting.localNorm_offDiagPot_le_exp` — the remainder for the best `n`.
* `ManyBody.LocalSplitting.IsStar.rotation_mem_unitary` — `Y` is unitary.
* `ManyBody.CommutatorSolution.exists_unitary` — the theorem as one statement.
-/

open Finset NormedSpace

namespace ManyBody

open Potential

namespace LocalSplitting

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Type*}

/-! ### Supports -/

section Support

variable [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {𝔄 : LocalNet ℂ V A}
  {c : ℝ} (C : LocalSplitting 𝔄 c) {lam : ℝ} {H Φ : Finset V → A} {P R : Finset V → Prop}

/-- If the terms of `H` are supported on a family of regions closed under unions of regions that
meet, such as the connected regions of a graph, then so are those of `D_n` and `V_n`. -/
theorem supportedOn_pairPot (hH : SupportedOn P H)
    (hP : ∀ Z₁ Z₂, P Z₁ → P Z₂ → ¬Disjoint Z₁ Z₂ → P (Z₁ ∪ Z₂)) (n : ℕ) :
    SupportedOn P (C.diagPot lam H n) ∧ SupportedOn P (C.offDiagPot lam H n) := by
  induction n with
  | zero =>
    exact ⟨fun Z hZ ↦ by rw [diagPot_zero, hH Z hZ, map_zero],
      fun Z hZ ↦ by rw [offDiagPot_zero, hH Z hZ, map_zero, sub_zero]⟩
  | succ n ih =>
    have hQ : SupportedOn P (C.gen lam (C.offDiagPot lam H n)) := fun Z hZ ↦ by
      rw [gen, ih.2 Z hZ, map_zero, smul_zero]
    have hW : SupportedOn P (C.newTerms lam (C.diagPot lam H n) (C.offDiagPot lam H n)) :=
      fun Z hZ ↦ by
        rw [newTerms, Pi.add_apply, Pi.sub_apply, hQ.conjPot ih.1 hP Z hZ, ih.1 Z hZ,
          hQ.adSeries abs_gapCoeff_le ih.2 hP Z hZ, sub_zero, add_zero]
    exact ⟨fun Z hZ ↦ by rw [diagPot_succ, Pi.add_apply, ih.1 Z hZ, hW Z hZ, map_zero, add_zero],
      fun Z hZ ↦ by simp only [offDiagPot_succ, hW Z hZ, map_zero, sub_zero]⟩

/-- If the terms of `Φ` are supported on a family `R` of regions stable under unions with regions
that they meet, such as the regions containing a given one, then so are those of
`Y_n Φ Y_n⁻¹`. -/
theorem supportedOn_conjRotation (hΦ : SupportedOn R Φ)
    (hR : ∀ Z₁ Z₂, R Z₂ → ¬Disjoint Z₁ Z₂ → R (Z₁ ∪ Z₂)) (n : ℕ) :
    SupportedOn R (C.conjRotation lam H Φ n) := by
  induction n with
  | zero => exact hΦ
  | succ n ih =>
    exact SupportedOn.conjPot (P := fun _ ↦ True) (fun _ h ↦ absurd trivial h) ih
      fun Z₁ Z₂ _ ↦ hR Z₁ Z₂

end Support

/-! ### Adjoints -/

section Star

variable [CStarAlgebra A] {𝔄 : LocalNet ℂ V A} {c : ℝ} (C : LocalSplitting 𝔄 c)

/-- The maps `𝒟` and `𝒮` are compatible with the adjoint: `𝒟(X*) = 𝒟(X)*`, `𝒮(X*) = -𝒮(X)*`. -/
structure IsStar : Prop where
  /-- `𝒟` commutes with the adjoint. -/
  star_diag : ∀ X, star (C.diag X) = C.diag (star X)
  /-- `𝒮` anticommutes with the adjoint. -/
  star_prim : ∀ X, star (C.prim X) = -C.prim (star X)

variable {C} {lam : ℝ} {H Φ : Finset V → A} (hC : C.IsStar)
include hC

omit [Fintype V] [DecidableEq V] in
theorem IsStar.star_gen {Ψ : Finset V → A} (hΨ : star Ψ = Ψ) :
    star (C.gen lam Ψ) = -C.gen lam Ψ := by
  funext Z
  have h : star (Ψ Z) = Ψ Z := congrFun hΨ Z
  simp only [Pi.star_apply, Pi.neg_apply, gen, star_smul, star_trivial, hC.star_prim, h, smul_neg]

variable (hH : star H = H)
include hH

theorem IsStar.star_pairPot (n : ℕ) : star (C.diagPot lam H n) = C.diagPot lam H n ∧
    star (C.offDiagPot lam H n) = C.offDiagPot lam H n := by
  have hH' : ∀ Z, star (H Z) = H Z := congrFun hH
  induction n with
  | zero =>
    refine ⟨funext fun Z ↦ ?_, funext fun Z ↦ ?_⟩
    · rw [Pi.star_apply, diagPot_zero, hC.star_diag, hH']
    · rw [Pi.star_apply, offDiagPot_zero, star_sub, hC.star_diag, hH']
  | succ n ih =>
    have hQ := hC.star_gen (lam := lam) ih.2
    have hW : star (C.newTerms lam (C.diagPot lam H n) (C.offDiagPot lam H n)) =
        C.newTerms lam (C.diagPot lam H n) (C.offDiagPot lam H n) := by
      rw [newTerms, star_add, star_sub, ih.1, star_adSeries abs_gapCoeff_le hQ ih.2, conjPot,
        star_adSeries abs_inv_factorial_le hQ ih.1]
    have hW' : ∀ Z, star (C.newTerms lam (C.diagPot lam H n) (C.offDiagPot lam H n) Z) =
        C.newTerms lam (C.diagPot lam H n) (C.offDiagPot lam H n) Z := congrFun hW
    refine ⟨?_, funext fun Z ↦ ?_⟩
    · rw [diagPot_succ, star_add, ih.1]
      congr 1
      funext Z
      rw [Pi.star_apply, hC.star_diag, hW']
    · rw [Pi.star_apply, offDiagPot_succ, star_sub, hC.star_diag, hW']

/-- The terms of `D_n` are self-adjoint. -/
theorem IsStar.star_diagPot (n : ℕ) : star (C.diagPot lam H n) = C.diagPot lam H n :=
  (hC.star_pairPot hH n).1

/-- The terms of `V_n` are self-adjoint. -/
theorem IsStar.star_offDiagPot (n : ℕ) : star (C.offDiagPot lam H n) = C.offDiagPot lam H n :=
  (hC.star_pairPot hH n).2

theorem IsStar.star_total_genPot (n : ℕ) :
    star (total (C.genPot lam H n)) = -total (C.genPot lam H n) := by
  have h := hC.star_gen (lam := lam) (hC.star_offDiagPot (lam := lam) hH n)
  rw [total, star_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun Z _ ↦ congrFun h Z

/-- `Y_n⁻¹ = Y_n*`. -/
theorem IsStar.star_rotation (n : ℕ) : star (C.rotation lam H n) = C.rotationInv lam H n := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  induction n with
  | zero => simp [rotation, rotationInv]
  | succ n ih => rw [rotation, rotationInv, star_mul, ih, star_exp, hC.star_total_genPot hH]

/-- **The transformation is unitary.** -/
theorem IsStar.rotation_mem_unitary (n : ℕ) : C.rotation lam H n ∈ unitary A := by
  rw [Unitary.mem_iff, hC.star_rotation hH]
  exact ⟨C.rotationInv_mul_rotation n, C.rotation_mul_rotationInv n⟩

end Star

/-! ### The choice of the decay rates -/

section Scale

variable [NormedRing A] [NormedAlgebra ℂ A] {𝔄 : LocalNet ℂ V A} {c : ℝ}
  (C : LocalSplitting 𝔄 c) {lam : ℝ} {H : Finset V → A} {κ₀ κ' : ℝ} {n : ℕ}

/-- The decay rates `κ₀`, `κ_1 = (κ₀ + κ') / 2`, and then equal steps of `(κ₀ - κ') / (2 n)`. -/
noncomputable def decayRate (κ₀ κ' : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => κ₀
  | j + 1 => κ' + (κ₀ - κ') / 2 * (1 - j / n)

/-- **The energy scale** `λ₀ = 40 c e^{-κ'} (‖D‖_{κ₀} + ‖V‖_{κ₀}) / (κ₀ - κ')`, with `D = 𝒟(H)` and
`V = H - D`. Compare `ν₀` of arXiv:1509.05386, line 791. -/
noncomputable def scale (H : Finset V → A) (κ₀ κ' : ℝ) : ℝ :=
  40 * c * Real.exp (-κ') *
    (localNorm κ₀ (fun Z ↦ C.diag (H Z)) + localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z))) / (κ₀ - κ')

theorem scale_nonneg (h : κ' < κ₀) : 0 ≤ C.scale H κ₀ κ' := by
  have h1 : 0 < κ₀ - κ' := sub_pos.mpr h
  have h2 := localNorm_nonneg κ₀ (fun Z ↦ C.diag (H Z))
  have h3 := localNorm_nonneg κ₀ (fun Z ↦ H Z - C.diag (H Z))
  have h4 := C.nonneg
  unfold scale
  positivity

/-- **The schedule for `n` steps with the factor `ρ`**: the conditions hold for the decay rates
`decayRate κ₀ κ' n` if `8 (2 + ρ) c e^{-κ'} E n ≤ ρ λ (κ₀ - κ')`. -/
theorem schedule_decayRate {ρ E : ℝ} (hl : 0 < lam) (hκ' : 0 ≤ κ') (h : κ' < κ₀) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 2 / 3) (hn : 0 < n)
    (hE : localNorm κ₀ (fun Z ↦ C.diag (H Z)) + localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z)) ≤ E)
    (hlam : 8 * (2 + ρ) * c * Real.exp (-κ') * E * n ≤ ρ * (lam * (κ₀ - κ'))) :
    C.Schedule H lam (decayRate κ₀ κ' n) ρ E n := by
  have hδ : 0 < κ₀ - κ' := sub_pos.mpr h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hE0 : 0 ≤ E := (add_nonneg (localNorm_nonneg _ _) (localNorm_nonneg _ _)).trans hE
  have hc := C.nonneg
  have hge : ∀ j < n, κ' ≤ decayRate κ₀ κ' n (j + 1) := fun j hj ↦ by
    have h1 : (j : ℝ) / n ≤ 1 := by
      rw [div_le_one hn0]
      exact_mod_cast hj.le
    have h2 : 0 ≤ (κ₀ - κ') / 2 * (1 - j / n) := mul_nonneg (by positivity) (by linarith)
    rw [decayRate]
    linarith
  have hgap : ∀ j < n, (κ₀ - κ') / (2 * n) ≤ decayRate κ₀ κ' n j - decayRate κ₀ κ' n (j + 1) := by
    intro j _
    cases j with
    | zero =>
      have h1 : (κ₀ - κ') / (2 * n) ≤ (κ₀ - κ') / 2 := by
        gcongr
        linarith
      simp only [decayRate, Nat.cast_zero, zero_div, sub_zero, mul_one]
      linarith
    | succ j =>
      simp only [decayRate]
      refine le_of_eq ?_
      push_cast
      field_simp
      ring
  have hstep : 0 < (κ₀ - κ') / (2 * n) := by positivity
  refine ⟨hl, fun j hj ↦ hκ'.trans (hge j hj), fun j hj ↦ ?_, hρ, hρ', hE, fun j hj ↦ ?_⟩
  · linarith [hgap j hj]
  · calc (2 + ρ) * stepRate c lam (decayRate κ₀ κ' n j) (decayRate κ₀ κ' n (j + 1)) * E
        ≤ (2 + ρ) * (4 * c * Real.exp (-κ') / (lam * ((κ₀ - κ') / (2 * n)))) * E := by
          rw [stepRate]
          gcongr
          · exact hge j hj
          · exact hgap j hj
      _ = 8 * (2 + ρ) * c * Real.exp (-κ') * E * n / (lam * (κ₀ - κ')) := by
          field_simp
          ring
      _ ≤ ρ := by
          rw [div_le_iff₀ (by positivity)]
          exact hlam

theorem rate_le_decayRate (h : κ' < κ₀) (hn : 0 < n) : κ' ≤ decayRate κ₀ κ' n n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h1 : ((m : ℕ) : ℝ) / (m + 1 : ℕ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast m.le_succ
  have h2 : 0 < κ₀ - κ' := sub_pos.mpr h
  have h3 : 0 ≤ (κ₀ - κ') / 2 * (1 - m / (m + 1 : ℕ)) := mul_nonneg (by positivity) (by linarith)
  change κ' ≤ κ' + _
  linarith

/-- The first rotation of the schedule: `e_0 / (1 - ρ) (‖D‖ + ‖V‖) ≤ λ₀ / (2 λ) ‖V‖`. -/
theorem rotationSize_zero_le (hl : 0 < lam) (h : κ' < κ₀) (n : ℕ) :
    C.rotationSize lam H (decayRate κ₀ κ' n) (1 / 2) 0 / (1 - 1 / 2) *
        (localNorm κ₀ (fun Z ↦ C.diag (H Z)) + localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z))) ≤
      C.scale H κ₀ κ' / (2 * lam) * localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z)) := by
  have hδ : 0 < κ₀ - κ' := sub_pos.mpr h
  have hv := localNorm_nonneg κ₀ (fun Z ↦ H Z - C.diag (H Z))
  have hd := localNorm_nonneg κ₀ (fun Z ↦ C.diag (H Z))
  have hc := C.nonneg
  set v := localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z)) with hvdef
  set d := localNorm κ₀ (fun Z ↦ C.diag (H Z)) with hddef
  have hr1 : decayRate κ₀ κ' n 1 = κ' + (κ₀ - κ') / 2 := by simp [decayRate]
  have hr : κ' ≤ decayRate κ₀ κ' n 1 := by rw [hr1]; linarith
  have hrot : C.rotationSize lam H (decayRate κ₀ κ' n) (1 / 2) 0 ≤
      10 * c * Real.exp (-κ') / (lam * (κ₀ - κ')) * v := by
    have h1 : stepRate c lam κ₀ (decayRate κ₀ κ' n 1) ≤
        8 * c * Real.exp (-κ') / (lam * (κ₀ - κ')) := by
      calc _ ≤ 4 * c * Real.exp (-κ') / (lam * (κ₀ - decayRate κ₀ κ' n 1)) := by
            have : 0 < κ₀ - decayRate κ₀ κ' n 1 := by rw [hr1]; linarith
            rw [stepRate]
            gcongr
        _ = _ := by
            rw [hr1, show κ₀ - (κ' + (κ₀ - κ') / 2) = (κ₀ - κ') / 2 by ring]
            field_simp
            ring
    calc _ = (2 + 1 / 2) / 2 * stepRate c lam κ₀ (decayRate κ₀ κ' n 1) * v := rfl
      _ ≤ (2 + 1 / 2) / 2 * (8 * c * Real.exp (-κ') / (lam * (κ₀ - κ'))) * v := by gcongr
      _ = _ := by ring
  calc _ ≤ 10 * c * Real.exp (-κ') / (lam * (κ₀ - κ')) * v / (1 - 1 / 2) * (d + v) := by
        gcongr
    _ = _ := by
        rw [scale]
        field_simp
        ring

variable (hl : 0 < lam) (hκ' : 0 ≤ κ') (h : κ' < κ₀) (hn : 0 < n)
  (hlam : n * C.scale H κ₀ κ' ≤ lam)
include hl hκ' h hn hlam

/-- The schedule with `ρ = 1 / 2` for `λ ≥ n λ₀`. -/
theorem schedule_half : C.Schedule H lam (decayRate κ₀ κ' n) (1 / 2)
    (localNorm κ₀ (fun Z ↦ C.diag (H Z)) + localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z))) n := by
  refine C.schedule_decayRate hl hκ' h (by norm_num) (by norm_num) hn le_rfl ?_
  have hδ : 0 < κ₀ - κ' := sub_pos.mpr h
  rw [scale, ← mul_div_assoc, div_le_iff₀ hδ] at hlam
  linarith

variable [CompleteSpace A]

/-- **The remainder after `n` steps**: `‖V_n‖_{κ'} ≤ 2^{-n} ‖V‖_{κ₀}` for `λ ≥ n λ₀`. Compare
arXiv:1509.05386, `eq: diff d hatd static`, line 808. -/
theorem localNorm_offDiagPot_le_half_pow :
    localNorm κ' (C.offDiagPot lam H n) ≤
      (1 / 2) ^ n * localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z)) :=
  (localNorm_mono (rate_le_decayRate h hn) _).trans
    ((C.schedule_half hl hκ' h hn hlam).localNorm_offDiagPot_le le_rfl)

/-- **The effective Hamiltonian after `n` steps**: `‖D_n - D‖_{κ'} ≤ λ₀ / (2 λ) ‖V‖_{κ₀}` for
`λ ≥ n λ₀`. Compare arXiv:1509.05386, `eq: diff d hatd static`, line 808. -/
theorem localNorm_diagPot_sub_le_scale :
    localNorm κ' (C.diagPot lam H n - fun Z ↦ C.diag (H Z)) ≤
      C.scale H κ₀ κ' / (2 * lam) * localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z)) :=
  ((localNorm_mono (rate_le_decayRate h hn) _).trans
    ((C.schedule_half hl hκ' h hn hlam).localNorm_diagPot_sub_le hn)).trans
      (C.rotationSize_zero_le hl h n)

/-- **The transformation is close to the identity**: `‖Y Φ Y⁻¹ - Φ‖_{κ'} ≤ λ₀ / λ ‖Φ‖_{κ₀}` for
every potential `Φ` and `λ ≥ n λ₀`. Compare arXiv:1509.05386, item 3 of `thm: mainstatic`,
line 811. -/
theorem localNorm_conjRotation_sub_le_scale (Φ : Finset V → A) :
    localNorm κ' (C.conjRotation lam H Φ n - Φ) ≤ C.scale H κ₀ κ' / lam * localNorm κ₀ Φ := by
  have hS := C.schedule_half hl hκ' h hn hlam
  have h0 := C.rotationSize_zero_le (H := H) hl h n
  have hv := localNorm_nonneg κ₀ (fun Z ↦ H Z - C.diag (H Z))
  have hd := localNorm_nonneg κ₀ (fun Z ↦ C.diag (H Z))
  have hs := C.scale_nonneg (H := H) h
  have he := hS.rotationSize_nonneg hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (localNorm_mono (rate_le_decayRate h hn) _).trans
    ((hS.localNorm_conjRotation_sub_le hn Φ).trans
      (mul_le_mul_of_nonneg_right ?_ (localNorm_nonneg _ _)))
  set v := localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z)) with hvdef
  set d := localNorm κ₀ (fun Z ↦ C.diag (H Z)) with hddef
  set e := C.rotationSize lam H (decayRate κ₀ κ' n) (1 / 2) 0 / (1 - 1 / 2) with hedef
  set x := C.scale H κ₀ κ' / lam with hx
  have he0 : 0 ≤ e := div_nonneg he (by norm_num)
  have hx0 : 0 ≤ x := div_nonneg hs hl.le
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one hl]
    nlinarith
  have h1 : e ≤ x / 2 := by
    have h2 : C.scale H κ₀ κ' / (2 * lam) = x / 2 := by rw [hx]; field_simp
    rw [h2] at h0
    rcases (add_nonneg hd hv).eq_or_lt with hE | hE
    · have hv0 : v = 0 := by linarith
      have h3 : C.rotationSize lam H (decayRate κ₀ κ' n) (1 / 2) 0 = 0 := by
        change _ * v = 0
        rw [hv0, mul_zero]
      rw [hedef, h3, zero_div]
      positivity
    · have h3 : e * (d + v) ≤ x / 2 * (d + v) := h0.trans (by gcongr; linarith)
      exact le_of_mul_le_mul_right h3 hE
  have h2 : Real.exp e ≤ 1 + 2 * e := by
    have h3 := Real.add_one_le_exp (-e)
    have h4 : Real.exp e * Real.exp (-e) = 1 := by rw [← Real.exp_add]; simp
    have h5 := Real.exp_pos e
    nlinarith
  linarith

end Scale

/-- `2^{-⌊x⌋} ≤ 2 e^{-x ln 2}`. -/
theorem half_pow_floor_le (x : ℝ) :
    ((1 : ℝ) / 2) ^ ⌊x⌋₊ ≤ 2 * Real.exp (-(Real.log 2 * x)) := by
  have h3 := Nat.lt_floor_add_one x
  have h4 : ((1 : ℝ) / 2) ^ ⌊x⌋₊ = Real.exp (-(Real.log 2 * ⌊x⌋₊)) := by
    rw [Real.exp_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log two_pos, one_div, inv_pow]
  have h5 : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
  rw [h4]
  conv_rhs => rw [h5, ← Real.exp_add]
  rw [Real.exp_log two_pos]
  gcongr
  have h6 : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith

/-- **The remainder for the best number of steps** `n = ⌊λ / λ₀⌋`: for `λ ≥ λ₀ > 0`,
`‖V̂‖_{κ'} ≤ 2 e^{-(ln 2) λ / λ₀} ‖V‖_{κ₀}`, exponentially small in `λ`. In arXiv:1509.05386,
line 789, the exponent carries in addition the factor `(1 + ln (ν / ν₀))⁻³`. -/
theorem localNorm_offDiagPot_le_exp [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {𝔄 : LocalNet ℂ V A} {c : ℝ} (C : LocalSplitting 𝔄 c) {lam : ℝ}
    {H : Finset V → A} {κ₀ κ' : ℝ} (hκ' : 0 ≤ κ') (h : κ' < κ₀) (h0 : 0 < C.scale H κ₀ κ')
    (hlam : C.scale H κ₀ κ' ≤ lam) :
    localNorm κ' (C.offDiagPot lam H ⌊lam / C.scale H κ₀ κ'⌋₊) ≤
      2 * Real.exp (-(Real.log 2 * (lam / C.scale H κ₀ κ'))) *
        localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z)) := by
  have hl : 0 < lam := h0.trans_le hlam
  have h1 : 1 ≤ lam / C.scale H κ₀ κ' := (one_le_div h0).mpr hlam
  have hn : 0 < ⌊lam / C.scale H κ₀ κ'⌋₊ := Nat.floor_pos.mpr h1
  have h2 := Nat.floor_le (zero_le_one.trans h1)
  exact (C.localNorm_offDiagPot_le_half_pow hl hκ' h hn ((le_div_iff₀ h0).mp h2)).trans
    (mul_le_mul_of_nonneg_right (half_pow_floor_le _) (localNorm_nonneg _ _))

end LocalSplitting

namespace CommutatorSolution

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Type*}

/-- **The local Schrieffer–Wolff transformation at order `n`** as one statement. Let the
commutator equation of `N` be solved locally with the constant `c`, compatibly with the adjoint,
in a C*-algebra with a net of closed local algebras over an arbitrary finite set of sites; let `H`
be a local self-adjoint potential, `D = 𝒟(H)`, `V = H - D`, `0 ≤ κ' < κ₀`, `n ≥ 1` and
`λ ≥ n λ₀`. Then there are a unitary `Y` and local self-adjoint potentials `D̂`, `V̂` with
`Y (λ N + H) Y* = λ N + D̂ + V̂`, `[D̂, N] = 0`, `‖V̂‖_{κ'} ≤ 2^{-n} ‖V‖_{κ₀}`,
`‖D̂ - D‖_{κ'} ≤ λ₀ / (2 λ) ‖V‖_{κ₀}`, and every local potential `Φ` has a potential `Ψ` of
`Y Φ Y*` with `‖Ψ - Φ‖_{κ'} ≤ λ₀ / λ ‖Φ‖_{κ₀}`. Source, with other constants:
arXiv:1509.05386, `thm: mainstatic`, lines 795–813. -/
theorem exists_unitary [CStarAlgebra A] {𝔄 : LocalNet ℂ V A} {N : A} {c : ℝ}
    {C : CommutatorSolution 𝔄 N c} (hC : C.IsStar) (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A))
    {H : Finset V → A} (hH : IsLocal 𝔄 H) (hHs : star H = H) {κ₀ κ' lam : ℝ} {n : ℕ}
    (hl : 0 < lam) (hκ' : 0 ≤ κ') (h : κ' < κ₀) (hn : 0 < n)
    (hlam : n * C.scale H κ₀ κ' ≤ lam) :
    ∃ Y ∈ unitary A, ∃ D' V' : Finset V → A, IsLocal 𝔄 D' ∧ IsLocal 𝔄 V' ∧ star D' = D' ∧
      star V' = V' ∧ Y * (lam • N + total H) * star Y = lam • N + total D' + total V' ∧
      (∀ Z, Commute N (D' Z)) ∧
      localNorm κ' V' ≤ (1 / 2) ^ n * localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z)) ∧
      localNorm κ' (D' - fun Z ↦ C.diag (H Z)) ≤
        C.scale H κ₀ κ' / (2 * lam) * localNorm κ₀ (fun Z ↦ H Z - C.diag (H Z)) ∧
      ∀ Φ, IsLocal 𝔄 Φ → ∃ Ψ, IsLocal 𝔄 Ψ ∧ total Ψ = Y * total Φ * star Y ∧
        localNorm κ' (Ψ - Φ) ≤ C.scale H κ₀ κ' / lam * localNorm κ₀ Φ :=
  ⟨C.rotation lam H n, hC.rotation_mem_unitary hHs n, C.diagPot lam H n, C.offDiagPot lam H n,
    C.isLocal_diagPot hcl hH n, C.isLocal_offDiagPot hcl hH n, hC.star_diagPot hHs n,
    hC.star_offDiagPot hHs n, by rw [hC.star_rotation hHs, C.rotation_conj hcl hH hl.ne'],
    C.commute_diagPot n, C.localNorm_offDiagPot_le_half_pow hl hκ' h hn hlam,
    C.localNorm_diagPot_sub_le_scale hl hκ' h hn hlam, fun Φ hΦ ↦
      ⟨C.conjRotation lam H Φ n, C.isLocal_conjRotation hcl hH hΦ n, by
        rw [hC.star_rotation hHs, C.total_conjRotation hcl hH hΦ],
        C.localNorm_conjRotation_sub_le_scale hl hκ' h hn hlam Φ⟩⟩

end CommutatorSolution

end ManyBody
