/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Staircase.Defs

/-!
# The final plateau of the staircase is full violation, by translation symmetry

Halimeh and Hauke, arXiv:2004.07254v2, find numerically for the `ℤ₂` gauge theory with the
gauge-breaking error `λ H₁` that at late times the gauge violation `(1/L) Σ_j ⟨G_j⟩` of a
gauge-invariant initial state reaches the value `1`, at which both eigenvalues of the generators are
equally likely locally, and derive this from a Magnus expansion. This file proves such a statement
from the symmetry under translations, under a condition on the degeneracies of the Hamiltonian,
for every even number `L` of sites and all values of `J_a`, `J_f`, `c₁, …, c₄` and `λ`.

* **The violations of a state and of its translate by one site add up to `2`**, at all times
  (`LGT.Z2Staircase.violation_add_violation_translation`).
* **The time average of the violation is `1`**, up to `C / T` for the mean over `[0, T]`, for every
  initial state with `n` bosons, if no energy has eigenvectors with `n` bosons and the momenta `k`
  and `k + π`
  (`LGT.Z2Staircase.exists_abs_meanViolation_sub_one_le`).
* The Hamiltonian is real, so that the momenta `k` and `-k` are degenerate. If these are the only
  degeneracies, the condition holds for `L ≡ 2 (mod 4)`
  (`LGT.Z2Staircase.exists_abs_meanViolation_sub_one_le_of_mod_four`). For `L ≡ 0 (mod 4)` it fails
  at `k = π / 2`; numerically, on four sites some gauge-invariant states then have an average
  below `1`.

The theorem concerns the value of the final plateau, not the time at which it is reached.

## Main definitions

* `LGT.Z2Staircase.violation`, `LGT.Z2Staircase.meanViolation`.

## Main results

* `LGT.Z2Staircase.violation_add_violation_translation`.
* `LGT.Z2Staircase.exists_abs_meanViolation_sub_one_le`,
  `LGT.Z2Staircase.exists_abs_meanViolation_sub_one_le_of_mod_four`.
-/

open Finset ManyBody Matrix NormedSpace LGT.PeriodicAverage WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace Z2Staircase

open QuantumLinkRing

variable {L : ℕ} [NeZero L]

/-- The faulty gauge theory `H₀ + λ H₁`. -/
def faulty (L : ℕ) [NeZero L] (Ja Jf c₁ c₂ c₃ c₄ lam : ℝ) : Matrix (Config L) (Config L) ℂ :=
  hamiltonian L Ja Jf + (lam : ℂ) • errorTerm L c₁ c₂ c₃ c₄

/-- **The gauge violation at the time `t`**, `(1/L) Σ_j ⟨ψ| e^{iHt} G_j e^{-iHt} |ψ⟩`. For an
initial state with `G_j ψ = 0` for all `j` the violation of the source is its mean over the time.
Source: arXiv:2004.07254v2, `eq:error`. -/
def violation (H : Matrix (Config L) (Config L) ℂ) (ψ : Config L → ℂ) (t : ℝ) : ℝ :=
  (1 / L) * ∑ j : Fin L, (star ψ ⬝ᵥ flow H t (gaussOp j) *ᵥ ψ).re

/-- The mean of the violation over `[0, T]`. -/
def meanViolation (H : Matrix (Config L) (Config L) ℂ) (ψ : Config L → ℂ) (T : ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, violation H ψ t

/-- `Σ_j (G_j - 1)`, which is odd under the translation. -/
def oddCharge (L : ℕ) [NeZero L] : Matrix (Config L) (Config L) ℂ := ∑ j : Fin L, (gaussOp j - 1)

theorem translation_mul_oddCharge (hL : Even L) :
    translation L * oddCharge L = -(oddCharge L * translation L) := by
  rw [oddCharge, mul_sum, sum_mul, ← sum_neg_distrib,
    ← Equiv.sum_comp (Equiv.addRight 1) fun j : Fin L ↦ -((gaussOp j - 1) * translation L)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_sub, translation_mul_gaussOp hL, mul_one, Equiv.coe_addRight, sub_mul, sub_mul, one_mul,
    two_mul]
  abel

theorem gaussOp_eq_diagonal (j : Fin L) : gaussOp j = diagonal fun b ↦
    1 - (-1) ^ (j : ℕ) * ((if b.1 (j - 1) then 1 else -1) * (if b.2 j then -1 else 1) *
      if b.1 j then 1 else -1 : ℂ) := by
  rw [gaussOp, tauX, tauX, sitePar, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_smul,
    ← diagonal_one, diagonal_sub]
  rfl

theorem isHermitian_gaussOp (j : Fin L) : (gaussOp j).IsHermitian := by
  rw [Matrix.IsHermitian, gaussOp_eq_diagonal, diagonal_conjTranspose]
  congr 1
  funext b
  simp only [Pi.star_apply, star_sub, star_one, star_mul', star_pow, star_neg]
  split_ifs <;> simp

theorem isHermitian_oddCharge : (oddCharge L).IsHermitian := by
  rw [Matrix.IsHermitian, oddCharge, conjTranspose_sum]
  exact sum_congr rfl fun j _ ↦ by
    rw [conjTranspose_sub, (isHermitian_gaussOp j).eq, conjTranspose_one]

omit [NeZero L] in
theorem conjTranspose_tauZ (j : Fin L) : (tauZ j)ᴴ = tauZ j := by
  rw [tauZ, conjTranspose_add, conjTranspose_linkMove, conjTranspose_linkMove, add_comm]
  rfl

theorem isHermitian_faulty (Ja Jf c₁ c₂ c₃ c₄ lam : ℝ) :
    (faulty L Ja Jf c₁ c₂ c₃ c₄ lam).IsHermitian := by
  have hX : ∀ j : Fin L, (tauX j)ᴴ = tauX j := fun j ↦ by
    rw [tauX, diagonal_conjTranspose]
    congr 1
    funext b
    rw [Pi.star_apply]
    split_ifs <;> simp
  have hn : ∀ j : Fin L, (number j)ᴴ = number j := fun j ↦ by
    rw [number, diagonal_conjTranspose]
    congr 1
    funext b
    rw [Pi.star_apply]
    split_ifs <;> simp
  have hc : ∀ j k : Fin L, Commute (number j) (tauZ k) := fun j k ↦ by
    have h : ∀ v, Commute (number j) (linkMove k v) := fun v ↦ by
      rw [commute_iff_eq]
      ext a b
      rw [number, diagonal_mul, mul_diagonal, linkMove, moveMatrix, of_apply]
      by_cases h1 : setLink k v b = some a
      · have h2 : a.2 = b.2 := by
          rw [setLink] at h1
          split_ifs at h1
          rw [← Option.some.inj h1]
        rw [h2, mul_comm]
      · rw [ite_eq_right h1, mul_zero, zero_mul]
    exact (h true).add_right (h false)
  have hsa : ∀ (x : ℝ) {A : Matrix (Config L) (Config L) ℂ}, Aᴴ = A →
      ((x : ℂ) • A)ᴴ = (x : ℂ) • A := fun x A hA ↦ by
    rw [conjTranspose_smul, hA, Complex.star_def, Complex.conj_ofReal]
  have h1 : (hamiltonian L Ja Jf)ᴴ = hamiltonian L Ja Jf := by
    rw [hamiltonian, conjTranspose_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [conjTranspose_sub, hsa Jf (hX j), hsa Ja]
    rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  have h2 : (errorTerm L c₁ c₂ c₃ c₄)ᴴ = errorTerm L c₁ c₂ c₃ c₄ := by
    rw [errorTerm, conjTranspose_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [conjTranspose_add, conjTranspose_add, conjTranspose_conjTranspose, conjTranspose_mul,
      conjTranspose_sub, hsa c₃ (conjTranspose_tauZ j), hsa c₄ (conjTranspose_tauZ (j - 1)), hn,
      add_comm (errorHop c₁ c₂ j)ᴴ]
    congr 1
    exact (((hc j j).smul_right _).sub_right ((hc j (j - 1)).smul_right _)).eq.symm
  rw [Matrix.IsHermitian, faulty, conjTranspose_add, h1, hsa lam h2]

/-! ### The violation of a state and of its translate -/

section Violation

variable {H : Matrix (Config L) (Config L) ℂ} {ψ : Config L → ℂ}

omit [NeZero L] in
theorem star_dotProduct_self (hψ : ‖toLp 2 ψ‖ = 1) : star ψ ⬝ᵥ ψ = 1 := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp, inner_self_eq_norm_sq_to_K, hψ]
  simp

/-- The violation is `1` plus the expectation of the odd charge. -/
theorem violation_eq (hψ : ‖toLp 2 ψ‖ = 1) (t : ℝ) :
    violation H ψ t = 1 + (1 / L) * (star ψ ⬝ᵥ flow H t (oddCharge L) *ᵥ ψ).re := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have h1 : ∑ j : Fin L, gaussOp j = oddCharge L + (L : ℂ) • 1 := by
    rw [oddCharge, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul, sub_add_cancel]
  have h2 : ∑ j : Fin L, star ψ ⬝ᵥ flow H t (gaussOp j) *ᵥ ψ =
      star ψ ⬝ᵥ flow H t (oddCharge L) *ᵥ ψ + L := by
    have h3 : ∑ j : Fin L, flow H t (gaussOp j) = flow H t (∑ j : Fin L, gaussOp j) := by
      simp only [flow, mul_sum, sum_mul]
    rw [← dotProduct_sum, ← sum_mulVec, h3, h1, flow_add, flow_smul,
      flow_of_commute H 1 t (Commute.one_left H), add_mulVec, dotProduct_add, smul_mulVec,
      one_mulVec, dotProduct_smul, star_dotProduct_self hψ, smul_eq_mul, mul_one]
  rw [violation, ← Complex.re_sum, h2, Complex.add_re, Complex.natCast_re]
  field_simp
  ring

/-- **The gauge violations of a state and of its translate by one site add up to `2`**, at all
times, for the evolution under any Hamiltonian that commutes with the translation. -/
theorem violation_add_violation_translation (hL : Even L) (hH : Commute (translation L) H)
    (hψ : ‖toLp 2 ψ‖ = 1) (t : ℝ) :
    violation H ψ t + violation H (translation L *ᵥ ψ) t = 2 := by
  have hU := translation_mem_unitary (L := L)
  have h1 : ‖toLp 2 (translation L *ᵥ ψ)‖ = 1 := by
    rw [norm_toLp_mulVec_of_mem_unitary hU, hψ]
  have h2 : (translation L)ᴴ * flow H t (oddCharge L) * translation L =
      -flow H t (oddCharge L) := by
    have h3 : flow H t (oddCharge L * translation L) = flow H t (oddCharge L) * translation L :=
      flow_mul_right H _ t hH
    have h4 : flow H t (translation L * oddCharge L) = translation L * flow H t (oddCharge L) :=
      flow_mul_left H _ t hH
    have h5 : flow H t (-(oddCharge L * translation L)) =
        -flow H t (oddCharge L * translation L) := by simp only [flow, mul_neg, neg_mul]
    rw [translation_mul_oddCharge hL, h5, h3] at h4
    rw [mul_assoc, ← neg_neg (flow H t (oddCharge L) * translation L), h4, mul_neg, ← mul_assoc,
      ← star_eq_conjTranspose, (Unitary.mem_iff.mp hU).1, one_mul]
  have h3 : star (translation L *ᵥ ψ) ⬝ᵥ flow H t (oddCharge L) *ᵥ (translation L *ᵥ ψ) =
      -(star ψ ⬝ᵥ flow H t (oddCharge L) *ᵥ ψ) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h2, neg_mulVec,
      dotProduct_neg]
  rw [violation_eq hψ, violation_eq h1, h3, Complex.neg_re]
  ring

end Violation

/-! ### The final plateau -/

section Plateau

variable {Ja Jf c₁ c₂ c₃ c₄ lam : ℝ}

/-- For `n` bosons, the momenta `k` and `k + π` have no common energy: no eigenvalue of the
Hamiltonian has two eigenvectors with `n` bosons on which the translation acts by `z` and by
`-z`. -/
def SeparatesMomenta (n : ℕ) (H : Matrix (Config L) (Config L) ℂ) : Prop :=
  ∀ (v w : Config L → ℂ) (e z : ℂ), numberProj L n *ᵥ v = v → numberProj L n *ᵥ w = w →
    H *ᵥ v = e • v → translation L *ᵥ v = z • v → H *ᵥ w = e • w →
      translation L *ᵥ w = (-z) • w → v = 0 ∨ w = 0

omit [NeZero L] in
theorem conjTranspose_numberProj (n : ℕ) : (numberProj L n)ᴴ = numberProj L n := by
  rw [numberProj, diagonal_conjTranspose]
  congr 1
  funext b
  rw [Pi.star_apply]
  split_ifs <;> simp

theorem commute_numberProj_oddCharge (n : ℕ) : Commute (numberProj L n) (oddCharge L) := by
  refine Commute.sum_right _ _ _ fun j _ ↦ Commute.sub_right ?_ (Commute.one_right _)
  rw [gaussOp_eq_diagonal, numberProj, commute_iff_eq, diagonal_mul_diagonal,
    diagonal_mul_diagonal]
  simp only [mul_comm]

/-- **The final plateau is full violation.** Let `L` be even, and let no energy of `H₀ + λ H₁` have
eigenvectors with `n` bosons and the momenta `k` and `k + π`. Then there is a constant `C` such that
for every normalized initial state with `n` bosons and every `T > 0` the mean of the gauge violation
over `[0, T]` differs from `1` by at most `C / T`. -/
theorem exists_abs_meanViolation_sub_one_le {n : ℕ} (hL : Even L)
    (hsep : SeparatesMomenta n (faulty L Ja Jf c₁ c₂ c₃ c₄ lam)) :
    ∃ C, 0 ≤ C ∧ ∀ ψ : Config L → ℂ, numberProj L n *ᵥ ψ = ψ → ‖toLp 2 ψ‖ = 1 → ∀ T : ℝ, 0 < T →
      |meanViolation (faulty L Ja Jf c₁ c₂ c₃ c₄ lam) ψ T - 1| ≤ C / T := by
  set H := faulty L Ja Jf c₁ c₂ c₃ c₄ lam
  have hHh : H.IsHermitian := isHermitian_faulty Ja Jf c₁ c₂ c₃ c₄ lam
  set P := numberProj L n
  have hPH : Commute P H := commute_numberProj_total n Ja Jf c₁ c₂ c₃ c₄ lam
  have hPO : Commute P (oddCharge L) := commute_numberProj_oddCharge n
  have hUP : Commute (translation L) P := commute_translation_numberProj n
  have hP : Pᴴ = P := conjTranspose_numberProj n
  have hPP : P * P = P := by
    simp only [P, numberProj, diagonal_mul_diagonal]
    congr 1
    funext b
    split_ifs <;> simp
  have hfix : ∀ v : Config L → ℂ, P *ᵥ (P *ᵥ v) = P *ᵥ v := fun v ↦ by rw [mulVec_mulVec, hPP]
  have heig : ∀ {A : Matrix (Config L) (Config L) ℂ} {v : Config L → ℂ} {c : ℂ}, Commute P A →
      A *ᵥ v = c • v → A *ᵥ (P *ᵥ v) = c • P *ᵥ v := fun {A v c} hA hv ↦ by
    rw [mulVec_mulVec, ← hA.eq, ← mulVec_mulVec, hv, mulVec_smul]
  have hstar : ∀ (u x : Config L → ℂ), star u ⬝ᵥ P *ᵥ x = star (P *ᵥ u) ⬝ᵥ x := fun u x ↦ by
    rw [star_mulVec, hP, ← dotProduct_mulVec]
  -- the odd charge restricted to `n` bosons
  obtain ⟨C, hC, h⟩ := exists_norm_mean_flow_le (M := P * oddCharge L) hHh translation_mem_unitary
    (commute_translation_total Ja Jf c₁ c₂ c₃ c₄ lam)
    (by rw [Matrix.IsHermitian, conjTranspose_mul, hP, isHermitian_oddCharge.eq, hPO.eq])
    (by rw [← mul_assoc, hUP.eq, mul_assoc, translation_mul_oddCharge hL, mul_neg, mul_assoc])
    (fun v w e z hv hz hw hz' ↦ by
      rw [← hPP, mul_assoc, hPO.eq, ← mulVec_mulVec, ← mulVec_mulVec, hstar]
      rcases hsep (P *ᵥ v) (P *ᵥ w) e z (hfix v) (hfix w) (heig hPH hv) (heig hUP.symm hz)
        (heig hPH hw) (heig hUP.symm hz') with h | h
      · rw [h, mulVec_zero, dotProduct_zero]
      · rw [h, star_zero, zero_dotProduct])
  refine ⟨C, hC, fun ψ hPψ hψ T hT ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  -- the expectation as a continuous linear functional
  let φ : Matrix (Config L) (Config L) ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ (star ψ ⬝ᵥ X *ᵥ ψ).re
      map_add' := fun X Y ↦ by rw [add_mulVec, dotProduct_add, Complex.add_re]
      map_smul' := fun c X ↦ by
        rw [smul_mulVec, dotProduct_smul, Complex.smul_re, RingHom.id_apply] }
  have hφ : ∀ X, φ X = (star ψ ⬝ᵥ X *ᵥ ψ).re := fun _ ↦ rfl
  have hφn : ∀ X, |φ X| ≤ ‖X‖ := fun X ↦ by
    rw [hφ]
    refine (Complex.abs_re_le_norm _).trans ((norm_star_dotProduct_le _ _).trans ?_)
    rw [hψ, one_mul]
    simpa [hψ] using norm_toLp_mulVec_le X ψ
  have hint := (continuous_flow H (P * oddCharge L)).intervalIntegrable
    (μ := MeasureTheory.volume) 0 T
  have h1 : ∫ t in (0 : ℝ)..T, violation H ψ t =
      T + (1 / L) * φ (∫ t in (0 : ℝ)..T, flow H t (P * oddCharge L)) := by
    rw [← φ.intervalIntegral_comp_comm hint, ← intervalIntegral.integral_const_mul]
    have h2 : ∀ t, violation H ψ t = 1 + (1 / L) * φ (flow H t (P * oddCharge L)) := by
      intro t
      rw [violation_eq hψ, hφ, flow_mul_left H _ t hPH, ← mulVec_mulVec, hstar, hPψ]
    simp only [h2]
    have h3 : IntervalIntegrable (fun t ↦ 1 / (L : ℝ) * φ (flow H t (P * oddCharge L)))
        MeasureTheory.volume 0 T :=
      (continuous_const.mul
        (φ.continuous.comp (continuous_flow H (P * oddCharge L)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add intervalIntegrable_const h3, intervalIntegral.integral_const]
    simp
  have h2 : meanViolation H ψ T - 1 =
      (1 / L) * φ ((1 / T) • ∫ t in (0 : ℝ)..T, flow H t (P * oddCharge L)) := by
    rw [meanViolation, h1, map_smul, smul_eq_mul]
    field_simp
    ring
  rw [h2, abs_mul, abs_of_nonneg (by positivity)]
  have h3 : 1 / (L : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hL1
  calc _ ≤ 1 * (C / T) := mul_le_mul h3 ((hφn _).trans (h T hT)) (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

theorem translation_pow (L : ℕ) [NeZero L] : translation L ^ L = 1 := by
  have h1 : ∀ n : ℕ, translation L ^ n = moveMatrix fun b : Config L ↦
      some (fun l ↦ b.1 (l - Fin.ofNat L n), fun j ↦ b.2 (j - Fin.ofNat L n)) := fun n ↦ by
    induction n with
    | zero =>
      ext a b
      rw [pow_zero, Matrix.one_apply, moveMatrix, of_apply]
      simp [eq_comm]
    | succ n ih =>
      rw [pow_succ, ih, translation, moveMatrix_mul]
      refine congrArg _ (funext fun b ↦ ?_)
      have h2 : Fin.ofNat L (n + 1) = Fin.ofNat L n + 1 := by
        ext
        simp [Fin.val_add, Nat.add_mod]
      rw [h2]
      simp [shift, sub_sub]
  rw [h1]
  ext a b
  rw [Matrix.one_apply, moveMatrix, of_apply]
  simp [eq_comm]

/-- **The final plateau for `L ≡ 2 (mod 4)`.** The Hamiltonian is real, so that the momenta `k` and
`-k` are degenerate. If two eigenvectors with `n` bosons and one energy always have momenta `k` and
`k` or `k` and `-k`, then for `L ≡ 2 (mod 4)` the mean violation over `[0, T]` is `1` up to `C / T`,
for every normalized initial state with `n` bosons. -/
theorem exists_abs_meanViolation_sub_one_le_of_mod_four {n : ℕ} (hL : L % 4 = 2)
    (hdeg : ∀ (v w : Config L → ℂ) (e z z' : ℂ), v ≠ 0 → w ≠ 0 →
      numberProj L n *ᵥ v = v → numberProj L n *ᵥ w = w →
      faulty L Ja Jf c₁ c₂ c₃ c₄ lam *ᵥ v = e • v → translation L *ᵥ v = z • v →
      faulty L Ja Jf c₁ c₂ c₃ c₄ lam *ᵥ w = e • w → translation L *ᵥ w = z' • w →
      z' = z ∨ z' = star z) :
    ∃ C, 0 ≤ C ∧ ∀ ψ : Config L → ℂ, numberProj L n *ᵥ ψ = ψ → ‖toLp 2 ψ‖ = 1 → ∀ T : ℝ, 0 < T →
      |meanViolation (faulty L Ja Jf c₁ c₂ c₃ c₄ lam) ψ T - 1| ≤ C / T := by
  refine exists_abs_meanViolation_sub_one_le ⟨L / 2, by lia⟩ fun v w e z hPv hPw hv hz hw hz' ↦ ?_
  by_contra! hne
  have hpow : ∀ n : ℕ, translation L ^ n *ᵥ v = z ^ n • v := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mulVec_mulVec, hz, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have hzL : z ^ L = 1 := by
    have h1 := hpow L
    rw [translation_pow, one_mulVec] at h1
    by_contra h2
    refine hne.1 ?_
    have h3 : (z ^ L - 1) • v = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
    exact (smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr h2)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne L)] at hzL
    exact zero_ne_one hzL
  rcases hdeg v w e z (-z) hne.1 hne.2 hPv hPw hv hz hw hz' with h | h
  · exact hz0 (by linear_combination (-1 / 2) * h)
  · -- `z` is imaginary of modulus one, so that `z² = -1`
    have h1 : ‖z‖ = 1 := by
      have h2 := congrArg norm hzL
      rw [norm_pow, norm_one] at h2
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne L)).mp h2
    have h2 : z ^ 2 = -1 := by
      have h3 : star z * z = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
        norm_num
      rw [← h] at h3
      linear_combination -h3
    have h3 : z ^ L = -1 := by
      have h4 : L = 2 * (2 * (L / 4) + 1) := by lia
      rw [h4, pow_mul, h2, Odd.neg_one_pow ⟨L / 4, rfl⟩]
    rw [h3] at hzL
    norm_num at hzL

end Plateau

end Z2Staircase

end LGT

end
