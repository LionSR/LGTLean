/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.GaugeFixed
import Mathlib.Analysis.Complex.Basic

/-!
# The Gauss law after a change of the flux on one link

The flux on the link `m` of the open chain enters the Gauss law at both ends of the link, the sites
`m` and `m + 1`. A term that raises or lowers this flux alone, such as noise on the link, therefore
turns a state that satisfies the Gauss law into one that violates it at exactly two sites, by one
unit of opposite signs. The sum of the squares of the violations is `2`. For the operators
`U_v - 1`, with `U_v` the gauge transformation of the site `v` by an element with the character
value `ζ`, the sum is `2 |ζ - 1|²`.

**Local fix (sites with a violation):** arXiv:1407.4995, lines 255–265, says that the state after
the noise on the link `m` has a nonzero eigenvalue of the Gauss-law operator of the site `n` if and
only if `m = n`, and replaces the triple sum over sites and links by a single one. The sum over the
sites has two terms for every link. The dependence of the result on the number of sites, the noise
strength and the time is unchanged. See `docs/paper-gaps/kcb14_noise_double_sum.tex`.

## Main results

* `LGT.Schwinger.gaussViolation_update` — the violations after a change of one flux.
* `LGT.Schwinger.gaussViolation_update_ne_zero_iff` — **they are nonzero at both ends of the
  link**.
* `LGT.Schwinger.sum_gaussViolation_update_sq` — the sum of their squares.
* `LGT.Schwinger.gauge_raise_tensorBasis` — the gauge transformation of one site after the flux on
  a link has been raised.
* `LGT.Schwinger.sum_norm_gauge_sub_one_sq` — the sum of `|c - 1|²` over the sites.
-/

open Finset

noncomputable section

namespace LGT

namespace Schwinger

open AbelianFlux HardCoreBoson ManyBody

variable {L : ℕ} (bg : Fin (L + 1) → ℤ)

/-- **A change of the flux on the link `m` by `k` changes the violation of the Gauss law at both
ends of the link**, by `-k` at the source and by `k` at the target. -/
theorem gaussViolation_update (occ : Fin (L + 1) → Bool) (l : Fin L → ℤ) (m : Fin L) (k : ℤ)
    (v : Fin (L + 1)) :
    gaussViolation bg occ (Function.update l m (l m + k)) v =
      gaussViolation bg occ l v - (if v = Fin.castSucc m then k else 0) +
        if v = Fin.succ m then k else 0 := by
  have h : ∀ φ : Fin L → Fin (L + 1), ∑ e with φ e = v, Function.update l m (l m + k) e =
      ∑ e with φ e = v, l e + if v = φ m then k else 0 := by
    intro φ
    have h1 : ∀ e, Function.update l m (l m + k) e = l e + if e = m then k else 0 := fun e ↦ by
      by_cases he : e = m
      · subst he
        simp
      · simp [he]
    simp_rw [h1]
    rw [sum_add_distrib, sum_ite_eq']
    simp [eq_comm]
  rw [gaussViolation, h, h, gaussViolation]
  ring

/-- **After a change of the flux on one link of a state that satisfies the Gauss law, the law is
violated at exactly the two ends of the link.** Source: arXiv:1407.4995, line 265, which names one
site. -/
theorem gaussViolation_update_ne_zero_iff {occ : Fin (L + 1) → Bool} {l : Fin L → ℤ}
    (h0 : ∀ v, gaussViolation bg occ l v = 0) (m : Fin L) {k : ℤ} (hk : k ≠ 0)
    (v : Fin (L + 1)) :
    gaussViolation bg occ (Function.update l m (l m + k)) v ≠ 0 ↔
      v = Fin.castSucc m ∨ v = Fin.succ m := by
  have hm : Fin.castSucc m ≠ Fin.succ m := Fin.castSucc_lt_succ.ne
  rw [gaussViolation_update, h0]
  by_cases h1 : v = Fin.castSucc m
  · subst h1
    simp [hm, hk]
  · by_cases h2 : v = Fin.succ m
    · subst h2
      simp [hm.symm, hk]
    · simp [h1, h2]

/-- The sum over the sites of a function of the violation that vanishes at zero has two terms after
a change of the flux on one link. -/
theorem sum_gaussViolation_update {occ : Fin (L + 1) → Bool} {l : Fin L → ℤ}
    (h0 : ∀ v, gaussViolation bg occ l v = 0) (m : Fin L) (k : ℤ) {f : ℤ → ℝ} (hf : f 0 = 0) :
    ∑ v, f (gaussViolation bg occ (Function.update l m (l m + k)) v) = f (-k) + f k := by
  have hm : Fin.castSucc m ≠ Fin.succ m := Fin.castSucc_lt_succ.ne
  simp_rw [gaussViolation_update, h0]
  rw [← sum_subset (subset_univ {Fin.castSucc m, Fin.succ m}) fun v _ hv ↦ by
    simp only [mem_insert, mem_singleton, not_or] at hv
    simp [hv.1, hv.2, hf], sum_pair hm]
  simp [hm, hm.symm]

/-- **The sum of the squares of the violations** after a change of the flux on one link by one unit
is `2`. Source: arXiv:1407.4995, lines 255–265, for the operators `G_n`, where the sum has one term
for every link. -/
theorem sum_gaussViolation_update_sq {occ : Fin (L + 1) → Bool} {l : Fin L → ℤ}
    (h0 : ∀ v, gaussViolation bg occ l v = 0) (m : Fin L) {k : ℤ} (hk : k = 1 ∨ k = -1) :
    ∑ v, (gaussViolation bg occ (Function.update l m (l m + k)) v : ℝ) ^ 2 = 2 := by
  rw [sum_gaussViolation_update bg h0 m k (f := fun n ↦ (n : ℝ) ^ 2) (by simp)]
  rcases hk with rfl | rfl <;> norm_num

variable {G : Type*} [Group G] (c : G →* ℂˣ)

/-- **The gauge transformation of one site after the flux on the link `m` has been raised**, on a
product basis state that satisfies the Gauss law: the phase differs from `1` at both ends of the
link. -/
theorem gauge_raise_tensorBasis {occ : Fin (L + 1) → Bool} {l : Fin L → ℤ}
    (h0 : ∀ v, gaussViolation bg occ l v = 0) (m : Fin L) (v : Fin (L + 1)) (g : G) :
    ((system (integerPairing c) 1 (integerPairing_one c) bg).gauge (Pi.mulSingle v g) :
        Module.End ℂ (StateSpace ℂ ℤ L))
      ((system (integerPairing c) 1 (integerPairing_one c) bg).linkEmb m (raise 1)
        (tensorBasis ℂ occ l)) =
      ((if v = Fin.castSucc m then (c g)⁻¹ else if v = Fin.succ m then c g else 1 : ℂˣ) : ℂ) •
        (system (integerPairing c) 1 (integerPairing_one c) bg).linkEmb m (raise 1)
          (tensorBasis ℂ occ l) := by
  have hm : Fin.castSucc m ≠ Fin.succ m := Fin.castSucc_lt_succ.ne
  rw [FluxMatter.raise_tensorBasis, gauge_tensorBasis, prod_mulSingle_zpow, gaussViolation_update,
    h0]
  congr 2
  by_cases h1 : v = Fin.castSucc m
  · subst h1
    simp [hm]
  · by_cases h2 : v = Fin.succ m
    · subst h2
      simp [hm.symm]
    · simp [h1, h2]

/-- **The sum over the sites of `|U_v - 1|²`** in a state in which the flux on the link `m` has been
raised, for a phase `ζ`: `2 |ζ - 1|²`. Source: arXiv:1407.4995, lines 255–265, for the operators
`U^{ℤ_N}_n - 1` with `ζ = exp(2πi/d)`, where the sum has one term for every link. -/
theorem sum_norm_gauge_sub_one_sq (m : Fin L) {ζ : ℂˣ} (hζ : ‖(ζ : ℂ)‖ = 1) :
    ∑ v : Fin (L + 1), ‖((if v = Fin.castSucc m then ζ⁻¹ else if v = Fin.succ m then ζ else 1 :
      ℂˣ) : ℂ) - 1‖ ^ 2 = 2 * ‖(ζ : ℂ) - 1‖ ^ 2 := by
  have hm : Fin.castSucc m ≠ Fin.succ m := Fin.castSucc_lt_succ.ne
  have hinv : ‖((ζ⁻¹ : ℂˣ) : ℂ) - 1‖ = ‖(ζ : ℂ) - 1‖ := by
    have h : ((ζ⁻¹ : ℂˣ) : ℂ) - 1 = -(((ζ⁻¹ : ℂˣ) : ℂ) * ((ζ : ℂ) - 1)) := by
      rw [mul_sub, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      ring
    rw [h, norm_neg, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hζ, inv_one, one_mul]
  rw [← sum_subset (subset_univ {Fin.castSucc m, Fin.succ m}) fun v _ hv ↦ by
    simp only [mem_insert, mem_singleton, not_or] at hv
    simp [hv.1, hv.2], sum_pair hm, ite_eq_left rfl, ite_eq_right hm.symm, ite_eq_left rfl, hinv]
  ring

end Schwinger

end LGT

end
