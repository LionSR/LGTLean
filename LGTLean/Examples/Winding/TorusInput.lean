/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.Averaged
import LGTLean.Examples.Winding.Ising
import LGTLean.Examples.TorusSeam
import LGTLean.Net.KernelTorusOrder

/-!
# The energy cost of antiperiodic boundary conditions

Consider the transverse-field Ising model on the torus `(ℤ/L)²` with coupling `a ≥ 0` and field
`b`, periodic or with signs `-1` on the bonds that cross a seam (`LGT.torusSign s`). For a real
wave function `ψ` let `score ψ 0` be the expectation of minus the periodic Hamiltonian up to a
constant (`LGT.Winding.score`, without shifts of the differences). If `ψ` is the normalized ground
state for the signs `s`, then

`B - score ψ 0 ≤ 8aL`, where `score φ 0 ≤ B ‖φ‖²` for all `φ`

and `B` is a suitable constant. In other words the ground state of the twisted model is an
approximate ground state of the periodic one with an error proportional to the length of the
seams. At most `2L` bonds cross a seam, so that the two potentials differ by at most `4aL`, and
the comparison is used twice.

We also show that on a torus of even side every link joins the two halves of a reflection, which
is the hypothesis of Gaussian domination (`LGT.Winding.score_le_zero_field`).

## Main results

* `LGT.Ising.torus_reflection_cut`: reflections of the torus.
* `LGT.Ising.signed_score_deficit`: the bound `8aL`.
-/

open LGT.GroupElement (sgn)
open Matrix Finset

noncomputable section

namespace LGT.Ising

open GroupElement Z2 Winding

local notation "ℤ₂" => Multiplicative (ZMod 2)
variable {L : ℕ} [NeZero L]

local notation "𝕍" => Fin 2 → ZMod L
local notation "ℰ" => (Fin 2 → ZMod L) × Fin 2
local notation "𝒮" => (Fin 2 → ZMod L) → ℤ₂
local notation "τ" => (fun g : ℤ₂ ↦ Multiplicative.ofAdd 1 * g)

/-- On the torus `(ℤ/L)²` with `L` even, every link joins the two halves of some link reflection. -/
theorem torus_reflection_cut (hL : Even L) (e : ℰ) :
    ∃ (R : Equiv.Perm 𝕍) (ρ : Equiv.Perm ℰ) (H : (𝕍) → Prop),
      IsLinkReflection torusSrc torusDst R ρ H ∧ ¬ (H (torusSrc e) ↔ H (torusDst e)) := by
  obtain ⟨x, i⟩ := e
  have h := isLinkReflection_torus hL i (x i)
  refine ⟨_, _, _, h, ?_⟩
  have he : x + Pi.single i 1 = reflectPerm i (x i) x := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [reflectPerm_apply, reflectVertex]
      ring
    simp [reflectPerm_apply, reflectVertex, hj]
  change ¬ (x ∈ halfTorus i (x i) ↔ x + Pi.single i 1 ∈ halfTorus i (x i))
  rw [he, h.exchange]
  tauto

/-- At most `2L` bonds of the torus `(ℤ/L)²` have the sign `-1`. -/
theorem card_negative_torusSign (s : Fin 2 → ℤˣ) :
    #{e : ℰ | torusSign s e = -1} ≤ 2 * L := by
  let F (i : Fin 2 × ZMod L) : ℰ :=
    (Function.update (fun _ ↦ i.2) i.1 (-1), i.1)
  have he : (univ.filter fun e : ℰ ↦ torusSign s e = -1) ⊆ univ.image F := by
    rintro ⟨x, i⟩ hx
    have h := (mem_filter.mp hx).2
    have h₁ : x i = -1 := by
      unfold torusSign at h
      split_ifs at h with hc
      · exact eq_neg_of_add_eq_zero_left hc.2
      exact absurd h (by decide)
    refine mem_image.mpr ⟨(i, x (i + 1)), mem_univ _, Prod.ext (funext fun j ↦ ?_) rfl⟩
    change Function.update (fun _ ↦ x (i + 1)) i (-1) j = x j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self, h₁]
    have h₂ : j = i + 1 := (by decide : ∀ i j : Fin 2, j ≠ i → j = i + 1) i j hj
    rw [Function.update_of_ne hj, h₂]
  exact (card_le_card he).trans (card_image_le.trans_eq (by simp [Fintype.card_prod, ZMod.card]))

/-- The Ising potentials with periodic boundary conditions and with the signs of the seams differ
by at most `4aL`. -/
theorem abs_potential_sub_le (s : Fin 2 → ℤˣ) {a : ℝ} (ha : 0 ≤ a) (x : 𝒮) :
    |isingPotential (fun _ ↦ 1) a x - isingPotential (torusSign s) a x| ≤ 4 * a * L := by
  let f (e : ℰ) := sgn (x (torusSrc e)) * sgn (x (torusDst e))
  have h (e : ℰ) :
      |(1 - sgnR (torusSign s e) * f e) - (1 - sgnR 1 * f e)| ≤
        if torusSign s e = -1 then (2 : ℝ) else 0 := by
    have h₁ : |f e| = 1 := by
      unfold f
      rcases GroupElement.sgn_eq (x (torusSrc e)) with h | h <;>
        rcases GroupElement.sgn_eq (x (torusDst e)) with h' | h' <;> simp [h, h']
    by_cases h : torusSign s e = -1
    · rw [ite_eq_left h, h]
      have h₂ : sgnR (-1) = -1 := by norm_num [sgnR]
      have h₃ : sgnR 1 = 1 := by norm_num [sgnR]
      rw [h₂, h₃, show (1 - -1 * f e) - (1 - 1 * f e) = 2 * f e by ring, abs_mul, h₁]
      norm_num
    have ht : torusSign s e = 1 := by unfold torusSign at *; split_ifs at * <;> tauto
    rw [ite_eq_right h, ht, sub_self, abs_zero]
  have hb := sum_le_sum (s := univ) (fun e _ ↦ h e)
  rw [← sum_filter, sum_const, nsmul_eq_mul] at hb
  unfold isingPotential
  rw [neg_sub_neg, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg ha]
  have hc : (#{e : ℰ | torusSign s e = -1} : ℝ) ≤ 2 * L := by
    exact_mod_cast card_negative_torusSign s
  exact (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans hb) ha).trans
    (by linarith only [mul_le_mul_of_nonneg_left hc ha])

private theorem score_eval (a b : ℝ) (ψ : 𝒮 → ℝ) :
    score torusSrc torusDst sgn τ a b ψ 0 =
      (∑ x, ψ x * (twistedMatrix (fun _ ↦ 1) a b *ᵥ ψ) x) +
        b * Fintype.card (𝕍) * ∑ x, ψ x ^ 2 := by
  have h (x : 𝒮) :
      a / 2 * ∑ e : ℰ, (sgn (x (torusSrc e)) - sgn (x (torusDst e))) ^ 2 =
        -isingPotential (fun _ ↦ 1) a x := by
    rw [isingPotential, neg_neg, mul_sum, mul_sum]
    refine sum_congr rfl fun e _ ↦ ?_
    change _ = a * (1 - sgnR 1 * (sgn (x (torusSrc e)) * sgn (x (torusDst e))))
    rcases GroupElement.sgn_eq (x (torusSrc e)) with h | h <;>
      rcases GroupElement.sgn_eq (x (torusDst e)) with h' | h' <;> norm_num [h, h', sgnR] <;> ring
  unfold score flipScore bondCost
  simp only [Pi.zero_apply, sub_zero]
  conv_lhs =>
    lhs
    rhs
    rw [sum_comm]
  conv_lhs =>
    rhs
    rhs
    rw [sum_comm]
  rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← mul_sum, ← mul_sum, mul_left_comm (a / 2), h, twistedMatrix_mulVec_real,
    sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  unfold flipSpin
  ring

/-- Let `ψ` be the ground state of the transverse-field Ising model with any signs at the two
seams, and `a ≥ 0`. There is a number `B` with `score φ 0 ≤ B ‖φ‖²` for all real wave functions
`φ` and `B - score ψ 0 ≤ 8aL`, where `score` is that of the periodic model. -/
theorem signed_score_deficit (s : Fin 2 → ℤˣ) {a b : ℝ} (ha : 0 ≤ a)
    {i : 𝒮} (hi : ∀ j, (isHermitian_twistedMatrix (l := L) (torusSign s) a b).eigenvalues j ≤
      (isHermitian_twistedMatrix (torusSign s) a b).eigenvalues i) :
    ∃ B, (∀ φ : 𝒮 → ℝ, score torusSrc torusDst sgn τ a b φ 0 ≤ B * ∑ x, φ x ^ 2) ∧
      B - score torusSrc torusDst sgn τ a b
        ((isHermitian_twistedMatrix (torusSign s) a b).eigenfunction i) 0 ≤ 8 * a * L := by
  let M := twistedMatrix (l := L) (torusSign s) a b
  have hM : M.IsHermitian := isHermitian_twistedMatrix _ _ _
  have hc (φ : 𝒮 → ℝ) :
      |score torusSrc torusDst sgn τ a b φ 0 -
        ((∑ x, φ x * (M *ᵥ φ) x) + b * Fintype.card (𝕍) * ∑ x, φ x ^ 2)| ≤
        4 * a * L * ∑ x, φ x ^ 2 := by
    rw [score_eval, add_sub_add_right_eq_sub, ← sum_sub_distrib, mul_sum]
    refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun x _ ↦ ?_)
    unfold M
    rw [twistedMatrix_mulVec_real, twistedMatrix_mulVec_real,
      ← mul_sub, add_sub_add_left_eq_sub, ← sub_mul, mul_left_comm (φ x),
      ← sq, abs_mul, abs_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (abs_potential_sub_le s ha x) (sq_nonneg _)
  refine ⟨hM.eigenvalues i + b * Fintype.card (𝕍) + 4 * a * L, ?_, ?_⟩
  · intro φ
    have hu : ∑ x, φ x * (M *ᵥ φ) x ≤ hM.eigenvalues i * ∑ x, φ x ^ 2 := by
      rw [hM.sum_mul_mulVec, hM.sum_sq, mul_sum]
      exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hi j) (sq_nonneg _)
    linarith only [hu, (abs_le.mp (hc φ)).2]
  have hn : ∑ x, hM.eigenfunction i x ^ 2 = 1 := by
    simpa [sq] using hM.sum_eigenfunction_mul i i
  have hh := (abs_le.mp (hc (hM.eigenfunction i))).1
  rw [hM.energy_eigenfunction, hn] at hh
  linarith only [hh]

end LGT.Ising
