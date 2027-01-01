/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LinkPotential

/-!
# A one-link Harnack bound and a gap for local changes of sign

A strictly positive function with `μ f ≤ K f ≤ (μ + C) f` for `K = a ∑ P_e + U` has
bounded ratios across each link, independently of the size of the system, provided
`U` has bounded one-link oscillation. Applied to the positive distance from a signed
eigenfunction to a multiple of the ground state, this gives a gap for eigenfunctions
that change sign within a bounded number of links on a level set of the ground state.
-/

open Finset Function

noncomputable section

namespace LGT.LinkPotential

variable {E G : Type*} [DecidableEq E]

/-- Passing from one changed coordinate to a set of changed coordinates. -/
theorem change_on {f : (E → G) → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ x e y, t * f (update x e y) ≤ f x) {x y : E → G}
    (s : Finset E) (hs : ∀ e ∉ s, x e = y e) : t ^ #s * f y ≤ f x := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have he : x = y := funext fun e ↦ hs e (notMem_empty e)
    simp [he]
  | @insert e s he ih =>
    rw [card_insert_of_notMem he, pow_succ', mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (ih (x := update x e (y e)) ?_) ht)
      (h x e (y e))
    intro i hi
    by_cases h : i = e
    · subst i; simp
    · exact (update_of_ne h _ _).trans (hs _ (by simp [hi, h]))


variable [Fintype E] [Fintype G] [Nonempty G] {a D C μ l : ℝ} {U f u : (E → G) → ℝ}

/-- The one-link ratio is at most `1 + (D+C)/(a/q)`. All other links cancel in
the maximum principle, giving a bound independent of their number. -/
theorem harnack_update (ha : 0 < a)
    (hU : ∀ x i y, U (update x i y) - U x ≤ D)
    (hf : ∀ x, 0 < f x) (hK : ∀ x, μ * f x ≤ op a U f x ∧ op a U f x ≤ (μ + C) * f x)
    (x : E → G) (i : E) (y : G) :
    (a / Fintype.card G) * f (update x i y) ≤ (a / Fintype.card G + D + C) * f x := by
  classical
  let q := (Fintype.card G : ℝ)
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨z, hz⟩ := Finite.exists_max fun z : (E → G) × G ↦ f (update z.1 i z.2) / f z.1
  let v := update z.1 i z.2
  let R := f v / f z.1
  have hR : 0 < R := div_pos (hf _) (hf _)
  have hR1 : R * f z.1 = f v := div_mul_cancel₀ _ (hf _).ne'
  have r (w g) : f (update w i g) ≤ R * f w := (div_le_iff₀ (hf w)).mp (hz (w, g))
  have hr : 1 ≤ R := by
    have := r z.1 (z.1 i)
    rw [update_eq_self] at this
    exact le_of_mul_le_mul_right (by rwa [one_mul]) (hf z.1)
  have hi : mean i f v = mean i f z.1 := by simp [v, VariableRates.mean]
  have hi' : q⁻¹ * f v ≤ mean i f z.1 :=
    mul_le_mul_of_nonneg_left (single_le_sum (f := fun g ↦ f (update z.1 i g))
      (fun _ _ ↦ (hf _).le) (mem_univ z.2)) (inv_pos.mpr hq).le
  have hj : ∑ j ∈ univ.erase i, mean j f v ≤ R * ∑ j ∈ univ.erase i, mean j f z.1 := by
    rw [mul_sum]
    refine sum_le_sum fun j hj ↦ ?_
    rw [VariableRates.mean, VariableRates.mean, mul_left_comm, mul_sum _ _ R]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun g _ ↦ ?_) (inv_pos.mpr hq).le
    rw [show update v j g = update (update z.1 j g) i z.2 from
      update_comm (mem_erase.mp hj).1.symm _ _ _]
    exact r _ _
  have h0 := (hK v).1
  have h1 := mul_le_mul_of_nonneg_left (hK z.1).2 hR.le
  rw [op_eq, ← add_sum_erase _ _ (mem_univ i), hi] at h0
  rw [op_eq, ← add_sum_erase _ _ (mem_univ i)] at h1
  have h2 : (R - 1) * (a / q) ≤ D + C := by
    apply le_of_mul_le_mul_right _ (hf v)
    have h3 := mul_le_mul_of_nonneg_left hi' (mul_nonneg ha.le (sub_nonneg.mpr hr))
    have h4 := mul_le_mul_of_nonneg_right (show U v - U z.1 ≤ D from hU _ _ _) (hf v).le
    rw [div_eq_mul_inv]
    rw [← hR1] at h0 h3 h4 ⊢
    linarith only [h0, h1, h3, h4, mul_le_mul_of_nonneg_left hj ha.le]
  refine (mul_le_mul_of_nonneg_left (r x y) (div_pos ha hq).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (show a / q * R ≤ a / q + D + C by linarith) (hf _).le


/-- The gap for a change of sign within `n` links. The ratio `t` can be taken to
be `(a/q) / (2 (a/q + D))`, and `C = a/q + D`. -/
theorem IsTop.gap_of_local_sign (hu : IsTop a U l u) (ha : 0 < a) (hD : 0 ≤ D)
    (hU : ∀ x i y, U (update x i y) - U x ≤ D)
    (hf : ∀ x, op a U f x = μ * f x) (hpos : ∃ x, 0 < f x) {n : ℕ}
    (hs : ∀ x, ∃ y, u y = u x ∧ f y ≤ 0 ∧ ∃ s : Finset E, #s ≤ n ∧ ∀ i ∉ s, x i = y i)
    (hC : 0 < C) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (htC : t * (a / Fintype.card G + D + C) ≤ a / Fintype.card G) :
    C * t ^ n / 2 ≤ l - μ := by
  classical
  obtain ⟨x, hx⟩ := Finite.exists_max fun y ↦ f y / u y
  let M := f x / u x
  have hM : 0 < M := by
    obtain ⟨y, hy⟩ := hpos
    exact (div_pos hy (hu.pos y)).trans_le (hx y)
  have he : M * u x = f x := div_mul_cancel₀ _ (hu.pos _).ne'
  have h (y) : f y ≤ M * u y := (div_le_iff₀ (hu.pos y)).mp (hx y)
  have hμ : μ ≤ l := by
    apply le_of_mul_le_mul_right _ (show 0 < f x by rw [← he]; exact mul_pos hM (hu.pos x))
    rw [← hf, ← he, mul_left_comm, ← show op a U u x = l * u x from hu.op_eq x, op_eq, op_eq,
      ← he, mul_add, mul_left_comm M a, mul_left_comm M (U x), mul_sum _ _ M]
    refine add_le_add_left (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) ha.le) _
    rw [VariableRates.mean, VariableRates.mean, mul_left_comm, mul_sum _ _ M]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ ↦ h _) (by positivity)
  by_contra! hgap
  let ε := t ^ n
  let F (z) := (1 + ε) * M * u z - f z
  have hε : 0 < ε := pow_pos ht _
  have hε1 : ε ≤ 1 := pow_le_one₀ ht.le ht1
  have hF (z) : ε * M * u z ≤ F z := by unfold F; linarith only [h z]
  have hFp (z) : 0 < F z := (mul_pos (mul_pos hε hM) (hu.pos _)).trans_le (hF z)
  have hK (z) : μ * F z ≤ op a U F z ∧ op a U F z ≤ (μ + C) * F z := by
    have h1 : op a U F z = (1 + ε) * M * op a U u z - op a U f z := by
      simp only [op_eq, VariableRates.mean, F, sum_sub_distrib, ← mul_sum]
      ring
    rw [h1, show op a U u z = l * u z from hu.op_eq z, hf]
    have h2 : (1 + ε) * (l - μ) ≤ C * ε := by
      nlinarith only [mul_le_mul_of_nonneg_right (show 1 + ε ≤ 2 by linarith)
        (sub_nonneg.mpr hμ), show l - μ < C * ε / 2 from hgap]
    have h3 := mul_le_mul_of_nonneg_right h2 (mul_pos hM (hu.pos z)).le
    have h4 := mul_nonneg (sub_nonneg.mpr hμ) (mul_pos (mul_pos
      (show 0 < 1 + ε by positivity) hM) (hu.pos z)).le
    have h5 := mul_le_mul_of_nonneg_left (hF z) hC.le
    unfold F at *
    constructor <;> linarith only [h3, h4, h5]
  have hstep (w i g) : t * F (update w i g) ≤ F w := by
    apply le_of_mul_le_mul_right _ (show 0 < a / Fintype.card G + D + C by positivity)
    rw [mul_right_comm, mul_comm (F w)]
    exact (mul_le_mul_of_nonneg_right htC (hFp _).le).trans (harnack_update ha hU hFp
      hK w i g)
  obtain ⟨y, huy, hfy, s, hsn, hs⟩ := hs x
  have h1 : ε * F y ≤ F x :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht.le ht1 hsn) (hFp y).le).trans
      (change_on ht.le hstep s hs)
  rw [show F x = ε * M * u x by unfold F; linarith only [he], mul_assoc] at h1
  have h2 := le_of_mul_le_mul_left h1 hε
  unfold F at h2
  rw [huy] at h2
  linarith only [h2, hfy, mul_pos (mul_pos hε hM) (hu.pos x)]

end LGT.LinkPotential

end
