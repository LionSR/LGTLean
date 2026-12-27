/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LargeGroupGap
import LGTLean.Net.TransferMixing

/-!
# The cost of imposing the Gauss law in a closed history

For the positive step matrix of the projection Hamiltonian on the even square torus,
every gauge twist in time costs at most an exponentially small relative error in the
trace as the number of slabs grows. The error is uniform in the number of steps in a
slab and holds for arbitrary finite groups, also at the corner. No charge penalty is
added. This addresses the trace comparison problem in §4 of
`docs/conjectures/large_group_quantum_transition.md`.
-/

open Finset Function Matrix

noncomputable section

namespace LGT.HistoryCells

open GroupElement TorusDensity TransferMixing

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

omit [Group G] [Fintype G] [DecidableEq G] in
/-- Passing from one changed coordinate to a set of changed coordinates. -/
private theorem change_on {E : Type*} [DecidableEq E] {f : (E → G) → ℝ} {t : ℝ} (ht : 0 ≤ t)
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

local notation "V" => ZMod (2 * ℓ) × ZMod (2 * ℓ)

omit [Fintype G] [DecidableEq G] [NeZero ℓ] in
/-- A gauge change at a vertex changes at most four links. -/
private theorem star_le {f : Conf G ℓ → ℝ} (hf : ∀ x, 0 ≤ f x) {t : ℝ}
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (h : ∀ x e y, t * f (update x e y) ≤ f x)
    (v : V) (a : G) (x : Conf G ℓ) :
    t ^ 4 * f (gaugeAct (Λ := squareTorus (2 * ℓ)) (Pi.mulSingle v a) x) ≤ f x := by
  let s : Finset (V × Bool) :=
    {(v, false), ((v.1 - 1, v.2), false), ((v.1, v.2 - 1), true), (v, true)}
  have hs : #s ≤ 4 := by unfold s; exact card_le_four
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht ht1 hs) (hf _))
    (change_on ht h s ?_)
  rintro ⟨p, j⟩ he
  have hp : p ≠ v := fun h ↦ he (by subst p; cases j <;> simp [s])
  have hd : (squareTorus (2 * ℓ)).dst (p, j) ≠ v := fun h ↦ he (by
    subst v
    cases j <;> simp [s])
  rw [gaugeAct, Pi.mulSingle_eq_of_ne hd, Pi.mulSingle_eq_of_ne
    (show (squareTorus (2 * ℓ)).src (p, j) ≠ v from hp), one_mul, inv_one, mul_one]

/-- One step is gauge invariant. -/
theorem stepMatrix_gauge (x w : ℝ) (k : V → G) (u v : Conf G ℓ) :
    stepMatrix G ℓ x w (gaugeAct (Λ := squareTorus (2 * ℓ)) k u)
      (gaugeAct (Λ := squareTorus (2 * ℓ)) k v) = stepMatrix G ℓ x w u v := by
  have h1 : flatCount (gaugeAct (Λ := squareTorus (2 * ℓ)) k u) = flatCount u := by
    classical
    unfold flatCount
    congr 1
    ext p
    rw [mem_filter, mem_filter, Flat, Flat, holonomy_gaugeAct, conj_eq_one_iff]
  rw [stepMatrix, diagonal_mul, diagonal_mul, h1]
  simp only [linkMatrix, of_apply, gaugeAct, mul_left_inj, mul_right_inj]

variable {a b x w : ℝ}

/-- The one-link comparison factor per slab. -/
def refresh (q : ℕ) (a b : ℝ) := a / q / Real.exp (a / q + 2 * b)

theorem refresh_mem {q : ℕ} (hq : 0 < q) (ha : 0 < a) (hb : 0 ≤ b) :
    0 < refresh q a b ∧ refresh q a b < 1 := by
  unfold refresh
  refine ⟨by positivity, (div_lt_iff₀ (Real.exp_pos _)).mpr ?_⟩
  linarith only [hb, Real.add_one_le_exp (a / q + 2 * b)]

/-- **Twisted trace at the very same coupling.** The trace over the physical space
is the mean of the right side over `k`. In particular, even a product of local
gauge transformations loses at most `L² q (1 - refresh⁴)^L` of the full trace. -/
theorem trace_le_gauge_twist (ha : 0 < a) (hb : 0 ≤ b)
    (hx : x = a / Fintype.card G / r) (hw : w ^ 4 = 1 + b / r)
    (k : V → G) (n : ℕ) :
    (1 - ((2 * ℓ : ℕ) : ℝ) ^ 2 * Fintype.card G *
      (1 - refresh (Fintype.card G) a b ^ 4) ^ n) * (stepMatrix G ℓ x w ^ (n * r)).trace ≤
        ∑ u, (stepMatrix G ℓ x w ^ (n * r)) (gaugeAct (Λ := squareTorus (2 * ℓ)) k u) u := by
  let K := stepMatrix G ℓ x w
  let D := fun u : Conf G ℓ ↦ (1 + b / r) ^ flatCount u
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hr : (0 : ℝ) < r := Nat.cast_pos.mpr (NeZero.pos r)
  have hK : ∀ u v, K u v = D u * ∏ i, (x + if v i = u i then 1 else 0) := fun u v ↦ by
    unfold K
    rw [stepMatrix, diagonal_mul, pow_mul, hw]
    rfl
  have hp : ∀ u v, 0 ≤ K u v := fun u v ↦ by
    rw [hK]
    exact mul_nonneg (by unfold D; positivity) (prod_nonneg fun _ _ ↦ by split <;> positivity)
  have hosc : ∀ u i g, D (update u i g) ≤ Real.exp (2 * b / r) * D u := by
    intro u i g
    have hu := flatNumber_update (by have := NeZero.pos ℓ; omega : 2 ≤ 2 * ℓ) u i g
    rw [flatNumber_eq, flatNumber_eq] at hu
    have h1 : flatCount (update u i g) ≤ 2 + flatCount u := by
      have h : (flatCount (update u i g) : ℝ) ≤ 2 + flatCount u := by
        nlinarith
      exact_mod_cast h
    have h2 : (1 + b / r) ^ 2 ≤ Real.exp (2 * b / r) := by
      rw [mul_div_assoc, two_mul, Real.exp_add, ← sq]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (b / r)]) 2
    unfold D
    refine le_trans (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) h1) ?_
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hchange : ∀ v u i g, refresh (Fintype.card G) a b * (K ^ r) (update u i g) v ≤
      (K ^ r) u v := by
    intro v u i g
    have h := pow_update_le hx0 (by positivity : 0 ≤ 2 * b / r)
      (fun z ↦ by unfold D; positivity : ∀ z, 0 ≤ D z) hosc hK r u v i g
    rw [show (r : ℝ) * (x + 2 * b / r) = a / Fintype.card G + 2 * b by rw [hx]; field_simp,
      show (r : ℝ) * x = a / Fintype.card G by rw [hx]; field_simp] at h
    exact h
  have hi : ∀ m k u v, (K ^ m) (gaugeAct (Λ := squareTorus (2 * ℓ)) k u)
      (gaugeAct (Λ := squareTorus (2 * ℓ)) k v) = (K ^ m) u v := by
    intro m k u v
    induction m generalizing u with
    | zero =>
      have he : Injective (gaugeAct (Λ := squareTorus (2 * ℓ)) k) := by
        apply HasLeftInverse.injective
        exact ⟨gaugeAct (Λ := squareTorus (2 * ℓ)) k⁻¹,
          fun _ ↦ by simp [gaugeAct_gaugeAct, gaugeAct_one]⟩
      simp only [pow_zero, Matrix.one_apply, he.eq_iff]
    | succ n ih =>
      rw [pow_succ', Matrix.mul_apply, Matrix.mul_apply]
      let σ : Equiv.Perm (Conf G ℓ) := {
        toFun := gaugeAct (Λ := squareTorus (2 * ℓ)) k
        invFun := gaugeAct (Λ := squareTorus (2 * ℓ)) k⁻¹
        left_inv := fun _ ↦ by simp [gaugeAct_gaugeAct, gaugeAct_one]
        right_inv := fun _ ↦ by simp [gaugeAct_gaugeAct, gaugeAct_one] }
      symm
      refine Fintype.sum_equiv σ _ _ fun z ↦ ?_
      change _ = stepMatrix G ℓ x w _ (gaugeAct (Λ := squareTorus (2 * ℓ)) k z) *
        (K ^ n) (gaugeAct (Λ := squareTorus (2 * ℓ)) k z) _
      rw [stepMatrix_gauge, ih]
  obtain ⟨ht, ht1⟩ := refresh_mem (q := Fintype.card G) Fintype.card_pos ha hb
  rw [Nat.mul_comm n, pow_mul, ← card_plaquettes]
  refine trace_le_twisted (gaugeAct (Λ := squareTorus (2 * ℓ))) gaugeAct_one gaugeAct_gaugeAct
    (hi r) (pow_nonneg hp _) (pow_le_one₀ ht.le ht1.le) ?_ n k
  exact fun v a u y ↦ star_le (f := fun z ↦ (K ^ r) z y) (fun _ ↦ pow_nonneg hp _ _ _)
    ht.le ht1.le (hchange y) v a u

end LGT.HistoryCells

end
