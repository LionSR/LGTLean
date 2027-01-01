/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LinkHarnack

/-!
# Comparing simultaneous changes with single-link changes

For the positive eigenvector `u` of `K = a ∑ P_e + U`, substitution of `F u` in the
quadratic form of `l - K` gives a sum of squares. A move which permutes the
values of `n` links separately can be split into `n` moves. If the ratio of
neighbouring values of `u` is at most `1/t`, the comparison loses a factor
`n / t^(n-1)`. For the two weights of each step, compare the first with the
initial weight and the second with the final weight.

The application to star operators is in the setting of
`docs/conjectures/toric_code_critical_point.md`, Section 1. This file treats
arbitrary finite configuration spaces of product form.
-/

open Finset Function

noncomputable section

namespace LGT.LinkPotential

variable {E G : Type*} {u F : (E → G) → ℝ} {t : ℝ}

/-- The square for a pair of configurations in the ground state substitution. -/
def weightedChange (u F : (E → G) → ℝ) (x y : E → G) : ℝ :=
  u x * u y * (F x - F y) ^ 2

theorem weightedChange_nonneg (hu : ∀ x, 0 < u x) (F : (E → G) → ℝ) (x y : E → G) :
    0 ≤ weightedChange u F x y :=
  mul_nonneg (mul_pos (hu x) (hu y)).le (sq_nonneg _)

/-- The weighted Cauchy inequality when the first move is split off. -/
private theorem weightedChange_step (hu : ∀ x, 0 < u x) (F : (E → G) → ℝ) (ht : 0 ≤ t)
    {x y z : E → G} {n : ℕ} (hn : 0 < n) (hx : t * u x ≤ u z) (hy : t ^ n * u y ≤ u z) :
    (n : ℝ) * (t ^ n * weightedChange u F x y) ≤ ((n : ℝ) + 1) *
      (n * weightedChange u F x z + t ^ (n - 1) * weightedChange u F z y) := by
  have ha : t ^ n * (u x * u y) ≤ u x * u z := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hy (hu x).le
  have hb : t ^ n * (u x * u y) ≤ t ^ (n - 1) * (u z * u y) := by
    conv_lhs => rw [show n = n - 1 + 1 by omega, pow_succ, mul_assoc, ← mul_assoc t]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx (hu y).le)
      (pow_nonneg ht _)
  have hc : (n : ℝ) * (F x - F y) ^ 2 ≤ ((n : ℝ) + 1) *
      (n * (F x - F z) ^ 2 + (F z - F y) ^ 2) := by
    linarith only [sq_nonneg ((n : ℝ) * (F x - F z) - (F z - F y))]
  have hd := mul_le_mul_of_nonneg_left hc
    (mul_nonneg (pow_nonneg ht n) (mul_pos (hu x) (hu y)).le)
  unfold weightedChange
  calc
    _ ≤ ((n : ℝ) + 1) * (n * (t ^ n * (u x * u y)) * (F x - F z) ^ 2 +
        t ^ n * (u x * u y) * (F z - F y) ^ 2) := by linarith only [hd]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← mul_assoc (n : ℝ) (u x * u z), ← mul_assoc (t ^ (n - 1)) (u z * u y)]
      exact add_le_add
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n)) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hb (sq_nonneg _))

variable [DecidableEq E] [Fintype E] [Fintype G]

/-- The sum of the squares over all replacements at a fixed link, before dividing
by the number of possible new values. -/
def linkSquares (u F : (E → G) → ℝ) (e : E) : ℝ :=
  ∑ x, ∑ g, weightedChange u F x (update x e g)

theorem linkSquares_nonneg (hu : ∀ x, 0 < u x) (F : (E → G) → ℝ) (e : E) :
    0 ≤ linkSquares u F e :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ weightedChange_nonneg hu F _ _

private theorem mean_linkSquares (u F : (E → G) → ℝ) (e : E) :
    (Fintype.card G : ℝ)⁻¹ * linkSquares u F e =
      2 * ∑ x, (F x * (F x * u x) * mean e u x - (F x * u x) * mean e (F * u) x) := by
  let A (x y : E → G) := F x * (F x * u x) * u y - F x * u x * (F y * u y)
  have he (x y : E → G) : weightedChange u F x y = A x y + A y x := by
    unfold weightedChange A
    ring
  simp only [linkSquares, he, sum_add_distrib, ← VariableRates.sum_update e A, ← two_mul]
  rw [mul_left_comm, mul_sum]
  refine congrArg (2 * ·) (sum_congr rfl fun x _ ↦ ?_)
  simp only [A, mean, Pi.mul_apply, sum_sub_distrib, ← mul_sum]
  ring

/-- The exact Dirichlet form after multiplication by the positive eigenvector. -/
theorem IsTop.dirichlet_eq {a l : ℝ} {U : (E → G) → ℝ} (hu : IsTop a U l u)
    (F : (E → G) → ℝ) :
    a / Fintype.card G * ∑ e, linkSquares u F e =
      2 * ∑ x, (F * u) x * (l * (F * u) x - op a U (F * u) x) := by
  rw [div_eq_mul_inv, mul_assoc, mul_sum]
  simp only [mean_linkSquares, ← mul_sum]
  rw [mul_left_comm, sum_comm (s := (univ : Finset E)), mul_sum]
  refine congrArg (2 * ·) (sum_congr rfl fun x _ ↦ ?_)
  have hx : op a U u x = l * u x := hu.op_eq x
  simp only [op_eq, sum_sub_distrib, ← mul_sum, Pi.mul_apply] at hx ⊢
  linear_combination F x ^ 2 * u x * hx

/-- Permute the selected coordinates, leaving all others unchanged. -/
private def partialPerm (σ : E → Equiv.Perm G) (s : Finset E) : Equiv.Perm (E → G) :=
  Equiv.piCongrRight fun e ↦ if e ∈ s then σ e else Equiv.refl G

omit [Fintype E] [Fintype G] in
private theorem partialPerm_apply (σ : E → Equiv.Perm G) (s : Finset E) (x : E → G) (i : E) :
    partialPerm σ s x i = if i ∈ s then σ i (x i) else x i := by
  change (if i ∈ s then σ i else Equiv.refl G) (x i) = _
  split <;> rfl

omit [Fintype E] [Fintype G] in
private theorem partialPerm_insert (σ : E → Equiv.Perm G) {s : Finset E} {e : E}
    (he : e ∉ s) (x : E → G) :
    partialPerm σ (insert e s) x = partialPerm σ s (update x e (σ e (x e))) := by
  funext i
  by_cases hi : i = e
  · subst i
    simp [partialPerm_apply, he]
  · simp [partialPerm_apply, hi]

private theorem partialPerm_bound (hu : ∀ x, 0 < u x) (F : (E → G) → ℝ) (ht : 0 ≤ t)
    (h : ∀ x i y, t * u (update x i y) ≤ u x)
    (σ : E → Equiv.Perm G) (s : Finset E) :
    t ^ (#s - 1) * ∑ x, weightedChange u F x (partialPerm σ s x) ≤
      #s * ∑ e ∈ s, ∑ x, weightedChange u F x (update x e (σ e (x e))) := by
  have h0 (x : E → G) : partialPerm σ ∅ x = x :=
    funext fun _ ↦ by simp [partialPerm_apply]
  induction s using Finset.induction_on with
  | empty => simp [h0, weightedChange]
  | @insert e s he ih =>
    rw [card_insert_of_notMem he, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, sum_insert he]
    rcases s.eq_empty_or_nonempty with hse | hs
    · subst s
      simp only [partialPerm_insert σ he, h0]
      simp
    have hn := card_pos.mpr hs
    let P := partialPerm σ {e}
    have hP (x : E → G) : P x = update x e (σ e (x e)) := by
      simpa only [insert_empty_eq, h0] using
        (partialPerm_insert σ (notMem_empty e) x)
    have hstep (x : E → G) :
        (#s : ℝ) * (t ^ #s * weightedChange u F x (partialPerm σ (insert e s) x)) ≤
          ((#s : ℝ) + 1) * (#s * weightedChange u F x (update x e (σ e (x e))) +
            t ^ (#s - 1) * weightedChange u F (P x) (partialPerm σ s (P x))) := by
      rw [partialPerm_insert σ he, hP]
      apply weightedChange_step hu F ht hn
      · simpa using h (update x e (σ e (x e))) e (x e)
      · exact change_on ht h s fun i hi ↦ by rw [partialPerm_apply, ite_eq_right hi]
    have hsums := sum_le_sum (s := univ) (fun x _ ↦ hstep x)
    have hsum : ∑ x, weightedChange u F (P x) (partialPerm σ s (P x)) =
        ∑ x, weightedChange u F x (partialPerm σ s x) :=
      Equiv.sum_comp P fun x ↦ weightedChange u F x (partialPerm σ s x)
    simp only [sum_add_distrib, ← mul_sum, hsum] at hsums
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0 : ℝ) < #s)
    refine hsums.trans ?_
    rw [mul_left_comm (#s : ℝ), mul_add (#s : ℝ)]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ih) (by positivity)

/-- Compare a family of simultaneous moves with the single-link Dirichlet forms.
Each move acts separately on the links of `s`. For each such link and initial value,
the family visits each new value exactly once. -/
theorem sum_weightedChange_le (hu : ∀ x, 0 < u x) (F : (E → G) → ℝ)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (h : ∀ x i y, t * u (update x i y) ≤ u x)
    (σ : G → E → Equiv.Perm G) (s : Finset E) {n : ℕ} (hn : #s ≤ n)
    (hout : ∀ g e, e ∉ s → ∀ y, σ g e y = y)
    (hin : ∀ e ∈ s, ∀ y, Bijective fun g ↦ σ g e y) :
    t ^ (n - 1) * ∑ g, ∑ x, weightedChange u F x (fun e ↦ σ g e (x e)) ≤
      n * ∑ e ∈ s, linkSquares u F e := by
  have hperm (g : G) (x : E → G) : (fun e ↦ σ g e (x e)) = partialPerm (σ g) s x := by
    funext i
    rw [partialPerm_apply]
    split
    · rfl
    · exact hout _ _ ‹_› _
  have hb := sum_le_sum (s := univ) fun g _ ↦ partialPerm_bound hu F ht h (σ g) s
  rw [← mul_sum, ← mul_sum, sum_comm (s := (univ : Finset G)) (t := s)] at hb
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one ht ht1 (Nat.sub_le_sub_right hn 1))
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ weightedChange_nonneg hu F _ _)) ?_
  simp only [hperm]
  refine hb.trans ?_
  apply mul_le_mul (Nat.cast_le.mpr hn) _ (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
    sum_nonneg fun _ _ ↦ weightedChange_nonneg hu F _ _) (by positivity)
  refine le_of_eq (sum_congr rfl fun e he ↦ ?_)
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ Equiv.sum_comp (Equiv.ofBijective _ (hin e he (x e)))
    fun y ↦ weightedChange u F x (update x e y)

/-- A lower bound on ratios of a positive eigenfunction after changing one link.
Here `q` is the number of possible values and `D` bounds one-link oscillations. -/
def linkRatio (q : ℕ) (a D : ℝ) : ℝ := a / q / (a / q + D)

theorem linkRatio_pos {q : ℕ} (hq : 0 < q) {a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D) :
    0 < linkRatio q a D := by unfold linkRatio; positivity

theorem linkRatio_le_one {q : ℕ} (hq : 0 < q) {a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D) :
    linkRatio q a D ≤ 1 :=
  (div_le_one (by positivity)).mpr (le_add_of_nonneg_right hD)

theorem IsTop.linkRatio_mul_le [Nonempty G] {a D l : ℝ} {U : (E → G) → ℝ}
    (hu : IsTop a U l u) (ha : 0 < a) (hD : 0 ≤ D)
    (hU : ∀ x e y, U (update x e y) - U x ≤ D) (x : E → G) (e : E) (y : G) :
    linkRatio (Fintype.card G) a D * u (update x e y) ≤ u x := by
  unfold linkRatio
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (u x)]
  have he (w) : l * u w ≤ op a U u w ∧ op a U u w ≤ (l + 0) * u w :=
    ⟨(hu.op_eq w).ge, by rw [add_zero]; exact (hu.op_eq w).le⟩
  simpa only [add_zero] using harnack_update ha hU hu.pos he x e y

end LGT.LinkPotential

end
