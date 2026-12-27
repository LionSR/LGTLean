/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.FermionNet

/-!
# The parts of an even operator of fermions, by the parities that they change

Let the states of the sites have parities `p`, and let `O` be an operator of the region `S`. For a
set `Q` of sites of `S` let `O_Q` be the part of `O` that changes the parity exactly at the sites of
`Q` (`LGT.ProductVacuum.parityPart`). Then

* `O = ∑_{Q ⊆ S} O_Q` (`LGT.ProductVacuum.sum_parityPart`), and `‖O_Q‖ ≤ ‖O‖`;
* `O_Q` is self-adjoint if `O` is, and commutes with every operator that commutes with `O` and with
  the parities of the sites;
* if `O` is an even operator of the fermions in `S`, strings included, then `O_Q` is zero for odd
  `|Q|`, and **the product of `O_Q` with the parities of the sites outside `S` that come after an
  odd number of sites of `Q` is an operator on the tensor factors of `S`**
  (`LGT.ProductVacuum.signOp_mul_parityPart_mem`): the strings of `O_Q` are this product.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody
open scoped lp

noncomputable section

namespace LGT

namespace ProductVacuum

variable {𝔼 κ : Type*} [Fintype 𝔼] [DecidableEq 𝔼] (p : 𝔼 → κ → ZMod 2)

/-- The parity of the sites of `A`, among finitely or infinitely many sites. -/
def parityOn {𝔼 κ : Type*} (p : 𝔼 → κ → ZMod 2) (A : Finset 𝔼) (x : 𝔼 → κ) : ZMod 2 :=
  ∑ e ∈ A, p e (x e)

/-- **The part of an operator that changes the parity exactly at the sites of `Q`**, among those of
`S`. -/
def parityPart (S Q : Finset 𝔼) (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  ∑ A ∈ S.powerset, ((2 : ℂ) ^ S.card)⁻¹ • (sign ((A ∩ Q).card : ZMod 2) •
    (signOp (parityOn p A) * O * signOp (parityOn p A)))

variable {p} {S Q : Finset 𝔼} {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem sign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sign (∑ i ∈ s, f i) = ∏ i ∈ s, sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, sign_add, ih]

/-- The matrix elements of the part. -/
theorem parityPart_apply (x y : 𝔼 → κ) : parityPart p S Q O (ketL2 y) x =
    if ∀ e ∈ S, p e (x e) = p e (y e) + (if e ∈ Q then 1 else 0) then O (ketL2 y) x else 0 := by
  have h1 : parityPart p S Q O (ketL2 y) x = (∑ A ∈ S.powerset, ((2 : ℂ) ^ S.card)⁻¹ *
      ∏ e ∈ A, sign ((if e ∈ Q then 1 else 0) + (p e (x e) + p e (y e)))) * O (ketL2 y) x := by
    rw [parityPart, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    change ((2 : ℂ) ^ S.card)⁻¹ * (sign _ * (signOp (parityOn p A) * O *
      signOp (parityOn p A)) (ketL2 y) x) = _
    rw [signOp_mul_mul_apply, ← sign_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      sign_add (∑ e ∈ A, if e ∈ Q then (1 : ZMod 2) else 0)]
    have h2 : (∑ e ∈ A, if e ∈ Q then (1 : ZMod 2) else 0) = ((A ∩ Q).card : ZMod 2) := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h2]
    simp only [parityOn]
    ring
  rw [h1, ← Finset.mul_sum, ← Finset.prod_one_add]
  have h3 (a b c : ZMod 2) : 1 + sign (c + (a + b)) = if a = b + c then 2 else 0 := by
    have key : ∀ a b c : ZMod 2, c + (a + b) = if a = b + c then 0 else 1 := by decide
    rw [key]
    split_ifs
    · rw [sign_zero]; norm_num
    · rw [sign_one]; norm_num
  simp only [h3]
  split_ifs with h
  · rw [Finset.prod_congr rfl fun e he ↦ ite_eq_left (h e he), Finset.prod_const,
      inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
  · push Not at h
    obtain ⟨e, he, hne⟩ := h
    rw [Finset.prod_eq_zero he (ite_eq_right hne), mul_zero, zero_mul]

/-- **An operator is the sum of its parts.** -/
theorem sum_parityPart : ∑ Q ∈ S.powerset, parityPart p S Q O = O := by
  refine ext_ketL2_apply fun x y ↦ ?_
  rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  simp only [parityPart_apply]
  have key : ∀ (a b : ZMod 2), a = b + (if a ≠ b then 1 else 0) := by decide
  rw [Finset.sum_eq_single (S.filter fun e ↦ p e (x e) ≠ p e (y e))]
  · rw [ite_eq_left]
    intro e he
    simp only [Finset.mem_filter, he, true_and]
    exact key _ _
  · intro Q hQ hne
    refine ite_eq_right fun h ↦ hne ?_
    ext e
    rw [Finset.mem_filter]
    have hz : ∀ (a b : ZMod 2) (q : Prop) [Decidable q], a = b + (if q then 1 else 0) →
        (q ↔ a ≠ b) := by
      intro a b q _ h1
      split_ifs at h1 with hq
      · refine iff_of_true hq fun h2 ↦ ?_
        rw [h2] at h1
        exact one_ne_zero (left_eq_add.1 h1)
      · exact iff_of_false hq (by simp [h1])
    exact ⟨fun he ↦ ⟨Finset.mem_powerset.1 hQ he,
      (hz _ _ _ (h e (Finset.mem_powerset.1 hQ he))).1 he⟩, fun he ↦ (hz _ _ _ (h e he.1)).2 he.2⟩
  · exact fun h ↦ absurd (Finset.mem_powerset.2 (Finset.filter_subset _ _)) h

theorem norm_signOp_le_one {X : Type*} (a : X → ZMod 2) : ‖signOp a‖ ≤ 1 := by
  have h1 : ‖signOp a‖ * ‖signOp a‖ ≤ 1 := by
    have h2 := (FluxTail.isSelfAdjoint_mulOp (fun x ↦ (-1 : ℝ) ^ (a x).val) 1
      fun _ ↦ abs_neg_one_pow_val _).star_eq
    have h3 := CStarRing.norm_star_mul_self (x := signOp a)
    rw [show star (signOp a) = signOp a from h2, signOp_mul_self] at h3
    exact h3.symm.trans_le ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg (signOp a)]

/-- **The norm of a part is at most that of the operator.** -/
theorem norm_parityPart_le : ‖parityPart p S Q O‖ ≤ ‖O‖ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (((2 : ℝ) ^ S.card)⁻¹ * ‖O‖)
    fun A _ ↦ ?_).trans ?_)
  · refine (norm_smul_le _ _).trans ?_
    have h1 : ‖((2 : ℂ) ^ S.card)⁻¹‖ = ((2 : ℝ) ^ S.card)⁻¹ := by simp
    rw [h1]
    refine mul_le_mul_of_nonneg_left ((norm_smul_le _ _).trans ?_) (by positivity)
    rw [norm_sign, one_mul]
    refine (norm_mul_le _ _).trans ((mul_le_mul (norm_mul_le _ _) (norm_signOp_le_one _)
      (norm_nonneg _) (by positivity)).trans ?_)
    rw [mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_signOp_le_one _)
  · rw [Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]

/-- The parts of a self-adjoint operator are self-adjoint. -/
theorem isSelfAdjoint_parityPart (hO : IsSelfAdjoint O) : IsSelfAdjoint (parityPart p S Q O) := by
  refine ext_ketL2_apply fun x y ↦ ?_
  have h1 : O (ketL2 y) x = star (O (ketL2 x) y) := by rw [← star_ketL2_apply, hO.star_eq]
  rw [star_ketL2_apply, parityPart_apply, parityPart_apply, h1]
  have hz : ∀ a b c : ZMod 2, a = b + c ↔ b = a + c := by decide
  by_cases h : ∀ e ∈ S, p e (x e) = p e (y e) + (if e ∈ Q then 1 else 0)
  · rw [ite_eq_left h, ite_eq_left fun e he ↦ (hz _ _ _).1 (h e he)]
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h fun e he ↦ (hz _ _ _).1 (h' e he)), star_zero]

/-- An operator that commutes with `O` and with the parities commutes with the parts of `O`. -/
theorem commute_parityPart {G : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hO : Commute G O)
    (hG : ∀ A : Finset 𝔼, Commute G (signOp (parityOn p A))) :
    Commute G (parityPart p S Q O) :=
  Commute.sum_right _ _ _ fun A _ ↦
    ((((hG A).mul_right hO).mul_right (hG A)).smul_right _).smul_right _

/-- The part does not change the states of the sites where the operator does not. -/
theorem apply_ne_zero_of_parityPart {x y : 𝔼 → κ} (h : parityPart p S Q O (ketL2 y) x ≠ 0) :
    O (ketL2 y) x ≠ 0 ∧ ∀ e ∈ S, p e (x e) = p e (y e) + (if e ∈ Q then 1 else 0) := by
  rw [parityPart_apply] at h
  split_ifs at h with h1
  · exact ⟨h, h1⟩
  · exact absurd rfl h

variable {r : 𝔼 → 𝔼 → Prop} [DecidableRel r]

/-- **The parts of an even operator that change an odd number of parities are zero.** -/
theorem parityPart_eq_zero_of_odd (hO : O ∈ fermionRegion p r S) (hQ : Q ⊆ S)
    (hodd : Odd Q.card) : parityPart p S Q O = 0 := by
  refine ext_ketL2_apply fun x y ↦ ?_
  by_contra h0
  obtain ⟨h1, h2⟩ := apply_ne_zero_of_parityPart h0
  have h3 := (mem_fermionRegion_iff.1 hO).2 x y h1
  have h4 : ∀ e ∉ S, x e = y e := fun e he ↦ by_contra fun hne ↦
    h1 ((mem_fermionRegion_iff.1 hO).1.1 x y ⟨e, he, hne⟩)
  rw [parity, parity, ← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S,
    Finset.sum_congr rfl fun e he ↦ h2 e he, Finset.sum_add_distrib,
    Finset.sum_congr (s₁ := Sᶜ) rfl fun e he ↦ by rw [h4 e (Finset.mem_compl.1 he)],
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hQ, Finset.sum_const,
    nsmul_eq_mul, mul_one, (ZMod.natCast_eq_one_iff_odd).2 hodd] at h3
  exact one_ne_zero (by linear_combination h3 : (1 : ZMod 2) = 0)

variable (r) in
/-- The sites outside `S` that come after an odd number of sites of `Q`. -/
def stringSites (S Q : Finset 𝔼) : Finset 𝔼 :=
  Sᶜ.filter fun e ↦ Odd (Q.filter fun e' ↦ r e' e).card

/-- **A part of an even operator times its string is an operator on the tensor factors.** -/
theorem signOp_mul_parityPart_mem (hO : O ∈ fermionRegion p r S) (hQ : Q ⊆ S) :
    signOp (parityOn p (stringSites r S Q)) * parityPart p S Q O ∈ (configNet 𝔼 κ).region S := by
  obtain ⟨⟨h1, h2⟩, -⟩ := mem_fermionRegion_iff.1 hO
  -- the string and the sign of the exchange
  have hstr {x y : 𝔼 → κ} (hxy : ∀ e ∉ S, x e = y e)
      (h : ∀ e ∈ S, p e (x e) = p e (y e) + (if e ∈ Q then 1 else 0)) :
      cutExponent p r S x + cutExponent p r S y = parityOn p (stringSites r S Q) x := by
    rw [cutExponent, pairExponent, pairExponent, ← Finset.sum_add_distrib, parityOn, stringSites,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [← hxy e (Finset.mem_compl.1 he), ← Finset.sum_add_distrib]
    have h3 : ∀ e' ∈ S, ((if r e' e then p e (x e) * p e' (x e') else 0) +
        if r e' e then p e (x e) * p e' (y e') else 0) =
          if r e' e ∧ e' ∈ Q then p e (x e) else 0 := fun e' he' ↦ by
      rw [h e' he']
      have hz : ∀ u v : ZMod 2, u * (v + 1) + u * v = u ∧ u * (v + 0) + u * v = 0 := by decide
      by_cases h4 : r e' e <;> by_cases h5 : e' ∈ Q <;> simp only [h4, h5, ite_true, ite_false,
        true_and, false_and, and_false, add_zero]
      · simpa using (hz _ _).1
      · simpa using (hz (p e (x e)) (p e' (y e'))).2
    rw [Finset.sum_congr rfl h3, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h6 : (S.filter fun e' ↦ r e' e ∧ e' ∈ Q) = Q.filter fun e' ↦ r e' e := by
      ext e'
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.2.2, h.2.1⟩, fun h ↦ ⟨hQ h.1, h.2, h.1⟩⟩
    rw [h6]
    split_ifs with h7
    · rw [(ZMod.natCast_eq_one_iff_odd).2 h7, one_mul]
    · rw [(ZMod.natCast_eq_zero_iff_even).2 (Nat.not_odd_iff_even.1 h7), zero_mul]
  have h3 (x y : 𝔼 → κ) : (signOp (parityOn p (stringSites r S Q)) * parityPart p S Q O)
      (ketL2 y) x = sign (parityOn p (stringSites r S Q) x) * parityPart p S Q O (ketL2 y) x :=
    signOp_apply _ _ x
  rw [mem_configNet_region_iff]
  simp only [h3, parityPart_apply]
  refine ⟨fun x y hxy ↦ by rw [h1 x y hxy, ite_self, mul_zero], fun x y x' y' hx hy hxy hxy' ↦ ?_⟩
  by_cases h4 : ∀ e ∈ S, p e (x e) = p e (y e) + (if e ∈ Q then 1 else 0)
  · have h5 : ∀ e ∈ S, p e (x' e) = p e (y' e) + (if e ∈ Q then 1 else 0) := fun e he ↦ by
      rw [← hx e he, ← hy e he, h4 e he]
    rw [ite_eq_left h4, ite_eq_left h5, ← hstr hxy h4, ← hstr hxy' h5]
    exact h2 x y x' y' hx hy hxy hxy'
  · rw [ite_eq_right h4, ite_eq_right fun h5 ↦ h4 fun e he ↦ by rw [hx e he, hy e he, h5 e he],
      mul_zero, mul_zero]

end ProductVacuum

end LGT

end
