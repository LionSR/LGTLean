/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.LoopOperator
import LGTLean.Realization.SignExtension

/-!
# The operators of a link of `G × ℤ₂` from those of `G`

The link space of `G × ℤ₂` in the representation `D'(g, s) = s D(g)` is that of `G` times a qubit
(`LGTLean/Realization/SignExtension.lean`): `s^ε f(g)` with `ε ∈ {0, 1}`
(`LGT.RepFunctions.signEmb`). An operator `A'` of the enlarged link **covers** `A` with the shift
`δ` (`LGT.RepFunctions.IsSignCover`) if it maps `s^ε f` to `s^(ε + δ) A f`. The entries of the link
variable and of its inverse cover those of `G` with the shift one, and the translations by `(g, 1)`
those by `g` without a shift. The translation by `(1, -1)` is the sign `(-1)^ε`.

So the properties of the link variable and of the translations that are used for the estimates carry
over to the basis `b_k(g) s^ε`: the link variable is unitary and raises the height, a function of
`k`, by at most one (`LGT.RepFunctions.isUnitaryLink_signBasis`), and the translations are unitary
(`LGT.RepFunctions.isAdjoint_leftHom_signBasis`) and preserve every function of `k` that those of
`G` preserve (`LGT.RepFunctions.eq_of_translate_signBasis`).
-/

open Matrix ManyBody

noncomputable section

namespace LGT

namespace RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  (h : HasSign D)

/-- **The states `s^ε f(g)`** of the enlarged link. -/
def signEmb (ε : Bool) : Space D →ₗ[ℂ] Space (z2Rep D) :=
  (Algebra.lmul ℂ (Space (z2Rep D)) (if ε then signFun h else 1)) ∘ₗ (liftFun h).toLinearMap

theorem signEmb_apply (ε : Bool) (f : Space D) (x : G × ℤˣ) :
    (signEmb h ε f).val x = (if ε then ((x.2 : ℤ) : ℂ) else 1) * f.val x.1 := by
  change ((if ε then signFun h else 1) * liftFun h f).val x = _
  rw [mul_apply]
  cases ε <;> rfl

variable {κ : Type*} (b : Module.Basis κ ℂ (Space D))

theorem signEmb_basis (ε : Bool) (k : κ) : signEmb h ε (b k) = signBasis h b (k, ε) :=
  ext fun x ↦ by rw [signEmb_apply, signBasis_apply]

theorem signBasis_repr_signEmb (ε : Bool) (f : Space D) (l : κ) (ε' : Bool) :
    (signBasis h b).repr (signEmb h ε f) (l, ε') = if ε' = ε then b.repr f l else 0 :=
  signBasis_repr h b (signEmb_apply h ε f) l ε'

/-- **`A'` covers `A` with the shift `δ`**: it maps `s^ε f` to `s^(ε + δ) A f`. -/
def IsSignCover (A' : Module.End ℂ (Space (z2Rep D))) (A : Module.End ℂ (Space D)) (δ : Bool) :
    Prop :=
  ∀ ε f, A' (signEmb h ε f) = signEmb h (xor ε δ) (A f)

variable {h b}

namespace IsSignCover

variable {A' B' : Module.End ℂ (Space (z2Rep D))} {A B : Module.End ℂ (Space D)} {δ : Bool}

theorem repr (hA : IsSignCover h A' A δ) (k l : κ) (ε ε' : Bool) :
    (signBasis h b).repr (A' (signBasis h b (k, ε))) (l, ε') =
      if ε' = xor ε δ then b.repr (A (b k)) l else 0 := by
  rw [← signEmb_basis, hA, signBasis_repr_signEmb]

theorem isAdjoint (hA : IsSignCover h A' A δ) (hB : IsSignCover h B' B δ)
    (hAB : IsAdjoint b A B) : IsAdjoint (signBasis h b) A' B' :=
  isAdjoint_iff.2 fun ⟨k, ε⟩ ⟨l, ε'⟩ ↦ by
    rw [hA.repr, hB.repr, ← isAdjoint_iff.1 hAB]
    have h1 : ε' = xor ε δ ↔ ε = xor ε' δ := by cases ε <;> cases ε' <;> cases δ <;> decide
    by_cases h2 : ε' = xor ε δ
    · rw [ite_eq_left h2, ite_eq_left (h1.1 h2)]
    · rw [ite_eq_right h2, ite_eq_right (mt h1.2 h2), star_zero]

theorem raisesBy {f : κ → ℕ} {j : ℕ} (hA : IsSignCover h A' A δ) (hf : RaisesBy b f j A) :
    RaisesBy (signBasis h b) (fun x ↦ f x.1) j A' := by
  rintro ⟨k, ε⟩ ⟨l, ε'⟩ h0
  rw [hA.repr] at h0
  exact hf k l (ite_ne_right_iff.1 h0).2

end IsSignCover

variable (h)

theorem sign_ite_mul (ε : Bool) (s : ℤˣ) :
    ((s : ℤ) : ℂ) * (if ε then ((s : ℤ) : ℂ) else 1) = if !ε then ((s : ℤ) : ℂ) else 1 := by
  cases ε
  · exact mul_one _
  · exact unitSign_mul_self s

/-- The link variable covers that of `G`, with the shift one. -/
theorem isSignCover_linkU (i j : n) :
    IsSignCover h (linkU (z2Rep D) i j) (linkU D i j) true := fun ε f ↦ ext fun x ↦ by
  rw [linkU_apply, linkU_apply, mul_apply, signEmb_apply, signEmb_apply, mul_apply, coeff_apply,
    coeff_apply, z2Rep_apply, Bool.xor_true, ← sign_ite_mul]
  ring

/-- The inverse of the link variable covers that of `G`, with the shift one. -/
theorem isSignCover_linkUrev (i j : n) :
    IsSignCover h (linkUrev (z2Rep D) i j) (linkUrev D i j) true := fun ε f ↦ ext fun x ↦ by
  change (coeffInv (z2Rep D) i j * _).val x = (signEmb h _ (coeffInv D i j * f)).val x
  rw [mul_apply, signEmb_apply, signEmb_apply, mul_apply, coeffInv_apply, coeffInv_apply,
    z2Rep_apply, Bool.xor_true, ← sign_ite_mul, Prod.snd_inv, Prod.fst_inv,
    Int.units_inv_eq_self]
  ring

/-- The multiplication by the sign is the shift by one. -/
theorem isSignCover_signFun :
    IsSignCover h (Algebra.lmul ℂ (Space (z2Rep D)) (signFun h)) 1 true := fun ε f ↦ ext fun x ↦ by
  change (signFun h * _).val x = _
  rw [mul_apply, signEmb_apply, signEmb_apply, signFun_apply, Bool.xor_true, ← sign_ite_mul,
    mul_assoc]
  rfl

theorem isSignCover_leftHom (g : G) :
    IsSignCover h (leftHom (z2Rep D) (g, 1)) (leftHom D g) false := fun ε f ↦ ext fun x ↦ by
  change (signEmb h ε f).val ((g, 1)⁻¹ * x) = _
  rw [signEmb_apply, signEmb_apply, Bool.xor_false]
  simp only [Prod.inv_mk, inv_one, Prod.snd_mul, one_mul, Prod.fst_mul]
  rfl

theorem isSignCover_rightHom (g : G) :
    IsSignCover h (rightHom (z2Rep D) (g, 1)) (rightHom D g) false := fun ε f ↦ ext fun x ↦ by
  change (signEmb h ε f).val (x * (g, 1)) = _
  rw [signEmb_apply, signEmb_apply, Bool.xor_false]
  simp only [Prod.snd_mul, mul_one, Prod.fst_mul]
  rfl

/-- The right translation by `(1, -1)` is the left one. -/
theorem rightHom_neg_one : rightHom (z2Rep D) (1, -1) = leftHom (z2Rep D) (1, -1) :=
  LinearMap.ext fun f ↦ ext fun x ↦ by
    change f.val (x * (1, -1)) = f.val ((1, -1)⁻¹ * x)
    exact congrArg f.val (Prod.ext (by simp) (by simp [mul_comm]))

variable (b)

/-- The parity of the enlarged link is self-adjoint. -/
theorem isAdjoint_leftHom_neg_one : IsAdjoint (signBasis h b) (leftHom (z2Rep D) (1, -1))
    (leftHom (z2Rep D) (1, -1)) := by
  classical
  refine isAdjoint_iff.2 fun ⟨k, ε⟩ ⟨l, ε'⟩ ↦ ?_
  rw [leftHom_signBasis, leftHom_signBasis, map_smul, map_smul, Finsupp.smul_apply,
    Finsupp.smul_apply, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply,
    Finsupp.single_apply]
  by_cases h1 : (k, ε) = (l, ε')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h1
    cases ε <;> simp
  · simp [h1, Ne.symm h1]

theorem eq_mul_sign (x : G × ℤˣ) : x = (x.1, 1) ∨ x = (x.1, 1) * (1, -1) := by
  obtain ⟨g, s⟩ := x
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact .inl rfl
  · exact .inr (by simp)

theorem commute_sign (g : G) : Commute ((g, 1) : G × ℤˣ) (1, -1) := by
  change _ * _ = _ * _
  simp

variable {b} in
/-- **The left translations are unitary** in the basis `b_k(g) s^ε`. -/
theorem isAdjoint_leftHom_signBasis (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
    (x : G × ℤˣ) :
    IsAdjoint (signBasis h b) (leftHom (z2Rep D) x) (leftHom (z2Rep D) x⁻¹) := by
  have h1 := (isSignCover_leftHom h x.1).isAdjoint (isSignCover_leftHom h x.1⁻¹) (hl x.1)
  rcases eq_mul_sign x with hx | hx <;> rw [hx]
  · simpa using h1
  · rw [map_mul]
    have h2 := h1.mul (isAdjoint_leftHom_neg_one h b)
    rw [← map_mul (leftHom (z2Rep D)) (1, -1)] at h2
    simpa using h2

variable {b} in
/-- **The right translations are unitary** in the basis `b_k(g) s^ε`. -/
theorem isAdjoint_rightHom_signBasis (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (x : G × ℤˣ) :
    IsAdjoint (signBasis h b) (rightHom (z2Rep D) x) (rightHom (z2Rep D) x⁻¹) := by
  have h1 := (isSignCover_rightHom h x.1).isAdjoint (isSignCover_rightHom h x.1⁻¹) (hr x.1)
  have h3 : IsAdjoint (signBasis h b) (rightHom (z2Rep D) (1, -1))
      (rightHom (z2Rep D) (1, -1)) := by
    rw [rightHom_neg_one]
    exact isAdjoint_leftHom_neg_one h b
  rcases eq_mul_sign x with hx | hx <;> rw [hx]
  · simpa using h1
  · rw [map_mul]
    have h2 := h1.mul h3
    rw [← map_mul (rightHom (z2Rep D)) (1, -1)] at h2
    simpa using h2

variable {b} in
/-- **The translations preserve a function of `k`** if those of `G` do. -/
theorem eq_of_translate_signBasis {Y : Type*} {ev : κ → Y}
    (hev : ∀ g g' k l, b.repr ((leftHom D g * rightHom D g') (b l)) k ≠ 0 → ev k = ev l)
    (x x' : G × ℤˣ) (k l : κ × Bool)
    (h0 : (signBasis h b).repr ((leftHom (z2Rep D) x * rightHom (z2Rep D) x')
      (signBasis h b l)) k ≠ 0) : ev k.1 = ev l.1 := by
  obtain ⟨l, ε⟩ := l
  obtain ⟨k, ε'⟩ := k
  -- the parity only multiplies by a sign
  have hs : ∀ (x x' : G × ℤˣ), ∃ r : ℂ, (leftHom (z2Rep D) x * rightHom (z2Rep D) x')
      (signBasis h b (l, ε)) = r • (leftHom (z2Rep D) (x.1, 1) * rightHom (z2Rep D) (x'.1, 1))
        (signBasis h b (l, ε)) := by
    have hr0 : ∀ x' : G × ℤˣ, ∃ r : ℂ, rightHom (z2Rep D) x' (signBasis h b (l, ε)) =
        r • rightHom (z2Rep D) (x'.1, 1) (signBasis h b (l, ε)) := fun x' ↦ by
      rcases eq_mul_sign x' with hx | hx
      · exact ⟨1, by rw [one_smul, ← hx]⟩
      · refine ⟨if ε then -1 else 1, ?_⟩
        conv_lhs => rw [hx]
        rw [map_mul, mul_apply_eq_comp, rightHom_neg_one, leftHom_signBasis, map_smul]
    intro x x'
    obtain ⟨r', hr'⟩ := hr0 x'
    rcases eq_mul_sign x with hx | hx
    · refine ⟨r', ?_⟩
      rw [mul_apply_eq_comp, hr', map_smul, ← hx]
      rfl
    · refine ⟨r' * if ε then -1 else 1, ?_⟩
      have h1 : leftHom (z2Rep D) x * rightHom (z2Rep D) (x'.1, 1) =
          leftHom (z2Rep D) (x.1, 1) * rightHom (z2Rep D) (x'.1, 1) *
            leftHom (z2Rep D) (1, -1) := by
        conv_lhs => rw [hx]
        rw [map_mul, mul_assoc, (commute_leftHom_rightHom _ _).eq, ← mul_assoc]
      rw [mul_apply_eq_comp, hr', map_smul, ← mul_apply_eq_comp, h1, mul_apply_eq_comp,
        leftHom_signBasis, map_smul, smul_smul]
  obtain ⟨r, hr⟩ := hs x x'
  rw [hr, map_smul, Finsupp.smul_apply] at h0
  have h2 := right_ne_zero_of_smul h0
  have h3 : IsSignCover h (leftHom (z2Rep D) (x.1, 1) * rightHom (z2Rep D) (x'.1, 1))
      (leftHom D x.1 * rightHom D x'.1) false := fun ε f ↦ by
    rw [mul_apply_eq_comp, isSignCover_rightHom h, isSignCover_leftHom h]
    simp only [Bool.xor_false]
    rfl
  rw [h3.repr] at h2
  exact hev _ _ _ _ (ite_ne_right_iff.1 h2).2

variable {b} in
/-- **The link variable of the enlarged theory is unitary** and raises the height by at most one. -/
theorem isUnitaryLink_signBasis {f : κ → ℕ} (hU : IsUnitaryLink b f (linkU D) (linkUrev D)) :
    IsUnitaryLink (signBasis h b) (fun x ↦ f x.1) (linkU (z2Rep D)) (linkUrev (z2Rep D)) where
  isAdjoint i j := (isSignCover_linkU h i j).isAdjoint (isSignCover_linkUrev h j i)
    (hU.isAdjoint i j)
  mul_inv := linkU_mul_linkUrev _
  inv_mul := linkUrev_mul_linkU _
  raisesBy i j := (isSignCover_linkU h i j).raisesBy (hU.raisesBy i j)
  raisesBy_inv i j := (isSignCover_linkUrev h i j).raisesBy (hU.raisesBy_inv i j)

end RepFunctions

end LGT

end
