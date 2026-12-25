/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Z2Extension
import LGTLean.Realization.RepresentativeFunctions

/-!
# The link space of `G × ℤ₂`

For the auxiliary `ℤ₂` gauge field of `LGTLean/Gauge/Z2Extension.lean` the gauge group is `G × ℤ₂`
with the representation `D'(g, s) = s D(g)`. This file describes the representative functions of
`D'`, the states of a link of the enlarged theory, by those of `D`. Suppose that the sign
`σ(g, s) = s` is a representative function of `D'` (`LGT.RepFunctions.HasSign`). This holds for
`SU(N)` with odd `N`, since `det D' = s^N` (`LGT.RepFunctions.hasSign_of_det`); if some `z` in `G`
has `D(z) = -1`, it fails, and there the extension is not needed.

Then every representative function of `D'` is `f₀(g) + s f₁(g)` in one way, with `f₀`, `f₁`
representative functions of `D` (`LGT.RepFunctions.signEquiv`): the link space is that of `G` times
a qubit. A basis `b` of the link space of `G` gives the basis `b_k(g) s^ε`, `ε ∈ {0, 1}`
(`LGT.RepFunctions.signBasis`). The parity, the translation by `(1, -1)`, has the eigenvalue
`(-1)^ε` on it (`LGT.RepFunctions.leftHom_signBasis`), and the link variable of the enlarged theory
is that of `G` and changes `ε` (`LGT.RepFunctions.coeff_mul_signBasis`).
-/

open Matrix

noncomputable section

namespace LGT

namespace RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}

theorem z2Rep_apply (D : G →* Matrix n n ℂ) (x : G × ℤˣ) (a b : n) :
    z2Rep D x a b = ((x.2 : ℤ) : ℂ) * D x.1 a b := by
  rw [z2Rep, auxRep_apply, z2Char_apply, Matrix.smul_apply, smul_eq_mul]

theorem sign_mul_self (s : ℤˣ) : ((s : ℤ) : ℂ) * ((s : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num

theorem sign_inv (s : ℤˣ) : (((s⁻¹ : ℤˣ) : ℤ) : ℂ) = ((s : ℤ) : ℂ) := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num

variable (D) in
/-- The sign `(g, s) ↦ s` is a representative function of `D'(g, s) = s D(g)`. -/
def HasSign : Prop :=
  (fun x : G × ℤˣ ↦ ((x.2 : ℤ) : ℂ)) ∈ functions (z2Rep D)

/-- **The sign is a representative function if `det D = 1` and the size of the matrices is odd**, as
for `SU(3)`: it is the determinant of `D'`. -/
theorem hasSign_of_det (hD : ∀ g, (D g).det = 1) (hn : Odd (Fintype.card n)) : HasSign D := by
  have h1 : (fun x : G × ℤˣ ↦ ((x.2 : ℤ) : ℂ)) =
      ((Matrix.of fun a b ↦ coeff (z2Rep D) a b).det : Space (z2Rep D)).val := by
    funext x
    have h2 := (eval (D := z2Rep D) x).map_det (Matrix.of fun a b ↦ coeff (z2Rep D) a b)
    rw [eval_apply] at h2
    rw [h2]
    have h3 : (eval (D := z2Rep D) x).mapMatrix (Matrix.of fun a b ↦ coeff (z2Rep D) a b) =
        ((x.2 : ℤ) : ℂ) • D x.1 := by
      ext a b
      exact z2Rep_apply D x a b
    rw [h3, Matrix.det_smul, hD, mul_one]
    obtain ⟨k, hk⟩ := hn
    rw [hk, pow_succ, pow_mul, sq, sign_mul_self, one_pow, one_mul]
  rw [HasSign, h1]
  exact Subtype.property _

section Sign

variable (h : HasSign D)

/-- The sign as an element of the link space. -/
def signFun : Space (z2Rep D) :=
  ⟨_, h⟩

theorem signFun_apply (x : G × ℤˣ) : (signFun h).val x = ((x.2 : ℤ) : ℂ) :=
  rfl

/-- A representative function of `G` as a function on `G × ℤ₂`. -/
def liftFun : Space D →ₐ[ℂ] Space (z2Rep D) :=
  AlgHom.codRestrict ((AlgHom.pi fun x : G × ℤˣ ↦ Pi.evalAlgHom ℂ (fun _ : G ↦ ℂ) x.1).comp
    (functions D).val) (functions (z2Rep D))
    (induction (fun a b ↦ by
        have h1 : ((AlgHom.pi fun x : G × ℤˣ ↦ Pi.evalAlgHom ℂ (fun _ : G ↦ ℂ) x.1).comp
            (functions D).val) (coeff D a b) = (signFun h * coeff (z2Rep D) a b).val := by
          funext x
          rw [mul_apply, signFun_apply, coeff_apply, z2Rep_apply, ← mul_assoc, sign_mul_self,
            one_mul]
          rfl
        rw [h1]
        exact Subtype.property _)
      (fun a b ↦ by
        have h1 : ((AlgHom.pi fun x : G × ℤˣ ↦ Pi.evalAlgHom ℂ (fun _ : G ↦ ℂ) x.1).comp
            (functions D).val) (coeffInv D a b) = (signFun h * coeffInv (z2Rep D) a b).val := by
          funext x
          rw [mul_apply, signFun_apply, coeffInv_apply, z2Rep_apply, Prod.snd_inv, sign_inv,
            ← mul_assoc, sign_mul_self, one_mul]
          rfl
        rw [h1]
        exact Subtype.property _)
      (fun r ↦ (functions (z2Rep D)).algebraMap_mem r)
      (fun f f' hf hf' ↦ by
        rw [map_add]
        exact add_mem hf hf')
      fun f f' hf hf' ↦ by
        rw [map_mul]
        exact mul_mem hf hf')

@[simp]
theorem liftFun_apply (f : Space D) (x : G × ℤˣ) : (liftFun h f).val x = f.val x.1 :=
  rfl

/-- The restriction of a representative function of `D'` to one value of the sign. -/
def restrictFun (s : ℤˣ) : Space (z2Rep D) →ₐ[ℂ] Space D :=
  AlgHom.codRestrict ((AlgHom.pi fun g : G ↦ Pi.evalAlgHom ℂ (fun _ : G × ℤˣ ↦ ℂ) (g, s)).comp
    (functions (z2Rep D)).val) (functions D)
    (induction (fun a b ↦ by
        have h1 : ((AlgHom.pi fun g : G ↦ Pi.evalAlgHom ℂ (fun _ : G × ℤˣ ↦ ℂ) (g, s)).comp
            (functions (z2Rep D)).val) (coeff (z2Rep D) a b) =
              (((s : ℤ) : ℂ) • coeff D a b).val := by
          funext g
          exact z2Rep_apply D (g, s) a b
        rw [h1]
        exact Subtype.property _)
      (fun a b ↦ by
        have h1 : ((AlgHom.pi fun g : G ↦ Pi.evalAlgHom ℂ (fun _ : G × ℤˣ ↦ ℂ) (g, s)).comp
            (functions (z2Rep D)).val) (coeffInv (z2Rep D) a b) =
              (((s : ℤ) : ℂ) • coeffInv D a b).val := by
          funext g
          rw [smul_apply, coeffInv_apply, ← sign_inv s]
          exact z2Rep_apply D (g, s)⁻¹ a b
        rw [h1]
        exact Subtype.property _)
      (fun r ↦ (functions D).algebraMap_mem r)
      (fun f f' hf hf' ↦ by
        rw [map_add]
        exact add_mem hf hf')
      fun f f' hf hf' ↦ by
        rw [map_mul]
        exact mul_mem hf hf')

@[simp]
theorem restrictFun_apply (s : ℤˣ) (f : Space (z2Rep D)) (g : G) :
    (restrictFun s f).val g = f.val (g, s) :=
  rfl

/-- **The representative functions of `D'` are `f₀(g) + s f₁(g)`**, in one way. -/
def signEquiv : (Space D × Space D) ≃ₗ[ℂ] Space (z2Rep D) where
  toFun p := liftFun h p.1 + signFun h * liftFun h p.2
  map_add' p q := by
    rw [Prod.fst_add, Prod.snd_add, map_add, map_add, mul_add]
    abel
  map_smul' r p := by
    rw [Prod.smul_fst, Prod.smul_snd, map_smul, map_smul, mul_smul_comm, RingHom.id_apply, smul_add]
  invFun f := ((1 / 2 : ℂ) • (restrictFun 1 f + restrictFun (-1) f),
    (1 / 2 : ℂ) • (restrictFun 1 f - restrictFun (-1) f))
  left_inv p := by
    refine Prod.ext (ext fun g ↦ ?_) (ext fun g ↦ ?_)
    · change (1 / 2 : ℂ) * ((p.1.val g + ((1 : ℤˣ) : ℤ) * p.2.val g) +
        (p.1.val g + ((-1 : ℤˣ) : ℤ) * p.2.val g)) = _
      push_cast
      ring
    · change (1 / 2 : ℂ) * ((p.1.val g + ((1 : ℤˣ) : ℤ) * p.2.val g) -
        (p.1.val g + ((-1 : ℤˣ) : ℤ) * p.2.val g)) = _
      push_cast
      ring
  right_inv f := by
    refine ext fun x ↦ ?_
    obtain ⟨g, s⟩ := x
    change (1 / 2 : ℂ) * (f.val (g, 1) + f.val (g, -1)) +
      ((s : ℤ) : ℂ) * ((1 / 2 : ℂ) * (f.val (g, 1) - f.val (g, -1))) = _
    rcases Int.units_eq_one_or s with rfl | rfl
    · push_cast
      ring
    · push_cast
      ring

theorem signEquiv_apply (p : Space D × Space D) (x : G × ℤˣ) :
    (signEquiv h p).val x = p.1.val x.1 + ((x.2 : ℤ) : ℂ) * p.2.val x.1 :=
  rfl

variable {κ : Type*} (b : Module.Basis κ ℂ (Space D))

/-- **The basis `b_k(g) s^ε`** of the link space of `G × ℤ₂`. -/
def signBasis : Module.Basis (κ × Bool) ℂ (Space (z2Rep D)) :=
  ((b.prod b).map (signEquiv h)).reindex
    ((Equiv.boolProdEquivSum κ).symm.trans (Equiv.prodComm Bool κ))

theorem signBasis_apply (k : κ) (ε : Bool) (x : G × ℤˣ) :
    (signBasis h b (k, ε)).val x = (if ε then ((x.2 : ℤ) : ℂ) else 1) * (b k).val x.1 := by
  rw [signBasis, Module.Basis.reindex_apply, Module.Basis.map_apply, signEquiv_apply]
  cases ε <;> simp [Equiv.boolProdEquivSum]

/-- The function `f(g) s^ε` in terms of its values. -/
theorem eq_of_forall_sign {F : Space (z2Rep D)} {f : Space D} {ε : Bool}
    (hF : ∀ x, F.val x = (if ε then ((x.2 : ℤ) : ℂ) else 1) * f.val x.1) :
    F = signEquiv h (if ε then (0, f) else (f, 0)) := by
  refine ext fun x ↦ ?_
  rw [hF, signEquiv_apply]
  cases ε
  · change 1 * f.val x.1 = f.val x.1 + ((x.2 : ℤ) : ℂ) * 0
    ring
  · change ((x.2 : ℤ) : ℂ) * f.val x.1 = 0 + ((x.2 : ℤ) : ℂ) * f.val x.1
    ring

/-- The coefficients of `f(g) s^ε` in the basis of the link space of `G × ℤ₂`. -/
theorem signBasis_repr {F : Space (z2Rep D)} {f : Space D} {ε : Bool}
    (hF : ∀ x, F.val x = (if ε then ((x.2 : ℤ) : ℂ) else 1) * f.val x.1) (l : κ) (ε' : Bool) :
    (signBasis h b).repr F (l, ε') = if ε' = ε then b.repr f l else 0 := by
  rw [eq_of_forall_sign h hF, signBasis, Module.Basis.repr_reindex_apply, Module.Basis.map_repr,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  cases ε <;> cases ε' <;> simp [Equiv.boolProdEquivSum]

/-- **The parity of a state of a link**: the translation by `(1, -1)` multiplies `b_k(g) s^ε` by
`(-1)^ε`. -/
theorem leftHom_signBasis (k : κ) (ε : Bool) :
    leftHom (z2Rep D) (1, -1) (signBasis h b (k, ε)) =
      (if ε then (-1 : ℂ) else 1) • signBasis h b (k, ε) := by
  refine ext fun x ↦ ?_
  rw [smul_apply, signBasis_apply]
  change (signBasis h b (k, ε)).val ((1, -1)⁻¹ * x) = _
  rw [signBasis_apply]
  cases ε
  · simp
  · simp

/-- **The link variable of the enlarged theory**, `s D(g)`, is that of `G` and changes `ε`: its
matrix elements between the states of the basis. -/
theorem coeff_mul_signBasis (i j : n) (k l : κ) (ε ε' : Bool) :
    (signBasis h b).repr (coeff (z2Rep D) i j * signBasis h b (k, ε)) (l, ε') =
      if ε' = !ε then b.repr (coeff D i j * b k) l else 0 := by
  refine signBasis_repr h b (ε := !ε) (fun x ↦ ?_) l ε'
  rw [mul_apply, mul_apply, signBasis_apply, coeff_apply, coeff_apply, z2Rep_apply]
  cases ε
  · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
    ring
  · simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false]
    linear_combination (D x.1 i j * (b k).val x.1) * sign_mul_self x.2

/-- **The multiplication by the sign**, the operator `Z` of the qubit, changes `ε` only. -/
theorem signFun_mul_signBasis (k : κ) (ε : Bool) :
    signFun h * signBasis h b (k, ε) = signBasis h b (k, !ε) := by
  refine ext fun x ↦ ?_
  rw [mul_apply, signBasis_apply, signBasis_apply, signFun_apply]
  cases ε
  · simp
  · simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false]
    linear_combination (b k).val x.1 * sign_mul_self x.2

end Sign

end RepFunctions

end LGT

end
