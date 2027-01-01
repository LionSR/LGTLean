/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFockInner
import LGTLean.Realization.FermionNumber
import LGTLean.Realization.StaggeredFermion
import LGTLean.Rep.ChargeScreening
import LGTLean.Rep.PiKroneckerRepresentation

/-!
# Screening of a static quark by the fermions of one vertex

Let the fermions `ψ_a` of a vertex transform in a representation `D` of dimension `N ≥ 1` with
determinant one, such as the defining representation of `SU(N)`. A static quark, a charge in the
representation `D`, at this vertex is screened by the fermions in the sense of
`LGT.Matter.Screening`: they form a state with the transformation law of the state without the quark
(`LGT.FermionFock.quarkScreening`). The maps are

  `S₁ = Σ_a ψ_a n^{-1/2} ⊗ e_a` and `S₂ = S₁ |full⟩⟨empty|`,

where `n` is the number of fermions and `n^{-1/2} = 0` for `n = 0`. The first one gives the colour
of a fermion to the static quark. It vanishes on the empty vertex. There the second one is needed:
it fills the vertex, which does not change the transformation law because `det D(g) = 1`, and
removes one fermion. In physical terms, `N - 1` fermions form a baryon with the static quark. Since
`Σ_a ψ†_a ψ_a = n`, one has `S₁† S₁ + S₂† S₂ = 1`.

A static antiquark is screened in the same way, with `ψ†_a (N - n)^{-1/2}` and the full vertex in
place of the empty one (`LGT.FermionFock.antiquarkScreening`).

Not every representation can be screened by one vertex: on the empty vertex a charge `R` needs an
invariant vector in `Λ(ℂ^N) ⊗ R`, so that an irreducible `R` must be an exterior power of the
defining representation. For other charges, such as the symmetric square, more vertices are needed.
This is not treated here. Several quarks and antiquarks at one vertex are screened together, by
composition (`LGT.Matter.Screening.comp`).

## Main definitions

* `LGT.FermionFock.quarkScreening`, `LGT.FermionFock.antiquarkScreening`.
-/

open CliffordAlgebra Finset Matrix ManyBody
open scoped TensorProduct

noncomputable section

namespace LGT

/-- A matrix representation as a homomorphism to the operators on `ℂ^k`. -/
def Matter.matrixHom {G k : Type*} [Group G] [Fintype k] [DecidableEq k]
    (Q : G →* Matrix k k ℂ) : G →* Module.End ℂ (k → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix k k ℂ ≃ₐ[ℂ] Module.End ℂ (k → ℂ)).toRingEquiv.toMonoidHom.comp Q

theorem Matter.matrixHom_apply {G k : Type*} [Group G] [Fintype k] [DecidableEq k]
    (Q : G →* Matrix k k ℂ) (g : G) (w : k → ℂ) : Matter.matrixHom Q g w = Q g *ᵥ w :=
  rfl

namespace FermionFock

variable {n : Type*} [Fintype n] [LinearOrder n]

/-! ### Operators that depend on the number of fermions -/

/-- An operator that is diagonal in the occupation basis. -/
def diagonalOp (f : Finset n → ℂ) : Module.End ℂ (Fock n) :=
  (basis n).constr ℂ fun s ↦ f s • basis n s

@[simp]
theorem diagonalOp_basis (f : Finset n → ℂ) (s : Finset n) :
    diagonalOp f (basis n s) = f s • basis n s :=
  (basis n).constr_basis ℂ _ s

/-- The operator `|s₁⟩⟨s₀|`. -/
def swapOp (s₀ s₁ : Finset n) : Module.End ℂ (Fock n) :=
  (basis n).constr ℂ fun s ↦ if s = s₀ then basis n s₁ else 0

@[simp]
theorem swapOp_basis (s₀ s₁ s : Finset n) :
    swapOp s₀ s₁ (basis n s) = if s = s₀ then basis n s₁ else 0 :=
  (basis n).constr_basis ℂ _ s

theorem swapOp_apply (s₀ s₁ : Finset n) (x : Fock n) :
    swapOp s₀ s₁ x = (basis n).repr x s₀ • basis n s₁ := by
  refine LinearMap.congr_fun (g := ((basis n).coord s₀).smulRight (basis n s₁))
    ((basis n).ext fun s ↦ ?_) x
  rw [swapOp_basis, LinearMap.smulRight_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]
  by_cases hs : s = s₀
  · simp [hs]
  · simp [hs, Ne.symm hs]

theorem repr_diagonalOp (f : Finset n → ℂ) (x : Fock n) (t : Finset n) :
    (basis n).repr (diagonalOp f x) t = f t * (basis n).repr x t := by
  refine LinearMap.congr_fun (f := (basis n).coord t ∘ₗ diagonalOp f)
    (g := f t • (basis n).coord t) ((basis n).ext fun s ↦ ?_) x
  simp only [LinearMap.comp_apply, diagonalOp_basis, LinearMap.smul_apply, map_smul,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  split_ifs with h
  · rw [h]
  · simp

theorem totalNumber_eq_diagonalOp : totalNumber n = diagonalOp fun s ↦ (s.card : ℂ) :=
  (basis n).ext fun s ↦ by rw [totalNumber_basis, diagonalOp_basis]

/-- An operator that commutes with the number of fermions has no matrix elements between states
with different numbers. -/
theorem repr_apply_basis_of_card_ne {A : Module.End ℂ (Fock n)} (hA : Commute (totalNumber n) A)
    {s t : Finset n} (h : s.card ≠ t.card) : (basis n).repr (A (basis n s)) t = 0 := by
  have h1 := LinearMap.congr_fun hA.eq (basis n s)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, totalNumber_basis, map_smul,
    totalNumber_eq_diagonalOp] at h1
  have h2 := congrArg (fun y ↦ (basis n).repr y t) h1
  simp only [repr_diagonalOp, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
  have h3 : ((t.card : ℂ) - s.card) * (basis n).repr (A (basis n s)) t = 0 := by
    rw [sub_mul, h2, sub_self]
  exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (by exact_mod_cast h.symm))

/-- An operator that commutes with the number of fermions commutes with the functions of it. -/
theorem commute_diagonalOp {A : Module.End ℂ (Fock n)} (hA : Commute (totalNumber n) A)
    {f : Finset n → ℂ} (hf : ∀ s t, s.card = t.card → f s = f t) : Commute A (diagonalOp f) := by
  refine (basis n).ext fun s ↦ (basis n).repr.injective (Finsupp.ext fun t ↦ ?_)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, diagonalOp_basis, map_smul, map_smul, repr_diagonalOp,
    Finsupp.smul_apply, smul_eq_mul]
  by_cases h : s.card = t.card
  · rw [hf s t h]
  · rw [repr_apply_basis_of_card_ne hA h, mul_zero, mul_zero]

/-- An operator that commutes with the number of fermions and multiplies `|s₀⟩` and `|s₁⟩` by the
same scalar commutes with `|s₁⟩⟨s₀|`, if `s₀` is the only set of its cardinality. -/
theorem commute_swapOp {A : Module.End ℂ (Fock n)} (hA : Commute (totalNumber n) A)
    {s₀ s₁ : Finset n} {c : ℂ} (h0 : A (basis n s₀) = c • basis n s₀)
    (h1 : A (basis n s₁) = c • basis n s₁) (hs : ∀ s : Finset n, s.card = s₀.card → s = s₀) :
    Commute A (swapOp s₀ s₁) := by
  refine (basis n).ext fun s ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, swapOp_basis, swapOp_apply]
  by_cases h : s = s₀
  · rw [ite_eq_left h, h1, h, h0, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · rw [ite_eq_right h, map_zero, repr_apply_basis_of_card_ne hA fun h' ↦ h (hs s h'), zero_smul]

theorem parity_eq_diagonalOp :
    (parity : Module.End ℂ (Fock n)) = diagonalOp fun s ↦ (-1) ^ s.card :=
  (basis n).ext fun s ↦ by
    rw [diagonalOp_basis]
    exact involute_basis s

/-! ### The transfer of a colour to a static charge -/

variable {G : Type*} [Group G] {D : G →* Matrix n n ℂ} {m : Matter D (Module.End ℂ (Fock n))}
  {Q : G →* Matrix n n ℂ} (O : n → Module.End ℂ (Fock n))

omit [LinearOrder n] in
/-- The map `x ↦ Σ_a O_a x ⊗ e_a`. -/
def colourTransfer [DecidableEq n] : Fock n →ₗ[ℂ] Fock n ⊗[ℂ] (n → ℂ) :=
  ∑ a, (TensorProduct.mk ℂ (Fock n) (n → ℂ)).flip (Pi.single a 1) ∘ₗ O a

theorem colourTransfer_apply (x : Fock n) :
    colourTransfer O x = ∑ a, O a x ⊗ₜ[ℂ] (Pi.single a 1 : n → ℂ) := by
  simp [colourTransfer]

theorem basisInner_colourTransfer (x y : Fock n) :
    basisInner ((basis n).tensorProduct (Pi.basisFun ℂ n)) (colourTransfer O x)
      (colourTransfer O y) = ∑ a, basisInner (basis n) (O a x) (O a y) := by
  have h : ∀ a b : n, basisInner (Pi.basisFun ℂ n) (Pi.single a 1) (Pi.single b 1) =
      if a = b then 1 else 0 := fun a b ↦ by
    rw [← Pi.basisFun_apply, ← Pi.basisFun_apply, basisInner_basis]
  simp only [colourTransfer_apply, map_sum, LinearMap.sum_apply, basisInner_tensorProduct_tmul, h,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable {O}

/-- If the operators `O_a` transform by the inverse of `Q`, the map is covariant. -/
theorem withStatic_charge_comp_colourTransfer {A : Matrix n n ℂ} {g : G} (hA : Q g * A = 1)
    (hO : ∀ a, (m.charge g : Module.End ℂ (Fock n)) * O a =
      ∑ b, A a b • (O b * (m.charge g : Module.End ℂ (Fock n)))) :
    ((m.withStatic (Matter.matrixHom Q)).charge g : Module.End ℂ (Fock n ⊗[ℂ] (n → ℂ))) ∘ₗ
        colourTransfer O = colourTransfer O ∘ₗ (m.charge g : Module.End ℂ (Fock n)) := by
  refine LinearMap.ext fun x ↦ ?_
  have h1 : ∀ a, (m.charge g : Module.End ℂ (Fock n)) (O a x) =
      ∑ b, A a b • O b ((m.charge g : Module.End ℂ (Fock n)) x) := fun a ↦ by
    have h := LinearMap.congr_fun (hO a) x
    simpa only [mul_apply_eq_comp, LinearMap.sum_apply, LinearMap.smul_apply] using h
  have h2 : ∀ b, ∑ a, A a b • (Q g *ᵥ Pi.single a 1) = (Pi.single b 1 : n → ℂ) := fun b ↦ by
    have h : ∑ a, A a b • (Q g *ᵥ Pi.single a 1) = Q g *ᵥ (A *ᵥ Pi.single b 1) := by
      rw [Matrix.mulVec_single_one, ← Matrix.mulVecLin_apply]
      conv_rhs => rw [← Finset.univ_sum_single (A.col b), map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.mulVecLin_apply, Matrix.col_apply, ← Matrix.mulVec_smul, ← Pi.single_smul,
        smul_eq_mul, mul_one]
    rw [h, Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, colourTransfer_apply, colourTransfer_apply,
    map_sum, Matter.coe_charge_withStatic]
  simp only [TensorProduct.map_tmul, Matter.matrixHom_apply, h1, TensorProduct.sum_tmul,
    ← TensorProduct.smul_tmul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← h2 b, TensorProduct.tmul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ (TensorProduct.tmul_smul _ _ _).symm

/-- The square root of the inverse of the weight, with the value `0` where the weight vanishes. -/
private def invSqrt (w : Finset n → ℝ) (s : Finset n) : ℂ :=
  ((√(w s))⁻¹ : ℝ)

omit [Fintype n] [LinearOrder n] in
private theorem invSqrt_mul (w : Finset n → ℝ) (s : Finset n) (hw : 0 ≤ w s) :
    star (invSqrt w s) * (invSqrt w s * (w s : ℂ)) = if w s = 0 then 0 else 1 := by
  rw [invSqrt, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  split_ifs with h
  · simp [h]
  · rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hw, inv_mul_cancel₀ h, Complex.ofReal_one]

/-- The inner product of the transferred states: the identity except on the state `|s₀⟩`. -/
private theorem basisInner_transfer {w : Finset n → ℝ} {s₀ : Finset n} (hw0 : ∀ s, 0 ≤ w s)
    (hw : ∀ s, w s = 0 ↔ s = s₀)
    (hinner : ∀ s t, ∑ a, basisInner (basis n) (O a (basis n s)) (O a (basis n t)) =
      if s = t then (w s : ℂ) else 0) (x y : Fock n) :
    ∑ a, basisInner (basis n) (O a (diagonalOp (invSqrt w) x)) (O a (diagonalOp (invSqrt w) y)) =
      basisInner (basis n) x (diagonalOp (fun s ↦ if s = s₀ then 0 else 1) y) := by
  have h : ∑ a, ((basisInner (basis n)).comp (O a ∘ₗ diagonalOp (invSqrt w))).compl₂
      (O a ∘ₗ diagonalOp (invSqrt w)) =
        (basisInner (basis n)).compl₂ (diagonalOp fun s ↦ if s = s₀ then 0 else 1) := by
    refine LinearMap.ext_basis (basis n) (basis n) fun s t ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
      diagonalOp_basis, map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, basisInner_basis,
      ← Finset.mul_sum, hinner, starRingEnd_apply]
    by_cases hst : s = t
    · subst hst
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, mul_left_comm, invSqrt_mul w s (hw0 s)]
      simp only [hw]
    · rw [ite_eq_right hst, ite_eq_right hst, mul_zero, mul_zero, mul_zero]
  have h6 := LinearMap.congr_fun (LinearMap.congr_fun h x) y
  simpa only [LinearMap.sum_apply, LinearMap.compl₂_apply, LinearMap.comp_apply] using h6

/-- The parity of the operator `|s₁⟩⟨s₀|`. -/
private theorem parity_comp_swapOp (s₀ s₁ : Finset n) :
    (parity : Module.End ℂ (Fock n)) ∘ₗ swapOp s₀ s₁ =
      signScalar ℂ ((-1) ^ (s₀.card + s₁.card)) • (swapOp s₀ s₁ ∘ₗ parity) := by
  refine (basis n).ext fun s ↦ ?_
  simp only [parity_eq_diagonalOp, LinearMap.comp_apply, LinearMap.smul_apply,
    diagonalOp_basis, map_smul, swapOp_basis]
  split_ifs with h
  · rw [diagonalOp_basis, smul_smul, h, signScalar, Units.val_pow_eq_pow_val, Units.val_neg,
      Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one, ← pow_add]
    congr 1
    rw [show s₀.card + s₁.card + s₀.card = s₁.card + 2 * s₀.card by ring, pow_add, pow_mul,
      neg_one_sq, one_pow, mul_one]
  · simp

/-- The parity of the transfer of a colour. -/
private theorem rTensor_parity_comp_colourTransfer (hodd : ∀ a, parity * O a = -(O a * parity))
    (f : Finset n → ℂ) :
    parity.rTensor (n → ℂ) ∘ₗ colourTransfer O ∘ₗ diagonalOp f =
      -(colourTransfer O ∘ₗ diagonalOp f ∘ₗ parity) := by
  refine LinearMap.ext fun x ↦ ?_
  have h := fun a ↦ LinearMap.congr_fun (hodd a) (diagonalOp f x)
  have h3 : (parity : Module.End ℂ (Fock n)) (diagonalOp f x) = diagonalOp f (parity x) := by
    refine LinearMap.congr_fun (f := parity ∘ₗ diagonalOp f) (g := diagonalOp f ∘ₗ parity)
      ((basis n).ext fun s ↦ ?_) x
    simp only [parity_eq_diagonalOp, LinearMap.comp_apply, diagonalOp_basis, map_smul]
    rw [smul_comm]
  simp only [mul_apply_eq_comp, LinearMap.neg_apply, h3] at h
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, colourTransfer_apply, map_sum,
    LinearMap.rTensor_tmul, h, TensorProduct.neg_tmul, Finset.sum_neg_distrib]

/-- **Screening from a colour transfer.** Let `O_a` be odd operators such that `Σ_a O_a† O_a = w` is
diagonal in the occupation basis, depends on the number of fermions only, and vanishes for one state
`|s₀⟩` only, and let `|s₁⟩` be another state with the same transformation law. Then the maps
`Σ_a O_a w^{-1/2} ⊗ e_a` and `Σ_a O_a w^{-1/2} |s₁⟩⟨s₀| ⊗ e_a` screen the charge `Q`. -/
def transferScreening (O : n → Module.End ℂ (Fock n)) (w : Finset n → ℝ) (s₀ s₁ : Finset n)
    (A : G → Matrix n n ℂ) (z : G → ℂ) (hw0 : ∀ s, 0 ≤ w s) (hw : ∀ s, w s = 0 ↔ s = s₀)
    (hcard : ∀ s t : Finset n, s.card = t.card → w s = w t) (h01 : s₁ ≠ s₀)
    (hinner : ∀ s t, ∑ a, basisInner (basis n) (O a (basis n s)) (O a (basis n t)) =
      if s = t then (w s : ℂ) else 0)
    (hodd : ∀ a, parity * O a = -(O a * parity)) (hA : ∀ g, Q g * A g = 1)
    (hO : ∀ g a, (m.charge g : Module.End ℂ (Fock n)) * O a =
      ∑ b, A g a b • (O b * (m.charge g : Module.End ℂ (Fock n))))
    (hN : ∀ g, Commute (totalNumber n) (m.charge g : Module.End ℂ (Fock n)))
    (h0 : ∀ g, (m.charge g : Module.End ℂ (Fock n)) (basis n s₀) = z g • basis n s₀)
    (h1 : ∀ g, (m.charge g : Module.End ℂ (Fock n)) (basis n s₁) = z g • basis n s₁) :
    m.Screening (basis n) parity (Pi.basisFun ℂ n) (Matter.matrixHom Q) where
  Index := Bool
  map i := colourTransfer O ∘ₗ diagonalOp (invSqrt w) ∘ₗ
    bif i then swapOp s₀ s₁ else 1
  sign i := bif i then -(-1) ^ (s₀.card + s₁.card) else -1
  equivariant i g := by
    have h2 : Commute (m.charge g : Module.End ℂ (Fock n))
        (diagonalOp (invSqrt w)) :=
      commute_diagonalOp (hN g) fun s t h ↦ by rw [invSqrt, invSqrt, hcard s t h]
    have h3 : Commute (m.charge g : Module.End ℂ (Fock n)) (bif i then swapOp s₀ s₁ else 1) := by
      cases i
      · exact Commute.one_right _
      · exact commute_swapOp (hN g) (h0 g) (h1 g) fun s hs ↦
          (hw s).1 ((hcard s s₀ hs).trans ((hw s₀).2 rfl))
    rw [← LinearMap.comp_assoc, withStatic_charge_comp_colourTransfer (hA g) (hO g),
      LinearMap.comp_assoc, LinearMap.comp_assoc]
    exact congrArg _ (h2.mul_right h3).eq
  string i := by
    have h2 := rTensor_parity_comp_colourTransfer hodd (invSqrt w)
    cases i
    · refine LinearMap.ext fun x ↦ ?_
      have h := LinearMap.congr_fun h2 x
      simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h
      simp [signScalar, h]
    · refine LinearMap.ext fun x ↦ ?_
      have h := LinearMap.congr_fun h2 (swapOp s₀ s₁ x)
      have h' := LinearMap.congr_fun (parity_comp_swapOp s₀ s₁) x
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply] at h h'
      simp only [Bool.cond_true, LinearMap.comp_apply, LinearMap.smul_apply]
      rw [h, h', map_smul, map_smul, ← neg_smul]
      congr 1
  sum_inner x y := by
    have h2 : (diagonalOp fun s ↦ if s = s₀ then 0 else 1) y =
        y - (basis n).repr y s₀ • basis n s₀ := by
      refine (basis n).repr.injective (Finsupp.ext fun t ↦ ?_)
      rw [repr_diagonalOp, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
        Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
      by_cases ht : t = s₀
      · simp [ht]
      · simp [ht, Ne.symm ht]
    simp only [Fintype.sum_bool, LinearMap.comp_apply, Bool.cond_true, Bool.cond_false,
      one_apply_eq_self, basisInner_colourTransfer, basisInner_transfer hw0 hw hinner]
    rw [h2, swapOp_apply, swapOp_apply, map_smul (diagonalOp _), diagonalOp_basis,
      ite_eq_right h01, one_smul]
    simp only [map_smulₛₗ, LinearMap.smul_apply, map_sub, basisInner_basis_right,
      starRingEnd_apply, RingHom.id_apply, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.single_eq_same, star_one]
    ring

/-! ### Quarks and antiquarks -/

variable (D)

theorem staggeredMatter_charge_of_det_eq_one (hD : ∀ g, (D g).det = 1) (N : ℕ) (g : G) :
    ((staggeredMatter D N).charge g : Module.End ℂ (Fock n)) = secondQ (D g) := by
  rw [staggeredMatter_charge, hD, one_pow, one_smul]

variable [Nonempty n] (hD : ∀ g, (D g).det = 1) (N : ℕ)

include hD

/-- **A static quark is screened by the fermions of its vertex**, if the determinant of the
representation is one. The maps are `Σ_a ψ_a n^{-1/2} ⊗ e_a` and the same after the vertex, if it is
empty, has been filled. -/
def quarkScreening : (staggeredMatter D N).Screening (basis n) parity (Pi.basisFun ℂ n)
    (Matter.matrixHom D) :=
  transferScreening c (fun s ↦ s.card) ∅ univ (fun g ↦ D g⁻¹) (fun _ ↦ 1)
    (fun s ↦ s.card.cast_nonneg) (fun s ↦ by simp) (fun s t h ↦ by rw [h])
    univ_nonempty.ne_empty
    (fun s t ↦ by
      simp only [inner_c]
      rw [← map_sum]
      have h : ∑ a, cdag a (c a (basis n t)) = totalNumber n (basis n t) := by
        simp [totalNumber, number]
      rw [h, totalNumber_basis, map_smul, basisInner_basis, smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs with hst
      · rw [hst, Complex.ofReal_natCast]
      · rfl)
    (isJWString_parity D).anticomm_ψ
    (fun g ↦ by rw [← map_mul, mul_inv_cancel, map_one])
    (fun g a ↦ by
      rw [staggeredMatter_charge_of_det_eq_one D hD,
        secondQ_mul_c (N := D g⁻¹) (by rw [← map_mul, inv_mul_cancel, map_one])]
      simp only [Finset.sum_mul, smul_mul_assoc])
    (fun g ↦ by
      rw [staggeredMatter_charge_of_det_eq_one D hD]
      exact commute_totalNumber_secondQ _)
    (fun g ↦ by
      rw [staggeredMatter_charge_of_det_eq_one D hD, basis_empty, secondQ_apply_one, one_smul])
    (fun g ↦ by
      rw [staggeredMatter_charge_of_det_eq_one D hD, secondQ_basis_univ, hD])

/-- **A static antiquark is screened by the fermions of its vertex**, if the determinant of the
representation is one. The maps are `Σ_a ψ†_a (N - n)^{-1/2} ⊗ e_a` and the same after the vertex,
if it is full, has been emptied. -/
def antiquarkScreening : (staggeredMatter D N).Screening (basis n) parity (Pi.basisFun ℂ n)
    (Matter.matrixHom (dualHom D)) :=
  transferScreening cdag (fun s ↦ Fintype.card n - s.card) univ ∅ (fun g ↦ (D g)ᵀ) (fun _ ↦ 1)
    (fun s ↦ sub_nonneg.2 (by exact_mod_cast s.card_le_univ))
    (fun s ↦ by
      rw [sub_eq_zero, Nat.cast_inj, eq_comm (a := Fintype.card n), Finset.card_eq_iff_eq_univ])
    (fun s t h ↦ by rw [h]) univ_nonempty.ne_empty.symm
    (fun s t ↦ by
      simp only [inner_cdag]
      rw [← map_sum]
      have h : ∑ a, c a (cdag a (basis n t)) =
          (Fintype.card n : ℂ) • basis n t - totalNumber n (basis n t) := by
        have h1 : ∀ a : n, c a (cdag a (basis n t)) = basis n t - cdag a (c a (basis n t)) :=
          fun a ↦ by
            have h2 := LinearMap.congr_fun (c_cdag a a) (basis n t)
            rw [ite_eq_left rfl] at h2
            exact eq_sub_of_add_eq h2
        simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ]
        rw [Nat.cast_smul_eq_nsmul]
        simp [totalNumber, number]
      rw [h, totalNumber_basis, ← sub_smul, map_smul, basisInner_basis, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      split_ifs with hst
      · rw [hst]
        push_cast
        rfl
      · rfl)
    (isJWString_parity D).anticomm_ψdag
    (fun g ↦ by
      rw [dualHom_apply, ← Matrix.transpose_mul, ← map_mul, mul_inv_cancel, map_one,
        Matrix.transpose_one])
    (fun g a ↦ by
      rw [staggeredMatter_charge_of_det_eq_one D hD, secondQ_mul_cdag]
      simp only [Finset.sum_mul, smul_mul_assoc, Matrix.transpose_apply])
    (fun g ↦ by
      rw [staggeredMatter_charge_of_det_eq_one D hD]
      exact commute_totalNumber_secondQ _)
    (fun g ↦ by
      rw [staggeredMatter_charge_of_det_eq_one D hD, secondQ_basis_univ, hD])
    (fun g ↦ by
      rw [staggeredMatter_charge_of_det_eq_one D hD, basis_empty, secondQ_apply_one, one_smul])

end FermionFock

end LGT

end
