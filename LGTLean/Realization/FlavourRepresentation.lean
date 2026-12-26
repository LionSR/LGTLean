/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionNumber
import LGTLean.Realization.LinkGap
import Mathlib.Order.Prod.Lex.Basic

/-!
# Several flavours: the representation `D ⊗ 1`

Quarks with the colours `n` and the flavours `F` are fermions with the modes `n × F`, on which the
gauge group acts by `D ⊗ 1`. The link states are functions on the group, and they do not know about
the flavours: `D ⊗ 1` and `D` have the same representative functions. So a theorem for an arbitrary
matrix representation gives the theorem for several flavours, once the normalizations are compared.

* The representative functions are the same (`LGT.RepFunctions.functions_flavourHom`,
  `LGT.RepFunctions.flavourSpace`).
* The Lie algebra of `D ⊗ 1` consists of the matrices `X ⊗ 1` (`LGT.RepFunctions.flavourLie`,
  `LGT.RepFunctions.flavourLie_surjective`).
* `tr (D ⊗ 1) = N_f tr D` (`LGT.RepFunctions.trace_flavourMatrix`), so generators with
  `tr(T_a T_b) = δ_{ab}/2` are `T_a ⊗ 1 / √N_f` (`LGT.RepFunctions.flavourColour`,
  `LGT.RepFunctions.IsColourBasis.flavourColour`).
* The electric energy of `D ⊗ 1` with these generators is `E² / N_f`
  (`LGT.RepFunctions.casimir_flavourColour`), and so is the gap of a link
  (`LGT.RepFunctions.HasLinkGap.flavourColour`).

* The gauge group preserves the number of fermions of every flavour, so every flavour can have its
  own mass (`LGT.FermionFock.commute_flavourMass_secondQ`).

**Consequence for a Hamiltonian.** `(g²/2) E²` is `N_f g²/2` times the electric energy of `D ⊗ 1`,
and `(1/(2 g²)) tr D(U_p)` is `1/(2 g² N_f)` times the trace of `D ⊗ 1`.

The modes are ordered lexicographically, first by the colour, because the Fock space of
`LGTLean/Realization/FermionFock.lean` has a basis for an ordered set of modes.
-/

open Matrix

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace RepFunctions

section Algebra

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
  (F : Type*) [Fintype F] [LinearOrder F]

omit [LinearOrder n] [LinearOrder F] in
theorem sum_flavour {F : Type*} [Fintype F] {M : Type*} [AddCommMonoid M] (f : n ×ₗ F → M) :
    ∑ x, f x = ∑ a, ∑ i, f (toLex (a, i)) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ofLex _ _ fun _ ↦ rfl

omit [LinearOrder n] in
theorem sum_ite_flavour {F : Type*} [Fintype F] [LinearOrder F] {M : Type*} [AddCommMonoid M]
    (i : F) (f : n ×ₗ F → M) :
    (∑ z, if i = (ofLex z).2 then f z else 0) = ∑ c, f (toLex (c, i)) := by
  rw [← Fintype.sum_equiv toLex (fun p : n × F ↦ if i = p.2 then f (toLex p) else 0) _
    (fun _ ↦ rfl), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]

omit [LinearOrder n] in
theorem sum_ite_flavour' {F : Type*} [Fintype F] [LinearOrder F] {M : Type*} [AddCommMonoid M]
    (i : F) (f : n ×ₗ F → M) :
    (∑ z, if (ofLex z).2 = i then f z else 0) = ∑ c, f (toLex (c, i)) := by
  simp only [eq_comm (b := i)]
  exact sum_ite_flavour i f

/-- **The matrix `X ⊗ 1`** on the colours and the flavours. -/
def flavourMatrix : Matrix n n 𝕜 →ₐ[𝕜] Matrix (n ×ₗ F) (n ×ₗ F) 𝕜 :=
  AlgHom.ofLinearMap
    { toFun := fun X ↦ .of fun x y ↦
        if (ofLex x).2 = (ofLex y).2 then X (ofLex x).1 (ofLex y).1 else 0
      map_add' := fun X Y ↦ by ext x y; simp only [of_apply, Matrix.add_apply]; split_ifs <;> simp
      map_smul' := fun r X ↦ by
        ext x y; simp only [of_apply, Matrix.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
    (by
      ext x y
      simp only [LinearMap.coe_mk, AddHom.coe_mk, of_apply, Matrix.one_apply]
      by_cases h : x = y
      · simp [h]
      · rw [ite_eq_right h]
        split_ifs with h1 h2
        · exact (h (ofLex.injective (Prod.ext h2 h1))).elim
        all_goals rfl)
    (fun X Y ↦ by
      ext x y
      simp only [LinearMap.coe_mk, AddHom.coe_mk, of_apply, Matrix.mul_apply, ite_mul, zero_mul,
        sum_ite_flavour]
      split_ifs with h
      · exact Finset.sum_congr rfl fun c _ ↦ by
          rw [show (ofLex (toLex (c, (ofLex x).2))).2 = (ofLex y).2 from h, ite_eq_left rfl]
          rfl
      · exact (Finset.sum_eq_zero fun c _ ↦ by
          rw [ite_eq_right (show ¬(ofLex (toLex (c, (ofLex x).2))).2 = (ofLex y).2 from h),
            mul_zero]).symm)

variable {F}

theorem flavourMatrix_apply (X : Matrix n n 𝕜) (x y : n ×ₗ F) :
    flavourMatrix F X x y =
      if (ofLex x).2 = (ofLex y).2 then X (ofLex x).1 (ofLex y).1 else 0 :=
  rfl

/-- `tr (X ⊗ 1) = N_f tr X`. -/
theorem trace_flavourMatrix (X : Matrix n n 𝕜) :
    (flavourMatrix F X).trace = Fintype.card F * X.trace := by
  simp [Matrix.trace, sum_flavour, flavourMatrix_apply, Finset.mul_sum]

variable (F) in
/-- **The representation `D ⊗ 1`** of the gauge group on the colours and the flavours. -/
def flavourHom (D : G →* Matrix n n 𝕜) : G →* Matrix (n ×ₗ F) (n ×ₗ F) 𝕜 :=
  (flavourMatrix F : Matrix n n 𝕜 →ₐ[𝕜] _).toRingHom.toMonoidHom.comp D

variable {D : G →* Matrix n n 𝕜}

theorem flavourHom_apply (g : G) : flavourHom F D g = flavourMatrix F (D g) :=
  rfl

variable [Nonempty F]

variable (F D) in
/-- **`D ⊗ 1` and `D` have the same representative functions**: the states of a link do not know
about the flavours. -/
theorem functions_flavourHom : functions (flavourHom F D) = functions D := by
  obtain ⟨i⟩ := ‹Nonempty F›
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ (⟨⟨x, y⟩, rfl⟩ | ⟨⟨x, y⟩, rfl⟩)
    all_goals
      simp only [flavourHom_apply, flavourMatrix_apply]
      by_cases h : (ofLex x).2 = (ofLex y).2
      · simp only [h, ite_true]
        first
          | exact Algebra.subset_adjoin (Or.inl ⟨((ofLex x).1, (ofLex y).1), rfl⟩)
          | exact Algebra.subset_adjoin (Or.inr ⟨((ofLex x).1, (ofLex y).1), rfl⟩)
      · simp only [h, ite_false]
        exact (functions D).zero_mem
  · rintro _ (⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩)
    · refine Algebra.subset_adjoin (Or.inl ⟨(toLex (a, i), toLex (b, i)), ?_⟩)
      funext g
      simp [flavourHom_apply, flavourMatrix_apply]
    · refine Algebra.subset_adjoin (Or.inr ⟨(toLex (a, i), toLex (b, i)), ?_⟩)
      funext g
      simp [flavourHom_apply, flavourMatrix_apply]

variable (F D) in
/-- The identification of the link states of `D` with those of `D ⊗ 1`: the same function. -/
def flavourSpace : Space D ≃ₐ[𝕜] Space (flavourHom F D) :=
  Subalgebra.equivOfEq _ _ (functions_flavourHom F D).symm

@[simp]
theorem flavourSpace_val (f : Space D) : (flavourSpace F D f).val = f.val :=
  rfl

theorem coeff_flavourHom (x y : n ×ₗ F) : coeff (flavourHom F D) x y =
    if (ofLex x).2 = (ofLex y).2 then flavourSpace F D (coeff D (ofLex x).1 (ofLex y).1)
      else 0 := by
  split_ifs with h
  · exact ext fun g ↦ by simp [flavourHom_apply, flavourMatrix_apply, h]
  · exact ext fun g ↦ by
      rw [coeff_apply, flavourHom_apply, flavourMatrix_apply, ite_eq_right h]
      rfl

theorem coeffInv_flavourHom (x y : n ×ₗ F) : coeffInv (flavourHom F D) x y =
    if (ofLex x).2 = (ofLex y).2 then flavourSpace F D (coeffInv D (ofLex x).1 (ofLex y).1)
      else 0 := by
  split_ifs with h
  · exact ext fun g ↦ by simp [flavourHom_apply, flavourMatrix_apply, h]
  · exact ext fun g ↦ by
      rw [coeffInv_apply, flavourHom_apply, flavourMatrix_apply, ite_eq_right h]
      rfl

/-! ### The Lie algebra -/

/-- A derivation of the functions of `D` as a derivation of the functions of `D ⊗ 1`. -/
def flavourDer (δ : Derivation 𝕜 (Space D) (Space D)) :
    Derivation 𝕜 (Space (flavourHom F D)) (Space (flavourHom F D)) :=
  Derivation.mk' ((flavourSpace F D).toLinearMap ∘ₗ (δ : Space D →ₗ[𝕜] Space D) ∘ₗ
    (flavourSpace F D).symm.toLinearMap) fun f f' ↦ by simp

theorem flavourDer_apply (δ : Derivation 𝕜 (Space D) (Space D)) (f : Space D) :
    flavourDer (F := F) δ (flavourSpace F D f) = flavourSpace F D (δ f) := by
  change flavourSpace F D (δ ((flavourSpace F D).symm (flavourSpace F D f))) = _
  rw [AlgEquiv.symm_apply_apply]

/-- A derivation of the functions of `D ⊗ 1` as a derivation of the functions of `D`. -/
def unflavourDer (δ : Derivation 𝕜 (Space (flavourHom F D)) (Space (flavourHom F D))) :
    Derivation 𝕜 (Space D) (Space D) :=
  Derivation.mk' ((flavourSpace F D).symm.toLinearMap ∘ₗ
    (δ : Space (flavourHom F D) →ₗ[𝕜] Space (flavourHom F D)) ∘ₗ
    (flavourSpace F D).toLinearMap) fun f f' ↦ by simp

theorem flavourSpace_unflavourDer
    (δ : Derivation 𝕜 (Space (flavourHom F D)) (Space (flavourHom F D))) (f : Space D) :
    flavourSpace F D (unflavourDer δ f) = δ (flavourSpace F D f) := by
  exact (flavourSpace F D).apply_symm_apply _

theorem IsLeftGen.flavour {X : Matrix n n 𝕜} {δ : Derivation 𝕜 (Space D) (Space D)}
    (h : IsLeftGen X δ) : IsLeftGen (D := flavourHom F D) (flavourMatrix F X) (flavourDer δ) := by
  constructor
  · intro x y
    rw [coeff_flavourHom]
    simp only [flavourMatrix_apply, ite_smul, zero_smul, sum_ite_flavour]
    split_ifs with h1
    · rw [flavourDer_apply, h.coeff, map_neg, map_sum]
      refine congrArg _ (Finset.sum_congr rfl fun c _ ↦ ?_)
      rw [map_smul]
      exact congrArg _
        ((coeff_flavourHom (toLex (c, (ofLex x).2)) y).trans (ite_eq_left h1)).symm
    · rw [map_zero, eq_comm, neg_eq_zero]
      exact Finset.sum_eq_zero fun c _ ↦ (congrArg _
        ((coeff_flavourHom (toLex (c, (ofLex x).2)) y).trans
          (ite_eq_right h1))).trans (smul_zero _)
  · intro x y
    rw [coeffInv_flavourHom]
    simp only [flavourMatrix_apply, ite_smul, zero_smul, sum_ite_flavour']
    split_ifs with h1
    · rw [flavourDer_apply, h.coeffInv, map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [map_smul]
      exact congrArg _
        ((coeffInv_flavourHom x (toLex (c, (ofLex y).2))).trans (ite_eq_left h1)).symm
    · rw [map_zero, eq_comm]
      exact Finset.sum_eq_zero fun c _ ↦ (congrArg _
        ((coeffInv_flavourHom x (toLex (c, (ofLex y).2))).trans
          (ite_eq_right h1))).trans (smul_zero _)

variable (F) in
/-- **`X ↦ X ⊗ 1`** from the Lie algebra of `D` to that of `D ⊗ 1`. -/
def flavourLie : lieAlgebra D →ₗ[𝕜] lieAlgebra (flavourHom F D) where
  toFun X := ⟨flavourMatrix F X.val, _, (isLeftGen_leftDer X).flavour⟩
  map_add' X Y := Subtype.ext (map_add (flavourMatrix F) X.val Y.val)
  map_smul' r X := Subtype.ext (map_smul (flavourMatrix F) r X.val)

@[simp]
theorem flavourLie_val (X : lieAlgebra D) : (flavourLie F X).val = flavourMatrix F X.val :=
  rfl

/-- **Every element of the Lie algebra of `D ⊗ 1` is `X ⊗ 1`** with `X` in the Lie algebra of
`D`. -/
theorem flavourLie_surjective : Function.Surjective (flavourLie F (D := D)) := by
  obtain ⟨i⟩ := ‹Nonempty F›
  rintro ⟨Y, δ, hδ⟩
  -- the entries of `Y` from the derivative at the identity
  have hY : ∀ x y, Y x y = -(δ (coeff (flavourHom F D) x y)).val 1 := fun x y ↦ by
    rw [hδ.coeff, neg_apply, sum_smul_apply, neg_neg]
    simp [Matrix.one_apply]
  let X : Matrix n n 𝕜 := .of fun a b ↦ Y (toLex (a, i)) (toLex (b, i))
  have hYX : flavourMatrix F X = Y := by
    ext x y
    rw [flavourMatrix_apply, hY x y, coeff_flavourHom]
    split_ifs with h
    · change Y (toLex ((ofLex x).1, i)) (toLex ((ofLex y).1, i)) = _
      rw [hY, coeff_flavourHom]
      simp
    · rw [map_zero]
      exact neg_zero.symm
  have hX : IsLeftGen X (unflavourDer δ) := by
    constructor
    · intro a b
      apply (flavourSpace F D).injective
      have h1 : flavourSpace F D (coeff D a b) =
          coeff (flavourHom F D) (toLex (a, i)) (toLex (b, i)) := by simp [coeff_flavourHom]
      rw [flavourSpace_unflavourDer, h1, hδ.coeff, map_neg, map_sum]
      simp only [coeff_flavourHom, smul_ite, smul_zero, sum_ite_flavour', map_smul]
      rfl
    · intro a b
      apply (flavourSpace F D).injective
      have h1 : flavourSpace F D (coeffInv D a b) =
          coeffInv (flavourHom F D) (toLex (a, i)) (toLex (b, i)) := by simp [coeffInv_flavourHom]
      rw [flavourSpace_unflavourDer, h1, hδ.coeffInv, map_sum]
      simp only [coeffInv_flavourHom, smul_ite, smul_zero, sum_ite_flavour, map_smul]
      rfl
  exact ⟨⟨X, _, hX⟩, Subtype.ext hYX⟩

/-- **The electric field of `X ⊗ 1` is that of `X`.** -/
theorem leftGen_flavourLie (X : lieAlgebra D) (f : Space D) :
    leftGen (flavourHom F D) (flavourLie F X) (flavourSpace F D f) =
      flavourSpace F D (leftGen D X f) := by
  rw [leftGen_apply, leftGen_apply, ← flavourDer_apply,
    (isLeftGen_leftDer (flavourLie F X)).unique (isLeftGen_leftDer X).flavour]

end Algebra

/-! ### Generators and electric energy -/

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
  {F : Type*} [Fintype F] [LinearOrder F] [Nonempty F] {D : G →* Matrix n n ℂ}
  {ι : Type*} {T : ι → lieAlgebra D}

variable (F) in
/-- **The normalized generators `T_a ⊗ 1 / √N_f`** of the representation `D ⊗ 1`. -/
def flavourColour (T : ι → lieAlgebra D) (a : ι) : lieAlgebra (flavourHom F D) :=
  (((√(Fintype.card F))⁻¹ : ℝ) : ℂ) • flavourLie F (T a)

variable (F) in
omit [LinearOrder F] [Nonempty F] in
theorem sq_inv_sqrt_card :
    (((√(Fintype.card F))⁻¹ : ℝ) : ℂ) * (((√(Fintype.card F))⁻¹ : ℝ) : ℂ) =
      (Fintype.card F : ℂ)⁻¹ := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp

theorem flavourColour_val (a : ι) : (flavourColour F T a).val =
    (((√(Fintype.card F))⁻¹ : ℝ) : ℂ) • flavourMatrix F (T a).val :=
  rfl

theorem isHermitian_flavourColour (hTh : ∀ a, (T a).val.IsHermitian) (a : ι) :
    (flavourColour F T a).val.IsHermitian := by
  ext x y
  have h := (hTh a).apply (ofLex x).1 (ofLex y).1
  simp only [flavourColour_val, conjTranspose_apply, Matrix.smul_apply, flavourMatrix_apply,
    smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal, eq_comm (a := (ofLex y).2)]
  split_ifs
  · rw [← h]
    rfl
  · simp

/-- The generators `T_a ⊗ 1 / √N_f` have the normalization `tr(T_a T_b) = δ_{ab}/2`. -/
theorem IsColourBasis.flavourColour [Finite ι] [DecidableEq ι] (hT : IsColourBasis T) :
    IsColourBasis (flavourColour F T) where
  trace_mul a b := by
    have hN : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [flavourColour_val, flavourColour_val, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      sq_inv_sqrt_card, ← map_mul, trace_smul, trace_flavourMatrix, hT.trace_mul, smul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
  span_eq := by
    cases nonempty_fintype ι
    have hs : (((√(Fintype.card F))⁻¹ : ℝ) : ℂ) ≠ 0 := fun h ↦ by
      have h1 := sq_inv_sqrt_card F
      rw [h, mul_zero, eq_comm, inv_eq_zero] at h1
      exact Nat.cast_ne_zero.2 Fintype.card_ne_zero h1
    refine eq_top_iff.2 fun Y _ ↦ ?_
    obtain ⟨X, rfl⟩ := flavourLie_surjective Y
    have hX : X ∈ Submodule.span ℂ (Set.range T) := hT.span_eq ▸ Submodule.mem_top
    obtain ⟨z, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hX
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2
      ⟨fun a ↦ z a * (((√(Fintype.card F))⁻¹ : ℝ) : ℂ)⁻¹, ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [RepFunctions.flavourColour, smul_smul, mul_assoc, inv_mul_cancel₀ hs, mul_one, map_smul]

variable [Fintype ι]

/-- **The electric energy with the normalized generators of `D ⊗ 1` is `E² / N_f`.** -/
theorem casimir_flavourColour (T : ι → lieAlgebra D) (f : Space D) :
    casimir (flavourColour F T) (flavourSpace F D f) =
      (Fintype.card F : ℂ)⁻¹ • flavourSpace F D (casimir T f) := by
  have h (a : ι) (f : Space D) : leftGen _ (flavourColour F T a) (flavourSpace F D f) =
      (((√(Fintype.card F))⁻¹ : ℝ) : ℂ) • flavourSpace F D (leftGen D (T a) f) := by
    rw [← leftGen_flavourLie, flavourColour, leftGen_apply, map_smul]
    rfl
  simp only [casimir_apply, h, map_smul, smul_smul, sq_inv_sqrt_card, map_sum, Finset.smul_sum]

/-- **The link gap of `D ⊗ 1` is `c / N_f`.** -/
theorem HasLinkGap.flavourColour {c : ℝ} (h : HasLinkGap T c) :
    HasLinkGap (flavourColour F T) (c / Fintype.card F) where
  pos := div_pos h.pos (Nat.cast_pos.2 Fintype.card_pos)
  le_of_apply_eq f t hf := by
    have hN : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
    have hNc : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    obtain ⟨f, rfl⟩ := (flavourSpace F D).surjective f
    rw [casimir_flavourColour, ← map_smul (flavourSpace F D), ← map_smul (flavourSpace F D)] at hf
    have h1 := (flavourSpace F D).injective hf
    have h2 : casimir T f = ((t * Fintype.card F : ℝ) : ℂ) • f := by
      rw [inv_smul_eq_iff₀ hNc, smul_smul] at h1
      rw [h1]
      push_cast
      rw [mul_comm]
    refine (h.le_of_apply_eq f _ h2).imp ?_ fun h3 ↦ (div_le_iff₀ hN).2 h3
    rintro ⟨r, rfl⟩
    exact ⟨r, (flavourSpace F D).toAlgHom.commutes r⟩

/-! ### Unitarity and continuity -/

omit [Nonempty F] in
theorem flavourHom_mem_unitaryGroup (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (g : G) :
    flavourHom F D g ∈ unitaryGroup (n ×ₗ F) ℂ := by
  have h1 : star (flavourMatrix F (D g)) = flavourMatrix F (star (D g)) := by
    ext x y
    simp only [star_apply, flavourMatrix_apply, eq_comm (a := (ofLex y).2)]
    split_ifs <;> simp
  rw [mem_unitaryGroup_iff, flavourHom_apply, h1, ← map_mul, mem_unitaryGroup_iff.1 (hU g),
    map_one]

omit [Nonempty F] in
theorem continuous_flavourHom [TopologicalSpace G] (hD : Continuous D) :
    Continuous (flavourHom F D) := by
  refine continuous_matrix fun x y ↦ ?_
  simp only [flavourHom_apply, flavourMatrix_apply]
  split_ifs
  · exact hD.matrix_elem _ _
  · exact continuous_const

end RepFunctions

/-! ### The masses of the flavours -/

namespace FermionFock

open RepFunctions

/-- A sum of number operators commutes with `Λ(M)` if its weights do not change along the matrix
elements of `M`. -/
theorem commute_sum_number_secondQ {n : Type*} [Fintype n] [DecidableEq n] {w : n → ℂ}
    {M : Matrix n n ℂ} (h : ∀ a b, w a * M a b = M a b * w b) :
    Commute (∑ a, w a • number a) (secondQ M) := by
  change (∑ a, w a • (cdag a * c a)) * secondQ M = secondQ M * ∑ a, w a • (cdag a * c a)
  have h1 : ∀ a, secondQ M * (w a • (cdag a * c a)) =
      ∑ b, (w a * M b a) • (cdag b * (secondQ M * c a)) := fun a ↦ by
    rw [mul_smul_comm, ← mul_assoc, secondQ_mul_cdag, mul_assoc, Finset.sum_mul, Finset.smul_sum]
    simp only [smul_mul_assoc, smul_smul]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun a _ ↦ h1 a, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [smul_mul_assoc, mul_assoc, c_mul_secondQ, Finset.mul_sum, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [mul_smul_comm, mul_smul_comm, smul_smul, h, mul_comm (M b a)]

variable {n F : Type*} [Fintype n] [LinearOrder n] [Fintype F] [LinearOrder F]

/-- **The mass of the fermions with the modes `s`**, `Σ_{(a,f) ∈ s} m_f`: every flavour has its own
mass, and a chemical potential is a part of the mass. -/
def flavourMass (m : F → ℝ) (s : Finset (n ×ₗ F)) : ℝ :=
  ∑ x ∈ s, m (ofLex x).2

omit [LinearOrder n] [LinearOrder F] in
theorem abs_flavourMass_le {m : F → ℝ} {m₁ : ℝ} (hm₁ : 0 ≤ m₁) (hm : ∀ f, |m f| ≤ m₁)
    (s : Finset (n ×ₗ F)) : |flavourMass m s| ≤ m₁ * Fintype.card (n ×ₗ F) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun x _ ↦ hm (ofLex x).2).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_univ s) hm₁

/-- `Σ_{a,f} m_f ψ†_{af} ψ_{af}` in the occupation basis. -/
theorem sum_number_basis_flavour (m : F → ℝ) (s : Finset (n ×ₗ F)) :
    (∑ x : n ×ₗ F, (m (ofLex x).2 : ℂ) • number x) (basis (n ×ₗ F) s) =
      (flavourMass m s : ℂ) • basis (n ×ₗ F) s := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, number_basis, smul_ite, smul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_smul, flavourMass, Complex.ofReal_sum]

/-- **The mass term of the flavours is gauge invariant.** -/
theorem commute_flavourMass_secondQ (m : F → ℝ) (X : Matrix n n ℂ) :
    Commute (∑ x : n ×ₗ F, (m (ofLex x).2 : ℂ) • number x) (secondQ (flavourMatrix F X)) :=
  commute_sum_number_secondQ fun x y ↦ by
    rw [flavourMatrix_apply]
    split_ifs with h
    · rw [h, mul_comm]
    · rw [mul_zero, zero_mul]

end FermionFock

end LGT

end
