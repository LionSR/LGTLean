/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.UnitaryEquivalence
import LGTLean.Realization.FluxRepresentative
import LGTLean.Realization.SU2Generators
import LGTLean.Realization.SU2PeterWeylDense
import LGTLean.Realization.UnitaryLink

/-!
# The spin basis of `SU(2)` and the representative functions

The link of an `SU(2)` gauge theory has two pictures in this library: the finitely supported wave
functions in the spin basis `|j m m'⟩`, with the link variable given by Clebsch–Gordan coefficients
(`LGT.SU2Irreps.normCoupling`), and the representative functions of the group, with the link
variable acting by multiplication (`LGT.RepFunctions.gaugeLink`). This file proves that the
Peter–Weyl map `|j m m'⟩ ↦ √(2j + 1) D^j_{mm'}` (`LGT.SU2Irreps.linkFunction`) is an equivalence of
the two, algebraically and not only after completion:

* multiplication by the entry `g_{ab}` is the link variable `U_{ab}` of the spin basis
  (`LGT.SU2Irreps.linkFunction_U`), by the Clebsch–Gordan series;
* the map is a linear equivalence onto the representative functions
  (`LGT.SU2Irreps.spinFunctionEquiv`), and an equivalence of gauge links
  (`LGT.SU2Irreps.isEquiv_spinFunctionEquiv`);
* it carries `j(j + 1)` into the Casimir (`LGT.SU2Irreps.casimir_spinFunctionEquiv`);
* it carries the inner product of the spin basis into that of `L²(SU(2))`
  (`LGT.SU2Irreps.haarInner_spinFunctionEquiv`).

Sources: arXiv:1409.3085v2, lines 92–110 and 694–697; arXiv:1511.08426, lines 188–193.
-/

open Matrix MvPolynomial ManyBody MeasureTheory

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace SU2Irreps

open RepFunctions

/-- The link space of the spin basis. -/
local notation "SpinSpace" => RepBasis.Space fun k : ℕ ↦ Fin (k + 1)

/-! ### The link variable is multiplication by the matrix entry -/

theorem sum_comm_pairs {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M]
    (f : α → α → β → β → M) :
    ∑ a, ∑ a', ∑ b, ∑ b', f a a' b b' = ∑ b, ∑ b', ∑ a, ∑ a', f a a' b b' :=
  calc _ = ∑ a, ∑ b, ∑ a', ∑ b', f a a' b b' := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ a', ∑ b', f a a' b b' := Finset.sum_comm
    _ = ∑ b, ∑ a, ∑ b', ∑ a', f a a' b b' :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

theorem linkFunction_eq_sum {Ψ : SpinSpace} {s : Finset ℕ} (h : ∀ K ∉ s, Ψ K = 0) :
    linkFunction Ψ = ∑ K ∈ s, blockFunction K (Ψ K) := by
  have h1 : Ψ = ∑ K ∈ s, DFinsupp.single K (Ψ K) := by
    refine DFinsupp.ext fun K ↦ ?_
    rw [RepBasis.sum_single_apply s (fun K ↦ Ψ K)]
    split_ifs with hK
    · rfl
    · exact h K hK
  conv_lhs => rw [h1]
  simp only [map_sum, linkFunction_single]

theorem sqrtDim_mul_sqrt (J K : ℕ) :
    sqrtDim K * ((√(((J : ℝ) + 1) / ((K : ℝ) + 1)) : ℝ) : ℂ) = sqrtDim J := by
  rw [sqrtDim, sqrtDim, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
  congr 2
  field_simp

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ g, (D g).det = 1)

/-- **The link variable of the spin basis is multiplication by the matrix entry** of the group
element: `W (U_{ab} Ψ) = g_{ab} · W Ψ`. -/
theorem linkFunction_U (a b : Fin 2) (Ψ : SpinSpace) :
    linkFunction ((normCoupling D hD).U a b Ψ) = coeffFun 1 a b * linkFunction Ψ := by
  induction Ψ using DFinsupp.induction with
  | h0 => simp
  | ha J X Ψ _ _ ih =>
    rw [map_add, map_add, map_add, mul_add, ih]
    congr 1
    have h0 : ∀ K ∉ Finset.range (J + 1 + 1),
        (normCoupling D hD).U a b (DFinsupp.single J X) K = 0 := fun K hK ↦ by
      rw [RepBasis.Coupling.U, RepBasis.blockOp_single_apply, ite_eq_right_iff]
      intro h
      rw [normCoupling_nbr, Finset.mem_insert, Finset.mem_singleton] at h
      exact absurd (Finset.mem_range.2 (by omega)) hK
    rw [linkFunction_eq_sum h0, linkFunction_single, blockFunction_eq_sum J X, mul_comm]
    simp only [Finset.sum_mul, smul_mul_assoc, coeffFun_mul, blockFunction_eq_sum,
      Fintype.sum_prod_type, toOrthonormal_normCoupling_U_single, Finset.smul_sum, Finset.mul_sum,
      Finset.sum_smul]
    symm
    rw [Finset.sum_congr rfl fun M _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [sum_comm_pairs]
    refine Finset.sum_congr rfl fun N _ ↦ Finset.sum_congr rfl fun N' _ ↦
      Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr rfl fun M' _ ↦ ?_
    rw [smul_smul, ← sqrtDim_mul_sqrt J K]
    congr 1
    push_cast
    ring

/-! ### The matrix entries of the spin representations are representative functions -/

theorem coeff_subst_mem_functions (p : Poly) (s : Fin 2 →₀ ℕ) :
    (fun g : SU2 ↦ (subst (g : Matrix (Fin 2) (Fin 2) ℂ)ᵀ p).coeff s) ∈
      functions (specialUnitaryHom (Fin 2)) := by
  induction p using MvPolynomial.induction_on generalizing s with
  | C a =>
    convert (functions (specialUnitaryHom (Fin 2))).algebraMap_mem ((C a : Poly).coeff s) using 2
    simp [MvPolynomial.algebraMap_eq, subst]
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact Subalgebra.add_mem _ (hp s) (hq s)
  | mul_X p i hp =>
    simp only [map_mul, coeff_mul]
    have h : ∀ t : Fin 2 →₀ ℕ, (fun g : SU2 ↦
        (subst (g : Matrix (Fin 2) (Fin 2) ℂ)ᵀ (X i)).coeff t) ∈
          functions (specialUnitaryHom (Fin 2)) := fun t ↦ by
      have h1 : (fun g : SU2 ↦ (subst (g : Matrix (Fin 2) (Fin 2) ℂ)ᵀ (X i)).coeff t) =
          (∑ j, (X j : Poly).coeff t • RepFunctions.coeff (specialUnitaryHom (Fin 2)) j i :
            Space _).val := by
        funext g
        rw [subst_X, sum_smul_apply]
        simp [mul_comm]
      rw [h1]
      exact Subtype.property _
    have h2 := Subalgebra.sum_mem (functions (specialUnitaryHom (Fin 2)))
      (t := Finset.antidiagonal s) fun x _ ↦ Subalgebra.mul_mem _ (hp x.1) (h x.2)
    convert h2 using 1
    funext g
    simp

theorem linkFunction_mem_functions (Ψ : SpinSpace) :
    (linkFunction Ψ : SU2 → ℂ) ∈ functions (specialUnitaryHom (Fin 2)) := by
  have h1 : ∀ (K : ℕ) (a b : Fin (K + 1)), (coeffFun K a b : SU2 → ℂ) =
      (((monoNorm K a / monoNorm K b : ℝ) : ℂ) • (⟨_, coeff_subst_mem_functions (mono K b)
        (expo K a)⟩ : Space (specialUnitaryHom (Fin 2)))).val := fun K a b ↦ by
    funext g
    rw [coeffFun_apply, wigner_apply, rep, mat_apply]
    rfl
  rw [linkFunction_eq_sum (s := Ψ.support) fun K hK ↦ by simpa using hK]
  have h2 : ∀ (K : ℕ) X, (blockFunction K X : SU2 → ℂ) ∈
      functions (specialUnitaryHom (Fin 2)) := fun K X ↦ by
    rw [blockFunction_eq_sum, FunLike.coe_sum]
    refine Subalgebra.sum_mem _ fun p _ ↦ ?_
    rw [FunLike.coe_smul, h1]
    exact Subalgebra.smul_mem _ (Subtype.property _) _
  rw [FunLike.coe_sum]
  exact Subalgebra.sum_mem _ fun K _ ↦ h2 K _

/-! ### The equivalence -/

/-- The Peter–Weyl map of the spin basis into the representative functions. -/
def spinFunctionMap : SpinSpace →ₗ[ℂ] Space (specialUnitaryHom (Fin 2)) where
  toFun Ψ := ⟨linkFunction Ψ, linkFunction_mem_functions Ψ⟩
  map_add' Ψ Φ := RepFunctions.ext fun g ↦ by
    rw [RepFunctions.add_apply]
    simp
  map_smul' r Ψ := RepFunctions.ext fun g ↦ by
    rw [RingHom.id_apply, RepFunctions.smul_apply]
    simp

@[simp]
theorem spinFunctionMap_val (Ψ : SpinSpace) (g : SU2) :
    (spinFunctionMap Ψ).val g = linkFunction Ψ g :=
  rfl

theorem det_specialUnitaryHom (g : SU2) : (specialUnitaryHom (Fin 2) g).det = 1 :=
  g.property.2

/-- The coupling of all spins, for the defining representation of `SU(2)`. -/
abbrev spinCoupling :=
  normCoupling (specialUnitaryHom (Fin 2)) det_specialUnitaryHom

theorem spinFunctionMap_U (a b : Fin 2) (Ψ : SpinSpace) :
    spinFunctionMap (spinCoupling.U a b Ψ) =
      RepFunctions.coeff (specialUnitaryHom (Fin 2)) a b * spinFunctionMap Ψ :=
  RepFunctions.ext fun g ↦ by
    rw [spinFunctionMap_val, linkFunction_U, RepFunctions.mul_apply, spinFunctionMap_val,
      _root_.mul_apply, coeffFun_apply, wigner_spinHalf]
    rfl

theorem spinFunctionMap_Urev (a b : Fin 2) (Ψ : SpinSpace) :
    spinFunctionMap (spinCoupling.Urev a b Ψ) =
      RepFunctions.coeffInv (specialUnitaryHom (Fin 2)) a b * spinFunctionMap Ψ :=
  intertwines_inverse (normCoupling_isInvertible det_specialUnitaryHom).1
    (gaugeLink_isInvertible (specialUnitaryHom (Fin 2))).2 spinFunctionMap_U a b Ψ

/-- The state without flux: the block of spin zero. -/
theorem spinFunctionMap_single_zero : spinFunctionMap (DFinsupp.single 0 1) = 1 :=
  RepFunctions.ext fun g ↦ by
    rw [spinFunctionMap_val, linkFunction_single, blockFunction_apply_eq_sum]
    have h : (monoNorm 0 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monoNorm_pos 0 0).ne'
    rw [Fintype.sum_prod_type]
    simp [wigner_zero, sqrtDim, toOrthonormal_apply, h]

theorem spinFunctionMap_bijective : Function.Bijective spinFunctionMap := by
  constructor
  · intro Ψ Φ h
    refine linkL2_injective (μ := haarSU2) ?_
    rw [linkL2_apply, linkL2_apply]
    congr 1
    ext g
    exact congrFun (congrArg Subtype.val h) g
  · rw [← LinearMap.range_eq_top]
    refine eq_top_of_linkU_mem ⟨_, spinFunctionMap_single_zero⟩ ?_ ?_
    · rintro a b _ ⟨Ψ, rfl⟩
      exact ⟨_, spinFunctionMap_U a b Ψ⟩
    · rintro a b _ ⟨Ψ, rfl⟩
      exact ⟨_, spinFunctionMap_Urev a b Ψ⟩

/-- **The algebraic Peter–Weyl theorem of `SU(2)`**: `|j m m'⟩ ↦ √(2j + 1) D^j_{mm'}` is a linear
equivalence of the finitely supported wave functions in the spin basis with the representative
functions. -/
def spinFunctionEquiv : SpinSpace ≃ₗ[ℂ] Space (specialUnitaryHom (Fin 2)) :=
  .ofBijective spinFunctionMap spinFunctionMap_bijective

@[simp]
theorem spinFunctionEquiv_apply (Ψ : SpinSpace) : spinFunctionEquiv Ψ = spinFunctionMap Ψ :=
  rfl

/-- **The spin basis and the representative functions are the same gauge link.** -/
theorem isEquiv_spinFunctionEquiv :
    spinCoupling.gaugeLink.IsEquiv (gaugeLink (specialUnitaryHom (Fin 2))) spinFunctionEquiv :=
  .of_isInvertible (normCoupling_isInvertible det_specialUnitaryHom) (gaugeLink_isInvertible _)
    (fun h Ψ ↦ RepFunctions.ext fun g ↦ linkFunction_leftHom h Ψ g)
    (fun h Ψ ↦ RepFunctions.ext fun g ↦ linkFunction_rightHom h Ψ g) spinFunctionMap_U

/-- **The Peter–Weyl map is an isometry** for the Haar measure. -/
theorem haarInner_spinFunctionEquiv (μ : Measure SU2) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (hD : Continuous (specialUnitaryHom (Fin 2)))
    (hU : ∀ g, specialUnitaryHom (Fin 2) g ∈ unitaryGroup (Fin 2) ℂ)
    (f f' : Space (specialUnitaryHom (Fin 2))) :
    haarInner μ hD hU f f' = basisInner (linkBasis.map spinFunctionEquiv) f f' := by
  obtain ⟨Ψ, rfl⟩ := spinFunctionEquiv.surjective f
  obtain ⟨Φ, rfl⟩ := spinFunctionEquiv.surjective f'
  rw [basisInner_map, ← linkInnerHom_eq_basisInner, ← inner_linkL2 (μ := μ), linkL2_apply,
    linkL2_apply, ContinuousMap.inner_toLp, haarInner_eq]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  exact mul_comm _ _

/-! ### The electric energy -/

/-- The generators `σ_a/2` as elements of the Lie algebra of `SU(2)`. -/
def spinColour (a : Fin 3) : lieAlgebra (specialUnitaryHom (Fin 2)) :=
  ⟨spinGen 1 a, by
    rw [mem_lieAlgebra_specialUnitary, spinGen_one]
    exact trace_half_pauli a⟩

theorem isColourBasis_spinColour : IsColourBasis spinColour := by
  constructor
  · intro a b
    simp only [spinColour, spinGen_one]
    fin_cases a <;> fin_cases b <;> simp [Matrix.trace_fin_two] <;>
      ring_nf
    simp
    norm_num
  · refine Submodule.eq_top_iff'.2 fun X ↦ ?_
    have h := (mem_lieAlgebra_specialUnitary _).1 X.property
    rw [Matrix.trace_fin_two] at h
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2
      ⟨![X.val 0 1 + X.val 1 0, Complex.I * (X.val 0 1 - X.val 1 0), 2 * X.val 0 0], ?_⟩
    have h1 : (∑ a, ![X.val 0 1 + X.val 1 0, Complex.I * (X.val 0 1 - X.val 1 0),
        2 * X.val 0 0] a • spinColour a : lieAlgebra (specialUnitaryHom (Fin 2))).val =
        ∑ a, ![X.val 0 1 + X.val 1 0, Complex.I * (X.val 0 1 - X.val 1 0), 2 * X.val 0 0] a •
          spinGen 1 a := by
      simp only [Fin.sum_univ_three]
      rfl
    refine Subtype.ext (h1.trans ?_)
    simp only [Fin.sum_univ_three, spinGen_one, SpinCover.pauli_zero, SpinCover.pauli_one,
      SpinCover.pauli_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · ring
    · linear_combination -(1 / 2) * (X.val 0 1 - X.val 1 0) * Complex.I_mul_I
    · linear_combination (1 / 2) * (X.val 0 1 - X.val 1 0) * Complex.I_mul_I
    · linear_combination -h

/-- The generators vanish on the block of spin zero. -/
theorem spinGen_spinZero (a : Fin 3) : spinGen 0 a = 0 := by
  ext i j
  rw [spinGen, drep, mat_apply]
  have h : mono 0 j = 1 := by simp [mono, expo]
  rw [h, Derivation.coeFn_coe, Derivation.map_one_eq_zero]
  simp

/-- The entries of the inverse matrix are entries of the matrix, up to a sign: `g⁻¹` is the
adjugate of `g`. -/
theorem coeffInv_eq_adjugate (b c : Fin 2) :
    RepFunctions.coeffInv (specialUnitaryHom (Fin 2)) b c =
      (if b = c then (1 : ℂ) else -1) •
        RepFunctions.coeff (specialUnitaryHom (Fin 2)) (1 - c) (1 - b) := by
  refine RepFunctions.ext fun g ↦ ?_
  rw [RepFunctions.smul_apply, coeffInv_apply, RepFunctions.coeff_apply,
    specialUnitaryHom_apply, specialUnitaryHom_apply]
  have h : (g⁻¹ : SU2).val = (g : Matrix (Fin 2) (Fin 2) ℂ).adjugate := by
    have h1 : (g⁻¹ : SU2).val * g.val = 1 := congrArg Subtype.val (inv_mul_cancel g)
    calc (g⁻¹ : SU2).val = (g⁻¹ : SU2).val * (g.val * g.val.adjugate) := by
          rw [Matrix.mul_adjugate, show g.val.det = 1 from g.property.2, one_smul, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [h, Matrix.adjugate_fin_two]
  fin_cases b <;> fin_cases c <;> simp

/-- **The generators of the spin basis are the left-invariant fields** on the representative
functions. -/
theorem leftGen_spinFunctionEquiv (a : Fin 3) (Ψ : SpinSpace) :
    RepFunctions.leftGen (specialUnitaryHom (Fin 2)) (spinColour a) (spinFunctionEquiv Ψ) =
      spinFunctionEquiv (leftGen ⊤ a Ψ) := by
  set X := spinColour a
  set W := spinFunctionEquiv
  -- the functions on which the two operators agree
  let R : Submodule ℂ (Space (specialUnitaryHom (Fin 2))) :=
    LinearMap.eqLocus (RepFunctions.leftGen (specialUnitaryHom (Fin 2)) X)
      (W.toLinearMap ∘ₗ leftGen ⊤ a ∘ₗ W.symm.toLinearMap)
  have hR : ∀ f, f ∈ R ↔ RepFunctions.leftGen (specialUnitaryHom (Fin 2)) X f =
      W (leftGen ⊤ a (W.symm f)) := fun f ↦ Iff.rfl
  suffices h : R = ⊤ by
    have h1 : W Ψ ∈ R := h ▸ Submodule.mem_top
    rwa [hR, W.symm_apply_apply] at h1
  have hU : ∀ b c, ∀ f ∈ R, RepFunctions.coeff (specialUnitaryHom (Fin 2)) b c * f ∈ R := by
    intro b c f hf
    obtain ⟨Φ, rfl⟩ := W.surjective f
    rw [hR, W.symm_apply_apply] at hf
    have h2 := congrArg W (LinearMap.congr_fun (leftGen_comm_U det_specialUnitaryHom a b c) Φ)
    have h3 : ∀ i j Φ, W ((normCoupling _ det_specialUnitaryHom).U i j Φ) =
        RepFunctions.coeff (specialUnitaryHom (Fin 2)) i j * W Φ := spinFunctionMap_U
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.neg_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, map_sub, map_neg, map_sum, map_smul, h3] at h2
    rw [hR, ← h3, W.symm_apply_apply, h3, RepFunctions.leftGen_mul, hf, leftGen_coeff,
      eq_add_of_sub_eq h2, add_comm]
    refine congrArg (· + _) ((mul_neg _ _).trans (congrArg _ ((Finset.mul_sum _ _ _).trans
      (Finset.sum_congr rfl fun k _ ↦ ?_))))
    exact (mul_smul_comm _ _ _).trans (congrArg _ (mul_comm _ _))
  refine eq_top_of_linkU_mem ?_ hU ?_
  · have h1 : W.symm 1 = DFinsupp.single 0 1 := by
      rw [LinearEquiv.symm_apply_eq]
      exact spinFunctionMap_single_zero.symm
    rw [hR, h1, ← map_one (algebraMap ℂ (Space (specialUnitaryHom (Fin 2)))), leftGen_algebraMap]
    have h2 : leftGen ⊤ a (DFinsupp.single 0 1) = 0 := by
      rw [leftGen, RepBasis.leftGen_single, cutGen_top]
      beta_reduce
      rw [spinGen_spinZero]
      simp
    rw [h2, map_zero]
  · intro b c f hf
    rw [coeffInv_eq_adjugate, smul_mul_assoc]
    exact R.smul_mem _ (hU _ _ f hf)

/-- **The Casimir in the spin basis** is `j (j + 1)`. -/
theorem casimir_spinFunctionEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin 2))} (hT : IsColourBasis T) (Ψ : SpinSpace) :
    spinFunctionEquiv (RepBasis.electric (fun k : ℕ ↦ (k : ℂ) / 2 * ((k : ℂ) / 2 + 1)) Ψ) =
      RepFunctions.casimir T (spinFunctionEquiv Ψ) := by
  rw [casimir_eq_casimir isColourBasis_spinColour hT, casimir_apply, ← sum_leftGen_top_mul_self,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [leftGen_spinFunctionEquiv, leftGen_spinFunctionEquiv]
  rfl


end SU2Irreps

end LGT

end
