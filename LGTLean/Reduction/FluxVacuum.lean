/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.GroupElementUnitary
import LGTLean.Realization.NaiveFermion
import LGTLean.Realization.SquareSummableLink
import LGTLean.Realization.SquareSummableSystem
import LGTLean.Reduction.ElectricVacuumUnbounded

/-!
# The electric vacuum of links with integer flux

Let every link have an orthonormal basis of states of integer flux, finite or infinite, and a link
variable `U_{ab} = δ_{ab} u` with a contraction `u` that raises the flux by one and is unitary at
zero flux (`LGT.IsFluxLinkOperator`), and let fermions with an orthonormal basis of states act at
the vertices (`LGT.IsFermionRepresentation`). On the square-summable functions of the configuration
(`LGT.squareSummableSystem`) the electric energy `N = Σ_e E_e²` is a multiplication operator,
unbounded if the fluxes are. This file verifies the hypotheses of
`LGT.GaugeSystem.IsElectricVacuum.exists_unitary_effective`, so that the effective Hamiltonian at
strong coupling holds without a cutoff of the flux
(`LGTLean/Models/FluxMatter/FlavourExchange.lean`).

## Main definitions

* `LGT.IsFluxLinkOperator`, `LGT.IsFermionRepresentation` — the links and the matter.
* `LGT.electricEnergy` — the electric energy `Σ_e E_e²` of a configuration.
* `LGT.ShiftsFluxOperator` — an operator that changes the fluxes by `a`.

## Main results

* `LGT.isFluxLinkOperator_integer`, `LGT.isFermionRepresentation_basisMatter` — the untruncated link
  of a `U(1)` theory and fermions with several components.
* `LGT.isElectricVacuum_squareSummableSystem`, `LGT.isLinkEvolution_squareSummableSystem`,
  `LGT.isContractiveFermionSystem_squareSummableSystem`.
-/

open Finset ManyBody
open scoped lp NNReal

noncomputable section

namespace LGT

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}

/-- **A link with integer flux**: the link variable is `U_{ab} = δ_{ab} u`, the reverse link
variable its adjoint, and `u` is a contraction that raises the flux by one and is unitary at zero
flux. -/
structure IsFluxLinkOperator {X : Type*} (flux : X → ℤ) (u : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))
    (ℓ : GaugeLink D (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) : Prop where
  U_eq : ∀ a b, ℓ.U a b = if a = b then u else 0
  Urev_eq : ∀ a b, ℓ.Urev a b = if a = b then star u else 0
  norm_le_one : ‖u‖ ≤ 1
  flux_raise : ∀ x y, u (ketL2 x) y ≠ 0 → flux y = flux x + 1
  star_mul_self : ∀ x, flux x = 0 → (star u * u) (ketL2 x) = ketL2 x
  mul_star_self : ∀ x, flux x = 0 → (u * star u) (ketL2 x) = ketL2 x

/-- **Fermions on a Hilbert space**: a representation of the matter at a vertex by bounded
operators, in which the string element is self-adjoint and the creation operators are the adjoints
of the annihilation operators. -/
structure IsFermionRepresentation {A Y : Type*} [Ring A] [Algebra ℂ A] (m : Matter D A) (τ : A)
    (rep : A →ₐ[ℂ] (ℓ²(Y, ℂ) →L[ℂ] ℓ²(Y, ℂ))) : Prop where
  isJWString : m.IsJWString τ
  isCAR : m.IsCAR
  star_string : star (rep τ) = rep τ
  star_ψ : ∀ a, star (rep (m.ψ a)) = rep (m.ψdag a)

section Flavours

open AbelianFlux

variable {Φ : Type*} [Fintype Φ]

/-- **The untruncated link of a `U(1)` theory**, for particles with the components `Φ` of the same
charge. -/
theorem isFluxLinkOperator_integer [DecidableEq Φ] (c : G →* Circle) :
    IsFluxLinkOperator (fun l : ℤ ↦ l) (translation 1)
      (diagonalLink Φ (integerSquareSummableLink c)) where
  U_eq _ _ := Matrix.diagonal_apply ..
  Urev_eq _ _ := Matrix.diagonal_apply ..
  norm_le_one := norm_translation_le_one 1
  flux_raise x y h := by
    rw [translation_ketL2] at h
    by_contra h1
    exact h ((ketL2_apply _ _).trans (ite_eq_right h1))
  star_mul_self x _ := by rw [star_mul_translation, one_apply_eq_self]
  mul_star_self x _ := by rw [translation_mul_star, one_apply_eq_self]

/-- **Fermions with the components `Φ`** on the finite-dimensional space of the occupations. -/
theorem isFermionRepresentation_basisMatter [LinearOrder Φ] (D : G →* Matrix Φ Φ ℂ)
    (χ : G →* ℂˣ) :
    IsFermionRepresentation (FermionFock.basisMatter D χ) (parityOp Φ) (finiteRep (Finset Φ)) where
  isJWString := FermionFock.isJWString_basisMatter D χ
  isCAR := FermionFock.isCAR_basisMatter D χ
  star_string := star_finiteRep fun o o' ↦ by
    rw [diagEnd_single, diagEnd_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : o = o'
    · subst h
      simp
    · simp [h, Ne.symm h]
  star_ψ a := star_finiteRep fun o o' ↦ FermionFock.basisMatter_ψdag_single_apply D χ a o o'

end Flavours

variable {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {X : E → Type*} {Y : V → Type*}
  (flux : ∀ e, X e → ℤ)

/-- **The electric energy** `Σ_e E_e²` of a configuration. -/
def electricEnergy [Fintype E] {M : Type*} (q : (∀ e, X e) × M) : ℤ := ∑ e, flux e (q.1 e) ^ 2

/-- **An operator that changes the flux of every link `e` by `a_e`.** -/
def ShiftsFluxOperator {M : Type*} (a : E → ℤ)
    (K : ℓ²((∀ e, X e) × M, ℂ) →L[ℂ] ℓ²((∀ e, X e) × M, ℂ)) : Prop :=
  ∀ q q', K (ketL2 q') q ≠ 0 → ∀ e, flux e (q.1 e) = flux e (q'.1 e) + a e

variable {flux}

omit [DecidableEq E] in
theorem electricEnergy_eq_zero_iff [Fintype E] {M : Type*} {q : (∀ e, X e) × M} :
    electricEnergy flux q = 0 ↔ ∀ e, flux e (q.1 e) = 0 := by
  rw [electricEnergy, sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp

/-- The energy of the evolution of one link. -/
theorem electricEnergy_set [Fintype E] (e : E)
    (q : (∀ e, X e) × (∀ v, Y v)) (x : X e) :
    (electricEnergy flux ((linkCoordinate X Y e).set q x) : ℝ) =
      electricEnergy flux q - (flux e ((linkCoordinate X Y e).get q) : ℝ) ^ 2 +
        (flux e x : ℝ) ^ 2 := by
  have h1 (q : (∀ e, X e) × (∀ v, Y v)) : electricEnergy flux q =
      flux e (q.1 e) ^ 2 + ∑ f ∈ univ.erase e, flux f (q.1 f) ^ 2 :=
    (add_sum_erase _ _ (mem_univ e)).symm
  have h2 : ∑ f ∈ univ.erase e, flux f (((linkCoordinate X Y e).set q x).1 f) ^ 2 =
      ∑ f ∈ univ.erase e, flux f (q.1 f) ^ 2 := sum_congr rfl fun f hf ↦ by
    change flux f (Function.update q.1 e x f) ^ 2 = _
    rw [Function.update_of_ne (ne_of_mem_erase hf)]
  rw [h1, h1 q, h2]
  change ((flux e (Function.update q.1 e x e) ^ 2 + _ : ℤ) : ℝ) = _
  rw [Function.update_self]
  push_cast
  change _ = (flux e (q.1 e) : ℝ) ^ 2 + _ - (flux e (q.1 e) : ℝ) ^ 2 + _
  ring

namespace ShiftsFluxOperator

variable {M : Type*} {a b : E → ℤ} {K K' : ℓ²((∀ e, X e) × M, ℂ) →L[ℂ] ℓ²((∀ e, X e) × M, ℂ)}

omit [DecidableEq E]

theorem zero (a : E → ℤ) :
    ShiftsFluxOperator flux a (0 : ℓ²((∀ e, X e) × M, ℂ) →L[ℂ] ℓ²((∀ e, X e) × M, ℂ)) :=
  fun _ _ h ↦ absurd rfl h

theorem one : ShiftsFluxOperator flux 0
    (1 : ℓ²((∀ e, X e) × M, ℂ) →L[ℂ] ℓ²((∀ e, X e) × M, ℂ)) := fun q q' h e ↦ by
  classical
  have h1 : q = q' := by
    by_contra h2
    exact h ((ketL2_apply q' q).trans (ite_eq_right h2))
  rw [h1, Pi.zero_apply, add_zero]

theorem add (h : ShiftsFluxOperator flux a K) (h' : ShiftsFluxOperator flux a K') :
    ShiftsFluxOperator flux a (K + K') := fun q q' hq ↦ by
  by_cases h0 : K (ketL2 q') q = 0
  · refine h' q q' fun h1 ↦ hq ?_
    rw [add_apply, lp.coeFn_add, Pi.add_apply, h0, h1, add_zero]
  · exact h q q' h0

theorem smul (h : ShiftsFluxOperator flux a K) (c : ℂ) : ShiftsFluxOperator flux a (c • K) :=
  fun q q' hq ↦ h q q' fun h1 ↦ hq <| by
    rw [smul_apply, lp.coeFn_smul, Pi.smul_apply, h1, smul_zero]

theorem mul (h : ShiftsFluxOperator flux a K) (h' : ShiftsFluxOperator flux b K') :
    ShiftsFluxOperator flux (a + b) (K * K') := fun q q' hq e ↦ by
  have h1 := hasSum_apply_ketL2 K (K' (ketL2 q')) q
  obtain ⟨r, hr⟩ : ∃ r, K' (ketL2 q') r * K (ketL2 r) q ≠ 0 := by
    by_contra! h2
    exact hq (h1.unique (by simpa only [h2] using hasSum_zero))
  rw [h q r (right_ne_zero_of_mul hr) e, h' r q' (left_ne_zero_of_mul hr) e, Pi.add_apply]
  ring

variable [Fintype E]

/-- The energies of the two configurations of a matrix element. -/
theorem electricEnergy_eq (h : ShiftsFluxOperator flux 0 K) {q q' : (∀ e, X e) × M}
    (hq : K (ketL2 q') q ≠ 0) : electricEnergy flux q = electricEnergy flux q' :=
  sum_congr rfl fun e _ ↦ by rw [h q q' hq e, Pi.zero_apply, add_zero]

end ShiftsFluxOperator

/-! ### The projection onto the states without flux -/

section Vacuum

variable [Fintype E] (flux) (M : Type*)

/-- **The projection onto the states without electric flux.** -/
def fluxVacuumProj : ℓ²((∀ e, X e) × M, ℂ) →L[ℂ] ℓ²((∀ e, X e) × M, ℂ) :=
  (cutoffSpace fun q ↦ (electricEnergy flux q : ℝ) = 0).starProjection

omit [DecidableEq E] in
theorem one_le_abs_electricEnergy (q : (∀ e, X e) × M) (hq : (electricEnergy flux q : ℝ) ≠ 0) :
    1 ≤ |(electricEnergy flux q : ℝ) - 0| := by
  rw [sub_zero]
  exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.mp hq)

/-- The inverse of the electric energy on the states with flux. -/
def fluxResolvent : ℓ²((∀ e, X e) × M, ℂ) →L[ℂ] ℓ²((∀ e, X e) × M, ℂ) :=
  levelResolvent (fun q ↦ (electricEnergy flux q : ℝ)) 0 1 one_pos
    (one_le_abs_electricEnergy flux M)

/-- The evolution with the electric energy. -/
abbrev fluxFlow : UnitaryFlow ℓ²((∀ e, X e) × M, ℂ) :=
  diagonalFlow fun q ↦ (electricEnergy flux q : ℝ)

variable {flux M}

omit [DecidableEq E]

theorem fluxVacuumProj_apply (x : ℓ²((∀ e, X e) × M, ℂ)) (q : (∀ e, X e) × M) :
    fluxVacuumProj flux M x q = if electricEnergy flux q = 0 then x q else 0 := by
  classical
  rw [fluxVacuumProj, starProjection_cutoffSpace_apply]
  simp only [Int.cast_eq_zero]

theorem fluxVacuumProj_ketL2 (q : (∀ e, X e) × M) : fluxVacuumProj flux M (ketL2 q) =
    if electricEnergy flux q = 0 then ketL2 q else 0 := by
  classical
  ext q'
  rw [fluxVacuumProj_apply, ketL2_apply]
  by_cases h : q' = q
  · rw [h, ite_eq_left rfl]
    split_ifs
    · rw [ketL2_apply, ite_eq_left rfl]
    · rfl
  · rw [ite_eq_right h, ite_self]
    split_ifs
    · rw [ketL2_apply, ite_eq_right h]
    · rfl

theorem isSelfAdjoint_fluxVacuumProj : IsSelfAdjoint (fluxVacuumProj flux M) :=
  isSelfAdjoint_starProjection _

theorem isReducedResolventOf_fluxFlow :
    IsReducedResolventOf (fluxFlow flux M).generator (fluxVacuumProj flux M) 0
      (fluxResolvent flux M) := by
  rw [generator_diagonalFlow]
  have h1 := isReducedResolventOf_diagonalOperator one_pos (one_le_abs_electricEnergy flux M)
  rwa [Complex.ofReal_zero] at h1

/-- The electric energy has integer values. -/
theorem fluxFlow_two_pi (x : ℓ²((∀ e, X e) × M, ℂ)) : fluxFlow flux M (2 * Real.pi) x = x := by
  ext q
  rw [diagonalFlow_apply]
  have h1 : Complex.exp ((-(2 * Real.pi * electricEnergy flux q) : ℝ) * Complex.I) = 1 := by
    rw [← Complex.exp_int_mul_two_pi_mul_I (-electricEnergy flux q)]
    congr 1
    push_cast
    ring
  rw [h1, one_mul]

namespace ShiftsFluxOperator

variable {a : E → ℤ} {K : ℓ²((∀ e, X e) × M, ℂ) →L[ℂ] ℓ²((∀ e, X e) × M, ℂ)}

theorem commute_fluxVacuumProj (h : ShiftsFluxOperator flux 0 K) :
    Commute (fluxVacuumProj flux M) K := by
  refine ext_ketL2 fun q' ↦ ?_
  ext q
  change fluxVacuumProj flux M (K (ketL2 q')) q = K (fluxVacuumProj flux M (ketL2 q')) q
  rw [fluxVacuumProj_apply, fluxVacuumProj_ketL2]
  by_cases h0 : K (ketL2 q') q = 0
  · rw [h0, ite_self]
    split_ifs
    · rw [h0]
    · rw [map_zero]; rfl
  · rw [h.electricEnergy_eq h0]
    split_ifs
    · rfl
    · rw [map_zero]; rfl

theorem fluxVacuumProj_mul_mul (h : ShiftsFluxOperator flux a K) (ha : a ≠ 0) :
    fluxVacuumProj flux M * K * fluxVacuumProj flux M = 0 := by
  refine ext_ketL2 fun q' ↦ ?_
  ext q
  change fluxVacuumProj flux M (K (fluxVacuumProj flux M (ketL2 q'))) q = 0
  rw [fluxVacuumProj_apply, fluxVacuumProj_ketL2]
  split_ifs with h1 h2
  · by_contra h0
    refine ha (funext fun e ↦ ?_)
    have h3 := h q q' h0 e
    rw [electricEnergy_eq_zero_iff.mp h1 e, electricEnergy_eq_zero_iff.mp h2 e, zero_add] at h3
    exact h3.symm
  · rw [map_zero]; rfl
  · rfl

/-- **The energy of an excitation of the vacuum.** -/
theorem fluxResolvent_mul_mul (h : ShiftsFluxOperator flux a K) :
    fluxResolvent flux M * (K * fluxVacuumProj flux M) =
      ((∑ e, a e ^ 2 : ℤ) : ℂ)⁻¹ • (K * fluxVacuumProj flux M) := by
  refine ext_ketL2 fun q' ↦ ?_
  ext q
  rw [smul_apply, lp.coeFn_smul, Pi.smul_apply]
  change fluxResolvent flux M (K (fluxVacuumProj flux M (ketL2 q'))) q =
    _ • K (fluxVacuumProj flux M (ketL2 q')) q
  rw [fluxResolvent, levelResolvent_apply, fluxVacuumProj_ketL2, smul_eq_mul]
  split_ifs with h1
  · by_cases h0 : K (ketL2 q') q = 0
    · rw [h0, mul_zero, mul_zero]
    · have h2 : electricEnergy flux q = ∑ e, a e ^ 2 := sum_congr rfl fun e _ ↦ by
        rw [h q q' h0 e, electricEnergy_eq_zero_iff.mp h1 e, zero_add]
      rw [h2]
      push_cast
      rw [sub_zero]
  · rw [map_zero, lp.coeFn_zero, Pi.zero_apply, mul_zero, mul_zero]

end ShiftsFluxOperator

end Vacuum

/-! ### The gauge system -/

section System

variable [DecidableEq V] {AM : V → Type*} [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {link : ∀ e, GaugeLink D (ℓ²(X e, ℂ) →L[ℂ] ℓ²(X e, ℂ))} {matter : ∀ v, Matter D (AM v)}
  {rep : ∀ v, AM v →ₐ[ℂ] (ℓ²(Y v, ℂ) →L[ℂ] ℓ²(Y v, ℂ))} {τ : ∀ v, AM v}
  {u : ∀ e, ℓ²(X e, ℂ) →L[ℂ] ℓ²(X e, ℂ)}

/-- An operator of a link that changes its flux by `m`. -/
theorem shiftsFluxOperator_linkEmb {e : E} {K : ℓ²(X e, ℂ) →L[ℂ] ℓ²(X e, ℂ)} {m : ℤ}
    (h : ∀ x y, K (ketL2 x) y ≠ 0 → flux e y = flux e x + m) :
    ShiftsFluxOperator flux (Pi.single e m)
      ((squareSummableSystem Λ link matter rep).linkEmb e K) := fun q q' hq f ↦ by
  obtain ⟨h1, h2⟩ := Coordinate.of_op_ketL2_apply_ne_zero _ hq
  by_cases hf : f = e
  · subst hf
    rw [Pi.single_eq_same]
    exact h _ _ h2
  · rw [Pi.single_eq_of_ne hf, add_zero, ← h1]
    exact congrArg (flux f) (Function.update_of_ne hf _ _)

theorem shiftsFluxOperator_matterEmb (v : V) (K : AM v) :
    ShiftsFluxOperator flux 0 ((squareSummableSystem Λ link matter rep).matterEmb v K) :=
  fun q q' hq f ↦ by
    rw [← (Coordinate.of_op_ketL2_apply_ne_zero _ hq).1, Pi.zero_apply, add_zero]
    rfl

variable [Fintype E]

/-- An operator of a link that fixes the states of flux zero acts trivially on the vacuum. -/
theorem linkEmb_mul_fluxVacuumProj {e : E} {K : ℓ²(X e, ℂ) →L[ℂ] ℓ²(X e, ℂ)}
    (h : ∀ x, flux e x = 0 → K (ketL2 x) = ketL2 x) :
    (squareSummableSystem Λ link matter rep).linkEmb e K * fluxVacuumProj flux _ =
      fluxVacuumProj flux _ := by
  refine ext_ketL2 fun q ↦ ?_
  rw [mul_apply_eq_comp, fluxVacuumProj_ketL2]
  split_ifs with h1
  · exact Coordinate.op_ketL2_eq_self _ (h _ (electricEnergy_eq_zero_iff.mp h1 e))
  · rw [map_zero]

/-- **The electric vacuum of links with integer flux.** -/
theorem isElectricVacuum_squareSummableSystem
    (hℓ : ∀ e, IsFluxLinkOperator (flux e) (u e) (link e)) :
    (squareSummableSystem Λ link matter rep).IsElectricVacuum (ShiftsFluxOperator flux) u
      (fun e ↦ star (u e)) (fluxVacuumProj flux _) (fluxResolvent flux _) where
  one := .one
  zero := .zero
  add := .add
  smul := .smul
  mul := .mul
  U_eq e := (hℓ e).U_eq
  Urev_eq e := (hℓ e).Urev_eq
  raise e := shiftsFluxOperator_linkEmb (hℓ e).flux_raise
  lower e := by
    rw [← Pi.single_neg]
    refine shiftsFluxOperator_linkEmb fun x y hxy ↦ ?_
    rw [ProductVacuum.star_ketL2_apply] at hxy
    rw [(hℓ e).flux_raise y x fun h0 ↦ hxy (by rw [h0, star_zero])]
    ring
  matterEmb := shiftsFluxOperator_matterEmb
  isIdempotentElem := isReducedResolventOf_fluxFlow.isIdempotentElem
  proj_mul_res := isReducedResolventOf_fluxFlow.proj_mul_res
  res_mul_proj := isReducedResolventOf_fluxFlow.res_mul_proj
  commute_proj h := h.commute_fluxVacuumProj
  proj_mul_mul_proj h ha := h.fluxVacuumProj_mul_mul ha
  res_mul_mul_proj h _ := h.fluxResolvent_mul_mul
  lower_mul_raise e := linkEmb_mul_fluxVacuumProj (hℓ e).star_mul_self
  raise_mul_lower e := linkEmb_mul_fluxVacuumProj (hℓ e).mul_star_self

/-- **The evolution with the electric energy** acts on every link and fixes the matter. -/
theorem isLinkEvolution_squareSummableSystem :
    (squareSummableSystem Λ link matter rep).IsLinkEvolution (fluxFlow flux _) where
  link t e K := ⟨(diagonalFlow fun x ↦ (flux e x : ℝ) ^ 2).conj t K,
    Coordinate.conj_diagonalFlow_op _ (electricEnergy_set e) t K⟩
  matter t _ _ := Coordinate.conj_diagonalFlow_op_of_forall _ (fun _ _ ↦ rfl) t _

omit [Fintype E] in
/-- **Links with integer flux and canonical fermions are contractive.** -/
theorem isContractiveFermionSystem_squareSummableSystem
    (hℓ : ∀ e, IsFluxLinkOperator (flux e) (u e) (link e))
    (hm : ∀ v, IsFermionRepresentation (matter v) (τ v) (rep v)) :
    (squareSummableSystem Λ link matter rep).IsContractiveFermionSystem τ where
  isAdjointLink e a b := by
    change star ((linkCoordinate X Y e).op ((link e).U a b)) =
      (linkCoordinate X Y e).op ((link e).Urev b a)
    rw [← map_star, (hℓ e).U_eq, (hℓ e).Urev_eq]
    by_cases h : a = b
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      exact congrArg _ (star_zero (ℓ²(X e, ℂ) →L[ℂ] ℓ²(X e, ℂ)))
  isContraction_U e := by
    have h1 : (squareSummableSystem Λ link matter rep).U e =
        Matrix.diagonal fun _ ↦ (linkCoordinate X Y e).op (u e) := by
      ext a b : 1
      change (linkCoordinate X Y e).op ((link e).U a b) = _
      rw [(hℓ e).U_eq, Matrix.diagonal_apply]
      split_ifs
      · rfl
      · exact map_zero _
    rw [h1]
    exact .diagonal fun _ ↦ (NonUnitalStarAlgHom.norm_apply_le _ _).trans (hℓ e).norm_le_one
  isJWString v := (hm v).isJWString
  isSelfAdjointString v := by
    change star ((matterCoordinate X Y v).op (rep v (τ v))) = _
    rw [← map_star, (hm v).star_string]
    rfl
  isAdjointMatter v a := by
    change star ((matterCoordinate X Y v).op (rep v ((matter v).ψ a))) = _
    rw [← map_star, (hm v).star_ψ]
    rfl
  norm_ψ_le_one v a := by
    refine (NonUnitalStarAlgHom.norm_apply_le (matterCoordinate X Y v).op _).trans ?_
    have h2 : (matter v).ψ a * (matter v).ψ a = 0 := by
      have h := (hm v).isCAR.ψ_ψ a a
      rwa [← two_smul ℂ, smul_eq_zero_iff_right two_ne_zero] at h
    refine norm_le_one_of_car ?_ ?_
    · exact (map_mul (rep v) _ _).symm.trans ((congrArg (rep v) h2).trans (map_zero _))
    · have h3 := (hm v).isCAR.ψ_ψdag a a
      rw [ite_eq_left rfl] at h3
      have h4 := congrArg (rep v) h3
      rwa [map_add, map_mul, map_mul, map_one, ← (hm v).star_ψ] at h4

end System

end LGT
