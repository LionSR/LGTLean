/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FermionicKogutSusskind
import LGTLean.Gauge.TensorFunctional
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# An auxiliary gauge field in a one-dimensional representation

Two constructions of Zohar and Cirac enlarge a gauge theory by an auxiliary gauge field without
dynamics, coupled to the matter through a character of an auxiliary group `A`:

* the auxiliary `ℤ₂` field of arXiv:1805.05347, Sec. 4 (lines 364–450), which makes the
  fermions of `SU(2N + 1)` eliminable (`LGTLean/Gauge/Z2Extension.lean`);
* the auxiliary `U(1)` field of arXiv:1905.00652, lines 752–772, which embeds `SU(N)` into
  `U(N)`: "On each link of our `SU(N)` system we introduce an additional `U(1)` gauge field ...
  `U'(x, i) = U(x, i) e^{iφ(x, i)}` ... without adding any dynamics".

This file builds the enlargement for an arbitrary group `G`, representation `D`, auxiliary group
`A` and auxiliary link `μ`, a gauge link of `A` in a one-dimensional representation `χ`
(`LGT.GaugeLink χ B` with `χ : A →* Matrix Unit Unit ℂ`). The enlarged group is `G × A`,
represented by `D'(g, a) = χ(a) D(g)`; the enlarged link variable is `U' = U ⊗ V`, `V` the link
variable of `μ`; the matter is transformed by `Θ_g c(a)`, for a coupling `c` of the matter to `A`
(`LGT.Matter.AuxCharge`) with `c(a) ψ† c(a)⁻¹ = χ(a) ψ†`. For `U(1)` in the flux basis `μ` is the
untruncated integer link (`LGT.AbelianFlux.integerLink`), `V = e^{iφ}` raises the auxiliary flux
and `c(θ) = θ^{n}` on a fermion site; for `ℤ₂` it is the qubit with `V = Z` and `c(s) = τ^s`.

## Main definitions

* `LGT.auxRep D χ` — the representation `D'(g, a) = χ(a) D(g)` of `G × A`.
* `LGT.GaugeLink.auxExtension` — the enlarged link `R ⊗ B` with `U' = U ⊗ V`.
* `LGT.Matter.AuxCharge`, `LGT.Matter.auxExtension` — the coupling of a matter site to `A`, and
  the enlarged matter.
* `LGT.GaugeSystem.auxExtension` — the enlarged gauge system on `𝒜 ⊗ Q`, `Q` holding the
  auxiliary link of every link through commuting embeddings.
* `LGT.GaugeSystem.auxString` — the ordered product of `V` and `V⁻¹` along a path.
* `LGT.GaugeSystem.auxCharges`, `LGT.GaugeSystem.auxFlux` — the action of a configuration
  `a : V → A` on the matter, `∏_v c_v(a_v)`, and on the auxiliary links.
* `LGT.GaugeSystem.KogutSusskind.auxExtension` — the couplings of the enlarged Hamiltonian, the
  Hamiltonian `H_{U(N)}` of arXiv:1905.00652, line 770, for `U(1)`.

## Main results

* `LGT.GaugeSystem.auxExtension_wilsonLine`, `LGT.GaugeSystem.auxExtension_fermionHopping`:
  the enlarged Wilson lines and hopping terms carry the auxiliary string of their path.
* `LGT.GaugeSystem.KogutSusskind.auxExtension_fermionicHamiltonian`: the enlarged Hamiltonian.
* `LGT.GaugeSystem.KogutSusskind.tmul_mul_auxExtension_fermionicHamiltonian`: for every `ω`
  absorbing `V` and `V⁻¹` from the right, `(1 ⊗ ω) H' = H ⊗ ω`. For the functional of the
  configuration `φ = 0` this is `⟨{φ = 0}| H_{U(N)} = H_{SU(N)} ⟨{φ = 0}|`, the identity
  `⟨{φ=0}|H_{U(N)}|{φ=0}⟩ = H_{SU(N)}` of arXiv:1905.00652, lines 770–776, in a form that
  needs no state `|{φ = 0}⟩`.
* `LGT.GaugeSystem.KogutSusskind.auxExtension_fermionicHamiltonian_mul_tmul`: the same with `ω`
  absorbing from the left, `H' (1 ⊗ ω) = H ⊗ ω`.
* `LGT.GaugeSystem.KogutSusskind.commute_gauge_auxExtension_fermionicHamiltonian`: gauge
  invariance under `G × A`.
* `LGT.GaugeSystem.coe_auxExtension_gauge_inl`: the transformations `(g, 1)` are `Θ_g ⊗ 1`.
* `LGT.GaugeSystem.coe_auxExtension_gauge_inr`: the transformations `(1, a)` are
  `∏_v c_v(a_v) ⊗ Θ^{aux}_a`.
* `LGT.GaugeSystem.commute_gauge_auxCharges`: the transformations of `G` commute with the
  auxiliary charges.
* `LGT.GaugeSystem.tensor_auxCharges_tmul`: on the tensor product of matter and link spaces the
  auxiliary charges act on a product of matter states factor by factor.

## Deviations from the source

* **Local fix (magnetic term):** as for the `ℤ₂` field, every term of `H'` is built from `U'`,
  the plaquettes included. arXiv:1905.00652 replaces "any `SU(N)` operator `U` by the extended
  `U(N)` operator `U'`" (line 770), so for `U(1)` this is the source's prescription; for `ℤ₂` it
  is the local fix recorded in `docs/paper-gaps/zc18_bulk_sign_factors.tex`.

The `ℤ₂` field of arXiv:1805.05347 is the instance `A = ℤˣ`, `B = M₂(ℂ)`, `V = Z`
(`LGT.GaugeSystem.z2Extension` in `LGTLean/Gauge/Z2Extension.lean`); it has no definition of
its own.
-/

open Matrix
open scoped TensorProduct

noncomputable section

namespace LGT

variable {G : Type*} [Group G] {A : Type*} [Group A] {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The representation of `G × A` -/

/-- **The representation of `G × A`** on the colours of the matter, `D'(g, a) = χ(a) D(g)`, for a
one-dimensional representation `χ` of the auxiliary group `A`. For `A = U(1)` and `χ` the
defining character, `G = SU(N)` and `D` its defining representation, the image is `U(N)`
(arXiv:1905.00652, lines 766–768: "embed `SU(N)` in `U(N)`"). -/
def auxRep (D : G →* Matrix n n ℂ) (χ : A →* Matrix Unit Unit ℂ) : G × A →* Matrix n n ℂ where
  toFun x := χ x.2 () () • D x.1
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Matrix.mul_apply, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton]
    rw [smul_mul_smul_comm]

@[simp]
theorem auxRep_apply (D : G →* Matrix n n ℂ) (χ : A →* Matrix Unit Unit ℂ) (x : G × A) :
    auxRep D χ x = χ x.2 () () • D x.1 :=
  rfl

/-- The scalar of a one-dimensional representation is multiplicative. -/
theorem unitRep_mul_apply (χ : A →* Matrix Unit Unit ℂ) (a b : A) :
    χ (a * b) () () = χ a () () * χ b () () := by
  simp [Matrix.mul_apply]

theorem unitRep_inv_mul_apply (χ : A →* Matrix Unit Unit ℂ) (a : A) :
    χ a⁻¹ () () * χ a () () = 1 := by
  rw [← unitRep_mul_apply, inv_mul_cancel, map_one, Matrix.one_apply_eq]

namespace AuxField

/-! ### Matrices of tensors -/

section Matrices

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

omit [DecidableEq n] in
theorem map_tmul_mul_map_tmul (X Y : Matrix n n A) (b c : B) :
    X.map (· ⊗ₜ[ℂ] b) * Y.map (· ⊗ₜ[ℂ] c) = (X * Y).map (· ⊗ₜ[ℂ] (b * c)) := by
  ext i j
  simp [Matrix.mul_apply, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.sum_tmul]

theorem map_tmul_liftMatrix_mul (M : Matrix n n ℂ) (X : Matrix n n A) (c : ℂ) (b : B) :
    (liftMatrix A M * X).map (· ⊗ₜ[ℂ] (c • b)) =
      liftMatrix (A ⊗[ℂ] B) (c • M) * X.map (· ⊗ₜ[ℂ] b) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, liftMatrix_apply, TensorProduct.sum_tmul,
    Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Algebra.smul_def, ← Algebra.smul_def, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
    smul_smul]

theorem map_tmul_mul_liftMatrix (M : Matrix n n ℂ) (X : Matrix n n A) (c : ℂ) (b : B) :
    (X * liftMatrix A M).map (· ⊗ₜ[ℂ] (c • b)) =
      X.map (· ⊗ₜ[ℂ] b) * liftMatrix (A ⊗[ℂ] B) (c • M) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, liftMatrix_apply, TensorProduct.sum_tmul,
    Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Algebra.commutes, ← Algebra.smul_def, ← Algebra.commutes, ← Algebra.smul_def,
    TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, mul_comm]

theorem liftMatrix_smul_mulVec (M : Matrix n n ℂ) (v : n → A) (c : ℂ) :
    liftMatrix A (c • M) *ᵥ v = c • (liftMatrix A M *ᵥ v) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, liftMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    map_mul, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Algebra.smul_def, mul_assoc]

theorem vecMul_liftMatrix_smul (M : Matrix n n ℂ) (v : n → A) (c : ℂ) :
    v ᵥ* liftMatrix A (c • M) = c • (v ᵥ* liftMatrix A M) := by
  ext i
  simp only [Matrix.vecMul, dotProduct, liftMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    map_mul, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Algebra.smul_def, Algebra.left_comm]

end Matrices

/-! ### Units of a tensor product -/

section Units

variable {R B : Type*} [Ring R] [Algebra ℂ R] [Ring B] [Algebra ℂ B]

/-- The units `(g, a) ↦ f(g) ⊗ h(a)` of `R ⊗ B`. -/
def tensorUnits (f : G →* Rˣ) (h : A →* Bˣ) : G × A →* (R ⊗[ℂ] B)ˣ :=
  MonoidHom.noncommCoprod
    ((Units.map
      (Algebra.TensorProduct.includeLeft : R →ₐ[ℂ] R ⊗[ℂ] B).toRingHom.toMonoidHom).comp f)
    ((Units.map
      (Algebra.TensorProduct.includeRight : B →ₐ[ℂ] R ⊗[ℂ] B).toRingHom.toMonoidHom).comp h)
    fun _ _ ↦ Commute.units_of_val (by
      change _ * _ = _ * _
      simp [Algebra.TensorProduct.tmul_mul_tmul])

@[simp]
theorem coe_tensorUnits (f : G →* Rˣ) (h : A →* Bˣ) (x : G × A) :
    (tensorUnits f h x : R ⊗[ℂ] B) = (f x.1 : R) ⊗ₜ (h x.2 : B) := by
  simp [tensorUnits, Algebra.TensorProduct.tmul_mul_tmul]

theorem coe_tensorUnits_inv (f : G →* Rˣ) (h : A →* Bˣ) (x : G × A) :
    (↑(tensorUnits f h x)⁻¹ : R ⊗[ℂ] B) = (↑(f x.1)⁻¹ : R) ⊗ₜ (↑(h x.2)⁻¹ : B) := by
  rw [← map_inv, coe_tensorUnits, Prod.fst_inv, Prod.snd_inv, map_inv, map_inv]

theorem conjAlgEquiv_tensorUnits_tmul (f : G →* Rˣ) (h : A →* Bˣ) (x : G × A) (a : R)
    (b : B) :
    conjAlgEquiv ℂ (tensorUnits f h x) (a ⊗ₜ b) =
      conjAlgEquiv ℂ (f x.1) a ⊗ₜ conjAlgEquiv ℂ (h x.2) b := by
  rw [conjAlgEquiv_apply, coe_tensorUnits, coe_tensorUnits_inv,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  rfl

end Units

end AuxField

open AuxField

/-! ### The enlarged link -/

namespace GaugeLink

section OneDim

variable {χ : A →* Matrix Unit Unit ℂ} {B : Type*} [Ring B] [Algebra ℂ B] (μ : GaugeLink χ B)

/-- The left translations multiply the link variable of a one-dimensional link by the scalar
`χ(a⁻¹)`. -/
theorem conj_left_U_unit (a : A) :
    conjAlgEquiv ℂ (μ.left a) (μ.U () ()) = χ a⁻¹ () () • μ.U () () := by
  have h := congrFun (congrFun (μ.left_U a) ()) ()
  simpa [Matrix.mul_apply, liftMatrix_apply, Algebra.smul_def] using h

/-- The right translations multiply the link variable of a one-dimensional link by `χ(a)`. -/
theorem conj_right_U_unit (a : A) :
    conjAlgEquiv ℂ (μ.right a) (μ.U () ()) = χ a () () • μ.U () () := by
  have h := congrFun (congrFun (μ.right_U a) ()) ()
  simpa [Matrix.mul_apply, liftMatrix_apply, Algebra.smul_def, Algebra.commutes] using h

theorem conj_left_Urev_unit (a : A) :
    conjAlgEquiv ℂ (μ.left a) (μ.Urev () ()) = χ a () () • μ.Urev () () := by
  have h := congrFun (congrFun (μ.left_Urev a) ()) ()
  simpa [Matrix.mul_apply, liftMatrix_apply, Algebra.smul_def, Algebra.commutes] using h

theorem conj_right_Urev_unit (a : A) :
    conjAlgEquiv ℂ (μ.right a) (μ.Urev () ()) = χ a⁻¹ () () • μ.Urev () () := by
  have h := congrFun (congrFun (μ.right_Urev a) ()) ()
  simpa [Matrix.mul_apply, liftMatrix_apply, Algebra.smul_def] using h

end OneDim

variable {D : G →* Matrix n n ℂ} {R : Type*} [Ring R] [Algebra ℂ R] (ℓ : GaugeLink D R)
  {χ : A →* Matrix Unit Unit ℂ} {B : Type*} [Ring B] [Algebra ℂ B] (μ : GaugeLink χ B)

/-- **The enlarged link** `R ⊗ B`: the link `ℓ` with the auxiliary link `μ`, for the gauge group
`G × A`. The translations by `(g, a)` are `Θᴸ_g ⊗ μᴸ_a` and `Θᴿ_g ⊗ μᴿ_a`, and the link variable
is `U' = U ⊗ V` (`U'(x, i) = U(x, i) e^{iφ(x, i)}` of arXiv:1905.00652, line 768), which
transforms in the representation `D'(g, a) = χ(a) D(g)`. -/
def auxExtension : GaugeLink (auxRep D χ) (R ⊗[ℂ] B) where
  left := tensorUnits ℓ.left μ.left
  right := tensorUnits ℓ.right μ.right
  left_right_commute x y := Commute.units_of_val (by
    rw [coe_tensorUnits, coe_tensorUnits]
    exact (ℓ.left_right_commute x.1 y.1).units_val.tmul (μ.left_right_commute x.2 y.2).units_val)
  U := ℓ.U.map (· ⊗ₜ μ.U () ())
  Urev := ℓ.Urev.map (· ⊗ₜ μ.Urev () ())
  left_U x := by
    have h : (conjAlgEquiv ℂ (ℓ.left x.1)).mapMatrix ℓ.U = liftMatrix R (D x.1⁻¹) * ℓ.U :=
      ℓ.left_U x.1
    rw [auxRep_apply, Prod.fst_inv, Prod.snd_inv, ← map_tmul_liftMatrix_mul, ← h]
    ext i j
    simp only [AlgEquiv.mapMatrix_apply, Matrix.map_apply, conjAlgEquiv_tensorUnits_tmul,
      μ.conj_left_U_unit]
  right_U x := by
    have h : (conjAlgEquiv ℂ (ℓ.right x.1)).mapMatrix ℓ.U = ℓ.U * liftMatrix R (D x.1) :=
      ℓ.right_U x.1
    rw [auxRep_apply, ← map_tmul_mul_liftMatrix, ← h]
    ext i j
    simp only [AlgEquiv.mapMatrix_apply, Matrix.map_apply, conjAlgEquiv_tensorUnits_tmul,
      μ.conj_right_U_unit]
  left_Urev x := by
    have h : (conjAlgEquiv ℂ (ℓ.left x.1)).mapMatrix ℓ.Urev = ℓ.Urev * liftMatrix R (D x.1) :=
      ℓ.left_Urev x.1
    rw [auxRep_apply, ← map_tmul_mul_liftMatrix, ← h]
    ext i j
    simp only [AlgEquiv.mapMatrix_apply, Matrix.map_apply, conjAlgEquiv_tensorUnits_tmul,
      μ.conj_left_Urev_unit]
  right_Urev x := by
    have h : (conjAlgEquiv ℂ (ℓ.right x.1)).mapMatrix ℓ.Urev =
        liftMatrix R (D x.1⁻¹) * ℓ.Urev :=
      ℓ.right_Urev x.1
    rw [auxRep_apply, Prod.fst_inv, Prod.snd_inv, ← map_tmul_liftMatrix_mul, ← h]
    ext i j
    simp only [AlgEquiv.mapMatrix_apply, Matrix.map_apply, conjAlgEquiv_tensorUnits_tmul,
      μ.conj_right_Urev_unit]

/-- An invariant operator of the link, tensored with the identity of the auxiliary link, is
invariant for `G × A`: the electric terms of the original theory are electric terms of the
enlarged one ("the `J²` terms in `H_KS` are left only with the `SU(N)` generators",
arXiv:1905.00652, line 770). -/
theorem tmul_one_mem_auxExtension_invariants {a : R} (ha : a ∈ ℓ.invariants) :
    a ⊗ₜ (1 : B) ∈ (ℓ.auxExtension μ).invariants := by
  obtain ⟨hl, hr⟩ := (GaugeLink.mem_invariants_iff _).1 ha
  refine (GaugeLink.mem_invariants_iff _).2 ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · change Commute (tensorUnits ℓ.left μ.left x : R ⊗[ℂ] B) _
    rw [coe_tensorUnits]
    exact (hl x.1).tmul (Commute.one_right _)
  · change Commute (tensorUnits ℓ.right μ.right x : R ⊗[ℂ] B) _
    rw [coe_tensorUnits]
    exact (hr x.1).tmul (Commute.one_right _)

end GaugeLink

/-! ### The enlarged matter -/

namespace Matter

variable {D : G →* Matrix n n ℂ} {R : Type*} [Ring R] [Algebra ℂ R]

/-- **The coupling of a matter site to the auxiliary group** `A` through a one-dimensional
representation `χ`: units `c(a)` commuting with the gauge transformations of the site, under which
the creation multiplet acquires the phase `χ(a)` and the annihilation multiplet `χ(a⁻¹)`. For
`U(1)` and fermions this is `c(θ) = θ^{n}`, `n` the number of fermions of the site, the matter
part of the abelian Gauss law of the embedding of `SU(N)` into `U(N)` (arXiv:1905.00652,
lines 777–781, the charge `Q_0`). -/
structure AuxCharge (m : Matter D R) (χ : A →* Matrix Unit Unit ℂ) where
  /-- The action `c(a)` of the auxiliary group on the site. -/
  charge : A →* Rˣ
  /-- `c(a)` commutes with the gauge transformations of the site. -/
  commute : ∀ g a, Commute (m.charge g) (charge a)
  /-- `c(a) ψ†_i c(a)⁻¹ = χ(a) ψ†_i`. -/
  charge_ψdag : ∀ a i, conjAlgEquiv ℂ (charge a) (m.ψdag i) = χ a () () • m.ψdag i
  /-- `c(a) ψ_i c(a)⁻¹ = χ(a⁻¹) ψ_i`. -/
  charge_ψ : ∀ a i, conjAlgEquiv ℂ (charge a) (m.ψ i) = χ a⁻¹ () () • m.ψ i

variable {m : Matter D R} {χ : A →* Matrix Unit Unit ℂ}

/-- **The enlarged matter** for the gauge group `G × A`: the transformation by `(g, a)` is
`Θ_g c(a)`. The multiplets are unchanged; they transform in `D'(g, a) = χ(a) D(g)`. -/
def auxExtension (c : m.AuxCharge χ) : Matter (auxRep D χ) R where
  charge := MonoidHom.noncommCoprod m.charge c.charge c.commute
  ψ := m.ψ
  ψdag := m.ψdag
  charge_ψdag x := by
    funext i
    rw [auxRep_apply, vecMul_liftMatrix_smul, Function.comp_apply, MonoidHom.noncommCoprod_apply,
      conjAlgEquiv_mul, c.charge_ψdag, map_smul,
      ← Function.comp_apply (f := conjAlgEquiv ℂ (m.charge x.1)), m.charge_ψdag]
    rfl
  charge_ψ x := by
    funext i
    rw [auxRep_apply, Prod.fst_inv, Prod.snd_inv, liftMatrix_smul_mulVec, Function.comp_apply,
      MonoidHom.noncommCoprod_apply, conjAlgEquiv_mul, c.charge_ψ, map_smul,
      ← Function.comp_apply (f := conjAlgEquiv ℂ (m.charge x.1)), m.charge_ψ]
    rfl

theorem coe_auxExtension_charge (c : m.AuxCharge χ) (x : G × A) :
    ((m.auxExtension c).charge x : R) = m.charge x.1 * c.charge x.2 :=
  rfl

/-- An invariant operator commuting with the action of `A` is invariant for `G × A`. -/
theorem mem_auxExtension_invariants (c : m.AuxCharge χ) {a : R} (ha : a ∈ m.invariants)
    (hac : ∀ x, Commute a (c.charge x)) : a ∈ (m.auxExtension c).invariants :=
  (Matter.mem_invariants_iff _).2 fun x ↦ by
    rw [coe_auxExtension_charge]
    exact ((m.mem_invariants_iff.1 ha) x.1).mul_left (hac x.2).symm

/-- A string element commuting with the action of `A` is a string element of the enlarged
matter. -/
theorem IsJWString.auxExtension (c : m.AuxCharge χ) {τ : R} (hτ : m.IsJWString τ)
    (hτc : ∀ x, Commute τ (c.charge x)) : (m.auxExtension c).IsJWString τ where
  mul_self := hτ.mul_self
  mem_invariants := mem_auxExtension_invariants c hτ.mem_invariants hτc
  anticomm_ψ := hτ.anticomm_ψ
  anticomm_ψdag := hτ.anticomm_ψdag

end Matter

/-! ### The enlarged gauge system -/

namespace GaugeSystem

variable {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*}
  {AM : V → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra ℂ (AM v)] {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (GS : GaugeSystem Λ D AL AM 𝒜)
  {χ : A →* Matrix Unit Unit ℂ} {B : Type*} [Ring B] [Algebra ℂ B] (μ : GaugeLink χ B)
  (c : ∀ v, (GS.matter v).AuxCharge χ) {Q : Type*} [Ring Q] [Algebra ℂ Q] (q : E → B →ₐ[ℂ] Q)
  (hq : Pairwise fun e e' ↦ ∀ a b, Commute (q e a) (q e' b))

/-- **The gauge system with an auxiliary gauge field** of the group `A`. The observables are
`𝒜 ⊗ Q`, where `Q` holds a copy of the auxiliary link algebra `B` for every link through the
commuting embeddings `q`. The gauge group is `G × A`; the link `e` carries `AL e ⊗ B` with the
link variable `U' = U ⊗ V` (`LGT.GaugeLink.auxExtension`), and the matter at `v` transforms by
`Θ_g c_v(a)` (`LGT.Matter.auxExtension`). The Gauss law of `(g, 1)` is that of the original
system; that of `(1, a)` at `x` is the Gauss law of the auxiliary field with the charges `c_x`.
Sources: arXiv:1905.00652, lines 766–772 (`U(1)`); arXiv:1805.05347, lines 371–404 (`ℤ₂`). -/
def auxExtension : GaugeSystem Λ (auxRep D χ) (fun e ↦ AL e ⊗[ℂ] B) AM (𝒜 ⊗[ℂ] Q) where
  linkEmb e := Algebra.TensorProduct.map (GS.linkEmb e) (q e)
  matterEmb v := Algebra.TensorProduct.includeLeft.comp (GS.matterEmb v)
  link e := (GS.link e).auxExtension μ
  matter v := (GS.matter v).auxExtension (c v)
  link_commute e e' h a b := by
    induction a using TensorProduct.inductionOn with
    | tmul x y =>
      induction b using TensorProduct.inductionOn with
      | tmul x' y' =>
        simp only [Algebra.TensorProduct.map_tmul]
        exact (GS.link_commute h x x').tmul (hq h y y')
      | add b b' hb hb' => rw [map_add]; exact hb.add_right hb'
    | add a a' ha ha' => rw [map_add]; exact ha.add_left ha'
  matter_commute v v' h a b :=
    (GS.matter_commute h a b).map (Algebra.TensorProduct.includeLeft (S := ℂ))
  link_matter_commute e v a b := by
    induction a using TensorProduct.inductionOn with
    | tmul x y =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.comp_apply,
        Algebra.TensorProduct.includeLeft_apply]
      exact (GS.link_matter_commute e v x b).tmul (Commute.one_right (q e y))
    | add a a' ha ha' => rw [map_add]; exact ha.add_left ha'

@[simp]
theorem auxExtension_linkEmb_tmul (e : E) (a : AL e) (b : B) :
    (GS.auxExtension μ c q hq).linkEmb e (a ⊗ₜ b) = GS.linkEmb e a ⊗ₜ q e b :=
  rfl

@[simp]
theorem auxExtension_matterEmb (v : V) (a : AM v) :
    (GS.auxExtension μ c q hq).matterEmb v a = GS.matterEmb v a ⊗ₜ 1 :=
  rfl

/-- The enlarged link variable is `U' = U ⊗ V`. -/
theorem auxExtension_U (e : E) :
    (GS.auxExtension μ c q hq).U e = (GS.U e).map (· ⊗ₜ q e (μ.U () ())) := by
  ext i j
  rfl

theorem auxExtension_Urev (e : E) :
    (GS.auxExtension μ c q hq).Urev e = (GS.Urev e).map (· ⊗ₜ q e (μ.Urev () ())) := by
  ext i j
  rfl

/-- **The auxiliary string** of a path: the ordered product of the auxiliary link variables `V`
of the links followed forwards and `V⁻¹` of those followed backwards. For `U(1)` in the flux
basis it shifts the auxiliary fluxes along the path, `e^{i Σ_{ℓ ∈ p} ± φ_ℓ}`. -/
def auxString {x y : V} (p : Λ.Path x y) : Q :=
  p.transport (fun e ↦ q e (μ.U () ())) (fun e ↦ q e (μ.Urev () ()))

@[simp]
theorem auxString_nil (v : V) : auxString μ q (.nil v : Λ.Path v v) = 1 :=
  rfl

@[simp]
theorem auxString_forward (e : E) {w : V} (p : Λ.Path (Λ.dst e) w) :
    auxString μ q (.forward e p) = q e (μ.U () ()) * auxString μ q p :=
  rfl

@[simp]
theorem auxString_backward (e : E) {w : V} (p : Λ.Path (Λ.src e) w) :
    auxString μ q (.backward e p) = q e (μ.Urev () ()) * auxString μ q p :=
  rfl

/-- An element absorbing every `V` and `V⁻¹` from the right absorbs the auxiliary string of every
path: `ω · ∏_{ℓ ∈ p} V_ℓ^{±1} = ω`. For the functional of the configuration `φ = 0` of the
auxiliary `U(1)` field, this is `⟨φ = 0| e^{iφ} = ⟨φ = 0|` on every link. -/
theorem mul_auxString_of_forall {ω : Q} (hU : ∀ e, ω * q e (μ.U () ()) = ω)
    (hUrev : ∀ e, ω * q e (μ.Urev () ()) = ω) : ∀ {x y : V} (p : Λ.Path x y),
    ω * auxString μ q p = ω
  | _, _, .nil _ => mul_one ω
  | _, _, .forward e p => by
    rw [auxString_forward, ← mul_assoc, hU, mul_auxString_of_forall hU hUrev p]
  | _, _, .backward e p => by
    rw [auxString_backward, ← mul_assoc, hUrev, mul_auxString_of_forall hU hUrev p]

/-- An element absorbing every `V` and `V⁻¹` from the left absorbs the auxiliary string of every
path. -/
theorem auxString_mul_of_forall {ω : Q} (hU : ∀ e, q e (μ.U () ()) * ω = ω)
    (hUrev : ∀ e, q e (μ.Urev () ()) * ω = ω) : ∀ {x y : V} (p : Λ.Path x y),
    auxString μ q p * ω = ω
  | _, _, .nil _ => one_mul ω
  | _, _, .forward e p => by
    rw [auxString_forward, mul_assoc, auxString_mul_of_forall hU hUrev p, hU]
  | _, _, .backward e p => by
    rw [auxString_backward, mul_assoc, auxString_mul_of_forall hU hUrev p, hUrev]

/-- **The enlarged Wilson line** is `W'(p) = W(p) ⊗ ∏_{ℓ ∈ p} V_ℓ^{±1}`. -/
theorem auxExtension_wilsonLine : ∀ {x y : V} (p : Λ.Path x y),
    (GS.auxExtension μ c q hq).wilsonLine p = (GS.wilsonLine p).map (· ⊗ₜ auxString μ q p)
  | _, _, .nil _ => by
    ext i j
    by_cases h : i = j <;> simp [h, Algebra.TensorProduct.one_def]
  | _, _, .forward e p => by
    rw [wilsonLine_forward, wilsonLine_forward, auxExtension_wilsonLine p, auxExtension_U,
      map_tmul_mul_map_tmul, auxString_forward]
  | _, _, .backward e p => by
    rw [wilsonLine_backward, wilsonLine_backward, auxExtension_wilsonLine p, auxExtension_Urev,
      map_tmul_mul_map_tmul, auxString_backward]

/-- **The enlarged Wilson loop** is `Tr W'(p) = Tr W(p) ⊗ ∏_{ℓ ∈ p} V_ℓ^{±1}`. -/
theorem auxExtension_wilsonLoop {x : V} (p : Λ.Path x x) :
    (GS.auxExtension μ c q hq).wilsonLoop p = GS.wilsonLoop p ⊗ₜ auxString μ q p := by
  rw [wilsonLoop, wilsonLoop, auxExtension_wilsonLine, Matrix.trace, Matrix.trace,
    TensorProduct.sum_tmul]
  rfl

variable (τ : ∀ v, AM v)

theorem auxExtension_jwStringOn (s : Finset V) :
    (GS.auxExtension μ c q hq).jwStringOn τ s = GS.jwStringOn τ s ⊗ₜ 1 := by
  change _ = Algebra.TensorProduct.includeLeft (S := ℂ) (GS.jwStringOn τ s)
  rw [jwStringOn, jwStringOn]
  exact (Finset.map_noncommProd s _ _ (Algebra.TensorProduct.includeLeft (S := ℂ))).symm

section Order

variable [LinearOrder V] [Fintype V]

theorem auxExtension_jwCreation (x : V) (a : n) :
    (GS.auxExtension μ c q hq).jwCreation τ x a = GS.jwCreation τ x a ⊗ₜ 1 := by
  rw [jwCreation, jwCreation, jwString, jwString, auxExtension_jwStringOn]
  change _ * (GS.matterEmb x ((GS.matter x).ψdag a) ⊗ₜ 1) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rfl

theorem auxExtension_jwAnnihilation (y : V) (a : n) :
    (GS.auxExtension μ c q hq).jwAnnihilation τ y a = GS.jwAnnihilation τ y a ⊗ₜ 1 := by
  rw [jwAnnihilation, jwAnnihilation, jwString, jwString, auxExtension_jwStringOn]
  change _ * (GS.matterEmb y ((GS.matter y).ψ a) ⊗ₜ 1) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rfl

/-- **The enlarged hopping term** is `ψ†_x W'(p) ψ_y = ψ†_x W(p) ψ_y ⊗ ∏_{ℓ ∈ p} V_ℓ^{±1}`: for a
single link the term `ψ†_x U'(x, i) ψ_{x + e_i}` of `H_{U(N)}` (arXiv:1905.00652, line 770). -/
theorem auxExtension_fermionHopping {x y : V} (p : Λ.Path x y) :
    (GS.auxExtension μ c q hq).fermionHopping τ p =
      GS.fermionHopping τ p ⊗ₜ auxString μ q p := by
  have hc : (GS.auxExtension μ c q hq).jwCreation τ x = fun a ↦ GS.jwCreation τ x a ⊗ₜ 1 :=
    funext (GS.auxExtension_jwCreation μ c q hq τ x)
  have ha : (GS.auxExtension μ c q hq).jwAnnihilation τ y =
      fun a ↦ GS.jwAnnihilation τ y a ⊗ₜ 1 :=
    funext (GS.auxExtension_jwAnnihilation μ c q hq τ y)
  rw [fermionHopping, fermionHopping, hc, ha, auxExtension_wilsonLine]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Algebra.TensorProduct.tmul_mul_tmul,
    Finset.mul_sum, TensorProduct.sum_tmul, one_mul, mul_one]

end Order

/-- The link part of the transformation `(g, 1)` of the enlarged system is that of `g`,
tensored with the identity of the auxiliary field. -/
theorem auxExtension_gaugeLinks_inl [Fintype E] (g : V → G) :
    (GS.auxExtension μ c q hq).gaugeLinks (fun v ↦ (g v, (1 : A))) = GS.gaugeLinks g ⊗ₜ 1 := by
  change _ = Algebra.TensorProduct.includeLeft (S := ℂ) (GS.gaugeLinks g)
  rw [gaugeLinks, gaugeLinks, MonoidHom.comp_apply, MonoidHom.comp_apply,
    MonoidHom.noncommPiCoprod_apply, MonoidHom.noncommPiCoprod_apply, Finset.map_noncommProd]
  refine Finset.noncommProd_congr rfl (fun e _ ↦ ?_) _
  simp only [MonoidHom.pi_apply, linkUnitHom_apply, linkAct_apply, GaugeLink.leftRight_apply,
    Units.val_mul, Algebra.TensorProduct.includeLeft_apply]
  change (GS.auxExtension μ c q hq).linkEmb e
    ((tensorUnits (GS.link e).left μ.left (g (Λ.src e), 1) : AL e ⊗[ℂ] B) *
      tensorUnits (GS.link e).right μ.right (g (Λ.dst e), 1)) = _
  rw [coe_tensorUnits, coe_tensorUnits, map_one, Units.val_one, map_one, Units.val_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, auxExtension_linkEmb_tmul, map_one]

/-- The matter part of the transformation `(g, 1)` of the enlarged system is that of `g`,
tensored with the identity of the auxiliary field. -/
theorem auxExtension_gaugeMatter_inl [Fintype V] (g : V → G) :
    (GS.auxExtension μ c q hq).gaugeMatter (fun v ↦ (g v, (1 : A))) =
      GS.gaugeMatter g ⊗ₜ 1 := by
  change _ = Algebra.TensorProduct.includeLeft (S := ℂ) (GS.gaugeMatter g)
  rw [gaugeMatter, gaugeMatter, MonoidHom.comp_apply, MonoidHom.comp_apply,
    MonoidHom.noncommPiCoprod_apply, MonoidHom.noncommPiCoprod_apply, Finset.map_noncommProd]
  refine Finset.noncommProd_congr rfl (fun v _ ↦ ?_) _
  simp only [MonoidHom.pi_apply, matterUnitHom_apply, matterAct_apply,
    Algebra.TensorProduct.includeLeft_apply]
  change (GS.auxExtension μ c q hq).matterEmb v
    (((GS.matter v).auxExtension (c v)).charge (g v, 1)) = _
  rw [Matter.coe_auxExtension_charge, map_one, Units.val_one, mul_one, auxExtension_matterEmb]

/-- **The transformations `(g, 1)` are those of the original system**:
`Θ'_{(g, 1)} = Θ_g ⊗ 1`. The Gauss law of `(g, 1)` is the `SU(N)` Gauss law
(arXiv:1905.00652, lines 778–780). -/
theorem coe_auxExtension_gauge_inl [Fintype V] [Fintype E] (g : V → G) :
    ((GS.auxExtension μ c q hq).gauge (fun v ↦ (g v, (1 : A))) : 𝒜 ⊗[ℂ] Q) =
      (GS.gauge g : 𝒜) ⊗ₜ 1 := by
  rw [coe_gauge, coe_gauge, auxExtension_gaugeLinks_inl, auxExtension_gaugeMatter_inl,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-! ### The transformations of the auxiliary group -/

/-- **The auxiliary charges** `∏_v c_v(a_v)` of the matter, for a configuration `a : V → A` of the
auxiliary group: the matter part of the transformation `(1, a)` of the enlarged system, an
element of the original algebra `𝒜`. For `U(1)` and fermions it is `∏_v θ_v^{n_v}`, the matter
part of the abelian Gauss law (arXiv:1905.00652, lines 777–781). -/
def auxCharges [Fintype V] : (V → A) →* 𝒜 :=
  (MonoidHom.noncommPiCoprod GS.matterUnitHom GS.matterUnitHom_pairwise).comp
    (MonoidHom.pi fun v ↦ (c v).charge.comp (Pi.evalMonoidHom (fun _ : V ↦ A) v))

theorem auxCharges_apply [Fintype V] (a : V → A) :
    GS.auxCharges c a =
      MonoidHom.noncommPiCoprod GS.matterUnitHom GS.matterUnitHom_pairwise
        (fun v ↦ (c v).charge (a v)) :=
  rfl

/-- **The gauge transformations of `G` commute with the auxiliary charges**: `c_v(a)` commutes
with the transformations of the site `v`, and the operators of distinct vertices and of the links
commute with those of `v`. -/
theorem commute_gauge_auxCharges [Fintype V] [Fintype E] (g : V → G) (a : V → A) :
    Commute (GS.gauge g : 𝒜) (GS.auxCharges c a) := by
  rw [coe_gauge, auxCharges_apply, MonoidHom.noncommPiCoprod_apply]
  refine Commute.mul_left ?_ ?_
  · exact Finset.noncommProd_commute _ _ _ _ fun v _ ↦
      (GS.commute_matterEmb_gaugeLinks g v _).symm
  · rw [gaugeMatter, MonoidHom.comp_apply, MonoidHom.noncommPiCoprod_apply]
    refine (Finset.noncommProd_commute _ _ _ _ fun v _ ↦ ?_).symm
    refine (Finset.noncommProd_commute _ _ _ _ fun w _ ↦ ?_).symm
    simp only [MonoidHom.pi_apply, matterUnitHom_apply, matterAct_apply]
    by_cases h : w = v
    · subst h
      exact ((c w).commute (g w) (a w)).units_val.map (GS.matterEmb w)
    · exact GS.matter_commute (Ne.symm h) _ _

section Tensor

variable {ML : E → Type*} {MM : V → Type*} [∀ e, AddCommGroup (ML e)] [∀ e, Module ℂ (ML e)]
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] [DecidableEq V] [DecidableEq E]
  (link : ∀ e, GaugeLink D (Module.End ℂ (ML e))) (matter : ∀ v, Matter D (Module.End ℂ (MM v)))

variable (Λ) in
/-- **The auxiliary charges on the tensor product of matter and link spaces** act on a product
of matter states factor by factor, `∏_v c_v(a_v) (⊗_v m_v ⊗ y) = ⊗_v c_v(a_v) m_v ⊗ y`, and
leave the link factor `y` unchanged. -/
theorem tensor_auxCharges_tmul [Fintype V] (c : ∀ v, (matter v).AuxCharge χ) (a : V → A)
    (m : ∀ v, MM v) (y : ⨂[ℂ] e, ML e) :
    ((GaugeSystem.tensor Λ link matter).auxCharges c a)
        (PiTensorProduct.tprod ℂ m ⊗ₜ[ℂ] y) =
      PiTensorProduct.tprod ℂ (fun v ↦ ((c v).charge (a v) : Module.End ℂ (MM v)) (m v)) ⊗ₜ[ℂ]
        y := by
  have h : (GaugeSystem.tensor Λ link matter).auxCharges c a = Finset.univ.noncommProd
      (fun v ↦ (GaugeSystem.tensor Λ link matter).matterEmb v
        ((c v).charge (a v) : Module.End ℂ (MM v)))
      (fun _ _ _ _ h ↦ (GaugeSystem.tensor Λ link matter).matter_commute h _ _) :=
    MonoidHom.noncommPiCoprod_apply
      (hcomm := (GaugeSystem.tensor Λ link matter).matterUnitHom_pairwise) _ _
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r l =>
    rw [TensorProduct.tmul_smul, map_smul, h]
    erw [tensor_noncommProd_matterEmb_tprod Λ link matter
      (fun v ↦ ((c v).charge (a v) : Module.End ℂ (MM v)))]
    simp
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, hx, hy, TensorProduct.tmul_add]

end Tensor

variable (Λ) in
/-- **The auxiliary flux transformation** of a configuration `a : V → A`: the product over the
links of the translation `μᴸ(a_{src e}) μᴿ(a_{dst e})` of the auxiliary link of `e`, the link part
of the transformation `(1, a)` of the enlarged system, an element of `Q`. -/
def auxFlux [Fintype E] : (V → A) →* Q :=
  (MonoidHom.noncommPiCoprod (fun e ↦ ((q e : B →* Q)).comp (Units.coeHom B))
      (fun _ _ h x y ↦ hq h x y)).comp
    (MonoidHom.pi fun e ↦ μ.leftRight.comp
      ((Pi.evalMonoidHom (fun _ : V ↦ A) (Λ.src e)).prod
        (Pi.evalMonoidHom (fun _ : V ↦ A) (Λ.dst e))))

theorem auxFlux_apply [Fintype E] (a : V → A) :
    auxFlux Λ μ q hq a =
      MonoidHom.noncommPiCoprod (fun e ↦ ((q e : B →* Q)).comp (Units.coeHom B))
        (fun _ _ h x y ↦ hq h x y) (fun e ↦ μ.leftRight (a (Λ.src e), a (Λ.dst e))) :=
  rfl

/-- The link part of the transformation `(1, a)` of the enlarged system is the auxiliary flux
transformation of `a`. -/
theorem auxExtension_gaugeLinks_inr [Fintype E] (a : V → A) :
    (GS.auxExtension μ c q hq).gaugeLinks (fun v ↦ ((1 : G), a v)) = 1 ⊗ₜ auxFlux Λ μ q hq a := by
  change _ = Algebra.TensorProduct.includeRight (auxFlux Λ μ q hq a)
  rw [gaugeLinks, MonoidHom.comp_apply, auxFlux_apply, MonoidHom.noncommPiCoprod_apply]
  erw [MonoidHom.noncommPiCoprod_apply]
  rw [Finset.map_noncommProd]
  refine Finset.noncommProd_congr rfl (fun e _ ↦ ?_) _
  simp only [MonoidHom.pi_apply, linkUnitHom_apply, linkAct_apply, GaugeLink.leftRight_apply,
    Units.val_mul, MonoidHom.comp_apply, Units.coeHom_apply, MonoidHom.coe_ofClass,
    Algebra.TensorProduct.includeRight_apply]
  change (GS.auxExtension μ c q hq).linkEmb e
    ((tensorUnits (GS.link e).left μ.left (1, a (Λ.src e)) : AL e ⊗[ℂ] B) *
      tensorUnits (GS.link e).right μ.right (1, a (Λ.dst e))) = _
  rw [coe_tensorUnits, coe_tensorUnits, map_one, Units.val_one, map_one, Units.val_one,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, auxExtension_linkEmb_tmul, map_one, map_mul]

/-- The matter part of the transformation `(1, a)` of the enlarged system is the auxiliary
charge of `a`. -/
theorem auxExtension_gaugeMatter_inr [Fintype V] (a : V → A) :
    (GS.auxExtension μ c q hq).gaugeMatter (fun v ↦ ((1 : G), a v)) = GS.auxCharges c a ⊗ₜ 1 := by
  change _ = Algebra.TensorProduct.includeLeft (S := ℂ) (GS.auxCharges c a)
  rw [gaugeMatter, auxCharges_apply, MonoidHom.comp_apply, MonoidHom.noncommPiCoprod_apply,
    MonoidHom.noncommPiCoprod_apply, Finset.map_noncommProd]
  refine Finset.noncommProd_congr rfl (fun v _ ↦ ?_) _
  simp only [MonoidHom.pi_apply, matterUnitHom_apply, matterAct_apply,
    Algebra.TensorProduct.includeLeft_apply]
  change (GS.auxExtension μ c q hq).matterEmb v
    (((GS.matter v).auxExtension (c v)).charge (1, a v)) = _
  rw [Matter.coe_auxExtension_charge, map_one, Units.val_one, one_mul, auxExtension_matterEmb]

/-- **The transformations `(1, a)` of the auxiliary group**: `Θ'_{(1, a)}` is the auxiliary
charge of the matter tensored with the auxiliary flux transformation,
`Θ'_{(1, a)} = (∏_v c_v(a_v)) ⊗ (∏_e μᴸ(a_{src e}) μᴿ(a_{dst e}))`. Its Gauss law is that of the
auxiliary field with the charges `c` (arXiv:1905.00652, lines 777–781). -/
theorem coe_auxExtension_gauge_inr [Fintype V] [Fintype E] (a : V → A) :
    ((GS.auxExtension μ c q hq).gauge (fun v ↦ ((1 : G), a v)) : 𝒜 ⊗[ℂ] Q) =
      GS.auxCharges c a ⊗ₜ auxFlux Λ μ q hq a := by
  rw [coe_gauge, auxExtension_gaugeLinks_inr, auxExtension_gaugeMatter_inr,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

namespace KogutSusskind

variable {GS} {P H : Type*} (K : GS.KogutSusskind P H)

/-- **The couplings of the enlarged Hamiltonian**: the electric terms `E_e ⊗ 1`, the mass
terms, and the magnetic and hopping terms along the same paths with the same couplings, now built
from the link variables `U' = U ⊗ V`. The mass terms must commute with the action of `A`. This is
the Hamiltonian `H_{U(N)}` obtained from `H_{SU(N)}` "by replacing any `SU(N)` operator `U` by the
extended `U(N)` operator `U'`, without adding any dynamics" (arXiv:1905.00652, line 770). -/
def auxExtension (hmass : ∀ v x, Commute (K.mass v) ((c v).charge x)) :
    (GS.auxExtension μ c q hq).KogutSusskind P H where
  electric e := K.electric e ⊗ₜ 1
  electric_mem e := (GS.link e).tmul_one_mem_auxExtension_invariants μ (K.electric_mem e)
  mass := K.mass
  mass_mem v := Matter.mem_auxExtension_invariants (c v) (K.mass_mem v) (hmass v)
  plaquette := K.plaquette
  plaquetteCoupling := K.plaquetteCoupling
  hop := K.hop
  hopCoupling := K.hopCoupling

variable [LinearOrder V] [Fintype V] [Fintype E] [Fintype P] [Fintype H]
  (hmass : ∀ v x, Commute (K.mass v) ((c v).charge x))

/-- **The enlarged Hamiltonian**: `H'` is `H` with every Wilson loop and every hopping term
multiplied by the auxiliary string of its path, the electric and mass terms tensored with the
identity. Source: arXiv:1905.00652, line 770. -/
theorem auxExtension_fermionicHamiltonian :
    (K.auxExtension μ c q hq hmass).fermionicHamiltonian τ =
      ∑ e, GS.linkEmb e (K.electric e) ⊗ₜ 1 + (∑ v, GS.matterEmb v (K.mass v) ⊗ₜ 1 +
        (∑ p, K.plaquetteCoupling p •
            (GS.wilsonLoop (K.plaquette p).2 ⊗ₜ auxString μ q (K.plaquette p).2) +
          ∑ h, K.hopCoupling h •
            (GS.fermionHopping τ (K.hop h).2.2 ⊗ₜ auxString μ q (K.hop h).2.2))) := by
  rw [fermionicHamiltonian_eq]
  simp only [KogutSusskind.auxExtension, auxExtension_linkEmb_tmul, map_one,
    auxExtension_matterEmb, auxExtension_wilsonLoop, auxExtension_fermionHopping]

/-- **Evaluating the auxiliary field at a configuration absorbing its link variables gives the
original Hamiltonian**: for every `ω` with `ω V_ℓ = ω = ω V_ℓ⁻¹` on every link,
`(1 ⊗ ω) H' = H ⊗ ω`. For `ω` the rank-one operator `|0⟩⟨φ = 0|` of the auxiliary `U(1)`
field, with `⟨φ = 0|` the functional summing the coefficients in the flux basis, this is
`⟨{φ = 0}| H_{U(N)} = H_{SU(N)} ⟨{φ = 0}|`: the identity
`⟨{φ = 0}| H_{U(N)} |{φ = 0}⟩ = H_{SU(N)}` of arXiv:1905.00652, lines 770–776, which
`H_{U(N)}` "completely commutes with all the `φ` operators" makes possible. -/
theorem tmul_mul_auxExtension_fermionicHamiltonian {ω : Q}
    (hU : ∀ e, ω * q e (μ.U () ()) = ω) (hUrev : ∀ e, ω * q e (μ.Urev () ()) = ω) :
    (1 ⊗ₜ ω) * (K.auxExtension μ c q hq hmass).fermionicHamiltonian τ =
      K.fermionicHamiltonian τ ⊗ₜ ω := by
  rw [K.auxExtension_fermionicHamiltonian μ c q hq τ hmass, K.fermionicHamiltonian_eq]
  simp only [mul_add, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    mul_auxString_of_forall μ q hU hUrev, TensorProduct.add_tmul, TensorProduct.sum_tmul,
    mul_smul_comm, TensorProduct.smul_tmul']

/-- **The same with `ω` on the right**: for every `ω` with `V_ℓ ω = ω = V_ℓ⁻¹ ω`,
`H' (1 ⊗ ω) = H ⊗ ω`. For `ℤ₂` and the projection onto the configuration without loops this is
`LGT.GaugeSystem.KogutSusskind.z2Extension_fermionicHamiltonian_mul_tmul`. -/
theorem auxExtension_fermionicHamiltonian_mul_tmul {ω : Q}
    (hU : ∀ e, q e (μ.U () ()) * ω = ω) (hUrev : ∀ e, q e (μ.Urev () ()) * ω = ω) :
    (K.auxExtension μ c q hq hmass).fermionicHamiltonian τ * (1 ⊗ₜ ω) =
      K.fermionicHamiltonian τ ⊗ₜ ω := by
  rw [K.auxExtension_fermionicHamiltonian μ c q hq τ hmass, K.fermionicHamiltonian_eq]
  simp only [add_mul, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    auxString_mul_of_forall μ q hU hUrev, TensorProduct.add_tmul, TensorProduct.sum_tmul,
    TensorProduct.smul_tmul']

/-- **Gauge invariance of the enlarged Hamiltonian** under `G × A`, for string elements
commuting with the action of `A`: the Gauss laws of the original group and those of the
auxiliary field. For `U(1)` this is the full `U(N)` gauge invariance of `H_{U(N)}`
(arXiv:1905.00652, lines 778–781). -/
theorem commute_gauge_auxExtension_fermionicHamiltonian
    (hJW : ∀ v, (GS.matter v).IsJWString (τ v)) (hτc : ∀ v x, Commute (τ v) ((c v).charge x))
    (g : V → G × A) :
    Commute ((GS.auxExtension μ c q hq).gauge g : 𝒜 ⊗[ℂ] Q)
      ((K.auxExtension μ c q hq hmass).fermionicHamiltonian τ) :=
  (K.auxExtension μ c q hq hmass).commute_gauge_fermionicHamiltonian τ
    (fun v ↦ ((hJW v).auxExtension (c v) (hτc v)).mem_invariants) g

end KogutSusskind

end GaugeSystem

end LGT
