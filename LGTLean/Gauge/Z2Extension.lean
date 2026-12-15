/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FermionicKogutSusskind
import LGTLean.Gauge.PathSteps
import LGTLean.Net.TensorSites
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Int.Order.Units
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The auxiliary `ℤ₂` gauge field

The elimination of the fermions (`LGT.GaugeSystem.globalConj_fermionicHamiltonian`) needs a
central element `z` of the gauge group with `D(z) = -1` on the fermions. Groups without one, such
as `SU(2N + 1)`, are handled in arXiv:1805.05347, Sec. 4 (lines 364–450) by coupling the
fermions to an auxiliary `ℤ₂` gauge field: a qubit on every link, the link variables
`U'_ℓ = Z_ℓ U_ℓ`, and the Gauss law `A_x e^{iπ n_x} = 1` with `A_x` the product of the `X` of the
links at `x`. This file builds the enlarged system for an arbitrary group `G`, representation `D`
and gauge system; the group is `G × ℤ₂`, with `ℤ₂` written `ℤˣ = {1, -1}`, and the element
`z = (1, -1)` is represented by `D'(z) = -1`.

## Main definitions

* `LGT.z2Rep D`: the representation `D'(g, s) = s D(g)` of `G × ℤ₂`.
* `LGT.GaugeLink.z2Extension`: the link `A ⊗ M₂(ℂ)`, translated by `Θ_g ⊗ X^s`, with
  `U' = U ⊗ Z`.
* `LGT.Matter.z2Extension`: the matter transformed by `Θ_g τ^s`, `τ` the parity of the site.
* `LGT.GaugeSystem.z2Extension`: the enlarged system on `𝒜 ⊗ Q`, `Q` holding a qubit for every
  link through commuting embeddings `q e : M₂(ℂ) →ₐ Q`; `LGT.Z2Extension.qubitSite` supplies
  them on `⨂_e ℂ²`.
* `LGT.GaugeSystem.KogutSusskind.z2Extension`: the couplings of the enlarged Hamiltonian `H'`.

## Main results

* `LGT.GaugeLink.z2Extension_left_one_neg_one`: the operator `P'` is `1 ⊗ X`.
* `LGT.GaugeSystem.z2Extension_wilsonLoop`, `LGT.GaugeSystem.z2Extension_fermionHopping`:
  the enlarged Wilson loops and hopping terms carry the string `∏_{ℓ ∈ p} Z_ℓ` of their path.
* `LGT.GaugeSystem.z2Extension_gauge_one_neg_one`: the global `ℤ₂` transformation is the total
  parity of the fermions.
* `LGT.GaugeSystem.KogutSusskind.z2Extension_fermionicHamiltonian_mul_tmul`: on a state of
  the auxiliary field fixed by every `Z_ℓ`, `H' (1 ⊗ ω) = H ⊗ ω`.
* `LGT.GaugeSystem.KogutSusskind.z2Extension_fermionicHamiltonian_mul_sum_gauge`:
  `H' W = W H` for `W` the average of the `ℤ₂` gauge transformations applied to `1 ⊗ ω`, the
  intertwining of arXiv:1805.05347, lines 414–444.

## Deviations from the source

Recorded in `docs/paper-gaps/zc18_bulk_sign_factors.tex`.

* **Local fix (magnetic term):** the source keeps `H_B` built from `U`; here every term is built
  from `U'`, so the Wilson loops are `Tr W(p) ⊗ ∏_{ℓ ∈ p} Z_ℓ`. They agree on the states obeying
  the dual Gauss law `Gauss3`, and `H'` is a Kogut–Susskind Hamiltonian of the enlarged system,
  to which the generic elimination applies as it stands.
* **Scope restriction (closed links, parity):** every link of a `LGT.Lattice` has two ends, so
  the product of the `ℤ₂` Gauss laws over all vertices is the total parity of the fermions, and
  the enlarged physical space sees only the states of even total parity. The source's open
  boundary conditions have dangling links at the boundary (Fig. 3a) and no such constraint; they
  are recovered by an outside vertex (`LGTLean/Reduction/FermionElimination/Z2OpenLattice.lean`).
* The unitary equivalence of `H` and `H'` on the physical spaces is stated here as the algebraic
  intertwining `H' W = W H`. The isometry and the range of `W` (lines 414–440) are in
  `LGTLean/Reduction/FermionElimination/Z2Equivalence.lean` and `Z2Loops.lean`, without the loop
  basis; the topological sectors of periodic boundary conditions (line 446) are in
  `LGTLean/Reduction/FermionElimination/Z2Sectors.lean` and `Z2TorusSectors.lean`.
-/

open Matrix
open scoped TensorProduct

noncomputable section

namespace LGT

/-! ### The sign of `ℤˣ` -/

section Sign

variable {M : Type*} [Monoid M]

/-- The homomorphism from `ℤˣ = {1, -1}` sending `-1` to an involution `u`. -/
def signHom (u : Mˣ) (hu : u * u = 1) : ℤˣ →* Mˣ where
  toFun s := if s = 1 then 1 else u
  map_one' := by simp
  map_mul' s t := by
    have h : (-1 : ℤˣ) ≠ 1 := by decide
    rcases Int.units_eq_one_or s with rfl | rfl <;>
      rcases Int.units_eq_one_or t with rfl | rfl <;> simp [h, hu]

@[simp]
theorem signHom_neg_one (u : Mˣ) (hu : u * u = 1) : signHom u hu (-1) = u := by
  have h : (-1 : ℤˣ) ≠ 1 := by decide
  simp [signHom, h]

/-- An element commuting with an involution commutes with its powers. -/
theorem commute_signHom {u : Mˣ} (hu : u * u = 1) {a : M} (h : Commute a u) (s : ℤˣ) :
    Commute a (signHom u hu s) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · simpa using h

/-- Conjugation by the powers of an involution `u` that anticommutes with `a` multiplies `a` by
the sign. -/
theorem conjAlgEquiv_signHom {A : Type*} [Ring A] [Algebra ℂ A] {u : Aˣ} (hu : u * u = 1)
    {a : A} (h : (u : A) * a = -(a * u)) (s : ℤˣ) :
    conjAlgEquiv ℂ (signHom u hu s) a = ((s : ℤ) : ℂ) • a := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · rw [signHom_neg_one, conjAlgEquiv_apply, h]
    simp [mul_assoc]

end Sign

/-! ### The representation of `G × ℤ₂` -/

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]

/-- **The representation of `G × ℤ₂`** on the colours of the fermions, `D'(g, s) = s D(g)` for
`s ∈ ℤˣ = {1, -1}`: the auxiliary gauge field couples to the fermions through the sign
`(-1)^{n_x}` of the `ℤ₂` Gauss law (arXiv:1805.05347, `Gauss2`, lines 389–398), and the element
`(1, -1)` is represented by `-1`. -/
def z2Rep (D : G →* Matrix n n ℂ) : G × ℤˣ →* Matrix n n ℂ where
  toFun x := ((x.2 : ℤ) : ℂ) • D x.1
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, Int.cast_mul, map_mul]
    rw [smul_mul_smul_comm]

@[simp]
theorem z2Rep_apply (D : G →* Matrix n n ℂ) (x : G × ℤˣ) :
    z2Rep D x = ((x.2 : ℤ) : ℂ) • D x.1 :=
  rfl

/-- **`D'(1, -1) = -1`**: the element `z = (1, -1)` of `G × ℤ₂` that the elimination of the
fermions needs (arXiv:1805.05347, line 406). -/
theorem z2Rep_one_neg_one (D : G →* Matrix n n ℂ) : z2Rep D (1, -1) = -1 := by
  simp

theorem one_neg_one_mul_self : ((1 : G), (-1 : ℤˣ)) * (1, -1) = 1 := by
  ext <;> simp

/-! ### The qubit of a link -/

namespace Z2Extension

/-- The algebra of the qubit of the auxiliary gauge field on a link. -/
abbrev Qubit : Type :=
  Matrix (Fin 2) (Fin 2) ℂ

/-- The Pauli matrix `X`, with `X|0⟩ = |1⟩`. -/
def pauliX : Qubit :=
  !![0, 1; 1, 0]

/-- The Pauli matrix `Z`, with `Z|0⟩ = |0⟩`. -/
def pauliZ : Qubit :=
  !![1, 0; 0, -1]

theorem pauliX_mul_self : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX]

theorem pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ]

theorem pauliX_mul_pauliZ : pauliX * pauliZ = -(pauliZ * pauliX) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, pauliZ]

/-- `X` as a unit. -/
def pauliXUnit : Qubitˣ :=
  ⟨pauliX, pauliX, pauliX_mul_self, pauliX_mul_self⟩

theorem pauliXUnit_mul_self : pauliXUnit * pauliXUnit = 1 :=
  Units.ext pauliX_mul_self

/-- The translations `s ↦ X^s` of the qubit by `ℤ₂`. -/
abbrev flip : ℤˣ →* Qubitˣ :=
  signHom pauliXUnit pauliXUnit_mul_self

/-- `X^s Z X^{-s} = s Z`. -/
theorem conjAlgEquiv_flip_pauliZ (s : ℤˣ) :
    conjAlgEquiv ℂ (flip s) pauliZ = ((s : ℤ) : ℂ) • pauliZ :=
  conjAlgEquiv_signHom _ pauliX_mul_pauliZ s

theorem commute_flip (s t : ℤˣ) : Commute (flip s : Qubit) (flip t) := by
  change (flip s : Qubit) * flip t = flip t * flip s
  rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul, mul_comm]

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

/-! ### The translations of the enlarged link -/

section Translation

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The translation `(g, s) ↦ f(g) ⊗ X^s` of the enlarged link `A ⊗ M₂(ℂ)`. -/
def translation (f : G →* Aˣ) : G × ℤˣ →* (A ⊗[ℂ] Qubit)ˣ :=
  MonoidHom.noncommCoprod
    ((Units.map
      (Algebra.TensorProduct.includeLeft : A →ₐ[ℂ] A ⊗[ℂ] Qubit).toRingHom.toMonoidHom).comp f)
    ((Units.map
      (Algebra.TensorProduct.includeRight : Qubit →ₐ[ℂ] A ⊗[ℂ] Qubit).toRingHom.toMonoidHom).comp
        flip)
    fun _ _ ↦ Commute.units_of_val (by
      change _ * _ = _ * _
      simp [Algebra.TensorProduct.tmul_mul_tmul])

@[simp]
theorem coe_translation (f : G →* Aˣ) (x : G × ℤˣ) :
    (translation f x : A ⊗[ℂ] Qubit) = (f x.1 : A) ⊗ₜ (flip x.2 : Qubit) := by
  simp [translation, Algebra.TensorProduct.tmul_mul_tmul]

theorem coe_translation_inv (f : G →* Aˣ) (x : G × ℤˣ) :
    (↑(translation f x)⁻¹ : A ⊗[ℂ] Qubit) = (↑(f x.1)⁻¹ : A) ⊗ₜ (↑(flip x.2)⁻¹ : Qubit) := by
  rw [← map_inv, coe_translation, Prod.fst_inv, Prod.snd_inv, map_inv, map_inv]

theorem conjAlgEquiv_translation_tmul (f : G →* Aˣ) (x : G × ℤˣ) (a : A) (b : Qubit) :
    conjAlgEquiv ℂ (translation f x) (a ⊗ₜ b) =
      conjAlgEquiv ℂ (f x.1) a ⊗ₜ conjAlgEquiv ℂ (flip x.2) b := by
  rw [conjAlgEquiv_apply, coe_translation, coe_translation_inv,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  rfl

end Translation

/-! ### Qubits on the tensor product -/

section Sites

variable (E : Type*) [DecidableEq E]

/-- The state space of the auxiliary field: a qubit `ℂ²` for every link. -/
abbrev QubitSpace : Type _ :=
  ⨂[ℂ] _ : E, (Fin 2 → ℂ)

/-- The qubit of the link `e`, acting on its factor of `⨂_e ℂ²`. -/
def qubitSite (e : E) : Qubit →ₐ[ℂ] Module.End ℂ (QubitSpace E) :=
  (ManyBody.siteEnd (M := fun _ : E ↦ Fin 2 → ℂ) e).comp Matrix.toLinAlgEquiv'.toAlgHom

/-- The qubits of different links commute. -/
theorem qubitSite_commute :
    Pairwise fun e e' ↦ ∀ a b, Commute (qubitSite E e a) (qubitSite E e' b) :=
  fun _ _ h _ _ ↦ ManyBody.commute_siteEnd h _ _

instance [Finite E] : Nontrivial (QubitSpace E) := by
  have := Fintype.ofFinite E
  exact nontrivial_of_ne _ 0
    ((Basis.piTensorProduct fun _ : E ↦ Pi.basisFun ℂ (Fin 2)).ne_zero fun _ ↦ 0)

end Sites

end Z2Extension

open Z2Extension

/-! ### The enlarged link -/

namespace GaugeLink

variable {D : G →* Matrix n n ℂ} {A : Type*} [Ring A] [Algebra ℂ A] (ℓ : GaugeLink D A)

/-- **The enlarged link** `A ⊗ M₂(ℂ)`: the link of `ℓ` with a qubit, for the gauge group
`G × ℤ₂`. The left and right translations by `(g, s)` are `Θᴸ_g ⊗ X^s` and `Θᴿ_g ⊗ X^s`, and the
link variable is `U' = U ⊗ Z` (`U'_ℓ = Z_ℓ U_ℓ` of arXiv:1805.05347, lines 380–388), which
transforms in the representation `D'(g, s) = s D(g)`. -/
def z2Extension : GaugeLink (z2Rep D) (A ⊗[ℂ] Qubit) where
  left := translation ℓ.left
  right := translation ℓ.right
  left_right_commute x y := Commute.units_of_val (by
    rw [coe_translation, coe_translation]
    exact (ℓ.left_right_commute x.1 y.1).units_val.tmul (commute_flip x.2 y.2))
  U := ℓ.U.map (· ⊗ₜ pauliZ)
  Urev := ℓ.Urev.map (· ⊗ₜ pauliZ)
  left_U x := by
    have h : (conjAlgEquiv ℂ (ℓ.left x.1)).mapMatrix ℓ.U = liftMatrix A (D x.1⁻¹) * ℓ.U :=
      ℓ.left_U x.1
    rw [z2Rep_apply, Prod.fst_inv, Prod.snd_inv, Int.units_inv_eq_self,
      ← map_tmul_liftMatrix_mul, ← h]
    ext i j
    simp only [AlgEquiv.mapMatrix_apply, Matrix.map_apply, conjAlgEquiv_translation_tmul,
      conjAlgEquiv_flip_pauliZ]
  right_U x := by
    have h : (conjAlgEquiv ℂ (ℓ.right x.1)).mapMatrix ℓ.U = ℓ.U * liftMatrix A (D x.1) :=
      ℓ.right_U x.1
    rw [z2Rep_apply, ← map_tmul_mul_liftMatrix, ← h]
    ext i j
    simp only [AlgEquiv.mapMatrix_apply, Matrix.map_apply, conjAlgEquiv_translation_tmul,
      conjAlgEquiv_flip_pauliZ]
  left_Urev x := by
    have h : (conjAlgEquiv ℂ (ℓ.left x.1)).mapMatrix ℓ.Urev = ℓ.Urev * liftMatrix A (D x.1) :=
      ℓ.left_Urev x.1
    rw [z2Rep_apply, ← map_tmul_mul_liftMatrix, ← h]
    ext i j
    simp only [AlgEquiv.mapMatrix_apply, Matrix.map_apply, conjAlgEquiv_translation_tmul,
      conjAlgEquiv_flip_pauliZ]
  right_Urev x := by
    have h : (conjAlgEquiv ℂ (ℓ.right x.1)).mapMatrix ℓ.Urev =
        liftMatrix A (D x.1⁻¹) * ℓ.Urev :=
      ℓ.right_Urev x.1
    rw [z2Rep_apply, Prod.fst_inv, Prod.snd_inv, Int.units_inv_eq_self,
      ← map_tmul_liftMatrix_mul, ← h]
    ext i j
    simp only [AlgEquiv.mapMatrix_apply, Matrix.map_apply, conjAlgEquiv_translation_tmul,
      conjAlgEquiv_flip_pauliZ]

/-- **`P' = X`**: the left translation by `(1, -1)` on the enlarged link is `1 ⊗ X`, the operator
`P' = X = e^{iπE'}` of arXiv:1805.05347, line 406. -/
theorem z2Extension_left_one_neg_one :
    (ℓ.z2Extension.left (1, -1) : A ⊗[ℂ] Qubit) = 1 ⊗ₜ pauliX := by
  simp [z2Extension, pauliXUnit]

/-- The right translation by `(1, -1)` on the enlarged link is `1 ⊗ X`. -/
theorem z2Extension_right_one_neg_one :
    (ℓ.z2Extension.right (1, -1) : A ⊗[ℂ] Qubit) = 1 ⊗ₜ pauliX := by
  simp [z2Extension, pauliXUnit]

/-- An invariant operator of the link, tensored with the identity on the qubit, is invariant
for `G × ℤ₂`. -/
theorem tmul_one_mem_z2Extension_invariants {a : A} (ha : a ∈ ℓ.invariants) :
    a ⊗ₜ (1 : Qubit) ∈ ℓ.z2Extension.invariants := by
  obtain ⟨hl, hr⟩ := (GaugeLink.mem_invariants_iff _).1 ha
  refine (GaugeLink.mem_invariants_iff _).2 ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · change Commute (translation ℓ.left x : A ⊗[ℂ] Qubit) _
    rw [coe_translation]
    exact (hl x.1).tmul (Commute.one_right _)
  · change Commute (translation ℓ.right x : A ⊗[ℂ] Qubit) _
    rw [coe_translation]
    exact (hr x.1).tmul (Commute.one_right _)

end GaugeLink

/-! ### The enlarged matter -/

namespace Matter

variable {D : G →* Matrix n n ℂ} {A : Type*} [Ring A] [Algebra ℂ A] {m : Matter D A} {τ : A}

/-- A string element as a unit. -/
def IsJWString.unit (hτ : m.IsJWString τ) : Aˣ :=
  ⟨τ, τ, hτ.mul_self, hτ.mul_self⟩

theorem IsJWString.unit_mul_self (hτ : m.IsJWString τ) : hτ.unit * hτ.unit = 1 :=
  Units.ext hτ.mul_self

/-- The powers `s ↦ τ^s` of a string element. -/
abbrev IsJWString.signHom (hτ : m.IsJWString τ) : ℤˣ →* Aˣ :=
  LGT.signHom hτ.unit hτ.unit_mul_self

theorem IsJWString.commute_signHom (hτ : m.IsJWString τ) {a : A} (h : Commute a τ) (s : ℤˣ) :
    Commute a (hτ.signHom s) :=
  LGT.commute_signHom _ h s

variable (m) in
/-- **The enlarged matter** for the gauge group `G × ℤ₂`: the transformation by `(g, s)` is
`Θ_g τ^s`, with `τ` a string element such as the parity `e^{iπ n}` of the site. The `ℤ₂` part is
the matter factor `e^{iπ n_x}` of the Gauss law `A_x e^{iπ n_x} = 1` (arXiv:1805.05347, `Gauss2`,
lines 389–398). The multiplets are unchanged; they transform in `D'(g, s) = s D(g)`. -/
def z2Extension (hτ : m.IsJWString τ) : Matter (z2Rep D) A where
  charge := MonoidHom.noncommCoprod m.charge hτ.signHom fun g s ↦ Commute.units_of_val
    (hτ.commute_signHom ((m.mem_invariants_iff.1 hτ.mem_invariants) g) s)
  ψ := m.ψ
  ψdag := m.ψdag
  charge_ψdag x := by
    funext a
    rw [z2Rep_apply, vecMul_liftMatrix_smul, Function.comp_apply, MonoidHom.noncommCoprod_apply,
      conjAlgEquiv_mul, conjAlgEquiv_signHom _ (hτ.anticomm_ψdag a), map_smul,
      ← Function.comp_apply (f := conjAlgEquiv ℂ (m.charge x.1)), m.charge_ψdag]
    rfl
  charge_ψ x := by
    funext a
    rw [z2Rep_apply, Prod.fst_inv, Prod.snd_inv, Int.units_inv_eq_self, liftMatrix_smul_mulVec,
      Function.comp_apply, MonoidHom.noncommCoprod_apply, conjAlgEquiv_mul,
      conjAlgEquiv_signHom _ (hτ.anticomm_ψ a), map_smul,
      ← Function.comp_apply (f := conjAlgEquiv ℂ (m.charge x.1)), m.charge_ψ]
    rfl

theorem coe_z2Extension_charge (hτ : m.IsJWString τ) (x : G × ℤˣ) :
    ((m.z2Extension hτ).charge x : A) = m.charge x.1 * hτ.signHom x.2 :=
  rfl

/-- The transformation by `(1, -1)` is the string element: `e^{iπ n_x}`. -/
theorem z2Extension_charge_one_neg_one (hτ : m.IsJWString τ) :
    ((m.z2Extension hτ).charge (1, -1) : A) = τ := by
  simp [coe_z2Extension_charge, IsJWString.unit]

/-- An invariant operator commuting with the string element is invariant for `G × ℤ₂`. -/
theorem mem_z2Extension_invariants (hτ : m.IsJWString τ) {a : A} (ha : a ∈ m.invariants)
    (haτ : Commute a τ) : a ∈ (m.z2Extension hτ).invariants :=
  (Matter.mem_invariants_iff _).2 fun x ↦ by
    rw [coe_z2Extension_charge]
    exact ((m.mem_invariants_iff.1 ha) x.1).mul_left (hτ.commute_signHom haτ x.2).symm

/-- The string element is a string element of the enlarged matter. -/
theorem IsJWString.z2Extension (hτ : m.IsJWString τ) : (m.z2Extension hτ).IsJWString τ where
  mul_self := hτ.mul_self
  mem_invariants := mem_z2Extension_invariants hτ hτ.mem_invariants (Commute.refl τ)
  anticomm_ψ := hτ.anticomm_ψ
  anticomm_ψdag := hτ.anticomm_ψdag

end Matter

/-! ### The enlarged gauge system -/

namespace GaugeSystem

variable {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*}
  {AM : V → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra ℂ (AM v)] {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (GS : GaugeSystem Λ D AL AM 𝒜)
  {τ : ∀ v, AM v} (hJW : ∀ v, (GS.matter v).IsJWString (τ v)) {Q : Type*} [Ring Q]
  [Algebra ℂ Q] (q : E → Qubit →ₐ[ℂ] Q) (hq : Pairwise fun e e' ↦ ∀ a b, Commute (q e a) (q e' b))

/-- **The gauge system with an auxiliary `ℤ₂` gauge field.** The observables are `𝒜 ⊗ Q`, where
`Q` holds a qubit for every link through the commuting embeddings `q`. The gauge group is
`G × ℤ₂`; the link `e` carries `AL e ⊗ M₂(ℂ)` with the link variable `U' = U ⊗ Z`
(`LGT.GaugeLink.z2Extension`), and the matter at `v` transforms by `Θ_g τ_v^s`
(`LGT.Matter.z2Extension`). The Gauss law of `(g, 1)` is that of the original system, the one of
`(1, -1)` at `x` is `A_x e^{iπ n_x}`, with `A_x` the product of `X` over the links at `x`.
Source: arXiv:1805.05347, lines 371–404. -/
def z2Extension :
    GaugeSystem Λ (z2Rep D) (fun e ↦ AL e ⊗[ℂ] Qubit) AM (𝒜 ⊗[ℂ] Q) where
  linkEmb e := Algebra.TensorProduct.map (GS.linkEmb e) (q e)
  matterEmb v := Algebra.TensorProduct.includeLeft.comp (GS.matterEmb v)
  link e := (GS.link e).z2Extension
  matter v := (GS.matter v).z2Extension (hJW v)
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
theorem z2Extension_linkEmb_tmul (e : E) (a : AL e) (b : Qubit) :
    (GS.z2Extension hJW q hq).linkEmb e (a ⊗ₜ b) = GS.linkEmb e a ⊗ₜ q e b :=
  rfl

@[simp]
theorem z2Extension_matterEmb (v : V) (a : AM v) :
    (GS.z2Extension hJW q hq).matterEmb v a = GS.matterEmb v a ⊗ₜ 1 :=
  rfl

/-- The enlarged link variable is `U' = U ⊗ Z`. -/
theorem z2Extension_U (e : E) :
    (GS.z2Extension hJW q hq).U e = (GS.U e).map (· ⊗ₜ q e pauliZ) := by
  ext i j
  rfl

theorem z2Extension_Urev (e : E) :
    (GS.z2Extension hJW q hq).Urev e = (GS.Urev e).map (· ⊗ₜ q e pauliZ) := by
  ext i j
  rfl

/-- The product of the operators `Z` of the auxiliary field along a path; for a plaquette it is
the operator `∏_{ℓ ∈ p} Z_ℓ` of the dual Gauss law (arXiv:1805.05347, `Gauss3`,
lines 399–403). -/
def zString {x y : V} (p : Λ.Path x y) : Q :=
  (p.linkList.map fun e ↦ q e pauliZ).prod

@[simp]
theorem zString_nil (v : V) : zString q (.nil v : Λ.Path v v) = 1 :=
  rfl

@[simp]
theorem zString_forward (e : E) {w : V} (p : Λ.Path (Λ.dst e) w) :
    zString q (.forward e p) = q e pauliZ * zString q p := by
  simp [zString]

@[simp]
theorem zString_backward (e : E) {w : V} (p : Λ.Path (Λ.src e) w) :
    zString q (.backward e p) = q e pauliZ * zString q p := by
  simp [zString]

/-- On a state of the auxiliary field fixed by every `Z`, such as the configuration without loops,
the string of `Z` acts as the identity. -/
theorem zString_mul_of_forall {ω : Q} (hω : ∀ e, q e pauliZ * ω = ω) {x y : V}
    (p : Λ.Path x y) : zString q p * ω = ω := by
  unfold zString
  induction p.linkList with
  | nil => simp
  | cons e l ih => rw [List.map_cons, List.prod_cons, mul_assoc, ih, hω]

/-- **The enlarged Wilson line** is `W'(p) = W(p) ⊗ ∏_{ℓ ∈ p} Z_ℓ`. -/
theorem z2Extension_wilsonLine : ∀ {x y : V} (p : Λ.Path x y),
    (GS.z2Extension hJW q hq).wilsonLine p = (GS.wilsonLine p).map (· ⊗ₜ zString q p)
  | _, _, .nil _ => by
    ext i j
    by_cases h : i = j <;> simp [h, Algebra.TensorProduct.one_def]
  | _, _, .forward e p => by
    rw [wilsonLine_forward, wilsonLine_forward, z2Extension_wilsonLine p, z2Extension_U,
      map_tmul_mul_map_tmul, zString_forward]
  | _, _, .backward e p => by
    rw [wilsonLine_backward, wilsonLine_backward, z2Extension_wilsonLine p, z2Extension_Urev,
      map_tmul_mul_map_tmul, zString_backward]

/-- **The enlarged Wilson loop** is `Tr W'(p) = Tr W(p) ⊗ ∏_{ℓ ∈ p} Z_ℓ`: on the states obeying
the dual Gauss law `∏_{ℓ ∈ p} Z_ℓ = 1` of a plaquette it is the Wilson loop of the original
system. Source: arXiv:1805.05347, lines 386–403. -/
theorem z2Extension_wilsonLoop {x : V} (p : Λ.Path x x) :
    (GS.z2Extension hJW q hq).wilsonLoop p = GS.wilsonLoop p ⊗ₜ zString q p := by
  rw [wilsonLoop, wilsonLoop, z2Extension_wilsonLine, Matrix.trace, Matrix.trace,
    TensorProduct.sum_tmul]
  rfl

theorem z2Extension_jwStringOn (s : Finset V) :
    (GS.z2Extension hJW q hq).jwStringOn τ s = GS.jwStringOn τ s ⊗ₜ 1 := by
  change _ = Algebra.TensorProduct.includeLeft (S := ℂ) (GS.jwStringOn τ s)
  rw [jwStringOn, jwStringOn]
  exact (Finset.map_noncommProd s _ _ (Algebra.TensorProduct.includeLeft (S := ℂ))).symm

section Order

variable [LinearOrder V] [Fintype V]

theorem z2Extension_jwCreation (x : V) (a : n) :
    (GS.z2Extension hJW q hq).jwCreation τ x a = GS.jwCreation τ x a ⊗ₜ 1 := by
  rw [jwCreation, jwCreation, jwString, jwString, z2Extension_jwStringOn]
  change _ * (GS.matterEmb x ((GS.matter x).ψdag a) ⊗ₜ 1) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rfl

theorem z2Extension_jwAnnihilation (y : V) (a : n) :
    (GS.z2Extension hJW q hq).jwAnnihilation τ y a = GS.jwAnnihilation τ y a ⊗ₜ 1 := by
  rw [jwAnnihilation, jwAnnihilation, jwString, jwString, z2Extension_jwStringOn]
  change _ * (GS.matterEmb y ((GS.matter y).ψ a) ⊗ₜ 1) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rfl

/-- **The enlarged hopping term** is `ψ†_x W'(p) ψ_y = ψ†_x W(p) ψ_y ⊗ ∏_{ℓ ∈ p} Z_ℓ`: for a
single link the term `ψ†_x U'_ℓ ψ_y` of `H'_hor`, `H'_vert` (arXiv:1805.05347,
`Hhorvert2`, lines 380–387). -/
theorem z2Extension_fermionHopping {x y : V} (p : Λ.Path x y) :
    (GS.z2Extension hJW q hq).fermionHopping τ p = GS.fermionHopping τ p ⊗ₜ zString q p := by
  have hc : (GS.z2Extension hJW q hq).jwCreation τ x = fun a ↦ GS.jwCreation τ x a ⊗ₜ 1 :=
    funext (GS.z2Extension_jwCreation hJW q hq x)
  have ha : (GS.z2Extension hJW q hq).jwAnnihilation τ y =
      fun a ↦ GS.jwAnnihilation τ y a ⊗ₜ 1 :=
    funext (GS.z2Extension_jwAnnihilation hJW q hq y)
  rw [fermionHopping, fermionHopping, hc, ha, z2Extension_wilsonLine]
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Algebra.TensorProduct.tmul_mul_tmul,
    Finset.mul_sum, TensorProduct.sum_tmul, one_mul, mul_one]

end Order

/-- **The global `ℤ₂` transformation is the total parity**: the gauge transformation by
`(1, -1)` at every vertex is `∏_v τ_v ⊗ 1`, since every link carries `X` from both of its ends.
Hence the `ℤ₂` Gauss laws `A_x e^{iπ n_x} = 1` at all vertices force an even total number of
fermions. Source: arXiv:1805.05347, `Gauss2`, `Ax` (lines 389–398). -/
theorem z2Extension_gauge_one_neg_one [Fintype V] [Fintype E] :
    ((GS.z2Extension hJW q hq).gauge (fun _ ↦ ((1 : G), (-1 : ℤˣ))) : 𝒜 ⊗[ℂ] Q) =
      GS.jwStringOn τ Finset.univ ⊗ₜ 1 := by
  have hl : MonoidHom.pi (GS.z2Extension hJW q hq).linkAct (fun _ ↦ ((1 : G), (-1 : ℤˣ))) =
      1 := by
    funext e
    refine Units.ext ?_
    change ((GS.link e).z2Extension.left (1, -1) * (GS.link e).z2Extension.right (1, -1) :
      AL e ⊗[ℂ] Qubit) = 1
    rw [GaugeLink.z2Extension_left_one_neg_one,
      GaugeLink.z2Extension_right_one_neg_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      pauliX_mul_self, Algebra.TensorProduct.one_def]
  have hL : (GS.z2Extension hJW q hq).gaugeLinks (fun _ ↦ ((1 : G), (-1 : ℤˣ))) = 1 := by
    change MonoidHom.noncommPiCoprod (GS.z2Extension hJW q hq).linkUnitHom
      (GS.z2Extension hJW q hq).linkUnitHom_pairwise (MonoidHom.pi _ _) = 1
    rw [hl, map_one]
  rw [coe_gauge, hL, one_mul, ← GS.z2Extension_jwStringOn hJW q hq, jwStringOn]
  exact Finset.noncommProd_congr rfl (fun v _ ↦ by
    change (GS.z2Extension hJW q hq).matterEmb v
      (((GS.matter v).z2Extension (hJW v)).charge (1, -1)) = _
    rw [Matter.z2Extension_charge_one_neg_one])
    fun i _ j _ h ↦ (GS.z2Extension hJW q hq).matterUnitHom_pairwise h _ _

namespace KogutSusskind

variable {GS} {P H : Type*} (K : GS.KogutSusskind P H)

/-- **The couplings of the enlarged Hamiltonian** `H' = H_M + H_E + H'_B + H'_hor + H'_vert`:
the electric terms `E_e ⊗ 1`, the mass terms, and the magnetic and hopping terms along the same
paths with the same couplings, now built from the link variables `U' = U ⊗ Z`. The mass terms
must commute with the string elements. Source: arXiv:1805.05347, `Hhorvert2`, lines 380–388. -/
def z2Extension (hmass : ∀ v, Commute (τ v) (K.mass v)) :
    (GS.z2Extension hJW q hq).KogutSusskind P H where
  electric e := K.electric e ⊗ₜ 1
  electric_mem e := (GS.link e).tmul_one_mem_z2Extension_invariants (K.electric_mem e)
  mass := K.mass
  mass_mem v := Matter.mem_z2Extension_invariants (hJW v) (K.mass_mem v) (hmass v).symm
  plaquette := K.plaquette
  plaquetteCoupling := K.plaquetteCoupling
  hop := K.hop
  hopCoupling := K.hopCoupling

variable [LinearOrder V] [Fintype V] [Fintype E] [Fintype P] [Fintype H]
  (hmass : ∀ v, Commute (τ v) (K.mass v))

/-- **The enlarged Hamiltonian**: `H'` is `H` with every Wilson loop and every hopping term
multiplied by the string of `Z` along its path, the electric and mass terms tensored with the
identity. Source: arXiv:1805.05347, lines 380–388. -/
theorem z2Extension_fermionicHamiltonian :
    (K.z2Extension hJW q hq hmass).fermionicHamiltonian τ =
      ∑ e, GS.linkEmb e (K.electric e) ⊗ₜ 1 + (∑ v, GS.matterEmb v (K.mass v) ⊗ₜ 1 +
        (∑ p, K.plaquetteCoupling p •
            (GS.wilsonLoop (K.plaquette p).2 ⊗ₜ zString q (K.plaquette p).2) +
          ∑ h, K.hopCoupling h •
            (GS.fermionHopping τ (K.hop h).2.2 ⊗ₜ zString q (K.hop h).2.2))) := by
  rw [fermionicHamiltonian_eq]
  simp only [KogutSusskind.z2Extension, z2Extension_linkEmb_tmul, map_one,
    z2Extension_matterEmb, z2Extension_wilsonLoop, z2Extension_fermionHopping]

/-- **On the configuration without loops the enlarged Hamiltonian is the original one**: for
every `ω` fixed by all `Z_ℓ`, such as the projection onto `|L = 0⟩`, `H' (1 ⊗ ω) = H ⊗ ω`. This
is the step `⟨L = 0| H' = H ⟨L = 0|` of the equivalence of `H'` and `H` on the physical
spaces. Source: arXiv:1805.05347, lines 414–444. -/
theorem z2Extension_fermionicHamiltonian_mul_tmul {ω : Q} (hω : ∀ e, q e pauliZ * ω = ω) :
    (K.z2Extension hJW q hq hmass).fermionicHamiltonian τ * (1 ⊗ₜ ω) =
      K.fermionicHamiltonian τ ⊗ₜ ω := by
  rw [K.z2Extension_fermionicHamiltonian hJW q hq hmass, K.fermionicHamiltonian_eq]
  simp only [add_mul, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul, zString_mul_of_forall q hω, TensorProduct.add_tmul, TensorProduct.sum_tmul,
    TensorProduct.smul_tmul']

/-- **Gauge invariance of the enlarged Hamiltonian** under `G × ℤ₂`: the Gauss laws of the
original group and the `ℤ₂` Gauss laws `A_x e^{iπ n_x}` of arXiv:1805.05347, `Gauss2`
(lines 389–398). -/
theorem commute_gauge_z2Extension_fermionicHamiltonian (g : V → G × ℤˣ) :
    Commute ((GS.z2Extension hJW q hq).gauge g : 𝒜 ⊗[ℂ] Q)
      ((K.z2Extension hJW q hq hmass).fermionicHamiltonian τ) :=
  (K.z2Extension hJW q hq hmass).commute_gauge_fermionicHamiltonian τ
    (fun v ↦ (hJW v).z2Extension.mem_invariants) g

/-- **`H' W = W H`.** For every gauge transformation `g` of `G × ℤ₂` and every `ω` fixed by all
`Z_ℓ`, `H' Θ_g (1 ⊗ ω) = Θ_g (1 ⊗ ω) (H ⊗ 1)`. Averaging over the `ℤ₂` part of the gauge group
gives the map `W : Ψ ↦ 2^{-N_v/2} Σ_L e^{iπ n_L} Ψ ⊗ |L⟩` of the source, from the original
physical space to the enlarged one, and `H' W = W H`. Source: arXiv:1805.05347, lines 414–444. -/
theorem z2Extension_fermionicHamiltonian_mul_gauge {ω : Q} (hω : ∀ e, q e pauliZ * ω = ω)
    (g : V → G × ℤˣ) :
    (K.z2Extension hJW q hq hmass).fermionicHamiltonian τ *
        (((GS.z2Extension hJW q hq).gauge g : 𝒜 ⊗[ℂ] Q) * (1 ⊗ₜ ω)) =
      ((GS.z2Extension hJW q hq).gauge g : 𝒜 ⊗[ℂ] Q) * (1 ⊗ₜ ω) *
        (K.fermionicHamiltonian τ ⊗ₜ 1) := by
  rw [← mul_assoc, ← (K.commute_gauge_z2Extension_fermionicHamiltonian hJW q hq hmass g).eq,
    mul_assoc,
    K.z2Extension_fermionicHamiltonian_mul_tmul hJW q hq hmass hω, mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

/-- **`H' W = W H` for the average over the `ℤ₂` gauge transformations**:
`W = Σ_{s : V → ℤ₂} Θ_{(1, s)} (1 ⊗ ω)`, which for the projection `ω` onto the configuration
without loops is `2^{N_v}` times the projection onto the `ℤ₂`-invariant states composed with
`Ψ ↦ Ψ ⊗ |L = 0⟩`, that is `2^{N_v/2}` times the map `W` of the source. Source:
arXiv:1805.05347, lines 414–444. -/
theorem z2Extension_fermionicHamiltonian_mul_sum_gauge [DecidableEq V] {ω : Q}
    (hω : ∀ e, q e pauliZ * ω = ω) :
    (K.z2Extension hJW q hq hmass).fermionicHamiltonian τ *
        ((∑ s : V → ℤˣ,
          ((GS.z2Extension hJW q hq).gauge (fun v ↦ ((1 : G), s v)) : 𝒜 ⊗[ℂ] Q)) * (1 ⊗ₜ ω)) =
      (∑ s : V → ℤˣ, ((GS.z2Extension hJW q hq).gauge (fun v ↦ ((1 : G), s v)) : 𝒜 ⊗[ℂ] Q)) *
        (1 ⊗ₜ ω) * (K.fermionicHamiltonian τ ⊗ₜ 1) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦
    K.z2Extension_fermionicHamiltonian_mul_gauge hJW q hq hmass hω _

end KogutSusskind

end GaugeSystem

end LGT
