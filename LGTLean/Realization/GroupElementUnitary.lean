/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.UnitaryGauge
import LGTLean.Realization.FermionFockInner
import LGTLean.Realization.FermionMatter
import LGTLean.Realization.GroupElementMatrixAdjoint
import LGTLean.Realization.HardCoreFermion

/-!
# The unitary gauge action of a finite group on the configuration matrices

On the matrices of the configurations of the links and the matter
(`LGT.GroupElement.matrixSystem`) the left and right translations of a link in the group-element
basis are permutation matrices, hence unitary. If the gauge transformations of the matter of every
vertex are unitary in its basis (`LGT.GroupElement.HasUnitaryCharge`), every gauge transformation
is unitary (`LGT.GroupElement.isUnitaryAction_matrixSystem`). The hypothesis on the matter holds
for

* one fermionic mode or hard-core boson charged under a character of a finite group
  (`LGT.HardCoreBoson.hasUnitaryCharge`), and
* fermions with several colours in a unitary representation `D`, on whose Fock space `g` acts by
  `χ(g) Λ(D(g))` (`LGT.FermionFock.hasUnitaryCharge`), as `Λ(U)† = Λ(U†)`.

Source: Zohar and Burrello, arXiv:1409.3085v2, `LGT.tex`, lines 77–84 (unitary representations
and operators `Θ_g`), and Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, lines 180–205 (the
transformation of the fermions).

## Main definitions

* `LGT.GroupElement.HasUnitaryCharge`.

## Main results

* `LGT.GroupElement.isUnitaryAction_matrixSystem`.
* `LGT.HardCoreBoson.hasUnitaryCharge`, `LGT.FermionFock.hasUnitaryCharge`.
-/

open Matrix

noncomputable section

namespace LGT

/-- The values of a character of a finite group are unimodular: `χ(g⁻¹) = χ(g)*`. -/
theorem coe_inv_eq_star_of_finite {G : Type*} [Group G] [Finite G] (χ : G →* ℂˣ) (g : G) :
    (χ g⁻¹ : ℂ) = star (χ g : ℂ) := by
  have hpow : (χ g : ℂ) ^ Nat.card G = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  have hn : ‖(χ g : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hpow Nat.card_pos.ne'
  rw [map_inv, Units.val_inv_eq_inv_val]
  exact Complex.inv_eq_conj hn

namespace GroupElement

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}

/-- **The gauge transformations of the matter are unitary** in the given basis of its space:
`⟨o|Θ_{g⁻¹}|o'⟩ = ⟨o'|Θ_g|o⟩*`. -/
def HasUnitaryCharge {X : Type*} (m : Matter D (Module.End ℂ (X →₀ ℂ))) : Prop :=
  ∀ g o o', (m.charge g⁻¹ : Module.End ℂ (X →₀ ℂ)) (Finsupp.single o' 1) o =
    star ((m.charge g : Module.End ℂ (X →₀ ℂ)) (Finsupp.single o 1) o')

variable [Fintype G] [DecidableEq G] {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {XM : V → Type*} [∀ v, Fintype (XM v)] [∀ v, DecidableEq (XM v)]
  (Λ : Lattice V E) (matter : ∀ v, Matter D (Module.End ℂ (XM v →₀ ℂ)))

/-- **The gauge group of a finite group acts unitarily on the configuration matrices**, if it acts
unitarily on the matter. -/
theorem isUnitaryAction_matrixSystem (hm : ∀ v, HasUnitaryCharge (matter v)) :
    (matrixSystem Λ matter).IsUnitaryAction where
  left e g := by
    have h1 : ((matrixSystem Λ matter).linkEmb e (leftHom ℂ G g))ᴴ =
        (matrixSystem Λ matter).linkEmb e (leftHom ℂ G g⁻¹) :=
      conjTranspose_matrixSystem_linkEmb Λ matter e fun x x' ↦ by
        rw [leftHom_single, leftHom_single, Finsupp.single_apply, Finsupp.single_apply]
        by_cases h : g⁻¹ * x' = x
        · rw [ite_eq_left h, ite_eq_left (by rw [← h, mul_inv_cancel_left]), star_one]
        · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (by rw [← h', inv_mul_cancel_left]),
            star_zero]
    change (matrixSystem Λ matter).linkEmb e (leftHom ℂ G g) ∈ _
    rw [Unitary.mem_iff, star_eq_conjTranspose, h1, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      inv_mul_cancel, mul_inv_cancel, map_one, map_one]
    exact ⟨rfl, rfl⟩
  right e g := by
    have h1 : ((matrixSystem Λ matter).linkEmb e (rightHom ℂ G g))ᴴ =
        (matrixSystem Λ matter).linkEmb e (rightHom ℂ G g⁻¹) :=
      conjTranspose_matrixSystem_linkEmb Λ matter e fun x x' ↦ by
        rw [rightHom_single, rightHom_single, Finsupp.single_apply, Finsupp.single_apply, inv_inv]
        by_cases h : x' * g = x
        · rw [ite_eq_left h, ite_eq_left (by rw [← h, mul_inv_cancel_right]), star_one]
        · rw [ite_eq_right h, ite_eq_right fun h' ↦ h (by rw [← h', inv_mul_cancel_right]),
            star_zero]
    change (matrixSystem Λ matter).linkEmb e (rightHom ℂ G g) ∈ _
    rw [Unitary.mem_iff, star_eq_conjTranspose, h1, ← map_mul, ← map_mul, ← map_mul, ← map_mul,
      inv_mul_cancel, mul_inv_cancel, map_one, map_one]
    exact ⟨rfl, rfl⟩
  charge v g := by
    have h1 := conjTranspose_matrixSystem_matterEmb Λ matter v (hm v g)
    change (matrixSystem Λ matter).matterEmb v ((matter v).charge g) ∈ _
    rw [Unitary.mem_iff, star_eq_conjTranspose, h1, ← map_mul, ← map_mul, ← Units.val_mul,
      ← Units.val_mul, ← map_mul, ← map_mul, inv_mul_cancel, mul_inv_cancel, map_one,
      Units.val_one, map_one]
    exact ⟨rfl, rfl⟩

end GroupElement

/-- **One charged mode has unitary gauge transformations**, for a finite gauge group. -/
theorem HardCoreBoson.hasUnitaryCharge {G : Type*} [Group G] [Finite G] (c : G →* ℂˣ) (s : ℤ) :
    GroupElement.HasUnitaryCharge (HardCoreBoson.matter (𝕜 := ℂ) c s) := fun g o o' ↦ by
  change diagEnd (chargeChar c s g⁻¹) _ _ = star (diagEnd (chargeChar c s g) _ _)
  have h1 : chargeChar (𝕜 := ℂ) c s g⁻¹ o' = star (chargeChar (𝕜 := ℂ) c s g o') := by
    rw [chargeChar, chargeChar, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, star_zpow₀,
      coe_inv_eq_star_of_finite]
  rw [diagEnd_single, diagEnd_single, mul_one, mul_one, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h : o' = o
  · rw [ite_eq_left h, ite_eq_left h.symm, h1, h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]

namespace FermionFock

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]

/-- The matrix elements of an operator in the occupation basis. -/
theorem basisConj_single_eq_fockInner (K : Module.End ℂ (Fock n)) (s t : Finset n) :
    basisConj n K (Finsupp.single t 1) s = fockInner n (basis n s) (K (basis n t)) := by
  rw [fockInner_eq_basisInner, ManyBody.basisInner_apply, Module.Basis.repr_self,
    Finsupp.sum_single_index (by simp), basisConj_single, one_smul, star_one, one_mul]

/-- **Fermions in a unitary representation have unitary gauge transformations** `χ(g) Λ(D(g))`,
for any group and any character `χ` with values of modulus one. -/
theorem hasUnitaryCharge_of_star {D : G →* Matrix n n ℂ}
    (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {χ : G →* ℂˣ}
    (hχ : ∀ g, (χ g⁻¹ : ℂ) = star (χ g : ℂ)) :
    GroupElement.HasUnitaryCharge (basisMatter D χ) := fun g s t ↦ by
  have h1 : D g⁻¹ = (D g)ᴴ := by
    have h2 : (D g)ᴴ * D g = 1 := (Matrix.mem_unitaryGroup_iff').mp (hD g)
    calc D g⁻¹ = (D g)ᴴ * D g * D g⁻¹ := by rw [h2, Matrix.one_mul]
      _ = (D g)ᴴ := by rw [Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  rw [basisMatter_charge, basisMatter_charge, LinearMap.smul_apply, LinearMap.smul_apply,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, star_mul',
    hχ, basisConj_single_eq_fockInner, basisConj_single_eq_fockInner, h1,
    ← fockInner_secondQ_left, star_fockInner]

/-- **Fermions in a unitary representation of a finite group have unitary gauge transformations**
`χ(g) Λ(D(g))`. -/
theorem hasUnitaryCharge [Finite G] {D : G →* Matrix n n ℂ}
    (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (χ : G →* ℂˣ) :
    GroupElement.HasUnitaryCharge (basisMatter D χ) :=
  hasUnitaryCharge_of_star hD (coe_inv_eq_star_of_finite χ)

/-- The colours satisfy the canonical anticommutation relations in the occupation basis. -/
theorem isCAR_basisMatter (D : G →* Matrix n n ℂ) (χ : G →* ℂˣ) : (basisMatter D χ).IsCAR where
  ψ_ψ a b := by
    rw [basisMatter_ψ, basisMatter_ψ, ← map_mul, ← map_mul, ← map_add, c_c, map_zero]
  ψdag_ψdag a b := by
    rw [basisMatter_ψdag, basisMatter_ψdag, ← map_mul, ← map_mul, ← map_add, cdag_cdag, map_zero]
  ψ_ψdag a b := by
    rw [basisMatter_ψ, basisMatter_ψdag, ← map_mul, ← map_mul, ← map_add, c_cdag]
    split_ifs
    exacts [map_one _, map_zero _]

/-- **The parity `(-1)^{|s|}` is a Jordan–Wigner string element** in the occupation basis. -/
theorem isJWString_basisMatter (D : G →* Matrix n n ℂ) (χ : G →* ℂˣ) :
    (basisMatter D χ).IsJWString (diagEnd fun s : Finset n ↦ (-1 : ℂ) ^ s.card) where
  mul_self := by rw [← basisConj_parity, ← map_mul, parity_mul_self, map_one]
  mem_invariants := parity_mem_basisMatter_invariants D χ
  anticomm_ψ a := by
    rw [← basisConj_parity, basisMatter_ψ, ← map_mul, parity_anticomm_c, map_neg, map_mul]
  anticomm_ψdag a := by
    rw [← basisConj_parity, basisMatter_ψdag, ← map_mul, parity_anticomm_cdag, map_neg, map_mul]

end FermionFock

end LGT
