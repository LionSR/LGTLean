/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.GaugeElimination
import LGTLean.Realization.Boson
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# The gauge transformation of the Schwinger bosons of a link

In the truncated compact QED with two bosonic species `a`, `b` on every link the hopping term of a
link is `φ†_x a†b φ_y + h.c.`, a particle that moves from the site `y` to the site `x` while a boson
changes its species. Under the transformation `φ_y → z φ_y`, `b → w b` the hop is multiplied by
`z w`. Hence the term is invariant exactly when `w = z⁻¹`: the phase of `b` is opposite to that of
the fermion at the end of the link.

The statement is proved in the spin formulation of the matter on the open chain, for every pair of
different sites, every pair of different bosonic modes and all nonzero complex numbers `z`, `w`.

**Local fix (phase of the second species):** arXiv:1407.4995, lines 82–84, prints the
transformation `φ_n → e^{iα_n} φ_n`, `b_{n-1} → e^{iα_n} b_{n-1}`, `a_n → e^{-iα_n} a_n`, under
which the hop on the link `n - 1` is multiplied by `e^{2iα_n}`. See
`docs/paper-gaps/kcb14_boson_gauge_phase.tex`.

## Main definitions

* `LGT.BosonicLink.phaseRotation` — the transformation with the phases `z` and `w`.
* `LGT.BosonicLink.hop` — the hopping term of a link.

## Main results

* `LGT.BosonicLink.phaseRotation_mul_lowerSite`, `LGT.BosonicLink.phaseRotation_mul_an`,
  `LGT.BosonicLink.phaseRotation_mul_an_of_ne` — its action on the matter and on the bosons.
* `LGT.BosonicLink.commute_phaseRotation_hop_iff` — the hopping term is invariant if and only if
  `z w = 1`.
* `LGT.BosonicLink.commute_phaseRotation_hop_printed_iff` — under the printed transformation it is
  invariant only for the phases `1` and `-1`.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace BosonicLink

open Boson FluxMatter Schwinger

variable {L : ℕ} {ι : Type*}

/-- The states of the matter on the `L + 1` sites of a chain and of bosons in the modes `ι`. -/
abbrev Space (L : ℕ) (ι : Type*) : Type _ :=
  ((Fin (L + 1) → Bool) →₀ ℂ) ⊗[ℂ] Fock ι

/-- The operator `z^{-n_y} w^{-N_j}`, with `n_y` the occupation of the site `y` and `N_j` the number
of bosons in the mode `j`. -/
def phaseRotation (y : Fin (L + 1)) (j : ι) (z w : ℂˣ) : Module.End ℂ (Space L ι) :=
  TensorProduct.map
    (diagEnd fun occ : Fin (L + 1) → Bool ↦ if occ y then ((z⁻¹ : ℂˣ) : ℂ) else 1)
    (diagEnd fun n : ι → ℕ ↦ ((w⁻¹ : ℂˣ) : ℂ) ^ n j)

theorem phaseRotation_mul_inv (y : Fin (L + 1)) (j : ι) (z w : ℂˣ) :
    phaseRotation y j z w * phaseRotation y j z⁻¹ w⁻¹ = 1 := by
  have h1 : (diagEnd fun occ : Fin (L + 1) → Bool ↦ if occ y then ((z⁻¹ : ℂˣ) : ℂ) else 1) *
      (diagEnd fun occ : Fin (L + 1) → Bool ↦ if occ y then ((z⁻¹⁻¹ : ℂˣ) : ℂ) else 1) = 1 :=
    Finsupp.lhom_ext fun occ a ↦ by
      rw [mul_apply_eq_comp, diagEnd_single, diagEnd_single]
      cases occ y <;> simp
  have h2 : (diagEnd fun n : ι → ℕ ↦ ((w⁻¹ : ℂˣ) : ℂ) ^ n j) *
      (diagEnd fun n : ι → ℕ ↦ ((w⁻¹⁻¹ : ℂˣ) : ℂ) ^ n j) = 1 :=
    Finsupp.lhom_ext fun n a ↦ by
      rw [mul_apply_eq_comp, diagEnd_single, diagEnd_single, ← mul_assoc, ← mul_pow]
      simp
  rw [phaseRotation, phaseRotation, ← TensorProduct.map_mul, h1, h2, TensorProduct.map_one]

/-- The annihilation operator `σ⁻_y` of the site `y`. -/
def lowerSite (y : Fin (L + 1)) : Module.End ℂ ((Fin (L + 1) → Bool) →₀ ℂ) :=
  shiftEnd ℂ (fun occ ↦ Function.update occ y false) * diagEnd fun occ ↦ if occ y then 1 else 0

/-- The rotation multiplies the annihilation operator of the site `y` by `z`. -/
theorem phaseRotation_mul_lowerSite (y : Fin (L + 1)) (j : ι) (z w : ℂˣ) :
    phaseRotation y j z w * TensorProduct.map (lowerSite y) 1 =
      (z : ℂ) • (TensorProduct.map (lowerSite y) 1 * phaseRotation y j z w) := by
  rw [phaseRotation, ← TensorProduct.map_mul, ← TensorProduct.map_mul,
    ← TensorProduct.map_smul_left, one_mul, mul_one]
  congr 1
  refine Finsupp.lhom_ext fun occ a ↦ ?_
  simp only [lowerSite, mul_apply_eq_comp, LinearMap.smul_apply, diagEnd_single, shiftEnd_single,
    Function.update_self, Finsupp.smul_single, smul_eq_mul]
  congr 1
  cases occ y <;> simp

variable [DecidableEq ι]

/-- The rotation multiplies the annihilation operator of the mode `j` by `w`. -/
theorem phaseRotation_mul_an (y : Fin (L + 1)) (j : ι) (z w : ℂˣ) :
    phaseRotation y j z w * TensorProduct.map 1 (an j) =
      (w : ℂ) • (TensorProduct.map 1 (an j) * phaseRotation y j z w) := by
  rw [phaseRotation, ← TensorProduct.map_mul, ← TensorProduct.map_mul,
    ← TensorProduct.map_smul_right, one_mul, mul_one]
  congr 1
  refine Finsupp.lhom_ext fun n a ↦ ?_
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, diagEnd_single, an_single,
    Finsupp.smul_single, smul_eq_mul]
  by_cases h : n j = 0
  · simp [h, Boson.sq_zero]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h
    have h1 : (n - e j) j = k := by simp [hk]
    rw [h1, hk, pow_succ]
    congr 1
    have hw : (w : ℂ) * ((w⁻¹ : ℂˣ) : ℂ) = 1 := w.mul_inv
    linear_combination (-(Boson.sq k.succ * a * ((w⁻¹ : ℂˣ) : ℂ) ^ k)) * hw

/-- The rotation commutes with the annihilation operators of the other modes. -/
theorem phaseRotation_mul_an_of_ne (y : Fin (L + 1)) {i j : ι} (h : j ≠ i) (z w : ℂˣ) :
    phaseRotation y j z w * TensorProduct.map 1 (an i) =
      TensorProduct.map 1 (an i) * phaseRotation y j z w := by
  rw [phaseRotation, ← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul, mul_one,
    diagEnd_mul_an]
  simp only [sub_e_apply_of_ne h]

/-- The hop from the site `y` to the site `x` that turns a boson of the mode `j` into one of the
mode `i`: `φ†_x a†_i a_j φ_y`. -/
def hopOp (x y : Fin (L + 1)) (i j : ι) : Module.End ℂ (Space L ι) :=
  TensorProduct.map (hopEff ℂ x y) (cr i * an j)

/-- **The hopping term of a link**, `φ†_x a†b φ_y + φ†_y b†a φ_x`, with the species `a` and `b` in
the modes `i` and `j`. Source: arXiv:1407.4995, `hamiltonian`, line 57, with `cqed_op`, line 75,
without the coefficient. -/
def hop (x y : Fin (L + 1)) (i j : ι) : Module.End ℂ (Space L ι) :=
  hopOp x y i j + hopOp y x j i

/-- A state with one particle and one boson in the mode `m`. -/
def oneParticle (v : Fin (L + 1)) (m : ι) : Space L ι :=
  Finsupp.single (fun u ↦ decide (u = v)) 1 ⊗ₜ Finsupp.single (e m) 1

theorem hop_oneParticle {x y : Fin (L + 1)} (hxy : x ≠ y) {i j : ι} (hij : i ≠ j) :
    hop x y i j (oneParticle y j) = oneParticle x i := by
  have h1 : hopCfg x y (fun u ↦ decide (u = y)) = fun u ↦ decide (u = x) := by
    funext u
    simp only [hopCfg, Function.update_apply]
    by_cases hx : u = x <;> by_cases hy : u = y <;> simp [hx, hy]
  have h2 : e j - e j + e i = e i := by
    funext k
    simp
  simp only [hop, hopOp, oneParticle, LinearMap.add_apply, TensorProduct.map_tmul, hopEff_single,
    mul_apply_eq_comp, an_single, cr_single, h1, h2]
  simp [hopAmp, hxy, e_of_ne hij, Boson.sq]

theorem oneParticle_ne_zero (v : Fin (L + 1)) (m : ι) : oneParticle v m ≠ 0 := by
  intro h
  have h1 := congrArg (LinearMap.mul' ℂ ℂ ∘ₗ
    TensorProduct.map (FunLike.evalLinearMap ℂ ((Fin (L + 1) → Bool) →₀ ℂ) fun u ↦ decide (u = v)) (FunLike.evalLinearMap ℂ (Fock ι) (e m))) h
  simp [oneParticle, FunLike.evalLinearMap_apply] at h1

theorem phaseRotation_oneParticle (y v : Fin (L + 1)) (j m : ι) (z w : ℂˣ) :
    phaseRotation y j z w (oneParticle v m) =
      ((if y = v then ((z⁻¹ : ℂˣ) : ℂ) else 1) * if j = m then ((w⁻¹ : ℂˣ) : ℂ) else 1) •
        oneParticle v m := by
  have h1 : (if decide (y = v) = true then ((z⁻¹ : ℂˣ) : ℂ) else 1) * 1 =
      if y = v then ((z⁻¹ : ℂˣ) : ℂ) else 1 := by
    simp
  have h2 : ((w⁻¹ : ℂˣ) : ℂ) ^ e m j * 1 = if j = m then ((w⁻¹ : ℂˣ) : ℂ) else 1 := by
    by_cases h : j = m
    · subst h
      simp [e_self]
    · simp [h]
  rw [phaseRotation, oneParticle, TensorProduct.map_tmul, diagEnd_single, diagEnd_single, h1, h2,
    ← mul_one (ite (y = v) _ _), ← mul_one (ite (j = m) _ _), ← smul_eq_mul,
    ← smul_eq_mul (a := ite (j = m) _ _), ← Finsupp.smul_single, ← Finsupp.smul_single,
    TensorProduct.smul_tmul_smul]
  simp only [smul_eq_mul, mul_one]

/-- The rotation multiplies the hop from `y` to `x` by `z w`. -/
theorem phaseRotation_mul_hopOp {x y : Fin (L + 1)} (hxy : x ≠ y) {i j : ι} (hij : i ≠ j)
    (z w : ℂˣ) : phaseRotation y j z w * hopOp x y i j =
      ((z * w : ℂˣ) : ℂ) • (hopOp x y i j * phaseRotation y j z w) := by
  have h1 : (diagEnd fun occ : Fin (L + 1) → Bool ↦ if occ y then ((z⁻¹ : ℂˣ) : ℂ) else 1) *
      hopEff ℂ x y = (z : ℂ) • (hopEff ℂ x y *
        diagEnd fun occ : Fin (L + 1) → Bool ↦ if occ y then ((z⁻¹ : ℂˣ) : ℂ) else 1) := by
    refine Finsupp.lhom_ext' fun occ ↦ LinearMap.ext_ring ?_
    simp only [hopEff, LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp,
      LinearMap.smul_apply, diagEnd_single, shiftEnd_single, Finsupp.smul_single, smul_eq_mul]
    congr 1
    cases h : occ y <;> simp [hopAmp, hopCfg, h, Function.update_of_ne hxy.symm]
  have h2 : (diagEnd fun n : ι → ℕ ↦ ((w⁻¹ : ℂˣ) : ℂ) ^ n j) * (cr i * an j) =
      (w : ℂ) • (cr i * an j * diagEnd fun n : ι → ℕ ↦ ((w⁻¹ : ℂˣ) : ℂ) ^ n j) := by
    refine Finsupp.lhom_ext fun n a ↦ ?_
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, diagEnd_single, an_single, cr_single,
      Finsupp.smul_single, smul_eq_mul]
    by_cases h : n j = 0
    · simp [h, Boson.sq_zero]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h
      have h1 : (n - e j + e i) j = k := by simp [hk, e_of_ne hij.symm]
      rw [h1, hk, pow_succ]
      congr 1
      have hw : (w : ℂ) * ((w⁻¹ : ℂˣ) : ℂ) = 1 := w.mul_inv
      linear_combination (-(Boson.sq k.succ * a * ((w⁻¹ : ℂˣ) : ℂ) ^ k *
        Boson.sq ((n - e j) i + 1))) * hw
  rw [phaseRotation, hopOp, ← TensorProduct.map_mul, ← TensorProduct.map_mul, h1, h2,
    TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul, Units.val_mul]

/-- The rotation multiplies the hop from `x` to `y` by `(z w)⁻¹`. -/
theorem phaseRotation_mul_hopOp_symm (x y : Fin (L + 1)) {i j : ι} (hij : i ≠ j)
    (z w : ℂˣ) : phaseRotation y j z w * hopOp y x j i =
      (((z * w)⁻¹ : ℂˣ) : ℂ) • (hopOp y x j i * phaseRotation y j z w) := by
  have h1 : (diagEnd fun occ : Fin (L + 1) → Bool ↦ if occ y then ((z⁻¹ : ℂˣ) : ℂ) else 1) *
      hopEff ℂ y x = ((z⁻¹ : ℂˣ) : ℂ) • (hopEff ℂ y x *
        diagEnd fun occ : Fin (L + 1) → Bool ↦ if occ y then ((z⁻¹ : ℂˣ) : ℂ) else 1) := by
    refine Finsupp.lhom_ext' fun occ ↦ LinearMap.ext_ring ?_
    simp only [hopEff, LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp,
      LinearMap.smul_apply, diagEnd_single, shiftEnd_single, Finsupp.smul_single, smul_eq_mul]
    congr 1
    cases h : occ y <;> simp [hopAmp, hopCfg, h]
  have h2 : (diagEnd fun n : ι → ℕ ↦ ((w⁻¹ : ℂˣ) : ℂ) ^ n j) * (cr j * an i) =
      ((w⁻¹ : ℂˣ) : ℂ) • (cr j * an i * diagEnd fun n : ι → ℕ ↦ ((w⁻¹ : ℂˣ) : ℂ) ^ n j) := by
    refine Finsupp.lhom_ext fun n a ↦ ?_
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, diagEnd_single, an_single, cr_single,
      Finsupp.smul_single, smul_eq_mul]
    have h1 : (n - e i + e j) j = n j + 1 := by simp [e_of_ne hij.symm]
    rw [h1, pow_succ]
    congr 1
    ring
  rw [phaseRotation, hopOp, ← TensorProduct.map_mul, ← TensorProduct.map_mul, h1, h2,
    TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul, mul_inv, Units.val_mul]

/-- **The hopping term of a link is invariant if and only if the two phases are opposite.** -/
theorem commute_phaseRotation_hop_iff {x y : Fin (L + 1)} (hxy : x ≠ y) {i j : ι} (hij : i ≠ j)
    (z w : ℂˣ) : Commute (phaseRotation y j z w) (hop x y i j) ↔ z * w = 1 := by
  constructor
  · intro h
    have h1 := LinearMap.congr_fun h.eq (oneParticle y j)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hop_oneParticle hxy hij, phaseRotation_oneParticle,
      phaseRotation_oneParticle, map_smul, hop_oneParticle hxy hij, ite_eq_right hxy.symm,
      ite_eq_right hij.symm, ite_eq_left rfl, ite_eq_left rfl] at h1
    have h2 := smul_left_injective ℂ (oneParticle_ne_zero x i) h1
    have h3 : z⁻¹ * w⁻¹ = 1 := Units.ext (by simpa using h2.symm)
    rw [← mul_inv, inv_eq_one] at h3
    exact h3
  · intro h
    rw [Commute, SemiconjBy, hop, mul_add, add_mul, phaseRotation_mul_hopOp hxy hij,
      phaseRotation_mul_hopOp_symm x y hij, h, inv_one, Units.val_one, one_smul, one_smul]

/-- **The hopping term is not invariant under the printed transformation**, in which `φ_n` and
`b_{n-1}` get the same phase, unless the phase is a sign. Source: arXiv:1407.4995, lines 82–84. -/
theorem commute_phaseRotation_hop_printed_iff {x y : Fin (L + 1)} (hxy : x ≠ y) {i j : ι}
    (hij : i ≠ j) (z : ℂˣ) : Commute (phaseRotation y j z z) (hop x y i j) ↔ z = 1 ∨ z = -1 := by
  rw [commute_phaseRotation_hop_iff hxy hij, Units.ext_iff, Units.ext_iff, Units.ext_iff,
    Units.val_mul, Units.val_one, Units.val_neg, Units.val_one, mul_self_eq_one_iff]

end BosonicLink

end LGT

end
