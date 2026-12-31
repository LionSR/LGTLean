/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.ChargeSectors
import LGTLean.Examples.Z2Square.PhaseDiagram
import LGTLean.Examples.Z2Square.LocalOrder

/-!
# Changes of plaquette signs in a fixed electric sector

Consider the square torus with arbitrary magnetic coefficients `b p`.
Changing the sign on an even number of plaquettes is a unitary conjugation
by a product of electric link flips. The same product works for all electric
couplings, all static charges and both winding numbers. The proof uses
surjectivity of the flux map onto sign patterns of product one.

For a uniform magnitude this leaves two cases, the original Hamiltonian
and the reversal of a single plaquette. We exhibit the maps between
eigenspaces, including their inverses.
-/

open Finset ManyBody

noncomputable section

namespace LGT.Z2

open GroupElement Ising

variable {L : ℕ} [NeZero L]

local notation "𝕍" => ZMod L × ZMod L
local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => ((ZMod L × ZMod L) × Bool → ℤˣ)

local notation "𝓕" => flipOp (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)

/-- Independent magnetic coefficients on the plaquettes of the square torus. -/
def plaquetteHamiltonian (a : ℂ) (b : 𝕍 → ℂ) : Module.End ℂ 𝓗 :=
  a • electricHamiltonian (squareTorus L) -
    ∑ p, b p • (system (L := L)).wilsonLoop (squarePlaquette p)

theorem plaquetteHamiltonian_const (a b : ℂ) :
    plaquetteHamiltonian (L := L) a (fun _ ↦ b) =
      (couplings (L := L) a b).interaction.hamiltonian := by
  rw [hamiltonian_eq, magneticHamiltonian, smul_sum]
  rfl

theorem flipOp_apply_twice (c : 𝒞) (φ : 𝓗) : 𝓕 c (𝓕 c φ) = φ := by
  change (𝓕 c * 𝓕 c) φ = φ
  rw [flipOp_mul_self]
  rfl

theorem stateInner_flipOp (c : 𝒞) (φ ψ : 𝓗) :
    stateInner L (𝓕 c φ) (𝓕 c ψ) = stateInner L φ ψ := by
  rw [stateInner_eq_sum, stateInner_eq_sum, ← Equiv.sum_comp (Equiv.mulRight c)]
  have hc (g : 𝒞) : (Equiv.mulRight c) g * c = g := by
    change g * c * c = g
    rw [mul_assoc, mul_self_config, mul_one]
  simp only [linkFun, configBasis_repr_flipOp, hc]

theorem flipOp_mem_chargeClass (c : 𝒞) {s : 𝕍 → ℤˣ} {w : ℤˣ × ℤˣ} {φ : 𝓗}
    (h : φ ∈ chargeClass L s w) : 𝓕 c φ ∈ chargeClass L s w := by
  have he (d : 𝒞) : 𝓕 d (𝓕 c φ) = 𝓕 c (𝓕 d φ) :=
    LinearMap.congr_fun ((Commute.all d c).map 𝓕).eq φ
  rw [mem_chargeClass] at h ⊢
  simp only [starOperator_eq_flipOp, tHooftLoop] at h
  exact ⟨fun v ↦ by rw [starOperator_eq_flipOp, he, h.1, map_smul],
    fun u ↦ by rw [tHooftLoop, he, h.2, map_smul]⟩

/-- The sign on a plaquette changes by the holonomy of the chosen link flips. -/
theorem plaquetteHamiltonian_flipOp (a : ℂ) (b : 𝕍 → ℂ) (c : 𝒞) (φ : 𝓗) :
    plaquetteHamiltonian a b (𝓕 c φ) =
      𝓕 c (plaquetteHamiltonian a (fun p ↦ b p * ((plaquetteSign c p : ℤ) : ℂ)) φ) := by
  have he : Commute (𝓕 c) (electricHamiltonian (squareTorus L)) := by
    refine Commute.sum_right _ _ _ fun e _ ↦ ?_
    rw [electric_eq, map_sub, map_one, ← flipOp_mulSingle]
    exact Commute.sub_right (R := Module.End ℂ 𝓗) (Commute.one_right _)
      ((Commute.all c _).map 𝓕)
  have he' : electricHamiltonian (squareTorus L) (𝓕 c φ) =
      𝓕 c (electricHamiltonian (squareTorus L) φ) := LinearMap.congr_fun he.eq.symm φ
  simp only [plaquetteHamiltonian, LinearMap.sub_apply, LinearMap.smul_apply, he',
    LinearMap.sum_apply, map_sub, map_smul, map_sum]
  congr 1
  refine sum_congr rfl fun p _ ↦ ?_
  have hw := LinearMap.congr_fun (wilsonLoop_mul_flipOp (squareTorus L)
    (squarePlaquette p) c) φ
  rw [holonomy_squarePlaquette_eq_plaquetteSign, LinearMap.smul_apply] at hw
  change (system (L := L)).wilsonLoop (squarePlaquette p) (𝓕 c φ) = _ at hw
  rw [hw, smul_smul]
  rfl

/-- Two sign patterns of equal product are conjugate by the same link flip for
every choice of the plaquette strengths and the electric coupling. -/
theorem exists_flipOp_plaquetteHamiltonian {r t : 𝕍 → ℤˣ}
    (h : ∏ p, r p = ∏ p, t p) :
    ∃ c : 𝒞, ∀ (a : ℂ) (b : 𝕍 → ℂ) (φ : 𝓗),
      plaquetteHamiltonian a (fun p ↦ b p * ((r p : ℤ) : ℂ)) (𝓕 c φ) =
        𝓕 c (plaquetteHamiltonian a (fun p ↦ b p * ((t p : ℤ) : ℂ)) φ) := by
  obtain ⟨c, hc⟩ := exists_plaquetteSign_eq (fun p ↦ r p * t p)
    (by rw [prod_mul_distrib, h, Int.units_mul_self])
  refine ⟨c, fun a b φ ↦ ?_⟩
  have ht (p : 𝕍) : b p * ((r p : ℤ) : ℂ) * ((plaquetteSign c p : ℤ) : ℂ) =
      b p * ((t p : ℤ) : ℂ) := by
    rw [hc, Units.val_mul, Int.cast_mul, mul_assoc, ← mul_assoc _ _ ((t p : ℤ) : ℂ),
      RepFunctions.sign_mul_self, one_mul]
  simp only [plaquetteHamiltonian_flipOp, ht]

/-- An electric flip intertwining two operators induces an equivalence of
every pair of corresponding eigenspaces in a fixed charge and winding class. -/
def classEigenspaceEquiv {A B : Module.End ℂ 𝓗} (c : 𝒞)
    (h : ∀ φ, A (𝓕 c φ) = 𝓕 c (B φ)) (s : 𝕍 → ℤˣ) (w : ℤˣ × ℤˣ) (z : ℂ) :
    ↥(chargeClass L s w ⊓ Module.End.eigenspace B z) ≃ₗ[ℂ]
      ↥(chargeClass L s w ⊓ Module.End.eigenspace A z) where
  toFun x := ⟨𝓕 c x.val, Submodule.mem_inf.mpr
    ⟨flipOp_mem_chargeClass c (Submodule.mem_inf.mp x.property).1,
      Module.End.mem_eigenspace_iff.mpr (by
        rw [h, Module.End.mem_eigenspace_iff.mp (Submodule.mem_inf.mp x.property).2,
          map_smul])⟩⟩
  invFun x := ⟨𝓕 c x.val, Submodule.mem_inf.mpr
    ⟨flipOp_mem_chargeClass c (Submodule.mem_inf.mp x.property).1,
      Module.End.mem_eigenspace_iff.mpr (by
        have h' := h (𝓕 c x.val)
        rw [flipOp_apply_twice, Module.End.mem_eigenspace_iff.mp
          (Submodule.mem_inf.mp x.property).2] at h'
        rw [← flipOp_apply_twice c (B _), ← h', map_smul])⟩⟩
  left_inv x := Subtype.ext (flipOp_apply_twice c _)
  right_inv x := Subtype.ext (flipOp_apply_twice c _)
  map_add' x y := Subtype.ext (map_add (𝓕 c) x.val y.val)
  map_smul' z x := Subtype.ext (map_smul (𝓕 c) z x.val)

/-- At fixed electric charges and fixed winding numbers, the product of the
plaquette signs determines all eigenvalues with their geometric multiplicities. -/
theorem finrank_plaquetteHamiltonian_eq {r t : 𝕍 → ℤˣ}
    (h : ∏ p, r p = ∏ p, t p) (a : ℂ) (b : 𝕍 → ℂ) (s : 𝕍 → ℤˣ)
    (w : ℤˣ × ℤˣ) (z : ℂ) :
    Module.finrank ℂ ↥(chargeClass L s w ⊓ Module.End.eigenspace
      (plaquetteHamiltonian a (fun p ↦ b p * ((r p : ℤ) : ℂ))) z) =
    Module.finrank ℂ ↥(chargeClass L s w ⊓ Module.End.eigenspace
      (plaquetteHamiltonian a (fun p ↦ b p * ((t p : ℤ) : ℂ))) z) := by
  obtain ⟨c, hc⟩ := exists_flipOp_plaquetteHamiltonian h
  exact (classEigenspaceEquiv c (hc a b) s w z).finrank_eq.symm

theorem plaquetteHamiltonian_single (a b : ℂ) (p : 𝕍) :
    plaquetteHamiltonian a (fun q ↦ b * ((((Pi.mulSingle p (-1) : 𝕍 → ℤˣ) q : ℤˣ) : ℤ) : ℂ)) =
      frustratedHamiltonian L a b p := by
  let W (q : 𝕍) := (system (L := L)).wilsonLoop (squarePlaquette q)
  have he (q : 𝕍) : (b * ((((Pi.mulSingle p (-1) : 𝕍 → ℤˣ) q : ℤˣ) : ℤ) : ℂ)) • W q =
      b • W q - if p = q then (2 * b) • W p else 0 := by
    by_cases h : p = q
    · subst q
      simp only [Pi.mulSingle_eq_same, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one, mul_neg, mul_one, ↓reduceIte, two_mul, add_smul]
      have hn : (-b) • W p + b • W p = 0 := by
        rw [← add_smul, neg_add_cancel, zero_smul]
      rw [eq_neg_of_add_eq_zero_left hn]
      abel
    · simp [h]
  rw [frustratedHamiltonian, ← plaquetteHamiltonian_const, plaquetteHamiltonian,
    plaquetteHamiltonian]
  change _ - (∑ q, (b * ((((Pi.mulSingle p (-1) : 𝕍 → ℤˣ) q : ℤˣ) : ℤ) : ℂ)) • W q) =
    (_ - ∑ q, b • W q) + (2 * b) • W p
  simp only [he, sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
  abel

/-- All patterns with an odd number of reversals are equivalent to one reversal
at any prescribed plaquette, simultaneously for all uniform couplings. -/
theorem exists_flipOp_frustrated {r : 𝕍 → ℤˣ} (hr : ∏ p, r p = -1) (p : 𝕍) :
    ∃ c : 𝒞, ∀ (a b : ℂ) (φ : 𝓗),
      plaquetteHamiltonian a (fun q ↦ b * ((r q : ℤ) : ℂ)) (𝓕 c φ) =
        𝓕 c (frustratedHamiltonian L a b p φ) := by
  have hp : ∏ q, r q = ∏ q, Pi.mulSingle p (-1 : ℤˣ) q := by
    rw [hr, prod_eq_single p, Pi.mulSingle_eq_same]
    · exact fun q _ h ↦ Pi.mulSingle_eq_of_ne h _
    · simp
  obtain ⟨c, hc⟩ := exists_flipOp_plaquetteHamiltonian hp
  exact ⟨c, fun a b φ ↦ by
    rw [hc a (fun _ ↦ b), plaquetteHamiltonian_single]⟩

/-- An even number of reversals preserves the entire spectrum in every class. -/
theorem exists_flipOp_unfrustrated {r : 𝕍 → ℤˣ} (hr : ∏ p, r p = 1) :
    ∃ c : 𝒞, ∀ (a b : ℂ) (φ : 𝓗),
      plaquetteHamiltonian a (fun q ↦ b * ((r q : ℤ) : ℂ)) (𝓕 c φ) =
        𝓕 c ((couplings (L := L) a b).interaction.hamiltonian φ) := by
  obtain ⟨c, hc⟩ := exists_flipOp_plaquetteHamiltonian
    (t := fun _ ↦ 1) (by simpa using hr : ∏ p, r p = ∏ _p : 𝕍, (1 : ℤˣ))
  exact ⟨c, fun a b φ ↦ by
    simpa only [Units.val_one, Int.cast_one, mul_one, plaquetteHamiltonian_const]
      using hc a (fun _ ↦ b) φ⟩

end LGT.Z2
