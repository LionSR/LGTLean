/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.PlaquetteSigns
import LGTLean.Examples.Z2Square.ChargeMeans

/-!
# Electric charges and magnetic signs on the square torus

Prescribe static charges, the two winding numbers and a sign `r p` on
each plaquette. The first two data specify the bonds of a dual Ising
model. The product of the plaquette signs specifies the parity under
global spin reversal. We give an equivalence on each eigenspace.

The change of basis is elementary. Multiplication by the spin character
of `r` absorbs the signs of the transverse fields. The character acquires
the factor `∏ p, r p` under global spin reversal.
-/

open Matrix Finset ManyBody

noncomputable section

namespace LGT.Z2

open GroupElement Ising

variable {L : ℕ} [NeZero L]

local notation "𝕍" => ZMod L × ZMod L
local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => ((ZMod L × ZMod L) × Bool → ℤˣ)

local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝓓" => DualSpace (ZMod L × ZMod L)

/-- Multiplication by a spin character is an involution. -/
def mulSpinCharacter (r : 𝕍 → ℤˣ) : (𝕌 → ℂ) ≃ₗ[ℂ] (𝕌 → ℂ) where
  toFun f U := ((spinCharacter U r : ℤ) : ℂ) * f U
  invFun f U := ((spinCharacter U r : ℤ) : ℂ) * f U
  left_inv f := funext fun U ↦ by
    dsimp only
    rw [← mul_assoc, RepFunctions.sign_mul_self, one_mul]
  right_inv f := funext fun U ↦ by
    dsimp only
    rw [← mul_assoc, RepFunctions.sign_mul_self, one_mul]
  map_add' f g := funext fun U ↦ mul_add _ _ _
  map_smul' z f := funext fun U ↦ mul_left_comm _ _ _

/-- The signed Fourier transform on the plaquette variables. -/
def signedFourier (r : 𝕍 → ℤˣ) : 𝓓 ≃ₗ[ℂ] (𝕌 → ℂ) :=
  dualFourierEquiv.trans (mulSpinCharacter r)

theorem signedFourier_apply (r : 𝕍 → ℤˣ) (x : 𝓓) (U : 𝕌) :
    signedFourier r x U = ((spinCharacter U r : ℤ) : ℂ) * dualFourier x U := rfl

theorem mem_constraint_iff_parity (r : 𝕍 → ℤˣ) (x : 𝓓) :
    x ∈ dualConstraint L ↔
      ∀ U, signedFourier r x (flipAll U) = ((((∏ p, r p) : ℤˣ) : ℤ) : ℂ) * signedFourier r x U := by
  constructor
  · intro hx U
    rw [signedFourier_apply, spinCharacter_flipAll, Units.val_mul, Int.cast_mul,
      dualFourier_even hx, signedFourier_apply, mul_assoc]
  · intro h
    apply mem_dualConstraint_of_even
    intro U
    have hu := h U
    rw [signedFourier_apply, spinCharacter_flipAll, Units.val_mul, Int.cast_mul,
      signedFourier_apply, ← mul_assoc] at hu
    apply mul_left_cancel₀ _ hu
    exact mul_ne_zero (by exact_mod_cast Units.ne_zero _) (by exact_mod_cast Units.ne_zero _)

/-- The dual operator before the change of basis. -/
def plaquetteDualHamiltonian (j : 𝒞) (r : 𝕍 → ℤˣ) (a b : ℂ) : Module.End ℂ 𝓓 :=
  signedDualHamiltonian j a b + ∑ p, (b - b * ((r p : ℤ) : ℂ)) • dualZ p

theorem plaquetteDualHamiltonian_mem (j : 𝒞) (r : 𝕍 → ℤˣ) (a b : ℂ) {x : 𝓓}
    (hx : x ∈ dualConstraint L) : plaquetteDualHamiltonian j r a b x ∈ dualConstraint L := by
  simp only [plaquetteDualHamiltonian, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply]
  exact Submodule.add_mem _ (signedDualHamiltonian_mem j a b hx)
    (Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (dualZ_mem_dualConstraint p hx))

theorem plaquetteHamiltonian_chargeMap (j : 𝒞) (r : 𝕍 → ℤˣ) (a b : ℂ) (x : 𝓓) :
    plaquetteHamiltonian a (fun p ↦ b * ((r p : ℤ) : ℂ)) (chargeMap j x) =
      chargeMap j (plaquetteDualHamiltonian j r a b x) := by
  have hw (p : 𝕍) : (system (L := L)).wilsonLoop (squarePlaquette p) (chargeMap j x) =
      chargeMap j (dualZ p x) := by
    have hh := LinearMap.congr_fun (wilsonLoop_comp_chargeMap j p) x
    simp only [LinearMap.comp_apply] at hh
    exact hh
  have he : plaquetteHamiltonian a (fun _ ↦ b) (chargeMap j x) =
      chargeMap j (signedDualHamiltonian j a b x) := by
    rw [plaquetteHamiltonian_const]
    exact hamiltonian_signOp_torusDualityMap j a b x
  rw [plaquetteDualHamiltonian, LinearMap.add_apply, map_add, ← he]
  simp only [plaquetteHamiltonian, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, hw, map_sum, map_smul]
  have hs (p : 𝕍) : (b - b * ((r p : ℤ) : ℂ)) • chargeMap j (dualZ p x) =
      b • chargeMap j (dualZ p x) - (b * ((r p : ℤ) : ℂ)) • chargeMap j (dualZ p x) :=
    by rw [eq_sub_iff_add_eq, ← add_smul, sub_add_cancel]
  simp only [hs, sum_sub_distrib]
  abel

/-- The signed transform removes all the plaquette signs from the matrix. -/
theorem signedFourier_plaquetteDualHamiltonian (j : 𝒞) (r : 𝕍 → ℤˣ) (a b : ℝ) (x : 𝓓) :
    signedFourier r (plaquetteDualHamiltonian j r a b x) =
      -((twistedMatrix (dualSigns j) a b).map ((↑) : ℝ → ℂ)).mulVec
        (signedFourier r x) - ((b * L ^ 2 : ℝ) : ℂ) • signedFourier r x := by
  funext U
  let c : ℂ := ((spinCharacter U r : ℤ) : ℂ)
  have he : ∑ q, (signedFourier r x U - signedFourier r x (flipSpin q U)) =
      c * (∑ q, (dualFourier x U - dualFourier x (flipSpin q U))) +
        c * ∑ p, (1 - ((r p : ℤ) : ℂ)) * dualFourier x (flipSpin (vertexEquiv L p) U) := by
    rw [← Equiv.sum_comp (vertexEquiv L) (fun q ↦ signedFourier r x U -
      signedFourier r x (flipSpin q U)), ← Equiv.sum_comp (vertexEquiv L)
        (fun q ↦ dualFourier x U - dualFourier x (flipSpin q U)),
      mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [signedFourier_apply, signedFourier_apply, spinCharacter_flipSpin, Units.val_mul,
      Int.cast_mul]
    dsimp only [c]
    ring
  have ht (p : 𝕍) : (b : ℂ) - b * ((r p : ℤ) : ℂ) = b * (1 - ((r p : ℤ) : ℂ)) := by ring
  rw [signedFourier_apply, plaquetteDualHamiltonian, LinearMap.add_apply, map_add,
    dualFourier_signedDualHamiltonian, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
    Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, twistedMatrix_mulVec, twistedMatrix_mulVec, he]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, dualFourier_dualZ, smul_eq_mul, ht, mul_assoc (b : ℂ), ← mul_sum]
  rw [signedFourier_apply]
  dsimp only [c]
  ring

theorem chargeMap_inj (j : 𝒞) {x y : 𝓓} (hx : x ∈ dualConstraint L)
    (hy : y ∈ dualConstraint L) : chargeMap j x = chargeMap j y ↔ x = y := by
  refine ⟨fun h ↦ sub_eq_zero.mp ?_, fun h ↦ congrArg _ h⟩
  have he : chargeMap j (x - y) = 0 := by rw [map_sub, h, sub_self]
  apply torusDualityMap_injective 1 (Submodule.sub_mem _ hx hy)
  rw [← signOp_signOp j (torusDualityMap 1 (x - y))]
  exact (congrArg (signOp j) he).trans (map_zero _)

/-- The two energy conventions differ by a sign and a scalar shift. -/
theorem signed_eigen_iff (j : 𝒞) (r : 𝕍 → ℤˣ) (a b : ℝ) (z : ℂ) {x : 𝓓}
    (hx : x ∈ dualConstraint L) :
    plaquetteHamiltonian a (fun p ↦ b * ((r p : ℤ) : ℂ)) (chargeMap j x) = z • chargeMap j x ↔
      (twistedMatrix (dualSigns j) a b).map ((↑) : ℝ → ℂ) *ᵥ signedFourier r x =
        (-z - ((b * L ^ 2 : ℝ) : ℂ)) • signedFourier r x := by
  rw [plaquetteHamiltonian_chargeMap, ← map_smul,
    chargeMap_inj j (plaquetteDualHamiltonian_mem j r _ _ hx) (Submodule.smul_mem _ _ hx),
    ← (signedFourier r).injective.eq_iff, signedFourier_plaquetteDualHamiltonian, map_smul,
    sub_smul, neg_smul]
  constructor <;> intro h <;> linear_combination (norm := abel) -h

/-- Spin states of parity `ε` for global reversal. -/
def spinParity (L : ℕ) [NeZero L] (ε : ℤˣ) :
    Submodule ℂ (((Fin 2 → ZMod L) → Multiplicative (ZMod 2)) → ℂ) where
  carrier := {f | ∀ U, f (flipAll U) = ((ε : ℤ) : ℂ) * f U}
  zero_mem' := fun _ ↦ by simp
  add_mem' := fun {f g} hf hg U ↦ by rw [Pi.add_apply, hf, hg, Pi.add_apply, mul_add]
  smul_mem' := fun z f hf U ↦ by
    rw [Pi.smul_apply, hf, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem signedFourier_mem_spinParity (r : 𝕍 → ℤˣ) (x : 𝓓) :
    signedFourier r x ∈ spinParity L (∏ p, r p) ↔ x ∈ dualConstraint L :=
  (mem_constraint_iff_parity r x).symm

/-- **Duality at fixed electric and magnetic data.** The bond signs `dualSigns j`
encode the charges and both winding numbers. The plaquette signs `r` enter the
spin spectrum only through their product. The equivalence preserves geometric
multiplicities at every energy, including degenerate levels. -/
def signedEigenspaceEquiv {j : 𝒞} {s : 𝕍 → ℤˣ} {w : ℤˣ × ℤˣ}
    (h1 : ∀ v, linkCharacter j (starConfig v) = s v)
    (h2 : ∀ u, linkCharacter j (windingConfig u) = sectorSign w u)
    (r : 𝕍 → ℤˣ) (a b : ℝ) (z : ℂ) :
    ↥(spinParity L (∏ p, r p) ⊓ Module.End.eigenspace
      ((twistedMatrix (dualSigns j) a b).map ((↑) : ℝ → ℂ)).mulVecLin
        (-z - ((b * L ^ 2 : ℝ) : ℂ))) ≃ₗ[ℂ]
    ↥(chargeClass L s w ⊓ Module.End.eigenspace
      (plaquetteHamiltonian a (fun p ↦ b * ((r p : ℤ) : ℂ))) z) := by
  let V := spinParity L (∏ p, r p) ⊓ Module.End.eigenspace
    ((twistedMatrix (dualSigns j) a b).map ((↑) : ℝ → ℂ)).mulVecLin
      (-z - ((b * L ^ 2 : ℝ) : ℂ))
  let W := chargeClass L s w ⊓ Module.End.eigenspace
    (plaquetteHamiltonian a (fun p ↦ b * ((r p : ℤ) : ℂ))) z
  have he (x : 𝓓) : signedFourier r x ∈ V ↔
      x ∈ dualConstraint L ∧ chargeMap j x ∈ W := by
    simp only [V, W, Submodule.mem_inf, signedFourier_mem_spinParity,
      Module.End.mem_eigenspace_iff, mulVecLin_apply]
    exact ⟨fun h ↦ ⟨h.1, chargeMap_mem h1 h2 x, (signed_eigen_iff j r a b z h.1).mpr h.2⟩,
      fun h ↦ ⟨h.1, (signed_eigen_iff j r a b z h.1).mp h.2.2⟩⟩
  have hf (f : V) : (signedFourier r).symm f.val ∈ dualConstraint L ∧
      chargeMap j ((signedFourier r).symm f.val) ∈ W :=
    (he _).mp (by rw [LinearEquiv.apply_symm_apply]; exact f.property)
  let T : V →ₗ[ℂ] W :=
    ((chargeMap j ∘ₗ (signedFourier r).symm.toLinearMap).domRestrict V).codRestrict W
      fun f ↦ by
        rw [LinearMap.domRestrict_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        exact (hf f).2
  refine LinearEquiv.ofBijective T ⟨fun f g h ↦ ?_, fun φ ↦ ?_⟩
  · have hh := congrArg Subtype.val h
    simp only [T, LinearMap.codRestrict_apply, LinearMap.domRestrict_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap] at hh
    exact Subtype.ext ((signedFourier r).symm.injective
      ((chargeMap_inj j (hf f).1 (hf g).1).mp hh))
  · obtain ⟨x, hx, hxφ⟩ := exists_chargeMap_eq h1 h2 (Submodule.mem_inf.mp φ.property).1
    have hW : chargeMap j x ∈ W := hxφ.symm ▸ φ.property
    refine ⟨⟨signedFourier r x, (he x).mpr ⟨hx, hW⟩⟩, Subtype.ext ?_⟩
    simp only [T, LinearMap.codRestrict_apply, LinearMap.domRestrict_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, hxφ]

/-- An eigenvalue witnessed by a nonzero state of specified charges and windings. -/
def HasClassEigenvalue (A : Module.End ℂ 𝓗) (s : 𝕍 → ℤˣ) (w : ℤˣ × ℤˣ) (z : ℂ) : Prop :=
  ∃ φ ∈ chargeClass L s w, φ ≠ 0 ∧ A φ = z • φ

theorem hasClassEigenvalue_iff {j : 𝒞} {s : 𝕍 → ℤˣ} {w : ℤˣ × ℤˣ}
    (h1 : ∀ v, linkCharacter j (starConfig v) = s v)
    (h2 : ∀ u, linkCharacter j (windingConfig u) = sectorSign w u)
    (r : 𝕍 → ℤˣ) (a b : ℝ) (z : ℂ) :
    HasClassEigenvalue (plaquetteHamiltonian a (fun p ↦ b * ((r p : ℤ) : ℂ))) s w z ↔
      ∃ f : 𝕌 → ℂ, f ≠ 0 ∧ f ∈ spinParity L (∏ p, r p) ∧
        (twistedMatrix (dualSigns j) a b).map ((↑) : ℝ → ℂ) *ᵥ f =
          (-z - ((b * L ^ 2 : ℝ) : ℂ)) • f := by
  have he := (signedEigenspaceEquiv h1 h2 r a b z).toEquiv.nontrivial_congr.symm
  rw [Submodule.nontrivial_iff_ne_bot, Submodule.nontrivial_iff_ne_bot,
    Submodule.ne_bot_iff, Submodule.ne_bot_iff] at he
  simp only [Submodule.mem_inf, Module.End.mem_eigenspace_iff, mulVecLin_apply] at he
  refine Iff.trans ?_ (Iff.trans he ?_)
  · unfold HasClassEigenvalue
    exact exists_congr fun _ ↦ by tauto
  · exact exists_congr fun _ ↦ and_comm

end LGT.Z2
