/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PenaltySpinDirac

/-!
# The hopping without species rotation

The supplement of arXiv:1208.4299 replaces the Dirac hopping `i η ψ†_n σ_k ψ_{n+k}` by hops that
keep the species, in terms of the spinor `χ_n = σ_x^{n₁+n₂} ψ_n`:

`i η Σ_n (χ†_n χ_{n+1} - h.c.) + η Σ_n (χ†_n σ_z χ_{n+2} + h.c.) + M Σ_n (-1)^{n₁+n₂} χ†_n σ_z χ_n`,

together with the field `2 β Σ_n (L_x^1 + (-1)^{n₁+n₂} L_x^2)`. The mass term is the one of `ψ`, the
hopping and the field differ from those of `ψ` by the sign `(-1)^{n₁+n₂}` on the links of the
second direction, and the effective Hamiltonian of second order is the same, as claimed.

Source: Zohar, Cirac and Reznik, arXiv:1208.4299, supplement, lines 348–380.

## Main definitions

* `LGT.PenaltySpin.chiModes` — the modes of `χ`; `LGT.PenaltySpin.chiHop` — the hopping.
* `LGT.PenaltySpin.chiPerturbation` — the primitive Hamiltonian without its diagonal terms.

## Main results

* `LGT.PenaltySpin.annihilation_chi`, `LGT.PenaltySpin.chiHop_eq`,
  `LGT.PenaltySpin.bilinear_chi_mass`.
* `LGT.PenaltySpin.effective_chi` — **the same effective Hamiltonian**.
-/

namespace LGT

namespace PenaltySpin

open PenaltyLinks GaussPenaltyBound

variable {n : Type*} [Fintype n] [LinearOrder n] {L : ℕ} (ι : n ≃ (ZMod L × ZMod L) × Fin 2)

/-- The exchange of the two species on the vertices with sign `-1`. -/
def speciesFlip (L : ℕ) : (ZMod L × ZMod L) × Fin 2 ≃ (ZMod L × ZMod L) × Fin 2 where
  toFun x := (x.1, if vertexSign x.1 = 1 then x.2 else x.2 + 1)
  invFun x := (x.1, if vertexSign x.1 = 1 then x.2 else x.2 + 1)
  left_inv x := by
    have h : ∀ α : Fin 2, α + 1 + 1 = α := by decide
    refine Prod.ext rfl ?_
    by_cases hx : vertexSign x.1 = 1 <;> simp [hx, h]
  right_inv x := by
    have h : ∀ α : Fin 2, α + 1 + 1 = α := by decide
    refine Prod.ext rfl ?_
    by_cases hx : vertexSign x.1 = 1 <;> simp [hx, h]

/-- The modes of `χ`. -/
def chiModes : n ≃ (ZMod L × ZMod L) × Fin 2 :=
  ι.trans (speciesFlip L)

/-- The matrix `σ_x^{n₁+n₂}`. -/
def flipMatrix (v : ZMod L × ZMod L) : Matrix (Fin 2) (Fin 2) ℂ :=
  if vertexSign v = 1 then 1 else !![0, 1; 1, 0]

/-- **`χ_n = σ_x^{n₁+n₂} ψ_n`.** Source: arXiv:1208.4299, supplement, line 376. -/
theorem annihilation_chi (v : ZMod L × ZMod L) (α : Fin 2) :
    annihilation ((chiModes ι).symm (v, α)) =
      ∑ β, flipMatrix v α β • annihilation (ι.symm (v, β)) := by
  have h : (chiModes ι).symm (v, α) = ι.symm (v, if vertexSign v = 1 then α else α + 1) := rfl
  rw [h, flipMatrix]
  split_ifs
  · simp [Matrix.one_apply]
  · fin_cases α <;> simp [Fin.sum_univ_two]

/-- The bilinears of `χ` in terms of `ψ`. -/
theorem bilinear_chi (v w : ZMod L × ZMod L) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    bilinear (chiModes ι) v w M = bilinear ι v w (flipMatrix v * M * flipMatrix w) := by
  have h1 : ∀ i j, star (flipMatrix v i j) = flipMatrix v j i := by
    intro i j
    unfold flipMatrix
    split_ifs
    · fin_cases i <;> fin_cases j <;> simp
    · fin_cases i <;> fin_cases j <;> simp
  rw [bilinear_eq, bilinear_eq]
  simp only [annihilation_chi, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Fin.sum_univ_two, h1, Matrix.mul_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  module

/-- The hopping `i η χ†_n χ_{n+1}` and `η χ†_n σ_z χ_{n+2}`. Source: arXiv:1208.4299,
equation `Hpf2`. -/
noncomputable def chiHop (η : ℝ) (e : (ZMod L × ZMod L) × Bool) : Matrix (Finset n) (Finset n) ℂ :=
  if e.2 then (η : ℂ) • bilinear (chiModes ι) ((squareTorus L).src e) ((squareTorus L).dst e)
      !![1, 0; 0, -1]
    else (Complex.I * η) •
      bilinear (chiModes ι) ((squareTorus L).src e) ((squareTorus L).dst e) 1

/-- The sign `1` on the links of the first direction and `(-1)^{n₁+n₂}` on those of the second. -/
def linkSign (e : (ZMod L × ZMod L) × Bool) : ℤˣ :=
  if e.2 then vertexSign ((squareTorus L).src e) else 1

/-- **The hopping of `χ` is the Dirac hopping of `ψ`** up to the sign of the link. -/
theorem chiHop_eq [NeZero L] (hL : Even L) (η : ℝ) (e : (ZMod L × ZMod L) × Bool) :
    chiHop ι η e = ((linkSign e : ℤ) : ℂ) • diracHop ι η e := by
  have hs := vertexSign_dst hL e
  have h1 : ((-1 : ℤˣ) = 1) = False := by decide
  rw [chiHop, diracHop, linkSign]
  rcases Int.units_eq_one_or (vertexSign ((squareTorus L).src e)) with h | h <;>
    rw [h] at hs <;> cases he : e.2 <;>
    simp only [bilinear_chi, flipMatrix, h, hs, h1, neg_neg, ite_true, ite_false,
      Bool.false_eq_true, ← bilinear_smul] <;> congr 1 <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> simp [sigma, mul_right_comm _ _ Complex.I]

/-- **The mass term**, `(-1)^{n₁+n₂} χ†_n σ_z χ_n = ψ†_n σ_z ψ_n`. -/
theorem bilinear_chi_mass (v : ZMod L × ZMod L) :
    ((vertexSign v : ℤ) : ℂ) • bilinear (chiModes ι) v v !![1, 0; 0, -1] =
      bilinear ι v v !![1, 0; 0, -1] := by
  have h1 : ((-1 : ℤˣ) = 1) = False := by decide
  rcases Int.units_eq_one_or (vertexSign v) with h | h <;>
    simp only [bilinear_chi, flipMatrix, h, h1, ite_true, ite_false, ← bilinear_smul] <;>
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp

variable [NeZero L] (N : ℕ)

/-- **The alternative primitive Hamiltonian** without its diagonal terms. Source:
arXiv:1208.4299, equations `Hpb2` and `Hpf2`. -/
noncomputable def chiPerturbation (Ω β η : ℝ) : Module.End ℂ (DiracSpace L n N) :=
  (Ω : ℂ) • ∑ p, ∑ i, (Lx _ (squareLink p i) * Lx _ (squareLink p (i + 1)) +
    Ly _ (squareLink p i) * Ly _ (squareLink p (i + 1))) +
    ∑ e, ((2 * β * (linkSign e : ℤ) : ℂ) • Lx _ e +
      (matter _ (chiHop ι η e) + matter _ (chiHop ι η e).conjTranspose))

/-- The alternative perturbation as a sum of terms that shift the Gauss law: those of `ψ`, with the
sign of the link on the link terms. -/
theorem chiPerturbation_eq (hL : Even L) (Ω β η : ℝ) :
    chiPerturbation ι N Ω β η =
      ∑ k, terms (Lp _) (Lm _) squareLink (Ω : ℂ)
        (fun e ↦ ((linkSign e : ℤ) : ℂ) • ((β : ℂ) • Lp (fun _ ↦ N) e +
          matter _ (diracRaise ι η e)))
        (fun e ↦ ((linkSign e : ℤ) : ℂ) • ((β : ℂ) • Lm (fun _ ↦ N) e +
          matter _ (diracRaise ι η e).conjTranspose)) k := by
  rw [sum_terms, chiPerturbation, exchange]
  simp only [Lx_mul_Lx_add_Ly_mul_Ly]
  refine congrArg₂ (· + ·) rfl ?_
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have h1 : chiHop ι η e + (chiHop ι η e).conjTranspose =
      ((linkSign e : ℤ) : ℂ) • (diracRaise ι η e + (diracRaise ι η e).conjTranspose) := by
    have h2 : star ((linkSign e : ℤ) : ℂ) = ((linkSign e : ℤ) : ℂ) := map_intCast (starRingEnd ℂ) _
    rw [chiHop_eq ι hL, Matrix.conjTranspose_smul, h2, ← smul_add, diracRaise]
    split_ifs
    · rw [Matrix.conjTranspose_conjTranspose, add_comm]
    · rfl
  rw [← matter_add, h1, matter_smul, matter_add, Lx]
  module

/-- **The alternative primitive theory has the same effective Hamiltonian of second order.**
Source: arXiv:1208.4299, supplement, lines 373–380. -/
theorem effective_chi (hL : Even L) (h3 : 3 ≤ L)
    (f : ((ZMod L × ZMod L) × Bool → ℕ) × Finset n → ℝ) (Ω β η l : ℝ) :
    effectiveWith (energy (fun _ ↦ N) f)
        (commute_gaussSpin_energy (fun _ ↦ N) (squareTorus L) (diracCharge N ι) f)
        (chiPerturbation ι N Ω β η) l 2 =
      effective (fun _ ↦ N) (squareTorus L) squareLink (diracCharge N ι) f Ω β (diracRaise ι η)
        l := by
  ext1 φ
  have h1 : ∀ e : (ZMod L × ZMod L) × Bool, ((linkSign e : ℤ) : ℂ) * (linkSign e : ℤ) = 1 :=
    fun e ↦ by
    rcases Int.units_eq_one_or (linkSign e) with h | h <;> simp [h]
  have hY := isHop_diracRaise hL ι η (diracShift N)
  have key : ∀ W W', W = chiPerturbation ι N Ω β η →
      W' = perturbation (fun _ ↦ N) squareLink Ω β (diracRaise ι η) →
      effectiveWith (energy (fun _ ↦ N) f)
        (commute_gaussSpin_energy (fun _ ↦ N) (squareTorus L) (diracCharge N ι) f) W l 2 φ =
      effectiveWith (energy (fun _ ↦ N) f)
        (commute_gaussSpin_energy (fun _ ↦ N) (squareTorus L) (diracCharge N ι) f) W' l 2 φ := by
    intro W W' hW hW'
    rw [chiPerturbation_eq ι N hL] at hW
    rw [perturbation_eq] at hW'
    subst hW hW'
    refine Subtype.ext ?_
    refine (coe_effectiveWith_terms_apply (isPlaquettes_squareTorus h3)
      (ends_squareTorus_injective h3)
      (isSymmetric_gaussSpin (fun _ ↦ N) (squareTorus L) (diracCharge N ι)) (isLadder _)
      (shifts_Lp _ _ _) (shifts_Lm _ _ _) (Ω : ℂ)
      (fun e ↦ (shifts_raise _ hY β e).smul _) (fun e ↦ (shifts_lower _ hY β e).smul _)
      (energy _ f) (commute_gaussSpin_energy _ _ _ f) l φ).trans
      (Eq.trans ?_ (coe_effectiveWith_terms_apply (isPlaquettes_squareTorus h3)
        (ends_squareTorus_injective h3)
        (isSymmetric_gaussSpin (fun _ ↦ N) (squareTorus L) (diracCharge N ι)) (isLadder _)
        (shifts_Lp _ _ _) (shifts_Lm _ _ _) (Ω : ℂ) (shifts_raise _ hY β) (shifts_lower _ hY β)
        (energy _ f) (commute_gaussSpin_energy _ _ _ f) l φ).symm)
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, h1, one_smul]
  exact key _ _ rfl rfl

end PenaltySpin

end LGT
