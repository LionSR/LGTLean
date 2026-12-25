/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.MagneticGroundSpace
import LGTLean.Realization.FiniteFourier
import LGTLean.Reduction.SiteResolution

/-!
# The electric term with an energy for every irreducible representation

The most general electric term of a gauge theory with a finite gauge group is a sum over the links
of `Σ_j E(j) Π_j`, with `Π_j` the projection of the link onto the irreducible representation `j`
and `E(j)` a real number: Zohar and Burrello, arXiv:1409.3085v2, `electricp` (lines 403–407). In
the library's form of the electric operator, `LGT.GroupElement.electric` of a class function `c`,
it is the one of `c(h) = |G|⁻¹ Σ_j E(j) dim(j) χ_j(h)`.

If `E` vanishes on the trivial representation and is at least `γ > 0` on the others, this kernel
satisfies `ManyBody.IsGappedKernel`, the hypothesis of the theorems on the gap at strong coupling
in `LGTLean/Models/PureGauge/StrongCouplingGap.lean`. The simplest choice is `E(j) = 1` for every
nontrivial representation, `c(h) = δ_{h,1} - 1/|G|`: the electric term of a link is one minus the
average over the translations, as in the vertex terms of a quantum double.

The irreducible representations are a complete family of unitary ones, as in
`LGTLean/Realization/FiniteFourier.lean`; every finite group has one
(`LGT.FiniteFourier.exists_unitary_complete`).

## Main definitions

* `LGT.GroupElement.energyKernel` — the class function of `Σ_j E(j) Π_j`.
* `LGT.GroupElement.averageKernel` — the class function `δ_{h,1} - 1/|G|`.

## Main results

* `LGT.GroupElement.electric_energyKernel_apply` — the matrix elements of `D_j` are eigenvectors
  with the eigenvalue `E(j)`.
* `LGT.GroupElement.isGappedKernel_energyKernel`,
  `LGT.GroupElement.isGappedKernel_averageKernel` — the electric operator vanishes on the
  constants and is at least `γ` on the functions of mean zero.
-/

open Matrix ManyBody Finset

noncomputable section

namespace LGT

namespace GroupElement

open FiniteFourier

variable {G : Type*} [Group G] [Fintype G]

/-- Rescaling a gapped kernel by a positive number rescales its gap. -/
theorem _root_.ManyBody.IsGappedKernel.smul {c : G → ℂ} {γ κ : ℝ} (hc : IsGappedKernel c γ)
    (hκ : 0 < κ) : IsGappedKernel ((κ : ℂ) • c) (κ * γ) where
  pos := mul_pos hκ hc.pos
  conj g k := by rw [Pi.smul_apply, hc.conj, Pi.smul_apply]
  inv g := by rw [Pi.smul_apply, hc.inv, Pi.smul_apply, star_smul]; simp
  sum_eq_zero := by simp only [Pi.smul_apply, ← smul_sum, hc.sum_eq_zero, smul_zero]
  gap ψ hψ := by
    have h1 : ∑ x, star (ψ x) * ∑ h, ((κ : ℂ) • c) h * ψ (h⁻¹ * x) =
        κ * ∑ x, star (ψ x) * ∑ h, c h * ψ (h⁻¹ * x) := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun x _ ↦ sum_congr rfl fun h _ ↦ by ring
    rw [h1, Complex.re_ofReal_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc.gap ψ hψ) hκ.le

section Average

variable [DecidableEq G]

variable (G) in
/-- The class function `δ_{h,1} - 1/|G|` of the electric operator that is one on every nontrivial
representation. -/
def averageKernel (h : G) : ℂ :=
  (if h = 1 then 1 else 0) - (Fintype.card G : ℂ)⁻¹

/-- **One minus the average over the group** has gap one above the constants. -/
theorem isGappedKernel_averageKernel : IsGappedKernel (averageKernel G) 1 where
  pos := one_pos
  conj g k := by simp [averageKernel]
  inv g := by simp [averageKernel, apply_ite star]
  sum_eq_zero := by simp [averageKernel]
  gap ψ hψ := by
    have h1 : ∀ x, ∑ h, averageKernel G h * ψ (h⁻¹ * x) = ψ x := fun x ↦ by
      have h2 : ∑ h : G, ψ (h⁻¹ * x) = 0 := by
        rw [← hψ, ← Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulRight x)) ψ]
        rfl
      simp only [averageKernel, sub_mul, sum_sub_distrib, ← mul_sum, h2, ite_mul, one_mul,
        zero_mul]
      simp
    simp only [h1, one_mul]
    rw [Complex.re_sum]
    refine (sum_congr rfl fun x _ ↦ ?_).le
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The translations other than the identity have total weight at most one in the average. -/
theorem sum_norm_averageKernel_le : ∑ h ∈ univ.erase (1 : G), ‖averageKernel G h‖ ≤ 1 := by
  have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  calc _ = ∑ _h ∈ univ.erase (1 : G), (Fintype.card G : ℝ)⁻¹ :=
        sum_congr rfl fun h hh ↦ by simp [averageKernel, ne_of_mem_erase hh]
    _ ≤ ∑ _h : G, (Fintype.card G : ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ ↦ by positivity
    _ = 1 := by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']

end Average

section Energies

variable {ι : Type*} [Fintype ι] {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  (D : ∀ J, G →* Matrix (d J) (d J) ℂ) (f : ι → ℝ)

/-- **The class function of the electric term `Σ_j E(j) Π_j`** of arXiv:1409.3085v2, `electricp`
(lines 403–407): `c(h) = |G|⁻¹ Σ_j E(j) dim(j) χ_j(h)`. -/
def energyKernel (h : G) : ℂ :=
  ∑ J, (f J : ℂ) * ((Fintype.card (d J) : ℂ) / Fintype.card G) * (D J h).trace

variable {D}

/-- The matrix of the operator is diagonal in the representation basis, with the energies `E(j)` on
the diagonal. -/
theorem convolutionMatrix_energyKernel (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ) [DecidableEq ι] :
    convolutionMatrix (energyKernel D f) =
      fourierMatrix D * diagonal (fun x ↦ (f x.1 : ℂ)) * (fourierMatrix D)ᴴ := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [convolutionMatrix, of_apply, energyKernel, mul_diagonal,
    conjTranspose_apply, Fintype.sum_sigma, Fintype.sum_prod_type, fourierMatrix_apply, star_mul',
    star_coeff]
  refine sum_congr rfl fun J _ ↦ ?_
  rw [map_mul, map_inv_eq_conjTranspose hU, trace, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [diag_apply, Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [conjTranspose_apply, ← coeff_mul_coeff_self]
  ring

/-- **The energies**: the matrix elements of `D_j`, as wave functions of a link, are eigenvectors
of the electric operator with the eigenvalue `E(j)`. -/
theorem electric_energyKernel_apply (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Surjective (groupAlgebraMap D)) (J : ι) (m k : d J) (x : G) :
    electric ℂ (energyKernel D f) (Finsupp.equivFunOnFinite.symm fun g ↦ D J g m k) x =
      f J * D J x m k := by
  classical
  have h1 : electric ℂ (energyKernel D f) (Finsupp.equivFunOnFinite.symm fun g ↦ D J g m k) x =
      (convolutionMatrix (energyKernel D f) *ᵥ fun g ↦ D J g m k) x := by
    rw [convolutionMatrix_mulVec, electric, LinearMap.sum_apply, Finsupp.finsetSum_apply]
    exact sum_congr rfl fun h _ ↦ by
      rw [LinearMap.smul_apply, Finsupp.smul_apply, leftHom_apply, smul_eq_mul]
      rfl
  have h0 : coeff G d J ≠ 0 := fun h ↦ by
    have h2 := coeff_mul_coeff_self (G := G) (d := d) J
    have h3 : Nonempty (d J) := ⟨m⟩
    rw [h, mul_zero, eq_comm, div_eq_zero_iff] at h2
    rcases h2 with h2 | h2 <;> exact Fintype.card_ne_zero (Nat.cast_eq_zero.mp h2)
  have h2 : (fun g ↦ D J g m k) =
      (coeff G d J)⁻¹ • (fourierMatrix D *ᵥ Pi.single ⟨J, (m, k)⟩ 1) := by
    funext g
    simp [h0]
  rw [h1, h2, mulVec_smul, convolutionMatrix_energyKernel f hU, mulVec_mulVec, Matrix.mul_assoc,
    fourierMatrix_conjTranspose_mul_self hU hD, Matrix.mul_one, ← mulVec_mulVec]
  have h3 : diagonal (fun x : Σ J, d J × d J ↦ (f x.1 : ℂ)) *ᵥ Pi.single ⟨J, (m, k)⟩ 1 =
      (f J : ℂ) • Pi.single ⟨J, (m, k)⟩ 1 := by
    funext y
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases h : y = ⟨J, (m, k)⟩
    · subst h; rfl
    · simp [h]
  rw [h3, mulVec_smul, smul_comm, Pi.smul_apply, smul_eq_mul, ← h2]

/-- **The electric term of arXiv:1409.3085v2, `electricp`, has a gap `γ` above the constants** if
its energies vanish on the trivial representation `J₀` and are at least `γ > 0` on the others. -/
theorem isGappedKernel_energyKernel (hU : ∀ J g, D J g ∈ unitaryGroup (d J) ℂ)
    (hD : Function.Bijective (groupAlgebraMap D)) {J₀ : ι} [Nonempty (d J₀)]
    (hJ₀ : ∀ g, D J₀ g = 1) {f : ι → ℝ} {γ : ℝ} (hγ : 0 < γ) (hf₀ : f J₀ = 0)
    (hf : ∀ J ≠ J₀, γ ≤ f J) : IsGappedKernel (energyKernel D f) γ where
  pos := hγ
  conj g k := by
    refine sum_congr rfl fun J _ ↦ ?_
    rw [map_mul, trace_mul_comm, ← map_mul]
    simp [← mul_assoc]
  inv g := by
    simp only [energyKernel, star_sum, star_mul', ← Matrix.trace_map_inv _ (hU _ _)]
    simp
  sum_eq_zero := by
    simp only [energyKernel]
    rw [sum_comm]
    refine sum_eq_zero fun J _ ↦ ?_
    rw [← mul_sum]
    by_cases hJ : J = J₀
    · rw [hJ, hf₀, Complex.ofReal_zero, zero_mul, zero_mul]
    · refine mul_eq_zero_of_right _ ?_
      simp only [trace, Matrix.diag]
      rw [sum_comm]
      refine sum_eq_zero fun m _ ↦ ?_
      obtain ⟨i⟩ := ‹Nonempty (d J₀)›
      simpa [hJ₀] using sum_mul_star_of_ne hU hD.2 (Ne.symm hJ) i i m m
  gap ψ hψ := by
    classical
    set φ := (fourierMatrix D)ᴴ *ᵥ ψ with hφ
    have h1 : ∑ x, star (ψ x) * ∑ h, energyKernel D f h * ψ (h⁻¹ * x) =
        ∑ y, (f y.1 : ℂ) * (star (φ y) * φ y) := by
      have h2 : ∑ x, star (ψ x) * ∑ h, energyKernel D f h * ψ (h⁻¹ * x) =
          star ψ ⬝ᵥ (convolutionMatrix (energyKernel D f) *ᵥ ψ) :=
        sum_congr rfl fun x _ ↦ by rw [convolutionMatrix_mulVec, Pi.star_apply]
      rw [h2, convolutionMatrix_energyKernel f hU, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec, ← star_star (star ψ ᵥ* fourierMatrix D), star_vecMul, star_star, ← hφ]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [mulVec_diagonal, Pi.star_apply]
      ring
    have h3 : ∑ x, star (ψ x) * ψ x = ∑ y, star (φ y) * φ y := by
      change star ψ ⬝ᵥ ψ = star φ ⬝ᵥ φ
      rw [hφ, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
        fourierMatrix_mul_conjTranspose hU hD, one_mulVec]
    have h4 : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    simp only [h4, ← Complex.ofReal_sum] at h3
    have h5 : ∑ x, ‖ψ x‖ ^ 2 = ∑ y, ‖φ y‖ ^ 2 := by exact_mod_cast h3
    rw [h1, h5]
    simp only [h4, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
    rw [mul_sum]
    refine sum_le_sum fun y _ ↦ ?_
    obtain ⟨J, m, k⟩ := y
    by_cases hJ : J = J₀
    · subst hJ
      have h6 : φ ⟨J, (m, k)⟩ = 0 := by
        simp only [hφ, mulVec, dotProduct, conjTranspose_apply, fourierMatrix_apply, hJ₀,
          ← mul_sum, hψ, mul_zero]
      simp [h6]
    · exact mul_le_mul_of_nonneg_right (hf J hJ) (by positivity)

end Energies

end GroupElement

end LGT

end
