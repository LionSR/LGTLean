/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FreeFermion
import LGTLean.Realization.StaggeredDirac
import QICLean.Analysis.FunctionalCalculus.TraceCFC

/-!
# The vacuum of free staggered fermions in a background gauge field

Let `H = m β + D` be the one-particle Hamiltonian of staggered fermions with the mass `m > 0`, where
`β² = 1` and `β D = -D β` (`LGT.StaggeredDirac.hamiltonian`: any finite bipartite lattice, any
colours, any background and any hopping amplitudes), and let `y_j` be the eigenvalues of `D` with
their multiplicity. The ground state of the free fermions `ψ†Hψ` is unique
(`LGT.StaggeredDirac.isUnit_hamiltonian` with
`LGT.FermionFock.finrank_groundSpace_eq_one_iff`), and

* its energy is `(m Tr β - Σ_j √(m² + y_j²)) / 2` (`LGT.StaggeredDirac.freeEnergy_eq`);
* its chiral condensate is `⟨ψ†βψ⟩ = (Tr β - Σ_j m / √(m² + y_j²)) / 2`
  (`LGT.StaggeredDirac.expect_massSign`), which is negative if `Tr β ≤ 0`, in particular if the two
  sublattices have the same number of sites.

Both are traces of functions of `D`, because `H² = m² + D²`; no derivative with respect to the mass
is needed. The statements are not taken from a source. The background is fixed; they are not
statements on the ground state of the lattice gauge theory with a dynamical field.
-/

open Matrix ManyBody
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace StaggeredDirac

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β D : Matrix ι ι ℂ} {m : ℝ}
  (hβ : IsSelfAdjoint β) (hβ1 : β * β = 1) (hD : IsSelfAdjoint D) (h : β * D = -(D * β))
include hβ hβ1 hD h

/-- Functions of `H²` are functions of `D`. -/
private theorem cfc_sq (g : ℝ → ℝ) :
    cfc (fun x ↦ g (x ^ 2)) ((m : ℂ) • β + D) = cfc (fun y ↦ g (m ^ 2 + y ^ 2)) D := by
  have hf : ∀ (A : Matrix ι ι ℂ) (f : ℝ → ℝ), ContinuousOn g (f '' spectrum ℝ A) := fun A f ↦
    ((Matrix.finite_real_spectrum (A := A)).image f).continuousOn g
  have hH : IsSelfAdjoint ((m : ℂ) • β + D) :=
    (IsSelfAdjoint.smul (Complex.conj_ofReal m) hβ).add hD
  rw [cfc_comp' g (fun x ↦ x ^ 2) _ (hf _ _), cfc_comp' g (fun y ↦ m ^ 2 + y ^ 2) _ (hf _ _),
    cfc_pow_id _ 2 hH, cfc_const_add _ _ D (by fun_prop) hD, cfc_pow_id D 2 hD, sq, sq D,
    FoldyWouthuysen.mul_self_eq hβ1 h, Algebra.algebraMap_eq_smul_one, ← Complex.ofReal_pow,
    Complex.coe_smul]

/-- The trace of `β` times an odd function of `D` is zero. -/
private theorem trace_mul_odd {f : ℝ → ℝ} (hc : Continuous f) (hf : ∀ y, f (-y) = -f y) :
    (β * cfc f D).trace = 0 := by
  have h1 := FoldyWouthuysen.mul_cfc hβ hβ1 hD h hc
  simp only [hf] at h1
  have h2 := congrArg Matrix.trace h1
  rw [cfc_neg, neg_mul, trace_neg, Matrix.trace_mul_comm (cfc f D)] at h2
  exact self_eq_neg.mp h2

/-- The sum of the negative eigenvalues of `m β + D`. -/
theorem freeEnergy_eq_of_odd (hH : ((m : ℂ) • β + D).IsHermitian) :
    (FermionFock.freeEnergy hH : ℂ) =
      (m * β.trace - ∑ j, (√(m ^ 2 + IsHermitian.eigenvalues hD j ^ 2) : ℂ)) / 2 := by
  have h1 : D.trace = 0 := by
    have h2 := trace_mul_odd (β := β) hβ hβ1 hD h (f := fun y ↦ y) continuous_id fun _ ↦ rfl
    have h3 := congrArg Matrix.trace (congrArg (β * ·) h)
    simp only [← Matrix.mul_assoc, hβ1, Matrix.one_mul, Matrix.mul_neg, trace_neg] at h3
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hβ1, Matrix.mul_one] at h3
    exact self_eq_neg.mp h3
  have h2 := congrArg Matrix.trace (cfc_sq (m := m) hβ hβ1 hD h Real.sqrt)
  rw [hH.cfc_eq, hH.trace_cfc_eq_sum, IsHermitian.cfc_eq hD, IsHermitian.trace_cfc_eq_sum hD] at h2
  have h3 := hH.trace_eq_sum_eigenvalues
  rw [trace_add, trace_smul, h1, add_zero, smul_eq_mul] at h3
  rw [h3]
  refine Eq.trans ?_ (congrArg (fun z ↦ (_ - z) / 2) h2)
  rw [← Finset.sum_sub_distrib, Finset.sum_div, FermionFock.freeEnergy, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h4 : ∀ x : ℝ, min x 0 = (x - |x|) / 2 := fun x ↦ by
    rcases le_total x 0 with hx | hx
    · rw [min_eq_left hx, abs_of_nonpos hx]; ring
    · rw [min_eq_right hx, abs_of_nonneg hx]; ring
  rw [Real.sqrt_sq_eq_abs, h4]
  push_cast
  rfl

/-- The trace of `β` on the negative spectral subspace of `m β + D`. -/
theorem trace_mul_projection (hm : 0 < m) :
    (β * cfc (fun x : ℝ ↦ if x < 0 then (1 : ℝ) else 0) ((m : ℂ) • β + D)).trace =
      (β.trace - ∑ j, (m / √(m ^ 2 + IsHermitian.eigenvalues hD j ^ 2) : ℂ)) / 2 := by
  have hf : Continuous fun y : ℝ ↦ (√(m ^ 2 + y ^ 2))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun y ↦ by positivity
  have hsp : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ ((m : ℂ) • β + D)) := fun f ↦
    Matrix.finite_real_spectrum.continuousOn f
  have h1 : cfc (fun x : ℝ ↦ if x < 0 then (1 : ℝ) else 0) ((m : ℂ) • β + D) =
      (1 / 2 : ℝ) • (1 - ((m : ℂ) • β + D) * cfc (fun y ↦ (√(m ^ 2 + y ^ 2))⁻¹) D) := by
    rw [← cfc_sq hβ hβ1 hD h fun t ↦ (√t)⁻¹, ← cfc_const_one ℝ ((m : ℂ) • β + D)]
    conv_rhs => enter [2, 2, 1]; rw [← cfc_id' ℝ ((m : ℂ) • β + D)]
    rw [← cfc_mul _ _ _ (hsp _) (hsp _), ← cfc_sub _ _ _ (hsp _) (hsp _),
      ← cfc_smul _ _ _ (hsp _)]
    refine cfc_congr fun x hx ↦ ?_
    have hx0 : x ≠ 0 := fun h0 ↦ by
      have := FoldyWouthuysen.le_abs_of_mem_spectrum hβ hβ1 hD h hx
      rw [h0, abs_zero] at this
      exact absurd hm this.not_gt
    simp only [Real.sqrt_sq_eq_abs, smul_eq_mul]
    rcases hx0.lt_or_gt with h2 | h2
    · rw [ite_eq_left h2, abs_of_neg h2, inv_neg, mul_neg, mul_inv_cancel₀ hx0]
      norm_num
    · rw [ite_eq_right h2.not_gt, abs_of_pos h2, mul_inv_cancel₀ hx0]
      norm_num
  have h2 : (β * (D * cfc (fun y ↦ (√(m ^ 2 + y ^ 2))⁻¹) D)).trace = 0 := by
    conv_lhs => enter [1, 2, 1]; rw [← cfc_id' ℝ D]
    rw [← cfc_mul _ _ D (by fun_prop) hf.continuousOn]
    exact trace_mul_odd hβ hβ1 hD h (continuous_id.mul hf) fun y ↦ by simp
  rw [h1, Matrix.mul_smul, trace_smul, Matrix.mul_sub, Matrix.mul_one, trace_sub, Matrix.add_mul,
    Matrix.mul_add, trace_add, h2, add_zero, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
    hβ1, Matrix.one_mul, trace_smul, IsHermitian.cfc_eq hD, IsHermitian.trace_cfc_eq_sum hD,
    smul_eq_mul, Finset.mul_sum, Complex.real_smul]
  simp only [Complex.coe_algebraMap, div_eq_mul_inv]
  push_cast
  ring

end Abstract

variable {V E n : Type*} [DecidableEq V] [Fintype E] [Fintype V] [Fintype n] [DecidableEq n]
  (Λ : Lattice V E) (U : E → Matrix n n ℂ) {σ : V → ℤˣ} {m : ℝ}
  (hσ : ∀ e, σ (Λ.dst e) = -σ (Λ.src e))
include hσ

/-- **The vacuum energy of free staggered fermions**, on every finite bipartite lattice and in every
background, for every real `m`: `(m Tr β - Σ_j √(m² + y_j²)) / 2` with the eigenvalues `y_j` of the
kinetic term. -/
theorem freeEnergy_eq :
    (FermionFock.freeEnergy (isSelfAdjoint_hamiltonian Λ U σ m) : ℂ) =
      (m * (massSign n σ).trace - ∑ j, (√(m ^ 2 +
        IsHermitian.eigenvalues (isSelfAdjoint_kinetic Λ U) j ^ 2) : ℂ)) / 2 :=
  freeEnergy_eq_of_odd (isSelfAdjoint_massSign σ) (massSign_mul_self σ) (isSelfAdjoint_kinetic Λ U)
    (massSign_mul_kinetic Λ U hσ) _

variable (hm : 0 < m)
include hm

theorem isUnit_hamiltonian : IsUnit (hamiltonian Λ U σ m) := by
  have hh : (hamiltonian Λ U σ m).IsHermitian := isSelfAdjoint_hamiltonian Λ U σ m
  rw [Matrix.isUnit_iff_isUnit_det, hh.det_eq_prod_eigenvalues, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  intro i _ h0
  have h1 := le_abs_eigenvalues Λ U hσ (m := m) i
  rw [RCLike.ofReal_eq_zero.mp h0, abs_zero] at h1
  exact absurd hm h1.not_gt

/-- **The chiral condensate of free staggered fermions**, on every finite bipartite lattice and in
every background: `⟨ψ†βψ⟩ = (Tr β - Σ_j m / √(m² + y_j²)) / 2` in the ground state. -/
theorem expect_massSign {v : FermionFock.Fock (n × V)} (hv : v ≠ 0)
    (h : FermionFock.oneBody (hamiltonian Λ U σ m) v =
      (FermionFock.freeEnergy (isSelfAdjoint_hamiltonian Λ U σ m) : ℂ) • v) :
    FermionFock.expect v (FermionFock.oneBody (massSign n σ)) =
      ((massSign n σ).trace - ∑ j, (m / √(m ^ 2 +
        IsHermitian.eigenvalues (isSelfAdjoint_kinetic Λ U) j ^ 2) : ℂ)) / 2 :=
  (FermionFock.expect_oneBody_of_ground _ (isUnit_hamiltonian Λ U hσ hm) hv h _).trans
    (trace_mul_projection (isSelfAdjoint_massSign σ) (massSign_mul_self σ)
      (isSelfAdjoint_kinetic Λ U) (massSign_mul_kinetic Λ U hσ) hm)

end StaggeredDirac

end LGT

end
