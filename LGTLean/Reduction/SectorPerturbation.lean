/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConfigurationSpace
import LGTLean.Reduction.LocalPerturbation

/-!
# A distant term changes the ground state of a sector little

Let `H = d + V` on `ℓ²(X)`, with `d` bounded below and `V` bounded and self-adjoint, commute with a
projection `P`, for example the projection on the gauge-invariant states with a given number of
particles. Let `H` have a ground state with a gap **on the range of `P` only**
(`LGT.FluxTail.IsSectorGroundState`). Outside the range there may be states with a lower energy,
such as those of static charges. The theorem of `LGTLean/Reduction/LocalPerturbation.lean` on
distant terms holds for the ground states of the sector and for the operators `A` that commute with
`P` (`LGT.norm_vectorFunctional_insert_sub_le_sector`), with the same constants. Both are cases of
`LGT.FluxTail.IsGappedGroundState.norm_vectorFunctional_sub_le_of_evolution`. On the whole space
`d` need not be bounded below.

*Proof.* For a large number `C` the Hamiltonian `H + C (1 - P)` has the same ground state with the
same gap on the whole space (`LGT.FluxTail.IsSectorGroundState.isGappedGroundState`). It gives the
same evolution of the operators that commute with `P`
(`LGT.FluxTail.IsSector.heisenberg_addPenalty`). The number `C` does not enter the bounds, so it
may depend on the volume.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.
-/

open Filter Finset InnerProductSpace ManyBody MeasureTheory Topology
open scoped ComplexConjugate lp Real

noncomputable section

namespace LGT

open UniformTrotter LocalNet

namespace FluxTail

variable {X : Type*} {d : X → ℝ} {V P : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {ψ : ℓ²(X, ℂ)} {E m : ℝ}

/-- **A projection that commutes with the Hamiltonian** `d + V`. -/
structure IsSector (P : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (d : X → ℝ) : Prop where
  /-- The projection is self-adjoint. -/
  isSelfAdjoint : IsSelfAdjoint P
  /-- It is a projection. -/
  mul_self : P * P = P
  /-- It commutes with the evolution of the diagonal term. -/
  commute_phase : ∀ s, Commute P (phase d s)

/-- `ψ` is **a normalized ground state with the gap `m` on the range of `P`** of `H = d + V`: the
energy of every vector of the domain in the range of `P` that is orthogonal to `ψ` is at least
`E + m`. -/
structure IsSectorGroundState (P : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (d : X → ℝ)
    (V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (ψ : ℓ²(X, ℂ)) (E m : ℝ) : Prop where
  /-- The vector is in the range of `P`. -/
  apply_eq : P ψ = ψ
  /-- The vector is normalized. -/
  norm_eq_one : ‖ψ‖ = 1
  /-- The eigenvalue equation. -/
  eigen : ∀ x, d x * ψ x + V ψ x = E * ψ x
  /-- The gap on the range of `P`. -/
  gap : ∀ w z : ℓ²(X, ℂ), P w = w → inner ℂ ψ w = (0 : ℂ) →
    (∀ x, z x = d x * w x + V w x) → (E + m) * ‖w‖ ^ 2 ≤ (inner ℂ w z).re

/-- The Hamiltonian with the energy `C` added outside the range of `P`. -/
def addPenalty (V P : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (C : ℝ) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  V + (C : ℂ) • (1 - P)

theorem addPenalty_apply (V P : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (C : ℝ) (φ : ℓ²(X, ℂ)) :
    addPenalty V P C φ = V φ + (C : ℂ) • (φ - P φ) := rfl

namespace IsSector

variable (hP : IsSector P d)
include hP

theorem isSelfAdjoint_addPenalty (hV : IsSelfAdjoint V) (C : ℝ) :
    IsSelfAdjoint (addPenalty V P C) :=
  hV.add (IsSelfAdjoint.smul (Complex.conj_ofReal C) ((IsSelfAdjoint.one _).sub hP.isSelfAdjoint))

theorem apply_apply (φ : ℓ²(X, ℂ)) : P (P φ) = P φ := DFunLike.congr_fun hP.mul_self φ

theorem inner_apply_left (φ χ : ℓ²(X, ℂ)) : inner ℂ (P φ) χ = (inner ℂ φ (P χ) : ℂ) := by
  have h1 := ContinuousLinearMap.adjoint_inner_left P χ φ
  rwa [← ContinuousLinearMap.star_eq_adjoint, hP.isSelfAdjoint.star_eq] at h1

/-- The projection has matrix elements between configurations of the same energy only. -/
theorem eq_of_apply_ketL2_ne_zero {x y : X} (h : P (ketL2 y) x ≠ 0) : d x = d y := by
  classical
  have h1 : ∀ s : ℝ, phase d s (ketL2 y) =
      Complex.exp (((-(s * d y) : ℝ) : ℂ) * Complex.I) • ketL2 y := fun s ↦ by
    refine lp.ext (funext fun z ↦ ?_)
    rw [phase_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
    split_ifs with hz
    · rw [hz]
    · rw [mul_zero, mul_zero]
  have h2 : ∀ s : ℝ, Complex.exp (((-(s * d x) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-(s * d y) : ℝ) : ℂ) * Complex.I) := fun s ↦ by
    have h3 := congrArg (fun T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ T (ketL2 y) x) (hP.commute_phase s).eq
    change P (phase d s (ketL2 y)) x = phase d s (P (ketL2 y)) x at h3
    rw [h1, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, phase_apply] at h3
    exact (mul_right_cancel₀ h h3).symm
  -- the derivative at the time zero
  have h3 : ∀ a : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (((-(s * a) : ℝ) : ℂ) * Complex.I))
      (-(a : ℂ) * Complex.I) 0 := fun a ↦ by
    have h4 : HasDerivAt (fun s : ℝ ↦ ((-(s * a) : ℝ) : ℂ) * Complex.I)
        (((-(1 * a) : ℝ) : ℂ) * Complex.I) 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const a).neg.ofReal_comp).mul_const _
    have h5 := h4.cexp
    simpa using h5
  have h4 := (h3 (d x)).unique ((h3 (d y)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ h2 s))
  have h5 := mul_right_cancel₀ Complex.I_ne_zero h4
  exact_mod_cast neg_injective h5

/-- The projection preserves the domain of the diagonal term and commutes with it. -/
theorem isMul_apply {φ χ : ℓ²(X, ℂ)} (h : IsMul d φ χ) : IsMul d (P φ) (P χ) := fun x ↦ by
  have h1 : ∀ φ : ℓ²(X, ℂ), HasSum (fun y ↦ φ y * P (ketL2 y) x) (P φ x) := fun φ ↦ by
    have h2 := ((hasSum_smul_ketL2 φ).mapL P).mapL (innerSL ℂ (ketL2 x))
    simpa only [innerSL_apply_apply, inner_ketL2, map_smul, smul_eq_mul] using h2
  refine (h1 χ).unique (((h1 φ).mul_left (d x : ℂ)).congr_fun fun y ↦ ?_)
  rw [h y]
  by_cases h3 : P (ketL2 y) x = 0
  · rw [h3, mul_zero, mul_zero, mul_zero]
  · rw [hP.eq_of_apply_ketL2_ne_zero h3]
    ring

/-- The projection commutes with the evolution. -/
theorem propagator_apply (hV : IsSelfAdjoint V) (hPV : Commute P V) (t : ℝ) (φ : ℓ²(X, ℂ)) :
    P (propagator d hV t φ) = propagator d hV t (P φ) :=
  map_propagator hV (fun s ψ ↦ DFunLike.congr_fun (hP.commute_phase s).eq ψ)
    (fun ψ ↦ DFunLike.congr_fun hPV.eq ψ) t φ

omit hP in
theorem commute_addPenalty (hPV : Commute P V) (C : ℝ) : Commute P (addPenalty V P C) :=
  hPV.add_right (((Commute.one_right P).sub_right (Commute.refl P)).smul_right _)

/-- **Two Hamiltonians that agree on the range of `P`** give the same evolution there. -/
theorem propagator_eq_of_eqOn {V' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hV : IsSelfAdjoint V)
    (hV' : IsSelfAdjoint V') (hPV : Commute P V) (h : ∀ φ, V' (P φ) = V (P φ)) (t : ℝ)
    (φ : ℓ²(X, ℂ)) : propagator d hV' t (P φ) = propagator d hV t (P φ) := by
  have hcl : IsClosed {φ : ℓ²(X, ℂ) | propagator d hV' t (P φ) = propagator d hV t (P φ)} :=
    isClosed_eq ((propagator d hV' t).continuous.comp P.continuous)
      ((propagator d hV t).continuous.comp P.continuous)
  refine hcl.closure_subset_iff.2 ?_ (IsMul.dense_domain d φ)
  rintro φ ⟨χ, hφ⟩
  have h1 := hP.isMul_apply hφ
  have h2 : ∀ x, (P χ + V (P φ)) x = d x * P φ x + V (P φ) x := fun x ↦ by
    rw [lp.coeFn_add, Pi.add_apply, h1 x]
  have h3 := eq_propagator (d := d) hV' (hasDerivAt_propagator hV h2) (fun s x ↦ by
    rw [propagator_apply_of_domain hV h2, ← hP.propagator_apply hV hPV, h]) t
  rw [propagator_zero] at h3
  exact h3.symm

end IsSector

/-- A constant added to the Hamiltonian changes the evolution by a phase. -/
theorem propagator_add_const (hV : IsSelfAdjoint V) (C : ℝ)
    (hV' : IsSelfAdjoint (V + (C : ℂ) • (1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)))) (t : ℝ) (φ : ℓ²(X, ℂ)) :
    propagator d hV' t φ =
      Complex.exp (((-(t * C) : ℝ) : ℂ) * Complex.I) • propagator d hV t φ := by
  have hcl : IsClosed {φ : ℓ²(X, ℂ) | propagator d hV' t φ =
      Complex.exp (((-(t * C) : ℝ) : ℂ) * Complex.I) • propagator d hV t φ} :=
    isClosed_eq (propagator d hV' t).continuous (by fun_prop)
  refine hcl.closure_subset_iff.2 ?_ (IsMul.dense_domain d φ)
  rintro φ ⟨χ, hφ⟩
  have h2 : ∀ x, (χ + V φ) x = d x * φ x + V φ x := fun x ↦ by
    rw [lp.coeFn_add, Pi.add_apply, hφ x]
  have h3 : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (((-(s * C) : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((-(s * C) : ℝ) : ℂ) * Complex.I) * (-(C : ℂ) * Complex.I)) s := fun s ↦ by
    have h4 : HasDerivAt (fun s : ℝ ↦ ((-(s * C) : ℝ) : ℂ) * Complex.I)
        (((-(1 * C) : ℝ) : ℂ) * Complex.I) s :=
      (((hasDerivAt_id s).mul_const C).neg.ofReal_comp).mul_const _
    simpa using h4.cexp
  have h4 := eq_propagator (d := d) hV' (u := fun s ↦
      Complex.exp (((-(s * C) : ℝ) : ℂ) * Complex.I) • propagator d hV s φ)
    (h := fun s ↦ Complex.exp (((-(s * C) : ℝ) : ℂ) * Complex.I) •
      (propagator d hV s (χ + V φ) + (C : ℂ) • propagator d hV s φ)) (fun s ↦ by
      refine ((h3 s).smul (hasDerivAt_propagator hV h2 s)).congr_deriv ?_
      module) (fun s x ↦ by
      rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
        propagator_apply_of_domain hV h2, map_smul, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul,
        Pi.smul_apply]
      change _ = _ + _ * (V (propagator d hV s φ) x + (C : ℂ) * propagator d hV s φ x)
      simp only [smul_eq_mul]
      ring) t
  simp only [zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero, one_smul,
    propagator_zero] at h4
  exact h4.symm

namespace IsSector

variable (hP : IsSector P d)
include hP

/-- The complementary projection. -/
theorem compl : IsSector (1 - P) d where
  isSelfAdjoint := (IsSelfAdjoint.one _).sub hP.isSelfAdjoint
  mul_self := by
    rw [mul_sub, mul_one, sub_mul, one_mul, hP.mul_self, sub_self, sub_zero]
  commute_phase s := (Commute.one_left _).sub_left (hP.commute_phase s)

/-- **The energy outside the sector does not change the evolution of the operators that commute
with the projection.** -/
theorem heisenberg_addPenalty (hV : IsSelfAdjoint V) (hPV : Commute P V) (C : ℝ) (t : ℝ)
    {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hA : Commute P A) :
    heisenberg d (hP.isSelfAdjoint_addPenalty hV C) t A = heisenberg d hV t A := by
  have hV₁ := hP.isSelfAdjoint_addPenalty hV C
  have hV₂ : IsSelfAdjoint (V + (C : ℂ) • (1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) :=
    hV.add (IsSelfAdjoint.smul (Complex.conj_ofReal C) (IsSelfAdjoint.one _))
  -- the evolution on the two ranges
  have h1 : ∀ s φ, propagator d hV₁ s (P φ) = propagator d hV s (P φ) :=
    hP.propagator_eq_of_eqOn hV hV₁ hPV fun φ ↦ by
      rw [addPenalty_apply, hP.apply_apply, sub_self, smul_zero, add_zero]
  have h2 : ∀ s φ, propagator d hV₁ s ((1 - P) φ) =
      Complex.exp (((-(s * C) : ℝ) : ℂ) * Complex.I) • propagator d hV s ((1 - P) φ) := fun s φ ↦ by
    rw [← propagator_add_const hV C hV₂]
    refine hP.compl.propagator_eq_of_eqOn hV₂ hV₁ ((Commute.one_left _).sub_left
      (hPV.add_right ((Commute.one_right P).smul_right _))) (fun φ ↦ ?_) s φ
    have h3 : P ((1 - P) φ) = 0 := by
      change P (φ - P φ) = 0
      rw [map_sub, hP.apply_apply, sub_self]
    rw [addPenalty_apply, h3, sub_zero]
    rfl
  have h3 : ∀ φ, A (P φ) = P (A φ) := fun φ ↦ (DFunLike.congr_fun hA.eq φ).symm
  have h4 : ∀ φ, A ((1 - P) φ) = (1 - P) (A φ) := fun φ ↦ by
    change A (φ - P φ) = A φ - P (A φ)
    rw [map_sub, h3]
  have hc : Commute (1 - P) V := (Commute.one_left _).sub_left hPV
  refine ContinuousLinearMap.ext fun φ ↦ ?_
  have h5 : φ = P φ + (1 - P) φ := (add_sub_cancel (P φ) φ).symm
  rw [h5, map_add, map_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [heisenberg_apply_apply, heisenberg_apply_apply, h1, ← hP.propagator_apply hV hPV, h3, h1]
  · rw [heisenberg_apply_apply, heisenberg_apply_apply, h2, map_smul, map_smul,
      ← hP.compl.propagator_apply hV hc, h4, h2, smul_smul, ← Complex.exp_add]
    have h6 : ((-(t * C) : ℝ) : ℂ) * Complex.I + ((-(-t * C) : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast
      ring
    rw [h6, Complex.exp_zero, one_smul]

end IsSector

/-- **The ground state of a sector is the ground state of the whole space** with the same gap, if
the energy outside the sector is raised by a large number. -/
theorem IsSectorGroundState.isGappedGroundState (h : IsSectorGroundState P d V ψ E m)
    (hP : IsSector P d) (hPV : Commute P V) {c C : ℝ} (hc : ∀ x, c ≤ d x)
    (hC : E + m - c + ‖V‖ ≤ C) : IsGappedGroundState d (addPenalty V P C) ψ E m where
  norm_eq_one := h.norm_eq_one
  eigen x := by
    rw [addPenalty_apply, h.apply_eq, sub_self, smul_zero, add_zero]
    exact h.eigen x
  gap y hy hy0 := by
    have hmem : Memℓp (fun x ↦ (d x : ℂ) * y x) 2 :=
      memℓp_two_iff.2 (summable_of_hasFiniteSupport (hy.subset fun x hx hx' ↦ hx (by simp [hx'])))
    set dy : ℓ²(X, ℂ) := ⟨_, hmem⟩ with hdy
    have h1 : IsMul d y dy := fun x ↦ rfl
    set u := P y with hu
    set v := (1 - P) y with hv
    have huv : y = u + v := (add_sub_cancel (P y) y).symm
    have hvs : v = y - P y := rfl
    have hPu : P u = u := hP.apply_apply y
    have hPv : P v = 0 := by
      change P (y - P y) = 0
      rw [map_sub, hP.apply_apply, sub_self]
    have horth : ∀ a b, P a = a → P b = 0 → inner ℂ a b = (0 : ℂ) := fun a b ha hb ↦ by
      rw [← ha, hP.inner_apply_left, hb, inner_zero_right]
    -- the energies of the two parts
    have h2 : (E + m) * ‖u‖ ^ 2 ≤ (inner ℂ u (P dy + V u)).re := by
      refine h.gap u _ hPu ?_ fun x ↦ ?_
      · have h3 := hP.inner_apply_left ψ y
        rw [h.apply_eq, hy0] at h3
        exact h3.symm
      · rw [lp.coeFn_add, Pi.add_apply, hP.isMul_apply h1 x]
    have h3 : (E + m) * ‖v‖ ^ 2 ≤ (inner ℂ v ((1 - P) dy + V v + (C : ℂ) • v)).re := by
      have h4 : IsMul d v ((1 - P) dy) := hP.compl.isMul_apply h1
      have h5 : c * ‖v‖ ^ 2 ≤ (inner ℂ v ((1 - P) dy)).re := by
        have h6 : IsMul (fun x ↦ d x - c) v ((1 - P) dy - (c : ℂ) • v) := fun x ↦ by
          rw [lp.coeFn_sub, Pi.sub_apply, h4 x, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
          push_cast
          ring
        have h7 := inner_of_isMul h6
        rw [inner_sub_right, inner_smul_right] at h7
        have h8 := congrArg Complex.re h7
        rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re,
          show (inner ℂ v v : ℂ).re = ‖v‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) v] at h8
        have h9 : 0 ≤ ∑' x, (d x - c) * ‖v x‖ ^ 2 :=
          tsum_nonneg fun x ↦ mul_nonneg (sub_nonneg.2 (hc x)) (sq_nonneg _)
        linarith
      have h6 : -(‖V‖ * ‖v‖ ^ 2) ≤ (inner ℂ v (V v)).re := by
        refine neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans
          ((norm_inner_le_norm _ _).trans ?_))
        calc ‖v‖ * ‖V v‖ ≤ ‖v‖ * (‖V‖ * ‖v‖) := by gcongr; exact V.le_opNorm v
          _ = _ := by ring
      have h7 : (inner ℂ v ((C : ℂ) • v)).re = C * ‖v‖ ^ 2 := by
        rw [inner_smul_right, Complex.re_ofReal_mul,
          show (inner ℂ v v : ℂ).re = ‖v‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) v]
      rw [inner_add_right, inner_add_right, Complex.add_re, Complex.add_re, h7]
      nlinarith [sq_nonneg ‖v‖]
    have h4 : ‖y‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      have h5 := norm_add_sq (𝕜 := ℂ) u v
      rw [horth u v hPu hPv, map_zero, mul_zero, add_zero, ← huv] at h5
      exact h5
    have h5 : ∑' x, d x * ‖y x‖ ^ 2 + (inner ℂ y (addPenalty V P C y)).re =
        (inner ℂ y (dy + addPenalty V P C y)).re := by
      rw [inner_add_right, Complex.add_re, inner_of_isMul h1, Complex.ofReal_re]
    have h6 : dy + addPenalty V P C y =
        (P dy + V u) + ((1 - P) dy + V v + (C : ℂ) • v) := by
      rw [addPenalty_apply, ← hvs]
      have h7 : V y = V u + V v := by rw [← map_add, ← huv]
      have h8 : (1 - P) dy = dy - P dy := rfl
      rw [h7, h8]
      abel
    have hPV' : ∀ φ, P (V φ) = V (P φ) := fun φ ↦ DFunLike.congr_fun hPV.eq φ
    have h7 : P (P dy + V u) = P dy + V u := by
      rw [map_add, hP.apply_apply, hPV', hPu]
    have h8 : P ((1 - P) dy + V v + (C : ℂ) • v) = 0 := by
      have h9 : P ((1 - P) dy) = 0 := by
        change P (dy - P dy) = 0
        rw [map_sub, hP.apply_apply, sub_self]
      rw [map_add, map_add, map_smul, hPV', hPv, h9, map_zero, smul_zero, add_zero, add_zero]
    have h9 : ∀ a b, P a = a → P b = 0 → inner ℂ y (a + b) = (inner ℂ u a + inner ℂ v b : ℂ) :=
      fun a b ha hb ↦ by
        have h10 : inner ℂ v a = (0 : ℂ) := by rw [← inner_conj_symm, horth _ _ ha hPv, map_zero]
        conv_lhs => rw [huv]
        rw [inner_add_left, inner_add_right, inner_add_right, horth _ _ hPu hb, h10, add_zero,
          zero_add]
    change _ ≤ ∑' x, d x * ‖y x‖ ^ 2 + (inner ℂ y (addPenalty V P C y)).re
    rw [h5, h6, h9 _ _ h7 h8, Complex.add_re, h4]
    linarith

/-- **Two ground states of a sector whose Hamiltonians give nearly the same evolution of `A`**, an
operator that commutes with the projection on the sector. -/
theorem IsSectorGroundState.norm_vectorFunctional_sub_le_of_evolution [Countable X]
    {V' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {ψ' : ℓ²(X, ℂ)} {E' : ℝ}
    (h : IsSectorGroundState P d V ψ E m) (h' : IsSectorGroundState P d V' ψ' E' m)
    (hP : IsSector P d) (hPV : Commute P V) (hPV' : Commute P V') {c : ℝ} (hc : ∀ x, c ≤ d x)
    (hV : IsSelfAdjoint V) (hV' : IsSelfAdjoint V') (hm : 0 < m) (hVm : 4 * ‖V' - V‖ ≤ m)
    {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hA : Commute P A) {a : ℝ} (ha : 0 ≤ a) {r : ℕ}
    (hev : ∀ t, ‖heisenberg d hV t A - heisenberg d hV' t A‖ ≤
      ‖A‖ * ((a * |t|) ^ (r + 1) / (r + 1).factorial)) :
    ‖vectorFunctional ψ' A - vectorFunctional ψ A‖ ≤
      8 * ‖A‖ * Real.exp (-(r * (m ^ 2 / (m ^ 2 + 2 * (Real.exp 1 * a) ^ 2)))) := by
  set C := max (E + m - c + ‖V‖) (E' + m - c + ‖V'‖) with hC
  refine (h.isGappedGroundState hP hPV hc (le_max_left _ _)
    (C := C)).norm_vectorFunctional_sub_le_of_evolution
      (h'.isGappedGroundState hP hPV' hc (le_max_right _ _)) (hP.isSelfAdjoint_addPenalty hV C)
        (hP.isSelfAdjoint_addPenalty hV' C) hm ?_ ha fun t ↦ ?_
  · rwa [show addPenalty V' P C - addPenalty V P C = V' - V from add_sub_add_right_eq_sub _ _ _]
  · rw [hP.heisenberg_addPenalty hV hPV C t hA, hP.heisenberg_addPenalty hV' hPV' C t hA]
    exact hev t

end FluxTail

section Net

open FluxTail

variable {X V K : Type*} {𝔄 : LocalNet ℂ V (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))} {S : K → Finset V}
  {Φ : 𝔄.Interaction S} {d : X → ℝ} {n q : ℕ} {J m : ℝ} [DecidableEq K] [IsLocallyFinite S]
  {A P : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Y : Finset V}

omit [DecidableEq K] [IsLocallyFinite S] in
/-- The sum of terms that commute with `P` commutes with `P`. -/
theorem commute_hamiltonianOn (hPΦ : ∀ k, Commute P (Φ.term k)) (F : Finset K) :
    Commute P (Φ.hamiltonianOn F) :=
  Commute.sum_right _ _ _ fun k _ ↦ hPΦ k

/-- **A distant term changes the ground state of a sector little.** The hypotheses are those of
`LGT.norm_vectorFunctional_insert_sub_le`, but the ground states and their gaps are those on the
range of a projection `P` that commutes with the terms, with the diagonal term `d`, which is bounded
below, and with the observable `A`. The bound is the same; the lower bound of `d` does not enter. -/
theorem norm_vectorFunctional_insert_sub_le_sector [Countable X] {F : Finset K} {j : K}
    (hj : j ∉ F) {ψ ψ' : ℓ²(X, ℂ)} {E E' : ℝ} (hP : IsSector P d) (hPΦ : ∀ k, Commute P (Φ.term k))
    {c : ℝ} (hc : ∀ x, c ≤ d x) (h : IsSectorGroundState P d (Φ.hamiltonianOn F) ψ E m)
    (h' : IsSectorGroundState P d (Φ.hamiltonianOn (insert j F)) ψ' E' m) (hm : 0 < m)
    (hΦ : Φ.IsUniform n q J) (hJm : 4 * J ≤ m) (hn : 0 < n) (hq : 0 < q) (hd : IsOnSite 𝔄 d)
    (hA : A ∈ 𝔄.region Y) (hPA : Commute P A) {r : ℕ} (hr : j ∉ ball S Y r) :
    ‖vectorFunctional ψ' A - vectorFunctional ψ A‖ ≤
      8 * ‖A‖ * Real.exp (-(r * (m ^ 2 / (m ^ 2 + 2 * (2 * Real.exp 1 * q * (n * J)) ^ 2)))) := by
  have hJ := hΦ.bound_nonneg
  refine (h.norm_vectorFunctional_sub_le_of_evolution h' hP (commute_hamiltonianOn hPΦ F)
    (commute_hamiltonianOn hPΦ _) hc
    (LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hΦ.isSelfAdjoint_term F)
    (LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hΦ.isSelfAdjoint_term (insert j F)) hm (by
      have h1 : Φ.hamiltonianOn (insert j F) - Φ.hamiltonianOn F = Φ.term j := by
        rw [LocalNet.Interaction.hamiltonianOn, LocalNet.Interaction.hamiltonianOn, sum_insert hj,
          add_sub_cancel_right]
      rw [h1]
      linarith [hΦ.norm_term_le j]) hPA (a := 2 * (q * n * J)) (by positivity)
    fun t ↦ norm_localDynamics_sub_insert_le hΦ hn hq hd hA hj hr t).trans_eq ?_
  rw [show Real.exp 1 * (2 * (q * n * J)) = 2 * Real.exp 1 * q * (n * J) by ring]

/-- **Distant terms change the ground state of a sector little**, for finitely many terms added one
by one, if all the intermediate Hamiltonians have the gap `m` on the sector. -/
theorem norm_vectorFunctional_sub_le_of_subset_sector [Countable X] {ψ : Finset K → ℓ²(X, ℂ)}
    (hP : IsSector P d) (hPΦ : ∀ k, Commute P (Φ.term k)) {c : ℝ} (hc : ∀ x, c ≤ d x)
    (hψ : ∀ F, ∃ E, IsSectorGroundState P d (Φ.hamiltonianOn F) (ψ F) E m) (hm : 0 < m)
    (hΦ : Φ.IsUniform n q J) (hJm : 4 * J ≤ m) (hn : 0 < n) (hq : 0 < q) (hd : IsOnSite 𝔄 d)
    (hA : A ∈ 𝔄.region Y) (hPA : Commute P A) {r : K → ℕ} (hr : ∀ j, j ∉ ball S Y (r j))
    {F G : Finset K} (hFG : F ⊆ G) :
    ‖vectorFunctional (ψ G) A - vectorFunctional (ψ F) A‖ ≤ 8 * ‖A‖ * ∑ j ∈ G \ F,
      Real.exp (-(r j * (m ^ 2 / (m ^ 2 + 2 * (2 * Real.exp 1 * q * (n * J)) ^ 2)))) := by
  have key : ∀ D : Finset K, Disjoint F D →
      ‖vectorFunctional (ψ (F ∪ D)) A - vectorFunctional (ψ F) A‖ ≤ 8 * ‖A‖ * ∑ j ∈ D,
        Real.exp (-(r j * (m ^ 2 / (m ^ 2 + 2 * (2 * Real.exp 1 * q * (n * J)) ^ 2)))) := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | insert j D hj ih =>
      intro hFD
      rw [disjoint_insert_right] at hFD
      obtain ⟨E, h1⟩ := hψ (F ∪ D)
      obtain ⟨E', h2⟩ := hψ (F ∪ insert j D)
      rw [union_insert] at h2 ⊢
      have h3 := norm_vectorFunctional_insert_sub_le_sector (by simp [hFD.1, hj]) hP hPΦ hc h1 h2
        hm hΦ hJm hn hq hd hA hPA (hr j)
      rw [sum_insert hj, mul_add]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (vectorFunctional (ψ (F ∪ D)) A) _).trans
        (add_le_add h3 (ih hFD.2))
  have h1 := key (G \ F) disjoint_sdiff
  rwa [union_sdiff_of_subset hFG] at h1

end Net

end LGT

end
