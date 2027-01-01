/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.AbelianFlux
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# The magnetic basis of a `U(1)` flux theory

Let `Λ` be a free abelian group of finite rank `g` with a basis `b`, for instance the
divergence-free integer fluxes on the links of a finite lattice, or the integer plaquette variables
modulo the relations between the plaquettes. In the flux basis the states are functions of `Λ`, and
the operator of a plaquette shifts by an element of `Λ`. In the magnetic basis the states are
functions on the dual torus: a point `x` of `(ℝ / ℤ)^g` is the character
`u ↦ χ_x(u) = b.constr ℤ x u` of `Λ` with values in `ℝ / ℤ`, and `2π χ_x(u)` is the angle of `u`.

* The flux states form a Hilbert basis of `L²((ℝ / ℤ)^g)` (`LGT.MagneticBasis.fluxBasis`), so
  `ℓ²(Λ)` is unitarily equivalent to it; on finitely supported functions the equivalence is
  `LGT.MagneticBasis.wave`, with values in the trigonometric polynomials.
* Raising the flux by `u` becomes the multiplication by `e^{2πi χ_x(u)}`
  (`LGT.MagneticBasis.wave_raise`).
* Multiplication by an additive function `φ` of the flux, such as the electric field of one link,
  becomes the derivative `(2πi)⁻¹ ∂_a` in the direction `a_i = φ(b_i)`
  (`LGT.MagneticBasis.hasDerivAt_wave`).
* If elements `w_p` span `Λ`, the points of the torus are the families of angles `θ_p` that satisfy
  every relation `Σ_p n_p w_p = 0` of the `w_p`, `Σ_p n_p θ_p = 0`
  (`LGT.MagneticBasis.existsUnique_angles_iff`).

These statements are not taken from a source; the torus of arXiv:2006.10038 is the case
`LGTLean.Examples.CompactQEDMagneticBasis`.
-/

open MeasureTheory Module UnitAddTorus
open scoped ENNReal

noncomputable section

namespace LGT

namespace MagneticBasis

/-- The measure on `ℝ / ℤ` has the total mass one, as in the file on Fourier series in several
variables of Mathlib, where this instance is local. -/
local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

open AbelianFlux

variable {Λ ι : Type*} [AddCommGroup Λ] [Fintype ι] (b : Basis ι ℤ Λ)

/-- The character `x ↦ e^{2πi χ_x(u)}` of the flux `u`, a function on the dual torus. -/
def char (u : Λ) : C(UnitAddTorus ι, ℂ) :=
  mFourier (b.equivFun u)

theorem char_apply (u : Λ) (x : UnitAddTorus ι) :
    char b u x = AddCircle.fourier 1 (b.constr ℤ x u) := by
  have h : ∀ s : Finset ι, ∏ i ∈ s, AddCircle.fourier (b.equivFun u i) (x i) =
      (AddCircle.fourier 1 (∑ i ∈ s, b.equivFun u i • x i) : ℂ) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
      simp only [AddCircle.fourier_apply, one_smul, AddCircle.toCircle_add, Circle.coe_mul]
  rw [b.constr_apply_fintype ℤ]
  exact h Finset.univ

theorem char_add (u v : Λ) : char b (u + v) = char b u * char b v := by
  ext x
  rw [char, map_add]
  exact mFourier_add

theorem char_neg (u : Λ) : char b (-u) = star (char b u) := by
  ext x
  rw [char, map_neg]
  exact mFourier_neg

/-- **The flux states in the magnetic basis**: a Hilbert basis of the square-integrable functions on
the dual torus. Its map `repr` is the unitary map onto `ℓ²(Λ)`. -/
def fluxBasis : HilbertBasis Λ ℂ (Lp ℂ 2 (volume : Measure (UnitAddTorus ι))) :=
  have h : Set.range (fun u : Λ ↦ mFourierLp (d := ι) 2 (b.equivFun u)) =
      Set.range (mFourierLp (d := ι) 2) := b.equivFun.surjective.range_comp (mFourierLp 2)
  HilbertBasis.mk (v := fun u : Λ ↦ mFourierLp (d := ι) 2 (b.equivFun u))
    (orthonormal_mFourier.comp b.equivFun b.equivFun.injective)
    (h ▸ (span_mFourierLp_closure_eq_top (by simp)).ge)

theorem fluxBasis_apply (u : Λ) : fluxBasis b u = ContinuousMap.toLp 2 volume ℂ (char b u) := by
  unfold fluxBasis
  dsimp only
  rw [HilbertBasis.coe_mk]
  rfl

/-- **The change to the magnetic basis** on finitely supported functions of the flux. -/
def wave : (Λ →₀ ℂ) →ₗ[ℂ] C(UnitAddTorus ι, ℂ) :=
  Finsupp.linearCombination ℂ (char b)

@[simp]
theorem wave_single (u : Λ) (c : ℂ) : wave b (Finsupp.single u c) = c • char b u :=
  Finsupp.linearCombination_single ..

/-- The change to the magnetic basis is the restriction of the unitary map `ℓ²(Λ) → L²`. -/
theorem fluxBasis_repr_wave (f : Λ →₀ ℂ) (u : Λ) :
    (fluxBasis b).repr (ContinuousMap.toLp 2 volume ℂ (wave b f)) u = f u := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single v c =>
    rw [wave_single, map_smul, ← fluxBasis_apply, map_smul, HilbertBasis.repr_self]
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- **Raising the flux by `u` is the multiplication by the character of `u`.** -/
theorem wave_raise (u : Λ) (f : Λ →₀ ℂ) : wave b (raise u f) = char b u * wave b f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, mul_add]
  | single v c => rw [raise_single, wave_single, wave_single, char_add, mul_comm, mul_smul_comm]

/-- Lowering the flux by `u` is the multiplication by the conjugate. -/
theorem wave_lower (u : Λ) (f : Λ →₀ ℂ) : wave b (lower u f) = star (char b u) * wave b f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, mul_add]
  | single v c =>
    rw [lower_single, wave_single, wave_single, sub_eq_add_neg, char_add, char_neg, mul_comm,
      mul_smul_comm]

/-- `(U_u + U_u†) / 2` is the multiplication by the cosine of the angle of `u`. -/
theorem wave_cos (u : Λ) (f : Λ →₀ ℂ) (x : UnitAddTorus ι) :
    wave b ((1 / 2 : ℂ) • (raise u f + lower u f)) x =
      ((AddCircle.fourier 1 (b.constr ℤ x u)).re : ℂ) * wave b f x := by
  rw [map_smul, map_add, wave_raise, wave_lower, Complex.re_eq_add_conj, ← char_apply]
  simp only [smul_apply, add_apply, mul_apply,
    ContinuousMap.star_apply, smul_eq_mul, Complex.star_def]
  ring

/-- **An additive function `φ` of the flux is a derivative in the magnetic basis**: at every point
`(2πi)⁻¹ ∂_a` with `a_i = φ(b_i)`. -/
theorem hasDerivAt_wave (φ : Λ →+ ℝ) (f : Λ →₀ ℂ) (x : UnitAddTorus ι) :
    HasDerivAt (fun s : ℝ ↦ wave b f (x + fun i ↦ ((s * φ (b i) : ℝ) : UnitAddCircle)))
      (2 * Real.pi * Complex.I * wave b (diagEnd (fun u ↦ (φ u : ℂ)) f) x) 0 := by
  have h1 : ∀ (s : ℝ) (u : Λ), b.constr ℤ (x + fun i ↦ ((s * φ (b i) : ℝ) : UnitAddCircle)) u =
      b.constr ℤ x u + ((s * φ u : ℝ) : UnitAddCircle) := fun s u ↦ by
    let ψ : Λ →+ UnitAddCircle := (QuotientAddGroup.mk' _).comp ((AddMonoidHom.mulLeft s).comp φ)
    have h2 : b.constr ℤ (fun i ↦ ((s * φ (b i) : ℝ) : UnitAddCircle)) = ψ.toIntLinearMap :=
      b.ext fun i ↦ by rw [b.constr_basis]; rfl
    rw [map_add, LinearMap.add_apply, h2]
    rfl
  induction f using Finsupp.induction_linear with
  | zero => simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  | add f g hf hg => 
    simp only [map_add, add_apply, mul_add]
    exact hf.add hg
  | single u c =>
    have h4 : HasDerivAt (fun s : ℝ ↦ s * φ u) (φ u) 0 := hasDerivAt_mul_const (φ u)
    have h3 : HasDerivAt (fun y : ℝ ↦ (AddCircle.fourier 1 (y : UnitAddCircle) : ℂ))
        (2 * Real.pi * Complex.I) (0 * φ u) := by
      simpa using AddCircle.hasDerivAt_fourier (1 : ℝ) 1 (0 * φ u)
    have h2 := (HasDerivAt.scomp (h := fun s : ℝ ↦ s * φ u) (0 : ℝ) h3 h4).const_mul
      (c * (AddCircle.fourier 1 (b.constr ℤ x u) : ℂ))
    convert h2 using 1
    · funext s
      simp only [wave_single, smul_apply, char_apply, h1, Function.comp_apply,
        AddCircle.fourier_apply, one_smul, AddCircle.toCircle_add, Circle.coe_mul, smul_eq_mul]
      ring
    · rw [diagEnd_single, wave_single, smul_apply, char_apply]
      simp
      ring

omit [Fintype ι] in
/-- **The dual torus as angles with constraints**: if the `w_p` span `Λ`, a family of angles `θ_p`
is the family of the angles of the `w_p` at a point of the torus exactly when it satisfies the
relations of the `w_p`, and the point is then unique. -/
theorem existsUnique_angles_iff [Finite ι] {P : Type*} [Fintype P] {w : P → Λ}
    (hw : Submodule.span ℤ (Set.range w) = ⊤) (θ : P → UnitAddCircle) :
    (∃! x : UnitAddTorus ι, ∀ p, b.constr ℤ x (w p) = θ p) ↔
      ∀ n : P → ℤ, ∑ p, n p • w p = 0 → ∑ p, n p • θ p = 0 := by
  constructor
  · rintro ⟨x, hx, -⟩ n hn
    rw [← map_zero (b.constr ℤ x), ← hn, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, hx p]
  · intro h
    let π : (P → ℤ) →ₗ[ℤ] Λ := Fintype.linearCombination ℤ w
    have hπ : Function.Surjective π := LinearMap.range_eq_top.mp
      ((Fintype.range_linearCombination ℤ w).trans hw)
    have h' : LinearMap.ker π ≤ LinearMap.ker (Fintype.linearCombination ℤ θ) := h
    let χ : Λ →ₗ[ℤ] UnitAddCircle := (LinearMap.ker π).liftQ (Fintype.linearCombination ℤ θ) h' ∘ₗ
      (π.quotKerEquivOfSurjective hπ).symm.toLinearMap
    have hχ : ∀ p, χ (w p) = θ p := fun p ↦ by
      classical
      have h1 : w p = π.quotKerEquivOfSurjective hπ (Submodule.Quotient.mk (Pi.single p 1)) := by
        simp [π, Fintype.linearCombination_apply_single]
      rw [h1, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
      exact (Submodule.liftQ_apply ..).trans (by simp [Fintype.linearCombination_apply_single])
    refine ⟨(b.constr ℤ).symm χ, fun p ↦ ?_, fun y hy ↦ (b.constr ℤ).injective ?_⟩
    · rw [LinearEquiv.apply_symm_apply, hχ]
    · rw [LinearEquiv.apply_symm_apply]
      exact LinearMap.ext_on_range hw fun p ↦ (hy p).trans (hχ p).symm

end MagneticBasis

end LGT

end
