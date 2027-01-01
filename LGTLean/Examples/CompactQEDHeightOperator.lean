/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDHeightGap

/-!
# The plaquette Hamiltonian on complex wave functions

Each shift on electric fluxes becomes a unit step of one height. The
identity holds on arbitrary functions, and hence also for the closed
operator on square-summable functions whose image is square-summable.
Real and imaginary parts have the same eigenbasis and energies.

Source: arXiv:1503.02312, `eq:abKS` (line 726), with the abelian
convention of `hamiltonianKS_apply`, and
[the compact QED problem](../../docs/conjectures/compact_qed_gap.md),
Sections 0 and 2.
-/

open ProbabilityTheory
open scoped ComplexConjugate InnerProductSpace lp

noncomputable section

namespace LGT.CompactQED

open Rectangle

variable {m n : ℕ} {g : ℝ}

/-- The two orientations of a plaquette give the two steps at that site. -/
theorem act_heightFlux (g : ℝ) (f : (RectangleLink m n → ℤ) → ℂ) (x : Fin m × Fin n → ℤ) :
    (hopData (squareRectangle m n) (squareRectanglePlaquettes m n) g).act f (heightFlux x) =
      ((hopData (squareRectangle m n) (squareRectanglePlaquettes m n) g).diag
        (heightFlux x) : ℂ) * f (heightFlux x) -
        ∑ j : (Fin m × Fin n) × Bool,
          (((g ^ 2)⁻¹ / 2 : ℝ) : ℂ) * f (heightFlux (heightStep j x)) := by
  rw [FluxTail.HopData.act, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.sum_bool]
  have h₁ : heightFlux (heightStep (p, true) x) = heightFlux x + (rectanglePlaquette p).flow := by
    change heightFlux (x + Pi.single p 1) = _
    rw [heightFlux_add_single]
    simp
  have h₂ : heightFlux (heightStep (p, false) x) = heightFlux x - (rectanglePlaquette p).flow := by
    change heightFlux (x + Pi.single p (-1)) = _
    rw [heightFlux_add_single, sub_eq_add_neg]
    simp
    rfl
  rw [h₁, h₂]
  simp only [hopData, squareRectanglePlaquettes, Equiv.addRight_symm, Equiv.coe_addRight,
    Complex.conj_ofReal, Complex.ofReal_neg, map_neg, sub_eq_add_neg]
  ring

/-- Gauss' law in the absence of external charges. -/
def ClosedSupport (f : (RectangleLink m n → ℤ) → ℂ) : Prop :=
  ∀ l, ¬(squareRectangle m n).IsDivergenceFree l → f l = 0

/-- Neither orientation of a plaquette changes the divergence. -/
theorem ClosedSupport.act {f : (RectangleLink m n → ℤ) → ℂ} (hf : ClosedSupport f) (g : ℝ) :
    ClosedSupport ((hopData (squareRectangle m n) (squareRectanglePlaquettes m n) g).act f) := by
  intro l hl
  rw [FluxTail.HopData.act, hf l hl, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have h₁ : f (l + (rectanglePlaquette p).flow) = 0 :=
    hf _ fun h ↦ hl fun v ↦ by
      simpa only [Lattice.divergence_add, Lattice.Path.divergence_flow_loop, add_zero] using h v
  have h₂ : f (l - (rectanglePlaquette p).flow) = 0 :=
    hf _ fun h ↦ hl fun v ↦ by
      simpa only [Lattice.divergence_sub, Lattice.Path.divergence_flow_loop, sub_zero] using h v
  simp only [hopData, squareRectanglePlaquettes, Equiv.addRight_symm, Equiv.coe_addRight,
    h₁, ← sub_eq_add_neg, h₂, mul_zero, add_zero]

/-- Restrict either component of a wave function to the closed fluxes. -/
def fluxPart (p : ℂ → ℝ) (hp : ∀ z, |p z| ≤ ‖z‖) (f : ℓ²(RectangleLink m n → ℤ, ℂ)) :
    ℓ²(RectangleFlux m n, ℝ) := by
  refine ⟨fun l ↦ p (f l.val), ?_⟩
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat]
  refine Summable.of_nonneg_of_le (fun l ↦ sq_nonneg _) (fun l ↦ ?_)
    ((FluxTail.summable_norm_sq f).comp_injective
      (Subtype.val_injective : Function.Injective
        (@Subtype.val _ (squareRectangle m n).IsDivergenceFree)))
  exact pow_le_pow_left₀ (norm_nonneg _) (hp _) _

/-- Real part of a wave function on the closed configurations. -/
abbrev fluxRe (f : ℓ²(RectangleLink m n → ℤ, ℂ)) := fluxPart Complex.re Complex.abs_re_le_norm f

/-- Imaginary part on the same configurations. -/
abbrev fluxIm (f : ℓ²(RectangleLink m n → ℤ, ℂ)) := fluxPart Complex.im Complex.abs_im_le_norm f

/-- **Diagonalization on the neutral sector.** Both sides describe
the graph, with `f` and its image `y` square-summable. In particular
the characterization is valid for a wave function of infinite support.
The basis and energies are those of `RectangleSystem.height_gap`.
Source: [compact QED](../../docs/conjectures/compact_qed_gap.md), Sections 0 and 2. -/
theorem RectangleSystem.act_iff (A : RectangleSystem m n g)
    {f y : ℓ²(RectangleLink m n → ℤ, ℂ)} (hf : ClosedSupport f) (hy : ClosedSupport y) :
    (∀ l, (hopData (squareRectangle m n) (squareRectanglePlaquettes m n) g).act f l = y l) ↔
      (∀ j, A.v.repr (fluxRe y) j = A.e j * A.v.repr (fluxRe f) j) ∧
      (∀ j, A.v.repr (fluxIm y) j = A.e j * A.v.repr (fluxIm f) j) := by
  rw [← A.spec.spectrum.graph, ← A.spec.spectrum.graph, ← forall_and]
  have hr (z : ℓ²(RectangleLink m n → ℤ, ℂ)) (x : Fin m × Fin n → ℤ) :
      (rectangleBasis m n).repr (fluxRe z) x = (z (heightFlux x)).re := by
    rw [rectangleBasis_repr]
    rfl
  have hi (z : ℓ²(RectangleLink m n → ℤ, ℂ)) (x : Fin m × Fin n → ℤ) :
      (rectangleBasis m n).repr (fluxIm z) x = (z (heightFlux x)).im := by
    rw [rectangleBasis_repr]
    rfl
  let H := hopData (squareRectangle m n) (squareRectanglePlaquettes m n) g
  have h : (∀ l, H.act f l = y l) ↔ ∀ x, H.act f (heightFlux x) = y (heightFlux x) := by
    refine ⟨fun h x ↦ h _, fun h l ↦ ?_⟩
    by_cases hl : (squareRectangle m n).IsDivergenceFree l
    · obtain ⟨x, hx⟩ := (heightEquiv ℤ m n).surjective ⟨l, hl⟩
      have he : heightFlux x = l := congrArg Subtype.val hx
      exact he ▸ h x
    · exact (hf.act g l hl).trans (hy l hl).symm
  refine h.trans (forall_congr' fun x ↦ ?_)
  rw [act_heightFlux, Complex.ext_iff]
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_sum, Complex.im_sum,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, heightHopping_repr, hr, hi]
  exact and_congr (sub_eq_iff_eq_add.trans eq_comm) (sub_eq_iff_eq_add.trans eq_comm)

variable (u : ℓ²(RectangleFlux m n, ℝ))

open Classical in
private def extendClosed (l : RectangleLink m n → ℤ) : ℂ :=
  if h : (squareRectangle m n).IsDivergenceFree l then ↑(u ⟨l, h⟩) else 0

private theorem extendClosed_apply (l : RectangleFlux m n) :
    extendClosed u l.val = (u l : ℂ) := by
  rw [extendClosed, dite_eq_left l.property]

private theorem extendClosed_hasSum :
    HasSum (fun l ↦ ‖extendClosed u l‖ ^ 2) (‖u‖ ^ 2) := by
  have hs : Function.support (fun l ↦ ‖extendClosed u l‖ ^ 2) ⊆
      {l | (squareRectangle m n).IsDivergenceFree l} := by
    intro l hl
    by_contra h
    exact hl (by simp [extendClosed, show ¬(squareRectangle m n).IsDivergenceFree l from h])
  apply (hasSum_subtype_iff_of_support_subset hs).mp
  change HasSum (fun l : RectangleFlux m n ↦ ‖extendClosed u l.val‖ ^ 2) _
  simpa [extendClosed_apply] using (lp.hasSum_norm (p := 2) (by norm_num) u)

/-- Extend a real wave function on closed fluxes by zero off the sector. -/
def closedWave : ℓ²(RectangleLink m n → ℤ, ℂ) :=
  ⟨extendClosed u, FluxTail.memℓp_two_iff.mpr (extendClosed_hasSum u).summable⟩

theorem closedWave_closed : ClosedSupport (closedWave u) := by
  intro l hl
  simp [closedWave, extendClosed, hl]

@[simp] theorem closedWave_apply (l : RectangleFlux m n) :
    closedWave u l.val = (u l : ℂ) :=
  extendClosed_apply u l

@[simp] theorem norm_closedWave : ‖closedWave u‖ = ‖u‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((FluxTail.hasSum_norm_sq (closedWave u)).unique (extendClosed_hasSum u))

@[simp] theorem fluxRe_closedWave : fluxRe (closedWave u) = u := by
  ext l
  change (closedWave u l.val).re = _
  rw [closedWave_apply, Complex.ofReal_re]

@[simp] theorem fluxIm_closedWave : fluxIm (closedWave u) = 0 := by
  ext l
  change (closedWave u l.val).im = 0
  rw [closedWave_apply, Complex.ofReal_im]

/-- Every solution of the real height eigenvalue equation gives an
eigenfunction of the Hamiltonian on complex wave functions. -/
theorem act_closedWave {a : ℝ} (g : ℝ)
    (hu : ∀ x, a * (rectangleBasis m n).repr u x +
      (rectangleBasis m n).repr (heightHopping (rectangleBasis m n)
        (fun _ ↦ (g ^ 2)⁻¹ / 2) u) x =
      (hopData (squareRectangle m n) (squareRectanglePlaquettes m n) g).diag
        (heightFlux x) * (rectangleBasis m n).repr u x)
    (l : RectangleLink m n → ℤ) :
    (hopData (squareRectangle m n) (squareRectanglePlaquettes m n) g).act (closedWave u) l =
      a * closedWave u l := by
  by_cases hl : (squareRectangle m n).IsDivergenceFree l
  · obtain ⟨x, hx⟩ := (heightEquiv ℤ m n).surjective ⟨l, hl⟩
    have he : heightFlux x = l := congrArg Subtype.val hx
    have hc (z : Fin m × Fin n → ℤ) :
        closedWave u (heightFlux z) = ((rectangleBasis m n).repr u z : ℂ) := by
      rw [rectangleBasis_repr]
      exact closedWave_apply u (heightEquiv ℤ m n z)
    rw [← he, act_heightFlux, sub_eq_iff_eq_add]
    simp only [hc]
    have h := congrArg Complex.ofReal (hu x).symm
    simpa only [heightHopping_repr, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sum]
      using h
  · rw [(closedWave_closed u).act g l hl, closedWave_closed u l hl, mul_zero]

/-- All the listed energies are eigenvalues on the physical sector. -/
theorem RectangleSystem.eigenvector (A : RectangleSystem m n g) (j : A.J)
    (l : RectangleLink m n → ℤ) :
    (hopData (squareRectangle m n) (squareRectanglePlaquettes m n) g).act
      (closedWave (A.v j)) l = A.e j * closedWave (A.v j) l :=
  act_closedWave _ g (A.spec.spectrum.eigenvector j) l

end LGT.CompactQED
