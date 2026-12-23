/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CommutingCharges
import LGTLean.Net.GeneratedNet
import LGTLean.Net.Leakage.Window
import Mathlib.LinearAlgebra.Lagrange

/-!
# The net of the bounded theory of a window of configurations

Let `𝔄` be a net of local algebras of operators on a space with a basis of configurations, which may
be unbounded, and let `f_i` be functions of the configuration with values in `ℕ`, the *heights*. The
height `f_i` is localized in the set `D_i` of sites if an operator of the region `Z` changes `f_i`
only for `D_i ⊆ Z` (`LocalNet.IsLocalHeight`); an example is the absolute value of the flux of a
link, with the two ends of the link as `D_i`. The restrictions of local operators to the window of
the configurations with all `f_i ≤ L` are again a net, with the same supports
(`LocalNet.windowNet`): for operators of disjoint regions no height is changed by both, so that the
products of their restrictions are the restriction of the product.

The charges of this net are integer functions `q` of the configuration. If `q` takes finitely many
values on the window, its restriction has integer spectrum, and the functions of `q` are polynomials
in it (`exists_aeval_diagonalL2`).

This file mentions no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.windowOp` — the bounded operator on the window of an operator that is bounded there.
* `ManyBody.LocalNet.IsLocalHeight` — heights localized in sets of sites.
* `ManyBody.LocalNet.windowNet` — the net on the window.

## Main results

* `ManyBody.spectrum_diagonalL2_subset`, `ManyBody.hasIntegerSpectrum_diagonalL2`,
  `ManyBody.exists_aeval_diagonalL2`.
* `ManyBody.norm_sub_starProjection_le_of_commutator`.
* `ManyBody.LocalNet.windowOp_mem_windowNet`.
-/

open LGT
open scoped lp

noncomputable section

namespace ManyBody

/-! ### Functions of the configuration as operators -/

section Diagonal

variable {κ : Type*}

/-- The multiplication operators form an algebra. -/
theorem diagonalL2_mul {g h : κ → ℂ} {C C' : ℝ} (hg : ∀ k, ‖g k‖ ≤ C) (hh : ∀ k, ‖h k‖ ≤ C') :
    diagonalL2 g * diagonalL2 h = diagonalL2 fun k ↦ g k * h k :=
  ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun k ↦ by
    have hgh : ∀ k, ‖g k * h k‖ ≤ C * C' := fun k ↦ by
      rw [norm_mul]
      exact mul_le_mul (hg k) (hh k) (norm_nonneg _) ((norm_nonneg _).trans (hg k))
    rw [mul_apply_eq_comp, diagonalL2_apply hg, diagonalL2_apply hh, diagonalL2_apply hgh,
      mul_assoc])

theorem diagonalL2_const (z : ℂ) : diagonalL2 (fun _ : κ ↦ z) = z • 1 :=
  ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun k ↦ by
    rw [diagonalL2_apply (C := ‖z‖) fun _ ↦ le_rfl]
    rfl)

theorem diagonalL2_add {g h : κ → ℂ} {C C' : ℝ} (hg : ∀ k, ‖g k‖ ≤ C) (hh : ∀ k, ‖h k‖ ≤ C') :
    diagonalL2 g + diagonalL2 h = diagonalL2 fun k ↦ g k + h k :=
  ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun k ↦ by
    have hgh : ∀ k, ‖g k + h k‖ ≤ C + C' := fun k ↦
      (norm_add_le _ _).trans (add_le_add (hg k) (hh k))
    rw [add_apply, lp.coeFn_add, Pi.add_apply, diagonalL2_apply hg, diagonalL2_apply hh,
      diagonalL2_apply hgh, add_mul])

theorem diagonalL2_smul {g : κ → ℂ} {C : ℝ} (z : ℂ) (hg : ∀ k, ‖g k‖ ≤ C) :
    z • diagonalL2 g = diagonalL2 fun k ↦ z * g k :=
  ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun k ↦ by
    have h : ∀ k, ‖z * g k‖ ≤ ‖z‖ * C := fun k ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hg k) (norm_nonneg _)
    rw [smul_apply, lp.coeFn_smul, Pi.smul_apply, diagonalL2_apply hg, diagonalL2_apply h,
      smul_eq_mul, mul_assoc])

/-- A function that vanishes on `p` annihilates the states supported in `p`. -/
theorem diagonalL2_apply_eq_zero {p : κ → Prop} {g : κ → ℂ} {C : ℝ} (hg : ∀ k, ‖g k‖ ≤ C)
    (h : ∀ k, p k → g k = 0) {x : ℓ²(κ, ℂ)} (hx : x ∈ cutoffSpace p) : diagonalL2 g x = 0 :=
  lp.ext (funext fun k ↦ by
    rw [diagonalL2_apply hg]
    by_cases hk : p k
    · rw [h k hk, zero_mul]
      rfl
    · rw [hx k hk, mul_zero]
      rfl)

/-- The part of a state outside `p` is the product with the indicator function of the complement. -/
theorem sub_starProjection_cutoffSpace (p : κ → Prop) [DecidablePred p] (x : ℓ²(κ, ℂ)) :
    x - (cutoffSpace p).starProjection x = diagonalL2 (fun k ↦ if p k then 0 else 1) x :=
  lp.ext (funext fun k ↦ by
    rw [diagonalL2_apply (C := 1) fun k ↦ by split_ifs <;> simp, lp.coeFn_sub, Pi.sub_apply,
      starProjection_cutoffSpace_apply]
    split_ifs <;> simp)

/-- **A violated conservation law on the states with a definite value.** If the multiplications by
all functions `g ∘ q` with `|g| ≤ 1` commute with the isometry `U` on `x` up to `B`, and `q = n` in
the state `x`, then the part of `U x` with `q ≠ n` has norm at most `B`. -/
theorem norm_sub_starProjection_le_of_commutator {α : Type*} {q : κ → α} {n : α} {B : ℝ}
    {x : ℓ²(κ, ℂ)} (hx : x ∈ cutoffSpace fun k ↦ q k = n) {U : ℓ²(κ, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ)}
    (h : ∀ g : α → ℂ, (∀ a, ‖g a‖ ≤ 1) →
      ‖diagonalL2 (fun k ↦ g (q k)) (U x) - U (diagonalL2 (fun k ↦ g (q k)) x)‖ ≤ B) :
    ‖U x - (cutoffSpace fun k ↦ q k = n).starProjection (U x)‖ ≤ B := by
  classical
  have h1 : ∀ a : α, ‖(if a = n then 0 else 1 : ℂ)‖ ≤ 1 := fun a ↦ by split_ifs <;> simp
  have h2 := h (fun a ↦ if a = n then 0 else 1) h1
  rwa [diagonalL2_apply_eq_zero (fun k ↦ h1 (q k)) (fun k hk ↦ ite_eq_left hk) hx, map_zero,
    sub_zero, ← sub_starProjection_cutoffSpace] at h2

/-- The multiplication by a real bounded function is self-adjoint. -/
theorem isSelfAdjoint_diagonalL2 {g : κ → ℝ} {C : ℝ} (hg : ∀ k, |g k| ≤ C) :
    IsSelfAdjoint (diagonalL2 fun k ↦ (g k : ℂ)) := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · refine ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun k ↦ (hκ.false k).elim)
  · rw [diagonalL2]
    exact isSelfAdjoint_extendL2
      (isL2Bounded_diagonalEnd ((abs_nonneg _).trans (hg k₀)) fun k ↦ by
        rw [Complex.norm_real]; exact hg k)
      (basisInner_apply_of_diagonal (diagonalEnd_basis _))

/-- A function with finitely many values is bounded. -/
theorem exists_norm_le_of_finite_range {g : κ → ℂ} (hg : (Set.range g).Finite) :
    ∃ C, ∀ k, ‖g k‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hg.image norm).bddAbove
  exact ⟨C, fun k ↦ hC ⟨g k, ⟨k, rfl⟩, rfl⟩⟩

/-- **The spectrum of a function with finitely many values** consists of values. -/
theorem spectrum_diagonalL2_subset {g : κ → ℂ} (hg : (Set.range g).Finite) :
    spectrum ℂ (diagonalL2 g) ⊆ Set.range g := by
  intro μ hμ
  by_contra hne
  refine hμ ?_
  have hsub : ∀ k, μ - g k ≠ 0 := fun k h ↦ hne ⟨k, (sub_eq_zero.mp h).symm⟩
  obtain ⟨C, hC⟩ := exists_norm_le_of_finite_range hg
  have h1 : (Set.range fun k ↦ (μ - g k)⁻¹).Finite := by
    refine (hg.image fun z ↦ (μ - z)⁻¹).subset ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨g k, ⟨k, rfl⟩, rfl⟩
  obtain ⟨C', hC'⟩ := exists_norm_le_of_finite_range h1
  have h2 : algebraMap ℂ _ μ - diagonalL2 g = diagonalL2 fun k ↦ μ - g k := by
    rw [Algebra.algebraMap_eq_smul_one, ← diagonalL2_const, sub_eq_iff_eq_add,
      diagonalL2_add (C := ‖μ‖ + C) (fun k ↦ (norm_sub_le _ _).trans (by gcongr; exact hC k)) hC]
    simp
  have h3 : ∀ k, ‖μ - g k‖ ≤ ‖μ‖ + C := fun k ↦ (norm_sub_le _ _).trans (by gcongr; exact hC k)
  rw [spectrum.mem_resolventSet_iff, h2]
  refine ⟨⟨diagonalL2 fun k ↦ μ - g k, diagonalL2 fun k ↦ (μ - g k)⁻¹, ?_, ?_⟩, rfl⟩
  · rw [diagonalL2_mul h3 hC']
    simp only [mul_inv_cancel₀ (hsub _), diagonalL2_const, one_smul]
  · rw [diagonalL2_mul hC' h3]
    simp only [inv_mul_cancel₀ (hsub _), diagonalL2_const, one_smul]

/-- **An integer function with finitely many values has integer spectrum**, and the points of the
spectrum are values. -/
theorem exists_eq_of_mem_spectrum_diagonalL2 {q : κ → ℤ} (hq : (Set.range q).Finite) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (diagonalL2 fun k ↦ (q k : ℂ))) : ∃ k, (q k : ℝ) = μ := by
  have h1 : (Set.range fun k ↦ (q k : ℂ)).Finite := by
    refine (hq.image fun n : ℤ ↦ (n : ℂ)).subset ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨q k, ⟨k, rfl⟩, rfl⟩
  rw [← spectrum.algebraMap_mem_iff ℂ] at hμ
  obtain ⟨k, hk⟩ := spectrum_diagonalL2_subset h1 hμ
  exact ⟨k, Complex.ofReal_injective (by simpa using hk)⟩

theorem hasIntegerSpectrum_diagonalL2 {q : κ → ℤ} (hq : (Set.range q).Finite) :
    HasIntegerSpectrum (diagonalL2 fun k ↦ (q k : ℂ)) := fun _ hμ ↦
  let ⟨_, hk⟩ := exists_eq_of_mem_spectrum_diagonalL2 hq hμ
  ⟨_, hk⟩

/-- **The functions of a function with finitely many values are polynomials in it.** -/
theorem exists_aeval_diagonalL2 {g : κ → ℂ} (hg : (Set.range g).Finite) (h : ℂ → ℂ) :
    ∃ P : Polynomial ℂ, Polynomial.aeval (diagonalL2 g) P = diagonalL2 fun k ↦ h (g k) := by
  classical
  obtain ⟨C, hC⟩ := exists_norm_le_of_finite_range hg
  let s := hg.toFinset
  refine ⟨Lagrange.interpolate s id h, ?_⟩
  have hfin : (Set.range fun k ↦ h (g k)).Finite := by
    refine (hg.image h).subset ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨g k, ⟨k, rfl⟩, rfl⟩
  obtain ⟨C', hC'⟩ := exists_norm_le_of_finite_range hfin
  let b := Finsupp.basisSingleOne (R := ℂ) (ι := κ)
  refine clm_ext_basis b fun k ↦ ?_
  rw [diagonalL2_toL2_basis b hC']
  have h1 : ∀ P : Polynomial ℂ, Polynomial.aeval (diagonalL2 g) P (toL2 b (b k)) =
      P.eval (g k) • toL2 b (b k) := fun P ↦ by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, add_apply, hP, hQ, Polynomial.eval_add, add_smul]
    | monomial n a =>
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, smul_apply, mul_smul]
      congr 1
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, mul_apply_eq_comp, diagonalL2_toL2_basis b hC, map_smul, ih, smul_smul,
          pow_succ, mul_comm]
  have h2 : (Lagrange.interpolate s id h).eval (g k) = h (g k) :=
    Lagrange.eval_interpolate_at_node (v := id) h Function.injective_id.injOn
      (hg.mem_toFinset.mpr ⟨k, rfl⟩)
  rw [h1, h2]

end Diagonal

/-! ### The net on the window -/

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

variable (b) in
/-- **The operator on the window** `p` with the matrix elements of `X`, for an operator `X` that is
bounded on the window. -/
def windowOp (p : κ → Prop) (X : Module.End ℂ M) : ℓ²({k // p k}, ℂ) →L[ℂ] ℓ²({k // p k}, ℂ) :=
  extendL2 (windowBasis p) (windowEnd b p X)

variable {p : κ → Prop}

theorem windowOp_eq_diagonalL2 {X : Module.End ℂ M} {g : κ → ℂ} (hX : ∀ k, X (b k) = g k • b k) :
    windowOp b p X = windowDiagonal p g := by
  rw [windowOp, windowEnd_eq_diagonalEnd fun k _ ↦ hX k, windowDiagonal, diagonalL2]

/-- On a configuration of the window, `windowOp b p X` is the restriction to the window of the image
under `X`. -/
theorem windowOp_toL2_basis {X : Module.End ℂ M} {C : ℝ}
    (h : IsL2Bounded (windowBasis p) (windowEnd b p X) C) (q : {k // p k}) :
    windowOp b p X (toL2 (windowBasis p) (windowBasis p q)) = windowMap p (toL2 b (X (b q))) := by
  rw [windowOp, extendL2_toL2 h, windowEnd_toL2_basis]

namespace LocalNet

variable {V : Type*} {ι : Type*}

/-- **Heights localized in sets of sites**: the operators of the region `Z` change the height `f i`
only if the nonempty set `D i` is contained in `Z`. -/
structure IsLocalHeight (𝔄 : LocalNet ℂ V (Module.End ℂ M)) (b : Module.Basis κ ℂ M)
    (f : ι → κ → ℕ) (D : ι → Finset V) : Prop where
  /-- The sets are not empty. -/
  nonempty : ∀ i, (D i).Nonempty
  /-- The operators of a region that does not contain `D i` preserve `f i`. -/
  eq_of_not_subset : ∀ {Z : Finset V} {X : Module.End ℂ M}, X ∈ 𝔄.region Z → ∀ {i : ι},
    ¬D i ⊆ Z → ∀ {k j : κ}, b.repr (X (b k)) j ≠ 0 → f i j = f i k

variable {𝔄 : LocalNet ℂ V (Module.End ℂ M)} {f : ι → κ → ℕ} {D : ι → Finset V}
  (hf : 𝔄.IsLocalHeight b f D) {L : ℕ}
include hf

/-- The restriction to the window is multiplicative on operators of disjoint regions. -/
theorem IsLocalHeight.windowEnd_mul {Z Z' : Finset V} (hZ : Disjoint Z Z') {X Y : Module.End ℂ M}
    (hX : X ∈ 𝔄.region Z) (hY : Y ∈ 𝔄.region Z') :
    windowEnd b (fun j ↦ ∀ i, f i j ≤ L) (X * Y) =
      windowEnd b (fun j ↦ ∀ i, f i j ≤ L) X * windowEnd b (fun j ↦ ∀ i, f i j ≤ L) Y := by
  refine ManyBody.windowEnd_mul fun q l j hq hj hl hY' ↦ ?_
  by_contra hX'
  push Not at hl
  obtain ⟨i, hi⟩ := hl
  have h1 : D i ⊆ Z' := by
    by_contra h
    have := hf.eq_of_not_subset hY h hY'
    have := hq i
    omega
  have h2 : D i ⊆ Z := by
    by_contra h
    have := hf.eq_of_not_subset hX h hX'
    have := hj i
    omega
  obtain ⟨x, hx⟩ := hf.nonempty i
  exact Finset.disjoint_left.mp hZ (h2 hx) (h1 hx)

variable (L) in
/-- **The net on the window of the configurations with all heights at most `L`**: generated by the
restrictions of the local operators that are bounded there. -/
def windowNet : LocalNet ℂ V
    (ℓ²({j // ∀ i, f i j ≤ L}, ℂ) →L[ℂ] ℓ²({j // ∀ i, f i j ≤ L}, ℂ)) :=
  generate ℂ (ι := {a : Finset V × Module.End ℂ M // a.2 ∈ 𝔄.region a.1 ∧
      ∃ C, 0 ≤ C ∧ IsL2Bounded (windowBasis _) (windowEnd b (fun j ↦ ∀ i, f i j ≤ L) a.2) C})
    (fun a ↦ windowOp b _ a.val.2) (fun a ↦ a.val.1) fun a a' h ↦ by
      obtain ⟨h1, C, hC, h2⟩ := a.property
      obtain ⟨h1', C', hC', h2'⟩ := a'.property
      rw [Commute, SemiconjBy, windowOp, windowOp, ← extendL2_mul hC h2 h2',
        ← extendL2_mul hC' h2' h2, ← hf.windowEnd_mul h h1 h1', ← hf.windowEnd_mul h.symm h1' h1,
        (𝔄.commute_of_disjoint h h1 h1').eq]

/-- **The restriction of a local operator is local**, with the same support. -/
theorem windowOp_mem_windowNet {Z : Finset V} {X : Module.End ℂ M} (hX : X ∈ 𝔄.region Z) {C : ℝ}
    (hC : 0 ≤ C)
    (h : IsL2Bounded (windowBasis _) (windowEnd b (fun j ↦ ∀ i, f i j ≤ L) X) C) :
    windowOp b _ X ∈ (windowNet hf L).region Z :=
  mem_generate (𝕜 := ℂ)
    (a := fun a : {a : Finset V × Module.End ℂ M // a.2 ∈ 𝔄.region a.1 ∧ ∃ C, 0 ≤ C ∧
      IsL2Bounded (windowBasis _) (windowEnd b (fun j ↦ ∀ i, f i j ≤ L) a.2) C} ↦
        windowOp b _ a.val.2) (S := fun a ↦ a.val.1) ⟨(Z, X), hX, C, hC, h⟩

end LocalNet

end ManyBody

end
