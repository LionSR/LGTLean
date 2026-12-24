/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.AbelianFlux
import Mathlib.Tactic.LinearCombination

/-!
# The truncated link of an abelian group in the flux basis

A truncation of the link space keeps the fluxes in a set `K` and compresses the link variable to
it: the truncated link variable raises the flux `l` by `u` when both `l` and `l + u` lie in `K`,
and annihilates `|l⟩` otherwise, and the truncated reverse link variable is its adjoint, lowering
the flux within `K`. The truncated link variable is not invertible, but it keeps the
transformation laws of the link variable, so the truncated link is a gauge link and every
statement of gauge invariance holds for the truncated theory.

For `U(1)` with integer flux and `K` the fluxes of absolute value at most `Λ` this is the flux
cutoff used in Hamiltonian lattice gauge theory.

Source: Zohar and Burrello, arXiv:1409.3085v2, lines 569–573: the truncated link variable "is a
non-unitary operator, but yet gauge invariant with all the required transformation properties".

**Scope restriction (truncation):** a statement proved for a truncated link is a statement about
the truncated theory; it is the source's statement for `U(1)` only through a comparison with the
untruncated link (`LGT.AbelianFlux.integerLink`). For the time evolution this comparison, with an
explicit error, is `LGTLean.Models.FluxMatter.FluxCutoff`. Recorded in
`docs/paper-gaps/zb14_link_truncation.tex`.

## Main definitions

* `LGT.AbelianFlux.raiseIn`, `LGT.AbelianFlux.lowerIn` — the truncated raising and lowering
  operators.
* `LGT.AbelianFlux.raiseW`, `LGT.AbelianFlux.lowerW`, `LGT.AbelianFlux.weightedLink` — raising
  and lowering with weights depending on the flux, and the gauge link they form.
* `LGT.AbelianFlux.cutoffLink` — the truncated gauge link, with weights the indicator of `K`.

## Main results

* `LGT.AbelianFlux.cutoffLink` is a gauge link, so the Kogut–Susskind Hamiltonian of a truncated
  theory is gauge invariant (`LGT.GaugeSystem.KogutSusskind.commute_gauge_hamiltonian`).
* `LGT.AbelianFlux.fluxOperator_mem_invariants_cutoff` — functions of the flux are electric
  terms of the truncated theory.
* `LGT.AbelianFlux.not_isInvertible_cutoffLink` — the truncated link is not invertible when the
  truncation removes a flux.
-/

open Matrix

noncomputable section

namespace LGT

namespace AbelianFlux

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {Λ : Type*} [AddCommGroup Λ]
  (χ : Multiplicative Λ →* G →* 𝕜ˣ) (u : Λ) (K : Set Λ) [DecidablePred (· ∈ K)]

/-- The weighted raising operator `|l⟩ ↦ w(l) |l + u⟩`. -/
def raiseW (w : Λ → 𝕜) : Module.End 𝕜 (Λ →₀ 𝕜) :=
  raise u * diagEnd w

/-- The weighted lowering operator `|l⟩ ↦ w(l) |l - u⟩`. -/
def lowerW (w : Λ → 𝕜) : Module.End 𝕜 (Λ →₀ 𝕜) :=
  lower u * diagEnd w

theorem raiseW_single (w : Λ → 𝕜) (l : Λ) (a : 𝕜) :
    raiseW u w (Finsupp.single l a) = Finsupp.single (l + u) (w l * a) := by
  simp only [raiseW, mul_apply_eq_comp, diagEnd_single, raise_single]

theorem lowerW_single (w : Λ → 𝕜) (l : Λ) (a : 𝕜) :
    lowerW u w (Finsupp.single l a) = Finsupp.single (l - u) (w l * a) := by
  simp only [lowerW, mul_apply_eq_comp, diagEnd_single, lower_single]

/-- Moving a character through a weighted raising operator multiplies it by its value on `u`,
as for the unweighted one. -/
theorem diagEnd_fluxChar_mul_raiseW (w : Λ → 𝕜) (g : G) :
    diagEnd (fluxChar χ g) * raiseW u w =
      algebraMap 𝕜 _ (fluxChar χ g u) * raiseW u w * diagEnd (fluxChar χ g) :=
  Finsupp.lhom_ext fun l a ↦ by
    simp only [mul_apply_eq_comp, raiseW_single, diagEnd_single, Module.algebraMap_end_apply,
      Finsupp.smul_single, smul_eq_mul, fluxChar_add]
    congr 1
    ring

/-- Moving a character through a weighted lowering operator multiplies it by the inverse of its
value on `u`. -/
theorem diagEnd_fluxChar_mul_lowerW (w : Λ → 𝕜) (g : G) :
    diagEnd (fluxChar χ g) * lowerW u w =
      algebraMap 𝕜 _ (fluxChar χ g⁻¹ u) * lowerW u w * diagEnd (fluxChar χ g) :=
  Finsupp.lhom_ext fun l a ↦ by
    simp only [mul_apply_eq_comp, lowerW_single, diagEnd_single, Module.algebraMap_end_apply,
      Finsupp.smul_single, smul_eq_mul]
    congr 1
    have h : fluxChar χ g l = fluxChar χ g (l - u) * fluxChar χ g u := by
      rw [← fluxChar_add, sub_add_cancel]
    have hinv : fluxChar χ g⁻¹ u * fluxChar χ g u = 1 := by
      have := congrFun (fluxChar_mul χ g⁻¹ g) u
      simp only [inv_mul_cancel, fluxChar_one, Pi.one_apply, Pi.mul_apply] at this
      exact this.symm
    rw [h]
    linear_combination (-(fluxChar χ g (l - u) * w l * a)) * hinv

/-- The truncated raising operator: `|l⟩ ↦ |l + u⟩` when `l` and `l + u` lie in `K`, and `0`
otherwise. -/
def raiseIn : Module.End 𝕜 (Λ →₀ 𝕜) :=
  raiseW u fun l ↦ if l ∈ K ∧ l + u ∈ K then 1 else 0

/-- The truncated lowering operator: `|l⟩ ↦ |l - u⟩` when `l` and `l - u` lie in `K`, and `0`
otherwise. -/
def lowerIn : Module.End 𝕜 (Λ →₀ 𝕜) :=
  lowerW u fun l ↦ if l ∈ K ∧ l - u ∈ K then 1 else 0

theorem raiseIn_single (l : Λ) (a : 𝕜) :
    raiseIn (𝕜 := 𝕜) u K (Finsupp.single l a) =
      if l ∈ K ∧ l + u ∈ K then Finsupp.single (l + u) a else 0 := by
  simp only [raiseIn, raiseW_single]
  split_ifs <;> simp

theorem lowerIn_single (l : Λ) (a : 𝕜) :
    lowerIn (𝕜 := 𝕜) u K (Finsupp.single l a) =
      if l ∈ K ∧ l - u ∈ K then Finsupp.single (l - u) a else 0 := by
  simp only [lowerIn, lowerW_single]
  split_ifs <;> simp

variable {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c)

/-- **The weighted gauge link** in the flux basis: the link variable raises the flux by `u` with
the weight `w`, the reverse link variable lowers it with the weight `w'`. Since the weights are
functions of the flux, it has the transformation laws of the untruncated link for all weights.
The truncated links (`cutoffLink`) and the spin-gauge links of quantum link models are
instances. -/
def weightedLink (w w' : Λ → 𝕜) : GaugeLink (charRep c) (Module.End 𝕜 (Λ →₀ 𝕜)) where
  left := leftUnits χ
  right := rightUnits χ
  left_right_commute := commute_leftUnits_rightUnits χ
  U := Matrix.of fun _ _ ↦ raiseW u w
  Urev := Matrix.of fun _ _ ↦ lowerW u w'
  left_U g := by
    subst hc
    refine Matrix.ext fun i j ↦ ?_
    have h : (liftMatrix (Module.End 𝕜 (Λ →₀ 𝕜)) (charRep (χ (Multiplicative.ofAdd u)) g⁻¹) *
        (Matrix.of fun _ _ ↦ raiseW u w : Matrix Unit Unit (Module.End 𝕜 (Λ →₀ 𝕜)))) i j =
        algebraMap 𝕜 _ (fluxChar χ g⁻¹ u) * raiseW u w := by
      simp [Matrix.mul_apply, fluxChar]
    rw [h]
    change conjAlgEquiv 𝕜 (leftUnits χ g) (raiseW u w) = _
    exact conjAlgEquiv_eq_of_mul_eq (diagEnd_fluxChar_mul_raiseW χ u w g⁻¹)
  right_U g := by
    subst hc
    refine Matrix.ext fun i j ↦ ?_
    have h : ((Matrix.of fun _ _ ↦ raiseW u w : Matrix Unit Unit (Module.End 𝕜 (Λ →₀ 𝕜))) *
        liftMatrix (Module.End 𝕜 (Λ →₀ 𝕜)) (charRep (χ (Multiplicative.ofAdd u)) g)) i j =
        algebraMap 𝕜 _ (fluxChar χ g u) * raiseW u w := by
      simp [Matrix.mul_apply, fluxChar, Algebra.commutes]
    rw [h]
    change conjAlgEquiv 𝕜 (rightUnits χ g) (raiseW u w) = _
    exact conjAlgEquiv_eq_of_mul_eq (diagEnd_fluxChar_mul_raiseW χ u w g)
  left_Urev g := by
    subst hc
    refine Matrix.ext fun i j ↦ ?_
    have h : ((Matrix.of fun _ _ ↦ lowerW u w' : Matrix Unit Unit (Module.End 𝕜 (Λ →₀ 𝕜))) *
        liftMatrix (Module.End 𝕜 (Λ →₀ 𝕜)) (charRep (χ (Multiplicative.ofAdd u)) g)) i j =
        algebraMap 𝕜 _ (fluxChar χ g u) * lowerW u w' := by
      simp [Matrix.mul_apply, fluxChar, Algebra.commutes]
    rw [h]
    change conjAlgEquiv 𝕜 (leftUnits χ g) (lowerW u w') = _
    have := diagEnd_fluxChar_mul_lowerW χ u w' g⁻¹
    rw [inv_inv] at this
    exact conjAlgEquiv_eq_of_mul_eq this
  right_Urev g := by
    subst hc
    refine Matrix.ext fun i j ↦ ?_
    have h : (liftMatrix (Module.End 𝕜 (Λ →₀ 𝕜)) (charRep (χ (Multiplicative.ofAdd u)) g⁻¹) *
        (Matrix.of fun _ _ ↦ lowerW u w' : Matrix Unit Unit (Module.End 𝕜 (Λ →₀ 𝕜)))) i j =
        algebraMap 𝕜 _ (fluxChar χ g⁻¹ u) * lowerW u w' := by
      simp [Matrix.mul_apply, fluxChar]
    rw [h]
    change conjAlgEquiv 𝕜 (rightUnits χ g) (lowerW u w') = _
    exact conjAlgEquiv_eq_of_mul_eq (diagEnd_fluxChar_mul_lowerW χ u w' g)

/-- **The truncated gauge link** in the flux basis: the link variable and the reverse link
variable are the truncated raising and lowering operators. It has the transformation laws of
the untruncated link. Source: arXiv:1409.3085v2, lines 569–573. -/
def cutoffLink : GaugeLink (charRep c) (Module.End 𝕜 (Λ →₀ 𝕜)) :=
  weightedLink χ u hc (fun l ↦ if l ∈ K ∧ l + u ∈ K then 1 else 0)
    (fun l ↦ if l ∈ K ∧ l - u ∈ K then 1 else 0)

/-- Every diagonal operator in the flux basis commutes with all translations of a weighted link:
every function of the flux is an electric term. -/
theorem fluxOperator_mem_invariants_weighted (w w' : Λ → 𝕜) (f : Λ → 𝕜) :
    fluxOperator f ∈ (weightedLink χ u hc w w').invariants := by
  refine (GaugeLink.mem_invariants_iff _).mpr ⟨fun g ↦ ?_, fun g ↦ ?_⟩
  · change diagEnd (fluxChar χ g⁻¹) * diagEnd f = diagEnd f * diagEnd (fluxChar χ g⁻¹)
    rw [diagEnd_mul, diagEnd_mul, mul_comm]
  · change diagEnd (fluxChar χ g) * diagEnd f = diagEnd f * diagEnd (fluxChar χ g)
    rw [diagEnd_mul, diagEnd_mul, mul_comm]

/-- Every diagonal operator in the flux basis commutes with all translations of the truncated
link: every function of the flux is an electric term of the truncated theory. -/
theorem fluxOperator_mem_invariants_cutoff (f : Λ → 𝕜) :
    fluxOperator f ∈ (cutoffLink χ u K hc).invariants :=
  fluxOperator_mem_invariants_weighted χ u hc _ _ f

/-- **The truncated link is not invertible** when the truncation removes a flux `l + u`: the
truncated link variable annihilates `|l⟩`, so the reverse link variable is not its inverse. -/
theorem not_isInvertible_cutoffLink [Nontrivial 𝕜] {l : Λ} (hl : l + u ∉ K) :
    ¬ (cutoffLink χ u K hc).IsInvertible := by
  rintro ⟨-, h⟩
  have h1 := congrArg (fun M : Matrix Unit Unit (Module.End 𝕜 (Λ →₀ 𝕜)) ↦
    M () () (Finsupp.single l 1)) h
  simp only [cutoffLink, weightedLink, Matrix.mul_apply, Finset.univ_unique,
    Finset.sum_singleton, Matrix.of_apply, mul_apply_eq_comp, raiseW_single, hl, and_false,
    ↓reduceIte, zero_mul, Finsupp.single_zero, map_zero, Matrix.one_apply_eq,
    one_apply_eq_self] at h1
  exact Finsupp.single_ne_zero.mpr one_ne_zero h1.symm

end AbelianFlux

end LGT

end
