/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.AbelianFlux
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.Group

/-!
# Links with integer flux and any state space

The link of a `U(1)` gauge theory needs two things of its state space: a basis `X` on which the
electric field has integer values, `x ↦ flux x`, and a link variable that raises the flux by one.
Every such pair is a gauge link (`LGT.FluxLink.gaugeLink`), with the adjoint of the link variable
as the reverse link variable, whether or not the link variable is unitary. The basis can be
finite, so this contains

* the truncation of the link to finitely many fluxes, with the link variable
  `|l⟩ ↦ |l + 1⟩` where `l + 1` is kept and `|l⟩ ↦ 0` elsewhere;
* the links of the quantum link models, in which the link variable is a multiple of the
  spin-raising operator, `|l⟩ ↦ w(l) |l + 1⟩`; for the spin `1/2` the fluxes `±1/2` are the
  integers `0`, `1` up to a constant that is absorbed in the static charges

(`LGT.FluxLink.weighted`). The link variable of either has norm at most one
(`LGT.FluxLink.IsContractive`).

Source: Zohar and Burrello, arXiv:1409.3085v2, lines 569–573: the truncated link variable "is a
non-unitary operator, but yet gauge invariant with all the required transformation properties";
the quantum link model with spin `1/2` of arXiv:2007.00668, lines 155–165.

## Main definitions

* `LGT.FluxLink` — an integer flux and an operator raising it by one, with its adjoint.
* `LGT.FluxLink.gaugeLink` — the gauge link.
* `LGT.FluxLink.weighted` — the link on finitely many fluxes with weights.
* `LGT.FluxLink.truncated` — the link of `U(1)` truncated to the fluxes `-f, …, f`.

## Main results

* `LGT.FluxLink.diagEnd_mem_invariants` — functions of the basis are electric terms.
* `LGT.FluxLink.isContractive_weighted`.
-/

open Matrix

noncomputable section

namespace LGT

/-- **A link with integer flux**: a basis `X` with the flux of every state, an operator that
raises the flux by one, and its adjoint. -/
structure FluxLink (𝕜 : Type*) [CommRing 𝕜] [StarRing 𝕜] (X : Type*) where
  /-- The flux, the value of the electric field in a basis state. -/
  flux : X → ℤ
  /-- The link variable. -/
  raise : Module.End 𝕜 (X →₀ 𝕜)
  /-- The adjoint of the link variable. -/
  lower : Module.End 𝕜 (X →₀ 𝕜)
  /-- The link variable raises the flux by one. -/
  flux_raise : ∀ x y, raise (Finsupp.single x 1) y ≠ 0 → flux y = flux x + 1
  /-- `lower` is the adjoint of `raise`. -/
  lower_eq_star : ∀ x y, lower (Finsupp.single y 1) x = star (raise (Finsupp.single x 1) y)

/-- **A diagonal operator moved through an operator that multiplies its eigenvalues by `a`.** -/
theorem diagEnd_mul_of_forall {𝕜 X : Type*} [CommRing 𝕜] {φ : X → 𝕜} {K : Module.End 𝕜 (X →₀ 𝕜)}
    {a : 𝕜} (h : ∀ x y, K (Finsupp.single x 1) y ≠ 0 → φ y = a * φ x) :
    diagEnd φ * K = algebraMap 𝕜 _ a * K * diagEnd φ :=
  Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring <| Finsupp.ext fun y ↦ by
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, diagEnd_single,
      Module.algebraMap_end_apply, diagEnd_apply, mul_one]
    rw [show (Finsupp.single x (φ x) : X →₀ 𝕜) = φ x • Finsupp.single x 1 by simp, map_smul,
      _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases h0 : K (Finsupp.single x 1) y = 0
    · rw [h0, mul_zero, mul_zero, mul_zero]
    · rw [h x y h0]
      ring

namespace FluxLink

section General

variable {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜] {X : Type*} (F : FluxLink 𝕜 X) {G : Type*}
  [Group G] (c : G →* 𝕜ˣ)

/-- The phases `|x⟩ ↦ c(g)^{f(x)} |x⟩` of an integer function `f`. -/
def phase (f : X → ℤ) : G →* (Module.End 𝕜 (X →₀ 𝕜))ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun g ↦ diagEnd fun x ↦ ((c g ^ f x : 𝕜ˣ) : 𝕜)
      map_one' := by
        rw [← diagEnd_one]
        congr 1
        funext x
        simp
      map_mul' := fun g h ↦ by
        rw [diagEnd_mul]
        congr 1
        funext x
        simp [mul_zpow] }

omit [StarRing 𝕜] in
theorem coe_phase (f : X → ℤ) (g : G) :
    (phase c f g : Module.End 𝕜 (X →₀ 𝕜)) = diagEnd fun x ↦ ((c g ^ f x : 𝕜ˣ) : 𝕜) :=
  rfl

theorem flux_lower {x y : X} (h : F.lower (Finsupp.single y 1) x ≠ 0) :
    F.flux y = F.flux x + 1 :=
  F.flux_raise x y fun h0 ↦ h (by rw [F.lower_eq_star, h0, star_zero])

theorem phase_neg_mul_raise (g : G) :
    (phase c (fun x ↦ -F.flux x) g : Module.End 𝕜 (X →₀ 𝕜)) * F.raise =
      algebraMap 𝕜 _ (c g⁻¹ : 𝕜) * F.raise * phase c (fun x ↦ -F.flux x) g :=
  diagEnd_mul_of_forall fun x y h ↦ by
    dsimp only
    rw [F.flux_raise x y h, neg_add_rev, zpow_add, zpow_neg_one, map_inv, Units.val_mul]

theorem phase_mul_raise (g : G) :
    (phase c F.flux g : Module.End 𝕜 (X →₀ 𝕜)) * F.raise =
      algebraMap 𝕜 _ (c g : 𝕜) * F.raise * phase c F.flux g :=
  diagEnd_mul_of_forall fun x y h ↦ by
    rw [F.flux_raise x y h, add_comm, zpow_add, zpow_one, Units.val_mul]

theorem phase_neg_mul_lower (g : G) :
    (phase c (fun x ↦ -F.flux x) g : Module.End 𝕜 (X →₀ 𝕜)) * F.lower =
      algebraMap 𝕜 _ (c g : 𝕜) * F.lower * phase c (fun x ↦ -F.flux x) g :=
  diagEnd_mul_of_forall fun y x h ↦ by
    dsimp only
    rw [F.flux_lower h, ← Units.val_mul]
    congr 1
    group

theorem phase_mul_lower (g : G) :
    (phase c F.flux g : Module.End 𝕜 (X →₀ 𝕜)) * F.lower =
      algebraMap 𝕜 _ (c g⁻¹ : 𝕜) * F.lower * phase c F.flux g :=
  diagEnd_mul_of_forall fun y x h ↦ by
    rw [F.flux_lower h, map_inv, ← Units.val_mul]
    congr 1
    group

omit [StarRing 𝕜] in
private theorem charRep_mul (g : G) (K : Module.End 𝕜 (X →₀ 𝕜)) (i j : Unit) :
    (liftMatrix (Module.End 𝕜 (X →₀ 𝕜)) (AbelianFlux.charRep c g) *
      (Matrix.of fun _ _ ↦ K : Matrix Unit Unit (Module.End 𝕜 (X →₀ 𝕜)))) i j =
      algebraMap 𝕜 _ (c g : 𝕜) * K := by
  simp [Matrix.mul_apply]

omit [StarRing 𝕜] in
private theorem mul_charRep (g : G) (K : Module.End 𝕜 (X →₀ 𝕜)) (i j : Unit) :
    ((Matrix.of fun _ _ ↦ K : Matrix Unit Unit (Module.End 𝕜 (X →₀ 𝕜))) *
      liftMatrix (Module.End 𝕜 (X →₀ 𝕜)) (AbelianFlux.charRep c g)) i j =
      algebraMap 𝕜 _ (c g : 𝕜) * K := by
  simp [Matrix.mul_apply, Algebra.commutes]

/-- **The gauge link of a link with integer flux**: the left translations multiply a state of flux
`l` by `c(g)^{-l}` and the right translations by `c(g)^l`, as for the untruncated link
`LGT.AbelianFlux.integerLink`. -/
def gaugeLink : GaugeLink (AbelianFlux.charRep c) (Module.End 𝕜 (X →₀ 𝕜)) where
  left := phase c fun x ↦ -F.flux x
  right := phase c F.flux
  left_right_commute g h := Commute.units_of_val <| by
    change diagEnd _ * diagEnd _ = diagEnd _ * diagEnd _
    rw [diagEnd_mul, diagEnd_mul, mul_comm]
  U := Matrix.of fun _ _ ↦ F.raise
  Urev := Matrix.of fun _ _ ↦ F.lower
  left_U g := Matrix.ext fun i j ↦ by
    rw [charRep_mul]
    change conjAlgEquiv 𝕜 (phase c (fun x ↦ -F.flux x) g) F.raise = _
    exact conjAlgEquiv_eq_of_mul_eq (F.phase_neg_mul_raise c g)
  right_U g := Matrix.ext fun i j ↦ by
    rw [mul_charRep]
    change conjAlgEquiv 𝕜 (phase c F.flux g) F.raise = _
    exact conjAlgEquiv_eq_of_mul_eq (F.phase_mul_raise c g)
  left_Urev g := Matrix.ext fun i j ↦ by
    rw [mul_charRep]
    change conjAlgEquiv 𝕜 (phase c (fun x ↦ -F.flux x) g) F.lower = _
    exact conjAlgEquiv_eq_of_mul_eq (F.phase_neg_mul_lower c g)
  right_Urev g := Matrix.ext fun i j ↦ by
    rw [charRep_mul]
    change conjAlgEquiv 𝕜 (phase c F.flux g) F.lower = _
    exact conjAlgEquiv_eq_of_mul_eq (F.phase_mul_lower c g)

/-- **Every function of the basis states is an electric term.** -/
theorem diagEnd_mem_invariants (f : X → 𝕜) : diagEnd f ∈ (F.gaugeLink c).invariants := by
  refine (GaugeLink.mem_invariants_iff _).mpr ⟨fun g ↦ ?_, fun g ↦ ?_⟩ <;>
  · change diagEnd _ * diagEnd f = diagEnd f * diagEnd _
    rw [diagEnd_mul, diagEnd_mul, mul_comm]

end General

variable {X : Type*}

/-- **The link variable has norm at most one**, in terms of its matrix elements: `U† U` is
diagonal with entries of modulus at most one. -/
def IsContractive (F : FluxLink ℂ X) : Prop :=
  ∃ w : X → ℂ, (∀ x, ‖w x‖ ≤ 1) ∧ F.lower * F.raise = diagEnd w

/-- **The link on finitely many fluxes with weights**: the fluxes are the integers in `K`, and the
link variable is `|l⟩ ↦ w(l) |l + 1⟩` if `l + 1` lies in `K` and `|l⟩ ↦ 0` otherwise. For `w = 1` it
is the truncation of the link of `U(1)` to `K`. -/
def weighted (K : Finset ℤ) (w : ℤ → ℂ) : FluxLink ℂ K where
  flux x := x.val
  raise := Finsupp.lsum ℂ fun x : K ↦
    if h : x.val + 1 ∈ K then w x.val • Finsupp.lsingle ⟨x.val + 1, h⟩ else 0
  lower := Finsupp.lsum ℂ fun x : K ↦
    if h : x.val - 1 ∈ K then star (w (x.val - 1)) • Finsupp.lsingle ⟨x.val - 1, h⟩ else 0
  flux_raise x y h := by
    rw [Finsupp.lsum_single] at h
    split_ifs at h with h1
    · rw [LinearMap.smul_apply, Finsupp.lsingle_apply, _root_.smul_apply,
        Finsupp.single_apply] at h
      split_ifs at h with h2
      · exact congrArg Subtype.val h2
      · simp at h
    · simp at h
  lower_eq_star x y := by
    rw [Finsupp.lsum_single, Finsupp.lsum_single]
    by_cases h : y.val = x.val + 1
    · have h1 : y.val - 1 = x.val := by lia
      have h2 : y.val - 1 ∈ K := h1 ▸ x.property
      have h3 : x.val + 1 ∈ K := h ▸ y.property
      have h4 : (⟨y.val - 1, h2⟩ : K) = x := Subtype.ext h1
      have h5 : (⟨x.val + 1, h3⟩ : K) = y := Subtype.ext h.symm
      rw [dite_eq_left h2, dite_eq_left h3, h4, h5, h1]
      simp
    · have h6 : ∀ h2, (⟨y.val - 1, h2⟩ : K) ≠ x := fun h2 h' ↦ h (by
        have := congrArg Subtype.val h'
        simp only at this
        lia)
      have h7 : ∀ h3, (⟨x.val + 1, h3⟩ : K) ≠ y := fun h3 h' ↦ h (congrArg Subtype.val h').symm
      split_ifs <;> simp [h6, h7]

theorem weighted_raise_single (K : Finset ℤ) (w : ℤ → ℂ) (x : K) :
    (weighted K w).raise (Finsupp.single x 1) =
      if h : x.val + 1 ∈ K then Finsupp.single ⟨x.val + 1, h⟩ (w x.val) else 0 := by
  change Finsupp.lsum ℂ _ _ = _
  rw [Finsupp.lsum_single]
  split_ifs <;> simp

/-- **The link variable has norm at most one if the weights do.** -/
theorem isContractive_weighted (K : Finset ℤ) {w : ℤ → ℂ} (hw : ∀ l ∈ K, ‖w l‖ ≤ 1) :
    (weighted K w).IsContractive := by
  refine ⟨fun x ↦ if x.val + 1 ∈ K then star (w x.val) * w x.val else 0, fun x ↦ ?_,
    Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_⟩
  · dsimp only
    split_ifs
    · rw [norm_mul, norm_star]
      have := hw x.val x.property
      nlinarith [norm_nonneg (w x.val)]
    · simp
  · simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, diagEnd_single,
      weighted_raise_single, mul_one]
    split_ifs with h
    · change Finsupp.lsum ℂ _ _ = _
      rw [Finsupp.lsum_single, dite_eq_left (by simp)]
      simp [mul_comm]
    · simp

/-- **The link of `U(1)` truncated to the fluxes `-f, …, f`**, with the link variable
`|l⟩ ↦ |l + 1⟩` for `l < f` and `|f⟩ ↦ 0`. Source: arXiv:1409.3085v2, lines 569–573. -/
def truncated (f : ℕ) : FluxLink ℂ (Finset.Icc (-f : ℤ) f) :=
  weighted _ fun _ ↦ 1

theorem isContractive_truncated (f : ℕ) : (truncated f).IsContractive :=
  isContractive_weighted _ fun _ _ ↦ by simp

theorem abs_flux_truncated_le (f : ℕ) (x : Finset.Icc (-f : ℤ) f) : |(truncated f).flux x| ≤ f :=
  abs_le.mpr (Finset.mem_Icc.mp x.property)

end FluxLink

end LGT
