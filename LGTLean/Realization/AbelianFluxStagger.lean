/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.AbelianFlux
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Int.Order.Units
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Sign changes of the fluxes on chosen links

A configuration of fluxes of an abelian gauge group on the links `E` is a function `l : E → Λ`,
and the wave functions of the gauge field are the finitely supported functions on the
configurations, `(E → Λ) →₀ 𝕜`, with the link operator of the link `e` raising `l e` by one
(`LGT.AbelianFlux.raise (Pi.single e 1)` for integer fluxes). A choice of sign `s e = ±1` on
every link relabels the configurations, `l ↦ (e ↦ s e • l e)`, and so the flux basis. This is the
relabelling of the canonical transformation of Zohar, Cirac and Reznik
(arXiv:1503.02312, `eq:cantrans`, lines 1849–1851), in which `s e = (-1)^{m+n}` for the link
leaving the vertex `(m, n)`: it turns the electric field `δ` of the atoms into the electric field
`E = s δ` of compact QED and the phase `θ` into `s θ`.

The relabelling is an involution of the flux basis, hence a linear involution of the wave
functions preserving the `ℓ²` pairing. Conjugation by it

* multiplies the argument of a diagonal operator by `s`: a function `f` of the fluxes becomes
  `f ∘ (s •)`; even functions of every flux, such as the electric energy `Σ_e l_e²`, are fixed;
* sends the raising operator by `u` to the raising operator by `s • u`; on one link, the link
  operator `U_e` goes to `U_e` if `s e = 1` and to `U_e† = lower` if `s e = -1`.

Nothing here refers to a lattice; the Gauss law and the plaquettes are in
`LGTLean.Examples.PenaltyPlaquetteCQED`.

## Main definitions

* `LGT.AbelianFlux.staggerFlux` — the relabelling `l ↦ (e ↦ s e • l e)` of the configurations.
* `LGT.AbelianFlux.stagger` — the induced linear equivalence of the wave functions.

## Main results

* `LGT.AbelianFlux.stagger_symm`, `LGT.AbelianFlux.stagger_stagger` — it is an involution.
* `LGT.AbelianFlux.sum_stagger_mul` — it preserves the `ℓ²` pairing.
* `LGT.AbelianFlux.conj_stagger_diagEnd` — conjugation of a diagonal operator.
* `LGT.AbelianFlux.conj_stagger_diagEnd_sum_of_even` — even functions of every flux are fixed.
* `LGT.AbelianFlux.conj_stagger_raise`, `LGT.AbelianFlux.conj_stagger_raise_single` —
  conjugation of the link operators.
-/

noncomputable section

namespace LGT

namespace AbelianFlux

variable {𝕜 : Type*} [CommRing 𝕜] {Λ : Type*} [AddCommGroup Λ] {E : Type*} (s : E → ℤˣ)

/-- A sign `±1` applied twice to a flux gives the flux back. -/
theorem units_smul_units_smul (u : ℤˣ) (x : Λ) : (u : ℤ) • (u : ℤ) • x = x := by
  rw [smul_smul, Int.units_coe_mul_self, one_smul]

/-- **The staggered relabelling of the fluxes**: `l ↦ (e ↦ s e • l e)` for signs `s e = ±1`.
Source: arXiv:1503.02312, `eq:cantrans` (lines 1849–1851), `E = (-1)^{m+n} δ`. -/
def staggerFlux : (E → Λ) ≃+ (E → Λ) where
  toFun l e := (s e : ℤ) • l e
  invFun l e := (s e : ℤ) • l e
  left_inv l := funext fun e ↦ units_smul_units_smul (s e) (l e)
  right_inv l := funext fun e ↦ units_smul_units_smul (s e) (l e)
  map_add' l l' := funext fun e ↦ smul_add _ (l e) (l' e)

@[simp]
theorem staggerFlux_apply (l : E → Λ) (e : E) : staggerFlux s l e = (s e : ℤ) • l e :=
  rfl

@[simp]
theorem staggerFlux_symm : (staggerFlux (Λ := Λ) s).symm = staggerFlux s :=
  rfl

@[simp]
theorem staggerFlux_staggerFlux (l : E → Λ) : staggerFlux s (staggerFlux s l) = l :=
  (staggerFlux s).symm_apply_apply l

theorem staggerFlux_single [DecidableEq E] (e : E) (x : Λ) :
    staggerFlux s (Pi.single e x) = Pi.single e ((s e : ℤ) • x) := by
  funext e'
  by_cases h : e' = e
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h]

variable (𝕜) in
/-- **The staggered relabelling of the flux basis**: `|l⟩ ↦ |s • l⟩`, a permutation of the flux
basis. Source: arXiv:1503.02312, `eq:cantrans` (lines 1849–1851). -/
def stagger : ((E → Λ) →₀ 𝕜) ≃ₗ[𝕜] ((E → Λ) →₀ 𝕜) :=
  Finsupp.domLCongr (staggerFlux (Λ := Λ) s).toEquiv

@[simp]
theorem stagger_single (l : E → Λ) (c : 𝕜) :
    stagger 𝕜 s (Finsupp.single l c) = Finsupp.single (staggerFlux s l) c :=
  Finsupp.domLCongr_single _ _ _

@[simp]
theorem stagger_apply (ψ : (E → Λ) →₀ 𝕜) (l : E → Λ) :
    stagger 𝕜 s ψ l = ψ (staggerFlux s l) :=
  rfl

/-- **The relabelling is an involution.** -/
@[simp]
theorem stagger_symm : (stagger 𝕜 (Λ := Λ) s).symm = stagger 𝕜 s :=
  LinearEquiv.ext fun _ ↦ rfl

@[simp]
theorem stagger_stagger (ψ : (E → Λ) →₀ 𝕜) : stagger 𝕜 s (stagger 𝕜 s ψ) = ψ := by
  conv_lhs => rw [← stagger_symm s]
  exact (stagger 𝕜 s).symm_apply_apply ψ

/-- Sums over the coefficients of a relabelled wave function. -/
theorem sum_stagger {M : Type*} [AddCommMonoid M] (ψ : (E → Λ) →₀ 𝕜) (h : (E → Λ) → 𝕜 → M) :
    (stagger 𝕜 s ψ).sum h = ψ.sum fun l c ↦ h (staggerFlux s l) c :=
  Finsupp.sum_equivMapDomain _ _ _

/-- **The relabelling preserves the `ℓ²` pairing** `⟨φ, ψ⟩ = Σ_l star (φ l) ψ l` of wave
functions: it is unitary. -/
theorem sum_stagger_mul [StarRing 𝕜] (φ ψ : (E → Λ) →₀ 𝕜) :
    (stagger 𝕜 s ψ).sum (fun l c ↦ star (stagger 𝕜 s φ l) * c) =
      ψ.sum fun l c ↦ star (φ l) * c := by
  rw [sum_stagger]
  simp

/-- **Conjugation of a diagonal operator**: a function `f` of the fluxes becomes
`f ∘ staggerFlux s`. -/
theorem conj_stagger_diagEnd (f : (E → Λ) → 𝕜) :
    (stagger 𝕜 s).conjAlgEquiv 𝕜 (diagEnd f) = diagEnd (f ∘ staggerFlux s) :=
  Finsupp.lhom_ext fun l c ↦ by
    simp only [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      stagger_symm, stagger_single, diagEnd_single, staggerFlux_staggerFlux, Function.comp_apply]

/-- A single sign `±1` acts on an even function as the identity. -/
theorem apply_units_smul_of_even {M : Type*} {g : Λ → M} (hg : ∀ x, g (-x) = g x) (u : ℤˣ)
    (x : Λ) : g ((u : ℤ) • x) = g x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [hg]

/-- **Even functions of every flux are fixed**: the conjugate of the diagonal operator of
`l ↦ Σ_e f e (l e)` is itself when every `f e` is even. For `f e x = x²` this is the electric
energy `Σ_e E_e²` of compact QED, the same in the variables `δ` of the atoms and `E = s δ`. -/
theorem conj_stagger_diagEnd_sum_of_even [Fintype E] (f : E → Λ → 𝕜)
    (hf : ∀ e x, f e (-x) = f e x) :
    (stagger 𝕜 s).conjAlgEquiv 𝕜 (diagEnd fun l ↦ ∑ e, f e (l e)) =
      diagEnd fun l ↦ ∑ e, f e (l e) := by
  rw [conj_stagger_diagEnd]
  congr 1
  funext l
  simp only [Function.comp_apply, staggerFlux_apply]
  exact Finset.sum_congr rfl fun e _ ↦ apply_units_smul_of_even (hf e) (s e) (l e)

/-- **Conjugation of the raising operator**: raising by `u` becomes raising by `s • u`. -/
theorem conj_stagger_raise (u : E → Λ) :
    (stagger 𝕜 s).conjAlgEquiv 𝕜 (raise u) = raise (staggerFlux s u) :=
  Finsupp.lhom_ext fun l c ↦ by
    simp only [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      stagger_symm, stagger_single, raise_single, map_add, staggerFlux_staggerFlux]

/-- **Conjugation of the lowering operator**: lowering by `u` becomes lowering by `s • u`. -/
theorem conj_stagger_lower (u : E → Λ) :
    (stagger 𝕜 s).conjAlgEquiv 𝕜 (lower u) = lower (staggerFlux s u) :=
  Finsupp.lhom_ext fun l c ↦ by
    simp only [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      stagger_symm, stagger_single, lower_single, map_sub, staggerFlux_staggerFlux]

/-- Raising by `-u` is lowering by `u`. -/
theorem raise_neg {X : Type*} [AddCommGroup X] (u : X) : raise (𝕜 := 𝕜) (-u) = lower u :=
  Finsupp.lhom_ext fun l c ↦ by
    simp only [raise_single, lower_single, sub_eq_add_neg]

/-- Raising operators compose by adding the shifts. -/
theorem raise_mul_raise {X : Type*} [AddCommGroup X] (u u' : X) :
    raise (𝕜 := 𝕜) u * raise u' = raise (u + u') :=
  Finsupp.lhom_ext fun l c ↦ by
    simp only [mul_apply_eq_comp, raise_single, add_assoc, add_comm u' u]

/-- Lowering by `u` is raising by `-u`. -/
theorem lower_eq_raise_neg {X : Type*} [AddCommGroup X] (u : X) :
    lower (𝕜 := 𝕜) u = raise (-u) :=
  (raise_neg u).symm

/-- **The link operator after the relabelling**: conjugation sends the link operator
`U_e = raise (Pi.single e 1)` of integer flux to `U_e` if `s e = 1` and to `U_e† = lower` if
`s e = -1`. Under `U = e^{-iθ}` this is `θ_e ↦ s e θ_e` of arXiv:1503.02312, `eq:cantrans`. -/
theorem conj_stagger_raise_single [DecidableEq E] (e : E) :
    (stagger 𝕜 s).conjAlgEquiv 𝕜 (raise (Pi.single e (1 : ℤ))) =
      if s e = 1 then raise (Pi.single e 1) else lower (Pi.single e 1) := by
  rw [conj_stagger_raise, staggerFlux_single]
  rcases Int.units_eq_one_or (s e) with h | h
  · simp [h]
  · rw [h, ← raise_neg, ← Pi.single_neg]
    simp

end AbelianFlux

end LGT

end
