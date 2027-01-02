/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballCharge
import LGTLean.Examples.GlueballSeparationScale
import LGTLean.Models.YangMills.GlueballRestLine

/-!
# The lightest glueball on a torus is unique, and the next energies

Let `H = a ∑_e E_e² - x ∑_p (tr U_p + h.c.)` be the Kogut–Susskind Hamiltonian of pure `SU(N)`
gauge theory on the torus `(ℤ/L)^D`, acting on gauge-invariant states. Its first band consists of
the states near the electric energy `4 a C_F` of one plaquette loop above the vacuum,
`C_F = (N² - 1) / (2 N)`. `IsLinkBasis.IsCovariantBand` (in
`LGTLean/Models/YangMills/GlueballDispersion.lean`) contains the vacuum `Ψ 0`, the other
eigenstates `Ψ k` of the band with energies `E k`, an orthonormal basis `Φ (z, q)` of their span
which the translations permute up to a phase, and the matrix `t` of `H` in this basis; `z` is a
site and `q` a coordinate plane with an orientation. The constants `K` and `g` control the error
terms and the gap above the band. Charge conjugation `U` exchanges the basis vectors with opposite
orientations.

Let `N ≥ 3`, `D ≥ 2`, `L ≥ 5`, `x ≠ 0`, `x > 0` if `N = 3`, and let `|x| / a` be small. Let `φ` be
a normalized gauge-invariant eigenstate orthogonal to the vacuum with the least energy
`e = E 0 + r`. Then, with positive constants `c`, `C` independent of `L`:

* a state orthogonal to the vacuum and to `φ` has at least the energy `e + c x² / (a L²)`, so `φ`
  is unique up to a phase;
* some eigenstate orthogonal to both has an energy at most `e + C x² / (a L²)`;
* a state orthogonal to the vacuum whose parity under `U` is opposite to that of `φ` has at least
  the energy `e + c x² / a`.

The states in these statements are all gauge-invariant states in the domain of `H`, and not only
those of the band.

## Main results

* `LGT.YangMills.IsLinkBasis.IsCovariantBand.glueball_separation`, in terms of
  `IsLinkBasis.HasTorusExcitationBounds`.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {L D : ℕ} [NeZero L]

variable {N : ℕ} [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {T : ι' → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type*}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem
      T b ev o (fundamentalCasimir (Fin N))}
    {a x θ K g : ℝ} {m : ℕ}
    {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
    {Φ : (Fin D → ZMod L) × Plane D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {t : Matrix ((Fin D → ZMod L) × Plane D × Bool)
      ((Fin D → ZMod L) × Plane D × Bool) ℂ} {lam : (Fin D → ZMod L) → ℂ}

variable {U : ConfigL2 ((Fin D → ZMod L) × Fin D) κ →L[ℂ]
    ConfigL2 ((Fin D → ZMod L) × Fin D) κ}

/-- Let `N ≥ 3`, `D ≥ 2`, `L ≥ 5`, `x ≠ 0`, `x > 0` if `N = 3`, and let `|x| / a` be small as
stated. Let `φ` attain the mass gap `r` above the vacuum `Ψ 0`, and let
`b' = glueballSeparationConstant N D g · x² / a`. Every state orthogonal to `Ψ 0` and `φ` has an
energy at least `E 0 + r + b' / L²`, and one eigenstate has at most
`E 0 + r + glueballSeparationUpper D · x² / (a L²)`. Every state orthogonal to `Ψ 0` with parity
opposite to `lightParity N D` has an energy at least `E 0 + r + b'`. -/
theorem IsLinkBasis.IsCovariantBand.glueball_separation (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a |x| K g Ψ E Φ t (fun _ ↦ 1))
    (hN : 3 ≤ N) (hD : 2 ≤ D) (hL : 5 ≤ L) (ha : 0 < a) (hx : x ≠ 0)
    (hx' : N = 3 → 0 < x) (hK : 0 < K) (hxa : |x| ≤ a)
    (hxb : |x| ≤ orientedRestScale N D K * a) (hg : 0 < g)
    (hsm : K * (|x| / a) * (4 * fundamentalCasimir (Fin N) + g) ≤ g / 2)
    (hsmall : 4 * (K * |x|) ≤ bandGap a (fundamentalCasimir (Fin N)) g)
    (hC : IsLinkBasis.IsFieldConjugation (Fin D → ZMod L) hb (specialUnitaryConj (Fin N)) U)
    (hU : ∀ i, U (Φ i) = Φ (reverseOrientation L D i))
    {r : ℝ} {φ : ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    (hp : hb.IsTorusMassPair L D a (-(x : ℂ)) r (E 0) (Ψ 0) φ) :
    let b' := glueballSeparationConstant N D g * (x ^ 2 / a)
    hb.HasTorusExcitationBounds L D a (-(x : ℂ)) (E 0 + r) (Ψ 0) φ U
      (oddSign (lightParity N D)) (b' / L ^ 2) b'
      (glueballSeparationUpper D * (x ^ 2 / a) / L ^ 2) := by
  classical
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  let q : Plane D := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.2 zero_lt_one⟩
  have : Nonempty (Plane D × Bool) := ⟨(q, false)⟩
  let ρ := Equiv.prodCongr (Equiv.refl (Plane D)) Equiv.boolNot
  let s := fun i : Plane D × Bool ↦ lightSign N D i.2
  have hs : ∀ i, s i * s i = 1 := fun i ↦ lightSign_mul_self N D i.2
  have hρ : Function.Involutive ρ := by
    rintro ⟨i, b⟩
    cases b <;> rfl
  have hsr : ∀ i, s i * oddSign (lightParity N D) = s (ρ i) := by
    rintro ⟨i, b⟩
    change lightSign N D b * _ = lightSign N D (!b)
    cases b <;> cases ht : lightParity N D <;> simp [lightSign, ht, oddSign]
  have := isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ)
  have hu := hC.isEnergySymmetry continuous_specialUnitaryConj surjective_specialUnitaryConj
    isDualHom_specialUnitaryConj hT a (β := fun _ : PlaquetteIndex L D ↦ -(x : ℂ)) (by simp)
  have hδ := orientedLower_pos hN hD ha hx
  obtain ⟨e, he, hform⟩ := h.exists_oriented_rest hT hN hD hL ha hx hx' hK hxa hxb
  obtain ⟨hr, hmin⟩ := h.isLeast_of_signed_rest ha fundamentalCasimir_pos hg hsm hsmall
    hs hδ.le he (f := fun k ↦ orientedLower N D a x * momentumWeight k)
    (fun k ↦ mul_nonneg hδ.le (momentumWeight_nonneg k)) hform
  have hrel : e - E 0 = r := hmin.unique hp.2.2.2.2.2.2.2
  rw [← hrel] at hp ⊢
  have hmargin := h.mass_margin ha fundamentalCasimir_pos hg hsm hsmall hp
  have hγ := (lt_add_of_pos_right e (by positivity : 0 < a * g / 4)).trans_le hmargin
  have hL' : 2 ≤ L := by omega
  obtain ⟨z, hz, hφ⟩ := h.eq_smul_restVector hL' hs hδ he hform hγ hp
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := glueball_separation_scale hN hD hL' ha hx hg hxa
    (Fintype.card_pos (α := Plane D × Bool))
  rw [add_sub_cancel]
  exact h.torus_excitation_bounds q.val.1 hu ρ hρ (fun y i ↦ hU (y, i)) hs
    (oddSign_mul_self _) hsr hδ.le hform hz hφ (sub_pos.mp hr) hp h₁ h₂ h₃ h₄
    ((add_le_add_right h₅ e).trans hmargin) h₆

end LGT.YangMills
