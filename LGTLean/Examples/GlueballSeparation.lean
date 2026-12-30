/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballCharge
import LGTLean.Examples.GlueballSeparationScale
import LGTLean.Models.YangMills.GlueballRestLine

/-!
# Uniqueness and separation at the mass of a glueball

Take a physical mass pair with the vacuum in a covariant band. The
excitation belongs to the signed line at rest. The cost of another
orthogonal excitation is of order `x² / (a L²)`, while changing the
charge conjugation eigenvalue costs at least a constant times `x² / a`.
In each case the competing states must be orthogonal to the vacuum.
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
    {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
      T b ev o (fundamentalCasimir (Fin N))}
    {a x θ K g : ℝ} {m : ℕ}
    {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
    {Φ : (Fin D → ZMod L) × Directions D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {t : Matrix ((Fin D → ZMod L) × Directions D × Bool)
      ((Fin D → ZMod L) × Directions D × Bool) ℂ} {lam : (Fin D → ZMod L) → ℂ}

variable {U : ConfigL2 ((Fin D → ZMod L) × Fin D) κ →L[ℂ]
    ConfigL2 ((Fin D → ZMod L) × Fin D) κ}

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
      (bandSign (lightParity N D)) (b' / L ^ 2) b'
      (glueballSeparationUpper D * (x ^ 2 / a) / L ^ 2) := by
  classical
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  let q : Directions D := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.2 zero_lt_one⟩
  have : Nonempty (Directions D × Bool) := ⟨(q, false)⟩
  let ρ := Equiv.prodCongr (Equiv.refl (Directions D)) Equiv.boolNot
  let s := fun i : Directions D × Bool ↦ lightSign N D i.2
  have hs : ∀ i, s i * s i = 1 := fun i ↦ lightSign_mul_self N D i.2
  have hρ : Function.Involutive ρ := by
    rintro ⟨i, b⟩
    cases b <;> rfl
  have hsr : ∀ i, s i * bandSign (lightParity N D) = s (ρ i) := by
    rintro ⟨i, b⟩
    change lightSign N D b * _ = lightSign N D (!b)
    cases b <;> cases ht : lightParity N D <;> simp [lightSign, ht, bandSign]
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
    (Fintype.card_pos (α := Directions D × Bool))
  rw [add_sub_cancel]
  exact h.torus_excitation_bounds q.val.1 hu ρ hρ (fun y i ↦ hU (y, i)) hs
    (bandSign_mul_self _) hsr hδ.le hform hz hφ (sub_pos.mp hr) hp h₁ h₂ h₃ h₄
    ((add_le_add_right h₅ e).trans hmargin) h₆

end LGT.YangMills
