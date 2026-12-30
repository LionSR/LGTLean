/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballRestComparison
import LGTLean.Models.YangMills.GlueballVacuumPhase
import LGTLean.Models.YangMills.GlueballRestVector
import LGTLean.Models.YangMills.TorusMassPair
import LGTLean.Reduction.BlochQuadraticMinimum

/-!
# Charge conjugation on the first glueball band

Charge conjugation acts on the wave function by complex conjugating
each link variable. The vacuum phase is one by continuation along
the real coupling interval. It follows that charge conjugation
permutes the translating basis by reversal of all orientations.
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

theorem IsLinkBasis.IsCovariantBand.exists_charge_phase (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a θ K g Ψ E Φ t lam)
    (hU : IsLinkBasis.IsFieldConjugation (Fin D → ZMod L) hb (specialUnitaryConj (Fin N)) U) :
    ∃ z : ℂ, U (Ψ 0) = z • Ψ 0 ∧ ∀ i, U (Φ i) = z • Φ (reverseOrientation L D i) := by
  have := isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ)
  have hs := hU.isEnergySymmetry continuous_specialUnitaryConj surjective_specialUnitaryConj
    isDualHom_specialUnitaryConj hT a (β := fun _ : PlaquetteIndex L D ↦ -(x : ℂ)) (by simp)
  obtain ⟨z, -, hz, hΦ, -⟩ := h.symmetry U (reverseOrientation L D) hs fun k w ↦
    hU.loopOperator continuous_specialUnitaryConj surjective_specialUnitaryConj
      isDualHom_specialUnitaryConj (k.1, k.2.1) k.2.2 w
  exact ⟨z, hz, hΦ⟩

/-- Charge conjugation fixes the vacuum and exchanges the two plaquette orientations. -/
theorem IsLinkBasis.IsCovariantBand.charge_eq_reverse (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a θ K g Ψ E Φ t lam)
    (hU : IsLinkBasis.IsFieldConjugation (Fin D → ZMod L) hb (specialUnitaryConj (Fin N)) U)
    (hN : 3 ≤ N) (hg : 0 < g) (ha : 0 < a) (h1 : K * (θ / a) ≤ 1 / 2)
    (h2 : K * θ ≤ 2 * a * fundamentalCasimir (Fin N))
    (H : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∃
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
      (E : Fin (m + 1) → ℝ)
      (Φ : (Fin D → ZMod L) × Directions D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
      (t : Matrix ((Fin D → ZMod L) × Directions D × Bool)
        ((Fin D → ZMod L) × Directions D × Bool) ℂ) (lam : (Fin D → ZMod L) → ℂ),
      hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -((s * x : ℝ) : ℂ)) a θ K g Ψ E Φ t lam) :
    U (Ψ 0) = Ψ 0 ∧ ∀ i, U (Φ i) = Φ (reverseOrientation L D i) := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨z, hz, hΦ⟩ := h.exists_charge_phase hT hU
  have he := h.phase_eq_one fundamentalCasimir_pos hg ha h1 h2
    (hU.inner continuous_specialUnitaryConj surjective_specialUnitaryConj)
    (hU.vacuum continuous_specialUnitaryConj surjective_specialUnitaryConj)
    (fun s hs₀ hs₁ ↦ ?_) hz
  · subst z
    simpa only [one_smul] using And.intro hz hΦ
  obtain ⟨Ψ', E', Φ', t', lam', h'⟩ := H s hs₀ hs₁
  obtain ⟨z', hz', -⟩ := h'.exists_charge_phase hT hU
  refine ⟨Ψ', E', Φ', t', lam', ?_, z', hz'⟩
  simpa only [Complex.ofReal_mul, mul_neg] using h'

omit [μ.IsMulLeftInvariant] in
theorem charge_restVector
    (hU : ∀ i, U (Φ i) = Φ (reverseOrientation L D i)) (N : ℕ) :
    U (restVector Φ fun q ↦ (lightSign N D q.2 : ℂ)) =
      (bandSign (lightParity N D) : ℂ) • restVector Φ (fun q ↦ (lightSign N D q.2 : ℂ)) := by
  refine map_restVector (reverseOrientation L D) hU ?_
  rintro ⟨x, p, b⟩
  change (lightSign N D b : ℂ) =
    (bandSign (lightParity N D) : ℂ) * (lightSign N D (!b) : ℂ)
  cases b <;> cases hp : lightParity N D <;> simp [lightSign, hp, bandSign]

/-- A normalized physical pair attaining the mass, at zero momentum
and with the prescribed charge conjugation eigenvalue for the excitation. -/
theorem IsLinkBasis.IsCovariantBand.exists_charge_pair (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a |x| K g Ψ E Φ t (fun _ ↦ 1))
    (hN : 3 ≤ N) (hD : 2 ≤ D) (hL : 5 ≤ L) (ha : 0 < a) (hx : x ≠ 0)
    (hx' : N = 3 → 0 < x) (hK : 0 < K) (hxa : |x| ≤ a)
    (hxb : |x| ≤ orientedRestScale N D K * a) (hg : 0 < g)
    (hsm : K * (|x| / a) * (4 * fundamentalCasimir (Fin N) + g) ≤ g / 2)
    (hsmall : 4 * (K * |x|) ≤ bandGap a (fundamentalCasimir (Fin N)) g)
    (hU : ∀ i, U (Φ i) = Φ (reverseOrientation L D i)) :
    ∃ (r : ℝ) (φ : ConfigL2 ((Fin D → ZMod L) × Fin D) κ), 0 < r ∧
      hb.IsTorusMassPair L D a (-(x : ℂ)) r (E 0) (Ψ 0) φ ∧
      (∀ w, relabelL2 (torusLinkShift w) (Ψ 0) = Ψ 0 ∧
        relabelL2 (torusLinkShift w) φ = φ) ∧
      U φ = (bandSign (lightParity N D) : ℂ) • φ := by
  classical
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  let q : Directions D := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.2 zero_lt_one⟩
  have : Nonempty (Directions D × Bool) := ⟨(q, false)⟩
  let s := fun i : Directions D × Bool ↦ lightSign N D i.2
  let v := fun i ↦ (s i : ℂ)
  have hv : v ≠ 0 := by
    intro he
    simpa [v, s, lightSign] using congrFun he (q, false)
  let W := restVector Φ v
  let z : ℂ := (‖W‖ : ℂ)⁻¹
  have hW : W ≠ 0 := restVector_ne_zero h.basis_orthonormal hv
  obtain ⟨e, he, hform⟩ := h.exists_oriented_rest hT hN hD hL ha hx hx' hK hxa hxb
  have hs : ∀ i, s i * s i = 1 := fun i ↦ lightSign_mul_self N D i.2
  have hc := (orientedLower_pos hN hD ha hx).le
  obtain ⟨hr, hmin⟩ := h.isLeast_of_signed_rest ha fundamentalCasimir_pos hg hsm hsmall
    hs hc he (f := fun k ↦ orientedLower N D a x * momentumWeight k)
    (fun k ↦ mul_nonneg hc (momentumWeight_nonneg k)) hform
  obtain ⟨hmem, ho⟩ := h.restVector_mem v
  refine ⟨e - E 0, z • W, hr, ⟨h.mem_invariantLinks 0, Submodule.smul_mem _ z hmem,
    h.orthonormal.norm_eq_one 0, ?_, ?_, h.eigen 0, ?_, hmin⟩, ?_, ?_⟩
  · rw [norm_smul]
    simp [z, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hW)]
  · rw [inner_smul_right, ho, mul_zero]
  · intro y
    have hh := energy_restVector h.basis_eigen h.shift_matrix (mulVec_of_signedMatrix hs he) y
    rw [add_sub_cancel, map_smul]
    change _ * (z * W y) + z * _ = _ * (z * W y)
    rw [mul_left_comm, ← mul_add, hh, mul_left_comm]
  · intro w
    refine ⟨by simpa only [one_smul] using h.shift_vacuum w, ?_⟩
    rw [map_smul, h.restVector_shift]
  rw [map_smul, charge_restVector hU N, smul_comm]

end LGT.YangMills
