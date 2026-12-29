/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballGapThree
import LGTLean.Examples.GlueballDispersion
import LGTLean.Models.YangMills.GlueballTorusMass
import LGTLean.Models.YangMills.GlueballMassLimit

/-!
# The mass gap of SU(3) in infinite volume through second order

For small positive `x/a` the finite-volume masses at magnetic
coefficient `-x` converge to the least nonzero point in the spectrum
of the generator on the gauge-invariant sector. The second order
formula for the torus thus holds on the infinite lattice, with the
same cubic remainder.
-/

open Filter Topology
open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

section Comparison

variable [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 3) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 3))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 3)))} {ev : κ → ℝ} {o : κ}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
    T b ev o (fundamentalCasimir (Fin 3))}
  {L D : ℕ} [NeZero L]
  {a x K g K' g' : ℝ} {m n : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : (Fin D → ZMod L) × Directions D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t : Matrix ((Fin D → ZMod L) × Directions D × Bool)
    ((Fin D → ZMod L) × Directions D × Bool) ℂ} {lam : (Fin D → ZMod L) → ℂ}
  {Ψ' : Fin (n + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E' : Fin (n + 1) → ℝ}
  {Φ' : PlaquetteIndex L D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t' : Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ}

omit [μ.IsMulLeftInvariant] in
/-- The basis used for translation covariance need not be the same as
the one used to compute the matrix elements through second order.
Compare the two lowest energies in the two descriptions. -/
theorem IsLinkBasis.IsCovariantBand.mass_three
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a x K g Ψ E Φ t lam)
    (h' : hb.IsGlueballBandThree (fun _ ↦ -(x : ℂ)) a x K' g' Ψ' E' Φ' t')
    (hD : 2 ≤ D) (hL : 5 ≤ L) (ha : 0 < a) (hx : 0 < x) (hxa : x ≤ a)
    (hK' : 0 < K') (hg' : g' ≤ 2 / 3) (hg : 0 < g)
    (hsm : K * (x / a) * (4 * fundamentalCasimir (Fin 3) + g) ≤ g / 2)
    (hsmall : 4 * (K * x) ≤ bandGap a (fundamentalCasimir (Fin 3)) g)
    {k : Fin (m + 1)} (hk : k ≠ 0) (hle : ∀ j, j ≠ 0 → E k ≤ E j) :
    |E k - E 0 - massThree D a x| ≤
      K' * (x ^ 3 / a ^ 2) * plaquetteSum D (Fintype.card (Directions D × Bool)) := by
  obtain ⟨l, hl, hle', hmass⟩ := h'.minimum_three hD hL ha hx.le hxa hK' hx
  have hc : 0 < fundamentalCasimir (Fin 3) := by norm_num [fundamentalCasimir]
  obtain ⟨h0, hk'⟩ := h.isolatedOnLinks.compare_minima h'.isolated
    (isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _)
    (fun j hj ↦ (h.window ha hc hg hsm hsmall hj).1)
    (fun j hj ↦ (h'.window ha hg' hj).1) hk hl (h.window ha hc hg hsm hsmall hk).2
    (h'.window ha hg' hl).2 hle hle'
  rw [h0, hk']
  exact hmass

end Comparison

/-- **The SU(3) mass through second order in infinite volume.**
Take the magnetic coefficient of each trace and its conjugate to be
`-x`. On the infinite lattice the least nonzero spectral point of the
generator on the gauge-invariant sector is the limit of the masses
on tori of sides `5, 6, …`. With the same constants on these tori and
in the limit, the error from `massThree D a x` is at most `B x³/a²`.
This is a strong-coupling statement at fixed lattice spacing. -/
theorem exists_glueball_mass_three [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] (μ : Measure (specialUnitaryGroup (Fin 3) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 3) ℂ) d)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 3))} (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 3)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 3))),
      IsIrrepBasis R b ∧ ∃ x₀ B : ℝ, 0 < x₀ ∧ 0 < B ∧
      ∀ {a x : ℝ}, 0 < a → 0 < x → x ≤ x₀ * a →
        ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin 3)) D
          (fundamentalCasimir (Fin 3)) a (-(x : ℂ)) (1 / 2)) (r : ℝ) (u : ℕ → ℝ),
          0 < r ∧ (r : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator ∧
          (∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator, z = 0 ∨ z.im = 0 ∧ r ≤ z.re) ∧
          (∀ i, hb.IsTorusMass (i + 5) D a (-(x : ℂ)) (u i)) ∧ Tendsto u atTop (𝓝 r) ∧
          (∀ i, |u i - massThree D a x| ≤ B * (x ^ 3 / a ^ 2)) ∧
          |r - massThree D a x| ≤ B * (x ^ 3 / a ^ 2) := by
  classical
  obtain ⟨b, C, l, o, hR, hb, hl⟩ := exists_isLinkBasis_irrep μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R hT
      (hasLinkGap_specialUnitary hT)
  obtain ⟨y, K', g', hy, hK', -, hg', H'⟩ := exists_isGlueballBandThree hT hR hb hl D
  have hN := one_le_plaquetteSum D (Fintype.card (Directions D × Bool))
  obtain ⟨x₀, K, g, hx₀, hK, hg, H⟩ := exists_isCovariantBand_bool le_rfl hT hR hb hl D
  have hc : 0 < fundamentalCasimir (Fin 3) := by norm_num [fundamentalCasimir]
  have hbl : 0 < blochConstant K D := by
    have h1 : 0 < distanceSum D (1 / 8) :=
      (summable_distanceSum D (by norm_num)).tsum_pos (fun r ↦ by positivity) 0 (by simp)
    rw [blochConstant]
    positivity
  obtain ⟨y', hy', Hy'⟩ := exists_coupling_bound (Fintype.card (Fin 3)) D
    (Fintype.card (Directions D × Bool)) hc hK hbl hg le_rfl
  obtain ⟨x₁, hx₁, hx₁₀, Hx⟩ := exists_infinite_spectrum (hb := hb) (Q := Directions D × Bool)
    (dir := Prod.fst) (ori := Prod.snd) hR hT hc hx₀ hK hg
      fun {β a θ} ha hθ hθx hβ L _ hL ↦
        ⟨_, H (β := fun _ ↦ β) hL ha hθ hθx (fun _ ↦ hβ) rfl⟩
  let B := K' * plaquetteSum D (Fintype.card (Directions D × Bool))
  refine ⟨b, C, o, hb, hR, min (min x₁ y) (min y' 1), B, by positivity, by unfold B; positivity, ?_⟩
  intro a x ha hx hxa
  simp only [min_mul_of_nonneg _ _ ha.le, one_mul, le_min_iff] at hxa
  have hβ : ‖-(x : ℂ)‖ ≤ x := by simp [abs_of_pos hx]
  obtain ⟨M, hM, -, hs, hspec, -⟩ := Hx ha hx hxa.1.1 hβ
  obtain ⟨-, hsm, hsmall, -, -⟩ := Hy' ha hx hxa.2.1 hβ
  have hKx : K * x < 4 * a * fundamentalCasimir (Fin 3) := by
    have h1 : bandGap a (fundamentalCasimir (Fin 3)) g ≤ a * (4 * fundamentalCasimir (Fin 3)) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le
    linarith [mul_pos hK hx]
  let q : Directions D := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.2 zero_lt_one⟩
  have : Nonempty (Directions D × Bool) := ⟨(q, false)⟩
  choose Ψ E Φ t lam h using fun i : ℕ ↦ H (L := i + 5) (β := fun _ ↦ -(x : ℂ))
    (by omega) ha hx (hxa.1.1.trans (mul_le_mul_of_nonneg_right hx₁₀ ha.le)) (fun _ ↦ hβ) rfl
  choose k hk hle hmin htop htor using fun i ↦
    (h i).exists_isTorusMass ha hc hg hsm hsmall
  let u := fun i ↦ E i (k i) - E i 0
  obtain ⟨r, hr, hm, hleast, -, hu⟩ := hM.exists_tendsto_mass hR hT
    (tendsto_add_atTop_nat 5) (fun i ↦ by omega) h hs hg hsm hKx hspec hmin htop
  have herr : ∀ i, |u i - massThree D a x| ≤ B * (x ^ 3 / a ^ 2) := by
    intro i
    obtain ⟨Ψ', E', Φ', t', h'⟩ := H' (L := i + 5) (by omega) ha hx hxa.1.2 (fun _ ↦ hβ) rfl
    exact ((h i).mass_three h' hD (by omega) ha hx hxa.2.2 hK' hg' hg hsm hsmall
      (hk i) (hle i)).trans_eq (by unfold B; ring)
  exact ⟨hs, r, u, hr, hm, hleast, htor, hu, herr,
    le_of_tendsto ((hu.sub_const _).abs) (Eventually.of_forall herr)⟩

end LGT.YangMills
