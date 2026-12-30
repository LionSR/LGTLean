/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballGapThree
import LGTLean.Examples.GlueballRestMinimumThree
import LGTLean.Models.YangMills.GlueballRestLimit
import LGTLean.Models.YangMills.GlueballVacuumPhase
import LGTLean.Reduction.BlochQuadraticMinimum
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

The mass is attained at zero momentum. The least Bloch energy
increases by an amount comparable with `(x²/a) ∑ μ, (1 - cos k_μ)`
at every real momentum. Near zero it is a simple root, separated
from the other roots by a positive multiple of `x²/a`.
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

/-- A bound on the coupling ratio sufficient for the cubic
remainder to preserve the lower bound above rest. -/
theorem rest_small_three {D : ℕ} {a x K : ℝ} (ha : 0 < a) (hx : 0 < x)
    (hK : 0 < K) (h : x ≤ (576 * neighbourConstantThree D * (tailConstant D + 1) * K)⁻¹ * a) :
    576 * neighbourConstantThree D * (tailConstant D + 1) * (K * (x ^ 3 / a ^ 2)) ≤ x ^ 2 / a := by
  have hc : 0 < neighbourConstantThree D := lt_of_lt_of_le zero_lt_one
    (one_le_neighbourConstantThree D)
  have ht := tailConstant_nonneg D
  rw [le_inv_mul_iff₀ (by positivity)] at h
  field_simp
  linarith only [h]

private theorem tail_pos (D : ℕ) : 0 < tailConstant D := by
  have h : ∀ c : ℝ, 0 < c → 0 < distanceSum D c := fun _ hc ↦
    (summable_distanceSum D hc).tsum_pos (fun r ↦ by positivity) 0 (by simp)
  have h1 := h (1 / 4) (by norm_num)
  have h2 := h (1 / 4 / 2) (by norm_num)
  rw [tailConstant]
  positivity

/-- **The infinite-volume SU(3) mass is the energy of a glueball at rest.**
In dimension at least two, at fixed lattice spacing and sufficiently small positive
`x/a`, the least eigenvalue `F k` of the limiting Bloch matrix is in the physical spectrum.
Its minimum `r` is the mass gap and is attained precisely at reciprocal lattice vectors.
The tori realizing this limit have translation-invariant vacua. The Bloch energies exhaust
the nonzero spectrum below the threshold `a (4 c + g/2)`, where `c` is the fundamental Casimir.
The estimates in `HasQuadraticMinimum` give two-sided bounds for `F k - r` and a simple
lowest root near zero. They concern the eigenvalues of the Bloch matrices. They do not
assert that the infinite Hamiltonian has a normalizable eigenvector of energy `r`. -/
theorem exists_glueball_mass_at_rest_three [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] (μ : Measure (specialUnitaryGroup (Fin 3) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 3) ℂ) d)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 3))} (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 3)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 3))),
      IsIrrepBasis R b ∧ ∃ x₀ B K g : ℝ, 0 < x₀ ∧ 0 < B ∧ 0 < K ∧ 0 < g ∧
      ∀ {a x : ℝ}, 0 < a → 0 < x → x ≤ x₀ * a →
        ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin 3)) D
          (fundamentalCasimir (Fin 3)) a (-(x : ℂ)) (1 / 2)) (r : ℝ) (u : ℕ → ℝ)
          (M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ)
          (F : (Fin D → ℝ) → ℝ),
          hb.IsInfiniteBlochMatrix Prod.fst Prod.snd (-(x : ℂ)) a x K g (blochConstant K D) M ∧
          (∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
            (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
            (E : Fin (m + 1) → ℝ)
            (Φ : (Fin D → ZMod L) × Directions D × Bool →
              ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
            (t : Matrix ((Fin D → ZMod L) × Directions D × Bool)
              ((Fin D → ZMod L) × Directions D × Bool) ℂ),
            hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a x K g Ψ E Φ t (fun _ ↦ 1)) ∧
          HasQuadraticMinimum M F (x ^ 2 / a / (576 * neighbourConstantThree D))
            (x ^ 2 / a * (2 * tailConstant D)) ∧ F 0 = r ∧
          (∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ),
            z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator) ∧
          (∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), z.im = 0 ∧
            ‖z - ((4 * a * fundamentalCasimir (Fin 3) : ℝ) : ℂ)‖ ≤
              a * min (min 1 (fundamentalCasimir (Fin 3))) (g / 4)) ∧
          (∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator,
            z = 0 ∨ (∃ k : Fin D → ℝ, z ∈ spectrum ℂ (M fun μ ↦ k μ)) ∨
              ∃ e : ℝ, z = e ∧ a * (4 * fundamentalCasimir (Fin 3) + g / 2) ≤ e) ∧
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
  let A := 576 * neighbourConstantThree D * (tailConstant D + 1) * K
  have hA : 0 < A := by
    have hc' : 0 < neighbourConstantThree D :=
      zero_lt_one.trans_le (one_le_neighbourConstantThree D)
    have ht := tail_pos D
    unfold A
    positivity
  refine ⟨b, C, o, hb, hR, min (min (min x₁ y) (min y' 1)) A⁻¹, B, K, g,
    by positivity, by unfold B; positivity, hK, hg, ?_⟩
  intro a x ha hx hxb
  rw [min_mul_of_nonneg _ _ ha.le, le_min_iff] at hxb
  obtain ⟨hxa, hxband⟩ := hxb
  simp only [min_mul_of_nonneg _ _ ha.le, one_mul, le_min_iff] at hxa
  have hβ : ‖-(x : ℂ)‖ ≤ x := by simp [abs_of_pos hx]
  obtain ⟨M, hM, hN₀, hs, hspec, hout⟩ := Hx ha hx hxa.1.1 hβ
  obtain ⟨-, hsm, hsmall, -, -⟩ := Hy' ha hx hxa.2.1 hβ
  have hKx : K * x < 4 * a * fundamentalCasimir (Fin 3) := by
    have h1 : bandGap a (fundamentalCasimir (Fin 3)) g ≤ a * (4 * fundamentalCasimir (Fin 3)) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le
    linarith [mul_pos hK hx]
  let q : Directions D := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.2 zero_lt_one⟩
  have : Nonempty (Directions D × Bool) := ⟨(q, false)⟩
  have hax : x ≤ x₀ * a := hxa.1.1.trans (mul_le_mul_of_nonneg_right hx₁₀ ha.le)
  have hK₁ : K * (x / a) ≤ 1 / 2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 4 * fundamentalCasimir (Fin 3) + g)
    linarith only [hsm, hc]
  have hK₂ : K * x ≤ 2 * a * fundamentalCasimir (Fin 3) := by
    have h1 : bandGap a (fundamentalCasimir (Fin 3)) g ≤ a * (4 * fundamentalCasimir (Fin 3)) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le
    linarith only [hsmall, h1, mul_pos ha hc]
  have hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
    (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
    (E : Fin (m + 1) → ℝ)
    (Φ : (Fin D → ZMod L) × Directions D × Bool →
      ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
    (t : Matrix ((Fin D → ZMod L) × Directions D × Bool)
      ((Fin D → ZMod L) × Directions D × Bool) ℂ),
    hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a x K g Ψ E Φ t (fun _ ↦ 1) := by
    intro L _ hL
    obtain ⟨Ψ₁, E₁, Φ₁, t₁, lam₁, h₁⟩ := H (β := fun _ ↦ -(x : ℂ)) hL ha hx hax
      (fun _ ↦ hβ) rfl
    have hp : lam₁ = fun _ ↦ 1 := by
      funext v
      refine h₁.shift_phase_eq_one hc hg ha hK₁ hK₂ (fun s hs₀ hs₁ ↦ ?_) v
      refine H hL ha hx hax (fun _ ↦ ?_) rfl
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs₀]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs₁).trans hβ
    exact ⟨_, Ψ₁, E₁, Φ₁, t₁, hp ▸ h₁⟩
  choose m Ψ E Φ t h using fun i : ℕ ↦ hband (i + 5) (by omega)
  choose k hk hle hmin htop htor using fun i ↦
    (h i).exists_isTorusMass ha hc hg hsm hsmall
  let u := fun i ↦ E i (k i) - E i 0
  obtain ⟨r, hr, hm, hleast, hrest, hu⟩ := hM.exists_tendsto_mass hR hT
    (tendsto_add_atTop_nat 5) (fun i ↦ by omega) h hs hg hsm hKx hspec hmin htop
  have herr : ∀ i, |u i - massThree D a x| ≤ B * (x ^ 3 / a ^ 2) := by
    intro i
    obtain ⟨Ψ', E', Φ', t', h'⟩ := H' (L := i + 5) (by omega) ha hx hxa.1.2 (fun _ ↦ hβ) rfl
    exact ((h i).mass_three h' hD (by omega) ha hx hxa.2.2 hK' hg' hg hsm hsmall
      (hk i) (hle i)).trans_eq (by unfold B; ring)
  have hxk := rest_small_three ha hx hK hxband
  let c₁ := x ^ 2 / a / (576 * neighbourConstantThree D)
  let c₂ := x ^ 2 / a * (2 * tailConstant D)
  have hc₁ : 0 < c₁ := by
    have hc' : 0 < neighbourConstantThree D := zero_lt_one.trans_le (one_le_neighbourConstantThree D)
    unfold c₁
    positivity
  have hc₂ : 0 < c₂ := by
    have ht := tail_pos D
    unfold c₂
    positivity
  obtain ⟨r', hbnd⟩ := hM.exists_rest_bounds (δ := c₁)
    (continuous_const.mul continuous_momentumWeight :
      Continuous fun k : Fin D → ℝ ↦ c₁ * momentumWeight k)
    (continuous_const.mul continuous_momentumWeight :
      Continuous fun k : Fin D → ℝ ↦ c₂ * momentumWeight k) fun L _ hL ↦ by
      obtain ⟨m₁, Ψ₁, E₁, Φ₁, t₁, h₁⟩ := hband L hL
      obtain ⟨e, he, hform⟩ := h₁.exists_form_bounds_three hT hL ha hx.le hxa.2.2 hK.le hxk
      refine ⟨m₁, Ψ₁, E₁, Φ₁, t₁, _, e, h₁, he, fun k hk ↦ ?_⟩
      exact ⟨(hform k hk).1, (hform k hk).2⟩
  obtain ⟨F, -, hF⟩ := exists_quadraticMinimum hc₁ hc₂ hbnd
  have hF0 : 0 < F 0 := by
    have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans (hN₀ 0 _ (hF.mem 0)).2)
    rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at h1
    have h2 := mul_le_mul_of_nonneg_left
      ((min_le_left (min 1 (fundamentalCasimir (Fin 3))) (g / 4)).trans (min_le_right _ _)) ha.le
    linarith only [h1, h2, mul_pos ha hc]
  have hrF : F 0 = r := by
    obtain ⟨p, hp⟩ := hrest
    refine le_antisymm ((hF.min p).trans (by simpa using (hF.least p _ hp).2)) ?_
    rcases hleast _ (hspec 0 _ (hF.mem 0)) with h0 | h0
    · exact (hF0.ne' (Complex.ofReal_eq_zero.1 h0)).elim
    · simpa using h0.2
  exact ⟨hs, r, u, M, F, hM, hband, hF, hrF, hspec, hN₀, hout, hr, hm, hleast, htor, hu, herr,
    le_of_tendsto ((hu.sub_const _).abs) (Eventually.of_forall herr)⟩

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
  obtain ⟨b, C, o, hb, hR, x₀, B, K, g, hx₀, hB, -, -, H⟩ :=
    exists_glueball_mass_at_rest_three μ R hT hD
  refine ⟨b, C, o, hb, hR, x₀, B, hx₀, hB, fun ha hx hxa ↦ ?_⟩
  obtain ⟨hs, r, u, M, F, -, -, -, -, -, -, -, h⟩ := H ha hx hxa
  exact ⟨hs, r, u, h⟩

end LGT.YangMills
