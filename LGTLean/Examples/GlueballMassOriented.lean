/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballRestComparison
import LGTLean.Models.YangMills.GlueballRestLimit
import LGTLean.Models.YangMills.GlueballVacuumPhase
import LGTLean.Reduction.BlochQuadraticMinimum
import LGTLean.Examples.GlueballDispersion
import LGTLean.Models.YangMills.GlueballMassLimit

/-!
# The infinite-volume mass is the energy of a glueball at rest, for `N ≥ 3`

Let `H = a ∑_e E_e² - x ∑_p (tr U_p + h.c.)` be the Kogut–Susskind Hamiltonian of pure `SU(N)`
gauge theory on `ℤ^D`, with `a > 0` and `x` real, in the gauge-invariant sector of the Hilbert
space of the vacuum (`hb.gaugeInvariantFlow`; the vacuum has energy `0`). For small `|x| / a` the
energies near `4 a C_F`, the electric energy of one plaquette loop with `C_F = (N² - 1) / (2 N)`,
form the first band: at real momentum `k` they are the `D (D - 1)` eigenvalues of a matrix `M(k)`
whose indices are the coordinate planes with an orientation (`IsLinkBasis.IsInfiniteBlochMatrix`).

Let `N ≥ 3`, `D ≥ 2` and `0 < |x| ≤ x₀ a`, with `x > 0` if `N = 3`. Let `F(k)` be the least
eigenvalue of `M(k)`. Then `r = F(0)` is the mass gap, that is, the least nonzero point of the
spectrum of `H`, and

    c₁ ∑_μ (1 - cos k_μ) ≤ F(k) - F(0) ≤ c₂ ∑_μ (1 - cos k_μ),    c₁, c₂ of order x² / a.

So the minimum is attained at momentum `0` only, up to `2 π ℤ^D`, and there the eigenvalue is
simple. The mass gaps of the tori of side `L ≥ 5` converge to `r`, and all of them differ from the
explicit second-order expression `orientedMass N D a x` by at most `B |x|³ / a²`. No normalizable
eigenstate with energy `r` is asserted. The lattice spacing is fixed, and there is no cutoff on
the electric energy.

## Main results

* `LGT.YangMills.exists_oriented_mass_at_rest`: the theorem above.
* `LGT.YangMills.exists_glueball_mass`: for `N ≥ 4`, the gap and its expansion only.
-/

open Filter Topology
open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

private theorem tail_pos (D : ℕ) : 0 < tailConstant D := by
  have h : ∀ c : ℝ, 0 < c → 0 < distanceSum D c := fun _ hc ↦
    (summable_distanceSum D hc).tsum_pos (fun r ↦ by positivity) 0 (by simp)
  have h1 := h (1 / 4) (by norm_num)
  have h2 := h (1 / 4 / 2) (by norm_num)
  rw [tailConstant]
  positivity

/-- **The infinite-volume mass is the energy of a glueball at rest.** Let `N ≥ 3`, `D ≥ 2` and
`0 < |x| ≤ x₀ a`, with `x > 0` if `N = 3`. The least eigenvalue `F(k)` of the band matrix `M(k)` has
a quadratic minimum at `k = 0` (`HasQuadraticMinimum`), with constants of order `x² / a`. The value
`r = F(0) > 0` is the least nonzero point of the gauge-invariant spectrum; the spectrum outside of
the band and `0` lies above `a (4 C_F + g / 2)`. The mass gaps `u i` of the tori of side `i + 5`
converge to `r`, and `r` and all `u i` differ from `orientedMass N D a x` by at most `B |x|³ / a²`.
-/
theorem exists_oriented_mass_at_rest {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))),
      IsIrrepBasis R b ∧ ∃ x₀ B K g : ℝ, 0 < x₀ ∧ 0 < B ∧ 0 < K ∧ 0 < g ∧
      ∀ {a x : ℝ}, 0 < a → x ≠ 0 → (N = 3 → 0 < x) → |x| ≤ x₀ * a →
        ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin N)) D
          (fundamentalCasimir (Fin N)) a (-(x : ℂ)) (1 / 2)) (r : ℝ) (u : ℕ → ℝ)
          (M : (Fin D → ℂ) → Matrix (Plane D × Bool) (Plane D × Bool) ℂ)
          (F : (Fin D → ℝ) → ℝ),
          hb.IsInfiniteBlochMatrix Prod.fst Prod.snd (-(x : ℂ)) a |x| K g (blochConstant K D) M ∧
          (∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
            (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
            (E : Fin (m + 1) → ℝ)
            (Φ : (Fin D → ZMod L) × Plane D × Bool →
              ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
            (t : Matrix ((Fin D → ZMod L) × Plane D × Bool)
              ((Fin D → ZMod L) × Plane D × Bool) ℂ),
            hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a |x| K g Ψ E Φ t (fun _ ↦ 1)) ∧
          HasQuadraticMinimum M F (orientedLower N D a x)
            (x ^ 2 / a * (2 * tailConstant D)) ∧ F 0 = r ∧
          (∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ),
            z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator) ∧
          (∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), z.im = 0 ∧
            ‖z - ((4 * a * fundamentalCasimir (Fin N) : ℝ) : ℂ)‖ ≤
              a * min (min 1 (fundamentalCasimir (Fin N))) (g / 4)) ∧
          (∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator,
            z = 0 ∨ (∃ k : Fin D → ℝ, z ∈ spectrum ℂ (M fun μ ↦ k μ)) ∨
              ∃ e : ℝ, z = e ∧ a * (4 * fundamentalCasimir (Fin N) + g / 2) ≤ e) ∧
          0 < r ∧ (r : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator ∧
          (∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator, z = 0 ∨ z.im = 0 ∧ r ≤ z.re) ∧
          (∀ i, hb.IsTorusMass (i + 5) D a (-(x : ℂ)) (u i)) ∧ Tendsto u atTop (𝓝 r) ∧
          (∀ i, |u i - orientedMass N D a x| ≤ B * (|x| ^ 3 / a ^ 2)) ∧
          |r - orientedMass N D a x| ≤ B * (|x| ^ 3 / a ^ 2) := by
  classical
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨b, C, l, o, hR, hb, hl⟩ := exists_isLinkBasis_irrep μ continuous_specialUnitaryHom
    specialUnitaryHom_mem specialUnitaryHom_injective R hT
      (hasLinkGap_specialUnitary hT)
  obtain ⟨y, K', g', hy, hK', -, hg', H'⟩ := exists_isOrientedBand hN hT hR hb hl D
  have hpl := one_le_plaquetteSum D (Fintype.card (Plane D × Bool))
  obtain ⟨x₀, K, g, hx₀, hK, hg, H⟩ := exists_isCovariantBand_bool hN hT hR hb hl D
  have hc : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hbl : 0 < blochConstant K D := by
    have h1 : 0 < distanceSum D (1 / 8) :=
      (summable_distanceSum D (by norm_num)).tsum_pos (fun r ↦ by positivity) 0 (by simp)
    rw [blochConstant]
    positivity
  obtain ⟨y', hy', Hy'⟩ := exists_coupling_bound (Fintype.card (Fin N)) D
    (Fintype.card (Plane D × Bool)) hc hK hbl hg le_rfl
  obtain ⟨x₁, hx₁, hx₁₀, Hx⟩ := exists_infinite_spectrum (hb := hb) (Q := Plane D × Bool)
    (dir := Prod.fst) (ori := Prod.snd) hR hT hc hx₀ hK hg
      fun {β a θ} ha hθ hθx hβ L _ hL ↦
        ⟨_, H (β := fun _ ↦ β) hL ha hθ hθx (fun _ ↦ hβ) rfl⟩
  let B := K' * plaquetteSum D (Fintype.card (Plane D × Bool))
  have hA := orientedRestScale_pos hN hD hK
  refine ⟨b, C, o, hb, hR, min (min (min x₁ y) (min y' 1)) (orientedRestScale N D K), B, K, g,
    by positivity, by unfold B; positivity, hK, hg, ?_⟩
  intro a x ha hx₀' hx' hxb
  have hx := abs_pos.2 hx₀'
  rw [min_mul_of_nonneg _ _ ha.le, le_min_iff] at hxb
  obtain ⟨hxa, hxband⟩ := hxb
  simp only [min_mul_of_nonneg _ _ ha.le, one_mul, le_min_iff] at hxa
  have hβ : ‖-(x : ℂ)‖ ≤ |x| := by simp
  obtain ⟨M, hM, hN₀, hs, hspec, hout⟩ := Hx ha hx hxa.1.1 hβ
  obtain ⟨-, hsm, hsmall, -, -⟩ := Hy' ha hx hxa.2.1 hβ
  have hKx : K * |x| < 4 * a * fundamentalCasimir (Fin N) := by
    have h1 : bandGap a (fundamentalCasimir (Fin N)) g ≤ a * (4 * fundamentalCasimir (Fin N)) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le
    linarith [mul_pos hK hx]
  let q : Plane D := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.2 zero_lt_one⟩
  have : Nonempty (Plane D × Bool) := ⟨(q, false)⟩
  have hax : |x| ≤ x₀ * a := hxa.1.1.trans (mul_le_mul_of_nonneg_right hx₁₀ ha.le)
  have hK₁ : K * (|x| / a) ≤ 1 / 2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 4 * fundamentalCasimir (Fin N) + g)
    linarith only [hsm, hc]
  have hK₂ : K * |x| ≤ 2 * a * fundamentalCasimir (Fin N) := by
    have h1 : bandGap a (fundamentalCasimir (Fin N)) g ≤ a * (4 * fundamentalCasimir (Fin N)) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le
    linarith only [hsmall, h1, mul_pos ha hc]
  have hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
    (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
    (E : Fin (m + 1) → ℝ)
    (Φ : (Fin D → ZMod L) × Plane D × Bool →
      ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
    (t : Matrix ((Fin D → ZMod L) × Plane D × Bool)
      ((Fin D → ZMod L) × Plane D × Bool) ℂ),
    hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a |x| K g Ψ E Φ t (fun _ ↦ 1) := by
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
  have herr : ∀ i, |u i - orientedMass N D a x| ≤ B * (|x| ^ 3 / a ^ 2) := by
    intro i
    obtain ⟨Ψ', E', Φ', t', h'⟩ := H' (L := i + 5) (by omega) ha hx hxa.1.2 (fun _ ↦ hβ) rfl
    exact ((h i).mass_oriented h' hN hD (by omega) ha hx' hxa.2.2 hx hK' hg' hg hsm
      hsmall (hk i) (hle i)).trans_eq (by unfold B; ring)
  let c₁ := orientedLower N D a x
  let c₂ := x ^ 2 / a * (2 * tailConstant D)
  have hc₁ : 0 < c₁ := orientedLower_pos hN hD ha hx₀'
  have hc₂ : 0 < c₂ := by
    have ht := tail_pos D
    unfold c₂
    positivity
  obtain ⟨r', hbnd⟩ := hM.exists_rest_bounds_of_sign (δ := c₁)
    (fun i ↦ lightSign N D i.2) (fun i ↦ lightSign_mul_self N D i.2)
    (continuous_const.mul continuous_momentumWeight :
      Continuous fun k : Fin D → ℝ ↦ c₁ * momentumWeight k)
    (continuous_const.mul continuous_momentumWeight :
      Continuous fun k : Fin D → ℝ ↦ c₂ * momentumWeight k) fun L _ hL ↦ by
      obtain ⟨m₁, Ψ₁, E₁, Φ₁, t₁, h₁⟩ := hband L hL
      obtain ⟨e, he, hform⟩ := h₁.exists_oriented_rest hT hN hD hL ha hx₀' hx' hK hxa.2.2 hxband
      exact ⟨m₁, Ψ₁, E₁, Φ₁, t₁, _, e, h₁, he, hform⟩
  obtain ⟨F, -, hF⟩ := exists_quadraticMinimum hc₁ hc₂ hbnd
  have hF0 : 0 < F 0 := by
    have h1 := abs_le.1 ((Complex.abs_re_le_norm _).trans (hN₀ 0 _ (hF.mem 0)).2)
    rw [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re] at h1
    have h2 := mul_le_mul_of_nonneg_left
      ((min_le_left (min 1 (fundamentalCasimir (Fin N))) (g / 4)).trans (min_le_right _ _)) ha.le
    linarith only [h1, h2, mul_pos ha hc]
  have hrF : F 0 = r := by
    obtain ⟨p, hp⟩ := hrest
    refine le_antisymm ((hF.min p).trans (by simpa using (hF.least p _ hp).2)) ?_
    rcases hleast _ (hspec 0 _ (hF.mem 0)) with h0 | h0
    · exact (hF0.ne' (Complex.ofReal_eq_zero.1 h0)).elim
    · simpa using h0.2
  exact ⟨hs, r, u, M, F, hM, hband, hF, hrF, hspec, hN₀, hout, hr, hm, hleast, htor, hu, herr,
    le_of_tendsto ((hu.sub_const _).abs) (Eventually.of_forall herr)⟩

/-- **The mass gap of `SU(N)` on `ℤ^D` through second order, for `N ≥ 4` and `D ≥ 2`.** For
`0 < |x| ≤ x₀ a` the gauge-invariant spectrum has a least nonzero point `r > 0`. The mass gaps `u i`
of the tori of side `i + 5` converge to `r`, and `r` and all `u i` differ from `massSecond N D a x`
by at most `B |x|³ / a²`. -/
theorem exists_glueball_mass {N : ℕ} (hN : 4 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))),
      IsIrrepBasis R b ∧ ∃ x₀ B : ℝ, 0 < x₀ ∧ 0 < B ∧
      ∀ {a x : ℝ}, 0 < a → x ≠ 0 → |x| ≤ x₀ * a →
        ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin N)) D
          (fundamentalCasimir (Fin N)) a (-(x : ℂ)) (1 / 2)) (r : ℝ) (u : ℕ → ℝ),
          0 < r ∧ (r : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator ∧
          (∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator, z = 0 ∨ z.im = 0 ∧ r ≤ z.re) ∧
          (∀ i, hb.IsTorusMass (i + 5) D a (-(x : ℂ)) (u i)) ∧ Tendsto u atTop (𝓝 r) ∧
          (∀ i, |u i - massSecond N D a x| ≤ B * (|x| ^ 3 / a ^ 2)) ∧
          |r - massSecond N D a x| ≤ B * (|x| ^ 3 / a ^ 2) := by
  obtain ⟨b, C, o, hb, hR, x₀, B, K, g, hx₀, hB, -, -, H⟩ :=
    exists_oriented_mass_at_rest (by omega) μ R hT hD
  refine ⟨b, C, o, hb, hR, x₀, B, hx₀, hB, fun ha hx hxa ↦ ?_⟩
  obtain ⟨hs, r, u, M, F, -, -, -, -, -, -, -, h⟩ :=
    H ha hx (fun h ↦ by omega) hxa
  simp only [orientedMass, ite_eq_right (show N ≠ 3 by omega)] at h
  exact ⟨hs, r, u, h⟩

end LGT.YangMills
