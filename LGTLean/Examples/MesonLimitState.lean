/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MesonBand
import LGTLean.Examples.QuarkBandSpectrum

/-!
# One limit state of `SU(N)` with heavy quarks at half filling, and its mesons

The Hamiltonian of Kogut and Susskind for the gauge group `SU(N)`, `N ≥ 2`, with one species of
staggered quarks of the mass `ρ a` in the window `(N + 1) / (4 N) < ρ < (3 / 2) C_F`, where the
first excited states on a torus are mesons (`LGT.YangMills.exists_meson_band`). The couplings of the
plaquettes and of the hops have the size at most `θ ≤ x₀ a`, where `a` is the coupling of the
electric energy, and may depend on the place.

* `LGT.YangMills.IsMesonLink.exists_isQuarkSector`: the gap of the ground state on the neutral
  gauge-invariant states is at least **`(2 ρ + C_F) a - K θ² / a`**, for all tori of even period,
  with the band of the mesons above it.
* `LGT.YangMills.exists_meson_limitState`: in every dimension `D ≥ 1` **the ground states of the
  tori of even period converge to one state of the infinite lattice**, without the choice of a
  subsequence, on the gauge-invariant local operators that conserve the number of quarks. The error
  decays exponentially with the size of the cube in which the couplings agree. In the Hilbert space
  of the limit state the generator of the dynamics of the infinite lattice has `0` as a simple
  eigenvalue, and **the next part of the spectrum is that of one meson**: it is not empty, and it
  lies within `K θ² / a` of `(2 ρ + C_F) a`. All other spectrum is at least `(2 ρ + C_F) a + g a`.

**Limits.** The coupling is strong, the quarks are heavy, and the lattice spacing is fixed; nothing
is claimed on the continuum limit. **The admissible `θ / a` is far too small to be of practical
use**: at most `6 · 10^-130` for `SU(3)`, `D = 3` in this proof
(`docs/conjectures/particle_spectrum.md`, section 11). The splitting of the energies of a meson, of
the order `θ² / a`, is not resolved: nothing is said on the kind of the spectrum near
`(2 ρ + C_F) a`. The operators are gauge invariant and conserve the number of quarks, so states with
a static charge or with another number of quarks are not described. It is not claimed that the
dynamics of the infinite lattice has no other ground state.
-/

open Matrix ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
open scoped ComplexOrder lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

open LocalNet

namespace YangMills

open RepFunctions GaugeSystem MatterSites FermionFock

/-- The numbers in the proof of `LGT.YangMills.IsMesonLink.exists_isQuarkSector`. -/
theorem exists_sector_bound {x₀ K Y g : ℝ} (hx₀ : 0 < x₀) (hK : 0 < K) (hY : 0 < Y) (hg : 0 < g)
    (N : ℕ) : ∃ x₁, 0 < x₁ ∧ x₁ ≤ x₀ ∧ ∀ {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₁ * a →
      K * (θ ^ 2 / a) ≤ Y * a / 2 ∧ 4 * (2 * θ * N) ≤ Y * a / 2 ∧ K * (θ / a) ≤ 1 / 4 ∧
        8 * (N + 1) * (K * (θ ^ 2 / a)) < min (Y * a) (g * a) := by
  set c := min Y g / (16 * (N + 1) * (K + 1)) with hc
  have hm : 0 < min Y g := lt_min hY hg
  have hc0 : 0 < c := by positivity
  refine ⟨min x₀ (min 1 (min c (1 / (4 * K)))), by positivity, min_le_left _ _,
    fun {a θ} ha hθ h ↦ ?_⟩
  have h1 : θ / a ≤ min x₀ (min 1 (min c (1 / (4 * K)))) := (div_le_iff₀ ha).2 h
  set x := θ / a with hx
  have hθx : θ = x * a := by rw [hx, div_mul_cancel₀ _ ha.ne']
  have hx0 : 0 < x := by positivity
  simp only [le_min_iff] at h1
  obtain ⟨-, h2, h3, h4⟩ := h1
  have h5 : K * (θ ^ 2 / a) = K * x ^ 2 * a := by rw [hθx]; field_simp
  have h6 : x ^ 2 ≤ x := by nlinarith
  rw [hc, le_div_iff₀ (by positivity)] at h3
  rw [le_div_iff₀ (by positivity)] at h4
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h7 : 16 * (N + 1) * (K * x ^ 2) ≤ min Y g := by
    refine le_trans ?_ h3
    have : K * x ^ 2 ≤ x * (K + 1) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 16 * (N + 1))]
  have h8 : 16 * (x * N) ≤ min Y g := by
    refine le_trans ?_ h3
    nlinarith [mul_nonneg hx0.le hN, mul_nonneg (mul_nonneg hx0.le hN) hK.le, mul_pos hx0 hK]
  have h9 : 16 * (K * x ^ 2) ≤ min Y g := by
    refine le_trans ?_ h7
    nlinarith [mul_nonneg hN (mul_nonneg hK.le (sq_nonneg x))]
  have hmY := min_le_left Y g
  refine ⟨?_, ?_, by linarith, ?_⟩
  · rw [h5]
    nlinarith
  · rw [hθx]
    nlinarith
  · rw [h5, ← min_mul_of_nonneg _ _ ha.le]
    have : 8 * (N + 1) * (K * x ^ 2) < min Y g := by linarith
    nlinarith [mul_lt_mul_of_pos_right this ha]

/-- The translations of a link conserve its electric energy. -/
theorem IsLinkBasis.ev_eq_of_repr_translations_ne_zero {G : Type*} [Group G] {n : Type*} [Fintype n]
    [DecidableEq n] {D : G →* Matrix n n ℂ} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : Measure G} [IsFiniteMeasure μ] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T) (g h : G) (k k' : κ)
    (hk : b.repr ((leftHom D g * rightHom D h) (b k)) k' ≠ 0) : ev k' = ev k := by
  have h1 : casimir T ((leftHom D g * rightHom D h) (b k)) =
      (ev k : ℂ) • (leftHom D g * rightHom D h) (b k) := by
    rw [← mul_apply_eq_comp, ((commute_casimir_leftHom hT g).mul_right
      (commute_casimir_rightHom T h)).eq, mul_apply_eq_comp, hb.casimir_eq, map_smul]
  have h2 := repr_apply_of_eigenbasis b hb.casimir_eq ((leftHom D g * rightHom D h) (b k)) k'
  rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
  exact (Complex.ofReal_injective (mul_right_cancel₀ hk h2)).symm

section Sector

variable {N : ℕ} [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] {μ : Measure (specialUnitaryGroup (Fin N) ℂ)}
  [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}
  {κ : Type} {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
  {u₀ : κ → ℝ} {f : κ → ℕ}

omit [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] in
/-- The energies of the sites have the sum of the energies of quarks, holes, flux and idle
factors. -/
theorem sum_siteEnergies_eq_quarkHoleTotal {L D : ℕ} [NeZero L] (s : (Fin D → ZMod L) → Bool)
    (ρ a : ℝ) (x : (Fin D → ZMod L) × Fin D ⊕ (Fin D → ZMod L) → κ × Finset (Fin N)) :
    ∑ c, siteEnergies o (fun k ↦ a * ev k) s (ρ * a) (a * idleNumber N ρ) c (x c) =
      quarkHoleTotal N ev o u₀ s ρ a x := by
  classical
  rw [quarkHoleTotal, sum_quarkHoleEnergy (ev := ev) (a₀ := a) fun e k ↦ by
    simp only [MatterSites.splitEnergy, Bool.false_eq_true, ite_false, ite_true]; ring]
  simp only [Fintype.sum_sum_type, siteEnergies, Sum.elim_inl, Sum.elim_inr, idleValue_inl_eq_one,
    idleValue_inr_eq_one, Finset.sum_add_distrib]
  have h1 : ∀ p q r s : ℝ, p + q + (r + s) = p + (r + (q + s)) := fun p q r s ↦ by ring
  refine (h1 _ _ _ _).trans ?_
  congr!

variable [μ.IsMulLeftInvariant] [DecidableEq ι]

/-- **The gap of `SU(N)` with heavy quarks at half filling**, for all tori of even period and all
couplings of size at most `θ`: the energy of a meson up to the second order, with the band of the
mesons above the ground state. -/
theorem IsMesonLink.exists_isQuarkSector (hN : 2 ≤ N) (hT : IsColourBasis T)
    (hl : IsMesonLink μ T b ev o u₀ f) {D : ℕ} (hD : 1 ≤ D) {ρ : ℝ}
    (hρ : (N + 1 : ℝ) / (4 * N) < ρ) (hρ' : ρ < 3 / 2 * fundamentalCasimir (Fin N)) :
    ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧ ∀ {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a →
      K * (θ ^ 2 / a) ≤ (2 * ρ + fundamentalCasimir (Fin N)) * a / 2 ∧
      8 * (N + 1) * (K * (θ ^ 2 / a)) < min ((2 * ρ + fundamentalCasimir (Fin N)) * a) (g * a) ∧
      IsQuarkSector b D f o (fun k ↦ a * ev k) (ρ * a) (a * idleNumber N ρ) θ
        ((2 * ρ + fundamentalCasimir (Fin N)) * a - K * (θ ^ 2 / a)) ∧
      HasHopBand b D o (fun k ↦ a * ev k) (ρ * a) (a * idleNumber N ρ) θ
        ((2 * ρ + fundamentalCasimir (Fin N)) * a) (K * (θ ^ 2 / a))
        ((2 * ρ + fundamentalCasimir (Fin N)) * a + g * a) (1 / 4) := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have hρ0 : 0 < ρ := lt_trans (by positivity) hρ
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hU := specialUnitaryHom_mem (n := Fin N)
  obtain ⟨x₀, K, g, hx₀, hK, hg, H⟩ := hl.exists_band hN hT hD hρ hρ'
  obtain ⟨x₁, hx₁, hx₁₀, hx⟩ := exists_sector_bound hx₀ hK
    (by positivity : 0 < 2 * ρ + fundamentalCasimir (Fin N)) hg N
  refine ⟨x₁, K, g, hx₁, hK, hg, fun {a θ} ha hθ hle ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hx ha hθ hle
  have hY : 0 < (2 * ρ + fundamentalCasimir (Fin N)) * a := by positivity
  have hband : HasHopBand b D o (fun k ↦ a * ev k) (ρ * a) (a * idleNumber N ρ) θ
      ((2 * ρ + fundamentalCasimir (Fin N)) * a) (K * (θ ^ 2 / a))
      ((2 * ρ + fundamentalCasimir (Fin N)) * a + g * a) (1 / 4) := by
    intro L _ hL3 hL c r β t hβ ht
    obtain ⟨-, -, Ψ, E, Φ, t', hI, hE, ⟨ζ, hζ, -, hhop⟩, -⟩ := H hL3 r ha hθ
      (hle.trans (mul_le_mul_of_nonneg_right hx₁₀ ha.le)) (staggering_dst hL c) hβ ht
    refine ⟨_, Ψ, E, Φ, t', ?_, fun k ↦ ?_, fun l ↦ ?_⟩
    · simp only [latticeTerm_eq_quarkTerm]
      rw [show (fun x ↦ ∑ c', siteEnergies o (fun k ↦ a * ev k) (staggering hL c) (ρ * a)
        (a * idleNumber N ρ) c' (x c')) = quarkHoleTotal N ev o u₀ (staggering hL c) ρ a from
          funext fun x ↦ sum_siteEnergies_eq_quarkHoleTotal _ ρ a x, ← add_assoc]
      exact hI
    · have h5 := hE k.succ (Fin.succ_ne_zero k)
      rwa [← sub_sub] at h5
    · have h5 := hhop l l
      rw [ite_eq_left rfl, SimpleGraph.dist_self, Nat.cast_zero, zero_div, neg_zero, Real.exp_zero,
        mul_one] at h5
      have h6 : 1 / 2 ≤ ‖ζ * ((Real.sqrt N : ℝ) : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        have h7 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ N))
        nlinarith
      have h7 := norm_sub_norm_le (ζ * ((Real.sqrt N : ℝ) : ℂ)) ⟪Φ l, unitHop b r l (Ψ 0)⟫_ℂ
      rw [norm_sub_rev] at h7
      rw [linkHop, latticeTerm_eq_quarkTerm]
      change 1 / 4 ≤ ‖⟪Φ l, unitHop b r l (Ψ 0)⟫_ℂ‖
      linarith
  refine ⟨h1, h4, ?_, hband⟩
  exact
    { det := fun g ↦ (Matrix.mem_specialUnitaryGroup_iff.1 g.property).2
      unitary := hU
      constant := hl.basis.vacuum
      left := fun g ↦ (hl.basis.isAdjoint_translations g).1
      right := fun g ↦ (hl.basis.isAdjoint_translations g).2
      link := hl.unitary
      energy_eq := fun g h k k' hk ↦ congrArg (a * ·)
        (hl.basis.ev_eq_of_repr_translations_ne_zero hT g h k k' hk)
      energy_nonneg := fun k ↦ mul_nonneg ha.le (hl.basis.ev_nonneg hC k)
      energy_vacuum := by rw [hl.basis.ev_vacuum, mul_zero]
      mass_nonneg := by positivity
      idle_nonneg := by rw [idleNumber]; positivity
      coupling_nonneg := hθ.le
      gap_pos := by linarith
      small := by rw [Fintype.card_fin]; linarith
      gap := by
        intro L _ hL3 hL c r β t hβ ht
        obtain ⟨m, Ψ, E, Φ, t', hI, hE, -⟩ := hband hL3 hL c r β t hβ ht
        have h5 : 0 < K * (θ ^ 2 / a) := by positivity
        have h6 : 0 < g * a := by positivity
        refine ⟨Ψ 0, E 0, hI.isSectorGroundState ?_ (by linarith) fun k hk ↦ ?_⟩
        · exact isSelfAdjoint_sum _ fun i _ ↦ isSelfAdjoint_latticeTerm hU hl.unitary i
        · obtain ⟨k', rfl⟩ := Fin.exists_succ_eq.2 hk
          linarith [(abs_le.1 (hE k')).1] }

end Sector

/-- **One limit state of `SU(N)` with heavy quarks at half filling, and the mass of its lightest
excitation.** Let `N ≥ 2`, `D ≥ 1` and `(N + 1) / (4 N) < ρ < (3 / 2) C_F`. There are an orthonormal
basis `b` of the functions of a link with the electric energies `ev` and numbers `x₀, K, g > 0`,
which depend on `N`, `D` and `ρ` only, with the following property. Let `0 < a`, `0 < θ ≤ x₀ a`, and
let `β` and `t` be couplings of size at most `θ` of the plaquettes and the links of `ℤ^D`, which may
depend on the place. The vertices are numbered by `r` in the order of growing cubes, which fixes the
signs of the fermions, and `c` selects the sublattice with the mass `ρ a`.

* There is exactly one state `ω` of the C*-algebra of the neutral gauge-invariant local operators on
  `ℤ^D` to which the ground states of the tori of even period converge in the sense of
  `LGT.YangMills.MatterSites.IsQuarkSector.IsLimitState`. It is a ground state of the dynamics of
  the infinite lattice with the gap `(2 ρ + C_F) a - K θ² / a ≥ (2 ρ + C_F) a / 2`.
* Let `m = (2 ρ + C_F) a`, the energy of a quark, a hole and one flux quantum. In the Hilbert space
  of `ω` the spectrum of the generator of the dynamics is contained in
  `{0} ∪ [m - K θ² / a, m + K θ² / a] ∪ [m + g a, ∞)`, and **it contains a point of
  `[m - K θ² / a, m + K θ² / a]`**, where `16 K θ² / a < min(m, g a)`
  (`LGT.YangMills.MatterSites.IsQuarkSector.HasBandSpectrum`). -/
theorem exists_meson_limitState {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}
    (hT : IsColourBasis T) {D : ℕ} (hD : 1 ≤ D) {ρ : ℝ} (hρ : (N + 1 : ℝ) / (4 * N) < ρ)
    (hρ' : ρ < 3 / 2 * fundamentalCasimir (Fin N)) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ)
      (f : κ → ℕ), IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧ ∀ {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a →
        K * (θ ^ 2 / a) ≤ (2 * ρ + fundamentalCasimir (Fin N)) * a / 2 ∧
        16 * (K * (θ ^ 2 / a)) < min ((2 * ρ + fundamentalCasimir (Fin N)) * a) (g * a) ∧
        ∃ H : IsQuarkSector b D f o (fun k ↦ a * ev k) (ρ * a) (a * idleNumber N ρ) θ
          ((2 * ρ + fundamentalCasimir (Fin N)) * a - K * (θ ^ 2 / a)),
        ∀ (c : ZMod 2) {r : (Fin D → ZMod 0) ↪ ℕ}
          (hr : ∀ v w, cubeNorm v < cubeNorm w → r v < r w) {β : PlaquetteIndex 0 D → ℂ}
          {t : (Fin D → ZMod 0) × Fin D → ℂ} (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ l, ‖t l‖ ≤ θ),
          (∃! ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ,
            H.IsLimitState c hr ω hβ ht) ∧
          ∀ ω : starQuasiLocal (H.isCommutantNet (r := r)) →ₚ[ℂ] ℂ, H.IsLimitState c hr ω hβ ht →
            H.HasBandSpectrum c hr hβ ht ω ((2 * ρ + fundamentalCasimir (Fin N)) * a)
              (K * (θ ^ 2 / a)) ((2 * ρ + fundamentalCasimir (Fin N)) * a + g * a) := by
  obtain ⟨κ, b, ev, o, u₀, f, hl⟩ := exists_isMesonLink μ hN hT
  obtain ⟨x₀, K, g, hx₀, hK, hg, H⟩ := hl.exists_isQuarkSector hN hT hD hρ hρ'
  have : Countable κ := countable_of_finite_levels hl.basis.finite
  have : NeZero N := ⟨by omega⟩
  refine ⟨κ, b, ev, o, f, hl.basis, x₀, K, g, hx₀, hK, hg, fun {a θ} ha hθ hle ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := H ha hθ hle
  have h5 : 0 < K * (θ ^ 2 / a) := by positivity
  have h6 : 0 < g * a := by positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have h7 : 16 * (K * (θ ^ 2 / a)) < min ((2 * ρ + fundamentalCasimir (Fin N)) * a) (g * a) := by
    refine lt_of_le_of_lt ?_ h2
    nlinarith
  have h8 := (lt_min_iff.1 h7).2
  refine ⟨h1, h7, h3, fun c _ hr _ _ hβ ht ↦ ⟨h3.existsUnique_limitState c hr hD hβ ht,
    fun ω hω ↦ hω.spectrum c hr hD h4 le_rfl (by linarith) h5.le (by linarith) (by norm_num) ?_⟩⟩
  rw [add_sub_cancel_left, Fintype.card_fin]
  refine lt_of_le_of_lt ?_ h2
  rw [div_div_eq_mul_div, div_le_iff₀ (by norm_num)]
  nlinarith

end YangMills

end LGT

end
