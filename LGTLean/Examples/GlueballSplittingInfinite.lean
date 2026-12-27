/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballSplitting
import LGTLean.Models.YangMills.GlueballIsolated
import LGTLean.Net.RealSpectrumLimit

/-!
# The mass gap of the pure `SU(3)` gauge theory on the infinite lattice

For the group `SU(3)` at strong coupling, `H = a Σ_e E_e² + Σ_p (β tr U_p + h.c.)` on the lattice
`ℤ^D`, `D ≥ 2`, in the gauge-invariant sector of the Hilbert space of the vacuum, the mass gap is

`m = (16 / 3) a - |β| + O(|β|² / a)`

(`LGT.YangMills.exists_mass_gap_three`). For `SU(2)` the first order vanishes, see
`LGTLean/Examples/GlueballMass.lean`.

*Proof.* The states of one glueball have the index `q = (μν, s)`, the directions of a plaquette with
one of the two orientations. On a torus the matrix `ε(k)` of the Hamiltonian at the momentum `k` is
`E_0 + (16 / 3) a + P(β)` up to the second order (`LGT.YangMills.IsLinkBasis.firstForm_three`),
where `P(β)` couples the two orientations of a plaquette and has the eigenvalues `± |β|`. The matrix
does not depend on `k`, because the first order has no matrix elements between different plaquettes.
The matrix `M(k)` of the infinite lattice has the characteristic polynomial of a limit of such
matrices, so its eigenvalues are close to `(16 / 3) a ± |β|`
(`LGT.YangMills.exists_glueball_splitting_infinite`). They belong to the spectrum, and all other
points of the spectrum are `0` or higher by a gap (`LGT.YangMills.exists_infinite_spectrum`).

It is not proved which momentum has the least energy: this is a question of the second order, which
is not calculated for `SU(3)`. The lattice spacing is fixed, and nothing is said on the continuum
limit.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

section Band

variable [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 3) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 3))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 3)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c}
  {L D : ℕ} [NeZero L] {β : ℂ} {a θ K g : ℝ} {m : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : (Fin D → ZMod L) × Directions D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t : Matrix ((Fin D → ZMod L) × Directions D × Bool) ((Fin D → ZMod L) × Directions D × Bool) ℂ}
  {lam : (Fin D → ZMod L) → ℂ}

/-- **The matrix of one glueball of `SU(3)` at a momentum of the torus**, up to the second order. -/
theorem IsLinkBasis.IsCovariantBand.norm_blochMatrix_sub_splitting_le (hL : 5 ≤ L)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ β) a θ K g Ψ E Φ t lam) {k : Fin D → ℝ}
    (hk : IsTorusMomentum L fun μ ↦ (k μ : ℂ)) (q q' : Directions D × Bool) :
    ‖(blochMatrix t (fun μ ↦ (k μ : ℂ)) - (E 0 : ℂ) • 1 -
      splittingMatrix (4 * a * c) fun _ : Directions D ↦ β) q q'‖ ≤
        K * (θ ^ 2 / a) * distanceSum D (1 / 4 / 2) := by
  classical
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨χ, hχ⟩ := hk
  let e : ℝ := E 0 + 4 * a * c
  let t₀ : Matrix ((Fin D → ZMod L) × Directions D × Bool)
      ((Fin D → ZMod L) × Directions D × Bool) ℂ := .of fun i j ↦
    if i.1 = j.1 then splittingMatrix e (fun _ : Directions D ↦ β) i.2 j.2 else 0
  have h1 := norm_blochMatrix_sub_le (t := t - t₀) (M := K * (θ ^ 2 / a)) (c := 1 / 4) (e := 0)
    (by norm_num) (fun i j ↦ by
      have h2 := h.first_order i j
      rw [hb.firstForm_three (by omega) (fun _ ↦ β) (i.1, i.2.1) (j.1, j.2.1) i.2.2 j.2.2] at h2
      rw [one_div_mul_eq_div (4 : ℝ)]
      refine (le_of_eq (congrArg norm ?_)).trans h2
      obtain ⟨x, q, s⟩ := i
      obtain ⟨y, q', s'⟩ := j
      simp only [t₀, e, Matrix.sub_apply, splittingMatrix, Matrix.of_apply, Prod.mk.injEq, ite_self,
        sub_zero]
      by_cases hx : x = y
      · by_cases hq : q = q'
        · cases s <;> cases s' <;> simp [hx, hq]
        · simp [hx, hq]
      · simp [hx]) (k := fun μ ↦ (k μ : ℂ)) (by simp; norm_num) q q'
  refine (le_of_eq (congrArg norm ?_)).trans h1
  rw [ite_self, sub_zero, blochMatrix_eq_of_addChar _ hχ]
  simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
  rw [← blochMatrix_eq_of_addChar t hχ]
  have h3 : ∑ z, χ (-z) * t₀ (z, q) (0, q') =
      splittingMatrix e (fun _ : Directions D ↦ β) q q' := by
    simp only [t₀, Matrix.of_apply, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (0 : Fin D → ZMod L), ite_eq_left (Finset.mem_univ _),
      neg_zero, AddChar.map_zero_eq_one, one_mul]
  rw [h3]
  simp only [e, splittingMatrix, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

end Band

theorem continuous_const_splitting {D : ℕ} (e : ℝ) (β : ℂ) :
    Continuous fun _ : Fin D → ℝ ↦ splittingMatrix e fun _ : Directions D ↦ β := continuous_const

/-- **The splitting of the glueballs of `SU(3)` in infinite volume.** There are an orthonormal basis
`b` of the functions of a link and constants `x₀, K, K', g > 0` that depend on `D` only, with the
following property. Let `0 < a`, `0 < θ ≤ x₀ a` and `|β| ≤ θ`, and let `H` be the Hamiltonian of the
infinite lattice `ℤ^D` with the electric coefficient `a` and the coupling `β` of all plaquettes, in
the gauge-invariant sector of the Hilbert space of the vacuum. There is a matrix `M(k)` of the size
`D (D - 1)`, the limit of the matrices of the tori
(`LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix`), such that

* for every real `k` the eigenvalues of `M(k)`, with their multiplicities, are real numbers
  `e_{q, ±}`, `q` a pair of directions, with
  `|e_{q, ±} - ((16 / 3) a ± |β|)| ≤ K' θ² / a`;
* these eigenvalues belong to the spectrum of `H`;
* every other point of the spectrum is `0` or a real number of at least `a (16 / 3 + g / 2)`. -/
theorem exists_glueball_splitting_infinite [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin 3) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 3) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 3))} (hT : IsColourBasis T) (D : ℕ) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 3)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 3))),
      IsIrrepBasis R b ∧ ∃ x₀ K K' g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < K' ∧ 0 < g ∧
      ∀ {β : ℂ} {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a → ‖β‖ ≤ θ →
        ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin 3)) D (fundamentalCasimir (Fin 3)) a β
            (1 / 2)) (M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ),
          hb.IsInfiniteBlochMatrix Prod.fst Prod.snd β a θ K g (blochConstant K D) M ∧
          (∀ k : Fin D → ℝ, ∃ e : Directions D × Bool → ℝ,
            (M fun μ ↦ k μ).charpoly = ∏ i, (Polynomial.X - Polynomial.C (e i : ℂ)) ∧
            (∀ q r, |e (q, r) - (16 / 3 * a + (if r then -1 else 1) * ‖β‖)| ≤ K' * (θ ^ 2 / a)) ∧
            ∀ i, a ≤ e i ∧ (e i : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator) ∧
          ∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator,
            z = 0 ∨ (∃ k : Fin D → ℝ, z ∈ spectrum ℂ (M fun μ ↦ k μ)) ∨
              ∃ e : ℝ, z = e ∧ a * (16 / 3 + g / 2) ≤ e := by
  classical
  obtain ⟨b, C, l, o, hR, hb, hl⟩ := exists_isLinkBasis_irrep μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R hT
      (hasLinkGap_specialUnitary hT)
  obtain ⟨x₀, K, g, hx₀, hK, hg, H⟩ := exists_isCovariantBand_bool le_rfl hT hR hb hl D
  have hc : fundamentalCasimir (Fin 3) = 4 / 3 := by
    rw [fundamentalCasimir, Fintype.card_fin]
    norm_num
  have hc' : ∀ a : ℝ, 4 * a * fundamentalCasimir (Fin 3) = 16 / 3 * a := fun a ↦ by
    rw [hc]
    ring
  have hD : 0 < distanceSum D (1 / 4 / 2) :=
    (summable_distanceSum D (by norm_num)).tsum_pos (fun r ↦ by positivity) 0 (by simp)
  obtain ⟨x₁, hx₁, hx₁₀, Hx⟩ := exists_infinite_spectrum (hb := hb) (Q := Directions D × Bool)
    (dir := Prod.fst) (ori := Prod.snd) hR hT (by rw [hc]; norm_num) hx₀ hK hg
      fun {β a θ} ha hθ hθx hβ L _ hL ↦
        ⟨_, H (β := fun _ ↦ β) hL ha hθ hθx (fun _ ↦ hβ) rfl⟩
  set n : ℝ := (Fintype.card (Directions D × Bool) : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  refine ⟨b, C, o, hb, hR, x₁, K, (n + 1) * (K * distanceSum D (1 / 4 / 2)), g, hx₁, hK,
    by positivity, hg, ?_⟩
  intro β a θ ha hθ hθx hβ
  obtain ⟨M, hM, h1, hs, h2, h3⟩ := Hx ha hθ hθx hβ
  refine ⟨hs, M, hM, fun k ↦ ?_, ?_⟩
  · set ε : ℝ := K * (θ ^ 2 / a) * distanceSum D (1 / 4 / 2) with hε
    have hε0 : 0 ≤ ε := by positivity
    obtain ⟨N, hN, hNM, hNS⟩ := hM.exists_isHermitian_of_approx
      (continuous_const_splitting (4 * a * fundamentalCasimir (Fin 3)) β) (ε := ε)
      (fun L _ hL ↦ by
        obtain ⟨Ψ, E, Φ, t, lam, h⟩ := H (β := fun _ ↦ β) hL ha hθ
          (hθx.trans (mul_le_mul_of_nonneg_right hx₁₀ ha.le)) (fun _ ↦ hβ) rfl
        exact ⟨_, Ψ, E, Φ, t, lam, h, fun k hk ↦ h.norm_blochMatrix_sub_splitting_le hL hk⟩) k
    obtain ⟨-, e, -, he, heN⟩ := exists_eigenbasis_near hN (isHermitian_splittingMatrix _ _)
      (charpoly_splittingMatrix _ _) (η := n * ε) (norm_toLp_mulVec_le (by positivity)
        (fun i ↦ (Finset.sum_le_sum fun j _ ↦ hNS i j).trans_eq (by simp [hn]))
        (fun j ↦ (Finset.sum_le_sum fun i _ ↦ hNS i j).trans_eq (by simp [hn])))
    rw [hNM] at heN
    have hspec : ∀ i, (e i : ℂ) ∈ spectrum ℂ (M fun μ ↦ k μ) := fun i ↦ by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, heN, Polynomial.IsRoot, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    refine ⟨e, heN, fun q r ↦ ?_, fun i ↦ ⟨?_, h2 k _ (hspec i)⟩⟩
    · have h4 := he (q, r)
      rw [hc'] at h4
      refine h4.trans ?_
      have h5 : (n + 1) * (K * distanceSum D (1 / 4 / 2)) * (θ ^ 2 / a) = n * ε + ε := by
        rw [hε]
        ring
      linarith
    · have h4 := (h1 k _ (hspec i)).2
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hc'] at h4
      have h5 := (abs_le.1 h4).1
      have h6 := mul_le_mul_of_nonneg_left ((min_le_left (min 1 (fundamentalCasimir (Fin 3)))
        (g / 4)).trans (min_le_left _ _)) ha.le
      linarith
  · intro z hz
    refine (h3 z hz).imp_right (Or.imp_right fun ⟨e, he, h4⟩ ↦ ⟨e, he, le_trans (le_of_eq ?_) h4⟩)
    rw [hc]
    ring

/-- **The mass gap of the pure `SU(3)` gauge theory at strong coupling to the first order**, on the
infinite lattice `ℤ^D`, `D ≥ 2`. There are an orthonormal basis `b` of the functions of a link and
constants `x₀, K, g > 0` that depend on `D` only, with the following property. Let `0 < a`,
`0 < θ ≤ x₀ a` and `|β| ≤ θ`, and let `H` be the Hamiltonian of the infinite lattice with the
electric coefficient `a` and the coupling `β` of all plaquettes, in the gauge-invariant sector of
the Hilbert space of the vacuum. There are `m, m' > 0` such that

* `m` is a point of the spectrum of `H`, and every other point is `0` or a real number larger than
  `m`;
* `|m - ((16 / 3) a - |β|)| ≤ K θ² / a`;
* `m'` is a point of the spectrum with `|m' - ((16 / 3) a + |β|)| ≤ K θ² / a`;
* every point of the spectrum is `0`, or a real number at a distance of at most `K θ² / a` from
  `(16 / 3) a - |β|` or from `(16 / 3) a + |β|`, or a real number of at least `a (16 / 3 + g)`. -/
theorem exists_mass_gap_three [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin 3) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 3) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 3))} (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 3)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 3))),
      IsIrrepBasis R b ∧ ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧
      ∀ {β : ℂ} {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a → ‖β‖ ≤ θ →
        ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin 3)) D (fundamentalCasimir (Fin 3)) a β
            (1 / 2)) (m m' : ℝ), 0 < m ∧
          (m : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator ∧
          (∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator,
            z = 0 ∨ z.im = 0 ∧ m ≤ z.re) ∧
          |m - (16 / 3 * a - ‖β‖)| ≤ K * (θ ^ 2 / a) ∧
          (m' : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator ∧
          |m' - (16 / 3 * a + ‖β‖)| ≤ K * (θ ^ 2 / a) ∧
          ∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator, z = 0 ∨ ∃ e : ℝ, z = e ∧
            (|e - (16 / 3 * a - ‖β‖)| ≤ K * (θ ^ 2 / a) ∨
              |e - (16 / 3 * a + ‖β‖)| ≤ K * (θ ^ 2 / a) ∨ a * (16 / 3 + g) ≤ e) := by
  classical
  obtain ⟨b, C, o, hb, hR, x₀, K, K', g, hx₀, hK, hK', hg, H⟩ :=
    exists_glueball_splitting_infinite μ R hT D
  refine ⟨b, C, o, hb, hR, x₀, K', g / 2, hx₀, hK', by positivity, ?_⟩
  intro β a θ ha hθ hθx hβ
  obtain ⟨hs, M, -, h1, h2⟩ := H ha hθ hθx hβ
  have hlist : ∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator, z = 0 ∨ ∃ e : ℝ, z = e ∧
      a ≤ e ∧ (|e - (16 / 3 * a - ‖β‖)| ≤ K' * (θ ^ 2 / a) ∨
        |e - (16 / 3 * a + ‖β‖)| ≤ K' * (θ ^ 2 / a) ∨ a * (16 / 3 + g / 2) ≤ e) := fun z hz ↦ by
    rcases h2 z hz with h | ⟨k, hk⟩ | ⟨e, rfl, he⟩
    · exact .inl h
    · obtain ⟨e, he, he', he''⟩ := h1 k
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, he, Polynomial.IsRoot, Polynomial.eval_prod,
        Finset.prod_eq_zero_iff] at hk
      obtain ⟨⟨q, r⟩, -, hk⟩ := hk
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hk
      refine .inr ⟨_, hk, (he'' _).1, ?_⟩
      have h4 := he' q r
      cases r
      · exact .inr (.inl (by simpa using h4))
      · exact .inl (by simpa [sub_eq_add_neg] using h4)
    · refine .inr ⟨e, rfl, ?_, .inr (.inr he)⟩
      nlinarith [mul_pos ha hg]
  let q₀ : Directions D := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.2 zero_lt_one⟩
  obtain ⟨e, -, he', he''⟩ := h1 0
  have h4 := he' q₀ true
  have h5 := he' q₀ false
  simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, neg_mul, ← sub_eq_add_neg] at h4 h5
  have hy0 : 0 ≤ K' * (θ ^ 2 / a) := by positivity
  obtain ⟨m, hm1, hm2, hm3, hm4⟩ := exists_least_mem_spectrumSet
    (hb.gaugeInvariantFlow hT hs).isSelfAdjoint_generator
    (c := max a (16 / 3 * a - ‖β‖ - K' * (θ ^ 2 / a))) (lt_max_of_lt_left ha) (fun z hz ↦ by
      refine (hlist z hz).imp_right fun ⟨e, he, h6, h7⟩ ↦ ?_
      rw [he, Complex.ofReal_re]
      refine max_le h6 ?_
      rcases h7 with h7 | h7 | h7
      · linarith [(abs_le.1 h7).1]
      · linarith [(abs_le.1 h7).1, norm_nonneg β]
      · nlinarith [mul_pos ha hg, norm_nonneg β]) (he'' (q₀, true)).2
      (ha.trans_le (he'' (q₀, true)).1).ne'
  refine ⟨hs, m, e (q₀, false), ha.trans_le ((le_max_left _ _).trans hm2), hm1,
    fun z hz ↦ (hm4 z hz).imp_right fun h ↦ ⟨im_eq_zero_of_mem_spectrumSet
      (hb.gaugeInvariantFlow hT hs).isSelfAdjoint_generator hz, h⟩, ?_, (he'' _).2, h5,
    fun z hz ↦ (hlist z hz).imp_right fun ⟨e, he, _, h⟩ ↦ ⟨e, he, h⟩⟩
  have h6 := (le_max_right _ _).trans hm2
  have h7 := (abs_le.1 h4).2
  exact abs_le.2 ⟨by linarith, by linarith⟩

end YangMills

end LGT

end
