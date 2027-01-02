/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LowOperators

/-!
# The band of the mesons has a frame by the states of one hop

`SU(N)` with heavy quarks at half filling at strong coupling, on the tori of even period. The band
of the mesons (`LGT.YangMills.IsMesonLink.exists_band_created`) has the property
`LGT.YangMills.MatterSites.HasHopFrame`
(`LGT.YangMills.IsMesonLink.hasHopFrame_of_created`): an orthonormal basis `Φ_e`, labelled by the
links, in which the states of one hop along `l` are `z Φ_l` up to an error that is small and decays
with the distance, and in which the components of the states created by the local operators of
bounded energy decay with the distance from the origin, uniformly in the torus.
-/

open Matrix ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem MatterSites FermionFock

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

omit [DecidableEq ι] in
/-- **The states created by local operators of bounded energy** have components in the basis of the
band that decay with the distance from the origin. -/
theorem IsMesonLink.norm_inner_low_le (hN : 2 ≤ N)
    (hl : IsMesonLink μ T b ev o u₀ f) {L D : ℕ} [NeZero L] (hL : 3 ≤ L) {hL2 : 2 ∣ L} {c : ZMod 2}
    {r : (Fin D → ZMod L) ↪ ℕ} {a j M x K m₀ M' v : ℝ} {q : ℕ}
    (hm : IsFreeModel o (MatterSites.splitEnergy (fun _ ↦ a) ev u₀) (a * j) M (staggering hL2 c) a
        (fundamentalCasimir (Fin N)) ev (Fin N) T (hypercubicTorus L D) (a * j)) (hx : 0 ≤ x)
    (hK : 0 ≤ K) (hv : 0 ≤ v)
    {Φ : (Fin D → ZMod L) × Fin D → ConfigL2 (MatterSites.TorusSite L D) (κ × Finset (Fin N))}
    {Ω : ConfigL2 (MatterSites.TorusSite L D) (κ × Finset (Fin N))}
    (h : HasCreatedStates
      (quarkHoleEnergy o (MatterSites.splitEnergy (fun _ ↦ a) ev u₀) (staggering hL2 c) M (a * j))
      quarkHoleSupport (a * j) (siteClass (hypercubicTorus L D) (hypercubicNeighbours L D))
      (quarkHoleSpace b (hypercubicTorus L D) o (MatterSites.splitEnergy (fun _ ↦ a) ev u₀) (a * j)
        M (staggering hL2 c) (hypercubicNeighbours L D) r) 1 x K m₀
      (staggeredVacuum (Fin N) _ o (staggering hL2 c))
      (mesonState b (hypercubicTorus L D) o (staggering hL2 c) r) Φ (hopSites (hypercubicTorus L D))
        Ω)
    {A : ConfigL2 (MatterSites.TorusSite L D) (κ × Finset (Fin N)) →L[ℂ]
      ConfigL2 (MatterSites.TorusSite L D) (κ × Finset (Fin N))}
    (hA : IsLowOperator b r o (fun k ↦ a * ev k) hL2 c M (a * j) q M' m₀ A)
    (hc : HasEnergyColumn (quarkHoleEnergy o (MatterSites.splitEnergy (fun _ ↦ a) ev u₀)
      (staggering hL2 c) M (a * j)) quarkHoleSupport (a * j) (originSites L D q) A (v / (a * j)))
    (e : (Fin D → ZMod L) × Fin D) :
    ‖⟪Φ e, A Ω⟫_ℂ‖ ≤ (m₀ * Real.exp ((originSites 0 D q).card) +
      x * (K * (Real.exp ((originSites 0 D q).card) * v) + 1)) *
        Real.exp (-((hypercubicNeighbours L D).dist 0 e.1 / 4)) := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Fact (1 < L) := ⟨by omega⟩
  have hU := specialUnitaryHom_mem (n := Fin N)
  have hJ := hm.pos
  have hm₀ : 0 ≤ m₀ := (norm_nonneg _).trans hA.norm_le
  have hmem := hA.mem_quarkHoleSpace (fun g ↦ (hl.basis.isAdjoint_translations g).1)
    (u := MatterSites.splitEnergy (fun _ ↦ a) ev u₀) (Ji := a * j) (M₁ := M)
    (s := staggering hL2 c)
  obtain ⟨ζ, -, hζ, H⟩ := h
  have h0 : (.inr 0 : MatterSites.TorusSite L D) ∈ originSites L D q :=
    mem_originSites.2 (by simp [siteBase, cubeNorm])
  have h1 := H _ ⟨_, h0⟩ originSites_mem_siteClass A hmem hA.isSelfAdjoint hA.norm_le _
    (div_nonneg hv hJ.le) hc e
  set w := Real.exp (-((hypercubicNeighbours L D).dist 0 e.1 / 4)) with hw
  have hd0 : (0 : ℝ) ≤ (hypercubicNeighbours L D).dist 0 e.1 := Nat.cast_nonneg _
  -- the unperturbed states
  have h2 : ‖ζ * ⟪mesonState b (hypercubicTorus L D) o (staggering hL2 c) r e,
      A (ketL2 (staggeredVacuum (Fin N) _ o (staggering hL2 c)))⟫_ℂ‖ ≤
        m₀ * Real.exp ((originSites 0 D q).card) * w := by
    by_cases he : (.inl e : MatterSites.TorusSite L D) ∈ originSites L D q
    · have h3 : ((hypercubicNeighbours L D).dist 0 e.1 : ℝ) ≤ (originSites 0 D q).card := by
        exact_mod_cast (dist_lt_of_mem_originSites he).le
      have h4 : 1 ≤ Real.exp ((originSites 0 D q).card) * w := by
        rw [hw, ← Real.exp_add]
        exact Real.one_le_exp (by linarith)
      have h6 : ‖⟪mesonState b (hypercubicTorus L D) o (staggering hL2 c) r e,
          A (ketL2 (staggeredVacuum (Fin N) _ o (staggering hL2 c)))⟫_ℂ‖ ≤ m₀ := by
        refine (norm_inner_le_norm _ _).trans ?_
        rw [(hm.orthonormal_mesonState r hU hl.unitary hl.basis).1 e, one_mul]
        refine (A.le_opNorm _).trans ?_
        rw [norm_ketL2_eq_one, mul_one]
        exact hA.norm_le
      rw [norm_mul]
      calc _ ≤ 1 * m₀ := by gcongr
        _ = m₀ * 1 := by ring
        _ ≤ m₀ * (Real.exp ((originSites 0 D q).card) * w) := by gcongr
        _ = _ := by ring
    · have h5 : ⟪mesonState b (hypercubicTorus L D) o (staggering hL2 c) r e,
          A (ketL2 (staggeredVacuum (Fin N) _ o (staggering hL2 c)))⟫_ℂ = 0 := by
        refine MatterSites.inner_apply_eq_zero fun x y hx hy ↦ ?_
        have hy' : y = staggeredVacuum (Fin N) _ o (staggering hL2 c) := by_contra fun h ↦ hy (by
          rw [ketL2_apply, ite_eq_right h])
        have h6 : (.inl e : MatterSites.TorusSite L D) ∈
            excitedSites (staggeredVacuum (Fin N) _ o (staggering hL2 c)) x := by
          rw [hm.excitedSites_eq hU hl.basis (hm.isMesonConfig r hU hl.unitary hl.basis hx)]
          exact inl_mem_hopSites.2 rfl
        rw [hy']
        let _ := rankOrder r
        exact apply_eq_zero_of_mem_fermionRegion ((mem_freeSpace r).1
          ((mem_quarkHoleSpace r originSites_mem_siteClass).1 hmem)).1
            ⟨_, he, mem_excitedSites.1 h6⟩
      rw [h5, mul_zero, norm_zero]
      positivity
  have h3 := (norm_le_norm_sub_add _ _).trans (add_le_add h1 h2)
  refine h3.trans ?_
  have h4 : ((hypercubicNeighbours L D).dist 0 e.1 : ℝ) + 1 ≤
      coverSize (siteClass (hypercubicTorus L D) (hypercubicNeighbours L D))
        (originSites L D q ∪ hopSites (hypercubicTorus L D) e) := by
    exact_mod_cast dist_lt_coverSize (Λ := siteLattice (hypercubicTorus L D)) (e := .inr 0)
      (e' := .inl e) (by rw [Fintype.card_sum]; exact Nat.le_add_left _ _)
      (Finset.mem_union_left _ h0) (Finset.mem_union_right _ (inl_mem_hopSites.2 rfl))
  have h5 : Real.exp (-(1 / 2 * (coverSize (siteClass (hypercubicTorus L D)
      (hypercubicNeighbours L D)) (originSites L D q ∪ hopSites (hypercubicTorus L D) e) : ℝ))) ≤
        w := Real.exp_le_exp.2 (by linarith)
  have h6 : Real.exp (1 * ((originSites L D q).card : ℝ)) ≤
      Real.exp ((originSites 0 D q).card) := by
    rw [one_mul]
    exact Real.exp_le_exp.2 (by exact_mod_cast card_originSites_le)
  rw [div_mul_cancel₀ _ hJ.ne', add_mul (m₀ * _), add_comm]
  refine add_le_add_right ?_ _
  rw [mul_right_comm]
  gcongr

variable (b ev o u₀) in
/-- **The second order of the energy of the mesons** on all tori of even period. -/
abbrev mesonLinkMatrix {D : ℕ} (ρ a : ℝ) : LinkMatrix D :=
  fun _ _ hL c r β t ↦ mesonSecondForm b ev o u₀ r (staggering hL c) ρ a β t

/-- **The bands of the mesons on all tori, with their frames.** The energies of the band are within
`K θ² / a` of `m = (2 ρ + C_F) a` above the ground state and the other energies are at least
`m + g a`. The frames are those of `LGT.YangMills.MatterSites.HasHopFrame`, with the error
`K θ / a`. -/
theorem IsMesonLink.exists_hopFrame (hN : 2 ≤ N) (hT : IsColourBasis T)
    (hl : IsMesonLink μ T b ev o u₀ f) {D : ℕ} (hD : 1 ≤ D) {ρ : ℝ}
    (hρ : (N + 1 : ℝ) / (4 * N) < ρ) (hρ' : ρ < 3 / 2 * fundamentalCasimir (Fin N)) :
    ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧ ∀ {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a →
      (K * (θ / a) ≤ 1 / 4 → HasHopBand b D o (fun k ↦ a * ev k) (ρ * a) (a * idleNumber N ρ) θ
        ((2 * ρ + fundamentalCasimir (Fin N)) * a) (K * (θ ^ 2 / a))
        ((2 * ρ + fundamentalCasimir (Fin N)) * a + g * a) (1 / 4)) ∧
      ∃ C : ℕ → ℝ → ℝ → ℝ, (∀ q M' m₀, 0 ≤ C q M' m₀) ∧
        HasHopFrame b D o (fun k ↦ a * ev k) (ρ * a) (a * idleNumber N ρ) θ
          ((2 * ρ + fundamentalCasimir (Fin N)) * a) (K * (θ ^ 2 / a))
          ((2 * ρ + fundamentalCasimir (Fin N)) * a + g * a) (K * (θ / a)) (K * (θ ^ 3 / a ^ 2))
          (mesonLinkMatrix b ev o u₀ ρ a) C := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hρ0 : 0 < ρ := lt_trans (by positivity) hρ
  have hj : 0 < idleNumber N ρ := by rw [idleNumber]; positivity
  have hN1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ N))
  obtain ⟨x₀, K, Q, K', g, hx₀, hK, hQ, hK', hg, hQK, H⟩ :=
    hl.exists_band_created hN hT hD hρ hρ'
  refine ⟨x₀, K, g, hx₀, hK, hg, fun {a θ} ha hθ hle ↦ ?_⟩
  have hx : 0 ≤ Q * (θ / a) := by positivity
  have hQK' : Q * (θ / a) * hopConstant N K' ≤ K * (θ / a) :=
    (mul_right_comm _ _ _).trans_le (mul_le_mul_of_nonneg_right hQK (by positivity))
  have hsum : ∀ {L : ℕ} [NeZero L] (hL : 2 ∣ L) (c : ZMod 2),
      (fun x : MatterSites.TorusSite L D → κ × Finset (Fin N) ↦ ∑ c', siteEnergies o
        (fun k ↦ a * ev k) (staggering hL c) (ρ * a) (a * idleNumber N ρ) c' (x c')) =
          quarkHoleTotal N ev o u₀ (staggering hL c) ρ a := fun hL c ↦
    funext fun x ↦ sum_siteEnergies_eq_quarkHoleTotal _ ρ a x
  constructor
  · intro hK4 L _ hL3 hL c r β t hβ ht
    obtain ⟨hfree, -, Ψ, E, hE, H₁⟩ := H hL3 r ha hθ hle (staggering_dst hL c) hβ ht
    obtain ⟨Φ, t', hI, hcr, -⟩ := H₁ (2 * N * 1) (by positivity)
    obtain ⟨ζ, hζ, -, hhop⟩ := hl.exists_created_hop hN hL3 r hfree hx hK'.le hcr
    refine ⟨_, Ψ, E, Φ, t', ?_, fun k ↦ ?_, fun l ↦ ?_⟩
    · simp only [latticeTerm_eq_quarkTerm]
      rw [hsum, ← add_assoc]
      exact hI
    · have h5 := hE k.succ (Fin.succ_ne_zero k)
      rwa [← sub_sub] at h5
    · have h5 := (hhop l l).trans (mul_le_mul_of_nonneg_right hQK' (Real.exp_pos _).le)
      rw [ite_eq_left rfl, SimpleGraph.dist_self, Nat.cast_zero, zero_div, neg_zero, Real.exp_zero,
        mul_one] at h5
      have h6 : 1 / 2 ≤ ‖ζ * ((Real.sqrt N : ℝ) : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        nlinarith
      have h7 := norm_sub_norm_le (ζ * ((Real.sqrt N : ℝ) : ℂ)) ⟪Φ l, unitHop b r l (Ψ 0)⟫_ℂ
      rw [norm_sub_rev] at h7
      rw [linkHop, latticeTerm_eq_quarkTerm]
      change 1 / 4 ≤ ‖⟪Φ l, unitHop b r l (Ψ 0)⟫_ℂ‖
      linarith
  choose v hv hcol using fun (q : ℕ) (M' : ℝ) (m₀ : {m₀ : ℝ // 0 ≤ m₀}) ↦
    exists_hasEnergyColumn (d := D) (n := Fin N) (b := b) (o := o) (u₀ := u₀) ha
      (hl.basis.ev_nonneg hC) hl.basis.finite (M := ρ * a) (by positivity)
        (J := a * idleNumber N ρ) (by positivity) q M' m₀ m₀.property
  refine ⟨fun q M' m₀ ↦ if h : 0 ≤ m₀ then m₀ * Real.exp ((originSites 0 D q).card) +
      Q * (θ / a) * (K' * (Real.exp ((originSites 0 D q).card) * v q M' ⟨m₀, h⟩) + 1) else 0,
    fun q M' m₀ ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with hm₀
    · have := hv q M' ⟨m₀, hm₀⟩
      positivity
    · exact le_rfl
  intro L _ hL3 hL c r β t hβ ht
  obtain ⟨hfree, -, Ψ, E, hE, H₁⟩ := H hL3 r ha hθ hle (staggering_dst hL c) hβ ht
  obtain ⟨Φ, t', hI, -, -⟩ := H₁ 0 le_rfl
  refine ⟨_, Ψ, E, Φ, t', ?_, fun k ↦ ?_, fun m₀ hm₀ ↦ ?_⟩
  · simp only [latticeTerm_eq_quarkTerm]
    rw [hsum, ← add_assoc]
    exact hI
  · have h5 := hE k.succ (Fin.succ_ne_zero k)
    rwa [← sub_sub] at h5
  obtain ⟨Φ', t'', hI', hcr, ht''⟩ := H₁ (max m₀ (2 * N * 1)) (le_max_of_le_left hm₀)
  obtain ⟨ζ, hζ, hζ', hhop⟩ := hl.exists_created_hop hN hL3 r hfree hx hK'.le
    (hcr.mono_norm (le_max_right _ _))
  refine ⟨Φ', ζ * ((Real.sqrt N : ℝ) : ℂ), hI'.frame_orthonormal, hI'.span_eq.trans hI.span_eq.symm,
    ?_, ?_, fun e' l ↦ ?_, ⟨t'' - ((E 0 + (2 * ρ + fundamentalCasimir (Fin N)) * a : ℝ) : ℂ) • 1,
      fun j x ↦ ?_, fun e' l ↦ ?_, fun e' l ↦ ?_⟩, fun q M' A hA e' ↦ ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Fintype.card_fin]
    nlinarith
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Fintype.card_fin]
    nlinarith
  · rw [linkHop, latticeTerm_eq_quarkTerm]
    exact (hhop e' l).trans (mul_le_mul_of_nonneg_right hQK' (Real.exp_pos _).le)
  · simp only [latticeTerm_eq_quarkTerm]
    have h1 := hI'.hopping j x
    rw [← congrFun (hsum hL c) x] at h1
    rw [h1]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, sub_add_cancel]
  · simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero] using (ht'' e' l).1
  · simpa only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero] using (ht'' e' l).2.2
  · dsimp only
    rw [dite_eq_left hm₀]
    exact hl.norm_inner_low_le hN hL3 hfree hx hK'.le (hv q M' ⟨m₀, hm₀⟩)
      (hcr.mono_norm (le_max_left _ _)) hA (hcol q M' ⟨m₀, hm₀⟩ hA) e'

end YangMills

end LGT

end
