/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDHypercubicLimit
import LGTLean.Examples.TorusSector

/-!
# Couplings far from an observable on a torus

Quarks at half filling on a torus of even period with a uniform gap
(`LGT.YangMills.MatterSites.IsQuarkSector`). Let the observable `A` be an even operator on sites
with coordinates at most `m`, and let `A` commute with the projection on the neutral gauge-invariant
states. The mean value of `A` in the ground state changes by at most `‖A‖` times

`LGT.YangMills.MatterSites.cubeError = 8 e^{μ (m + 3) / 2} S(μ / 4) e^{-μ k / 4}`

if all couplings outside the cube with the coordinates `-k, …, k` are switched off or on
(`LGT.YangMills.MatterSites.IsQuarkSector.norm_sub_cube_le`). The rate `μ` and the number `S` do not
depend on the torus. The bound is not optimized.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PatternGap LGT.ProductVacuum
open scoped lp TensorProduct InnerProductSpace

noncomputable section

namespace LGT

open LocalNet UniformTrotter

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem FermionFock

variable {d L k : ℕ}

/-! ### Sums over the terms -/

/-- `Σ_v e^{-ν |v|}` over the vertices of `ℤ^d`, times the number of the terms with one base
point. -/
def termSum (d : ℕ) (ν : ℝ) : ℝ :=
  Fintype.card ({μν : Fin d × Fin d // μν.1 < μν.2} ⊕ Fin d) *
    ∑' v : Fin d → ZMod 0, Real.exp (-(ν * cubeNorm v))

theorem summable_exp_cubeNorm {ν : ℝ} (hν : 0 < ν) :
    Summable fun v : Fin d → ZMod 0 ↦ Real.exp (-(ν * cubeNorm v)) :=
  CompactQED.summable_exp_coordNorm hν

theorem termSum_nonneg (ν : ℝ) : 0 ≤ termSum d ν :=
  mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg fun _ ↦ (Real.exp_nonneg _))

/-- The sum over the terms of a torus is bounded uniformly in the period. -/
theorem sum_exp_termBase_le [NeZero L] {ν : ℝ} (hν : 0 < ν) :
    ∑ i : TorusTerm L d, Real.exp (-(ν * cubeNorm (termBase i))) ≤ termSum d ν := by
  have h1 : ∑ v : Fin d → ZMod L, Real.exp (-(ν * cubeNorm v)) ≤
      ∑' v : Fin d → ZMod 0, Real.exp (-(ν * cubeNorm v)) := by
    refine le_trans (le_of_eq ?_) ((summable_exp_cubeNorm hν).sum_le_tsum
      (Finset.univ.map (cubeLift d L)) fun _ _ ↦ Real.exp_nonneg _)
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [cubeNorm_cubeLift]
  have h2 : ∑ i : TorusTerm L d, Real.exp (-(ν * cubeNorm (termBase i))) =
      Fintype.card ({μν : Fin d × Fin d // μν.1 < μν.2} ⊕ Fin d) *
        ∑ v : Fin d → ZMod L, Real.exp (-(ν * cubeNorm v)) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [termBase, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Fintype.card_sum, Nat.cast_add, add_mul, Finset.mul_sum,
      Finset.sum_add_distrib]
  rw [h2, termSum]
  exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)

/-- **The error of a cube**: the bound for the change of the mean value of an operator of norm one
on sites with coordinates at most `m`, if the couplings outside the cube with the coordinates
`-k, …, k` are changed, for the rate `μ`. -/
def cubeError (d : ℕ) (μ : ℝ) (m k : ℕ) : ℝ :=
  8 * (Real.exp (μ * (m + 3) / 2) * termSum d (μ / 4)) * Real.exp (-(μ / 4 * k))

theorem cubeError_nonneg (μ : ℝ) (m k : ℕ) : 0 ≤ cubeError d μ m k := by
  have := termSum_nonneg (d := d) (μ / 4)
  unfold cubeError
  positivity

theorem tendsto_cubeError {μ : ℝ} (hμ : 0 < μ) (m : ℕ) :
    Filter.Tendsto (cubeError d μ m) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun k : ℕ ↦ Real.exp (-(μ / 4 * k))) Filter.atTop (nhds 0) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    exact Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  have h2 := h1.const_mul (8 * (Real.exp (μ * (m + 3) / 2) * termSum d (μ / 4)))
  rw [mul_zero] at h2
  exact h2

/-- The sum over the terms outside a cube. -/
theorem sum_exp_steps_le [NeZero L] {μ : ℝ} (hμ : 0 < μ) (m : ℕ) {F : Finset (TorusTerm L d)}
    (hF : ∀ i ∈ F, k ≤ cubeNorm (termBase i)) :
    8 * ∑ i ∈ F, Real.exp (-(((cubeNorm (termBase i) - m - 2) / 2 : ℕ) * μ)) ≤
      cubeError d μ m k := by
  have h1 : ∀ i ∈ F, Real.exp (-(((cubeNorm (termBase i) - m - 2) / 2 : ℕ) * μ)) ≤
      Real.exp (μ * (m + 3) / 2) * Real.exp (-(μ / 4 * k)) *
        Real.exp (-(μ / 4 * cubeNorm (termBase i))) := fun i hi ↦ by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 : (cubeNorm (termBase i) : ℝ) ≤
        2 * ((cubeNorm (termBase i) - m - 2) / 2 : ℕ) + m + 3 := by
      exact_mod_cast (by omega : cubeNorm (termBase i) ≤
        2 * ((cubeNorm (termBase i) - m - 2) / 2) + m + 3)
    have h3 : (k : ℝ) ≤ cubeNorm (termBase i) := by exact_mod_cast hF i hi
    nlinarith
  have h2 : ∑ i ∈ F, Real.exp (-(μ / 4 * cubeNorm (termBase i))) ≤ termSum d (μ / 4) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
      fun _ _ _ ↦ Real.exp_nonneg _).trans (sum_exp_termBase_le (by positivity))
  calc _ ≤ 8 * ∑ i ∈ F, Real.exp (μ * (m + 3) / 2) * Real.exp (-(μ / 4 * k)) *
        Real.exp (-(μ / 4 * cubeNorm (termBase i))) := by
        gcongr with i hi
        exact h1 i hi
    _ = 8 * (Real.exp (μ * (m + 3) / 2) * Real.exp (-(μ / 4 * k)) *
        ∑ i ∈ F, Real.exp (-(μ / 4 * cubeNorm (termBase i)))) := by
        rw [Finset.mul_sum (s := F) (a := Real.exp (μ * (m + 3) / 2) * Real.exp (-(μ / 4 * k)))]
    _ ≤ 8 * (Real.exp (μ * (m + 3) / 2) * Real.exp (-(μ / 4 * k)) * termSum d (μ / 4)) := by gcongr
    _ = _ := by rw [cubeError]; ring

/-! ### The comparison -/

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {o : κ} {f : κ → ℕ} {e : κ → ℝ} {M J θ gap : ℝ}

/-- The rate of the decay, for a gap `g` and terms of norm at most `J`. -/
def cubeRate (d : ℕ) (g J : ℝ) : ℝ :=
  g ^ 2 / (g ^ 2 + 2 * (2 * Real.exp 1 * (4 : ℕ) * (termDegree d * J)) ^ 2)

theorem cubeRate_pos {g : ℝ} (hg : 0 < g) (J : ℝ) : 0 < cubeRate d g J := by
  unfold cubeRate
  positivity

theorem termDegree_pos (hd : 0 < d) : 0 < termDegree d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact Nat.mul_pos (Nat.succ_pos d) Fintype.card_pos

omit [LinearOrder n] in
/-- The energies of the sites are on-site on a torus. -/
theorem isOnSite_sum_siteEnergies [NeZero L] (r : (Fin d → ZMod L) ↪ ℕ)
    (u : TorusSite L d → κ × Finset n → ℝ) :
    IsOnSite (stringNet (isOddOrder_vertexStrings (E := (Fin d → ZMod L) × Fin d) (κ := κ)
      (mem_rankStrings_iff_notMem r) (fockSign (Fin d → ZMod L) n) ∅))
        fun x ↦ ∑ c, u c (x c) := by
  rcases isEmpty_or_nonempty (TorusSite L d → κ × Finset n) with h0 | ⟨⟨x₀⟩⟩
  · exact fun Y A hA t ↦ by
      convert hA using 1
      exact ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ h0.elim x)
  have h1 : ∀ x : TorusSite L d → κ × Finset n, ∑ c, u c (x c) =
      tailEnergy u x + (∑ c, u c (x₀ c) - tailEnergy u x₀) := fun x ↦ by
    have h2 := tailEnergy_sub u (x := x) (y := x₀) (Y := Finset.univ)
      fun c hc ↦ (hc (Finset.mem_univ c)).elim
    rw [Finset.sum_sub_distrib] at h2
    linarith
  obtain ⟨a, ha⟩ : ∃ a, a = ∑ c, u c (x₀ c) - tailEnergy u x₀ := ⟨_, rfl⟩
  refine .of_add fun Y ↦ ⟨fun x ↦ ∑ c ∈ Y, u c (x c),
    fun x ↦ (tailEnergy u x - ∑ c ∈ Y, u c (x c)) + a, fun x ↦ by rw [h1, ha]; ring,
      mulOp_sum_mem_stringRegion u Y, fun q hq A hA ↦ ?_⟩
  exact commute_mulOp_tailEnergy_sub u Y (fun z ↦ q (z + a)) (fun _ ↦ hq _) hA

/-- The terms of the cube. -/
theorem le_cubeNorm_of_notMem (h : CubeFits k L) {i : TorusTerm L d}
    (hi : i ∉ Finset.univ.map (cubeTerm h)) : k ≤ cubeNorm (termBase i) := by
  by_contra! h1
  obtain ⟨i', rfl⟩ := exists_cubeTerm h (i := i) h1
  exact hi (Finset.mem_map_of_mem _ (Finset.mem_univ i'))

/-- **The couplings outside a cube change the ground state on a torus little**, uniformly in the
torus. -/
theorem IsQuarkSector.norm_sub_cube_le [NeZero L] [Countable κ] (hd : 0 < d)
    (H : IsQuarkSector b d f o e M J θ gap) (hL3 : 3 ≤ L) (h : CubeFits k L) (hL : 2 ∣ L)
    (c : ZMod 2) (r : (Fin d → ZMod L) ↪ ℕ) {β : PlaquetteIndex L d → ℂ}
    {t : (Fin d → ZMod L) × Fin d → ℂ} (hβ : ∀ p, ‖β p‖ ≤ θ) (ht : ∀ l, ‖t l‖ ≤ θ)
    {F : Finset (TorusTerm L d)} (hF : Finset.univ.map (cubeTerm h) ⊆ F)
    {Ω Ω' : ConfigL2 (TorusSite L d) (κ × Finset n)} {E E' : ℝ}
    (hΩ : IsSectorGroundState (neutralProj b (hypercubicTorus L d) o (staggering hL c))
      (fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c'))
      ((torusInteraction (d := d) H.unitary H.link r β t).hamiltonianOn
        (Finset.univ.map (cubeTerm h))) Ω E gap)
    (hΩ' : IsSectorGroundState (neutralProj b (hypercubicTorus L d) o (staggering hL c))
      (fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c'))
      ((torusInteraction (d := d) H.unitary H.link r β t).hamiltonianOn F) Ω' E' gap)
    {Y : Finset (TorusSite L d)} {m : ℕ} (hY : ∀ c ∈ Y, cubeNorm (siteBase c) ≤ m)
    {A : ConfigL2 (TorusSite L d) (κ × Finset n) →L[ℂ] ConfigL2 (TorusSite L d) (κ × Finset n)}
    (hA : A ∈ stringRegion (vertexParity (E := (Fin d → ZMod L) × Fin d) (κ := κ) (fockSign _ n) ∅)
      (vertexStrings _ (rankStrings r)) Y)
    (hPA : Commute (neutralProj b (hypercubicTorus L d) o (staggering hL c)) A) :
    ‖vectorFunctional Ω' A - vectorFunctional Ω A‖ ≤
      cubeError d (cubeRate d gap (2 * θ * Fintype.card n)) m k * ‖A‖ := by
  classical
  have : Countable (TorusSite L d → κ × Finset n) := inferInstance
  set F₀ : Finset (TorusTerm L d) := Finset.univ.map (cubeTerm h) with hF₀
  choose ψ E'' hψ using H.exists_groundState hL3 hL c r hβ ht
  by_cases hne : F = F₀
  · -- the two ground states are equal up to a phase
    subst hne
    have h1 : vectorFunctional Ω' A = vectorFunctional Ω A := by
      have key : ∀ {Ω₁ Ω₂ : ConfigL2 (TorusSite L d) (κ × Finset n)} {E₁ E₂ : ℝ}, E₂ ≤ E₁ →
          IsSectorGroundState (neutralProj b (hypercubicTorus L d) o (staggering hL c))
            (fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c'))
            ((torusInteraction (d := d) H.unitary H.link r β t).hamiltonianOn F₀) Ω₁ E₁ gap →
          IsSectorGroundState (neutralProj b (hypercubicTorus L d) o (staggering hL c))
            (fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c'))
            ((torusInteraction (d := d) H.unitary H.link r β t).hamiltonianOn F₀) Ω₂ E₂ gap →
          vectorFunctional Ω₂ A = vectorFunctional Ω₁ A := fun hE h1 h2 ↦ by
        have h3 := h1.eq_smul_of_eigen h2.apply_eq h2.eigen (by linarith [H.gap_pos])
        refine vectorFunctional_eq_of_smul ?_ h3 A
        have h4 := congrArg norm h3
        rwa [norm_smul, h1.norm_eq_one, h2.norm_eq_one, mul_one, eq_comm] at h4
      rcases le_total E' E with hE | hE
      · exact key hE hΩ hΩ'
      · exact (key hE hΩ' hΩ).symm
    rw [h1, sub_self, norm_zero]
    exact mul_nonneg (cubeError_nonneg _ _ _) (norm_nonneg _)
  set ψ' := Function.update (Function.update ψ F₀ Ω) F Ω' with hψ'
  have hψ'' : ∀ F', ∃ E, IsSectorGroundState (neutralProj b (hypercubicTorus L d) o
      (staggering hL c)) (fun x ↦ ∑ c', siteEnergies o e (staggering hL c) M J c' (x c'))
        ((torusInteraction (d := d) H.unitary H.link r β t).hamiltonianOn F') (ψ' F') E gap :=
    fun F' ↦ by
      by_cases h1 : F' = F
      · subst h1
        rw [hψ', Function.update_self]
        exact ⟨E', hΩ'⟩
      by_cases h2 : F' = F₀
      · subst h2
        rw [hψ', Function.update_of_ne h1, Function.update_self]
        exact ⟨E, hΩ⟩
      · rw [hψ', Function.update_of_ne h1, Function.update_of_ne h2]
        exact ⟨_, hψ F'⟩
  have hU := isUniform_torusInteraction (d := d) H.unitary H.link H.coupling_nonneg r hβ ht
  have hball := notMem_ball_of_cubeNorm (S := latticeSites L d)
    (N := fun c ↦ cubeNorm (siteBase c)) (base := fun i ↦ cubeNorm (termBase i))
    (fun i s hs ↦ (siteNorm_le hs).1) (fun i s hs ↦ (siteNorm_le hs).2) latticeSites_nonempty hY
  have h1 := norm_vectorFunctional_sub_le_of_subset_sector (H.isSector hL c)
    (H.commute_latticeTerm hL c r β t) (H.sum_siteEnergies_nonneg _) hψ'' H.gap_pos hU H.small
    (termDegree_pos hd) (by norm_num) (isOnSite_sum_siteEnergies r _) hA hPA hball hF
  rw [hψ', Function.update_self, Function.update_of_ne (Ne.symm hne), Function.update_self] at h1
  refine h1.trans ?_
  have h2 := sum_exp_steps_le (L := L) (d := d) (k := k)
    (cubeRate_pos (d := d) H.gap_pos (2 * θ * Fintype.card n)) m (F := F \ F₀)
    fun i hi ↦ le_cubeNorm_of_notMem h (Finset.mem_sdiff.1 hi).2
  calc _ = (8 * ∑ i ∈ F \ F₀, Real.exp (-(((cubeNorm (termBase i) - m - 2) / 2 : ℕ) *
        cubeRate d gap (2 * θ * Fintype.card n)))) * ‖A‖ := by rw [cubeRate]; ring
    _ ≤ _ := by gcongr

end MatterSites

end YangMills

end LGT

end
