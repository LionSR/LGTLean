/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.Diamagnetic
import LGTLean.Models.YangMills.FluxTail
import LGTLean.Net.SubspaceEnergy

/-!
# The least energy of the pure theory is that of the gauge-invariant states

Let `H = Σ_e a_e E_e² + Σ_p (β_p Tr U_p + β̄_p Tr U_p†)`, `a_e > 0`, be the Hamiltonian of the pure
theory with a compact gauge group on a finite lattice, with arbitrary coefficients `β_p`. Its least
energy on the gauge-invariant states is its least energy on all states
(`LGT.YangMills.minMaxValue_physical_zero_eq_leastEnergy`), at every coupling. So in the bounds of
`LGTLean/Models/YangMills/FluxTail.lean` the excitation energy on the gauge-invariant states is
measured from the least energy on these states.

*Proof.* Let `ψ` be a normalized state with energy close to the least energy `E₀`. By the
diamagnetic inequality there is a state `f ≥ |ψ|` with nearly the same energy and norm
(`LGT.YangMills.exists_diamagnetic`). The integral of `|ψ|` has a lower bound that depends only on
the bound for the energy, because a part of `ψ` with bounded electric energy, which is a
combination of finitely many bounded functions, has norm at least `1/√2`
(`LGT.YangMills.exists_le_integral_norm_wave`). Hence `f` has an overlap with the constant function
that is bounded from below. The constant function is gauge invariant, so the energies agree
(`ManyBody.le_of_forall_exists_overlap`).

At strong coupling the equality is `LGT.YangMills.minMaxValue_physical_zero_eq` together with the
gap on all states. With charges at the vertices the two energies differ in general.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D} (hT : IsColourBasis T) {a : E → ℝ} (ha : ∀ e, 0 < a e) {P : Type*}
  [Fintype P] (β : P → ℂ) (plaq : P → Σ x : V, Λ.Path x x)

include hD hU hT ha

/-- **The integral of `|ψ|` is bounded from below** for normalized states of bounded energy. -/
theorem exists_le_integral_norm_wave (r : ℝ) : ∃ c > 0,
    ∀ ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D),
      (latticeInner (noMatterBasis V) μ ψ ψ).re = 1 →
      (latticeInner (noMatterBasis V) μ ψ
        (couplingHamiltonian Λ (noMatter V D) T a β plaq ψ)).re ≤ r →
      c ≤ ∫ u : E → G, ‖wave ψ u‖ ∂Measure.pi fun _ ↦ μ := by
  classical
  obtain ⟨κ, b, ev, hb, hev, hev0, hevfin, h⟩ :=
    exists_basis_isDiagonalAddTerms (Λ := Λ) (noMatterBasis V) μ hD hU (noMatter V D) β plaq hT
  set B := productBasis (noMatterBasis V) fun _ : E ↦ b with hB
  set K := ∑ p, 2 * ‖β p‖ * (Fintype.card n : ℝ) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun p _ ↦ by positivity
  set ω := fun q : (V → Unit) × (E → κ) ↦ ∑ e, a e * ev (q.2 e) with hω
  have hω0 : ∀ q, 0 ≤ ω q := fun q ↦
    Finset.sum_nonneg fun e _ ↦ mul_nonneg (ha e).le (hev0 _)
  set R := 2 * (|r| + 2 * K + 1) with hR
  have hR0 : 0 < R := by positivity
  have hfin : {q | ω q ≤ R}.Finite := finite_sum_mul_le hev0 hevfin ha R
  -- the functions of the finite set are bounded
  choose C hC using fun q ↦ isCompact_univ.exists_bound_of_continuousOn
    (continuous_wave hD (B q)).continuousOn
  have hC0 : ∀ q, 0 ≤ C q := fun q ↦ (norm_nonneg _).trans (hC q (fun _ ↦ 1) (Set.mem_univ _))
  set S := ∑ q ∈ hfin.toFinset, C q with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun q _ ↦ hC0 q
  refine ⟨1 / (2 * (S + 1)), by positivity, fun ψ hψ1 hψr ↦ ?_⟩
  have hlat : ∀ φ χ, latticeInner (noMatterBasis V) μ φ χ = basisInner B φ χ := fun φ χ ↦
    latticeInner_eq_basisInner (noMatterBasis V) μ hD hU hb φ χ
  have hnorm : ‖toL2 B ψ‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← re_basisInner_self, ← hlat, hψ1]
  -- the part of bounded electric energy
  set φ := cutoffEnd B (fun q ↦ ω q ≤ R) ψ with hφ
  have hhalf : 1 / 2 ≤ ‖toL2 B φ‖ ^ 2 :=
    (h a).half_le_sq_norm_cutoffEnd hω0 hnorm (by rwa [hlat] at hψr) hR
  -- it is a bounded function
  have hsup : ∀ u, ‖wave φ u‖ ≤ S := fun u ↦ by
    have h1 : φ = ∑ q ∈ hfin.toFinset, B.repr ψ q • B q := by
      refine B.ext_elem fun k ↦ ?_
      rw [hφ, repr_cutoffEnd, map_sum, Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply]
    have h2 : wave φ u = ∑ q ∈ hfin.toFinset, B.repr ψ q * wave (B q) u := by
      rw [h1, wave, map_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by rw [map_smul, smul_eq_mul]; rfl
    rw [h2]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    rw [norm_mul]
    have h3 : ‖B.repr ψ q‖ ≤ 1 := by
      have h4 := lp.norm_apply_le_norm two_ne_zero (toL2 B ψ) q
      rw [toL2_apply] at h4
      exact h4.trans_eq hnorm
    exact (mul_le_mul h3 (hC q u (Set.mem_univ _)) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  -- the overlap of the state with this part
  have h1 : ‖toL2 B φ‖ ^ 2 = ‖basisInner B φ ψ‖ := by
    have h2 : basisInner B φ ψ = basisInner B φ φ := by
      have h3 := basisInner_sub_cutoffEnd (b := B) (p := fun q ↦ ω q ≤ R) ψ
        (cutoffEnd_mem (b := B) (p := fun q ↦ ω q ≤ R) ψ)
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h3
      rw [← star_basisInner, hφ, h3, star_basisInner]
    rw [h2, ← ofReal_norm_toL2_sq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have h2 : ‖basisInner B φ ψ‖ ≤ S * ∫ u : E → G, ‖wave ψ u‖ ∂Measure.pi fun _ ↦ μ := by
    rw [← hlat, latticeInner_eq_wave, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integrable_norm_wave μ hD ψ).const_mul S)
      (.of_forall fun u ↦ ?_)
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_right (hsup u) (norm_nonneg _)
  have h3 : 0 ≤ ∫ u : E → G, ‖wave ψ u‖ ∂Measure.pi fun _ ↦ μ :=
    integral_nonneg fun u ↦ norm_nonneg _
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- For every state `ψ` and `η > 0` there is a state `f` with nearly the same norm and energy, whose
overlap with the constant function is at least the integral of `|ψ|`. -/
theorem exists_overlap_pureVacuum (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) {η : ℝ}
    (hη : 0 < η) : ∃ f : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D),
      (latticeInner (noMatterBasis V) μ ψ ψ).re ≤ (latticeInner (noMatterBasis V) μ f f).re ∧
      (latticeInner (noMatterBasis V) μ f f).re ≤
        (latticeInner (noMatterBasis V) μ ψ ψ).re + η ∧
      (latticeInner (noMatterBasis V) μ f
        (couplingHamiltonian Λ (noMatter V D) T a β plaq f)).re ≤
        (latticeInner (noMatterBasis V) μ ψ
          (couplingHamiltonian Λ (noMatter V D) T a β plaq ψ)).re + η ∧
      ∫ u : E → G, ‖wave ψ u‖ ∂(Measure.pi fun _ ↦ μ) ≤
        ‖latticeInner (noMatterBasis V) μ (pureVacuum D V E) f‖ := by
  classical
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  have hHT : couplingHamiltonian Λ (noMatter V D) T a β plaq =
      couplingHamiltonian Λ (noMatter V D) T' a β plaq := by
    rw [couplingHamiltonian, couplingHamiltonian, casimir_eq_casimir hT hT']
  rw [hHT]
  obtain ⟨f, hf, hf1, hf2, hf3⟩ := exists_diamagnetic (Λ := Λ) μ hU T' hTh β plaq hD
    (fun e ↦ (ha e).le) ψ hη
  refine ⟨f, hf1, hf2, hf3, ?_⟩
  rw [latticeInner_eq_wave]
  choose r hr hfr using hf
  have h1 : ∀ u : E → G, star (wave (pureVacuum D V E) u) * wave f u = ((r u : ℝ) : ℂ) :=
    fun u ↦ by rw [wave_pureVacuum, star_one, one_mul, hfr]
  have h2 : ∀ u, ‖wave f u‖ = r u := fun u ↦ by
    rw [hfr, Complex.norm_real, Real.norm_of_nonneg ((norm_nonneg _).trans (hr u))]
  simp only [h1]
  rw [integral_complex_ofReal, Complex.norm_real]
  refine le_trans ?_ (le_abs_self _)
  refine integral_mono (integrable_norm_wave μ hD ψ) ?_ hr
  exact (integrable_norm_wave μ hD f).congr (.of_forall h2)

omit hD hU hT ha in
/-- The bookkeeping of the small numbers. -/
private theorem energy_le_of_norm_close {E₀ η e e' x : ℝ} (hη : 0 < η)
    (he : e ≤ E₀ + min 1 (η / (|E₀| + 2))) (h1 : 1 ≤ x) (h2 : x ≤ 1 + min 1 (η / (|E₀| + 2)))
    (h3 : e' ≤ e + min 1 (η / (|E₀| + 2))) : e' ≤ E₀ * x + η := by
  have hη' : (|E₀| + 2) * min 1 (η / (|E₀| + 2)) ≤ η :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have h4 : |E₀ * (x - 1)| ≤ |E₀| * min 1 (η / (|E₀| + 2)) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, by linarith⟩) (abs_nonneg _)
    have : 0 < min 1 (η / (|E₀| + 2)) := lt_min one_pos (by positivity)
    linarith
  linarith [(abs_le.1 h4).1]

/-- A stable space containing the constant state already has the full infimum. For
example, when the magnetic term omits some links, one may impose both Gauss' law
and the constant state on each of the omitted links. -/
theorem minMaxValue_zero_eq_leastEnergy_of_pureVacuum_mem
    {L : Submodule ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))}
    (hst : IsStable Λ T (noMatter V D) β plaq L) (hv : pureVacuum D V E ∈ L) :
    minMaxValue (noMatterBasis V) μ (couplingHamiltonian Λ (noMatter V D) T a β plaq)
        L 0 =
      leastEnergy (noMatterBasis V) μ (couplingHamiltonian Λ (noMatter V D) T a β plaq) := by
  classical
  obtain ⟨κ, b, ev, hb, hev, hev0, hevfin, h⟩ :=
    exists_basis_isDiagonalAddTerms (Λ := Λ) (noMatterBasis V) μ hD hU (noMatter V D) β plaq hT
  set H := couplingHamiltonian Λ (noMatter V D) T a β plaq with hH
  set B := productBasis (noMatterBasis V) fun _ : E ↦ b with hB
  have hlat : ∀ φ χ, latticeInner (noMatterBasis V) μ φ χ = basisInner B φ χ := fun φ χ ↦
    latticeInner_eq_basisInner (noMatterBasis V) μ hD hU hb φ χ
  have hbdd : ∀ L k, BddBelow (minMaxBoundsOn B H L k) := fun L k ↦ by
    have h1 := bddBelow_rayleighBounds_of_nonneg (bM := noMatterBasis V) (μ := μ)
      (matter := noMatter V D) (β := β) (plaq := plaq) hD hU hT (fun e ↦ (ha e).le) L k
    rwa [rayleighBounds_eq (noMatterBasis V) μ hD hU hb] at h1
  have hval : ∀ L k, minMaxValue (noMatterBasis V) μ H L k = minMaxValueOn B H L k :=
    fun L k ↦ by rw [minMaxValue, rayleighBounds_eq (noMatterBasis V) μ hD hU hb, minMaxValueOn]
  have hne : ∀ L : Submodule ℂ ((⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)),
      pureVacuum D V E ∈ L → (minMaxBoundsOn B H L 0).Nonempty := fun L hL ↦
    minMaxBoundsOn_zero_nonempty (h a).isAdjoint hL pureVacuum_ne_zero
  rw [leastEnergy, hval, hval]
  refine le_antisymm ?_ (csInf_le_csInf (hbdd _ _) (hne _ hv) (minMaxBoundsOn_mono le_top))
  set E₀ := minMaxValueOn B H ⊤ 0 with hE₀
  obtain ⟨c, hc, hc'⟩ := exists_le_integral_norm_wave (Λ := Λ) μ hD hU hT ha β plaq (E₀ + 1)
  refine le_of_forall_exists_overlap (H := H) (L := L) (c := c)
    (fun x ↦ minMaxValueOn_top_mul_le (hbdd _ _) x) (fun x y ↦ (h a).isAdjoint x y)
    (hst.hamiltonian a) (exists_finite_cutoff (a := a) (noMatterBasis V) hev hst fun s ↦ ?_)
    (fun x hx ↦ minMaxValueOn_mul_le (hbdd _ _) hx) hv hc fun η hη ↦ ?_
  · obtain ⟨r, hr⟩ := (s.finite_toSet.image fun q ↦ ∑ e, a e * ev (q.2 e)).bddAbove
    exact ⟨r, finite_sum_mul_le hev0 hevfin ha r, fun q hq ↦ hr ⟨q, hq, rfl⟩⟩
  -- a state of energy close to the least energy
  have hη' : 0 < η / (|E₀| + 2) := by positivity
  obtain ⟨ψ, -, hψ1, hψe⟩ := exists_norm_eq_one_re_basisInner_le (hne ⊤ Submodule.mem_top)
    (lt_min one_pos hη')
  obtain ⟨f, hf1, hf2, hf3, hf4⟩ := exists_overlap_pureVacuum (Λ := Λ) μ hD hU hT ha β plaq ψ
    (lt_min one_pos hη')
  have h1 := hc' ψ (by rw [hlat, re_basisInner_self, hψ1, one_pow])
    (by rw [hlat]; exact hψe.trans (add_le_add_right (min_le_left _ _) _))
  rw [hlat] at hf4
  refine ⟨f, ?_, h1.trans hf4⟩
  rw [hlat, hlat, re_basisInner_self, re_basisInner_self, hψ1, one_pow] at hf1 hf2
  rw [hlat, hlat] at hf3
  exact energy_le_of_norm_close hη hψe hf1 hf2 hf3

/-- **The least energy of the pure theory is that of the gauge-invariant states**, for every compact
gauge group, on every finite lattice and at every coupling. -/
theorem minMaxValue_physical_zero_eq_leastEnergy :
    minMaxValue (noMatterBasis V) μ (couplingHamiltonian Λ (noMatter V D) T a β plaq)
        (system Λ (noMatter V D)).physical 0 =
      leastEnergy (noMatterBasis V) μ (couplingHamiltonian Λ (noMatter V D) T a β plaq) :=
  minMaxValue_zero_eq_leastEnergy_of_pureVacuum_mem μ hD hU hT ha β plaq
    (isStable_physical (noMatter V D) β plaq hT) (pureVacuum_mem_physical Λ)

end YangMills

end LGT

end
