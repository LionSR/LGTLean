/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDEntropy
import LGTLean.Net.GroundVectorCommutator

/-!
# The gap of compact QED without a cutoff at strong coupling

The theorems on compact QED at any coupling, such as the sub-volume law
`LGT.CompactQED.exists_fluxEntropy_le_rpow` and the reductions of the area law, have a gap as a
hypothesis: `LGT.FluxTail.HopData.IsGappedGroundStateOn`, for the states without static charges on
all integer fluxes. This file proves the hypothesis at strong coupling. For `4 e d (k + 1) ≤ g⁴`,
with at most `k` links in a plaquette and at most `d` plaquettes at a link, the Kogut–Susskind
Hamiltonian on all fluxes has a ground state `Ω` with the gap `g²/2 - 2 e d / g²`, among all states
and not only among those without charges, and `Ω` obeys the Gauss law. On the `L × L` square lattice
this holds for `40 e ≤ g⁴`, with the gap `g²/2 - 4 e / g²`, for every `L`. So the hypothesis of
these theorems is satisfied, uniformly in the size of the lattice, by an open set of couplings.

*Proof.* With the fluxes cut off at `|l_e| ≤ M` the ground state and its gap are those of a weakly
perturbed product state (`LGT.ProductVacuum.IsWeakPerturbation.exists_isDressedVacuum`), and no
constant depends on `M`. The ground state with a cutoff has no charges, since its component on the
state without flux is not zero, it is unique, and the Hamiltonian preserves the charges. The limit
`M → ∞` is that of `ManyBody.IsGroundVector.gap_le_of_mem_closure`.

*Smaller couplings.* Among the states without charges the gap is proved for `21 ≤ g⁴` in
`LGTLean/Examples/CompactQEDClosedFluxGap.lean`, which uses the passage to the limit of this file.

The min–max form of the gap is `LGT.StrongCoupling.mass_gap_hamiltonianKS`; there the gap among the
states without charges is larger by the least number of links of a closed flux.

## Main results

* `LGT.CompactQED.exists_isGappedGroundState` — the gapped ground state on all fluxes.
* `LGT.CompactQED.exists_isGappedGroundStateOn_square` — **the hypothesis of the gap on the square
  lattice**, for `40 e ≤ g⁴`.
* `LGT.CompactQED.exists_fluxEntropy_le_rpow_of_strong` — the sub-volume law without a hypothesis.
-/

open ManyBody Matrix LGT.FluxTail LGT.ZNLimit LGT.AbelianFlux LGT.StrongCoupling LGT.PlanarLinks
open LGT.PureFlux Filter Topology
open scoped lp InnerProductSpace ENNReal

noncomputable section

namespace LGT

namespace CompactQED

section General

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (Λ : Lattice V E)
  {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) {g : ℝ}

/-- The gap at strong coupling is positive. -/
theorem strongGap_pos (hg : g ≠ 0) {k d : ℕ} (hk : 1 ≤ k)
    (hstrong : 4 * Real.exp 1 * d * (k + 1) ≤ g ^ 4) :
    0 < g ^ 2 / 2 - 2 * Real.exp 1 * d / g ^ 2 := by
  have hg2 : 0 < g ^ 2 := by positivity
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 ≤ 4 * Real.exp 1 * d := by positivity
  rw [sub_pos, div_lt_div_iff₀ hg2 two_pos]
  nlinarith [mul_le_mul_of_nonneg_left hk1 h0, pow_pos hg2 2]

/-- **The ground state with a cutoff** `|l_e| ≤ M` at strong coupling: it is unique, its gap does
not depend on `M`, and it has no charges. -/
theorem exists_cutoff_groundVector (hg : g ≠ 0) {k d : ℕ} (hk : 1 ≤ k)
    (hplaq : ∀ p, (plaq p).2.links.card ≤ k)
    (hlink : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d)
    (hstrong : 4 * Real.exp 1 * d * (k + 1) ≤ g ^ 4) (M : ℕ) :
    ∃ (E₀ : ℝ) (χ : EuclideanSpace ℂ (Config fun _ : E ↦ ↥(Finset.Icc (-(M : ℤ)) M))), ‖χ‖ = 1 ∧
      IsGapped (configMatrix (Finset.Icc (-(M : ℤ)) M) (hamiltonianKS Λ plaq g)) E₀
        (g ^ 2 / 2 - 2 * Real.exp 1 * d / g ^ 2) ∧
      groundSpace (configMatrix (Finset.Icc (-(M : ℤ)) M) (hamiltonianKS Λ plaq g)) E₀ =
        Submodule.span ℂ {χ} ∧
      ∀ x, windowEmb E (Finset.Icc (-(M : ℤ)) M) x ∉ fluxSector Λ 0 → χ x = 0 := by
  classical
  have hg2 : 0 < g ^ 2 := by positivity
  have habs : |(-((g ^ 2)⁻¹ / 2) : ℝ)| = (g ^ 2)⁻¹ / 2 := by
    rw [abs_neg, abs_of_pos (by positivity)]
  set K := Finset.Icc (-(M : ℤ)) M with hK
  have h0 : (0 : ℤ) ∈ K := by simp [hK]
  obtain ⟨Φ, -, hweak, hHT⟩ := exists_isWeakPerturbation_plaquettes (K := K) h0
    (S := fun p ↦ (plaq p).2.links) (w := fun p ↦ (plaq p).2.flow) (c := -((g ^ 2)⁻¹ / 2))
    (f := fun a : ℤ ↦ g ^ 2 / 2 * (a : ℝ) ^ 2) (T := hamiltonianKS Λ plaq g) (Δ := g ^ 2 / 2)
    (by
      rw [hamiltonianKS_eq, ← diagEnd_const_mul]
      congr 2
      funext l
      push_cast
      rw [Finset.mul_sum]) (by simp)
    (fun a _ ha ↦ by
      have h1 : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by
        exact_mod_cast (one_le_sq_iff_one_le_abs a).mpr (Int.one_le_abs ha)
      nlinarith) (by positivity)
    (fun p e he ↦ (plaq p).2.flow_eq_zero_of_notMem_links he) hplaq hk hlink (by
      rw [habs]
      have h1 : 4 * Real.exp 1 * ((g ^ 2)⁻¹ / 2) * d * (k + 1) =
          (4 * Real.exp 1 * d * (k + 1)) / (2 * g ^ 2) := by
        field_simp
      rw [h1, div_le_iff₀ (by positivity)]
      refine hstrong.trans (le_of_eq ?_)
      ring)
  obtain ⟨E₀, ψ, hψ⟩ := hweak.exists_isDressedVacuum (Q := ℤ) (q := fun _ ↦ 0)
    (fun _ _ _ ↦ rfl) fun _ _ _ _ ↦ rfl
  rw [hHT] at hψ
  set H := configMatrix K (hamiltonianKS Λ plaq g) with hH
  have hδ : g ^ 2 / 2 - 2 * Real.exp 1 * (2 * |(-((g ^ 2)⁻¹ / 2) : ℝ)|) * d =
      g ^ 2 / 2 - 2 * Real.exp 1 * d / g ^ 2 := by
    rw [habs]
    field_simp
  rw [hδ] at hψ
  have hHherm : H.IsHermitian := by
    ext x y
    rw [Matrix.conjTranspose_apply, hH, configMatrix, Matrix.of_apply, Matrix.of_apply,
      isHermitianKernel_hamiltonianKS Λ plaq g]
    exact star_star _
  obtain ⟨hgap, hspan⟩ := hψ.isGapped hHherm
  -- The Hamiltonian preserves the charges.
  have hcharge : ∀ x y, H x y ≠ 0 →
      Λ.divergence (windowEmb E K x) = Λ.divergence (windowEmb E K y) := fun x y h ↦
    divergence_eq_of_hamiltonianKS Λ plaq (g := g) (windowEmb E K y) (windowEmb E K x) h
  have hmem : ∀ x, windowEmb E K x ∈ fluxSector Λ 0 ↔ Λ.divergence (windowEmb E K x) = 0 :=
    fun _ ↦ Iff.rfl
  -- The part of the ground state without charges is a ground state.
  have hcut : H *ᵥ (fun x ↦ if windowEmb E K x ∈ fluxSector Λ 0 then ψ x else 0) =
      E₀ • fun x ↦ if windowEmb E K x ∈ fluxSector Λ 0 then ψ x else 0 := by
    funext x
    by_cases hx : windowEmb E K x ∈ fluxSector Λ 0
    · have h1 := congrFun hψ.mulVec_eq x
      rw [Pi.smul_apply, ite_eq_left hx]
      rw [Pi.smul_apply] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      change H x y * (if windowEmb E K y ∈ fluxSector Λ 0 then ψ y else 0) = H x y * ψ y
      by_cases hy : windowEmb E K y ∈ fluxSector Λ 0
      · rw [ite_eq_left hy]
      · have h2 : H x y = 0 := by
          by_contra hne
          exact hy ((hmem y).2 ((hcharge x y hne).symm.trans ((hmem x).1 hx)))
        rw [h2, zero_mul, zero_mul]
    · rw [Pi.smul_apply, ite_eq_right hx, smul_zero]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      change H x y * (if windowEmb E K y ∈ fluxSector Λ 0 then ψ y else 0) = 0
      by_cases hy : windowEmb E K y ∈ fluxSector Λ 0
      · have h2 : H x y = 0 := by
          by_contra hne
          exact hx ((hmem x).2 ((hcharge x y hne).trans ((hmem y).1 hy)))
        rw [h2, zero_mul]
      · rw [ite_eq_right hy, mul_zero]
  have hneutral : ∀ x, windowEmb E K x ∉ fluxSector Λ 0 → ψ x = 0 := fun x hx ↦ by
    have h1 := hψ.eq_smul _ hcut
    have h2 : windowEmb E K (fun _ ↦ ⟨0, h0⟩) ∈ fluxSector Λ 0 :=
      (hmem _).2 (funext fun v ↦ Lattice.divergence_zero v)
    rw [ite_eq_left h2, hψ.apply_vacuum, one_smul] at h1
    have h3 := congrFun h1 x
    rw [ite_eq_right hx] at h3
    exact h3.symm
  have hn : ‖WithLp.toLp 2 ψ‖ ≠ 0 := norm_ne_zero_iff.2 fun h0 ↦
    hψ.ne_zero ((WithLp.toLp_eq_zero 2).1 h0)
  have hr0 : ((‖WithLp.toLp 2 ψ‖⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero hn)
  refine ⟨E₀.re, ((‖WithLp.toLp 2 ψ‖⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 ψ, ?_, hgap, ?_, fun x hx ↦ ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · rw [hspan, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 hr0)]
  · rw [PiLp.smul_apply, show (WithLp.toLp 2 ψ : EuclideanSpace ℂ _) x = ψ x from rfl,
      hneutral x hx, smul_zero]

/-- **A ground vector is an eigenvector** of the Hamiltonian on the functions of the flux. -/
theorem act_eq_of_isGroundVector {Ω : ℓ²(E → ℤ, ℂ)} {E₀ : ℝ}
    (hΩ : IsGroundVector (fluxBasis ℤ E) (hamiltonianKS Λ plaq g) E₀ Ω) (l : E → ℤ) :
    (hopData Λ plaq g).act Ω l = E₀ * Ω l := by
  -- The operator is continuous on every configuration.
  have hev (m : E → ℤ) : Continuous fun f : ℓ²(E → ℤ, ℂ) ↦ f m :=
    (lp.evalCLM ℂ (fun _ : E → ℤ ↦ ℂ) 2 m).continuous
  have hcl : IsClosed {p : ℓ²(E → ℤ, ℂ) × ℓ²(E → ℤ, ℂ) |
      (hopData Λ plaq g).act p.1 l = p.2 l} := by
    refine isClosed_eq ?_ ((hev l).comp continuous_snd)
    refine (((hev l).comp continuous_fst).const_mul _).add
      (continuous_finsetSum _ fun p _ ↦ ?_)
    exact (((hev _).comp continuous_fst).const_mul _).add
      (((hev _).comp continuous_fst).const_mul _)
  have h := closure_minimal (s := Set.range fun x ↦
      (toL2 (fluxBasis ℤ E) x, toL2 (fluxBasis ℤ E) (hamiltonianKS Λ plaq g x))) (by
    rintro _ ⟨x, rfl⟩
    change (hopData Λ plaq g).act x l = hamiltonianKS Λ plaq g x l
    exact (hamiltonianKS_apply Λ plaq g x l).symm) hcl
  have h₁ := h hΩ.mem_closure
  change (hopData Λ plaq g).act Ω l = ((E₀ : ℂ) • Ω) l at h₁
  simpa only [_root_.smul_apply, smul_eq_mul] using h₁

omit [DecidableEq E] in
/-- The configurations below the cutoffs exhaust all configurations. -/
theorem eventually_mem_range_windowEmb (l : E → ℤ) :
    ∀ᶠ M : ℕ in atTop, l ∈ Set.range (windowEmb E (Finset.Icc (-(M : ℤ)) M)) := by
  filter_upwards [eventually_ge_atTop (Finset.univ.sup fun e ↦ (l e).natAbs)] with M hM
  refine ⟨fun e ↦ ⟨l e, ?_⟩, rfl⟩
  have h1 : (l e).natAbs ≤ M :=
    (Finset.le_sup (f := fun e ↦ (l e).natAbs) (Finset.mem_univ e)).trans hM
  rw [Finset.mem_Icc]
  omega

theorem isHermitian_configMatrix_hamiltonianKS (K : Finset ℤ) :
    (configMatrix (E := E) K (hamiltonianKS Λ plaq g)).IsHermitian := by
  ext x y
  rw [Matrix.conjTranspose_apply, configMatrix, Matrix.of_apply, Matrix.of_apply,
    isHermitianKernel_hamiltonianKS Λ plaq g]
  exact star_star _

omit [Fintype E] [DecidableEq E] in
/-- The orthogonality to the ground state, in the space of square-summable functions. -/
theorem inner_toL2_eq_zero {Ω : ℓ²(E → ℤ, ℂ)} {y : (E → ℤ) →₀ ℂ}
    (hy : ∑ x ∈ y.support, (starRingEnd ℂ) (Ω x) * y x = 0) :
    ⟪Ω, toL2 (fluxBasis ℤ E) y⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := y.support) fun m hm ↦ by
    rw [toL2_apply]
    change ⟪Ω m, y m⟫_ℂ = 0
    rw [Finsupp.notMem_support_iff.1 hm, inner_zero_right], ← hy]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  change y m * (starRingEnd ℂ) (Ω m) = _
  ring

omit [Fintype E] [DecidableEq E] in
/-- The norm of a finitely supported function. -/
theorem norm_toL2_sq_eq_tsum (y : (E → ℤ) →₀ ℂ) :
    ‖toL2 (fluxBasis ℤ E) y‖ ^ 2 = ∑' m, ‖y m‖ ^ 2 := by
  rw [norm_toL2_sq y y.support subset_rfl]
  exact (tsum_eq_sum fun m hm ↦ by simp [Finsupp.notMem_support_iff.1 hm]).symm

section Cutoff

variable {Λ plaq} {Ω : ℓ²(E → ℤ, ℂ)} {E₀ δ : ℝ}
  (hΩ : IsGroundVector (fluxBasis ℤ E) (hamiltonianKS Λ plaq g) E₀ Ω) (hδ : 0 < δ) {En : ℕ → ℝ}
  {χ : ∀ M : ℕ, EuclideanSpace ℂ (Config fun _ : E ↦ ↥(Finset.Icc (-(M : ℤ)) M))}
  (hχ1 : ∀ M, ‖χ M‖ = 1)
  (hgap : ∀ M : ℕ, IsGapped (configMatrix (Finset.Icc (-(M : ℤ)) M) (hamiltonianKS Λ plaq g))
    (En M) δ)
  (hspan : ∀ M : ℕ, groundSpace (configMatrix (Finset.Icc (-(M : ℤ)) M) (hamiltonianKS Λ plaq g))
    (En M) = Submodule.span ℂ {χ M})

include hΩ hχ1 hspan in
/-- The energies with a cutoff are at least the energy without. -/
theorem le_cutoff_energy (M : ℕ) : E₀ ≤ En M :=
  hΩ.le_truncated_energy (windowEmb E (Finset.Icc (-(M : ℤ)) M)) (hχ1 M)
    (mulVec_eq_of_groundSpace_eq_span (hspan M))

include hχ1 hgap hspan in
/-- The gap of the Hamiltonians with a cutoff on the finite combinations of configurations. -/
theorem eventually_gap_of_cutoff (x : (E → ℤ) →₀ ℂ) :
    ∀ᶠ M : ℕ in atTop, En M * ‖toL2 (fluxBasis ℤ E) x‖ ^ 2 +
      δ * (‖toL2 (fluxBasis ℤ E) x‖ ^ 2 - ‖⟪finiteL2 (windowEmb E (Finset.Icc (-(M : ℤ)) M))
        (WithLp.ofLp (χ M)), toL2 (fluxBasis ℤ E) x⟫_ℂ‖ ^ 2) ≤
        (basisInner (fluxBasis ℤ E) x (hamiltonianKS Λ plaq g x)).re :=
  eventually_gap_of_truncation (b := fluxBasis ℤ E) (H := hamiltonianKS Λ plaq g)
    (l := (atTop : Filter ℕ)) (fun M : ℕ ↦ windowEmb E (Finset.Icc (-(M : ℤ)) M))
    eventually_mem_range_windowEmb (fun M φ ↦ le_re_dotProduct_of_isGapped
      (isHermitian_configMatrix_hamiltonianKS Λ plaq _) (hχ1 M) (hgap M) (hspan M) φ) x

include hΩ hδ hχ1 hgap hspan in
/-- **The Gauss law passes to the limit**: if the ground states with a cutoff have no charges, the
ground state without a cutoff has none. -/
theorem eq_zero_of_cutoff
    (hneutral : ∀ (M : ℕ) (x : Config fun _ : E ↦ ↥(Finset.Icc (-(M : ℤ)) M)),
      windowEmb E (Finset.Icc (-(M : ℤ)) M) x ∉ fluxSector Λ 0 → χ M x = 0)
    (l : E → ℤ) (hl : l ∉ fluxSector Λ 0) : Ω l = 0 := by
  set χ' : ℕ → ℓ²(E → ℤ, ℂ) := fun M ↦
    finiteL2 (windowEmb E (Finset.Icc (-(M : ℤ)) M)) (WithLp.ofLp (χ M)) with hχ'
  have hχ'1 : ∀ M, ‖χ' M‖ = 1 := fun M ↦ (norm_finiteL2 _ _).trans (hχ1 M)
  -- The component of `Ω` on a flux with charges is a limit of zeros.
  have h1 := hΩ.tendsto_inner_apply hχ'1 (le_cutoff_energy hΩ hχ1 hspan) hδ
    (eventually_gap_of_cutoff hχ1 hgap hspan) ((innerSL ℂ (ketL2 l)).smulRight (ketL2 l))
  have h2 : ∀ f : ℓ²(E → ℤ, ℂ), ⟪f, ((innerSL ℂ (ketL2 l)).smulRight (ketL2 l) :
      ℓ²(E → ℤ, ℂ) →L[ℂ] ℓ²(E → ℤ, ℂ)) f⟫_ℂ = ((‖f l‖ ^ 2 : ℝ) : ℂ) := fun f ↦ by
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_smul_right, inner_ketL2,
      ← inner_conj_symm f, inner_ketL2, Complex.mul_conj', Complex.ofReal_pow]
  have h3 : ∀ M, χ' M l = 0 := fun M ↦ by
    by_cases hr : ∃ x, windowEmb E (Finset.Icc (-(M : ℤ)) M) x = l
    · obtain ⟨x, rfl⟩ := hr
      rw [hχ', finiteL2_apply]
      exact hneutral M x hl
    · push Not at hr
      exact finiteL2_apply_of_notMem _ _ hr
  simp only [h2, h3, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Complex.ofReal_zero] at h1
  have h4 := tendsto_nhds_unique h1 tendsto_const_nhds
  simpa using h4

end Cutoff

/-- **The gap of compact QED without a cutoff at strong coupling.** Let every plaquette have at most
`k` links, let every link lie in at most `d` plaquettes, and let `4 e d (k + 1) ≤ g⁴`. Then the
Kogut–Susskind Hamiltonian on all integer fluxes has a normalized ground state `Ω` with the gap
`g²/2 - 2 e d / g²` among all states, and `Ω` obeys the Gauss law without charges. The gap does not
depend on the lattice. -/
theorem exists_isGappedGroundState (hg : g ≠ 0) {k d : ℕ} (hk : 1 ≤ k)
    (hplaq : ∀ p, (plaq p).2.links.card ≤ k)
    (hlink : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d)
    (hstrong : 4 * Real.exp 1 * d * (k + 1) ≤ g ^ 4) :
    ∃ (Ω : ℓ²(E → ℤ, ℂ)) (E₀ : ℝ),
      (hopData Λ plaq g).IsGappedGroundState Ω E₀ (g ^ 2 / 2 - 2 * Real.exp 1 * d / g ^ 2) ∧
      ∀ l ∉ fluxSector Λ 0, Ω l = 0 := by
  obtain ⟨E₀, Ω, hΩ⟩ := exists_groundVector_hamiltonianKS Λ plaq hg
  have hδ := strongGap_pos hg hk hstrong
  choose En χ hχ1 hgap hspan hneutral using
    exists_cutoff_groundVector Λ plaq hg hk hplaq hlink hstrong
  refine ⟨Ω, E₀, ⟨hΩ.norm_eq_one, act_eq_of_isGroundVector Λ plaq hΩ, fun y hy ↦ ?_⟩,
    eq_zero_of_cutoff hΩ hδ hχ1 hgap hspan hneutral⟩
  -- The gap of the truncations passes to the limit.
  have h1 := hΩ.gap_le_of_mem_closure
    (fun M : ℕ ↦ (norm_finiteL2 (windowEmb E (Finset.Icc (-(M : ℤ)) M)) _).trans (hχ1 M))
    (le_cutoff_energy hΩ hχ1 hspan) hδ (eventually_gap_of_cutoff hχ1 hgap hspan)
    (subset_closure (Set.mem_range_self y))
  rw [inner_toL2, inner_toL2_eq_zero hy, norm_zero, norm_toL2_sq_eq_tsum] at h1
  rw [form_eq]
  refine le_trans (le_of_eq (by ring)) h1

end General

/-! ### The square lattice -/

/-- **The hypothesis of the gap holds at strong coupling**: for `40 e ≤ g⁴` and every `L`, compact
QED on the `L × L` square lattice, on all integer fluxes, has a gapped ground state among the states
without static charges, with the gap `g²/2 - 4 e / g² > 0`, which does not depend on `L`. -/
theorem exists_isGappedGroundStateOn_square {g : ℝ} (hg : g ≠ 0)
    (hstrong : 40 * Real.exp 1 ≤ g ^ 4) :
    0 < g ^ 2 / 2 - 4 * Real.exp 1 / g ^ 2 ∧ ∀ L : ℕ, ∃ (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
      (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
        (fluxSector (squareLinks L) 0) Ω E₀ (g ^ 2 / 2 - 4 * Real.exp 1 / g ^ 2) := by
  have hδ : g ^ 2 / 2 - 2 * Real.exp 1 * (2 : ℕ) / g ^ 2 =
      g ^ 2 / 2 - 4 * Real.exp 1 / g ^ 2 := by push_cast; ring
  have hs : 4 * Real.exp 1 * (2 : ℕ) * ((4 : ℕ) + 1) ≤ g ^ 4 := by push_cast; linarith
  refine ⟨hδ ▸ strongGap_pos hg (by norm_num) hs, fun L ↦ ?_⟩
  obtain ⟨Ω, E₀, h1, h2⟩ := exists_isGappedGroundState (squareLinks L) (plaquettes L) hg
    (k := 4) (d := 2) (by norm_num) card_links_plaquette_le card_filter_mem_links_plaquette_le hs
  rw [hδ] at h1
  exact ⟨Ω, E₀, h1.on h2⟩

/-- **The sub-volume law of compact QED without a cutoff at strong coupling, without a hypothesis.**
For `40 e ≤ g⁴` there are `C ≥ 0` and `e₀ ∈ (0, 1)` such that for every `L` the ground state `Ω` of
compact QED on the `L × L` square lattice, on all integer fluxes, has a gap at least `g²/2 - 4 e /
g²` among the states without static charges, and for every rectangle `Q` the entropy of the outgoing
links of the vertices in `Q` is at most `C (size Q)^(1 + e₀)`. For `640 e ≤ g⁴` the area law holds
as well (`LGT.StrongCoupling.eventually_regionEntropy_hamiltonianKS_le` with `ρ = 1/16`). -/
theorem exists_fluxEntropy_le_rpow_of_strong {g : ℝ} (hg : g ≠ 0)
    (hstrong : 40 * Real.exp 1 ≤ g ^ 4) :
    ∃ C e₀ : ℝ, 0 ≤ C ∧ 0 < e₀ ∧ e₀ < 1 ∧ ∀ L : ℕ, ∃ (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
      (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
        (fluxSector (squareLinks L) 0) Ω E₀ (g ^ 2 / 2 - 4 * Real.exp 1 / g ^ 2) ∧
      ∀ Q : IntRect,
        fluxEntropy Ω (boxLinks L Q) ≤ ENNReal.ofReal (C * (Q.size : ℝ) ^ (1 + e₀)) := by
  obtain ⟨hΔ, h⟩ := exists_isGappedGroundStateOn_square hg hstrong
  obtain ⟨C, e₀, hC, h0, h1, H⟩ := exists_fluxEntropy_le_rpow hg hΔ
  refine ⟨C, e₀, hC, h0, h1, fun L ↦ ?_⟩
  obtain ⟨Ω, E₀, hΩ⟩ := h L
  exact ⟨Ω, E₀, hΩ, H L Ω E₀ hΩ⟩

end CompactQED

end LGT

end
