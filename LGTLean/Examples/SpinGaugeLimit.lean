/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SpinGaugeHamiltonian
import LGTLean.Gauge.PathNodup

/-!
# The spin-gauge model converges to compact QED

Let `H` be the Kogut–Susskind Hamiltonian of compact QED on a finite lattice and let `H_ℓ` be the
spin-gauge Hamiltonian of arXiv:1503.02312v2, `eq:HSG`, with angular momentum `ℓ` on every link
(`LGT.SpinGauge.hamiltonian`), on the fluxes `|l_e| ≤ ℓ`. On every set of fluxes that `H`
preserves, for example those with given static charges, with eigenvalues `μ_0 ≤ μ_1 ≤ …` of `H` and
`μ_0(ℓ) ≤ μ_1(ℓ) ≤ …` of `H_ℓ`, at every coupling `g ≠ 0`:

* `μ_k(ℓ) - μ_k = O(1/ℓ²)` (`LGT.SpinGauge.isBigO_eigenvalue_sub`), with explicit constants in
  `LGT.SpinGauge.abs_eigenvalue_sub_le`: if every link lies in at most `d` plaquettes and
  `v = |P| / g²`, then for `ℓ` large enough
  `|μ_k(ℓ) - μ_k| ≤ (4 d |μ_k + v| / g⁴ + 8 v² / g²) / ℓ²`;
* the gap converges with the same rate (`LGT.SpinGauge.isBigO_gap_sub`,
  `LGT.SpinGauge.tendsto_gap`);
* if the first `n + 1` eigenvalues of `H` are separated from the others, the projection onto the
  first `n + 1` eigenvectors of `H_ℓ` converges in norm to the spectral projection of `H`, with
  error `O(1/ℓ)` (`LGT.SpinGauge.isBigO_spanProjection_sub`).

The source, lines 1874–1893, states that the matrix elements of the link variable tend to one for
`m ≪ ℓ`, and compares the models numerically for one plaquette. For the hypercubic lattice see
`LGT.SpinGauge.hypercubic_gap`: at strong coupling the gap of the spin-gauge model is eventually
bounded below.

*Proof.* The quadratic forms differ by at most `ε = 4 d / (g⁴ ℓ(ℓ+1))` times the electric energy
(`LGT.SpinGauge.abs_re_basisInner_sub_le`), and the electric energy is at most `H + v`. So the
eigenvalues of `H_ℓ` compare with those of `H` with the cutoff `|l_e| ≤ ℓ`, whose error is at most
`v² / ((g²/2)(ℓ+1)² - v - μ_k)`. The projections are compared through the energies `⟨x, H x⟩` of the
eigenvectors `x` of `H_ℓ` (`LGTLean/Net/CutoffProjection.lean`).

With `LGTLean/Examples/CutoffSpectrumU1.lean` this removes, for `U(1)`, the dependence of the link
variable on the flux recorded in `docs/paper-gaps/zb14_link_truncation.tex`.

The factor `ε` does not depend on the volume, but the constants above grow with it, since `μ_k + v`
and `v` are extensive. The statements are about finite lattices at a fixed lattice spacing.
-/

open Filter Topology Asymptotics ManyBody LGT.PureFlux LGT.ZNLimit LGT.StrongCoupling
  LGT.Compression

noncomputable section

namespace LGT

namespace SpinGauge

/-- Whether there is a Rayleigh bound depends on the set of basis states only. -/
theorem nonempty_minMaxBounds_of {X : Type*} [DecidableEq X] {T T' : Module.End ℂ (X →₀ ℂ)}
    {S : Set X} {k : ℕ} (h : (minMaxBounds T S k).Nonempty) : (minMaxBounds T' S k).Nonempty := by
  obtain ⟨e, he⟩ := h
  obtain ⟨s, hs, hk⟩ := exists_card_of_mem_minMaxBounds he
  exact minMaxBounds_nonempty T' hs hk

variable {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {S : Set (E → ℤ)}

variable (Λ plaq g S) in
/-- **The eigenvalues of the spin-gauge Hamiltonian** on the fluxes in `S` with `|l_e| ≤ ℓ`, counted
from `k = 0` with multiplicity. -/
def eigenvalue (ℓ k : ℕ) : ℝ :=
  minMaxValue (hamiltonian ℓ Λ plaq g) (S ∩ window E ℓ) k

section Bounds

variable {ℓ : ℕ} (hℓ : 0 < ℓ) (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hg : g ≠ 0) {d : ℕ}
  (hd : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ d) {k : ℕ}

include hℓ hplaq hg hd

/-- **The spin-gauge eigenvalues from below**, with `ε = 4 d / (g⁴ ℓ(ℓ+1)) < 1`:
`μ_k ≤ (μ_k(ℓ) + ε |P| / g²) / (1 - ε)`. -/
theorem minMaxValue_le_div (hε : 4 * d / (g ^ 4 * (ℓ * (ℓ + 1))) < 1)
    (hne : (minMaxBounds (hamiltonianKS Λ plaq g) (S ∩ window E ℓ) k).Nonempty) :
    minMaxValue (hamiltonianKS Λ plaq g) S k ≤
      (eigenvalue Λ plaq g S ℓ k + 4 * d / (g ^ 4 * (ℓ * (ℓ + 1))) * (Fintype.card P / g ^ 2)) /
        (1 - 4 * d / (g ^ 4 * (ℓ * (ℓ + 1)))) := by
  have hne' := nonempty_minMaxBounds_of (T' := hamiltonian ℓ Λ plaq g) hne
  rw [minMaxBounds_eq_minMaxBoundsOn] at hne'
  have hK := isDiagonalAddTerms_hamiltonianKS Λ plaq g
  have h := hK.minMaxValueOn_le_div (H' := hamiltonian ℓ Λ plaq g)
    (L := Finsupp.supported ℂ ℂ S) (by positivity)
    (fun x _ ↦ abs_re_basisInner_sub_le hℓ hplaq hg hd x) hε
    (Finsupp.supported_mono Set.inter_subset_left)
    (hK.bddBelow_of_finite (finite_electricEnergy_le hg) _ _) hne'
  rw [sum_magnetic_norm] at h
  rw [eigenvalue, StrongCoupling.minMaxValue_eq_minMaxValueOn,
    StrongCoupling.minMaxValue_eq_minMaxValueOn]
  exact h

/-- **The spin-gauge eigenvalues from above**, with `ε = 4 d / (g⁴ ℓ(ℓ+1))`:
`μ_k(ℓ) ≤ (1 + ε) μ_k^{(ℓ)} + ε |P| / g²`, where `μ_k^{(ℓ)}` are the eigenvalues of compact QED with
the cutoff `|l_e| ≤ ℓ`. -/
theorem eigenvalue_le_mul
    (hne : (minMaxBounds (hamiltonianKS Λ plaq g) (S ∩ window E ℓ) k).Nonempty) :
    eigenvalue Λ plaq g S ℓ k ≤
      (1 + 4 * d / (g ^ 4 * (ℓ * (ℓ + 1)))) *
          minMaxValue (hamiltonianKS Λ plaq g) (S ∩ window E ℓ) k +
        4 * d / (g ^ 4 * (ℓ * (ℓ + 1))) * (Fintype.card P / g ^ 2) := by
  rw [minMaxBounds_eq_minMaxBoundsOn] at hne
  have hK := isDiagonalAddTerms_hamiltonianKS Λ plaq g
  have hH := isDiagonalAddTerms_hamiltonian (g := g) hℓ hplaq
  have h := hK.minMaxValueOn_le_mul (H' := hamiltonian ℓ Λ plaq g) (by positivity)
    (fun x _ ↦ abs_re_basisInner_sub_le hℓ hplaq hg hd x)
    (hH.bddBelow_of_finite (finite_electricEnergy_le hg) _ _) hne
  rw [sum_magnetic_norm] at h
  rw [eigenvalue, StrongCoupling.minMaxValue_eq_minMaxValueOn,
    StrongCoupling.minMaxValue_eq_minMaxValueOn]
  exact h

/-- **The error of the spin-gauge model** is at most a constant over `ℓ²`: with `v = |P| / g²` and
`d` a bound on the number of plaquettes that contain a link, if `4 d ≤ g⁴ ℓ²` and
`v + μ_k ≤ (g²/4) ℓ²`, then `|μ_k(ℓ) - μ_k| ≤ (4 d |μ_k + v| / g⁴ + 8 v² / g²) / ℓ²`. -/
theorem abs_eigenvalue_sub_le (hℓ' : 4 * d ≤ g ^ 4 * (ℓ : ℝ) ^ 2)
    (hℓ'' : Fintype.card P / g ^ 2 + minMaxValue (hamiltonianKS Λ plaq g) S k ≤
      g ^ 2 / 4 * (ℓ : ℝ) ^ 2)
    (hne : (minMaxBounds (hamiltonianKS Λ plaq g) (S ∩ window E ℓ) k).Nonempty) :
    |eigenvalue Λ plaq g S ℓ k - minMaxValue (hamiltonianKS Λ plaq g) S k| ≤
      (4 * d / g ^ 4 * |minMaxValue (hamiltonianKS Λ plaq g) S k + Fintype.card P / g ^ 2| +
        8 * (Fintype.card P / g ^ 2) ^ 2 / g ^ 2) / (ℓ : ℝ) ^ 2 := by
  set μ := minMaxValue (hamiltonianKS Λ plaq g) S k with hμ
  set v := (Fintype.card P : ℝ) / g ^ 2 with hv
  set ε := 4 * d / (g ^ 4 * ((ℓ : ℝ) * (ℓ + 1))) with hε
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hg4 : 0 < g ^ 4 := by positivity
  have hg2 : 0 < g ^ 2 := by positivity
  have hv0 : 0 ≤ v := by positivity
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε < 1 := by
    rw [hε, div_lt_one (by positivity)]
    refine hℓ'.trans_lt ?_
    gcongr
    nlinarith
  have hε2 : ε ≤ 4 * d / g ^ 4 / (ℓ : ℝ) ^ 2 := by
    rw [hε, div_div]
    gcongr
    nlinarith
  have h1 := minMaxValue_le_div hℓ hplaq hg hd hε1 hne
  rw [← hμ, ← hv, ← hε, le_div_iff₀ (by linarith)] at h1
  have h2 := eigenvalue_le_mul hℓ hplaq hg hd hne
  rw [← hv, ← hε] at h2
  have hD : g ^ 2 / 4 * (ℓ : ℝ) ^ 2 ≤ g ^ 2 / 2 * ((ℓ : ℝ) + 1) ^ 2 - v - μ := by nlinarith
  have hD0 : 0 < g ^ 2 / 4 * (ℓ : ℝ) ^ 2 := by positivity
  have h3 := minMaxValue_window_le (Λ := Λ) (plaq := plaq) (g := g) (S := S) (M := ℓ) (k := k) (by
    rw [minMaxBounds_eq_minMaxBoundsOn] at hne ⊢
    exact hne.mono (minMaxBoundsOn_mono (Finsupp.supported_mono Set.inter_subset_left)))
    (by linarith)
  rw [← hμ, ← hv] at h3
  have h4 : v ^ 2 / (g ^ 2 / 2 * ((ℓ : ℝ) + 1) ^ 2 - v - μ) ≤ 4 * v ^ 2 / g ^ 2 / (ℓ : ℝ) ^ 2 := by
    refine (div_le_div_of_nonneg_left (sq_nonneg v) hD0 hD).trans (le_of_eq ?_)
    field_simp
  have h5 : ε * (μ + v) ≤ 4 * d / g ^ 4 / (ℓ : ℝ) ^ 2 * |μ + v| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hε0).trans
      (mul_le_mul_of_nonneg_right hε2 (abs_nonneg _))
  have h6 : 0 ≤ 4 * v ^ 2 / g ^ 2 / (ℓ : ℝ) ^ 2 := by positivity
  have h7 : (4 * d / g ^ 4 * |μ + v| + 8 * v ^ 2 / g ^ 2) / (ℓ : ℝ) ^ 2 =
      4 * d / g ^ 4 / (ℓ : ℝ) ^ 2 * |μ + v| + 2 * (4 * v ^ 2 / g ^ 2 / (ℓ : ℝ) ^ 2) := by ring
  rw [h7, abs_le]
  constructor
  · linarith
  · have h8 := mul_le_mul_of_nonneg_left (h3.trans (add_le_add_right h4 μ))
      (show 0 ≤ 1 + ε by linarith)
    have h9 : ε * (4 * v ^ 2 / g ^ 2 / (ℓ : ℝ) ^ 2) ≤ 4 * v ^ 2 / g ^ 2 / (ℓ : ℝ) ^ 2 :=
      mul_le_of_le_one_left h6 hε1.le
    linarith

end Bounds

/-! ### Convergence -/

section Convergence

variable (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (hg : g ≠ 0)

include hplaq hg

variable (S) in
/-- **The eigenvalues of the spin-gauge model converge to those of compact QED** with error
`O(1/ℓ²)`, at every coupling. -/
theorem isBigO_eigenvalue_sub (k : ℕ) :
    (fun ℓ : ℕ ↦ eigenvalue Λ plaq g S ℓ k - minMaxValue (hamiltonianKS Λ plaq g) S k) =O[atTop]
      fun ℓ : ℕ ↦ ((ℓ : ℝ) ^ 2)⁻¹ := by
  by_cases hne : (minMaxBounds (hamiltonianKS Λ plaq g) S k).Nonempty
  · have hd : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ Fintype.card P :=
      fun e ↦ Finset.card_le_univ _
    have hsq : Tendsto (fun ℓ : ℕ ↦ (ℓ : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
    have h1 := (hsq.const_mul_atTop (show 0 < g ^ 4 by positivity)).eventually_ge_atTop
      (4 * (Fintype.card P : ℝ))
    have h2 := (hsq.const_mul_atTop (show 0 < g ^ 2 / 4 by positivity)).eventually_ge_atTop
      (Fintype.card P / g ^ 2 + minMaxValue (hamiltonianKS Λ plaq g) S k)
    have h3 : ∀ᶠ ℓ : ℕ in atTop,
        (minMaxBounds (hamiltonianKS Λ plaq g) (S ∩ window E ℓ) k).Nonempty := by
      obtain ⟨e, he⟩ := hne
      obtain ⟨s, hs, hk⟩ := exists_card_of_mem_minMaxBounds he
      filter_upwards [eventually_ge_atTop (s.sup maxFlux)] with ℓ hl
      exact minMaxBounds_nonempty _ (fun l hls ↦
        ⟨hs hls, maxFlux_le_iff.1 ((Finset.le_sup hls).trans hl)⟩) hk
    refine IsBigO.of_bound (4 * (Fintype.card P : ℝ) / g ^ 4 *
      |minMaxValue (hamiltonianKS Λ plaq g) S k + Fintype.card P / g ^ 2| +
        8 * (Fintype.card P / g ^ 2) ^ 2 / g ^ 2) ?_
    filter_upwards [h1, h2, h3, eventually_gt_atTop 0] with ℓ hl1 hl2 hl3 hl0
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv]
    exact abs_eigenvalue_sub_le hl0 hplaq hg hd hl1 hl2 hl3
  · have h0 : ∀ ℓ : ℕ, eigenvalue Λ plaq g S ℓ k - minMaxValue (hamiltonianKS Λ plaq g) S k = 0 :=
      fun ℓ ↦ by
        have h1 : ¬(minMaxBounds (hamiltonian ℓ Λ plaq g) (S ∩ window E ℓ) k).Nonempty := fun h ↦ by
          refine hne (nonempty_minMaxBounds_of (T := hamiltonian ℓ Λ plaq g) ?_)
          rw [minMaxBounds_eq_minMaxBoundsOn] at h ⊢
          exact h.mono (minMaxBoundsOn_mono (Finsupp.supported_mono Set.inter_subset_left))
        rw [eigenvalue, minMaxValue, minMaxValue, Set.not_nonempty_iff_eq_empty.1 h1,
          Set.not_nonempty_iff_eq_empty.1 hne, sub_self]
    simp only [h0]
    exact isBigO_zero _ _

variable (S) in
/-- **The eigenvalues of the spin-gauge model converge** to those of compact QED. -/
theorem tendsto_eigenvalue (k : ℕ) : Tendsto (fun ℓ : ℕ ↦ eigenvalue Λ plaq g S ℓ k) atTop
    (𝓝 (minMaxValue (hamiltonianKS Λ plaq g) S k)) := by
  have hsq : Tendsto (fun ℓ : ℕ ↦ ((ℓ : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  exact tendsto_sub_nhds_zero_iff.1 ((isBigO_eigenvalue_sub S hplaq hg k).trans_tendsto hsq)

variable (S) in
/-- **The gap of the spin-gauge model** differs from that of compact QED by `O(1/ℓ²)`, at every
coupling. -/
theorem isBigO_gap_sub :
    (fun ℓ : ℕ ↦ (eigenvalue Λ plaq g S ℓ 1 - eigenvalue Λ plaq g S ℓ 0) -
      (minMaxValue (hamiltonianKS Λ plaq g) S 1 - minMaxValue (hamiltonianKS Λ plaq g) S 0))
        =O[atTop] fun ℓ : ℕ ↦ ((ℓ : ℝ) ^ 2)⁻¹ :=
  ((isBigO_eigenvalue_sub S hplaq hg 1).sub (isBigO_eigenvalue_sub S hplaq hg 0)).congr_left
    fun ℓ ↦ by ring

variable (S) in
/-- **The gap of the spin-gauge model converges** to that of compact QED. -/
theorem tendsto_gap :
    Tendsto (fun ℓ : ℕ ↦ eigenvalue Λ plaq g S ℓ 1 - eigenvalue Λ plaq g S ℓ 0) atTop
      (𝓝 (minMaxValue (hamiltonianKS Λ plaq g) S 1 - minMaxValue (hamiltonianKS Λ plaq g) S 0)) :=
  (tendsto_eigenvalue S hplaq hg 1).sub (tendsto_eigenvalue S hplaq hg 0)

/-! ### Eigenvectors and spectral projections -/

/-- **Eigenvectors of the spin-gauge Hamiltonian** for its first `n + 1` eigenvalues, orthonormal
and supported on the fluxes `|l_e| ≤ ℓ` in `S`. -/
theorem exists_orthonormal_eigenvectors (hS : PreservesFluxes Λ plaq g S) {ℓ : ℕ} (hℓ : 0 < ℓ)
    {n : ℕ} (hne : (minMaxBounds (hamiltonian ℓ Λ plaq g) (S ∩ window E ℓ) n).Nonempty) :
    ∃ x : Fin (n + 1) → Finsupp.supported ℂ ℂ S,
      Orthonormal ℂ (fun j ↦ toL2Closure (fluxBasis ℤ E) (Finsupp.supported ℂ ℂ S) (x j)) ∧
      ∀ j, (x j : (E → ℤ) →₀ ℂ) ∈ Finsupp.supported ℂ ℂ (S ∩ window E ℓ) ∧
        hamiltonian ℓ Λ plaq g (x j) =
          (eigenvalue Λ plaq g S ℓ j : ℂ) • (x j : (E → ℤ) →₀ ℂ) := by
  have hH := isDiagonalAddTerms_hamiltonian (g := g) hℓ hplaq
  have hT := sum_loopTerm_mem_supported hℓ hplaq hg hS
  have hfin : {l : E → ℤ | maxFlux l ≤ ℓ}.Finite :=
    (window E ℓ).finite_toSet.subset fun l hl ↦ maxFlux_le_iff.1 hl
  rw [minMaxBounds_inter_window] at hne
  obtain ⟨x, hx, hx'⟩ := hH.exists_orthonormal_eigenvectors_cutoff (finite_electricEnergy_le hg)
    (hamiltonian_mem_of_sum_loopTerm_mem hT) hT hfin (cutoffEnd_mem_supported _) hne
  refine ⟨x, hx, fun j ↦ ?_⟩
  obtain ⟨h1, h2, -⟩ := hx' j
  have h3 : (x j : (E → ℤ) →₀ ℂ) ∈ Finsupp.supported ℂ ℂ (S ∩ window E ℓ) := by
    rw [supported_inter_window]; exact ⟨(x j).property, h1⟩
  have h4 := hamiltonian_mem_supported hℓ hplaq hg hS _ h3
  rw [supported_inter_window] at h4
  rw [cutoffEnd_eq_self h4.2, ← minMaxValue_inter_window] at h2
  exact ⟨h3, h2⟩

section Projection

variable (hS : PreservesFluxes Λ plaq g S)
  (v : HilbertBasis {k | (minMaxBounds (hamiltonianKS Λ plaq g) S k).Nonempty} ℂ
    (L2Closure (fluxBasis ℤ E) (Finsupp.supported ℂ ℂ S)))
  (hv : ∀ k, (v k, (minMaxValue (hamiltonianKS Λ plaq g) S k : ℂ) • v k) ∈
    (sectorOperator hS).graph)
  {n : ℕ} (hlev : ∀ i : Fin (n + 1), (minMaxBounds (hamiltonianKS Λ plaq g) S i).Nonempty)
  {δ : ℝ} (hδ0 : 0 < δ)
  (hδ : (minMaxBounds (hamiltonianKS Λ plaq g) S (n + 1)).Nonempty →
    minMaxValue (hamiltonianKS Λ plaq g) S n + δ ≤ minMaxValue (hamiltonianKS Λ plaq g) S (n + 1))

include hv hlev hδ0 hδ

/-- **The distance of the spectral projections** of the spin-gauge model and of compact QED: let the
first `n + 1` eigenvalues `μ_j` of compact QED lie at least `δ` below the others, let `v_j` be
orthonormal eigenvectors, and let `x_j` be orthonormal eigenvectors of the spin-gauge Hamiltonian
for its first `n + 1` eigenvalues `μ_j(ℓ)`. With `ε = 4 d / (g⁴ ℓ(ℓ+1)) < 1`,
`‖P - P_ℓ‖² ≤ (2/δ) ∑_j ((μ_j(ℓ) + ε |P| / g²) / (1 - ε) - μ_j)`. -/
theorem norm_spanProjection_sub_sq_le {ℓ : ℕ} (hℓ : 0 < ℓ) {d : ℕ}
    (hd : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ d)
    (hε : 4 * d / (g ^ 4 * (ℓ * (ℓ + 1))) < 1) {x : Fin (n + 1) → Finsupp.supported ℂ ℂ S}
    (hx : Orthonormal ℂ fun j ↦ toL2Closure (fluxBasis ℤ E) (Finsupp.supported ℂ ℂ S) (x j))
    (hE : ∀ j, hamiltonian ℓ Λ plaq g (x j) =
      (eigenvalue Λ plaq g S ℓ j : ℂ) • (x j : (E → ℤ) →₀ ℂ)) :
    ‖spanProjection (fun i : Fin (n + 1) ↦ v ⟨i, hlev i⟩) - spanProjection fun j ↦
        toL2Closure (fluxBasis ℤ E) (Finsupp.supported ℂ ℂ S) (x j)‖ ^ 2 ≤
      2 * ((∑ j : Fin (n + 1), ((eigenvalue Λ plaq g S ℓ j +
          4 * d / (g ^ 4 * (ℓ * (ℓ + 1))) * (Fintype.card P / g ^ 2)) /
            (1 - 4 * d / (g ^ 4 * (ℓ * (ℓ + 1)))) -
          minMaxValue (hamiltonianKS Λ plaq g) S j)) / δ) := by
  have hK := isDiagonalAddTerms_hamiltonianKS Λ plaq g
  have key : ∀ B : ℕ → Set ℝ,
      B = minMaxBoundsOn (fluxBasis ℤ E) (hamiltonianKS Λ plaq g) (Finsupp.supported ℂ ℂ S) →
      ∀ (v : HilbertBasis {k | (B k).Nonempty} ℂ
        (L2Closure (fluxBasis ℤ E) (Finsupp.supported ℂ ℂ S)))
        (_ : ∀ k, (v k, ((sInf (B k) : ℝ) : ℂ) • v k) ∈ (sectorOperator hS).graph)
        (hlev : ∀ i : Fin (n + 1), (B i).Nonempty)
        (_ : (B (n + 1)).Nonempty → sInf (B n) + δ ≤ sInf (B (n + 1))),
        ‖spanProjection (fun i : Fin (n + 1) ↦ v ⟨i, hlev i⟩) - spanProjection fun j ↦
          toL2Closure (fluxBasis ℤ E) (Finsupp.supported ℂ ℂ S) (x j)‖ ^ 2 ≤
        2 * ((∑ j : Fin (n + 1), ((basisInner (fluxBasis ℤ E) (x j : (E → ℤ) →₀ ℂ)
          (hamiltonianKS Λ plaq g (x j))).re - sInf (B j))) / δ) := by
    rintro _ rfl v hv hlev hδ
    exact hK.norm_spanProjection_sub_sq_le (finite_electricEnergy_le hg)
      (hamiltonianKS_mem_supported hS) (StrongCoupling.sum_loopTerm_mem_supported hS) v hv hlev
      hδ0 hδ hx
  refine (key _ (funext fun k ↦ minMaxBounds_eq_minMaxBoundsOn _ S k) v hv hlev hδ).trans ?_
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun j _ ↦ sub_le_sub_right ?_ _) hδ0.le) zero_le_two
  have h1 : (basisInner (fluxBasis ℤ E) (x j : (E → ℤ) →₀ ℂ) (x j : (E → ℤ) →₀ ℂ)).re = 1 := by
    rw [re_basisInner_self, show ‖toL2 (fluxBasis ℤ E) (x j : (E → ℤ) →₀ ℂ)‖ = 1 from hx.1 j,
      one_pow]
  have h2 := (abs_le.1 (hK.abs_sub_le_of_diagonal (by positivity)
    (abs_re_basisInner_sub_le hℓ hplaq hg hd (x j : (E → ℤ) →₀ ℂ)))).1
  rw [hE, map_smul, smul_eq_mul, Complex.re_ofReal_mul, h1, sum_magnetic_norm] at h2
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- **The spectral projections of the spin-gauge model converge in norm** to those of compact QED,
with error `O(1/ℓ)`, at every coupling: `x_ℓ` are orthonormal eigenvectors of the spin-gauge
Hamiltonian for its first `n + 1` eigenvalues, which exist by
`LGT.SpinGauge.exists_orthonormal_eigenvectors`, and the first `n + 1` eigenvalues of compact QED
lie at least `δ > 0` below the others. For `n = 0` this is the convergence of the ground state. -/
theorem isBigO_spanProjection_sub {x : ℕ → Fin (n + 1) → Finsupp.supported ℂ ℂ S}
    (hx : ∀ᶠ ℓ in atTop,
      Orthonormal ℂ fun j ↦ toL2Closure (fluxBasis ℤ E) (Finsupp.supported ℂ ℂ S) (x ℓ j))
    (hE : ∀ᶠ ℓ : ℕ in atTop, ∀ j, hamiltonian ℓ Λ plaq g (x ℓ j) =
      (eigenvalue Λ plaq g S ℓ j : ℂ) • (x ℓ j : (E → ℤ) →₀ ℂ)) :
    (fun ℓ : ℕ ↦ spanProjection (fun i : Fin (n + 1) ↦ v ⟨i, hlev i⟩) - spanProjection fun j ↦
        toL2Closure (fluxBasis ℤ E) (Finsupp.supported ℂ ℂ S) (x ℓ j)) =O[atTop]
      fun ℓ : ℕ ↦ (ℓ : ℝ)⁻¹ := by
  have hd : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ Fintype.card P :=
    fun e ↦ Finset.card_le_univ _
  set ε := fun ℓ : ℕ ↦ 4 * (Fintype.card P : ℝ) / (g ^ 4 * (ℓ * (ℓ + 1))) with hε
  have hsq : Tendsto (fun ℓ : ℕ ↦ ((ℓ : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have h1 : ε =O[atTop] fun ℓ : ℕ ↦ ((ℓ : ℝ) ^ 2)⁻¹ := by
    refine IsBigO.of_bound (4 * (Fintype.card P : ℝ) / g ^ 4) ?_
    filter_upwards [eventually_gt_atTop 0] with ℓ hℓ
    have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      ← div_eq_mul_inv, div_div]
    have : (0 : ℝ) < g ^ 4 := by positivity
    simp only [hε]
    gcongr
    nlinarith
  have h2 : Tendsto ε atTop (𝓝 0) := h1.trans_tendsto hsq
  have h3 : (fun ℓ ↦ (1 - ε ℓ)⁻¹) =O[atTop] fun _ ↦ (1 : ℝ) := by
    have := (h2.const_sub 1).inv₀ (by norm_num)
    exact this.isBigO_one ℝ
  have h4 : (fun ℓ : ℕ ↦ 2 * ((∑ j : Fin (n + 1), ((eigenvalue Λ plaq g S ℓ j +
      ε ℓ * (Fintype.card P / g ^ 2)) / (1 - ε ℓ) - minMaxValue (hamiltonianKS Λ plaq g) S j)) /
        δ)) =O[atTop] fun ℓ : ℕ ↦ ((ℓ : ℝ) ^ 2)⁻¹ := by
    have h5 : ∀ j : Fin (n + 1), (fun ℓ : ℕ ↦ (eigenvalue Λ plaq g S ℓ j +
        ε ℓ * (Fintype.card P / g ^ 2)) / (1 - ε ℓ) - minMaxValue (hamiltonianKS Λ plaq g) S j)
          =O[atTop] fun ℓ : ℕ ↦ ((ℓ : ℝ) ^ 2)⁻¹ := fun j ↦ by
      have h6 := ((isBigO_eigenvalue_sub S hplaq hg (j : ℕ)).add (h1.const_mul_left
        (Fintype.card P / g ^ 2 + minMaxValue (hamiltonianKS Λ plaq g) S j))).mul h3
      simp only [mul_one] at h6
      refine h6.congr' ?_ EventuallyEq.rfl
      filter_upwards [h2.eventually_lt_const zero_lt_one] with ℓ hl
      have : 1 - ε ℓ ≠ 0 := by linarith
      field_simp
      ring
    simp only [div_eq_mul_inv (∑ j : Fin (n + 1), _) δ, mul_comm _ δ⁻¹]
    exact ((IsBigO.fun_sum fun j _ ↦ h5 j).const_mul_left _).const_mul_left _
  have h5 : (fun ℓ : ℕ ↦ ‖spanProjection (fun i : Fin (n + 1) ↦ v ⟨i, hlev i⟩) -
      spanProjection fun j ↦ toL2Closure (fluxBasis ℤ E) (Finsupp.supported ℂ ℂ S) (x ℓ j)‖ ^ 2)
        =O[atTop] fun ℓ : ℕ ↦ ((ℓ : ℝ)⁻¹) ^ 2 := by
    simp only [inv_pow]
    refine (IsBigO.of_bound 1 ?_).trans h4
    filter_upwards [hx, hE, h2.eventually_lt_const zero_lt_one, eventually_gt_atTop 0]
      with ℓ hxl hEl hl hℓ
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    exact (norm_spanProjection_sub_sq_le hplaq hg hS v hv hlev hδ0 hδ hℓ hd hl hxl hEl).trans
      (Real.le_norm_self _)
  exact (IsBigO.of_pow two_ne_zero h5).of_norm_left

end Projection

end Convergence

/-! ### The hypercubic lattice -/

/-- **The gap of the spin-gauge model on the hypercubic torus** `(ℤ/L)^D` with `L ≥ 4`, `D ≥ 1`, in
the sector without charges:

* at every coupling `g ≠ 0` it converges to the gap of compact QED, with error `O(1/ℓ²)`;
* for `g⁴ ≥ 40 e (D - 1)` it is, for `ℓ` large enough, larger than every number below `4 δ`, where
  `δ = g²/2 - 4 e (D - 1) / g²` is at least `(4/5) g²/2`.

How large `ℓ` must be may depend on `L`. -/
theorem hypercubic_gap {L D : ℕ} [NeZero L] (hL : 4 ≤ L) (hD : 1 ≤ D) {g : ℝ} (hg : g ≠ 0) :
    let S := fluxSector (hypercubicTorus L D) 0
    let H := hamiltonianKS (hypercubicTorus L D) (hypercubicSquares L D) g
    let gap := minMaxValue H S 1 - minMaxValue H S 0
    let gapSG := fun ℓ : ℕ ↦ eigenvalue (hypercubicTorus L D) (hypercubicSquares L D) g S ℓ 1 -
      eigenvalue (hypercubicTorus L D) (hypercubicSquares L D) g S ℓ 0
    ((fun ℓ ↦ gapSG ℓ - gap) =O[atTop] fun ℓ : ℕ ↦ ((ℓ : ℝ) ^ 2)⁻¹) ∧
      Tendsto gapSG atTop (𝓝 gap) ∧
      (40 * Real.exp 1 * (D - 1 : ℕ) ≤ g ^ 4 →
        let δ := g ^ 2 / 2 - 4 * Real.exp 1 * (D - 1 : ℕ) / g ^ 2
        4 / 5 * (g ^ 2 / 2) ≤ δ ∧ ∀ c < 4 * δ, ∀ᶠ ℓ in atTop, c < gapSG ℓ) := by
  intro S H gap gapSG
  have : Fact (1 < L) := ⟨by omega⟩
  have hplaq : ∀ p, (hypercubicSquares L D p).2.linkList.Nodup := fun p ↦
    Lattice.Path.nodup_linkList_of_card ((card_links_hypercubicSquares p).trans (by
      simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length]))
  have h1 := tendsto_gap S hplaq hg
  refine ⟨isBigO_gap_sub S hplaq hg, h1, fun hstrong ↦ ?_⟩
  obtain ⟨h2, h3, -⟩ := (hypercubic_gap_window hL hD hg).2.2 hstrong
  exact ⟨h2, fun c hc ↦ h1.eventually_const_lt (hc.trans_le h3)⟩

end SpinGauge

end LGT

end
