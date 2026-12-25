/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.QuantumLinkSU2.SymmetricFamily

/-!
# The symmetric family of `SU(2)` quantum links converges to the Kogut–Susskind theory

On a finite lattice, for closed paths that use no link twice, every eigenvalue `μ_k(n)` of the
symmetric family of `SU(2)` quantum links (`LGT.QuantumLinkSU2.symmetricHamiltonian`) on the
gauge-invariant states, with any static charges, converges to the eigenvalue `μ_k` of the
Kogut–Susskind Hamiltonian, with an error `O(1/n²)`:

`|μ_k(n) - μ_k| ≤ (64 · 2^L d |β| |μ_k + v| / g² + 24 v² / g²) / n²`,   `v = 4 |β| |P|`,

if at most `d` of the closed paths pass through a link, each has at most `L` links, and `n` is large
enough (`LGT.QuantumLinkSU2.abs_symmetricLevel_sub_le`). The eigenvalues are the min–max values on
the states with `2j ≤ n`.

With `LGT.QuantumLinkSU2.not_forall_tendsto_groundEnergy_of_isAsymmetric` this answers for which
representations the statement of arXiv:2602.23213v3, `main.tex`, lines 146–151, holds that the
Kogut–Susskind theory is the limit of large representations: it holds for the symmetric family and
fails for every family with `L² ≠ R²`.

**Scope restriction (matrix elements):** the symmetric family is defined by its matrix elements; see
`LGTLean/Models/QuantumLinkSU2/SymmetricFamily.lean` and
`docs/paper-gaps/mku26_quantum_link_limit.tex`.
-/

open ManyBody LGT.SU2Lattice LGT.SU2Lattice.Untruncated LGT.SU2Irreps Filter Topology Asymptotics
open scoped TensorProduct Matrix

noncomputable section

namespace LGT.QuantumLinkSU2

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ g, (D g).det = 1)
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  {Λ : Lattice V E} (plaq : P → Σ x : V, Λ.Path x x) (g2 β : ℝ)
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (matter : ∀ v, Matter D (Module.End ℂ (MM v)))
  {κM : V → Type*} (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))

/-- **The eigenvalues of the symmetric family of quantum links** on the gauge-invariant states with
`2j ≤ n` on every link, counted from `k = 0` with multiplicity. -/
def symmetricLevel (n k : ℕ) : ℝ :=
  minMaxValueOn (productBasis bM fun _ : E ↦ linkBasis) (symmetricHamiltonian hD plaq g2 β matter n)
    (spinStates hD Λ matter ⊓ truncatedStates E MM n) k

/-- The eigenvalues of the Kogut–Susskind Hamiltonian on the gauge-invariant states. -/
def kogutSusskindLevel (k : ℕ) : ℝ :=
  minMaxValueOn (productBasis bM fun _ : E ↦ linkBasis)
    (gaugeHamiltonian (normCoupling D hD) Λ plaq g2 β matter) (spinStates hD Λ matter) k

/-- The set of Rayleigh bounds is empty or not independently of the operator. -/
theorem minMaxBoundsOn_nonempty_congr {κ M : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis κ ℂ M} {T T' : Module.End ℂ M} {K : Submodule ℂ M} {k : ℕ}
    (h : (minMaxBoundsOn b T K k).Nonempty) : (minMaxBoundsOn b T' K k).Nonempty := by
  obtain ⟨e, W, hW, hk, -⟩ := h
  exact minMaxBoundsOn_nonempty hW hk

/-- Rayleigh bounds of an operator whose form is bounded below. -/
theorem bddBelow_minMaxBoundsOn_of_le {κ M : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis κ ℂ M} {T : Module.End ℂ M} {K : Submodule ℂ M} {k : ℕ} {m : ℝ}
    (h : ∀ x ∈ K, m * ‖toL2 b x‖ ^ 2 ≤ (basisInner b x (T x)).re) :
    BddBelow (minMaxBoundsOn b T K k) := by
  refine ⟨m, ?_⟩
  rintro e ⟨W, hWK, hW, he⟩
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff W).1 (by rintro rfl; simp at hW)
  have h1 := (h x (hWK hx)).trans (he x hx)
  rw [re_basisInner_self] at h1
  have h2 : 0 < ‖toL2 b x‖ := norm_pos_iff.2 ((map_ne_zero_iff _ (toL2_injective b)).2 hx0)
  exact le_of_mul_le_mul_right h1 (by positivity)

/-- The numerical part of the estimate. -/
private theorem error_le {K v μ μ' l ε a N g2 : ℝ} (hg : 0 < g2) (hN : 0 < N)
    (hε0 : 0 ≤ ε) (hε : ε ≤ K / N) (hK : K ≤ N / 2) (ha : g2 / 8 * N ≤ a)
    (hμ : 2 * (v + μ) ≤ g2 / 8 * N) (hlow : μ ≤ (l + ε * v) / (1 - ε))
    (hup : l ≤ (1 + ε) * μ' + ε * v) (hcut : μ' ≤ μ + v ^ 2 / (a - v - μ)) :
    |l - μ| ≤ (K * |μ + v| + 24 * v ^ 2 / g2) / N := by
  have hε1 : ε ≤ 1 / 2 := hε.trans (by rw [div_le_iff₀ hN]; linarith)
  have h1 : 0 < 1 - ε := by linarith
  rw [le_div_iff₀ h1] at hlow
  have h2 : ε * (μ + v) ≤ K / N * |μ + v| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hε0).trans
      (mul_le_mul_of_nonneg_right hε (abs_nonneg _))
  have h3 : g2 / 16 * N ≤ a - v - μ := by linarith
  have h4 : v ^ 2 / (a - v - μ) ≤ 16 * v ^ 2 / (g2 * N) := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h3) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 16 * v ^ 2)]
  have h5 : (0 : ℝ) ≤ 16 * v ^ 2 / (g2 * N) := by positivity
  have h6 : (K * |μ + v| + 24 * v ^ 2 / g2) / N = K / N * |μ + v| + 24 * v ^ 2 / (g2 * N) := by
    field_simp
  have h7 : 24 * v ^ 2 / (g2 * N) = 3 / 2 * (16 * v ^ 2 / (g2 * N)) := by ring
  rw [h6, h7, abs_le]
  constructor
  · linarith
  · have h8 : (1 + ε) * μ' ≤ (1 + ε) * (μ + 16 * v ^ 2 / (g2 * N)) :=
      mul_le_mul_of_nonneg_left (hcut.trans (by linarith)) (by linarith)
    have h9 : ε * (16 * v ^ 2 / (g2 * N)) ≤ 1 / 2 * (16 * v ^ 2 / (g2 * N)) :=
      mul_le_mul_of_nonneg_right hε1 h5
    linarith

section Bounds

variable {g2} (hg : 0 < g2) (hplaq : ∀ p, (plaq p).2.linkList.Nodup) {d L : ℕ}
  (hd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.linkList).card ≤ d)
  (hL : ∀ p, (plaq p).2.linkList.length ≤ L)

include hg hplaq hd hL

/-- **The error of the symmetric family is at most a constant over `n²`.** With `v = 4 |β| |P|`, if
`128 · 2^L d |β| / g² ≤ n²` and `2 (v + μ_k) ≤ g² n² / 8`, then
`|μ_k(n) - μ_k| ≤ (64 · 2^L d |β| |μ_k + v| / g² + 24 v² / g²) / n²`. -/
theorem abs_symmetricLevel_sub_le {n k : ℕ} (hn : 0 < n)
    (hn1 : 64 * 2 ^ L * d * |β| / g2 ≤ (n : ℝ) ^ 2 / 2)
    (hn2 : 2 * (4 * |β| * Fintype.card P + kogutSusskindLevel hD plaq g2 β matter bM k) ≤
      g2 / 8 * (n : ℝ) ^ 2)
    (hne : (minMaxBoundsOn (productBasis bM fun _ : E ↦ linkBasis)
      (gaugeHamiltonian (normCoupling D hD) Λ plaq g2 β matter)
      (spinStates hD Λ matter ⊓ truncatedStates E MM n) k).Nonempty) :
    |symmetricLevel hD plaq g2 β matter bM n k - kogutSusskindLevel hD plaq g2 β matter bM k| ≤
      (64 * 2 ^ L * d * |β| / g2 *
          |kogutSusskindLevel hD plaq g2 β matter bM k + 4 * |β| * Fintype.card P| +
        24 * (4 * |β| * Fintype.card P) ^ 2 / g2) / (n : ℝ) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hdiag := isDiagonalAddTerms_gaugeHamiltonian (Λ := Λ) hD plaq g2 β matter bM
  have hsum : ∑ _p : P, |β| * (2 + 2) = 4 * |β| * Fintype.card P := sum_spinLoopTerm_norm β
  set ε : ℝ := 64 * 2 ^ L * d * |β| / (g2 * (n * (n + 3))) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hεle : ε ≤ 64 * 2 ^ L * d * |β| / g2 / (n : ℝ) ^ 2 := by
    rw [hε, div_div]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (by nlinarith) hg.le
  have hε1 : ε < 1 := by
    refine hεle.trans_lt ?_
    rw [div_lt_one (by positivity)]
    have : 0 < (n : ℝ) ^ 2 := by positivity
    linarith
  have hform := abs_re_basisInner_symmetricHamiltonian_sub_le hD plaq β matter bM hg hplaq hd hL n
  have hbdd := bddBelow_minMaxBoundsOn_of_nonneg (hD := hD) (plaq := plaq) (β := β)
    (matter := matter) (bM := bM) hg.le (spinStates hD Λ matter) k
  have hlow := hdiag.minMaxValueOn_le_div (H' := symmetricHamiltonian hD plaq g2 β matter n) hε0
    (fun x (_ : x ∈ spinStates hD Λ matter ⊓ truncatedStates E MM n) ↦ hform x) hε1 inf_le_left hbdd
    (minMaxBoundsOn_nonempty_congr hne)
  have hω : ∀ q : (∀ v, κM v) × (E → LinkLabel), 0 ≤ ∑ e, spinEnergy g2 (q.2 e) :=
    fun q ↦ Finset.sum_nonneg fun e _ ↦ by unfold spinEnergy; positivity
  have hbdd' : BddBelow (minMaxBoundsOn (productBasis bM fun _ : E ↦ linkBasis)
      (symmetricHamiltonian hD plaq g2 β matter n)
      (spinStates hD Λ matter ⊓ truncatedStates E MM n) k) := by
    refine bddBelow_minMaxBoundsOn_of_le (m := -(4 * |β| * Fintype.card P)) fun x _ ↦ ?_
    have h1 := (abs_le.1 (hdiag.abs_sub_le_of_diagonal hε0 (hform x))).1
    have h2 := hdiag.mul_norm_sq_le (x := x) fun k _ ↦ hω k
    rw [hsum, re_basisInner_self] at h1
    rw [hsum, zero_sub] at h2
    nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hε1.le)]
  have hup := hdiag.minMaxValueOn_le_mul (H' := symmetricHamiltonian hD plaq g2 β matter n) hε0
    (fun x (_ : x ∈ spinStates hD Λ matter ⊓ truncatedStates E MM n) ↦ hform x) hbdd' hne
  rw [hsum] at hlow hup
  have ha : g2 / 8 * (n : ℝ) ^ 2 ≤ excludedEnergy g2 n := by
    unfold excludedEnergy
    nlinarith [mul_pos hg hn']
  have hcut := minMaxValueOn_truncated_le (hD := hD) (plaq := plaq) (β := β) (matter := matter)
    (bM := bM) hg.le (N := n) (k := k) (hne.mono (minMaxBoundsOn_mono inf_le_left)) (by
      have h1 : 0 < g2 / 8 * (n : ℝ) ^ 2 := by positivity
      have h2 := hn2
      unfold kogutSusskindLevel at h2
      linarith)
  exact error_le hg (by positivity) hε0 hεle hn1 ha hn2 hlow hup hcut

/-- **Every eigenvalue of the symmetric family converges to that of the Kogut–Susskind theory with
an error `O(1/n²)`**, on the gauge-invariant states with any static charges. -/
theorem isBigO_symmetricLevel_sub {k : ℕ}
    (hne : (minMaxBoundsOn (productBasis bM fun _ : E ↦ linkBasis)
      (gaugeHamiltonian (normCoupling D hD) Λ plaq g2 β matter)
      (spinStates hD Λ matter) k).Nonempty) :
    (fun n : ℕ ↦ symmetricLevel hD plaq g2 β matter bM n k -
      kogutSusskindLevel hD plaq g2 β matter bM k) =O[atTop] fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 := by
  -- a finite-dimensional space of states has bounded spins
  obtain ⟨-, W, hW, hWk, -⟩ := hne
  have : Module.Finite ℂ W := Module.finite_of_finrank_pos (by omega)
  obtain ⟨N, hWN⟩ := exists_le_truncatedStates W
  have hsq : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  refine IsBigO.of_bound (64 * 2 ^ L * d * |β| / g2 *
    |kogutSusskindLevel hD plaq g2 β matter bM k + 4 * |β| * Fintype.card P| +
      24 * (4 * |β| * Fintype.card P) ^ 2 / g2) ?_
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop N,
    (hsq.atTop_div_const two_pos).eventually_ge_atTop (64 * 2 ^ L * d * |β| / g2),
    (hsq.const_mul_atTop (by positivity : 0 < g2 / 8)).eventually_ge_atTop
      (2 * (4 * |β| * Fintype.card P + kogutSusskindLevel hD plaq g2 β matter bM k))]
    with n h0 h1 h2 h3
  have hmono : truncatedStates E MM N ≤ truncatedStates E MM n := by
    rw [truncatedStates_eq_cutoffSpan bM, truncatedStates_eq_cutoffSpan bM]
    exact cutoffSpan_mono fun _ h ↦ h.trans h1
  have hne' := minMaxBoundsOn_nonempty (b := productBasis bM fun _ : E ↦ linkBasis)
    (T := gaugeHamiltonian (normCoupling D hD) Λ plaq g2 β matter)
    (le_inf hW (hWN.trans hmono)) hWk
  have h4 := abs_symmetricLevel_sub_le hD plaq β matter bM hg hplaq hd hL h0 h2 h3 hne'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ) ^ 2),
    mul_one_div]
  exact h4

/-- **The Kogut–Susskind limit of the symmetric family**, for every eigenvalue: the hypothesis says
that there are at least `k + 1` independent gauge-invariant states. -/
theorem tendsto_symmetricLevel {k : ℕ}
    (hne : (minMaxBoundsOn (productBasis bM fun _ : E ↦ linkBasis)
      (gaugeHamiltonian (normCoupling D hD) Λ plaq g2 β matter)
      (spinStates hD Λ matter) k).Nonempty) :
    Tendsto (fun n ↦ symmetricLevel hD plaq g2 β matter bM n k) atTop
      (𝓝 (kogutSusskindLevel hD plaq g2 β matter bM k)) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  exact tendsto_sub_nhds_zero_iff.1
    ((isBigO_symmetricLevel_sub hD plaq β matter bM hg hplaq hd hL hne).trans_tendsto h1)

end Bounds

end LGT.QuantumLinkSU2
