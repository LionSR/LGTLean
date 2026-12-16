/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ZNLimitSpectrum

/-!
# The `ℤ_N` gauge theory as `N → ∞`: convergence of the low spectrum on the Gauss law sectors

`LGTLean.Examples.ZNLimitSpectrum` proves that the `k`-th eigenvalue of `H_N + λ |E|` on the
whole flux space `ℓ²(E → ℤ_N)`, with `λ = g² / δ²`, `δ = 2π / N`, and plaquette coupling `1 / g²`,
tends to the `k`-th min–max value of the Kogut–Susskind Hamiltonian `H_KS` of compact QED over
the finitely supported wave functions of the integer fluxes. This file proves the same on the
gauge-invariant sectors of the whole flux space.

*The sectors.* With static charges `q : V → ℤ`, the Gauss law `G_n |φ⟩ = q_n |φ⟩` of compact QED
selects, in the flux basis, the integer fluxes with `div l = q` (`LGT.Lattice.divergence`); the
`ℤ_N` Gauss law `G_n |φ⟩ = e^{-iδ q_n} |φ⟩`, `G_n = Π_{l+} P†_{l+} Π_{l-} P_{l-}`, selects the
fluxes modulo `N` with `div l ≡ q (mod N)`. Both Hamiltonians preserve these sectors, and the
min–max value of a Hamiltonian on a sector is taken over the finitely supported wave functions
supported on it (`LGT.Compression.minMaxValue` with the set of fluxes of the sector).

*The comparison preserves the Gauss laws.* Reduction modulo `N` maps the `U(1)` sector into the
`ℤ_N` sector (`LGT.ZNLimit.divergence_reduce`), so a trial space of `H_KS` on the `U(1)` sector
is carried into the `ℤ_N` sector. Conversely, on the window `|l_e| ≤ M` the divergence is at most
`2 |E| M`, so for `2 |E| M + |q_v| < N` a flux of the window whose reduction satisfies the `ℤ_N`
Gauss law satisfies the `U(1)` one (`LGT.ZNLimit.divergence_eq_of_reduce`): the projection of a
low-energy trial space of the `ℤ_N` sector onto the window of centred representatives, which the
confinement of `LGTLean.Examples.ZNLimitConfinement` controls uniformly in `N`, lifts to the
`U(1)` sector. The variational comparison of `LGTLean.Examples.ZNLimitSpectrum` is stated for
any sets of basis states compatible in these two ways
(`LGT.ZNLimit.tendsto_minMaxValue_hamiltonianZN_of_compatible`), and applies.

*The theorem.* For every `k` below the number of flux states of the `U(1)` sector, the `k`-th
eigenvalue of `H_N + λ |E|` on the `ℤ_N` sector of charges `q mod N` tends to the `k`-th min–max
value of `H_KS` on the `U(1)` sector of charges `q`
(`LGT.ZNLimit.tendsto_minMaxValue_hamiltonianZN_gauss`,
`LGT.ZNLimit.eventually_abs_eigenvalues_gauss_sub_minMaxValue_lt`). When the `U(1)` sector
contains a flux and some plaquette loop has nonzero flow, the sector is infinite and the
statement holds for every `k` (`LGT.ZNLimit.tendsto_minMaxValue_hamiltonianZN_gauss_of_mem`).

**Scope restriction (low spectrum as min–max values, finite lattice, sectors with more than `k`
states):** as in `LGTLean.Examples.ZNLimitSpectrum`, "tends to" is formalized as the convergence
of eigenvalues to min–max values over finitely supported wave functions, on a finite lattice, with
the scaling `λ = g² / δ²` and plaquette coupling `1 / g²`. On a sector the statement assumes that
the `U(1)` sector has more than `k` flux states, so that its `k`-th min–max value is a genuine
level rather than the value `0` given to an infimum over no trial spaces. Dropping this hypothesis
needs that a `ℤ_N` sector has, for large `N`, no more states than the `U(1)` sector (true since
the incidence matrix of a graph is totally unimodular), which is not formalized. See
`docs/paper-gaps/zcr16_zn_large_n_limit.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 856–866 (`H_N`
"tends to" `eq:abKS` as `N → ∞`), line 726 (`eq:abKS`), lines 746–758 (the Gauss law of compact
QED with static charges) and lines 871–884 (the `ℤ_N` Gauss law with static modular charges).

## Main results

* `LGT.ZNLimit.eventually_divergence_eq_of_reduce` — for large `N`, the two Gauss laws agree on
  a flux window.
* `LGT.ZNLimit.infinite_divergence_eq_of_mem` — a nonempty `U(1)` sector of a lattice with a
  closed path of nonzero flow is infinite.
* `LGT.ZNLimit.tendsto_minMaxValue_hamiltonianZN_gauss`,
  `LGT.ZNLimit.tendsto_minMaxValue_hamiltonianZN_gauss_of_mem`,
  `LGT.ZNLimit.eventually_abs_eigenvalues_gauss_sub_minMaxValue_lt` — **the low spectrum of the
  untruncated `ℤ_N` theory on a Gauss law sector converges to that of compact QED on the
  corresponding sector**.
-/

namespace LGT

namespace ZNLimit

open Compression Real Filter Topology

variable {E : Type*} [Fintype E] [DecidableEq E] {V : Type*} [Fintype V] [DecidableEq V]
  (Λ : Lattice V E) {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x)

omit [Fintype V] in
/-- **The two Gauss laws agree on a flux window for large `N`**: for every window `|l_e| ≤ M`
and static charges `q`, for all large `N`, a flux of the window whose reduction modulo `N`
satisfies the `ℤ_N` Gauss law `div l ≡ q (mod N)` satisfies the `U(1)` Gauss law `div l = q`.
Source: arXiv:1503.02312, lines 746–758 and 871–884. -/
theorem eventually_divergence_eq_of_reduce [Finite V] (q : V → ℤ) (M : ℕ) :
    ∀ᶠ N in atTop, ∀ l ∈ window E M,
      (∀ v, Λ.divergence (reduce E N l) v = (q v : ZMod N)) → ∀ v, Λ.divergence l v = q v := by
  have hN : ∀ᶠ N : ℕ in atTop, ∀ v, (2 * Fintype.card E * M : ℤ) + |q v| < N :=
    eventually_all.mpr fun v ↦
      (tendsto_natCast_atTop_atTop (R := ℤ)).eventually_gt_atTop _
  filter_upwards [hN] with N hN l hl h v
  exact divergence_eq_of_reduce Λ (mem_window.mp hl) (hN v) (h v)

omit [Fintype V] in
/-- **A `U(1)` Gauss law sector is infinite** once it contains a flux `l₀` and the lattice has a
closed path of nonzero flow `w`: the fluxes `l₀ + n w`, `n ∈ ℤ`, all satisfy the Gauss law. -/
theorem infinite_divergence_eq_of_mem {q : V → ℤ} {l₀ : E → ℤ}
    (hl₀ : ∀ v, Λ.divergence l₀ v = q v) {x : V} (p : Λ.Path x x) (hp : p.flow ≠ 0) :
    {l : E → ℤ | ∀ v, Λ.divergence l v = q v}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℤ ↦ l₀ + fun e ↦ p.flow e • n)
    (fun n m h ↦ ?_) fun n ↦ Set.mem_ofPred.mpr fun v ↦ ?_
  · obtain ⟨e, he⟩ := Function.ne_iff.mp hp
    have h' := congrFun h e
    simp only [Pi.add_apply, add_right_inj, smul_eq_mul] at h'
    exact mul_left_cancel₀ he h'
  · rw [Lattice.divergence_add, Lattice.divergence_zsmul_right, Lattice.Path.divergence_flow_loop,
      zero_smul, add_zero, hl₀]

/-- **The large-`N` limit of the low spectrum on a Gauss law sector**: on a finite lattice with
plaquette loops `plaq p` and static charges `q`, with `λ = g² / δ²`, `δ = 2π / N`, and plaquette
coupling `1 / g²`, let the `U(1)` sector `{l | div l = q}` have more than `k` flux states. Then
the `k`-th min–max value of `H_N + λ |E|` on the `ℤ_N` sector `{l | div l ≡ q (mod N)}`, its
`k`-th smallest eigenvalue there (`LGT.Compression.minMaxValue_eq_eigenvalues`), tends as
`N → ∞` to the `k`-th min–max value of `H_KS` over the finitely supported wave functions of the
`U(1)` sector. Source: arXiv:1503.02312, lines 856–866, line 726, lines 746–758 and 871–884. -/
theorem tendsto_minMaxValue_hamiltonianZN_gauss {g : ℝ} (hg : g ≠ 0) (q : V → ℤ) {k : ℕ}
    (hk : (k : ℕ∞) < {l : E → ℤ | ∀ v, Λ.divergence l v = q v}.encard) :
    Tendsto (fun N : ℕ ↦ minMaxValue (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
        ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1)
          {l : E → ZMod N | ∀ v, Λ.divergence l v = (q v : ZMod N)} k) atTop
      (𝓝 (minMaxValue (hamiltonianKS Λ plaq g) {l : E → ℤ | ∀ v, Λ.divergence l v = q v} k)) := by
  refine tendsto_minMaxValue_hamiltonianZN_of_compatible Λ plaq hg k
    (S' := fun N ↦ {l : E → ZMod N | ∀ v, Λ.divergence l v = (q v : ZMod N)})
    (fun N l hl ↦ Set.mem_ofPred.mpr fun v ↦ by rw [divergence_reduce, Set.mem_ofPred.mp hl v])
    (eventually_divergence_eq_of_reduce Λ q) fun hS ↦ ?_
  exfalso
  obtain ⟨t, hts, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hk)
  obtain ⟨s, rfl⟩ := (Set.finite_of_encard_eq_coe (k := k + 1)
    (by rw [htc, Nat.cast_succ])).exists_finset_coe
  rw [Set.encard_coe_eq_coe_finsetCard] at htc
  have hcard : s.card = k + 1 := by exact_mod_cast htc
  have hne := minMaxBounds_nonempty (hamiltonianKS Λ plaq g) hts hcard.ge
  rw [hS] at hne
  exact Set.not_nonempty_empty hne

/-- **The large-`N` limit on a Gauss law sector, for every level**: if the `U(1)` sector of
charges `q` contains a flux `l₀` and some plaquette loop has nonzero flow, the sector is infinite
(`LGT.ZNLimit.infinite_divergence_eq_of_mem`), and for every `k` the `k`-th eigenvalue of
`H_N + λ |E|` on the `ℤ_N` sector of charges `q mod N` tends to the `k`-th min–max value of
`H_KS` on the `U(1)` sector. Source: arXiv:1503.02312, lines 856–866 and 871–884. -/
theorem tendsto_minMaxValue_hamiltonianZN_gauss_of_mem {g : ℝ} (hg : g ≠ 0) {q : V → ℤ}
    {l₀ : E → ℤ} (hl₀ : ∀ v, Λ.divergence l₀ v = q v) {p : P} (hp : (plaq p).2.flow ≠ 0)
    (k : ℕ) :
    Tendsto (fun N : ℕ ↦ minMaxValue (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
        ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1)
          {l : E → ZMod N | ∀ v, Λ.divergence l v = (q v : ZMod N)} k) atTop
      (𝓝 (minMaxValue (hamiltonianKS Λ plaq g) {l : E → ℤ | ∀ v, Λ.divergence l v = q v} k)) :=
  tendsto_minMaxValue_hamiltonianZN_gauss Λ plaq hg q (by
    rw [(infinite_divergence_eq_of_mem Λ hl₀ (plaq p).2 hp).encard_eq]
    exact ENat.natCast_lt_top k)

/-- **The large-`N` limit on a Gauss law sector, eigenvalue by eigenvalue**: if the `U(1)` sector
of charges `q` has more than `k` flux states, then for every `ε > 0`, for all large `N` the
`k`-th smallest eigenvalue of the compression of `H_N + λ |E|` to the `ℤ_N` sector
`div l ≡ q (mod N)` (the index `n - 1 - k` in the decreasing order) lies within `ε` of the
`k`-th min–max value of `H_KS` on the `U(1)` sector. Source: arXiv:1503.02312, lines 856–866
and 871–884. -/
theorem eventually_abs_eigenvalues_gauss_sub_minMaxValue_lt {g : ℝ} (hg : g ≠ 0) (q : V → ℤ)
    {k : ℕ} (hk : (k : ℕ∞) < {l : E → ℤ | ∀ v, Λ.divergence l v = q v}.encard) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ [NeZero N] (n : ℕ)
      (hn : Module.finrank ℂ (EuclideanSpace ℂ (Finset.univ.filter fun l : E → ZMod N ↦
        ∀ v, Λ.divergence l v = (q v : ZMod N))) = n) (hkn : k < n),
      |(isSymmetric_compressAlong (s := Finset.univ.filter fun l : E → ZMod N ↦
          ∀ v, Λ.divergence l v = (q v : ZMod N)) id
          (isHermitianKernel_hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹
            (coupling N g * Fintype.card E))).eigenvalues hn ⟨n - 1 - k, by omega⟩ -
        minMaxValue (hamiltonianKS Λ plaq g) {l : E → ℤ | ∀ v, Λ.divergence l v = q v} k| <
        ε := by
  filter_upwards [(tendsto_minMaxValue_hamiltonianZN_gauss Λ plaq hg q hk).eventually
    (Metric.ball_mem_nhds _ hε)] with N hN _ n hn hkn
  have h := minMaxValue_eq_eigenvalues (isSymmetric_compressAlong
    (s := Finset.univ.filter fun l : E → ZMod N ↦ ∀ v, Λ.divergence l v = (q v : ZMod N)) id
    (isHermitianKernel_hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹
      (coupling N g * Fintype.card E))) hn hkn
  rw [Finset.coe_filter_univ] at h
  rw [← h, ← Real.dist_eq]
  exact hN

end ZNLimit

end LGT
