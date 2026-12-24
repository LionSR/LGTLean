/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ZNLimitSpectrum
import LGTLean.Gauge.PrescribedDivergence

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

*Small sectors.* When the `U(1)` sector has at most `k` flux states, its `k`-th min–max value is
the infimum `0` over no trial spaces, and so is that of the `ℤ_N` sector for large `N`, which then
has no more states (`LGT.ZNLimit.eventually_encard_le`). If the `U(1)` sector is empty, the charge
of some component of the lattice is nonzero, hence nonzero modulo `N` once `Σ_v |q_v| < N`, and the
`ℤ_N` sector is empty (`LGT.Lattice.exists_divergence_eq_of_zmod`). If it is finite and nonempty,
every closed path has zero flow (`LGT.ZNLimit.infinite_divergence_eq_of_mem`), so a
divergence-free `ℤ_N` flux is zero (`LGT.Lattice.IsDivergenceFree.eq_zero_of_flow_eq_zero`) and
the `ℤ_N` sector has at most one state.

*The theorem.* For every `k`, the `k`-th eigenvalue of `H_N + λ |E|` on the `ℤ_N` sector of
charges `q mod N` tends to the `k`-th min–max value of `H_KS` on the `U(1)` sector of charges `q`
(`LGT.ZNLimit.tendsto_minMaxValue_hamiltonianZN_gauss`,
`LGT.ZNLimit.eventually_abs_eigenvalues_gauss_sub_minMaxValue_lt`).

**Scope restriction (low spectrum as min–max values, finite lattice):** as in
`LGTLean.Examples.ZNLimitSpectrum`, "tends to" is formalized as the convergence of eigenvalues to
min–max values over finitely supported wave functions, on a finite lattice, with the scaling
`λ = g² / δ²` and plaquette coupling `1 / g²`. See `docs/paper-gaps/zcr16_zn_large_n_limit.tex`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 856–868 (`H_N`
"tends to" `eq:abKS` as `N → ∞`), line 726 (`eq:abKS`), lines 746–758 (the Gauss law of compact
QED with static charges) and lines 871–884 (the `ℤ_N` Gauss law with static modular charges).

## Main results

* `LGT.ZNLimit.eventually_divergence_eq_of_reduce` — for large `N`, the two Gauss laws agree on
  a flux window.
* `LGT.ZNLimit.infinite_divergence_eq_of_mem` — a nonempty `U(1)` sector of a lattice with a
  closed path of nonzero flow is infinite.
* `LGT.ZNLimit.eventually_encard_le` — for large `N`, a `ℤ_N` sector has no more states than a
  finite `U(1)` sector.
* `LGT.ZNLimit.tendsto_minMaxValue_hamiltonianZN_gauss`,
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

omit [DecidableEq E] [Fintype V] in
/-- **For large `N`, a `ℤ_N` Gauss law sector has no more states than a finite `U(1)` one**: if
the `U(1)` sector `div l = q` is finite, then for all large `N` the `ℤ_N` sector
`div l ≡ q (mod N)` has at most as many flux states. If the `U(1)` sector is empty, so is the
`ℤ_N` one once `Σ_v |q_v| < N` (`LGT.Lattice.exists_divergence_eq_of_zmod`); if it contains a
flux, every closed path has zero flow (`LGT.ZNLimit.infinite_divergence_eq_of_mem`), and the
`ℤ_N` sector has at most one state (`LGT.Lattice.IsDivergenceFree.eq_zero_of_flow_eq_zero`).
Source: arXiv:1503.02312, lines 746–758 and 871–884. -/
theorem eventually_encard_le [Finite V] (q : V → ℤ)
    (hS : {l : E → ℤ | ∀ v, Λ.divergence l v = q v}.Finite) :
    ∀ᶠ N in atTop, {l : E → ZMod N | ∀ v, Λ.divergence l v = (q v : ZMod N)}.encard ≤
      {l : E → ℤ | ∀ v, Λ.divergence l v = q v}.encard := by
  classical
  have := Fintype.ofFinite V
  rcases Set.eq_empty_or_nonempty {l : E → ℤ | ∀ v, Λ.divergence l v = q v} with h0 | ⟨l₀, hl₀⟩
  · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℤ)).eventually_gt_atTop (∑ v, |q v|)]
      with N hN
    rw [h0, Set.encard_empty, nonpos_iff_eq_zero, Set.encard_eq_zero]
    refine Set.eq_empty_of_forall_notMem fun u hu ↦ ?_
    obtain ⟨l, hl⟩ := Λ.exists_divergence_eq_of_zmod hN (Set.mem_ofPred.mp hu)
    exact (Set.eq_empty_iff_forall_notMem.mp h0) l (Set.mem_ofPred.mpr hl)
  · have hflow : ∀ (x : V) (c : Λ.Path x x), c.flow = 0 := fun x c ↦ by
      by_contra hc
      exact infinite_divergence_eq_of_mem Λ (Set.mem_ofPred.mp hl₀) c hc hS
    refine Eventually.of_forall fun N ↦ ?_
    refine (Set.encard_le_one_iff.mpr fun u u' hu hu' ↦ ?_).trans
      (Set.one_le_encard_iff_nonempty.mpr ⟨l₀, hl₀⟩)
    have h : Λ.IsDivergenceFree (u - u') := fun v ↦ by
      rw [Lattice.divergence_sub, Set.mem_ofPred.mp hu v, Set.mem_ofPred.mp hu' v, sub_self]
    exact sub_eq_zero.mp (h.eq_zero_of_flow_eq_zero hflow)

/-- **The large-`N` limit of the low spectrum on a Gauss law sector**: on a finite lattice with
plaquette loops `plaq p` and static charges `q`, with `λ = g² / δ²`, `δ = 2π / N`, and plaquette
coupling `1 / g²`, for every `k` the `k`-th min–max value of `H_N + λ |E|` on the `ℤ_N` sector
`{l | div l ≡ q (mod N)}`, its `k`-th smallest eigenvalue there when the sector has more than `k`
states (`LGT.Compression.minMaxValue_eq_eigenvalues`), tends as `N → ∞` to the `k`-th min–max
value of `H_KS` over the finitely supported wave functions of the `U(1)` sector `{l | div l = q}`.
When the `U(1)` sector has at most `k` states, both values are eventually the infimum `0` over no
trial spaces (`LGT.ZNLimit.eventually_encard_le`). Source: arXiv:1503.02312, lines 856–868,
line 726, lines 746–758 and 871–884. -/
theorem tendsto_minMaxValue_hamiltonianZN_gauss {g : ℝ} (hg : g ≠ 0) (q : V → ℤ) (k : ℕ) :
    Tendsto (fun N : ℕ ↦ minMaxValue (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
        ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1)
          {l : E → ZMod N | ∀ v, Λ.divergence l v = (q v : ZMod N)} k) atTop
      (𝓝 (minMaxValue (hamiltonianKS Λ plaq g) {l : E → ℤ | ∀ v, Λ.divergence l v = q v} k)) := by
  refine tendsto_minMaxValue_hamiltonianZN_of_compatible Λ plaq hg k
    (S' := fun N ↦ {l : E → ZMod N | ∀ v, Λ.divergence l v = (q v : ZMod N)})
    (fun N l hl ↦ Set.mem_ofPred.mpr fun v ↦ by rw [divergence_reduce, Set.mem_ofPred.mp hl v])
    (eventually_divergence_eq_of_reduce Λ q) fun hS ↦ ?_
  have hk : {l : E → ℤ | ∀ v, Λ.divergence l v = q v}.encard ≤ k := not_lt.mp fun hk ↦ by
    obtain ⟨t, hts, htc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hk)
    obtain ⟨s, rfl⟩ := (Set.finite_of_encard_eq_coe (k := k + 1)
      (by rw [htc, Nat.cast_succ])).exists_finset_coe
    rw [Set.encard_coe_eq_coe_finsetCard] at htc
    have hcard : s.card = k + 1 := by exact_mod_cast htc
    have hne := minMaxBounds_nonempty (hamiltonianKS Λ plaq g) hts hcard.ge
    rw [hS] at hne
    exact Set.not_nonempty_empty hne
  filter_upwards [eventually_encard_le Λ q (Set.finite_of_encard_le_coe hk)] with N hN
  refine Set.eq_empty_of_forall_notMem fun e he ↦ ?_
  obtain ⟨s, hsS, hs⟩ := exists_card_of_mem_minMaxBounds he
  have h := (Set.encard_le_encard hsS).trans (hN.trans hk)
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at h
  omega

/-- **The large-`N` limit on a Gauss law sector, eigenvalue by eigenvalue**: for every `k` and
every `ε > 0`, for all large `N` the `k`-th smallest eigenvalue of the compression of
`H_N + λ |E|` to the `ℤ_N` sector `div l ≡ q (mod N)` (the index `n - 1 - k` in the decreasing
order), when the sector has more than `k` states, lies within `ε` of the `k`-th min–max value of
`H_KS` on the `U(1)` sector. Source: arXiv:1503.02312, lines 856–868 and 871–884. -/
theorem eventually_abs_eigenvalues_gauss_sub_minMaxValue_lt {g : ℝ} (hg : g ≠ 0) (q : V → ℤ)
    {k : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ [NeZero N] (n : ℕ)
      (hn : Module.finrank ℂ (EuclideanSpace ℂ (Finset.univ.filter fun l : E → ZMod N ↦
        ∀ v, Λ.divergence l v = (q v : ZMod N))) = n) (hkn : k < n),
      |(isSymmetric_compressAlong (s := Finset.univ.filter fun l : E → ZMod N ↦
          ∀ v, Λ.divergence l v = (q v : ZMod N)) id
          (isHermitianKernel_hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹
            (coupling N g * Fintype.card E))).eigenvalues hn ⟨n - 1 - k, by omega⟩ -
        minMaxValue (hamiltonianKS Λ plaq g) {l : E → ℤ | ∀ v, Λ.divergence l v = q v} k| <
        ε := by
  filter_upwards [(tendsto_minMaxValue_hamiltonianZN_gauss Λ plaq hg q k).eventually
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
