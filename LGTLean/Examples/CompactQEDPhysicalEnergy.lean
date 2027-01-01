/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDEnergyDensity
import LGTLean.Examples.ZNLimitGauss
import LGTLean.Reduction.LeastSector
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The ground state energy density of the `ℤ_N` theory and of compact QED without static charges

The physical states of a pure gauge theory satisfy Gauss' law `div l = 0`. For the `ℤ_N` theory and
for compact QED on any finite lattice, with any loops as plaquettes, the least energy over all
static charges is that of the sector without charges
(`LGT.ZNLimit.groundEnergy_gauss`, `LGT.CompactQED.groundEnergy_gauss`). For `ℤ_N` this is the
diamagnetic inequality of `LGTLean/Reduction/LeastSector.lean`; for compact QED it follows in the
limit `N → ∞` on a fixed lattice, by the convergence of the ground state energies on the whole space
and on the sector (`LGT.ZNLimit.tendsto_minMaxValue_hamiltonianZN`,
`LGT.ZNLimit.tendsto_minMaxValue_hamiltonianZN_gauss`).

The bounds of `LGTLean/Examples/CompactQEDEnergyDensity.lean`, proved on the space of all link
states, therefore hold for the physical states: the physical ground state energy densities of the
two theories satisfy

`|E₀(ℤ_N) + λ |E| - E₀(U(1))| ≤ |E| ε`, `N ≥ C(g, n) ε^{-1/2} log(1/ε)²`,

**uniformly in the size of the lattice** (`LGT.ZNLimit.abs_groundEnergy_gauss_sub_le`). The state of
the `ℤ_N` theory satisfies Gauss' law modulo `N`, that of compact QED Gauss' law. Resetting single
links, on which the proof of the bounds rests, breaks Gauss' law; the diamagnetic inequality is what
removes the static charges again.

The Hamiltonians are those of arXiv:1503.02312, `eq:abKS` (line 726) and lines 856–866; the source
states the limit `N → ∞` with no error. The theorems are the library's own.

## Main results

* `LGT.Compression.minMaxValue_zero_eq_groundEnergy` — the lowest min–max value of
  `LGTLean/Examples/ZNLimitSpectrum.lean` is the ground state energy of `LGT.FluxTail`.
* `LGT.ZNLimit.groundEnergy_gauss`, `LGT.CompactQED.groundEnergy_gauss` — **the least energy is that
  of the sector without static charges**.
* `LGT.ZNLimit.abs_groundEnergy_gauss_sub_le` — **the physical ground state energy density of the
  `ℤ_N` theory tends to that of compact QED uniformly in the volume**;
  `LGT.ZNLimit.exists_forall_abs_groundEnergy_gauss_sub_le` — one `N` for all lattices.
-/

open scoped ComplexConjugate lp InnerProductSpace

noncomputable section

namespace LGT

open Finset FluxTail Real

/-! ### The lowest min–max value is the ground state energy -/

namespace Compression

variable {X K : Type*} [DecidableEq X] [Fintype K]

/-- A vector of `ℓ²(s)`, `s` a finite set of configurations, as an element of `ℓ²(X)`. -/
def toLp (s : Finset X) (x : EuclideanSpace ℂ s) : ℓ²(X, ℂ) :=
  ⟨fun m ↦ embed s x m, memℓp_two_iff.2 (summable_of_hasFiniteSupport
    ((embed s x).support.finite_toSet.subset fun m hm ↦ by
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      exact fun h ↦ hm (by simp [h])))⟩

omit [DecidableEq X] in
theorem toLp_apply_of_notMem {s : Finset X} (x : EuclideanSpace ℂ s) {m : X} (hm : m ∉ s) :
    toLp s x m = 0 :=
  embed_apply_of_notMem s x hm

omit [DecidableEq X] in
theorem toLp_apply_coe {s : Finset X} (x : EuclideanSpace ℂ s) (c : s) : toLp s x c = x c :=
  embed_apply_coe s x c

omit [DecidableEq X] in
theorem norm_toLp_sq {s : Finset X} (x : EuclideanSpace ℂ s) : ‖toLp s x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← tsum_norm_sq, EuclideanSpace.norm_sq_eq, tsum_eq_sum (s := s) fun m hm ↦ by
    rw [toLp_apply_of_notMem x hm, norm_zero, zero_pow two_ne_zero], ← sum_coe_sort s]
  exact sum_congr rfl fun c _ ↦ by rw [toLp_apply_coe]

theorem re_inner_compress_eq_energy {T : Module.End ℂ (X →₀ ℂ)} {𝓗 : HopData X K}
    (hT : ∀ y m, T y m = 𝓗.act y m) {s : Finset X} (x : EuclideanSpace ℂ s) :
    RCLike.re ⟪x, compress s T x⟫_ℂ = energy 𝓗.diag (hoppingPart 𝓗) (toLp s x) := by
  have h1 : ∀ c : s, compress s T x c = 𝓗.diag c * toLp s x c + hoppingPart 𝓗 (toLp s x) c :=
    fun c ↦ by
      rw [← act_eq]
      change _ = 𝓗.act (embed s x) c
      rw [← hT, apply_embed, Finsupp.finsetSum_apply, compress_apply]
      exact sum_congr rfl fun c' _ ↦ by rw [Finsupp.smul_apply, smul_eq_mul, mul_comm]
  rw [energy, lp.inner_eq_tsum, tsum_eq_sum (s := s) fun m hm ↦ by
      rw [toLp_apply_of_notMem x hm, norm_zero, zero_pow two_ne_zero, mul_zero],
    tsum_eq_sum (s := s) fun m hm ↦ by rw [toLp_apply_of_notMem x hm, inner_zero_left],
    PiLp.inner_apply, map_sum, Complex.re_sum, ← sum_add_distrib, ← sum_coe_sort s]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [h1, inner_add_right, map_add, toLp_apply_coe]
  congr 1
  rw [RCLike.inner_apply', mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul]
  exact Complex.ofReal_re _

/-- **The lowest min–max value on a set of configurations is the ground state energy** on the states
of finite support in this set. -/
theorem minMaxValue_zero_eq_groundEnergy {T : Module.End ℂ (X →₀ ℂ)} {𝓗 : HopData X K}
    (hT : ∀ y m, T y m = 𝓗.act y m) {d₀ : ℝ} (hd0 : ∀ x, d₀ ≤ 𝓗.diag x) {S : Set X}
    (hS : S.Nonempty) : minMaxValue T S 0 = 𝓗.groundEnergy S := by
  have hmem : ∀ {s : Finset X} (x : EuclideanSpace ℂ s), ↑s ⊆ S → toLp s x ∈ trialStates S :=
    fun {s} x hs ↦ by
      have h : Function.support (toLp s x) ⊆ s := fun m hm ↦ by
        by_contra h
        exact hm (toLp_apply_of_notMem x h)
      exact ⟨s.finite_toSet.subset h, h.trans hs⟩
  have hlow : ∀ e ∈ minMaxBounds T S 0, 𝓗.groundEnergy S ≤ e := by
    rintro e ⟨s, V, hs, hV, h⟩
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff V).1 fun h0 ↦ by
      rw [h0, finrank_bot] at hV
      omega
    have h1 := h x hx
    rw [re_inner_compress_eq_energy hT, ← norm_toLp_sq] at h1
    have h2 : 0 < ‖toLp s x‖ ^ 2 := by
      rw [norm_toLp_sq]
      have := norm_pos_iff.2 hx0
      positivity
    exact le_of_mul_le_mul_right ((groundEnergy_mul_le hd0 _ (hmem x hs)).trans h1) h2
  have hup : ∀ y ∈ trialStates S, minMaxValue T S 0 * ‖y‖ ^ 2 ≤
      energy 𝓗.diag (hoppingPart 𝓗) y := fun y hy ↦ by
    by_cases h0 : y = 0
    · simp [h0, energy]
    have hn : 0 < ‖y‖ ^ 2 := by
      have := norm_pos_iff.2 h0
      positivity
    set s := hy.1.toFinset with hs
    set x : EuclideanSpace ℂ s := WithLp.toLp 2 fun c ↦ y c with hx
    have hyx : toLp s x = y := lp.ext <| funext fun m ↦ by
      by_cases hm : m ∈ s
      · exact toLp_apply_coe x ⟨m, hm⟩
      · rw [toLp_apply_of_notMem x hm]
        by_contra h
        exact hm (hy.1.mem_toFinset.2 (Ne.symm h))
    have hx0 : x ≠ 0 := fun h ↦ hn.ne' (by rw [← hyx, norm_toLp_sq, h, norm_zero]; simp)
    have hle : minMaxValue T S 0 ≤ energy 𝓗.diag (hoppingPart 𝓗) y / ‖y‖ ^ 2 := by
      refine csInf_le ⟨_, hlow⟩ ⟨s, Submodule.span ℂ {x},
        fun m hm ↦ hy.2 (hy.1.mem_toFinset.1 hm), by rw [finrank_span_singleton hx0],
        fun z hz ↦ ?_⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
      have h1 : RCLike.re ⟪a • x, compress s T (a • x)⟫_ℂ =
          ‖a‖ ^ 2 * RCLike.re ⟪x, compress s T x⟫_ℂ := by
        rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul',
          ← Complex.ofReal_pow]
        exact Complex.re_ofReal_mul _ _
      rw [h1, re_inner_compress_eq_energy hT, hyx, norm_smul, mul_pow, ← norm_toLp_sq x, hyx]
      exact le_of_eq (by field_simp)
    exact (le_div_iff₀ hn).1 hle
  obtain ⟨m, hm⟩ := hS
  exact le_antisymm (le_groundEnergy ⟨m, hm⟩ hup)
    (le_csInf (minMaxBounds_nonempty T (s := {m}) (by simpa using hm) (by simp)) hlow)

end Compression

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
  {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {n : ℕ}

namespace ZNLimit

variable {N : ℕ} [NeZero N]

omit [Fintype V] [DecidableEq V] [Fintype P] [NeZero N] in
theorem diag_hopDataZN_nonneg (l : E → ZMod N) : 0 ≤ (hopDataZN Λ plaq N g).diag l := by
  refine mul_nonneg ?_ (sum_nonneg fun e _ ↦ sub_nonneg.2 (cos_le_one _))
  unfold coupling
  positivity

omit [Fintype V] in
/-- **The least energy of the `ℤ_N` theory is that of the sector without static charges**, on any
finite lattice and with any loops as plaquettes. -/
theorem groundEnergy_gauss :
    (hopDataZN Λ plaq N g).groundEnergy {l | ∀ v, Λ.divergence l v = 0} =
      (hopDataZN Λ plaq N g).groundEnergy Set.univ := by
  have hcpl : 0 ≤ coupling N g := by
    unfold coupling
    positivity
  refine groundEnergy_subgroup (hopDataZN Λ plaq N g) (w := fun p ↦ reduce E N (plaq p).2.flow)
    (c := fun _ ↦ ((-((g ^ 2)⁻¹ / 2) : ℝ) : ℂ)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (c₀ := coupling N g * Fintype.card E) (α := fun _ : E ↦ coupling N g) (fun _ ↦ hcpl)
    (χ := fun e ↦ (ZMod.stdAddChar (N := N)).compAddMonoidHom
      (Pi.evalAddMonoidHom (fun _ : E ↦ ZMod N) e)) (fun l ↦ ?_)
    { carrier := {l | ∀ v, Λ.divergence l v = 0}
      zero_mem' := fun v ↦ Λ.divergence_zero v
      add_mem' := fun {l k} hl hk v ↦ by rw [Λ.divergence_add, hl v, hk v, add_zero]
      neg_mem' := fun {l} hl v ↦ by rw [Λ.divergence_neg, hl v, neg_zero] } (fun p v ↦ ?_)
  · have h : ∀ z : ZMod N, (ZMod.stdAddChar z).re = cos (2 * π / N * z.val) := fun z ↦ by
      rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, show 2 * (π : ℂ) * Complex.I * z.val / N =
        ((2 * π / N * z.val : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
    change coupling N g * ∑ e, (1 - cos (2 * π / N * (l e).val)) =
      _ - ∑ e, coupling N g * (ZMod.stdAddChar (l e)).re
    simp_rw [h]
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, mul_sub, mul_sum]
  · rw [divergence_reduce, (plaq p).2.divergence_flow_loop, Int.cast_zero]

end ZNLimit

namespace CompactQED

open ZNLimit Compression Filter Topology

/-- **The least energy of compact QED is that of the sector without static charges**, on any finite
lattice and with any loops as plaquettes. -/
theorem groundEnergy_gauss (hg : g ≠ 0) :
    (hopData Λ plaq g).groundEnergy {l | ∀ v, Λ.divergence l v = 0} =
      (hopData Λ plaq g).groundEnergy Set.univ := by
  have hd : ∀ l, 0 ≤ (hopData Λ plaq g).diag l := fun l ↦ by
    change 0 ≤ g ^ 2 / 2 * ∑ e, (l e : ℝ) ^ 2
    positivity
  have h1 := tendsto_minMaxValue_hamiltonianZN_gauss Λ plaq hg 0 0
  have h2 := tendsto_minMaxValue_hamiltonianZN Λ plaq hg 0
  have h0 : ∀ v, Λ.divergence (0 : E → ℤ) v = 0 := fun v ↦ Λ.divergence_zero v
  rw [← minMaxValue_zero_eq_groundEnergy (hamiltonianKS_apply Λ plaq g) hd ⟨0, h0⟩,
    ← minMaxValue_zero_eq_groundEnergy (hamiltonianKS_apply Λ plaq g) hd Set.univ_nonempty]
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : NeZero N := ⟨hN.ne'⟩
  have hT : ∀ (y : (E → ZMod N) →₀ ℂ) l, (hamiltonianZN Λ plaq N (coupling N g) (g ^ 2)⁻¹ +
      ((coupling N g * Fintype.card E : ℝ) : ℂ) • 1) y l = (hopDataZN Λ plaq N g).act y l :=
    fun y l ↦ (hamiltonianZN_apply N g y l)
  simp only [Pi.zero_apply, Int.cast_zero]
  rw [minMaxValue_zero_eq_groundEnergy hT diag_hopDataZN_nonneg
      ⟨0, fun v ↦ Λ.divergence_zero v⟩,
    minMaxValue_zero_eq_groundEnergy hT diag_hopDataZN_nonneg Set.univ_nonempty,
    ZNLimit.groundEnergy_gauss]

/-- **The truncated theory against the physical ground state energy.** The least energy of the
theory with the fluxes `|l_e| ≤ M` lies above the ground state energy of compact QED without static
charges, by at most `ε` for each link, as soon as `M ≥ √(8 e n)/g² + log(1 + 4n/(g² ε))`. -/
theorem groundEnergy_gauss_le_of_register (hg : g ≠ 0) (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1)
    (hn0 : 0 < n) (hn : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) {ε : ℝ}
    (hε : 0 < ε) {M : ℕ}
    (hM : √(8 * Real.exp 1 * n) / g ^ 2 + Real.log (1 + 4 * n / (g ^ 2 * ε)) ≤ M) :
    (hopData Λ plaq g).groundEnergy {l | ∀ e, (l e).natAbs ≤ M} ≤
      (hopData Λ plaq g).groundEnergy {l | ∀ v, Λ.divergence l v = 0} + Fintype.card E * ε := by
  rw [groundEnergy_gauss hg]
  exact groundEnergy_le_of_register hg hflow hn0 hn hε hM

end CompactQED

/-- **The physical ground state energy density of the `ℤ_N` theory tends to that of compact QED
uniformly in the volume.** Let every link lie in at most `n` plaquettes, each passing it at most
once. If `M ≥ √(2 e π² n)/g² + log(1 + 8n/(g² ε))`, `N ≥ 2 (M + 1)` and `N² ≥ (π²/3) g² M⁴ / ε`, the
ground state energies `E₀(ℤ_N) + λ |E|`, `λ = g² N² / (4π²)`, of the states with `div l = 0` modulo
`N`, and `E₀(U(1))` of the states with `div l = 0`, differ by at most `|E| ε`. -/
theorem ZNLimit.abs_groundEnergy_gauss_sub_le {N : ℕ} [NeZero N] (hg : g ≠ 0)
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) (hn0 : 0 < n)
    (hn : ∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) {ε : ℝ} (hε : 0 < ε) {M : ℕ}
    (hM : √(2 * Real.exp 1 * π ^ 2 * n) / g ^ 2 + Real.log (1 + 8 * n / (g ^ 2 * ε)) ≤ M)
    (hN : 2 * (M + 1) ≤ N) (hN2 : π ^ 2 / 3 * g ^ 2 * M ^ 4 ≤ ε * N ^ 2) :
    |(hopDataZN Λ plaq N g).groundEnergy {l | ∀ v, Λ.divergence l v = 0} -
      (CompactQED.hopData Λ plaq g).groundEnergy {l | ∀ v, Λ.divergence l v = 0}| ≤
        Fintype.card E * ε := by
  rw [ZNLimit.groundEnergy_gauss, CompactQED.groundEnergy_gauss hg]
  exact ZNLimit.abs_groundEnergy_sub_le hg hflow hn0 hn hε hM hN hN2

/-- **One `N` for all lattices.** For every coupling `g ≠ 0`, every `n` and every `ε > 0` there is
an `N₀` such that for all `N ≥ N₀` and on every finite lattice whose links lie in at most `n`
plaquettes, each passing them at most once, the physical ground state energies of the `ℤ_N` theory
and of compact QED differ by at most `ε` for each link. -/
theorem ZNLimit.exists_forall_abs_groundEnergy_gauss_sub_le (hg : g ≠ 0) (hn0 : 0 < n) {ε : ℝ}
    (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∀ {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
        (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x),
        (∀ p e, |(plaq p).2.flow e| ≤ 1) →
        (∀ e, (univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) →
        |(hopDataZN Λ plaq N g).groundEnergy {l | ∀ v, Λ.divergence l v = 0} -
          (CompactQED.hopData Λ plaq g).groundEnergy {l | ∀ v, Λ.divergence l v = 0}| ≤
            Fintype.card E * ε := by
  obtain ⟨M, hM⟩ := exists_nat_ge
    (√(2 * Real.exp 1 * π ^ 2 * n) / g ^ 2 + Real.log (1 + 8 * n / (g ^ 2 * ε)))
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (π ^ 2 / 3 * g ^ 2 * M ^ 4 / ε)
  refine ⟨max (2 * (M + 1)) N₁, fun N _ hN {V E P} _ _ _ _ _ Λ plaq hflow hn ↦
    ZNLimit.abs_groundEnergy_gauss_sub_le hg hflow hn0 hn hε hM ((le_max_left _ _).trans hN) ?_⟩
  have h1 : (N₁ : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
  have h2 : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  rw [mul_comm ε, ← div_le_iff₀ hε]
  nlinarith

end LGT
