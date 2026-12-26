/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDInfiniteGap
import LGTLean.Reduction.DecayOfCorrelations

/-!
# Compact QED: exponential decay of correlations at strong coupling

Let every link of the lattice `Λ` lie in at most `n` plaquettes, every plaquette have at most
`q ≥ 1` links, and let `g⁴ > 4 (q + 2) e n`. With the gap `m = g²/2 - 2 e n/g²` and `v = 2 e q n/g²`
let

`μ = m² / (m² + 2 v²) ∈ (0, 1]`.

Let `A` and `B` be bounded operators on the disjoint finite sets `Z` and `Y` of links, and let no
plaquette reached from `Y` in fewer than `r ≥ 1` steps through common links have a link in `Z`. Then

`|ω(A B) - ω(A) ω(B)| ≤ ‖A‖ ‖B‖ (1 + |Z| √r) e^{-μ r}`

in the ground state `ω` of every finite set of plaquettes, uniformly in this set
(`LGT.CompactQED.IsVolumeGroundState.norm_mul_sub_le`), and in every limit of these states in
infinite volume (`LGT.CompactQED.norm_mul_sub_le_of_tendsto`). The fluxes are not truncated, and the
electric energy, which is unbounded, does not enter except through the gap.

On `ℤ^d`, `d ≥ 2`, the assumption on `r` holds if the base points of any two links of `Z` and `Y`
differ by more than `r` in at least one coordinate (`LGT.CompactQED.linkDist`). For
`g⁴ > 48 e (d - 1)` there is a ground state in infinite volume with a gap, without static charges
and with the bound above for all `Z`, `Y` and `r`
(`LGT.CompactQED.exists_decay_hypercubic`).

The decay of the correlations of local observables at strong coupling is known for the Euclidean
theory, K. Osterwalder and E. Seiler, Ann. Phys. 110 (1978) 440, and the way from a gap to the decay
is that of M. B. Hastings and T. Koma, arXiv:math-ph/0507008, and B. Nachtergaele and R. Sims,
arXiv:math-ph/0506030. The statement for the Hamiltonian with no truncation of the fluxes, the rate
and the constants are the library's own. The rate is not optimal: it is at most one, where the
strong-coupling expansion suggests a rate that grows like the logarithm of the coupling. Nothing is
said about weaker coupling.

## Main definitions

* `LGT.CompactQED.decayRate` — the rate `μ`.
* `LGT.CompactQED.linkDist` — the distance of two links of `ℤ^d`.

## Main results

* `LGT.CompactQED.IsVolumeGroundState.norm_mul_sub_le`,
  `LGT.CompactQED.norm_mul_sub_le_of_tendsto` — **exponential decay of correlations** in a finite
  volume and in infinite volume.
* `LGT.CompactQED.exists_decay_hypercubic` — **the lattice `ℤ^d`**.
-/

open Filter Finset ManyBody Topology
open scoped lp

noncomputable section

namespace LGT

namespace CompactQED

open FluxTail ManyBody.LocalNet UniformTrotter

variable {V E P : Type*} {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {n q : ℕ}

/-- **The rate of the decay of correlations**, `μ = m²/(m² + 2 v²)` with the gap
`m = g²/2 - 2 e n/g²` and `v = 2 e q n/g²`, for a lattice with every link in at most `n` plaquettes
and at most `q` links in every plaquette. -/
def decayRate (g : ℝ) (n q : ℕ) : ℝ :=
  strongGap g n ^ 2 / (strongGap g n ^ 2 + 2 * (2 * Real.exp 1 * q * (n * (1 / g ^ 2))) ^ 2)

theorem decayRate_pos (hg : 4 * (q + 2) * Real.exp 1 * n < g ^ 4) : 0 < decayRate g n q := by
  have h := strongGap_pos hg
  rw [decayRate]
  positivity

theorem decayRate_le_one : decayRate g n q ≤ 1 :=
  div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity)

section General

variable [DecidableEq P] [IsLocallyFinite fun p ↦ (plaq p).2.finsuppFlow.support] [Countable E]
  (hn : ∀ e, {p | e ∈ (plaq p).2.finsuppFlow.support}.encard ≤ n)
  (hq : ∀ p, (plaq p).2.length ≤ q) (hq0 : 0 < q) (hg : 4 * (q + 2) * Real.exp 1 * n < g ^ 4)
  {Y Z : Finset E} (hZY : Disjoint Z Y) {r : ℕ} (hr0 : 0 < r)
  (hr : ∀ p ∈ ball (fun p ↦ (plaq p).2.finsuppFlow.support) Y r,
    Disjoint (plaq p).2.finsuppFlow.support Z)

include hn hq hq0 hg hZY hr0 hr

/-- **Exponential decay of correlations in every finite volume at strong coupling.** Let
`g⁴ > 4 (q + 2) e n`, let `A` and `B` be bounded operators on the disjoint finite sets `Z` and `Y`
of links, and let no plaquette reached from `Y` in fewer than `r ≥ 1` steps through common links
have a link in `Z`. In the ground state `ψ` of a finite set `F` of plaquettes
`|⟨A B⟩ - ⟨A⟩ ⟨B⟩| ≤ ‖A‖ ‖B‖ (1 + |Z| √r) e^{-μ r}`, with a rate `μ > 0` that does not depend on
`F`. -/
theorem IsVolumeGroundState.norm_mul_sub_le {F : Finset P} {ψ : ℓ²(E →₀ ℤ, ℂ)}
    (hψ : IsVolumeGroundState plaq g F ψ) {A B : ℓ²(E →₀ ℤ, ℂ) →L[ℂ] ℓ²(E →₀ ℤ, ℂ)}
    (hA : A ∈ (fluxNet (FluxConfig.finsupp E ℤ)).region Z)
    (hB : B ∈ (fluxNet (FluxConfig.finsupp E ℤ)).region Y) :
    ‖vectorFunctional ψ (A * B) - vectorFunctional ψ A * vectorFunctional ψ B‖ ≤
      ‖A‖ * ‖B‖ * (1 + Z.card * √r) * Real.exp (-(r * decayRate g n q)) := by
  obtain ⟨E₀, h⟩ := hψ.exists_isGappedGroundState hn hq hq0 hg
  exact h.norm_vectorFunctional_mul_sub_le (strongGap_pos hg)
    (isUniform_plaquetteInteraction hn hq) hq0 (isOnSite_hopDataFinsupp Λ plaq g) hA hB hZY hr0 hr

/-- **Exponential decay of correlations in infinite volume at strong coupling.** Let
`g⁴ > 4 (q + 2) e n` and let `ω` be a limit of ground states of finite sets of plaquettes. For
bounded operators `A` and `B` on `Z` and `Y`, and `r` as in
`LGT.CompactQED.IsVolumeGroundState.norm_mul_sub_le`,
`|ω(A B) - ω(A) ω(B)| ≤ ‖A‖ ‖B‖ (1 + |Z| √r) e^{-μ r}`. -/
theorem norm_mul_sub_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → Finset P}
    {ψ : ι → ℓ²(E →₀ ℤ, ℂ)} (hψ : ∀ i, IsVolumeGroundState plaq g (F i) (ψ i))
    {ω : observables E →L[ℂ] ℂ}
    (hlim : ∀ A, Tendsto (fun i ↦ vectorState (observables E) (ψ i) A) l (𝓝 (ω A)))
    {A B : observables E}
    (hA : (A : ℓ²(E →₀ ℤ, ℂ) →L[ℂ] ℓ²(E →₀ ℤ, ℂ)) ∈ (fluxNet (FluxConfig.finsupp E ℤ)).region Z)
    (hB : (B : ℓ²(E →₀ ℤ, ℂ) →L[ℂ] ℓ²(E →₀ ℤ, ℂ)) ∈ (fluxNet (FluxConfig.finsupp E ℤ)).region Y) :
    ‖ω (A * B) - ω A * ω B‖ ≤
      ‖A‖ * ‖B‖ * (1 + Z.card * √r) * Real.exp (-(r * decayRate g n q)) := by
  refine le_of_tendsto ((hlim (A * B)).sub ((hlim A).mul (hlim B))).norm
    (Eventually.of_forall fun i ↦ ?_)
  exact (hψ i).norm_mul_sub_le hn hq hq0 hg hZY hr0 hr hA hB

omit [Countable E] hZY hr0 hr in
/-- **Compact QED at strong coupling has a ground state in infinite volume with a gap and
exponentially decaying correlations**: in addition to the properties of
`LGT.CompactQED.exists_hasGap`, the bound of `LGT.CompactQED.norm_mul_sub_le_of_tendsto` holds in
the same state for all finite sets of links and all bounded operators on them. -/
theorem exists_decay [Countable E] [Countable P] (hflow : ∀ p e, |(plaq p).2.finsuppFlow e| ≤ 1)
    (hn0 : 0 < n) :
    ∃ ω : observables E →L[ℂ] ℂ, IsGroundState (fun t A ↦ dynamics g hn hq t A) ω ∧
      HasGap (fun t A ↦ dynamics g hn hq t A) ω (strongGap g n) ∧
      IsLocallyGapped Λ plaq g (strongGap g n) ω ∧ ObeysGaussLaw Λ ω ∧ HasSmallFluxes g n ω ∧
        ∀ (Y Z : Finset E) (r : ℕ), Disjoint Z Y → 0 < r →
          (∀ p ∈ ball (fun p ↦ (plaq p).2.finsuppFlow.support) Y r,
            Disjoint (plaq p).2.finsuppFlow.support Z) →
              ∀ A B : observables E, A.1 ∈ (fluxNet (FluxConfig.finsupp E ℤ)).region Z →
                B.1 ∈ (fluxNet (FluxConfig.finsupp E ℤ)).region Y →
                  ‖ω (A * B) - ω A * ω B‖ ≤
                    ‖A‖ * ‖B‖ * (1 + Z.card * √r) * Real.exp (-(r * decayRate g n q)) := by
  obtain ⟨F, ψ, ω, hF, hψ, hG, hlim, hω⟩ :=
    exists_seq_tendsto_isGroundState (Λ := Λ) (plaq := plaq) hn hq (ne_zero_of_strong hg) hflow hn0
  exact ⟨ω, hω, hasGap_of_tendsto hF hlim hψ hn hq hq0 hg,
    isLocallyGapped_of_tendsto hF hlim hψ hn hq hq0 hg, obeysGaussLaw_of_tendsto hlim hG,
    hasSmallFluxes_of_tendsto hlim hψ (ne_zero_of_strong hg) hflow hn hn0,
    fun Y Z r hZY hr0 hr A B hA hB ↦
      norm_mul_sub_le_of_tendsto hn hq hq0 hg hZY hr0 hr hψ hlim hA hB⟩

end General

/-! ### The lattice `ℤ^d` -/

section Hypercubic

variable {d : ℕ}

/-- **The distance of two links of `ℤ^d`**: the largest difference of a coordinate of their base
points, `max_μ |x_μ - y_μ|`. The value of an element of `ZMod 0 = ℤ` is its absolute value. -/
def linkDist (e e' : (Fin d → ZMod 0) × Fin d) : ℕ :=
  univ.sup fun κ ↦ (e.1 κ - e'.1 κ).val

theorem linkDist_le_iff {e e' : (Fin d → ZMod 0) × Fin d} {r : ℕ} :
    linkDist e e' ≤ r ↔ ∀ κ, (e.1 κ - e'.1 κ).val ≤ r := by
  simp [linkDist]

theorem linkDist_self (e : (Fin d → ZMod 0) × Fin d) : linkDist e e = 0 :=
  Nat.le_zero.1 (linkDist_le_iff.2 fun κ ↦ by simp)

theorem linkDist_triangle (e e' e'' : (Fin d → ZMod 0) × Fin d) :
    linkDist e e'' ≤ linkDist e e' + linkDist e' e'' := linkDist_le_iff.2 fun κ ↦ by
  have h1 := linkDist_le_iff.1 (le_refl (linkDist e e')) κ
  have h2 := linkDist_le_iff.1 (le_refl (linkDist e' e'')) κ
  refine le_trans ?_ (add_le_add h1 h2)
  rw [← sub_add_sub_cancel (e.1 κ) (e'.1 κ) (e''.1 κ)]
  exact Int.natAbs_add_le _ _

/-- Two links of the same plaquette have distance at most one. -/
theorem linkDist_le_one (p : (Fin d → ZMod 0) × {μν : Fin d × Fin d // μν.1 < μν.2})
    {e e' : (Fin d → ZMod 0) × Fin d} (he : e ∈ (hypercubicSquare p).2.finsuppFlow.support)
    (he' : e' ∈ (hypercubicSquare p).2.finsuppFlow.support) : linkDist e e' ≤ 1 := by
  obtain ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩ := p
  -- the base point of a link is the corner or the corner displaced by one
  have h1 : ∀ e ∈ (hypercubicPlaquette x μ ν).finsuppFlow.support,
      ∀ κ, e.1 κ = x κ ∨ e.1 κ = x κ + 1 := by
    intro e he κ
    have h2 : e ∈ (hypercubicPlaquette x μ ν).links := by
      by_contra h
      have h3 := Lattice.Path.flow_eq_zero_of_notMem_links _ h
      rw [← Lattice.Path.coe_finsuppFlow] at h3
      exact Finsupp.mem_support_iff.1 he h3
    simp only [links_hypercubicPlaquette, mem_insert, mem_singleton] at h2
    rcases h2 with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · by_cases h : κ = μ
      · subst h; simp
      · simp [h]
    · by_cases h : κ = ν
      · subst h; simp
      · simp [h]
    · exact Or.inl rfl
  refine linkDist_le_iff.2 fun κ ↦ ?_
  rcases h1 e he κ with h | h <;> rcases h1 e' he' κ with h' | h' <;> rw [h, h']
  · simp
  · rw [sub_add_cancel_left]; decide
  · rw [add_sub_cancel_left]; decide
  · simp

/-- Two sets of links with a positive distance are disjoint. -/
theorem disjoint_of_forall_lt_linkDist {Y Z : Finset ((Fin d → ZMod 0) × Fin d)} {r : ℕ}
    (h : ∀ e ∈ Z, ∀ e' ∈ Y, r < linkDist e e') : Disjoint Z Y := disjoint_left.2 fun e he he' ↦ by
  have h1 := h e he e he'
  rw [linkDist_self] at h1
  exact absurd h1 (Nat.not_lt_zero r)

/-- Two sets of links at a distance larger than `r` are not connected by fewer than `r` steps. -/
theorem disjoint_of_linkDist {Y Z : Finset ((Fin d → ZMod 0) × Fin d)} {r : ℕ}
    (h : ∀ e ∈ Z, ∀ e' ∈ Y, r < linkDist e e') :
    ∀ p ∈ ball (fun p ↦ (hypercubicSquare p).2.finsuppFlow.support) Y r,
      Disjoint (hypercubicSquare p).2.finsuppFlow.support Z := fun p hp ↦ by
  refine disjoint_left.2 fun e he heZ ↦ ?_
  obtain ⟨y, hy, hle⟩ := exists_le_of_mem_ball linkDist_triangle (c := 1)
    (fun p _ hv _ hw ↦ linkDist_le_one p hv hw) hp he
  rw [one_mul] at hle
  exact absurd (h e heZ y hy) (not_lt.2 hle)

theorem strong_hypercubic (hd : 2 ≤ d) (hg : 48 * Real.exp 1 * (d - 1) < g ^ 4) :
    4 * (((4 : ℕ) : ℝ) + 2) * Real.exp 1 * ((2 * (d - 1) : ℕ) : ℝ) < g ^ 4 := by
  refine lt_of_eq_of_lt ?_ hg
  push_cast [Nat.cast_sub (one_le_two.trans hd)]
  ring

/-- **Exponential decay of correlations on `ℤ^d` at strong coupling**: the bound for every limit `ω`
of ground states of finite sets of plaquettes, `d ≥ 2` and `g⁴ > 48 e (d - 1)`, and for bounded
operators `A` and `B` on finite sets `Z` and `Y` of links with a distance larger than `r ≥ 1`. -/
theorem norm_mul_sub_le_hypercubic (hd : 2 ≤ d) (hg : 48 * Real.exp 1 * (d - 1) < g ^ 4)
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → Finset ((Fin d → ZMod 0) × {μν : Fin d × Fin d // μν.1 < μν.2})}
    {ψ : ι → ℓ²((Fin d → ZMod 0) × Fin d →₀ ℤ, ℂ)}
    (hψ : ∀ i, IsVolumeGroundState (Λ := hypercubicTorus 0 d) hypercubicSquare g (F i) (ψ i))
    {ω : observables ((Fin d → ZMod 0) × Fin d) →L[ℂ] ℂ}
    (hlim : ∀ A, Tendsto (fun i ↦ vectorState (observables _) (ψ i) A) l (𝓝 (ω A)))
    {Y Z : Finset ((Fin d → ZMod 0) × Fin d)} {r : ℕ} (hr0 : 0 < r)
    (hr : ∀ e ∈ Z, ∀ e' ∈ Y, r < linkDist e e') {A B : observables ((Fin d → ZMod 0) × Fin d)}
    (hA : A.1 ∈ (fluxNet (FluxConfig.finsupp ((Fin d → ZMod 0) × Fin d) ℤ)).region Z)
    (hB : B.1 ∈ (fluxNet (FluxConfig.finsupp ((Fin d → ZMod 0) × Fin d) ℤ)).region Y) :
    ‖ω (A * B) - ω A * ω B‖ ≤ ‖A‖ * ‖B‖ * (1 + Z.card * √r) *
      Real.exp (-(r * decayRate g (2 * (d - 1)) 4)) := by
  have : Countable (ZMod 0) := inferInstanceAs (Countable ℤ)
  exact norm_mul_sub_le_of_tendsto encard_setOf_mem_hypercubicSquare_le
    (fun p ↦ (length_hypercubicSquare p).le) (by norm_num) (strong_hypercubic hd hg)
      (disjoint_of_forall_lt_linkDist hr) hr0
      (disjoint_of_linkDist hr) hψ hlim hA hB

/-- **Compact QED on `ℤ^d` at strong coupling: a ground state in infinite volume with a gap and
exponentially decaying correlations.** Let `d ≥ 2` and `g⁴ > 48 e (d - 1)`. There is a ground state
`ω` for the dynamics of the local observables in infinite volume, that obeys Gauss' law without
static charges, has the flux tails of `LGT.CompactQED.HasSmallFluxes` and the gap
`m = g²/2 - 4 e (d - 1)/g²`, in terms of the dynamics and of commutators, and satisfies

`|ω(A B) - ω(A) ω(B)| ≤ ‖A‖ ‖B‖ (1 + |Z| √r) e^{-μ r}`

for all bounded operators `A` and `B` on finite sets `Z` and `Y` of links with a distance larger
than `r ≥ 1`, with the rate `μ = m²/(m² + 2 v²) > 0`, `v = 16 e (d - 1)/g²`
(`LGT.CompactQED.decayRate`). The fluxes are not truncated. -/
theorem exists_decay_hypercubic (hd : 2 ≤ d) (hg : 48 * Real.exp 1 * (d - 1) < g ^ 4) :
    ∃ ω : observables ((Fin d → ZMod 0) × Fin d) →L[ℂ] ℂ,
      IsGroundState (fun t A ↦ hypercubicDynamics g d t A) ω ∧
        HasGap (fun t A ↦ hypercubicDynamics g d t A) ω (strongGap g (2 * (d - 1))) ∧
        IsLocallyGapped (hypercubicTorus 0 d) hypercubicSquare g (strongGap g (2 * (d - 1))) ω ∧
          ObeysGaussLaw (hypercubicTorus 0 d) ω ∧ HasSmallFluxes g (2 * (d - 1)) ω ∧
            ∀ (Y Z : Finset ((Fin d → ZMod 0) × Fin d)) (r : ℕ), 0 < r →
              (∀ e ∈ Z, ∀ e' ∈ Y, r < linkDist e e') →
                ∀ A B : observables ((Fin d → ZMod 0) × Fin d),
                  A.1 ∈ (fluxNet (FluxConfig.finsupp ((Fin d → ZMod 0) × Fin d) ℤ)).region Z →
                    B.1 ∈ (fluxNet (FluxConfig.finsupp ((Fin d → ZMod 0) × Fin d) ℤ)).region Y →
                      ‖ω (A * B) - ω A * ω B‖ ≤ ‖A‖ * ‖B‖ * (1 + Z.card * √r) *
                        Real.exp (-(r * decayRate g (2 * (d - 1)) 4)) := by
  have : Countable (ZMod 0) := inferInstanceAs (Countable ℤ)
  exact (exists_decay (Λ := hypercubicTorus 0 d) (plaq := hypercubicSquare)
    encard_setOf_mem_hypercubicSquare_le (fun p ↦ (length_hypercubicSquare p).le) (by norm_num)
      (strong_hypercubic hd hg) abs_finsuppFlow_hypercubicSquare_le (by omega)).imp fun ω h ↦
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun Y Z r hr0 hr ↦
          h.2.2.2.2.2 Y Z r (disjoint_of_forall_lt_linkDist hr) hr0 (disjoint_of_linkDist hr)⟩

end Hypercubic

end CompactQED

end LGT
