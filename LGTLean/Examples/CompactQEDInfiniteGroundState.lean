/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDVolumeGroundState
import LGTLean.Gauge.Lattices.HypercubicFlow
import LGTLean.Reduction.LocalStability
import Mathlib.Data.Finsupp.Encodable

/-!
# Compact QED: ground states in infinite volume

Let `Λ` be an infinite lattice with countably many links and plaquettes, every link in at most `n`
plaquettes, every plaquette with at most `q` links, passing each at most once, and let `g ≠ 0`. The
fluxes `l_e ∈ ℤ` are not truncated. Let `ψ_i` be normalized ground states of the Hamiltonians

`H_{F_i} = (g²/2) Σ_e l_e² - (1/(2g²)) Σ_{p ∈ F_i} (U_p + U_p†)`

of finite sets `F_i` of plaquettes that exhaust the lattice, for example those without static
charges, which exist (`LGT.CompactQED.exists_isVolumeGroundState`).

* There is a subsequence along which `⟨ψ_i, A ψ_i⟩` converges to a number `ω(A)` for every `A` in
  the C*-algebra of the local observables, and `ω` is a ground state for the dynamics `τ_t` in
  infinite volume: an invariant state with nonnegative energies
  (`LGT.CompactQED.exists_tendsto_isGroundState`).
* Every such limit is locally normal, with a rate that depends only on `n` and `g`
  (`LGT.CompactQED.hasSmallFluxes_of_tendsto`). Let `P` be the projection on `|l_e| ≤ M` for the
  links `e` of a finite set `Y`, `√n ≤ g² (M + 1)`, and
  `δ = 2 |Y| (e √n / (g² (M + 1)))^{4 (M + 1)}`. Then `ω(1 - P) ≤ δ` and
  `|ω(A) - ω(P A P)| ≤ 2 ‖A‖ √δ`: on `Y` the state is, up to `2 √δ`, given by a positive matrix on
  `(2M + 1)^{|Y|}` configurations. The mean of `min(l_e², K)` is at most `√n / (2 g²)` for all `K`.
* If the `ψ_i` obey Gauss' law without static charges, then `ω(G A) = ω(A) = ω(A G)` for the gauge
  transformations `G` at finitely many vertices, in particular `ω(G) = 1`, and `ω` is invariant
  under all gauge transformations (`LGT.CompactQED.obeysGaussLaw_of_tendsto`).
* No local operator lowers the energy (`LGT.CompactQED.isLocallyStable_of_tendsto`). Let `A` be
  localized in `Y` and act, up to a multiple of the identity, between fluxes `|l_e| ≤ M`. Its
  commutator with the formal Hamiltonian of the infinite lattice is that with the bounded local
  observable `h = P (g²/2) Σ_{e ∈ Y} l_e² P - (1/(2g²)) Σ_p (U_p + U_p†)`, the sum over the
  plaquettes with a link in `Y`, and `ω(A* [h, A]) ≥ 0`. For a unitary operator `U` of this kind
  `ω(h) ≤ ω(U* h U)` (`LGT.CompactQED.IsLocallyStable.apply_le_conj`).

In particular there is a ground state in infinite volume with all these properties
(`LGT.CompactQED.exists_isGroundState`), for example on `ℤ^d`, `d ≥ 2`, with `n = 2 (d - 1)`
(`LGT.CompactQED.exists_isGroundState_hypercubic`). Neither uniqueness of the ground states of the
finite volumes nor a gap is assumed or proved, and the limits along different subsequences may
differ.

For quantum chromodynamics on `ℤ³` Grundling and Rudolph, arXiv:1512.06319, prove the existence of a
gauge-invariant regular ground state (Theorem 4.1), as a weak*-limit point of ground states of cubes
(Theorem 3.9); regular means that no local algebra has a common null vector in the representation of
the state (Definition 3.5). The convergence of a subsequence on every local observable, the rate and
the bounds of the fluxes, and the proof are the library's own. Source of the Hamiltonian:
arXiv:1503.02312, `eq:abKS` (line 726).

## Main definitions

* `LGT.CompactQED.boxProj` — the projection on `|l_e| ≤ M` for the links of a finite set.
* `LGT.CompactQED.truncatedSquare` — the function `min(l_e², K)`.
* `LGT.CompactQED.gaugeTransform` — the gauge transformations at finitely many vertices.
* `LGT.CompactQED.ObeysGaussLaw` — Gauss' law without static charges for a state.
* `LGT.CompactQED.HasSmallFluxes` — the tails of the fluxes in a state.
* `LGT.CompactQED.localHamiltonian` — the Hamiltonian of finitely many links and plaquettes.
* `LGT.CompactQED.IsLocallyStable` — no local operator lowers the energy.

## Main results

* `LGT.CompactQED.exists_tendsto_isGroundState` — **a subsequence converges to a ground state**.
* `LGT.CompactQED.hasSmallFluxes_of_tendsto` — **the fluxes of the limit**.
* `LGT.CompactQED.obeysGaussLaw_of_tendsto` — **Gauss' law for the limit**.
* `LGT.CompactQED.isLocallyStable_of_tendsto` — **local stability of the limit**.
* `LGT.CompactQED.exists_isGroundState` — **existence of a ground state in infinite volume**.
* `LGT.CompactQED.exists_isGroundState_hypercubic` — the lattice `ℤ^d`.
-/

open scoped ComplexConjugate ComplexOrder lp

noncomputable section

namespace LGT

namespace CompactQED

open Filter Finset FluxTail ManyBody ManyBody.LocalNet Topology UniformTrotter

variable {V E P : Type*} {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {n q : ℕ}

/-! ### Observables -/

/-- **The projection on the fluxes `|l_e| ≤ M`** for the links `e` of the finite set `Y`. -/
def boxProj (Y : Finset E) (M : ℕ) : observables E :=
  fluxProj (FluxConfig.finsupp E ℤ) Y fun _ ↦ Icc (-(M : ℤ)) M

/-- The function `min(l_e², K)` of the flux of a link, a bounded observable. -/
def truncatedSquare (e : E) (K : ℕ) : observables E :=
  ⟨mulOp (fun l : E →₀ ℤ ↦ min ((l e : ℝ) ^ 2) K) K fun _ ↦ by
      rw [abs_of_nonneg (by positivity)]
      exact min_le_right _ _,
    mem_starQuasiLocal_of_mem_region (Y := {e}) _ (mulOp_mem_linkRegion _ fun x y h ↦ by
      have h1 : x e = y e := h e (mem_singleton_self e)
      rw [h1])⟩

/-- A gauge transformation is localized in a finite set of links that contains all links between
vertices with different angles. -/
theorem phase_gaugePhase_mem {α : V → ℝ} {Y : Finset E} (hY : ∀ e ∉ Y, α (Λ.src e) = α (Λ.dst e))
    (s : ℝ) : phase (gaugePhase Λ α) s ∈ (fluxNet (FluxConfig.finsupp E ℤ)).region Y := by
  classical
  refine phase_mem (fun θ hθ ↦ mulOp_mem_linkRegion _ fun x y h ↦ congrArg θ ?_) s
  have h1 : ∀ x : E →₀ ℤ, gaugePhase Λ α x =
      ∑ e ∈ Y, (x e : ℝ) * (α (Λ.src e) - α (Λ.dst e)) := fun x ↦ by
    rw [gaugePhase, Finsupp.sum_of_support_subset x (subset_union_right (s₁ := Y)) _ (by simp)]
    refine (sum_subset subset_union_left fun e _ he ↦ ?_).symm
    rw [hY e he, sub_self, mul_zero]
  rw [h1, h1]
  exact sum_congr rfl fun e he ↦ by rw [show x e = y e from h e he]

variable (Λ) in
/-- **The gauge transformation** `e^{-i s Σ_x α(x) (div l)(x)}` as an observable, for angles `α`
that differ at the ends of finitely many links only, for example nonzero at finitely many vertices
of a lattice with finitely many links at every vertex. -/
def gaugeTransform (α : V → ℝ) (hα : {e | α (Λ.src e) ≠ α (Λ.dst e)}.Finite) (s : ℝ) :
    observables E :=
  ⟨phase (gaugePhase Λ α) s, mem_starQuasiLocal_of_mem_region _
    (phase_gaugePhase_mem (Y := hα.toFinset) (fun e he ↦ by simpa using he) s)⟩

/-- **The gauge transformations fix the states without static charges.** -/
theorem IsNeutral.phase_apply {ψ : ℓ²(E →₀ ℤ, ℂ)} (h : IsNeutral Λ ψ) (α : V → ℝ) (s : ℝ) :
    phase (gaugePhase Λ α) s ψ = ψ := lp.ext <| funext fun l ↦ by
  rw [UniformTrotter.phase_apply]
  by_cases hl : ψ l = 0
  · rw [hl, mul_zero]
  · rw [h α l hl, mul_zero, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]

/-- Mean values `⟨ψ, G φ⟩` with a gauge transformation `G` in a state without static charges. -/
theorem IsNeutral.inner_phase {ψ : ℓ²(E →₀ ℤ, ℂ)} (h : IsNeutral Λ ψ) (α : V → ℝ) (s : ℝ)
    (φ : ℓ²(E →₀ ℤ, ℂ)) : inner ℂ ψ (phase (gaugePhase Λ α) s φ) = inner ℂ ψ φ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun l ↦ ?_
  rw [UniformTrotter.phase_apply]
  by_cases hl : ψ l = 0
  · rw [hl, inner_zero_left, inner_zero_left]
  · rw [h α l hl, mul_zero, neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]

/-! ### Gauss' law and flux tails of a state in infinite volume -/

variable (Λ) in
/-- **Gauss' law without static charges** for a state `ω` of the local observables:
`ω(G A) = ω(A) = ω(A G)` for the gauge transformations `G` at finitely many vertices, and
`ω(γ(A)) = ω(A)` for all gauge transformations `γ`, also at infinitely many vertices. -/
structure ObeysGaussLaw (ω : observables E →L[ℂ] ℂ) : Prop where
  gaugeTransform_mul : ∀ (α : V → ℝ) (hα : {e | α (Λ.src e) ≠ α (Λ.dst e)}.Finite) (s : ℝ) A,
    ω (gaugeTransform Λ α hα s * A) = ω A
  mul_gaugeTransform : ∀ (α : V → ℝ) (hα : {e | α (Λ.src e) ≠ α (Λ.dst e)}.Finite) (s : ℝ) A,
    ω (A * gaugeTransform Λ α hα s) = ω A
  gauge_invariant : ∀ (α : V → ℝ) (s : ℝ) (A : observables E),
    ω ⟨phaseConj (gaugePhase Λ α) s A,
      (isOnSite_gaugePhase Λ α).phaseConj_mem_quasiLocal _ s A.2⟩ = ω A

/-- The number `2 |Y| (e √n / (g² (M + 1)))^{4 (M + 1)}`, the bound of the probability of a flux
`|l_e| > M` on one of `k = |Y|` links. -/
def fluxTail (g : ℝ) (n k M : ℕ) : ℝ :=
  k * (2 * (Real.exp 1 * √n / (g ^ 2 * (M + 1))) ^ (4 * (M + 1)))

/-- **A state `ω` of the local observables with small fluxes**, as in the ground states of compact
QED on a lattice with at most `n` plaquettes at every link. For the projection `P` on `|l_e| ≤ M`,
`e ∈ Y`, `√n ≤ g² (M + 1)`, and `δ = 2 |Y| (e √n / (g² (M + 1)))^{4 (M + 1)}`, `ω(1 - P) ≤ δ` and
`|ω(A) - ω(P A P)| ≤ 2 ‖A‖ √δ`; for `A` localized in `Y` the operators `P A P` are matrices on the
`(2M + 1)^{|Y|}` configurations with `|l_e| ≤ M`, so that `ω` is locally normal. The mean of
`min(l_e², K)` is at most `√n / (2 g²)`. -/
structure HasSmallFluxes (g : ℝ) (n : ℕ) (ω : observables E →L[ℂ] ℂ) : Prop where
  norm_one_sub_boxProj_le : ∀ (Y : Finset E) (M : ℕ), √n ≤ g ^ 2 * (M + 1) →
    ‖ω (1 - boxProj Y M)‖ ≤ fluxTail g n Y.card M
  norm_sub_boxProj_le : ∀ (Y : Finset E) (M : ℕ), √n ≤ g ^ 2 * (M + 1) → ∀ A,
    ‖ω A - ω (boxProj Y M * A * boxProj Y M)‖ ≤ 2 * ‖A‖ * √(fluxTail g n Y.card M)
  norm_truncatedSquare_le : ∀ (e : E) (K : ℕ), ‖ω (truncatedSquare e K)‖ ≤ √n / (2 * g ^ 2)

/-! ### The energy of local operators -/

/-- The electric energy `(g²/2) Σ_{e ∈ Y} l_e²` of the links in `Y` if `|l_e| ≤ M` on all of them,
and zero otherwise. -/
def boxEnergy (g : ℝ) (Y : Finset E) (M : ℕ) : (E →₀ ℤ) → ℝ :=
  (fluxBox (FluxConfig.finsupp E ℤ) Y fun _ ↦ Icc (-(M : ℤ)) M).indicator
    fun l ↦ g ^ 2 / 2 * ∑ e ∈ Y, (l e : ℝ) ^ 2

theorem abs_boxEnergy_le (g : ℝ) (Y : Finset E) (M : ℕ) (l : E →₀ ℤ) :
    |boxEnergy g Y M l| ≤ g ^ 2 / 2 * ∑ _e ∈ Y, (M : ℝ) ^ 2 := by
  rw [boxEnergy]
  by_cases hl : l ∈ fluxBox (FluxConfig.finsupp E ℤ) Y fun _ ↦ Icc (-(M : ℤ)) M
  · rw [Set.indicator_of_mem hl, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun e he ↦ ?_) (by positivity)
    have h1 : |l e| ≤ M := abs_le.2 (mem_Icc.1 (hl e he))
    exact sq_le_sq' (by exact_mod_cast (abs_le.1 h1).1) (by exact_mod_cast (abs_le.1 h1).2)
  · rw [Set.indicator_of_notMem hl, abs_zero]
    positivity

/-- The electric energy of the links in `Y` depends on the fluxes on `Y` only. -/
theorem boxEnergy_congr (g : ℝ) {Y : Finset E} (M : ℕ) {x y : E →₀ ℤ} (h : ∀ e ∈ Y, x e = y e) :
    boxEnergy g Y M x = boxEnergy g Y M y := by
  classical
  have h2 : x ∈ fluxBox (FluxConfig.finsupp E ℤ) Y (fun _ ↦ Icc (-(M : ℤ)) M) ↔
      y ∈ fluxBox (FluxConfig.finsupp E ℤ) Y fun _ ↦ Icc (-(M : ℤ)) M :=
    forall₂_congr fun e he ↦ by rw [show (FluxConfig.finsupp E ℤ).flux x e = _ from h e he]; rfl
  rw [boxEnergy, Set.indicator_apply, Set.indicator_apply, if_congr h2 rfl rfl,
    sum_congr rfl fun e he ↦ by rw [h e he]]

variable (Λ plaq g) in
/-- **The local Hamiltonian** `P (g²/2) Σ_{e ∈ Y} l_e² P - (1/(2g²)) Σ_{p ∈ T} (U_p + U_p†)` of a
finite set `Y` of links and a finite set `T` of plaquettes, with the projection `P` on `|l_e| ≤ M`,
`e ∈ Y`, in the electric energy: a bounded local observable. -/
def localHamiltonian (Y : Finset E) (M : ℕ) (T : Finset P) : observables E :=
  ⟨mulOp (boxEnergy g Y M) _ (abs_boxEnergy_le g Y M),
    mem_starQuasiLocal_of_mem_region (Y := Y) _
      (mulOp_mem_linkRegion _ fun _ _ h ↦ boxEnergy_congr g M h)⟩ +
    termsOn (plaquetteInteraction Λ plaq g) (isCommutantNet (FluxConfig.finsupp E ℤ)) T

variable (Λ plaq g) in
/-- **No local operator lowers the energy** of the state `ω`: `ω(A* [H, A]) ≥ 0` for every `A` that
is localized in a finite set `Y` of links and is, up to a multiple of the identity, an operator
between fluxes `|l_e| ≤ M` on them, `A - z = P (A - z) P`. The commutator with the formal
Hamiltonian `H` of the infinite lattice is that with `LGT.CompactQED.localHamiltonian`, for any
finite set `T` that contains all plaquettes with a link in `Y`. In a finite volume `ω(A* [H, A])` is
the energy of `A ψ` above the ground state `ψ`. -/
def IsLocallyStable (ω : observables E →L[ℂ] ℂ) : Prop :=
  ∀ (Y : Finset E) (M : ℕ) (T : Finset P), (∀ p ∉ T, Disjoint (plaq p).2.finsuppFlow.support Y) →
    ∀ (A : observables E) (z : ℂ),
      (A : ℓ²(E →₀ ℤ, ℂ) →L[ℂ] ℓ²(E →₀ ℤ, ℂ)) ∈ (fluxNet (FluxConfig.finsupp E ℤ)).region Y →
      boxProj Y M * (A - z • 1) * boxProj Y M = A - z • 1 →
      0 ≤ ω (star A * (localHamiltonian Λ plaq g Y M T * A - A * localHamiltonian Λ plaq g Y M T))

/-- **No local unitary operator lowers the energy.** Let the isometry `U`, for example a unitary
operator, be localized in a finite set `Y` of links and differ from the identity only between fluxes
`|l_e| ≤ M`, and let `h` be the local Hamiltonian of the links of `Y` and of finitely many
plaquettes, among them all that meet `Y`. Then `ω(h) ≤ ω(U* h U)`. -/
theorem IsLocallyStable.apply_le_conj {ω : observables E →L[ℂ] ℂ}
    (h : IsLocallyStable Λ plaq g ω) {Y : Finset E} {M : ℕ} {T : Finset P}
    (hT : ∀ p ∉ T, Disjoint (plaq p).2.finsuppFlow.support Y) {U : observables E}
    (hU : star U * U = 1)
    (hY : (U : ℓ²(E →₀ ℤ, ℂ) →L[ℂ] ℓ²(E →₀ ℤ, ℂ)) ∈ (fluxNet (FluxConfig.finsupp E ℤ)).region Y)
    (hM : boxProj Y M * (U - 1) * boxProj Y M = U - 1) :
    ω (localHamiltonian Λ plaq g Y M T) ≤ ω (star U * localHamiltonian Λ plaq g Y M T * U) := by
  have h1 := h Y M T hT U 1 hY (by rw [one_smul]; exact hM)
  rwa [mul_sub, ← mul_assoc, ← mul_assoc, hU, one_mul, map_sub, sub_nonneg] at h1

/-! ### Limits of ground states of finite volumes -/

/-- The weight of the fluxes `|l_e| > M` on a finite set `Y` of links, in a ground state of a finite
volume. -/
theorem IsVolumeGroundState.norm_cut_compl_box_sq_le {F : Finset P} {ψ : ℓ²(E →₀ ℤ, ℂ)}
    (hψ : IsVolumeGroundState plaq g F ψ) (hg : g ≠ 0)
    (hflow : ∀ p e, |(plaq p).2.finsuppFlow e| ≤ 1)
    (hn : ∀ e, {p | e ∈ (plaq p).2.finsuppFlow.support}.encard ≤ n) (hn0 : 0 < n) (Y : Finset E)
    {M : ℕ} (hM : √n ≤ g ^ 2 * (M + 1)) :
    ‖cut (fluxBox (FluxConfig.finsupp E ℤ) Y fun _ ↦ Icc (-(M : ℤ)) M)ᶜ ψ‖ ^ 2 ≤
      fluxTail g n Y.card M := by
  refine (norm_cut_compl_fluxBox_sq_le Y _ ψ).trans ?_
  rw [fluxTail, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun e _ ↦ ?_
  have h1 := hψ.norm_cut_flux_sq_le hg hflow hn hn0 e (m := M + 1) (by exact_mod_cast hM)
  have h2 : {l : E →₀ ℤ | (FluxConfig.finsupp E ℤ).flux l e ∉ Icc (-(M : ℤ)) M} =
      {l : E →₀ ℤ | ((M + 1 : ℕ) : ℤ) ≤ |l e|} := Set.ext fun l ↦ by
    change l e ∉ Icc (-(M : ℤ)) M ↔ ((M + 1 : ℕ) : ℤ) ≤ |l e|
    rw [mem_Icc, ← abs_le]
    omega
  rw [h2]
  exact_mod_cast h1

variable {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → Finset P} {ψ : ι → ℓ²(E →₀ ℤ, ℂ)}
  {ω : observables E →L[ℂ] ℂ}

/-- **The fluxes stay small in the limit**: a limit of ground states of finite volumes has the flux
tails of the finite volumes. In particular it is locally normal. -/
theorem hasSmallFluxes_of_tendsto
    (hlim : ∀ A, Tendsto (fun i ↦ vectorState (observables E) (ψ i) A) l (𝓝 (ω A)))
    (hψ : ∀ i, IsVolumeGroundState plaq g (F i) (ψ i)) (hg : g ≠ 0)
    (hflow : ∀ p e, |(plaq p).2.finsuppFlow e| ≤ 1)
    (hn : ∀ e, {p | e ∈ (plaq p).2.finsuppFlow.support}.encard ≤ n) (hn0 : 0 < n) :
    HasSmallFluxes g n ω where
  norm_one_sub_boxProj_le Y M hM := norm_limit_one_sub_fluxProj_le hlim
    (Eventually.of_forall fun i ↦ (hψ i).norm_cut_compl_box_sq_le hg hflow hn hn0 Y hM)
  norm_sub_boxProj_le Y M hM A := norm_limit_sub_compress_le hlim (fun i ↦ (hψ i).norm_eq_one)
    (Eventually.of_forall fun i ↦ (hψ i).norm_cut_compl_box_sq_le hg hflow hn hn0 Y hM) A
  norm_truncatedSquare_le e K := by
    refine norm_limit_mulOp_le hlim (Y := {e}) _ (fun l ↦ by positivity) (fun x y h ↦ by
      have h1 : x e = y e := h e (mem_singleton_self e)
      rw [h1]) (Eventually.of_forall fun i ↦ ?_)
    refine le_trans (Summable.tsum_le_tsum (fun l ↦ ?_) ?_ ((hψ i).summable_sq_flux hg e))
      ((hψ i).tsum_sq_flux_le hg hflow hn e)
    · exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    · refine Summable.of_nonneg_of_le (fun l ↦ by positivity) (fun l ↦ ?_)
        ((hψ i).summable_sq_flux hg e)
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)

/-- **Gauss' law holds in the limit**, if the states of the finite volumes have no static
charges. -/
theorem obeysGaussLaw_of_tendsto
    (hlim : ∀ A, Tendsto (fun i ↦ vectorState (observables E) (ψ i) A) l (𝓝 (ω A)))
    (hG : ∀ i, IsNeutral Λ (ψ i)) : ObeysGaussLaw Λ ω where
  gaugeTransform_mul α _ s A := tendsto_nhds_unique (hlim _)
    ((hlim A).congr fun i ↦ ((hG i).inner_phase α s _).symm)
  mul_gaugeTransform α _ s A :=
    limit_mul_of_fixed hlim (Eventually.of_forall fun i ↦ (hG i).phase_apply α s) A
  gauge_invariant α s A := by
    refine tendsto_nhds_unique (hlim _) ((hlim A).congr fun i ↦ ?_)
    change inner ℂ (ψ i) ((A : ℓ²(E →₀ ℤ, ℂ) →L[ℂ] ℓ²(E →₀ ℤ, ℂ)) (ψ i)) = inner ℂ (ψ i)
      (phase (gaugePhase Λ α) (-s) ((A : ℓ²(E →₀ ℤ, ℂ) →L[ℂ] ℓ²(E →₀ ℤ, ℂ))
        (phase (gaugePhase Λ α) s (ψ i))))
    rw [(hG i).inner_phase, (hG i).phase_apply]

variable (Λ plaq g) in
/-- The commutator with the electric energy of the whole lattice is that with the electric energy
of the links in `Y` and the fluxes `|l_e| ≤ M`. -/
theorem isDiagCommutator_boxEnergy [DecidableEq E] {Y : Finset E} {M : ℕ}
    {A : ℓ²(E →₀ ℤ, ℂ) →L[ℂ] ℓ²(E →₀ ℤ, ℂ)}
    (hA : A ∈ (fluxNet (FluxConfig.finsupp E ℤ)).region Y) {z : ℂ}
    (hP : (boxProj Y M : ℓ²(E →₀ ℤ, ℂ) →L[ℂ] ℓ²(E →₀ ℤ, ℂ)) * (A - z • 1) * boxProj Y M =
      A - z • 1) :
    IsDiagCommutator (hopDataFinsupp Λ plaq g).diag A
      (mulOp (boxEnergy g Y M) _ (abs_boxEnergy_le g Y M) * A -
        A * mulOp (boxEnergy g Y M) _ (abs_boxEnergy_le g Y M)) := by
  have hd : ∀ l : E →₀ ℤ, (hopDataFinsupp Λ plaq g).diag l =
      g ^ 2 / 2 * ∑ e ∈ Y, (l e : ℝ) ^ 2 +
        ∑ e ∈ l.support \ Y, g ^ 2 / 2 * (l e : ℝ) ^ 2 := fun l ↦ by
    change (l.sum fun _ z ↦ g ^ 2 / 2 * (z : ℝ) ^ 2) = _
    rw [Finsupp.sum_of_support_subset l (subset_union_left (s₂ := Y)) _ (by simp), mul_sum,
      union_comm, ← union_sdiff_self_eq_union, sum_union disjoint_sdiff]
  have hd₂ : ∀ x y : E →₀ ℤ, (∀ e ∉ Y, (FluxConfig.finsupp E ℤ).flux x e =
      (FluxConfig.finsupp E ℤ).flux y e) → ∑ e ∈ x.support \ Y, g ^ 2 / 2 * (x e : ℝ) ^ 2 =
        ∑ e ∈ y.support \ Y, g ^ 2 / 2 * (y e : ℝ) ^ 2 := fun x y h ↦ by
    have h1 : ∀ e ∉ Y, x e = y e := h
    refine sum_congr (Finset.ext fun e ↦ ?_) fun e he ↦ by rw [h1 e (Finset.mem_sdiff.1 he).2]
    rw [Finset.mem_sdiff, Finset.mem_sdiff, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    exact and_congr_left fun he ↦ by rw [h1 e he]
  have h1 := isDiagCommutator_of_compressed hd hd₂ (abs_boxEnergy_le g Y M)
    (sub_mem hA (Subalgebra.smul_mem _ (one_mem _) z)) hP
  have h2 : ∀ K : ℓ²(E →₀ ℤ, ℂ) →L[ℂ] ℓ²(E →₀ ℤ, ℂ),
      K * (A - z • 1) - (A - z • 1) * K = K * A - A * K := fun K ↦ by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_sub_sub_cancel_right]
  rw [h2] at h1
  exact h1.of_sub_smul_one

/-- **Local stability of the limit**: no local operator lowers the energy of a limit of ground
states of finite volumes that exhaust the lattice. -/
theorem isLocallyStable_of_tendsto (hF : Tendsto F l atTop)
    (hlim : ∀ A, Tendsto (fun i ↦ vectorState (observables E) (ψ i) A) l (𝓝 (ω A)))
    (hψ : ∀ i, IsVolumeGroundState plaq g (F i) (ψ i)) : IsLocallyStable Λ plaq g ω := by
  classical
  intro Y M T hT A z hA hP
  have h1 := isDiagCommutator_boxEnergy Λ plaq g hA (congrArg Subtype.val hP)
  set K : observables E := ⟨mulOp (boxEnergy g Y M) _ (abs_boxEnergy_le g Y M),
    mem_starQuasiLocal_of_mem_region (Y := Y) _
      (mulOp_mem_linkRegion _ fun _ _ h ↦ boxEnergy_congr g M h)⟩ with hK
  have h2 := nonneg_commutator_of_tendsto (isCommutantNet (FluxConfig.finsupp E ℤ))
    (isSelfAdjoint_plaquetteInteraction Λ plaq g) hF hψ hlim (D := K * A - A * K) hA h1 hT
  rw [localHamiltonian, ← hK, add_mul, mul_add, add_sub_add_comm]
  exact h2

/-! ### Ground states -/

/-- **The ground states of the finite volumes are tight**, uniformly in the volume. -/
theorem isTight_of_isVolumeGroundState (hg : g ≠ 0)
    (hflow : ∀ p e, |(plaq p).2.finsuppFlow e| ≤ 1)
    (hn : ∀ e, {p | e ∈ (plaq p).2.finsuppFlow.support}.encard ≤ n) (hn0 : 0 < n)
    {F : ℕ → Finset P} {ψ : ℕ → ℓ²(E →₀ ℤ, ℂ)}
    (hψ : ∀ i, IsVolumeGroundState plaq g (F i) (ψ i)) : IsTight (FluxConfig.finsupp E ℤ) ψ := by
  intro e ε hε
  -- the bound of the tail goes to zero
  have hg2 : 0 < g ^ 2 := by positivity
  have h1 : Tendsto (fun M : ℕ ↦ 2 * (1 / 2 : ℝ) ^ (4 * (M + 1))) atTop (𝓝 0) := by
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have h3 : Tendsto (fun M : ℕ ↦ 4 * (M + 1)) atTop atTop :=
      tendsto_atTop_mono (fun M ↦ by simp only [id]; omega) tendsto_id
    simpa using (h2.comp h3).const_mul 2
  obtain ⟨M, hM, hM'⟩ := ((h1.eventually_le_const hε).and (tendsto_natCast_atTop_atTop (R := ℝ)
    |>.eventually_ge_atTop (2 * (Real.exp 1 * √n) / g ^ 2))).exists
  rw [div_le_iff₀ hg2] at hM'
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h4 : √(n : ℝ) ≤ Real.exp 1 * √n := le_mul_of_one_le_left (Real.sqrt_nonneg _) he
  refine ⟨Icc (-(M : ℤ)) M, fun i ↦ ?_⟩
  have h5 := (hψ i).norm_cut_compl_box_sq_le hg hflow hn hn0 {e} (M := M)
    (by nlinarith [Real.sqrt_nonneg (n : ℝ)])
  have h6 : (fluxBox (FluxConfig.finsupp E ℤ) {e} fun _ ↦ Icc (-(M : ℤ)) M)ᶜ =
      {l : E →₀ ℤ | (FluxConfig.finsupp E ℤ).flux l e ∉ Icc (-(M : ℤ)) M} := Set.ext fun l ↦ by
    simp [fluxBox]
  rw [h6, fluxTail, card_singleton, Nat.cast_one, one_mul] at h5
  refine h5.trans (le_trans ?_ hM)
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) zero_le_two
  rw [div_le_div_iff₀ (by positivity) two_pos]
  nlinarith

variable (hn : ∀ e, {p | e ∈ (plaq p).2.finsuppFlow.support}.encard ≤ n)
  (hq : ∀ p, (plaq p).2.length ≤ q)

/-- **Convergence to a ground state in infinite volume.** Let `F_i` be finite sets of plaquettes
such that every plaquette belongs to `F_i` for large `i`, and let `ψ_i` be any normalized ground
states of the Hamiltonians `H_{F_i}`. There is a subsequence along which `⟨ψ_i, A ψ_i⟩` converges
for every `A` in the C*-algebra of the local observables, and the limit is a ground state for the
dynamics of compact QED in infinite volume. -/
theorem exists_tendsto_isGroundState [Countable E] (hg : g ≠ 0)
    (hflow : ∀ p e, |(plaq p).2.finsuppFlow e| ≤ 1) (hn0 : 0 < n) {F : ℕ → Finset P}
    (hF : Tendsto F atTop atTop) {ψ : ℕ → ℓ²(E →₀ ℤ, ℂ)}
    (hψ : ∀ i, IsVolumeGroundState plaq g (F i) (ψ i)) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ω : observables E →L[ℂ] ℂ,
        (∀ A, Tendsto (fun i ↦ vectorState (observables E) (ψ (φ i)) A) atTop (𝓝 (ω A))) ∧
          IsGroundState (fun t A ↦ dynamics g hn hq t A) ω :=
  (isTight_of_isVolumeGroundState hg hflow hn hn0 hψ).exists_isGroundState
    (isUniform_plaquetteInteraction hn hq) (isOnSite_hopDataFinsupp Λ plaq g) hF hψ

/-- **Compact QED has a ground state in infinite volume**, with no truncation of the fluxes. On a
lattice with countably many links and plaquettes, every link in at most `n` plaquettes, every
plaquette with at most `q` links, passing each at most once, and for every coupling `g ≠ 0`, there
is a ground state `ω` for the dynamics `τ_t` of the local observables. It can be chosen with Gauss'
law without static charges (`LGT.CompactQED.ObeysGaussLaw`), with the flux tails of
`LGT.CompactQED.HasSmallFluxes`, in particular locally normal, and such that no local operator
lowers its energy (`LGT.CompactQED.IsLocallyStable`). -/
theorem exists_isGroundState [Countable E] [Countable P] (hg : g ≠ 0)
    (hflow : ∀ p e, |(plaq p).2.finsuppFlow e| ≤ 1) (hn0 : 0 < n) :
    ∃ ω : observables E →L[ℂ] ℂ, IsGroundState (fun t A ↦ dynamics g hn hq t A) ω ∧
      ObeysGaussLaw Λ ω ∧ HasSmallFluxes g n ω ∧ IsLocallyStable Λ plaq g ω := by
  classical
  obtain ⟨F, hF⟩ := exists_seq_tendsto (atTop : Filter (Finset P))
  choose ψ hψ hG using fun i ↦ exists_isVolumeGroundState (Λ := Λ) (plaq := plaq) hg (F i)
  obtain ⟨φ, hφ, ω, hlim, hω⟩ := exists_tendsto_isGroundState hn hq hg hflow hn0 hF hψ
  exact ⟨ω, hω, obeysGaussLaw_of_tendsto hlim fun i ↦ hG (φ i),
    hasSmallFluxes_of_tendsto hlim (fun i ↦ hψ (φ i)) hg hflow hn hn0,
    isLocallyStable_of_tendsto (hF.comp hφ.tendsto_atTop) hlim fun i ↦ hψ (φ i)⟩

/-! ### The lattice `ℤ^d` -/

section Hypercubic

variable {d : ℕ}

/-- A plaquette of `ℤ^d` passes every link at most once. -/
theorem abs_finsuppFlow_hypercubicSquare_le
    (p : (Fin d → ZMod 0) × {μν : Fin d × Fin d // μν.1 < μν.2}) (e : (Fin d → ZMod 0) × Fin d) :
    |(hypercubicSquare p).2.finsuppFlow e| ≤ 1 := by
  rw [Lattice.Path.coe_finsuppFlow]
  exact abs_flow_hypercubicPlaquette_le p.1 p.2.2.ne e

/-- **Compact QED on the lattice `ℤ^d`, `d ≥ 2`, has a ground state in infinite volume**, with no
truncation of the fluxes and for every coupling `g ≠ 0`: a ground state for the dynamics of the
local observables with Gauss' law without static charges, with the flux tails of
`LGT.CompactQED.HasSmallFluxes` for `n = 2 (d - 1)` plaquettes at every link, and such that no local
operator lowers its energy. -/
theorem exists_isGroundState_hypercubic (hd : 2 ≤ d) (hg : g ≠ 0) :
    ∃ ω : observables ((Fin d → ZMod 0) × Fin d) →L[ℂ] ℂ,
      IsGroundState (fun t A ↦ hypercubicDynamics g d t A) ω ∧
        ObeysGaussLaw (hypercubicTorus 0 d) ω ∧ HasSmallFluxes g (2 * (d - 1)) ω ∧
          IsLocallyStable (hypercubicTorus 0 d) hypercubicSquare g ω := by
  have : Countable (ZMod 0) := inferInstanceAs (Countable ℤ)
  exact exists_isGroundState _ _ hg abs_finsuppFlow_hypercubicSquare_le (by omega)

end Hypercubic

end CompactQED

end LGT
