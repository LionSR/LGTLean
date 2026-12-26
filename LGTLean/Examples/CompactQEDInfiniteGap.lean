/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDInfiniteGroundState
import LGTLean.Examples.CompactQEDStrongCoupling
import LGTLean.Reduction.FiniteVolumeGap
import LGTLean.Reduction.InfiniteVolumeGap

/-!
# Compact QED: the gap in infinite volume at strong coupling

Let `Λ` be an infinite lattice with every link in at most `n` plaquettes and every plaquette with at
most `q ≥ 1` links, let

`g⁴ > 4 (q + 2) e n`,  `m = g²/2 - 2 e n / g² > 0`,

and do not truncate the fluxes `l_e ∈ ℤ`.

* For every finite set `F` of plaquettes the Hamiltonian
  `H_F = (g²/2) Σ_e l_e² - (1/(2g²)) Σ_{p ∈ F} (U_p + U_p†)`, the electric energy over all links of
  `Λ`, has the gap `m` above its ground state among all states, with any static charges
  (`LGT.CompactQED.IsVolumeGroundState.isGappedGroundState`). Hence the ground state is unique up to
  a phase and obeys Gauss' law without static charges (`LGT.CompactQED.IsVolumeGroundState.eq_smul`,
  `LGT.CompactQED.IsVolumeGroundState.isNeutral`).
* Every limit `ω` of these ground states along finite sets of plaquettes that exhaust the lattice
  has the gap `m` for the dynamics `τ_t` in infinite volume
  (`LGT.CompactQED.hasGap_of_tendsto`): if `f` is integrable with `|∫ f(t) e^{i t a} dt| ≤ ε` for
  all `a ≥ m`, then `|∫ f(t) (ω(A τ_t(B)) - ω(A) ω(B)) dt| ≤ ε ‖A‖ ‖B‖`. For `ε = 0` this says that
  in the representation of the state the generator of the dynamics has no spectrum in `(0, m)` and
  that its kernel is one-dimensional.
* `ω(A* [h, A]) ≥ m (ω(A* A) - |ω(A)|²)` for the local operators `A` that act, up to a multiple of
  the identity, between bounded fluxes, `[h, A]` the commutator with the formal Hamiltonian of the
  infinite lattice (`LGT.CompactQED.isLocallyGapped_of_tendsto`).

A ground state in infinite volume with all these properties exists
(`LGT.CompactQED.exists_hasGap`), for example on `ℤ^d`, `d ≥ 2`, for `g⁴ > 48 e (d - 1)` and with
`m = g²/2 - 4 e (d - 1)/g²` (`LGT.CompactQED.exists_hasGap_hypercubic`).

The mass gap of lattice gauge theories at strong coupling is known in the Euclidean formulation,
K. Osterwalder and E. Seiler, Ann. Phys. 110 (1978) 440. The gap of the Hamiltonians on finite
lattices is `LGT.FluxTail.IsFluxSystem.exists_isGappedGroundState`; its value, the condition on the
coupling and the proof are the library's own. Nothing is said about weaker coupling.

## Main definitions

* `LGT.CompactQED.volumeGap` — the lower bound `g²/2 - 2 e n/g²` of the gap.
* `LGT.CompactQED.IsLocallyGapped` — the gap in terms of commutators.

## Main results

* `LGT.CompactQED.IsVolumeGroundState.isGappedGroundState` — **the gap of every finite volume**.
* `LGT.CompactQED.hasGap_of_tendsto`, `LGT.CompactQED.isLocallyGapped_of_tendsto` — **the gap in
  infinite volume**.
* `LGT.CompactQED.exists_hasGap`, `LGT.CompactQED.exists_hasGap_hypercubic` — a ground state with a
  gap in infinite volume.
-/

open Filter Finset ManyBody Topology
open scoped ComplexConjugate ComplexOrder lp

noncomputable section

namespace LGT

namespace CompactQED

open FluxTail ManyBody.LocalNet UniformTrotter

variable {V E P : Type*} {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {n q : ℕ}

/-- **The lower bound of the gap** at strong coupling, `g²/2 - 2 e n/g²`, for a lattice with every
link in at most `n` plaquettes. -/
def volumeGap (g : ℝ) (n : ℕ) : ℝ := g ^ 2 / 2 - 2 * Real.exp 1 * n / g ^ 2

theorem ne_zero_of_strong (hg : 4 * (q + 2) * Real.exp 1 * n < g ^ 4) : g ≠ 0 := by
  rintro rfl
  have : 0 ≤ 4 * ((q : ℝ) + 2) * Real.exp 1 * n := by positivity
  norm_num at hg
  linarith

theorem volumeGap_pos (hg : 4 * (q + 2) * Real.exp 1 * n < g ^ 4) : 0 < volumeGap g n := by
  have hg0 := ne_zero_of_strong hg
  have h0 : 0 < g ^ 2 := by positivity
  have h1 : 0 ≤ (q : ℝ) * Real.exp 1 * n := by positivity
  have h2 : 0 ≤ Real.exp 1 * n := by positivity
  rw [volumeGap, sub_pos, div_lt_div_iff₀ h0 two_pos]
  nlinarith

/-! ### The gap of finite volumes -/

variable {F : Finset P} {ψ : ℓ²(E →₀ ℤ, ℂ)}

namespace IsVolumeGroundState

variable (hψ : IsVolumeGroundState plaq g F ψ)
  (hn : ∀ e, {p | e ∈ (plaq p).2.finsuppFlow.support}.encard ≤ n)
  (hq : ∀ p, (plaq p).2.length ≤ q) (hq0 : 0 < q) (hg : 4 * (q + 2) * Real.exp 1 * n < g ^ 4)

include hψ hn hq hq0 hg

/-- **The gap of every finite volume at strong coupling.** Let every link lie in at most `n`
plaquettes, every plaquette have at most `q ≥ 1` links, and let `g⁴ > 4 (q + 2) e n`. For every
finite set `F` of plaquettes a normalized ground state of `H_F` has the gap `g²/2 - 2 e n/g²`, among
all states on the infinite lattice, with any static charges and no truncation of the fluxes. The
energy is that of the finite lattice of the links of `F`. -/
theorem isGappedGroundState [DecidableEq V] [DecidableEq E] :
    IsGappedGroundState (hopDataFinsupp Λ plaq g).diag
      ((plaquetteInteraction Λ plaq g).hamiltonianOn F) ψ
        ((hopData (volumeLattice Λ plaq F) (volumePlaq plaq F) g).groundEnergy Set.univ)
          (volumeGap g n) := by
  have hg0 := ne_zero_of_strong hg
  have hg2 : 0 < g ^ 2 := by positivity
  have hpos := volumeGap_pos hg
  have hk : ∀ p, (univ.filter fun e ↦ ((plaq (p : F)).2.finsuppFlow e : ℤ) ≠ 0 :
      Finset (volumeLinks plaq F)).card ≤ q := fun p ↦ by
    refine le_trans ?_ ((plaq p).2.card_support_finsuppFlow_le.trans (hq p))
    rw [← card_map (Function.Embedding.subtype _)]
    refine card_le_card fun e he ↦ ?_
    obtain ⟨e', he', rfl⟩ := mem_map.1 he
    exact Finsupp.mem_support_iff.2 (mem_filter.1 he').2
  obtain ⟨Ω, hΩ⟩ := (isFluxSystem_volume (Λ := Λ) (plaq := plaq) (g := g) F)
    |>.exists_isGappedGroundState (k₀ := q) (n := n) (isFluxEnergy g) (tendsto_diag_cofinite hg0)
      (by positivity) (by positivity) hq0 hk (fun e ↦ by
        simpa only [flow_volumePlaq] using card_filter_volumePlaq_le hn F e)
      (strong_of_lt hg2 (hg.trans_eq (by ring)))
  rw [show g ^ 2 / 2 - 4 * Real.exp 1 * n * ((g ^ 2)⁻¹ / 2) = volumeGap g n by
    rw [volumeGap]; field_simp; ring] at hΩ
  obtain ⟨ψ₀, rfl, h1, h2⟩ := hψ.exists_eq_extendZero hg0
  have h3 := hΩ.isGappedGroundState.eq_smul hpos (u := ψ₀) fun x ↦ by rw [← act_eq, h2]
  have h4 : ‖inner ℂ Ω ψ₀‖ = 1 := by
    have h5 := congrArg norm h3
    rw [norm_smul, h1, hΩ.norm_eq_one, mul_one] at h5
    exact h5.symm
  have h5 : (hopData (volumeLattice Λ plaq F) (volumePlaq plaq F) g).IsGappedGroundState ψ₀
      ((hopData (volumeLattice Λ plaq F) (volumePlaq plaq F) g).groundEnergy Set.univ)
        (volumeGap g n) :=
    ⟨h1, h2, fun y hy ↦ hΩ.gap y (by
      have h6 : conj (inner ℂ Ω ψ₀) ≠ 0 :=
        (map_ne_zero _).2 (norm_ne_zero_iff.1 (h4 ▸ one_ne_zero))
      rw [h3] at hy
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
        ← mul_sum] at hy
      exact (mul_eq_zero.1 hy).resolve_left h6)⟩
  refine isFinsuppFluxSystem_hopDataFinsupp.isGappedGroundState_extendZero
    (isFluxSystem_volume F) (fun _ ↦ support_finsuppFlow_subset_volumeLinks)
      (fun z ↦ by positivity) (by simp) (fun z hz ↦ ?_) h5
  have h6 : (1 : ℝ) ≤ (z : ℝ) ^ 2 := by
    exact_mod_cast Int.one_le_abs (pow_ne_zero 2 hz) |>.trans_eq (abs_of_nonneg (sq_nonneg z))
  have h7 : 0 ≤ 2 * Real.exp 1 * n / g ^ 2 := by positivity
  rw [volumeGap]
  nlinarith

/-- **The ground state of a finite volume is unique** up to a phase at strong coupling, among all
states on the infinite lattice. -/
theorem eq_smul {φ : ℓ²(E →₀ ℤ, ℂ)} (hφ : IsVolumeGroundState plaq g F φ) :
    φ = inner ℂ ψ φ • ψ := by
  classical
  exact (hψ.isGappedGroundState hn hq hq0 hg).eq_smul (volumeGap_pos hg)
    (hφ.isGappedGroundState hn hq hq0 hg).eigen

/-- At strong coupling the ground state of a finite volume obeys Gauss' law without static
charges. -/
theorem isNeutral : IsNeutral Λ ψ := by
  obtain ⟨φ, hφ, hG⟩ := exists_isVolumeGroundState (Λ := Λ) (plaq := plaq)
    (ne_zero_of_strong hg) F
  intro α l hl
  refine hG α l fun h ↦ hl ?_
  rw [hφ.eq_smul hn hq hq0 hg hψ, lp.coeFn_smul, Pi.smul_apply, h, smul_zero]

/-- The gap of a finite volume, with some value of the energy. -/
theorem exists_isGappedGroundState : ∃ E₀ : ℝ,
    IsGappedGroundState (hopDataFinsupp Λ plaq g).diag
      ((plaquetteInteraction Λ plaq g).hamiltonianOn F) ψ E₀ (volumeGap g n) := by
  classical
  exact ⟨_, hψ.isGappedGroundState hn hq hq0 hg⟩

end IsVolumeGroundState

/-! ### The gap in infinite volume -/

variable (Λ plaq g) in
/-- **The gap in terms of commutators.** Let `A` be localized in `Y`, let `A - z`, for some number
`z`, be an operator between the fluxes `|l_e| ≤ M` on `Y`, and let the finite set `T` contain all
plaquettes with a link in `Y`. Then `ω(A* [h, A]) ≥ m (ω(A* A) - |ω(A)|²)` for the local observable
`h` of `LGT.CompactQED.localHamiltonian`. Here `[h, A]` is the commutator of `A` with the formal
Hamiltonian of the infinite lattice, so that no local operator that changes the state creates an
excitation of energy below `m`. For `m = 0` this is `LGT.CompactQED.IsLocallyStable`. -/
def IsLocallyGapped (m : ℝ) (ω : observables E →L[ℂ] ℂ) : Prop :=
  ∀ (Y : Finset E) (M : ℕ) (T : Finset P), (∀ p ∉ T, Disjoint (plaq p).2.finsuppFlow.support Y) →
    ∀ (A : observables E) (z : ℂ),
      (A : ℓ²(E →₀ ℤ, ℂ) →L[ℂ] ℓ²(E →₀ ℤ, ℂ)) ∈ (fluxNet (FluxConfig.finsupp E ℤ)).region Y →
        boxProj Y M * (A - z • 1) * boxProj Y M = A - z • 1 →
          m * (ω (star A * A) - ‖ω A‖ ^ 2) ≤
            ω (star A * (localHamiltonian Λ plaq g Y M T * A - A * localHamiltonian Λ plaq g Y M T))

variable (g) in
/-- The electric energy of the links in `Y` between the fluxes `|l_e| ≤ M`, the first part of
`LGT.CompactQED.localHamiltonian`, as a local observable. -/
def localElectricEnergy (Y : Finset E) (M : ℕ) : observables E :=
  ⟨mulOp (boxEnergy g Y M) _ (abs_boxEnergy_le g Y M), mem_starQuasiLocal_of_mem_region (Y := Y) _
    (mulOp_mem_linkRegion _ fun _ _ h ↦ boxEnergy_congr g M h)⟩

section Limit

variable {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → Finset P} {ψ : ι → ℓ²(E →₀ ℤ, ℂ)}
  {ω : observables E →L[ℂ] ℂ} (hF : Tendsto F l atTop)
  (hlim : ∀ A, Tendsto (fun i ↦ vectorState (observables E) (ψ i) A) l (𝓝 (ω A)))
  (hψ : ∀ i, IsVolumeGroundState plaq g (F i) (ψ i))
  (hn : ∀ e, {p | e ∈ (plaq p).2.finsuppFlow.support}.encard ≤ n)
  (hq : ∀ p, (plaq p).2.length ≤ q) (hq0 : 0 < q) (hg : 4 * (q + 2) * Real.exp 1 * n < g ^ 4)

include hF hlim hψ hq0 hg

/-- **The gap of compact QED in infinite volume at strong coupling, in terms of the dynamics.** Let
`g⁴ > 4 (q + 2) e n`. Every limit `ω` of ground states of finite sets of plaquettes that exhaust the
lattice has the gap `g²/2 - 2 e n/g²` for the dynamics of the local observables in infinite volume,
in the sense of `ManyBody.HasGap`. The fluxes are not truncated and static charges are allowed. -/
theorem hasGap_of_tendsto [Countable E] [l.IsCountablyGenerated] :
    HasGap (fun t A ↦ dynamics g hn hq t A) ω (volumeGap g n) :=
  LGT.hasGap_of_tendsto _ (volumeGap_pos hg).le hF
    (fun i ↦ (hψ i).exists_isGappedGroundState hn hq hq0 hg) hlim _ _

include hn hq in
/-- **The gap of compact QED in infinite volume at strong coupling, in terms of commutators.** Let
`g⁴ > 4 (q + 2) e n`. Every limit `ω` of ground states of finite sets of plaquettes that exhaust the
lattice satisfies `ω(A* [h, A]) ≥ (g²/2 - 2 e n/g²) (ω(A* A) - |ω(A)|²)` for the local operators `A`
that act, up to a multiple of the identity, between bounded fluxes. -/
theorem isLocallyGapped_of_tendsto : IsLocallyGapped Λ plaq g (volumeGap g n) ω := by
  classical
  intro Y M T hT A z hA hP
  exact mul_variance_le_of_tendsto_of_local (B := localElectricEnergy g Y M)
    (isCommutantNet (FluxConfig.finsupp E ℤ)) hF
    (fun i ↦ (hψ i).exists_isGappedGroundState hn hq hq0 hg) hlim
      (isSelfAdjoint_plaquetteInteraction Λ plaq g) hA
        (isDiagCommutator_boxEnergy Λ plaq g hA (congrArg Subtype.val hP)) hT

end Limit

/-! ### Ground states with a gap -/

variable (hn : ∀ e, {p | e ∈ (plaq p).2.finsuppFlow.support}.encard ≤ n)
  (hq : ∀ p, (plaq p).2.length ≤ q)

/-- A sequence of finite volumes that exhaust the lattice, with ground states without static charges
that converge to a ground state in infinite volume. -/
theorem exists_seq_tendsto_isGroundState [Countable E] [Countable P] (hg : g ≠ 0)
    (hflow : ∀ p e, |(plaq p).2.finsuppFlow e| ≤ 1) (hn0 : 0 < n) :
    ∃ (F : ℕ → Finset P) (ψ : ℕ → ℓ²(E →₀ ℤ, ℂ)) (ω : observables E →L[ℂ] ℂ),
      Tendsto F atTop atTop ∧ (∀ i, IsVolumeGroundState plaq g (F i) (ψ i)) ∧
        (∀ i, IsNeutral Λ (ψ i)) ∧
          (∀ A, Tendsto (fun i ↦ vectorState (observables E) (ψ i) A) atTop (𝓝 (ω A))) ∧
            IsGroundState (fun t A ↦ dynamics g hn hq t A) ω := by
  classical
  obtain ⟨F, hF⟩ := exists_seq_tendsto (atTop : Filter (Finset P))
  choose ψ hψ hG using fun i ↦ exists_isVolumeGroundState (Λ := Λ) (plaq := plaq) hg (F i)
  exact (exists_tendsto_isGroundState hn hq hg hflow hn0 hF hψ).elim fun φ h ↦ h.2.elim fun ω hω ↦
    ⟨_, _, ω, hF.comp h.1.tendsto_atTop, fun i ↦ hψ (φ i), fun i ↦ hG (φ i), hω⟩

/-- **Compact QED at strong coupling has a ground state with a gap in infinite volume.** Let every
link lie in at most `n ≥ 1` plaquettes, every plaquette have at most `q ≥ 1` links and pass each at
most once, and let `g⁴ > 4 (q + 2) e n`. There is a ground state for the dynamics of the local
observables with the gap `g²/2 - 2 e n/g²`, that obeys Gauss' law without static charges and has the
flux tails of `LGT.CompactQED.HasSmallFluxes`. The fluxes are not truncated. -/
theorem exists_hasGap [Countable E] [Countable P]
    (hflow : ∀ p e, |(plaq p).2.finsuppFlow e| ≤ 1) (hn0 : 0 < n) (hq0 : 0 < q)
    (hg : 4 * (q + 2) * Real.exp 1 * n < g ^ 4) :
    ∃ ω : observables E →L[ℂ] ℂ, IsGroundState (fun t A ↦ dynamics g hn hq t A) ω ∧
      HasGap (fun t A ↦ dynamics g hn hq t A) ω (volumeGap g n) ∧
        IsLocallyGapped Λ plaq g (volumeGap g n) ω ∧ ObeysGaussLaw Λ ω ∧ HasSmallFluxes g n ω := by
  have hg0 := ne_zero_of_strong hg
  obtain ⟨F, ψ, ω, hF, hψ, hG, hlim, hω⟩ :=
    exists_seq_tendsto_isGroundState (Λ := Λ) (plaq := plaq) hn hq hg0 hflow hn0
  exact ⟨ω, hω, hasGap_of_tendsto hF hlim hψ hn hq hq0 hg,
    isLocallyGapped_of_tendsto hF hlim hψ hn hq hq0 hg, obeysGaussLaw_of_tendsto hlim hG,
    hasSmallFluxes_of_tendsto hlim hψ hg0 hflow hn hn0⟩

/-- **Compact QED on `ℤ^d` at strong coupling has a ground state with a gap in infinite volume**,
for `d ≥ 2` and `g⁴ > 48 e (d - 1)`: the gap is at least `g²/2 - 4 e (d - 1)/g²`, the value of
`LGT.CompactQED.volumeGap` for `n = 2 (d - 1)`. -/
theorem exists_hasGap_hypercubic {d : ℕ} (hd : 2 ≤ d) (hg : 48 * Real.exp 1 * (d - 1) < g ^ 4) :
    ∃ ω : observables ((Fin d → ZMod 0) × Fin d) →L[ℂ] ℂ,
      IsGroundState (fun t A ↦ hypercubicDynamics g d t A) ω ∧
        HasGap (fun t A ↦ hypercubicDynamics g d t A) ω (volumeGap g (2 * (d - 1))) ∧
          IsLocallyGapped (hypercubicTorus 0 d) hypercubicSquare g (volumeGap g (2 * (d - 1))) ω ∧
            ObeysGaussLaw (hypercubicTorus 0 d) ω ∧ HasSmallFluxes g (2 * (d - 1)) ω := by
  have : Countable (ZMod 0) := inferInstanceAs (Countable ℤ)
  refine exists_hasGap _ _ abs_finsuppFlow_hypercubicSquare_le (by omega) (by norm_num)
    (lt_of_eq_of_lt ?_ hg)
  push_cast [Nat.cast_sub (one_le_two.trans hd)]
  ring

end CompactQED

end LGT
