/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.LinkTail
import LGTLean.Models.SU2Lattice.CutoffSpectrum
import LGTLean.Net.UniformCutoff

/-!
# The spin of a link in `SU(2)` lattice gauge theory: tails that do not depend on the volume

Let `H = (g²/2) Σ_e j_e (j_e + 1) + β Σ_p (Tr U_p + Tr U_p†)`, `g² > 0`, act on the states with all
spins and with static charges at the vertices. Let `d` be a bound on the number of plaquettes that
contain a given link, `w = 4 |β| d`, `E₀` the least energy on all states, including those that are
not gauge invariant, `ε_j = (g²/2) J (J + 1)` with `J = (j + 1)/2`, and

  `Δ_j(t) = ε_j - 2 w - (t - E₀)`,  `θ_n(t) = ∏_{m ≤ j < n} w / Δ_j(t)`.

At every coupling, for closed paths that use no link twice:

* a gauge-invariant eigenvector `Ψ` with eigenvalue `t` has a part with `j_e > N/2` on a given link
  of norm at most `θ_{N+1}(t) ‖Ψ‖`
  (`LGT.SU2Lattice.Untruncated.norm_sub_starProjection_spin_le`);
* the expectation value of a bounded operator `A` in `Ψ` changes by at most
  `2 ‖A‖ √|R| θ_{N+1}(t) ‖Ψ‖²` when only the links of a region `R` are cut off
  (`LGT.SU2Lattice.Untruncated.norm_inner_sub_inner_region_le`);
* the `k`-th eigenvalue at the cutoff `j_e ≤ N/2` on all links is at most
  `μ_k + |E| ((μ_k - E₀) θ_{N+1}² + 2 w θ_N θ_{N+1}) / (1 - |E| θ_{N+1}²)`
  (`LGT.SU2Lattice.Untruncated.minMaxValueOn_truncated_le_card`);
* a cutoff `N ≥ log |E| / log log |E|` suffices for the eigenvectors and eigenvalues of bounded
  excitation energy `t - E₀`, on every lattice with sufficiently many links
  (`LGT.SU2Lattice.Untruncated.exists_card_cutoff_le`).

The bounds of `LGTLean/Models/SU2Lattice/CutoffSpectrum.lean` contain `4 |β| |P|` instead of `w`.
-/

open ManyBody Filter Real
open scoped TensorProduct Matrix Topology InnerProductSpace lp

universe u v w' x y

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ g, (D g).det = 1)
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  {Λ : Lattice V E} (plaq : P → Σ x : V, Λ.Path x x) (g2 β : ℝ)
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (matter : ∀ v, Matter D (Module.End ℂ (MM v)))
  {κM : V → Type*} (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))

omit [DecidableEq V] [Fintype V] in
/-- The spin cutoff in terms of the spin of every link. -/
theorem truncatedStates_eq_forall [Finite V] (N : ℕ) : truncatedStates E MM N =
    cutoffSpan (productBasis bM fun _ : E ↦ linkBasis) fun q ↦ ∀ e, (q.2 e).1 ≤ N := by
  simp only [truncatedStates_eq_cutoffSpan bM, maxSpin_le_iff]

/-- The least energy on all states, including those that are not gauge invariant. -/
def leastEnergy : ℝ :=
  minMaxValueOn (productBasis bM fun _ : E ↦ linkBasis)
    (gaugeHamiltonian (normCoupling D hD) Λ plaq g2 β matter) ⊤ 0

/-- `Δ_j(x) = ε_j - 2 w - x`, the energy that a spin larger than `j/2` on one link costs, compared
with the excitation energy `x`. -/
def spinCost (w x : ℝ) (j : ℕ) : ℝ :=
  excludedEnergy g2 j - 2 * w - x

variable {hD plaq g2 β matter bM}

local notation "𝓗" => gaugeHamiltonian (normCoupling D hD) Λ plaq g2 β matter

local notation "𝔟" => productBasis bM fun _ : E ↦ linkBasis

local notation "E₀" => leastEnergy hD plaq g2 β matter bM

theorem leastEnergy_mul_le (hg : 0 ≤ g2)
    (x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1))) :
    E₀ * ‖toL2 𝔟 x‖ ^ 2 ≤ (basisInner 𝔟 x (𝓗 x)).re :=
  minMaxValueOn_top_mul_le (bddBelow_minMaxBoundsOn_of_nonneg hg _ 0) x

variable (hg : 0 < g2) (hplaq : ∀ p, (plaq p).2.linkList.Nodup) {d : ℕ}
  (hd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d)

include hg hplaq hd

/-- **The energy of the tails of the spin of a link**: a state with `j_e > N/2` has energy at least
`E₀ + ε_N - 8 |β| d`, where `E₀` is the least energy of the whole lattice. -/
theorem hasTailEnergy_spin (e : E) :
    HasTailEnergy 𝔟 𝓗 (fun q ↦ (q.2 e).1) (4 * |β| * d)
      fun j ↦ E₀ + (excludedEnergy g2 j - 2 * (4 * |β| * d)) := by
  have hf : (spinSystem hD Λ matter).IsFluxHeight 𝔟 fun e q ↦ (q.2 e).1 :=
    GaugeSystem.isFluxHeight_tensor Λ _ _ _ _ (f := fun _ ↦ Sigma.fst)
      (fun _ _ _ ↦ raisesBy_blockOp hD _ _) fun _ _ _ ↦ raisesBy_blockOp hD _ _
  refine (GaugeSystem.hasTailEnergy_link (Λ := Λ)
    (link := fun _ : E ↦ (normCoupling D hD).gaugeLink) (matter := matter) bM
    (fun _ : E ↦ linkBasis) plaq (u := fun _ k ↦ spinEnergy g2 k)
    (isDiagonalAddTerms_gaugeHamiltonian hD plaq g2 β matter bM) (fun p e he K ↦ ?_)
    (leastEnergy_mul_le hg.le) e ⟨0, 0, 0⟩ (w := 4 * |β| * d) ?_ (η := Sigma.fst) (fun p _ ↦ ?_)
    (Λ' := excludedEnergy g2) fun j k hj ↦ ?_).mono le_rfl fun j ↦ ?_
  · refine ((GaugeSystem.commute_linkEmb_wilsonLoop (Λ := Λ)
      (link := fun _ : E ↦ (normCoupling D hD).gaugeLink) (matter := matter) K (plaq p).2
      he).add_right (GaugeSystem.commute_linkEmb_wilsonLoop (Λ := Λ)
        (link := fun _ : E ↦ (normCoupling D hD).gaugeLink) (matter := matter) K
        (plaq p).2.reverse ?_)).smul_right _
    rwa [Lattice.Path.links_reverse]
  · rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : ((Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card : ℝ) ≤ d := by
      exact_mod_cast hd e
    calc _ = |β| * (2 + 2) * ((Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card : ℝ) := by ring
      _ ≤ |β| * (2 + 2) * d := by gcongr
      _ = _ := by ring
  · exact (((hf.raisesBy_wilsonLoop e _).mono (List.nodup_iff_count_le_one.1 (hplaq p) e)).add
      ((hf.raisesBy_wilsonLoop e _).mono (List.nodup_iff_count_le_one.1 (by
        rw [Lattice.Path.linkList_reverse]
        exact List.nodup_reverse.2 (hplaq p)) e))).smul _
  · have h1 : (j : ℝ) + 1 ≤ k.1 := by exact_mod_cast hj
    have h2 := hg.le
    unfold excludedEnergy spinEnergy
    gcongr
  · exact le_of_eq (by simp [spinEnergy]; ring)

/-- **The spin of a link in a gauge-invariant eigenvector**, at every coupling and with any static
charges: the part of `Ψ` with `j_e > N/2` has norm at most `∏_{m ≤ j ≤ N} w / Δ_j(t - E₀) ‖Ψ‖`,
`w = 4 |β| d`. The size of the lattice does not enter. -/
theorem norm_sub_starProjection_spin_le {Ψ : L2Closure 𝔟 (spinStates hD Λ matter)} {t : ℝ}
    (hΨ : (Ψ, (t : ℂ) • Ψ) ∈ (physicalSpinOperator hD plaq g2 β matter bM).graph) (e : E)
    {m : ℕ} (N : ℕ) (hm : ∀ j ∈ Finset.Ico m (N + 1), 0 < spinCost g2 (4 * |β| * d) (t - E₀) j) :
    ‖(Ψ : ℓ²((∀ v, κM v) × (E → LinkLabel), ℂ)) - (cutoffSpace
        fun q : (∀ v, κM v) × (E → LinkLabel) ↦ (q.2 e).1 ≤ N).starProjection
        (Ψ : ℓ²((∀ v, κM v) × (E → LinkLabel), ℂ))‖ ≤
      (∏ j ∈ Finset.Ico m (N + 1), 4 * |β| * d / spinCost g2 (4 * |β| * d) (t - E₀) j) * ‖Ψ‖ := by
  have hcost : ∀ j : ℕ, E₀ + (excludedEnergy g2 j - 2 * (4 * |β| * d)) - t =
      spinCost g2 (4 * |β| * d) (t - E₀) j := fun j ↦ by rw [spinCost]; ring
  have h := (hasTailEnergy_spin (hD := hD) (β := β) (matter := matter) (bM := bM) hg hplaq hd
    e).norm_sub_starProjection_le hΨ (m := m) N fun j hj ↦ by
      have := hm j hj
      rw [← hcost] at this
      linarith
  simpa only [hcost] using h

/-- **Local observables with a spin cutoff on the links of a region.** The expectation value of a
bounded operator in a gauge-invariant eigenvector changes by at most
`2 ‖A‖ √|R| ∏_{m ≤ j ≤ N} w / Δ_j(t - E₀) ‖Ψ‖²` when the links of the region `R` are cut off at
`j_e ≤ N/2`. The bound does not depend on the volume. -/
theorem norm_inner_sub_inner_region_le {Ψ : L2Closure 𝔟 (spinStates hD Λ matter)} {t : ℝ}
    (hΨ : (Ψ, (t : ℂ) • Ψ) ∈ (physicalSpinOperator hD plaq g2 β matter bM).graph)
    {m : ℕ} (N : ℕ) (hm : ∀ j ∈ Finset.Ico m (N + 1), 0 < spinCost g2 (4 * |β| * d) (t - E₀) j)
    (R : Finset E) (A : ℓ²((∀ v, κM v) × (E → LinkLabel), ℂ) →L[ℂ]
      ℓ²((∀ v, κM v) × (E → LinkLabel), ℂ)) :
    let Φ := (cutoffSpace fun q : (∀ v, κM v) × (E → LinkLabel) ↦
      ∀ e : R, (q.2 e).1 ≤ N).starProjection (Ψ : ℓ²((∀ v, κM v) × (E → LinkLabel), ℂ))
    ‖inner ℂ (Ψ : ℓ²((∀ v, κM v) × (E → LinkLabel), ℂ)) (A Ψ) - inner ℂ Φ (A Φ)‖ ≤
      2 * ‖A‖ * √R.card * (∏ j ∈ Finset.Ico m (N + 1),
        4 * |β| * d / spinCost g2 (4 * |β| * d) (t - E₀) j) * ‖Ψ‖ ^ 2 := by
  have hcost : ∀ j : ℕ, E₀ + (excludedEnergy g2 j - 2 * (4 * |β| * d)) - t =
      spinCost g2 (4 * |β| * d) (t - E₀) j := fun j ↦ by rw [spinCost]; ring
  have h := HasTailEnergy.norm_inner_sub_inner_starProjection_le
    (fun e ↦ hasTailEnergy_spin (hD := hD) (β := β) (matter := matter) (bM := bM) hg hplaq hd e)
    hΨ (m := m) N (fun j hj ↦ by
      have := hm j hj
      rw [← hcost] at this
      linarith) R A
  simpa only [hcost] using h

/-- **The error of the spin cutoff is proportional to the number of links**, with a factor that does
not depend on the lattice: with `w = 4 |β| d` and `θ_n = ∏_{m ≤ j < n} w / Δ_j(μ_k - E₀)`, if
`|E| θ_{N+1}² < 1`, the `k`-th eigenvalue at the cutoff `j_e ≤ N/2` is at most
`μ_k + |E| ((μ_k - E₀) θ_{N+1}² + 2 w θ_N θ_{N+1}) / (1 - |E| θ_{N+1}²)`. -/
theorem minMaxValueOn_truncated_le_card [∀ v, Finite (κM v)] {m N k : ℕ}
    (hne : (minMaxBoundsOn 𝔟 𝓗 (spinStates hD Λ matter) k).Nonempty)
    (hm : ∀ j ∈ Finset.Ico m (N + 1),
      0 < spinCost g2 (4 * |β| * d) (minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter) k - E₀) j) :
    let t := minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter) k
    let θ := fun N : ℕ ↦
      ∏ j ∈ Finset.Ico m N, 4 * |β| * d / spinCost g2 (4 * |β| * d) (t - E₀) j
    Fintype.card E * θ (N + 1) ^ 2 < 1 →
    minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter ⊓ truncatedStates E MM N) k ≤
      t + Fintype.card E * ((t - E₀) * θ (N + 1) ^ 2 +
        2 * (4 * |β| * d) * θ N * θ (N + 1)) / (1 - Fintype.card E * θ (N + 1) ^ 2) := by
  classical
  intro t θ hN
  have hcost : ∀ j : ℕ, E₀ + (excludedEnergy g2 j - 2 * (4 * |β| * d)) - t =
      spinCost g2 (4 * |β| * d) (t - E₀) j := fun j ↦ by rw [spinCost]; ring
  have h1 := HasTailEnergy.minMaxValueOn_cutoff_forall_le
    (hasTailEnergy_spin (hD := hD) (β := β) (matter := matter) (bM := bM) hg hplaq hd)
    (leastEnergy_mul_le hg.le) (gaugeHamiltonian_mem_physical hD plaq g2 β matter)
    ((isDiagonalAddTerms_gaugeHamiltonian hD plaq g2 β matter bM).exists_finite_cutoff
      (finite_spinEnergy_le hg) (gaugeHamiltonian_mem_physical hD plaq g2 β matter)
      (sum_spinLoopTerm_mem_physical hD plaq β matter)) (k := k) (m := m) (n := N)
    (fun x hx ↦ by
      have h2 := cutoffEnd_maxSpin_mem_physical hD matter bM N x hx
      rwa [LinearMap.congr_fun (cutoffEnd_congr fun q ↦ maxSpin_le_iff) x] at h2)
    hne fun j hj ↦ by
      have := hm j hj
      change 0 < spinCost g2 (4 * |β| * d) (t - E₀) j at this
      rw [← hcost] at this
      linarith
  have h2 : minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter) k = t := rfl
  rw [h2] at h1
  simp only [hcost] at h1
  rw [truncatedStates_eq_forall bM]
  exact h1 hN

omit hg hplaq hd in
/-- **A cutoff that grows like `log |E| / log log |E|` suffices** for `SU(2)`, at every coupling.
For given `g² > 0`, `β`, `d`, a bound `B` on the excitation energy and `ε > 0` there is an `N₀` such
that on every finite lattice with at least `N₀` links, at most `d` plaquettes at a link and any
static charges, for every cutoff `j_e ≤ N/2` with `N ≥ log |E| / log log |E|`: every eigenvalue
`μ_k ≤ E₀ + B` on the gauge-invariant states satisfies `μ_k(N) ≤ μ_k + ε`. -/
theorem exists_card_cutoff_le {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ}
    (hD : ∀ g, (D g).det = 1) {g2 : ℝ} (hg : 0 < g2) (β : ℝ) (d : ℕ) {B ε : ℝ} (hB : 0 ≤ B)
    (hε : 0 < ε) :
    ∃ N₀ : ℝ, ∀ (V : Type u) (E : Type v) (P : Type w') [Fintype V] [DecidableEq V] [Fintype E]
      [DecidableEq E] [Fintype P] (Λ : Lattice V E) (plaq : P → Σ x : V, Λ.Path x x)
      (MM : V → Type x) [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] (κM : V → Type y)
      [∀ v, Finite (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
      (matter : ∀ v, Matter D (Module.End ℂ (MM v))),
      (∀ p, (plaq p).2.linkList.Nodup) →
      (∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d) →
      N₀ ≤ Fintype.card E →
      ∀ N : ℕ, log (Fintype.card E) / log (log (Fintype.card E)) ≤ N →
        let b := productBasis bM fun _ : E ↦ linkBasis
        let H := gaugeHamiltonian (normCoupling D hD) Λ plaq g2 β matter
        let S := spinStates hD Λ matter
        ∀ k, (minMaxBoundsOn b H S k).Nonempty →
          minMaxValueOn b H S k ≤ leastEnergy hD plaq g2 β matter bM + B →
          minMaxValueOn b H (S ⊓ truncatedStates E MM N) k ≤ minMaxValueOn b H S k + ε := by
  have hA : 0 < g2 / 8 := by positivity
  have hgrow : ∀ᶠ j : ℕ in atTop, g2 / 8 * ((j : ℝ) + 1) + B ≤
      excludedEnergy g2 j - 2 * (4 * |β| * d) := by
    have h1 : Tendsto (fun j : ℕ ↦ g2 / 8 * (j : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hA
    filter_upwards [h1.eventually_ge_atTop (B + 2 * (4 * |β| * d))] with j hj
    have h2 : (0 : ℝ) ≤ j := j.cast_nonneg
    unfold excludedEnergy
    nlinarith [mul_nonneg hA.le (mul_nonneg h2 h2)]
  obtain ⟨m, hm, h⟩ := exists_eventually_cutoffError_le (χ := 4 * |β| * d) (by positivity) hB hA
    hgrow hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  refine ⟨N₀, fun V E P _ _ _ _ _ Λ plaq MM _ _ κM _ bM matter hplaq hd hN N hn k hne h2 ↦ ?_⟩
  have h1 : leastEnergy hD plaq g2 β matter bM ≤ _ :=
    le_csInf hne fun e he ↦ le_of_mem_minMaxBoundsOn_of_forall (leastEnergy_mul_le hg.le) he
  obtain ⟨h3, -, h4⟩ := hN₀ _ hN N hn _ (sub_nonneg.2 h1) (sub_le_iff_le_add'.2 h2)
  refine (minMaxValueOn_truncated_le_card hg hplaq hd (m := m) hne (fun j hj ↦ ?_) h3).trans
    (add_le_add_right h4 _)
  have := hm j (Finset.mem_Ico.1 hj).1
  have h5 := sub_le_iff_le_add'.2 h2
  rw [spinCost]
  exact sub_pos.2 (h5.trans_lt this)

end Untruncated

end SU2Lattice

end LGT

end
