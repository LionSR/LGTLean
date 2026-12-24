/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LGTLean.Models.SU2Lattice.UntruncatedSpectrum
import LGTLean.Rep.CutoffPhysical

/-!
# The spin cutoff of `SU(2)` lattice gauge theory: convergence of the spectrum

The truncated `SU(2)` theory keeps the states with `j_e ≤ N/2` on every link
(`LGT.SU2Lattice.Untruncated.truncatedStates`). This file compares the spectrum of the
Kogut–Susskind Hamiltonian `H = (g²/2) Σ_e j_e (j_e + 1) + β Σ_p (Tr U_p + Tr U_p†)` on the
gauge-invariant states with this cutoff and without it, for every `g² > 0` and `β` and with
arbitrary matter that does not enter `H`, in particular with static charges.

With `v = 4 |β| |P|`, a bound on the magnetic term, and `μ_k`, `μ_k(N)` the min–max values, which
are the eigenvalues in increasing order
(`LGT.SU2Lattice.Untruncated.exists_hilbertBasis_minMaxValueOn_physical`):

* `minMaxValueOn_truncated_anti`, `minMaxValueOn_le_truncated`: `μ_k(N)` decreases in `N` and is at
  least `μ_k`;
* `tendsto_minMaxValueOn_truncated`, `tendsto_gap_truncated`: `μ_k(N) → μ_k`, and the gap converges;
* `minMaxValueOn_truncated_le`: `μ_k(N) ≤ μ_k + v² / (ε_N - v - μ_k)` with
  `ε_N = (g²/2) J (J + 1)`, `J = (N + 1)/2` the least energy that the cutoff removes;
* `minMaxValueOn_truncated_le_prod`: `μ_k(N) ≤ μ_k + (v ∏_{m ≤ j < N} v / Δ_j)² / Δ_N`,
  `Δ_j = ε_j - v - μ_k`, for closed paths that use no link twice;
* `tendsto_pow_mul_gap_truncated`: in that case the gap converges faster than every geometric
  sequence;
* `vacuum_add_girth_le_truncated`, `vacuum_add_dist_le_truncated_static`: at strong coupling the
  mass gap and linear confinement hold with the same constants at every cutoff;
* `hypercubic_gap_truncated`: all of this on the hypercubic torus.

The constants `v` and `μ_k` are extensive, so the number `N` that these estimates require for a
given error grows with the lattice; the constants at strong coupling do not.
-/

open ManyBody Filter
open scoped TensorProduct Matrix Topology

noncomputable section

namespace LGT

theorem Lattice.Path.links_eq_toFinset_linkList {V E : Type*} [DecidableEq E] {Λ : Lattice V E} :
    ∀ {x y : V} (p : Λ.Path x y), p.links = p.linkList.toFinset
  | _, _, .nil _ => by simp [Lattice.Path.links]
  | _, _, .forward e p => by
    simp [Lattice.Path.links, Lattice.Path.links_eq_toFinset_linkList p]
  | _, _, .backward e p => by
    simp [Lattice.Path.links, Lattice.Path.links_eq_toFinset_linkList p]

/-- A path with as many different links as steps uses no link twice. -/
theorem Lattice.Path.nodup_linkList_of_card {V E : Type*} [DecidableEq E] {Λ : Lattice V E}
    {x y : V} {p : Λ.Path x y} (hp : p.links.card = p.length) : p.linkList.Nodup := by
  rw [Lattice.Path.links_eq_toFinset_linkList, ← p.length_linkList] at hp
  exact Multiset.toFinset_card_eq_card_iff_nodup.1 hp

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ g, (D g).det = 1)
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P]
  {Λ : Lattice V E} (plaq : P → Σ x : V, Λ.Path x x) (g2 β : ℝ)
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  (matter : ∀ v, Matter D (Module.End ℂ (MM v)))
  {κM : V → Type*} (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))

/-! ### The cutoff in terms of the largest spin -/

/-- Twice the largest spin of a link. -/
def maxSpin (q : (∀ v, κM v) × (E → LinkLabel)) : ℕ :=
  Finset.univ.sup fun e ↦ (q.2 e).1

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem maxSpin_le_iff {q : (∀ v, κM v) × (E → LinkLabel)} {N : ℕ} :
    maxSpin q ≤ N ↔ ∀ e, (q.2 e).1 ≤ N := by
  simp [maxSpin, Finset.sup_le_iff]

omit [DecidableEq V] [Fintype V] in
theorem truncatedStates_eq_cutoffSpan [Finite V] (N : ℕ) : truncatedStates E MM N =
    cutoffSpan (productBasis bM fun _ : E ↦ linkBasis) fun q ↦ maxSpin q ≤ N := by
  ext x
  rw [mem_truncatedStates_iff bM, mem_cutoffSpan]
  exact ⟨fun h q hq ↦ maxSpin_le_iff.2 (h q.1 q.2 hq),
    fun h m k hk ↦ maxSpin_le_iff.1 (h (m, k) hk)⟩

/-- The least electric energy of a link of spin greater than `N/2`:
`(g²/2) J (J + 1)` with `J = (N + 1)/2`. -/
def excludedEnergy (N : ℕ) : ℝ :=
  g2 / 2 * (((N : ℝ) + 1) / 2 * (((N : ℝ) + 1) / 2 + 1))

variable {g2} in
theorem excludedEnergy_mono (hg : 0 ≤ g2) : Monotone (excludedEnergy g2) := fun m n h ↦ by
  have : (m : ℝ) ≤ n := by exact_mod_cast h
  unfold excludedEnergy
  gcongr

variable {g2} in
theorem tendsto_excludedEnergy (hg : 0 < g2) : Tendsto (excludedEnergy g2) atTop atTop := by
  refine tendsto_atTop_mono (f := fun N : ℕ ↦ g2 / 8 * (N : ℝ)) (fun N ↦ ?_)
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  have : (0 : ℝ) ≤ N := N.cast_nonneg
  unfold excludedEnergy
  nlinarith [mul_nonneg hg.le this, mul_nonneg hg.le (mul_nonneg this this)]

variable {g2} in
omit [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem excludedEnergy_le (hg : 0 ≤ g2) {N : ℕ} {q : (∀ v, κM v) × (E → LinkLabel)}
    (h : N < maxSpin q) : excludedEnergy g2 N ≤ ∑ e, spinEnergy g2 (q.2 e) := by
  obtain ⟨e, -, he⟩ := (Finset.lt_sup_iff (f := fun e ↦ (q.2 e).1)).1 h
  have h1 : (N : ℝ) + 1 ≤ (q.2 e).1 := by exact_mod_cast he
  refine le_trans ?_ (Finset.single_le_sum (f := fun e ↦ spinEnergy g2 (q.2 e))
    (fun e _ ↦ by unfold spinEnergy; positivity) (Finset.mem_univ e))
  unfold excludedEnergy spinEnergy
  gcongr

/-- The projection onto the truncated states preserves the gauge-invariant states. -/
theorem cutoffEnd_maxSpin_mem_physical (N : ℕ) : ∀ x ∈ spinStates hD Λ matter,
    cutoffEnd (productBasis bM fun _ : E ↦ linkBasis) (fun q ↦ maxSpin q ≤ N) x ∈
      spinStates hD Λ matter := fun x hx ↦ by
  classical
  have h := GaugeSystem.cutoffEnd_mem_physical Λ (fun _ : E ↦ (normCoupling D hD).gaugeLink) matter
    bM (fun _ ↦ linkBasis) (A := fun _ ↦ LGT.RepBasis.electric fun k : ℕ ↦ (k : ℂ))
    (fun _ ↦ RepBasis.electric_mem_invariants (normCoupling D hD) _)
    (ev := fun _ k ↦ (k.1 : ℝ)) (fun _ k ↦ by rw [electric_linkBasis]; simp)
    (fun _ t ↦ t ≤ N) x hx
  have h1 : ∀ q : (∀ v, κM v) × (E → LinkLabel),
      (∀ e, ((q.2 e).1 : ℝ) ≤ N) ↔ maxSpin q ≤ N := fun q ↦ by
    simp only [maxSpin_le_iff, Nat.cast_le]
  rwa [LinearMap.congr_fun (cutoffEnd_congr h1) x] at h

theorem sum_spinLoopTerm_norm : ∑ _p : P, |β| * (2 + 2) = 4 * |β| * Fintype.card P := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

omit [Fintype V] in
/-- **A Wilson loop raises the largest spin by at most `1/2`**, if it uses no link twice. -/
theorem raisesBy_wilsonLoop_maxSpin [Finite V] {x : V} {p : Λ.Path x x} (hp : p.linkList.Nodup) :
    RaisesBy (productBasis bM fun _ : E ↦ linkBasis) maxSpin 1
      ((spinSystem hD Λ matter).wilsonLoop p) := fun k j hj ↦ by
  have hf : (spinSystem hD Λ matter).IsFluxHeight (productBasis bM fun _ : E ↦ linkBasis)
      fun e q ↦ (q.2 e).1 :=
    GaugeSystem.isFluxHeight_tensor Λ _ _ _ _ (f := fun _ ↦ Sigma.fst)
      (fun _ _ _ ↦ raisesBy_blockOp hD _ _) fun _ _ _ ↦ raisesBy_blockOp hD _ _
  exact maxSpin_le_iff.2 fun e ↦ (((hf.raisesBy_wilsonLoop e p).mono
    (List.nodup_iff_count_le_one.1 hp e)) k j hj).trans
      (Nat.add_le_add_right (maxSpin_le_iff.1 le_rfl e) 1)

omit [Fintype V] [Fintype P] in
/-- **Twice the largest spin is a height** for closed paths that use no link twice. -/
theorem isHeight_maxSpin [Finite V] [Fintype P] (hplaq : ∀ p, (plaq p).2.linkList.Nodup) :
    IsHeight (productBasis bM fun _ : E ↦ linkBasis) (spinLoopTerm hD plaq β matter) maxSpin
      Finset.univ where
  le_of_notMem p hp := absurd (Finset.mem_univ p) hp
  le_of_mem p _ := ((raisesBy_wilsonLoop_maxSpin hD matter bM (hplaq p)).add
    (raisesBy_wilsonLoop_maxSpin hD matter bM (by
      rw [Lattice.Path.linkList_reverse]; exact List.nodup_reverse.2 (hplaq p)))).smul _

/-! ### Monotonicity, convergence and the error -/

section Convergence

variable {hD plaq g2 β matter bM}

local notation "𝓗" => gaugeHamiltonian (normCoupling D hD) Λ plaq g2 β matter

local notation "𝔟" => productBasis bM fun _ : E ↦ linkBasis

theorem bddBelow_minMaxBoundsOn_of_nonneg (hg : 0 ≤ g2)
    (L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1))))
    (k : ℕ) : BddBelow (minMaxBoundsOn 𝔟 𝓗 L k) :=
  (isDiagonalAddTerms_gaugeHamiltonian hD plaq g2 β matter bM).bddBelow_minMaxBoundsOn (m := 0)
    (fun q ↦ Finset.sum_nonneg fun e _ ↦ by unfold spinEnergy; positivity) L k

/-- **The truncated eigenvalues are at least the eigenvalues.** -/
theorem minMaxValueOn_le_truncated (hg : 0 ≤ g2) {N k : ℕ}
    (hne : (minMaxBoundsOn 𝔟 𝓗 (spinStates hD Λ matter ⊓ truncatedStates E MM N) k).Nonempty) :
    minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter) k ≤
      minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter ⊓ truncatedStates E MM N) k :=
  minMaxValueOn_anti inf_le_left (bddBelow_minMaxBoundsOn_of_nonneg hg _ k) hne

/-- **The truncated eigenvalues decrease when the cutoff is raised.** -/
theorem minMaxValueOn_truncated_anti (hg : 0 ≤ g2) {N N' k : ℕ} (hN : N ≤ N')
    (hne : (minMaxBoundsOn 𝔟 𝓗 (spinStates hD Λ matter ⊓ truncatedStates E MM N) k).Nonempty) :
    minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter ⊓ truncatedStates E MM N') k ≤
      minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter ⊓ truncatedStates E MM N) k := by
  refine minMaxValueOn_anti (inf_le_inf_left _ ?_) (bddBelow_minMaxBoundsOn_of_nonneg hg _ k) hne
  rw [truncatedStates_eq_cutoffSpan bM, truncatedStates_eq_cutoffSpan bM]
  exact cutoffSpan_mono fun _ h ↦ h.trans hN

variable (hD plaq β matter bM) in
/-- **The spectrum of the truncated `SU(2)` theory converges to that of the theory with all spins**,
at every coupling, on the gauge-invariant states with any static charges. -/
theorem tendsto_minMaxValueOn_truncated (hg : 0 ≤ g2) (k : ℕ) :
    Tendsto (fun N ↦ minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter ⊓ truncatedStates E MM N) k) atTop
      (𝓝 (minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter) k)) := by
  simp only [truncatedStates_eq_cutoffSpan bM]
  exact tendsto_minMaxValueOn_cutoff (bddBelow_minMaxBoundsOn_of_nonneg hg _ k)
    fun q ↦ eventually_ge_atTop (maxSpin q)

variable (hD plaq β matter bM) in
/-- **The gap of the truncated `SU(2)` theory converges to the gap of the theory with all spins**,
at every coupling. -/
theorem tendsto_gap_truncated (hg : 0 ≤ g2) :
    Tendsto (fun N ↦
        minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter ⊓ truncatedStates E MM N) 1 -
          minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter ⊓ truncatedStates E MM N) 0) atTop
      (𝓝 (minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter) 1 -
        minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter) 0)) :=
  (tendsto_minMaxValueOn_truncated hD plaq β matter bM hg 1).sub
    (tendsto_minMaxValueOn_truncated hD plaq β matter bM hg 0)

/-- **The error of the spin cutoff**: with `v = 4 |β| |P|` and `ε_N = (g²/2) J (J + 1)`,
`J = (N + 1)/2`, if `ε_N > v + μ_k`, the `k`-th eigenvalue at the cutoff `j ≤ N/2` is at most
`μ_k + v² / (ε_N - v - μ_k)`. -/
theorem minMaxValueOn_truncated_le (hg : 0 ≤ g2) {N k : ℕ}
    (hne : (minMaxBoundsOn 𝔟 𝓗 (spinStates hD Λ matter) k).Nonempty)
    (hN : 4 * |β| * Fintype.card P + minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter) k <
      excludedEnergy g2 N) :
    minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter ⊓ truncatedStates E MM N) k ≤
      minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter) k + (4 * |β| * Fintype.card P) ^ 2 /
        (excludedEnergy g2 N - 4 * |β| * Fintype.card P -
          minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter) k) := by
  have key := (isDiagonalAddTerms_gaugeHamiltonian hD plaq g2 β matter bM).minMaxValueOn_cutoff_le
    (m := 0) (fun q ↦ Finset.sum_nonneg fun e _ ↦ by unfold spinEnergy; positivity)
    (p := fun q ↦ maxSpin q ≤ N) (fun q hq ↦ excludedEnergy_le hg (not_le.1 hq))
    (cutoffEnd_maxSpin_mem_physical hD matter bM N) hne
  rw [sum_spinLoopTerm_norm, ← truncatedStates_eq_cutoffSpan] at key
  exact key hN

/-- **The improved error of the spin cutoff.** For closed paths that use no link twice, with
`v = 4 |β| |P|` and `Δ_j = ε_j - v - μ_k`, the `k`-th eigenvalue at the cutoff `N` is at most
`μ_k + (v ∏_{m ≤ j < N} v / Δ_j)² / Δ_N`, for every `m ≤ N` with `ε_m > 2 v + μ_k`. -/
theorem minMaxValueOn_truncated_le_prod [∀ v, Finite (κM v)] (hg : 0 < g2)
    (hplaq : ∀ p, (plaq p).2.linkList.Nodup) {m N k : ℕ} (hmN : m ≤ N)
    (hne : (minMaxBoundsOn 𝔟 𝓗 (spinStates hD Λ matter) k).Nonempty)
    (hm : 2 * (4 * |β| * Fintype.card P) + minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter) k <
      excludedEnergy g2 m) :
    let v := 4 * |β| * Fintype.card P
    let μ := minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter) k
    let Δ := fun j ↦ excludedEnergy g2 j - v - μ
    minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter ⊓ truncatedStates E MM N) k ≤
      μ + (v * ∏ j ∈ Finset.Ico m N, v / Δ j) ^ 2 / Δ N := by
  intro v μ Δ
  have key := (isDiagonalAddTerms_gaugeHamiltonian hD plaq g2 β matter bM)
    |>.minMaxValueOn_cutoff_le_prod (isHeight_maxSpin hD plaq β matter bM hplaq)
    (finite_spinEnergy_le hg) (gaugeHamiltonian_mem_physical hD plaq g2 β matter)
    (sum_spinLoopTerm_mem_physical hD plaq β matter) (fun _ _ ↦ excludedEnergy_le hg.le) hmN
    (cutoffEnd_maxSpin_mem_physical hD matter bM N) hne
  rw [sum_spinLoopTerm_norm, ← truncatedStates_eq_cutoffSpan] at key
  exact key fun j hj ↦ lt_of_eq_of_lt (by ring)
    (hm.trans_le (excludedEnergy_mono hg.le (Finset.mem_Icc.1 hj).1))

/-- **The gap of the truncated `SU(2)` theory converges faster than every geometric sequence** in
the cutoff, at every coupling, for closed paths that use no link twice. -/
theorem tendsto_pow_mul_gap_truncated [∀ v, Finite (κM v)] (hg : 0 < g2)
    (hplaq : ∀ p, (plaq p).2.linkList.Nodup) (ρ : ℝ) :
    Tendsto (fun N : ℕ ↦ ρ ^ N *
      ((minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter ⊓ truncatedStates E MM N) 1 -
          minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter ⊓ truncatedStates E MM N) 0) -
        (minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter) 1 -
          minMaxValueOn 𝔟 𝓗 (spinStates hD Λ matter) 0))) atTop (𝓝 0) := by
  simp only [truncatedStates_eq_cutoffSpan bM]
  exact (isDiagonalAddTerms_gaugeHamiltonian hD plaq g2 β matter bM).tendsto_pow_mul_gap_sub
    (isHeight_maxSpin hD plaq β matter bM hplaq)
    (finite_spinEnergy_le hg) (gaugeHamiltonian_mem_physical hD plaq g2 β matter)
    (sum_spinLoopTerm_mem_physical hD plaq β matter) (fun _ _ ↦ excludedEnergy_le hg.le)
    (tendsto_excludedEnergy hg) (cutoffEnd_maxSpin_mem_physical hD matter bM) 0 1 ρ

end Convergence

/-! ### Strong coupling at every cutoff -/

section Eigenvectors

variable {plaq g2 β matter bM}

/-- **Eigenvectors from a Rayleigh bound at a cutoff**:
`LGT.SU2Lattice.Untruncated.exists_eigenvectors_of_mem_minMaxBoundsOn` at a given cutoff. -/
theorem exists_eigenvectors_of_mem_minMaxBoundsOn_truncated [∀ v, Finite (κM v)] {N : ℕ}
    {L : Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, RepBasis.Space fun k : ℕ ↦ Fin (k + 1)))}
    (hL : ∀ Φ, (configState E N).lTensor (⨂[ℂ] v, MM v) Φ ∈ L →
      (configState E N).lTensor (⨂[ℂ] v, MM v)
        ((compressedHamiltonian hD N plaq g2 β).mulVecLin.lTensor (⨂[ℂ] v, MM v) Φ) ∈ L)
    {n : ℕ} {e : ℝ} (he : e ∈ minMaxBoundsOn (productBasis bM fun _ : E ↦ linkBasis)
      (gaugeHamiltonian (normCoupling D hD) Λ plaq g2 β matter) (L ⊓ truncatedStates E MM N) n) :
    ∃ Φ : Fin (n + 1) → (⨂[ℂ] v, MM v) ⊗[ℂ] (Config (fun _ : E ↦ TruncatedLabel N) → ℂ),
      LinearIndependent ℂ Φ ∧ ∀ i, (configState E N).lTensor (⨂[ℂ] v, MM v) (Φ i) ∈ L ∧
        ∃ t : ℝ, (compressedHamiltonian hD N plaq g2 β).mulVecLin.lTensor (⨂[ℂ] v, MM v) (Φ i) =
          (t : ℂ) • Φ i ∧ t ≤ e := by
  obtain ⟨W, hWL, hW, hb⟩ := he
  have h := mem_minMaxBoundsOn_of_le_range
    (lTensor_injective_of_injective (configState_injective N))
    (basisInner_lTensor_configEmb_configEmb (fun _ : E ↦ linkBasis)
      (fun _ ↦ TruncatedLabel.toLabel_injective) (Basis.piTensorProduct bM))
    (basisInner_gaugeHamiltonian hD N plaq g2 β matter bM)
    (hWL.trans inf_le_left) hW (hWL.trans inf_le_right) hb
  exact ManyBody.exists_eigenvectors_of_mem_minMaxBoundsOn
    (isAdjoint_lTensor_mulVecLin (Basis.piTensorProduct bM)
      ((isLoopFamily_normCoupling hD N).isHermitian plaq g2 β))
    (fun Φ ↦ hL Φ) h

end Eigenvectors

section Pure

variable {plaq g2 β}

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem sum_spinEnergy_eq_zero_iff (hg : 0 < g2) {q : (∀ v, κM v) × (E → LinkLabel)} :
    ∑ e, spinEnergy g2 (q.2 e) = 0 ↔ maxSpin q ≤ 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ by unfold spinEnergy; positivity, maxSpin_le_iff]
  refine ⟨fun h e ↦ ?_, fun h e _ ↦ ?_⟩
  · by_contra h1
    have h2 : (0 : ℝ) < (q.2 e).1 := by exact_mod_cast Nat.pos_of_ne_zero fun h ↦ h1 h.le
    have h3 := h e (Finset.mem_univ e)
    have h4 : 0 < spinEnergy g2 (q.2 e) := by unfold spinEnergy; positivity
    exact h4.ne' h3
  · simp [spinEnergy, Nat.le_zero.1 (h e)]

/-- The energy of the dressed vacuum at a cutoff `N` is a Rayleigh bound at this cutoff. -/
theorem IsGaugeDressing.minMaxValueOn_truncated_le {N : ℕ} {δ E₁ : ℝ} {S : (ConfigMatrix E N)ˣ}
    (hS : IsGaugeDressing D hD Λ N (compressedHamiltonian hD N plaq g2 β) δ S E₁) (hg : 0 ≤ g2) :
    minMaxValueOn (pureBasis V E) (pureHamiltonian (normCoupling D hD) Λ plaq g2 β)
      ((pureTheory D hD Λ).physical ⊓ pureTruncatedStates V E N) 0 ≤ E₁ := by
  refine csInf_le (bddBelow_minMaxBoundsOn_of_nonneg hg _ 0)
    (mem_minMaxBoundsOn_zero (Submodule.mem_inf.2
      ⟨hS.dressed_mem_physical (normCoupling D hD), LinearMap.mem_range_self _ _⟩)
      (fun h ↦ ?_) ?_)
  · rw [LinearMap.lTensor_tmul, ← TensorProduct.tmul_zero (⨂[ℂ] _ : E, _) (noMatter V)] at h
    exact hS.dressed_ne_zero (configState_injective N
      ((tmul_right_injective_of_ne_zero noMatter_ne_zero h).trans (map_zero _).symm))
  · refine (basisInner_gaugeHamiltonian hD N plaq g2 β _
      (fun _ : V ↦ Finsupp.basisSingleOne (ι := Unit)) _ _).trans ?_
    rw [LinearMap.lTensor_tmul, Matrix.mulVecLin_apply, hS.mulVec_eq, TensorProduct.tmul_smul,
      map_smul, smul_eq_mul]
    exact congrArg (_ * ·) (basisInner_lTensor_configEmb_configEmb (fun _ : E ↦ linkBasis)
      (fun _ ↦ TruncatedLabel.toLabel_injective)
      (Basis.piTensorProduct fun _ : V ↦ Finsupp.basisSingleOne (ι := Unit)) _ _).symm

/-- For a cutoff that contains the spin `1/2` there are two independent gauge-invariant states: the
vacuum and a Wilson loop on it. -/
theorem minMaxBoundsOn_truncated_one_nonempty {N : ℕ} (hN : 1 ≤ N) {x : V} (p : Λ.Path x x)
    (hp : p.links.card = p.length) (hp0 : p.length ≠ 0) :
    (minMaxBoundsOn (pureBasis V E) (pureHamiltonian (normCoupling D hD) Λ plaq g2 β)
      ((pureTheory D hD Λ).physical ⊓ pureTruncatedStates V E N) 1).Nonempty := by
  have hloop := pure_wilsonLoop_vacuum_ne_zero D hD Λ p hp
  have hvac : pureVacuum V E ≠ 0 := fun h ↦ hloop (by rw [h, map_zero])
  have hind : LinearIndependent ℂ
      ![pureVacuum V E, (pureTheory D hD Λ).wilsonLoop p (pureVacuum V E)] := by
    refine (LinearIndependent.pair_iff' hvac).mpr fun a ha ↦ hloop ?_
    have h1 := pure_electric_wilsonLoop_vacuum D hD Λ (1 : ℂ) p hp
    rw [← ha, map_smul, pure_electric_vacuum, smul_zero, ha] at h1
    refine (smul_eq_zero.mp h1.symm).resolve_left ?_
    exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hp0)
  -- the vacuum has no flux, since it has no electric energy
  have hv0 : pureVacuum V E ∈ cutoffSpan (pureBasis V E) fun q ↦ maxSpin q ≤ 0 := by
    refine mem_cutoffSpan.2 fun q hq ↦ ?_
    have h1 := (isDiagonalAddTerms_gaugeHamiltonian (Λ := Λ) hD (fun p : Empty ↦ p.elim) 1 0
      (fun _ : V ↦ Matter.trivial D (Module.End ℂ (Unit →₀ ℂ)))
      fun _ : V ↦ Finsupp.basisSingleOne (ι := Unit)).repr_apply (pureVacuum V E) q
    have h2 : gaugeHamiltonian (normCoupling D hD) Λ (fun p : Empty ↦ p.elim) 1 0
        (fun _ : V ↦ Matter.trivial D (Module.End ℂ (Unit →₀ ℂ))) (pureVacuum V E) = 0 := by
      rw [gaugeHamiltonian_eq, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact pure_electric_vacuum D hD Λ _
    rw [h2, map_zero, Finset.univ_eq_empty (α := Empty), Finset.sum_empty,
      LinearMap.zero_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply, add_zero] at h1
    exact (sum_spinEnergy_eq_zero_iff one_pos).1 (Complex.ofReal_eq_zero.1
      ((mul_eq_zero.1 h1.symm).resolve_right hq))
  rw [pureTruncatedStates,
    truncatedStates_eq_cutoffSpan fun _ : V ↦ Finsupp.basisSingleOne (ι := Unit)]
  refine minMaxBoundsOn_nonempty (W := Submodule.span ℂ (Set.range
    ![pureVacuum V E, (pureTheory D hD Λ).wilsonLoop p (pureVacuum V E)])) ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨pureVacuum_mem_physical D hD Λ, cutoffSpan_mono (fun _ h ↦ h.trans N.zero_le) hv0⟩
    · refine ⟨pure_wilsonLoop_vacuum_mem_physical D hD Λ p, map_mem_cutoffSpan
        (fun k hk j hj ↦ ?_) hv0⟩
      have := raisesBy_wilsonLoop_maxSpin hD
        (fun _ : V ↦ Matter.trivial D (Module.End ℂ (Unit →₀ ℂ)))
        (fun _ : V ↦ Finsupp.basisSingleOne (ι := Unit))
        (Lattice.Path.nodup_linkList_of_card hp) k j hj
      omega
  · rw [finrank_span_eq_card hind, Fintype.card_fin]

variable {k d : ℕ} (hg : 0 < g2) (h0 : ∀ p, (plaq p).2.length ≠ 0)
  (hk : ∀ p, (plaq p).2.length ≤ k) (hk1 : 1 ≤ k)
  (hd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d)
  (hstrong : 4 * Real.exp 1 * |β| * (5 / 2) ^ k * d * (k + 1) ≤ g2 / 2 * (3 / 4))

include hg h0 hk hk1 hd hstrong

/-- **The mass gap at strong coupling at every cutoff**: for `N ≥ 1`, the second min–max value on
the gauge-invariant states with `j_e ≤ N/2` exceeds the first by at least `δ·girth(Λ)`, with the
constant `δ = (3/8) g² - 4 e |β| (5/2)^k d` of the theory with all spins. -/
theorem vacuum_add_girth_le_truncated
    (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M) {N : ℕ} (hN : 1 ≤ N) {x : V}
    (p : Λ.Path x x) (hp : p.links.card = p.length) (hp0 : p.length ≠ 0) :
    minMaxValueOn (pureBasis V E) (pureHamiltonian (normCoupling D hD) Λ plaq g2 β)
        ((pureTheory D hD Λ).physical ⊓ pureTruncatedStates V E N) 0 +
        linkGap g2 β k d * Λ.girth ≤
      minMaxValueOn (pureBasis V E) (pureHamiltonian (normCoupling D hD) Λ plaq g2 β)
        ((pureTheory D hD Λ).physical ⊓ pureTruncatedStates V E N) 1 := by
  refine le_csInf (minMaxBoundsOn_truncated_one_nonempty hD hN p hp hp0) fun e he ↦ ?_
  obtain ⟨Φ, hΦ, h⟩ := exists_eigenvectors_of_mem_minMaxBoundsOn_truncated hD
    (fun Φ ↦ compressedHamiltonian_mem_physical hD N Φ) he
  obtain ⟨S, E₁, hS, -⟩ := exists_isGaugeDressing_compressedHamiltonian hD hg h0 hk hk1 hd
    hstrong N
  have hE := hS.minMaxValueOn_truncated_le hD hg.le
  have key := add_le_of_linearIndependent_pair (E₁ := E₁) (Δ := linkGap g2 β k d * Λ.girth) hΦ
    (fun i ↦ by
      obtain ⟨hphys, t, ht, hte⟩ := h i
      exact ⟨t, ht, hte, hS.eq_or_girth_le _ hSU hphys (hΦ.ne_zero i) ht⟩)
    fun _ ↦ hS.exists_eq_smul
  linarith

/-- **Linear confinement at strong coupling at every cutoff**: with a static charge of half-integer
spin at `x` and charges of integer spin at the vertices other than `x` and `y`, the lowest energy of
the gauge-invariant states with `j_e ≤ N/2` exceeds that of the pure theory with the same cutoff by
at least `δ R`, if every path from `x` to `y` has at least `R` links and there is such a state. -/
theorem vacuum_add_dist_le_truncated_static
    (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M) {q : V → ℕ} {x y : V}
    (hx : Odd (q x)) (hv : ∀ v, v ≠ x → v ≠ y → Even (q v)) {R : ℕ}
    (hR : ∀ p : Λ.Path x y, R ≤ p.length) {κM : V → Type*} [∀ v, Finite (κM v)]
    (bM : ∀ v, Module.Basis (κM v) ℂ (Fin (q v + 1) → ℂ)) {N : ℕ}
    (hne : (staticSystem D (normCoupling D hD) Λ q).physical ⊓ staticTruncatedStates E q N ≠ ⊥) :
    minMaxValueOn (pureBasis V E) (pureHamiltonian (normCoupling D hD) Λ plaq g2 β)
        ((pureTheory D hD Λ).physical ⊓ pureTruncatedStates V E N) 0 + linkGap g2 β k d * R ≤
      minMaxValueOn (productBasis bM fun _ : E ↦ linkBasis)
        (staticHamiltonian Λ plaq g2 β (normCoupling D hD) q)
        ((staticSystem D (normCoupling D hD) Λ q).physical ⊓ staticTruncatedStates E q N) 0 := by
  obtain ⟨Ψ, hΨ, hΨ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine le_csInf (minMaxBoundsOn_nonempty ((Submodule.span_singleton_le_iff_mem _ _).mpr hΨ)
    (finrank_span_singleton hΨ0)) fun e he ↦ ?_
  obtain ⟨z, hz⟩ := exists_eq_neg_one hSU
  obtain ⟨Φ, hΦ, h⟩ := exists_eigenvectors_of_mem_minMaxBoundsOn_truncated hD
    (fun Φ ↦ compressedHamiltonian_mem_physical hD N Φ) he
  obtain ⟨S, E₁, hS, -⟩ := exists_isGaugeDressing_compressedHamiltonian hD hg h0 hk hk1 hd
    hstrong N
  have hE := hS.minMaxValueOn_truncated_le hD hg.le
  obtain ⟨hphys, t, ht, hte⟩ := h 0
  have := hS.dist_le _ ((by positivity : 0 ≤ g2 / 2 * (3 / 4) * ((k : ℝ) / (k + 1))).trans
    (le_linkGap hstrong)) hz hx hv hR hphys (hΦ.ne_zero 0) ht
  linarith

end Pure

/-- **Truncated `SU(2)` lattice gauge theory and the theory with all spins on the hypercubic torus**
`(ℤ_L)^n`, `L ≥ 4`, `n ≥ 2`, with `β = -1/(2g²)`. Let `E_k(N)` be the eigenvalues, in increasing
order, of the Kogut–Susskind Hamiltonian of the pure theory on the gauge-invariant states with
`j_e ≤ N/2`, and `E_k` those without a cutoff.

* At every coupling `g ≠ 0`, `E_1(N) - E_0(N)` tends to `E_1 - E_0`, faster than every geometric
  sequence.
* For `g⁴ ≥ (6250/3) e (n - 1)` all these gaps, for every `N ≥ 1`, and the gap without a cutoff are
  at least `4 δ` with `δ = (3/8) g² - (625/4) e (n - 1)/g² ≥ (4/5)(3/8) g²`.

The lattice spacing is fixed; this is not a statement about the continuum theory. -/
theorem hypercubic_gap_truncated {L n : ℕ} [NeZero L] (hL : 4 ≤ L) (hn : 2 ≤ n)
    (hSU : ∀ M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∃ g, D g = M) {g : ℝ} (hg : g ≠ 0) :
    let Λ := hypercubicTorus L n
    let β := -(1 / (2 * g ^ 2))
    let b := pureBasis (Fin n → ZMod L) ((Fin n → ZMod L) × Fin n)
    let H := pureHamiltonian (normCoupling D hD) Λ (hypercubicSquares L n) (g ^ 2) β
    let S := (pureTheory D hD Λ).physical
    let W := fun N ↦ S ⊓ pureTruncatedStates (Fin n → ZMod L) ((Fin n → ZMod L) × Fin n) N
    let gap := minMaxValueOn b H S 1 - minMaxValueOn b H S 0
    let gapN := fun N ↦ minMaxValueOn b H (W N) 1 - minMaxValueOn b H (W N) 0
    Tendsto gapN atTop (𝓝 gap) ∧
      (∀ ρ : ℝ, Tendsto (fun N ↦ ρ ^ N * (gapN N - gap)) atTop (𝓝 0)) ∧
      (6250 / 3 * Real.exp 1 * (n - 1 : ℕ) ≤ g ^ 4 →
        let δ := 3 / 8 * g ^ 2 - 625 / 4 * Real.exp 1 * (n - 1 : ℕ) / g ^ 2
        4 / 5 * (3 / 8 * g ^ 2) ≤ δ ∧ 4 * δ ≤ gap ∧ ∀ N, 1 ≤ N → 4 * δ ≤ gapN N) := by
  intro Λ β b H S W gap gapN
  have : Fact (1 < L) := ⟨by omega⟩
  have hg2 : 0 < g ^ 2 := by positivity
  have hlen : ∀ p, (hypercubicSquares L n p).2.length = 4 := fun p ↦ by
    simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length]
  have hcard : ∀ p, (hypercubicSquares L n p).2.links.card = (hypercubicSquares L n p).2.length :=
    fun p ↦ (card_links_hypercubicSquares p).trans (hlen p).symm
  refine ⟨tendsto_gap_truncated hD _ β _ _ hg2.le, tendsto_pow_mul_gap_truncated hg2 fun p ↦
    Lattice.Path.nodup_linkList_of_card (hcard p), fun hstrong ↦ ?_⟩
  intro δ
  obtain ⟨h1, h2, h3, -⟩ := hypercubic_untruncated_kogutSusskind hD hL hn hSU hg hstrong
  refine ⟨h1, le_sub_iff_add_le'.2 (h2 ▸ h3), fun N hN ↦ le_sub_iff_add_le'.2 ?_⟩
  obtain ⟨hs, hδ⟩ := strongCoupling_kogutSusskind n hg hstrong
  have hs' : 4 * Real.exp 1 * |β| * (5 / 2) ^ 4 * (2 * (n - 1) : ℕ) * ((4 : ℕ) + 1) ≤
      g ^ 2 / 2 * (3 / 4) := by push_cast; linarith
  have hδ' : linkGap (g ^ 2) β 4 (2 * (n - 1)) = δ := by
    refine Eq.trans ?_ hδ
    simp only [linkGap]
    push_cast
    ring
  let p : (Fin n → ZMod L) × {μν : Fin n × Fin n // μν.1 < μν.2} :=
    (0, ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.mpr one_pos⟩)
  have h := vacuum_add_girth_le_truncated hD hg2 (fun p ↦ by rw [hlen]; norm_num)
    (fun p ↦ (hlen p).le) (by norm_num) card_filter_mem_links_hypercubicSquares_le hs' hSU hN
    (hypercubicSquares L n p).2 (hcard p) (by rw [hlen]; norm_num)
  rwa [hδ', girth_hypercubicTorus hL hn, Nat.cast_ofNat, mul_comm δ] at h

end Untruncated

end SU2Lattice

end LGT

end
