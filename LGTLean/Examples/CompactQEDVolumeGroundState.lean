/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDInfiniteVolume
import LGTLean.Examples.CompactQEDPhysicalFluxTail
import LGTLean.Examples.CompactQEDThermodynamicLimit
import LGTLean.Gauge.Sublattice
import LGTLean.Reduction.FiniteVolume
import LGTLean.Reduction.GroundStateExistence

/-!
# Compact QED: the ground states of finite volumes in an infinite lattice

Let `Λ` be a lattice, possibly infinite, and for a finite set `F` of plaquettes let

`H_F = (g²/2) Σ_e l_e² - (1/(2g²)) Σ_{p ∈ F} (U_p + U_p†)`

on `ℓ²(E →₀ ℤ)`, `g ≠ 0`. The ground states of `H_F` are those of compact QED on the finite lattice
of the links of the plaquettes in `F`, with no flux on the other links
(`LGT.FluxTail.IsFinsuppFluxSystem.exists_eq_extendZero`). So the known results for finite lattices
give, with constants that do not depend on `F`:

* `H_F` has a normalized ground state with no static charges, `div l = 0` for every configuration
  `l` in its support (`LGT.CompactQED.exists_isVolumeGroundState`);
* if every link lies in at most `n` plaquettes and every plaquette passes a link at most once, then
  in every normalized ground state of `H_F` and for every link `e` the mean of `l_e²` is at most
  `√n / (2g²)` (`LGT.CompactQED.IsVolumeGroundState.tsum_sq_flux_le`) and
  `P(|l_e| ≥ m) ≤ 2 (e √n / (g² m))^{4m}` for `m ≥ √n / g²`
  (`LGT.CompactQED.IsVolumeGroundState.norm_cut_flux_sq_le`).

Source of the Hamiltonian: arXiv:1503.02312, `eq:abKS` (line 726). The theorems are the library's
own.

## Main definitions

* `LGT.CompactQED.IsVolumeGroundState` — the normalized ground states of `H_F`.
* `LGT.CompactQED.IsNeutral` — Gauss' law without static charges on an infinite lattice.

## Main results

* `LGT.CompactQED.exists_isVolumeGroundState` — **existence, with Gauss' law**.
* `LGT.CompactQED.IsVolumeGroundState.tsum_sq_flux_le` — **the mean square of a flux**.
* `LGT.CompactQED.IsVolumeGroundState.norm_cut_flux_sq_le` — **the tail of a flux**.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace CompactQED

open Filter Finset FluxTail ManyBody ManyBody.LocalNet UniformTrotter

variable {V E P : Type*} {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {g : ℝ} {n : ℕ}

variable (plaq g) in
/-- **A normalized ground state of compact QED with the plaquettes of the finite set `F`**, on the
configurations of finite support of a lattice that may be infinite. -/
abbrev IsVolumeGroundState (F : Finset P) (ψ : ℓ²(E →₀ ℤ, ℂ)) : Prop :=
  LGT.IsVolumeGroundState (plaquetteInteraction Λ plaq g) (hopDataFinsupp Λ plaq g).diag F ψ

variable (Λ) in
/-- **Gauss' law without static charges**: `Σ_x α(x) (div l)(x) = 0` for every function `α` on the
vertices and every configuration `l` of the fluxes in the support of the state. For `α` the
indicator function of a vertex this says that the divergence vanishes there. -/
def IsNeutral (ψ : ℓ²(E →₀ ℤ, ℂ)) : Prop :=
  ∀ α : V → ℝ, ∀ l, ψ l ≠ 0 → gaugePhase Λ α l = 0

/-! ### The finite lattice of a set of plaquettes -/

theorem isFinsuppFluxSystem_hopDataFinsupp : IsFinsuppFluxSystem (hopDataFinsupp Λ plaq g)
    (fun z : ℤ ↦ g ^ 2 / 2 * (z : ℝ) ^ 2) ((g ^ 2)⁻¹ / 2) fun p ↦ (plaq p).2.finsuppFlow where
  diag _ := rfl
  perm _ _ := rfl
  coeff _ _ := rfl

section Finite

variable [DecidableEq V] [DecidableEq E]

variable (plaq) in
/-- The links of the plaquettes in `F`. -/
def volumeLinks (F : Finset P) : Finset E :=
  F.biUnion fun p ↦ (plaq p).2.links

omit [DecidableEq V] in
theorem support_finsuppFlow_subset_volumeLinks {F : Finset P} {p : P} (hp : p ∈ F) :
    (plaq p).2.finsuppFlow.support ⊆ volumeLinks plaq F := fun e he ↦ by
  refine subset_biUnion_of_mem (fun p ↦ (plaq p).2.links) hp ?_
  by_contra h
  rw [Finsupp.mem_support_iff, Lattice.Path.coe_finsuppFlow] at he
  exact he ((plaq p).2.flow_eq_zero_of_notMem_links h)

variable (Λ plaq) in
/-- The finite lattice of the links of the plaquettes in `F`. -/
abbrev volumeLattice (F : Finset P) :
    Lattice (Option (Λ.endpoints (volumeLinks plaq F))) (volumeLinks plaq F) :=
  Λ.sublattice (volumeLinks plaq F) (Λ.keepVertices (volumeLinks plaq F))

variable (plaq) in
/-- The plaquettes in `F` as loops in the finite lattice. -/
def volumePlaq (F : Finset P) (p : F) : Σ x, (volumeLattice Λ plaq F).Path x x :=
  ⟨_, (plaq p).2.toSublattice _ (Λ.keepVertices (volumeLinks plaq F))
    (subset_biUnion_of_mem (fun p ↦ (plaq p).2.links) p.2)⟩

theorem flow_volumePlaq (F : Finset P) (p : F) (e : volumeLinks plaq F) :
    (volumePlaq plaq F p).2.flow e = (plaq p).2.finsuppFlow e := by
  rw [Lattice.Path.coe_finsuppFlow]
  exact (plaq p).2.flow_toSublattice _ _ _ e

/-- Compact QED on the finite lattice of `F`, with the shifts of the infinite system. -/
theorem isFluxSystem_volume (F : Finset P) :
    IsFluxSystem (hopData (volumeLattice Λ plaq F) (volumePlaq plaq F) g)
      (fun z : ℤ ↦ g ^ 2 / 2 * (z : ℝ) ^ 2) ((g ^ 2)⁻¹ / 2)
        fun (p : F) (e : volumeLinks plaq F) ↦ (plaq p).2.finsuppFlow e := by
  have h := CompactQED.isFluxSystem (Λ := volumeLattice Λ plaq F) (plaq := volumePlaq plaq F)
    (g := g)
  rwa [show (fun p ↦ (volumePlaq plaq F p).2.flow) =
    fun (p : F) (e : volumeLinks plaq F) ↦ (plaq p).2.finsuppFlow e from
      funext fun p ↦ funext fun e ↦ flow_volumePlaq F p e] at h

/-- A ground state of `H_F` is a ground state of the finite lattice, extended by zero. -/
theorem IsVolumeGroundState.exists_eq_extendZero (hg : g ≠ 0) {F : Finset P} {ψ : ℓ²(E →₀ ℤ, ℂ)}
    (hψ : IsVolumeGroundState plaq g F ψ) :
    ∃ ψ₀ : ℓ²(volumeLinks plaq F → ℤ, ℂ),
      ψ = extendZero (injective_extendLinks (volumeLinks plaq F)) ψ₀ ∧ ‖ψ₀‖ = 1 ∧
        ∀ l, (hopData (volumeLattice Λ plaq F) (volumePlaq plaq F) g).act ψ₀ l =
          (hopData (volumeLattice Λ plaq F) (volumePlaq plaq F) g).groundEnergy Set.univ * ψ₀ l :=
  isFinsuppFluxSystem_hopDataFinsupp.exists_eq_extendZero (isFluxSystem_volume F)
    (fun _ ↦ support_finsuppFlow_subset_volumeLinks) (fun _ ↦ rfl)
    (fun z hz ↦ by have := Int.cast_ne_zero (α := ℝ).2 hz; positivity) (by simp) hψ

/-- A link lies in at most `n` of the plaquettes of the finite lattice. -/
theorem card_filter_volumePlaq_le (hn : ∀ e, {p | e ∈ (plaq p).2.finsuppFlow.support}.encard ≤ n)
    (F : Finset P) (e : volumeLinks plaq F) :
    (univ.filter fun p ↦ (volumePlaq plaq F p).2.flow e ≠ 0).card ≤ n := by
  classical
  rw [← card_map (Function.Embedding.subtype _)]
  have h1 : ((univ.filter fun p ↦ (volumePlaq plaq F p).2.flow e ≠ 0).map
      (Function.Embedding.subtype _) : Set P) ⊆ {p | (e : E) ∈ (plaq p).2.finsuppFlow.support} := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_map.1 (mem_coe.1 hp)
    rw [mem_filter, flow_volumePlaq] at hq
    exact Finsupp.mem_support_iff.2 hq.2
  have h2 := (Set.encard_le_encard h1).trans (hn e)
  rw [Set.encard_coe_eq_coe_finsetCard] at h2
  exact_mod_cast h2

end Finite

/-! ### Existence -/

/-- On a finite lattice the electric energy goes to infinity: finitely many configurations have an
electric energy below any bound. -/
theorem tendsto_diag_hopData {V E P : Type*} [Fintype E] [DecidableEq E] {Λ : Lattice V E}
    {plaq : P → Σ x : V, Λ.Path x x} (hg : g ≠ 0) :
    Tendsto (hopData Λ plaq g).diag cofinite atTop := by
  refine tendsto_atTop.2 fun C ↦ ?_
  obtain ⟨M, hM⟩ := exists_nat_ge (2 * |C| / g ^ 2)
  have hg2 : 0 < g ^ 2 := by positivity
  refine (Set.Finite.pi' (t := fun _ : E ↦ Set.Icc (-(M : ℤ)) M)
    fun _ ↦ Set.finite_Icc _ _).subset fun l hl e ↦ ?_
  by_contra he
  refine hl ?_
  change C ≤ g ^ 2 / 2 * ∑ e, (l e : ℝ) ^ 2
  have h1 : (M : ℤ) + 1 ≤ |l e| := by
    by_contra h
    exact he (abs_le.1 (by omega))
  have h2 : (M : ℝ) ≤ (l e : ℝ) ^ 2 := by
    have h3 : (M : ℝ) + 1 ≤ |(l e : ℝ)| := by exact_mod_cast h1
    rw [← sq_abs]
    nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have h4 : (M : ℝ) ≤ ∑ e, (l e : ℝ) ^ 2 :=
    h2.trans (single_le_sum (f := fun e ↦ (l e : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ e))
  rw [div_le_iff₀ hg2] at hM
  nlinarith [le_abs_self C]

/-- **A normalized ground state without static charges** exists for every finite set of
plaquettes. -/
theorem exists_isVolumeGroundState (hg : g ≠ 0) (F : Finset P) :
    ∃ ψ : ℓ²(E →₀ ℤ, ℂ), IsVolumeGroundState plaq g F ψ ∧ IsNeutral Λ ψ := by
  classical
  obtain ⟨ψ₀, h1, h2, h3⟩ := (hopData (volumeLattice Λ plaq F) (volumePlaq plaq F) g
    ).exists_act_eq_groundEnergy (tendsto_diag_hopData hg)
      (S := {l | ∀ v, (volumeLattice Λ plaq F).divergence l v = 0})
      ⟨0, fun v ↦ Lattice.divergence_zero v⟩ fun p l ↦ by
        refine forall_congr' fun v ↦ ?_
        change (volumeLattice Λ plaq F).divergence (l + (volumePlaq plaq F p).2.flow) v = 0 ↔ _
        rw [Lattice.divergence_add, Lattice.Path.divergence_flow_loop, add_zero]
  rw [groundEnergy_gauss hg] at h3
  refine ⟨extendZero (injective_extendLinks (volumeLinks plaq F)) ψ₀,
    isFinsuppFluxSystem_hopDataFinsupp.isVolumeGroundState (isFluxSystem_volume F)
      (fun _ ↦ support_finsuppFlow_subset_volumeLinks) (fun _ ↦ rfl) (fun z ↦ by positivity)
      (by simp) h1 h3, fun α l hl ↦ ?_⟩
  by_cases hr : l ∈ Set.range (extendLinks (volumeLinks plaq F) : (_ → ℤ) → E →₀ ℤ)
  · obtain ⟨l, rfl⟩ := hr
    rw [extendZero_apply] at hl
    have h4 : ∀ v, (volumeLattice Λ plaq F).divergence l v = 0 := by
      by_contra h
      exact hl (h2 l h)
    rw [gaugePhase, sum_extendLinks l (by simp)]
    simpa only [mul_comm] using
      Λ.sum_sub_mul_eq_zero_of_divergence_sublattice (volumeLinks plaq F) h4 α
  · exact absurd (extendZero_of_notMem _ ψ₀ hr) hl

/-! ### Bounds that do not depend on the volume -/

variable {F : Finset P} {ψ : ℓ²(E →₀ ℤ, ℂ)}

namespace IsVolumeGroundState

variable (hψ : IsVolumeGroundState plaq g F ψ) (hg : g ≠ 0)
  (hflow : ∀ p e, |(plaq p).2.finsuppFlow e| ≤ 1)
  (hn : ∀ e, {p | e ∈ (plaq p).2.finsuppFlow.support}.encard ≤ n)

include hψ hg

/-- The mean square of a flux is finite. -/
theorem summable_sq_flux (e : E) : Summable fun l : E →₀ ℤ ↦ (l e : ℝ) ^ 2 * ‖ψ l‖ ^ 2 := by
  classical
  obtain ⟨ψ₀, rfl, h1, hE⟩ := hψ.exists_eq_extendZero hg
  rw [summable_mul_norm_extendZero_sq (injective_extendLinks (B := ℤ) (volumeLinks plaq F))
    (fun l ↦ (l e : ℝ) ^ 2) ψ₀]
  by_cases he : e ∈ volumeLinks plaq F
  · refine Summable.of_nonneg_of_le (fun l ↦ by positivity) (fun l ↦ ?_)
      (summable_sum_sq_mul_norm_sq (memℓp_sum_sq_mul_of_act_eq hg hE))
    rw [extendLinks_apply _ he]
    exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun e ↦ (l e : ℝ) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (mem_univ (⟨e, he⟩ : volumeLinks plaq F))) (by positivity)
  · simp only [extendLinks_of_notMem _ he, Int.cast_zero, zero_pow two_ne_zero, zero_mul]
    exact summable_zero

include hflow hn

/-- **The mean square of the electric flux of a link** in a ground state of a finite volume is at
most `√n / (2g²)`, for every link and every finite set of plaquettes. -/
theorem tsum_sq_flux_le (e : E) :
    ∑' l : E →₀ ℤ, (l e : ℝ) ^ 2 * ‖ψ l‖ ^ 2 ≤ √n / (2 * g ^ 2) := by
  classical
  obtain ⟨ψ₀, rfl, h1, hE⟩ := hψ.exists_eq_extendZero hg
  rw [tsum_mul_norm_extendZero_sq (injective_extendLinks (B := ℤ) (volumeLinks plaq F))
    (fun l ↦ (l e : ℝ) ^ 2) ψ₀]
  by_cases he : e ∈ volumeLinks plaq F
  · have h2 := CompactQED.tsum_sq_flux_le hg hE (e := ⟨e, he⟩)
      (fun p ↦ by rw [flow_volumePlaq]; exact hflow _ _) (card_filter_volumePlaq_le hn F _)
    rw [h1, one_pow, mul_one] at h2
    simpa only [extendLinks_apply _ he] using h2
  · simp only [extendLinks_of_notMem _ he, Int.cast_zero, zero_pow two_ne_zero, zero_mul, tsum_zero]
    positivity

/-- **The tail of the electric flux of a link** in a ground state of a finite volume: the
probability of a flux `|l_e| ≥ m`, `m ≥ √n / g²`, is at most `2 (e √n / (g² m))^{4m}`, for every
link and every finite set of plaquettes. -/
theorem norm_cut_flux_sq_le (hn0 : 0 < n) (e : E) {m : ℕ} (hm : √n ≤ g ^ 2 * m) :
    ‖cut {l : E →₀ ℤ | (m : ℤ) ≤ |l e|} ψ‖ ^ 2 ≤
      2 * (Real.exp 1 * √n / (g ^ 2 * m)) ^ (4 * m) := by
  classical
  obtain ⟨ψ₀, rfl, h1, hE⟩ := hψ.exists_eq_extendZero hg
  rw [norm_cut_extendZero_sq]
  by_cases he : e ∈ volumeLinks plaq F
  · have h2 := tsum_groundState_flux_tail_le hg hE (e := ⟨e, he⟩)
      (fun p ↦ by rw [flow_volumePlaq]; exact hflow _ _) (card_filter_volumePlaq_le hn F _) hn0 hm
    rw [h1, one_pow, mul_one] at h2
    refine le_trans (le_of_eq (tsum_congr fun l ↦ ?_)) h2
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq, extendLinks_apply _ he]
  · have hm0 : (0 : ℝ) < m := by
      have h2 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn0)
      exact pos_of_mul_pos_right (h2.trans_le hm) (sq_nonneg g)
    have h3 : ∀ l : volumeLinks plaq F → ℤ,
        l ∉ extendLinks (volumeLinks plaq F) ⁻¹' {l : E →₀ ℤ | (m : ℤ) ≤ |l e|} := fun l hl ↦ by
      rw [Set.mem_preimage, Set.mem_ofPred_eq, extendLinks_of_notMem _ he, abs_zero] at hl
      exact absurd (Nat.cast_pos.1 hm0) (by omega)
    simp only [Set.indicator_of_notMem (h3 _), tsum_zero]
    positivity

end IsVolumeGroundState

end CompactQED

end LGT
