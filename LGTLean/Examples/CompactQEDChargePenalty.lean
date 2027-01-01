/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDFluxTail
import LGTLean.Examples.InvariantVacuumU1
import LGTLean.Models.PureFlux.StrongCouplingConfinement
import LGTLean.Reduction.GroundStateSector

/-!
# A penalty for static charges with few products of link operators

Let `Ω` be the ground state of compact QED among the states without static charges, with a gap `Δ`
among these states. Nothing is assumed about the states with charges. This file adds to the
Hamiltonian the bounded, local term

`λ ∑_v (1 - cos (2π ρ_v / K))`, `ρ_v` the divergence of the flux at `v`,

and shows that `Ω` is then the ground state on all square-summable functions of the fluxes, with
the same gap (`LGT.CompactQED.isGappedGroundState_penalized`), when `K` and `λ` are larger than
constants that depend on `g`, `Δ` and the number of links at a vertex only.

`cos (2π ρ_v / K)` is half the sum of two products of phases of single links. This number does not
grow with a cutoff of the fluxes, in contrast to the projection onto `ρ_v = 0`. The term does not
see the charges that are multiples of `K`. These cost electric energy: the shift of the flux of a
link by one unit commutes with the plaquette terms, so that the energy of a state `y` with charge
`ρ_v` at a vertex with at most `D` links satisfies

`D (⟨y, H y⟩ - E₀ ‖y‖²) ≥ (g²/2) (2 |ρ_v| - D) ‖y‖²`

(`LGT.CompactQED.mul_sub_le_form_of_divergence`), where `E₀` is the least energy. That the least
energy is attained without charges is
`LGT.StrongCoupling.minMaxValue_fluxSector_zero_eq_leastEnergy`.

## Main definitions

* `LGT.CompactQED.chargePenalty`, `LGT.CompactQED.penalized` — the penalty and the Hamiltonian.

## Main results

* `LGT.CompactQED.isLowerBound_of_isGappedGroundStateOn` — charges do not lower the energy.
* `LGT.CompactQED.isGappedGroundState_penalized` — **the ground state without charges is the ground
  state of the Hamiltonian with the penalty, on all fluxes**.
-/

open LGT.FluxTail LGT.ZNLimit LGT.AbelianFlux LGT.StrongCoupling LGT.PureFlux LGT.Compression
open ManyBody
open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace FluxTail

variable {X K : Type*} [Fintype K]

theorem summable_mul_norm_sq (y : X →₀ ℂ) (f : X → ℝ) : Summable fun x ↦ f x * ‖y x‖ ^ 2 :=
  summable_of_hasFiniteSupport (y.support.finite_toSet.subset fun x hx ↦ by
    by_contra h
    exact hx (by simp [Finsupp.notMem_support_iff.1 h]))

/-- **A lower bound of the energy sector by sector**: if `G` is conserved by the hopping terms and
the energy of the functions supported on each level set of `G` that meets the support of `y` is at
least `c`, then so is that of `y`. -/
theorem HopData.mul_le_form_of_sectors {𝓗 : HopData X K} {Y : Type*} {G : X → Y}
    (hG : ∀ k x, G (𝓗.perm k x) = G x) {c : ℝ} {A : Set Y}
    (h : ∀ s ∈ A, ∀ y : X →₀ ℂ, (∀ x, G x ≠ s → y x = 0) → c * ∑' x, ‖y x‖ ^ 2 ≤ 𝓗.form y)
    (y : X →₀ ℂ) (hy : ∀ x, y x ≠ 0 → G x ∈ A) : c * ∑' x, ‖y x‖ ^ 2 ≤ 𝓗.form y := by
  classical
  induction hn : (y.support.image G).card using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    rcases y.support.eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
    · rw [Finsupp.support_eq_empty] at h0
      subst h0
      simp [HopData.form]
    · set s := G x₀
      have h1 := h s (hy x₀ (Finsupp.mem_support_iff.1 hx₀)) (y.filter fun x ↦ G x = s)
        fun x hx ↦ Finsupp.filter_apply_neg _ _ hx
      have h2 := ih _ (by
        rw [← hn]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, fun heq ↦ ?_⟩)
        · exact Finset.image_subset_image (by
            rw [Finsupp.support_filter]
            exact Finset.filter_subset _ _)
        · have h3 : s ∈ ((y.filter fun x ↦ ¬G x = s).support.image G) :=
            heq ▸ Finset.mem_image_of_mem G hx₀
          obtain ⟨x, hx, hxs⟩ := Finset.mem_image.1 h3
          rw [Finsupp.support_filter, Finset.mem_filter] at hx
          exact hx.2 hxs) (y.filter fun x ↦ ¬G x = s) (fun x hx ↦ hy x fun h3 ↦ hx (by
            by_cases h4 : G x = s <;> simp [h4, h3])) rfl
      have h3 : ∑' x, ‖y x‖ ^ 2 = ∑' x, ‖(y.filter fun x ↦ G x = s) x‖ ^ 2 +
          ∑' x, ‖(y.filter fun x ↦ ¬G x = s) x‖ ^ 2 := by
        have hs : ∀ z : X →₀ ℂ, Summable fun x ↦ ‖z x‖ ^ 2 := fun z ↦ by
          simpa using summable_mul_norm_sq z fun _ ↦ 1
        rw [← (hs _).tsum_add (hs _)]
        refine tsum_congr fun x ↦ ?_
        by_cases hx : G x = s <;> simp [hx]
      rw [𝓗.form_filter_add (fun x ↦ G x = s) (fun k x ↦ by rw [hG]), h3, mul_add]
      exact add_le_add h1 h2

end FluxTail

namespace CompactQED

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (Λ : Lattice V E)
  {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (g : ℝ)

/-- **The penalty for static charges**: `λ ∑_v (1 - cos (2π ρ_v / K))`. -/
def chargePenalty (lam : ℝ) (K : ℕ) (l : E → ℤ) : ℝ :=
  lam * ∑ v, (1 - Real.cos (2 * Real.pi * Λ.divergence l v / K))

/-- The Hamiltonian of compact QED with the penalty for static charges. -/
def penalized (lam : ℝ) (K : ℕ) : HopData (E → ℤ) P where
  diag l := (hopData Λ plaq g).diag l + chargePenalty Λ lam K l
  perm := (hopData Λ plaq g).perm
  coeff := (hopData Λ plaq g).coeff
  bound := (hopData Λ plaq g).bound
  norm_coeff_le := (hopData Λ plaq g).norm_coeff_le

variable {Λ plaq g}

theorem divergence_perm (p : P) (l : E → ℤ) :
    Λ.divergence ((hopData Λ plaq g).perm p l) = Λ.divergence l := by
  funext v
  change Λ.divergence (l + (plaq p).2.flow) v = _
  rw [Lattice.divergence_add, (plaq p).2.divergence_flow_loop, add_zero]

/-- The shift of the flux of a link by `s` changes the energy by the electric energy only. -/
theorem le_form_add_shift {E₀ : ℝ} (hE : (hopData Λ plaq g).IsLowerBound E₀) (e : E) (s : ℤ)
    (y : (E → ℤ) →₀ ℂ) :
    E₀ * ∑' l, ‖y l‖ ^ 2 ≤ (hopData Λ plaq g).form y +
      g ^ 2 / 2 * (2 * s * ∑' l, (l e : ℝ) * ‖y l‖ ^ 2 + s ^ 2 * ∑' l, ‖y l‖ ^ 2) := by
  set τ : (E → ℤ) ≃ (E → ℤ) := Equiv.addRight (Pi.single e s) with hτ
  set y' : (E → ℤ) →₀ ℂ := Finsupp.equivMapDomain τ y with hy'
  have hyτ : ∀ l, y' (τ l) = y l := fun l ↦ by
    rw [hy', Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply]
  have h1 := hE y'
  have h2 : ∑' l, ‖y' l‖ ^ 2 = ∑' l, ‖y l‖ ^ 2 := by
    rw [← τ.tsum_eq]
    exact tsum_congr fun l ↦ by rw [hyτ]
  have hd : ∀ l, (hopData Λ plaq g).diag (τ l) =
      (hopData Λ plaq g).diag l + g ^ 2 / 2 * (2 * s * l e + s ^ 2) := fun l ↦ by
    have hsum : ∑ e', (((l e' + (Pi.single e s : E → ℤ) e' : ℤ) : ℝ) ^ 2 - (l e' : ℝ) ^ 2) =
        ((l e : ℝ) + s) ^ 2 - (l e : ℝ) ^ 2 := by
      rw [Finset.sum_eq_single e]
      · simp
      · intro e' _ he'
        simp [Pi.single_eq_of_ne he']
      · simp
    rw [Finset.sum_sub_distrib] at hsum
    simp only [hopData, hτ, Equiv.coe_addRight, Pi.add_apply]
    linear_combination g ^ 2 / 2 * hsum
  have h3 : (hopData Λ plaq g).form y' = (hopData Λ plaq g).form y +
      g ^ 2 / 2 * (2 * s * ∑' l, (l e : ℝ) * ‖y l‖ ^ 2 + s ^ 2 * ∑' l, ‖y l‖ ^ 2) := by
    have h4 : ∑' l, (hopData Λ plaq g).diag l * ‖y' l‖ ^ 2 =
        ∑' l, (hopData Λ plaq g).diag l * ‖y l‖ ^ 2 +
          g ^ 2 / 2 * (2 * s * ∑' l, (l e : ℝ) * ‖y l‖ ^ 2 + s ^ 2 * ∑' l, ‖y l‖ ^ 2) := by
      rw [← τ.tsum_eq, ← tsum_mul_left, ← tsum_mul_left]
      have hs1 := summable_mul_norm_sq y fun l ↦ (l e : ℝ)
      have hs2 : Summable fun l ↦ ‖y l‖ ^ 2 := by simpa using summable_mul_norm_sq y fun _ ↦ 1
      rw [← (hs1.mul_left (2 * (s : ℝ))).tsum_add (hs2.mul_left ((s : ℝ) ^ 2)), ← tsum_mul_left,
        ← (summable_mul_norm_sq y _).tsum_add
          (((hs1.mul_left (2 * (s : ℝ))).add (hs2.mul_left ((s : ℝ) ^ 2))).mul_left _)]
      refine tsum_congr fun l ↦ ?_
      rw [hyτ, hd]
      ring
    have h5 : ∀ p, ∑' l, conj (y' l) *
        ((hopData Λ plaq g).coeff p l * y' ((hopData Λ plaq g).perm p l)) =
        ∑' l, conj (y l) * ((hopData Λ plaq g).coeff p l * y ((hopData Λ plaq g).perm p l)) :=
      fun p ↦ by
        rw [← τ.tsum_eq]
        refine tsum_congr fun l ↦ ?_
        have h6 : (hopData Λ plaq g).perm p (τ l) = τ ((hopData Λ plaq g).perm p l) := by
          simp only [hopData, hτ, Equiv.coe_addRight]
          abel
        rw [h6, hyτ, hyτ]
        rfl
    simp only [HopData.form]
    rw [h4, Finset.sum_congr rfl fun p _ ↦ congrArg Complex.re (h5 p)]
    ring
  rw [h2, h3] at h1
  exact h1

/-- **The energy of a static charge.** Let `E₀` be a lower bound of the energy, and let at most `D`
links begin or end at `v`. The energy of a finitely supported state `y` with charge `ρ` at `v`
satisfies `(g²/2) (2 |ρ| - D) ‖y‖² ≤ D (⟨y, H y⟩ - E₀ ‖y‖²)`. -/
theorem mul_sub_le_form_of_divergence {E₀ : ℝ} (hE : (hopData Λ plaq g).IsLowerBound E₀) {v : V}
    {D : ℕ} (hD : (Finset.univ.filter fun e ↦ Λ.src e = v).card +
      (Finset.univ.filter fun e ↦ Λ.dst e = v).card ≤ D) {ρ : ℤ} (y : (E → ℤ) →₀ ℂ)
    (hy : ∀ l, Λ.divergence l v ≠ ρ → y l = 0) :
    g ^ 2 / 2 * (2 * |(ρ : ℝ)| - D) * ∑' l, ‖y l‖ ^ 2 ≤
      D * ((hopData Λ plaq g).form y - E₀ * ∑' l, ‖y l‖ ^ 2) := by
  classical
  set N := ∑' l, ‖y l‖ ^ 2 with hN
  set M : E → ℝ := fun e ↦ ∑' l, (l e : ℝ) * ‖y l‖ ^ 2 with hM
  set F := (hopData Λ plaq g).form y
  have hN0 : 0 ≤ N := tsum_nonneg fun _ ↦ by positivity
  set O := Finset.univ.filter fun e ↦ Λ.src e = v
  set I := Finset.univ.filter fun e ↦ Λ.dst e = v
  -- the total flux out of `v`
  have hflux : ∑ e ∈ O, M e - ∑ e ∈ I, M e = ρ * N := by
    have hs : ∀ e ∈ (Finset.univ : Finset E), Summable fun l : E → ℤ ↦ (l e : ℝ) * ‖y l‖ ^ 2 :=
      fun e _ ↦ summable_mul_norm_sq y _
    simp only [hM]
    rw [← Summable.tsum_finsetSum fun e _ ↦ hs e (Finset.mem_univ e),
      ← Summable.tsum_finsetSum fun e _ ↦ hs e (Finset.mem_univ e),
      ← (summable_sum fun e _ ↦ hs e (Finset.mem_univ e)).tsum_sub
        (summable_sum fun e _ ↦ hs e (Finset.mem_univ e)), hN, ← tsum_mul_left]
    refine tsum_congr fun l ↦ ?_
    by_cases hl : Λ.divergence l v = ρ
    · rw [← Finset.sum_mul, ← Finset.sum_mul, ← sub_mul, ← hl, Lattice.divergence]
      congr 1
      push_cast
      rw [Finset.sum_filter, Finset.sum_filter]
    · rw [hy l hl]
      simp
  obtain ⟨s, hs, hsρ⟩ : ∃ s : ℤ, s ^ 2 = 1 ∧ (s : ℝ) * ρ = -|(ρ : ℝ)| := by
    rcases le_total 0 ρ with h | h
    · refine ⟨-1, by norm_num, ?_⟩
      rw [abs_of_nonneg (by exact_mod_cast h)]
      push_cast
      ring
    · refine ⟨1, by norm_num, ?_⟩
      rw [abs_of_nonpos (by exact_mod_cast h)]
      push_cast
      ring
  have hs' : (s : ℝ) ^ 2 = 1 := by exact_mod_cast hs
  have h1 : ∑ _e ∈ O, E₀ * N ≤ ∑ e ∈ O, (F + g ^ 2 / 2 * (2 * s * M e + N)) :=
    Finset.sum_le_sum fun e _ ↦ by
      have := le_form_add_shift hE e s y
      rwa [hs', one_mul] at this
  have h2 : ∑ _e ∈ I, E₀ * N ≤ ∑ e ∈ I, (F + g ^ 2 / 2 * (2 * (-s) * M e + N)) :=
    Finset.sum_le_sum fun e _ ↦ by
      have := le_form_add_shift hE e (-s) y
      push_cast at this
      rwa [neg_sq, hs', one_mul] at this
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h1 h2
  have h0 : E₀ * N ≤ F := hE y
  have hD' : ((O.card : ℝ) + I.card) ≤ D := by exact_mod_cast hD
  have hg : 0 ≤ g ^ 2 / 2 := by positivity
  have h3 : g ^ 2 / 2 * (2 * |(ρ : ℝ)| - (O.card + I.card)) * N ≤
      (O.card + I.card) * (F - E₀ * N) := by
    have h4 : 2 * (s : ℝ) * ∑ e ∈ O, M e + 2 * -(s : ℝ) * ∑ e ∈ I, M e = -(2 * |(ρ : ℝ)|) * N := by
      linear_combination 2 * (s : ℝ) * hflux + 2 * N * hsρ
    nlinarith
  have h4 : ((O.card : ℝ) + I.card) * (F - E₀ * N) ≤ D * (F - E₀ * N) :=
    mul_le_mul_of_nonneg_right hD' (by linarith)
  have h5 : g ^ 2 / 2 * (2 * |(ρ : ℝ)| - D) * N ≤
      g ^ 2 / 2 * (2 * |(ρ : ℝ)| - (O.card + I.card)) * N := by
    gcongr
  linarith

/-- **Charges do not lower the energy**: the energy of a gapped ground state without static charges
is a lower bound of the energy on all fluxes. -/
theorem isLowerBound_of_isGappedGroundStateOn (hg : g ≠ 0) {Ω : ℓ²(E → ℤ, ℂ)} {E₀ Δ : ℝ}
    (hΔ : 0 < Δ) (h : (hopData Λ plaq g).IsGappedGroundStateOn (fluxSector Λ 0) Ω E₀ Δ) :
    (hopData Λ plaq g).IsLowerBound E₀ := by
  classical
  have hrepr : ∀ y : (E → ℤ) →₀ ℂ, ‖toL2 (fluxBasis ℤ E) y‖ ^ 2 = ∑ l ∈ y.support, ‖y l‖ ^ 2 ∧
      basisInner (fluxBasis ℤ E) y (hamiltonianKS Λ plaq g y) =
        ∑ l ∈ y.support, conj (y l) * hamiltonianKS Λ plaq g y l := fun y ↦
    ⟨norm_toL2_sq y y.support subset_rfl, rfl⟩
  have hall : (hopData Λ plaq g).IsLowerBound (leastEnergy Λ plaq g) :=
    isLowerBound_iff.2 fun y ↦ by
    have h1 := leastEnergy_mul_le (Λ := Λ) (plaq := plaq) (g := g) y
    rwa [(hrepr y).1, (hrepr y).2] at h1
  -- the energy without charges is at least `E₀`
  have hpen := h.penalize (fun p l ↦ by
    simp only [fluxSector, Set.mem_ofPred_eq, divergence_perm]) hall
      (W := E₀ + Δ - leastEnergy Λ plaq g) (by linarith)
  have hsec : ∀ y : (E → ℤ) →₀ ℂ, (∀ l ∉ fluxSector Λ 0, y l = 0) →
      E₀ * ∑' l, ‖y l‖ ^ 2 ≤ (hopData Λ plaq g).form y := fun y hy ↦ by
    refine (hpen.isLowerBound hΔ.le y).trans_eq ?_
    simp only [HopData.form]
    congr 1
    refine tsum_congr fun l ↦ ?_
    by_cases hl : l ∈ fluxSector Λ 0
    · rw [HopData.penalize_diag_of_mem _ _ hl]
    · rw [hy l hl]
      simp
  have hle : E₀ ≤ leastEnergy Λ plaq g := by
    rw [← minMaxValue_fluxSector_zero_eq_leastEnergy Λ plaq hg,
      StrongCoupling.minMaxValue_eq_minMaxValueOn, minMaxValueOn]
    have h0 : (0 : E → ℤ) ∈ fluxSector Λ 0 := funext fun v ↦ Lattice.divergence_zero v
    refine le_csInf (minMaxBoundsOn_nonempty (W := Submodule.span ℂ {Finsupp.single 0 (1 : ℂ)})
      ((Submodule.span_singleton_le_iff_mem _ _).2 (Finsupp.single_mem_supported ℂ _ h0))
      (finrank_span_singleton (by simp))) fun e he ↦ ?_
    obtain ⟨W, hWL, hW, he⟩ := he
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff W).1 (by
      rintro rfl
      simp at hW)
    have h1 := hsec x fun l hl ↦ by
      by_contra hne
      exact hl ((Finsupp.mem_supported ℂ x).1 (hWL hx) (Finsupp.mem_support_iff.2 hne))
    have h2 := he x hx
    rw [re_basisInner_self, (hrepr x).2, ← form_eq, (hrepr x).1] at h2
    have h3 : ∑' l, ‖x l‖ ^ 2 = ∑ l ∈ x.support, ‖x l‖ ^ 2 := tsum_eq_sum fun l hl ↦ by
      simp [Finsupp.notMem_support_iff.1 hl]
    have h4 : 0 < ∑ l ∈ x.support, ‖x l‖ ^ 2 := by
      refine Finset.sum_pos (fun l hl ↦ ?_) (Finsupp.support_nonempty_iff.2 hx0)
      have := norm_pos_iff.2 (Finsupp.mem_support_iff.1 hl)
      positivity
    rw [h3] at h1
    exact le_of_mul_le_mul_right (h1.trans h2) h4
  intro y
  exact (mul_le_mul_of_nonneg_right hle (tsum_nonneg fun _ ↦ by positivity)).trans (hall y)

/-- For a charge that is not a multiple of `K` the penalty is at least that of the charge one. -/
theorem cos_charge_le {K : ℕ} (hK : 0 < K) {ρ : ℤ} (hρ : ¬(K : ℤ) ∣ ρ) :
    Real.cos (2 * Real.pi * ρ / K) ≤ Real.cos (2 * Real.pi / K) := by
  have : NeZero K := ⟨hK.ne'⟩
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have h1 : (ρ : ZMod K) ≠ 0 := fun h ↦ hρ ((ZMod.intCast_zmod_eq_zero_iff_dvd ρ K).1 h)
  have h2 := StrongCoupling.cos_val_le h1
  have h3 : (((ρ : ZMod K).val : ℤ) : ℝ) = ρ - K * (ρ / K : ℤ) := by
    rw [ZMod.val_intCast, Int.emod_def]
    push_cast
    ring
  have h4 : 2 * Real.pi / K * ((ρ : ZMod K).val : ℝ) =
      2 * Real.pi * ρ / K - (ρ / K : ℤ) * (2 * Real.pi) := by
    rw [show (((ρ : ZMod K).val : ℕ) : ℝ) = (((ρ : ZMod K).val : ℤ) : ℝ) by push_cast; rfl, h3]
    field_simp
  rwa [h4, Real.cos_sub_int_mul_two_pi] at h2

omit [DecidableEq E] in
theorem chargePenalty_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (K : ℕ) (l : E → ℤ) :
    0 ≤ chargePenalty Λ lam K l :=
  mul_nonneg hlam (Finset.sum_nonneg fun v _ ↦ by
    linarith [Real.cos_le_one (2 * Real.pi * Λ.divergence l v / K)])

/-- **The ground state without charges is the ground state of the Hamiltonian with the penalty, on
all fluxes.** Let `Ω` be a normalized ground state of compact QED among the states without static
charges, with a gap `Δ` among these states. Let at most `D` links begin or end at a vertex, let
`K > 0` satisfy `D Δ ≤ (g²/2) (2 K - D)`, and let `Δ ≤ λ (1 - cos (2π / K))`. Then `Ω` is a ground
state with gap `Δ` of the Hamiltonian with the penalty `λ ∑_v (1 - cos (2π ρ_v / K))`, on all
square-summable functions of the fluxes. -/
theorem isGappedGroundState_penalized (hg : g ≠ 0) {Ω : ℓ²(E → ℤ, ℂ)} {E₀ Δ lam : ℝ}
    (hΔ : 0 < Δ) (h : (hopData Λ plaq g).IsGappedGroundStateOn (fluxSector Λ 0) Ω E₀ Δ)
    (hlam : 0 ≤ lam) {D K : ℕ} (hD0 : 0 < D) (hK0 : 0 < K)
    (hD : ∀ v, (Finset.univ.filter fun e ↦ Λ.src e = v).card +
      (Finset.univ.filter fun e ↦ Λ.dst e = v).card ≤ D)
    (hK : D * Δ ≤ g ^ 2 / 2 * (2 * K - D)) (hlamK : Δ ≤ lam * (1 - Real.cos (2 * Real.pi / K))) :
    (penalized Λ plaq g lam K).IsGappedGroundState Ω E₀ Δ := by
  classical
  have hE := isLowerBound_of_isGappedGroundStateOn hg hΔ h
  have hpen0 : ∀ l ∈ fluxSector Λ 0, chargePenalty Λ lam K l = 0 := fun l hl ↦ by
    rw [chargePenalty, Finset.sum_eq_zero, mul_zero]
    intro v _
    rw [show Λ.divergence l v = 0 from congrFun hl v]
    simp
  have hform : ∀ y : (E → ℤ) →₀ ℂ, (penalized Λ plaq g lam K).form y =
      (hopData Λ plaq g).form y + ∑' l, chargePenalty Λ lam K l * ‖y l‖ ^ 2 := fun y ↦ by
    simp only [HopData.form]
    rw [add_right_comm, ← (summable_mul_norm_sq y _).tsum_add (summable_mul_norm_sq y _)]
    congr 1
    exact tsum_congr fun l ↦ add_mul _ _ _
  have hdiv : ∀ (p : P) (l : E → ℤ), Λ.divergence ((penalized Λ plaq g lam K).perm p l) =
      Λ.divergence l := divergence_perm (g := g)
  refine HopData.IsGappedGroundState.of_sector (G := Λ.divergence) (s := 0) hdiv h.norm_eq_one
    (fun l ↦ ?_) (fun l hl ↦ h.eq_zero l hl) (fun y hy horth ↦ ?_) fun y hy ↦ ?_
  · rw [← h.eigen l]
    have h1 : (penalized Λ plaq g lam K).act Ω l = (hopData Λ plaq g).act Ω l +
        (chargePenalty Λ lam K l : ℂ) * Ω l := by
      simp only [HopData.act, penalized]
      push_cast
      ring
    rw [h1]
    by_cases hl : l ∈ fluxSector Λ 0
    · rw [hpen0 l hl, Complex.ofReal_zero, zero_mul, add_zero]
    · rw [h.eq_zero l hl, mul_zero, add_zero]
  · refine (h.gap y (fun l hl ↦ hy l hl) horth).trans ?_
    rw [hform]
    exact le_add_of_nonneg_right (tsum_nonneg fun l ↦
      mul_nonneg (chargePenalty_nonneg hlam K l) (by positivity))
  · refine HopData.mul_le_form_of_sectors hdiv (A := {ρ | ρ ≠ 0}) (fun ρ hρ y hy ↦ ?_) y
      fun l hl hl0 ↦ hl (hy l hl0)
    obtain ⟨v, hv⟩ := Function.ne_iff.1 hρ
    have hN0 : 0 ≤ ∑' l, ‖y l‖ ^ 2 := tsum_nonneg fun _ ↦ by positivity
    have hP0 : 0 ≤ ∑' l, chargePenalty Λ lam K l * ‖y l‖ ^ 2 := tsum_nonneg fun l ↦
      mul_nonneg (chargePenalty_nonneg hlam K l) (by positivity)
    rw [hform]
    by_cases hdvd : (K : ℤ) ∣ ρ v
    · -- a multiple of `K` costs electric energy
      have h1 := mul_sub_le_form_of_divergence hE (hD v) (ρ := ρ v) y fun l hl ↦
        hy l fun h' ↦ hl (congrFun h' v)
      have h2 : (K : ℝ) ≤ |(ρ v : ℝ)| := by
        exact_mod_cast Int.le_of_dvd (abs_pos.2 hv) ((dvd_abs _ _).2 hdvd)
      have hD0' : (0 : ℝ) < D := by exact_mod_cast hD0
      have hg2 : 0 ≤ g ^ 2 / 2 := by positivity
      have h3 : D * Δ * ∑' l, ‖y l‖ ^ 2 ≤
          g ^ 2 / 2 * (2 * |(ρ v : ℝ)| - D) * ∑' l, ‖y l‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right (hK.trans ?_) hN0
        gcongr
      have h4 : Δ * ∑' l, ‖y l‖ ^ 2 ≤ (hopData Λ plaq g).form y - E₀ * ∑' l, ‖y l‖ ^ 2 := by
        refine le_of_mul_le_mul_left ?_ hD0'
        rw [← mul_assoc]
        exact h3.trans h1
      linarith
    · -- the other charges are penalized
      have h1 : Δ * ∑' l, ‖y l‖ ^ 2 ≤ ∑' l, chargePenalty Λ lam K l * ‖y l‖ ^ 2 := by
        rw [← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun l ↦ ?_) (summable_mul_norm_sq y _)
          (summable_mul_norm_sq y _)
        by_cases hl : Λ.divergence l = ρ
        · refine mul_le_mul_of_nonneg_right (hlamK.trans ?_) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ hlam
          have h2 := Finset.single_le_sum
            (f := fun u ↦ 1 - Real.cos (2 * Real.pi * Λ.divergence l u / K))
            (fun u _ ↦ by linarith [Real.cos_le_one (2 * Real.pi * Λ.divergence l u / K)])
            (Finset.mem_univ v)
          have h3 := cos_charge_le hK0 hdvd
          rw [← hl] at h3
          linarith
        · rw [hy l hl]
          simp
      have h2 := hE y
      linarith

end CompactQED

end LGT

end
