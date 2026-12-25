/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.FluxTail
import LGTLean.Models.FluxMatter.GaussCharge
import LGTLean.Reduction.GroundStateSector

/-!
# `U(1)` gauge theory with fermions: Gauss' law and the fluxes of the gapped ground state

In the basis of occupations `n` and integer fluxes `l`, every term of the Hamiltonian
`LGT.FluxMatter.hopData` conserves the static charges `s_v = n_v - div_v l`
(`LGT.FluxMatter.staticCharge`): a plaquette adds the flow of a closed loop, which has no
divergence, and a hop on a link moves one particle together with one unit of flux. A normalized
ground state with a gap on the space of square-summable functions, with no truncation and no
condition of gauge invariance, therefore lies in the sector of one configuration of static charges
(`LGT.FluxMatter.exists_staticCharge_of_isGappedGroundState`): it satisfies Gauss' law
`n_v = div_v l + s_v` at every vertex.

The weight of the ground state on the configurations with `|l_e| ≥ 2Λ₀` for some link is at most
`8 |E| exp(-4 Λ₀ arsinh(g² Λ₀ / (4 √(2n + 4 κ g²))))` for links in at most `n` plaquettes and
hopping amplitudes `|t_e| ≤ κ` (`LGT.FluxMatter.norm_cut_compl_box_sq_le_of_isGappedGroundState`):
this is the flux tail of `LGT.FluxMatter.tsum_flux_tail_le` for a window of width zero, summed over
the links. For a ground state in a given sector of static charges, which need not have the least
energy on the whole space, the same bound holds for `g² Λ₀² / 4` at least the difference `ω` of the
two energies (`LGT.FluxMatter.norm_cut_compl_box_sq_le_of_eigen`).

The Hamiltonian is that of arXiv:1503.02312, lines 450–530; the statements are the library's own.

## Main definitions

* `LGT.FluxMatter.staticCharge` — the static charge of a vertex.

## Main results

* `LGT.FluxMatter.staticCharge_hopPerm`, `LGT.FluxMatter.staticCharge_perm` — every term of the
  Hamiltonian conserves the static charges.
* `LGT.FluxMatter.exists_staticCharge_of_isGappedGroundState` — **a gapped ground state satisfies
  Gauss' law**.
* `LGT.FluxMatter.norm_cut_compl_box_sq_le_of_eigen`,
  `LGT.FluxMatter.norm_cut_compl_box_sq_le_of_isGappedGroundState` — **its weight outside a flux
  box**.
-/

open scoped lp

noncomputable section

namespace LGT

namespace FluxMatter

open FluxTail

variable {V E : Type*} [DecidableEq V] [Fintype E] (Λ : Lattice V E)

/-- **The static charge** of the vertex `v` in the configuration `(n, l)` of occupations and fluxes:
`n_v - div_v l`. The configurations with static charges `s` are those that satisfy Gauss' law
`n_v = div_v l + s_v`. -/
def staticCharge (c : (V → Bool) × (E → ℤ)) (v : V) : ℤ :=
  occNum c.1 v - Λ.divergence c.2 v

variable {Λ} in
theorem staticCharge_eq_iff {c : (V → Bool) × (E → ℤ)} {s : V → ℤ} :
    staticCharge Λ c = s ↔ ∀ v, occNum c.1 v = gaussCharge Λ s c.2 v := by
  refine funext_iff.trans (forall_congr' fun v ↦ ?_)
  rw [staticCharge, gaussCharge]
  exact ⟨fun h ↦ by rw [← h]; ring, fun h ↦ by rw [h]; ring⟩

variable [DecidableEq E]

/-- **A hop conserves the static charges.** -/
theorem staticCharge_hopPerm (e : E) (c : (V → Bool) × (E → ℤ)) :
    staticCharge Λ (hopPerm (Λ.src e) (Λ.dst e) e c) = staticCharge Λ c := by
  funext v
  have hdiv : Λ.divergence (Pi.single e (occNum c.1 (Λ.dst e) - occNum c.1 (Λ.src e))) v =
      (if Λ.src e = v then occNum c.1 (Λ.dst e) - occNum c.1 (Λ.src e) else 0) -
        if Λ.dst e = v then occNum c.1 (Λ.dst e) - occNum c.1 (Λ.src e) else 0 := by
    rw [Lattice.divergence]
    congr 1
    all_goals
      rw [Finset.sum_eq_single e (fun e' _ he' ↦ by simp [he']) fun h ↦
        (h (Finset.mem_univ e)).elim]
      simp
  rw [staticCharge, staticCharge, hopPerm_apply, Lattice.divergence_add, hdiv]
  by_cases h1 : Λ.src e = v
  · subst h1
    rw [occNum_swapOcc_left]
    by_cases h2 : Λ.dst e = Λ.src e
    · simp [h2]
    · simp only [h2, ite_true, ite_false]
      ring
  · by_cases h2 : Λ.dst e = v
    · subst h2
      rw [occNum_swapOcc_right]
      simp only [h1, ite_true, ite_false]
      ring
    · have h3 : occNum (swapOcc (Λ.src e) (Λ.dst e) c.1) v = occNum c.1 v := by
        simp [occNum, swapOcc, Equiv.swap_apply_of_ne_of_ne (Ne.symm h1) (Ne.symm h2)]
      simp [h1, h2, h3]

variable [Fintype V] [LinearOrder V] {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x)
  (g : ℝ) (m : V → ℝ) (t : E → ℂ)

omit [Fintype P] in
/-- **Every term of the Hamiltonian conserves the static charges.** -/
theorem staticCharge_perm (k : P ⊕ E) (c : (V → Bool) × (E → ℤ)) :
    staticCharge Λ ((hopData Λ plaq g m t).perm k c) = staticCharge Λ c := by
  cases k with
  | inl p =>
    funext v
    change occNum c.1 v - Λ.divergence (c.2 + (plaq p).2.flow) v = _
    rw [Lattice.divergence_add, Lattice.Path.divergence_flow_loop, add_zero, staticCharge]
  | inr e => exact staticCharge_hopPerm Λ e c

/-- **A gapped ground state satisfies Gauss' law.** Let `Ω` be a normalized ground state with a gap
`Δ > 0` of `U(1)` gauge theory with fermions on an arbitrary finite lattice, in the space of all
square-summable functions of the occupations and the integer fluxes. There are static charges `s`
with `Ω(n, l) = 0` unless `n_v = div_v l + s_v` for every `v`. The library's own statement. -/
theorem exists_staticCharge_of_isGappedGroundState {Ω : ℓ²((V → Bool) × (E → ℤ), ℂ)} {E₀ Δ : ℝ}
    (hΔ : 0 < Δ) (hΩ : (hopData Λ plaq g m t).IsGappedGroundState Ω E₀ Δ) :
    ∃ s : V → ℤ, ∀ c, staticCharge Λ c ≠ s → Ω c = 0 :=
  hΩ.exists_charge hΔ (staticCharge Λ) (staticCharge_perm Λ plaq g m t)

variable {Λ plaq g m t} in
/-- **The weight of an eigenstate outside a flux box.** Let `Ω` be a normalized solution of
`H Ω = E₀ Ω` for `U(1)` gauge theory with fermions on an arbitrary finite lattice, without
truncation, let every link lie in at most `n` plaquettes, each passing it at most once, and let
`|t_e| ≤ κ`. Let the energy be at least `E₀ - ω` on the whole space, with `ω ≤ g² Λ₀² / 4`. The
weight of `Ω` on the configurations with `|l_e| ≥ 2Λ₀` for at least one link is at most
`8 |E| exp(-4 Λ₀ arsinh(g² Λ₀ / (4 √(2n + 4 κ g²))))`. The library's own statement. -/
theorem norm_cut_compl_box_sq_le_of_eigen (hg : g ≠ 0) {Ω : ℓ²((V → Bool) × (E → ℤ), ℂ)}
    {E₀ ω : ℝ} (hnorm : ‖Ω‖ = 1) (heigen : ∀ c, (hopData Λ plaq g m t).act Ω c = E₀ * Ω c)
    (hE : (hopData Λ plaq g m t).IsLowerBound (E₀ - ω))
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {n : ℕ}
    (hn : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) {κ : ℝ}
    (hκ : ∀ e, ‖t e‖ ≤ κ) (hv : 0 < n + κ) {Λ₀ : ℕ} (hΛ₀ : 0 < Λ₀) (hω : ω ≤ g ^ 2 * Λ₀ ^ 2 / 4) :
    ‖cut (box (fun (e : E) (c : (V → Bool) × (E → ℤ)) ↦ c.2 e) Λ₀)ᶜ Ω‖ ^ 2 ≤
      8 * Fintype.card E *
        Real.exp (-(4 * Λ₀ * Real.arsinh (g ^ 2 * Λ₀ / (4 * √(2 * n + 4 * κ * g ^ 2))))) := by
  have ho : Orthonormal ℂ fun _ : Unit ↦ Ω :=
    ⟨fun _ ↦ hnorm, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩
  have hE' : (hopData Λ plaq g m t).IsLowerBound (E₀ - max ω 0) := fun y ↦
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (le_max_left ω 0) E₀)
      (tsum_nonneg fun _ ↦ sq_nonneg _)).trans (hE y)
  have hW := isWindow_span (hopData Λ plaq g m t) ho (ε := fun _ ↦ E₀) (fun _ ↦ heigen)
    (E₀ := E₀ - max ω 0) (ω := max ω 0) (fun _ ↦ sub_le_self _ (le_max_right ω 0))
    (fun _ ↦ (sub_add_cancel E₀ _).ge) (le_max_right ω 0)
  refine (norm_sq_cut_le_sum (S := fun e ↦ {c : (V → Bool) × (E → ℤ) | 2 * (Λ₀ : ℤ) ≤ |c.2 e|})
    (fun c hc ↦ ?_) Ω).trans ?_
  · simpa [box, not_forall, not_lt] using hc
  · refine (Finset.sum_le_card_nsmul Finset.univ _ _ fun e _ ↦ ?_).trans_eq
      (by rw [Finset.card_univ, nsmul_eq_mul, mul_comm (8 : ℝ), mul_assoc])
    rw [norm_cut_sq]
    refine (tsum_flux_tail_le hg hE' hW e (fun p ↦ hflow p e) (hn e) (hκ e) hv hΛ₀
      (max_le hω (by positivity)) (Submodule.subset_span ⟨(), rfl⟩)).trans_eq ?_
    rw [hnorm, one_pow, mul_one]

variable {Λ plaq g m t} in
/-- **The weight of the ground state outside a flux box**: the bound of
`LGT.FluxMatter.norm_cut_compl_box_sq_le_of_eigen` for a ground state with a gap `Δ ≥ 0` on the
whole space, with no condition on the size of the box. -/
theorem norm_cut_compl_box_sq_le_of_isGappedGroundState (hg : g ≠ 0)
    {Ω : ℓ²((V → Bool) × (E → ℤ), ℂ)} {E₀ Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hΩ : (hopData Λ plaq g m t).IsGappedGroundState Ω E₀ Δ)
    (hflow : ∀ p e, |(plaq p).2.flow e| ≤ 1) {n : ℕ}
    (hn : ∀ e, (Finset.univ.filter fun p ↦ (plaq p).2.flow e ≠ 0).card ≤ n) {κ : ℝ}
    (hκ : ∀ e, ‖t e‖ ≤ κ) (hv : 0 < n + κ) {Λ₀ : ℕ} (hΛ₀ : 0 < Λ₀) :
    ‖cut (box (fun (e : E) (c : (V → Bool) × (E → ℤ)) ↦ c.2 e) Λ₀)ᶜ Ω‖ ^ 2 ≤
      8 * Fintype.card E *
        Real.exp (-(4 * Λ₀ * Real.arsinh (g ^ 2 * Λ₀ / (4 * √(2 * n + 4 * κ * g ^ 2))))) :=
  norm_cut_compl_box_sq_le_of_eigen hg hΩ.norm_eq_one hΩ.eigen (ω := 0)
    (by rw [sub_zero]; exact hΩ.isLowerBound hΔ) hflow hn hκ hv hΛ₀ (by positivity)

end FluxMatter

end LGT
