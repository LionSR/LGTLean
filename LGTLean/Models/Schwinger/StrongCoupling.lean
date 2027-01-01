/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.StrongCouplingGap
import LGTLean.Models.Schwinger.GaussSector

/-!
# The mass gap of the lattice Schwinger model at strong coupling

The untruncated lattice Schwinger model on the open chain of `L + 1` sites,

`H = (g²/2) Σ_l x_l² + Σ_v m_v n_v + Σ_l (t_l ψ†_l U_l ψ_{l+1} + h.c.)`,   `|t_l| ≤ κ`,

has for every choice of static charges a unique ground state if all `t_l` are nonzero, with a gap
that may depend on the length (`LGTLean/Models/Schwinger/GaussSector.lean`). Here the static charges
are those of a configuration without flux and of least mass energy, as for staggered fermions, where
`m_v = (-1)^v m` and `s_v = (1 - (-1)^v)/2`. If `g² > 120 e κ`, `e` Euler's number, the ground state
is unique and the gap above it is at least `g²/2 - 12 e κ`, for every length of the chain
(`LGT.Schwinger.exists_isGappedGroundStateOn_strongCoupling`). The masses do not enter and may
vanish; the hopping amplitudes may vanish.

This is `LGT.FluxMatter.exists_isGappedGroundStateOn_of_isFluxSign` with the signs `1`: on the open
chain the hops have no signs, a hop acts on three variables, and every variable occurs in at most
two hops. In lattice units `H = (g₀² a/2) Σ x² + … + (1/(2a)) Σ (…)` of a chain with the lattice
spacing `a` and the charge `g₀` the condition is `(g₀ a)² > 60 e`: the statement concerns
the lattice model far from the continuum limit. It is the library's own. For the model and its
simulation by matrix product states see arXiv:1305.3765.

## Main results

* `LGT.Schwinger.exists_isGappedGroundStateOn_strongCoupling` — **a mass gap uniform in the
  length**.
-/

open Finset

noncomputable section

namespace LGT

namespace Schwinger

open FluxMatter FluxTail

variable {L : ℕ}

/-- On the open chain the hops have no signs. -/
theorem isFluxSign_chain (s : Fin (L + 1) → ℤ) :
    IsFluxSign (chain L) (fun p : Empty ↦ p.elim) s (fun _ ↦ 1) (fun _ _ ↦ 1) fun _ ↦ ∅ where
  norm_phase _ := norm_one
  norm_sign _ _ := norm_one
  plaquette p := p.elim
  hop e c _ _ h := by
    rw [one_mul, one_mul, hopSign, paritySign_hopCfg_mul_paritySign
      (Or.inr (castSucc_covBy_succ _)) h]
  isLocal _ _ _ _ := rfl

theorem vacuumSector_chain (s : Fin (L + 1) → Bool) :
    vacuumSector (chain L) s = gaussSector (occNum s) := Set.ext fun _ ↦ staticCharge_eq_iff

/-- **The mass gap of the lattice Schwinger model at strong coupling**, uniform in the length and
without truncation. Let `|t_l| ≤ κ` and `120 e κ < g²`, and let the occupations `s` have the least
mass energy: `m_v ≥ 0` if `s_v = 0` and `m_v ≤ 0` if `s_v = 1`. Among the states that satisfy Gauss'
law `n_v = x_v - x_{v-1} + s_v` there is a unique ground state, and the gap above it is at least
`g²/2 - 12 e κ`. -/
theorem exists_isGappedGroundStateOn_strongCoupling {g : ℝ} {m : Fin (L + 1) → ℝ} {t : Fin L → ℂ}
    {κ : ℝ} (hg : g ≠ 0) (hκ0 : 0 ≤ κ) (hκ : ∀ l, ‖t l‖ ≤ κ) {s : Fin (L + 1) → Bool}
    (hs : ∀ v, 0 ≤ excitationMass s m v) (hsmall : 120 * Real.exp 1 * κ < g ^ 2) :
    ∃ Ω, (hopData g m t).IsGappedGroundStateOn (gaussSector (occNum s)) Ω
      ((hopData g m t).groundEnergy (gaussSector (occNum s)))
      (g ^ 2 / 2 - 12 * Real.exp 1 * κ) := by
  rw [← vacuumSector_chain]
  have h1 : ∀ (k : Empty ⊕ Fin L) (e : Fin L),
      fluxChange (chain L) (fun p : Empty ↦ p.elim) k e ≠ 0 → k = .inr e := fun k e h ↦ by
    cases k with
    | inl p => exact p.elim
    | inr e' => exact congrArg _ (by_contra fun h' ↦ h (Pi.single_eq_of_ne (Ne.symm h') _))
  have h2 := exists_isGappedGroundStateOn_of_isFluxSign (plaq := fun p : Empty ↦ p.elim) (t := t)
    hg (fun l : Fin L ↦ (Fin.castSucc_lt_succ (i := l)).ne) hs (isFluxSign_chain (occNum s)) hκ0
    (fun p ↦ p.elim) hκ (k₀ := 3) (n := 2) (by norm_num) (fun k ↦ ?_) (fun i ↦ ?_)
    (lt_of_eq_of_lt (by push_cast; ring) hsmall)
  · have h3 : g ^ 2 / 2 - 6 * Real.exp 1 * ((2 : ℕ) : ℝ) * κ = g ^ 2 / 2 - 12 * Real.exp 1 * κ := by
      push_cast
      ring
    rwa [h3] at h2
  · rw [excitationSupport, card_disjSum, union_empty]
    cases k with
    | inl p => exact p.elim
    | inr l =>
      refine add_le_add (a := _) (b := 2) (c := _) (d := 1) card_le_two ?_
      refine card_le_one.2 fun e he e' he' ↦ ?_
      exact Sum.inr_injective ((h1 _ _ (mem_filter.1 he).2).symm.trans
        (h1 _ _ (mem_filter.1 he').2))
  · cases i with
    | inl v =>
      refine (card_le_card (t := (univ.filter fun k : Empty ⊕ Fin L ↦ ∃ l, k = .inr l ∧
        l.castSucc = v) ∪ univ.filter fun k ↦ ∃ l, k = .inr l ∧ l.succ = v) fun k hk ↦ ?_).trans
          ((card_union_le _ _).trans (add_le_add (b := 1) (d := 1) ?_ ?_))
      · have h3 := (mem_filter.1 hk).2
        rw [excitationSupport, inl_mem_disjSum] at h3
        cases k with
        | inl p => exact p.elim
        | inr l =>
          simp only [Sum.elim_inr, mem_insert, mem_singleton] at h3
          simp only [mem_union, mem_filter, mem_univ, true_and]
          exact h3.imp (fun h ↦ ⟨l, rfl, h.symm⟩) fun h ↦ ⟨l, rfl, h.symm⟩
      · refine card_le_one.2 fun k hk k' hk' ↦ ?_
        obtain ⟨l, rfl, h3⟩ := (mem_filter.1 hk).2
        obtain ⟨l', rfl, h4⟩ := (mem_filter.1 hk').2
        exact congrArg _ (Fin.castSucc_injective _ (h3.trans h4.symm))
      · refine card_le_one.2 fun k hk k' hk' ↦ ?_
        obtain ⟨l, rfl, h3⟩ := (mem_filter.1 hk).2
        obtain ⟨l', rfl, h4⟩ := (mem_filter.1 hk').2
        exact congrArg _ (Fin.succ_injective _ (h3.trans h4.symm))
    | inr e =>
      refine (card_le_one.2 fun k hk k' hk' ↦ ?_).trans one_le_two
      have h3 : ∀ k, .inr e ∈ excitationSupport (chain L) (fun p : Empty ↦ p.elim) (fun _ ↦ ∅) k →
          k = .inr e := fun k hk ↦ by
        rw [excitationSupport, inr_mem_disjSum, union_empty] at hk
        exact h1 k e (mem_filter.1 hk).2
      rw [h3 k (mem_filter.1 hk).2, h3 k' (mem_filter.1 hk').2]

end Schwinger

end LGT
