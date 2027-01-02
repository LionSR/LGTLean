/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Examples.CompactQEDStrongCoupling
import LGTLean.Examples.StrongCouplingUntruncated
import LGTLean.Net.ConservedLabel

/-!
# Ground energies of compact QED in the sectors of a conserved additive flux

Let `H` be the untruncated Hamiltonian of arXiv:1503.02312v2, line 726, on a finite lattice: on
functions of the integer fluxes `l : E → ℤ` of the links it is `(g²/2) ∑_e l_e²` plus, for every
plaquette and with the coefficient `-1/(2 g²)`, the shifts of `l` by its boundary in both
directions (`hamiltonianKS`; `hopData` contains the same data). For a set `S` of fluxes,
`groundEnergy S` is the infimum of the Rayleigh quotients of the finitely supported functions on
`S`.

Let `χ : (E → ℤ) → G` be a homomorphism to an abelian group which vanishes on the boundaries of
all plaquettes, for example a divergence or a winding. Then `H` does not change the value of `χ`,
and:

* a common lower bound of the ground energies on the nonempty sets `S ∩ {χ = c}` is a lower bound
  of the ground energy on `S`;
* below the ground energies of all `S ∩ {χ = c}` with `c ≠ c₀`, the min–max values on `S` are
  those on `S ∩ {χ = c₀}`, with multiplicity.

## Main results

* `LGT.CompactQED.le_groundEnergy_of_fibers`, `LGT.CompactQED.mem_minMaxBounds_fiber_iff`.
-/

open Finset ManyBody

namespace LGT.CompactQED

open FluxTail Compression ZNLimit

variable {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {pl : P → Σ v, Λ.Path v v} {g : ℝ} {S : Set (E → ℤ)}
  {G : Type*} [AddCommGroup G] (χ : (E → ℤ) →+ G)

private theorem filter_conserved [DecidableEq G] (hχ : ∀ p, χ (pl p).2.flow = 0)
    (x : (E → ℤ) →₀ ℂ) (c : G) (l : E → ℤ) (hl : χ l = c) :
    hamiltonianKS Λ pl g (x.filter (fun j ↦ χ j = c)) l = hamiltonianKS Λ pl g x l := by
  simp only [hamiltonianKS_apply, HopData.act, hopData, Equiv.addRight_symm,
    Equiv.coe_addRight, Finsupp.filter_apply, map_add, map_neg, hχ, hl, neg_zero, add_zero,
    ite_true]

omit [Fintype V] [DecidableEq V] in
/-- Let `χ` vanish on the boundaries of all plaquettes and let `S` be nonempty. If `a` is at most
the ground energy on `S ∩ {χ = c}` for every `c` for which this set is nonempty, then `a` is at most
the ground energy on `S`. -/
theorem le_groundEnergy_of_fibers [Finite V] (hχ : ∀ p, χ (pl p).2.flow = 0)
    (hs : S.Nonempty) {a : ℝ}
    (h : ∀ c, (S ∩ {l | χ l = c}).Nonempty →
      a ≤ (hopData Λ pl g).groundEnergy (S ∩ {l | χ l = c})) :
    a ≤ (hopData Λ pl g).groundEnergy S := by
  classical
  let := Fintype.ofFinite V
  let T := hamiltonianKS Λ pl g
  let b := Finsupp.basisSingleOne (R := ℂ) (ι := E → ℤ)
  have h0 : ∀ l, 0 ≤ (hopData Λ pl g).diag l := fun l ↦ by
    simp only [hopData]
    positivity
  have hb (R : Set (E → ℤ)) : BddBelow (minMaxBoundsOn b T (Finsupp.supported ℂ ℂ R) 0) := by
    rw [← minMaxBounds_eq_minMaxBoundsOn]
    exact ⟨_, fun _ he ↦ StrongCoupling.neg_le_of_mem_minMaxBounds_hamiltonianKS Λ pl he⟩
  rw [← minMaxValue_zero_eq_groundEnergy (hamiltonianKS_apply Λ pl g) h0 hs]
  obtain ⟨l, hl⟩ := hs
  refine le_csInf (minMaxBounds_nonempty _ (s := {l}) (by simpa using hl) (by simp))
    fun r hr ↦ ?_
  rw [minMaxBounds_eq_minMaxBoundsOn] at hr
  refine le_of_mem_minMaxBoundsOn (rayleigh_bound_of_fibers (filter_conserved χ hχ) ?_) hr
  intro c x hx
  by_cases hz : x = 0
  · simp [hz]
  have hn : (S ∩ {l | χ l = c}).Nonempty := by
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hz
    exact ⟨i, (Finsupp.mem_supported ℂ x).mp hx hi⟩
  have he := h c hn
  rw [← minMaxValue_zero_eq_groundEnergy (hamiltonianKS_apply Λ pl g) h0 hn,
    minMaxValue_eq_minMaxValueOn] at he
  rw [re_basisInner_self]
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans (minMaxValueOn_mul_le (hb _) hx)

/-- Let `χ` vanish on the boundaries of all plaquettes, and let `a` be less than the ground energies
on all nonempty sets `S ∩ {χ = c}`, `c ≠ c₀`. Then `a` bounds the form of `H` on some
`(k + 1)`-dimensional space of functions on `S` if and only if it does on one of functions on
`S ∩ {χ = c₀}`. -/
theorem mem_minMaxBounds_fiber_iff (hχ : ∀ p, χ (pl p).2.flow = 0)
    {a : ℝ} {k : ℕ} {c₀ : G}
    (h : ∀ c, c ≠ c₀ → (S ∩ {l | χ l = c}).Nonempty →
      a < (hopData Λ pl g).groundEnergy (S ∩ {l | χ l = c})) :
    a ∈ minMaxBounds (hamiltonianKS Λ pl g) S k ↔
      a ∈ minMaxBounds (hamiltonianKS Λ pl g) (S ∩ {l | χ l = c₀}) k := by
  classical
  constructor
  · intro he
    rw [minMaxBounds_eq_minMaxBoundsOn] at he ⊢
    refine mem_minMaxBoundsOn_of_fibers (filter_conserved χ hχ) ?_ he
    intro c hc x hx hne
    have hn : (S ∩ {l | χ l = c}).Nonempty := by
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
      exact ⟨i, (Finsupp.mem_supported ℂ x).mp hx hi⟩
    have hh := h c hc hn
    have h0 : ∀ l, 0 ≤ (hopData Λ pl g).diag l := fun l ↦ by
      simp only [hopData]
      positivity
    rw [← minMaxValue_zero_eq_groundEnergy (hamiltonianKS_apply Λ pl g) h0 hn,
      minMaxValue_eq_minMaxValueOn] at hh
    refine (mul_lt_mul_of_pos_right hh (re_basisInner_self_pos hne)).trans_le ?_
    rw [re_basisInner_self]
    refine minMaxValueOn_mul_le ?_ hx
    rw [← minMaxBounds_eq_minMaxBoundsOn]
    exact ⟨_, fun _ ha ↦ StrongCoupling.neg_le_of_mem_minMaxBounds_hamiltonianKS Λ pl ha⟩
  · rintro ⟨s, W, hs, hW⟩
    exact ⟨s, W, hs.trans Set.inter_subset_left, hW⟩

end LGT.CompactQED
