/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.ExteriorFlux.StringInner
import LGTLean.Models.YangMills.ExteriorFlux.WeightedSpectrum

/-!
# The static electric potential of an exterior pair

For the untruncated `SU(N)` link and a conjugate pair of exterior
charges, the lowest physical electric eigenvalue is the corresponding
exterior Casimir times the weighted distance. At a common coupling the
next possible eigenvalue is separated by a graph-independent amount.

This extends the electric string calculation of arXiv:1503.02312v2,
lines 1127–1157. The result is on the algebraic physical space, with
no magnetic term and no dynamical matter.
-/

open Matrix LGT.QubitEmbedding LGT.RepFunctions
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

variable {N : ℕ} [NeZero N] {V E : Type*} [LinearOrder V] [DecidableEq E]
  {Λ : Lattice V E} {x y : V} {a : ZMod N}
  {α : Type*} [Fintype α] [DecidableEq α] {T : α → lieAlgebra (specialUnitaryHom (Fin N))}

local notation "D₀" => specialUnitaryHom (Fin N)
local notation "G₀" => specialUnitaryGroup (Fin N) ℂ

variable [Fintype V] [Fintype E]

/-- Exact energy at arbitrary positive link weights. The endpoints
are distinct and the exterior degree is nonzero modulo `N`. -/
theorem isLeast_electric_exteriorPair (ha : a ≠ 0) (hT : IsColourBasis T)
    (hxy : x ≠ y) {w : E → ℝ} (hw : ∀ e, 0 < w e)
    (p : Λ.Path x y) (hp : p.IsMinWeight w) :
    IsLeast {t : ℝ | ∃ ψ ∈ (system Λ (staticPair D₀ (exteriorHom N a.val) x y)).physical,
      ψ ≠ 0 ∧ (system Λ (staticPair D₀ (exteriorHom N a.val) x y)).electric
        (fun e ↦ (w e : ℂ) • casimir T) ψ = (t : ℂ) • ψ}
      ((∑ e ∈ p.links, w e) * fluxCost a) := by
  constructor
  · exact ⟨_, exteriorString_mem_physical a hxy p hp.1, exteriorString_ne_zero a hxy p hp.1,
      electric_exteriorString a hT p hp.1 w⟩
  rintro t ⟨ψ, hψ, hne, hE⟩
  obtain ⟨z, hz, _⟩ := exists_centre_rootN (N := N)
  obtain ⟨r, hr, h⟩ := centralMinimum_le_eigenvalue (pairBasis (CompoundIndex N a.val) x y)
    (fun e ↦ (hw e).le) hT hz (exterior_charge a hxy hz) hψ hne hE
  rw [Complex.ofReal_inj] at hr
  rw [centralMinimum_weighted_pair (neg_ne_zero.mpr ha) hw hp, fluxCost_neg, ← hr] at h
  exact h

/-- At a positive common coupling the shortest exterior string
attains the least physical energy. All remaining eigenvalues lie
at least `(g²/2) P_N` above it, where `P_N = 3/4` for `N = 2` and
`P_N = (N+1)/N` otherwise. There may be several shortest strings. -/
theorem electric_exteriorPair_gap (ha : a ≠ 0) (hT : IsColourBasis T)
    (hxy : x ≠ y) {g2 : ℝ} (hg : 0 < g2)
    (p : Λ.Path x y) (hp : ∀ q : Λ.Path x y, p.length ≤ q.length) :
    let S := {t : ℝ | ∃ ψ ∈ (system Λ (staticPair D₀ (exteriorHom N a.val) x y)).physical,
      ψ ≠ 0 ∧ (system Λ (staticPair D₀ (exteriorHom N a.val) x y)).electric
        (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) ψ = (t : ℂ) • ψ}
    let u := g2 / 2 * (p.length * fluxCost a)
    IsLeast S u ∧ ∀ t ∈ S, t ≠ u → u + g2 / 2 * linkPrice N ≤ t := by
  have hh (t : ℝ) (ht : ∃ ψ ∈ (system Λ (staticPair D₀ (exteriorHom N a.val) x y)).physical,
      ψ ≠ 0 ∧ (system Λ (staticPair D₀ (exteriorHom N a.val) x y)).electric
        (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) ψ = (t : ℂ) • ψ) :
      t = g2 / 2 * (p.length * fluxCost a) ∨
        g2 / 2 * (p.length * fluxCost a) + g2 / 2 * linkPrice N ≤ t := by
    obtain ⟨ψ, hψ, hne, hE⟩ := ht
    have hN : 2 ≤ N := by
      have := a.val_lt
      have hv : a.val ≠ 0 := mt (ZMod.val_eq_zero a).mp ha
      omega
    obtain ⟨z, hz, _⟩ := exists_centre_rootN (N := N)
    obtain ⟨r, hr, h⟩ := electric_pair_dichotomy (pairBasis (CompoundIndex N a.val) x y)
      hN (neg_ne_zero.mpr ha) hp hT hz (exterior_charge a hxy hz) hψ hne hg hE
    rw [Complex.ofReal_inj] at hr
    rw [← hr, fluxCost_neg, mul_add] at h
    exact h
  have he := p.card_links_eq_length_of_shortest hp
  refine ⟨⟨⟨_, exteriorString_mem_physical a hxy p he, exteriorString_ne_zero a hxy p he,
    electric_exteriorString_const a hT p he g2⟩, ?_⟩, fun t ht hne ↦ (hh t ht).resolve_left hne⟩
  intro t ht
  rcases hh t ht with h | h
  · exact h.ge
  have hpos : 0 ≤ linkPrice N := by
    rw [linkPrice]
    split <;> positivity
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hpos)) h

end LGT.YangMills
