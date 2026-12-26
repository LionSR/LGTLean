/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicBlocks
import LGTLean.Gauge.Lattices.HypercubicOpenPathDistance
import LGTLean.Models.FluxMatter.StrongCouplingGap

/-!
# Lattice QED with staggered fermions at strong coupling

Kogut–Susskind lattice QED on the open hypercubic lattice `{0, …, L - 1}^d`,

`H = (g²/2) Σ_e l_e² - (1/(2g²)) Σ_p (U_p + U_p†) + M Σ_v (-1)^{|v|} n_v +
  Σ_e (t_e ψ†_{src e} U_e ψ_{dst e} + h.c.)`,   `|v| = v_1 + … + v_d`,

with one fermionic mode at every vertex, integer fluxes without truncation, any phases of the
hopping amplitudes, `|t_e| ≤ κ`, and Gauss' law `(div l)_v = n_v - (1 - (-1)^{|v|})/2`. Let `M ≥ 0`,
the massless theory `M = 0` included. If

`192 d (4d + 1) (2d - 1) e v < g²`,   `v = max(κ, 1/g²)`, `e` Euler's number,

then among the states that obey Gauss' law the ground state is unique, and the gap above it is at
least `g²/2 - 24 d (2d - 1) e v`, whatever the size of the lattice
(`LGT.StaggeredQED.exists_isGappedGroundStateOn`). The value `g²/2` is the energy of one link of
flux, whose ends carry a fermion and an antifermion.

The Hamiltonian is that of arXiv:1503.02312, lines 450–530 and 1960–2010, with the staggered static
charges and masses of Kogut and Susskind. For the behaviour of lattice gauge theories at strong
coupling see the reference in `LGTLean/Examples/CompactQEDStrongCoupling.lean`. The statement for
the Hamiltonian with fermions, the proof, which removes the signs of the fermions as in
arXiv:1805.05347 (`LGTLean/Models/FluxMatter/FluxSigns.lean`), and the constants are the library's
own; the condition on `g` is far from optimal. Nothing is said about weak coupling or a continuum
limit.

## Main definitions

* `LGT.StaggeredQED.vacuum`, `LGT.StaggeredQED.mass` — the occupations of the state without flux and
  the staggered masses.

## Main results

* `LGT.StaggeredQED.exists_isGappedGroundStateOn` — **the mass gap of lattice QED with staggered
  fermions at strong coupling**.
-/

open Finset
open scoped lp

noncomputable section

namespace LGT

/-- **Every vertex of the open hypercubic lattice is an end of at most `2d` links.** -/
theorem card_star_hypercubicOpen_le {L d : ℕ} (v : Fin d → Fin L) :
    (FluxMatter.star (hypercubicOpen L d) v).card ≤ 2 * d := by
  rw [FluxMatter.star, filter_or]
  refine (card_union_le _ _).trans ((add_le_add (b := d) (d := d) ?_ ?_).trans_eq
    (two_mul d).symm)
  · refine (card_le_card_of_injOn (fun e ↦ e.1.2) (t := univ) (fun _ _ ↦ mem_coe.2 (mem_univ _))
      fun e he e' he' h ↦ ?_).trans_eq (by simp)
    have h1 : e.1.1 = v := (mem_filter.1 (mem_coe.1 he)).2
    have h2 : e'.1.1 = v := (mem_filter.1 (mem_coe.1 he')).2
    exact Subtype.ext (Prod.ext (h1.trans h2.symm) h)
  · refine (card_le_card_of_injOn (fun e ↦ e.1.2) (t := univ) (fun _ _ ↦ mem_coe.2 (mem_univ _))
      fun e he e' he' h ↦ ?_).trans_eq (by simp)
    have h1 : hypercubicOpenStep e.1.1 e.1.2 e.2 = v := (mem_filter.1 (mem_coe.1 he)).2
    have h2 : hypercubicOpenStep e'.1.1 e'.1.2 e'.2 = v := (mem_filter.1 (mem_coe.1 he')).2
    obtain ⟨⟨x, μ⟩, hx⟩ := e
    obtain ⟨⟨x', μ'⟩, hx'⟩ := e'
    obtain rfl : μ = μ' := h
    exact Subtype.ext (Prod.ext (hypercubicOpenStep_injective (h1.trans h2.symm)) rfl)

namespace StaggeredQED

open FluxMatter FluxTail

variable {L d : ℕ}

/-- The occupations of the state without flux: the odd vertices are occupied. -/
def vacuum (v : Fin d → Fin L) : Bool := decide (hypercubicOpenParity v = 1)

/-- The staggered mass `(-1)^{|v|} M`. -/
def mass (M : ℝ) (v : Fin d → Fin L) : ℝ := if vacuum v then -M else M

variable (L) in
/-- **The mass gap of lattice QED with staggered fermions at strong coupling.** On the open
hypercubic lattice `{0, …, L - 1}^d`, `d ≥ 1`, let the mass be `M ≥ 0`, the hopping amplitudes
`|t_e| ≤ v` with arbitrary phases, `1/g² ≤ v` and `192 d (4d + 1) (2d - 1) e v < g²`. Among the
states that obey Gauss' law with the staggered static charges there is a unique ground state, and
the gap above it is at least `g²/2 - 24 d (2d - 1) e v`, whatever the size of the lattice. The
fluxes are not truncated, and the result does not depend on the order of the vertices in the
definition of the fermions. -/
theorem exists_isGappedGroundStateOn [LinearOrder (Fin d → Fin L)] (hd : 0 < d) {g M v : ℝ}
    (hg : g ≠ 0) (hM : 0 ≤ M) {t : HypercubicOpenLink L d → ℂ} (hv : (g ^ 2)⁻¹ ≤ v)
    (ht : ∀ e, ‖t e‖ ≤ v)
    (hsmall : 192 * (d * (4 * d + 1) * (2 * d - 1)) * Real.exp 1 * v < g ^ 2) :
    ∃ Ω, (hopData (hypercubicOpen L d) hypercubicOpenSquare g (mass M) t).IsGappedGroundStateOn
      (vacuumSector (hypercubicOpen L d) vacuum) Ω
      ((hopData (hypercubicOpen L d) hypercubicOpenSquare g (mass M) t).groundEnergy
        (vacuumSector (hypercubicOpen L d) vacuum))
      (g ^ 2 / 2 - 24 * (d * (2 * d - 1)) * Real.exp 1 * v) := by
  have h1 : ((2 * (d - 1) : ℕ) : ℝ) + 1 = 2 * d - 1 := by
    rw [Nat.cast_mul, Nat.cast_sub hd]
    push_cast
    ring
  have h2 := exists_isGappedGroundStateOn_vacuumSector (Λ := hypercubicOpen L d)
    (plaq := hypercubicOpenSquare) (m := mass M) (t := t) (s := vacuum) hg
    hypercubicOpen_src_ne_dst (fun v ↦ by
      rw [excitationMass, mass]
      split_ifs <;> simpa using hM)
    (z := 2 * d) (b := 4) (q := 2 * (d - 1))
    card_star_hypercubicOpen_le (by norm_num)
    card_filter_flow_square_le card_filter_flow_hypercubicOpenSquare_le
    ((by positivity : 0 ≤ (g ^ 2)⁻¹).trans hv) (fun _ ↦ hv) ht (by
      rw [h1]
      push_cast
      linarith)
  rw [h1] at h2
  push_cast at h2
  have h3 : g ^ 2 / 2 - 12 * (2 * d * (2 * d - 1)) * Real.exp 1 * v =
      g ^ 2 / 2 - 24 * (d * (2 * d - 1)) * Real.exp 1 * v := by ring
  rwa [h3] at h2

end StaggeredQED

end LGT
