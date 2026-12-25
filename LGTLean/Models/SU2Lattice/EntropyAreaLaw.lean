/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicOpen
import LGTLean.Models.SU2Lattice.MassGap
import LGTLean.Reduction.ProductVacuum.EntropyBound

/-!
# The entanglement area law of `SU(2)` lattice gauge theory at strong coupling

The Kogut–Susskind Hamiltonian `H = (g²/2) Σ_e j_e(j_e + 1) + β Σ_p (Tr U_p + Tr U_p†)` with the
spins cut off at `j ≤ N/2`. At strong coupling the entropy of the ground state on a set `A` of
links is at most `4 ρ / k` times the number of links of `A` that share a plaquette with a link
outside `A`. The number `ρ` is the ratio of the magnetic to the electric term in the units of the
convergence condition. The bound holds on every finite lattice and in every dimension of space, and
**it does not depend on the size of the lattice or on the cutoff `N`**. The Rényi entropy of order
`1/2` obeys the same bound.

The entropy is that of the tensor product of the spaces of the links, spanned by the states
`|j m n⟩`. The Hamiltonian acts on all of this space, without the Gauss law. Its ground state is
unique, and it is gauge invariant (`LGT.SU2Lattice.Untruncated.exists_isGappedVacuum`).

**Scope restriction (strong coupling, flux cutoff):** the statement is for `g²` larger than an
explicit multiple of `|β|`, at a fixed lattice spacing, and for a finite cutoff, with a bound
uniform in it. It says nothing about weak coupling or the continuum limit. That the gapped ground
states of two-dimensional gauge theories obey an area law is an assumption of the tensor network
literature; see
`docs/paper-gaps/area_law_strong_coupling.tex` and `docs/conjectures/area_law_2d.md`.

## Main results

* `LGT.SU2Lattice.Untruncated.exists_areaLaw` — on an arbitrary lattice.
* `LGT.SU2Lattice.Untruncated.exists_areaLaw_hypercubicOpen` — on the open hypercubic lattice.
-/

open ManyBody
open scoped Matrix

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)
  {V E P : Type*} [DecidableEq E] [Fintype E] [Fintype P] (Λ : Lattice V E) (N : ℕ)
  (plaq : P → Σ x : V, Λ.Path x x) {g2 β : ℝ} {k d : ℕ}

/-- **The area law of `SU(2)` lattice gauge theory at strong coupling**, on any finite lattice and
with the spins cut off at `j ≤ N/2`. Let the plaquettes have at least one and at most `k` links, let
every link lie in at most `d` plaquettes, and let `4 e |β| (5/2)^k d (k + 1) ≤ ρ (3/8) g²` with
`0 < ρ < 1` and `2 ρ k d ≤ 1`. The Hamiltonian
`H = (g²/2) Σ_e j_e(j_e + 1) + β Σ_p (Tr U_p + Tr U_p†)` on the tensor product of the link spaces
has a unique ground state, with a gap at least `(3/8) g² k/(k + 1)`, and the entropy of the ground
state on every set `A` of links is at most `4 ρ / k` times the number of links of `A` that share a
plaquette with a link outside `A`. No constant depends on the size of the lattice or on `N`. -/
theorem exists_areaLaw [DecidableEq V] [Fintype V] (hg : 0 < g2)
    (h0 : ∀ p, (plaq p).2.length ≠ 0) (hk : ∀ p, (plaq p).2.length ≤ k) (hk1 : 1 ≤ k)
    (hd : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ < 1) (hstrong : 4 * Real.exp 1 * |β| * (5 / 2) ^ k * d * (k + 1) ≤
      ρ * (g2 / 2 * (3 / 4))) (hρk : 2 * ρ * (k * d) ≤ 1) :
    ∃ (E₀ : ℝ) (ψ : EuclideanSpace ℂ (Config fun _ : E ↦ TruncatedLabel N)), ‖ψ‖ = 1 ∧
      IsGapped (hamiltonianMatrix D hD Λ N plaq g2 β) E₀ (g2 / 2 * (3 / 4) * (k / (k + 1))) ∧
      groundSpace (hamiltonianMatrix D hD Λ N plaq g2 β) E₀ = Submodule.span ℂ {ψ} ∧
      ∀ χ ∈ groundSpace (hamiltonianMatrix D hD Λ N plaq g2 β) E₀, ‖χ‖ = 1 → ∀ A : Finset E,
        regionEntropy χ A ≤ renyiEntropy (regionState χ A) (regionState_isHermitian A χ) (1 / 2) ∧
        renyiEntropy (regionState χ A) (regionState_isHermitian A χ) (1 / 2) ≤
          4 * ρ / k * (ProductVacuum.termBoundary (fun p ↦ (plaq p).2.links) A).card := by
  have hA := isLoopFamily_truncatedLoop D hD Λ N
  have hΔ : 0 < g2 / 2 * (3 / 4) := by positivity
  have hle : ρ * (g2 / 2 * (3 / 4)) ≤ g2 / 2 * (3 / 4) := mul_le_of_le_one_left hΔ.le hρ.le
  exact (hA.isWeakPerturbation (plaq := plaq) (β := β) hg h0 hk hk1 hd
    (hstrong.trans hle)).exists_areaLaw hρ0 hρ (le_trans (le_of_eq (by ring)) hstrong) hρk
      (hA.isHermitian plaq g2 β)

/-- **The area law on the open hypercubic lattice** in `n ≥ 2` dimensions of space: if
`40 e |β| (5/2)⁴ (n - 1) ≤ ρ (3/8) g²` with `0 < ρ < 1` and `16 ρ (n - 1) ≤ 1`, the entropy of the
ground state on every set `A` of links is at most `ρ` times the number of links of `A` that share a
plaquette with a link outside `A`, uniformly in the size `L` and in the cutoff. For the square
lattice, `n = 2`, one may take `ρ = 1/16`. -/
theorem exists_areaLaw_hypercubicOpen {L n : ℕ} (hg : 0 < g2) (hn : 1 ≤ n) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ < 1) (hstrong : 40 * Real.exp 1 * |β| * (5 / 2) ^ 4 * (n - 1) ≤
      ρ * (g2 / 2 * (3 / 4))) (hρn : 16 * ρ * (n - 1) ≤ 1) :
    ∃ (E₀ : ℝ) (ψ : EuclideanSpace ℂ (Config fun _ : HypercubicOpenLink L n ↦ TruncatedLabel N)),
      ‖ψ‖ = 1 ∧
      IsGapped (hamiltonianMatrix D hD (hypercubicOpen L n) N (hypercubicOpenSquares L n) g2 β) E₀
        (g2 / 2 * (3 / 4) * (4 / 5)) ∧
      groundSpace (hamiltonianMatrix D hD (hypercubicOpen L n) N (hypercubicOpenSquares L n) g2 β)
        E₀ = Submodule.span ℂ {ψ} ∧
      ∀ χ ∈ groundSpace
        (hamiltonianMatrix D hD (hypercubicOpen L n) N (hypercubicOpenSquares L n) g2 β) E₀,
        ‖χ‖ = 1 → ∀ A,
        regionEntropy χ A ≤ renyiEntropy (regionState χ A) (regionState_isHermitian A χ) (1 / 2) ∧
        renyiEntropy (regionState χ A) (regionState_isHermitian A χ) (1 / 2) ≤
          ρ * (ProductVacuum.termBoundary (fun p ↦ (hypercubicOpenSquares L n p).2.links) A).card :=
    by
  have hlen : ∀ p, (hypercubicOpenSquares L n p).2.length = 4 := fun p ↦ by
    simp [hypercubicOpenSquares, hypercubicOpenPlaquette, Lattice.Path.length,
      Lattice.Path.length_cast]
  have hc : ((2 * (n - 1) : ℕ) : ℝ) = 2 * (n - 1) := by
    push_cast [Nat.cast_sub hn]
    ring
  have h := exists_areaLaw D hD (hypercubicOpen L n) N (k := 4) (d := 2 * (n - 1))
    (hypercubicOpenSquares L n) (g2 := g2) (β := β) hg (fun p ↦ by simp [hlen])
    (fun p ↦ (hlen p).le) (by norm_num) card_filter_mem_links_hypercubicOpenSquares_le hρ0 hρ
    (by rw [hc]; push_cast; linarith) (by rw [hc]; push_cast; linarith)
  have e1 : ((4 : ℕ) : ℝ) / ((4 : ℕ) + 1) = 4 / 5 := by norm_num
  have e2 : 4 * ρ / ((4 : ℕ) : ℝ) = ρ := by push_cast; ring
  simpa only [e1, e2] using h

end Untruncated

end SU2Lattice

end LGT

end
