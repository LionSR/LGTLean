/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StaggeredQEDStrongCoupling
import LGTLean.Models.SU2Lattice.HoppingGap
import LGTLean.Realization.SU2PeterWeyl

/-!
# `SU(2)` lattice gauge theory with staggered fermions at strong coupling

The Kogut–Susskind Hamiltonian with the gauge group `SU(2)` and one staggered fermion with two
colours at every vertex,

`H = (g²/2) Σ_e j_e (j_e + 1) + Σ_p (β_p tr W_p + h.c.) + M Σ_v (-1)^{|v|} n_v +
  Σ_e (t_e ψ†_{src e} U_e ψ_{dst e} + h.c.)`,   `|v| = v_1 + … + v_d`,

without truncation of the spins `j_e`, with any phases of the hopping amplitudes, such as those of
staggered fermions in `d > 1`. Let `M > 0` and `Δ = min(M, 3 g²/8)`.

* **On the open hypercubic lattice** `{0, …, L - 1}^d` let `128 |β_p| ≤ v`, `8 √2 |t_e| ≤ v` and
  `16 d (4d + 1) (2d - 1) e v < Δ`, with Euler's number `e`. There is a unique ground state `ψ`,
  `ψ` is gauge invariant, the gap over all static charges is at least
  `Δ - 8 d (2d - 1) e v`, and that among the gauge-invariant states at least
  `2 (Δ - 8 d (2d - 1) e v)`, whatever the size of the lattice
  (`LGT.StaggeredSU2.exists_gapped_groundState`).
* **On the open chain** with `L + 1` vertices, without magnetic terms, let `|t_e| ≤ t₀` and
  `160 √2 e t₀ < Δ`. The two gaps are at least `Δ - 32 √2 e t₀` and `2 (Δ - 32 √2 e t₀)`
  (`LGT.StaggeredSU2.exists_gapped_groundState_chain`).

The theorems need `M > 0`: for `M = 0` and `t = β = 0` all configurations of empty and doubly
occupied vertices without spin on the links have the least energy. For lattice QED the corresponding
theorem holds for `M = 0` (`LGTLean/Examples/StaggeredQEDStrongCoupling.lean`), since there Gauss'
law fixes the occupations of a state without flux.

The Hamiltonian is that of J. Kogut and L. Susskind, Phys. Rev. D 11 (1975) 395. The theory on the
chain was studied with matrix product states by M. C. Bañuls, K. Cichy, J. I. Cirac, K. Jansen and
S. Kühn, arXiv:1707.06434. The theorems are the library's own and are proved in
`LGTLean/Models/SU2Lattice/HoppingGap.lean`; the conditions on the couplings are far from optimal,
and nothing is said about weak coupling or a continuum limit.

## Main results

* `LGT.StaggeredSU2.exists_gapped_groundState` — **the mass gap of `SU(2)` lattice gauge theory with
  staggered fermions at strong coupling**, in any dimension.
* `LGT.StaggeredSU2.exists_gapped_groundState_chain` — the same on the open chain.
-/

open ManyBody Matrix
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace StaggeredSU2

open SU2Lattice SU2Lattice.Untruncated SU2Irreps FluxTail Schwinger

theorem det_su2Hom (g : SU2) : (doublet g).det = 1 := (mem_specialUnitaryGroup_iff.1 g.2).2

theorem conjTranspose_mul_su2Hom (g : SU2) : (doublet g)ᴴ * doublet g = 1 :=
  mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 g.2).1

/-- The element `-1` of `SU(2)`. -/
theorem exists_su2Hom_eq_neg_one : ∃ z : SU2, doublet z = -1 :=
  ⟨⟨-1, mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff'.2 (by simp), by simp [det_neg]⟩⟩, rfl⟩

variable {d L : ℕ} {g2 M v : ℝ}

theorem abs_mass (M : ℝ) (x : Fin d → Fin L) : |StaggeredQED.mass M x| = |M| := by
  rw [StaggeredQED.mass]
  split_ifs
  · exact abs_neg M
  · rfl

variable (L) in
/-- **The mass gap of `SU(2)` lattice gauge theory with staggered fermions at strong coupling.** On
the open hypercubic lattice `{0, …, L - 1}^d`, `d ≥ 1`, let the staggered mass be `M > 0`, let
`128 |β_p| ≤ v` and `8 √2 |t_e| ≤ v` with arbitrary phases of the hopping amplitudes, and let
`16 d (4d + 1) (2d - 1) e v < Δ = min(M, 3 g²/8)`. There is a normalized gauge-invariant ground
state `ψ` over all static charges, unique up to a factor, with a gap of at least
`Δ - 8 d (2d - 1) e v`; and the energy of the gauge-invariant states of finite support orthogonal to
`ψ` is at least `(E₀ + 2 (Δ - 8 d (2d - 1) e v)) ‖·‖²`. The constants do not depend on `L`, the
spins on the links are not truncated, and the order of the vertices in the definition of the
fermions is arbitrary. -/
theorem exists_gapped_groundState [LinearOrder (Fin d → Fin L)] (hd : 0 < d) (hg : 0 < g2)
    (hM : 0 < M) (hv : 0 ≤ v) {β : HypercubicOpenSquare L d → ℂ} (hβ : ∀ p, 128 * ‖β p‖ ≤ v)
    {t : HypercubicOpenLink L d → ℂ} (ht : ∀ e, 8 * √2 * ‖t e‖ ≤ v)
    (hsmall : 16 * (d * (4 * d + 1) * (2 * d - 1)) * Real.exp 1 * v < min M (3 * g2 / 8)) :
    ∃ ψ, IsGappedGroundStateIn (configBasis _ _)
        (hermitianHamiltonian doublet det_su2Hom (hypercubicOpen L d) hypercubicOpenSquare β g2
          (StaggeredQED.mass M) t) Set.univ
        (min M (3 * g2 / 8) - 8 * (d * (2 * d - 1)) * Real.exp 1 * v) ψ ∧
      (∀ g, extendL2 (configBasis _ _)
        ((RepBasis.system doublet (normCoupling doublet det_su2Hom) (hypercubicOpen L d)).gauge g :
          Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) _ _)) ψ = ψ) ∧
      ∀ Ψ, (∀ g, ((RepBasis.system doublet (normCoupling doublet det_su2Hom)
          (hypercubicOpen L d)).gauge g :
            Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) _ _)) Ψ = Ψ) →
        ⟪ψ, toL2 (configBasis _ _) Ψ⟫_ℂ = 0 →
        (groundEnergy doublet det_su2Hom (hypercubicOpen L d) hypercubicOpenSquare β g2
            (StaggeredQED.mass M) t Set.univ +
          2 * (min M (3 * g2 / 8) - 8 * (d * (2 * d - 1)) * Real.exp 1 * v)) *
            (basisInner (configBasis _ _) Ψ Ψ).re ≤
          (basisInner (configBasis _ _) Ψ (hermitianHamiltonian doublet det_su2Hom
            (hypercubicOpen L d) hypercubicOpenSquare β g2 (StaggeredQED.mass M) t Ψ)).re := by
  obtain ⟨z, hz⟩ := exists_su2Hom_eq_neg_one
  have h1 : ((2 * (d - 1) : ℕ) : ℝ) + 1 = 2 * d - 1 := by
    rw [Nat.cast_mul, Nat.cast_sub hd]
    push_cast
    ring
  have h := exists_gapped_groundState_hopping (D := doublet) (hD := det_su2Hom)
    (Λ := hypercubicOpen L d) (plaq := hypercubicOpenSquare) (β := β) (t := t)
    (m := StaggeredQED.mass M) hg hM (fun x ↦ by rw [abs_mass]; exact le_abs_self M)
    hypercubicOpen_src_ne_dst (z := 2 * d) (q := 2 * (d - 1)) (k₀ := 4) (k := 8 * d)
    (fun x ↦ le_of_eq_of_le (congrArg Finset.card (Finset.filter_congr_decidable _ _ _))
      (card_star_hypercubicOpen_le x))
    (fun p ↦ by rw [length_hypercubicOpenSquare]; norm_num)
    (fun p ↦ (length_hypercubicOpenSquare p).le) card_filter_mem_links_hypercubicOpenSquare_le
    (by omega) (by omega) hv (fun p ↦ by
      rw [sqrt_eight_pow_four]
      linarith [hβ p]) ht (by
      rw [h1]
      push_cast
      linarith) conjTranspose_mul_su2Hom
  rw [h1] at h
  push_cast at h
  have h3 : 4 * (2 * d * (2 * d - 1)) * Real.exp 1 * v =
      8 * (d * (2 * d - 1)) * Real.exp 1 * v := by ring
  rw [h3] at h
  obtain ⟨ψ, h4, h5, h6⟩ := h
  exact ⟨ψ, h4, h6, fun Ψ hΨ h0 ↦ le_energy_of_gauge hz h4 h5 hΨ h0⟩

/-- The staggered mass `(-1)^v M` on the chain. -/
def chainMass (M : ℝ) (v : Fin (L + 1)) : ℝ := (-1) ^ (v : ℕ) * M

variable (L) in
/-- **The mass gap of `SU(2)` lattice gauge theory with staggered fermions in one space dimension.**
On the open chain with `L + 1` vertices let the staggered mass be `M > 0`, let `|t_e| ≤ t₀` and
`160 √2 e t₀ < Δ = min(M, 3 g²/8)`. There is a normalized gauge-invariant ground state `ψ` over all
static charges, unique up to a factor, with a gap of at least `Δ - 32 √2 e t₀`, and the energy of
the gauge-invariant states of finite support orthogonal to `ψ` is at least
`(E₀ + 2 (Δ - 32 √2 e t₀)) ‖·‖²`, for every length `L`. -/
theorem exists_gapped_groundState_chain (hg : 0 < g2) (hM : 0 < M) {t : Fin L → ℂ} {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (ht : ∀ e, ‖t e‖ ≤ t₀)
    (hsmall : 160 * √2 * Real.exp 1 * t₀ < min M (3 * g2 / 8)) :
    ∃ ψ, IsGappedGroundStateIn (configBasis _ _)
        (chainHamiltonian doublet det_su2Hom g2 (chainMass M) t) Set.univ
        (min M (3 * g2 / 8) - 32 * √2 * Real.exp 1 * t₀) ψ ∧
      (∀ g, extendL2 (configBasis _ _)
        ((RepBasis.system doublet (normCoupling doublet det_su2Hom) (chain L)).gauge g :
          Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) _ _)) ψ = ψ) ∧
      ∀ Ψ, (∀ g, ((RepBasis.system doublet (normCoupling doublet det_su2Hom) (chain L)).gauge g :
            Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) _ _)) Ψ = Ψ) →
        ⟪ψ, toL2 (configBasis _ _) Ψ⟫_ℂ = 0 →
        (groundEnergyOn (configBasis _ _) (chainHamiltonian doublet det_su2Hom g2 (chainMass M) t)
            Set.univ + 2 * (min M (3 * g2 / 8) - 32 * √2 * Real.exp 1 * t₀)) *
            (basisInner (configBasis _ _) Ψ Ψ).re ≤
          (basisInner (configBasis _ _) Ψ
            (chainHamiltonian doublet det_su2Hom g2 (chainMass M) t Ψ)).re := by
  obtain ⟨z, hz⟩ := exists_su2Hom_eq_neg_one
  obtain ⟨ψ, h4, h5, h6⟩ := SU2Lattice.Untruncated.exists_gapped_groundState_chain (D := doublet)
    (hD := det_su2Hom) (m := chainMass M) hg hM (fun v ↦ by
      rw [chainMass, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact le_abs_self M) ht₀ ht hsmall conjTranspose_mul_su2Hom
  exact ⟨ψ, h4, h6, fun Ψ hΨ h0 ↦ le_energy_of_gauge hz h4 h5 hΨ h0⟩

end StaggeredSU2

end LGT
