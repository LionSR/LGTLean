/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FundamentalLabel
import LGTLean.Models.YangMills.PhysicalHamiltonian
import LGTLean.Models.YangMills.PureGaugeLevels
import LGTLean.Realization.SpecialUnitaryGap

/-!
# The spectrum of the pure `SU(N)` gauge theory at strong coupling

The pure gauge theory with the gauge group `SU(N)`, `N ≥ 2`, and the Hamiltonian

`H = a Σ_e E_e² + Σ_p (β_p tr U_p + h.c.)`, `|β_p| ≤ θ ≤ x₀ a`,

on the gauge-invariant states of a finite lattice whose plaquettes have four steps, without a cutoff
of the links. The eigenvalues `E_0 ≤ E_1 ≤ …` of `H`, with multiplicity, satisfy

`|E_k - E_0 - e_k| ≤ K (θ / a) e_k` for **every** `k`,

for the eigenvalues `e_0 = 0 ≤ e_1 ≤ …` of the electric energy `a Σ_e E_e²`
(`LGT.YangMills.exists_spectrum_specialUnitary`). The constants depend on `N` and on the number of
plaquettes at a link, not on the lattice and not on `k`.

The theorem says nothing on which states belong to a level, and does not compute the `e_k`. For
large `k` the error `K (θ / a) e_k` is larger than the distance of neighbouring levels.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

/-- **The spectrum of the pure `SU(N)` gauge theory at strong coupling.** There is an orthonormal
basis `b` of the functions of a link, the matrix elements of the irreducible representations `J`
with the electric energies `C(J)`, `C(J) = 0` for the trivial one and `C(J) ≥ C_F` for the others,
and there are `x₀ > 0` and `K ≥ 0` that depend on `N` and `q` only, with the following property.
On a finite lattice let the plaquettes have four steps, with at most `q` of them at a link, and let
`0 < a`, `|β_p| ≤ θ ≤ x₀ a`. Let `e_k` and `E_k` be the levels of `a Σ_e E_e²` and of
`H = a Σ_e E_e² + Σ_p (β_p tr U_p + h.c.)` on the gauge-invariant states. If there are `k + 1`
independent gauge-invariant states, then

* `|E_k - E_0 - e_k| ≤ K (θ / a) e_k`;
* there are `k + 1` orthonormal gauge-invariant eigenvectors of `H` with the eigenvalues
  `E_0, …, E_k`, and the energy of a gauge-invariant state orthogonal to them is at least
  `E_{k+1}`. -/
theorem exists_spectrum_specialUnitary {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) (q : ℕ) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))),
      IsIrrepBasis R b ∧ ∃ x₀ K : ℝ, 0 < x₀ ∧ 0 ≤ K ∧ K * x₀ ≤ 1 / 4 ∧
      ∀ {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
        {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {a θ : ℝ},
        (∀ p, (plaq p).2.steps.length = 4) →
        (∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ q) → 0 < a → 0 ≤ θ →
        θ ≤ x₀ * a → (∀ p, ‖β p‖ ≤ θ) → ∀ k : ℕ,
        (levelBounds (invariantLinks b Λ) (fun x ↦ ∑ e, a * C (x e).1) 0 k).Nonempty →
        |level (invariantLinks b Λ) (fun x ↦ ∑ e, a * C (x e).1)
            (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) k -
          level (invariantLinks b Λ) (fun x ↦ ∑ e, a * C (x e).1)
            (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) 0 -
          level (invariantLinks b Λ) (fun x ↦ ∑ e, a * C (x e).1) 0 k| ≤
          K * (θ / a) * level (invariantLinks b Λ) (fun x ↦ ∑ e, a * C (x e).1) 0 k ∧
        ∃ Ψ : Fin (k + 1) → ConfigL2 E (Σ J, d J × d J), (∀ j, Ψ j ∈ invariantLinks b Λ) ∧
          Orthonormal ℂ Ψ ∧
          (∀ (j : Fin (k + 1)) x, ((∑ e, a * C (x e).1 : ℝ) : ℂ) * Ψ j x +
            (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (Ψ j) x =
              level (invariantLinks b Λ) (fun x ↦ ∑ e, a * C (x e).1)
                (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) j * Ψ j x) ∧
          ∀ w ∈ invariantLinks b Λ, (∀ i, ⟪Ψ i, w⟫_ℂ = 0) → ∀ z : ConfigL2 E (Σ J, d J × d J),
            (∀ x, z x = ((∑ e, a * C (x e).1 : ℝ) : ℂ) * w x +
              (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) w x) →
            level (invariantLinks b Λ) (fun x ↦ ∑ e, a * C (x e).1)
              (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) (k + 1) * ‖w‖ ^ 2 ≤
                (⟪w, z⟫_ℂ).re := by
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have hgap := hasLinkGap_specialUnitary hT
  classical
  obtain ⟨b, C, l, o, hb, hlb, hl⟩ := exists_isLinkBasis_irrep μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R hT hgap
  have ho := isTrivialIrrep_of_eq_algebraMap hb hlb.vacuum
  obtain ⟨x₀, K, hx₀, hK, hKx, H⟩ := exists_levels_pureGauge hgap.pos hb hlb hl
    ho.subsingleton q
  refine ⟨b, C, o, hlb, hb, x₀, K, hx₀, hK, hKx, ?_⟩
  intro V E P _ _ _ _ _ Λ plaq β a θ h4 hq ha hθ hθx hβ k hk
  exact ⟨H h4 hq ha hθ hθx hβ k hk, exists_eigenvectors_pureGauge hgap.pos.le hb hlb
    plaq β ha fun j hj ↦ levelBounds_nonempty_of_le (Nat.lt_succ_iff.1 hj) hk⟩

end YangMills

end LGT

end
