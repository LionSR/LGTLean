/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballDispersion
import LGTLean.Models.YangMills.GlueballIsolated

/-!
# The mass gap of the pure `SU(N)` gauge theory on the infinite lattice

For the group `SU(N)`, `N ≥ 2`, at strong coupling, `H = a Σ_e E_e² + Σ_p (β tr U_p + h.c.)` on the
lattice `ℤ^D`, `D ≥ 2`, in the gauge-invariant sector of the Hilbert space of the vacuum, the mass
gap is `m = 4 a C_F + O(|β|)`, the electric energy of the four links of a plaquette in the
defining representation with the quadratic Casimir operator `C_F`, and it is the energy of a state
of one glueball (`LGT.YangMills.exists_mass_gap_specialUnitary`). The next order is known for
`SU(2)` (`LGTLean/Examples/GlueballMass.lean`) and for `SU(3)`
(`LGTLean/Examples/GlueballSplittingInfinite.lean`).

The statement is that of `LGT.YangMills.exists_mass_gap_first_order` for the bands of
`LGT.YangMills.exists_isCovariantBand`. The lattice spacing is fixed and the coupling is strong.
Nothing is said on the continuum limit.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

/-- **The mass gap of the pure `SU(N)` gauge theory at strong coupling**, `N ≥ 2`, on the infinite
lattice `ℤ^D`, `D ≥ 2`. There are an orthonormal basis `b` of the functions of a link and constants
`x₀, K, g > 0` that depend on `N` and `D` only, with the following property. Let `0 < a`,
`0 < θ ≤ x₀ a` and `|β| ≤ θ`, and let `H` be the Hamiltonian of the infinite lattice with the
electric coefficient `a` and the coupling `β` of all plaquettes, in the gauge-invariant sector of
the Hilbert space of the vacuum. There is a number `m > 0` such that

* `m` is a point of the spectrum of `H`, and every other point is `0` or a real number larger than
  `m`;
* `|m - 4 a C_F| ≤ K θ`, with `C_F = (N² - 1) / (2 N)`;
* every point of the spectrum is `0`, or a real number at a distance of at most `K θ` from
  `4 a C_F`, or a real number of at least `a (4 C_F + g)`. -/
theorem exists_mass_gap_specialUnitary {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))),
      IsIrrepBasis R b ∧ ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧
      ∀ {β : ℂ} {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a → ‖β‖ ≤ θ →
        ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin N)) D (fundamentalCasimir (Fin N)) a β
            (1 / 2)) (m : ℝ), 0 < m ∧
          (m : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator ∧
          (∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator,
            z = 0 ∨ z.im = 0 ∧ m ≤ z.re) ∧
          |m - 4 * a * fundamentalCasimir (Fin N)| ≤ K * θ ∧
          ∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator, z = 0 ∨ ∃ e : ℝ, z = e ∧
            (|e - 4 * a * fundamentalCasimir (Fin N)| ≤ K * θ ∨
              a * (4 * fundamentalCasimir (Fin N) + g) ≤ e) := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have hc : 0 < fundamentalCasimir (Fin N) := (hasLinkGap_specialUnitary hT).pos
  obtain ⟨b, C, l, o, hR, hb, hl⟩ := exists_isLinkBasis_irrep μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R hT
      (hasLinkGap_specialUnitary hT)
  obtain ⟨x₀, K, g, hx₀, hK, hg, H⟩ := exists_isCovariantBand hN hT hR hb hl D
  have : Nonempty (GlueballIndex N D) :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.2 zero_lt_one⟩, ⟨0, by split_ifs <;> omega⟩⟩
  obtain ⟨x₁, K', hx₁, hK', Hx⟩ := exists_mass_gap_first_order (hb := hb) (Q := GlueballIndex N D)
    (dir := Prod.fst) (ori := fun q ↦ orientationOf q.2) hR hT hc hx₀ hK hg
      fun {β a θ} ha hθ hθx hβ L _ hL ↦
        ⟨_, H (β := fun _ ↦ β) hL ha hθ hθx (fun _ ↦ hβ) rfl⟩
  exact ⟨b, C, o, hb, hR, x₁, K', g / 2, hx₁, hK', by positivity, Hx⟩

end YangMills

end LGT

end
