/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.ExteriorFlux.QuadraticPotential
import LGTLean.Models.YangMills.TransverseString

/-!
# Kogut–Susskind normalization on square lattices

Use the physical static Hamiltonian, with electric weight `g²/2` and
each oriented trace weighted by `-1/(2g²)`, as in arXiv:1503.02312v2,
`eq:KS_Ham`. The deduction in units of electric weight scales as `g⁻⁸`.
The extra hypothesis on the plaquettes excludes traversing a link twice.
-/

open Matrix ManyBody MeasureTheory LGT.RepFunctions LGT.QubitEmbedding

noncomputable section

namespace LGT.YangMills

variable {N m : ℕ} {g2 : ℝ}

/-- Loss per unit length in units of `g²/2`. -/
def squareStringLoss (a : ZMod N) (g2 : ℝ) (m : ℕ) : ℝ :=
  squarePackingLoss N m (unforcedPrice a) (fundamentalCasimir (Fin N)) g2

variable [NeZero N] {V E : Type*} [LinearOrder V] [Fintype V]
  [DecidableEq E] [Fintype E] {Λ : Lattice V E} {x y : V} {a : ZMod N}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}
  {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x}

local notation "D₀" => specialUnitaryHom (Fin N)
local notation "G₀" => specialUnitaryGroup (Fin N) ℂ
local notation "M₀" => staticPair D₀ (exteriorHom N a.val) x y

variable [MeasurableSpace G₀] [BorelSpace G₀] (μ : Measure G₀)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]

/-- **Quadratic string bound for the static Hamiltonian.** On square
plaquettes the loss from the electric law is of relative order `g⁻⁸`
at fixed charge, rank and incidence, uniformly in the distance and volume.
The vacuum energy is that of the interacting pure gauge system. -/
theorem groundEnergy_exteriorPair_quadratic (hT : IsColourBasis T) (hxy : x ≠ y)
    (ha : a ≠ 0) {p : Λ.Path x y}
    (hheight : HasStringHeight Λ plaq x y p.length a.valMinAbs.natAbs)
    (hp : ∀ i, (plaq i).2.links.card = (plaq i).2.length)
    (hlen : ∀ i, (plaq i).2.length ≤ 4)
    (hcard : ∀ e, (Finset.univ.filter fun i ↦ e ∈ (plaq i).2.links).card ≤ 2 * m)
    (hg : 0 < g2) (hs : 1024 * Real.exp 1 * N * m ^ 2 ≤ unforcedPrice a * g2 ^ 2) :
    let E₀ := groundEnergy Λ (noMatter V D₀) (noMatterBasis V) μ (hamiltonian Λ hT g2 plaq)
    groundEnergy Λ M₀ (pairBasis (CompoundIndex N a.val) x y) μ
        (staticHamiltonian Λ M₀ T g2 plaq) ∈
      Set.Icc (E₀ + g2 / 2 * (fluxCost a - squareStringLoss a g2 m) * p.length)
        (E₀ + g2 / 2 * fluxCost a * p.length) := by
  have hN : 2 ≤ N := two_le_of_residue_ne_zero ha
  letI : Fact (1 < N) := ⟨hN⟩
  have hp' := (le_mul_of_one_le_left (unforcedPrice_pos ha).le one_le_two).trans
    (two_mul_unforcedPrice_le a)
  obtain ⟨hstrong, hsmall⟩ := square_packing_parameters hp' hg hs
  have hc := isStrongCoupling_of_length_le_four Λ N (hasLinkGap_specialUnitary hT).pos
    hlen hcard hg hstrong
  have h := exteriorPotential_quadratic μ hxy ha (half_pos hg) hp hc hsmall hT (p := p) hheight
  simp only [exteriorPotential, ← staticHamiltonian_eq_couplingHamiltonian,
    staticHamiltonian_noMatter Λ hT, packingError_eq_squarePackingLoss, Set.mem_Icc] at h
  dsimp only [squareStringLoss]
  constructor <;> linarith only [h.1, h.2]

end LGT.YangMills
