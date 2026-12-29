/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.ExteriorFlux.String
import LGTLean.Models.YangMills.LinkOrthogonality

/-!
# Norm, orthogonality and energy of exterior strings

The norm and the energy use two different numbers, the dimension
of the exterior power and its quadratic Casimir. Even degenerate
strings are orthogonal whenever their sets of links differ. This
refines the electric calculation of arXiv:1503.02312v2, lines
1127–1157.
-/

open MeasureTheory
open Matrix LGT.QubitEmbedding LGT.RepFunctions
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

variable {N : ℕ} [NeZero N] {V E : Type*} [DecidableEq V] [DecidableEq E]
  {Λ : Lattice V E} {x y : V}
  {α : Type*} [Fintype α] [DecidableEq α] {T : α → lieAlgebra (specialUnitaryHom (Fin N))}

local notation "D₀" => specialUnitaryHom (Fin N)
local notation "G₀" => specialUnitaryGroup (Fin N) ℂ

variable [Fintype V] [Fintype E]

/-- At arbitrary link weights the energy is the sum of the weights
on the string times the Casimir of its exterior power. -/
theorem electric_exteriorString (a : ZMod N) (hT : IsColourBasis T)
    (p : Λ.Path x y) (hp : p.links.card = p.length) (w : E → ℝ) :
    (system Λ (staticPair D₀ (exteriorHom N a.val) x y)).electric
        (fun e ↦ (w e : ℂ) • casimir T) (exteriorString a p hp) =
      (((∑ e ∈ p.links, w e) * fluxCost a : ℝ) : ℂ) • exteriorString a p hp := by
  rw [electric_of_mem_linkEigenspace_on (exteriorString_mem_linkEigenspace a hT p hp)]
  push_cast
  rfl

/-- With the usual common coupling, every path with no repeated
link has electric energy proportional to its length. -/
theorem electric_exteriorString_const (a : ZMod N) (hT : IsColourBasis T)
    (p : Λ.Path x y) (hp : p.links.card = p.length) (g2 : ℝ) :
    (system Λ (staticPair D₀ (exteriorHom N a.val) x y)).electric
        (fun _ ↦ ((g2 : ℂ) / 2) • casimir T) (exteriorString a p hp) =
      ((g2 / 2 * (p.length * fluxCost a) : ℝ) : ℂ) • exteriorString a p hp := by
  have he := electric_exteriorString a hT p hp (fun _ ↦ g2 / 2)
  rw [Finset.sum_const, nsmul_eq_mul, hp, mul_comm _ (g2 / 2), mul_assoc] at he
  simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using he

variable [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- The squared norm is the binomial coefficient, independent of
the length and of the orientations of the links. -/
theorem latticeInner_exteriorString_self [μ.IsOpenPosMeasure]
    (a : ZMod N) (hxy : x ≠ y) (p : Λ.Path x y) (hp : p.links.card = p.length) :
    latticeInner (pairBasis (CompoundIndex N a.val) x y) μ
      (exteriorString a p hp) (exteriorString a p hp) = N.choose a.val := by
  obtain ⟨_, _, _, hT⟩ := exists_isColourBasis_specialUnitary (n := Fin N)
  have hc := (hasEigenEntries_exteriorHom a hT).continuous continuous_specialUnitaryHom
  rw [latticeInner_staticPair μ continuous_specialUnitaryHom hc exteriorHom_unitary hxy p
    (value_exteriorString a p hp), card_compoundIndex]

/-- Strings of nonzero centre character with distinct link supports
are orthogonal in the physical Haar inner product. -/
theorem latticeInner_exteriorString_eq_zero {a : ZMod N} (ha : a ≠ 0)
    (p q : Λ.Path x y) (hp : p.links.card = p.length) (hq : q.links.card = q.length)
    (hne : p.links ≠ q.links) :
    latticeInner (pairBasis (CompoundIndex N a.val) x y) μ
      (exteriorString a p hp) (exteriorString a q hq) = 0 := by
  obtain ⟨_, _, _, hT⟩ := exists_isColourBasis_specialUnitary (n := Fin N)
  exact latticeInner_eq_zero_of_links_ne _ μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective hT (fluxCost_pos ha).ne'
    (exteriorString_mem_linkEigenspace a hT p hp)
    (exteriorString_mem_linkEigenspace a hT q hq) hne

end LGT.YangMills
