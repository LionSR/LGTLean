/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.ExteriorFlux.String
import LGTLean.Models.YangMills.LinkOrthogonality

/-!
# Norm, orthogonality and energy of exterior strings

*Setting.* On a finite lattice with `SU(N)` link variables there are two static charges, in the
`a`-th exterior power of the defining representation at the vertex `x` and its conjugate at `y`
(`staticPair`), for a residue `a ∈ ℤ/N`. The electric energy is `∑_e w_e E_e²`, where `E²` has the
value `fluxCost a = (N + 1) a (N - a) / (2 N)` on the exterior power. For a path `p` from `x` to `y`
that visits no link twice, `exteriorString a p` is the state of the two charges joined by the Wilson
line along `p` in this representation (`String.lean`).

These states are eigenvectors of the electric energy, `∑_e w_e E_e²` having the value
`fluxCost a · ∑_{e ∈ p} w_e`; this refines the electric calculation of arXiv:1503.02312v2, lines
1127–1157. Their squared norm, for `x ≠ y`, is the dimension `binom(N, a)` of the exterior power,
independently of the length and of the orientations of the links. For `a ≠ 0` the states of two
paths with different sets of links are orthogonal, also if their energies are equal.

## Main results

* `LGT.YangMills.electric_exteriorString`, `LGT.YangMills.electric_exteriorString_const`: the
  energy.
* `LGT.YangMills.latticeInner_exteriorString_self`,
  `LGT.YangMills.latticeInner_exteriorString_eq_zero`: norm and orthogonality.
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

/-- For arbitrary link weights the string along `p` is an eigenvector of `∑_e w_e E_e²` with the
eigenvalue `(∑_{e ∈ p} w_e) · fluxCost a`. -/
theorem electric_exteriorString (a : ZMod N) (hT : IsColourBasis T)
    (p : Λ.Path x y) (hp : p.links.card = p.length) (w : E → ℝ) :
    (system Λ (staticPair D₀ (exteriorHom N a.val) x y)).electric
        (fun e ↦ (w e : ℂ) • casimir T) (exteriorString a p hp) =
      (((∑ e ∈ p.links, w e) * fluxCost a : ℝ) : ℂ) • exteriorString a p hp := by
  rw [electric_of_mem_linkEigenspace_on (exteriorString_mem_linkEigenspace a hT p hp)]
  push_cast
  rfl

/-- For the common coupling `g² / 2` the string along `p` has the electric energy
`(g² / 2) · length p · fluxCost a`. -/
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

/-- For `x ≠ y` the squared norm of the string is the binomial coefficient `binom(N, a)`, the
dimension of the charge, independently of the path. -/
theorem latticeInner_exteriorString_self [μ.IsOpenPosMeasure]
    (a : ZMod N) (hxy : x ≠ y) (p : Λ.Path x y) (hp : p.links.card = p.length) :
    latticeInner (pairBasis (CompoundIndex N a.val) x y) μ
      (exteriorString a p hp) (exteriorString a p hp) = N.choose a.val := by
  obtain ⟨_, _, _, hT⟩ := exists_isColourBasis_specialUnitary (n := Fin N)
  have hc := (hasEigenEntries_exteriorHom a hT).continuous continuous_specialUnitaryHom
  rw [latticeInner_staticPair μ continuous_specialUnitaryHom hc exteriorHom_unitary hxy p
    (value_exteriorString a p hp), card_compoundIndex]

/-- For `a ≠ 0` the strings along two paths with different sets of links are orthogonal in the inner
product of the Haar measure. -/
theorem latticeInner_exteriorString_eq_zero {a : ZMod N} (ha : a ≠ 0)
    (p q : Λ.Path x y) (hp : p.links.card = p.length) (hq : q.links.card = q.length)
    (hne : p.links ≠ q.links) :
    latticeInner (pairBasis (CompoundIndex N a.val) x y) μ
      (exteriorString a p hp) (exteriorString a q hq) = 0 := by
  obtain ⟨_, _, _, hT⟩ := exists_isColourBasis_specialUnitary (n := Fin N)
  exact latticeInner_eq_zero_of_links_ne _ μ continuous_specialUnitaryHom
    specialUnitaryHom_mem specialUnitaryHom_injective hT (fluxCost_pos ha).ne'
    (exteriorString_mem_linkEigenspace a hT p hp)
    (exteriorString_mem_linkEigenspace a hT q hq) hne

end LGT.YangMills
