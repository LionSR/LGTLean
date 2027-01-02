/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ExteriorFlux.StringInner
import LGTLean.Models.YangMills.SupportComponents

/-!
# Strings of different supports are linearly independent

*Setting.* On a finite lattice with `SU(N)` link variables there are two static charges, in the
`a`-th exterior power of the defining representation at the vertex `x` and its conjugate at `y`
(`staticPair`), for a residue `a ∈ ℤ/N`. The electric energy is `∑_e w_e E_e²`, where `E²` has the
value `fluxCost a = (N + 1) a (N - a) / (2 N)` on the exterior power. For a path `p` from `x` to `y`
that visits no link twice, `exteriorString a p` is the state of the two charges joined by the Wilson
line along `p` in this representation (`String.lean`).

Let `stringSupports Λ a x y w I` be the set of the sets of links of such paths for which the energy
`(∑_{e ∈ p} w_e) · fluxCost a` lies in `I`, and choose one string for each of them. For `a ≠ 0` and
`x ≠ y` these vectors are linearly independent, for every `I` and also if energies coincide, because
strings of different supports are orthogonal. Their span is contained in `pairBand Λ a x y T w I`,
the gauge-invariant states of the two charges with electric energies in `I`. The electric string is
that of arXiv:1503.02312v2, lines 1127–1157, extended to exterior charges.

## Main definitions

* `LGT.YangMills.stringSupports`, `LGT.YangMills.stringVector`: the sets of links and the strings.
* `LGT.YangMills.pairBand`: the gauge-invariant states with electric energies in `I`.

## Main results

* `LGT.YangMills.linearIndependent_stringVector`: the linear independence.
* `LGT.YangMills.span_stringVector_le_pairBand`: the strings belong to the space.
-/

open MeasureTheory ManyBody LGT.CompactGroup
open Matrix LGT.QubitEmbedding LGT.RepFunctions
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

variable {N : ℕ} [NeZero N] {V E : Type*} [DecidableEq V] [DecidableEq E]
  {Λ : Lattice V E} {x y : V} {a : ZMod N}
  {α : Type*} [Fintype α] [DecidableEq α] {T : α → lieAlgebra (specialUnitaryHom (Fin N))}

local notation "D₀" => specialUnitaryHom (Fin N)
local notation "G₀" => specialUnitaryGroup (Fin N) ℂ

variable [Fintype V] [Fintype E]

variable {w : E → ℝ} {I : Set ℝ}

/-- The sets of links of the paths from `x` to `y` without repeated links for which
`(∑_{e ∈ p} w_e) · fluxCost a`, the electric energy of the string, lies in `I`. -/
def stringSupports (Λ : Lattice V E) (a : ZMod N) (x y : V) (w : E → ℝ) (I : Set ℝ) :
    Set (Finset E) :=
  {s | (∃ p : Λ.Path x y, p.links.card = p.length ∧ p.links = s) ∧
    (∑ e ∈ s, w e) * fluxCost a ∈ I}

/-- The string in the `a`-th exterior power along a chosen path with the given set of links. -/
def stringVector (s : stringSupports Λ a x y w I) :
    (⨂[ℂ] v, ((pairColour x y v).Index (CompoundIndex N a.val) → ℂ)) ⊗[ℂ]
      (⨂[ℂ] _ : E, Space D₀) :=
  exteriorString a s.property.1.choose s.property.1.choose_spec.1

/-- The chosen vector for a set of links is the string along some path with exactly these links. -/
theorem exists_path_stringVector (s : stringSupports Λ a x y w I) :
    ∃ (p : Λ.Path x y) (hp : p.links.card = p.length),
      p.links = s.val ∧ stringVector s = exteriorString a p hp :=
  ⟨_, s.property.1.choose_spec.1, s.property.1.choose_spec.2, rfl⟩

/-- For `a ≠ 0` and `x ≠ y` the strings chosen for different sets of links are linearly independent,
even if their energies coincide. -/
theorem linearIndependent_stringVector (ha : a ≠ 0) (hxy : x ≠ y) :
    LinearIndependent ℂ (stringVector : stringSupports Λ a x y w I → _) := by
  classical
  let _ : MeasurableSpace G₀ := borel _
  have : BorelSpace G₀ := ⟨rfl⟩
  let μ : Measure G₀ := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let bM := pairBasis (CompoundIndex N a.val) x y
  let b := repBasis μ continuous_specialUnitaryHom (dualFamily G₀)
    specialUnitaryHom_mem specialUnitaryHom_injective
  let B := productBasis bM fun _ : E ↦ b
  have hI := latticeInner_eq_basisInner (E := E) bM μ continuous_specialUnitaryHom
    specialUnitaryHom_mem (haarInner_eq_repBasis μ continuous_specialUnitaryHom
      (dualFamily G₀) specialUnitaryHom_mem specialUnitaryHom_injective)
  rw [linearIndependent_iff']
  intro S c h s hs
  have he (t : stringSupports Λ a x y w I) :
      basisInner B (stringVector s) (stringVector t) =
        if s = t then (N.choose a.val : ℂ) else 0 := by
    rw [show basisInner B (stringVector s) (stringVector t) = _ from
      (hI (stringVector s) (stringVector t)).symm]
    obtain ⟨p, hp, hps, hs'⟩ := exists_path_stringVector s
    split_ifs with hst
    · subst t
      rw [hs']
      exact latticeInner_exteriorString_self μ a hxy p hp
    obtain ⟨q, hq, hqt, ht⟩ := exists_path_stringVector t
    rw [hs', ht]
    exact latticeInner_exteriorString_eq_zero μ ha p q hp hq
      (fun hh ↦ hst (Subtype.ext (hps.symm.trans (hh.trans hqt))))
  have hh := congrArg (basisInner B (stringVector s)) h
  have hd : (N.choose a.val : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos a.val_lt.le).ne'
  simpa [map_sum, he, hs, hd] using hh

/-- The gauge-invariant states of the two charges in the `a`-th exterior power with electric
energies in the set `I`: the algebraic sum of the eigenspaces of `∑_e w_e E_e²`. -/
def pairBand (Λ : Lattice V E) (a : ZMod N) (x y : V)
    (T : α → lieAlgebra D₀) (w : E → ℝ) (I : Set ℝ) :
    Submodule ℂ (
      (⨂[ℂ] v, ((pairColour x y v).Index (CompoundIndex N a.val) → ℂ)) ⊗[ℂ]
      (⨂[ℂ] _ : E, Space D₀)) :=
  electricBand Λ (staticPair D₀ (exteriorHom N a.val) x y) T w I

/-- For `x ≠ y` the strings with energies in `I` lie in the space of the gauge-invariant states with
electric energies in `I`. -/
theorem span_stringVector_le_pairBand (hT : IsColourBasis T) (hxy : x ≠ y) :
    Submodule.span ℂ (Set.range (stringVector : stringSupports Λ a x y w I → _)) ≤
      pairBand Λ a x y T w I := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨s, rfl⟩
  obtain ⟨p, hp, hps, hs⟩ := exists_path_stringVector s
  rw [hs]
  have hm : (∑ e ∈ p.links, w e) * fluxCost a ∈ I := hps.symm ▸ s.property.2
  exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hm
    (show _ ∈ _ ⊓ _ from ⟨exteriorString_mem_physical a hxy p hp,
      Module.End.mem_eigenspace_iff.mpr (electric_exteriorString a hT p hp w)⟩))

end LGT.YangMills
