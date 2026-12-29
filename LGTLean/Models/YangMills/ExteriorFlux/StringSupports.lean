/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ExteriorFlux.StringInner
import LGTLean.Models.YangMills.SupportComponents

/-!
# Counting exterior strings by their sets of links

Assign one string to each set of links traversed by a path without
a repeated link. The vectors obtained in this way are linearly
independent in any energy window. The electric string is that of
arXiv:1503.02312v2, lines 1127–1157, extended to exterior charges.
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

/-- Sets of links of paths from `x` to `y` with no repeated link
and with string energy in `I`. -/
def stringSupports (Λ : Lattice V E) (a : ZMod N) (x y : V) (w : E → ℝ) (I : Set ℝ) :
    Set (Finset E) :=
  {s | (∃ p : Λ.Path x y, p.links.card = p.length ∧ p.links = s) ∧
    (∑ e ∈ s, w e) * fluxCost a ∈ I}

/-- One representative string for each such set. -/
def stringVector (s : stringSupports Λ a x y w I) :
    (⨂[ℂ] v, ((pairColour x y v).Index (CompoundIndex N a.val) → ℂ)) ⊗[ℂ]
      (⨂[ℂ] _ : E, Space D₀) :=
  exteriorString a s.property.1.choose s.property.1.choose_spec.1

theorem exists_path_stringVector (s : stringSupports Λ a x y w I) :
    ∃ (p : Λ.Path x y) (hp : p.links.card = p.length),
      p.links = s.val ∧ stringVector s = exteriorString a p hp :=
  ⟨_, s.property.1.choose_spec.1, s.property.1.choose_spec.2, rfl⟩

/-- Different sets of links yield independent vectors even if their
energies coincide. -/
theorem linearIndependent_stringVector (ha : a ≠ 0) (hxy : x ≠ y) :
    LinearIndependent ℂ (stringVector : stringSupports Λ a x y w I → _) := by
  classical
  let _ : MeasurableSpace G₀ := borel _
  have : BorelSpace G₀ := ⟨rfl⟩
  let μ : Measure G₀ := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  let bM := pairBasis (CompoundIndex N a.val) x y
  let b := repBasis μ continuous_specialUnitaryHom (dualFamily G₀)
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective
  let B := productBasis bM fun _ : E ↦ b
  have hI := latticeInner_eq_basisInner (E := E) bM μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup (haarInner_eq_repBasis μ continuous_specialUnitaryHom
      (dualFamily G₀) specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective)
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

/-- The physical spectral subspace of the electric Hamiltonian
corresponding to a real set `I`. All sums here are algebraic. -/
def pairBand (Λ : Lattice V E) (a : ZMod N) (x y : V)
    (T : α → lieAlgebra D₀) (w : E → ℝ) (I : Set ℝ) :
    Submodule ℂ (
      (⨂[ℂ] v, ((pairColour x y v).Index (CompoundIndex N a.val) → ℂ)) ⊗[ℂ]
      (⨂[ℂ] _ : E, Space D₀)) :=
  electricBand Λ (staticPair D₀ (exteriorHom N a.val) x y) T w I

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
