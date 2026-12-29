/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ExteriorFlux.ForestResolution
import LGTLean.Models.YangMills.ExteriorFlux.Potential
import LGTLean.Models.YangMills.ExteriorFlux.StringSupports
import LGTLean.Models.YangMills.PairSinglet

/-!
# A basis of the low electric band of two exterior charges

For a conjugate pair, a forest of central flux reduces to a path
and the singlet at the identity configuration has multiplicity one.
Thus distinct sets of links count the states, including all
degeneracies due to the weights.

This gives a converse to the electric string construction of
arXiv:1503.02312v2, lines 1127–1157. The result is for the algebraic
physical space without a magnetic term.
-/

open Matrix LGT.QubitEmbedding LGT.RepFunctions
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

variable {N : ℕ} [NeZero N] {V E : Type*} [LinearOrder V] [DecidableEq E]
  {Λ : Lattice V E} {x y : V} {a : ZMod N}
  {α : Type*} [Fintype α] [DecidableEq α] {T : α → lieAlgebra (specialUnitaryHom (Fin N))}

local notation "D₀" => specialUnitaryHom (Fin N)
local notation "G₀" => specialUnitaryGroup (Fin N) ℂ

variable [Fintype V] [Fintype E]

variable {w : E → ℝ} {I : Set ℝ}

/-- In a low window all physical pair states are combinations of
the strings selected by the sets of links in this window. -/
theorem pairBand_eq_span_stringVector (ha : a ≠ 0) (hT : IsColourBasis T) (hxy : x ≠ y)
    {δ : ℝ} (hδ : 0 < δ) (hw : ∀ e, δ ≤ w e)
    (hI : ∀ t ∈ I, t < centralMinimum Λ w (Lattice.pairCharge x y (-a)) + linkPrice N * δ) :
    pairBand Λ a x y T w I =
      Submodule.span ℂ (Set.range (stringVector : stringSupports Λ a x y w I → _)) := by
  refine le_antisymm ?_ (span_stringVector_le_pairBand hT hxy)
  have hN := two_le_of_residue_ne_zero ha
  obtain ⟨z, hz, _⟩ := exists_centre_rootN (N := N)
  let bM := pairBasis (CompoundIndex N a.val) x y
  let _ := exteriorHom_irreducible a.val_lt
  rw [pairBand, electricBand_eq_iSup_fluxSector bM hN hT hz (exterior_charge a hxy hz)
    hδ hw hI]
  refine iSup_le fun l ↦ ?_
  intro ψ hψ
  have hs := dependsOnLinks_fluxSector bM hT hψ
  have hf := l.property.2.1
  obtain ⟨p, hp, _, he⟩ := Lattice.exists_path_of_isForest (neg_ne_zero.mpr ha)
    l.property.1 (fun e hen ↦ by simpa using hen) hf
  have ht := l.property.2.2
  rw [he, sum_fluxCost_path w _ p hp, fluxCost_neg] at ht
  let s : stringSupports Λ a x y w I := ⟨p.links, ⟨p, hp, rfl⟩, ht⟩
  obtain ⟨r, hr, hrs, hv⟩ := exists_path_stringVector s
  have hrp : r.links = p.links := hrs
  rw [he, support_path (neg_ne_zero.mpr ha) p hp] at hs hf
  obtain ⟨c, hc⟩ := eq_smul_of_staticPair hxy hf hψ.1 hs r
    (by rw [hrp]) (value_exteriorString a r hr)
  rw [hc, ← hv]
  exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_range_self s))

/-- The multiplicity of any collection of low levels is exactly
the number of distinct path supports in it. -/
theorem finrank_pairBand (ha : a ≠ 0) (hT : IsColourBasis T) (hxy : x ≠ y)
    {δ : ℝ} (hδ : 0 < δ) (hw : ∀ e, δ ≤ w e)
    (hI : ∀ t ∈ I, t < centralMinimum Λ w (Lattice.pairCharge x y (-a)) + linkPrice N * δ) :
    Module.finrank ℂ (pairBand Λ a x y T w I) = Nat.card (stringSupports Λ a x y w I) := by
  classical
  let _ := Fintype.ofFinite (stringSupports Λ a x y w I)
  rw [pairBand_eq_span_stringVector ha hT hxy hδ hw hI, Nat.card_eq_fintype_card]
  exact finrank_span_eq_card (linearIndependent_stringVector ha hxy)

/-- At the minimum, one state occurs for each set of links of a
minimum-weight path. All positive weights, including ties, are allowed. -/
theorem finrank_exteriorPair_ground (ha : a ≠ 0) (hT : IsColourBasis T)
    (hxy : x ≠ y) (hw : ∀ e, 0 < w e) {p : Λ.Path x y} (hp : p.IsMinWeight w) :
    Module.finrank ℂ ↥((system Λ (staticPair D₀ (exteriorHom N a.val) x y)).physical ⊓
      Module.End.eigenspace ((system Λ (staticPair D₀ (exteriorHom N a.val) x y)).electric
        (fun e ↦ (w e : ℂ) • casimir T)) (((∑ e ∈ p.links, w e) * fluxCost a : ℝ) : ℂ)) =
    Nat.card {s : Finset E | ∃ r : Λ.Path x y, r.IsMinWeight w ∧ r.links = s} := by
  have hh : ∃ δ, 0 < δ ∧ ∀ e, δ ≤ w e := by
    rcases isEmpty_or_nonempty E with h | h
    · exact ⟨1, one_pos, fun e ↦ h.elim e⟩
    obtain ⟨e, _, he⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
    exact ⟨_, hw e, fun i ↦ he i (Finset.mem_univ _)⟩
  obtain ⟨δ, hδ, hδw⟩ := hh
  have hN := two_le_of_residue_ne_zero ha
  let I : Set ℝ := {(∑ e ∈ p.links, w e) * fluxCost a}
  have hI : ∀ t ∈ I, t < centralMinimum Λ w (Lattice.pairCharge x y (-a)) + linkPrice N * δ := by
    rintro t (rfl : t = _)
    rw [centralMinimum_weighted_pair (neg_ne_zero.mpr ha) hw hp, fluxCost_neg]
    exact lt_add_of_pos_right _ (mul_pos (lt_of_lt_of_le (by norm_num)
      (linkPrice_bounds hN).1) hδ)
  have he : stringSupports Λ a x y w I =
      {s : Finset E | ∃ r : Λ.Path x y, r.IsMinWeight w ∧ r.links = s} := by
    ext s
    constructor
    · rintro ⟨⟨r, hr, rfl⟩, ht⟩
      have hw' : ∑ e ∈ r.links, w e = ∑ e ∈ p.links, w e :=
        mul_right_cancel₀ (fluxCost_pos ha).ne' ht
      exact ⟨r, ⟨hr, fun q hq ↦ hw'.le.trans (hp.2 q hq)⟩, rfl⟩
    rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr.1, rfl⟩, congrArg (· * fluxCost a) (hr.weight_eq hp)⟩
  have h := finrank_pairBand ha hT hxy hδ hδw hI
  rw [he, pairBand] at h
  unfold I at h
  rw [electricBand_singleton] at h
  exact h

end LGT.YangMills
