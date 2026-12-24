/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.GaussianSU2
import LGTLean.Examples.PEPS.StaggeredSU2
import LGTLean.Realization.FermionInvariantProduct
import LGTLean.Realization.SpecialUnitaryFock
import LGTLean.States.PEPS.Fermionic.RowTransferInvariant

/-!
# The five states of a link in the transfer matrix of the `SU(2)` state

A link of the transfer matrix of the `SU(2)` state of arXiv:1607.08115 carries the modes
`c_↑, c_↓` of the state and `c'_↑, c'_↓` of its conjugate. The two pairs transform under `D(g)`
and `D(g⁻¹)ᵀ`, or under `D(g⁻¹)ᵀ` and `D(g)`, according to the parity of the site. With `|0_1⟩`
the empty and `|0_2⟩` the fully occupied state of two modes:

* the invariant states are the same in both cases and are spanned by
  `(|↑,↑⟩ + |↓,↓⟩)/√2` and `|0_i, 0_j⟩`, `i, j = 1, 2`
  (`LGT.FermionicPEPS.GaugedSU2.linkSpace_eq_span`,
  `LGT.FermionicPEPS.GaugedSU2.linkSpace_dual_eq_span`);
* these five states are linearly independent
  (`LGT.FermionicPEPS.GaugedSU2.linearIndependent_linkState`,
  `LGT.FermionicPEPS.GaugedSU2.finrank_linkSpace`);
* they have an even number of particles (`LGT.FermionicPEPS.GaugedSU2.parity_linkState`).

For a row with one doublet at each of the `L` links of the cut, transforming under `D(g)` or
`D(g⁻¹)ᵀ` according to the site, the averaged row operator has its values in a space of dimension
`5^L` (`LGT.FermionicPEPS.GaugedSU2.finrank_cutInvariants_stagger`,
`LGT.FermionicPEPS.range_averagedRow_le`).

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, lines 1342–1350 and
1365.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionicPEPS

namespace GaugedSU2

open FermionFock SU2Irreps

/-- **The singlet states of two modes**: `|0_1⟩` is empty and `|0_2⟩` is fully occupied. Source:
arXiv:1607.08115, line 1350. -/
def singletState (i : Fin 2) : Fock (Fin 2) :=
  if i = 0 then basis (Fin 2) ∅ else basis (Fin 2) Finset.univ

/-- **The five states of a link**: `(|↑,↑⟩ + |↓,↓⟩)/√2` and `|0_i, 0_j⟩`. Source:
arXiv:1607.08115, lines 1347–1349. -/
def linkState : Option (Fin 2 × Fin 2) → Fock (Fin 2 ⊕ Fin 2)
  | none => (Real.sqrt 2 : ℂ)⁻¹ • (prodVec (basis (Fin 2) {0}) (basis (Fin 2) {0}) +
      prodVec (basis (Fin 2) {1}) (basis (Fin 2) {1}))
  | some (i, j) => prodVec (singletState i) (singletState j)

private theorem exists_doublet_eq : ∀ U ∈ specialUnitaryGroup (Fin 2) ℂ, ∃ g, doublet g = U :=
  fun U hU ↦ ⟨⟨U, hU⟩, rfl⟩

private theorem det_doublet (g : SU2) : (doublet g).det = 1 :=
  g.property.2

private theorem pairVector_inl :
    pairVector (commutantFamily (Fin 2) (.inl 0)) = linkState (some (0, 0)) ∧
    pairVector (commutantFamily (Fin 2) (.inl 1)) = (Real.sqrt 2 : ℂ) • linkState none ∧
    pairVector (commutantFamily (Fin 2) (.inl 2)) = linkState (some (1, 1)) := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
  refine ⟨?_, ?_, ?_⟩ <;> rw [pairVector_commutantFamily_inl]
  · rw [show (Finset.univ.filter fun S : Finset (Fin 2) ↦
      S.card = ((0 : Fin (Fintype.card (Fin 2) + 1)) : ℕ)) = {∅} by decide, Finset.sum_singleton]
    rfl
  · rw [show (Finset.univ.filter fun S : Finset (Fin 2) ↦
      S.card = ((1 : Fin (Fintype.card (Fin 2) + 1)) : ℕ)) = {{0}, {1}} by decide,
      Finset.sum_pair (by decide), linkState, smul_inv_smul₀ h2]
  · rw [show (Finset.univ.filter fun S : Finset (Fin 2) ↦
      S.card = ((2 : Fin (Fintype.card (Fin 2) + 1)) : ℕ)) = {Finset.univ} by decide,
      Finset.sum_singleton]
    rfl

/-- **The states of a link that are invariant under `SU(2)` are spanned by the five states of the
source.** Source: arXiv:1607.08115, lines 1343–1349. -/
theorem linkSpace_eq_span :
    (fockRep (pairHom doublet (dualHom doublet))).invariants =
      Submodule.span ℂ (Set.range linkState) := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
  obtain ⟨h00, h01, h11⟩ := pairVector_inl
  rw [← map_pairVector_fockCommutant, toSubmodule_fockCommutant_eq_span exists_doublet_eq
    det_doublet, Submodule.map_span, ← Set.range_comp]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · have hs : ∀ x, linkState x ∈ Submodule.span ℂ (Set.range linkState) := fun x ↦
      Submodule.subset_span ⟨x, rfl⟩
    rintro _ ⟨k | k, rfl⟩
    · change pairVector _ ∈ _
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
      rcases hk with rfl | rfl | rfl
      · rw [h00]; exact hs _
      · rw [h01]; exact Submodule.smul_mem _ _ (hs _)
      · rw [h11]; exact hs _
    · change pairVector _ ∈ _
      fin_cases k
      · exact pairVector_commutantFamily_inr_zero (n := Fin 2) ▸ hs (some (1, 0))
      · exact pairVector_commutantFamily_inr_one (n := Fin 2) ▸ hs (some (0, 1))
  · have hs : ∀ x, pairVector (commutantFamily (Fin 2) x) ∈
        Submodule.span ℂ (Set.range (pairVector.toLinearMap ∘ commutantFamily (Fin 2))) :=
      fun x ↦ Submodule.subset_span ⟨x, rfl⟩
    rintro _ ⟨x | ⟨i, j⟩, rfl⟩
    · have := Submodule.smul_mem _ (Real.sqrt 2 : ℂ)⁻¹ (hs (.inl 1))
      rwa [h01, inv_smul_smul₀ h2] at this
    · fin_cases i <;> fin_cases j
      · exact h00 ▸ hs (.inl 0)
      · have := hs (.inr 1)
        rwa [pairVector_commutantFamily_inr_one] at this
      · have := hs (.inr 0)
        rwa [pairVector_commutantFamily_inr_zero] at this
      · exact h11 ▸ hs (.inl 2)

/-- **The spaces of the even and of the odd sites coincide**, `𝒮_e = 𝒮_o`. Source:
arXiv:1607.08115, lines 1343–1346. -/
theorem linkSpace_dual_eq_span :
    (fockRep (pairHom (dualHom doublet) doublet)).invariants =
      Submodule.span ℂ (Set.range linkState) := by
  rw [← invariants_dualHom_comm fun g ↦ ?_, linkSpace_eq_span]
  exact (FermionicPEPS.SU2.exists_doublet_eq_transpose (E := Unit) g).imp fun _ h ↦ h.1

/-- **There are five independent states of a link.** Source: arXiv:1607.08115, line 1346. -/
theorem finrank_linkSpace :
    Module.finrank ℂ (fockRep (pairHom doublet (dualHom doublet))).invariants = 5 := by
  rw [← (invariantsEquivCommutant doublet).finrank_eq,
    finrank_fockCommutant exists_doublet_eq det_doublet]
  rfl

theorem linearIndependent_linkState : LinearIndependent ℂ linkState := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← linkSpace_eq_span,
    finrank_linkSpace]
  rfl

/-- **The five states have an even number of particles.** Source: arXiv:1607.08115, line 1350. -/
theorem parity_linkState (x : Option (Fin 2 × Fin 2)) : parity (linkState x) = linkState x := by
  have h1 : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ specialUnitaryGroup (Fin 2) ℂ := by
    rw [mem_specialUnitaryGroup_iff]
    exact ⟨by simp [mem_unitaryGroup_iff], by simp [det_neg]⟩
  refine parity_of_mem_invariants (D := doublet) (z := ⟨-1, h1⟩) rfl ?_
  rw [linkSpace_eq_span]
  exact Submodule.subset_span ⟨x, rfl⟩

/-- **The transfer matrix of a row acts on a space of dimension `5^L`**, with `L` the number of the
links of the cut, for any choice of `D(g)` or `D(g⁻¹)ᵀ` at each link. The values of the averaged row
operator lie in this space by `LGT.FermionicPEPS.range_averagedRow_le`. Source: arXiv:1607.08115,
line 1365. -/
theorem finrank_cutInvariants_stagger {X E : Type*} [Fintype X] [DecidableEq X] [Fintype E]
    [DecidableEq E] (n : X → Type*) (s : E → Type*) [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)]
    [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)] (C : Set E) [DecidablePred (· ∈ C)]
    (p : E → Prop) [DecidablePred p] :
    Module.finrank ℂ (cutInvariants n s (fun e ↦ stagger (p e) doublet) C) =
      5 ^ Fintype.card C := by
  refine finrank_cutInvariants_of_specialUnitary n s C (N := 2) (fun _ _ ↦ rfl)
    (fun e ↦ FermionicPEPS.SU2.continuous_stagger_doublet _) (fun e _ U hU ↦ ?_) fun e _ g ↦ ?_
  · by_cases h : p e
    · rw [stagger_of_pos h]
      exact exists_doublet_eq U hU
    · rw [stagger_of_neg h]
      obtain ⟨g, hg⟩ := FermionicPEPS.SU2.exists_doublet_eq_transpose (E := Unit) ⟨U, hU⟩
      refine ⟨g⁻¹, ?_⟩
      rw [dualHom_apply, inv_inv, hg.1, transpose_transpose]
      rfl
  · by_cases h : p e
    · rw [stagger_of_pos h]
      exact det_doublet g
    · rw [stagger_of_neg h, dualHom_apply, det_transpose]
      exact det_doublet _

end GaugedSU2

end FermionicPEPS

end LGT

end
