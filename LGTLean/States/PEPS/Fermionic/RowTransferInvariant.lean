/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionInvariantProduct
import LGTLean.Realization.SpecialUnitaryFock
import LGTLean.States.PEPS.Fermionic.RowTransferGauge
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# The space of the values of the averaged row operator

Let `Φ̄` be the averaged row operator of a gauged fermionic projected entangled pair state for a
compact group (`LGT.FermionicPEPS.averagedRow`), and `C` the set of the links of the cut. The
values of `Φ̄` are operators of the modes at the sources of the links of `C`, invariant under the
conjugation by the group elements at every link of `C`. So they are the operators that commute with
the action of the product of the groups of the links
(`LGT.FermionicPEPS.range_averagedRow_le`). This space has the dimension `∏_{e ∈ C} s_e`, with `s_e`
the dimension of the space of the operators that commute with the action at the link `e`
(`LGT.FermionicPEPS.finrank_cutInvariants`). If the action at each link of the cut contains `SU(N)`
in its defining representation and has determinant one, then `s_e = N + 3`
(`LGT.FermionicPEPS.finrank_cutInvariants_of_specialUnitary`), and `Φ̄` acts on a space of dimension
`(N + 3)^{|C|}`, for `SU(2)` of dimension `5^{|C|}`.

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, line 1365, for `SU(2)`
and the square lattice.
-/

open Matrix MeasureTheory ManyBody

noncomputable section

namespace LGT

open FermionFock

namespace FermionFock

/-- An embedding of modes is injective on operators, because the operators of a Fock space are a
simple ring. This statement belongs in QICLean. -/
theorem embedModes_injective {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (f : m ↪ n) : Function.Injective (embedModes f) := by
  let := LinearOrder.lift' _ (Fintype.equivFin m).injective
  let e := LinearMap.toMatrixAlgEquiv (basis m)
  have h : Function.Injective ((embedModes f).comp e.symm.toAlgHom) :=
    RingHom.injective ((embedModes f).comp e.symm.toAlgHom).toRingHom
  intro X Y hXY
  refine e.injective (h ?_)
  simpa using hXY

end FermionFock

namespace FermionicPEPS

open scoped FermionFock

variable {X E : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
  {n : X → Type*} {r s : E → Type*} [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)]
  [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)] [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)]
  {G : Type*} [Group G] {Γ : Lattice X E} {Dm : ∀ x, G →* Matrix (n x) (n x) ℂ}
  {Dout : ∀ e, G →* Matrix (r e) (r e) ℂ} {Din : ∀ e, G →* Matrix (s e) (s e) ℂ}
  {C : Set E} [DecidablePred (· ∈ C)]

variable (n r s C) in
/-- The modes at the sources of the links of the cut, among the modes of the row. -/
def cutEmb : (Σ e : C, r e) ↪ Mode n r s where
  toFun i := .inr (.inl ⟨i.1, i.2⟩)
  inj' := by
    rintro ⟨⟨e, he⟩, i⟩ ⟨⟨e', he'⟩, i'⟩ h
    cases h
    rfl

omit [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] [∀ x, Fintype (n x)]
  [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)] [∀ e, Fintype (s e)]
  [∀ e, DecidableEq (s e)] [DecidablePred (· ∈ C)] in
theorem range_cutEmb : Set.range (cutEmb n r s C) = cutSource C := by
  ext i
  constructor
  · rintro ⟨⟨⟨e, he⟩, k⟩, rfl⟩
    exact ⟨e, he, k, rfl⟩
  · rintro ⟨e, he, k, rfl⟩
    exact ⟨⟨⟨e, he⟩, k⟩, rfl⟩

variable (n s Dout C) in
/-- **The operators of the modes at the sources of the links of the cut that commute with the group
elements at every link.** -/
def cutInvariants : Submodule ℂ (Module.End ℂ (Fock (Mode n r s))) :=
  (Subalgebra.toSubmodule (fockCommutant (piHom fun e : C ↦ Dout e))).map
    (embedModes (cutEmb n r s C)).toLinearMap

variable (n s Dout C) in
/-- The action at the cut is the embedding of the action on the modes at the sources. -/
theorem embedModes_secondQ_piHom (κ : E → G) :
    embedModes (cutEmb n r s C) (secondQ (piHom (fun e : C ↦ Dout e) fun e ↦ κ e)) =
      cutAct n s Dout C κ := by
  refine embedModes_secondQ _ (fun ⟨⟨e, he⟩, i⟩ ⟨⟨e', he'⟩, j⟩ ↦ ?_) ?_
  · change blockDiagonal' (fun e ↦ if e ∈ C then Dout e (κ e) else 1) ⟨e, i⟩ ⟨e', j⟩ =
      blockDiagonal' (fun e : C ↦ Dout e (κ e)) ⟨⟨e, he⟩, i⟩ ⟨⟨e', he'⟩, j⟩
    by_cases h : e = e'
    · subst h
      rw [blockDiagonal'_apply_eq, blockDiagonal'_apply_eq, ite_eq_left he]
    · rw [blockDiagonal'_apply_ne _ _ _ h, blockDiagonal'_apply_ne]
      exact fun h' ↦ h (congrArg Subtype.val h')
  · rw [range_cutEmb]
    refine isOneOn_localMatrix (fun _ _ _ ↦ rfl) (fun e i h ↦ ?_) fun _ _ _ ↦ rfl
    exact ite_eq_right fun he ↦ h ⟨e, he, i, rfl⟩

variable (n s Dout C) in
/-- **An operator of the modes at the cut that is invariant under the conjugation by the group
elements at the links** belongs to the space `cutInvariants`. -/
theorem mem_cutInvariants_of_forall {Z : Module.End ℂ (Fock (Mode n r s))}
    (hZ : Z ∈ modeAlgebra (cutSource C)) (h : ∀ κ : E → G, cutGauge n s Dout C κ Z = Z) :
    Z ∈ cutInvariants n s Dout C := by
  classical
  rw [← range_cutEmb, ← Set.image_univ, ← map_embedModes_modeAlgebra] at hZ
  obtain ⟨W, -, rfl⟩ := hZ
  refine ⟨W, mem_fockCommutant_iff.mpr fun κ ↦ embedModes_injective (cutEmb n r s C) ?_, rfl⟩
  let κ' : E → G := fun e ↦ if he : e ∈ C then κ ⟨e, he⟩ else 1
  have h1 : (fun e : C ↦ κ' e) = κ := funext fun e ↦ dite_eq_left e.property
  have h2 := embedModes_secondQ_piHom n s Dout C κ'
  rw [h1] at h2
  have h3 : cutAct n s Dout C κ' * embedModes (cutEmb n r s C) W * cutAct n s Dout C κ'⁻¹ =
    embedModes (cutEmb n r s C) W := h κ'
  rw [map_mul, map_mul, h2]
  conv_rhs => rw [← h3]
  rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

section Compact

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable (n s C) in
/-- **The dimension of the space is the product over the links of the cut.** Source:
arXiv:1607.08115, line 1365, `5^{L₁}` for `SU(2)`. -/
theorem finrank_cutInvariants (hDc : ∀ e, Continuous (Dout e)) :
    Module.finrank ℂ (cutInvariants n s Dout C) =
      ∏ e : C, Module.finrank ℂ (fockCommutant (Dout e)) := by
  rw [← finrank_fockCommutant_piHom fun e : C ↦ hDc e]
  exact (Submodule.equivMapOfInjective _ (embedModes_injective (cutEmb n r s C)) _).finrank_eq.symm

variable (n s C) in
/-- **If the action at every link of the cut contains `SU(N)` and has determinant one, then the
dimension is `(N + 3)^{|C|}`**, where `N` is the number of modes of an end of a link. Source:
arXiv:1607.08115, line 1365, for `N = 2`. -/
theorem finrank_cutInvariants_of_specialUnitary [∀ e, Nonempty (r e)] {N : ℕ}
    (hN : ∀ e ∈ C, Fintype.card (r e) = N) (hDc : ∀ e, Continuous (Dout e))
    (hD : ∀ e ∈ C, ∀ U ∈ specialUnitaryGroup (r e) ℂ, ∃ g, Dout e g = U)
    (hdet : ∀ e ∈ C, ∀ g, (Dout e g).det = 1) :
    Module.finrank ℂ (cutInvariants n s Dout C) = (N + 3) ^ Fintype.card C := by
  rw [finrank_cutInvariants n s C hDc]
  refine (Finset.prod_congr rfl fun e _ ↦ ?_).trans (Finset.prod_const _)
  have key : ∀ {k : Type _} [Fintype k] [h : DecidableEq k] [Nonempty k] (D : G →* Matrix k k ℂ),
      (∀ U ∈ specialUnitaryGroup k ℂ, ∃ g, D g = U) → (∀ g, (D g).det = 1) →
      Module.finrank ℂ (fockCommutant D) = Fintype.card k + 3 := by
    intro k _ h _ D h1 h2
    let o := LinearOrder.lift' _ (Fintype.equivFin k).injective
    obtain rfl : h = o.toDecidableEq := Subsingleton.elim _ _
    exact finrank_fockCommutant h1 h2
  rw [key (Dout e) (hD e e.property) (hdet e e.property), hN e e.property]

variable [MeasurableSpace G] [BorelSpace G] (T : FermionicPEPS Γ Dm Dout Din)
  (O : ∀ x, vertexAlgebra n r s x) (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- **The values of the averaged row operator lie in the space of the invariant operators of the
cut.** Source: arXiv:1607.08115, line 1365. -/
theorem range_averagedRow_le (hDout : ∀ e g, Dout e g ∈ unitaryGroup (r e) ℂ)
    (hDin : ∀ e g, Din e g ∈ unitaryGroup (s e) ℂ) (hDc : ∀ e, Continuous (Dout e)) :
    LinearMap.range (T.averagedRow C O μ) ≤ cutInvariants n s Dout C := by
  rintro _ ⟨Y, rfl⟩
  refine mem_cutInvariants_of_forall n s Dout C ?_ fun κ ↦
    LinearMap.congr_fun (T.cutGauge_mul_averagedRow hDout hDin O μ hDc κ) Y
  have hb := (T.coordBounded_rowTransfer C O hDc).coordIntegrable (μ := Measure.pi fun _ : E ↦ μ)
  change LinearMap.applyₗ Y (T.averagedRow C O μ) ∈ _
  rw [averagedRow, map_vectorIntegral hb]
  exact vectorIntegral_mem (hb.map _) (Subalgebra.toSubmodule (modeAlgebra (cutSource C)))
    fun g ↦ cutTransfer_mem (disjoint_cutSource_cutTarget C) (T.rowBond_mem g) _

/-- **The rank of the averaged row operator** is at most the product over the links of the cut of
the dimensions of the spaces of invariant operators. -/
theorem finrank_range_averagedRow_le (hDout : ∀ e g, Dout e g ∈ unitaryGroup (r e) ℂ)
    (hDin : ∀ e g, Din e g ∈ unitaryGroup (s e) ℂ) (hDc : ∀ e, Continuous (Dout e)) :
    Module.finrank ℂ (LinearMap.range (T.averagedRow C O μ)) ≤
      ∏ e : C, Module.finrank ℂ (fockCommutant (Dout e)) :=
  (Submodule.finrank_mono (T.range_averagedRow_le O μ hDout hDin hDc)).trans
    (finrank_cutInvariants n s C hDc).le

end Compact

end FermionicPEPS

end LGT

end
