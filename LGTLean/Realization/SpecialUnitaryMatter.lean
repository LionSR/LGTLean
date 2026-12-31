/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FermionFieldAlgebra
import LGTLean.Realization.SpecialUnitaryElectricField

/-!
# The gauge-invariant operators of `SU(N)` lattice gauge theory with fermions

The states are the wave functions of the links, the polynomial functions of the `SU(N)` link
variables without a truncation, tensored with a space of matter. The functions of the links act by
multiplication, the electric fields as derivations and the matter fields on the second factor;
these are links, electric fields and matter fields in the sense of `LGT.GaugeMatterFields`
(`LGT.ElectricFields.withMatter`).

For a finite family of fermion multiplets of `N` colours at vertices of the lattice, an operator
that is a polynomial in the links, the electric fields and the `ψ`, `ψ†` commutes with the gauge
transformations if and only if it is a polynomial in the Wilson loops, the strings and the
junctions of `N` strings, all with insertions of electric fields
(`LGT.commute_gaugeUnit_fock_iff`). This is the corrected form of arXiv:1503.02312,
lines 807–812, for the operators of the whole Hamiltonian theory. Recorded in
`docs/paper-gaps/zcr16_gauge_invariant_operators.tex`.
-/

open Matrix TensorProduct

noncomputable section

namespace LGT

open LinkFunction GroupElement

section WithMatter

variable {G : Type*} [Group G] {N : ℕ} {D : G →* Matrix (Fin N) (Fin N) ℂ} {V E : Type*}
  {Λ : Lattice V E} {F M 𝓟 𝓗 : Type*} [AddCommGroup 𝓟] [Module ℂ 𝓟] [AddCommGroup 𝓗] [Module ℂ 𝓗]

/-- The product of an operator of the links and an operator of the matter. -/
def tensorUnit (u : (Module.End ℂ 𝓟)ˣ) (v : (Module.End ℂ 𝓗)ˣ) : (Module.End ℂ (𝓟 ⊗[ℂ] 𝓗))ˣ :=
  Units.map (Module.End.rTensorAlgHom ℂ 𝓟 𝓗).toMonoidHom u *
    Units.map (Module.End.lTensorAlgHom ℂ 𝓗 𝓟).toMonoidHom v

theorem commute_rTensor_lTensor (X : Module.End ℂ 𝓟) (Y : Module.End ℂ 𝓗) :
    Commute (Module.End.rTensorAlgHom ℂ 𝓟 𝓗 X) (Module.End.lTensorAlgHom ℂ 𝓗 𝓟 Y) :=
  TensorProduct.ext' fun _ _ ↦ rfl

theorem conjAlgEquiv_tensorUnit_rTensor (u : (Module.End ℂ 𝓟)ˣ) (v : (Module.End ℂ 𝓗)ˣ)
    (X : Module.End ℂ 𝓟) : conjAlgEquiv ℂ (tensorUnit u v) (Module.End.rTensorAlgHom ℂ 𝓟 𝓗 X) =
      Module.End.rTensorAlgHom ℂ 𝓟 𝓗 (conjAlgEquiv ℂ u X) := by
  rw [conjAlgEquiv_apply, Units.mul_inv_eq_iff_eq_mul, conjAlgEquiv_apply]
  change Module.End.rTensorAlgHom ℂ 𝓟 𝓗 u * Module.End.lTensorAlgHom ℂ 𝓗 𝓟 v * _ =
    _ * (Module.End.rTensorAlgHom ℂ 𝓟 𝓗 u * Module.End.lTensorAlgHom ℂ 𝓗 𝓟 v)
  rw [mul_assoc, ← (commute_rTensor_lTensor X (v : Module.End ℂ 𝓗)).eq, ← mul_assoc,
    ← mul_assoc, ← map_mul, ← map_mul, Units.inv_mul_cancel_right]

theorem conjAlgEquiv_tensorUnit_lTensor (u : (Module.End ℂ 𝓟)ˣ) (v : (Module.End ℂ 𝓗)ˣ)
    (Y : Module.End ℂ 𝓗) : conjAlgEquiv ℂ (tensorUnit u v) (Module.End.lTensorAlgHom ℂ 𝓗 𝓟 Y) =
      Module.End.lTensorAlgHom ℂ 𝓗 𝓟 (conjAlgEquiv ℂ v Y) := by
  rw [conjAlgEquiv_apply, Units.mul_inv_eq_iff_eq_mul, conjAlgEquiv_apply]
  change Module.End.rTensorAlgHom ℂ 𝓟 𝓗 u * Module.End.lTensorAlgHom ℂ 𝓗 𝓟 v * _ =
    _ * (Module.End.rTensorAlgHom ℂ 𝓟 𝓗 u * Module.End.lTensorAlgHom ℂ 𝓗 𝓟 v)
  rw [← mul_assoc _ (Module.End.rTensorAlgHom ℂ 𝓟 𝓗 u), ← (commute_rTensor_lTensor _ _).eq,
    mul_assoc, mul_assoc, ← map_mul, ← map_mul, Units.inv_mul_cancel_right]

/-- **Links and electric fields on `𝓟`, matter fields on `𝓗`**, as operators on `𝓟 ⊗ 𝓗`, where the
gauge transformations are conjugations with invertible operators. -/
def ElectricFields.withMatter (S : ElectricFields D Λ F (Module.End ℂ 𝓟))
    (m : MatterFields D V M (Module.End ℂ 𝓗)) (u : (V → G) → (Module.End ℂ 𝓟)ˣ)
    (v : (V → G) → (Module.End ℂ 𝓗)ˣ) (hu : ∀ k X, S.act k X = conjAlgEquiv ℂ (u k) X)
    (hv : ∀ k Y, m.act k Y = conjAlgEquiv ℂ (v k) Y) :
    GaugeMatterFields D Λ F M (Module.End ℂ (𝓟 ⊗[ℂ] 𝓗)) where
  link := (Module.End.rTensorAlgHom ℂ 𝓟 𝓗).comp S.link
  loc := S.loc
  el f a b := Module.End.rTensorAlgHom ℂ 𝓟 𝓗 (S.el f a b)
  act k := (conjAlgEquiv ℂ (tensorUnit (u k) (v k))).toAlgHom
  act_link k p p' h := by
    refine (conjAlgEquiv_tensorUnit_rTensor _ _ _).trans ?_
    exact congrArg (Module.End.rTensorAlgHom ℂ 𝓟 𝓗) ((hu k _).symm.trans (S.act_link k p p' h))
  act_el k f a b := by
    refine (conjAlgEquiv_tensorUnit_rTensor _ _ _).trans ?_
    rw [← hu, S.act_el]
    simp only [map_sum, map_smul]
  el_link f a b p := by
    obtain ⟨p', h⟩ := S.el_link f a b p
    exact ⟨p', by simpa using congrArg (Module.End.rTensorAlgHom ℂ 𝓟 𝓗) h⟩
  el_el f a b f' a' b' := by
    have h := Submodule.mem_map_of_mem (f := (Module.End.rTensorAlgHom ℂ 𝓟 𝓗).toLinearMap)
      (S.el_el f a b f' a' b')
    rw [Submodule.map_span, ← Set.range_comp] at h
    simpa [Function.comp_def] using h
  mloc := m.loc
  ψ f a := Module.End.lTensorAlgHom ℂ 𝓗 𝓟 (m.ψ f a)
  ψdag f a := Module.End.lTensorAlgHom ℂ 𝓗 𝓟 (m.ψdag f a)
  act_ψ k f a := by
    refine (conjAlgEquiv_tensorUnit_lTensor _ _ _).trans ?_
    rw [← hv, m.act_ψ]
    simp only [map_sum, map_smul]
  act_ψdag k f a := by
    refine (conjAlgEquiv_tensorUnit_lTensor _ _ _).trans ?_
    rw [← hv, m.act_ψdag]
    simp only [map_sum, map_smul]
  commute_link := by
    rintro p _ (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> exact commute_rTensor_lTensor _ _
  commute_el := by
    rintro f a b _ (⟨t, rfl⟩ | ⟨t, rfl⟩) <;> exact commute_rTensor_lTensor _ _
  sgn := m.sgn
  exchange := by
    have h : ∀ x ∈ m.components, ∀ y ∈ m.components, ∃ c : ℂ,
        Module.End.lTensorAlgHom ℂ 𝓗 𝓟 x * Module.End.lTensorAlgHom ℂ 𝓗 𝓟 y =
          m.sgn • (Module.End.lTensorAlgHom ℂ 𝓗 𝓟 y * Module.End.lTensorAlgHom ℂ 𝓗 𝓟 x) +
            algebraMap ℂ _ c := fun x hx y hy ↦ by
      obtain ⟨c, hc⟩ := m.exchange x hx y hy
      exact ⟨c, by rw [← map_mul, hc, map_add, map_smul, map_mul, AlgHom.commutes]⟩
    rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩) _ (⟨t', rfl⟩ | ⟨t', rfl⟩)
    · exact h _ (.inl ⟨t, rfl⟩) _ (.inl ⟨t', rfl⟩)
    · exact h _ (.inl ⟨t, rfl⟩) _ (.inr ⟨t', rfl⟩)
    · exact h _ (.inr ⟨t, rfl⟩) _ (.inl ⟨t', rfl⟩)
    · exact h _ (.inr ⟨t, rfl⟩) _ (.inr ⟨t', rfl⟩)

end WithMatter

variable {N : ℕ} {V E M : Type*} (Λ : Lattice V E) [Fintype M] [DecidableEq M] (loc : M → V)

/-- **The operators of `SU(N)` lattice gauge theory with fermion multiplets** at the vertices
`loc f`, on the tensor product of the wave functions of the links and the Fock space. -/
def specialUnitaryFermionFields :
    GaugeMatterFields (RepFunctions.specialUnitaryHom (Fin N)) Λ (E × Bool) M
      (Module.End ℂ (polynomialAlgebra (RepFunctions.specialUnitaryHom (Fin N)) E ⊗[ℂ]
          FermionFock.Fock (Fin N × M))) :=
  (specialUnitaryFields (n := Fin N) Λ).withMatter (fockFields (RepFunctions.specialUnitaryHom (Fin
      N)) loc) (gaugeUnit Λ)
    (FermionFock.matter (modeRep (RepFunctions.specialUnitaryHom (Fin N)) loc)).charge (fun _ _ ↦
        rfl) fun _ _ ↦ rfl

/-- **The gauge-invariant operators of `SU(N)` lattice gauge theory with fermions**: on any
lattice, finite or infinite, an operator that is a polynomial in the links, the electric fields
and the fermion multiplets commutes with the gauge transformations if and only if it is a
polynomial in the Wilson loops, the strings `ψ† K ψ` and the junctions of `N` strings, with
insertions of electric fields. -/
theorem commute_gaugeUnit_fock_iff
    {X : Module.End ℂ
      (polynomialAlgebra (RepFunctions.specialUnitaryHom (Fin N)) E ⊗[ℂ] FermionFock.Fock (Fin N ×
          M))}
    (hX : X ∈ (specialUnitaryFermionFields (N := N) Λ loc).fieldAlgebra) :
    (∀ k : V → specialUnitaryGroup (Fin N) ℂ, Commute (tensorUnit (gaugeUnit Λ k)
        ((FermionFock.matter (modeRep (RepFunctions.specialUnitaryHom (Fin N)) loc)).charge k) :
            Module.End ℂ _) X) ↔
      X ∈ (specialUnitaryFermionFields (N := N) Λ loc).stringAlgebra := by
  rw [GaugeMatterFields.mem_stringAlgebra_iff _ continuous_subtypeVal
    (fun g ↦ (mem_specialUnitaryGroup_iff.mp g.property).2) (fun U hU ↦ ⟨⟨U, hU⟩, rfl⟩),
    and_iff_right hX]
  refine forall_congr' fun k ↦ ?_
  change _ ↔ conjAlgEquiv ℂ (tensorUnit _ _) X = X
  rw [conjAlgEquiv_apply, Units.mul_inv_eq_iff_eq_mul]
  rfl

end LGT
