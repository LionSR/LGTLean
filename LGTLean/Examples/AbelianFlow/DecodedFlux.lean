/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.DecodedAction

/-!
# Magnetic labels of the decoded basis

A flux assignment of total product one is freely specifiable. It determines
exactly the labels on the links outside the spanning tree and away from the
corner. There is no inversion of a many-body matrix.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields.FourierTree

open AbelianDuality AbelianPotts GroupElement QuantumDouble QuantumDouble.TreeRegisters
open QuantumDouble.TreeRegisters.Seam ManyBody.Reversible
variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => TorusLink L L
local notation "𝒲" => TorusLink L L → G

/-- Fluxes of the connection whose decoded label is `z`. -/
def magnetic : (𝒲) →* (𝒱 → G) :=
  (flux (torusPlaquettes L L)).comp decoded.symm.toMonoidHom

omit [DecidableEq G] in
theorem magnetic_decode (g : 𝒲) :
    magnetic (decode g) = flux (torusPlaquettes L L) g := by
  change flux _ (decoded.symm (decoded g)) = _
  rw [MulEquiv.symm_apply_apply]

omit [DecidableEq G] in
theorem magnetic_neutral (z : 𝒲) : ∏ v, magnetic z v = 1 :=
  prod_flux_torus (decoded.symm z)

omit [DecidableEq G] in
theorem magnetic_surjective {s : 𝒱 → G} (hs : ∏ v, s v = 1) : ∃ z : 𝒲, magnetic z = s := by
  obtain ⟨g, hg⟩ := exists_flux_torus_eq s hs
  exact ⟨decode g, (magnetic_decode g).trans hg⟩

omit [DecidableEq G] in
theorem magnetic_one_iff (z : 𝒲) :
    magnetic z = 1 ↔ ∀ e ∈ (controls L)ᶜ, e ∉ squareTorusTreeLinks → z e = 1 := by
  obtain ⟨g, rfl⟩ := decoded.surjective z
  rw [decoded_apply, magnetic_decode, ← ready_iff]
  have h : flux (torusPlaquettes L L) g = 1 ↔ IsFlat (squareTorusPlaquettes L) g :=
    ⟨fun h v ↦ congrFun h v, fun h ↦ funext h⟩
  rw [h, flat_iff_decode, and_iff_left (Commute.all _ _)]

omit [DecidableEq G] in
theorem magnetic_eq_iff (z w : 𝒲) : magnetic z = magnetic w ↔
    ∀ e ∈ (controls L)ᶜ, e ∉ squareTorusTreeLinks → z e = w e := by
  rw [← div_eq_one, ← map_div, magnetic_one_iff]
  simp only [Pi.div_apply, div_eq_one]

omit [DecidableEq G] in
theorem flux_of_basis {g z : 𝒲}
    (h : ∀ e ∉ squareTorusTreeLinks, decode g e = z e) :
    flux (torusPlaquettes L L) g = magnetic z :=
  (magnetic_decode _).symm.trans ((magnetic_eq_iff _ _).2 fun e _ ↦ h e)

omit [Fintype G] [DecidableEq G] [NeZero L] in
theorem controls_not_tree {e : ℰ} (he : e ∈ controls L) : e ∉ squareTorusTreeLinks := by
  rw [mem_controls.1 he]
  exact corner_not_tree _

end LGT.AbelianFields.FourierTree

end
