/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.DecodedAction

/-!
# The fluxes in the variables adapted to a tree

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. Fix the spanning tree `squareTorusTreeLinks` of the torus, with root `0`: the horizontal
links except those based in the column `L - 1`, and the vertical links of the column `0` except the
last one. The map `decode` is a bijective change of variables on configurations. It stores the gauge
transformation to tree gauge on the links of the tree, and the remaining variables on the other
links; the two links based at the corner `(-1, -1)` (`controls L`) store the two windings.

Let `magnetic z` be the family of the fluxes through the plaquettes of the configuration `g` with
`decode g = z`. It is a homomorphism. The product of all fluxes is one, and every family `s` with
`∏ v, s v = 1` occurs. Two configurations `z`, `w` have the same fluxes if and only if they agree on
the links that are neither in the tree nor at the corner. So these links carry exactly the
information about the fluxes.

## Main definitions

* `LGT.AbelianFields.FourierTree.magnetic`: the fluxes as a function of `z`.

## Main results

* `LGT.AbelianFields.FourierTree.magnetic_surjective`: all families with product one occur.
* `LGT.AbelianFields.FourierTree.magnetic_eq_iff`: equality of the fluxes.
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

/-- The homomorphism that maps `z` to the fluxes through the plaquettes of the configuration `g`
with `decode g = z`. -/
def magnetic : (𝒲) →* (𝒱 → G) :=
  (flux (torusPlaquettes L L)).comp decoded.symm.toMonoidHom

omit [DecidableEq G] in
/-- The fluxes of `decode g` in this sense are the fluxes of `g`. -/
theorem magnetic_decode (g : 𝒲) :
    magnetic (decode g) = flux (torusPlaquettes L L) g := by
  change flux _ (decoded.symm (decoded g)) = _
  rw [MulEquiv.symm_apply_apply]

omit [DecidableEq G] in
/-- The product of the fluxes through all plaquettes of the torus is one. -/
theorem magnetic_neutral (z : 𝒲) : ∏ v, magnetic z v = 1 :=
  prod_flux_torus (decoded.symm z)

omit [DecidableEq G] in
/-- Every family of group elements with product one is the family of fluxes of some
configuration. -/
theorem magnetic_surjective {s : 𝒱 → G} (hs : ∏ v, s v = 1) : ∃ z : 𝒲, magnetic z = s := by
  obtain ⟨g, hg⟩ := exists_flux_torus_eq s hs
  exact ⟨decode g, (magnetic_decode g).trans hg⟩

omit [DecidableEq G] in
/-- All fluxes of `z` are trivial if and only if `z` is trivial on the links that are neither in the
tree nor at the corner. -/
theorem magnetic_one_iff (z : 𝒲) :
    magnetic z = 1 ↔ ∀ e ∈ (controls L)ᶜ, e ∉ squareTorusTreeLinks → z e = 1 := by
  obtain ⟨g, rfl⟩ := decoded.surjective z
  rw [decoded_apply, magnetic_decode, ← ready_iff]
  have h : flux (torusPlaquettes L L) g = 1 ↔ IsFlat (squareTorusPlaquettes L) g :=
    ⟨fun h v ↦ congrFun h v, fun h ↦ funext h⟩
  rw [h, flat_iff_decode, and_iff_left (Commute.all _ _)]

omit [DecidableEq G] in
/-- Two configurations have the same fluxes if and only if they agree on the links that are neither
in the tree nor at the corner. -/
theorem magnetic_eq_iff (z w : 𝒲) : magnetic z = magnetic w ↔
    ∀ e ∈ (controls L)ᶜ, e ∉ squareTorusTreeLinks → z e = w e := by
  rw [← div_eq_one, ← map_div, magnetic_one_iff]
  simp only [Pi.div_apply, div_eq_one]

omit [DecidableEq G] in
/-- If `decode g` and `z` agree outside the tree, the fluxes of `g` are `magnetic z`. -/
theorem flux_of_basis {g z : 𝒲}
    (h : ∀ e ∉ squareTorusTreeLinks, decode g e = z e) :
    flux (torusPlaquettes L L) g = magnetic z :=
  (magnetic_decode _).symm.trans ((magnetic_eq_iff _ _).2 fun e _ ↦ h e)

omit [Fintype G] [DecidableEq G] [NeZero L] in
/-- The two corner links do not belong to the tree. -/
theorem controls_not_tree {e : ℰ} (he : e ∈ controls L) : e ∉ squareTorusTreeLinks := by
  rw [mem_controls.1 he]
  exact corner_not_tree _

end LGT.AbelianFields.FourierTree

end
