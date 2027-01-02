/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.DecodedFlux

/-!
# The charges in the variables adapted to a tree

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. Fix the spanning tree `squareTorusTreeLinks` of the torus, with root `0`: the horizontal
links except those based in the column `L - 1`, and the vertical links of the column `0` except the
last one. The map `decode` is a bijective change of variables on configurations. It stores the gauge
transformation to tree gauge on the links of the tree, and the remaining variables on the other
links; the two links based at the corner `(-1, -1)` (`controls L`) store the two windings. The link
of the tree ending at a vertex `v ≠ 0` is `parent v`.

After a Fourier transformation of the variables on the tree, each link of the tree carries a
character of `G`. We number the characters by the elements of `G` with a fixed bijection `letter`,
which need not be a homomorphism. For a configuration `z` let

    electric z v = letter (z (parent v))    for v ≠ 0,
    electric z 0 = (∏ v ≠ 0, letter (z (parent v)))⁻¹.

These are the charges at the vertices: under the gauge transformation by `k`, the corresponding
state is multiplied by `∏ v, electric z v (k v)` (`gauge_phase`). Their product is the trivial
character, and `electric z` determines `z` on the tree.

## Main definitions

* `LGT.AbelianFields.FourierTree.letter`: the numbering of the characters.
* `LGT.AbelianFields.FourierTree.electric`: the charges.

## Main results

* `LGT.AbelianFields.FourierTree.electric_neutral`, `LGT.AbelianFields.FourierTree.electric_eq_iff`,
  `LGT.AbelianFields.FourierTree.gauge_phase`.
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

/-- Two families in a commutative group, both with product one, that agree at all indices except one
are equal. -/
theorem neutral_ext {I A : Type*} [Fintype I] [CommGroup A]
    {s t : I → A} (hs : ∏ i, s i = 1) (ht : ∏ i, t i = 1) (v : I)
    (h : ∀ i, i ≠ v → s i = t i) : s = t := by
  classical
  funext i
  by_cases hi : i = v
  · subst i
    rw [← mul_prod_erase _ s (mem_univ v)] at hs
    rw [← mul_prod_erase _ t (mem_univ v)] at ht
    have he : ∏ i ∈ univ.erase v, s i = ∏ i ∈ univ.erase v, t i :=
      prod_congr rfl fun i hi ↦ h _ (mem_erase.1 hi).1
    rw [he] at hs
    exact mul_right_cancel (hs.trans ht.symm)
  · exact h i hi

/-- A fixed bijection between the elements and the characters of `G`. -/
def letter : G ≃ Dual G := Fintype.equivOfCardEq card_dual.symm

/-- The charge at the vertex `v`: the character numbered by `z` on the link of the tree ending at
`v`, for `v ≠ 0`, and the inverse of the product of all these characters for `v = 0`. -/
def electric (z : 𝒲) (v : 𝒱) : Dual G :=
  if v = 0 then (∏ w ∈ univ.erase (0 : 𝒱), letter (z (parent w)))⁻¹
  else letter (z (parent v))

omit [DecidableEq G] in
/-- The product of all charges is the trivial character. -/
theorem electric_neutral (z : 𝒲) : ∏ v, electric z v = 1 := by
  rw [← mul_prod_erase _ _ (mem_univ 0)]
  have he : ∏ v ∈ univ.erase 0, electric z v =
      ∏ v ∈ univ.erase (0 : 𝒱), letter (z (parent v)) :=
    prod_congr rfl fun _ hv ↦ ite_eq_right (mem_erase.1 hv).1
  rw [he, electric, ite_eq_left rfl, inv_mul_cancel]

omit [DecidableEq G] in
/-- For a link `e` of the tree, the charge at its end point is the character numbered by `z e`. -/
theorem electric_tree (z : 𝒲) {e : ℰ} (he : e ∈ squareTorusTreeLinks) :
    electric z ((squareTorus L).dst e) = letter (z e) := by
  rw [electric, ite_eq_right (tree_step he).1, (tree_step he).2.1]

omit [DecidableEq G] in
/-- Two configurations have the same charges if and only if they agree on the tree. -/
theorem electric_eq_iff (z w : 𝒲) :
    electric z = electric w ↔ ∀ e ∈ squareTorusTreeLinks, z e = w e := by
  refine ⟨fun h e he ↦ letter.injective ?_, fun h ↦ ?_⟩
  · rw [← electric_tree z he, h, electric_tree w he]
  · refine neutral_ext (electric_neutral _) (electric_neutral _) 0 fun v hv ↦ ?_
    rw [electric, ite_eq_right hv, electric, ite_eq_right hv, h _ (parent_mem hv)]

open scoped Classical in
/-- A product over the links of the tree is a product over the vertices different from the root. -/
theorem tree_prod {A : Type*} [CommMonoid A] (f : ℰ → A) :
    (∏ e : ℰ, if e ∈ squareTorusTreeLinks then f e else 1) =
      ∏ v ∈ univ.erase (0 : 𝒱), f (parent v) := by
  rw [← prod_filter]
  refine prod_bij' (fun e _ ↦ (squareTorus L).dst e) (fun v _ ↦ parent v)
    (fun e he ↦ mem_erase.2 ⟨(tree_step (mem_filter.1 he).2).1, mem_univ _⟩)
    (fun v hv ↦ mem_filter.2 ⟨mem_univ _, parent_mem (mem_erase.1 hv).1⟩)
    (fun e he ↦ (tree_step (mem_filter.1 he).2).2.1) (fun v _ ↦ parent_dst v) ?_
  exact fun e he ↦ congrArg f (tree_step (mem_filter.1 he).2).2.1.symm

omit [DecidableEq G] in
open scoped Classical in
/-- The product over the links `e` of the tree of the characters numbered by `z e`, evaluated at
`k v (k 0)⁻¹` for the end point `v` of `e`, is the product over all vertices of the charges
evaluated at `k v`. -/
theorem gauge_phase (z : 𝒲) (k : 𝒱 → G) :
    (∏ e : ℰ, if e ∈ squareTorusTreeLinks then
      chr (letter (z e)) (k ((squareTorus L).dst e) * (k 0)⁻¹) else 1) =
      ∏ v, chr (electric z v) (k v) := by
  rw [tree_prod, ← mul_prod_erase _ (fun v ↦ chr (electric z v) (k v)) (mem_univ 0)]
  conv_lhs => arg 2; ext v; rw [parent_dst]
  simp only [chr_mul, prod_mul_distrib]
  have he : ∏ v ∈ univ.erase 0, chr (electric z v) (k v) =
      ∏ v ∈ univ.erase (0 : 𝒱), chr (letter (z (parent v))) (k v) := by
    refine prod_congr rfl fun v hv ↦ ?_
    rw [electric, ite_eq_right (mem_erase.1 hv).1]
  rw [he, electric, ite_eq_left rfl, inv_chr, prod_chr, mul_comm]

omit [DecidableEq G] in
/-- For the gauge transformation by `x` at the vertex `v` the phase is the value at `x` of the
charge at `v`. -/
theorem single_phase (z : 𝒲) (v : 𝒱) (x : G) :
    ∏ w, chr (electric z w) ((Pi.mulSingle v x : 𝒱 → G) w) = chr (electric z v) x := by
  rw [prod_eq_single_of_mem v (mem_univ v), Pi.mulSingle_eq_same]
  intro w _ hw
  rw [Pi.mulSingle_eq_of_ne hw, chr_one]

end LGT.AbelianFields.FourierTree

end
