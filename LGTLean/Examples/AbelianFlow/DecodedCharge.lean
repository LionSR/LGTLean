/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.DecodedFlux

/-!
# Electric labels of the decoded basis

Each tree coordinate is Fourier transformed independently. There is one
character per nonroot vertex. The remaining character, at the origin,
is forced by neutrality. The bijection between group elements and characters
only chooses a numbering of the columns.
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

/-- Two neutral assignments agreeing off one site agree everywhere. -/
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

/-- Number the columns of a register's Fourier transform. -/
def letter : G ≃ Dual G := Fintype.equivOfCardEq card_dual.symm

/-- Vertex charge in Fourier coordinates. -/
def electric (z : 𝒲) (v : 𝒱) : Dual G :=
  if v = 0 then (∏ w ∈ univ.erase (0 : 𝒱), letter (z (parent w)))⁻¹
  else letter (z (parent v))

omit [DecidableEq G] in
theorem electric_neutral (z : 𝒲) : ∏ v, electric z v = 1 := by
  rw [← mul_prod_erase _ _ (mem_univ 0)]
  have he : ∏ v ∈ univ.erase 0, electric z v =
      ∏ v ∈ univ.erase (0 : 𝒱), letter (z (parent v)) :=
    prod_congr rfl fun _ hv ↦ ite_eq_right (mem_erase.1 hv).1
  rw [he, electric, ite_eq_left rfl, inv_mul_cancel]

omit [DecidableEq G] in
theorem electric_tree (z : 𝒲) {e : ℰ} (he : e ∈ squareTorusTreeLinks) :
    electric z ((squareTorus L).dst e) = letter (z e) := by
  rw [electric, ite_eq_right (tree_step he).1, (tree_step he).2.1]

omit [DecidableEq G] in
theorem electric_eq_iff (z w : 𝒲) :
    electric z = electric w ↔ ∀ e ∈ squareTorusTreeLinks, z e = w e := by
  refine ⟨fun h e he ↦ letter.injective ?_, fun h ↦ ?_⟩
  · rw [← electric_tree z he, h, electric_tree w he]
  · refine neutral_ext (electric_neutral _) (electric_neutral _) 0 fun v hv ↦ ?_
    rw [electric, ite_eq_right hv, electric, ite_eq_right hv, h _ (parent_mem hv)]

open scoped Classical in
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
theorem single_phase (z : 𝒲) (v : 𝒱) (x : G) :
    ∏ w, chr (electric z w) ((Pi.mulSingle v x : 𝒱 → G) w) = chr (electric z v) x := by
  rw [prod_eq_single_of_mem v (mem_univ v), Pi.mulSingle_eq_same]
  intro w _ hw
  rw [Pi.mulSingle_eq_of_ne hw, chr_one]

end LGT.AbelianFields.FourierTree

end
