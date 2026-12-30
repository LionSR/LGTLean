/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.DualWeights.CubicalGeometry
import LGTLean.DualWeights.CubicalLink
import LGTLean.DualWeights.NegativeTerm
import Mathlib.MeasureTheory.Integral.Pi

/-!
# A positive two-state sum for cubical boundaries

On the three-dimensional periodic lattice, choose any subset of cubes. Its
outward-oriented plaquettes have strictly positive `SU(N)` weight for `N ≥ 2`.
This is about the occupation weight in arXiv:1811.02817, equation `Yang_exp`,
after summing the representation labels.

We keep all plaquette corner variables, dividing by `N^4` for each unused face.
`boundary_formula` expresses the result using one binary variable per link,
with a local nonnegative weight for each link and each vertex.
-/

open MeasureTheory Finset
open scoped ComplexOrder

noncomputable section

namespace LGT.DualWeights.Cubical

variable {L N : ℕ}

/-- At each site, a color slot for every incident plaquette corner. -/
abbrev Colors (L N : ℕ) := Site 3 L → Slot → Fin N

private def colorEquiv (L N : ℕ) : Colors L N ≃ (Plaquette 3 L → Fin 4 → Fin N) :=
  (Equiv.curry _ _ _).symm.trans (((cornerEquiv L).symm.arrowCongr (Equiv.refl _)).trans
    (Equiv.curry _ _ _))

/-- Restrict the site colors to the corners at one end of a given link. -/
def endColors (c : Colors L N) (e : Link 3 L) (t : Bool) : Fin 4 → Fin N :=
  c (if t then e.1 + step e.2 else e.1) ∘ cornerSlot (e.2, t)

private theorem color_address (c : Colors L N) (e : Link 3 L) (i : Fin 4) (t : Bool) :
    colorEquiv L N c (address e i).1 ((if t then colCorner else rowCorner) (address e i).2) =
      endColors c e t i :=
  congrArg (Function.uncurry c) (corner_address e i t)

/-- Multiplicity of the unused corner assignments. -/
def padding (N : ℕ) (h : Region L) (p : Plaquette 3 L) : ℂ :=
  if active h p then 1 else (N : ℂ) ^ 4

private def faceSide (h : Region L) (U : Link 3 L → SU N) (p : Plaquette 3 L)
    (c : Fin 4 → Fin N) (k : Fin 4) : ℂ :=
  strand (active h p) (isForward (outward h p) k) (U (side p k)) (c (rowCorner k))
    (c (colCorner k))

private theorem faceSide_sum (h : Region L) (U : Link 3 L → SU N) (p : Plaquette 3 L) :
    (∑ c, ∏ k, faceSide h U p c k) =
      padding N h p * (tr (plaquetteVariable U p) ^ boundary h true p *
        tr (plaquetteVariable U p)⁻¹ ^ boundary h false p) := by
  cases ha : active h p
  · simp [faceSide, strand, ha, padding, boundary]
  · have hs := sum_corners (p, outward h p)
      (fun e ↦ (U e : Matrix (Fin N) (Fin N) ℂ)) (fun e ↦ (U e : Matrix (Fin N) (Fin N) ℂ))
    rw [faceTrace_coe] at hs
    cases ho : outward h p <;>
      simpa [faceSide, strand, ha, ho, padding, boundary, entry] using hs

private theorem faceSide_address (h : Region L) (U : Link 3 L → SU N) (c : Colors L N)
    (e : Link 3 L) (i : Fin 4) :
    let p := (address e i).1
    let k := (address e i).2
    let r := ringColors h e
    faceSide h U p (colorEquiv L N c p) k =
      strand (r i != r (i - 1)) (r i == (e.2 == 1)) (U e)
        (endColors c e false i) (endColors c e true i) := by
  obtain ⟨ha, ho⟩ := address_orientation h e i
  dsimp only
  rw [faceSide, side_address, ← color_address c e i false, ← color_address c e i true, ← ha]
  by_cases hp : active h (address e i).1
  · rw [ho hp]; rfl
  · simp [strand, hp]

variable [NeZero L]

private def linkEntries (h : Region L) (c : Colors L N) (e : Link 3 L) (U : SU N) : ℂ :=
  strands (ringColors h e) (e.2 == 1) (endColors c e false) (endColors c e true) U

private theorem sum_colors (h : Region L) (U : Link 3 L → SU N) :
    (∏ p, padding N h p) * (∏ p, tr (plaquetteVariable U p) ^ boundary h true p *
        tr (plaquetteVariable U p)⁻¹ ^ boundary h false p) =
      ∑ c : Colors L N, ∏ e, linkEntries h c e (U e) := by
  rw [← prod_mul_distrib]
  simp_rw [← faceSide_sum]
  rw [prod_univ_sum, Fintype.piFinset_univ, ← (colorEquiv L N).sum_comp]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [← Fintype.prod_prod_type', ← (addressEquiv L).prod_comp, Fintype.prod_prod_type]
  exact prod_congr rfl fun e _ ↦ prod_congr rfl fun i _ ↦ faceSide_address h U c e i

/-- Sum over corner colors after doing all one-link integrals. -/
theorem integrate_links (hN : 2 ≤ N) (h : Region L) :
    (∏ p, padding N h p) * weight N (boundary h true) (boundary h false) =
      ∑ c : Colors L N, ∏ e, linkTensor (pattern (ringColors h e))
        (endColors c e false) (endColors c e true) := by
  have hc (c : Colors L N) : Continuous fun U : Link 3 L → SU N ↦
      ∏ e, linkEntries h c e (U e) := by
    simp only [linkEntries, strands]
    refine continuous_finsetProd _ fun e _ ↦ continuous_finsetProd _ fun i _ ↦ ?_
    unfold strand
    split_ifs
    · exact (continuous_entry _ _).comp (continuous_apply e)
    · exact continuous_star.comp ((continuous_entry _ _).comp (continuous_apply e))
    · exact continuous_const
  rw [weight, ← integral_const_mul]
  simp_rw [sum_colors]
  rw [integral_finsetSum _ fun c _ ↦ integrable_link (hc c)]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [linkMeasure, integral_fintype_prod_eq_prod (linkEntries h c)]
  exact prod_congr rfl fun e _ ↦ integral_strands hN _ _ _ _

/-- The labels of the six half-links at a site. -/
def localLabels (s : Link 3 L → Bool) (v : Site 3 L) (a : Arm) : Bool :=
  s (if a.2 then v - step a.1 else v, a.1)

/-- Reassign the column ends to their sites. -/
@[to_additive]
theorem prod_ends {M : Type*} [CommMonoid M] (F : Site 3 L → Arm → M) :
    (∏ e : Link 3 L, F e.1 (e.2, false) * F (e.1 + step e.2) (e.2, true)) =
      ∏ v, ∏ a, F v a := by
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, prod_mul_distrib]
  rw [mul_comm]
  congr 1
  rw [prod_comm, prod_comm (f := fun v a ↦ F v (a, true))]
  exact prod_congr rfl fun a _ ↦ Equiv.prod_comp (Equiv.addRight (step a)) (fun v ↦ F v (a, true))

private theorem sum_endTensors (h : Region L) (s : Link 3 L → Bool) :
    (∑ c : Colors L N, ∏ e, endTensor (pattern (ringColors h e)) (s e) (endColors c e false) *
      endTensor (pattern (ringColors h e)) (s e) (endColors c e true)) =
      ∏ v, vertex N (atSite h v) (localLabels s v) := by
  unfold vertex
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [← prod_ends]
  refine prod_congr rfl fun e _ ↦ ?_
  obtain ⟨v, a⟩ := e
  simp only [endColors, ite_true, Bool.false_eq_true, ite_false, endTensor_comp,
    localLabels, add_sub_cancel_right, starChoices, ← ringColors_column]
  rfl

/-- Weight for the binary channels at fixed interface, including the normalization
of the unused colors. -/
def channelWeight (N : ℕ) (h : Region L) (s : Link 3 L → Bool) : ℂ :=
  ((∏ e, coefficient N (pattern (ringColors h e)) (s e)) *
    ∏ v, vertex N (atSite h v) (localLabels s v)) / (∏ p, padding N h p)

theorem padding_pos (hN : 2 ≤ N) (h : Region L) : 0 < ∏ p, padding N h p := by
  have hn : 0 < (N : ℂ) := by exact_mod_cast (show 0 < N by omega)
  exact prod_pos fun _ _ ↦ by unfold padding; split <;> positivity

/-- **An exact bond-dimension-two representation.** A single binary index on each
link couples the six-leg vertex tensors. Only four-strand links need both values. -/
theorem boundary_formula (hN : 2 ≤ N) (h : Region L) :
    weight N (boundary h true) (boundary h false) = ∑ s, channelWeight N h s := by
  unfold channelWeight
  rw [← sum_div, eq_div_iff (padding_pos hN h).ne', mul_comm, integrate_links hN]
  simp only [linkTensor, prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  simp only [prod_mul_distrib]
  rw [← mul_sum, ← sum_endTensors]
  simp only [prod_mul_distrib]

/-- Each summand is real and nonnegative. -/
theorem channelWeight_nonneg (hN : 2 ≤ N) (h : Region L) (s : Link 3 L → Bool) :
    0 ≤ channelWeight N h s :=
  div_nonneg (mul_nonneg (prod_nonneg fun _ _ ↦ coefficient_nonneg hN _ _)
    (prod_nonneg fun _ _ ↦ vertex_nonneg hN _ _)) (padding_pos hN h).le

theorem channelWeight_first_pos (hN : 2 ≤ N) (h : Region L) :
    0 < channelWeight N h (fun _ ↦ false) :=
  div_pos (mul_pos (prod_pos fun _ _ ↦ coefficient_first_pos hN _)
    (prod_pos fun _ _ ↦ vertex_first_pos hN _)) (padding_pos hN h)

/-- **Strict positivity for the boundary of any set of cubes** in the
three-dimensional periodic lattice. This includes links with four incident faces.
The complex order means that the imaginary part vanishes as well. -/
theorem weight_boundary_pos (hN : 2 ≤ N) (h : Region L) :
    0 < weight N (boundary h true) (boundary h false) := by
  rw [boundary_formula hN]
  exact sum_pos' (fun s _ ↦ channelWeight_nonneg hN h s)
    ⟨_, mem_univ _, channelWeight_first_pos hN h⟩

/-- For `SU(2)` the orientation of each individual plaquette can be arbitrary.
The condition is a binary boundary, with no multiplicities or winding sectors. -/
theorem weight_boundary_two_pos (h : Region L) (n nbar : Plaquette 3 L → ℕ)
    (hn : ∀ p, n p + nbar p = if active h p then 1 else 0) :
    0 < weight 2 n nbar := by
  have he : weight 2 n nbar = weight 2 (boundary h true) (boundary h false) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
    refine prod_congr rfl fun p _ ↦ ?_
    have hp : boundary h true p + boundary h false p = if active h p then 1 else 0 := by
      cases ha : active h p <;> cases ho : outward h p <;> simp [boundary, ha, ho]
    rw [tr_inv_two, ← pow_add, ← pow_add, hn p, hp]
  exact he.symm ▸ weight_boundary_pos le_rfl h

end LGT.DualWeights.Cubical
