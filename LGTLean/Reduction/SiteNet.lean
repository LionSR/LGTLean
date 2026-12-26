/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GroundStateClustering
import LGTLean.Reduction.BoxCompression
import LGTLean.Reduction.ProductVacuum.FermionNet

/-!
# Nets of operators that leave the other sites unchanged, and their matrices on a box

Let `𝔄` be a net of local algebras of bounded operators on `ℓ²(𝔼 → κ)`. The restriction to a finite
box of configurations maps an operator to a matrix. It is not multiplicative, but it is on the
products of operators of disjoint regions, if **an operator of a region does not change the states
of the sites outside the region** (`LGT.FluxTail.IsSiteNet`): then there is only one intermediate
configuration, and it is in the box (`LGT.FluxTail.IsSiteNet.compressMatrix_mul`). So the matrices
generate a net on the box (`LGT.FluxTail.IsSiteNet.boxNet`).

The property holds for

* the operators on the tensor factors (`LGT.FluxTail.isSiteNet_configNet`);
* the even operators of fermions, with their strings (`LGT.FluxTail.isSiteNet_fermionNet`).

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody Matrix LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

variable {𝔼 κ : Type*}

/-- **A net whose operators leave the sites outside their region unchanged**, and that contains the
bounded functions of the state of a site. -/
structure IsSiteNet (𝔄 : LocalNet ℂ 𝔼 (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) : Prop where
  /-- An operator does not change the states of the sites outside its region. -/
  apply_eq_zero : ∀ {A : Finset 𝔼} {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}, O ∈ 𝔄.region A →
    ∀ {x y : 𝔼 → κ}, (∃ e ∉ A, x e ≠ y e) → O (ketL2 y) x = 0
  /-- The bounded functions of the state of a site are operators of the site. -/
  mulOp_mem : ∀ (e : 𝔼) {g : (𝔼 → κ) → ℝ} {C : ℝ} (hg : ∀ x, |g x| ≤ C),
    (∀ x x' : 𝔼 → κ, x e = x' e → g x = g x') → mulOp g C hg ∈ 𝔄.region {e}

theorem isSiteNet_configNet : IsSiteNet (configNet 𝔼 κ) where
  apply_eq_zero hO := (mem_configNet_region_iff.1 hO).1 _ _
  mulOp_mem e _ _ hg h := mulOp_mem_configNet hg fun x x' hx ↦
    h x x' (hx e (Finset.mem_singleton_self e))

theorem isSiteNet_fermionNet [Fintype 𝔼] [DecidableEq 𝔼] {p : 𝔼 → κ → ZMod 2}
    {r : 𝔼 → 𝔼 → Prop} [DecidableRel r] (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r) :
    IsSiteNet (fermionNet hr) where
  apply_eq_zero hO := apply_eq_zero_of_mem_fermionRegion hO
  mulOp_mem e _ _ hg h := mulOp_mem_fermionRegion hg fun x x' hx ↦
    h x x' (hx e (Finset.mem_singleton_self e))

namespace IsSiteNet

variable {𝔄 : LocalNet ℂ 𝔼 (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)} (h : IsSiteNet 𝔄)

include h

/-- The matrix elements of a product of operators of disjoint regions: there is one intermediate
configuration. -/
theorem mul_apply [DecidableEq 𝔼] {A A' : Finset 𝔼} (hA : Disjoint A A')
    {O O' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hO : O ∈ 𝔄.region A) (hO' : O' ∈ 𝔄.region A')
    (x y : 𝔼 → κ) :
    (O * O') (ketL2 y) x = O (ketL2 (A.piecewise y x)) x * O' (ketL2 y) (A.piecewise y x) := by
  have h1 := ((hasSum_smul_ketL2 (O' (ketL2 y))).mapL O).mapL (innerSL ℂ (ketL2 x))
  simp only [innerSL_apply_apply, inner_ketL2, map_smul, smul_eq_mul] at h1
  refine h1.unique ?_
  rw [mul_comm]
  refine hasSum_single _ fun z hz ↦ ?_
  obtain ⟨e, he⟩ := Function.ne_iff.1 hz
  by_cases heA : e ∈ A
  · rw [Finset.piecewise_eq_of_mem _ _ _ heA] at he
    rw [h.apply_eq_zero hO' ⟨e, Finset.disjoint_left.1 hA heA, he⟩, zero_mul]
  · rw [Finset.piecewise_eq_of_notMem _ _ _ heA] at he
    rw [h.apply_eq_zero hO ⟨e, heA, he.symm⟩, mul_zero]

variable [Fintype 𝔼]

/-- **The matrices on a box are multiplicative** for operators of disjoint regions. -/
theorem compressMatrix_mul [DecidableEq 𝔼] {A A' : Finset 𝔼} (hA : Disjoint A A')
    {O O' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hO : O ∈ 𝔄.region A) (hO' : O' ∈ 𝔄.region A')
    (s : 𝔼 → Finset κ) :
    compressMatrix (boxConfig s) (O * O') =
      compressMatrix (boxConfig s) O * compressMatrix (boxConfig s) O' := by
  classical
  ext x y
  set z : ∀ e, s e := A.piecewise y x with hz
  have hzz : boxConfig s z = A.piecewise (boxConfig s y) (boxConfig s x) := funext fun e ↦ by
    by_cases he : e ∈ A <;> simp [boxConfig, hz, he]
  rw [Matrix.mul_apply, compressMatrix_apply, h.mul_apply hA hO hO', ← hzz,
    Finset.sum_eq_single z]
  · rfl
  · intro w _ hw
    obtain ⟨e, he⟩ := Function.ne_iff.1 hw
    rw [compressMatrix_apply, compressMatrix_apply]
    by_cases heA : e ∈ A
    · rw [h.apply_eq_zero hO' ⟨e, Finset.disjoint_left.1 hA heA, fun h ↦ he ?_⟩, mul_zero]
      rw [hz, Finset.piecewise_eq_of_mem _ _ _ heA]
      exact Subtype.ext h
    · rw [h.apply_eq_zero hO ⟨e, heA, fun h ↦ he ?_⟩, zero_mul]
      rw [hz, Finset.piecewise_eq_of_notMem _ _ _ heA]
      exact (Subtype.ext h).symm
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- **The net on a box**: the algebra of a region is generated by the matrices of its operators. -/
def boxNet [DecidableEq 𝔼] [DecidableEq κ] (s : 𝔼 → Finset κ) :
    LocalNet ℂ 𝔼 (Matrix (∀ e, s e) (∀ e, s e) ℂ) where
  region A := Algebra.adjoin ℂ (compressMatrix (boxConfig s) '' (𝔄.region A : Set _))
  mono _ _ hA := Algebra.adjoin_mono (Set.image_mono (𝔄.mono hA))
  commute_of_disjoint A A' hA a ha b hb := by
    refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hb ?_ 
    rintro _ ⟨O', hO', rfl⟩
    refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha ?_).symm
    rintro _ ⟨O, hO, rfl⟩
    rw [Commute, SemiconjBy, ← h.compressMatrix_mul hA hO hO',
      ← h.compressMatrix_mul hA.symm hO' hO, (𝔄.commute_of_disjoint hA hO hO').eq]

theorem compressMatrix_mem [DecidableEq 𝔼] [DecidableEq κ] {A : Finset 𝔼}
    {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hO : O ∈ 𝔄.region A) (s : 𝔼 → Finset κ) :
    compressMatrix (boxConfig s) O ∈ (h.boxNet s).region A :=
  Algebra.subset_adjoin ⟨O, hO, rfl⟩

/-- Every real function of the state of a site, bounded or not, gives a matrix of the site on the
box. -/
theorem diagonal_mem [DecidableEq 𝔼] [DecidableEq κ] (s : 𝔼 → Finset κ) (e : 𝔼) (u : κ → ℝ) :
    diagonal (fun x : ∀ e, s e ↦ (u (x e) : ℂ)) ∈ (h.boxNet s).region {e} := by
  classical
  set g : κ → ℝ := fun a ↦ if a ∈ s e then u a else 0 with hg
  have hb : ∀ x : 𝔼 → κ, |g (x e)| ≤ ∑ a ∈ s e, |u a| := fun x ↦ by
    by_cases hx : x e ∈ s e
    · rw [hg]
      simp only [ite_eq_left hx]
      exact Finset.single_le_sum (f := fun a ↦ |u a|) (fun _ _ ↦ abs_nonneg _) hx
    · rw [hg]
      simp only [ite_eq_right hx, abs_zero]
      exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h1 := h.compressMatrix_mem (h.mulOp_mem e (g := fun x ↦ g (x e)) hb
    fun x x' hx ↦ by rw [hx]) s
  convert h1 using 1
  ext x y
  rw [compressMatrix_apply, mulOp_apply, ketL2_apply, diagonal_apply]
  simp only [(boxConfig s).injective.eq_iff, mul_ite, mul_one, mul_zero]
  refine if_congr Iff.rfl ?_ rfl
  have h2 : (boxConfig s x) e ∈ s e := (x e).property
  rw [hg]
  simp only [ite_eq_left h2]
  rfl

end IsSiteNet

end FluxTail

end LGT

end
