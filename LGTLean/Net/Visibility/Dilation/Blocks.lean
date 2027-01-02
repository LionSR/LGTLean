/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Purification

/-!
# The blocks of a joint operator between environment labels

Let `e : T × R ≃ Z` identify pairs of a system label and an environment label with joint labels. A
matrix `O` on the joint labels has for each two environment labels `r`, `s` a block
`block e O r s`, the matrix on `T` with entries `O (e (i, r)) (e (j, s))`. With the components
`slice e v r` of a joint vector,

    ⟪v, O w⟫ = ∑ r, ∑ s, ⟪slice e v r, block e O r s (slice e w s)⟫.

Now let the system and the environment both be distributed over a finite set `V` of sites, with
basis labels `X i` and `F i` at the site `i`. The equivalence `pair X F` combines a configuration
of the system and one of the environment into a configuration with values in `X i × F i`. If `O`
acts only on the sites in `S`, then so does every block of `O`, also for `r ≠ s`.

## Main definitions

* `ManyBody.Visibility.Dilation.block`, `ManyBody.Visibility.Dilation.pair`.

## Main results

* `ManyBody.Visibility.Dilation.block_inner`: matrix elements by blocks.
* `ManyBody.Visibility.Dilation.block_mem`: the support of the blocks.
-/

open Finset Matrix QuantumCircuit ManyBody.SpectralFlow
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility.Dilation

variable {T R Z : Type} [Fintype T] [Fintype R] [Fintype Z]
  {W : Submodule ℂ (EuclideanSpace ℂ T)}
  {e : T × R ≃ Z} {v w : EuclideanSpace ℂ Z}

local notation "ℍ" => EuclideanSpace ℂ T
local notation "ℙ" => EuclideanSpace ℂ Z

/-- The block of `O` between the environment labels `r` and `s`: the matrix on the system with
entries `O (e (i, r)) (e (j, s))`. -/
def block (e : T × R ≃ Z) (O : Matrix Z Z ℂ) (r s : R) : Matrix T T ℂ :=
  O.submatrix (fun i ↦ e (i, r)) (fun i ↦ e (i, s))

variable [DecidableEq T] [DecidableEq Z]

/-- The matrix element `⟪v, O w⟫` is the double sum over environment labels of the matrix elements
of the blocks between the components of `v` and `w`. -/
theorem block_inner (e : T × R ≃ Z) (O : Matrix Z Z ℂ) (v w : ℙ) :
    ⟪v, toEuclideanLin O w⟫_ℂ = ∑ r, ∑ s,
      ⟪slice e v r, toEuclideanLin (block e O r s) (slice e w s)⟫_ℂ := by
  rw [split_inner e]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← inner_sum]
  congr 1
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  change ∑ j, O (e (i, r)) j * w j = _
  exact split_sum e _

variable {V : Type} [Fintype V] [DecidableEq V] {X F : V → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] {S : Finset V}

/-- A configuration of the system and a configuration of the environment, combined site by site. -/
def pair (X F : V → Type) :
    Config X × Config F ≃ Config (fun i ↦ X i × F i) where
  toFun x i := (x.1 i, x.2 i)
  invFun x := (fun i ↦ (x i).1, fun i ↦ (x i).2)
  left_inv _ := rfl
  right_inv _ := rfl

local notation "𝕋" => Config (fun i ↦ X i × F i)

/-- If `O` acts only on the sites in `S`, each holding a system and an environment label, then
every block of `O` acts only on the system at the sites in `S`. -/
theorem block_mem {O : Matrix 𝕋 𝕋 ℂ}
    (ho : O ∈ supportedOperators (fun i ↦ X i × F i) S) (r s : Config F) :
    block (pair X F) O r s ∈ supportedOperators X S := by
  obtain ⟨hz, he⟩ := mem_supportedOperators_iff.1 ho
  rw [mem_supportedOperators_iff]
  constructor
  · rintro x y ⟨i, hi, hn⟩
    exact hz _ _ ⟨i, hi, fun h ↦ hn (congrArg Prod.fst h)⟩
  intro x y u v hx hy hxy huv
  by_cases hm : ∀ i ∉ S, r i = s i
  · exact he _ _ _ _ (fun i hi ↦ Prod.ext (hx i hi) rfl) (fun i hi ↦ Prod.ext (hy i hi) rfl)
      (fun i hi ↦ Prod.ext (hxy i hi) (hm i hi)) (fun i hi ↦ Prod.ext (huv i hi) (hm i hi))
  push Not at hm
  obtain ⟨i, hi, hn⟩ := hm
  exact (hz _ _ ⟨i, hi, fun h ↦ hn (congrArg Prod.snd h)⟩).trans
    (hz _ _ ⟨i, hi, fun h ↦ hn (congrArg Prod.snd h)⟩).symm

end ManyBody.Visibility.Dilation

end
