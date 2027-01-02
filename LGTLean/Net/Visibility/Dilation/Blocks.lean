/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Purification

/-!
# Off-diagonal environment blocks of an observable

Support is preserved even between different environment configurations.
Compression of these physical blocks is what controls a joint test.

These finite-register lemmas belong with site placement and channels in QICLean.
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

/-- Physical matrix between two environment configurations. -/
def block (e : T × R ≃ Z) (O : Matrix Z Z ℂ) (r s : R) : Matrix T T ℂ :=
  O.submatrix (fun i ↦ e (i, r)) (fun i ↦ e (i, s))

variable [DecidableEq T] [DecidableEq Z]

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

/-- Assemble system and local environments. -/
def pair (X F : V → Type) :
    Config X × Config F ≃ Config (fun i ↦ X i × F i) where
  toFun x i := (x.1 i, x.2 i)
  invFun x := (fun i ↦ (x i).1, fun i ↦ (x i).2)
  left_inv _ := rfl
  right_inv _ := rfl

local notation "𝕋" => Config (fun i ↦ X i × F i)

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
