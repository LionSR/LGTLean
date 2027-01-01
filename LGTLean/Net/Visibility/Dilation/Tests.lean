/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Privacy
import LGTLean.Net.Visibility.Dilation.Adjoint

/-!
# Visibility for a unitary dilation

A nonadaptive circuit can discard arbitrary registers and change
wire dimensions. The same average of input tests still controls
the observable weight of the physical target.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix QuantumCircuit ManyBody.SpectralFlow
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility.Dilation

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {X F : V → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] {S K : Finset V} {A : I → Finset V}
  {W : Submodule ℂ (EuclideanSpace ℂ (Config X))} {ε : ℝ} {δ : I → ℝ}

local notation "𝓧" => Config X
local notation "ℋ" => EuclideanSpace ℂ (Config X)
local notation "𝕋" => Config (fun i ↦ X i × F i)

variable {Γ : QuantumCircuit.Geometry V} {B : V → Type}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  {m d : ℕ}

local notation "𝔹" => Config B
local notation "ℰ" => EuclideanSpace ℂ 𝕋
local notation "𝒟" => Circuit Γ KrausGate B (fun i ↦ X i × F i)

open scoped Classical in
def checked (c : 𝒟) (p : c.Index) (A : I → Finset V) (j : I) :=
  univ.filter fun i ↦ Disjoint (forward c p {i}) (A j)

omit [Fintype I] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] in
theorem away (c : 𝒟) (p : c.Index) (A : I → Finset V) (j : I) :
    Disjoint (forward c p (checked c p A j)) (A j) := by
  refine disjoint_left.2 fun x hx ha ↦ ?_
  obtain ⟨i, hi, he⟩ := forward_source c p hx
  exact disjoint_left.1 (mem_filter.1 hi).2 he ha

omit [∀ i, DecidableEq (F i)] in
theorem tests (c : 𝒟) (h : c.Forall KrausGate.ev KrausFamily.IsUnitary)
    (p : c.Index) (a : 𝔹) (ht : ∀ i, m ≤ (missed A (forward c p {i})).card)
    (ha : ∀ j, Private X W (A j) (δ j)) {v w : ℰ}
    (hp : Partners (pair X F) W v w) (nv : ‖v‖ = 1)
    (ho : ⟪toEuclideanLin (c.kraus KrausGate.ev p) (EuclideanSpace.single a (1 : ℂ)), w⟫_ℂ = 0) :
    (m : ℝ) ≤ Fintype.card I * (1 -
      ‖⟪toEuclideanLin (c.kraus KrausGate.ev p) (EuclideanSpace.single a (1 : ℂ)), v⟫_ℂ‖ ^ 2) +
      ∑ j, δ j := by
  classical
  let U := c.kraus KrausGate.ev p
  have hu : (Uᴴ)ᴴ * Uᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact coisometry c h p
  have hm (i : V) : m ≤ (univ.filter fun j ↦ i ∈ checked c p A j).card := by
    have he : univ.filter (fun j ↦ i ∈ checked c p A j) = missed A (forward c p {i}) := by
      ext
      simp [checked, missed]
    rw [he]
    exact ht _
  rw [coordinate] at ho ⊢
  refine average hm ((norm_apply hu v).trans nv)
    ((norm_apply hu w).trans (hp.norm_eq.symm.trans nv)) ho δ ?_
  intro j
  rw [pull_test, pull_test]
  exact Private.sites (ha j) hp nv (norm_move (isometry c h p) (reject_norm _ _))
    (supported c h p (reject_mem _ _)) (away c p A j)

omit [∀ i, DecidableEq (F i)] in
/-- **Marginal code weight bound.** The charge is the sum of
the advantages for joint tests. -/
theorem weight (hW : 1 < Module.finrank ℂ W) (hm : m ≤ Fintype.card I)
    (hδ : ∀ j, 0 ≤ δ j) (ha : ∀ j, Private X W (A j) (δ j))
    (c : 𝒟) (h : c.Forall KrausGate.ev KrausFamily.IsUnitary) (p : c.Index)
    (ht : ∀ i, m ≤ (missed A (forward c p {i})).card) (a : 𝔹) :
    (m : ℝ) ≤ Fintype.card I * (1 -
      mass (pair X F) W (toEuclideanLin (c.kraus KrausGate.ev p)
        (EuclideanSpace.single a (1 : ℂ)))) + ∑ j, δ j := by
  let u := toEuclideanLin (c.kraus KrausGate.ev p) (EuclideanSpace.single a (1 : ℂ))
  rcases le_or_gt (mass (pair X F) W u) 0 with hz | hz
  · refine (show (m : ℝ) ≤ (Fintype.card I : ℝ) by exact_mod_cast hm).trans ?_
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_right (by positivity)
      (by simpa only [sub_zero] using sub_le_sub_left hz 1)) (sum_nonneg fun i _ ↦ hδ i)
  obtain ⟨v, w, hp, nv, _, he, ho⟩ := witnesses hW hz
  have hh := tests c h p a ht ha hp nv ho
  rwa [show ‖⟪u, v⟫_ℂ‖ ^ 2 = _ from he] at hh

end ManyBody.Visibility.Dilation

end
