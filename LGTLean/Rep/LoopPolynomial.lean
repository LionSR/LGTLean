/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Rep.OddDeterminant

/-!
# Vector charge carried by a loop

A loop at a vertex transforms by conjugation. We ask for a vector of polynomial functions
of its matrix which transforms as one fundamental index at the vertex. For the physical
question see arXiv:1701.06941, §4.2 (odd orthogonal groups). We count the degree in copies
of the matrix of the loop. This is not a degree in the individual links of the lattice.

For matrices preserving the symmetric bilinear form and the volume tensor, contracting
the latter gives such a vector provided that the contraction is nonzero somewhere.

These definitions use the determinant tensor interface of `Rep.SpecialUnitaryInvariants`.
When this is transferred to QICLean they can move with it.
-/

open Matrix

noncomputable section

namespace LGT

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  (D : G →* Matrix n n ℂ)

/-- Span of products of at most `r` entries of a single holonomy. -/
def loopPolynomials (r : ℕ) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ {f | ∃ k ≤ r, ∃ a b : Fin k → n, f = fun h ↦ ∏ j, D h (a j) (b j)}

/-- A nonzero vector polynomial of degree at most `r` on the loop which transforms as
the defining charge. A collection of values is nonzero if one component at one holonomy
is nonzero. -/
def HasLoopVector (r : ℕ) : Prop :=
  ∃ f : n → G → ℂ, (∀ i, f i ∈ loopPolynomials D r) ∧ (∃ h i, f i h ≠ 0) ∧
    ∀ g h : G, (fun i ↦ f i (g * h * g⁻¹)) = D g *ᵥ (fun i ↦ f i h)

variable {D} {r : ℕ}

/-- An element acting by a nontrivial scalar rules out every degree when it acts centrally. -/
theorem HasLoopVector.scalar_eq_one (hf : HasLoopVector D r) {z : G}
    (hz : z ∈ Subgroup.center G) {c : ℂ} (hD : D z = c • 1) : c = 1 := by
  obtain ⟨f, -, ⟨h, i, hi⟩, he⟩ := hf
  have H := congrFun (he z h) i
  rw [← Subgroup.mem_center_iff.mp hz h, mul_inv_cancel_right, hD, smul_mulVec, one_mulVec] at H
  exact mul_right_cancel₀ hi (by simpa using H.symm)

open Matrix.OddDeterminant

/-- Sufficient conditions for the determinant contraction to carry a vector charge.
The algebraic identity concerns any odd orthogonal matrix representation. -/
theorem hasLoopVector_of_detTensor {m : ℕ} (e : Positions m ≃ n)
    (hU : ∀ g, D g * (D g)ᵀ = 1) (hd : ∀ g, (D g).det = 1)
    {h : G} {i : n} (hi : vector e (D h) i ≠ 0) (hm : m ≤ r) :
    HasLoopVector D r := by
  classical
  refine ⟨fun j g ↦ vector e (D g) j, fun j ↦ ?_, ⟨h, i, hi⟩, fun g k ↦ ?_⟩
  · have H : (fun g ↦ vector e (D g) j) =
        ∑ f : n → n, (detTensor f * (Pi.single j 1 : n → ℂ) (f (e (.inl ())))) •
          (fun g ↦ ∏ a : Fin m, D g (f (e (.inr (a, false)))) (f (e (.inr (a, true))))) := by
      funext g
      simp only [vector, pairing, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
    change (fun g ↦ vector e (D g) j) ∈ loopPolynomials D r
    rw [H]
    exact Submodule.sum_mem _ fun f _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨m, hm, fun a ↦ f (e (.inr (a, false))),
        fun a ↦ f (e (.inr (a, true))), rfl⟩)
  · have hi : D g⁻¹ = (D g)ᵀ := by
      calc
        D g⁻¹ = D g⁻¹ * (D g * (D g)ᵀ) := by rw [hU, mul_one]
        _ = (D g)ᵀ := by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    change vector e (D (g * k * g⁻¹)) = D g *ᵥ vector e (D k)
    rw [map_mul, map_mul, hi, vector_mul e _ _ (hU _) (hd _)]

end LGT
