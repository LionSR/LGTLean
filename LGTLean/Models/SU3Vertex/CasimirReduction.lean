/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.CasimirRational
import LGTLean.Net.Krylov.Pencil

/-!
# Reduction of the seventh Casimir to a rational four by four polynomial matrix

For the operator in arXiv:2407.19181v2, Eq. (67), we give an exact test for
all eigenvalues in every sector. The `n`-dimensional eigenproblem requires
only four terminal columns in a block Krylov basis. Once these columns are
known the same matrix applies at every spectral parameter.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.Krylov

/-- Chain of powers to which ket number `i` belongs. -/
def casimirChain {n : ℕ} (i : Fin n) : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩

/-- Number of iterates needed from a given seed in dimension `n`. -/
def casimirSteps (n : ℕ) (r : Fin 4) : ℕ := (n + 3 - r.val) / 4

/-- Starting kets for the Krylov construction, padded with zeros if necessary. -/
def casimirSeed (s : Bool) (t a b c d e f : ℕ) (r : Fin 4) : Fock :=
  if r.val ≤ chainLength d e f then chainKet s t a b c d e f r else 0

theorem symmetric_seventhCasimir {w : Bool × Fin 3 → ℕ} {p q : Fock}
    (hp : p ∈ sector w) (hq : q ∈ sector w) :
    ⟪seventhCasimir p, q⟫_ℂ = ⟪p, seventhCasimir q⟫_ℂ := by
  rw [← inner_conj_symm p, inner_seventhCasimir q (sector_le_harmonic _ hp), inner_conj_symm,
    inner_seventhCasimir p (sector_le_harmonic _ hq)]

/-- The seventh Casimir as shifts with four rational terminal columns. -/
theorem exists_casimirShiftBasis (s : Bool) (t : ℕ) {a b c : ℕ} (d e f : ℕ)
    (h0 : a * b * c = 0) : ∃ A : Fin 4 → Fin (chainLength d e f + 1) → ℚ,
      IsShiftBasis (sector (label (quanta a b c d e f) s t)) seventhCasimir
        (fun i : Fin (chainLength d e f + 1) ↦ casimirKrylov s t a b c d e f i)
        (casimirSeed s t a b c d e f) casimirChain (fun i ↦ i.val / 4)
        (casimirSteps (chainLength d e f + 1)) (fun r i ↦ (A r i : ℂ)) := by
  let n := chainLength d e f + 1
  let x := casimirSeed s t a b c d e f
  have hx : ∀ r, x r ∈ sector (label (quanta a b c d e f) s t) := by
    intro r
    unfold x casimirSeed
    split
    · exact chainKet_mem_sector _ _ _ _ _ _ _ _ (by assumption)
    · exact zero_mem _
  have hr : ∀ r, x r ∈ ratPoly := by
    intro r
    unfold x casimirSeed
    split
    · exact ket_mem_ratPoly _ _ _
    · exact zero_mem _
  have hi := linearIndependent_casimirKrylov s t a b c d e f
  have hs := span_casimirKrylov s t d e f h0
  have hc (r : Fin 4) : (seventhCasimir ^ casimirSteps n r) (x r) ∈
      Submodule.span ℂ (Set.range fun i : Fin n ↦ casimirKrylov s t a b c d e f i) := by
    rw [hs]
    exact Module.End.pow_apply_mem_of_forall_mem _
      (fun _ hz ↦ seventhCasimir_mem_sector hz) _ (hx r)
  choose A hA using fun r ↦ exists_rat_coordinates hi
    (fun _ ↦ casimirKrylov_mem_ratPoly _ _ _ _ _ _ _ _ _)
    (pow_apply_mem_ratPoly (fun _ ↦ seventhCasimir_mem_ratPoly) _ (hr r)) (hc r)
  refine ⟨A, hi, hs, fun _ hz ↦ seventhCasimir_mem_sector hz,
    fun _ hp _ hq ↦ symmetric_seventhCasimir hp hq, hx, ?_, ?_, ?_, hA⟩
  · intro i
    have he := i.isLt
    simp only [casimirSeed, casimirChain, casimirKrylov]
    apply congrArg (⇑(seventhCasimir ^ (i.val / 4)))
    exact ite_eq_left (by omega)
  · intro i
    unfold casimirSteps casimirChain
    have he := i.isLt
    dsimp only
    omega
  · intro r l hl
    unfold casimirSteps at hl
    refine ⟨⟨4 * l + r.val, by omega⟩, Fin.ext ?_, ?_⟩
    · simp only [casimirChain]
      omega
    · dsimp only
      omega

end LGT.SU3Vertex

end
