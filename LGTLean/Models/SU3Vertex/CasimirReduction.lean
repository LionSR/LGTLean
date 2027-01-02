/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.SU3Vertex.CasimirRational
import LGTLean.Net.Krylov.Pencil

/-!
# The seventh Casimir operator as a block shift

The naive ket `ket k s t` is the harmonic polynomial that agrees modulo `traceIdeal` with
`∏_{I ≠ J} N_IJ ^ k_IJ * T_s ^ t`. It has `k_IJ` directed links `I → J` and `t` unpaired
determinants of species `s`. The sector `sector w` is the span of the kets with `w (false, I)`
bosons `a` and `w (true, I)` bosons `b` on each leg `I`. Let `C_T = (T_A T_B)† T_A T_B` be the
seventh Casimir operator of arXiv:2407.19181v2, Eq. (67), and `ψ_0, …, ψ_{n-1}` the chain of the
kets of a sector of dimension `n` (`chainKet`).

The vectors `C_T ^ (i / 4) ψ_{i % 4}`, `0 ≤ i < n` (`casimirKrylov`), form a basis of the sector.
They are divided into the four sequences of iterates of the starting vectors `ψ_0, …, ψ_3`. The
sequence `r` has `(n + 3 - r) / 4` members, and `C_T` maps each member to the next one, except the
last. So `C_T` is determined by the coordinates `A r i` of the images of the four last members,
which are rational numbers.

This file puts these facts into the form `IsShiftBasis` of a general theory of such bases, which
includes the symmetry of `C_T`. If `n < 4`, the missing starting vectors are zero and their
sequences are empty.

## Main definitions

* `LGT.SU3Vertex.casimirChain`, `LGT.SU3Vertex.casimirSteps`, `LGT.SU3Vertex.casimirSeed`: the
  sequence of a basis vector, the lengths of the sequences, and the starting vectors.

## Main results

* `LGT.SU3Vertex.exists_casimirShiftBasis`: the basis, with rational coordinates of the last images.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex

open ManyBody.Krylov

/-- The index `i % 4` of the sequence of iterates to which the basis vector `i` belongs. -/
def casimirChain {n : ℕ} (i : Fin n) : Fin 4 := ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩

/-- The number `(n + 3 - r) / 4` of basis vectors in the sequence with starting vector `r`, in
dimension `n`. -/
def casimirSteps (n : ℕ) (r : Fin 4) : ℕ := (n + 3 - r.val) / 4

/-- The starting vector `r < 4`: the `r`-th ket of the chain, or zero if the chain is too short. -/
def casimirSeed (s : Bool) (t a b c d e f : ℕ) (r : Fin 4) : Fock :=
  if r.val ≤ chainLength d e f then chainKet s t a b c d e f r else 0

/-- The seventh Casimir operator is symmetric on every sector. -/
theorem symmetric_seventhCasimir {w : Bool × Fin 3 → ℕ} {p q : Fock}
    (hp : p ∈ sector w) (hq : q ∈ sector w) :
    ⟪seventhCasimir p, q⟫_ℂ = ⟪p, seventhCasimir q⟫_ℂ := by
  rw [← inner_conj_symm p, inner_seventhCasimir q (sector_le_harmonic _ hp), inner_conj_symm,
    inner_seventhCasimir p (sector_le_harmonic _ hq)]

/-- **The basis of iterates.** In the basis `C_T ^ (i / 4) ψ_{i % 4}` of a sector the seventh
Casimir operator is a shift in each of the four sequences, and the coordinates `A r i` of the image
of the last member of the sequence `r` are rational. The condition `a * b * c = 0` says that the
chain starts at its first ket. -/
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
