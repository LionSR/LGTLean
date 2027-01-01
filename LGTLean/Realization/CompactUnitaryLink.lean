/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CasimirCutoff
import LGTLean.Realization.LoopOperator

/-!
# The link variable of a compact group in the representation basis

Let `G` be a compact group with the continuous unitary representation `D : G → U(n)`. The states of
a link are the representative functions, with an orthonormal basis `b` of eigenfunctions of the
electric energy `E²`, the representation basis. `LGT.RepFunctions.isUnitaryLink_linkU`: the link
variable `U` is a unitary matrix of operators whose entries raise the height `⌈√(E²/C)⌉` by at most
one, if `E² ≤ C` on the entries of `D`. Such a `C` exists
(`LGT.RepFunctions.exists_coeff_mem_casimirCutoff`), and there are finitely many basis functions of
bounded height (`LGT.RepFunctions.finite_casimirHeight_le`).
-/

open ManyBody MeasureTheory

noncomputable section

namespace LGT

namespace RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D} {κ : Type*} {b : Module.Basis κ ℂ (Space D)}
  {ev : κ → ℝ}

/-- **The entries of `D` have bounded electric energy.** -/
theorem exists_coeff_mem_casimirCutoff (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) :
    ∃ C : ℝ, 0 < C ∧ ∀ i j,
      coeff D i j ∈ casimirCutoff T C ∧ coeffInv D i j ∈ casimirCutoff T C := by
  classical
  let s : Finset κ := Finset.univ.biUnion fun p : n × n ↦
    (b.repr (coeff D p.1 p.2)).support ∪ (b.repr (coeffInv D p.1 p.2)).support
  have h1 : ∀ k ∈ s, ev k ≤ 1 + ∑ k ∈ s, |ev k| := fun k hk ↦ by
    have := Finset.single_le_sum (f := fun k ↦ |ev k|) (fun _ _ ↦ abs_nonneg _) hk
    have h2 := le_abs_self (ev k)
    linarith
  refine ⟨1 + ∑ k ∈ s, |ev k|, by positivity, fun i j ↦ ⟨?_, ?_⟩⟩ <;>
    rw [casimirCutoff_eq_cutoffSpan hev, mem_cutoffSpan] <;>
      refine fun k hk ↦ h1 k (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_univ _, ?_⟩)
  · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.2 hk)
  · exact Finset.mem_union_right _ (Finsupp.mem_support_iff.2 hk)

variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] [DecidableEq ι]
  (hD : Continuous D) (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)

include hD hU in
/-- **Finitely many basis functions have bounded height.** -/
theorem finite_casimirHeight_le (hT : IsColourBasis T) {C : ℝ} (hC : 0 < C)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (N : ℕ) :
    {k | casimirHeight C (ev k) ≤ N}.Finite := by
  obtain ⟨W, hW, h⟩ := exists_finiteDimensional_casimir_le hD hU hT (C * N ^ 2)
  have h1 : LinearIndependent ℂ fun k : {k | casimirHeight C (ev k) ≤ N} ↦
      (⟨b k, h _ _ ((casimirHeight_le_iff hC).1 k.property) (hev k)⟩ : W) := by
    refine LinearIndependent.of_comp W.subtype ?_
    exact b.linearIndependent.comp _ Subtype.val_injective
  exact @Set.toFinite _ _ h1.finite

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]

/-- **The link variable of a compact group is unitary and raises the height by at most one.** -/
theorem isUnitaryLink_linkU (hT : IsColourBasis T)
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') {C : ℝ} (hC : 0 < C)
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (hCD : ∀ i j, coeff D i j ∈ casimirCutoff T C ∧ coeffInv D i j ∈ casimirCutoff T C) :
    IsUnitaryLink b (fun k ↦ casimirHeight C (ev k)) (linkU D) (linkUrev D) where
  isAdjoint i j f f' := by
    rw [← hb, ← hb]
    exact haarInner_linkU μ hD hU i j f f'
  mul_inv := linkU_mul_linkUrev D
  inv_mul := linkUrev_mul_linkU D
  raisesBy i j := raisesBy_mul hD hU hT hC hev (hCD i j).1
  raisesBy_inv i j := raisesBy_mul hD hU hT hC hev (hCD i j).2

omit [DecidableEq ι] in
/-- The electric energy is nonnegative. -/
theorem casimir_eigenvalue_nonneg [μ.IsMulLeftInvariant]
    (hTh : ∀ a, (T a).val.IsHermitian)
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
    (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (k : κ) : 0 ≤ ev k := by
  classical
  have h1 := haarInner_casimir_nonneg μ hD hU hTh (b k)
  rw [hb, hev, map_smul, basisInner_basis] at h1
  simpa using h1

end RepFunctions

end LGT

end
