/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.InfiniteSolutions
import LGTLean.Net.LocalSchriefferWolff.RegionSplitting
import LGTLean.Net.LocalSchriefferWolff.Solutions
import LGTLean.Net.SchriefferWolff.SplittingComparison

/-!
# The local and the global Schrieffer–Wolff transformation in one region

In a finite region `Λ` there are two transformations of `λ N_Λ + H_Λ`.

* The iterated transformation `Y_n = e^{S_{n-1}} ⋯ e^{S_0}` of
  `LGTLean.Net.LocalSchriefferWolff.Iteration`, whose generators and effective Hamiltonians are
  potentials that do not depend on `Λ`:
  `Y_n (λ N_Λ + H_Λ) Y_n⁻¹ = λ N_Λ + (D_n)_Λ + (V_n)_Λ`. It exists if `λ` is large compared to the
  strength of `H` per site.
* The transformation `e^S` with one generator, `𝒟_Λ S = 0`, of the splitting
  `ManyBody.LocalBlockSplitting.toBlockSplitting` of the algebra `𝔄(Λ)`:
  `e^S (λ N_Λ + H_Λ) e^{-S} = λ N_Λ + λ K`. It is unique, its series and its orders are those of
  `LGTLean.Net.SchriefferWolff.Splitting` and `SplittingOrders`, and it exists if
  `5 (2 + M) c ‖H_Λ‖ ≤ λ`, a condition on the norm of the whole region.

This file compares them where both exist. The solution is assumed to be reduced, `𝒟_Z 𝒮_Z = 0` and
`𝒮_Z [N, X] = X - 𝒟_Z X` (`ManyBody.LocalBlockSplitting.IsReduced`), which holds for all solutions
of the library, and, except for the equivalence, the range of `𝒟` commutes with `N`
(`ManyBody.CommutatorSolution`).

**What coincides.**

* The maps: `𝒟_Λ` and `𝒮_Λ` restrict to `𝒟_Z` and `𝒮_Z` on `𝔄(Z)`, `Z ⊆ Λ`
  (`ManyBody.CommutatorSolution.diag_eq_of_subset`, `prim_eq_of_subset`). A reduced solution of the
  local problem is therefore the splitting of one algebra, seen region by region. The class of the
  regions on which a spectral gap is required (`ManyBody.LocalBlockSplitting.gapOn`) gives a
  reduced splitting whose maps need not agree.
* The generators in first order: `(S_0)_Λ = λ⁻¹ 𝒮_Λ(H_Λ)` is the first term of the series of `S`
  (`totalOn_genPot_zero`), and `‖S - (S_0)_Λ‖ ≤ 10 (2 + M) (c ‖H_Λ‖ / λ)²`
  (`norm_regionGenerator_sub_le`).
* The effective Hamiltonians up to a block-diagonal element: with `U = Y_n e^{-S}` and
  `R = 𝒟_Λ(U)`, `R (λ N_Λ + λ K) - (λ N_Λ + (D_n)_Λ) R = 𝒟_Λ((V_n)_Λ U)`
  (`regionEquiv_intertwine`). The only condition is the one for the existence of `S`.
* The effective Hamiltonians in the first three orders:
  `‖λ K - (D_n)_Λ‖ ≤ ‖R - 1‖ (‖λ K‖ + ‖(D_n)_Λ‖) + M ‖(V_n)_Λ‖ ‖U‖`
  (`norm_regionEffective_sub_diagPot_le`), and `‖R - 1‖` is of the third order in `H_Λ`
  (`norm_diag_regionEquiv_sub_one_le`). The formulas of the first two orders hold for the
  potentials `D_n` themselves, with a remainder that does not depend on the volume
  (`LGTLean.Net.LocalSchriefferWolff.SecondOrder`).

**What does not coincide.**

* The generators beyond the first order: `Y_n` is a product of exponentials of off-diagonal
  elements, which need not be the exponential of an off-diagonal element: an expansion, which is
  not formalized, gives `(1 / 2) 𝒟_Λ [S_1, S_0]` for `R - 1` to third order. The uniqueness of `S`
  characterizes `e^S`, and says of `Y_n` only that `Y_n = U e^S`.
* The effective Hamiltonians beyond the third order, for the same reason: `(D_n)_Λ` is conjugate to
  `λ K` by `R` up to the remainder, but the formula of the fourth order of
  `LGTLean.Net.SchriefferWolff.SplittingOrders` is the one of `λ K`.
* The domains: the local transformation needs no condition on the volume, and the series of `S`
  does. Compare arXiv:1105.0675, lines 1386–1390: `‖ε V‖` is proportional to the number of spins
  `N`, so that `‖ε V‖ ≫ Δ` "and thus the SW transformation is not well-defined".

**Comparison with the source.** arXiv:1105.0675 considers two blocks, the low-energy space of a sum
`H_0` of single-spin operators and its complement, and formal power series.

* "One undesirable feature of the SW transformation is that its generator `S = log(U)` is a highly
  non-local operator which cannot be written as a sum of local interactions even in the lowest
  order in `ε`" (lines 183–185; the argument is in lines 1804–1811). This is a property of the two
  blocks, whose projections do not belong to the smaller regions. For the splitting by all
  eigenspaces of `N`, the first order of `S` is the local sum `(S_0)_Λ`.
* "The local SW transformation does not exist outside the realm of perturbative expansions lacking
  an 'exact definition'" (lines 197–198). Here `Y_n` is defined for every `n`, with an exact
  remainder `V_n`.
* The two effective Hamiltonians of order `m` "can be mapped to each other by a unitary rotation of
  the low-energy subspace `P_0` up to an error `O(N ε^{m+1})`" (lines 199–202; `thm:iso`, line
  2205, with the unitary `e^K = e^S e^{-T}`, line 2222, whose coefficients are block-diagonal by
  `lemma:bd`, line 2253). `ManyBody.LocalBlockSplitting.regionEquiv_intertwine` is the statement of
  this kind without expansions, for any number of blocks: `U = Y_n e^{-S}` corresponds to `e^{-K}`,
  and its block-diagonal part intertwines the two Hamiltonians with an explicit error. The
  generators here are the iterated ones of arXiv:1509.05386 and not the polynomial `T` of
  arXiv:1105.0675 (line 1823), and the two Hamiltonians are not truncated, so that this is not a
  formalization of `thm:iso`.

The file states no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.LocalBlockSplitting.IsReduced`.
* `ManyBody.LocalBlockSplitting.regionPot` — the operator of a local potential as an element of
  `𝔄(Λ)`.
* `ManyBody.LocalBlockSplitting.regionGenerator`, `ManyBody.LocalBlockSplitting.regionEffective` —
  `S` and `λ K`.
* `ManyBody.LocalBlockSplitting.regionEquiv` — `U = Y_n e^{-S}`.

## Main results

* `ManyBody.LocalBlockSplitting.isReduced_toBlockSplitting`,
  `ManyBody.LocalBlockSplitting.isReduced_gapOn`, `ManyBody.CommutatorSolution.isReduced_periodic`,
  `ManyBody.CommutatorSolution.isReduced_ofGap`,
  `ManyBody.CommutatorSolution.isReduced_periodicNet`,
  `ManyBody.CommutatorSolution.isReduced_gapNet`.
* the statements above, in the namespace `ManyBody.CommutatorSolution`, and
  `ManyBody.LocalBlockSplitting.regionEquiv_intertwine`, which does not use that `𝒟` commutes with
  `N`.
-/

open Finset LGT
open NormedSpace (exp)

namespace ManyBody

open Potential

variable {V : Type*} {A : Type*}

/-! ### Reduced local splittings -/

namespace LocalBlockSplitting

section Reduced

variable [NormedRing A] [NormedAlgebra ℂ A] {𝔄 : LocalNet ℂ V A} {N : Finset V → A} {c M : ℝ}

/-- **A local splitting is reduced** if `𝒟_Z 𝒮_Z = 0` and `𝒮_Z [N_Z, X] = X - 𝒟_Z(X)` on the algebra
of every region `Z`. This is `ManyBody.BlockSplitting.IsReduced` in every region. -/
structure IsReduced (C : LocalBlockSplitting 𝔄 N c M) : Prop where
  /-- `𝒟 𝒮 = 0`. -/
  diag_prim : ∀ ⦃Z X⦄, X ∈ 𝔄.region Z → C.diag Z (C.prim Z X) = 0
  /-- `𝒮 [N, X] = X - 𝒟(X)`. -/
  prim_lie : ∀ ⦃Z X⦄, X ∈ 𝔄.region Z → ⁅N Z, X⁆ ∈ 𝔄.region Z → C.prim Z ⁅N Z, X⁆ = X - C.diag Z X

/-- `𝒮 𝒟 = 0`. -/
theorem IsReduced.prim_diag {C : LocalBlockSplitting 𝔄 N c M} (hC : C.IsReduced) {Z : Finset V}
    {X : A} (hX : X ∈ 𝔄.region Z) : C.prim Z (C.diag Z X) = 0 := by
  have h1 := C.prim_mem (C.diag_mem hX)
  have h2 : ⁅N Z, C.prim Z (C.diag Z X)⁆ = 0 := by
    have h := C.lie_prim (Finset.Subset.refl Z) (C.diag_mem hX)
    rw [C.diag_diag, sub_self] at h
    rw [Ring.lie_def, ← neg_sub, ← Ring.lie_def, h, neg_zero]
  have h3 := hC.prim_lie h1 (by rw [h2]; exact zero_mem _)
  rw [h2, map_zero, hC.diag_prim (C.diag_mem hX), sub_zero] at h3
  exact h3.symm

/-- The splitting of the algebra of one region is reduced. -/
theorem isReduced_toBlockSplitting {C : LocalBlockSplitting 𝔄 N c M} (hC : C.IsReduced)
    {Λ : Finset V} (hN : N Λ ∈ 𝔄.region Λ) : (C.toBlockSplitting hN).IsReduced where
  diag_prim X := Subtype.ext (hC.diag_prim X.property)
  prim_apply {X Y} h := Subtype.ext <| by
    rw [mem_graph_innerDerivation] at h
    subst h
    exact hC.prim_lie X.property (⁅(⟨N Λ, hN⟩ : 𝔄.region Λ), X⁆).property

end Reduced

/-- The solution on the regions with a spectral gap is reduced; it is the identity on the other
regions, so that the maps of different regions need not agree. -/
theorem isReduced_gapOn [CStarAlgebra A] {𝔄 : LocalNet ℂ V A} {N : Finset V → A}
    (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) (hN : IsCompatible 𝔄 N)
    (hNs : ∀ Λ, IsSelfAdjoint (N Λ)) {Δ : ℝ} (hΔ : 0 < Δ) (P : Finset V → Prop) [DecidablePred P]
    (hgap : ∀ Z, P Z → GapAverage.HasGap (N Z) Δ) : (gapOn hcl hN hNs hΔ P hgap).IsReduced := by
  refine ⟨fun Z X _ ↦ ?_, fun Z X _ _ ↦ ?_⟩
  · by_cases hZ : P Z
    · have h := (BlockSplitting.isReduced_ofHasGap (hNs Z) hΔ (hgap Z hZ)).diag_prim X
      simp only [gapOn, ofRegions, hZ, ite_true]
      exact h
    · simp [gapOn, ofRegions, hZ]
  · by_cases hZ : P Z
    · have h := (BlockSplitting.isReduced_ofHasGap (hNs Z) hΔ (hgap Z hZ)).prim_apply
        (mem_graph_innerDerivation.mpr (rfl : ⁅N Z, X⁆ = _))
      simp only [gapOn, ofRegions, hZ, ite_true]
      exact h
    · simp [gapOn, ofRegions, hZ]

end LocalBlockSplitting

namespace CommutatorSolution

section Instances

variable [CStarAlgebra A] {𝔄 : LocalNet ℂ V A}

theorem isReduced_periodic {N : A} (hN : IsSelfAdjoint N)
    (hper : exp ((2 * Real.pi) • (Complex.I • N)) = 1) (hloc : IsLocallyGenerated 𝔄 N)
    (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) : (periodic hN hper hloc hcl).IsReduced :=
  ⟨fun _ X _ ↦ (BlockSplitting.isReduced_ofPeriodic hN hper).diag_prim X, fun _ _ _ _ ↦
    (BlockSplitting.isReduced_ofPeriodic hN hper).prim_apply (mem_graph_innerDerivation.mpr rfl)⟩

theorem isReduced_ofGap {N : A} {Δ : ℝ} (hN : IsSelfAdjoint N) (hΔ : 0 < Δ)
    (hgap : GapAverage.HasGap N Δ) (hloc : IsLocallyGenerated 𝔄 N)
    (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) : (ofGap hN hΔ hgap hloc hcl).IsReduced :=
  ⟨fun _ X _ ↦ (BlockSplitting.isReduced_ofHasGap hN hΔ hgap).diag_prim X, fun _ _ _ _ ↦
    (BlockSplitting.isReduced_ofHasGap hN hΔ hgap).prim_apply (mem_graph_innerDerivation.mpr rfl)⟩

variable {N : Finset V → A} (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) (hN : IsCompatible 𝔄 N)
  (hNs : ∀ Λ, IsSelfAdjoint (N Λ))

theorem isReduced_periodicNet (hper : ∀ Λ, exp ((2 * Real.pi) • (Complex.I • N Λ)) = 1) :
    (periodicNet hcl hN hNs hper).IsReduced :=
  ⟨fun Z X _ ↦ (BlockSplitting.isReduced_ofPeriodic (hNs Z) (hper Z)).diag_prim X, fun Z _ _ _ ↦
    (BlockSplitting.isReduced_ofPeriodic (hNs Z) (hper Z)).prim_apply
      (mem_graph_innerDerivation.mpr rfl)⟩

theorem isReduced_gapNet {Δ : ℝ} (hΔ : 0 < Δ) (hgap : ∀ Λ, GapAverage.HasGap (N Λ) Δ) :
    (gapNet hcl hN hNs hΔ hgap).IsReduced :=
  LocalBlockSplitting.isReduced_gapOn hcl hN hNs hΔ _ fun Z _ ↦ hgap Z

end Instances

/-! ### The maps of different regions agree -/

section Agree

variable [NormedRing A] [NormedAlgebra ℂ A] {𝔄 : LocalNet ℂ V A} {N : Finset V → A} {c M : ℝ}
  {C : CommutatorSolution 𝔄 N c M} (hC : C.IsReduced) {Z Λ : Finset V} (hZ : Z ⊆ Λ) {X : A}
  (hX : X ∈ 𝔄.region Z)
include hC hZ hX

private theorem agree :
    C.diag Λ X = C.diag Z X ∧ C.prim Λ X = C.prim Z X - C.diag Λ (C.prim Z X) := by
  have h1 := C.diag_mem hX
  have h2 : ⁅N Λ, C.diag Z X⁆ = 0 := by
    rw [Ring.lie_def, (C.commute_diag hZ hX).eq, sub_self]
  have h3 : C.diag Λ (C.diag Z X) = C.diag Z X := by
    have h := hC.prim_lie (𝔄.mem_region_of_subset hZ h1) (by rw [h2]; exact zero_mem _)
    rw [h2, map_zero] at h
    exact (sub_eq_zero.mp h.symm).symm
  have h4 : C.prim Λ (C.diag Z X) = 0 := by
    rw [← h3]
    exact hC.prim_diag (𝔄.mem_region_of_subset hZ h1)
  have h5 := 𝔄.mem_region_of_subset hZ (C.prim_mem hX)
  have h6 : ⁅N Λ, C.prim Z X⁆ = X - C.diag Z X := by
    rw [Ring.lie_def, ← neg_sub, ← Ring.lie_def, C.lie_prim hZ hX, neg_sub]
  have h7 := hC.prim_lie h5 (by
    rw [h6]
    exact 𝔄.mem_region_of_subset hZ (sub_mem hX h1))
  rw [h6, map_sub, h4, sub_zero] at h7
  have h8 : C.diag Λ X = C.diag Z X := by
    have h := C.lie_prim (Finset.Subset.refl Λ) (𝔄.mem_region_of_subset hZ hX)
    have h9 := C.commute_diag (Finset.Subset.refl Λ) h5
    rw [h7, Ring.lie_def, sub_mul, mul_sub, h9.eq, sub_sub_sub_cancel_right, ← Ring.lie_def,
      C.lie_prim hZ hX, sub_left_inj] at h
    exact h.symm
  exact ⟨h8, h7⟩

/-- **The maps `𝒟` of two regions agree** on the algebra of the smaller one. -/
theorem diag_eq_of_subset : C.diag Λ X = C.diag Z X := (agree hC hZ hX).1

/-- **The maps `𝒮` of two regions agree** on the algebra of the smaller one. -/
theorem prim_eq_of_subset : C.prim Λ X = C.prim Z X := by
  rw [(agree hC hZ hX).2, diag_eq_of_subset hC hZ (C.prim_mem hX), hC.diag_prim hX, sub_zero]

end Agree

end CommutatorSolution

/-! ### The two transformations in the algebra of a region -/

namespace LocalBlockSplitting

open LocalSplitting

variable [DecidableEq V] [NormedRing A] [NormedAlgebra ℂ A] {𝔄 : LocalNet ℂ V A}
  {N : Finset V → A} {c M lam : ℝ} {H : Finset V → A} {Λ : Finset V}

/-- The operator `Φ_Λ` of a local potential as an element of the algebra of `Λ`. -/
def regionPot {Φ : Finset V → A} (hΦ : IsLocal 𝔄 Φ) (Λ : Finset V) : 𝔄.region Λ :=
  ⟨totalOn Λ Φ, sum_mem fun Z hZ ↦ 𝔄.mem_region_of_subset (mem_powerset.mp hZ) (hΦ Z)⟩

omit [DecidableEq V] in
@[simp] theorem coe_regionPot {Φ : Finset V → A} (hΦ : IsLocal 𝔄 Φ) :
    (regionPot hΦ Λ : A) = totalOn Λ Φ := rfl

variable (C : LocalBlockSplitting 𝔄 N c M) (hN : N Λ ∈ 𝔄.region Λ)

section Defs

variable (hH : IsLocal 𝔄 H) (lam)

omit [DecidableEq V] in
/-- **The generator `S` of the transformation of the region `Λ`** as one system: the generator of
`ManyBody.BlockSplitting.generator` for `N_Λ + λ⁻¹ H_Λ` and the splitting `𝒟_Λ`, `𝒮_Λ`. -/
noncomputable def regionGenerator : 𝔄.region Λ :=
  (C.toBlockSplitting hN).generator (Pi.single 1 ((lam⁻¹ : ℂ) • regionPot hH Λ)) 1

omit [DecidableEq V] in
/-- **The effective perturbation** `λ K` with `e^S (λ N_Λ + H_Λ) e^{-S} = λ N_Λ + λ K`. -/
noncomputable def regionEffective : 𝔄.region Λ :=
  (lam : ℂ) • (C.toBlockSplitting hN).effective (Pi.single 1 ((lam⁻¹ : ℂ) • regionPot hH Λ)) 1

end Defs

variable [CompleteSpace A] (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) (hH : IsLocal 𝔄 H)

/-- The generators `(S_{n-1})_Λ, …, (S_0)_Λ` of the iteration in the region `Λ`. -/
noncomputable def regionGens (lam : ℝ) (Λ : Finset V) (n : ℕ) : List (𝔄.region Λ) :=
  (List.range n).reverse.map fun j ↦ regionPot (C.isLocal_genPot (lam := lam) hcl hH j) Λ

/-- **The element `U = Y_n e^{-S}`** that takes `λ N_Λ + λ K` to
`λ N_Λ + (D_n)_Λ + (V_n)_Λ`. -/
noncomputable def regionEquiv (lam : ℝ) (n : ℕ) : 𝔄.region Λ :=
  expProd (C.regionGens hcl hH lam Λ n ++ [-C.regionGenerator lam hN hH])

theorem regionGens_succ (n : ℕ) : C.regionGens hcl hH lam Λ (n + 1) =
    regionPot (C.isLocal_genPot (lam := lam) hcl hH n) Λ :: C.regionGens hcl hH lam Λ n := by
  simp [regionGens, List.range_succ]

theorem normSum_regionGens (n : ℕ) : normSum (C.regionGens hcl hH lam Λ n) =
    ∑ j ∈ range n, ‖totalOn Λ (C.genPot lam H j)‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [regionGens_succ, normSum_cons, ih, sum_range_succ, add_comm]
    rfl

include hcl in
omit [DecidableEq V] in
private theorem coe_exp_region (X : 𝔄.region Λ) :
    ((exp X : 𝔄.region Λ) : A) = exp (X : A) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  let _ : NormedAlgebra ℚ (𝔄.region Λ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have := (hcl Λ).completeSpace_coe
  exact NormedSpace.map_exp (𝔄.region Λ).val continuous_subtypeVal X

/-- The product of the exponentials of the generators is `Y_n`. -/
theorem coe_expProd_regionGens (n : ℕ) :
    ((expProd (C.regionGens hcl hH lam Λ n) : 𝔄.region Λ) : A) = C.rotationOn lam H Λ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [regionGens_succ, expProd_cons, rotationOn, ← ih, MulMemClass.coe_mul,
      coe_exp_region hcl]
    rfl

/-- `Y_n (N_Λ + λ⁻¹ H_Λ) = (N_Λ + λ⁻¹ (D_n)_Λ + λ⁻¹ (V_n)_Λ) Y_n` in the algebra of `Λ`. -/
private theorem expProd_regionGens_mul (hl : lam ≠ 0) (n : ℕ) :
    expProd (C.regionGens hcl hH lam Λ n) * ((⟨N Λ, hN⟩ : 𝔄.region Λ) +
        (lam⁻¹ : ℂ) • regionPot hH Λ) =
      ((⟨N Λ, hN⟩ : 𝔄.region Λ) +
          (lam⁻¹ : ℂ) • regionPot (C.isLocal_diagPot (lam := lam) hcl hH n) Λ +
          (lam⁻¹ : ℂ) • regionPot (C.isLocal_offDiagPot (lam := lam) hcl hH n) Λ) *
        expProd (C.regionGens hcl hH lam Λ n) := by
  refine Subtype.ext ?_
  have h := congrArg (· * C.rotationOn lam H Λ n) (C.rotationOn_conj hcl hH hl Λ n)
  simp only [mul_assoc, C.rotationInvOn_mul_rotationOn, mul_one] at h
  have hl' : (lam : ℂ) ≠ 0 := by exact_mod_cast hl
  have h1 := congrArg ((lam⁻¹ : ℂ) • ·) h
  simp only [← Complex.coe_smul] at h1
  rw [← mul_smul_comm, ← smul_mul_assoc, smul_add, smul_add, smul_add, smul_smul,
    inv_mul_cancel₀ hl', one_smul] at h1
  have h2 := C.coe_expProd_regionGens hcl hH (lam := lam) (Λ := Λ) n
  simp only [MulMemClass.coe_mul, AddMemClass.coe_add, SetLike.val_smul, coe_regionPot, h2]
  exact h1

omit [DecidableEq V] [CompleteSpace A] in
private theorem hasBounds_small (hl : lam ≠ 0)
    (hs : 5 * (2 + M) * c * ‖totalOn Λ H‖ ≤ |lam|) :
    5 * (1 + (1 + M)) * c * ‖(lam⁻¹ : ℂ) • regionPot hH Λ‖ * ‖(1 : ℂ)‖ ≤ 1 := by
  have h1 : 0 < |lam| := abs_pos.mpr hl
  have h2 : ‖regionPot hH Λ‖ = ‖totalOn Λ H‖ := rfl
  rw [norm_one, mul_one, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, h2,
    ← mul_assoc, mul_comm _ (|lam|⁻¹), mul_assoc, inv_mul_le_iff₀ h1, mul_one]
  refine le_trans (le_of_eq ?_) hs
  ring

include hcl in
omit [DecidableEq V] in
/-- `e^{-S} (N_Λ + K) = (N_Λ + λ⁻¹ H_Λ) e^{-S}`. -/
private theorem exp_neg_generator_mul (hl : lam ≠ 0)
    (hs : 5 * (2 + M) * c * ‖totalOn Λ H‖ ≤ |lam|) :
    exp (-C.regionGenerator lam hN hH) * ((⟨N Λ, hN⟩ : 𝔄.region Λ) +
        (lam⁻¹ : ℂ) • C.regionEffective lam hN hH) =
      ((⟨N Λ, hN⟩ : 𝔄.region Λ) + (lam⁻¹ : ℂ) • regionPot hH Λ) *
        exp (-C.regionGenerator lam hN hH) := by
  have := (hcl Λ).completeSpace_coe
  let _ : NormedAlgebra ℚ (𝔄.region Λ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hl' : (lam : ℂ) ≠ 0 := by exact_mod_cast hl
  have h := BlockSplitting.exp_generator_conj (hasBounds_small hH hl hs) (C.toBlockSplitting hN)
    (C.hasBounds_toBlockSplitting hN)
  rw [one_smul] at h
  have h1 : exp (-C.regionGenerator lam hN hH) * exp (C.regionGenerator lam hN hH) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel,
      NormedSpace.exp_zero]
  rw [regionEffective, smul_smul, inv_mul_cancel₀ hl', one_smul, ← h, ← mul_assoc, ← mul_assoc]
  change exp (-C.regionGenerator lam hN hH) * exp (C.regionGenerator lam hN hH) * _ * _ = _
  rw [h1, one_mul]
  rfl

/-- `U (N_Λ + K) = (N_Λ + λ⁻¹ (D_n)_Λ + λ⁻¹ (V_n)_Λ) U`. -/
private theorem regionEquiv_mul (hl : lam ≠ 0) (hs : 5 * (2 + M) * c * ‖totalOn Λ H‖ ≤ |lam|)
    (n : ℕ) :
    C.regionEquiv hN hcl hH lam n * ((⟨N Λ, hN⟩ : 𝔄.region Λ) +
        (lam⁻¹ : ℂ) • C.regionEffective lam hN hH) =
      ((⟨N Λ, hN⟩ : 𝔄.region Λ) +
          (lam⁻¹ : ℂ) • regionPot (C.isLocal_diagPot (lam := lam) hcl hH n) Λ +
          (lam⁻¹ : ℂ) • regionPot (C.isLocal_offDiagPot (lam := lam) hcl hH n) Λ) *
        C.regionEquiv hN hcl hH lam n := by
  rw [regionEquiv, expProd_append, expProd_cons, expProd_nil, mul_one, mul_assoc,
    C.exp_neg_generator_mul hN hcl hH hl hs, ← mul_assoc,
    C.expProd_regionGens_mul hN hcl hH hl, mul_assoc]

/-- **The local and the global block-diagonalization are equivalent by a block-diagonal element.**
Let `C` be a reduced local splitting such that in the region `Λ` the range of `𝒟_Λ` contains
those of the `𝒟_Z`, `Z ⊆ Λ`, and `𝒟_Λ` is linear over its range. With `U = Y_n e^{-S}`,
`𝒟_Λ(U) (λ N_Λ + λ K) - (λ N_Λ + (D_n)_Λ) 𝒟_Λ(U) = 𝒟_Λ((V_n)_Λ U)`, whenever
`5 (2 + M) c ‖H_Λ‖ ≤ |λ|`. It is not assumed that `𝒟` commutes with `N`: the conditions on the range
hold also for two blocks in every region, `𝒟_Z(X) = P_Z X P_Z + (1 - P_Z) X (1 - P_Z)` with
products `P_Z` of commuting one-site projections, as in arXiv:1105.0675, line 1862. -/
theorem regionEquiv_intertwine (hC : C.IsReduced)
    (hrange : ∀ ⦃Z⦄, Z ⊆ Λ → ∀ ⦃X⦄, X ∈ 𝔄.region Z → C.diag Λ (C.diag Z X) = C.diag Z X)
    (hml : ∀ X ∈ 𝔄.region Λ, ∀ Y ∈ 𝔄.region Λ,
      C.diag Λ (C.diag Λ Y * X) = C.diag Λ Y * C.diag Λ X)
    (hmr : ∀ X ∈ 𝔄.region Λ, ∀ Y ∈ 𝔄.region Λ,
      C.diag Λ (X * C.diag Λ Y) = C.diag Λ X * C.diag Λ Y)
    (hl : lam ≠ 0) (hs : 5 * (2 + M) * c * ‖totalOn Λ H‖ ≤ |lam|) (n : ℕ) :
    C.diag Λ (C.regionEquiv hN hcl hH lam n) * (lam • N Λ + C.regionEffective lam hN hH) -
        (lam • N Λ + totalOn Λ (C.diagPot lam H n)) * C.diag Λ (C.regionEquiv hN hcl hH lam n) =
      C.diag Λ (totalOn Λ (C.offDiagPot lam H n) * C.regionEquiv hN hcl hH lam n) := by
  set P := C.toBlockSplitting hN with hP
  have hl' : (lam : ℂ) ≠ 0 := by exact_mod_cast hl
  have hD : (lam⁻¹ : ℂ) • regionPot (C.isLocal_diagPot (lam := lam) hcl hH n) Λ ∈
      Set.range P.diag := by
    refine ⟨(lam⁻¹ : ℂ) • regionPot (C.isLocal_diagPot (lam := lam) hcl hH n) Λ, ?_⟩
    rw [map_smul]
    congr 1
    refine Subtype.ext ?_
    change C.diag Λ (totalOn Λ (C.diagPot lam H n)) = totalOn Λ (C.diagPot lam H n)
    rw [totalOn, map_sum]
    refine sum_congr rfl fun Z hZ ↦ ?_
    have h := hrange (mem_powerset.mp hZ) (C.isLocal_diagPot (lam := lam) hcl hH n Z)
    rwa [C.diag_diagPot] at h
  have hK : (lam⁻¹ : ℂ) • C.regionEffective lam hN hH ∈ Set.range P.diag := by
    rw [regionEffective, smul_smul, inv_mul_cancel₀ hl', one_smul]
    exact ⟨_, rfl⟩
  have h := BlockSplitting.diag_mul_sub_mul_diag (isReduced_toBlockSplitting hC hN)
    (fun X Y ↦ Subtype.ext (hml X X.property Y Y.property))
    (fun X Y ↦ Subtype.ext (hmr X X.property Y Y.property)) hK hD
    (C.regionEquiv_mul hN hcl hH hl hs n)
  have h1 := congrArg (fun X : 𝔄.region Λ ↦ (lam : ℂ) • (X : A)) h
  simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, AddMemClass.coe_add, SetLike.val_smul,
    coe_toBlockSplitting_diag, smul_mul_assoc, map_smul, smul_smul, mul_inv_cancel₀ hl',
    one_smul, smul_sub] at h1
  rw [← mul_smul_comm, ← smul_mul_assoc, smul_add, smul_add, smul_smul, smul_smul,
    mul_inv_cancel₀ hl', one_smul, one_smul, Complex.coe_smul] at h1
  exact h1

end LocalBlockSplitting

/-! ### The comparison for maps that commute with `N` -/

namespace CommutatorSolution

open LocalSplitting LocalBlockSplitting

variable [DecidableEq V] [NormedRing A] [NormedAlgebra ℂ A] {𝔄 : LocalNet ℂ V A}
  {N : Finset V → A} {c M lam : ℝ} {H : Finset V → A} {Λ : Finset V}
  {C : CommutatorSolution 𝔄 N c M} (hC : C.IsReduced) (hN : N Λ ∈ 𝔄.region Λ)

section Kernel

omit [DecidableEq V]

theorem diag_mem_graph_toBlockSplitting (X : 𝔄.region Λ) :
    ((C.toBlockSplitting hN).diag X, 0) ∈ (innerDerivation (⟨N Λ, hN⟩ : 𝔄.region Λ)).graph := by
  refine mem_graph_innerDerivation.mpr (Subtype.ext ?_)
  have h := (C.commute_diag (Finset.Subset.refl Λ) X.property).eq
  change N Λ * C.diag Λ X - C.diag Λ X * N Λ = 0
  rw [h, sub_self]

include hC

/-- `𝒟_Λ(Φ_Λ) = Σ_{Z ⊆ Λ} 𝒟_Z(Φ_Z)`. -/
theorem diag_totalOn {Φ : Finset V → A} (hΦ : IsLocal 𝔄 Φ) :
    C.diag Λ (totalOn Λ Φ) = totalOn Λ fun Z ↦ C.diag Z (Φ Z) := by
  rw [totalOn, map_sum]
  exact sum_congr rfl fun Z hZ ↦ diag_eq_of_subset hC (mem_powerset.mp hZ) (hΦ Z)

/-- `𝒮_Λ(Φ_Λ) = Σ_{Z ⊆ Λ} 𝒮_Z(Φ_Z)`. -/
theorem prim_totalOn {Φ : Finset V → A} (hΦ : IsLocal 𝔄 Φ) :
    C.prim Λ (totalOn Λ Φ) = totalOn Λ fun Z ↦ C.prim Z (Φ Z) := by
  rw [totalOn, map_sum]
  exact sum_congr rfl fun Z hZ ↦ prim_eq_of_subset hC (mem_powerset.mp hZ) (hΦ Z)

end Kernel

variable [CompleteSpace A] (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) (hH : IsLocal 𝔄 H)
include hC

section Generators

include hH

omit [CompleteSpace A] in
/-- **The first generator of the iteration is the first term of the series of `S`**:
`(S_0)_Λ = λ⁻¹ 𝒮_Λ(H_Λ)`. -/
theorem totalOn_genPot_zero : totalOn Λ (C.genPot lam H 0) = lam⁻¹ • C.prim Λ (totalOn Λ H) := by
  rw [prim_totalOn hC hH, totalOn, totalOn, smul_sum]
  refine sum_congr rfl fun Z _ ↦ ?_
  change lam⁻¹ • C.prim Z (H Z - C.diag Z (H Z)) = _
  rw [map_sub, hC.prim_diag (hH Z), sub_zero]

omit [CompleteSpace A] in
/-- `‖(S_0)_Λ‖ ≤ c ‖H_Λ‖ / |λ|`. -/
theorem norm_totalOn_genPot_zero_le :
    ‖totalOn Λ (C.genPot lam H 0)‖ ≤ c * (‖totalOn Λ H‖ / |lam|) := by
  rw [totalOn_genPot_zero hC hH, norm_smul, norm_inv, Real.norm_eq_abs, div_eq_inv_mul,
    mul_left_comm]
  gcongr
  exact C.norm_prim_le _ _

include hcl in
/-- `S` agrees with the first generator of the iteration up to the second order:
`‖S - (S_0)_Λ‖ ≤ 10 (2 + M) (c ‖H_Λ‖ / λ)²`. -/
theorem norm_regionGenerator_sub_le (hN : N Λ ∈ 𝔄.region Λ) (hl : lam ≠ 0)
    (hs : 5 * (2 + M) * c * ‖totalOn Λ H‖ ≤ |lam|) :
    ‖(C.regionGenerator lam hN hH : A) - totalOn Λ (C.genPot lam H 0)‖ ≤
      10 * (2 + M) * (c * (‖totalOn Λ H‖ / |lam|)) ^ 2 := by
  have := (hcl Λ).completeSpace_coe
  have h := BlockSplitting.norm_generator_sub_sum_le (C.toBlockSplitting hN)
    (C.hasBounds_toBlockSplitting hN) (hasBounds_small hH hl hs) 1
  have h1 : ∑ n ∈ range (1 + 1), (1 : ℂ) ^ n • (C.toBlockSplitting hN).prim
      ((C.toBlockSplitting hN).coeff (Pi.single 1 ((lam⁻¹ : ℂ) • regionPot hH Λ)) n) =
      (C.toBlockSplitting hN).prim ((lam⁻¹ : ℂ) • regionPot hH Λ) := by
    rw [sum_range_succ, sum_range_one, BlockSplitting.coeff_one,
      BlockSplitting.coeff_zero _ (Pi.single_eq_of_ne zero_ne_one _)]
    simp
  rw [h1] at h
  have h2 : ‖(lam⁻¹ : ℂ) • regionPot hH Λ‖ = ‖totalOn Λ H‖ / |lam| := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
    rfl
  have h3 : (((C.toBlockSplitting hN).prim ((lam⁻¹ : ℂ) • regionPot hH Λ) : 𝔄.region Λ) : A) =
      totalOn Λ (C.genPot lam H 0) := by
    rw [totalOn_genPot_zero hC hH, map_smul, SetLike.val_smul, coe_toBlockSplitting_prim,
      ← Complex.coe_smul, Complex.ofReal_inv]
    rfl
  rw [← h3]
  refine (le_of_eq rfl).trans (h.trans (le_of_eq ?_))
  rw [h2, norm_one]
  ring

end Generators

include hcl hH

/-- The generators of the iteration are off-diagonal in the region: `𝒟_Λ((S_n)_Λ) = 0`. -/
theorem diag_totalOn_genPot (n : ℕ) : C.diag Λ (totalOn Λ (C.genPot lam H n)) = 0 := by
  rw [diag_totalOn hC (C.isLocal_genPot hcl hH n)]
  refine sum_eq_zero fun Z _ ↦ ?_
  change C.diag Z (lam⁻¹ • C.prim Z (C.offDiagPot lam H n Z)) = 0
  rw [← Complex.coe_smul, map_smul, hC.diag_prim (C.isLocal_offDiagPot hcl hH n Z), smul_zero]

/-- **The element `R = 𝒟_Λ(U)` of the equivalence differs from `1` in third order.** With
`a = Σ_{1 ≤ j ≤ n} ‖(S_j)_Λ‖`, `b = ‖(S_0)_Λ - S‖` and `σ = a + ‖(S_0)_Λ‖ + ‖S‖`,
`‖R - 1‖ ≤ M ((a + b)² / 2 + b ‖(S_0)_Λ‖ + e^σ - 1 - σ - σ² / 2)`. Here `(S_0)_Λ` and `S` are of the
first order in `‖H_Λ‖ / λ`, and `b` is of the second (`norm_regionGenerator_sub_le`). -/
theorem norm_diag_regionEquiv_sub_one_le (n : ℕ) {a b σ : ℝ}
    (ha : ∑ j ∈ range n, ‖totalOn Λ (C.genPot lam H (j + 1))‖ = a)
    (hb : ‖totalOn Λ (C.genPot lam H 0) - C.regionGenerator lam hN hH‖ = b)
    (hσ : a + ‖totalOn Λ (C.genPot lam H 0)‖ + ‖C.regionGenerator lam hN hH‖ = σ) :
    ‖C.diag Λ (C.regionEquiv hN hcl hH lam (n + 1)) - 1‖ ≤
      M * ((a + b) ^ 2 / 2 + b * ‖totalOn Λ (C.genPot lam H 0)‖ +
        (Real.exp σ - 1 - σ - σ ^ 2 / 2)) := by
  have := (hcl Λ).completeSpace_coe
  have hP := isReduced_toBlockSplitting hC hN
  set l : List (𝔄.region Λ) := (List.range n).reverse.map fun j ↦
    regionPot (C.isLocal_genPot (lam := lam) hcl hH (j + 1)) Λ with hl
  have h1 : C.regionEquiv hN hcl hH lam (n + 1) = expProd (l ++
      [regionPot (C.isLocal_genPot (lam := lam) hcl hH 0) Λ, -C.regionGenerator lam hN hH]) := by
    rw [regionEquiv, regionGens, List.range_succ_eq_map, hl]
    simp [List.map_reverse, Function.comp_def]
  have h2 : normSum l = a := by
    rw [← ha, hl]
    clear h1 hl ha hσ l
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.reverse_append, List.map_append, normSum_append, ih,
        sum_range_succ, add_comm]
      simp only [List.reverse_singleton, List.map_cons, List.map_nil, normSum_cons, normSum_nil,
        add_zero]
      rfl
  have h3 : (C.toBlockSplitting hN).diag l.sum = 0 := by
    rw [map_list_sum]
    refine List.sum_eq_zero fun X hX ↦ ?_
    simp only [hl, List.map_map, List.mem_map] at hX
    obtain ⟨j, -, rfl⟩ := hX
    exact Subtype.ext (diag_totalOn_genPot hC hcl hH (j + 1))
  have h4 : (C.toBlockSplitting hN).diag 1 = 1 :=
    hP.diag_of_mem_ker (mem_graph_innerDerivation.mpr (by rw [Ring.lie_def, mul_one, one_mul,
      sub_self]))
  have h5 := BlockSplitting.norm_diag_expProd_append_sub_one_le
    (P := C.toBlockSplitting hN) (d := M) (fun X ↦ C.norm_diag_le Λ X) h4 h3
    (S' := regionPot (C.isLocal_genPot (lam := lam) hcl hH 0) Λ)
    (S := C.regionGenerator lam hN hH)
    (Subtype.ext (diag_totalOn_genPot hC hcl hH 0)) (hP.diag_prim _)
    (zero_le_one.trans C.one_le)
  rw [← h1, h2] at h5
  subst hb hσ
  exact h5

/-- **The local and the global block-diagonalization are equivalent by a block-diagonal element**:
with `U = Y_n e^{-S}` and `R = 𝒟_Λ(U)`,
`R (λ N_Λ + λ K) - (λ N_Λ + (D_n)_Λ) R = 𝒟_Λ((V_n)_Λ U)`, whenever `5 (2 + M) c ‖H_Λ‖ ≤ |λ|`. -/
theorem regionEquiv_intertwine (hl : lam ≠ 0)
    (hs : 5 * (2 + M) * c * ‖totalOn Λ H‖ ≤ |lam|) (n : ℕ) :
    C.diag Λ (C.regionEquiv hN hcl hH lam n) * (lam • N Λ + C.regionEffective lam hN hH) -
        (lam • N Λ + totalOn Λ (C.diagPot lam H n)) * C.diag Λ (C.regionEquiv hN hcl hH lam n) =
      C.diag Λ (totalOn Λ (C.offDiagPot lam H n) * C.regionEquiv hN hcl hH lam n) := by
  have hP := isReduced_toBlockSplitting hC hN
  have hd := isClosedDerivation_inner (⟨N Λ, hN⟩ : 𝔄.region Λ)
  have hk := diag_mem_graph_toBlockSplitting (C := C) hN
  refine LocalBlockSplitting.regionEquiv_intertwine _ hN hcl hH hC (fun Z hZ X hX ↦ ?_)
    (fun X hX Y hY ↦ congrArg Subtype.val (hP.diag_diag_mul hd hk ⟨X, hX⟩ ⟨Y, hY⟩))
    (fun X hX Y hY ↦ congrArg Subtype.val (hP.diag_mul_diag hd hk ⟨X, hX⟩ ⟨Y, hY⟩)) hl hs n
  rw [diag_eq_of_subset hC hZ (C.diag_mem hX), C.diag_diag]

/-- **The distance of the two effective Hamiltonians**: with `R = 𝒟_Λ(Y_n e^{-S})`,
`‖λ K - (D_n)_Λ‖ ≤ ‖R - 1‖ (‖λ K‖ + ‖(D_n)_Λ‖) + M ‖(V_n)_Λ‖ ‖Y_n e^{-S}‖`. By
`norm_diag_regionEquiv_sub_one_le` the first term is of the fourth order, so that `λ K` and
`(D_n)_Λ` agree in the first three orders in `H_Λ`, up to the remainder `(V_n)_Λ`. -/
theorem norm_regionEffective_sub_diagPot_le (hl : lam ≠ 0)
    (hs : 5 * (2 + M) * c * ‖totalOn Λ H‖ ≤ |lam|) (n : ℕ) :
    ‖(C.regionEffective lam hN hH : A) - totalOn Λ (C.diagPot lam H n)‖ ≤
      ‖C.diag Λ (C.regionEquiv hN hcl hH lam n) - 1‖ *
          (‖C.regionEffective lam hN hH‖ + ‖totalOn Λ (C.diagPot lam H n)‖) +
        M * ‖totalOn Λ (C.offDiagPot lam H n)‖ * ‖C.regionEquiv hN hcl hH lam n‖ := by
  have h := regionEquiv_intertwine hC hN hcl hH hl hs n
  set R := C.diag Λ (C.regionEquiv hN hcl hH lam n)
  set K : A := (C.regionEffective lam hN hH : A)
  set D := totalOn Λ (C.diagPot lam H n)
  have h1 : Commute (lam • N Λ) R :=
    (C.commute_diag (Finset.Subset.refl Λ) (C.regionEquiv hN hcl hH lam n).property).smul_left _
  have h2 : K - D = D * (R - 1) - (R - 1) * K +
      C.diag Λ (totalOn Λ (C.offDiagPot lam H n) * C.regionEquiv hN hcl hH lam n) := by
    rw [← h, mul_add, add_mul, h1.eq]
    noncomm_ring
  have h3 : ‖C.diag Λ (totalOn Λ (C.offDiagPot lam H n) * C.regionEquiv hN hcl hH lam n)‖ ≤
      M * ‖totalOn Λ (C.offDiagPot lam H n)‖ * ‖(C.regionEquiv hN hcl hH lam n : A)‖ := by
    refine (C.norm_diag_le _ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (zero_le_one.trans C.one_le)
  change ‖K - D‖ ≤ ‖R - 1‖ * (‖K‖ + ‖D‖) +
    M * ‖totalOn Λ (C.offDiagPot lam H n)‖ * ‖(C.regionEquiv hN hcl hH lam n : A)‖
  rw [h2]
  refine (norm_add_le _ _).trans (add_le_add ?_ h3)
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_mul_le D (R - 1), norm_mul_le (R - 1) K]

end CommutatorSolution

end ManyBody
