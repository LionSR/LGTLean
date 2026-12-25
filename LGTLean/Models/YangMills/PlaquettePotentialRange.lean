/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.InfiniteLatticeRegister
import LGTLean.Models.YangMills.PlaquettePotential

/-!
# The range and the strength of the magnetic energy in a link basis

The magnetic energy of `ℤ^d` is defined in two ways: from the isometries of the link variable in a
link basis (`LGT.YangMills.IsLinkBasis.plaquettePotential`), and as the potential of a locally
finite family of paths (`LGT.YangMills.infiniteMagnetic`). They are equal
(`LGT.YangMills.IsLinkBasis.plaquettePotential_eq`). Hence the potential of a link basis has finite
range, with the strength `4 n (d-1) |β|`, and raises the heights of the links by at most one.
-/

open ManyBody MeasureTheory
open scoped Matrix lp

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {𝔼 : Type*} [DecidableEq 𝔼]
  {f : κ → ℕ} (hb : IsLinkBasis μ hD hU T b ev o c)
  (h : IsUnitaryLink b f (linkU D) (linkUrev D))
include h

/-- The entries of the link variable of a step. -/
theorem IsLinkBasis.linkOperator_eq (t : 𝔼 × Bool) (i j : n) :
    hb.linkOperator t i j = extendL2 (configBasisL2 𝔼 κ)
      (LGT.stepMatrix b (linkU D) (linkUrev D) t i j) := by
  have h1 := isL2Bounded_entry (h.isAdjoint_stepMatrix t) (h.stepMatrix_mul t) i j
  refine ext_ketL2 fun y ↦ ?_
  have h2 : hb.linkOperator t i j (ketL2 y) = _ :=
    siteOperator_ketL2_eq_sum (hb.isIsometricMatrix t.2) t.1 i j y
  rw [h2, ← toL2_configBasisL2, extendL2_toL2 h1]
  have h3 : LGT.stepMatrix b (linkU D) (linkUrev D) t i j =
      siteAction b t.1 (stepMatrix D t.2 i j) := by
    rcases t with ⟨e, _ | _⟩ <;> rfl
  rw [h3, (isFactorAction_siteAction b t.1).apply_basis, map_finsuppSum]
  refine Finsupp.sum_congr fun m _ ↦ ?_
  rw [map_smul, toL2_configBasisL2]

theorem IsLinkBasis.lineOperator_eq (l : List (𝔼 × Bool)) (i j : n) :
    hb.lineOperator l i j = extendL2 (configBasisL2 𝔼 κ)
      (LGT.loopMatrix b (linkU D) (linkUrev D) l i j) := by
  induction l generalizing i j with
  | nil =>
    change (1 : Matrix n n _) i j = extendL2 _ ((1 : Matrix n n _) i j)
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
      exact (extendL2_eq_of_toL2 (T := 1) .one fun _ ↦ rfl).symm
    · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij]
      exact (extendL2_eq_of_toL2 (T := 0) (C := 0) (fun x ↦ by simp) fun _ ↦ by simp).symm
  | cons t l ih =>
    have hB : ∀ (l : List (𝔼 × Bool)) i j, IsL2Bounded (configBasisL2 𝔼 κ)
        (LGT.loopMatrix b (linkU D) (linkUrev D) l i j) 1 := fun l ↦
      isL2Bounded_entry (h.isAdjoint_loopMatrix l) (h.loopMatrixRev_mul l)
    have hS := isL2Bounded_entry (h.isAdjoint_stepMatrix t) (h.stepMatrix_mul t)
    have e : hb.lineOperator (t :: l) = hb.linkOperator t * hb.lineOperator l := by
      rw [lineOperator, List.map_cons, List.prod_cons, lineOperator]
    rw [e, loopMatrix_cons, Matrix.mul_apply, Matrix.mul_apply]
    rw [extendL2_sum _ (C := fun _ ↦ 1 * 1) fun k _ ↦ (hS i k).mul zero_le_one (hB l k j)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [extendL2_mul zero_le_one (hS i k) (hB l k j), hb.linkOperator_eq h, ih]

/-- **The two definitions of the magnetic energy of a path agree.** -/
theorem IsLinkBasis.magneticOperator_eq (β : ℂ) (l : List (𝔼 × Bool)) :
    hb.magneticOperator β l = LGT.loopOperator b (linkU D) (linkUrev D) β l := by
  have h1 : ∀ l : List (𝔼 × Bool), hb.loopOperator l =
      extendL2 (configBasisL2 𝔼 κ) (LGT.loopMatrix b (linkU D) (linkUrev D) l).trace := fun l ↦ by
    rw [IsLinkBasis.loopOperator, Matrix.trace, Matrix.trace]
    simp only [Matrix.diag_apply]
    rw [extendL2_sum _ (C := fun _ ↦ 1) fun i _ ↦
        isL2Bounded_entry (h.isAdjoint_loopMatrix l) (h.loopMatrixRev_mul l) i i]
    exact Finset.sum_congr rfl fun i _ ↦ hb.lineOperator_eq h l i i
  have h2 : LGT.loopMatrix b (linkU D) (linkUrev D) (reverseSteps l) =
      loopMatrixRev b (linkU D) (linkUrev D) l := by
    rw [LGT.loopMatrix, loopMatrixRev, reverseSteps, List.map_reverse, List.map_reverse,
      List.map_map]
    congr 2
    refine List.map_congr_left fun t _ ↦ ?_
    rcases t with ⟨e, _ | _⟩ <;> rfl
  have h3 := h.isL2Bounded_trace_loopMatrix l
  have h4 : IsL2Bounded (configBasisL2 𝔼 κ) (loopMatrixRev b (linkU D) (linkUrev D) l).trace
      (Fintype.card n) := h.symm.isL2Bounded_trace_loopMatrix l.reverse
  rw [IsLinkBasis.magneticOperator, h1, h1, h2, LGT.loopOperator, LGT.loopTerm,
    extendL2_add (h3.smul β) (h4.smul (star β)), extendL2_smul h3, extendL2_smul h4]

variable {d : ℕ}

/-- **The two definitions of the magnetic energy of `ℤ^d` agree.** -/
theorem IsLinkBasis.plaquettePotential_eq (β : ℂ) :
    hb.plaquettePotential (d := d) β = infiniteMagnetic b fun _ ↦ β := by
  funext Z
  rw [IsLinkBasis.plaquettePotential, infiniteMagnetic, LoopFamily.potential]
  symm
  refine Finset.sum_bij (fun p _ ↦ (p.1, p.2.val)) (fun p hp ↦ ?_) (fun p _ p' _ hpp ↦ ?_)
    (fun q hq ↦ ?_) fun p _ ↦ (hb.magneticOperator_eq h β _).symm
  · exact mem_plaquettesOn.2 ⟨p.2.property, (Finset.mem_filter.1 hp).2⟩
  · exact Prod.ext (Prod.ext_iff.1 hpp).1 (Subtype.ext (Prod.ext_iff.1 hpp).2)
  · obtain ⟨h1, h2⟩ := mem_plaquettesOn.1 hq
    refine ⟨(q.1, ⟨q.2, h1⟩), Finset.mem_filter.2 ⟨LoopFamily.mem_meeting _ |>.2 ?_, h2⟩, rfl⟩
    have h3 := first_mem_plaquetteLinks q
    exact ⟨(q.1, q.2.1), h2 ▸ h3, h3⟩

/-- The magnetic energy in a link basis has finite range. -/
theorem IsLinkBasis.isFiniteRange_plaquettePotential (β : ℂ) (v : Fin d → ℤ) :
    IsFiniteRange (hb.plaquettePotential (d := d) β) (linkDistance v) 2 4
      (magneticStrength n d ‖β‖) (d * 3 ^ d) := by
  rw [hb.plaquettePotential_eq h]
  exact isFiniteRange_infinitePlaquettes h v (fun _ ↦ le_rfl) (norm_nonneg β)

/-- The magnetic energy in a link basis raises the heights by at most one. -/
theorem IsLinkBasis.isHeightStep_plaquettePotential (β : ℂ) :
    IsHeightStep (fun _ : IntLink d ↦ f) (hb.plaquettePotential (d := d) β) := by
  rw [hb.plaquettePotential_eq h]
  exact (infinitePlaquettes d).isHeightStep _ h

end YangMills

end LGT

end
