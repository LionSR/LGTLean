/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.LoopHeights
import LGTLean.Models.YangMills.PlaquetteCut
import LGTLean.Reduction.ProductVacuum.DressingOrders

/-!
# The heights in the orders of the strong-coupling expansion

Let `f k` be a height of the states of a link that a link variable raises by at most one
(`LGT.IsUnitaryLink`), with `f = 0` at the vacuum. A plaquette with four different links raises
the total height `Σ_e f(x e)` of the configurations of the links by at most four
(`LGT.YangMills.IsLinkBasis.sum_height_le_of_cutoffInteraction_ne_zero`). So the total height bounds
the order of the expansion of the dressing in the magnetic terms: **in the order `n` the
configurations have total height at most `4 n`**, whatever the number of the states of a link that
are kept (`LGT.YangMills.IsLinkBasis.sum_height_le_of_dressingCoeff_ne_zero`).
-/

open Matrix ManyBody MeasureTheory
open scoped ENNReal

noncomputable section

namespace LGT

namespace YangMills

open ProductVacuum RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*} [DecidableEq κ]
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ} {f : κ → ℕ}
  {V E P : Type*} [Finite V] [Fintype E] [DecidableEq E] [Fintype P] {Λ : Lattice V E}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ}
  (hb : IsLinkBasis μ hD hU T b ev o c) (h : IsUnitaryLink b f (linkU D) (linkUrev D))

include hb h

omit [Fintype P] in
/-- A plaquette that visits no link twice raises the height of a link by at most one. -/
theorem IsLinkBasis.height_le_of_cutoffInteraction_ne_zero {p : P}
    (hp : (plaq p).2.linkList.Nodup) {s : Finset κ} {x y : Config fun _ : E ↦ s}
    (hxy : (cutoffInteraction Λ b s plaq β).term p x y ≠ 0) (e : E) :
    f (x e) ≤ f (y e) + 1 := by
  by_contra hlt
  -- The matrix element of a loop between the two configurations.
  have key : ∀ l : List (E × Bool), (l.map Prod.fst).Nodup →
      compressMatrix (linkStates E s) (hb.loopOperator l) x y = 0 := fun l hl ↦ by
    have h1 := hb.raisesHeights_loopOperator h (l := l) (j := 1)
      (fun x ↦ List.nodup_iff_count_le_one.1 hl x) {e} (f (y e)) (ketL2 (linkStates E s y))
      fun k hk ↦ by
        rw [ketL2_apply]
        split_ifs with h2
        · refine absurd (fun e' he' ↦ ?_) hk
          rw [Finset.mem_singleton.1 he', h2]
          exact le_rfl
        · rfl
    exact h1 (linkStates E s x) fun h2 ↦ hlt (h2 e (Finset.mem_singleton_self e))
  have hrev : ((reverseSteps (plaq p).2.steps).map Prod.fst).Nodup := by
    rw [reverseSteps, List.map_reverse, List.map_map]
    exact List.nodup_reverse.2 hp
  refine hxy ?_
  rw [hb.cutoffInteraction_term, IsLinkBasis.magneticOperator, compressMatrix_add_smul,
    Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, key _ hp, key _ hrev, smul_zero,
    smul_zero, add_zero]

omit [Fintype P] in
/-- **A plaquette with four different links raises the total height by at most four.** -/
theorem IsLinkBasis.sum_height_le_of_cutoffInteraction_ne_zero {p : P}
    (hp : (plaq p).2.linkList.Nodup) (h4 : (plaq p).2.links.card = 4) {s : Finset κ}
    {x y : Config fun _ : E ↦ s} (hxy : (cutoffInteraction Λ b s plaq β).term p x y ≠ 0) :
    ∑ e, f (x e) ≤ ∑ e, f (y e) + 4 := by
  calc _ ≤ ∑ e, (f (y e) + if e ∈ (plaq p).2.links then 1 else 0) := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        split_ifs with he
        · exact hb.height_le_of_cutoffInteraction_ne_zero h hp hxy e
        · have h1 : x e = y e := by_contra fun h2 ↦ hxy
            (apply_eq_zero_of_mem_supportedOperators ((cutoffInteraction Λ b s plaq β).mem p) he h2)
          rw [h1]
          exact Nat.le_add_right _ _
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
          Finset.univ_inter, h4]
        rfl

omit [Fintype P] in
/-- **The total height, divided by four, bounds the order of the expansion.** -/
theorem IsLinkBasis.isOrder_height (hfo : f o = 0) (hp : ∀ p, (plaq p).2.linkList.Nodup)
    (h4 : ∀ p, (plaq p).2.links.card = 4) (s : Finset κ) (ho : o ∈ s) :
    IsOrder (fun _ : E ↦ (⟨o, ho⟩ : s)) (fun p ↦ (plaq p).2.links)
      (cutoffInteraction Λ b s plaq β).term
      (fun x ↦ (∑ e, f (x e) + 3) / 4) (fun _ x ↦ (∑ e, f (x e) + 3) / 4) 1 0 where
  vacuum _ := by simp [hfo]
  join_le _ w y hwy _ := by
    have h1 : ∑ e, f (join (fun _ : E ↦ (⟨o, ho⟩ : s)) w y e) ≤ ∑ e, f (w e) + ∑ e, f (y e) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun e _ ↦ ?_
      rw [join]
      split_ifs
      · exact Nat.le_add_left _ _
      · exact Nat.le_add_right _ _
    omega
  term_le p x y hxy := by
    have h1 := hb.sum_height_le_of_cutoffInteraction_ne_zero h (hp p) (h4 p) hxy
    omega
  le _ _ := le_rfl
  add_le := le_rfl

/-- **In the order `n` of the dressing the total height is at most `4 n`.** -/
theorem IsLinkBasis.sum_height_le_of_dressingCoeff_ne_zero (hfo : f o = 0)
    (hp : ∀ p, (plaq p).2.linkList.Nodup) (h4 : ∀ p, (plaq p).2.links.card = 4) {s : Finset κ}
    {ho : o ∈ s} {ε : E → s → ℝ} {Δ v : ℝ} {k d : ℕ}
    (hw : IsWeakPerturbationIn (.trivial fun _ : E ↦ (⟨o, ho⟩ : s)) 2 ε (fun p ↦ (plaq p).2.links)
      (cutoffInteraction Λ b s plaq β).term Δ v k d) {z : P → ℂ} (hz : ‖z‖ ≤ 1) {j : ℕ}
    {x : Config fun _ : E ↦ s}
    (hx : dressingCoeff (.trivial fun _ : E ↦ (⟨o, ho⟩ : s)) ε
      (cutoffInteraction Λ b s plaq β).term z j x ≠ 0) :
    ∑ e, f (x e) ≤ 4 * j := by
  by_contra h1
  refine hx (hw.dressingCoeff_eq_zero (isCentralCharge_trivial _)
    (hb.isOrder_height h hfo hp h4 s ho) hz ?_)
  omega

end YangMills

end LGT

end
