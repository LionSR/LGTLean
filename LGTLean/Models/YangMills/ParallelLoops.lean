/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.LoopPairs
import LGTLean.Realization.AntisymmetricFlux

/-!
# Resolving two parallel Wilson loops on a shared link

A link traversed twice in the same direction carries the symmetric and antisymmetric
parts of two flux lines. For the one-glueball problem in `mission.yaml`, the point
is to compute the two projections without choosing bases of intertwiners.
Interchanging the incoming indices joins the loops into a single trace.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι' : Type*} [Fintype ι'] {T : ι' → lieAlgebra D} {κ 𝔼 : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c)

include hb

variable [Nonempty n] [DecidableEq ι']

/-- The Casimir on two parallel steps interchanges their two row indices. -/
theorem IsLinkBasis.casimir_step_pair (hT : IsColourBasis T)
    (hD0 : ∀ X, X ∈ lieAlgebra D ↔ X.trace = 0) (s : Bool) (i j k m : n) :
    casimir T (stepMatrix D s i j (stepMatrix D s k m (b o))) =
      ((antisymmetricCasimir (Fintype.card n) + 1 : ℝ) : ℂ) •
        stepMatrix D s i j (stepMatrix D s k m (b o)) +
          stepMatrix D s k j (stepMatrix D s i m (b o)) := by
  obtain ⟨r, hr⟩ := hb.vacuum
  rw [Algebra.algebraMap_eq_smul_one] at hr
  cases s
  · change casimir T (linkU D i j (linkU D k m (b o))) =
      _ • linkU D i j (linkU D k m (b o)) + linkU D k j (linkU D i m (b o))
    simp only [linkU_apply, hr, mul_one, map_smul,
      casimir_coeff_pair hT hD0, smul_add]
    rw [smul_comm r]
  · change casimir T (linkUrev D i j (linkUrev D k m (b o))) =
      _ • linkUrev D i j (linkUrev D k m (b o)) + linkUrev D k j (linkUrev D i m (b o))
    simp only [linkUrev_apply, hr, mul_one, map_smul,
      casimir_coeffInv_pair hT hD0, smul_add]
    rw [smul_comm r]

omit [Nonempty n] [DecidableEq ι'] in
/-- Passing a one-link eigenvector through the rest of the two loops leaves its
electric eigenvalue unchanged. -/
theorem IsLinkBasis.energy_two_tails {e : 𝔼} {l l' : List (𝔼 × Bool)}
    (hl : e ∉ l.map Prod.fst) (hl' : e ∉ l'.map Prod.fst) (i j k m : n)
    {f : Space D} {a : ℝ} (hf : casimir T f = (a : ℂ) • f) {x : 𝔼 → κ}
    (hx : hb.lineOperator l i j (hb.lineOperator l' k m
      (linkKet b (fun _ ↦ o) e f)) x ≠ 0) : ev (x e) = a := by
  classical
  refine support_of_region (P := fun y ↦ ev y = a) (notMem_toFinset_of hl)
    (hb.lineOperator_mem_toFinset l i j) (fun _ hy ↦ support_of_region
      (P := fun y ↦ ev y = a) (notMem_toFinset_of hl')
      (hb.lineOperator_mem_toFinset l' k m) (fun _ hz ↦ ?_) hy) hx
  exact eq_of_repr_ne_zero_of_eigen b hb.casimir_eq hf (linkKet_apply_ne_zero hz).1

omit [Nonempty n] [DecidableEq ι'] in
/-- Joining the two traces interchanges the row indices attached to the common link. -/
theorem IsLinkBasis.loopOperator_join {e : 𝔼} {s t : Bool} {l l' : List (𝔼 × Bool)}
    (y : 𝔼 → κ) :
    hb.loopOperator (((e, s) :: l) ++ ((e, t) :: l')) (ketL2 y) =
      ∑ p : n × n, ∑ q : n × n, hb.lineOperator l p.2 p.1 (hb.lineOperator l' q.2 q.1
        (linkKet b y e (stepMatrix D s q.1 p.2 (stepMatrix D t p.1 q.2 (b (y e)))))) := by
  have h : hb.lineOperator (((e, s) :: l) ++ ((e, t) :: l')) =
      (hb.linkOperator (e, s) * hb.lineOperator l) *
        (hb.linkOperator (e, t) * hb.lineOperator l') := by
    simp only [lineOperator, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
  rw [loopOperator, h, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  simp only [Finset.mul_sum, _root_.sum_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun m _ ↦ ?_
  exact hb.two_steps_linkKet (e := e) (s := s) (t := t) (l := l) (l' := l') y i j k k m i

/-- At each configuration the symmetric and antisymmetric sums have the
two Casimir eigenvalues. The zero vector is allowed in either channel. -/
theorem IsLinkBasis.energy_parallel_loops (hT : IsColourBasis T)
    (hD0 : ∀ X, X ∈ lieAlgebra D ↔ X.trace = 0) {e : 𝔼} {s : Bool} {l l' : List (𝔼 × Bool)}
    (hl : e ∉ l.map Prod.fst) (hl' : e ∉ l'.map Prod.fst)
    (x : 𝔼 → κ) :
    let a := antisymmetricCasimir (Fintype.card n)
    let w := hb.loopOperator ((e, s) :: l) (hb.loopOperator ((e, s) :: l') (ketL2 fun _ ↦ o))
    let v := hb.loopOperator (((e, s) :: l) ++ ((e, s) :: l')) (ketL2 fun _ ↦ o)
    (w x - v x ≠ 0 → ev (x e) = a) ∧ (w x + v x ≠ 0 → ev (x e) = a + 2) := by
  dsimp only
  rw [hb.loopOperator_cons_mul_cons, hb.loopOperator_join]
  have h := hb.casimir_step_pair hT hD0 s
  constructor
  · intro hx
    simp only [lp.coeFn_sum, Finset.sum_apply, ← Finset.sum_sub_distrib] at hx
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    rw [← Pi.sub_apply, ← lp.coeFn_sub, ← map_sub, ← map_sub, ← map_sub] at hq
    refine hb.energy_two_tails hl hl' _ _ _ _ ?_ hq
    rw [map_sub, h, h]
    push_cast
    module
  · intro hx
    simp only [lp.coeFn_sum, Finset.sum_apply, ← Finset.sum_add_distrib] at hx
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
    rw [← Pi.add_apply, ← lp.coeFn_add, ← map_add, ← map_add, ← map_add] at hq
    refine hb.energy_two_tails hl hl' _ _ _ _ ?_ hq
    rw [map_add, h, h]
    push_cast
    module

/-- Projection on the antisymmetric flux at a link traversed twice in the
same direction. The result is one half of the difference of the two contractions. -/
theorem IsLinkBasis.cut_parallel_loops (hT : IsColourBasis T)
    (hD0 : ∀ X, X ∈ lieAlgebra D ↔ X.trace = 0) {e : 𝔼} {s : Bool} {l l' : List (𝔼 × Bool)}
    (hl : e ∉ l.map Prod.fst) (hl' : e ∉ l'.map Prod.fst) :
    cut {x : 𝔼 → κ | ev (x e) = antisymmetricCasimir (Fintype.card n)}
        (hb.loopOperator ((e, s) :: l) (hb.loopOperator ((e, s) :: l') (ketL2 fun _ ↦ o))) =
      (2 : ℂ)⁻¹ • (hb.loopOperator ((e, s) :: l)
        (hb.loopOperator ((e, s) :: l') (ketL2 fun _ ↦ o)) -
        hb.loopOperator (((e, s) :: l) ++ ((e, s) :: l')) (ketL2 fun _ ↦ o)) := by
  refine lp.ext (funext fun x ↦ ?_)
  obtain ⟨ha, hs⟩ := hb.energy_parallel_loops hT hD0 (s := s) hl hl' x
  rw [lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sub, Pi.sub_apply, smul_eq_mul]
  by_cases hx : ev (x e) = antisymmetricCasimir (Fintype.card n)
  · rw [cut_apply_of_mem (by exact hx)]
    have h := not_ne_iff.mp (mt hs (by linarith))
    linear_combination h / 2
  · rw [cut_apply_of_notMem (by exact hx), not_ne_iff.mp (mt ha hx), mul_zero]

end LGT.YangMills
