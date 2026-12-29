/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicPlaquettePairs
import LGTLean.Models.YangMills.LoopContractions
import LGTLean.Models.YangMills.LoopCharacters
import LGTLean.Realization.SpinRepresentative

/-!
# Two Wilson loops of `SU(2)` on the state without flux

For `SU(2)` a Wilson loop is real, so it does not depend on the direction of the loop
(`LGT.YangMills.IsLinkBasis.loopOperator_reverse_two`). Let `1` be the state without flux, and let
`W_l`, `W_{l'}` be loops along different links each.

* On a common link the state `W_l W_{l'} 1` has no flux or the electric energy `2`
  (`LGT.YangMills.IsLinkBasis.support_both_two`).
* The part of `W_l W_l 1` without flux on one link of `l` is `1`
  (`LGT.YangMills.IsLinkBasis.cut_loopOperator_sq_two`).
* If `l` and `l'` have exactly one common link, then the part of `W_l W_{l'} 1` without flux on it
  has the norm `1 / 2` (`LGT.YangMills.IsLinkBasis.norm_cut_loopOperator_mul_two`).
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap LGT.ProductVacuum
  LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

/-- The value `(1 - i)` in `Fin 2`, applied twice. -/
private theorem one_sub_one_sub (i : Fin 2) : 1 - (1 - i) = i := by fin_cases i <;> rfl

/-- The sign in the relation of the inverse matrix with the matrix. -/
private def sgn (i j : Fin 2) : ℂ := if i = j then 1 else -1

private theorem sgn_mul (i j k : Fin 2) : sgn i j * sgn j k = sgn i k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [sgn]

private theorem sgn_compl (i j : Fin 2) : sgn (1 - i) (1 - j) = sgn i j := by
  fin_cases i <;> fin_cases j <;> simp [sgn]

variable [MeasurableSpace (specialUnitaryGroup (Fin 2) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 2) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 2) ℂ)}
  [IsProbabilityMeasure μ] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 2))} {κ 𝔼 : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 2)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c)

theorem stepMatrix_not_two (s : Bool) (i j : Fin 2) :
    stepMatrix (specialUnitaryHom (Fin 2)) (!s) i j =
      sgn i j • stepMatrix (specialUnitaryHom (Fin 2)) s (1 - j) (1 - i) := by
  have h1 : ∀ (i j : Fin 2) (f : Space (specialUnitaryHom (Fin 2))),
      coeffInv (specialUnitaryHom (Fin 2)) i j * f =
        sgn i j • (coeff (specialUnitaryHom (Fin 2)) (1 - j) (1 - i) * f) := fun i j f ↦ by
    rw [SU2Irreps.coeffInv_eq_adjugate, smul_mul_assoc]; rfl
  refine LinearMap.ext fun f ↦ ?_
  cases s with
  | false => exact h1 i j f
  | true =>
    change coeff (specialUnitaryHom (Fin 2)) i j * f =
      sgn i j • (coeffInv (specialUnitaryHom (Fin 2)) (1 - j) (1 - i) * f)
    rw [h1, one_sub_one_sub, one_sub_one_sub, smul_smul, sgn_compl]
    have h2 : sgn i j * sgn j i = 1 := by rw [sgn_mul]; simp [sgn]
    rw [h2, one_smul]

include hb

omit [DecidableEq ι'] in
theorem IsLinkBasis.linkOperator_not_two (e : 𝔼) (s : Bool) (i j : Fin 2) :
    hb.linkOperator (e, !s) i j = sgn i j • hb.linkOperator (e, s) (1 - j) (1 - i) := by
  refine ext_ketL2 fun y ↦ ?_
  have h1 := hb.linkOperator_linkKet (e, !s) i j y (b (y e))
  have h2 := hb.linkOperator_linkKet (e, s) (1 - j) (1 - i) y (b (y e))
  rw [linkKet_basis] at h1 h2
  rw [h1]
  change _ = sgn i j • hb.linkOperator (e, s) (1 - j) (1 - i) (ketL2 y)
  rw [h2, stepMatrix_not_two, LinearMap.smul_apply, map_smul]

omit [DecidableEq ι'] in
theorem IsLinkBasis.lineOperator_reverse_two (l : List (𝔼 × Bool)) (i j : Fin 2) :
    hb.lineOperator (reverseSteps l) i j = sgn i j • hb.lineOperator l (1 - j) (1 - i) := by
  induction l generalizing i j with
  | nil =>
    rw [reverseSteps, List.map_nil, List.reverse_nil, lineOperator, List.map_nil, List.prod_nil,
      Matrix.one_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [sgn]
  | cons t l ih =>
    have h1 : reverseSteps (t :: l) = reverseSteps l ++ [(t.1, !t.2)] := by
      rw [reverseSteps, List.map_cons, List.reverse_cons]; rfl
    have h2 : hb.lineOperator (reverseSteps l ++ [(t.1, !t.2)]) =
        hb.lineOperator (reverseSteps l) * hb.linkOperator (t.1, !t.2) := by
      rw [lineOperator, List.map_append, List.prod_append, lineOperator, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have h3 : hb.lineOperator (t :: l) = hb.linkOperator t * hb.lineOperator l := by
      rw [lineOperator, List.map_cons, List.prod_cons, lineOperator]
    rw [h1, h2, h3, Matrix.mul_apply, Matrix.mul_apply, Finset.smul_sum,
      ← Equiv.sum_comp (Equiv.subLeft (1 : Fin 2))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Equiv.subLeft_apply, ih, hb.linkOperator_not_two, one_sub_one_sub, smul_mul_smul_comm,
      (hb.commute_linkOperator_lineOperator t l (1 - j) k k (1 - i)).eq]
    congr 1
    exact sgn_mul _ _ _

omit [DecidableEq ι'] in
/-- **A Wilson loop of `SU(2)` does not depend on its direction.** -/
theorem IsLinkBasis.loopOperator_reverse_two (l : List (𝔼 × Bool)) :
    hb.loopOperator (reverseSteps l) = hb.loopOperator l := by
  rw [loopOperator, loopOperator, Matrix.trace, Matrix.trace,
    ← Equiv.sum_comp (Equiv.subLeft (1 : Fin 2)) fun i ↦ (hb.lineOperator l).diag i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, hb.lineOperator_reverse_two, Matrix.diag_apply, Equiv.subLeft_apply]
  simp [sgn]

omit [DecidableEq ι'] in
/-- A loop begins with any of its links, in one of the two directions. -/
theorem IsLinkBasis.exists_cons_two {l : List (𝔼 × Bool)} (hl : (l.map Prod.fst).Nodup) {e : 𝔼}
    (he : e ∈ l.map Prod.fst) : ∃ (s : Bool) (m : List (𝔼 × Bool)),
      hb.loopOperator l = hb.loopOperator ((e, s) :: m) ∧ (m.map Prod.fst).Nodup ∧
        ∀ e', e' ∈ m.map Prod.fst ↔ e' ∈ l.map Prod.fst ∧ e' ≠ e := by
  obtain ⟨⟨d, s⟩, ht, rfl⟩ := List.mem_map.1 he
  obtain ⟨m, h, -, hn, hm⟩ := hb.exists_cons_at_step hl ht
  exact ⟨s, m, h, hn, hm⟩

omit [DecidableEq ι'] in
/-- The other direction. -/
theorem IsLinkBasis.loopOperator_cons_not_two {e : 𝔼} {s : Bool} {m : List (𝔼 × Bool)}
    (he : e ∉ m.map Prod.fst) :
    hb.loopOperator ((e, s) :: m) = hb.loopOperator ((e, !s) :: reverseSteps m) := by
  rw [← hb.loopOperator_reverse_two]
  have h1 : reverseSteps ((e, s) :: m) = reverseSteps m ++ [(e, !s)] := by
    rw [reverseSteps, List.map_cons, List.reverse_cons]; rfl
  rw [h1]
  refine hb.loopOperator_append_comm fun t ht t' ht' h ↦ he ?_
  rw [List.mem_singleton.1 ht'] at h
  obtain ⟨t'', h2, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ht)
  exact List.mem_map.2 ⟨t'', h2, h⟩

omit [DecidableEq ι'] in
/-- Two loops with a common link follow it in opposite directions, after a choice of directions. -/
theorem IsLinkBasis.exists_cons_pair_two {l l' : List (𝔼 × Bool)} (hl : (l.map Prod.fst).Nodup)
    (hl' : (l'.map Prod.fst).Nodup) {e : 𝔼} (he : e ∈ l.map Prod.fst)
    (he' : e ∈ l'.map Prod.fst) : ∃ (s : Bool) (m m' : List (𝔼 × Bool)),
      hb.loopOperator l = hb.loopOperator ((e, s) :: m) ∧
      hb.loopOperator l' = hb.loopOperator ((e, !s) :: m') ∧ (m.map Prod.fst).Nodup ∧
      (m'.map Prod.fst).Nodup ∧ (∀ e', e' ∈ m.map Prod.fst ↔ e' ∈ l.map Prod.fst ∧ e' ≠ e) ∧
      ∀ e', e' ∈ m'.map Prod.fst ↔ e' ∈ l'.map Prod.fst ∧ e' ≠ e := by
  obtain ⟨s, m, h1, h2, h3⟩ := hb.exists_cons_two hl he
  obtain ⟨s', m', h1', h2', h3'⟩ := hb.exists_cons_two hl' he'
  by_cases hs : s' = !s
  · exact ⟨s, m, m', h1, hs ▸ h1', h2, h2', h3, h3'⟩
  · have hs' : (!s') = !s := by cases s <;> cases s' <;> simp_all
    have h4 : (reverseSteps m').map Prod.fst = (m'.map Prod.fst).reverse := by
      rw [reverseSteps, List.map_reverse, List.map_map]; rfl
    refine ⟨s, m, reverseSteps m', h1, ?_, h2, by rw [h4]; exact List.nodup_reverse.2 h2', h3,
      fun e' ↦ by rw [h4, List.mem_reverse, h3']⟩
    rw [h1', hb.loopOperator_cons_not_two fun h ↦ ((h3' e).1 h).2 rfl, hs']

variable [μ.IsMulLeftInvariant] (hT : IsColourBasis T)

include hT

omit [μ.IsMulLeftInvariant] in
/-- **A common link of two loops** has no flux, or the electric energy `2`. -/
theorem IsLinkBasis.support_both_two {l l' : List (𝔼 × Bool)} (hl : (l.map Prod.fst).Nodup)
    (hl' : (l'.map Prod.fst).Nodup) {e : 𝔼} (he : e ∈ l.map Prod.fst) (he' : e ∈ l'.map Prod.fst)
    {x : 𝔼 → κ} (hx : hb.loopOperator l (hb.loopOperator l' (ketL2 fun _ ↦ o)) x ≠ 0) :
    x e = o ∨ ev (x e) = 2 := by
  obtain ⟨s, m, m', h1, h2, -, -, h3, h4⟩ := hb.exists_cons_pair_two hl hl' he he'
  rw [h1, h2] at hx
  have h5 := hb.loopOperator_mul_support_both hT mem_lieAlgebra_specialUnitary
    (fun h ↦ ((h3 e).1 h).2 rfl) (fun h ↦ ((h4 e).1 h).2 rfl) hx
  simpa using h5

omit [μ.IsMulLeftInvariant] in
/-- **The part of `W_l² 1` without flux on a link of `l`** is the state without flux. -/
theorem IsLinkBasis.cut_loopOperator_sq_two {l : List (𝔼 × Bool)} (hl : (l.map Prod.fst).Nodup)
    {e : 𝔼} (he : e ∈ l.map Prod.fst) :
    cut {x : 𝔼 → κ | x e = o} (hb.loopOperator l (hb.loopOperator l (ketL2 fun _ ↦ o))) =
      ketL2 fun _ ↦ o := by
  have h := hb.cut_loopOperator_star hT mem_lieAlgebra_specialUnitary hl he
  rwa [hb.star_loopOperator, hb.loopOperator_reverse_two] at h

/-- **The part without flux on the common link** of two loops that have no other common link. -/
theorem IsLinkBasis.norm_cut_loopOperator_mul_two {l l' : List (𝔼 × Bool)}
    (hl : (l.map Prod.fst).Nodup) (hl' : (l'.map Prod.fst).Nodup) {e : 𝔼}
    (he : ∀ e', e' ∈ l.map Prod.fst ∧ e' ∈ l'.map Prod.fst ↔ e' = e) {e₁ : 𝔼}
    (he₁ : e₁ ∈ l.map Prod.fst) (hne : e₁ ≠ e) :
    ‖cut {x : 𝔼 → κ | x e = o} (hb.loopOperator l (hb.loopOperator l' (ketL2 fun _ ↦ o)))‖ =
      1 / 2 := by
  obtain ⟨h0, h0'⟩ := (he e).2 rfl
  obtain ⟨s, m, m', h1, h2, h3, h4, h5, h6⟩ := hb.exists_cons_pair_two hl hl' h0 h0'
  rw [h1, h2]
  have h7 : ((m ++ m').map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨h3, h4, fun x hx y hy hxy ↦ ?_⟩
    subst hxy
    exact ((h5 _).1 hx).2 ((he _).1 ⟨((h5 _).1 hx).1, ((h6 _).1 hy).1⟩)
  rw [hb.norm_cut_opposite_loops hT mem_lieAlgebra_specialUnitary
    (fun _ ↦ mem_range_scalar_of_commute_specialUnitary)
    (fun h ↦ ((h5 _).1 h).2 rfl) (fun h ↦ ((h6 _).1 h).2 rfl) h7 ((h5 _).2 ⟨he₁, hne⟩)]
  simp

end YangMills

end LGT

end
