/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.StrongCouplingQCD.PositiveBasis
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The sign of every weight in two-flavor strong coupling lattice QCD

The weight of a configuration of pion exchanges, on any set of sites and with any baryon numbers, is
nonnegative up to an explicit sign (`sign_mul_weight_nonneg`): the sign is `(-1)^n`, where `n`
counts, over the sites with baryon number different from zero, the exchanges of the pion with the
labels `u, d'` that act at the site. In particular

* all weights are nonnegative if every site has baryon number zero (`weight_nonneg_of_neutral`).

So negative weights come from the baryons only, and their sign is known. The setting is that of
`LGTLean/Models/StrongCouplingQCD/NegativeWeight.lean`, which gives examples of negative weights.
-/

open Finset ComplexOrder

namespace LGT.StrongCoupling

/-! ### Operators with nonnegative matrix elements -/

section Nonneg

variable {K ι : Type*} [AddCommGroup K] [Module ℂ K] [Fintype ι]

/-- An operator has nonnegative matrix elements in a basis. -/
def IsNonneg (b : Module.Basis ι ℂ K) (A : Module.End ℂ K) : Prop :=
  ∀ i j, 0 ≤ b.repr (A (b j)) i

omit [Fintype ι] in
theorem isNonneg_one [DecidableEq ι] (b : Module.Basis ι ℂ K) : IsNonneg b 1 := by
  intro i j
  rw [Module.End.one_apply, b.repr_self, Finsupp.single_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem IsNonneg.mul {b : Module.Basis ι ℂ K} {A C : Module.End ℂ K} (hA : IsNonneg b A)
    (hC : IsNonneg b C) : IsNonneg b (A * C) := by
  intro i j
  have h : (A * C) (b j) = ∑ l, b.repr (C (b j)) l • A (b l) := by
    rw [Module.End.mul_apply]
    conv_lhs => rw [← b.sum_repr (C (b j))]
    rw [map_sum]
    simp only [map_smul]
  rw [h, map_sum, Finsupp.finsetSum_apply]
  refine sum_nonneg fun l _ ↦ ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonneg (hC l j) (hA i l)

theorem IsNonneg.trace [DecidableEq ι] {b : Module.Basis ι ℂ K} {A : Module.End ℂ K}
    (hA : IsNonneg b A) : 0 ≤ LinearMap.trace ℂ K A := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  refine sum_nonneg fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  exact hA i i

end Nonneg

/-- The trace of the identity is the dimension. -/
theorem trace_one_eq {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] :
    LinearMap.trace ℂ V 1 = (Module.finrank ℂ V : ℂ) := LinearMap.trace_one ℂ V

/-! ### The basis -/

section Basis

attribute [local irreducible] neutralStates singletVector

variable {k : ℕ} {B : List (ℕ × ℤ)} {t : List (ℕ × List (ℕ × ℤ))}

theorem PositiveTable.basisVector_mem (h : PositiveTable k B t) {i : ℕ} (hi : i < B.length) :
    toFock (basisVector B i) ∈ hadronStates k := by
  rw [basisVector, toFock_addScaled, List.getD_eq_getElem _ _ hi]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (by simp [toFock])
  exact toFock_mem (h.singlet _ (h.basis_mem _ (List.getElem_mem hi)))

/-- The basis vectors as hadron states. -/
noncomputable def PositiveTable.vector (h : PositiveTable k B t) (i : Fin B.length) :
    hadronStates k := ⟨toFock (basisVector B i), h.basisVector_mem i.2⟩

theorem combination_mem_span (h : PositiveTable k B t) {w : List (ℕ × ℤ)}
    (hw : ∀ p ∈ w, p.1 < B.length) : combination (fun i ↦ toFock (basisVector B i)) w ∈
      (Submodule.span ℂ (Set.range h.vector)).map (hadronStates k).subtype := by
  induction w with
  | nil => simp [combination]
  | cons p w ih =>
    rw [combination, List.map_cons, List.sum_cons]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
      (ih fun q hq ↦ hw q (List.mem_cons_of_mem _ hq))
    exact ⟨h.vector ⟨p.1, hw p List.mem_cons_self⟩, Submodule.subset_span ⟨_, rfl⟩, rfl⟩

theorem PositiveTable.span_eq_top (h : PositiveTable k B t) :
    ⊤ ≤ Submodule.span ℂ (Set.range h.vector) := by
  intro v _
  have h1 : (v : Fock) ∈ (Submodule.span ℂ (Set.range h.vector)).map (hadronStates k).subtype := by
    have h2 := sum_smul_singletVector v.2
    have h3 : (v : Fock) = (1152 : ℂ)⁻¹ •
        ∑ s ∈ (neutralStates k).toFinset, (v : Fock) s • toFock (singletVector s) := by
      rw [h2, smul_smul]; norm_num
    rw [h3]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s hs ↦ Submodule.smul_mem _ _ ?_)
    have hs' : s ∈ t.map Prod.fst := by rw [h.states]; exact List.mem_toFinset.mp hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs'
    rw [toFock_of_checkLine (h.lines r hr)]
    exact combination_mem_span h (h.indices r hr)
  obtain ⟨w, hw, hwv⟩ := h1
  rwa [← Subtype.ext hwv]

theorem PositiveTable.finrank_eq (h : PositiveTable k B t) :
    Module.finrank ℂ (hadronStates k) = B.length := by
  have h1 := trace_pionProduct h.singlet []
  rw [h.dimension] at h1
  have h2 : pionProduct k [] = 1 := by simp [pionProduct]
  rw [h2] at h1
  have h4 : LinearMap.trace ℂ (hadronStates k) 1 = (Module.finrank ℂ (hadronStates k) : ℂ) :=
    trace_one_eq (V := hadronStates k)
  have h3 : (Module.finrank ℂ (hadronStates k) : ℂ) = B.length := by
    rw [← h4, h1]; push_cast; ring
  exact_mod_cast h3

/-- **A basis with nonnegative matrix elements**: for the pion operators, with the sign
`pionSign k a b`. -/
theorem PositiveTable.exists_nonneg_basis (h : PositiveTable k B t) :
    ∃ b : Module.Basis (Fin B.length) ℂ (hadronStates k), ∀ p ∈ pionLabels,
      IsNonneg (K := hadronStates k) b ((pionSign k p.1 p.2 : ℂ) • pionOn k p.1 p.2) := by
  let b := basisOfTopLeSpanOfCardEqFinrank h.vector h.span_eq_top (by
    rw [h.finrank_eq, Fintype.card_fin])
  have hb (i : Fin B.length) : b i = h.vector i := by
    simp only [b, coe_basisOfTopLeSpanOfCardEqFinrank]
  refine ⟨b, fun p hp i j ↦ ?_⟩
  have hcol := h.columns
  rw [checkColumns, List.all_eq_true] at hcol
  have h1 := List.all_eq_true.mp (hcol p hp) j (List.mem_range.mpr j.2)
  cases hw : column k B t p.1 p.2 j with
  | none => rw [hw] at h1; exact absurd h1 (by simp)
  | some w =>
    rw [hw] at h1
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1
    have h2 := pion_basisVector h.lines hw
    have key (w : List (ℕ × ℤ)) (hw : ∀ q ∈ w, 0 ≤ q.2 ∧ q.1 < B.length) (x : hadronStates k)
        (hx : (x : Fock) = combination (fun i ↦ toFock (basisVector B i)) w) :
        0 ≤ b.repr x i := by
      induction w generalizing x with
      | nil =>
        have : x = 0 := Subtype.ext (by rw [hx]; simp [combination])
        rw [this]; simp
      | cons q w ih =>
        have hq := hw q List.mem_cons_self
        have hx' : x = (q.2 : ℂ) • b ⟨q.1, hq.2⟩ + (x - (q.2 : ℂ) • b ⟨q.1, hq.2⟩) := by abel
        have h3 := ih (fun r hr ↦ hw r (List.mem_cons_of_mem _ hr))
          (x - (q.2 : ℂ) • b ⟨q.1, hq.2⟩) (by
            rw [Submodule.coe_sub, hx, Submodule.coe_smul, hb, combination, combination,
              List.map_cons, List.sum_cons]
            exact add_sub_cancel_left _ _)
        rw [hx', map_add, Finsupp.add_apply, map_smul, Finsupp.smul_apply, b.repr_self,
          Finsupp.single_apply]
        refine add_nonneg ?_ h3
        rw [smul_eq_mul]
        refine mul_nonneg (by exact_mod_cast hq.1) ?_
        split_ifs
        · exact zero_le_one
        · exact le_rfl
    refine key w (fun q hq ↦ h1 q hq) _ ?_
    rw [← h2, hb]
    rfl

/-- **The sign of a trace** of a product of pion operators. -/
theorem PositiveTable.trace_nonneg (h : PositiveTable k B t) {l : List (Fin 4 × Fin 4)}
    (hl : ∀ p ∈ l, p ∈ pionLabels) :
    0 ≤ ((l.map fun p ↦ pionSign k p.1 p.2).prod : ℂ) *
      LinearMap.trace ℂ _ (pionProduct k l) := by
  obtain ⟨b, hb⟩ := h.exists_nonneg_basis
  have key : IsNonneg (K := hadronStates k) b (((l.map fun p ↦ pionSign k p.1 p.2).prod : ℂ) •
      pionProduct k l) := by
    clear h
    induction l with
    | nil => simpa [pionProduct] using isNonneg_one (K := hadronStates k) b
    | cons p l ih =>
      have h1 := (hb p (hl p List.mem_cons_self)).mul
        (ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq))
      have h2 : pionProduct k (p :: l) = pionOn k p.1 p.2 * pionProduct k l := by
        simp [pionProduct]
      rw [h2, List.map_cons, List.prod_cons]
      rw [smul_mul_smul_comm] at h1
      push_cast at h1 ⊢
      exact h1
  have h3 := key.trace
  rwa [map_smul, smul_eq_mul] at h3

end Basis

/-! ### The tables pass the checks -/

theorem positiveTable_zero : PositiveTable 0 basisZero tableZero where
  singlet := isSinglet_zero
  states := by decide +kernel
  basis_mem := by decide +kernel
  lines := by decide +kernel
  indices := by decide +kernel
  columns := by decide +kernel
  dimension := by decide +kernel

theorem positiveTable_one : PositiveTable 1 basisOne tableOne where
  singlet := isSinglet_one
  states := by decide +kernel
  basis_mem := by decide +kernel
  lines := by decide +kernel
  indices := by decide +kernel
  columns := by decide +kernel
  dimension := by decide +kernel

theorem positiveTable_two : PositiveTable 2 basisTwo tableTwo where
  singlet := isSinglet_two
  states := by decide +kernel
  basis_mem := by decide +kernel
  lines := by decide +kernel
  indices := by decide +kernel
  columns := by decide +kernel
  dimension := by decide +kernel

theorem positiveTable_three : PositiveTable 3 basisThree tableThree where
  singlet := isSinglet_three
  states := by decide +kernel
  basis_mem := by decide +kernel
  lines := by decide +kernel
  indices := by decide +kernel
  columns := by decide +kernel
  dimension := by decide +kernel

theorem positiveTable_four : PositiveTable 4 basisFour tableFour where
  singlet := isSinglet_four
  states := by decide +kernel
  basis_mem := by decide +kernel
  lines := by decide +kernel
  indices := by decide +kernel
  columns := by decide +kernel
  dimension := by decide +kernel

/-- The sign of a trace of pion operators, for every baryon number. -/
theorem trace_sign (k : Fin 5) {l : List (Fin 4 × Fin 4)} (hl : ∀ p ∈ l, p ∈ pionLabels) :
    0 ≤ ((l.map fun p ↦ pionSign k p.1 p.2).prod : ℂ) *
      LinearMap.trace ℂ _ (pionProduct k l) := by
  fin_cases k
  · exact positiveTable_zero.trace_nonneg hl
  · exact positiveTable_one.trace_nonneg hl
  · exact positiveTable_two.trace_nonneg hl
  · exact positiveTable_three.trace_nonneg hl
  · exact positiveTable_four.trace_nonneg hl

/-! ### The sign of the weights -/

section Weights

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An exchange of a pion between two different sites: one label is primed and one is not. -/
def Exchange.IsPion (e : Exchange V) : Prop :=
  e.source ≠ e.target ∧ (e.a, e.b) ∈ pionLabels

/-- Whether an exchange carries the pion with the labels `u, d'`. -/
def Exchange.isCrossed (e : Exchange V) : Bool :=
  decide ((e.a = 0 ∧ e.b = 3) ∨ (e.a = 3 ∧ e.b = 0))

/-- The number of ends of exchanges of the pion with the labels `u, d'` at sites whose baryon number
is not zero. -/
def crossedAtBaryons (k : V → Fin 5) (l : List (Exchange V)) : ℕ :=
  (l.map fun e ↦ if e.isCrossed then
    (if k e.source = 2 then 0 else 1) + (if k e.target = 2 then 0 else 1) else 0).sum

theorem pionLabels_swap : ∀ p ∈ pionLabels, (p.2, p.1) ∈ pionLabels := by decide

omit [Fintype V] in
theorem localOperators_mem {l : List (Exchange V)} (hl : ∀ e ∈ l, e.IsPion) (x : V) :
    ∀ p ∈ localOperators l x, p ∈ pionLabels := by
  intro p hp
  obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp hp
  have h1 := (hl e he).2
  split_ifs at hpe
  · rw [List.mem_singleton.mp hpe]; exact h1
  · rw [List.mem_singleton.mp hpe]; exact pionLabels_swap _ h1
  · simp at hpe

theorem prod_pionSign (k : V → Fin 5) {l : List (Exchange V)} (hl : ∀ e ∈ l, e.IsPion) :
    ∏ x, ((localOperators l x).map fun p ↦ pionSign (k x) p.1 p.2).prod =
      (-1) ^ crossedAtBaryons k l := by
  induction l with
  | nil => simp [localOperators, crossedAtBaryons]
  | cons e l ih =>
    have hne := (hl e List.mem_cons_self).1
    have h1 (x : V) : ((localOperators (e :: l) x).map fun p ↦ pionSign (k x) p.1 p.2).prod =
        ((if x = e.source then pionSign (k e.source) e.a e.b else 1) *
          (if x = e.target then pionSign (k e.target) e.b e.a else 1)) *
          ((localOperators l x).map fun p ↦ pionSign (k x) p.1 p.2).prod := by
      rw [localOperators, List.flatMap_cons, List.map_append, List.prod_append]
      congr 1
      by_cases hs : e.source = x
      · subst hs; simp [hne]
      · by_cases ht : e.target = x
        · subst ht; simp [Ne.symm hne, hne]
        · simp [hs, ht, Ne.symm hs, Ne.symm ht]
    simp only [h1, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
    rw [ih fun e he ↦ hl e (List.mem_cons_of_mem _ he)]
    rw [crossedAtBaryons, crossedAtBaryons, List.map_cons, List.sum_cons, pow_add]
    congr 1
    have h2 (y : Fin 5) : ((y : ℕ) = 2) ↔ y = 2 := by rw [Fin.ext_iff]; rfl
    by_cases hc : (e.a = 0 ∧ e.b = 3) ∨ (e.a = 3 ∧ e.b = 0)
    · have hc' : (e.b = 0 ∧ e.a = 3) ∨ (e.b = 3 ∧ e.a = 0) := by tauto
      simp only [pionSign, h2, hc, hc', and_true, Exchange.isCrossed, decide_true, ite_true]
      split_ifs <;> norm_num
    · have hc' : ¬((e.b = 0 ∧ e.a = 3) ∨ (e.b = 3 ∧ e.a = 0)) := by tauto
      simp [pionSign, hc, hc', Exchange.isCrossed]

/-- **The sign of every weight.** For any finite set of sites, any baryon numbers and any list of
pion exchanges between different sites, the weight times `(-1)^n` is nonnegative, where `n` is the
number of ends of exchanges of the pion with the labels `u, d'` at sites with baryon number
different from zero. -/
theorem sign_mul_weight_nonneg (k : V → Fin 5) {l : List (Exchange V)}
    (hl : ∀ e ∈ l, e.IsPion) :
    0 ≤ (-1 : ℂ) ^ crossedAtBaryons k l * weight (fun x ↦ k x) l := by
  have h1 : (-1 : ℂ) ^ crossedAtBaryons k l * weight (fun x ↦ k x) l =
      (3 : ℂ)⁻¹ ^ l.length * ∏ x, (((localOperators l x).map fun p ↦
        pionSign (k x) p.1 p.2).prod : ℂ) *
          LinearMap.trace ℂ _ (pionProduct (k x) (localOperators l x)) := by
    have h2 := congrArg (Int.cast : ℤ → ℂ) (prod_pionSign k hl)
    push_cast at h2
    rw [prod_mul_distrib, weight, ← h2]
    push_cast
    ring
  rw [h1]
  refine mul_nonneg ?_ (prod_nonneg fun x _ ↦ trace_sign (k x) (localOperators_mem hl x))
  exact pow_nonneg (by positivity) _

/-- **Without baryons all weights are nonnegative**, on any finite set of sites. -/
theorem weight_nonneg_of_neutral {l : List (Exchange V)} (hl : ∀ e ∈ l, e.IsPion) :
    0 ≤ weight (fun _ : V ↦ 2) l := by
  have h := sign_mul_weight_nonneg (fun _ : V ↦ 2) hl
  have h1 : crossedAtBaryons (fun _ : V ↦ (2 : Fin 5)) l = 0 := by simp [crossedAtBaryons]
  rw [h1, pow_zero, one_mul] at h
  exact h

end Weights

end LGT.StrongCoupling
