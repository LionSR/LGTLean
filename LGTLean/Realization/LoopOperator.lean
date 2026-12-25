/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SiteAction

/-!
# Wilson loops on infinitely many links

The states of a link are a vector space `M` with the basis `b`, and the link variable is an
`n × n` matrix `U` of operators of `M`, with the inverse `U'`, whose entries are the adjoints:
`U'_{ji} = (U_{ij})†`. The set `𝔼` of links may be infinite. A closed path is given by the list of
its steps `(e, s)`, `s = true` for a link followed backwards, as in `LGT.Lattice.Path.steps`.

* `LGT.IsUnitaryLink b f U U'`: the link variable is unitary, and its entries raise the height `f`
  of the basis vectors by at most one.
* `LGT.loopMatrix U U' l`: the product of the link variables along the path, and
  `LGT.loopMatrixRev` its inverse.
* `LGT.loopOperator U U' β l`: the bounded operator `β tr W + β̄ tr W†` of a path on the
  configurations of all links. It is self-adjoint, has norm at most `2 n |β|`, belongs to the
  operators of the links of the path, and raises the height of every link by at most one if the path
  visits no link twice.
-/

open ManyBody Matrix
open scoped lp

noncomputable section

namespace LGT

variable {𝔼 κ M n : Type*} [DecidableEq 𝔼] [AddCommGroup M] [Module ℂ M] [Fintype n]
  [DecidableEq n] {b : Module.Basis κ ℂ M} {f : κ → ℕ} {U U' : Matrix n n (Module.End ℂ M)}

variable (b f U U') in
/-- **A unitary link variable** `U` with the inverse `U'`: the entries of `U'` are the adjoints of
those of `U`, and the entries of both raise the height `f` by at most one. -/
structure IsUnitaryLink : Prop where
  /-- The entries of the inverse are the adjoints. -/
  isAdjoint : ∀ i j, IsAdjoint b (U i j) (U' j i)
  /-- The right inverse. -/
  mul_inv : U * U' = 1
  /-- The left inverse. -/
  inv_mul : U' * U = 1
  /-- The link variable raises the height by at most one. -/
  raisesBy : ∀ i j, RaisesBy b f 1 (U i j)
  /-- The inverse raises the height by at most one. -/
  raisesBy_inv : ∀ i j, RaisesBy b f 1 (U' i j)

variable (b U U') in
/-- The link variable of a step, on the configurations of all links. -/
def stepMatrix (s : 𝔼 × Bool) : Matrix n n (Module.End ℂ ((𝔼 → κ) →₀ ℂ)) :=
  (siteAction b s.1).mapMatrix (if s.2 then U' else U)

variable (b U U') in
/-- **The parallel transport along a path**, the product of the link variables of its steps. -/
def loopMatrix (l : List (𝔼 × Bool)) : Matrix n n (Module.End ℂ ((𝔼 → κ) →₀ ℂ)) :=
  (l.map (stepMatrix b U U')).prod

variable (b U U') in
/-- The parallel transport along the reversed path. -/
def loopMatrixRev (l : List (𝔼 × Bool)) : Matrix n n (Module.End ℂ ((𝔼 → κ) →₀ ℂ)) :=
  (l.reverse.map (stepMatrix b U' U)).prod

theorem loopMatrix_cons (s : 𝔼 × Bool) (l : List (𝔼 × Bool)) :
    loopMatrix b U U' (s :: l) = stepMatrix b U U' s * loopMatrix b U U' l := by
  rw [loopMatrix, List.map_cons, List.prod_cons, loopMatrix]

theorem loopMatrixRev_cons (s : 𝔼 × Bool) (l : List (𝔼 × Bool)) :
    loopMatrixRev b U U' (s :: l) = loopMatrixRev b U U' l * stepMatrix b U' U s := by
  rw [loopMatrixRev, List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, loopMatrixRev]

variable (b U U') in
/-- **The magnetic term of a path**, `β tr W + β̄ tr W†`. -/
def loopTerm (β : ℂ) (l : List (𝔼 × Bool)) : Module.End ℂ ((𝔼 → κ) →₀ ℂ) :=
  β • (loopMatrix b U U' l).trace + star β • (loopMatrixRev b U U' l).trace

variable (b U U') in
/-- **The magnetic term of a path as a bounded operator** of the configurations of all links. -/
def loopOperator (β : ℂ) (l : List (𝔼 × Bool)) : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  extendL2 (configBasisL2 𝔼 κ) (loopTerm b U U' β l)

/-- The links of a path. -/
def loopLinks (l : List (𝔼 × Bool)) : Finset 𝔼 := (l.map Prod.fst).toFinset

theorem mem_loopLinks {l : List (𝔼 × Bool)} {x : 𝔼} : x ∈ loopLinks l ↔ ∃ s ∈ l, s.1 = x := by
  simp [loopLinks]

theorem card_loopLinks_le (l : List (𝔼 × Bool)) : (loopLinks l).card ≤ l.length :=
  (List.toFinset_card_le _).trans_eq (List.length_map _)

namespace IsUnitaryLink

variable (h : IsUnitaryLink b f U U')
include h

theorem isAdjoint_stepMatrix (s : 𝔼 × Bool) (i j : n) :
    IsAdjoint (configBasisL2 𝔼 κ) (stepMatrix b U U' s i j) (stepMatrix b U' U s j i) := by
  refine (isFactorAction_siteAction b s.1).isAdjoint ?_
  rcases s with ⟨e, _ | _⟩
  · exact h.isAdjoint i j
  · exact (h.isAdjoint j i).symm

theorem stepMatrix_mul (s : 𝔼 × Bool) : stepMatrix b U' U s * stepMatrix b U U' s = 1 := by
  rw [stepMatrix, stepMatrix, ← map_mul]
  rcases s with ⟨e, _ | _⟩
  · exact (congrArg _ h.inv_mul).trans (map_one _)
  · exact (congrArg _ h.mul_inv).trans (map_one _)

theorem raisesBy_stepMatrix (s : 𝔼 × Bool) (i j : n) :
    RaisesBy (configBasisL2 𝔼 κ) (fun k ↦ f (k s.1)) 1 (stepMatrix b U U' s i j) := by
  refine (isFactorAction_siteAction b s.1).raisesBy ?_
  rcases s with ⟨e, _ | _⟩
  · exact h.raisesBy i j
  · exact h.raisesBy_inv i j

omit h in
theorem raisesBy_stepMatrix_zero {s : 𝔼 × Bool} {x : 𝔼} (hx : s.1 ≠ x) (i j : n) :
    RaisesBy (configBasisL2 𝔼 κ) (fun k ↦ f (k x)) 0 (stepMatrix b U U' s i j) :=
  (isFactorAction_siteAction b s.1).raisesBy_zero (f := fun k ↦ f (k x))
    (fun k m ↦ by rw [Function.update_of_ne hx.symm]) _

theorem isBoundedLocal_stepMatrix (s : 𝔼 × Bool) (i j : n) :
    IsBoundedLocal {s.1} (stepMatrix (𝔼 := 𝔼) b U U' s i j) :=
  have h1 := isL2Bounded_entry (h.isAdjoint_stepMatrix s) (h.stepMatrix_mul s) i j
  ⟨1, zero_le_one, h1, extendL2_siteAction_mem s.1 h1⟩

theorem isAdjoint_loopMatrix (l : List (𝔼 × Bool)) : ∀ i j,
    IsAdjoint (configBasisL2 𝔼 κ) (loopMatrix b U U' l i j) (loopMatrixRev b U U' l j i) := by
  induction l with
  | nil =>
    intro i j
    change IsAdjoint _ ((1 : Matrix n n _) i j) ((1 : Matrix n n _) j i)
    by_cases hij : i = j
    · subst hij; rw [one_apply_eq]; exact fun _ _ ↦ rfl
    · rw [one_apply_ne hij, one_apply_ne (Ne.symm hij)]
      intro x y; simp
  | cons s l ih =>
    rw [loopMatrix_cons, loopMatrixRev_cons]
    exact IsAdjoint.matrix_mul (h.isAdjoint_stepMatrix s) ih

theorem loopMatrixRev_mul (l : List (𝔼 × Bool)) :
    loopMatrixRev b U U' l * loopMatrix b U U' l = 1 := by
  induction l with
  | nil => exact one_mul _
  | cons s l ih =>
    rw [loopMatrix_cons, loopMatrixRev_cons, mul_assoc, ← mul_assoc _ _ (loopMatrix b U U' l),
      h.stepMatrix_mul, one_mul, ih]

theorem isBoundedLocal_loopMatrix (l : List (𝔼 × Bool)) :
    ∀ i j, IsBoundedLocal (loopLinks l) (loopMatrix b U U' l i j) := by
  induction l with
  | nil =>
    intro i j
    change IsBoundedLocal _ ((1 : Matrix n n _) i j)
    by_cases hij : i = j
    · subst hij; rw [one_apply_eq]; exact .one
    · rw [one_apply_ne hij]; exact .zero
  | cons s l ih =>
    intro i j
    rw [loopMatrix_cons, Matrix.mul_apply]
    refine .sum _ fun k _ ↦ .mul ((h.isBoundedLocal_stepMatrix s i k).mono ?_) ((ih k j).mono ?_)
    · exact Finset.singleton_subset_iff.2 (mem_loopLinks.2 ⟨s, List.mem_cons_self, rfl⟩)
    · exact fun x hx ↦ let ⟨t, ht, e⟩ := mem_loopLinks.1 hx
        mem_loopLinks.2 ⟨t, List.mem_cons_of_mem _ ht, e⟩

omit h in
theorem raisesBy_sum {ι M' κ' : Type*} [AddCommGroup M'] [Module ℂ M'] {b' : Module.Basis κ' ℂ M'}
    {g : κ' → ℕ} {N : ℕ} (s : Finset ι) {A : ι → Module.End ℂ M'}
    (hA : ∀ i ∈ s, RaisesBy b' g N (A i)) : RaisesBy b' g N (∑ i ∈ s, A i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ RaisesBy.add) RaisesBy.zero hA

/-- The height of a link is raised by at most the number of times that the path visits it. -/
theorem raisesBy_loopMatrix (l : List (𝔼 × Bool)) (x : 𝔼) : ∀ i j,
    RaisesBy (configBasisL2 𝔼 κ) (fun k ↦ f (k x)) ((l.map Prod.fst).count x)
      (loopMatrix b U U' l i j) := by
  induction l with
  | nil =>
    intro i j
    change RaisesBy _ _ 0 ((1 : Matrix n n _) i j)
    by_cases hij : i = j
    · subst hij; rw [one_apply_eq]; exact .one
    · rw [one_apply_ne hij]; exact .zero
  | cons s l ih =>
    intro i j
    rw [loopMatrix_cons, Matrix.mul_apply, List.map_cons]
    refine raisesBy_sum _ fun k _ ↦ ?_
    by_cases hx : s.1 = x
    · subst hx
      rw [List.count_cons_self, add_comm]
      exact (h.raisesBy_stepMatrix s i k).mul (ih k j)
    · rw [List.count_cons_of_ne hx]
      exact (raisesBy_stepMatrix_zero hx i k).mul_zero_left (ih k j)

theorem symm : IsUnitaryLink b f U' U where
  isAdjoint i j := (h.isAdjoint j i).symm
  mul_inv := h.inv_mul
  inv_mul := h.mul_inv
  raisesBy := h.raisesBy_inv
  raisesBy_inv := h.raisesBy

omit h in
theorem loopMatrixRev_eq (l : List (𝔼 × Bool)) :
    loopMatrixRev b U U' l = loopMatrix b U' U l.reverse := rfl

theorem isL2Bounded_trace_loopMatrix (l : List (𝔼 × Bool)) :
    IsL2Bounded (configBasisL2 𝔼 κ) (loopMatrix b U U' l).trace (Fintype.card n) :=
  isL2Bounded_trace (h.isAdjoint_loopMatrix l) (h.loopMatrixRev_mul l)

theorem isL2Bounded_loopTerm (β : ℂ) (l : List (𝔼 × Bool)) :
    IsL2Bounded (configBasisL2 𝔼 κ) (loopTerm b U U' β l) (2 * Fintype.card n * ‖β‖) := by
  have h1 := (h.isL2Bounded_trace_loopMatrix l).smul β
  have h2 := (h.symm.isL2Bounded_trace_loopMatrix l.reverse).smul (star β)
  refine (h1.add h2).mono (le_of_eq ?_)
  rw [norm_star]
  ring

theorem isAdjoint_loopTerm (β : ℂ) (l : List (𝔼 × Bool)) :
    IsAdjoint (configBasisL2 𝔼 κ) (loopTerm b U U' β l) (loopTerm b U U' β l) := by
  have h1 : IsAdjoint (configBasisL2 𝔼 κ) (loopMatrix b U U' l).trace
      (loopMatrixRev b U U' l).trace :=
    IsAdjoint.sum _ fun i _ ↦ h.isAdjoint_loopMatrix l i i
  have h2 := (h1.smul β).add (h1.symm.smul (star β))
  rw [star_star, add_comm (star β • _)] at h2
  exact h2

theorem isBoundedLocal_loopTerm (β : ℂ) (l : List (𝔼 × Bool)) :
    IsBoundedLocal (loopLinks l) (loopTerm b U U' β l) := by
  refine .add (.smul (.sum _ fun i _ ↦ h.isBoundedLocal_loopMatrix l i i) _)
    (.smul (.sum _ fun i _ ↦ ?_) _)
  have h1 := h.symm.isBoundedLocal_loopMatrix l.reverse i i
  rwa [loopLinks, List.map_reverse, List.toFinset_reverse] at h1

/-- **The magnetic term has norm at most `2 n |β|`.** -/
theorem norm_loopOperator_le (β : ℂ) (l : List (𝔼 × Bool)) :
    ‖loopOperator b U U' β l‖ ≤ 2 * Fintype.card n * ‖β‖ :=
  norm_extendL2_le (by positivity) (h.isL2Bounded_loopTerm β l)

/-- **The magnetic term is self-adjoint.** -/
theorem isSelfAdjoint_loopOperator (β : ℂ) (l : List (𝔼 × Bool)) :
    IsSelfAdjoint (loopOperator b U U' β l) :=
  adjoint_extendL2 (by positivity) (h.isL2Bounded_loopTerm β l) (h.isAdjoint_loopTerm β l)

/-- **The magnetic term is an operator of the links of the path.** -/
theorem loopOperator_mem (β : ℂ) (l : List (𝔼 × Bool)) :
    loopOperator b U U' β l ∈ (configNet 𝔼 κ).region (loopLinks l) :=
  let ⟨_, _, _, h1⟩ := h.isBoundedLocal_loopTerm β l
  h1

/-- **The magnetic term of a path that visits no link twice raises the height of every link by at
most one.** -/
theorem loopOperator_apply_mem {l : List (𝔼 × Bool)} (hl : (l.map Prod.fst).Nodup) (β : ℂ) (x : 𝔼)
    (N : ℕ) {ψ : ConfigL2 𝔼 κ} (hψ : ψ ∈ cutoffSpace fun k : 𝔼 → κ ↦ f (k x) ≤ N) :
    loopOperator b U U' β l ψ ∈ cutoffSpace fun k : 𝔼 → κ ↦ f (k x) ≤ N + 1 := by
  have hr : RaisesBy (configBasisL2 𝔼 κ) (fun k ↦ f (k x)) 1 (loopTerm b U U' β l) := by
    have h1 := List.nodup_iff_count_le_one.1 hl x
    refine .add (.smul (raisesBy_sum _ fun i _ ↦ (h.raisesBy_loopMatrix l x i i).mono h1) _)
      (.smul (raisesBy_sum _ fun i _ ↦ (h.symm.raisesBy_loopMatrix l.reverse x i i).mono ?_) _)
    rwa [List.map_reverse, List.count_reverse]
  exact extendL2_mem_cutoffSpace (h.isL2Bounded_loopTerm β l)
    (fun k hk j hj ↦ (hr k j hj).trans (Nat.add_le_add_right hk 1)) hψ

end IsUnitaryLink

end LGT

end
