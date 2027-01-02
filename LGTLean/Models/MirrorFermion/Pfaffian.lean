/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Pfaffians along a list

For a function `f` of two indices and a list `a₁, …, a_n` of indices the Pfaffian is defined by
the expansion along the first row,

  `Pf(a₁, …, a_n) = ∑_{j ≥ 2} (-1)^j f(a₁, a_j) Pf(a₂, …, â_j, …, a_n)`,  `Pf() = 1`.

For an antisymmetric `f` it is the integral of `exp(-½ ∑ θ_i f(i, j) θ_j)` over Grassmann
variables `θ`, up to a sign fixed by the order. The file proves the rules that are needed for the
Pfaffians of lattice fermions:

* `LGT.pfaffianList_append`: a product for two orthogonal families;
* `LGT.exists_pfaffianList_perm`: a permutation of the list changes the Pfaffian by a sign that does
  not depend on `f`;
* `LGT.pfaffianList_schur`: the elimination of a part of the variables;
* `LGT.pfaffianList_congruence`: `Pf (g A gᵀ) = det g · Pf A`;
* `LGT.exists_pfaffianList_bipartite`: for `A = [[0, B], [-Bᵀ, 0]]` the Pfaffian is a constant
  multiple of `det B`.

For the last four the Pfaffian is identified with the scalar part of a product of vectors in the
exterior algebra, deformed by the bilinear form (`CliffordAlgebra.changeForm`).

The file mentions no gauge theory and is to be moved to QICLean.
-/

noncomputable section

namespace LGT

open Finset

/-- **The Pfaffian of `f` along a list of indices**, by expansion along the first row. -/
def pfaffianList {R α : Type*} [CommRing R] (f : α → α → R) : List α → R
  | [] => 1
  | a :: l => ∑ j : Fin l.length, (-1) ^ (j : ℕ) * f a l[j] * pfaffianList f (l.eraseIdx j)
  termination_by l => l.length
  decreasing_by
    simp only [List.length_cons]
    exact (List.length_eraseIdx_le _ _).trans_lt (Nat.lt_succ_self _)

section Ring

variable {R α β : Type*} [CommRing R]

@[simp]
theorem pfaffianList_nil (f : α → α → R) : pfaffianList f [] = 1 := by
  rw [pfaffianList]

theorem pfaffianList_cons (f : α → α → R) (a : α) (l : List α) : pfaffianList f (a :: l) =
    ∑ j : Fin l.length, (-1) ^ (j : ℕ) * f a l[j] * pfaffianList f (l.eraseIdx j) := by
  rw [pfaffianList]

theorem pfaffianList_pair (f : α → α → R) (a b : α) : pfaffianList f [a, b] = f a b := by
  rw [pfaffianList_cons]
  simp

theorem pfaffianList_four (f : α → α → R) (a b c d : α) : pfaffianList f [a, b, c, d] =
    f a b * f c d - f a c * f b d + f a d * f b c := by
  rw [pfaffianList_cons]
  simp only [List.length_cons, List.length_nil, Fin.sum_univ_succ]
  simp [pfaffianList_pair]
  ring

theorem pfaffianList_map (f : β → β → R) (g : α → β) (l : List α) :
    pfaffianList f (l.map g) = pfaffianList (fun a b ↦ f (g a) (g b)) l := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.map_cons, pfaffianList_cons, pfaffianList_cons]
      refine Fintype.sum_equiv (finCongr (List.length_map g)) _ _ fun j ↦ ?_
      have h1 : (l.map g).eraseIdx j = (l.eraseIdx j).map g := List.eraseIdx_map g l j
      rw [h1, ih _ ?_ _ rfl]
      · simp
      · rw [← h]
        exact (List.length_eraseIdx_le _ _).trans_lt (Nat.lt_succ_self _)

/-- The Pfaffian depends only on the values of `f` on the list. -/
theorem pfaffianList_congr {f g : α → α → R} {l : List α}
    (h : ∀ a ∈ l, ∀ b ∈ l, f a b = g a b) : pfaffianList f l = pfaffianList g l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simp
    | cons a l =>
      rw [pfaffianList_cons, pfaffianList_cons]
      refine sum_congr rfl fun j _ ↦ ?_
      have hs : ∀ x ∈ l.eraseIdx j, x ∈ a :: l := fun x hx ↦
        List.mem_cons_of_mem _ (List.mem_of_mem_eraseIdx hx)
      have h1 : f a l[j] = g a l[j] :=
        h a List.mem_cons_self _ (List.mem_cons_of_mem _ (List.getElem_mem j.isLt))
      rw [h1, ih _ ?_ (fun x hx y hy ↦ h x (hs x hx) y (hs y hy)) rfl]
      rw [← hn]
      exact (List.length_eraseIdx_le _ _).trans_lt (Nat.lt_succ_self _)

/-- **The Pfaffian of two orthogonal families is the product.** -/
theorem pfaffianList_append (f : α → α → R) (l₁ l₂ : List α)
    (h : ∀ a ∈ l₁, ∀ b ∈ l₂, f a b = 0) :
    pfaffianList f (l₁ ++ l₂) = pfaffianList f l₁ * pfaffianList f l₂ := by
  induction hn : l₁.length using Nat.strong_induction_on generalizing l₁ with
  | _ n ih =>
    cases l₁ with
    | nil => simp
    | cons a l =>
      rw [List.cons_append, pfaffianList_cons, pfaffianList_cons, sum_mul,
        ← Equiv.sum_comp (finCongr (List.length_append (as := l) (bs := l₂)).symm),
        Fin.sum_univ_add]
      have h2 : ∀ j : Fin l₂.length, (-1 : R) ^ ((finCongr (List.length_append (as := l)
          (bs := l₂)).symm (Fin.natAdd l.length j) : Fin _) : ℕ) *
          f a (l ++ l₂)[(finCongr (List.length_append (as := l)
            (bs := l₂)).symm (Fin.natAdd l.length j) : Fin _)] *
          pfaffianList f ((l ++ l₂).eraseIdx (finCongr (List.length_append (as := l)
            (bs := l₂)).symm (Fin.natAdd l.length j) : Fin _)) = 0 := fun j ↦ by
        have : (l ++ l₂)[(finCongr (List.length_append (as := l)
            (bs := l₂)).symm (Fin.natAdd l.length j) : Fin _)] = l₂[j] := by
          simp
        have h3 : f a l₂[j] = 0 := h a List.mem_cons_self _ (List.getElem_mem j.isLt)
        rw [this, h3, mul_zero, zero_mul]
      rw [sum_congr rfl fun j _ ↦ h2 j, sum_const_zero, add_zero]
      refine sum_congr rfl fun j _ ↦ ?_
      have e1 : (l ++ l₂)[(finCongr (List.length_append (as := l)
          (bs := l₂)).symm (Fin.castAdd l₂.length j) : Fin _)] = l[j] := by
        simp
      have e2 : (l ++ l₂).eraseIdx (finCongr (List.length_append (as := l)
          (bs := l₂)).symm (Fin.castAdd l₂.length j) : Fin _) = l.eraseIdx j ++ l₂ := by
        simp [List.eraseIdx_append_of_lt_length]
      rw [e1, e2, ih _ ?_ _ (fun x hx ↦ h x (List.mem_cons_of_mem _
        (List.mem_of_mem_eraseIdx hx))) rfl]
      · simp [mul_assoc]
      · rw [← hn]
        exact (List.length_eraseIdx_le _ _).trans_lt (Nat.lt_succ_self _)

/-- The Pfaffian of orthogonal pairs. -/
theorem pfaffianList_flatMap_pair (f : α → α → R) (g g' : β → α) (l : List β) (hl : l.Nodup)
    (h : ∀ a b, a ≠ b → f (g a) (g b) = 0 ∧ f (g a) (g' b) = 0 ∧ f (g' a) (g b) = 0 ∧
      f (g' a) (g' b) = 0) :
    pfaffianList f (l.flatMap fun a ↦ [g a, g' a]) = (l.map fun a ↦ f (g a) (g' a)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, pfaffianList_append, pfaffianList_pair, ih hl.of_cons, List.map_cons,
      List.prod_cons]
    intro x hx y hy
    obtain ⟨b, hb, hy⟩ := List.mem_flatMap.1 hy
    have hab : a ≠ b := fun e ↦ (List.nodup_cons.1 hl).1 (e ▸ hb)
    obtain ⟨h1, h2, h3, h4⟩ := h a b hab
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> assumption

end Ring

/-- The Pfaffian is continuous in the entries. -/
theorem tendsto_pfaffianList {R α X : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    {F : Filter X} {f : X → α → α → R} {g : α → α → R}
    (h : ∀ a b, Filter.Tendsto (fun x ↦ f x a b) F (nhds (g a b))) (l : List α) :
    Filter.Tendsto (fun x ↦ pfaffianList (f x) l) F (nhds (pfaffianList g l)) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil => simpa using tendsto_const_nhds
    | cons a l =>
      simp only [pfaffianList_cons]
      refine tendsto_finsetSum _ fun j _ ↦ (tendsto_const_nhds.mul (h _ _)).mul (ih _ ?_ _ rfl)
      rw [← hn]
      exact (List.length_eraseIdx_le _ _).trans_lt (Nat.lt_succ_self _)

/-! ### The exterior algebra -/

section Exterior

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The product of a list of vectors in the exterior algebra. -/
def wedgeList (R : Type*) {V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (l : List V) :
    ExteriorAlgebra R V :=
  (l.map (ExteriorAlgebra.ι R)).prod

theorem wedgeList_cons (v : V) (l : List V) :
    wedgeList R (v :: l) = ExteriorAlgebra.ι R v * wedgeList R l := by
  rw [wedgeList, List.map_cons, List.prod_cons, wedgeList]

theorem wedgeList_append (l l' : List V) :
    wedgeList R (l ++ l') = wedgeList R l * wedgeList R l' := by
  rw [wedgeList, List.map_append, List.prod_append, wedgeList, wedgeList]

theorem contractLeft_wedgeList (d : Module.Dual R V) (l : List V) :
    CliffordAlgebra.contractLeft d (wedgeList R l) =
      ∑ j : Fin l.length, ((-1) ^ (j : ℕ) * d l[j]) • wedgeList R (l.eraseIdx j) := by
  induction l with
  | nil => simp [wedgeList]
  | cons v l ih =>
    have h1 := CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm R V)) (d := d) v
      (wedgeList R l)
    rw [wedgeList_cons]
    refine h1.trans ?_
    rw [ih, mul_sum]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    · simp
    · refine sum_congr rfl fun j _ ↦ ?_
      simp only [Fin.val_succ, List.eraseIdx_cons_succ, Fin.getElem_fin, List.getElem_cons_succ]
      rw [wedgeList_cons, mul_smul_comm, ← neg_smul, pow_succ]
      congr 1
      ring

private theorem altForm {B : LinearMap.BilinForm R V} (hB : B.IsAlt) :
    (-B).toQuadraticMap = (0 : QuadraticForm R V) - 0 := by
  ext v
  simp [hB v]

/-- **The Pfaffian as a scalar part**: the product of the vectors in the exterior algebra,
deformed by the bilinear form. -/
theorem pfaffianList_eq_changeForm {B : LinearMap.BilinForm R V} (hB : B.IsAlt) (l : List V) :
    pfaffianList (fun v w ↦ B v w) l =
      ExteriorAlgebra.algebraMapInv (CliffordAlgebra.changeForm (altForm hB) (wedgeList R l)) := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    cases l with
    | nil =>
      have : wedgeList R ([] : List V) = 1 := rfl
      rw [this, CliffordAlgebra.changeForm_one, map_one, pfaffianList_nil]
    | cons v l =>
      have h1 := CliffordAlgebra.changeForm_ι_mul (altForm hB) v (wedgeList R l)
      rw [wedgeList_cons, pfaffianList_cons]
      refine Eq.trans ?_ (congrArg ExteriorAlgebra.algebraMapInv h1).symm
      rw [map_sub, map_mul]
      have h2 : ExteriorAlgebra.algebraMapInv (CliffordAlgebra.ι (0 : QuadraticForm R V) v) =
          (0 : R) := by
        change ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι R v) = 0
        simp [ExteriorAlgebra.algebraMapInv]
      rw [h2, zero_mul, zero_sub, ← CliffordAlgebra.changeForm_contractLeft,
        contractLeft_wedgeList, map_sum, map_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, map_smul, ← ih _ ?_ _ rfl]
      · simp
      · rw [← hn]
        exact (List.length_eraseIdx_le _ _).trans_lt (Nat.lt_succ_self _)

theorem exists_wedgeList_perm {l l' : List V} (h : l.Perm l') :
    ∃ s : R, s * s = 1 ∧ wedgeList R l = s • wedgeList R l' := by
  induction h with
  | nil => exact ⟨1, by simp, by simp⟩
  | cons v _ ih =>
    obtain ⟨s, hs, h⟩ := ih
    exact ⟨s, hs, by rw [wedgeList_cons, h, wedgeList_cons, mul_smul_comm]⟩
  | swap v w l =>
    refine ⟨-1, by simp, ?_⟩
    rw [wedgeList_cons, wedgeList_cons, wedgeList_cons, wedgeList_cons, ← mul_assoc, ← mul_assoc,
      neg_one_smul, ← neg_mul]
    congr 1
    exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap w v)
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨s, hs, h⟩ := ih₁
    obtain ⟨s', hs', h'⟩ := ih₂
    exact ⟨s * s', by linear_combination (s' * s') * hs + hs', by rw [h, h', smul_smul]⟩

/-- A vector of the span of the list is annihilated by the product of the list. -/
theorem ι_mul_wedgeList_of_mem_span {l : List V} {w : V}
    (hw : w ∈ Submodule.span R {v | v ∈ l}) : ExteriorAlgebra.ι R w * wedgeList R l = 0 := by
  induction hw using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hv
    obtain ⟨c, -, hc⟩ := exists_wedgeList_perm (R := R)
      (List.perm_middle (a := v) (l₁ := s) (l₂ := t))
    rw [hc, wedgeList_cons, mul_smul_comm, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul,
      smul_zero]
  | zero => rw [map_zero, zero_mul]
  | add v w _ _ hv hw => rw [map_add, add_mul, hv, hw, add_zero]
  | smul c v _ hv => rw [map_smul, smul_mul_assoc, hv, smul_zero]

theorem ι_mul_wedgeList_mul (w : V) (l : List V) (x : ExteriorAlgebra R V)
    (h : ExteriorAlgebra.ι R w * x = 0) : ExteriorAlgebra.ι R w * (wedgeList R l * x) = 0 := by
  induction l with
  | nil => simpa [wedgeList] using h
  | cons v l ih =>
    have h1 := ExteriorAlgebra.ι_add_mul_swap (R := R) w v
    rw [wedgeList_cons, mul_assoc, ← mul_assoc, eq_neg_of_add_eq_zero_left h1, neg_mul, mul_assoc,
      ih, mul_zero, neg_zero]

/-- Adding vectors of the span of `l₁` to the vectors of `l₀` does not change the product. -/
theorem wedgeList_shift {α : Type*} (l₀ : List α) (l₁ : List V) (v w : α → V)
    (hw : ∀ a, w a ∈ Submodule.span R {u | u ∈ l₁}) :
    wedgeList R ((l₀.map fun a ↦ v a + w a) ++ l₁) = wedgeList R (l₀.map v ++ l₁) := by
  induction l₀ with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.cons_append, List.cons_append, wedgeList_cons,
      wedgeList_cons, ih, map_add, add_mul]
    have : ExteriorAlgebra.ι R (w a) * wedgeList R (l.map v ++ l₁) = 0 := by
      rw [wedgeList_append]
      exact ι_mul_wedgeList_mul _ _ _ (ι_mul_wedgeList_of_mem_span (hw a))
    rw [this, add_zero]

end Exterior

/-! ### Pfaffians of matrices -/

section Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

private theorem toBilin_isAlt {A : Matrix n n R} (hA : A.transpose = -A) (h0 : ∀ i, A i i = 0) :
    (Matrix.toBilin' A).IsAlt := fun v ↦ by
  classical
  rw [Matrix.toBilin'_apply]
  rw [← sum_product']
  refine sum_involution (fun p _ ↦ (p.2, p.1)) (fun p _ ↦ ?_) (fun p _ hp e ↦ ?_)
    (fun p _ ↦ mem_product.2 ⟨mem_univ _, mem_univ _⟩) fun p _ ↦ rfl
  · have : A p.2 p.1 = -A p.1 p.2 := congrFun (congrFun hA p.1) p.2
    simp only [this]
    ring
  · have : p.2 = p.1 := congrArg Prod.fst e
    refine hp ?_
    rw [this, h0]
    ring

private theorem pfaffianList_eq_toBilin (A : Matrix n n R) (l : List n) : pfaffianList A l =
    pfaffianList (fun v w ↦ Matrix.toBilin' A v w) (l.map fun i ↦ Pi.single i 1) := by
  rw [pfaffianList_map]
  exact pfaffianList_congr fun a _ b _ ↦ (Matrix.toBilin'_single A a b).symm

/-- **A permutation of the list multiplies the Pfaffians of all antisymmetric matrices by the same
sign.** -/
theorem exists_pfaffianList_perm {l l' : List n} (h : l.Perm l') :
    ∃ s : R, s * s = 1 ∧ ∀ A : Matrix n n R, A.transpose = -A → (∀ i, A i i = 0) →
      pfaffianList A l = s * pfaffianList A l' := by
  obtain ⟨s, hs, hw⟩ := exists_wedgeList_perm (R := R)
    (h.map fun i ↦ (Pi.single i 1 : n → R))
  refine ⟨s, hs, fun A hA h0 ↦ ?_⟩
  rw [pfaffianList_eq_toBilin, pfaffianList_eq_toBilin,
    pfaffianList_eq_changeForm (toBilin_isAlt hA h0), pfaffianList_eq_changeForm
      (toBilin_isAlt hA h0), hw, map_smul, map_smul, smul_eq_mul]

/-- **Elimination of variables.** Let `l₁` be a list of indices and `c` coefficients such that the
vectors `e_a + ∑_{j ∈ l₁} c_{aj} e_j` are orthogonal to `e_j`, `j ∈ l₁`. Then the Pfaffian is that
of the Schur complement times that of `l₁`. -/
theorem pfaffianList_schur {m p : Type*} [Fintype p] {A : Matrix n n R} (hA : A.transpose = -A)
    (h0 : ∀ i, A i i = 0) (u : m → n) (w : p → n) (l₀ : List m) (l₁ : List n)
    (hl : ∀ j, w j ∈ l₁) (hl' : ∀ i ∈ l₁, ∃ j, w j = i) (c : Matrix m p R)
    (hc : ∀ a j, A (u a) (w j) + ∑ i, c a i * A (w i) (w j) = 0) :
    pfaffianList A (l₀.map u ++ l₁) =
      pfaffianList (fun a b ↦ A (u a) (u b) + ∑ i, c a i * A (w i) (u b)) l₀ *
        pfaffianList A l₁ := by
  have hB := toBilin_isAlt hA h0
  let e : n → n → R := fun i ↦ Pi.single i 1
  let v : m → n → R := fun a ↦ ∑ i, c a i • e (w i)
  have hv : ∀ a, v a ∈ Submodule.span R {x | x ∈ l₁.map e} := fun a ↦
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (List.mem_map_of_mem (hl i)))
  have hs := wedgeList_shift l₀ (l₁.map e) (fun a ↦ e (u a)) v hv
  have he : ∀ i j, Matrix.toBilin' A (e i) (e j) = A i j := Matrix.toBilin'_single A
  have hl1 : ∀ a j, Matrix.toBilin' A (e (u a) + v a) (e j) =
      A (u a) j + ∑ i, c a i * A (w i) j := fun a j ↦ by
    simp only [v, map_add, map_sum, map_smul, LinearMap.add_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, he, smul_eq_mul]
  have hl2 : ∀ a, ∀ i ∈ l₁, Matrix.toBilin' A (e (u a) + v a) (e i) = 0 := fun a i hi ↦ by
    obtain ⟨j, rfl⟩ := hl' i hi
    rw [hl1, hc]
  have h1 : pfaffianList A (l₀.map u ++ l₁) = pfaffianList (fun x y ↦ Matrix.toBilin' A x y)
      ((l₀.map fun a ↦ e (u a) + v a) ++ l₁.map e) := by
    rw [pfaffianList_eq_toBilin, List.map_append, List.map_map, pfaffianList_eq_changeForm hB,
      pfaffianList_eq_changeForm hB, hs]
    rfl
  rw [h1, pfaffianList_append, ← pfaffianList_eq_toBilin, pfaffianList_map]
  · congr 1
    refine pfaffianList_congr fun a _ b _ ↦ ?_
    have h2 : Matrix.toBilin' A (e (u a) + v a) (v b) = 0 := by
      simp only [v, map_sum, map_smul]
      exact sum_eq_zero fun i _ ↦ by
        have := hl2 a (w i) (hl i)
        simp only [v] at this
        rw [this, smul_zero]
    rw [map_add, h2, add_zero, hl1]
  · intro x hx y hy
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    exact hl2 a i hi

/-- The product of the rows of a matrix is its determinant times the product of the basis. -/
private theorem wedgeList_rows (g : Matrix n n R) {l : List n} (hn : l.Nodup)
    (hall : ∀ i, i ∈ l) : wedgeList R (l.map fun i ↦ g i) =
      g.det • wedgeList R (l.map fun i ↦ (Pi.single i 1 : n → R)) := by
  let e : Fin l.length ≃ n := hn.getEquivOfForallMemList l hall
  let F : (n → R) [⋀^n] → ₗ[R] ExteriorAlgebra R (n → R) :=
    (ExteriorAlgebra.ιMulti R l.length).domDomCongr e
  have hF : ∀ v : n → n → R, F v = wedgeList R (l.map v) := fun v ↦ by
    change ExteriorAlgebra.ιMulti R l.length (fun i ↦ v (e i)) = _
    rw [ExteriorAlgebra.ιMulti_apply, wedgeList, List.map_map]
    congr 1
    refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
    simp [e]
  let G : (n → R) [⋀^n] → ₗ[R] ExteriorAlgebra R (n → R) :=
    (LinearMap.toSpanSingleton R _ (F fun i ↦ Pi.single i 1)).compAlternatingMap
      Matrix.detRowAlternating
  have hFG : F = G := by
    refine Module.Basis.ext_alternating (Pi.basisFun R n) fun v hv ↦ ?_
    let σ : Equiv.Perm n := Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv)
    have h1 : (fun i ↦ Pi.basisFun R n (v i)) = (fun i ↦ (Pi.single i 1 : n → R)) ∘ σ := by
      funext i
      simp [σ]
    rw [h1, AlternatingMap.map_perm]
    have h2 : G ((fun i ↦ (Pi.single i 1 : n → R)) ∘ σ) =
        (Matrix.detRowAlternating ((fun i ↦ (Pi.single i 1 : n → R)) ∘ σ)) •
          F fun i ↦ Pi.single i 1 := rfl
    have h3 : (Matrix.detRowAlternating (R := R) fun i : n ↦ (Pi.single i 1 : n → R)) = 1 := by
      change Matrix.det (fun i : n ↦ (Pi.single i 1 : n → R)) = 1
      have : (fun i : n ↦ (Pi.single i 1 : n → R)) = (1 : Matrix n n R) := by
        funext i j
        simp [Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [this, Matrix.det_one]
    rw [h2, AlternatingMap.map_perm, h3]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [← hF, ← hF]
  exact (DFunLike.congr_fun hFG fun i ↦ g i).trans rfl

/-- **The Pfaffian of a congruent matrix**: `Pf (g A gᵀ) = det g · Pf A`. -/
theorem pfaffianList_congruence {A : Matrix n n R} (hA : A.transpose = -A) (h0 : ∀ i, A i i = 0)
    (g : Matrix n n R) {l : List n} (hn : l.Nodup) (hall : ∀ i, i ∈ l) :
    pfaffianList (g * A * g.transpose) l = g.det * pfaffianList A l := by
  have h1 : pfaffianList (g * A * g.transpose) l =
      pfaffianList (fun v w ↦ Matrix.toBilin' A v w) (l.map fun i ↦ g i) := by
    rw [pfaffianList_map]
    refine pfaffianList_congr fun a _ b _ ↦ ?_
    rw [Matrix.toBilin'_apply', Matrix.mul_mul_apply]
    rfl
  rw [h1, pfaffianList_eq_toBilin, pfaffianList_eq_changeForm (toBilin_isAlt hA h0),
    pfaffianList_eq_changeForm (toBilin_isAlt hA h0), wedgeList_rows g hn hall, map_smul, map_smul,
    smul_eq_mul]

/-- The Pfaffian of `[[0, 1], [-1, 0]]` is not zero. -/
theorem pfaffianList_symplectic_ne_zero {P : Type*} [Fintype P] [DecidableEq P] [Nontrivial R]
    (f : n ≃ P ⊕ P) {l : List n} (hn : l.Nodup) (hall : ∀ i, i ∈ l) :
    pfaffianList ((Matrix.fromBlocks 0 1 (-1) 0 : Matrix (P ⊕ P) (P ⊕ P) R).submatrix f f) l
      ≠ 0 := by
  classical
  let l' : List n := (Finset.univ : Finset P).toList.flatMap
    fun p ↦ [f.symm (.inl p), f.symm (.inr p)]
  have hl' : l'.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun p _ ↦ by simp, ?_⟩
    refine (Finset.nodup_toList (Finset.univ : Finset P)).imp fun {a b} hab ↦ ?_
    simp [Function.onFun, hab, List.disjoint_left]
  have hall' : ∀ i, i ∈ l' := fun i ↦ by
    refine List.mem_flatMap.2 ?_
    rcases h : f i with p | p
    · exact ⟨p, by simp, by simp [← h]⟩
    · exact ⟨p, by simp, by simp [← h]⟩
  obtain ⟨s, hs, h⟩ := exists_pfaffianList_perm (R := R)
    ((List.perm_ext_iff_of_nodup hn hl').2 fun i ↦ ⟨fun _ ↦ hall' i, fun _ ↦ hall i⟩)
  have h1 : (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (P ⊕ P) (P ⊕ P) R).transpose =
      -Matrix.fromBlocks 0 1 (-1) 0 := by
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
    simp
  rw [h _ (by rw [Matrix.transpose_submatrix, h1]; rfl) fun i ↦ by
    rcases h : f i with p | p <;> simp [h]]
  have h2 := pfaffianList_flatMap_pair
    ((Matrix.fromBlocks 0 1 (-1) 0 : Matrix (P ⊕ P) (P ⊕ P) R).submatrix f f)
    (fun p ↦ f.symm (.inl p)) (fun p ↦ f.symm (.inr p)) (Finset.univ : Finset P).toList
    (Finset.nodup_toList _) fun a b hab ↦ by simp [hab]
  rw [show pfaffianList _ l' = _ from h2]
  have h3 : ∀ p : P, ((Matrix.fromBlocks 0 1 (-1) 0 : Matrix (P ⊕ P) (P ⊕ P) R).submatrix f f)
      (f.symm (.inl p)) (f.symm (.inr p)) = 1 := fun p ↦ by simp
  simp only [h3, List.map_const', List.prod_replicate, one_pow, mul_one]
  intro h0
  rw [h0, zero_mul] at hs
  exact zero_ne_one hs

/-- **The Pfaffian of a bipartite matrix** `[[0, B], [-Bᵀ, 0]]` is `c · det B` with a constant
`c ≠ 0` that depends only on the order of the variables. -/
theorem exists_pfaffianList_bipartite {P : Type*} [Fintype P] [DecidableEq P] [Nontrivial R]
    (f : n ≃ P ⊕ P) {l : List n} (hn : l.Nodup) (hall : ∀ i, i ∈ l) :
    ∃ c : R, c ≠ 0 ∧ ∀ B : Matrix P P R, pfaffianList
      ((Matrix.fromBlocks 0 B (-B.transpose) 0).submatrix f f) l = c * B.det := by
  refine ⟨_, pfaffianList_symplectic_ne_zero f hn hall, fun B ↦ ?_⟩
  have h1 : (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (P ⊕ P) (P ⊕ P) R).transpose =
      -Matrix.fromBlocks 0 1 (-1) 0 := by
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
    simp
  let g : Matrix n n R := (Matrix.fromBlocks B 0 0 1).submatrix f f
  have h2 : (Matrix.fromBlocks 0 B (-B.transpose) 0).submatrix f f =
      g * (Matrix.fromBlocks 0 1 (-1) 0 : Matrix (P ⊕ P) (P ⊕ P) R).submatrix f f *
        g.transpose := by
    simp only [g]
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  have h3 : g.det = B.det := by
    simp only [g]
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  rw [h2, pfaffianList_congruence (by rw [Matrix.transpose_submatrix, h1]; rfl) (fun i ↦ by
    rcases h : f i with p | p <;> simp [h]) g hn hall, h3, mul_comm]

end Matrix

end LGT

end
