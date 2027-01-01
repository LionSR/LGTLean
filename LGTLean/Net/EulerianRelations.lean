/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Elementary
import LGTLean.Net.PolygonCell
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Relations between valence bond states with one singlet at every vertex

Let the spins one half sit on the edges of a finite multigraph, loops and multiple edges allowed.
An orientation of the edges for which every vertex has exactly two incoming edges defines a state:
the product over the vertices of the singlet of the two incoming edges. If the graph is 4-regular,
these are the Eulerian orientations. For the square lattice they are the six-vertex configurations,
and the states are the coverings of the checkerboard lattice by one singlet on every crossed
plaquette, which span the space considered in arXiv:2607.15813v1.

These states are linearly dependent. There are signs `ε S` such that for all numbers `α`, `β e`

`Σ_S ε S (α + Σ_e β e s_e(S)) |S⟩ = 0`,

where `s_e(S) = ±1` is the direction of the edge `e` in `S`
(`ManyBody.EulerianState.exists_sign_relation`). In particular the states are not linearly
independent as soon as there is one (`ManyBody.EulerianState.not_linearIndependent_ket`). The source
leaves open whether the number of independent states is "outright equal" to the number of six-vertex
configurations (`combined_RVB.tex`, line 284), and reports that the rank was slightly smaller for
small lattices (line 417).

## Proof

Consider the square matrix with a row for every edge and two columns for every vertex. The row of
`e` contains the spinor of `e` at one end, its negative at the other end, and zeros. The
determinant is linear in every row, so it is a sum over the orientations. If a vertex has at most
one incoming edge, the summand is zero; otherwise it is the product of the singlets, up to a sign.
The kernel of the matrix contains the two-dimensional space of the vectors that are constant on the
vertices, so the determinant is zero. It remains zero if in one row the sign is left out, since some
constant vector is orthogonal to the spinor in that row.

The file mentions no gauge theory and is to be moved to QICLean.

## Main results

* `ManyBody.EulerianState.exists_sign_relation`: the relations.
* `ManyBody.EulerianState.not_linearIndependent_ket`: the states are linearly dependent.
-/

open Finset

noncomputable section

namespace ManyBody.EulerianState

open LGT (complexSign)

open PolygonCell

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [LinearOrder E]

/-- **The orientations with two incoming edges at every vertex.** The edge `e` has the ends
`ends e true` and `ends e false`; the orientation `S` points to the end `ends e (S e)`. -/
def IsBalanced (ends : E → Bool → V) (S : E → Bool) : Prop :=
  ∀ v, #{e | ends e (S e) = v} = 2

/-- **The state of an orientation**, not normalized: the product over the vertices of the singlet
of the two incoming edges. For a balanced orientation the sum has one term. -/
def ket (ends : E → Bool → V) (S : E → Bool) (σ : E → Bool) : ℂ :=
  ∏ v, ∑ p : E × E with p.1 < p.2 ∧ ends p.1 (S p.1) = v ∧ ends p.2 (S p.2) = v,
    singlet (σ p.1) (σ p.2)

variable {ends : E → Bool → V} {S : E → Bool}

omit [Fintype V] in
/-- The two incoming edges at every vertex. -/
theorem IsBalanced.exists_equiv (hS : IsBalanced ends S) :
    ∃ φ : V × Bool ≃ E, (∀ v b, ends (φ (v, b)) (S (φ (v, b))) = v) ∧
      ∀ v, φ (v, false) < φ (v, true) := by
  have h (v : V) : ∃ e e', e < e' ∧ ({e | ends e (S e) = v} : Finset E) = {e, e'} := by
    obtain ⟨e, e', hne, h1⟩ := card_eq_two.mp (hS v)
    rcases lt_or_gt_of_ne hne with h2 | h2
    · exact ⟨e, e', h2, h1⟩
    · exact ⟨e', e, h2, by rw [h1, pair_comm]⟩
  choose a b hab h using h
  have h1 (v : V) (e : E) : ends e (S e) = v ↔ e = a v ∨ e = b v := by
    have := congrArg (e ∈ ·) (h v)
    simpa using this
  have ha (v : V) : ends (a v) (S (a v)) = v := (h1 v _).mpr (Or.inl rfl)
  have hb (v : V) : ends (b v) (S (b v)) = v := (h1 v _).mpr (Or.inr rfl)
  set g : V × Bool → E := fun x ↦ bif x.2 then b x.1 else a x.1 with hg
  have hend (x : V × Bool) : ends (g x) (S (g x)) = x.1 := by
    rcases x with ⟨v, i⟩
    cases i
    exacts [ha v, hb v]
  have hinj : Function.Injective g := by
    rintro ⟨v, i⟩ ⟨w, j⟩ hvw
    obtain rfl : v = w := (hend (v, i)).symm.trans
      ((congrArg (fun e ↦ ends e (S e)) hvw).trans (hend (w, j)))
    have h3 := (hab v).ne
    cases i <;> cases j
    exacts [rfl, absurd hvw h3, absurd hvw h3.symm, rfl]
  have hsurj : Function.Surjective g := fun e ↦ by
    rcases (h1 _ e).mp rfl with h2 | h2
    exacts [⟨(ends e (S e), false), h2.symm⟩, ⟨(ends e (S e), true), h2.symm⟩]
  exact ⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, fun v i ↦ hend (v, i), hab⟩

/-- The row of the edge `e` with the spinor at the end `b`. -/
def row (ends : E → Bool → V) (σ : E → Bool) (e : E) (b : Bool) (x : V × Bool) : ℂ :=
  if ends e b = x.1 ∧ σ e = x.2 then 1 else 0

/-- The determinant of the rows, for an order `κ` of the columns. -/
def rowDet (κ : E ≃ V × Bool) (r : E → V × Bool → ℂ) : ℂ :=
  Matrix.det (Matrix.of fun e e' ↦ r e (κ e'))

omit [DecidableEq V] in
theorem rowDet_eq_zero (κ : E ≃ V × Bool) (r : E → V × Bool → ℂ) (w : V × Bool → ℂ) (hw : w ≠ 0)
    (h : ∀ e, ∑ x, r e x * w x = 0) : rowDet κ r = 0 := by
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨w ∘ κ, fun h1 ↦ hw ?_, ?_⟩
  · funext x
    simpa using congrFun h1 (κ.symm x)
  · funext e
    rw [Pi.zero_apply, ← h e, ← κ.sum_comp]
    rfl

/-- A vertex with at most one incoming edge makes the determinant zero. -/
theorem rowDet_row_eq_zero (κ : E ≃ V × Bool) (hS : ¬ IsBalanced ends S) (σ : E → Bool) :
    rowDet κ (fun e ↦ row ends σ e (S e)) = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, #{e | ends e (S e) = v} < 2 := by
    by_contra h
    push Not at h
    apply hS
    have h1 : ∑ v : V, #{e | ends e (S e) = v} = ∑ _v : V, 2 := by
      rw [← card_eq_sum_card_fiberwise (f := fun e ↦ ends e (S e)) fun _ _ ↦ mem_univ _,
        sum_const, card_univ, card_univ, Fintype.card_congr κ, Fintype.card_prod, Fintype.card_bool,
        smul_eq_mul]
    exact fun v ↦ ((sum_eq_sum_iff_of_le fun v _ ↦ h v).mp h1.symm v (mem_univ v)).symm
  -- a spinor that is orthogonal to the one incoming spinor
  obtain ⟨b, hb⟩ : ∃ b, ∀ e, ends e (S e) = v → σ e ≠ b := by
    rcases (univ.filter fun e ↦ ends e (S e) = v).eq_empty_or_nonempty with h | ⟨e, he⟩
    · exact ⟨true, fun e he ↦ absurd he (filter_eq_empty_iff.mp h (mem_univ e))⟩
    · refine ⟨!σ e, fun e' he' ↦ ?_⟩
      have h1 := card_le_one.mp (Nat.lt_succ_iff.mp hv) e' (by simpa using he') e he
      simp [h1]
  refine rowDet_eq_zero κ _ (Pi.single (v, b) 1) (by simp) fun e ↦ ?_
  rw [sum_eq_single (v, b) (fun x _ hx ↦ by simp [Pi.single_eq_of_ne hx]) (by simp)]
  simp only [row, Pi.single_eq_same, mul_one, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
  exact hb e

theorem ket_eq_prod (φ : V × Bool ≃ E)
    (h1 : ∀ v b, ends (φ (v, b)) (S (φ (v, b))) = v) (h2 : ∀ v, φ (v, false) < φ (v, true))
    (σ : E → Bool) :
    ket ends S σ = ∏ v, singlet (σ (φ (v, false))) (σ (φ (v, true))) := by
  refine prod_congr rfl fun v _ ↦ ?_
  have h3 (e : E) (he : ends e (S e) = v) : e = φ (v, false) ∨ e = φ (v, true) := by
    obtain ⟨⟨w, b⟩, rfl⟩ := φ.surjective e
    rw [h1] at he
    subst he
    cases b <;> simp
  rw [sum_eq_single_of_mem (φ (v, false), φ (v, true)) (by simp [h1, h2])]
  rintro ⟨e, e'⟩ he hne
  obtain ⟨-, h4, h5, h6⟩ := mem_filter.mp he
  exfalso
  have := h2 v
  rcases h3 e h5 with rfl | rfl <;> rcases h3 e' h6 with rfl | rfl
  · exact lt_irrefl _ h4
  · exact hne rfl
  · exact lt_asymm h4 this
  · exact lt_irrefl _ h4

/-- The determinant of a balanced orientation is its state, up to a sign. -/
theorem exists_sign (κ : E ≃ V × Bool) (hS : IsBalanced ends S) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ σ, rowDet κ (fun e ↦ row ends σ e (S e)) = ε * ket ends S σ := by
  obtain ⟨φ, h1, h2⟩ := hS.exists_equiv
  refine ⟨((Equiv.Perm.sign (κ.trans φ) : ℤ) : ℂ), ?_, fun σ ↦ ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign (κ.trans φ)) with h | h <;> simp [h]
  · have h3 : (Matrix.of fun e e' ↦ row ends σ (κ.trans φ e) (S (κ.trans φ e)) (κ e')) =
        (Matrix.blockDiagonal fun v ↦ (Matrix.of fun b b' : Bool ↦
          if σ (φ (v, b)) = b' then (1 : ℂ) else 0)).submatrix
          (κ.trans (Equiv.prodComm V Bool)) (κ.trans (Equiv.prodComm V Bool)) := by
      ext e e'
      obtain ⟨⟨v, b⟩, hx⟩ : ∃ x, κ e = x := ⟨_, rfl⟩
      obtain ⟨⟨w, b'⟩, hx'⟩ : ∃ x, κ e' = x := ⟨_, rfl⟩
      simp only [Matrix.of_apply, Equiv.trans_apply, hx, hx', row, h1, Matrix.submatrix_apply,
        Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply]
      by_cases hvw : v = w <;> simp [hvw]
    have h4 := Matrix.det_permute (κ.trans φ) (Matrix.of fun e e' ↦ row ends σ e (S e) (κ e'))
    have h5 : ((Equiv.Perm.sign (κ.trans φ) : ℤ) : ℂ) *
        ((Equiv.Perm.sign (κ.trans φ) : ℤ) : ℂ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (κ.trans φ)) with h | h <;> simp [h]
    have h6 : Matrix.det (Matrix.of fun e e' ↦
        row ends σ (κ.trans φ e) (S (κ.trans φ e)) (κ e')) = ket ends S σ := by
      rw [h3, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal, ket_eq_prod φ h1 h2]
      refine prod_congr rfl fun v _ ↦ ?_
      rw [← Matrix.det_submatrix_equiv_self finTwoEquiv, Matrix.det_fin_two]
      have e0 : finTwoEquiv 0 = false := rfl
      have e1 : finTwoEquiv 1 = true := rfl
      simp only [Matrix.submatrix_apply, Matrix.of_apply, e0, e1]
      cases σ (φ (v, false)) <;> cases σ (φ (v, true)) <;> simp [singlet]
    rw [← h6]
    have h7 : Matrix.det (Matrix.of fun e e' ↦
        row ends σ (κ.trans φ e) (S (κ.trans φ e)) (κ e')) =
        ((Equiv.Perm.sign (κ.trans φ) : ℤ) : ℂ) * rowDet κ (fun e ↦ row ends σ e (S e)) := h4
    rw [h7, ← mul_assoc, h5, one_mul]

omit [Fintype V] in
/-- The expansion of the determinant in the orientations. -/
theorem rowDet_sum (κ : E ≃ V × Bool) (σ : E → Bool) (c : E → Bool → ℂ) :
    rowDet κ (fun e ↦ ∑ b, c e b • row ends σ e b) =
      ∑ S : E → Bool, (∏ e, c e (S e)) * rowDet κ (fun e ↦ row ends σ e (S e)) := by
  have h (r : E → V × Bool → ℂ) :
      rowDet κ r = (Matrix.detRowAlternating (R := ℂ)) fun e ↦ (r e) ∘ κ := rfl
  simp only [h]
  have h1 : (fun e ↦ (∑ b, c e b • row ends σ e b) ∘ κ) =
      fun e ↦ ∑ b, c e b • ((row ends σ e b) ∘ κ) := by
    funext e x
    simp
  rw [h1]
  have h2 := (Matrix.detRowAlternating (R := ℂ) (n := E)).toMultilinearMap.map_sum
    (fun e b ↦ c e b • ((row ends σ e b) ∘ κ))
  refine h2.trans (sum_congr rfl fun S _ ↦ ?_)
  exact (Matrix.detRowAlternating (R := ℂ) (n := E)).toMultilinearMap.map_smul_univ
    (fun e ↦ c e (S e)) fun e ↦ (row ends σ e (S e)) ∘ κ

/-- The two determinants that vanish: all signs, or all signs except one. -/
theorem rowDet_dir_eq_zero (κ : E ≃ V × Bool) [Nonempty V] (σ : E → Bool) (e₀ : E) (t : Bool) :
    rowDet κ (fun e ↦ ∑ b, (if t ∧ e = e₀ then 1 else complexSign b) • row ends σ e b) = 0 := by
  refine rowDet_eq_zero κ _ (fun x ↦ if x.2 = !σ e₀ then 1 else 0) (fun h ↦ ?_) fun e ↦ ?_
  · obtain ⟨v⟩ := ‹Nonempty V›
    simpa using congrFun h (v, !σ e₀)
  · have h1 (b : Bool) : ∑ x : V × Bool, row ends σ e b x * (if x.2 = !σ e₀ then 1 else 0) =
        if σ e = !σ e₀ then 1 else 0 := by
      rw [sum_eq_single (ends e b, σ e) (fun x _ hx ↦ ?_) (by simp)]
      · simp [row]
      · rw [row, ite_eq_right (fun h ↦ hx (Prod.ext h.1.symm h.2.symm)), zero_mul]
    simp only [Fintype.sum_bool, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      sum_add_distrib, ← mul_sum, h1]
    by_cases h2 : e = e₀
    · simp [h2]
    · simp only [h2, complexSign]
      split_ifs <;> simp_all

open Classical in
/-- **The relations between the states of the balanced orientations.** There are signs `ε S` such
that the affine functions of the directions of the edges, multiplied by them, are relations. -/
theorem exists_sign_relation [Nonempty V] (ends : E → Bool → V) :
    ∃ ε : (E → Bool) → ℂ, (∀ S, ε S = 1 ∨ ε S = -1) ∧ ∀ (α : ℂ) (β : E → ℂ),
      ∑ S with IsBalanced ends S, (ε S * (α + ∑ e, β e * complexSign (S e))) • ket ends S = 0 := by
  by_cases hex : ∃ S, IsBalanced ends S
  swap
  · refine ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun α β ↦ sum_eq_zero fun S hS ↦ ?_⟩
    exact absurd ⟨S, (mem_filter.mp hS).2⟩ hex
  obtain ⟨S₀, hS₀⟩ := hex
  obtain ⟨φ, -, -⟩ := hS₀.exists_equiv
  set κ := φ.symm
  have h (S : E → Bool) : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ (IsBalanced ends S → ∀ σ,
      rowDet κ (fun e ↦ row ends σ e (S e)) = ε * ket ends S σ) := by
    by_cases hS : IsBalanced ends S
    · obtain ⟨ε, h1, h2⟩ := exists_sign κ hS
      exact ⟨ε, h1, fun _ ↦ h2⟩
    · exact ⟨1, Or.inl rfl, fun h ↦ absurd h hS⟩
  choose ε hε h using h
  have hd (b : Bool) : complexSign b * complexSign b = 1 := by cases b <;> simp [complexSign]
  have hd' (S : E → Bool) : ∏ e, complexSign (S e) = 1 ∨ ∏ e, complexSign (S e) = -1 := by
    refine prod_induction _ (fun x : ℂ ↦ x = 1 ∨ x = -1) ?_ (Or.inl rfl) fun e _ ↦ ?_
    · rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp
    · cases S e <;> simp [complexSign]
  -- the coefficients of the two determinants
  have key (σ : E → Bool) (c : E → Bool → ℂ)
      (hc : rowDet κ (fun e ↦ ∑ b, c e b • row ends σ e b) = 0) :
      ∑ S with IsBalanced ends S, (∏ e, c e (S e)) * (ε S * ket ends S σ) = 0 := by
    rw [rowDet_sum] at hc
    rw [← hc, sum_filter]
    refine sum_congr rfl fun S _ ↦ ?_
    split_ifs with hS
    · rw [h S hS σ]
    · rw [rowDet_row_eq_zero κ hS, mul_zero]
  refine ⟨fun S ↦ (∏ e, complexSign (S e)) * ε S, fun S ↦ ?_, fun α β ↦ ?_⟩
  · rcases hd' S with h1 | h1 <;> rcases hε S with h2 | h2 <;> simp [h1, h2]
  funext σ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have k0 := key σ (fun _ b ↦ complexSign b) (by
    by_cases hE : Nonempty E
    · simpa using rowDet_dir_eq_zero (ends := ends) κ σ hE.some false
    · obtain ⟨v⟩ := ‹Nonempty V›
      exact absurd ⟨φ (v, true)⟩ hE)
  have k1 (e₀ : E) : ∑ S with IsBalanced ends S,
      ((∏ e, complexSign (S e)) * complexSign (S e₀)) * (ε S * ket ends S σ) = 0 := by
    rw [← key σ (fun e b ↦ if e = e₀ then 1 else complexSign b)
      (by simpa using rowDet_dir_eq_zero (ends := ends) κ σ e₀ true)]
    refine sum_congr rfl fun S _ ↦ ?_
    congr 1
    rw [← mul_prod_erase univ _ (mem_univ e₀), mul_right_comm, hd, one_mul,
      ← mul_prod_erase univ (fun e ↦ if e = e₀ then 1 else complexSign (S e)) (mem_univ e₀)]
    simp only [ite_true, one_mul]
    exact prod_congr rfl fun e he ↦ by rw [ite_eq_right (mem_erase.mp he).1]
  calc _ = α * ∑ S with IsBalanced ends S, (∏ e, complexSign (S e)) * (ε S * ket ends S σ) +
        ∑ e₀, β e₀ * ∑ S with IsBalanced ends S,
          ((∏ e, complexSign (S e)) * complexSign (S e₀)) * (ε S * ket ends S σ) := by
        simp only [mul_sum]
        rw [sum_comm, ← sum_add_distrib]
        refine sum_congr rfl fun S _ ↦ ?_
        simp only [mul_add, add_mul, mul_sum, sum_mul]
        congr 1
        · ring
        · exact sum_congr rfl fun e _ ↦ by ring
    _ = 0 := by simp [k0, k1]

/-- **The states of the balanced orientations are linearly dependent** as soon as there is one:
their number is larger than the dimension of the space that they span. -/
theorem not_linearIndependent_ket [Nonempty V] (ends : E → Bool → V)
    (h : ∃ S, IsBalanced ends S) :
    ¬ LinearIndependent ℂ fun S : {S // IsBalanced ends S} ↦ ket ends S.val := by
  classical
  intro hli
  obtain ⟨ε, hε, h1⟩ := exists_sign_relation ends
  obtain ⟨S, hS⟩ := h
  have h2 := h1 1 0
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, add_zero, mul_one] at h2
  rw [sum_subtype (p := IsBalanced ends) _ (by simp)] at h2
  have h3 := Fintype.linearIndependent_iff.mp hli (fun S ↦ ε S.val) h2 ⟨S, hS⟩
  rcases hε S with h4 | h4 <;> simp [h4] at h3

end ManyBody.EulerianState
