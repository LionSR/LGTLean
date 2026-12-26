/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.SchurCorner
import QICLean.Representation.SchurWeyl.StarOperator

/-!
# The Jucys–Murphy element and the Cherednik operator

For `a ∈ ℂ[S_{m+1}]`, acting on `(ℂ^N)^{⊗(m+1)}` by `ρ(a)`, let

`F_i(a) = Tr (ρ(a) (X^{⊗m} ⊗ E_{ii}))`, `X = diag (X_1, …, X_N)`,

a polynomial in `X_1, …, X_N` (`slotPoly`).  Then `F_i(J a) = J_i F_i(a)`, where on the left
`J = ∑_{k ≤ m} (k, m+1)` is the Jucys–Murphy element and on the right `J_i` is the Cherednik operator
(`slotPoly_starElement`).

With `G_b = ∑_k Tr (ρ(a) (E_{bi})_k (E_{ib})_{m+1} ∏_{c ≠ k} X_c)` one has `F_i(J a) = ∑_b X_b G_b`,
`G_i = ∂_i F_i(a)`, and `F_i(a) - F_b(a) = (X_i - X_b) G_b` because `ρ(a)` commutes with the diagonal
action of `E_{bi}`.
-/

open Finset Matrix PermutationRepresentation TensorPower

namespace LGT.OneLink

variable {N k m : ℕ} {S S' : Type*} [CommRing S] [Algebra ℂ S] [CommRing S'] [Algebra ℂ S']

/-! ### Elementary tensors over a commutative algebra -/

/-- The matrix `⊗_c A_c`. -/
def ten (A : Fin k → Matrix (Fin N) (Fin N) S) : Matrix (Fin k → Fin N) (Fin k → Fin N) S :=
  of fun w v ↦ ∏ c, A c (w c) (v c)

omit [Algebra ℂ S] in
theorem ten_mul (A B : Fin k → Matrix (Fin N) (Fin N) S) :
    ten A * ten B = ten fun c ↦ A c * B c := by
  ext w v
  simp only [ten, Matrix.mul_apply, of_apply, ← prod_mul_distrib]
  rw [prod_univ_sum, Fintype.piFinset_univ]

omit [Algebra ℂ S] in
theorem ten_update_apply (A : Fin k → Matrix (Fin N) (Fin N) S) (j : Fin k)
    (B : Matrix (Fin N) (Fin N) S) (w v : Fin k → Fin N) :
    ten (Function.update A j B) w v = B (w j) (v j) * ∏ c ∈ univ.erase j, A c (w c) (v c) := by
  rw [ten, of_apply, ← mul_prod_erase univ _ (mem_univ j), Function.update_self]
  congr 1
  exact prod_congr rfl fun c hc ↦ by rw [Function.update_of_ne (ne_of_mem_erase hc)]

/-- `Tr (R ⊗_c A_c)`. -/
noncomputable def pTr (R : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (A : Fin k → Matrix (Fin N) (Fin N) S) : S :=
  (R.map (algebraMap ℂ S) * ten A).trace

variable (R : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ) (A : Fin k → Matrix (Fin N) (Fin N) S)

theorem pTr_eq_sum : pTr R A = ∑ w, ∑ v, algebraMap ℂ S (R w v) * ∏ c, A c (v c) (w c) := by
  simp [pTr, trace, Matrix.mul_apply, ten]

theorem pTr_update_add (j : Fin k) (B C : Matrix (Fin N) (Fin N) S) :
    pTr R (Function.update A j (B + C)) =
      pTr R (Function.update A j B) + pTr R (Function.update A j C) := by
  rw [pTr, pTr, pTr, ← trace_add, ← Matrix.mul_add]
  congr 2
  ext w v
  rw [Matrix.add_apply, ten_update_apply, ten_update_apply, ten_update_apply, Matrix.add_apply,
    add_mul]

theorem pTr_update_smul (j : Fin k) (r : S) (B : Matrix (Fin N) (Fin N) S) :
    pTr R (Function.update A j (r • B)) = r * pTr R (Function.update A j B) := by
  have h : ten (Function.update A j (r • B)) = r • ten (Function.update A j B) := by
    ext w v
    rw [Matrix.smul_apply, ten_update_apply, ten_update_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_assoc]
  rw [pTr, pTr, h, Matrix.mul_smul, trace_smul, smul_eq_mul]

theorem map_pTr (f : S →ₐ[ℂ] S') : f (pTr R A) = pTr R fun c ↦ (A c).map f := by
  rw [pTr_eq_sum, pTr_eq_sum]
  simp only [map_sum, map_mul, map_prod, AlgHom.commutes, map_apply]

theorem map_diagOp (E : Matrix (Fin N) (Fin N) ℂ) :
    (diagOp (k := k) E).map (algebraMap ℂ S) =
      ∑ j, ten (Function.update (fun _ ↦ 1) j (E.map (algebraMap ℂ S))) := by
  ext w v
  rw [map_apply, diagOp, Matrix.sum_apply, Matrix.sum_apply, map_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [ten_update_apply, siteOp, partialTensor_apply, prod_singleton, map_apply]
  by_cases h : ∀ i ∉ ({j} : Finset (Fin k)), w i = v i
  · rw [ite_eq_left h, prod_eq_one fun c hc ↦ ?_, mul_one]
    rw [h c (by simpa using ne_of_mem_erase hc), one_apply_eq]
  · rw [ite_eq_right h, map_zero]
    push Not at h
    obtain ⟨i, hi, hne⟩ := h
    have h0 : ∏ c ∈ univ.erase j, (1 : Matrix (Fin N) (Fin N) S) (w c) (v c) = 0 :=
      prod_eq_zero (i := i) (mem_erase.2 ⟨by simpa using hi, mem_univ _⟩) (one_apply_ne hne)
    rw [h0, mul_zero]

/-- The trace against a commutator with the diagonal action vanishes. -/
theorem sum_pTr_comm {R : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ}
    {E : Matrix (Fin N) (Fin N) ℂ} (h : Commute (diagOp E) R) :
    ∑ j, pTr R (Function.update A j (E.map (algebraMap ℂ S) * A j)) =
      ∑ j, pTr R (Function.update A j (A j * E.map (algebraMap ℂ S))) := by
  have e1 : ∀ j, ten (Function.update A j (E.map (algebraMap ℂ S) * A j)) =
      ten (Function.update (fun _ ↦ 1) j (E.map (algebraMap ℂ S))) * ten A := fun j ↦ by
    rw [ten_mul]
    congr 1
    funext c
    rcases eq_or_ne c j with rfl | hc
    · simp
    · simp [Function.update_of_ne hc]
  have e2 : ∀ j, ten (Function.update A j (A j * E.map (algebraMap ℂ S))) =
      ten A * ten (Function.update (fun _ ↦ 1) j (E.map (algebraMap ℂ S))) := fun j ↦ by
    rw [ten_mul]
    congr 1
    funext c
    rcases eq_or_ne c j with rfl | hc
    · simp
    · simp [Function.update_of_ne hc]
  simp only [pTr, e1, e2]
  rw [← trace_sum, ← trace_sum, ← mul_sum, ← mul_sum, ← sum_mul, ← mul_sum, ← map_diagOp,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm (_ * ten A), ← Matrix.mul_assoc,
    ← Matrix.map_mul, ← Matrix.map_mul, h.eq]

/-! ### The slot traces -/

/-- `d^{⊗m} ⊗ L`. -/
def slot (d : Fin N → S) (L : Matrix (Fin N) (Fin N) S) :
    Fin (m + 1) → Matrix (Fin N) (Fin N) S :=
  Function.update (fun _ ↦ diagonal d) (Fin.last m) L

omit [Algebra ℂ S] in
theorem slot_last (d : Fin N → S) (L : Matrix (Fin N) (Fin N) S) :
    slot (m := m) d L (Fin.last m) = L := Function.update_self _ _ _

omit [Algebra ℂ S] in
theorem slot_castSucc (d : Fin N → S) (L : Matrix (Fin N) (Fin N) S) (j : Fin m) :
    slot d L j.castSucc = diagonal d := Function.update_of_ne (Fin.castSucc_ne_last j) _ _

omit [Algebra ℂ S] in
theorem update_slot_last (d : Fin N → S) (L L' : Matrix (Fin N) (Fin N) S) :
    Function.update (slot (m := m) d L) (Fin.last m) L' = slot d L' := Function.update_idem _ _ _

/-- `G_b = ∑_k Tr (R (E_{bi})_k (E_{ib})_{m+1} ∏_{c ≠ k} d_c)`. -/
noncomputable def offTr (R : Matrix (Fin (m + 1) → Fin N) (Fin (m + 1) → Fin N) ℂ) (d : Fin N → S)
    (i b : Fin N) : S :=
  ∑ j : Fin m, pTr R (Function.update (slot d (single i b 1)) j.castSucc (single b i 1))

theorem pTr_slot_sub {R : Matrix (Fin (m + 1) → Fin N) (Fin (m + 1) → Fin N) ℂ}
    (hR : ∀ E, Commute (diagOp E) R) (d : Fin N → S) (i b : Fin N) :
    pTr R (slot d (single i i 1)) - pTr R (slot d (single b b 1)) =
      (d i - d b) * offTr R d i b := by
  have hE : (single b i (1 : ℂ)).map (algebraMap ℂ S) = single b i (1 : S) := by
    ext p q; simp [single_apply, apply_ite (algebraMap ℂ S)]
  have h := sum_pTr_comm (slot d (single i b 1)) (hR (single b i 1))
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hE] at h
  simp only [slot_last, slot_castSucc, update_slot_last, single_mul_single_same, mul_one] at h
  have h1 : single b i (1 : S) * diagonal d = d i • single b i (1 : S) := by
    ext p q
    rw [mul_diagonal, Matrix.smul_apply, smul_eq_mul, single_apply]
    split_ifs with hpq
    · rw [hpq.2]; ring
    · simp
  have h2 : diagonal d * single b i (1 : S) = d b • single b i (1 : S) := by
    ext p q
    rw [diagonal_mul, Matrix.smul_apply, smul_eq_mul, single_apply]
    split_ifs with hpq
    · rw [hpq.1]
    · simp
  simp only [h1, h2, pTr_update_smul, ← mul_sum] at h
  rw [offTr]
  linear_combination -h

/-- `(d^{⊗m} ⊗ E_{ii}) (j, m+1) = ∑_b d_b (E_{bi})_j (E_{ib})_{m+1} ∏_{c ≠ j} d_c`. -/
theorem ten_slot_mul_swap (d : Fin N → S) (i : Fin N) (j : Fin m) :
    ten (slot d (single i i 1)) *
        (permOp (copyPerm (Fin N) (m + 1)) (Equiv.swap j.castSucc (Fin.last m))).map
          (algebraMap ℂ S) =
      ∑ b, d b • ten (Function.update (slot d (single i b 1)) j.castSucc (single b i 1)) := by
  have hne : j.castSucc ≠ Fin.last m := Fin.castSucc_ne_last j
  set σ := Equiv.swap j.castSucc (Fin.last m) with hσ
  ext w v
  have hcp : copyPerm (Fin N) (m + 1) σ v = v ∘ σ := by
    funext c; rw [copyPerm_apply, hσ, Equiv.swap_inv]; rfl
  have e1 : (ten (slot d (single i i (1 : S))) * (permOp (copyPerm (Fin N) (m + 1)) σ).map
      (algebraMap ℂ S) : Matrix _ _ S) w v = ten (slot d (single i i (1 : S))) w (v ∘ σ) := by
    rw [Matrix.mul_apply, sum_eq_single (v ∘ σ)]
    · rw [map_apply, permOp_apply_apply, ite_eq_left hcp, map_one, mul_one]
    · intro z _ hz
      rw [map_apply, permOp_apply_apply, ite_eq_right (by rw [hcp]; exact fun e ↦ hz e.symm),
        map_zero, mul_zero]
    · simp
  have hmem : j.castSucc ∈ univ.erase (Fin.last m) := mem_erase.2 ⟨hne, mem_univ _⟩
  have e2 : ∀ (L : Matrix (Fin N) (Fin N) S) (z : Fin (m + 1) → Fin N), ten (slot d L) w z =
      L (w (Fin.last m)) (z (Fin.last m)) * (diagonal d (w j.castSucc) (z j.castSucc) *
        ∏ c ∈ (univ.erase (Fin.last m)).erase j.castSucc, diagonal d (w c) (z c)) := fun L z ↦ by
    rw [slot, ten_update_apply, mul_prod_erase _ (fun c ↦ diagonal d (w c) (z c)) hmem]
  have e3 : ∀ b, ten (Function.update (slot d (single i b 1)) j.castSucc (single b i 1)) w v =
      single b i 1 (w j.castSucc) (v j.castSucc) *
        (single i b 1 (w (Fin.last m)) (v (Fin.last m)) *
          ∏ c ∈ (univ.erase (Fin.last m)).erase j.castSucc, diagonal d (w c) (v c)) := fun b ↦ by
    rw [ten_update_apply, erase_right_comm]
    congr 1
    rw [← mul_prod_erase (univ.erase j.castSucc) _ (mem_erase.2 ⟨hne.symm, mem_univ _⟩), slot_last]
    congr 1
    refine prod_congr rfl fun c hc ↦ ?_
    rw [slot, Function.update_of_ne (ne_of_mem_erase hc)]
  have e4 : ∏ c ∈ (univ.erase (Fin.last m)).erase j.castSucc, diagonal d (w c) ((v ∘ σ) c) =
      ∏ c ∈ (univ.erase (Fin.last m)).erase j.castSucc, diagonal d (w c) (v c) :=
    prod_congr rfl fun c hc ↦ by
      rw [Function.comp_apply, hσ, Equiv.swap_apply_of_ne_of_ne (ne_of_mem_erase hc)
        (ne_of_mem_erase (mem_of_mem_erase hc))]
  rw [e1, e2, e4, Matrix.sum_apply]
  simp only [Matrix.smul_apply, e3, Function.comp_apply, hσ, Equiv.swap_apply_left,
    Equiv.swap_apply_right, smul_eq_mul]
  rw [sum_eq_single (w j.castSucc)]
  · simp only [single_apply, diagonal_apply]
    by_cases h1 : i = w (Fin.last m) <;> by_cases h2 : i = v j.castSucc <;>
      by_cases h3 : w j.castSucc = v (Fin.last m) <;> simp [h1, h2, h3]
  · intro b _ hb
    simp [single_apply, hb]
  · simp

theorem pTr_star_mul (R : Matrix (Fin (m + 1) → Fin N) (Fin (m + 1) → Fin N) ℂ) (d : Fin N → S)
    (i : Fin N) :
    pTr (groupAlgebraRep (copyPerm (Fin N) (m + 1)) (IrrepLabel.starElement m) * R)
        (slot d (single i i 1)) = ∑ b, d b * offTr R d i b := by
  have h1 : groupAlgebraRep (copyPerm (Fin N) (m + 1)) (IrrepLabel.starElement m) =
      ∑ j : Fin m, permOp (copyPerm (Fin N) (m + 1)) (Equiv.swap j.castSucc (Fin.last m)) := by
    simp [IrrepLabel.starElement, map_sum]
  have h2 : ∀ j : Fin m, ((permOp (copyPerm (Fin N) (m + 1))
      (Equiv.swap j.castSucc (Fin.last m)) * R).map (algebraMap ℂ S) *
        ten (slot d (single i i 1))).trace = ∑ b, d b * pTr R
          (Function.update (slot d (single i b 1)) j.castSucc (single b i 1)) := fun j ↦ by
    rw [Matrix.map_mul, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, ten_slot_mul_swap,
      mul_sum, trace_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, pTr]
  have h3 : (∑ j : Fin m, permOp (copyPerm (Fin N) (m + 1))
      (Equiv.swap j.castSucc (Fin.last m)) * R).map (algebraMap ℂ S) =
        ∑ j : Fin m, (permOp (copyPerm (Fin N) (m + 1))
          (Equiv.swap j.castSucc (Fin.last m)) * R).map (algebraMap ℂ S) := by
    ext w v
    simp only [map_apply, Matrix.sum_apply, map_sum]
  rw [pTr, h1, sum_mul, h3, sum_mul, trace_sum]
  simp only [h2, offTr, mul_sum]
  rw [sum_comm]

/-! ### Polynomials -/

open MvPolynomial (X pderiv)

private theorem pderiv_prod (i : Fin N) (s : Finset (Fin k)) (f : Fin k → MvPolynomial (Fin N) ℂ) :
    pderiv i (∏ c ∈ s, f c) = ∑ j ∈ s, pderiv i (f j) * ∏ c ∈ s.erase j, f c := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, Derivation.leibniz, ih, sum_insert ha, erase_insert ha, smul_eq_mul,
      smul_eq_mul, mul_sum, add_comm, mul_comm (∏ c ∈ s, f c)]
    congr 1
    refine sum_congr rfl fun j hj ↦ ?_
    have hja : j ≠ a := fun e ↦ ha (e ▸ hj)
    rw [erase_insert_of_ne hja.symm, prod_insert fun h ↦ ha (mem_of_mem_erase h)]
    ring

/-- The derivative of a slot trace is the sum over the slots. -/
theorem pderiv_pTr (R : Matrix (Fin k → Fin N) (Fin k → Fin N) ℂ)
    (A : Fin k → Matrix (Fin N) (Fin N) (MvPolynomial (Fin N) ℂ)) (i : Fin N) :
    pderiv i (pTr R A) = ∑ j, pTr R (Function.update A j ((A j).map (pderiv i))) := by
  have h : ∀ w v : Fin k → Fin N, pderiv i (∏ c, A c (v c) (w c)) =
      ∑ j, ten (Function.update A j ((A j).map (pderiv i))) v w := fun w v ↦ by
    rw [pderiv_prod]
    exact sum_congr rfl fun j _ ↦ by rw [ten_update_apply, map_apply]
  have e : ∀ j, pTr R (Function.update A j ((A j).map (pderiv i))) = ∑ w, ∑ v,
      algebraMap ℂ (MvPolynomial (Fin N) ℂ) (R w v) *
        ten (Function.update A j ((A j).map (pderiv i))) v w := fun j ↦ by
    simp [pTr, trace, Matrix.mul_apply]
  simp only [e]
  rw [pTr_eq_sum, map_sum, sum_comm]
  refine sum_congr rfl fun w _ ↦ ?_
  rw [map_sum, sum_comm]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [Derivation.leibniz, h, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul, mul_sum]

theorem map_pderiv_diagonal (i : Fin N) :
    (diagonal (X : Fin N → MvPolynomial (Fin N) ℂ)).map (pderiv i) = single i i 1 := by
  ext p q : 2
  rw [map_apply, diagonal_apply, single_apply]
  split_ifs with h1 h2 h2
  · rw [← h2.1, MvPolynomial.pderiv_X_self]
  · rw [MvPolynomial.pderiv_X_of_ne]
    rintro rfl; exact h2 ⟨rfl, h1⟩
  · exact absurd (h2.1.symm.trans h2.2) h1
  · rw [map_zero]

/-- `F_i(a) = Tr (ρ(a) (X^{⊗m} ⊗ E_{ii}))`. -/
noncomputable def slotPoly (i : Fin N) (a : MonoidAlgebra ℂ (Equiv.Perm (Fin (m + 1)))) :
    MvPolynomial (Fin N) ℂ :=
  pTr (groupAlgebraRep (copyPerm (Fin N) (m + 1)) a) (slot X (single i i 1))

theorem commute_diagOp_rep (a : MonoidAlgebra ℂ (Equiv.Perm (Fin k)))
    (E : Matrix (Fin N) (Fin N) ℂ) :
    Commute (diagOp E) (groupAlgebraRep (copyPerm (Fin N) k) a) :=
  (commute_groupAlgebraRep_of_mem_commutant (diagOp_mem_commutant E) a).symm

theorem pderiv_slotPoly (i : Fin N) (a : MonoidAlgebra ℂ (Equiv.Perm (Fin (m + 1)))) :
    pderiv i (slotPoly i a) =
      offTr (groupAlgebraRep (copyPerm (Fin N) (m + 1)) a) X i i := by
  rw [slotPoly, pderiv_pTr, Fin.sum_univ_castSucc, slot_last, offTr]
  have h0 : (single i i (1 : MvPolynomial (Fin N) ℂ)).map (pderiv i) =
      (0 : MvPolynomial (Fin N) ℂ) • (1 : Matrix (Fin N) (Fin N) (MvPolynomial (Fin N) ℂ)) := by
    refine Matrix.ext fun p q ↦ ?_
    rw [zero_smul, map_apply, single_apply, Matrix.zero_apply]
    split_ifs
    · exact (pderiv (R := ℂ) i).map_one_eq_zero
    · exact map_zero _
  rw [h0, pTr_update_smul, zero_mul, add_zero]
  simp only [slot_castSucc, map_pderiv_diagonal]

/-- The entries of `ρ(a)` are invariant under a permutation of the basis. -/
theorem rep_relabel (a : MonoidAlgebra ℂ (Equiv.Perm (Fin k))) (τ : Equiv.Perm (Fin N))
    (w v : Fin k → Fin N) :
    groupAlgebraRep (copyPerm (Fin N) k) a (τ ∘ w) (τ ∘ v) =
      groupAlgebraRep (copyPerm (Fin N) k) a w v := by
  rw [groupAlgebraRep_eq_sum, Matrix.sum_apply, Matrix.sum_apply]
  refine sum_congr rfl fun g _ ↦ ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, permOp_apply_apply, permOp_apply_apply]
  congr 2
  rw [eq_iff_iff]
  constructor
  · intro h
    funext c
    exact τ.injective (congrFun h c)
  · intro h
    rw [← h]; rfl

theorem exch_slotPoly (i b : Fin N) (a : MonoidAlgebra ℂ (Equiv.Perm (Fin (m + 1)))) :
    exch i b (slotPoly i a) = slotPoly b a := by
  set τ := Equiv.swap i b
  rw [slotPoly, slotPoly, exch, map_pTr, pTr_eq_sum, pTr_eq_sum]
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) τ) _ _ fun w ↦ ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) τ) _ _ fun v ↦ ?_
  have hw : ∀ z : Fin (m + 1) → Fin N,
      (Equiv.arrowCongr (Equiv.refl _) τ) z = τ ∘ z := fun z ↦ rfl
  rw [hw, hw, rep_relabel]
  congr 1
  refine prod_congr rfl fun c _ ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) c
  · rw [slot_last, slot_last, map_apply, single_apply, single_apply]
    have : (i = v (Fin.last m) ∧ i = w (Fin.last m)) ↔
        (b = (τ ∘ v) (Fin.last m) ∧ b = (τ ∘ w) (Fin.last m)) := by
      have ht : ∀ z, i = z ↔ b = τ z := fun z ↦ by
        rw [← Equiv.swap_apply_left i b]
        exact (τ.injective.eq_iff).symm
      rw [ht, ht]; rfl
    simp only [this]
    split_ifs <;> simp
  · rw [slot_castSucc, slot_castSucc, map_apply, diagonal_apply, diagonal_apply]
    simp only [Function.comp_apply, τ.injective.eq_iff]
    split_ifs
    · rw [MvPolynomial.rename_X]
    · exact map_zero _

/-- **The Jucys–Murphy element acts on the slot traces as the Cherednik operator.** -/
theorem slotPoly_starElement (i : Fin N) (a : MonoidAlgebra ℂ (Equiv.Perm (Fin (m + 1)))) :
    slotPoly i (IrrepLabel.starElement m * a) = cherednik i (slotPoly i a) := by
  have hd : ∀ b : {b // b ≠ i}, divDiff b.2 (slotPoly i a) =
      offTr (groupAlgebraRep (copyPerm (Fin N) (m + 1)) a) X i b.1 := fun b ↦ by
    refine mul_left_cancel₀ (X_sub_X_ne_zero b.2) ?_
    rw [X_sub_X_mul_divDiff, exch_slotPoly, ← pTr_slot_sub (commute_diagOp_rep a)]
    rfl
  have hc : cherednik i (slotPoly i a) = X i * pderiv i (slotPoly i a) +
      ∑ b : {b // b ≠ i}, X b.1 * divDiff b.2 (slotPoly i a) := by
    rw [cherednik, LinearMap.add_apply, LinearMap.sum_apply]; rfl
  have hl : slotPoly i (IrrepLabel.starElement m * a) =
      ∑ b, X b * offTr (groupAlgebraRep (copyPerm (Fin N) (m + 1)) a) X i b := by
    rw [slotPoly, map_mul]
    exact pTr_star_mul _ _ _
  rw [hc, hl, ← add_sum_erase univ _ (mem_univ i), pderiv_slotPoly]
  simp only [hd]
  congr 1
  exact sum_subtype (univ.erase i) (fun b ↦ by simp)
    fun b ↦ X b * offTr (groupAlgebraRep (copyPerm (Fin N) (m + 1)) a) X i b

end LGT.OneLink
