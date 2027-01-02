/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.ManyBody.Sites.CutMatrix

/-!
# Move a bipartition across a set of wires

A wire moved to the opposite side of a cut costs at most its dimension
in Schmidt rank. Factor the old coefficient matrix through a minimal
index set and add the wire value to this index.

The circuit estimates belong in QICLean with the cut-rank interface.
-/

open Matrix Finset ManyBody

noncomputable section

namespace QuantumCircuit.Wiring

variable {V : Type*} [Finite V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] {D E U : Finset V} {q : ℕ}

theorem rank_insert (D : Finset V) (u : Config X → ℂ) (v : V) :
    cutRank (insert v D) u ≤ Fintype.card (X v) * cutRank D u := by
  classical
  let H := insert v D
  let r := cutRank D u
  obtain ⟨A, B, h⟩ := exists_mul_eq_of_rank_le (cutMatrix D u) (k := r) le_rfl
  let f := fun a : RegionConfig X H ↦ fun w : D ↦ a ⟨w, mem_insert_of_mem w.property⟩
  let g := fun (b : ComplConfig X H) (t : X v) ↦ fun w : {w // w ∉ D} ↦
    if he : w.val = v then he.symm ▸ t else b ⟨w, fun h ↦ (mem_insert.1 h).elim he w.property⟩
  let j : H := ⟨v, mem_insert_self ..⟩
  let A' : Matrix (RegionConfig X H) (X v × Fin r) ℂ :=
    fun a z ↦ if z.1 = a j then A (f a) z.2 else 0
  let B' : Matrix (X v × Fin r) (ComplConfig X H) ℂ :=
    fun z b ↦ B z.2 (g b z.1)
  have he (x : Config X) :
      g (cutEquiv X H x).2 (x v) = (cutEquiv X D x).2 := by
    funext w
    change (if h : w.val = v then h.symm ▸ x v else _) = x w.val
    split
    · rename_i h'
      subst v
      rfl
    rfl
  have hh : cutMatrix H u = A' * B' := by
    ext a b
    obtain ⟨x, hx⟩ := (cutEquiv X H).surjective (a, b)
    rw [← show (cutEquiv X H x).1 = a from congrArg Prod.fst hx,
      ← show (cutEquiv X H x).2 = b from congrArg Prod.snd hx, cutMatrix_cutEquiv,
      Matrix.mul_apply, Fintype.sum_prod_type]
    rw [sum_eq_single (x v)]
    · change u x = ∑ i, (if x v = x v then A (cutEquiv X D x).1 i else 0) *
        B i (g (cutEquiv X H x).2 (x v))
      rw [he]
      simp only [ite_true, ← Matrix.mul_apply, h, cutMatrix_cutEquiv]
    · intro t _ ht
      refine sum_eq_zero fun i _ ↦ ?_
      rw [show A' _ (t, i) = 0 from ite_eq_right ht, zero_mul]
    simp
  change (cutMatrix H u).rank ≤ _
  rw [hh]
  exact (rank_mul_le_right _ _).trans ((rank_le_card_height B').trans_eq
    (by rw [Fintype.card_prod, Fintype.card_fin]))

theorem rank_erase (D : Finset V) (u : Config X → ℂ) (v : V) :
    cutRank (D.erase v) u ≤ Fintype.card (X v) * cutRank D u := by
  let := Fintype.ofFinite V
  have h : (D.erase v)ᶜ = insert v Dᶜ := by ext; simp [or_iff_not_imp_left]
  rw [← cutRank_compl, h, ← cutRank_compl (D := D) u]
  exact rank_insert ..

/-- Only changed sites need obey the dimension bound. -/
theorem rank_move (u : Config X → ℂ) (h : ∀ v ∉ U, v ∈ D ↔ v ∈ E)
    (hq : ∀ v ∈ U, Fintype.card (X v) ≤ q) :
    cutRank E u ≤ q ^ U.card * cutRank D u := by
  induction U using Finset.induction_on generalizing D with
  | empty =>
    have he : D = E := Finset.ext fun v ↦ h v (notMem_empty _)
    simp [he]
  | @insert v U hv ih =>
    have hr : ∃ S : Finset V, cutRank S u ≤ q * cutRank D u ∧
        (v ∈ S ↔ v ∈ E) ∧ ∀ a, a ≠ v → (a ∈ S ↔ a ∈ D) := by
      have h1 := Nat.mul_le_mul_right (cutRank D u) (hq v (mem_insert_self ..))
      by_cases he : v ∈ E
      · exact ⟨insert v D, (rank_insert ..).trans h1, by simp [he],
          fun a ha ↦ by simp [ha]⟩
      exact ⟨D.erase v, (rank_erase ..).trans h1, by simp [he],
        fun a ha ↦ by simp [ha]⟩
    obtain ⟨S, hs, he, ha⟩ := hr
    have h2 (a) (h' : a ∉ U) : a ∈ S ↔ a ∈ E := by
      by_cases hv : a = v
      · exact hv.symm ▸ he
      exact (ha a hv).trans (h a (by simp [hv, h']))
    rw [card_insert_of_notMem hv, pow_succ, Nat.mul_assoc]
    exact (ih h2 (fun _ ha ↦ hq _ (mem_insert_of_mem ha))).trans (Nat.mul_le_mul_left _ hs)

end QuantumCircuit.Wiring

end
