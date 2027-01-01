/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Rep.OddDeterminant

/-!
# The sign of a permutation preserving a pairing

Exchanging two pairs is even. Each pair reversed contributes a minus sign. We use this
calculation to evaluate the determinant contraction for the odd orthogonal groups
(arXiv:1701.06941, §4.2, screening question).

These permutation lemmas will move with `Matrix.OddDeterminant.Positions` and
`Matrix.detTensor` to QICLean.
-/

open Matrix Equiv Equiv.Perm

noncomputable section

namespace Matrix.OddDeterminant

variable {m : ℕ}

/-- Interchange the two positions of a pair if the bit is set. -/
def toggle (b : Bool) : Perm Bool := if b then swap false true else 1

@[simp] theorem toggle_false (b : Bool) : toggle b false = b := by
  cases b <;> simp [toggle]

@[simp] theorem toggle_true (b : Bool) : toggle b true = !b := by
  cases b <;> simp [toggle]

@[simp] theorem toggle_self (b : Bool) : toggle b b = false := by
  cases b <;> simp

/-- Pair involution, fixing the single position. -/
def mate (m : ℕ) : Perm (Positions m) :=
  Perm.sumCongr (Equiv.refl Unit) (prodCongrRight fun _ : Fin m ↦ toggle true)

@[simp] theorem mate_free : mate m (.inl ()) = .inl () := rfl

@[simp] theorem mate_pair (j : Fin m) (b : Bool) :
    mate m (.inr (j, b)) = .inr (j, !b) := by
  cases b <;> change Sum.inr (_, toggle true _) = _ <;> simp

/-- The nonzero entry in a row of a quarter turn, or one on the fixed axis. -/
def rowSign : Positions m → ℤˣ :=
  Sum.elim (fun _ ↦ 1) fun x ↦ sign (toggle x.2)

@[simp] theorem rowSign_free : rowSign (m := m) (.inl ()) = 1 := rfl

@[simp] theorem rowSign_first (j : Fin m) : rowSign (.inr (j, false)) = 1 := by
  change sign (toggle false) = 1
  simp [toggle]

@[simp] theorem rowSign_second (j : Fin m) : rowSign (.inr (j, true)) = -1 := by
  change sign (toggle true) = -1
  simp [toggle]

theorem sign_mate (m : ℕ) : sign (mate m) = ∏ i : Positions m, rowSign i := by
  rw [mate, sign_sumCongr, sign_prodCongrRight, Fintype.prod_sum_type,
    Fintype.prod_prod_type]
  simp [toggle]

private theorem pair_form (σ : Perm (Positions m)) (h : σ (.inl ()) = .inl ())
    (hp : ∀ j, σ (.inr (j, true)) = mate m (σ (.inr (j, false)))) :
    ∃ (π : Perm (Fin m)) (a : Fin m → Bool), ∀ j b,
      σ (.inr (j, b)) = .inr (π j, toggle (a j) b) := by
  have hex (j : Fin m) : ∃ p : Fin m × Bool, σ (.inr (j, false)) = .inr p := by
    cases he : σ (.inr (j, false)) with
    | inr p => exact ⟨p, rfl⟩
    | inl a => exact (Sum.inr_ne_inl (σ.injective (he.trans h.symm))).elim
  choose p h₀ using hex
  have hf (j : Fin m) (b : Bool) :
      σ (.inr (j, b)) = .inr ((p j).1, toggle (p j).2 b) := by
    cases b
    · simpa using h₀ j
    · rw [hp, h₀, toggle_true]
      exact mate_pair _ _
  have hinj : Function.Injective fun j ↦ (p j).1 := by
    intro i j hij
    change (p i).1 = (p j).1 at hij
    have H : σ (.inr (i, (p i).2)) = σ (.inr (j, (p j).2)) := by
      rw [hf, hf, toggle_self, toggle_self, hij]
    exact congrArg Prod.fst (Sum.inr.inj (σ.injective H))
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj), fun j ↦ (p j).2, hf⟩

/-- The sign is the product of the signs on the individual pairs. -/
theorem sign_eq_prod_rowSign (σ : Perm (Positions m)) (h : σ (.inl ()) = .inl ())
    (hp : ∀ j, σ (.inr (j, true)) = mate m (σ (.inr (j, false)))) :
    sign σ = ∏ j : Fin m, rowSign (σ (.inr (j, false))) := by
  obtain ⟨π, a, hf⟩ := pair_form σ h hp
  have he : σ = Perm.sumCongr (Equiv.refl Unit) ((prodCongrRight fun j ↦ toggle (a j)).trans
      (prodCongrLeft fun _ : Bool ↦ π)) := by
    ext x
    rcases x with (⟨⟩ | ⟨j, b⟩)
    · exact h
    · exact hf j b
  conv_lhs =>
    rw [he, sign_sumCongr, sign_trans, sign_prodCongrLeft, sign_prodCongrRight,
      Fintype.prod_bool, Int.units_mul_self, one_mul]
  simp only [hf, toggle_false]
  rw [show sign (Equiv.refl Unit) = 1 from map_one sign, one_mul]
  rfl

end Matrix.OddDeterminant
