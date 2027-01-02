/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.Ribbons.Storage

/-!
# Storing several copies, and two sufficient tests

For finite abelian groups, `Stores G H` says that one isometry from `ℂ^(H × Ĥ)` to `ℂ^(G × Ĝ)`
carries the winding observables of `G` to those of `H`, for all pairs of directions on a torus
(`LGT.Ribbons.Stores`). It holds if and only if `H` has at most as many cyclic factors of each
prime power order as `G`. This file draws two conclusions.

* Two tests for each factor suffice. `Passes G H p k` asks for some nonzero matrix, which may
  depend on `p` and `k` and need not be an isometry, that respects only the pairs `(0, p^(k+1))`
  and `(p^k, p^(k+1))`. Then `Stores G H` holds if and only if `Passes` holds for each cyclic
  factor of `H`.
* For `n` copies of `G` and `m` copies of `H`, with multiplicities `A.mult p k` and `B.mult p k`
  of the factors of order `p^(k+1)`,

      Stores (G^n) (H^m)  ↔  m · B.mult p k ≤ n · A.mult p k for all primes p and all k.

In particular a factor of `H` of an order that does not occur in `G` cannot be stored in any
number of copies of `G`.

## Main definitions

* `LGT.Ribbons.Passes`, `LGT.Ribbons.Factors.copies`, `LGT.Ribbons.Factors.cyclic`.

## Main results

* `LGT.Ribbons.stores_iff_passes`, `LGT.Ribbons.stores_copies_iff`,
  `LGT.Ribbons.not_stores_copies`, `LGT.Ribbons.stores_homogeneous_iff`.
-/

open Finset Matrix

noncomputable section

namespace LGT.Ribbons

variable {G : Type*} [AddCommGroup G]
variable {H : Type*} [AddCommGroup H]

/-- The decomposition of `G^n` into cyclic factors obtained from one of `G`. -/
def Factors.copies (A : Factors G) (n : ℕ) : Factors (Fin n → G) where
  ι := Fin n × A.ι
  fin := inferInstance
  p i := A.p i.2
  k i := A.k i.2
  prime i := A.prime i.2
  form :=
    { toFun := fun x i ↦ A.form (x i.1) i.2
      invFun := fun y j ↦ A.form.symm (fun i ↦ y (j, i))
      left_inv := fun x ↦ funext fun j ↦ A.form.symm_apply_apply (x j)
      right_inv := fun y ↦ by
        funext i
        simp
      map_add' := fun x y ↦ by
        funext i
        simp }

/-- Every multiplicity of `G^n` is `n` times that of `G`. -/
theorem Factors.copies_mult (A : Factors G) (n p k : ℕ) :
    (A.copies n).mult p k = n * A.mult p k := by
  rw [Factors.mult, Factors.mult, card_filter, card_filter]
  change (∑ i : Fin n × A.ι, if A.p i.2 = p ∧ A.k i.2 = k then 1 else 0) = _
  rw [Fintype.sum_prod_type]
  let b : ℕ := ∑ i : A.ι, if A.p i = p ∧ A.k i = k then 1 else 0
  calc
    _ = ∑ _ : Fin n, b := sum_congr rfl fun _ _ ↦ rfl
    _ = n * b := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

variable [Fintype G] [Fintype H]

section

variable [DecidableEq (Double G)] [DecidableEq (Double H)]

/-- Some nonzero matrix, not necessarily an isometry, respects the pairs `(0, p^(k+1))` and
`(p^k, p^(k+1))` of the winding observables. -/
def Passes (G H : Type*) [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H]
    [DecidableEq (Double G)] [DecidableEq (Double H)] (p k : ℕ) : Prop :=
  ∃ V : Matrix (Double G) (Double H) ℂ, V ≠ 0 ∧
    Respects (torus G) (torus H) 0 (p ^ (k + 1)) V ∧
    Respects (torus G) (torus H) (p ^ k) (p ^ (k + 1)) V

/-- If `Stores G H`, then `Passes G H p k` for all `p` and `k`. -/
theorem Stores.passes (h : Stores G H) (p k : ℕ) : Passes G H p k := by
  obtain ⟨V, hV, hs⟩ := h
  refine ⟨V, ?_, ?_, ?_⟩
  · rintro rfl
    simp at hV
  · simpa only [one_smul] using hs 1 0 (p ^ (k + 1))
  simpa only [one_smul] using hs 1 (p ^ k) (p ^ (k + 1))

/-- `Stores G H` holds if and only if `Passes G H p k` holds for every cyclic factor of `H`, of
order `p^(k+1)`. The matrices for different factors need not be related. -/
theorem stores_iff_passes (B : Factors H) :
    Stores G H ↔ ∀ i : B.ι, Passes G H (B.p i) (B.k i) := by
  refine ⟨fun h i ↦ h.passes _ _, fun h ↦ ?_⟩
  let A : Factors G := Classical.arbitrary _
  rw [stores_iff_mult_le A B]
  intro p hp k
  by_cases hb : B.mult p k = 0
  · exact hb.trans_le (Nat.zero_le _)
  obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hb)
  obtain ⟨-, he, hk⟩ := mem_filter.mp hi
  obtain ⟨V, hV, h₀, h₁⟩ := h i
  rw [he, hk] at h₀ h₁
  exact mult_le A B hp k hV h₀ h₁

end

/-- `Stores (G^n) (H^m)` holds if and only if `m · B.mult p k ≤ n · A.mult p k` for every prime
`p` and every `k`. -/
theorem stores_copies_iff (A : Factors G) (B : Factors H) (n m : ℕ)
    [DecidableEq (Double (Fin n → G))] [DecidableEq (Double (Fin m → H))] :
    Stores (Fin n → G) (Fin m → H) ↔
      ∀ p, Nat.Prime p → ∀ k, m * B.mult p k ≤ n * A.mult p k := by
  simp only [stores_iff_mult_le (A.copies n) (B.copies m), Factors.copies_mult]

open scoped Classical in
/-- If `H` has a cyclic factor of order `p^(k+1)` and `G` has none, then `Stores (G^n) H` fails
for every `n`. -/
theorem not_stores_copies (A : Factors G) (B : Factors H) {p : ℕ} (hp : Nat.Prime p)
    {k : ℕ} (ha : A.mult p k = 0) (hb : 0 < B.mult p k) (n : ℕ) :
    ¬ Stores (Fin n → G) H := by
  intro h
  have he := h.mult_le (A.copies n) B p hp k
  rw [Factors.copies_mult, ha, mul_zero] at he
  exact hb.not_ge he

/-- The decomposition of `ZMod (p^(k+1))` with a single factor. -/
def Factors.cyclic {p : ℕ} (hp : Nat.Prime p) (k : ℕ) :
    Factors (ZMod (p ^ (k + 1))) where
  ι := Unit
  fin := inferInstance
  p _ := p
  k _ := k
  prime _ := hp
  form :=
    { toFun := fun x _ ↦ x
      invFun := fun y ↦ y ()
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

/-- The cyclic group of order `p^(k+1)` has one factor of order `p^(k+1)` and none of another
order. -/
theorem Factors.cyclic_mult {p : ℕ} (hp : Nat.Prime p) (k q l : ℕ) :
    (Factors.cyclic hp k).mult q l = if p = q ∧ k = l then 1 else 0 := by
  rw [Factors.mult, card_filter]
  change (∑ _i : Unit, if p = q ∧ k = l then 1 else 0) = _
  simp

open scoped Classical in
/-- For primes `p`, `q` and `m > 0`, `n` copies of `ZMod (p^(k+1))` store `m` copies of
`ZMod (q^(l+1))` if and only if `p = q`, `k = l` and `m ≤ n`. -/
theorem stores_homogeneous_iff {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (k l n : ℕ) {m : ℕ} (hm : 0 < m) [NeZero (p ^ (k + 1))] [NeZero (q ^ (l + 1))] :
    Stores (Fin n → ZMod (p ^ (k + 1))) (Fin m → ZMod (q ^ (l + 1))) ↔
      p = q ∧ k = l ∧ m ≤ n := by
  rw [stores_copies_iff (Factors.cyclic hp k) (Factors.cyclic hq l) n m]
  simp only [Factors.cyclic_mult]
  constructor
  · intro h
    have hc := h q hq l
    simp only [and_self, ite_true, mul_one] at hc
    split at hc
    · rename_i he
      exact ⟨he.1, he.2, by simpa using hc⟩
    simp [hm.ne'] at hc
  rintro ⟨rfl, rfl, hmn⟩ a _ b
  exact Nat.mul_le_mul_right _ hmn

end LGT.Ribbons
