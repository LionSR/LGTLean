/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.Ribbons.Torsion

/-!
# Detecting one cyclic factor of a finite abelian group

For an abelian group `G` let `order G n d` be the number of classes in `G / dG` of the elements
`n a` with `d a = 0`. Take `n = p^k` and `d = p^(k+1)` with `p` prime. For a cyclic group of prime
power order,

    order (ZMod (q^l)) (p^k) (p^(k+1)) = p if q = p and l = k + 1, and 1 otherwise.

A finite abelian group is a product of such groups. A decomposition is given by the structure
`Factors G`, whose factor `i` has order `p i ^ (k i + 1)`. As `order` is multiplicative,

    order G (p^k) (p^(k+1)) = p ^ m,

where `m = F.mult p k` is the number of factors of order `p^(k+1)`. So these two integers detect
the multiplicity of one elementary divisor.

## Main definitions

* `LGT.Ribbons.Factors`: a decomposition into cyclic groups of prime power order.
* `LGT.Ribbons.Factors.mult`: the multiplicity of a given order.

## Main results

* `LGT.Ribbons.order_cyclic`, `LGT.Ribbons.Factors.order_eq`.
-/

open Matrix
open scoped ComplexConjugate
noncomputable section

namespace LGT.Ribbons

variable {G : Type*} [AddCommGroup G]

/-- If `n a ∈ dG` for every `a` with `d a = 0`, then `order G n d = 1`. -/
lemma order_one (n d : ℕ) (h : ∀ a : Torsion G d, ∃ z, d • z = n • a.val) :
    order G n d = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  use ⟨0, ⟨0, smul_zero _⟩, by simp [readResidue]⟩
  rintro ⟨_, a, rfl⟩
  exact Subtype.ext (residue_eq_zero.mpr (h a))

private lemma zmod_zero (q : ℕ) (x : ZMod q) : q • x = 0 := by
  rw [nsmul_eq_mul, CharP.cast_eq_zero _ q, zero_mul]

private lemma zmod_dvd {q : ℕ} [NeZero q] (m : ℕ) (x : ZMod q) :
    m • x = 0 ↔ q ∣ m * x.val := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, nsmul_eq_mul]

variable {p q : ℕ}

private lemma order_cyclic_equal (hp : Nat.Prime p) (k : ℕ) :
    order (ZMod (p ^ (k + 1))) (p ^ k) (p ^ (k + 1)) = p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hd : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero _)
  refine Eq.trans ?_ (Nat.card_zmod p)
  apply card_cover _ (fun a => ZMod.castHom hd (ZMod p) a.val)
  · intro y
    obtain ⟨x, hx⟩ := ZMod.castHom_surjective hd y
    exact ⟨⟨x, zmod_zero _ _⟩, hx⟩
  intro a b
  rw [readResidue_eq, ← sub_eq_zero, ← map_sub]
  have hc : ∀ x : ZMod (p ^ (k + 1)), ZMod.castHom hd (ZMod p) x = (x.val : ZMod p) :=
    fun x => by rw [← map_natCast (ZMod.castHom hd (ZMod p)), ZMod.natCast_zmod_val]
  rw [hc, ZMod.natCast_eq_zero_iff]
  simp only [zmod_zero, eq_comm (a := (0 : ZMod (p ^ (k + 1)))), exists_const]
  have hs : ∀ j, p ^ (k + 1) ∣ p ^ k * j ↔ p ∣ j := fun j => by
    rw [pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)]
  rw [zmod_dvd, hs]

private lemma order_cyclic_different (hp : Nat.Prime p) (hq : Nat.Prime q) (h : q ≠ p)
    (k l : ℕ) : order (ZMod (q ^ l)) (p ^ k) (p ^ (k + 1)) = 1 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  apply order_one
  intro a
  have hcop := ((Nat.coprime_primes hq hp).mpr h).pow l (k + 1)
  have hz := hcop.dvd_of_dvd_mul_left ((zmod_dvd _ _).mp a.property)
  rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val] at hz
  exact ⟨0, by rw [hz, smul_zero, smul_zero]⟩

private lemma order_cyclic_short {k l : ℕ} (h : l ≤ k) :
    order (ZMod (p ^ l)) (p ^ k) (p ^ (k + 1)) = 1 := by
  apply order_one
  intro a
  refine ⟨0, ?_⟩
  rw [smul_zero, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow p h),
    zero_mul]

private lemma order_cyclic_long (hp : Nat.Prime p) {k l : ℕ} (h : k + 1 < l) :
    order (ZMod (p ^ l)) (p ^ k) (p ^ (k + 1)) = 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  apply order_one
  intro a
  have h₀ : p ^ (k + 1) * p ∣ p ^ (k + 1) * a.val.val := by
    rw [← pow_succ]
    exact (Nat.pow_dvd_pow p h).trans ((zmod_dvd _ _).mp a.property)
  obtain ⟨t, ht⟩ := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) h₀
  have he : a.val = p • (t : ZMod (p ^ l)) := by
    rw [nsmul_eq_mul, ← Nat.cast_mul, ← ht, ZMod.natCast_zmod_val]
  exact ⟨t, by rw [he, ← mul_smul, pow_succ]⟩

/-- For primes `p`, `q`, `order (ZMod (q^l)) (p^k) (p^(k+1))` is `p` if `q = p` and `l = k + 1`,
and `1` otherwise. -/
theorem order_cyclic (hp : Nat.Prime p) (hq : Nat.Prime q) (k l : ℕ) :
    order (ZMod (q ^ l)) (p ^ k) (p ^ (k + 1)) =
      if q = p ∧ l = k + 1 then p else 1 := by
  by_cases h : q = p
  · subst q
    rcases lt_trichotomy l (k + 1) with hl | rfl | hl
    · rw [ite_eq_right (fun h => hl.ne h.2), order_cyclic_short (Nat.le_of_lt_succ hl)]
    · rw [ite_eq_left ⟨rfl, rfl⟩, order_cyclic_equal hp]
    · rw [ite_eq_right (fun h => hl.ne' h.2), order_cyclic_long hp hl]
  rw [ite_eq_right (fun he => h he.1), order_cyclic_different hp hq h]

/-- An isomorphism of `G` with a finite product of nontrivial cyclic groups of prime power order. -/
structure Factors (G : Type*) [AddCommGroup G] where
  /-- The index set of the factors. -/
  ι : Type
  /-- There are finitely many factors. -/
  fin : Fintype ι
  /-- The prime of a factor. -/
  p : ι → ℕ
  /-- The exponent of a factor minus one. -/
  k : ι → ℕ
  /-- Each `p i` is prime. -/
  prime : ∀ i, Nat.Prime (p i)
  /-- The isomorphism with the product of the groups `ZMod (p i ^ (k i + 1))`. -/
  form : G ≃+ ∀ i, ZMod (p i ^ (k i + 1))

attribute [instance] Factors.fin

instance [Finite G] : Nonempty (Factors G) := by
  classical
  obtain ⟨ι, _, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let I := {i : ι // e i ≠ 0}
  let A (i : ι) := ZMod (p i ^ e i)
  let r : (∀ i, A i) →+ (∀ i : I, A i.val) :=
    { toFun := fun x i => x i.val
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hb : Function.Bijective r := by
    constructor
    · intro x y he
      funext i
      by_cases h : e i = 0
      · have : Subsingleton (A i) := by simp only [A, h, pow_zero]; infer_instance
        exact Subsingleton.elim _ _
      · exact congrFun he ⟨i, h⟩
    · intro y
      use fun i => if h : e i ≠ 0 then y ⟨i, h⟩ else 0
      funext i
      exact dite_eq_left i.property
  refine ⟨⟨I, inferInstance, fun i => p i.val, fun i => e i.val - 1, fun i => hp _,
    (f.trans (DirectSum.addEquivProd _)).trans
      ((AddEquiv.ofBijective r hb).trans (AddEquiv.piCongrRight ?_))⟩⟩
  intro i
  dsimp only [A]
  rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero i.property)]

/-- The number of factors of order `p^(k+1)`. -/
def Factors.mult (F : Factors G) (p k : ℕ) : ℕ :=
  (Finset.univ.filter fun i => F.p i = p ∧ F.k i = k).card

/-- For a prime `p`, `order G (p^k) (p^(k+1))` is `p` to the number of factors of order
`p^(k+1)`. -/
theorem Factors.order_eq (F : Factors G) (hp : Nat.Prime p) (k : ℕ) :
    order G (p ^ k) (p ^ (k + 1)) = p ^ F.mult p k := by
  rw [order_congr F.form, order_pi]
  unfold mult
  simp only [fun i => order_cyclic hp (F.prime i) k (F.k i + 1), Nat.succ.injEq]
  rw [← Finset.prod_filter, Finset.prod_const]

end LGT.Ribbons
