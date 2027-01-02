/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.CubicDimer.Defs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith

/-!
# The number of states of the cubic dimer model with maximal winding

Let `Z` be the number of states of a layer (`layerCount`), and `N` the dimension of the sector with
maximal winding along `z` and the winding zero otherwise (`MaximalSector`), for a lattice of an even
number `2 m` of layers with `a × b` sites. Then
```
Z^{2m} / (2 m a b + 1)² ≤ N ≤ Z^{2m}
```
(`card_maximalSector_le`, `layerCount_pow_le`). So up to a power of the size the constraint on the
total winding does not matter, and all windings of the layers contribute to `N`.

The source, arXiv:2508.03802v1, `arXiv.tex`, lines 616-656, compares `N` with the number `n₀^{L_z}`
of the stacks of layers with winding zero (`zeroCount`), which it takes as the largest fragment,
and estimates `N` by the approximation that the windings `(±1, 0)` and `(0, ±1)` have as many states
as the winding zero.

**The proof.** After reversing the links in every second layer all layers have the same charges, and
the condition is that the total flux of the even layers is that of the odd layers
(`maximalSectorEquiv`). So `N = Σ_W N_W²`, where `N_W` is the number of stacks of `m` layers with
the total flux `W`, and the lower bound is the Cauchy–Schwarz inequality.
-/

open Finset

namespace LGT.CubicDimer

variable {a b m : ℕ} [NeZero a] [NeZero b] [NeZero m]

/-- The number of states of a layer. -/
noncomputable def layerCount (a b : ℕ) : ℕ := Nat.card (Layer a b 1)

/-- The number of states of a layer with total flux zero. -/
noncomputable def zeroCount (a b : ℕ) [NeZero a] [NeZero b] : ℕ :=
  Nat.card {e : Layer a b 1 // flux e.val = 0}

/-! ### Pairs with equal values -/

/-- The number of pairs with equal values of a function is at least the square of the number of
points divided by the number of values. -/
theorem sq_card_le_card_pairs {X G : Type*} [Finite X] (f : X → G) (S : Finset G)
    (hS : ∀ x, f x ∈ S) :
    Nat.card X ^ 2 ≤ S.card * Nat.card {p : X × X // f p.1 = f p.2} := by
  classical
  have := Fintype.ofFinite X
  have h1 : Nat.card X = ∑ g ∈ S, (univ.filter fun x ↦ f x = g).card := by
    rw [Nat.card_eq_fintype_card, ← card_univ]
    exact card_eq_sum_card_fiberwise fun x _ ↦ hS x
  have h2 : Nat.card {p : X × X // f p.1 = f p.2} =
      ∑ g ∈ S, (univ.filter fun x ↦ f x = g).card ^ 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_eq_sum_card_fiberwise (f := fun p : X × X ↦ f p.1) (t := S) fun p _ ↦ hS _]
    refine sum_congr rfl fun g _ ↦ ?_
    rw [sq, ← card_product]
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_product]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨rfl, h.symm⟩
    · rintro ⟨rfl, h⟩; exact ⟨h.symm, rfl⟩
  rw [h1, h2]
  exact sq_sum_le_card_mul_sum_sq

/-! ### Even and odd layers -/

theorem parity_add_one (z : ZMod (2 * m)) : parity (z + 1) = -parity z := by
  have hm := NeZero.pos m
  have h1 : (1 : ZMod (2 * m)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have hz := ZMod.val_lt z
  rw [parity, parity, ZMod.val_add, h1]
  by_cases h : z.val + 1 = 2 * m
  · rw [h, Nat.mod_self]
    obtain ⟨k, hk⟩ : ∃ k, z.val = 2 * k + 1 := ⟨m - 1, by omega⟩
    rw [hk, pow_succ, pow_mul]
    simp
  · rw [Nat.mod_eq_of_lt (by omega), pow_succ]
    ring

/-- The even layers. -/
abbrev Even' (m : ℕ) : Type := {z : ZMod (2 * m) // parity z = 1}

theorem parity_eq_or {n : ℕ} (z : ZMod n) : parity z = 1 ∨ parity z = -1 :=
  neg_one_pow_eq_or ℤ _

/-- The layers are the even ones and the ones above them. -/
def layersEquiv (m : ℕ) [NeZero m] : Even' m ⊕ Even' m ≃ ZMod (2 * m) where
  toFun := Sum.elim (fun z ↦ z.val) fun z ↦ z.val + 1
  invFun z := if h : parity z = 1 then .inl ⟨z, h⟩ else .inr ⟨z - 1, by
    have := parity_add_one (z - 1)
    rw [sub_add_cancel, (parity_eq_or z).resolve_left h] at this
    linarith⟩
  left_inv := by
    rintro (z | z)
    · simp [z.property]
    · have : ¬parity (z.val + 1) = 1 := by
        rw [parity_add_one, z.property]
        decide
      simp [this]
  right_inv z := by
    by_cases h : parity z = 1 <;> simp [h]

theorem card_even : Nat.card (Even' m) = m := by
  have h := Nat.card_congr (layersEquiv m)
  rw [Nat.card_sum, Nat.card_zmod] at h
  omega

/-- The layers with the two signs of the charges are identified by reversing all links. -/
def normalize {n : ℕ} (z : ZMod n) : Layer a b (parity z) ≃ Layer a b 1 where
  toFun e := ⟨if parity z = 1 then e.val else reverse e.val, fun r ↦ by
    split_ifs with h
    · rw [e.property, h]
    · rw [divergence_reverse, e.property, (parity_eq_or z).resolve_left h]
      ring⟩
  invFun e := ⟨if parity z = 1 then e.val else reverse e.val, fun r ↦ by
    split_ifs with h
    · rw [e.property, h]
    · rw [divergence_reverse, e.property, (parity_eq_or z).resolve_left h]
      ring⟩
  left_inv e := Subtype.ext (by dsimp only; split_ifs <;> simp [reverse_reverse])
  right_inv e := Subtype.ext (by dsimp only; split_ifs <;> simp [reverse_reverse])

theorem flux_normalize {n : ℕ} (z : ZMod n) (e : Layer a b (parity z)) (i : Fin 2) :
    flux (normalize z e).val i = parity z * flux e.val i := by
  by_cases h : parity z = 1
  · have h1 : (normalize z e).val = e.val := ite_eq_left h
    rw [h1]
    exact (one_mul _).symm.trans (congrArg (· * flux e.val i) h.symm)
  · have h1 : (normalize z e).val = reverse e.val := ite_eq_right h
    rw [h1, flux_reverse]
    exact (neg_one_mul _).symm.trans
      (congrArg (· * flux e.val i) ((parity_eq_or z).resolve_left h).symm)

/-- The states of the sector are the pairs of stacks of `m` equal layers with the same total flux.
-/
def maximalSectorEquiv : MaximalSector a b (2 * m) ≃
    {p : (Even' m → Layer a b 1) × (Even' m → Layer a b 1) //
      (fun i ↦ ∑ z, flux (p.1 z).val i) = fun i ↦ ∑ z, flux (p.2 z).val i} :=
  sectorEquiv.trans <|
    ((Equiv.piCongrRight fun z ↦ normalize z).trans
      (((layersEquiv m).symm.arrowCongr (Equiv.refl _)).trans
        (Equiv.sumArrowEquivProdArrow _ _ _))).subtypeEquiv fun f ↦ by
      rw [funext_iff]
      refine forall_congr' fun i ↦ ?_
      rw [← (layersEquiv m).sum_comp, Fintype.sum_sum_type, ← sub_eq_zero (b := ∑ z, _),
        sub_eq_add_neg, ← sum_neg_distrib]
      refine Eq.congr_left (congrArg₂ _ (sum_congr rfl fun z _ ↦ ?_) (sum_congr rfl fun z _ ↦ ?_))
      · change _ = flux (normalize z.val (f z.val)).val i
        exact ((flux_normalize _ _ _).trans
          ((congrArg (· * flux (f z.val).val i) z.property).trans (one_mul _))).symm
      · change _ = -flux (normalize (z.val + 1) (f (z.val + 1))).val i
        have h : parity (z.val + 1) = -1 := by rw [parity_add_one, z.property]
        exact (neg_eq_iff_eq_neg.2 ((flux_normalize _ _ _).trans
          ((congrArg (· * flux (f (z.val + 1)).val i) h).trans (neg_one_mul _)))).symm

/-- The states of the sector in which every layer has the flux zero are the stacks of such states of
the layers. -/
def zeroStacksEquiv {n : ℕ} [NeZero n] :
    {e : MaximalSector a b n // ∀ z, flux (layer e.val z) = 0} ≃
      (ZMod n → {e : Layer a b 1 // flux e.val = 0}) :=
  ((sectorEquiv.subtypeEquiv (q := fun f ↦ ∀ z, flux (f.val z).val = 0) fun _ ↦ Iff.rfl).trans <|
    (Equiv.subtypeSubtypeEquivSubtype fun {f} h i ↦ sum_eq_zero fun z _ ↦ congrFun (h z) i).trans <|
      (Equiv.subtypePiEquivPi (p := fun z (e : Layer a b (parity z)) ↦ flux e.val = 0))).trans <|
    Equiv.piCongrRight fun z ↦ (normalize z).subtypeEquiv fun e ↦ by
      have hz : parity z ≠ 0 := by rcases parity_eq_or z with h | h <;> rw [h] <;> decide
      rw [funext_iff, funext_iff]
      refine forall_congr' fun i ↦ ?_
      rw [flux_normalize]
      exact (mul_eq_zero_iff_left hz).symm

/-- There are `n₀ⁿ` states with `n` layers of flux zero, the number `N_largest` of the source,
lines 616-624. -/
theorem card_zeroStacks {n : ℕ} [NeZero n] :
    Nat.card {e : MaximalSector a b n // ∀ z, flux (layer e.val z) = 0} = zeroCount a b ^ n := by
  rw [Nat.card_congr zeroStacksEquiv, Nat.card_fun, Nat.card_zmod, zeroCount]

/-! ### The bounds -/

/-- The sector has at most `Z^{2m}` states. -/
theorem card_maximalSector_le :
    Nat.card (MaximalSector a b (2 * m)) ≤ layerCount a b ^ (2 * m) := by
  rw [Nat.card_congr maximalSectorEquiv]
  refine (Nat.card_le_card_of_injective _ Subtype.val_injective).trans (le_of_eq ?_)
  rw [Nat.card_prod, Nat.card_fun, card_even, layerCount, two_mul, pow_add]

theorem abs_flux_le {V ι : Type*} [Fintype V] (e : Orientation V ι) (i : ι) :
    |flux e i| ≤ Fintype.card V := by
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  simp [abs_intSign]

/-- The sector has at least `Z^{2m} / (2 m a b + 1)²` states. -/
theorem layerCount_pow_le : layerCount a b ^ (2 * m) ≤
    (2 * (m * (a * b)) + 1) ^ 2 * Nat.card (MaximalSector a b (2 * m)) := by
  classical
  have h := sq_card_le_card_pairs
    (fun (f : Even' m → Layer a b 1) (i : Fin 2) ↦ ∑ z, flux (f z).val i)
    (Fintype.piFinset fun _ ↦ Icc (-(m * (a * b) : ℕ) : ℤ) (m * (a * b) : ℕ)) fun f ↦ by
      rw [Fintype.mem_piFinset]
      intro i
      rw [mem_Icc, ← abs_le]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z _ ↦ abs_flux_le _ _).trans ?_)
      rw [sum_const, card_univ, ← Nat.card_eq_fintype_card, card_even]
      simp [ZMod.card]
  rw [← Nat.card_congr maximalSectorEquiv, Nat.card_fun, card_even, ← pow_mul, mul_comm m 2,
    Fintype.card_piFinset_const, Int.card_Icc] at h
  refine h.trans (le_of_eq ?_)
  congr 2
  omega

end LGT.CubicDimer
