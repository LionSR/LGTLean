/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Stark.Resonance
import LGTLean.Net.Leakage.ResonanceOrder

/-!
# Weights without resonances of second order

For the `ℤ₂` gauge theory of `LGTLean/Models/Z2Stark/Defs.lean` with the protection
`V Σ_j c_j (W_j - 1)`, one term of `H₀ + λ H₁` changes the `W_j` at the two sites of a bond, and two
terms on neighbouring bonds change them on three sites. The possible changes, divided by `2`, are
the vectors of the finite set `LGT.Z2Stark.localChanges`, and their negatives. The weights are
*nonresonant* (`LGT.Z2Stark.IsNonresonant`) if no such change on three neighbouring sites leaves the
value of the protection unchanged. This is a condition on three neighbouring weights at a time.

Two terms on disjoint bonds can also have opposite costs. They commute, and the two orders in which
they act have opposite denominators, so that their contributions to the second order cancel
(`LGT.Z2Stark.second_apply_eq_zero`). So for nonresonant weights the effective generators of the
orders `V⁰` and `V⁻¹` commute with every `W_j`, and for **every** state the leaving probability is
at most
```
C (1 / V + |t| / V²)²
```
for all times and all large `V` (`LGT.Z2Stark.exists_leaving_le`), on every set of bonds. It is of
the order `1 / V²` up to times of the order `V`, and it is small for all times that are small
against `V²`. For the weights `c_j = j` it is not small at times of the order `V`
(`LGTLean/Models/Z2Stark/FourSites.lean`, `LGTLean/Models/Z2Stark/ProductState.lean`).

The constant `C` depends on the number `L` of sites. Whether a bound uniform in `L` holds is open.

The argument is given for any matrix of terms on the bonds (`LGT.Z2Stark.IsBondModel`), so that it
also covers the model of arXiv:2108.02203v2
(`LGTLean/Models/Z2Pseudogenerator/PeriodicWeights.lean`).

## Main definitions

* `LGT.Z2Stark.localChanges`, `LGT.Z2Stark.IsNonresonant`, `LGT.Z2Stark.IsBondModel`.

## Main results

* `LGT.Z2Stark.exists_norm_flow_sub_le_of_isNonresonant`.
* `LGT.Z2Stark.exists_leaving_le`.
-/

open Finset ManyBody Matrix NormedSpace LGT.PeriodicAverage ProductFormula WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace Z2Stark

open QuantumLinkRing Z2Staircase Z2Pseudogenerator

variable {L : ℕ} [NeZero L] {B : Finset (Fin L)} {c : Fin L → ℝ} {p : Couplings}

/-- Half of the changes of the pseudogenerators on three neighbouring sites that two terms on the
two bonds between them can make, up to a common sign. -/
def localChanges : Finset (ℤ × ℤ × ℤ) :=
  {(0, 0, 2), (0, 1, -1), (0, 1, 1), (0, 2, -2), (0, 2, 0), (1, -2, -1), (1, -2, 1),
    (1, -1, -2), (1, -1, 0), (1, -1, 2), (1, 0, -1), (1, 0, 1), (1, 1, -2), (1, 1, 0),
    (1, 2, -1), (2, -2, 0), (2, -1, -1), (2, -1, 1), (2, 0, -2), (2, 0, 0), (2, 1, -1)}

/-- **Weights without resonances of second order**: no change of the pseudogenerators by two terms
on the bonds `l` and `l + 1` leaves the protection unchanged. The changes with the last entry `0`
need only the bond `l`. -/
def IsNonresonant (B : Finset (Fin L)) (c : Fin L → ℝ) : Prop :=
  ∀ l ∈ B, ∀ d ∈ localChanges, (d.2.2 = 0 ∨ l + 1 ∈ B) →
    (d.1 : ℝ) * c l + d.2.1 * c (l + 1) + d.2.2 * c (l + 1 + 1) ≠ 0

/-! ### The change of the pseudogenerators on three sites -/

/-- The value `s t + 2 n` of a pseudogenerator, for the values `s`, `t` of `τˣ` on the links before
and after the site and the occupation `n`. -/
def bondVal (s t n : Bool) : ℤ := sgn s * sgn t + 2 * n.toNat

/-- **Terms on the bonds `B` of a chain, and pseudogenerators.** The matrix `M` has no element
between different configurations that are not neighbours on a bond of `B`, and its elements between
neighbours depend only on the link and the two sites of the bond. The functions `W_j` are
`τ_{j-1} τ_j + 2 n_j`, where the link before the site `j` may have a fixed value if `B` has no bond
that ends at `j`. -/
structure IsBondModel (B : Finset (Fin L)) (M : Matrix (Config L) (Config L) ℂ)
    (W : Fin L → Config L → ℤ) where
  /-- Elements between different configurations come from one bond. -/
  near : ∀ {x y}, x ≠ y → M x y ≠ 0 → ∃ l ∈ B, IsNear l x y
  /-- They depend on the bond only. -/
  congr : ∀ {l}, l ∈ B → ∀ {x y x' y'}, x ≠ y → x' ≠ y' → IsNear l x y → IsNear l x' y' →
    (x.1 l = x'.1 l ∧ x.2 l = x'.2 l ∧ x.2 (l + 1) = x'.2 (l + 1)) →
    (y.1 l = y'.1 l ∧ y.2 l = y'.2 l ∧ y.2 (l + 1) = y'.2 (l + 1)) → M x y = M x' y'
  /-- The value of `τˣ` on the link before a site. -/
  prev : Fin L → Config L → Bool
  prev_add_one : ∀ l ∈ B, ∀ x, prev (l + 1) x = x.1 l
  prev_congr : ∀ {j x y}, x.1 (j - 1) = y.1 (j - 1) → prev j x = prev j y
  val_eq : ∀ j x, W j x = bondVal (prev j x) (x.1 j) (x.2 j)

/-- The value of the protection `Σ_j c_j (W_j - 1)`. -/
def level (c : Fin L → ℝ) (W : Fin L → Config L → ℤ) (b : Config L) : ℝ :=
  ∑ j, c j * ((W j b : ℝ) - 1)

private theorem local_change : ∀ p q s t n₀ n₁ n₂ s' t' m₀ m₁ m₂ : Bool,
    n₀.toNat + n₁.toNat + n₂.toNat = m₀.toNat + m₁.toNat + m₂.toNat →
    (m₀.toNat ≤ n₀.toNat + n₁.toNat ∧ n₀.toNat + n₁.toNat ≤ m₀.toNat + 1 ∨
      n₀.toNat ≤ m₀.toNat + m₁.toNat ∧ m₀.toNat + m₁.toNat ≤ n₀.toNat + 1) →
    (bondVal p s n₀ = bondVal p s' m₀ ∧ bondVal s t n₁ = bondVal s' t' m₁ ∧
      bondVal t q n₂ = bondVal t' q m₂) ∨
    ∃ d ∈ localChanges, ∃ e : Bool,
      bondVal p s n₀ - bondVal p s' m₀ = 2 * sgn e * d.1 ∧
        bondVal s t n₁ - bondVal s' t' m₁ = 2 * sgn e * d.2.1 ∧
        bondVal t q n₂ - bondVal t' q m₂ = 2 * sgn e * d.2.2 := by
  decide +kernel

section General

variable {M : Matrix (Config L) (Config L) ℂ} {W : Fin L → Config L → ℤ}

theorem IsBondModel.eq_of_agree (hM : IsBondModel B M W) {x y : Config L} {j : Fin L}
    (h1 : x.1 (j - 1) = y.1 (j - 1)) (h2 : x.1 j = y.1 j) (h3 : x.2 j = y.2 j) : W j x = W j y := by
  rw [hM.val_eq, hM.val_eq, hM.prev_congr h1, h2, h3]

theorem add_two_ne (hL : 3 ≤ L) (l : Fin L) : l + 1 + 1 ≠ l := fun e ↦ by
  rw [add_assoc, add_eq_left] at e
  have h := congrArg Fin.val e
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt hL] at h
  simp at h

/-- Two configurations that differ on three neighbouring sites and the two links between them have
the same pseudogenerators if they are on one level of nonresonant weights. -/
private theorem val_eq_of_local (hM : IsBondModel B M W) (hL : 3 ≤ L) (hc : IsNonresonant B c)
    {l : Fin L}
    (hl : l ∈ B) {x y : Config L} (hn : level c W x = level c W y)
    (h1 : ∀ j, j ≠ l → j ≠ l + 1 → x.1 j = y.1 j)
    (h2 : ∀ j, j ≠ l → j ≠ l + 1 → j ≠ l + 1 + 1 → x.2 j = y.2 j)
    (h3 : (x.2 l).toNat + (x.2 (l + 1)).toNat + (x.2 (l + 1 + 1)).toNat =
      (y.2 l).toNat + (y.2 (l + 1)).toNat + (y.2 (l + 1 + 1)).toNat)
    (h4 : (y.2 l).toNat ≤ (x.2 l).toNat + (x.2 (l + 1)).toNat ∧
        (x.2 l).toNat + (x.2 (l + 1)).toNat ≤ (y.2 l).toNat + 1 ∨
      (x.2 l).toNat ≤ (y.2 l).toNat + (y.2 (l + 1)).toNat ∧
        (y.2 l).toNat + (y.2 (l + 1)).toNat ≤ (x.2 l).toNat + 1)
    (h5 : l + 1 ∈ B ∨ x.1 (l + 1) = y.1 (l + 1) ∧ x.2 (l + 1 + 1) = y.2 (l + 1 + 1)) (j : Fin L) :
    W j x = W j y := by
  have n1 := add_one_ne_self (by omega : 2 ≤ L) l
  have n2 := add_one_ne_self (by omega : 2 ≤ L) (l + 1)
  have n3 := add_two_ne hL l
  have m1 : l - 1 ≠ l := fun e ↦ n1 (sub_eq_iff_eq_add.mp e).symm
  have m2 : l - 1 ≠ l + 1 := fun e ↦ n3 (sub_eq_iff_eq_add.mp e).symm
  have hoff : ∀ j, j ≠ l → j ≠ l + 1 → j ≠ l + 1 + 1 → W j x = W j y :=
    fun j j0 j1 j2 ↦ hM.eq_of_agree (h1 _ (fun e ↦ j1 (sub_eq_iff_eq_add.mp e))
      fun e ↦ j2 (sub_eq_iff_eq_add.mp e)) (h1 _ j0 j1) (h2 _ j0 j1 j2)
  have hy1 : hM.prev l x = hM.prev l y := hM.prev_congr (h1 _ m1 m2)
  have hy2 : x.1 (l + 1 + 1) = y.1 (l + 1 + 1) := h1 _ n3 n2
  have e1 : ∀ z : Config L, W (l + 1) z = bondVal (z.1 l) (z.1 (l + 1)) (z.2 (l + 1)) := fun z ↦ by
    rw [hM.val_eq, hM.prev_add_one l hl]
  -- the third site, which the second term changes only if its bond is in `B`
  have e2 : W (l + 1 + 1) x - W (l + 1 + 1) y =
      bondVal (x.1 (l + 1)) (y.1 (l + 1 + 1)) (x.2 (l + 1 + 1)) -
        bondVal (y.1 (l + 1)) (y.1 (l + 1 + 1)) (y.2 (l + 1 + 1)) := by
    rcases h5 with h | h
    · rw [hM.val_eq, hM.val_eq, hM.prev_add_one _ h, hM.prev_add_one _ h, hy2]
    · rw [h.1, h.2, sub_self, hM.eq_of_agree (by rw [add_sub_cancel_right]; exact h.1) hy2 h.2,
        sub_self]
  have h6 := local_change (hM.prev l x) (x.1 (l + 1 + 1)) (x.1 l) (x.1 (l + 1)) (x.2 l)
    (x.2 (l + 1)) (x.2 (l + 1 + 1)) (y.1 l) (y.1 (l + 1)) (y.2 l) (y.2 (l + 1))
    (y.2 (l + 1 + 1)) h3 h4
  rw [← hM.val_eq, hy1, ← hM.val_eq, ← e1, ← e1, hy2, ← e2,
    ← sub_eq_zero (b := bondVal (y.1 (l + 1)) (y.1 (l + 1 + 1)) (y.2 (l + 1 + 1))), ← e2,
    sub_eq_zero] at h6
  rcases h6 with ⟨a0, a1, a2⟩ | ⟨d, hd, e, a0, a1, a2⟩
  · by_cases j0 : j = l
    · rw [j0, a0]
    by_cases j1 : j = l + 1
    · rw [j1, a1]
    by_cases j2 : j = l + 1 + 1
    · rw [j2, a2]
    exact hoff j j0 j1 j2
  · exfalso
    have hs : (sgn e : ℝ) ≠ 0 := by cases e <;> simp [sgn]
    refine hc l hl d hd (h5.symm.imp_left fun h ↦ ?_) ?_
    · rw [e2, h.1, h.2, sub_self, eq_comm] at a2
      cases e <;> simpa [sgn] using a2
    · have h7 : level c W x - level c W y = ∑ j ∈ {l, l + 1, l + 1 + 1},
          c j * ((W j x : ℝ) - W j y) := by
        rw [level, level, ← sum_sub_distrib]
        rw [← sum_subset (subset_univ {l, l + 1, l + 1 + 1}) fun j _ hj ↦ ?_]
        · exact sum_congr rfl fun j _ ↦ by ring
        · simp only [mem_insert, mem_singleton, not_or] at hj
          rw [hoff j hj.1 hj.2.1 hj.2.2]
          ring
      rw [hn, sub_self, sum_insert (by simp [n1.symm, n3.symm]), sum_pair n2.symm] at h7
      have b0 : (W l x : ℝ) - W l y = 2 * sgn e * d.1 := by exact_mod_cast a0
      have b1 : (W (l + 1) x : ℝ) - W (l + 1) y = 2 * sgn e * d.2.1 := by
        exact_mod_cast a1
      have b2 : (W (l + 1 + 1) x : ℝ) - W (l + 1 + 1) y = 2 * sgn e * d.2.2 := by
        exact_mod_cast a2
      rw [b0, b1, b2] at h7
      have h8 : (2 * sgn e : ℝ) * (d.1 * c l + d.2.1 * c (l + 1) + d.2.2 * c (l + 1 + 1)) = 0 := by
        linarith
      exact (mul_eq_zero.mp h8).resolve_left (mul_ne_zero two_ne_zero hs)

/-! ### Two terms -/

theorem exists_mem_isNear_of_amp_ne_zero (hL : 2 ≤ L) {b b' : Config L} (hb : b ≠ b')
    (h : amp B p b b' ≠ 0) : ∃ l ∈ B, IsNear l b b' := by
  rw [amp, ite_eq_right hb, zero_add] at h
  obtain ⟨l, hl, hl'⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨l, hl, isNear_of_entry_ne_zero hL hl'⟩

omit [NeZero L] in
private theorem bool_eq_of_toNat {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  cases a <;> cases b <;> simp_all

/-- Two different configurations are neighbours on one bond only. -/
theorem isNear_unique (hL : 3 ≤ L) {l l' : Fin L} {x y : Config L} (hxy : x ≠ y)
    (h : IsNear l x y) (h' : IsNear l' x y) : l = l' := by
  by_contra hne
  have n1 := add_one_ne_self (by omega : 2 ≤ L) l
  refine hxy (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_))
  · by_cases hj : j = l
    · exact h'.1 j fun e ↦ hne (hj.symm.trans e)
    · exact h.1 j hj
  · have hs := h.2.2
    -- one of the two sites of `l` is not a site of `l'`
    have key : x.2 l = y.2 l ∧ x.2 (l + 1) = y.2 (l + 1) := by
      by_cases h1 : l = l' + 1
      · have h2 : x.2 (l + 1) = y.2 (l + 1) := h'.2.1 _
          (fun e ↦ add_two_ne hL l' (by rw [← h1, e])) fun e ↦ hne (add_right_cancel e)
        rw [h2] at hs
        exact ⟨bool_eq_of_toNat (by omega), h2⟩
      · have h2 : x.2 l = y.2 l := h'.2.1 _ hne h1
        rw [h2] at hs
        exact ⟨h2, bool_eq_of_toNat (by omega)⟩
    by_cases j0 : j = l
    · rw [j0, key.1]
    by_cases j1 : j = l + 1
    · rw [j1, key.2]
    exact h.2.1 j j0 j1

/-- The matrix element between two neighbouring configurations comes from one bond. -/
theorem amp_eq_entry (hL : 3 ≤ L) {l : Fin L} (hl : l ∈ B) {x y : Config L} (hxy : x ≠ y)
    (h : IsNear l x y) : amp B p x y = entry p l x y := by
  rw [amp, ite_eq_right hxy, zero_add, sum_eq_single_of_mem l hl fun l' _ hne ↦ ?_]
  by_contra h0
  exact hne (isNear_unique hL hxy h (isNear_of_entry_ne_zero (by omega) h0)).symm

/-- The matrix element of a bond depends only on the link and the two sites of the bond. -/
theorem entry_congr (hL : 2 ≤ L) {l : Fin L} {x y x' y' : Config L} (h : IsNear l x y)
    (h' : IsNear l x' y') (hx : x.1 l = x'.1 l ∧ x.2 l = x'.2 l ∧ x.2 (l + 1) = x'.2 (l + 1))
    (hy : y.1 l = y'.1 l ∧ y.2 l = y'.2 l ∧ y.2 (l + 1) = y'.2 (l + 1)) :
    entry p l x y = entry p l x' y' := by
  have h1 : ∀ {x y : Config L}, IsNear l x y → ∀ (u : Bool) (v : Bool),
      ((if u then !x.1 l else x.1 l) = y.1 l ∧ (if v then !x.2 l else x.2 l) = y.2 l ∧
        (if v then !x.2 (l + 1) else x.2 (l + 1)) = y.2 (l + 1) ↔
      ((fun j ↦ if u = true ∧ j = l then !x.1 j else x.1 j),
        (fun j ↦ if v = true ∧ (j = l ∨ j = l + 1) then !x.2 j else x.2 j)) = y) :=
    fun {x y} h u v ↦ by
      constructor
      · rintro ⟨a1, a2, a3⟩
        refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
        · by_cases j0 : j = l
          · subst j0
            simpa using a1
          · simpa [j0] using h.1 j j0
        · by_cases j0 : j = l
          · subst j0
            simpa using a2
          by_cases j1 : j = l + 1
          · subst j1
            simpa using a3
          · simpa [j0, j1] using h.2.1 j j0 j1
      · rintro rfl
        simp
  have e1 : ∀ x : Config L, flipLink l x = ((fun j ↦ if true = true ∧ j = l then !x.1 j else x.1 j),
      (fun j ↦ if false = true ∧ (j = l ∨ j = l + 1) then !x.2 j else x.2 j)) := fun x ↦ by
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · by_cases j0 : j = l
      · simp [flipLink, j0]
      · simp [flipLink, j0]
    · simp [flipLink]
  have e2 : ∀ x : Config L, swapSites l x =
      ((fun j ↦ if false = true ∧ j = l then !x.1 j else x.1 j),
      (fun j ↦ if true = true ∧ (j = l ∨ j = l + 1) then !x.2 j else x.2 j)) := fun x ↦ by
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · simp [swapSites]
    · rw [swapSites_site hL]
      simp
  have e3 : ∀ x : Config L, flipLink l (swapSites l x) =
      ((fun j ↦ if true = true ∧ j = l then !x.1 j else x.1 j),
      (fun j ↦ if true = true ∧ (j = l ∨ j = l + 1) then !x.2 j else x.2 j)) := fun x ↦ by
    rw [e1, e2]
    simp
  have k1 : flipLink l x = y ↔ flipLink l x' = y' := by
    rw [e1, e1, ← h1 h true false, ← h1 h' true false, hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
  have k2 : swapSites l x = y ↔ swapSites l x' = y' := by
    rw [e2, e2, ← h1 h false true, ← h1 h' false true, hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
  have k3 : flipLink l (swapSites l x) = y ↔ flipLink l (swapSites l x') = y' := by
    rw [e3, e3, ← h1 h true true, ← h1 h' true true, hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
  simp only [entry, k1, k2, k3, hopAmp, hx.1, hx.2.1, hx.2.2]

/-- The intermediate configuration with the two terms in the opposite order: at every link and site
where `k` has the value of `x` it has the value of `y`, and conversely. -/
def reversed (x y k : Config L) : Config L :=
  (fun j ↦ xor (xor (x.1 j) (y.1 j)) (k.1 j), fun j ↦ xor (xor (x.2 j) (y.2 j)) (k.2 j))

omit [NeZero L] in
theorem reversed_reversed (x y k : Config L) : reversed x y (reversed x y k) = k := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
  · simp only [reversed]
    cases x.1 j <;> cases y.1 j <;> cases k.1 j <;> rfl
  · simp only [reversed]
    cases x.2 j <;> cases y.2 j <;> cases k.2 j <;> rfl

/-- The contribution of an intermediate configuration to the second order. -/
def secondTerm (n : Config L → ℝ) (M : Matrix (Config L) (Config L) ℂ) (x y k : Config L) : ℂ :=
  if n k = n y then 0 else M x k * M k y / ((n y - n k : ℝ) : ℂ)

theorem IsNear.symm {l : Fin L} {x y : Config L} (h : IsNear l x y) : IsNear l y x :=
  ⟨fun j hj ↦ (h.1 j hj).symm, fun j h1 h2 ↦ (h.2.1 j h1 h2).symm, h.2.2.symm⟩

/-- Terms on one bond, or on a bond and the next one, do not leave a sector on one level. -/
private theorem val_eq_of_near (hM : IsBondModel B M W) (hL : 3 ≤ L) (hc : IsNonresonant B c)
    {l l' : Fin L}
    (hl : l ∈ B) (hl' : l' ∈ B) (hll : l' = l ∨ l' = l + 1) {x y k : Config L}
    (hn : level c W x = level c W y) (h : IsNear l x k) (h' : IsNear l' k y) (j : Fin L) :
    W j x = W j y := by
  have n1 := add_one_ne_self (by omega : 2 ≤ L) l
  have n2 := add_one_ne_self (by omega : 2 ≤ L) (l + 1)
  have n3 := add_two_ne hL l
  have b : ∀ (z : Config L) j, (z.2 j).toNat ≤ 1 := fun z j ↦ Bool.toNat_le _
  have s1 := h.2.2
  have s2 := h'.2.2
  have s3 := congrArg Bool.toNat (h.2.1 (l + 1 + 1) n3 n2)
  rcases hll with rfl | rfl
  · have s4 := h'.2.1 (l' + 1 + 1) n3 n2
    have s5 := congrArg Bool.toNat s4
    refine val_eq_of_local hM hL hc hl hn (fun j j0 _ ↦ (h.1 j j0).trans (h'.1 j j0))
      (fun j j0 j1 _ ↦ (h.2.1 j j0 j1).trans (h'.2.1 j j0 j1)) (by omega)
      (Or.inl ⟨by omega, ?_⟩) (Or.inr ⟨(h.1 _ n1).trans (h'.1 _ n1),
        (h.2.1 _ n3 n2).trans s4⟩) j
    have := b y (l' + 1)
    omega
  · have s4 := congrArg Bool.toNat (h'.2.1 l n1.symm n3.symm)
    refine val_eq_of_local hM hL hc hl hn (fun j j0 j1 ↦ (h.1 j j0).trans (h'.1 j j1))
      (fun j j0 j1 j2 ↦ (h.2.1 j j0 j1).trans (h'.2.1 j j1 j2)) (by omega)
      (Or.inl ⟨by omega, ?_⟩) (Or.inl hl') j
    have := b k (l + 1)
    omega

/-- **Two terms on disjoint bonds**: the contributions of the two orders cancel. -/
private theorem secondTerm_reversed (hM : IsBondModel B M W) (hL : 3 ≤ L) (hc : IsNonresonant B c)
    {x y k : Config L}
    (hn : level c W x = level c W y) (hw : ∃ j, W j x ≠ W j y)
    (hk : secondTerm (level c W) M x y k ≠ 0) :
    secondTerm (level c W) M x y (reversed x y k) = -secondTerm (level c W) M x y k := by
  obtain ⟨j₀, hj₀⟩ := hw
  have hk0 := hk
  rw [secondTerm] at hk
  split_ifs at hk with hky
  · exact absurd rfl hk
  have h3 := left_ne_zero_of_mul (left_ne_zero_of_mul hk)
  have h4 := right_ne_zero_of_mul (left_ne_zero_of_mul hk)
  have nx : x ≠ k := fun e ↦ hky (by rw [← e, hn])
  have ny : k ≠ y := fun e ↦ hky (by rw [e])
  obtain ⟨l, hl, h⟩ := hM.near nx h3
  obtain ⟨l', hl', h'⟩ := hM.near ny h4
  have d1 : l' ≠ l := fun e ↦ hj₀ (val_eq_of_near hM hL hc hl hl' (Or.inl e) hn h h' j₀)
  have d2 : l' ≠ l + 1 := fun e ↦ hj₀ (val_eq_of_near hM hL hc hl hl' (Or.inr e) hn h h' j₀)
  have d3 : l ≠ l' + 1 := fun e ↦ hj₀ (val_eq_of_near hM hL hc hl' hl (Or.inr e) hn.symm
    h'.symm h.symm j₀).symm
  have d4 : l + 1 ≠ l' + 1 := fun e ↦ d1 (add_right_cancel e).symm
  set k' := reversed x y k with hk'
  have r1 : ∀ a b : Bool, xor (xor a b) a = b := by decide
  have r2 : ∀ a b : Bool, xor (xor a b) b = a := by decide
  -- where the values of `k` and of `k'` come from
  have a1 : ∀ j, j ≠ l → x.1 j = k.1 j ∧ k'.1 j = y.1 j := fun j hj ↦ by
    have e := h.1 j hj
    exact ⟨e, by simp only [hk', reversed, e, r1]⟩
  have a2 : ∀ j, j ≠ l' → k.1 j = y.1 j ∧ k'.1 j = x.1 j := fun j hj ↦ by
    have e := h'.1 j hj
    exact ⟨e, by simp only [hk', reversed, e, r2]⟩
  have a3 : ∀ j, j ≠ l → j ≠ l + 1 → x.2 j = k.2 j ∧ k'.2 j = y.2 j := fun j j0 j1 ↦ by
    have e := h.2.1 j j0 j1
    exact ⟨e, by simp only [hk', reversed, e, r1]⟩
  have a4 : ∀ j, j ≠ l' → j ≠ l' + 1 → k.2 j = y.2 j ∧ k'.2 j = x.2 j := fun j j0 j1 ↦ by
    have e := h'.2.1 j j0 j1
    exact ⟨e, by simp only [hk', reversed, e, r2]⟩
  have u0 := a4 l d1.symm d3
  have u1 := a4 (l + 1) d2.symm d4
  have v0 := a3 l' d1 d2
  have v1 := a3 (l' + 1) d3.symm d4.symm
  have g : IsNear l k' y := ⟨fun j hj ↦ (a1 j hj).2, fun j j0 j1 ↦ (a3 j j0 j1).2, by
    rw [u0.2, u1.2, ← u0.1, ← u1.1, h.2.2]⟩
  have g' : IsNear l' x k' := ⟨fun j hj ↦ (a2 j hj).2.symm, fun j j0 j1 ↦ (a4 j j0 j1).2.symm, by
    rw [v0.2, v1.2, v0.1, v1.1, h'.2.2]⟩
  have nx' : x ≠ k' := fun e ↦ ny (by
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · have e1 := congrFun (congrArg Prod.fst e) j
      simp only [hk', reversed] at e1
      revert e1
      cases x.1 j <;> cases y.1 j <;> cases k.1 j <;> simp
    · have e1 := congrFun (congrArg Prod.snd e) j
      simp only [hk', reversed] at e1
      revert e1
      cases x.2 j <;> cases y.2 j <;> cases k.2 j <;> simp)
  have ny' : k' ≠ y := fun e ↦ nx (by
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · have e1 := congrFun (congrArg Prod.fst e) j
      simp only [hk', reversed] at e1
      revert e1
      cases x.1 j <;> cases y.1 j <;> cases k.1 j <;> simp
    · have e1 := congrFun (congrArg Prod.snd e) j
      simp only [hk', reversed] at e1
      revert e1
      cases x.2 j <;> cases y.2 j <;> cases k.2 j <;> simp)
  have m1 : M x k = M k' y :=
    hM.congr hl nx ny' h g ⟨(a2 l d1.symm).2.symm, u0.2.symm, u1.2.symm⟩
      ⟨(a2 l d1.symm).1, u0.1, u1.1⟩
  have m2 : M k y = M x k' :=
    hM.congr hl' ny nx' h' g' ⟨(a1 l' d1).1.symm, v0.1.symm, v1.1.symm⟩
      ⟨(a1 l' d1).2.symm, v0.2.symm, v1.2.symm⟩
  have m3 : level c W x - level c W k = level c W k' - level c W y := by
    simp only [level, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = l ∨ j = l + 1
    · have c1 : j ≠ l' := by
        rcases hj with rfl | rfl
        · exact d1.symm
        · exact d2.symm
      have c2 : j - 1 ≠ l' := fun e ↦ by
        have e' := sub_eq_iff_eq_add.mp e
        rcases hj with rfl | rfl
        · exact d3 e'
        · exact d4 e'
      have c3 : j ≠ l' + 1 := fun e ↦ c2 (sub_eq_iff_eq_add.mpr e)
      rw [hM.eq_of_agree (a2 _ c2).1 (a2 _ c1).1 (a4 _ c1 c3).1,
        hM.eq_of_agree (a2 _ c2).2 (a2 _ c1).2 (a4 _ c1 c3).2]
    · rw [not_or] at hj
      have c2 : j - 1 ≠ l := fun e ↦ hj.2 (sub_eq_iff_eq_add.mp e)
      rw [hM.eq_of_agree (a1 _ c2).1 (a1 _ hj.1).1 (a3 _ hj.1 hj.2).1,
        hM.eq_of_agree (a1 _ c2).2 (a1 _ hj.1).2 (a3 _ hj.1 hj.2).2]
      ring
  have h5 : level c W k' ≠ level c W y := fun e ↦ hky (by linarith)
  rw [secondTerm, secondTerm, ite_eq_right h5, ite_eq_right hky, ← m1, ← m2,
    show level c W y - level c W k' = -(level c W y - level c W k) by linarith,
    Complex.ofReal_neg, div_neg, mul_comm (M k y)]

/-- **The second order does not leave a sector**: for nonresonant weights the matrix element of
`M 𝒮(M)` between two configurations on one level with different pseudogenerators vanishes. -/
theorem second_apply_eq_zero (hM : IsBondModel B M W) (hL : 3 ≤ L) (hc : IsNonresonant B c)
    {x y : Config L} (hn : level c W x = level c W y) (hw : ∃ j, W j x ≠ W j y) :
    (M * levelPrimitive (level c W) M) x y = 0 := by
  have h1 : (M * levelPrimitive (level c W) M) x y = ∑ k, secondTerm (level c W) M x y k := by
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [levelPrimitive, of_apply, secondTerm]
    split_ifs with h
    · simp [h]
    · ring
  have h2 : ∀ k, secondTerm (level c W) M x y k +
      secondTerm (level c W) M x y (reversed x y k) = 0 := fun k ↦ by
    by_cases h : secondTerm (level c W) M x y k = 0
    · by_cases h' : secondTerm (level c W) M x y (reversed x y k) = 0
      · rw [h, h', add_zero]
      · have h3 := secondTerm_reversed hM hL hc hn hw h'
        rw [reversed_reversed] at h3
        rw [h3, neg_add_cancel]
    · rw [secondTerm_reversed hM hL hc hn hw h, add_neg_cancel]
  have h3 : ∑ k, secondTerm (level c W) M x y (reversed x y k) =
      ∑ k, secondTerm (level c W) M x y k :=
    Equiv.sum_comp (Function.Involutive.toPerm _ (reversed_reversed x y))
      (secondTerm (level c W) M x y)
  have h4 := sum_congr rfl fun k (_ : k ∈ univ) ↦ h2 k
  rw [sum_add_distrib, h3, sum_const_zero] at h4
  rw [h1]
  exact self_eq_neg.mp (eq_neg_of_add_eq_zero_left h4)

/-- The first order does not leave a sector. -/
theorem first_apply_eq_zero (hM : IsBondModel B M W) (hL : 3 ≤ L) (hc : IsNonresonant B c)
    {x y : Config L} (hn : level c W x = level c W y) (hw : ∃ j, W j x ≠ W j y) : M x y = 0 := by
  by_contra h
  obtain ⟨j, hj⟩ := hw
  obtain ⟨l, hl, hn'⟩ := hM.near (fun e ↦ hj (by rw [e])) h
  exact hj (val_eq_of_near hM hL hc hl hl (Or.inl rfl) hn hn'
    ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, rfl⟩ j)

/-- **Nonresonant weights conserve every function of the `W_j` for times that are small against
`V²`**: for `L ≥ 3`, a Hermitian matrix `M` of terms on the bonds `B` and weights that are
nonresonant on `B`, there are `C` and `V₀` such that `‖τ_t(G) - G‖ ≤ C (1 / V + |t| / V²)` under
`M + V Σ_j c_j (W_j - 1)`, for the diagonal matrix `G` of a function of `(W_j)_j`. -/
theorem exists_norm_flow_sub_le_of_isNonresonant (hM : IsBondModel B M W) (hMh : M.IsHermitian)
    (hL : 3 ≤ L) (hc : IsNonresonant B c) (f : (Fin L → ℤ) → ℂ) :
    ∃ C V₀ : ℝ, 0 ≤ C ∧ 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V → ∀ t : ℝ,
      ‖flow (M + V • diagonalReal (level c W)) t (diagonal fun b ↦ f fun j ↦ W j b) -
        diagonal fun b ↦ f fun j ↦ W j b‖ ≤ C * (1 / V + |t| / V ^ 2) := by
  have key : ∀ {X : Matrix (Config L) (Config L) ℂ}, (∀ x y,
      level c W x = level c W y → (∃ j, W j x ≠ W j y) → X x y = 0) →
      Commute (levelPart (level c W) X) (diagonal fun b ↦ f fun j ↦ W j b) := fun {X} hX ↦ by
    rw [commute_iff_eq]
    ext x y
    rw [mul_diagonal, diagonal_mul, levelPart, of_apply]
    by_cases hxy : (fun j ↦ W j x) = fun j ↦ W j y
    · rw [hxy, mul_comm]
    · have h2 : (if level c W x = level c W y then X x y else 0) = 0 := by
        split_ifs with h1
        · exact hX x y h1 (Function.ne_iff.mp hxy)
        · rfl
      rw [h2, mul_zero, zero_mul]
  refine exists_norm_flow_sub_le_of_order hMh ?_ fun m hm ↦ ?_
  · rw [commute_iff_eq, diagonalReal, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp only [mul_comm]
  · interval_cases m
    · rw [effectiveOrder_zero]
      exact key fun x y ↦ first_apply_eq_zero hM hL hc
    · rw [effectiveOrder_one]
      exact key fun x y ↦ second_apply_eq_zero hM hL hc

end General

/-- **The model of the source is a bond model.** -/
def isBondModel_total (hL : 3 ≤ L) (B : Finset (Fin L)) (p : Couplings) :
    IsBondModel B (total B p) pseudoVal where
  near hxy h := by
    rw [total_apply (by omega)] at h
    exact exists_mem_isNear_of_amp_ne_zero (by omega) hxy (Complex.ofReal_ne_zero.mp h)
  congr {_} hl {x y x' y'} hxy hxy' h h' hx hy := by
    rw [total_apply (by omega), total_apply (by omega), amp_eq_entry hL hl hxy h,
      amp_eq_entry hL hl hxy' h', entry_congr (by omega) h h' hx hy]
  prev j x := x.1 (j - 1)
  prev_add_one l _ x := by rw [add_sub_cancel_right]
  prev_congr h := h
  val_eq _ _ := rfl

/-! ### The leaving probability -/

omit [NeZero L] in
/-- **What leaves the range of an almost conserved projection is small**: if `P χ = χ`, then
`‖e^{-itH} χ - P e^{-itH} χ‖ ≤ ‖τ_t(P) - P‖ ‖χ‖`. -/
theorem norm_evolved_sub_le {H P : Matrix (Config L) (Config L) ℂ} (hH : H.IsHermitian)
    {χ : Config L → ℂ} (hP : P *ᵥ χ = χ) (t : ℝ) :
    ‖toLp 2 (exp ((-t) • (Complex.I • H)) *ᵥ χ -
      P *ᵥ (exp ((-t) • (Complex.I • H)) *ᵥ χ))‖ ≤ ‖flow H t P - P‖ * ‖toLp 2 χ‖ := by
  set U := exp ((-t) • (Complex.I • H)) with hU
  have hUu : U ∈ unitary (Matrix (Config L) (Config L) ℂ) := exp_smul_I_smul_mem_unitary hH (-t)
  have hUs : U * exp (t • (Complex.I • H)) = 1 := by
    let _ : NormedAlgebra ℚ (Matrix (Config L) (Config L) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
    have h := exp_smul_mul_exp_neg_smul (Complex.I • H) (-t)
    rwa [neg_neg] at h
  have e2 : U * flow H t P = P * U := by rw [flow, ← mul_assoc, ← mul_assoc, hUs, one_mul]
  have e1 : U *ᵥ χ - P *ᵥ (U *ᵥ χ) = -(U *ᵥ ((flow H t P - P) *ᵥ χ)) := by
    rw [sub_mulVec, mulVec_sub, mulVec_mulVec _ U (flow H t P), e2, hP, ← mulVec_mulVec, neg_sub]
  rw [e1, toLp_neg, norm_neg, norm_toLp_mulVec_of_mem_unitary hUu]
  exact norm_toLp_mulVec_le _ _

/-- The parts of a state in the sectors have squared norms that add up to that of the state. -/
theorem sum_norm_sectorPart (ψ : Config L → ℂ) :
    ∑ w ∈ univ.image fun (b : Config L) j ↦ pseudoVal j b, ‖toLp 2 (sectorPart w ψ)‖ ^ 2 =
      ‖toLp 2 ψ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [sum_comm]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [sum_eq_single_of_mem (fun j ↦ pseudoVal j b) (mem_image_of_mem _ (mem_univ b))
    fun w _ hw ↦ ?_]
  · simp [sectorPart]
  · simp [sectorPart, hw.symm]

/-- **The leaving probability is small if all projections `P_w` are almost conserved.** -/
theorem leaving_le {H : Matrix (Config L) (Config L) ℂ} (hH : H.IsHermitian) (ψ : Config L → ℂ)
    {t ε : ℝ} (hε : ∀ w ∈ univ.image fun (b : Config L) j ↦ pseudoVal j b,
      ‖flow H t (sectorProj w) - sectorProj w‖ ≤ ε) :
    leaving H ψ t ≤ ε ^ 2 * ‖toLp 2 ψ‖ ^ 2 := by
  set U := exp ((-t) • (Complex.I • H)) with hU
  have h1 : ∀ w ∈ univ.image fun (b : Config L) j ↦ pseudoVal j b,
      ∑ b : Config L, (if (fun j ↦ pseudoVal j b) = w then (0 : ℝ) else
        ‖(U *ᵥ sectorPart w ψ) b‖ ^ 2) ≤ ε ^ 2 * ‖toLp 2 (sectorPart w ψ)‖ ^ 2 := fun w hw ↦ by
    set χ := sectorPart w ψ
    have hP : sectorProj w *ᵥ χ = χ := by
      rw [sectorProj_mulVec]
      funext b
      simp only [χ, sectorPart]
      split_ifs <;> rfl
    have e3 : ‖toLp 2 (U *ᵥ χ - sectorProj w *ᵥ (U *ᵥ χ))‖ ≤ ε * ‖toLp 2 χ‖ :=
      (norm_evolved_sub_le hH hP t).trans (by gcongr; exact hε w hw)
    have e4 := pow_le_pow_left₀ (norm_nonneg _) e3 2
    rw [mul_pow] at e4
    refine le_trans (le_of_eq ?_) e4
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun b _ ↦ sq_nonneg _)]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [sectorProj_mulVec]
    simp only [Pi.sub_apply, sectorPart]
    split_ifs <;> simp
  rw [leaving]
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, sum_norm_sectorPart]

/-- **Weights without resonances of second order protect every sector for times that are small
against `V²`.** Let the weights be nonresonant on the set `B` of bonds and let `L ≥ 3`. There are
`C` and `V₀` such that for all `V ≥ V₀`, every state `ψ` and every time `t` the leaving probability
is at most `C (1 / V + |t| / V²)² ‖ψ‖²`. No condition on the parameters of the Hamiltonian
is needed. -/
theorem exists_leaving_le (hL : 3 ≤ L) (hc : IsNonresonant B c) (p : Couplings) :
    ∃ C V₀ : ℝ, 0 ≤ C ∧ 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V → ∀ (ψ : Config L → ℂ) (t : ℝ),
      leaving (faulty B c p V) ψ t ≤ C * (1 / V + |t| / V ^ 2) ^ 2 * ‖toLp 2 ψ‖ ^ 2 := by
  have h1 : ∀ w : Fin L → ℤ, ∃ C V₀ : ℝ, 0 ≤ C ∧ 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V → ∀ t : ℝ,
      ‖flow (faulty B c p V) t (sectorProj w) - sectorProj w‖ ≤ C * (1 / V + |t| / V ^ 2) :=
    fun w ↦ exists_norm_flow_sub_le_of_isNonresonant (isBondModel_total hL B p)
      (isHermitian_total B p) hL hc fun u ↦ if u = w then 1 else 0
  choose C V₀ hC hV₀ h2 using h1
  set S := univ.image fun (b : Config L) j ↦ pseudoVal j b
  refine ⟨(∑ w ∈ S, C w) ^ 2, 1 + ∑ w ∈ S, V₀ w, sq_nonneg _,
    le_add_of_nonneg_right (sum_nonneg fun w _ ↦ zero_le_one.trans (hV₀ w)), fun V hV ψ t ↦ ?_⟩
  rw [← mul_pow]
  refine leaving_le ?_ ψ fun w hw ↦ ?_
  · refine (isHermitian_total B p).add ?_
    rw [Matrix.IsHermitian, conjTranspose_smul, (isHermitian_diagonalReal _).eq, star_trivial]
  · have h3 : V₀ w ≤ V := by
      have := single_le_sum (f := V₀) (fun w _ ↦ zero_le_one.trans (hV₀ w)) hw
      linarith
    have hV0 : 0 < V := one_pos.trans_le ((hV₀ w).trans h3)
    refine (h2 w V h3 t).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact single_le_sum (f := C) (fun w _ ↦ hC w) hw

end Z2Stark

end LGT

end
