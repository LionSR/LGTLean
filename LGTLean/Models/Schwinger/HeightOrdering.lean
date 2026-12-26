/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Schwinger.HeightSystem

/-!
# The ordering of the energies of height configurations

Let `e(x, y)` be the lowest energy of the height configurations of the staggered chain on
`N = 2 k + 2` sites from `x` to `y` (`LGT.HeightSystem.chainEnergy`). The exchange inequality
`LGT.HeightSystem.energy_add_le` is applied three times:

* `two_mul_chainEnergy_le` — `2 e(0, q) ≤ e(0, q + 1) + e(0, q - 1)`;
* `chainEnergy_add_le` — `e(1, 1) + e(0, 0) ≤ 2 e(0, 1)`, with a path and its reflection in space;
* `chainEnergy_zero_add_le` — `e(0, 0) + J ≤ e(1, 1)`, with a path and one translated by one
  site and reflected.

It follows that `e(0, q) + J / 2 ≤ e(0, q + 1)` for `q ≥ 0`, for every mass. The paper version is
`docs/conjectures/charge_sector_ordering.md`, section 3.

All configurations are written on the columns `0, …, N + 1`. A chain on the sites `0, …, N - 1` has
the columns `0, …, N`, and its height is constant from `N` to `N + 1`. A translated chain on the
sites `1, …, N` has the columns `1, …, N + 1`, and its height is constant from `0` to `1`.
-/

open Finset

noncomputable section

namespace LGT

namespace HeightSystem

open HeightExchange WalkEnergy

variable {k : ℕ}

/-! ### The chains -/

/-- The columns with fixed heights of a chain on the columns `0, …, b`: the first one and those
from `b` on. -/
def window (k b : ℕ) (j : Fin (2 * k + 3 + 1)) : Prop := (j : ℕ) = 0 ∨ b ≤ (j : ℕ)

/-- The heights at the ends. -/
def endValue (k : ℕ) (x y : ℤ) (j : Fin (2 * k + 3 + 1)) : ℤ := if (j : ℕ) = 0 then x else y

/-- The columns with an electric energy: `1, …, b - 1`. -/
def windowWeight (k b : ℕ) (j : Fin (2 * k + 3 + 1)) : ℤ :=
  if 1 ≤ (j : ℕ) ∧ (j : ℕ) < b then 1 else 0

/-- The columns with fixed heights of a chain on the columns `1, …, b`: `0`, `1` and those from
`b` on. -/
def window' (k b : ℕ) (j : Fin (2 * k + 3 + 1)) : Prop := (j : ℕ) ≤ 1 ∨ b ≤ (j : ℕ)

/-- The heights at the ends of the translated chain. -/
def endValue' (k : ℕ) (x y : ℤ) (j : Fin (2 * k + 3 + 1)) : ℤ := if (j : ℕ) ≤ 1 then x else y

/-- The columns with an electric energy of the translated chain: `2, …, b - 1`. -/
def windowWeight' (k b : ℕ) (j : Fin (2 * k + 3 + 1)) : ℤ :=
  if 2 ≤ (j : ℕ) ∧ (j : ℕ) < b then 1 else 0

/-- The columns with fixed heights of the chain on `N` sites: `0`, `N` and `N + 1`. -/
abbrev ends (k : ℕ) : Fin (2 * k + 3 + 1) → Prop := window k (2 * k + 2)

/-- The columns with an electric energy: `1, …, N - 1`. -/
abbrev weight (k : ℕ) : Fin (2 * k + 3 + 1) → ℤ := windowWeight k (2 * k + 2)

/-- The columns with fixed heights of the translated chain on `N` sites: `0`, `1` and `N + 1`. -/
abbrev ends' (k : ℕ) : Fin (2 * k + 3 + 1) → Prop := window' k (2 * k + 3)

/-- The columns with an electric energy of the translated chain: `2, …, N`. -/
abbrev weight' (k : ℕ) : Fin (2 * k + 3 + 1) → ℤ := windowWeight' k (2 * k + 3)

/-- The configurations of the chain from `x` to `y`. -/
abbrev Chain (k : ℕ) (x y : ℤ) : Type := Conf (ends k) (endValue k x y)

/-- The configurations of the translated chain from `x` to `y`. -/
abbrev Chain' (k : ℕ) (x y : ℤ) : Type := Conf (ends' k) (endValue' k x y)

instance (b : ℕ) (x y : ℤ) : Finite (Conf (window k b) (endValue k x y)) :=
  finite_conf _ (.inl rfl)

instance (b : ℕ) (x y : ℤ) : Finite (Conf (window' k b) (endValue' k x y)) :=
  finite_conf _ (.inl (Nat.zero_le _))

instance (b : ℕ) (x y : ℤ) : Fintype (Conf (window k b) (endValue k x y)) := Fintype.ofFinite _

instance (b : ℕ) (x y : ℤ) : Fintype (Conf (window' k b) (endValue' k x y)) := Fintype.ofFinite _

/-- The lowest energy of the chain on the columns `0, …, b` from `x` to `y`. -/
def windowEnergy (k b : ℕ) (J w m : ℝ) (x y : ℤ) : ℝ :=
  (system J m (window k b) (endValue k x y) (windowWeight k b)).energy w

/-- The lowest energy of the chain on the columns `1, …, b` from `x` to `y`. -/
def windowEnergy' (k b : ℕ) (J w m : ℝ) (x y : ℤ) : ℝ :=
  (system J m (window' k b) (endValue' k x y) (windowWeight' k b)).energy w

/-- The lowest energy `e(x, y)` of the chain from `x` to `y`. -/
def chainEnergy (k : ℕ) (J w m : ℝ) (x y : ℤ) : ℝ :=
  windowEnergy k (2 * k + 2) J w m x y

/-- The lowest energy of the translated chain. -/
def chainEnergy' (k : ℕ) (J w m : ℝ) (x y : ℤ) : ℝ :=
  windowEnergy' k (2 * k + 3) J w m x y

/-- There is a configuration from `x` to `y` if `|y - x| ≤ N / 2`. -/
theorem nonempty_chain {x y : ℤ} (h : |y - x| ≤ k + 1) : Nonempty (Chain k x y) := by
  rw [abs_le] at h
  rcases le_total 0 (y - x) with h0 | h0
  · refine ⟨⟨fun j ↦ x + min ((((j : ℕ) + 1) / 2 : ℕ) : ℤ) (y - x), fun i j hij ↦ ?_,
      fun j hj ↦ ?_⟩⟩
    · simp only [lower]
      split_ifs <;> omega
    · simp only [ends, window, endValue] at hj ⊢
      split_ifs <;> omega
  · refine ⟨⟨fun j ↦ x + max (-(((j : ℕ) / 2 : ℕ) : ℤ)) (y - x), fun i j hij ↦ ?_, fun j hj ↦ ?_⟩⟩
    · simp only [lower]
      split_ifs <;> omega
    · simp only [ends, window, endValue] at hj ⊢
      split_ifs <;> omega

instance (x : ℤ) : Nonempty (Chain k x x) := nonempty_chain (by rw [sub_self, abs_zero]; positivity)

/-! ### Translation by one site and reflection of the heights -/

/-- The translated and reflected configuration. -/
def glide (L : Fin (2 * k + 3 + 1) → ℤ) (j : Fin (2 * k + 3 + 1)) : ℤ :=
  -L ⟨(j : ℕ) - 1, by omega⟩

/-- The inverse of `glide` on the configurations of the chain. -/
def unglide (L : Fin (2 * k + 3 + 1) → ℤ) (j : Fin (2 * k + 3 + 1)) : ℤ :=
  -L ⟨min ((j : ℕ) + 1) (2 * k + 3), by omega⟩

theorem Conf.fixed {F : Fin (2 * k + 3 + 1) → Prop} {f : Fin (2 * k + 3 + 1) → ℤ} (L : Conf F f)
    {i j : Fin (2 * k + 3 + 1)} (hi : F i) (hj : F j) (h : f i = f j) : L.1 i = L.1 j := by
  rw [L.2.2 i hi, L.2.2 j hj, h]

/-- Translation and reflection as a bijection of the configurations. -/
def glideEquiv (k : ℕ) {b : ℕ} (hb : b ≤ 2 * k + 2) (x y : ℤ) :
    Conf (window k b) (endValue k x y) ≃
      Conf (window' k (b + 1)) (endValue' k (-x) (-y)) where
  toFun L := ⟨glide L.1, by
    constructor
    · intro i j hij
      by_cases h : (j : ℕ) = 1
      · have h1 : (⟨(j : ℕ) - 1, by omega⟩ : Fin (2 * k + 3 + 1)) = ⟨(i : ℕ) - 1, by omega⟩ :=
          Fin.ext (by simp only; omega)
        simp only [glide, h1, lower]
        split_ifs <;> omega
      · have h1 := L.2.1 ⟨(i : ℕ) - 1, by omega⟩ ⟨(j : ℕ) - 1, by omega⟩ (by simp only; omega)
        simp only [glide, lower] at h1 ⊢
        split_ifs at h1 ⊢ <;> omega
    · intro j hj
      have h1 := L.2.2 ⟨(j : ℕ) - 1, by omega⟩
        (by simp only [window, window'] at hj ⊢; omega)
      simp only [glide, h1, endValue, endValue', window'] at hj ⊢
      split_ifs <;> first | rfl | omega⟩
  invFun L := ⟨unglide L.1, by
    constructor
    · intro i j hij
      by_cases h : (j : ℕ) = 2 * k + 3
      · have h1 : (⟨min ((j : ℕ) + 1) (2 * k + 3), by omega⟩ : Fin (2 * k + 3 + 1)) =
            ⟨min ((i : ℕ) + 1) (2 * k + 3), by omega⟩ := Fin.ext (by simp only; omega)
        simp only [unglide, h1, lower]
        split_ifs <;> omega
      · have h1 := L.2.1 ⟨min ((i : ℕ) + 1) (2 * k + 3), by omega⟩
          ⟨min ((j : ℕ) + 1) (2 * k + 3), by omega⟩ (by simp only; omega)
        simp only [unglide, lower] at h1 ⊢
        split_ifs at h1 ⊢ <;> omega
    · intro j hj
      have h1 := L.2.2 ⟨min ((j : ℕ) + 1) (2 * k + 3), by omega⟩
        (by simp only [window, window'] at hj ⊢; omega)
      simp only [unglide, h1, endValue, endValue', window] at hj ⊢
      split_ifs <;> first | exact neg_neg _ | omega⟩
  left_inv L := by
    refine Subtype.ext (funext fun j ↦ ?_)
    simp only [unglide, glide, neg_neg]
    by_cases h : (j : ℕ) = 2 * k + 3
    · refine L.fixed (.inr (by simp only; omega)) (.inr (by omega)) ?_
      simp only [endValue]
      split_ifs <;> first | rfl | omega
    · exact congrArg L.1 (Fin.ext (by simp only; omega))
  right_inv L := by
    refine Subtype.ext (funext fun j ↦ ?_)
    simp only [unglide, glide, neg_neg]
    by_cases h : (j : ℕ) = 0
    · refine L.fixed (.inl (by simp only; omega)) (.inl (by omega)) ?_
      simp only [endValue']
      split_ifs <;> first | rfl | omega
    · exact congrArg L.1 (Fin.ext (by simp only; omega))

theorem potential_glide (J m : ℝ) (L : Fin (2 * k + 3 + 1) → ℤ)
    {b : ℕ} (hb : b ≤ 2 * k + 2) (h : L ⟨2 * k + 3, by omega⟩ = L ⟨2 * k + 2, by omega⟩) :
    potential J m (windowWeight k b) L =
      potential J m (windowWeight' k (b + 1)) (glide L) := by
  have h1 : ∑ j, windowWeight k b j * L j ^ 2 = ∑ j, windowWeight' k (b + 1) j * glide L j ^ 2 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (n := 2 * k + 3)]
    have e1 : windowWeight k b (Fin.last _) = 0 := by
      simp only [windowWeight, Fin.val_last]
      exact ite_eq_right (by omega)
    have e2 : windowWeight' k (b + 1) 0 = 0 := by simp [windowWeight']
    rw [e1, e2, zero_mul, zero_mul, add_zero, zero_add]
    refine sum_congr rfl fun j _ ↦ ?_
    have e3 : windowWeight k b j.castSucc = windowWeight' k (b + 1) j.succ := by
      simp only [windowWeight, windowWeight', Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    have e4 : glide L j.succ = -L j.castSucc := rfl
    rw [e3, e4, neg_sq]
  have h2 : particles L = particles (glide L) := by
    rw [particles, particles, Fin.sum_univ_castSucc (n := 2 * k + 2),
      Fin.sum_univ_succ (n := 2 * k + 2)]
    have e1 : |L (Fin.last (2 * k + 2)).succ - L (Fin.last (2 * k + 2)).castSucc| = 0 := by
      have : L (Fin.last (2 * k + 2)).succ = L (Fin.last (2 * k + 2)).castSucc := h
      rw [this, sub_self, abs_zero]
    have e2 : |glide L (0 : Fin (2 * k + 2 + 1)).succ -
        glide L (0 : Fin (2 * k + 2 + 1)).castSucc| = 0 := by
      have : glide L (0 : Fin (2 * k + 2 + 1)).succ =
          glide L (0 : Fin (2 * k + 2 + 1)).castSucc := rfl
      rw [this, sub_self, abs_zero]
    rw [e1, e2, add_zero, zero_add]
    refine sum_congr rfl fun i _ ↦ ?_
    have e3 : glide L i.succ.succ = -L i.castSucc.succ := rfl
    have e4 : glide L i.succ.castSucc = -L i.castSucc.castSucc := rfl
    rw [e3, e4, ← abs_neg]
    congr 1
    ring
  rw [potential, potential, h1, h2]

/-- **The translated chain has the energy of the chain with opposite heights.** -/
theorem windowEnergy'_neg {b : ℕ} (hb : b ≤ 2 * k + 2) (J w m : ℝ) (x y : ℤ) :
    windowEnergy' k (b + 1) J w m (-x) (-y) = windowEnergy k b J w m x y := by
  refine (System.energy_congr _ _ w (glideEquiv k hb x y) (fun a a' ↦ ?_) fun a ↦ ?_).symm
  · constructor
    · rintro ⟨j, h1, h2⟩
      have hj : ¬ window k b j := by
        intro h
        rw [a.2.2 j h, a'.2.2 j h] at h2
        simp at h2
      simp only [window, not_or, not_le] at hj
      refine ⟨⟨(j : ℕ) + 1, by omega⟩, fun i hi ↦ ?_, ?_⟩
      · change glide a'.1 i = glide a.1 i
        simp only [glide]
        rw [h1 _ fun h ↦ hi (Fin.ext ?_)]
        have := congrArg Fin.val h
        simp only at this ⊢
        omega
      · change |-(a'.1 j) - -(a.1 j)| = 1
        rw [← h2, ← abs_neg]
        congr 1
        ring
    · rintro ⟨j, h1, h2⟩
      have hj : ¬ window' k (b + 1) j := by
        intro h
        rw [(glideEquiv k hb x y a).2.2 j h, (glideEquiv k hb x y a').2.2 j h] at h2
        simp at h2
      simp only [window', not_or, not_le] at hj
      refine ⟨⟨(j : ℕ) - 1, by omega⟩, fun i hi ↦ ?_, ?_⟩
      · by_cases h3 : (i : ℕ) = 2 * k + 3
        · rw [a.2.2 i (.inr (by omega)), a'.2.2 i (.inr (by omega))]
        · have h4 : -(a'.1 i) = -(a.1 i) := h1 ⟨(i : ℕ) + 1, by omega⟩ fun h ↦ hi (Fin.ext (by
            have := congrArg Fin.val h
            simp only at this ⊢
            omega))
          exact neg_injective h4
      · have h3 : |-(a'.1 ⟨(j : ℕ) - 1, by omega⟩) - -(a.1 ⟨(j : ℕ) - 1, by omega⟩)| = 1 := h2
        rw [← h3, ← abs_neg]
        congr 1
        ring
  · refine potential_glide J m a.1 hb
      (a.fixed (.inr (by simp only; omega)) (.inr (by simp only; omega)) ?_)
    simp [endValue]

/-! ### Reflection in space -/

/-- The configuration read from right to left. -/
def reverse (L : Fin (2 * k + 3 + 1) → ℤ) (j : Fin (2 * k + 3 + 1)) : ℤ :=
  L ⟨2 * k + 2 - (j : ℕ), by omega⟩

/-- Reflection in space as a bijection of the configurations. -/
def reverseEquiv (k : ℕ) (x y : ℤ) : Chain k x y ≃ Chain k y x := by
  have key : ∀ x y : ℤ, ∀ L : Chain k x y, Steps (reverse L.1) ∧
      ∀ j, ends k j → reverse L.1 j = endValue k y x j := by
    intro x y L
    constructor
    · intro i j hij
      by_cases h : (j : ℕ) = 2 * k + 3
      · have h1 : (⟨2 * k + 2 - (j : ℕ), by omega⟩ : Fin (2 * k + 3 + 1)) =
            ⟨2 * k + 2 - (i : ℕ), by omega⟩ := Fin.ext (by simp only; omega)
        simp only [reverse, h1, lower]
        split_ifs <;> omega
      · have h1 := L.2.1 ⟨2 * k + 2 - (j : ℕ), by omega⟩ ⟨2 * k + 2 - (i : ℕ), by omega⟩
          (by simp only; omega)
        simp only [reverse, lower] at h1 ⊢
        split_ifs at h1 ⊢ <;> omega
    · intro j hj
      have h1 := L.2.2 ⟨2 * k + 2 - (j : ℕ), by omega⟩ (by simp only [ends, window] at hj ⊢; omega)
      simp only [reverse, h1, endValue, ends, window] at hj ⊢
      split_ifs <;> first | rfl | omega
  have inv : ∀ x y : ℤ, ∀ L : Chain k x y, reverse (reverse L.1) = L.1 := by
    intro x y L
    funext j
    simp only [reverse]
    by_cases h : (j : ℕ) = 2 * k + 3
    · refine L.fixed (.inr (by simp only; omega)) (.inr (by omega)) ?_
      simp only [endValue]
      split_ifs <;> first | rfl | omega
    · exact congrArg L.1 (Fin.ext (by simp only; omega))
  exact
    { toFun := fun L ↦ ⟨reverse L.1, key x y L⟩
      invFun := fun L ↦ ⟨reverse L.1, key y x L⟩
      left_inv := fun L ↦ Subtype.ext (inv x y L)
      right_inv := fun L ↦ Subtype.ext (inv y x L) }

theorem potential_reverse (J m : ℝ) (L : Fin (2 * k + 3 + 1) → ℤ)
    (h : L ⟨2 * k + 3, by omega⟩ = L ⟨2 * k + 2, by omega⟩) :
    potential J m (weight k) L = potential J m (weight k) (reverse L) := by
  have h1 : ∑ j, weight k j * L j ^ 2 = ∑ j, weight k j * reverse L j ^ 2 := by
    rw [Fin.sum_univ_castSucc (n := 2 * k + 3) fun j ↦ weight k j * L j ^ 2,
      Fin.sum_univ_castSucc (n := 2 * k + 3) fun j ↦ weight k j * reverse L j ^ 2]
    have e1 : weight k (Fin.last _) = 0 := by simp [weight, windowWeight]
    rw [e1, zero_mul, zero_mul, add_zero, add_zero, ← Equiv.sum_comp Fin.revPerm]
    refine sum_congr rfl fun j _ ↦ ?_
    have e2 : reverse L j.castSucc = L (Fin.revPerm j).castSucc :=
      congrArg L (Fin.ext (by simp [Fin.val_rev]))
    have e3 : weight k (Fin.revPerm j).castSucc = weight k j.castSucc := by
      simp only [weight, windowWeight, Fin.val_castSucc, Fin.revPerm_apply, Fin.val_rev]
      split_ifs <;> omega
    rw [e2, e3]
  have h2 : particles L = particles (reverse L) := by
    rw [particles, particles, Fin.sum_univ_castSucc (n := 2 * k + 2),
      Fin.sum_univ_castSucc (n := 2 * k + 2)]
    have e1 : |L (Fin.last (2 * k + 2)).succ - L (Fin.last (2 * k + 2)).castSucc| = 0 := by
      have : L (Fin.last (2 * k + 2)).succ = L (Fin.last (2 * k + 2)).castSucc := h
      rw [this, sub_self, abs_zero]
    have e2 : |reverse L (Fin.last (2 * k + 2)).succ -
        reverse L (Fin.last (2 * k + 2)).castSucc| = 0 := by
      have : reverse L (Fin.last (2 * k + 2)).succ = reverse L (Fin.last (2 * k + 2)).castSucc :=
        congrArg L (Fin.ext (by simp))
      rw [this, sub_self, abs_zero]
    rw [e1, e2, add_zero, add_zero, ← Equiv.sum_comp Fin.revPerm]
    refine sum_congr rfl fun i _ ↦ ?_
    have e3 : reverse L i.castSucc.succ = L (Fin.revPerm i).castSucc.castSucc :=
      congrArg L (Fin.ext (by simp [Fin.val_rev]))
    have e4 : reverse L i.castSucc.castSucc = L (Fin.revPerm i).castSucc.succ :=
      congrArg L (Fin.ext (by simp [Fin.val_rev]; omega))
    rw [e3, e4, abs_sub_comm]
  rw [potential, potential, h1, h2]

/-- **Reflection in space**: `e(x, y) = e(y, x)`. -/
theorem chainEnergy_comm (J w m : ℝ) (x y : ℤ) :
    chainEnergy k J w m x y = chainEnergy k J w m y x := by
  have key : ∀ x y : ℤ, ∀ a b : Chain k x y, Hop a.1 b.1 → Hop (reverse a.1) (reverse b.1) := by
    rintro x y a b ⟨j, h1, h2⟩
    have hj : ¬ ends k j := by
      intro h
      rw [a.2.2 j h, b.2.2 j h] at h2
      simp at h2
    simp only [ends, window, not_or, not_le] at hj
    refine ⟨⟨2 * k + 2 - (j : ℕ), by omega⟩, fun i hi ↦ h1 _ fun h ↦ hi (Fin.ext ?_), ?_⟩
    · have := congrArg Fin.val h
      simp only at this ⊢
      omega
    · have h3 : (⟨2 * k + 2 - (2 * k + 2 - (j : ℕ)), by omega⟩ : Fin (2 * k + 3 + 1)) = j :=
        Fin.ext (by simp only; omega)
      simp only [reverse, h3, h2]
  refine System.energy_congr _ _ w (reverseEquiv k x y) (fun a b ↦ ⟨key x y a b, fun h ↦ ?_⟩)
    fun a ↦ ?_
  · have h1 := key y x (reverseEquiv k x y a) (reverseEquiv k x y b) h
    have h2 : ∀ L : Chain k x y, reverse (reverseEquiv k x y L).1 = L.1 := fun L ↦
      congrArg Subtype.val ((reverseEquiv k x y).left_inv L)
    rw [h2, h2] at h1
    exact h1
  · refine potential_reverse J m a.1 (a.fixed (.inr (by simp only; omega)) (.inr le_rfl) ?_)
    simp [endValue]

/-! ### The three exchanges -/

theorem Slice.sq_add_sq_le {M : ℕ} {b c : Fin (M + 1) → Prop} {s : ℤ}
    {P Q P' Q' : Fin (M + 1) → ℤ} (h : Slice b s P Q P' Q' c) (hs : s = 0 ∨ s = 1)
    (j : Fin (M + 1)) : P' j ^ 2 + Q' j ^ 2 ≤ P j ^ 2 + Q j ^ 2 := by
  by_cases hj : c j
  · have h1 := h.pos j hj
    rw [(h.on j hj).1, (h.on j hj).2]
    rcases hs with rfl | rfl <;> nlinarith
  · rw [(h.off j hj).1, (h.off j hj).2, add_comm]

theorem weight_mul_le {a b c d u : ℤ} (hu : 0 ≤ u) (h : a + b ≤ c + d) :
    u * a + u * b ≤ u * c + u * d := by
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left h hu

theorem weight_nonneg (j : Fin (2 * k + 3 + 1)) : 0 ≤ weight k j := by
  rw [weight, windowWeight]
  split_ifs <;> norm_num

variable {J w : ℝ} (hJ : 0 ≤ J) (hw : 0 ≤ w) (m : ℝ)

include hJ hw in
/-- **The energy is convex in the charge**: `2 e(0, q) ≤ e(0, q + 1) + e(0, q - 1)`. -/
theorem two_mul_chainEnergy_le {q : ℤ} (h1 : -(k : ℤ) ≤ q) (h2 : q ≤ k) :
    2 * chainEnergy k J w m 0 q ≤
      chainEnergy k J w m 0 (q + 1) + chainEnergy k J w m 0 (q - 1) := by
  have n1 : Nonempty (Chain k 0 (q + 1)) := nonempty_chain (by rw [abs_le]; omega)
  have n2 : Nonempty (Chain k 0 (q - 1)) := nonempty_chain (by rw [abs_le]; omega)
  have n3 : Nonempty (Chain k 0 q) := nonempty_chain (by rw [abs_le]; omega)
  have key := energy_add_le (m := m) (u₁ := weight k) (u₂ := weight k) (u₃ := weight k)
    (u₄ := weight k) (F₁ := ends k) (F₂ := ends k) (F₃ := ends k) (F₄ := ends k)
    (f₁ := endValue k 0 (q + 1)) (f₂ := endValue k 0 (q - 1)) (f₃ := endValue k 0 q)
    (f₄ := endValue k 0 q) hJ hw (fun j ↦ 2 * k + 2 ≤ (j : ℕ)) 1 0 ?_ ?_
  · simp only [Int.cast_zero, mul_zero, add_zero] at key
    rw [two_mul]
    exact key
  · intro P Q _ _ hP hQ j hj
    rw [hP j (.inr hj), hQ j (.inr hj)]
    simp only [endValue]
    split_ifs <;> omega
  · intro P Q P' Q' c hP hQ hs
    have hend : ∀ j, ends k j → P' j = endValue k 0 q j ∧ Q' j = endValue k 0 q j := by
      intro j hj
      have h3 := hP j hj
      have h4 := hQ j hj
      simp only [endValue] at h3 h4 ⊢
      by_cases hc : c j
      · have h5 := hs.pos j hc
        have h6 := hs.on j hc
        split_ifs at h3 h4 ⊢ <;> omega
      · have h5 : ¬ 2 * k + 2 ≤ (j : ℕ) := fun h ↦ hc (hs.mem j h (by
          split_ifs at h3 h4 <;> omega))
        have h6 := hs.off j hc
        simp only [ends, window] at hj
        split_ifs at h3 h4 ⊢ <;> omega
    refine ⟨fun j hj ↦ (hend j hj).1, fun j hj ↦ (hend j hj).2, ?_⟩
    rw [add_zero, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun j _ ↦ weight_mul_le (weight_nonneg j) (hs.sq_add_sq_le (.inr rfl) j)

include hJ hw in
/-- `e(1, 1) + e(0, 0) ≤ 2 e(0, 1)`. -/
theorem chainEnergy_add_le :
    chainEnergy k J w m 1 1 + chainEnergy k J w m 0 0 ≤ 2 * chainEnergy k J w m 0 1 := by
  have n1 : Nonempty (Chain k 1 0) := nonempty_chain (by rw [abs_le]; omega)
  have n2 : Nonempty (Chain k 0 1) := nonempty_chain (by rw [abs_le]; omega)
  have key := energy_add_le (m := m) (u₁ := weight k) (u₂ := weight k) (u₃ := weight k)
    (u₄ := weight k) (F₁ := ends k) (F₂ := ends k) (F₃ := ends k) (F₄ := ends k)
    (f₁ := endValue k 1 0) (f₂ := endValue k 0 1) (f₃ := endValue k 1 1)
    (f₄ := endValue k 0 0) hJ hw (fun j ↦ (j : ℕ) = 0) 0 0 ?_ ?_
  · simp only [Int.cast_zero, mul_zero, add_zero] at key
    have key' : chainEnergy k J w m 1 1 + chainEnergy k J w m 0 0 ≤
      chainEnergy k J w m 1 0 + chainEnergy k J w m 0 1 := key
    rw [chainEnergy_comm J w m 1 0] at key'
    linarith
  · intro P Q _ _ hP hQ j hj
    rw [hP j (.inl hj), hQ j (.inl hj)]
    simp [endValue, hj]
  · intro P Q P' Q' c hP hQ hs
    have hend : ∀ j, ends k j → P' j = endValue k 1 1 j ∧ Q' j = endValue k 0 0 j := by
      intro j hj
      have h3 := hP j hj
      have h4 := hQ j hj
      simp only [endValue] at h3 h4 ⊢
      by_cases hc : c j
      · have h5 := hs.pos j hc
        have h6 := hs.on j hc
        split_ifs at h3 h4 ⊢ <;> omega
      · have h5 : ¬ (j : ℕ) = 0 := fun h ↦ hc (hs.mem j h (by
          split_ifs at h3 h4
          omega))
        have h6 := hs.off j hc
        split_ifs at h3 h4 ⊢
        omega
    refine ⟨fun j hj ↦ (hend j hj).1, fun j hj ↦ (hend j hj).2, ?_⟩
    rw [add_zero, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun j _ ↦ weight_mul_le (weight_nonneg j) (hs.sq_add_sq_le (.inl rfl) j)

include hJ hw in
/-- `e(0, 0) + J ≤ e(1, 1)`. -/
theorem chainEnergy_zero_add_le :
    chainEnergy k J w m 0 0 + J ≤ chainEnergy k J w m 1 1 := by
  have n1 : Nonempty (Chain' k (-1) (-1)) :=
    (glideEquiv k le_rfl 1 1).nonempty_congr.mp inferInstance
  have n2 : Nonempty (Chain' k 0 0) := by
    simpa using (glideEquiv k le_rfl 0 0).nonempty_congr.mp inferInstance
  have key := energy_add_le (m := m) (u₁ := weight k) (u₂ := weight' k) (u₃ := weight k)
    (u₄ := weight' k) (F₁ := ends k) (F₂ := ends' k) (F₃ := ends k) (F₄ := ends' k)
    (f₁ := endValue k 1 1) (f₂ := endValue' k (-1) (-1)) (f₃ := endValue k 0 0)
    (f₄ := endValue' k 0 0) hJ hw (fun j ↦ (j : ℕ) = 0 ∨ (j : ℕ) = 2 * k + 3) 1 2 ?_ ?_
  · have e1 := windowEnergy'_neg (k := k) (b := 2 * k + 2) le_rfl J w m 1 1
    have e2 := windowEnergy'_neg (k := k) (b := 2 * k + 2) le_rfl J w m 0 0
    rw [neg_zero] at e2
    have key' : chainEnergy k J w m 0 0 + chainEnergy' k J w m 0 0 + J * (2 : ℤ) ≤
      chainEnergy k J w m 1 1 + chainEnergy' k J w m (-1) (-1) := key
    simp only [chainEnergy, chainEnergy'] at key' ⊢
    rw [e1, e2] at key'
    push_cast at key'
    linarith
  · intro P Q _ _ hP hQ j hj
    rw [hP j (by simp only [ends, window]; omega), hQ j (by simp only [ends', window']; omega)]
    simp [endValue, endValue']
  · intro P Q P' Q' c hP hQ hs
    have p0 : P 0 = 1 := by simpa [endValue] using hP 0 (.inl rfl)
    have pN : P ⟨2 * k + 2, by omega⟩ = 1 := by simpa [endValue] using hP _ (.inr le_rfl)
    have q1 : Q ⟨1, by omega⟩ = -1 := by simpa [endValue'] using hQ _ (.inl le_rfl)
    have qN : Q ⟨2 * k + 3, by omega⟩ = -1 := by simpa [endValue'] using hQ _ (.inr le_rfl)
    have q0 : Q 0 = -1 := by simpa [endValue'] using hQ 0 (.inl (Nat.zero_le _))
    have pN' : P ⟨2 * k + 3, by omega⟩ = 1 := by
      simpa [endValue] using hP ⟨2 * k + 3, by omega⟩ (.inr (by simp only; omega))
    have p1 : 1 ≤ P ⟨1, by omega⟩ := by
      have h : P ⟨1, by omega⟩ - P 0 = 0 ∨ P ⟨1, by omega⟩ - P 0 = 0 + 1 :=
        hs.steps₁ 0 ⟨1, by omega⟩ rfl
      omega
    have qN' : Q ⟨2 * k + 2, by omega⟩ ≤ -1 := by
      have h := hs.steps₂ ⟨2 * k + 2, by omega⟩ ⟨2 * k + 3, by omega⟩ rfl
      have h' : (2 * k + 3) % 2 = 1 := by omega
      simp only [lower, h', ite_true] at h
      omega
    have c1 : c ⟨1, by omega⟩ :=
      hs.near 0 _ (hs.mem 0 (.inl rfl) (by omega)) (.inl rfl) (by omega)
    have cN : c ⟨2 * k + 2, by omega⟩ :=
      hs.near ⟨2 * k + 3, by omega⟩ _ (hs.mem _ (.inr rfl) (by omega)) (.inr rfl) (by omega)
    have hc : ∀ j : Fin (2 * k + 3 + 1), (j : ℕ) ≤ 1 ∨ 2 * k + 2 ≤ (j : ℕ) → c j := by
      intro j hj
      by_cases h1 : (j : ℕ) = 1
      · rwa [show j = ⟨1, by omega⟩ from Fin.ext h1]
      · by_cases h2 : (j : ℕ) = 2 * k + 2
        · rwa [show j = ⟨2 * k + 2, by omega⟩ from Fin.ext h2]
        · by_cases h3 : (j : ℕ) = 0
          · rw [show j = 0 from Fin.ext h3]
            exact hs.mem 0 (.inl rfl) (by omega)
          · rw [show j = ⟨2 * k + 3, by omega⟩ from Fin.ext (by simp only; omega)]
            exact hs.mem _ (.inr rfl) (by omega)
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩
    · rw [(hs.on j (hc j (by simp only [ends, window] at hj; omega))).1, hP j hj]
      simp [endValue]
    · rw [(hs.on j (hc j (by simp only [ends', window'] at hj; omega))).2, hQ j hj]
      simp [endValue']
    · have h1 : ∀ j, weight k j * P' j ^ 2 + weight' k j * Q' j ^ 2 +
          ((if j = ⟨1, by omega⟩ then 1 else 0) +
            if j = ⟨2 * k + 2, by omega⟩ then 1 else 0) ≤
          weight k j * P j ^ 2 + weight' k j * Q j ^ 2 := by
        intro j
        by_cases h1 : j = ⟨1, by omega⟩
        · subst h1
          have e1 : weight k ⟨1, by omega⟩ = 1 := by simp [weight, windowWeight]
          have e2 : weight' k ⟨1, by omega⟩ = 0 := by simp [weight', windowWeight']
          have e3 : (⟨1, by omega⟩ : Fin (2 * k + 3 + 1)) ≠ ⟨2 * k + 2, by omega⟩ := by
            simp [Fin.ext_iff]
          rw [e1, e2, (hs.on _ c1).1]
          simp only [ite_true, e3, ite_false]
          nlinarith
        · by_cases h2 : j = ⟨2 * k + 2, by omega⟩
          · subst h2
            have e1 : weight k ⟨2 * k + 2, by omega⟩ = 0 := by simp [weight, windowWeight]
            have e2 : weight' k ⟨2 * k + 2, by omega⟩ = 1 := by simp [weight', windowWeight']
            rw [e1, e2, (hs.on _ cN).2]
            simp only [ite_true, h1, ite_false]
            nlinarith
          · simp only [h1, h2, ite_false, add_zero]
            have e1 : weight k j = weight' k j := by
              simp only [weight, windowWeight, weight', windowWeight', Fin.ext_iff] at h1 h2 ⊢
              split_ifs <;> omega
            rw [← e1]
            exact weight_mul_le (weight_nonneg j) (hs.sq_add_sq_le (.inr rfl) j)
      have h2 := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin (2 * k + 3 + 1)))) ↦ h1 j
      simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true] at h2
      linarith

include hJ hw in
/-- **The energy increases with the charge**: `e(0, q) + J / 2 ≤ e(0, q + 1)` for
`0 ≤ q < N / 2`, for every mass. -/
theorem chainEnergy_add_half_le (q : ℕ) (hq : q ≤ k) :
    chainEnergy k J w m 0 q + J / 2 ≤ chainEnergy k J w m 0 (q + 1) := by
  induction q with
  | zero =>
    have h1 := chainEnergy_add_le (k := k) hJ hw m
    have h2 := chainEnergy_zero_add_le (k := k) hJ hw m
    simp only [Nat.cast_zero, zero_add]
    linarith
  | succ q ih =>
    have h1 := ih (by omega)
    have h2 := two_mul_chainEnergy_le (k := k) hJ hw m (q := q + 1) (by omega) (by omega)
    rw [add_sub_cancel_right] at h2
    push_cast
    linarith

end HeightSystem

end LGT

end
