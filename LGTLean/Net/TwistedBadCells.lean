/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PottsClusters
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# A twist forces a cluster of bad cells across the torus

Spins `f` on the torus `(ℤ/M)^d` with values in an abelian group, and a twist `γ`. Some of the
vertices are bad, and between good neighbours the spins satisfy the condition with the twist. If
`γ i ≠ 1`, then for every other direction `j` **there is a cluster of bad vertices,
neighbours if they are corners of one square, that meets all planes `p j = c`**
(`LGT.SpaceTime.exists_bad_cluster`).

*Proof.* The defect `φ(p, k) = f(p) γ(p, k) f(p + k)⁻¹` of the condition at a bond is trivial
between good vertices, and flat: around a square the product is trivial. The bad corners of a square
belong to one cluster. So the part `φ_C` of `φ` at the bonds that touch a cluster `C` is flat, too,
and the product of `φ_C` along a line in the direction `i` is the same for all lines that differ
in the direction `j`. It is trivial if `C` does not meet one of the planes. The product over all
clusters is `γ i`. No path of good vertices is needed.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

variable {d M : ℕ} [NeZero M] {K : Type*} [CommGroup K]

/-- The corners of a square. -/
def corners (z : Fin d → ZMod M) (k l : Fin d) : Set (Fin d → ZMod M) :=
  {z, z + Pi.single k 1, z + Pi.single l 1, z + Pi.single k 1 + Pi.single l 1}

/-- Corners of one square. -/
def Near (p q : Fin d → ZMod M) : Prop :=
  ∃ z k l, k ≠ l ∧ p ∈ corners z k l ∧ q ∈ corners z k l

theorem Near.symm {p q : Fin d → ZMod M} (h : Near p q) : Near q p := by
  obtain ⟨z, k, l, hkl, hp, hq⟩ := h
  exact ⟨z, k, l, hkl, hq, hp⟩

/-- The bad vertices, joined if they are corners of one square. -/
def badGraph (Bad : (Fin d → ZMod M) → Prop) : SimpleGraph (Fin d → ZMod M) where
  Adj p q := p ≠ q ∧ (Bad p ∧ Bad q) ∧ Near p q
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- A function of the bonds is flat at a square. -/
def IsFlat (ψ : (Fin d → ZMod M) → Fin d → K) (i j : Fin d) : Prop :=
  ∀ p, ψ p i * ψ (p + Pi.single i 1) j = ψ p j * ψ (p + Pi.single j 1) i

/-- The product along a line in the direction `i`. -/
def lineProd (ψ : (Fin d → ZMod M) → Fin d → K) (i : Fin d) (y : Fin d → ZMod M) : K :=
  ∏ x : ZMod M, ψ (Function.update y i x) i

theorem update_add_single_same (y : Fin d → ZMod M) (i : Fin d) (x : ZMod M) :
    Function.update y i x + Pi.single i 1 = Function.update y i (x + 1) := by
  funext k
  by_cases h : k = i
  · subst h; simp
  · simp [h]

theorem update_add_single_ne {i j : Fin d} (hij : i ≠ j) (y : Fin d → ZMod M) (x c : ZMod M) :
    Function.update y i x + Pi.single j c = Function.update (y + Pi.single j c) i x := by
  funext k
  by_cases h : k = i
  · subst h; simp [Pi.single_eq_of_ne hij]
  · simp [h]

theorem lineProd_add {ψ : (Fin d → ZMod M) → Fin d → K} {i j : Fin d} (hij : i ≠ j)
    (h : IsFlat ψ i j) (y : Fin d → ZMod M) :
    lineProd ψ i (y + Pi.single j 1) = lineProd ψ i y := by
  have h1 : ∀ x : ZMod M, ψ (Function.update (y + Pi.single j 1) i x) i =
      ψ (Function.update y i x) i * (ψ (Function.update y i (x + 1)) j /
        ψ (Function.update y i x) j) := fun x ↦ by
    have h2 := h (Function.update y i x)
    rw [update_add_single_same, update_add_single_ne hij] at h2
    rw [← mul_div_assoc, h2, mul_div_cancel_left]
  rw [lineProd, prod_congr rfl fun x _ ↦ h1 x, prod_mul_distrib, prod_div_distrib,
    show ∏ x, ψ (Function.update y i (x + 1)) j = ∏ x, ψ (Function.update y i x) j from
      Equiv.prod_comp (Equiv.addRight (1 : ZMod M)) fun x ↦ ψ (Function.update y i x) j,
    div_self', mul_one, lineProd]

theorem lineProd_add_natCast {ψ : (Fin d → ZMod M) → Fin d → K} {i j : Fin d} (hij : i ≠ j)
    (h : IsFlat ψ i j) (y : Fin d → ZMod M) (n : ℕ) :
    lineProd ψ i (y + Pi.single j (n : ZMod M)) = lineProd ψ i y := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, Pi.single_add, ← add_assoc, lineProd_add hij h, ih]

/-- The defect of the condition at a bond. -/
def defect (γ : Fin d → K) (f : (Fin d → ZMod M) → K) (p : Fin d → ZMod M) (k : Fin d) : K :=
  f p * spaceTwist γ (p, k) / f (p + Pi.single k 1)

theorem isFlat_defect (γ : Fin d → K) (f : (Fin d → ZMod M) → K) {i j : Fin d} (hij : i ≠ j) :
    IsFlat (defect γ f) i j := fun p ↦ by
  have h1 : spaceTwist γ (p + Pi.single i 1, j) = spaceTwist γ (p, j) := by
    simp [spaceTwist, Pi.single_eq_of_ne hij.symm]
  have h2 : spaceTwist γ (p + Pi.single j 1, i) = spaceTwist γ (p, i) := by
    simp [spaceTwist, Pi.single_eq_of_ne hij]
  have h3 : ∀ a b c s t : K, a * s / b * (b * t / c) = a * s * t / c := fun a b c s t ↦ by
    rw [mul_div_assoc', ← mul_assoc, div_mul_cancel]
  rw [defect, defect, defect, defect, h1, h2, add_right_comm p (Pi.single j 1), h3, h3,
    mul_right_comm]

theorem lineProd_defect (γ : Fin d → K) (f : (Fin d → ZMod M) → K) (i : Fin d)
    (y : Fin d → ZMod M) : lineProd (defect γ f) i y = γ i := by
  have h1 : ∀ x : ZMod M, defect γ f (Function.update y i x) i =
      (if x = -1 then γ i else 1) * (f (Function.update y i x) /
        f (Function.update y i (x + 1))) := fun x ↦ by
    rw [defect, update_add_single_same, mul_comm (f _), mul_div_assoc]
    congr 1
    simp only [spaceTwist, Function.update_self, eq_neg_iff_add_eq_zero]
  rw [lineProd, prod_congr rfl fun x _ ↦ h1 x, prod_mul_distrib, prod_div_distrib,
    show ∏ x, f (Function.update y i (x + 1)) = ∏ x, f (Function.update y i x) from
      Equiv.prod_comp (Equiv.addRight (1 : ZMod M)) fun x ↦ f (Function.update y i x), div_self',
    mul_one, prod_ite_eq' univ (-1 : ZMod M) fun _ ↦ γ i, ite_eq_left (mem_univ _)]

/-- **A twist forces a cluster of bad cells across the torus.** -/
theorem exists_bad_cluster {γ : Fin d → K} {i j : Fin d} (hij : i ≠ j) (hγ : γ i ≠ 1)
    {Bad : (Fin d → ZMod M) → Prop} {f : (Fin d → ZMod M) → K}
    (hf : ∀ p k, ¬Bad p → ¬Bad (p + Pi.single k 1) →
      f p * spaceTwist γ (p, k) = f (p + Pi.single k 1)) :
    ∃ C : (badGraph Bad).ConnectedComponent, ∀ c : ZMod M,
      ∃ p, p j = c ∧ Bad p ∧ (badGraph Bad).connectedComponentMk p = C := by
  classical
  by_contra! hno
  set φ := defect γ f with hφ
  let In : (badGraph Bad).ConnectedComponent → (Fin d → ZMod M) → Prop := fun C p ↦
    Bad p ∧ (badGraph Bad).connectedComponentMk p = C
  let ψ : (badGraph Bad).ConnectedComponent → (Fin d → ZMod M) → Fin d → K := fun C p k ↦
    if In C p ∨ In C (p + Pi.single k 1) then φ p k else 1
  have hgood : ∀ p k, ¬Bad p → ¬Bad (p + Pi.single k 1) → φ p k = 1 := fun p k h1 h2 ↦ by
    rw [hφ, defect, hf p k h1 h2, div_self']
  have hsame : ∀ C p q, Near p q → In C p → Bad q → In C q := fun C p q hpq hp hq ↦ by
    refine ⟨hq, ?_⟩
    by_cases h : p = q
    · rw [← h]; exact hp.2
    · rw [← hp.2]
      exact (SimpleGraph.ConnectedComponent.eq.2
        (SimpleGraph.Adj.reachable (show (badGraph Bad).Adj p q from
          ⟨h, ⟨hp.1, hq⟩, hpq⟩))).symm
  have hflat : ∀ C, IsFlat (ψ C) i j := fun C p ↦ by
    have hsq : ∀ u ∈ corners p i j, ∀ v ∈ corners p i j, Near u v := fun u hu v hv ↦
      ⟨p, i, j, hij, hu, hv⟩
    have hcomm : p + Pi.single j 1 + Pi.single i 1 = p + Pi.single i 1 + Pi.single j 1 :=
      add_right_comm _ _ _
    by_cases h : In C p ∨ In C (p + Pi.single i 1) ∨ In C (p + Pi.single j 1) ∨
        In C (p + Pi.single i 1 + Pi.single j 1)
    · obtain ⟨c, hc, hcC⟩ : ∃ c ∈ corners p i j, In C c := by
        rcases h with h | h | h | h
        exacts [⟨_, by simp [corners], h⟩, ⟨_, by simp [corners], h⟩, ⟨_, by simp [corners], h⟩,
          ⟨_, by simp [corners], h⟩]
      have h1 : ∀ q k, Near c q → Near c (q + Pi.single k 1) → ψ C q k = φ q k := fun q k h2 h3 ↦ by
        simp only [ψ]
        split_ifs with h4
        · rfl
        · rw [not_or] at h4
          exact (hgood q k (fun h5 ↦ h4.1 (hsame C c q h2 hcC h5))
            fun h5 ↦ h4.2 (hsame C c _ h3 hcC h5)).symm
      rw [h1 p i (hsq c hc _ (by simp [corners])) (hsq c hc _ (by simp [corners])),
        h1 _ j (hsq c hc _ (by simp [corners])) (hsq c hc _ (by simp [corners])),
        h1 p j (hsq c hc _ (by simp [corners])) (hsq c hc _ (by simp [corners])),
        h1 _ i (hsq c hc _ (by simp [corners]))
          (by rw [hcomm]; exact hsq c hc _ (by simp [corners]))]
      exact isFlat_defect γ f hij p
    · push Not at h
      have h1 : ψ C p i = 1 := ite_eq_right (by tauto)
      have h2 : ψ C (p + Pi.single i 1) j = 1 := ite_eq_right (by tauto)
      have h3 : ψ C p j = 1 := ite_eq_right (by tauto)
      have h4 : ψ C (p + Pi.single j 1) i = 1 := ite_eq_right (by rw [hcomm]; tauto)
      rw [h1, h2, h3, h4]
  -- the product of the parts
  have hprod : ∀ p k, ∏ C, ψ C p k = φ p k := fun p k ↦ by
    by_cases h1 : Bad p
    · refine (prod_eq_single ((badGraph Bad).connectedComponentMk p) (fun C _ hC ↦
        ite_eq_right ?_) fun h ↦ (h (mem_univ _)).elim).trans (ite_eq_left (.inl ⟨h1, rfl⟩))
      rintro (h | h)
      · exact hC h.2.symm
      · refine hC (hsame C _ p ?_ h h1).2.symm
        obtain ⟨l, hl⟩ : ∃ l, k ≠ l := by
          by_cases h3 : k = i
          · exact ⟨j, h3 ▸ hij⟩
          · exact ⟨i, h3⟩
        exact ⟨p, k, l, hl, by simp [corners], by simp [corners]⟩
    · by_cases h2 : Bad (p + Pi.single k 1)
      · refine (prod_eq_single ((badGraph Bad).connectedComponentMk (p + Pi.single k 1))
          (fun C _ hC ↦ ite_eq_right ?_) fun h ↦ (h (mem_univ _)).elim).trans
            (ite_eq_left (.inr ⟨h2, rfl⟩))
        rintro (h | h)
        · exact h1 h.1
        · exact hC h.2.symm
      · rw [hgood p k h1 h2]
        refine prod_eq_one fun C _ ↦ ite_eq_right ?_
        rintro (h | h)
        · exact h1 h.1
        · exact h2 h.1
  have hone : ∀ C, lineProd (ψ C) i 0 = 1 := fun C ↦ by
    obtain ⟨c, hc⟩ := hno C
    have h1 := lineProd_add_natCast hij (hflat C) 0 c.val
    rw [ZMod.natCast_zmod_val] at h1
    rw [← h1]
    refine prod_eq_one fun x _ ↦ ite_eq_right ?_
    have h2 : ∀ q : Fin d → ZMod M, q j = c → ¬In C q := fun q hq h ↦ hc q hq h.1 h.2
    rintro (h | h)
    · exact h2 _ (by simp [hij.symm]) h
    · exact h2 _ (by simp [hij.symm]) h
  refine hγ ?_
  rw [← lineProd_defect γ f i 0, lineProd, ← hφ]
  simp only [← hprod]
  rw [prod_comm]
  exact prod_eq_one fun C _ ↦ hone C

end LGT.SpaceTime

end
