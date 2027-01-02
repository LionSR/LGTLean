/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-!
# The blocks of a group algebra

The irreducible representations `λ` of a finite group `G` correspond to the primitive central
idempotents `p_λ = (f_λ / |G|) ∑_g χ_λ(g⁻¹) g` of the group algebra `ℂ[G]`. This file uses these
idempotents as the labels `λ`: `Block G` is their type. It is finite, and the sum of all of them is
`1` (`sum_block`). For a group of permutations the sign representation corresponds to
`antisymmetrizer`, which is a block (`antisymmetrizerBlock`).

These statements mention no gauge theory and belong in QICLean. They are used in
`LGTLean/Models/DualWeights/ResolvedWeight.lean`.
-/

open Finset

namespace LGT.DualWeights

section Block

variable (G : Type*) [Group G]

/-- A primitive central idempotent of the group algebra. -/
structure IsBlock (p : MonoidAlgebra ℂ G) : Prop where
  commute : ∀ x, Commute p x
  idem : p * p = p
  ne_zero : p ≠ 0
  primitive : ∀ q, (∀ x, Commute q x) → q * q = q → q * p = 0 ∨ q * p = p

/-- The primitive central idempotents of the group algebra, which label the irreducible
representations. -/
abbrev Block : Type _ := {p : MonoidAlgebra ℂ G // IsBlock G p}

variable [Finite G]

theorem exists_blocks : ∃ (n : ℕ) (p : Fin n → MonoidAlgebra ℂ G), p.Injective ∧
    (∀ q, IsBlock G q ↔ ∃ i, p i = q) ∧ ∑ i, p i = 1 := by
  classical
  have : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  obtain ⟨n, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
  let s (i : Fin n) : (i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) ℂ := Pi.single i 1
  have hmul (y : (i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) ℂ) (i : Fin n) :
      y * s i = Pi.single i (y i) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [s]
    · simp [s, hj]
  have hmul' (y : (i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) ℂ) (i : Fin n) :
      s i * y = Pi.single i (y i) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [s]
    · simp [s, hj]
  have hne (i : Fin n) : s i ≠ 0 := by
    intro h
    have h1 := congrFun h i
    simp only [s, Pi.single_eq_same, Pi.zero_apply] at h1
    have : Nonempty (Fin (d i)) := ⟨⟨0, Nat.pos_of_ne_zero (hd i).out⟩⟩
    exact one_ne_zero h1
  have hinj : (fun i ↦ e.symm (s i)).Injective := by
    intro i j h
    by_contra hij
    refine hne i ?_
    have h1 : s i = s j := e.symm.injective h
    have h2 : s i * s i = s i := by rw [hmul]; simp [s]
    have h3 : s i * s j = 0 := by
      rw [hmul]; simp [s, Pi.single_eq_of_ne (Ne.symm hij)]
    rw [← h2]; nth_rewrite 2 [h1]; exact h3
  have hcomm (i : Fin n) (x : MonoidAlgebra ℂ G) : Commute (e.symm (s i)) x := by
    refine e.injective ?_
    simp only [map_mul, AlgEquiv.apply_symm_apply]
    rw [hmul, hmul']
  have hidem (i : Fin n) : e.symm (s i) * e.symm (s i) = e.symm (s i) := by
    rw [← map_mul, hmul]; simp [s]
  have hprim (i : Fin n) (q : MonoidAlgebra ℂ G) (hq : ∀ x, Commute q x) (hqq : q * q = q) :
      q * e.symm (s i) = 0 ∨ q * e.symm (s i) = e.symm (s i) := by
    have h1 : e (q * e.symm (s i)) = Pi.single i (e q i) := by
      rw [map_mul, AlgEquiv.apply_symm_apply, hmul]
    have h2 (M : Matrix (Fin (d i)) (Fin (d i)) ℂ) : Commute (e q i) M := by
      have h := congrArg e (hq (e.symm (Pi.single i M))).eq
      simp only [map_mul, AlgEquiv.apply_symm_apply] at h
      have h' := congrFun h i
      simp only [Pi.mul_apply, Pi.single_eq_same] at h'
      exact h'
    obtain ⟨c, hc⟩ := (Matrix.mem_range_scalar_iff_commute_single' (M := e q i)).mpr
      fun a b ↦ (h2 _).symm
    have h3 : e q i * e q i = e q i := by
      simpa using congrFun (congrArg e hqq) i
    have : Nonempty (Fin (d i)) := ⟨⟨0, Nat.pos_of_ne_zero (hd i).out⟩⟩
    have h4 : c * c = c := by
      rw [← hc, ← map_mul] at h3
      exact Matrix.scalar_inj.mp h3
    rcases eq_zero_or_one_of_sq_eq_self ((pow_two c).trans h4) with h0 | h0
    · left
      refine e.injective ?_
      rw [h1, ← hc, h0]; simp
    · right
      refine e.injective ?_
      rw [h1, ← hc, h0]; simp [s]
  have hsum : ∑ i, e.symm (s i) = 1 := by
    rw [← map_sum]
    refine e.injective ?_
    rw [AlgEquiv.apply_symm_apply, map_one]
    exact Finset.univ_sum_single _
  refine ⟨n, fun i ↦ e.symm (s i), hinj, fun q ↦ ⟨fun hq ↦ ?_, ?_⟩, hsum⟩
  · by_contra hcon
    push Not at hcon
    refine hq.ne_zero ?_
    rw [← mul_one q, ← hsum, mul_sum]
    refine sum_eq_zero fun i _ ↦ ?_
    rcases hprim i q hq.commute hq.idem with h | h
    · exact h
    · rcases hq.primitive _ (hcomm i) (hidem i) with h' | h'
      · rw [(hq.commute _).eq, h']
      · exact absurd (by rw [← h, (hq.commute _).eq, h']) (hcon i)
  · rintro ⟨i, rfl⟩
    exact ⟨hcomm i, hidem i, fun h ↦ hne i (e.symm.injective (by simpa using h)), hprim i⟩

noncomputable instance : Fintype (Block G) := by
  classical
  have h := exists_blocks G
  exact Fintype.ofSurjective
    (fun i : Fin h.choose ↦ (⟨h.choose_spec.choose i,
      (h.choose_spec.choose_spec.2.1 _).mpr ⟨i, rfl⟩⟩ : Block G))
    fun q ↦ by
      obtain ⟨i, hi⟩ := (h.choose_spec.choose_spec.2.1 _).mp q.2
      exact ⟨i, Subtype.ext hi⟩

/-- **The blocks sum to one.** -/
theorem sum_block : ∑ p : Block G, p.1 = 1 := by
  obtain ⟨n, p, hinj, hp, hsum⟩ := exists_blocks G
  rw [← hsum]
  refine (Fintype.sum_bijective (fun i ↦ (⟨p i, (hp _).mpr ⟨i, rfl⟩⟩ : Block G)) ⟨?_, ?_⟩ _ _
    fun i ↦ rfl).symm
  · intro i j h
    exact hinj (congrArg Subtype.val h)
  · intro q
    obtain ⟨i, hi⟩ := (hp _).mp q.2
    exact ⟨i, Subtype.ext hi⟩

end Block

section Antisymmetrizer

variable (α : Type*) [Fintype α] [DecidableEq α]

/-- The antisymmetrizer `(1/n!) ∑_π sign(π) π`, the idempotent of the sign representation. -/
noncomputable def antisymmetrizer : MonoidAlgebra ℂ (Equiv.Perm α) :=
  ∑ π : Equiv.Perm α, MonoidAlgebra.single π
    ((Fintype.card (Equiv.Perm α) : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ))

theorem single_mul_antisymmetrizer (σ : Equiv.Perm α) (c : ℂ) :
    MonoidAlgebra.single σ c * antisymmetrizer α =
      (c * (Equiv.Perm.sign σ : ℂ)) • antisymmetrizer α := by
  unfold antisymmetrizer
  rw [mul_sum, smul_sum, ← Equiv.sum_comp (Equiv.mulLeft σ) fun π ↦
    (c * (Equiv.Perm.sign σ : ℂ)) • MonoidAlgebra.single π
      ((Fintype.card (Equiv.Perm α) : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ))]
  refine sum_congr rfl fun π _ ↦ ?_
  have h : ((Equiv.Perm.sign σ : ℤ) : ℂ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.smul_single, Equiv.coe_mulLeft,
    Equiv.Perm.sign_mul]
  congr 1
  push_cast
  simp only [smul_eq_mul]
  linear_combination (-(c * (Fintype.card (Equiv.Perm α) : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ))) * h

theorem antisymmetrizer_mul_single (σ : Equiv.Perm α) (c : ℂ) :
    antisymmetrizer α * MonoidAlgebra.single σ c =
      (c * (Equiv.Perm.sign σ : ℂ)) • antisymmetrizer α := by
  unfold antisymmetrizer
  rw [sum_mul, smul_sum, ← Equiv.sum_comp (Equiv.mulRight σ) fun π ↦
    (c * (Equiv.Perm.sign σ : ℂ)) • MonoidAlgebra.single π
      ((Fintype.card (Equiv.Perm α) : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ))]
  refine sum_congr rfl fun π _ ↦ ?_
  have h : ((Equiv.Perm.sign σ : ℤ) : ℂ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.smul_single, Equiv.coe_mulRight,
    Equiv.Perm.sign_mul]
  congr 1
  push_cast
  simp only [smul_eq_mul]
  linear_combination (-(c * (Fintype.card (Equiv.Perm α) : ℂ)⁻¹ * (Equiv.Perm.sign π : ℂ))) * h

/-- Every element of the group algebra acts on the antisymmetrizer by a scalar. -/
theorem exists_mul_antisymmetrizer (x : MonoidAlgebra ℂ (Equiv.Perm α)) :
    ∃ c : ℂ, x * antisymmetrizer α = c • antisymmetrizer α ∧
      antisymmetrizer α * x = c • antisymmetrizer α := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp, by simp⟩
  | add x y hx hy =>
    obtain ⟨a, h1, h2⟩ := hx
    obtain ⟨b, h3, h4⟩ := hy
    exact ⟨a + b, by rw [add_mul, h1, h3, add_smul], by rw [mul_add, h2, h4, add_smul]⟩
  | single σ c =>
    exact ⟨_, single_mul_antisymmetrizer α σ c, antisymmetrizer_mul_single α σ c⟩

theorem antisymmetrizer_ne_zero : antisymmetrizer α ≠ 0 := by
  intro h
  have h1 := congrArg (fun x : MonoidAlgebra ℂ (Equiv.Perm α) ↦ x.coeff 1) h
  simp [antisymmetrizer, MonoidAlgebra.coeff_single, Finsupp.single_apply] at h1

theorem antisymmetrizer_mul_self : antisymmetrizer α * antisymmetrizer α = antisymmetrizer α := by
  nth_rewrite 1 [antisymmetrizer]
  rw [sum_mul]
  simp only [single_mul_antisymmetrizer]
  rw [← sum_smul]
  have h (σ : Equiv.Perm α) : (Fintype.card (Equiv.Perm α) : ℂ)⁻¹ * (Equiv.Perm.sign σ : ℂ) *
      (Equiv.Perm.sign σ : ℂ) = (Fintype.card (Equiv.Perm α) : ℂ)⁻¹ := by
    have h : ((Equiv.Perm.sign σ : ℤ) : ℂ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    rw [mul_assoc, h, mul_one]
  simp only [h, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]

/-- The antisymmetrizer is a block: it belongs to the sign representation. -/
theorem isBlock_antisymmetrizer : IsBlock (Equiv.Perm α) (antisymmetrizer α) where
  commute x := by
    obtain ⟨c, h1, h2⟩ := exists_mul_antisymmetrizer α x
    exact h2.trans h1.symm
  idem := antisymmetrizer_mul_self α
  ne_zero := antisymmetrizer_ne_zero α
  primitive q _ hq := by
    obtain ⟨c, h1, -⟩ := exists_mul_antisymmetrizer α q
    have h2 : (c * c) • antisymmetrizer α = c • antisymmetrizer α := by
      rw [← h1, ← hq, mul_assoc, h1, mul_smul_comm, h1, smul_smul]
    have h3 : c * c = c := smul_left_injective ℂ (antisymmetrizer_ne_zero α) h2
    rcases eq_zero_or_one_of_sq_eq_self ((pow_two c).trans h3) with h | h
    · left; rw [h1, h, zero_smul]
    · right; rw [h1, h, one_smul]

/-- The block of the sign representation. -/
noncomputable def antisymmetrizerBlock : Block (Equiv.Perm α) :=
  ⟨antisymmetrizer α, isBlock_antisymmetrizer α⟩

end Antisymmetrizer

end LGT.DualWeights
