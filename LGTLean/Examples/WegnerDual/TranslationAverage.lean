/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.WegnerDual.ConstrainedGap
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Averages over translations of a finite abelian group

On the functions on a finite abelian group `X`, `proj G` averages over the translations by a
subgroup `G` and `ind s` multiplies by the indicator function of `s`. The averages commute, and
`proj (G ⊔ H) = proj G * proj H`. If `n` translates of `s` by elements of `G` are disjoint, then
the restriction of a `G`-invariant function to `s` has at most `1/n` of its square norm
(`card_mul_norm_ind_le`).
-/

open Finset
open scoped InnerProductSpace

namespace LGT.WegnerDual

variable {X : Type*} [AddCommGroup X] [Fintype X]

open Classical in
/-- The average over the translations by `G`. -/
noncomputable def proj (G : AddSubgroup X) : Module.End ℂ (EuclideanSpace ℂ X) where
  toFun ψ := WithLp.toLp 2 fun σ ↦ (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ψ (σ - g)
  map_add' _ _ := by ext σ; simp [sum_add_distrib, mul_add]
  map_smul' _ _ := by ext σ; simp [← mul_sum, mul_left_comm]

open Classical in
/-- Multiplication by the indicator function of `s`. -/
noncomputable def ind (s : Set X) : Module.End ℂ (EuclideanSpace ℂ X) where
  toFun ψ := WithLp.toLp 2 fun σ ↦ if σ ∈ s then ψ σ else 0
  map_add' _ _ := by ext σ; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by ext σ; simp only [PiLp.smul_apply]; split_ifs <;> simp

open Classical in
lemma proj_apply (G : AddSubgroup X) (ψ : EuclideanSpace ℂ X) (σ : X) :
    proj G ψ σ = (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ψ (σ - g) := rfl

open Classical in
omit [AddCommGroup X] [Fintype X] in
lemma ind_apply (s : Set X) (ψ : EuclideanSpace ℂ X) (σ : X) :
    ind s ψ σ = if σ ∈ s then ψ σ else 0 := rfl

lemma proj_sub (G : AddSubgroup X) (ψ : EuclideanSpace ℂ X) {g : X} (hg : g ∈ G) (σ : X) :
    proj G ψ (σ - g) = proj G ψ σ := by
  classical
  rw [proj_apply, proj_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.addLeft (⟨g, hg⟩ : G)) _ _ fun x ↦ by simp [sub_sub]

lemma proj_eq_self {G : AddSubgroup X} {ψ : EuclideanSpace ℂ X}
    (h : ∀ g ∈ G, ∀ σ, ψ (σ - g) = ψ σ) : proj G ψ = ψ := by
  classical
  ext σ
  have h1 : ∑ g : G, ψ (σ - g) = ∑ _g : G, ψ σ := sum_congr rfl fun g _ ↦ h g.1 g.2 σ
  rw [proj_apply, h1]
  simp

lemma proj_mul_of_le {G H : AddSubgroup X} (h : G ≤ H) : proj H * proj G = proj H := by
  classical
  refine LinearMap.ext fun ψ ↦ ?_
  ext σ
  rw [Module.End.mul_apply, proj_apply]
  simp only [proj_apply G]
  rw [← mul_sum, sum_comm]
  have h1 (g : G) : ∑ x : H, ψ (σ - x - g) = ∑ x : H, ψ (σ - x) :=
    Fintype.sum_equiv (Equiv.addRight (⟨g, h g.2⟩ : H)) _ _ fun x ↦ by simp [sub_sub]
  simp only [h1, sum_const, card_univ, nsmul_eq_mul]
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), proj_apply]

set_option maxHeartbeats 480000 in
-- Comparing the two averaging projections unfolds the representations on functions.
lemma proj_mul_of_ge {G H : AddSubgroup X} (h : G ≤ H) : proj G * proj H = proj H :=
  LinearMap.ext fun ψ ↦ proj_eq_self fun _ hg σ ↦ proj_sub H ψ (h hg) σ

lemma proj_comm (G H : AddSubgroup X) : Commute (proj G) (proj H) := by
  classical
  refine LinearMap.ext fun ψ ↦ ?_
  ext σ
  simp only [Module.End.mul_apply, proj_apply, ← mul_sum]
  rw [sum_comm, mul_left_comm]
  simp only [sub_right_comm]

set_option maxHeartbeats 480000 in
-- The projections come from four different subgroups of the translation group.
lemma proj_sup (G H : AddSubgroup X) : proj (G ⊔ H) = proj G * proj H := by
  have h1 : proj (G ⊔ H) * (proj G * proj H) = proj (G ⊔ H) := by
    rw [← mul_assoc, proj_mul_of_le le_sup_left, proj_mul_of_le le_sup_right]
  refine h1.symm.trans (LinearMap.ext fun ψ ↦ ?_)
  refine proj_eq_self fun g hg σ ↦ ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.1 hg
  rw [← sub_sub]
  have e : (proj G * proj H) ψ = proj H (proj G ψ) := LinearMap.congr_fun (proj_comm G H).eq ψ
  rw [e, proj_sub H _ hb, ← e]
  exact proj_sub G _ ha σ

lemma proj_isSymmetricProjection (G : AddSubgroup X) : (proj G).IsSymmetricProjection := by
  classical
  refine ⟨proj_mul_of_le le_rfl, fun φ ψ ↦ ?_⟩
  simp only [PiLp.inner_apply, RCLike.inner_apply, proj_apply, map_mul, map_inv₀, map_natCast,
    map_sum, mul_sum, sum_mul]
  rw [sum_comm, sum_comm (s := univ (α := X))]
  refine Fintype.sum_equiv (Equiv.neg G) _ _ fun g ↦ ?_
  refine Fintype.sum_equiv (Equiv.subRight (g : X)) _ _ fun σ ↦ ?_
  simp [mul_left_comm, mul_assoc]

omit [AddCommGroup X] in
lemma ind_isSymmetricProjection (s : Set X) : (ind s).IsSymmetricProjection := by
  classical
  refine ⟨LinearMap.ext fun ψ ↦ ?_, fun φ ψ ↦ ?_⟩
  · ext σ; simp only [Module.End.mul_apply, ind_apply]; split_ifs <;> rfl
  · simp only [PiLp.inner_apply, ind_apply]
    refine sum_congr rfl fun σ _ ↦ ?_
    split_ifs <;> simp

omit [AddCommGroup X] [Fintype X] in
lemma ind_comm (s t : Set X) : Commute (ind s) (ind t) := by
  classical
  refine LinearMap.ext fun ψ ↦ ?_
  ext σ; simp only [Module.End.mul_apply, ind_apply]; split_ifs <;> rfl

lemma ind_proj_comm {s : Set X} {G : AddSubgroup X} (h : ∀ g ∈ G, ∀ σ, σ - g ∈ s ↔ σ ∈ s) :
    Commute (ind s) (proj G) := by
  classical
  refine LinearMap.ext fun ψ ↦ ?_
  ext σ
  simp only [Module.End.mul_apply, ind_apply, proj_apply, h _ (Subtype.prop _) σ]
  split_ifs <;> simp

omit [AddCommGroup X] in
open Classical in
lemma norm_ind_sq (s : Set X) (ψ : EuclideanSpace ℂ X) :
    ‖ind s ψ‖ ^ 2 = ∑ σ, if σ ∈ s then ‖ψ σ‖ ^ 2 else 0 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [ind_apply]; split_ifs <;> simp

/-- **Small amplitude.** -/
lemma card_mul_norm_ind_le {T : Type*} [Fintype T] {s : Set X} {G : AddSubgroup X} (t : T → X)
    (ht : ∀ j, t j ∈ G) (hdis : ∀ i j σ, σ - t i ∈ s → σ - t j ∈ s → i = j)
    {ψ : EuclideanSpace ℂ X} (hψ : proj G ψ = ψ) :
    Fintype.card T * ‖ind s ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  classical
  have h1 (j : T) : ‖ind s ψ‖ ^ 2 = ∑ σ, if σ - t j ∈ s then ‖ψ σ‖ ^ 2 else 0 := by
    rw [norm_ind_sq]
    refine (Fintype.sum_equiv (Equiv.subRight (t j)) _ _ fun σ ↦ ?_).symm
    have : ψ (σ - t j) = ψ σ := by rw [← hψ, proj_sub G ψ (ht j)]
    simp [this]
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const, sum_congr rfl fun j _ ↦ h1 j, sum_comm,
    EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun σ _ ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have : #{j | σ - t j ∈ s} ≤ 1 := card_le_one.2 fun i hi j hj ↦
    hdis i j σ (mem_filter.1 hi).2 (mem_filter.1 hj).2
  exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast this)

/-- The projection on the complement of the invariant functions of a sum of subgroups is at most
the sum of those of the summands, also after restriction to an invariant set. -/
lemma norm_ind_sub_proj_sup_le {P : Type*} (G : P → AddSubgroup X) (t : Finset P) (s : Set X)
    (hs : ∀ p ∈ t, Commute (ind s) (proj (G p))) (ψ : EuclideanSpace ℂ X) :
    Commute (ind s) (proj (t.sup G)) ∧
    ‖ind s (ψ - proj (t.sup G) ψ)‖ ^ 2 ≤ ∑ p ∈ t, ‖ind s (ψ - proj (G p) ψ)‖ ^ 2 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have : proj (⊥ : AddSubgroup X) = 1 := LinearMap.ext fun ψ ↦ proj_eq_self fun g hg σ ↦ by
      rw [AddSubgroup.mem_bot.1 hg, sub_zero]
    simp [this]
  | insert p t hp ih =>
    obtain ⟨h1, h2⟩ := ih fun q hq ↦ hs q (mem_insert_of_mem hq)
    have h0 := hs p (mem_insert_self _ _)
    rw [sup_insert, proj_sup, sum_insert hp]
    refine ⟨h0.mul_right h1, ?_⟩
    have hc {A B : Module.End ℂ (EuclideanSpace ℂ X)} (h : Commute A B) (x) : A (B x) = B (A x) :=
      LinearMap.congr_fun h.eq x
    set f := ind s ψ
    set A := proj (G p)
    set B := proj (t.sup G)
    have hA : A.IsSymmetricProjection := proj_isSymmetricProjection _
    have hB : B.IsSymmetricProjection := proj_isSymmetricProjection _
    have e1 : ind s (ψ - (A * B) ψ) = (f - B f) + B (f - A f) := by
      simp only [map_sub, Module.End.mul_apply, hc h0, hc h1, f]
      rw [hc (proj_comm (G p) (t.sup G))]; abel
    have e2 : ind s (ψ - A ψ) = f - A f := by simp only [map_sub, hc h0, f]
    have e3 : ind s (ψ - B ψ) = f - B f := by simp only [map_sub, hc h1, f]
    rw [e3] at h2
    rw [e1, e2]
    have horth : ⟪f - B f, B (f - A f)⟫_ℂ = 0 := by
      rw [← hB.isSymmetric, map_sub, projection_twice hB, sub_self, inner_zero_left]
    have h3 := @norm_add_sq ℂ _ _ _ _ (f - B f) (B (f - A f))
    rw [horth] at h3
    have h4 := pow_le_pow_left₀ (norm_nonneg _) (projection_norm_le hB (f - A f)) 2
    simp only [map_zero, mul_zero, add_zero] at h3
    linarith

end LGT.WegnerDual
