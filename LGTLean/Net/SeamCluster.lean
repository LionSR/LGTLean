/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IsingRandomCluster
import LGTLean.Net.SignedIsing

/-!
# The cost of a seam of reversed signs where the correlations decay

The Ising model on a finite graph with the weight `Π_e (1 + t_e σ_{src e} σ_{dst e})`,
`0 ≤ t_e < 1`, `Z` the sum of the weights, and `Z_J` the same with the couplings `J_e t_e`,
`J_e = ±1`. The links with `J_e = -1` are the seam. Let `a_e = 2 t_e/(1 - t_e)`.

For every link `β` of the seam let `B_β` be a set of vertices that contains the ends of `β` and in
which the signs are trivial, `J_e = η_{src e} η_{dst e}` for the links inside `B_β`, with a function
`η` that depends on `β`. Let

`x_β = a_β Σ_e a_e (⟨σ_{src β} σ_{u_e}⟩ + ⟨σ_{dst β} σ_{u_e}⟩)`,

the sum over the links `e` that leave `B_β`, `u_e` the end of `e` in `B_β`. If all `x_β ≤ 1`, then

`Z_J ≥ Z Π_β (1 - x_β)` (`LGT.Ising.prod_mul_sum_weight_le_signed`).

*Proof.* `Z_J/Z` is the probability in the random-cluster model that there are spins with
`σ_{src e} σ_{dst e} = J_e` on all open links. This is so if for every open link `β` of the seam the
cluster of `β` stays in `B_β`: the spins of the clusters can be chosen separately
(`LGT.Ising.exists_signs`). These events decrease with the open links, and by the inequality of
Fortuin, Kasteleyn and Ginibre the probability that all occur is at least the product
(`LGT.RandomCluster.prod_le_sum_prod`). If one does not occur, `β` is open, and one of its ends is
joined inside `B_β` to an open link that leaves `B_β`.

The ratio as a probability and the use of the inequality for the perimeter law are standard; for the
gauge theory in three classical dimensions see the proof of Theorem `thm:LGM_sharp` in
arXiv:2509.02850v3.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.RandomCluster

variable {𝒢 : Type*} [CommGroup 𝒢] [Finite 𝒢] {E : Type*} [Fintype E] [DecidableEq E]
  {K : E → Subgroup 𝒢} {D : Subgroup 𝒢} {a : E → ℝ}

/-- **The inequality of Fortuin, Kasteleyn and Ginibre** for two increasing functions. -/
theorem sum_mul_sum_le_sum_mul (ha : ∀ e, 0 ≤ a e) {f g : Finset E → ℝ} (hf0 : ∀ ω, 0 ≤ f ω)
    (hg0 : ∀ ω, 0 ≤ g ω) (hf : Monotone f) (hg : Monotone g) :
    (∑ ω, weight K a D ω * f ω) * ∑ ω, weight K a D ω * g ω ≤
      (∑ ω, weight K a D ω) * ∑ ω, weight K a D ω * (f ω * g ω) :=
  fkg (μ := weight K a D) (f := f) (g := g) (weight_nonneg ha D) hf0 hg0 hf hg fun ω ω' ↦
    weight_mul_weight_le ha le_rfl ω ω'

/-- The same for the products of any number of decreasing functions with values in `[0, 1]`. -/
theorem prod_le_sum_prod (ha : ∀ e, 0 ≤ a e) {ι : Type*} (s : Finset ι) {f : ι → Finset E → ℝ}
    (hf0 : ∀ i ω, 0 ≤ f i ω) (hf1 : ∀ i ω, f i ω ≤ 1) (hf : ∀ i, Antitone (f i)) {q : ι → ℝ}
    (hq0 : ∀ i ∈ s, 0 ≤ q i)
    (hq : ∀ i ∈ s, q i * ∑ ω, weight K a D ω ≤ ∑ ω, weight K a D ω * f i ω) :
    (∏ i ∈ s, q i) * ∑ ω, weight K a D ω ≤ ∑ ω, weight K a D ω * ∏ i ∈ s, f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    set Z := ∑ ω, weight K a D ω with hZ
    have hZ0 : 0 < Z := sum_weight_pos ha D
    have ih' := ih (fun j hj ↦ hq0 j (mem_insert_of_mem hj)) fun j hj ↦ hq j (mem_insert_of_mem hj)
    have h1 := hq i (mem_insert_self _ _)
    set P : Finset E → ℝ := fun ω ↦ ∏ j ∈ s, f j ω with hP
    have hP0 : ∀ ω, 0 ≤ P ω := fun ω ↦ prod_nonneg fun j _ ↦ hf0 j ω
    have hP1 : ∀ ω, P ω ≤ 1 := fun ω ↦ prod_le_one₀ (fun j _ ↦ hf0 j ω) fun j _ ↦ hf1 j ω
    have hPa : Antitone P := fun ω ω' h ↦
      prod_le_prod₀ (fun j _ ↦ hf0 j ω') fun j _ ↦ hf j h
    have h2 := sum_mul_sum_le_sum_mul (K := K) (D := D) ha (f := fun ω ↦ 1 - f i ω)
      (g := fun ω ↦ 1 - P ω) (fun ω ↦ sub_nonneg.2 (hf1 i ω)) (fun ω ↦ sub_nonneg.2 (hP1 ω))
      (fun ω ω' h ↦ sub_le_sub_left (hf i h) 1) fun ω ω' h ↦ sub_le_sub_left (hPa h) 1
    have h3 : ∑ ω, weight K a D ω * (1 - f i ω) = Z - ∑ ω, weight K a D ω * f i ω := by
      simp only [mul_sub, mul_one, sum_sub_distrib, hZ]
    have h4 : ∑ ω, weight K a D ω * (1 - P ω) = Z - ∑ ω, weight K a D ω * P ω := by
      simp only [mul_sub, mul_one, sum_sub_distrib, hZ]
    have h5 : ∑ ω, weight K a D ω * ((1 - f i ω) * (1 - P ω)) = Z - ∑ ω, weight K a D ω * f i ω -
        ∑ ω, weight K a D ω * P ω + ∑ ω, weight K a D ω * (f i ω * P ω) := by
      rw [hZ, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun ω _ ↦ by ring
    rw [h3, h4, h5] at h2
    simp only [prod_insert hi]
    have h6 : (q i * Z) * ((∏ j ∈ s, q j) * Z) ≤
        (∑ ω, weight K a D ω * f i ω) * ∑ ω, weight K a D ω * P ω :=
      mul_le_mul h1 ih' (mul_nonneg (prod_nonneg fun j hj ↦ hq0 j (mem_insert_of_mem hj)) hZ0.le)
        ((mul_nonneg (hq0 i (mem_insert_self _ _)) hZ0.le).trans h1)
    refine le_of_mul_le_mul_left ?_ hZ0
    calc Z * (q i * (∏ j ∈ s, q j) * Z) = (q i * Z) * ((∏ j ∈ s, q j) * Z) := by ring
      _ ≤ _ := h6
      _ ≤ _ := by
        change _ ≤ Z * ∑ ω, weight K a D ω * (f i ω * P ω)
        linarith

theorem weight_le_mul_erase (ha : ∀ e, 0 ≤ a e) {e : E} {ω : Finset E} (h : e ∈ ω) :
    weight K a D ω ≤ a e * weight K a D (ω.erase e) := by
  have h1 : (Nat.card (comp K D ω) : ℝ) ≤ Nat.card (comp K D (ω.erase e)) := by
    exact_mod_cast Subgroup.card_le_of_le (comp_mono (le_refl D) (erase_subset e ω))
  have h2 : 0 ≤ ∏ i ∈ ω, a i := prod_nonneg fun i _ ↦ ha i
  unfold weight
  rw [← mul_assoc, mul_prod_erase ω a h]
  exact mul_le_mul_of_nonneg_left h1 h2

/-- **An open link costs the factor `a_e`**, whatever the other links are. -/
theorem sum_mem_mul_le (ha : ∀ e, 0 ≤ a e) (e : E) {f : Finset E → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    ∑ ω, weight K a D ω * (if e ∈ ω then f (ω.erase e) else 0) ≤
      a e * ∑ ω, weight K a D ω * f ω := by
  have hw : ∀ ω, 0 ≤ weight K a D ω := weight_nonneg ha D
  have hle : ∀ ω : Finset E, e ∈ ω → weight K a D ω ≤ a e * weight K a D (ω.erase e) :=
    fun ω h ↦ weight_le_mul_erase ha h
  generalize weight K a D = w at hw hle ⊢
  have h1 : ∀ ω : Finset E, w ω * (if e ∈ ω then f (ω.erase e) else 0) ≤
      if e ∈ ω then a e * (w (ω.erase e) * f (ω.erase e)) else 0 := fun ω ↦ by
    split_ifs with h
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hle ω h) (hf _)
    · rw [mul_zero]
  refine (sum_le_sum fun ω _ ↦ h1 ω).trans ?_
  rw [← sum_filter, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (ha e)
  have h2 : Set.InjOn (fun ω : Finset E ↦ ω.erase e) (univ.filter fun ω : Finset E ↦ e ∈ ω) := by
    intro ω hω ω' hω' h
    rw [← insert_erase (mem_filter.1 hω).2, ← insert_erase (mem_filter.1 hω').2]
    exact congrArg (insert e) h
  rw [← sum_image (f := fun ω ↦ w ω * f ω) h2]
  exact sum_le_univ_sum_of_nonneg fun ω ↦ mul_nonneg (hw ω) (hf ω)

end LGT.RandomCluster

namespace LGT.Ising

open LGT.RandomCluster

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {src dst : E → V}

/-- Two vertices are joined by the links of `ω`: they have equal spins whenever the ends of all
links of `ω` do. -/
def Joins (src dst : E → V) (ω : Finset E) (u v : V) : Prop :=
  ∀ σ : V → ℤˣ, (∀ e ∈ ω, σ (src e) = σ (dst e)) → σ u = σ v

theorem Joins.refl (ω : Finset E) (u : V) : Joins src dst ω u u := fun _ _ ↦ rfl

theorem Joins.symm {ω : Finset E} {u v : V} (h : Joins src dst ω u v) : Joins src dst ω v u :=
  fun σ hσ ↦ (h σ hσ).symm

theorem Joins.trans {ω : Finset E} {u v w : V} (h : Joins src dst ω u v)
    (h' : Joins src dst ω v w) : Joins src dst ω u w := fun σ hσ ↦ (h σ hσ).trans (h' σ hσ)

theorem Joins.mono {ω ω' : Finset E} {u v : V} (h : Joins src dst ω u v) (hω : ω ⊆ ω') :
    Joins src dst ω' u v := fun σ hσ ↦ h σ fun e he ↦ hσ e (hω he)

theorem joins_of_mem {ω : Finset E} {e : E} (he : e ∈ ω) : Joins src dst ω (src e) (dst e) :=
  fun _ hσ ↦ hσ e he

open scoped Classical in
theorem trivOn_pair (ω : Finset E) (u v : V) :
    trivOn (at' u * at' v) (comp (equalEnds src dst) ⊤ ω) =
      if Joins src dst ω u v then 1 else 0 := by
  unfold trivOn
  refine if_congr ⟨fun h σ hσ ↦ ?_, fun h σ hσ ↦ ?_⟩ rfl rfl
  · have h1 := h σ (mem_comp.2 ⟨trivial, hσ⟩)
    change σ u * σ v = 1 at h1
    rwa [mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at h1
  · change σ u * σ v = 1
    rw [mul_eq_one_iff_eq_inv, Int.units_inv_eq_self]
    exact h σ (mem_comp.1 hσ).2

/-- **The first exit of a cluster.** If `β` is open and its cluster is not contained in `B`, one of
the ends of `β` is joined by the other links inside `B` to an open link that leaves `B`. -/
theorem exists_leaving {ω : Finset E} {β : E} {B : Finset V} (hu : src β ∈ B)
    (hv : dst β ∈ B) {w : V} (hw : w ∉ B) (h : Joins src dst ω (src β) w) :
    ∃ e ∈ leaving src dst B, e ∈ ω ∧ e ≠ β ∧
      (Joins src dst ((ω.erase e).erase β) (src β) (inEnd src dst B e) ∨
        Joins src dst ((ω.erase e).erase β) (dst β) (inEnd src dst B e)) := by
  classical
  by_contra! hno
  set ω' : Finset E := ω.filter fun f ↦ Inside src dst B f ∧ f ≠ β with hω'
  set C : V → Prop := fun w ↦ w ∈ B ∧ (Joins src dst ω' (src β) w ∨ Joins src dst ω' (dst β) w)
    with hC
  have hexit : ∀ e ∈ leaving src dst B, e ∈ ω → ¬ C (inEnd src dst B e) := fun e he heω hCe ↦ by
    have h1 : e ≠ β := fun h ↦ not_inside_of_mem_leaving he (h ▸ ⟨hu, hv⟩)
    have h2 : ω' ⊆ (ω.erase e).erase β := fun f hf ↦ by
      obtain ⟨h3, h4, h5⟩ := mem_filter.1 hf
      exact mem_erase.2 ⟨h5, mem_erase.2
        ⟨fun h ↦ not_inside_of_mem_leaving he (h ▸ h4), h3⟩⟩
    obtain ⟨h3, h4⟩ := hno e he heω h1
    exact hCe.2.elim (fun h ↦ h3 (h.mono h2)) fun h ↦ h4 (h.mono h2)
  have hstep : ∀ f ∈ ω, (C (src f) ↔ C (dst f)) := fun f hf ↦ by
    by_cases hfB : Inside src dst B f
    · by_cases hfβ : f = β
      · rw [hfβ]
        exact iff_of_true ⟨hu, .inl (.refl _ _)⟩ ⟨hv, .inr (.refl _ _)⟩
      · have h1 : Joins src dst ω' (src f) (dst f) :=
          joins_of_mem (mem_filter.2 ⟨hf, hfB, hfβ⟩)
        exact ⟨fun h ↦ ⟨hfB.2, h.2.imp (·.trans h1) (·.trans h1)⟩,
          fun h ↦ ⟨hfB.1, h.2.imp (·.trans h1.symm) (·.trans h1.symm)⟩⟩
    · by_cases h1 : src f ∈ B <;> by_cases h2 : dst f ∈ B
      · exact (hfB ⟨h1, h2⟩).elim
      · have h3 : f ∈ leaving src dst B := by simp [leaving, h1, h2]
        have h4 := hexit f h3 hf
        rw [inEnd, ite_eq_left h1] at h4
        exact iff_of_false h4 fun h ↦ h2 h.1
      · have h3 : f ∈ leaving src dst B := by simp [leaving, h1, h2]
        have h4 := hexit f h3 hf
        rw [inEnd, ite_eq_right h1] at h4
        exact iff_of_false (fun h ↦ h1 h.1) h4
      · exact iff_of_false (fun h ↦ h1 h.1) fun h ↦ h2 h.1
  have h1 := h (fun w ↦ if C w then -1 else 1) fun f hf ↦ by simp only [hstep f hf]
  have h2 : C (src β) := ⟨hu, .inl (.refl _ _)⟩
  have h3 : ¬ C w := fun h ↦ hw h.1
  simp only [h2, h3, ite_true, ite_false] at h1
  exact absurd h1 (by decide)

variable {J : E → ℤˣ}

/-- **The spins of the clusters can be chosen separately.** If the cluster of every open link of the
seam stays in a set in which the signs are trivial, there are spins that agree with the signs on all
open links. -/
theorem exists_signs {ω : Finset E} {B : E → Finset V} {η : E → V → ℤˣ}
    (hη : ∀ β, J β = -1 → ∀ e, src e ∈ B β → dst e ∈ B β → J e = η β (src e) * η β (dst e))
    (hω : ∀ β, J β = -1 → β ∈ ω → ∀ w, Joins src dst ω (src β) w → w ∈ B β) :
    ∃ τ : V → ℤˣ, ∀ e ∈ ω, τ (src e) * τ (dst e) = J e := by
  classical
  let r : Setoid V := ⟨Joins src dst ω, ⟨.refl ω, .symm, .trans⟩⟩
  have hc : ∀ q : Quotient r, ∃ θ : V → ℤˣ, ∀ e ∈ ω, (Quotient.mk r (src e)) = q →
      θ (src e) * θ (dst e) = J e := fun q ↦ by
    by_cases h : ∃ β ∈ ω, J β = -1 ∧ Quotient.mk r (src β) = q
    · obtain ⟨β, hβ, hJ, rfl⟩ := h
      refine ⟨η β, fun e he hq ↦ ?_⟩
      have h1 : Joins src dst ω (src β) (src e) := (Quotient.exact hq).symm
      exact (hη β hJ e (hω β hJ hβ _ h1) (hω β hJ hβ _ (h1.trans (joins_of_mem he)))).symm
    · push Not at h
      refine ⟨1, fun e he hq ↦ ?_⟩
      rw [(Int.units_eq_one_or (J e)).resolve_right fun hJ ↦ h e he hJ hq]
      rfl
  choose θ hθ using hc
  refine ⟨fun v ↦ θ (Quotient.mk r v) v, fun e he ↦ ?_⟩
  have h1 : Quotient.mk r (dst e) = Quotient.mk r (src e) := Quotient.sound (joins_of_mem he).symm
  dsimp only
  rw [h1]
  exact hθ _ e he rfl

variable {t a : E → ℝ}

/-- The sum of the weights with signs as a sum over sets of open links. -/
theorem sum_signedWeight_eq (ha : ∀ e, a e * (1 - t e) = 2 * t e) :
    ∑ σ, coupledWeight (fun e ↦ symmDiff {src e} {dst e}) (fun e ↦ sgnR (J e) * t e) σ =
      (∏ e, (1 - t e)) * ∑ ω : Finset E, (∏ e ∈ ω, a e) *
        #{σ : V → ℤˣ | ∀ e ∈ ω, σ (src e) * σ (dst e) = J e} := by
  have h1 : ∀ σ : V → ℤˣ, coupledWeight (fun e ↦ symmDiff {src e} {dst e})
      (fun e ↦ sgnR (J e) * t e) σ = (∏ e, (1 - t e)) * ∑ ω : Finset E, (∏ e ∈ ω, a e) *
        if ∀ e ∈ ω, σ (src e) * σ (dst e) = J e then 1 else 0 := fun σ ↦ by
    have h2 : ∀ e, 1 + sgnR (J e) * t e * spin (symmDiff {src e} {dst e}) σ =
        (1 - t e) * (1 + a e * if σ (src e) * σ (dst e) = J e then 1 else 0) := fun e ↦ by
      have h3 := ha e
      have h4 : spin (symmDiff {src e} {dst e}) σ = sgnR (σ (src e) * σ (dst e)) := by
        rw [← pairSpin_eq, pairSpin, sgnR, Units.val_mul, Int.cast_mul]
      rw [h4]
      generalize σ (src e) * σ (dst e) = s
      split_ifs with h
      · have h5 : sgnR (J e) * sgnR s = 1 := by rw [h]; exact unit_sq _
        linear_combination t e * h5 - h3
      · have h5 : sgnR (J e) * sgnR s = -1 := by
          rcases Int.units_eq_one_or (J e) with h6 | h6 <;>
            rcases Int.units_eq_one_or s with h7 | h7 <;> simp [h6, h7, sgnR] at h ⊢
        linear_combination t e * h5
    rw [coupledWeight, prod_congr rfl fun e _ ↦ h2 e, prod_mul_distrib, prod_one_add, powerset_univ]
    refine congrArg _ (sum_congr rfl fun ω _ ↦ ?_)
    rw [prod_mul_distrib]
    congr 1
    split_ifs with h
    · exact prod_eq_one fun e he ↦ ite_eq_left (h e he)
    · push Not at h
      obtain ⟨e, he, h⟩ := h
      exact prod_eq_zero he (ite_eq_right h)
  simp only [h1, ← mul_sum]
  rw [sum_comm]
  refine congrArg _ (sum_congr rfl fun ω _ ↦ ?_)
  rw [← mul_sum, sum_boole]

private theorem units_aux : ∀ a₁ a₂ a₃ a₄ : ℤˣ, a₁ * a₂ = a₃ * a₄ ↔ a₁ * a₃ = a₂ * a₄ := by decide

theorem card_signs {ω : Finset E} {τ : V → ℤˣ} (hτ : ∀ e ∈ ω, τ (src e) * τ (dst e) = J e) :
    #{σ : V → ℤˣ | ∀ e ∈ ω, σ (src e) * σ (dst e) = J e} =
      Nat.card (comp (equalEnds src dst) ⊤ ω) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine card_equiv (Equiv.mulRight τ) fun σ ↦ ?_
  simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulRight, mem_comp, Subgroup.mem_top,
    mem_equalEnds, Pi.mul_apply]
  refine forall₂_congr fun e he ↦ ?_
  rw [← hτ e he]
  exact units_aux _ _ _ _

/-- **A seam in a system with decaying correlations.** -/
theorem prod_mul_sum_weight_le_signed (ht0 : ∀ e, 0 ≤ t e) (ht : ∀ e, t e < 1)
    (ha : ∀ e, a e * (1 - t e) = 2 * t e) {B : E → Finset V} {η : E → V → ℤˣ}
    (hB : ∀ β, J β = -1 → src β ∈ B β ∧ dst β ∈ B β)
    (hη : ∀ β, J β = -1 → ∀ e, src e ∈ B β → dst e ∈ B β → J e = η β (src e) * η β (dst e))
    {x : E → ℝ} (hx1 : ∀ β, J β = -1 → x β ≤ 1)
    (hx : ∀ β, J β = -1 → a β * ∑ e ∈ leaving src dst (B β), a e *
      (mean src dst t (pairSpin (src β) (inEnd src dst (B β) e)) +
        mean src dst t (pairSpin (dst β) (inEnd src dst (B β) e))) ≤ x β) :
    (∏ β with J β = -1, (1 - x β)) * ∑ σ, Ising.weight src dst t σ ≤
      ∑ σ, coupledWeight (fun e ↦ symmDiff {src e} {dst e}) (fun e ↦ sgnR (J e) * t e) σ := by
  classical
  set K := equalEnds src dst with hK
  set w : Finset E → ℝ := RandomCluster.weight K a ⊤ with hw
  have ha0 : ∀ e, 0 ≤ a e := fun e ↦ by
    have h1 := sub_pos.2 (ht e)
    have h2 := ha e
    by_contra! h
    nlinarith [ht0 e, mul_neg_of_neg_of_pos h h1]
  have hw0 : ∀ ω, 0 ≤ w ω := RandomCluster.weight_nonneg ha0 ⊤
  have hZ0 : 0 < ∑ ω, w ω := RandomCluster.sum_weight_pos ha0 ⊤
  have hP : 0 ≤ ∏ e, (1 - t e) := prod_nonneg fun e _ ↦ (sub_pos.2 (ht e)).le
  -- the clusters of the links of the seam
  set g : E → Finset E → ℝ := fun β ω ↦
    if β ∈ ω ∧ ∃ v, v ∉ B β ∧ Joins src dst ω (src β) v then 0 else 1 with hg
  have hg0 : ∀ β ω, 0 ≤ g β ω := fun β ω ↦ by simp only [hg]; split_ifs <;> norm_num
  have hg1 : ∀ β ω, g β ω ≤ 1 := fun β ω ↦ by simp only [hg]; split_ifs <;> norm_num
  have hga : ∀ β, Antitone (g β) := fun β ω ω' h ↦ by
    simp only [hg]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · norm_num
    · exact (h1 ⟨h h2.1, h2.2.imp fun v hv ↦ ⟨hv.1, hv.2.mono h⟩⟩).elim
    · exact le_rfl
  -- the sum with signs
  have hsig : ∑ σ, coupledWeight (fun e ↦ symmDiff {src e} {dst e}) (fun e ↦ sgnR (J e) * t e) σ ≥
      (∏ e, (1 - t e)) * ∑ ω, w ω * ∏ β with J β = -1, g β ω := by
    rw [sum_signedWeight_eq ha, ge_iff_le]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ ↦ ?_) hP
    have hp0 : 0 ≤ ∏ e ∈ ω, a e := prod_nonneg fun e _ ↦ ha0 e
    by_cases h : ∀ β, J β = -1 → g β ω = 1
    · obtain ⟨τ, hτ⟩ := exists_signs hη fun β hJ hβ v hv ↦ by
        by_contra hvB
        have h1 := h β hJ
        simp only [hg, ite_eq_left (show β ∈ ω ∧ ∃ v, v ∉ B β ∧ Joins src dst ω (src β) v from
          ⟨hβ, v, hvB, hv⟩)] at h1
        exact zero_ne_one h1
      rw [prod_eq_one fun β hβ ↦ h β (mem_filter.1 hβ).2, mul_one, card_signs hτ]
      exact le_rfl
    · push Not at h
      obtain ⟨β, hJ, hβ⟩ := h
      have h1 : g β ω = 0 := by
        by_contra h2
        apply hβ
        simp only [hg] at h2 ⊢
        split_ifs at h2 ⊢ with h3
        · exact (h2 rfl).elim
        · rfl
      rw [prod_eq_zero (mem_filter.2 ⟨mem_univ β, hJ⟩) h1, mul_zero]
      exact mul_nonneg hp0 (Nat.cast_nonneg _)
  -- the sum without signs
  have hone : ∑ σ, Ising.weight src dst t σ = (∏ e, (1 - t e)) * ∑ ω, w ω := by
    have h1 := sum_signedWeight_eq (V := V) (J := fun _ ↦ 1) (src := src) (dst := dst) ha
    have h2 : (fun e ↦ sgnR 1 * t e) = t := funext fun e ↦ by simp [sgnR]
    rw [h2] at h1
    refine h1.trans (congrArg _ (sum_congr rfl fun ω _ ↦ ?_))
    rw [card_signs (J := fun _ ↦ 1) (τ := 1) fun e _ ↦ one_mul _]
    rfl
  -- one link of the seam
  have hmean : ∀ u v, ∑ ω, w ω * (if Joins src dst ω u v then 1 else 0) =
      mean src dst t (pairSpin u v) * ∑ ω, w ω := fun u v ↦ by
    have h1 := mean_pair_eq_clusterMean (src := src) (dst := dst) ht ha u v
    have h2 : (fun σ : V → ℤˣ ↦ spin {u} σ * spin {v} σ) = pairSpin u v := funext fun σ ↦ by
      simp [spin, pairSpin]
    rw [h2] at h1
    rw [h1, clusterMean, div_mul_cancel₀ _ hZ0.ne']
    exact sum_congr rfl fun ω _ ↦ by rw [trivOn_pair, mul_comm]
  have hbad : ∀ β ∈ (univ.filter fun β ↦ J β = -1),
      (1 - x β) * ∑ ω, w ω ≤ ∑ ω, w ω * g β ω := fun β hβ ↦ by
    have hJ := (mem_filter.1 hβ).2
    have h1 : ∀ ω, w ω - w ω * g β ω ≤ ∑ e ∈ leaving src dst (B β), w ω * (if e ∈ ω then
        (if β ∈ ω.erase e then
          (if Joins src dst ((ω.erase e).erase β) (src β) (inEnd src dst (B β) e) then 1 else 0) +
          (if Joins src dst ((ω.erase e).erase β) (dst β) (inEnd src dst (B β) e) then 1 else 0)
          else 0) else 0) := fun ω ↦ by
      have hpos : ∀ e, 0 ≤ w ω * (if e ∈ ω then (if β ∈ ω.erase e then
          (if Joins src dst ((ω.erase e).erase β) (src β) (inEnd src dst (B β) e) then 1 else 0) +
          (if Joins src dst ((ω.erase e).erase β) (dst β) (inEnd src dst (B β) e) then 1 else 0)
          else 0) else (0 : ℝ)) := fun e ↦ mul_nonneg (hw0 ω) (by split_ifs <;> norm_num)
      by_cases h : β ∈ ω ∧ ∃ v, v ∉ B β ∧ Joins src dst ω (src β) v
      · obtain ⟨h2, v, hv, h3⟩ := h
        obtain ⟨e, he, heω, heβ, h4⟩ := exists_leaving (hB β hJ).1 (hB β hJ).2 hv h3
        have h5 : g β ω = 0 := ite_eq_left ⟨h2, v, hv, h3⟩
        rw [h5, mul_zero, sub_zero]
        refine le_trans ?_ (single_le_sum (fun e _ ↦ hpos e) he)
        rw [ite_eq_left heω, ite_eq_left (mem_erase.2 ⟨heβ.symm, h2⟩)]
        refine le_mul_of_one_le_right (hw0 ω) ?_
        rcases h4 with h4 | h4
        · rw [ite_eq_left h4]
          split_ifs <;> norm_num
        · rw [ite_eq_left h4]
          split_ifs <;> norm_num
      · have h5 : g β ω = 1 := ite_eq_right h
        rw [h5, mul_one, sub_self]
        exact sum_nonneg fun e _ ↦ hpos e
    have h2 := sum_le_sum fun ω (_ : ω ∈ univ) ↦ h1 ω
    rw [sum_sub_distrib, sum_comm] at h2
    have h3 : ∀ e, ∑ ω, w ω * (if e ∈ ω then (if β ∈ ω.erase e then
          (if Joins src dst ((ω.erase e).erase β) (src β) (inEnd src dst (B β) e) then 1 else 0) +
          (if Joins src dst ((ω.erase e).erase β) (dst β) (inEnd src dst (B β) e) then 1 else 0)
          else 0) else (0 : ℝ)) ≤ a e * (a β *
        ((mean src dst t (pairSpin (src β) (inEnd src dst (B β) e)) +
          mean src dst t (pairSpin (dst β) (inEnd src dst (B β) e))) * ∑ ω, w ω)) := fun e ↦ by
      set F : Finset E → ℝ := fun ω ↦
        (if Joins src dst ω (src β) (inEnd src dst (B β) e) then 1 else 0) +
          (if Joins src dst ω (dst β) (inEnd src dst (B β) e) then 1 else 0) with hF
      have hF0 : ∀ ω, 0 ≤ F ω := fun ω ↦ by simp only [hF]; split_ifs <;> norm_num
      have h4 := RandomCluster.sum_mem_mul_le (K := K) (D := ⊤) ha0 e
        (f := fun ω ↦ if β ∈ ω then F (ω.erase β) else 0) fun ω ↦ by
          split_ifs
          exacts [hF0 _, le_rfl]
      refine h4.trans (mul_le_mul_of_nonneg_left ?_ (ha0 e))
      refine (RandomCluster.sum_mem_mul_le (K := K) (D := ⊤) ha0 β hF0).trans_eq ?_
      rw [add_mul, ← hmean, ← hmean, ← sum_add_distrib]
      exact congrArg _ (sum_congr rfl fun ω _ ↦ mul_add _ _ _)
    have h4 := h2.trans (sum_le_sum fun e _ ↦ h3 e)
    have h5 : ∑ e ∈ leaving src dst (B β), a e * (a β *
        ((mean src dst t (pairSpin (src β) (inEnd src dst (B β) e)) +
          mean src dst t (pairSpin (dst β) (inEnd src dst (B β) e))) * ∑ ω, w ω)) =
        (a β * ∑ e ∈ leaving src dst (B β), a e *
          (mean src dst t (pairSpin (src β) (inEnd src dst (B β) e)) +
            mean src dst t (pairSpin (dst β) (inEnd src dst (B β) e)))) * ∑ ω, w ω := by
      generalize ∑ ω, w ω = Z
      rw [mul_sum, sum_mul]
      exact sum_congr rfl fun e _ ↦ by ring
    rw [h5] at h4
    have h6 := mul_le_mul_of_nonneg_right (hx β hJ) hZ0.le
    linarith
  have hfkg := RandomCluster.prod_le_sum_prod (K := K) (D := ⊤) ha0
    (univ.filter fun β ↦ J β = -1) hg0 hg1 hga (q := fun β ↦ 1 - x β)
    (fun β hβ ↦ sub_nonneg.2 (hx1 β (mem_filter.1 hβ).2)) hbad
  rw [hone]
  refine le_trans ?_ hsig
  have h1 := mul_le_mul_of_nonneg_left hfkg hP
  linarith

end LGT.Ising

end
