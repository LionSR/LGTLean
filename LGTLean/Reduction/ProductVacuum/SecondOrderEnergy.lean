/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.LowestMinMax
import LGTLean.Net.SchriefferWolff.VacuumConfigurations
import LGTLean.Reduction.ProductVacuum.InfiniteSites

/-!
# The energy of a weakly perturbed product vacuum to second order

Let `H = Σ_e ε_e + Σ_i V_i` act on the finite combinations of configurations of finitely many sites,
each with any number of states. The energy `ε_e` vanishes on the vacuum state of the site and is at
least `Δ > 0` on the others. The terms are symmetric, local on sets `S_i` of at most `k` sites for
an exchange factor `σ`, bosonic or fermionic, of norm at most `C_i`, with `Σ_{i : e ∈ S_i} C_i ≤ J`
for every site. Every `V_i |o⟩` is a combination of configurations of one energy `ω_i ≥ Δ`, and
these vectors are orthogonal to each other and to the vacuum. If `8 J ≤ Δ` and `4 k J ≤ Δ`, the
lowest energy `E₀` satisfies

`|E₀ + Σ_i ‖V_i |o⟩‖² / ω_i| ≤ 8 (k J / Δ)² Σ_i C_i`

(`LGT.ProductVacuum.IsSecondOrderPerturbation.abs_minMaxValueOn_add_le`). The conditions and the
constant do not depend on the number of sites, and the error is of third order for every term.

*Proof.* This is `ManyBody.IsDiagonalAddTerms.abs_lowestEnergy_sub_le`, the local Schrieffer–Wolff
transformation with an extensive error; the operators outside a region are the creation operators
of the excitations outside it.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody Finset
open scoped InnerProductSpace

noncomputable section

namespace LGT

namespace ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, DecidableEq (X e)]
  {M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis (Config X) ℂ M} {o : Config X}
  {σ : ExchangeFactor o} {ε : ∀ e, X e → ℝ} {ι : Type*} [Fintype ι] {S : ι → Finset E}
  {V : ι → Module.End ℂ M} {C ω : ι → ℝ} {Δ J : ℝ} {k : ℕ}

/-! ### Creation operators -/

omit [DecidableEq E] in
/-- A creation operator is a contraction. -/
theorem isL2Bounded_createEnd (x : Config X) : IsL2Bounded b (createEnd b σ x) 1 := by
  classical
  refine isL2Bounded_of_basis (a := fun y ↦ if Apart o x y then σ.factor x y else 0) (σ := join o x)
    (fun y ↦ ?_) (fun y hy y' hy' h ↦ funext fun e ↦ ?_) zero_le_one fun y ↦ ?_
  · rw [createEnd_basis, ite_smul, zero_smul]
  · have h1 : Apart o x y := by_contra fun h2 ↦ hy (ite_eq_right h2)
    have h2 : Apart o x y' := by_contra fun h3 ↦ hy' (ite_eq_right h3)
    have h3 := congrFun h e
    have h4 := h1 e
    have h5 := h2 e
    grind [join]
  · split_ifs
    · rw [σ.norm_factor]
    · simp

omit [DecidableEq E] in
/-- A local operator does not change which sites outside its region are excited. -/
theorem exc_iff_of_mem_localAlgebra {T : Finset E} {A : Module.End ℂ M}
    (hA : A ∈ localAlgebra b σ T) {e : E} (he : e ∉ T) {x y : Config X}
    (h : b.repr (A (b y)) x ≠ 0) : x e ≠ o e ↔ y e ≠ o e := by
  have h1 := LinearMap.congr_fun ((mem_localAlgebra_iff.1 hA).2 e he).eq (b y)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, excitedProj_basis] at h1
  by_cases hy : y e = o e
  · rw [ite_eq_left hy, map_zero] at h1
    have h2 := repr_excitedProj (b := b) (o := o) e (A (b y)) x
    rw [← h1, map_zero, Finsupp.zero_apply] at h2
    exact iff_of_false (fun hx ↦ h (by rw [h2, ite_eq_right hx])) (not_not.2 hy)
  · rw [ite_eq_right hy] at h1
    refine iff_of_true (fun hx ↦ h ?_) hy
    rw [h1, repr_excitedProj, ite_eq_left hx]

omit [DecidableEq E] in
/-- **A local operator on a configuration without excitations in its region**: the created
excitations are those that it creates from the vacuum. -/
theorem exists_join_of_mem_localAlgebra {T : Finset E} {A : Module.End ℂ M}
    (hA : A ∈ localAlgebra b σ T) {x y : Config X} (hy : ∀ e ∈ T, y e = o e)
    (h : b.repr (A (b y)) x ≠ 0) :
    ∃ z, b.repr (A (b o)) z ≠ 0 ∧ Apart o y z ∧ x = join o y z := by
  classical
  have h0 : createEnd b σ y (b o) = b y := by
    rw [createEnd_basis, ite_eq_left (fun e ↦ .inr rfl), σ.factor_vacuum, one_smul, join_vacuum]
  have h1 := LinearMap.congr_fun ((mem_localAlgebra_iff.1 hA).1 y hy).eq (b o)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h0] at h1
  rw [h1, ← b.linearCombination_repr (A (b o)), Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum, map_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨z, hz, h2⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [map_smul, createEnd_basis] at h2
  refine ⟨z, Finsupp.mem_support_iff.1 hz, ?_⟩
  split_ifs at h2 with h3
  · refine ⟨h3, by_contra fun h4 ↦ h2 ?_⟩
    simp [Finsupp.single_eq_of_ne h4]
  · simp at h2

omit [DecidableEq E] in
/-- **Local operators are scalars on the configurations without excitations in their region.** -/
theorem repr_of_mem_localAlgebra_of_vacuum {T : Finset E} {A : Module.End ℂ M}
    (hA : A ∈ localAlgebra b σ T) {x y : Config X} (hx : ∀ e ∈ T, x e = o e)
    (hy : ∀ e ∈ T, y e = o e) :
    b.repr (A (b y)) x = b.repr (b y) x * b.repr (A (b o)) o := by
  classical
  by_cases hxy : x = y
  · subst hxy
    have h0 : createEnd b σ x (b o) = b x := by
      rw [createEnd_basis, ite_eq_left (fun e ↦ .inr rfl), σ.factor_vacuum, one_smul, join_vacuum]
    have h1 := LinearMap.congr_fun ((mem_localAlgebra_iff.1 hA).1 x hx).eq (b o)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h0] at h1
    have h2 : Finsupp.lapply x ∘ₗ b.repr.toLinearMap ∘ₗ createEnd b σ x =
        Finsupp.lapply o ∘ₗ b.repr.toLinearMap := b.ext fun z ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply,
        createEnd_basis, b.repr_self, Finsupp.single_apply]
      by_cases hz : z = o
      · subst hz
        rw [ite_eq_left (fun e ↦ .inr rfl), σ.factor_vacuum, one_smul, join_vacuum, b.repr_self]
        simp
      · rw [ite_eq_right (Ne.symm hz)]
        split_ifs with h3
        · have h4 : join o x z ≠ x := fun h5 ↦ hz (funext fun e ↦ by
            have h6 := congrFun h5 e
            have h7 := h3 e
            grind [join])
          rw [map_smul, b.repr_self, _root_.smul_apply, Finsupp.single_eq_of_ne h4.symm,
            smul_zero]
        · simp
    rw [h1, b.repr_self, Finsupp.single_eq_same, one_mul]
    exact LinearMap.congr_fun h2 _
  · rw [b.repr_self, Finsupp.single_eq_of_ne hxy, zero_mul]
    by_contra h
    obtain ⟨z, hz, -, rfl⟩ := exists_join_of_mem_localAlgebra hA hy h
    refine hxy (funext fun e ↦ ?_)
    by_cases he : e ∈ T
    · rw [hx e he, hy e he]
    · have h1 : z e = o e := not_not.1 fun h2 ↦ (exc_iff_of_mem_localAlgebra hA he hz).1 h2 rfl
      grind [join]

omit [DecidableEq E] in
/-- The energy of two sets of excitations at different sites. -/
theorem energy_join (h0 : ∀ e, ε e (o e) = 0) {x y : Config X} (h : Apart o x y) :
    energy ε (join o x y) = energy ε x + energy ε y := by
  rw [energy, energy, energy, ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases hx : x e = o e
  · simp [join, hx, h0]
  · simp [join, hx, (h e).resolve_left hx, h0]

/-! ### The perturbation -/

variable (b σ ε S V C ω Δ J k) in
/-- **A perturbation of a product vacuum by symmetric local terms, each of which creates
excitations of one energy** `ω_i`, orthogonal to those of the other terms. -/
structure IsSecondOrderPerturbation : Prop where
  /-- The vacuum state of a site has energy zero. -/
  energy_vacuum : ∀ e, ε e (o e) = 0
  /-- The other states have at least the energy of the gap. -/
  le_energy : ∀ e a, a ≠ o e → Δ ≤ ε e a
  /-- The gap is positive. -/
  gap_pos : 0 < Δ
  /-- The terms are local. -/
  mem_localAlgebra : ∀ i, V i ∈ localAlgebra b σ (S i)
  /-- The bounds are not negative. -/
  nonneg : ∀ i, 0 ≤ C i
  /-- The terms are bounded. -/
  bounded : ∀ i, IsL2Bounded b (V i) (C i)
  /-- The terms are symmetric. -/
  isAdjoint : ∀ i, IsAdjoint b (V i) (V i)
  /-- Terms on disjoint regions commute. -/
  commute : ∀ i j, Disjoint (S i) (S j) → Commute (V i) (V j)
  /-- A term has no vacuum expectation value. -/
  repr_vacuum : ∀ i, b.repr (V i (b o)) o = 0
  /-- A term creates configurations of one energy. -/
  energy_eq : ∀ i x, b.repr (V i (b o)) x ≠ 0 → energy ε x = ω i
  /-- This energy is at least the gap. -/
  gap_le : ∀ i, Δ ≤ ω i
  /-- Different terms create orthogonal vectors. -/
  orthogonal : ∀ i j, i ≠ j → basisInner b (V i (b o)) (V j (b o)) = 0
  /-- A term acts on at most `k` sites. -/
  card_support_le : ∀ i, (S i).card ≤ k
  /-- The strength is not negative. -/
  strength_nonneg : 0 ≤ J
  /-- The strength of the terms at a site. -/
  strength_le : ∀ e, ∑ i with e ∈ S i, C i ≤ J
  /-- The terms are weak. -/
  weak : 8 * J ≤ Δ
  /-- The terms are weak in comparison with the size of their regions. -/
  weak' : 4 * (k * J) ≤ Δ

namespace IsSecondOrderPerturbation

variable (h : IsSecondOrderPerturbation b σ ε S V C ω Δ J k)

include h

theorem isDiagonalAddTerms : IsDiagonalAddTerms b (energyEnd b ε + ∑ i, V i) (energy ε) V C where
  apply_basis y := by
    rw [LinearMap.add_apply, energyEnd_basis, LinearMap.sum_apply]
  nonneg := h.nonneg
  bounded := h.bounded
  symm := h.isAdjoint

theorem energy_nonneg (y : Config X) : 0 ≤ energy ε y := by
  classical
  exact sum_nonneg fun e _ ↦ by
    by_cases he : y e = o e
    · rw [he, h.energy_vacuum]
    · exact h.gap_pos.le.trans (h.le_energy e _ he)

theorem isVacuumConfig : IsVacuumConfig (energy ε) (fun e (y : Config X) ↦ y e ≠ o e) o Δ where
  add_le y s hs := by
    have h1 : energy ε o = 0 := sum_eq_zero fun e _ ↦ h.energy_vacuum e
    rw [h1, zero_add, mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun e he ↦ h.le_energy e _ (hs e he)).trans
      (sum_le_univ_sum_of_nonneg fun e ↦ by
        by_cases he : y e = o e
        · rw [he, h.energy_vacuum]
        · exact h.gap_pos.le.trans (h.le_energy e _ he))
  vacuum e := not_not.2 rfl
  unique y hy := funext fun e ↦ not_not.1 (hy e)

omit h in
omit [DecidableEq E] in
theorem isOutside : IsOutside b (fun e (y : Config X) ↦ y e ≠ o e) o
    fun Z ↦ {A | ∃ x : Config X, (∀ e ∈ Z, x e = o e) ∧ A = createEnd b σ x} where
  bounded := by
    rintro Z _ ⟨x, -, rfl⟩
    exact ⟨1, zero_le_one, isL2Bounded_createEnd x⟩
  anti := by
    rintro Z Z' hZ _ ⟨x, hx, rfl⟩
    exact ⟨x, fun e he ↦ hx e (hZ he), rfl⟩
  exc_iff := by
    rintro Z _ ⟨x, hx, rfl⟩ e he y z hz
    rw [createEnd_basis] at hz
    split_ifs at hz with h1
    · have h2 : z = join o x y := by_contra fun h3 ↦ hz (by simp [Finsupp.single_eq_of_ne h3])
      rw [h2, join, ite_eq_left (hx e he)]
    · simp at hz
  mem_span Z y hy := by
    refine Submodule.subset_span ⟨createEnd b σ y, Submonoid.subset_closure
      ⟨y, fun e he ↦ not_not.1 (hy e he), rfl⟩, ?_⟩
    rw [createEnd_basis, ite_eq_left (fun e ↦ .inr rfl), σ.factor_vacuum, one_smul, join_vacuum]

/-- **The energy to second order with an extensive error of third order.** -/
theorem abs_minMaxValueOn_add_le :
    |minMaxValueOn b (energyEnd b ε + ∑ i, V i) ⊤ 0 +
        ∑ i, (basisInner b (V i (b o)) (V i (b o))).re / ω i| ≤
      8 * (k * J / Δ) ^ 2 * ∑ i, C i := by
  have : Nonempty (Config X) := ⟨o⟩
  have hv := h.isVacuumConfig
  have h1 : energy ε o = 0 := sum_eq_zero fun e _ ↦ h.energy_vacuum e
  have key := h.isDiagonalAddTerms.abs_lowestEnergy_sub_le (e := ω) (ε := Δ) (J := J) (k := k) hv
    (isOutside (b := b) (σ := σ)) h.gap_pos
    (by
      rintro i _ ⟨x, hx, rfl⟩
      exact ((mem_localAlgebra_iff.1 (h.mem_localAlgebra i)).1 x hx).symm)
    (fun i e he y x hxy ↦ exc_iff_of_mem_localAlgebra (h.mem_localAlgebra i) he hxy)
    h.commute h.gap_pos h.gap_le
    (fun i y x hy hxy _ ↦ by
      obtain ⟨z, hz, h2, rfl⟩ := exists_join_of_mem_localAlgebra (h.mem_localAlgebra i)
        (fun e he ↦ not_not.1 (hy e he)) hxy
      exact (energy_join h.energy_vacuum h2).trans (by rw [h.energy_eq i z hz]))
    h.card_support_le h.strength_nonneg h.strength_le h.weak h.weak' h.repr_vacuum h.orthogonal
  rw [h.isDiagonalAddTerms.lowestEnergy_eq (m := -∑ i, C i) fun x ↦ ?_, h1, zero_sub,
    sub_neg_eq_add] at key
  · simpa only [norm_sq_toL2] using key
  · have h2 := (abs_le.1 ((IsL2Bounded.sum univ fun i _ ↦ h.bounded i).abs_re_basisInner_le x)).1
    have h3 : 0 ≤ (basisInner b x (energyEnd b ε x)).re := by
      have h4 : IsWeakPerturbationOn b σ ε (fun _ : Empty ↦ ∅) (fun _ ↦ 0) Δ 0 1 0 :=
        { energy_vacuum := h.energy_vacuum
          le_energy := h.le_energy
          gap_pos := h.gap_pos
          card_support_le := by simp
          one_le := le_rfl
          card_terms_le := by simp
          nonneg := by simp
          weak := by simpa using h.gap_pos.le
          mem_localAlgebra := by simp
          bounded := by simp
          isAdjoint := by simp [IsAdjoint] }
      exact h4.re_basisInner_energyEnd_nonneg x
    rw [LinearMap.add_apply, map_add, Complex.add_re]
    linarith

end IsSecondOrderPerturbation

end ProductVacuum

end LGT

end
