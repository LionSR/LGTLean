/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EffectiveStar

/-!
# The interaction of two couplings in the fourth order

Two couplings `t₁`, `t₂` that excite a common site, as in `LGTLean/Reduction/EffectiveStar.lean`,
each with an excitation of its own (the flux on its link) that the other one does not change. Then
the energy of the configuration `y` in the orders two to four with both couplings is the sum of the
energies with one of them and the interaction

`2 q₁ q₂ / D³ - ‖c‖² / (D² Z)`, `c = t₁ t₂ y + t₂ t₁ y`,

if every configuration in `c` has the energy `Z`
(`LGT.PatternGap.IsStar.expectation_pair`). The first term is the second order squared, the second
one the gain of the two couplings together.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B ι : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] [DecidableEq ι]
  {h : B → (𝔼 → κ) → ℝ} {I : B → Finset 𝔼} {J : ℝ} {n₀ : ℕ}
  {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {t : ι → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {s : ι → Finset 𝔼} {y : 𝔼 → κ}
  {q : ι → ℝ} {D Z : ℝ} {i j : ι}

omit [Fintype 𝔼] [DecidableEq 𝔼] in
/-- Vectors with disjoint supports are orthogonal. -/
theorem inner_eq_zero_of_support {X : Type*} {φ ψ : ℓ²(X, ℂ)} (hφψ : ∀ x, φ x ≠ 0 → ψ x = 0) :
    ⟪φ, ψ⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  refine (tsum_congr fun x ↦ ?_).trans tsum_zero
  rw [RCLike.inner_apply]
  by_cases hx : φ x = 0
  · rw [hx, map_zero, mul_zero]
  · rw [hφψ x hx, zero_mul]

/-- **Two couplings with excitations of their own**: `F i x` says that the configuration `x` has the
excitation of the coupling `i`. -/
structure HasOwnExcitations (y : 𝔼 → κ) (i j : ι) (t : ι → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
    (q : ι → ℝ) (F : ι → (𝔼 → κ) → Prop) : Prop where
  one : ∀ k ∈ ({i, j} : Finset ι), ∀ x, t k (ketL2 y) x ≠ 0 →
    F k x ∧ ∀ l ∈ ({i, j} : Finset ι), l ≠ k → ¬F l x
  same : ∀ k ∈ ({i, j} : Finset ι), ∀ x,
    (t k (t k (ketL2 y)) - (q k : ℂ) • ketL2 y) x ≠ 0 →
      F k x ∧ ∀ l ∈ ({i, j} : Finset ι), l ≠ k → ¬F l x
  both : ∀ k ∈ ({i, j} : Finset ι), ∀ l ∈ ({i, j} : Finset ι), l ≠ k → ∀ x,
    t k (t l (ketL2 y)) x ≠ 0 → F k x ∧ F l x

/-- **The interaction of two couplings.** -/
theorem IsStar.expectation_pair (hij : i ≠ j) (hS : IsStar h I y {i, j} t s q D)
    (h𝒞 : IsPatternSpace h I 𝒞 n₀) (hJ : 0 < J) (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x)
    (ht : ∀ k ∈ ({i, j} : Finset ι), t k ∈ 𝒞 (s k)) {F : ι → (𝔼 → κ) → Prop}
    (hF : HasOwnExcitations y i j t q F)
    (hnorm : ∀ k ∈ ({i, j} : Finset ι), ‖t k (ketL2 y)‖ ^ 2 = q k)
    (hZ : ∀ x, (t i (t j (ketL2 y)) + t j (t i (ketL2 y))) x ≠ 0 →
      labelEnergy (energyLabel h I Finset.univ x) = Z) :
    expectation y (effectiveTerms I hJ hh (starFamily t s {i, j})) =
      expectation y (effectiveTerms I hJ hh (starFamily t s {i})) +
      expectation y (effectiveTerms I hJ hh (starFamily t s {j})) +
      (2 * q i * q j / D ^ 3 -
        ‖t i (t j (ketL2 y)) + t j (t i (ketL2 y))‖ ^ 2 / (D ^ 2 * Z)) := by
  classical
  have hD := hS.pos
  have hi : i ∈ ({i, j} : Finset ι) := by simp
  have hj : j ∈ ({i, j} : Finset ι) := by simp
  have hsub : ∀ k ∈ ({i, j} : Finset ι), IsStar h I y {k} t s q D := fun k hk ↦
    { vacuum := hS.vacuum
      isSelfAdjoint := fun l hl ↦ by rw [Finset.mem_singleton.1 hl]; exact hS.isSelfAdjoint k hk
      pattern := fun l hl ↦ by rw [Finset.mem_singleton.1 hl]; exact hS.pattern k hk
      pos := hD
      energy := fun l hl ↦ by rw [Finset.mem_singleton.1 hl]; exact hS.energy k hk
      excited := fun l hl m hm ↦ by
        rw [Finset.mem_singleton.1 hl, Finset.mem_singleton.1 hm]; exact hS.excited k hk k hk
      square := fun l hl ↦ by rw [Finset.mem_singleton.1 hl]; exact hS.square k hk
      cross := fun l hl m hm hlm ↦ absurd
        ((Finset.mem_singleton.1 hl).trans (Finset.mem_singleton.1 hm).symm) hlm }
  -- the vectors
  set k₁ := t i (ketL2 y) with hk₁
  set k₂ := t j (ketL2 y) with hk₂
  set r₁ := t i k₁ - (q i : ℂ) • ketL2 y with hr₁
  set r₂ := t j k₂ - (q j : ℂ) • ketL2 y with hr₂
  set c := t i k₂ + t j k₁ with hc
  set d : ℂ := ((D⁻¹ : ℝ) : ℂ) with hd
  set E := invEnergy h I Finset.univ J hJ hh with hE
  have s₁ : ∀ x, k₁ x ≠ 0 → F i x ∧ ¬F j x := fun x hx ↦
    ⟨(hF.one i hi x hx).1, (hF.one i hi x hx).2 j hj (Ne.symm hij)⟩
  have s₂ : ∀ x, k₂ x ≠ 0 → F j x ∧ ¬F i x := fun x hx ↦
    ⟨(hF.one j hj x hx).1, (hF.one j hj x hx).2 i hi hij⟩
  have s₃ : ∀ x, r₁ x ≠ 0 → F i x ∧ ¬F j x := fun x hx ↦
    ⟨(hF.same i hi x hx).1, (hF.same i hi x hx).2 j hj (Ne.symm hij)⟩
  have s₄ : ∀ x, r₂ x ≠ 0 → F j x ∧ ¬F i x := fun x hx ↦
    ⟨(hF.same j hj x hx).1, (hF.same j hj x hx).2 i hi hij⟩
  have s₅ : ∀ x, c x ≠ 0 → F i x ∧ F j x := fun x hx ↦ by
    by_cases h1 : t i k₂ x = 0
    · have h2 : t j k₁ x ≠ 0 := fun h2 ↦ hx (by
        change t i k₂ x + t j k₁ x = 0
        rw [h1, h2, add_zero])
      exact (hF.both j hj i hi hij x h2).symm
    · exact hF.both i hi j hj (Ne.symm hij) x h1
  have hEs : ∀ φ x, E φ x = (((labelEnergy (energyLabel h I Finset.univ x))⁻¹ : ℝ) : ℂ) * φ x :=
    fun φ x ↦ invEnergy_apply hJ hh φ x
  have hE0 : ∀ φ x, E φ x ≠ 0 → φ x ≠ 0 := fun φ x hx h0 ↦ hx (by rw [hEs, h0, mul_zero])
  have horth : ∀ {φ ψ : ConfigL2 𝔼 κ} {P Q : (𝔼 → κ) → Prop}, (∀ x, φ x ≠ 0 → P x) →
      (∀ x, ψ x ≠ 0 → Q x) → (∀ x, P x → Q x → False) → ⟪φ, ψ⟫_ℂ = 0 := fun hφ hψ hPQ ↦
    inner_eq_zero_of_support fun x hx ↦ by_contra fun h0 ↦ hPQ x (hφ x hx) (hψ x h0)
  have o₁₂ : ⟪k₁, k₂⟫_ℂ = 0 := horth s₁ s₂ fun x h1 h2 ↦ h2.2 h1.1
  -- the energy with one coupling
  have key₁ := (hsub i hi).expectation_eq h𝒞 hJ hh (fun k hk ↦ by
      rw [Finset.mem_singleton.1 hk]; exact ht i hi) (u := d • k₁) (v := d • r₁)
    (by rw [Finset.sum_singleton])
    (by
      rw [Finset.sum_singleton, Finset.sum_singleton, map_smul, hr₁, smul_sub, smul_smul]
      congr 2
      rw [hd]; push_cast; ring)
    (by rw [Finset.sum_singleton, Finset.sum_singleton]; exact hnorm i hi)
  have key₂ := (hsub j hj).expectation_eq h𝒞 hJ hh (fun k hk ↦ by
      rw [Finset.mem_singleton.1 hk]; exact ht j hj) (u := d • k₂) (v := d • r₂)
    (by rw [Finset.sum_singleton])
    (by
      rw [Finset.sum_singleton, Finset.sum_singleton, map_smul, hr₂, smul_sub, smul_smul]
      congr 2
      rw [hd]; push_cast; ring)
    (by rw [Finset.sum_singleton, Finset.sum_singleton]; exact hnorm j hj)
  have key := hS.expectation_eq h𝒞 hJ hh ht (u := d • (k₁ + k₂)) (v := d • (r₁ + r₂ + c))
    (by rw [Finset.sum_pair hij])
    (by
      rw [Finset.sum_pair hij, Finset.sum_pair hij, map_smul, _root_.add_apply, map_add, map_add,
        hr₁, hr₂, hc]
      have h1 : ((((q i + q j) / D : ℝ)) : ℂ) = d * q i + d * q j := by
        rw [hd]; push_cast; ring
      rw [h1]
      module)
    (by
      rw [Finset.sum_pair hij, Finset.sum_pair hij, @norm_add_sq ℂ, hnorm i hi, hnorm j hj, o₁₂]
      simp)
  rw [Finset.sum_singleton, ← hE] at key₁ key₂
  rw [Finset.sum_pair hij, ← hE] at key
  have hdd : ∀ φ ψ : ConfigL2 𝔼 κ, ⟪d • φ, d • ψ⟫_ℂ = ((D⁻¹ ^ 2 : ℝ) : ℂ) * ⟪φ, ψ⟫_ℂ :=
    fun φ ψ ↦ by
      rw [inner_smul_left, inner_smul_right, hd, Complex.conj_ofReal, ← mul_assoc]
      push_cast; ring
  have hcc : (⟪E c, c⟫_ℂ).re = ‖c‖ ^ 2 / Z := by
    have h1 : E c = ((Z⁻¹ : ℝ) : ℂ) • c := by
      refine lp.ext (funext fun x ↦ ?_)
      rw [hEs, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hx : c x = 0
      · rw [hx, mul_zero, mul_zero]
      · rw [hZ x hx]
    rw [h1, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
      ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    ring
  rw [key, key₁, key₂, map_smul, map_smul, map_smul]
  simp only [hdd, map_add, inner_add_left, inner_add_right]
  have e₁ : ⟪k₁, r₂⟫_ℂ = 0 := horth s₁ s₄ fun x h1 h2 ↦ h2.2 h1.1
  have e₂ : ⟪k₂, r₁⟫_ℂ = 0 := horth s₂ s₃ fun x h1 h2 ↦ h2.2 h1.1
  have e₃ : ⟪k₁, c⟫_ℂ = 0 := horth s₁ s₅ fun x h1 h2 ↦ h1.2 h2.2
  have e₄ : ⟪k₂, c⟫_ℂ = 0 := horth s₂ s₅ fun x h1 h2 ↦ h1.2 h2.1
  have e₅ : ⟪E r₁, r₂⟫_ℂ = 0 := horth (fun x hx ↦ s₃ x (hE0 _ x hx)) s₄ fun x h1 h2 ↦ h2.2 h1.1
  have e₆ : ⟪E r₂, r₁⟫_ℂ = 0 := horth (fun x hx ↦ s₄ x (hE0 _ x hx)) s₃ fun x h1 h2 ↦ h2.2 h1.1
  have e₇ : ⟪E r₁, c⟫_ℂ = 0 := horth (fun x hx ↦ s₃ x (hE0 _ x hx)) s₅ fun x h1 h2 ↦ h1.2 h2.2
  have e₈ : ⟪E r₂, c⟫_ℂ = 0 := horth (fun x hx ↦ s₄ x (hE0 _ x hx)) s₅ fun x h1 h2 ↦ h1.2 h2.1
  have e₉ : ⟪E c, r₁⟫_ℂ = 0 := horth (fun x hx ↦ s₅ x (hE0 _ x hx)) s₃ fun x h1 h2 ↦ h2.2 h1.2
  have e₁₀ : ⟪E c, r₂⟫_ℂ = 0 := horth (fun x hx ↦ s₅ x (hE0 _ x hx)) s₄ fun x h1 h2 ↦ h2.2 h1.1
  rw [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀]
  simp only [add_zero, zero_add, mul_add, Complex.add_re, Complex.re_ofReal_mul, hcc]
  field_simp
  ring

end PatternGap

end LGT

end
