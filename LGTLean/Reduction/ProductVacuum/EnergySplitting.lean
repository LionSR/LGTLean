/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.RelativeGap

/-!
# Two vacuum energies that agree when some terms are switched off

Let `Σ_e ε_e + Σ_i A_i` and `Σ_e ε_e + Σ_i A'_i` be two perturbations of a product vacuum on the
same sites, for example the Hamiltonian of a model with a broken symmetry in two sectors of the
symmetry. Let `J_1, …, J_n` be disjoint sets of terms, and suppose that the vacuum energies agree
whenever all terms of one of the sets are switched off, for arbitrary couplings of the other terms.
If the terms are small compared with the energy on their support even when they are multiplied by
`1/ρ`, with `0 < ρ < 1`, the energies differ by at most `C ρⁿ`, `C` a multiple of the number of
terms (`LGT.ProductVacuum.IsTwoScale.norm_energy_sub_le`).

*Proof.* The difference of the energies is an analytic function of the couplings
(`LGT.ProductVacuum.IsTwoScale.exists_analytic_energy`) that vanishes when the couplings of one of
the sets vanish. Apply the Schwarz lemma once for each set.

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody Metric
open scoped Matrix

noncomputable section

namespace LGT

namespace ProductVacuum

/-- **The Schwarz lemma for several sets of variables.** Let `F` be a function of the couplings with
`|c_i| < 1`, analytic along analytic curves and bounded by `B`, and let it vanish if all couplings
of one of the disjoint sets `J_κ` vanish. If the couplings of these sets are at most `ρ`, then
`|F(c)| ≤ B ρⁿ`, `n` the number of the sets. -/
theorem norm_le_mul_pow_of_vanishing {ι κ : Type*} [Fintype ι] {F : (ι → ℂ) → ℂ}
    {B ρ : ℝ} (hF : ∀ (U : Set ℂ) (γ : ℂ → ι → ℂ), IsOpen U → DifferentiableOn ℂ γ U →
      (∀ z ∈ U, ‖γ z‖ < 1) → DifferentiableOn ℂ (fun z ↦ F (γ z)) U)
    (hB : ∀ c, ‖c‖ < 1 → ‖F c‖ ≤ B) {J : κ → Finset ι}
    (hJ : ∀ a b, a ≠ b → Disjoint (J a) (J b))
    (h0 : ∀ a c, ‖c‖ < 1 → (∀ i ∈ J a, c i = 0) → F c = 0) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (s : Finset κ) :
    ∀ c : ι → ℂ, ‖c‖ < 1 → (∀ a ∈ s, ∀ i ∈ J a, ‖c i‖ ≤ ρ) → ‖F c‖ ≤ B * ρ ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun c hc _ ↦ by simpa using hB c hc
  | insert a s ha ih =>
    intro c hc hcs
    set γ : ℂ → ι → ℂ := fun z i ↦ if i ∈ J a then z * (c i / ρ) else c i with hγ
    have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ0.ne'
    have hγρ : γ ρ = c := funext fun i ↦ by
      simp only [hγ]
      split_ifs
      · field_simp
      · rfl
    have hle (i : ι) (hi : i ∈ J a) : ‖c i / ρ‖ ≤ 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ0.le, div_le_one hρ0]
      exact hcs a (Finset.mem_insert_self a s) i hi
    have hγ1 (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : ‖γ z‖ < 1 := by
      rw [mem_ball_zero_iff] at hz
      refine (pi_norm_lt_iff one_pos).2 fun i ↦ ?_
      simp only [hγ]
      split_ifs with hi
      · rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg z) (hle i hi)).trans_lt hz
      · exact (norm_le_pi_norm c i).trans_lt hc
    have hγd : DifferentiableOn ℂ γ (ball 0 1) := by
      refine differentiableOn_pi.2 fun i ↦ ?_
      simp only [hγ]
      split_ifs <;> fun_prop
    have hb (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : ‖F (γ z)‖ ≤ B * ρ ^ s.card := by
      refine ih _ (hγ1 z hz) fun b hb i hi ↦ ?_
      have h1 : i ∉ J a := fun h2 ↦ Finset.disjoint_left.1
        (hJ a b fun h3 ↦ ha (h3 ▸ hb)) h2 hi
      simp only [hγ, ite_eq_right h1]
      exact hcs b (Finset.mem_insert_of_mem hb) i hi
    have hz0 : F (γ 0) = 0 := h0 a _ (hγ1 0 (mem_ball_self one_pos)) fun i hi ↦ by
      simp only [hγ, ite_eq_left hi, zero_mul]
    have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₁ := 1) (R₂ := B * ρ ^ s.card)
      (f := fun z ↦ F (γ z)) (c := 0) (z := (ρ : ℂ)) (hF _ _ isOpen_ball hγd hγ1)
      (fun z hz ↦ by
        rw [hz0, mem_closedBall_zero_iff]
        exact hb z hz)
      (by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρ0.le])
    simp only [hz0, hγρ, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
      div_one] at h1
    rwa [Finset.card_insert_of_notMem ha, pow_succ, ← mul_assoc]

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {ι : Type*} [Fintype ι]

/-- The energy of the dressed vacuum is unique, for any two gaps. -/
theorem IsDressedVacuum.energy_eq {H : Matrix (Config X) (Config X) ℂ} {Q Q' : Type*}
    [AddCommGroup Q] [AddCommGroup Q'] {q : Config X → Q} {q' : Config X → Q'} {δ δ' : ℝ}
    {E₀ E₀' : ℂ} {ψ ψ' : Config X → ℂ} (h : IsDressedVacuum o H δ q E₀ ψ)
    (h' : IsDressedVacuum o H δ' q' E₀' ψ') (hδ : 0 < δ) (hδ' : 0 < δ') : E₀ = E₀' := by
  by_contra hne
  have h1 := h.gap E₀' ψ' h'.ne_zero h'.mulVec_eq (Ne.symm hne)
  have h2 := h'.gap E₀ ψ h.ne_zero h.mulVec_eq hne
  linarith

omit [Fintype E] [DecidableEq E] [∀ e, Fintype (X e)] [Fintype ι] in
/-- A central charge for the terms with couplings. -/
theorem IsCentralCharge.smul {σ : ExchangeFactor o} {A : ι → Matrix (Config X) (Config X) ℂ}
    {Q : Type*} [AddCommGroup Q] {q : Config X → Q} (hq : IsCentralCharge σ A q) (c : ι → ℂ) :
    IsCentralCharge σ (fun i ↦ c i • A i) q where
  join_eq := hq.join_eq
  eq_of_ne_zero i x y hxy := hq.eq_of_ne_zero i x y (right_ne_zero_of_mul hxy)
  isCentral := hq.isCentral

/-- **The splitting of two vacuum energies.** Let the terms `A_i / ρ` and `A'_i / ρ`, `0 < ρ < 1`,
satisfy the conditions of `LGT.ProductVacuum.IsTwoScale`, with the same one-site energies. Let
`J_1, …, J_n` be disjoint sets of terms, such that for every `a` there is a function `w` of the
configuration without zeros, with `w(o) = 1` and `A'_i = w A_i w⁻¹` for all terms `i ∉ J_a`. Then
the energies of the two dressed vacua differ by at most `3 e η Δ N ρⁿ`, `N` the number of terms. -/
theorem IsTwoScale.norm_energy_sub_le {σ σ' : ExchangeFactor o} {ε : ∀ e, X e → ℝ}
    {S : ι → Finset E} {A A' : ι → Matrix (Config X) (Config X) ℂ} {heavy : Finset E}
    {Δ Δ' ω η ρ : ℝ} {α β γ : ι → ℝ} {k d : ℕ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (h : IsTwoScale σ ε S (fun i ↦ (ρ : ℂ)⁻¹ • A i) heavy Δ Δ' α β γ ω η k d)
    (h' : IsTwoScale σ' ε S (fun i ↦ (ρ : ℂ)⁻¹ • A' i) heavy Δ Δ' α β γ ω η k d) (hη : 0 ≤ η)
    {Q Q' : Type*} [AddCommGroup Q] [AddCommGroup Q'] {q : Config X → Q} {q' : Config X → Q'}
    (hq : IsCentralCharge σ A q) (hq' : IsCentralCharge σ' A' q')
    {κ : Type*} [Fintype κ] {J : κ → Finset ι} (hJ : ∀ a b, a ≠ b → Disjoint (J a) (J b))
    (hw : ∀ a, ∃ w : Config X → ℂ, (∀ x, w x ≠ 0) ∧ w o = 1 ∧
      ∀ i ∉ J a, ∀ x y, A' i x y = w x * A i x y * (w y)⁻¹)
    {δ : ℝ} (hδ : 0 < δ) {E₀ E₀' : ℂ} {ψ ψ' : Config X → ℂ}
    (hE : IsDressedVacuum o (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A i) δ q E₀ ψ)
    (hE' : IsDressedVacuum o (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + ∑ i, A' i) δ q' E₀' ψ') :
    ‖E₀' - E₀‖ ≤ 3 * Real.exp 1 * η * Δ * Fintype.card ι * ρ ^ Fintype.card κ := by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ0.ne'
  have hloss : 0 < (1 - 4 * Real.exp 1 * η * d) * Δ :=
    mul_pos (sub_pos.2 (h.loss_lt_one hη)) h.gap_pos
  obtain ⟨𝓔, h1, h2, h3⟩ := h.exists_analytic_energy hη (hq.smul fun _ ↦ (ρ : ℂ)⁻¹)
  obtain ⟨𝓔', h1', h2', h3'⟩ := h'.exists_analytic_energy hη (hq'.smul fun _ ↦ (ρ : ℂ)⁻¹)
  have hc : ‖(fun _ ↦ (ρ : ℂ) : ι → ℂ)‖ < 1 := (pi_norm_lt_iff one_pos).2 fun _ ↦ by
    rwa [Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  have key := norm_le_mul_pow_of_vanishing (F := fun c ↦ 𝓔' c - 𝓔 c)
    (B := 3 * Real.exp 1 * η * Δ * Fintype.card ι)
    (fun U γ hU hγ hγ1 ↦ (h3' U γ hU hγ hγ1).sub (h3 U γ hU hγ hγ1))
    (fun c hc ↦ (norm_sub_le _ _).trans ((add_le_add (h2' c hc) (h2 c hc)).trans
      (le_of_eq (by ring)))) hJ (fun a c hc hca ↦ ?_) hρ0 hρ1 Finset.univ _ hc
    fun _ _ _ _ ↦ by rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  · obtain ⟨ψ₁, hψ₁⟩ := h1 _ hc
    obtain ⟨ψ₁', hψ₁'⟩ := h1' _ hc
    simp only [smul_smul, mul_inv_cancel₀ hρ', one_smul] at hψ₁ hψ₁'
    rw [Finset.card_univ] at key
    rwa [hψ₁.toIsDressedVacuum.energy_eq hE hloss hδ,
      hψ₁'.toIsDressedVacuum.energy_eq hE' hloss hδ] at key
  · obtain ⟨w, hw0, hwo, hw⟩ := hw a
    obtain ⟨ψ₁, hψ₁⟩ := h1 c hc
    obtain ⟨ψ₁', hψ₁'⟩ := h1' c hc
    have h4 := hψ₁'.toIsDressedVacuum.of_conj (H := Matrix.diagonal
      (fun x ↦ (energy ε x : ℂ)) + ∑ i, c i • (ρ : ℂ)⁻¹ • A i) hw0 hwo fun x y ↦ ?_
    · rw [hψ₁.toIsDressedVacuum.energy_eq h4 hloss hloss, sub_self]
    · rw [Matrix.add_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply, mul_add, add_mul,
        Finset.mul_sum, Finset.sum_mul]
      congr 1
      · by_cases hxy : x = y
        · subst hxy
          rw [mul_right_comm, mul_inv_cancel₀ (hw0 x), one_mul]
        · rw [Matrix.diagonal_apply_ne _ hxy, mul_zero, zero_mul]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.smul_apply, smul_eq_mul]
        by_cases hi : i ∈ J a
        · rw [hca i hi]; ring
        · rw [hw i hi x y]; ring

end ProductVacuum

end LGT

end
