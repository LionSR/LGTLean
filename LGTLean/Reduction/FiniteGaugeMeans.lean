/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.EntryDominated
import LGTLean.Net.TwistedComparison

/-!
# Means over the gauge transformations of a finite group, and time slices

Let `S(g)`, `g ∈ G^V`, be the gauge transformations of the functions of the configurations `G^E` of
a finite group on the links of a finite graph, as matrices, and let `P_a = |G^V|⁻¹ Σ_g a(g) S(g)`
(`LGT.GroupFold.gaugeMean`).

* The means of the matrix elements of a representation multiply as matrix units
  (`LGT.GroupFold.sum_gaugeMean_mul`).
* They commute with `A = -s Σ_e h_e + v` for an electric energy with a class function and a gauge
  invariant potential `v` (`LGT.GroupFold.commute_gaugeMean_energy`).
* If `e^{β₁ A} P_{ab}` is dominated by `ε e^{β₁ A} P_1` in every entry, then for `(m + 1) β₁ ≤ t`
  `|Σ_a tr (e^{tA} P_{aa})| ≤ (|K| ε)^{m+1} tr (e^{tA} P_1)`
  (`LGT.GroupFold.norm_sum_trace_gaugeMean_le`).

This file mentions no Hamiltonian of a gauge theory; it belongs in QICLean.
-/

open Matrix Finset Function ManyBody
open scoped Topology Matrix.Norms.Operator ComplexOrder

noncomputable section

namespace LGT

theorem EntryDominated.smul {Y : Type*} {A B : Matrix Y Y ℂ} (h : EntryDominated A B) {r : ℝ}
    (hr : 0 ≤ r) : EntryDominated ((r : ℂ) • A) ((r : ℂ) • B) := fun i j ↦ by
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr, Complex.ofReal_mul]
  exact mul_le_mul_of_nonneg_left (h i j) (Complex.zero_le_real.2 hr)

namespace GroupFold

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {V E : Type*} [Fintype V]
  [DecidableEq V] [Fintype E] [DecidableEq E] (src dst : E → V)

omit [Fintype V] [DecidableEq V] in
theorem pull_act_mul (g h : V → G) : pull (act src dst g) * pull (act src dst h) =
    pull (act (E := E) src dst (g * h)) := by
  have h1 : ∀ U : E → G, act src dst h (act src dst g U) = act src dst (g * h) U := fun U ↦ by
    funext e
    simp only [act, Pi.mul_apply]
    group
  ext U W
  rw [Matrix.mul_apply, sum_eq_single (act src dst g U)]
  · simp only [pull, of_apply, ite_true, one_mul, h1]
  · intro X _ hX
    simp [pull, hX.symm]
  · exact fun h ↦ (h (mem_univ _)).elim

/-- **The mean** `|G^V|⁻¹ Σ_g a(g) S(g)`. -/
def gaugeMean (a : (V → G) → ℂ) : Matrix (E → G) (E → G) ℂ :=
  (((Fintype.card (V → G) : ℝ)⁻¹ : ℝ) : ℂ) • ∑ g, a g • pull (act src dst g)

/-- **The means of the matrix elements of a representation multiply as matrix units.** -/
theorem sum_gaugeMean_mul {K : Type*} [Fintype K] {C : K → K → (V → G) → ℂ}
    (hC : ∀ g h a b, ∑ k, C a k g * C k b h = C a b (g * h)) (a b : K) :
    ∑ k, gaugeMean src dst (C a k) * gaugeMean src dst (C k b) =
      gaugeMean (E := E) src dst (C a b) := by
  set q : ℂ := (((Fintype.card (V → G) : ℝ)⁻¹ : ℝ) : ℂ) with hq
  have hq1 : q * (Fintype.card (V → G) : ℂ) = 1 := by
    rw [hq]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  have h1 : ∀ k, gaugeMean (E := E) src dst (C a k) * gaugeMean src dst (C k b) =
      (q * q) • ∑ g : V → G, ∑ h : V → G,
        (C a k g * C k b h) • pull (act src dst (g * h)) := fun k ↦ by
    rw [gaugeMean, gaugeMean, smul_mul_smul_comm, Matrix.sum_mul]
    congr 1
    refine sum_congr rfl fun g _ ↦ ?_
    rw [Matrix.mul_sum]
    exact sum_congr rfl fun h _ ↦ by rw [smul_mul_smul_comm, pull_act_mul]
  simp only [h1]
  rw [← smul_sum, sum_comm]
  have h2 : ∀ g : V → G,
      ∑ k, ∑ h : V → G, (C a k g * C k b h) • pull (act (E := E) src dst (g * h)) =
      ∑ h : V → G, C a b h • pull (act src dst h) := fun g ↦ by
    rw [sum_comm]
    simp only [← sum_smul, hC]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h ↦ rfl
  simp only [h2]
  rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_assoc, hq1, mul_one,
    gaugeMean]

variable {src dst}

omit [Fintype V] [DecidableEq V] in
/-- **The gauge transformations commute with the energy.** -/
theorem commute_pull_act_energy {c : G → ℝ} (hc : ClassHeat.IsReal c) (s : ℝ) {v : (E → G) → ℝ}
    (hv : ∀ (g : V → G) U, v (act src dst g U) = v U) (g : V → G) :
    Commute (pull (act src dst g)) (energy c s v) := by
  ext U W
  have hT : ∀ U W : E → G, act src dst g U = W ↔
      U = fun e ↦ g (src e) * W e * (g (dst e))⁻¹ := fun U W ↦ by
    constructor
    · rintro rfl
      funext e
      simp only [act]
      group
    · rintro rfl
      funext e
      simp only [act]
      group
  set W' : E → G := fun e ↦ g (src e) * W e * (g (dst e))⁻¹ with hW'
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_eq_single (act src dst g U), sum_eq_single W']
  · rw [pull, of_apply, of_apply, ite_eq_left rfl, ite_eq_left ((hT _ _).2 rfl), one_mul, mul_one,
      energy_eq_map, Matrix.map_apply, Matrix.map_apply]
    congr 1
    simp only [realEnergy, of_apply, hv]
    have h1 : ∀ e, act src dst g U e = W e ↔ U e = W' e := fun e ↦ by
      simp only [act, hW']
      constructor
      · intro h
        rw [← h]
        group
      · intro h
        rw [h]
        group
    have h2 : (act src dst g U = W) = (U = W') := propext (hT _ _)
    simp only [h1, h2]
    congr 3
    refine sum_congr rfl fun e _ ↦ ?_
    have h3 : c (act src dst g U e * (W e)⁻¹) = c (U e * (W' e)⁻¹) := by
      rw [← hc.conj (U e * (W' e)⁻¹) (g (src e))⁻¹]
      congr 1
      simp only [act, hW']
      group
    rw [h3]
  · intro X _ hX
    rw [pull, of_apply, ite_eq_right fun h ↦ hX ((hT _ _).1 h), mul_zero]
  · exact fun h ↦ (h (mem_univ _)).elim
  · intro X _ hX
    rw [pull, of_apply, ite_eq_right hX.symm, zero_mul]
  · exact fun h ↦ (h (mem_univ _)).elim

theorem commute_gaugeMean_energy {c : G → ℝ} (hc : ClassHeat.IsReal c) (s : ℝ) {v : (E → G) → ℝ}
    (hv : ∀ (g : V → G) U, v (act src dst g U) = v U) (a : (V → G) → ℂ) :
    Commute (gaugeMean src dst a) (energy c s v) :=
  (Commute.sum_left _ _ _ fun g _ ↦ (commute_pull_act_energy hc s hv g).smul_left _).smul_left _

omit [Fintype G] [Fintype V] [DecidableEq V] in
theorem energy_smul (c : G → ℝ) (s t : ℝ) (v : (E → G) → ℝ) :
    energy c (t * s) (fun U ↦ t * v U) = (t : ℂ) • energy c s v := by
  rw [energy, energy, smul_add, smul_neg, smul_smul, ← diagonal_smul, Complex.ofReal_mul]
  congr 2
  funext U
  simp

/-- **Time slices for the partition functions.** -/
theorem norm_sum_trace_gaugeMean_le {c : G → ℝ} (hc : ClassHeat.IsReal c)
    (h : ∀ g, g ≠ 1 → c g ≤ 0) {s : ℝ} (hs : 0 ≤ s) {v : (E → G) → ℝ}
    (hv : ∀ (g : V → G) U, v (act src dst g U) = v U) {K : Type*} [Fintype K]
    {C : K → K → (V → G) → ℂ} (hC : ∀ g h a b, ∑ k, C a k g * C k b h = C a b (g * h))
    {β₁ t ε : ℝ} (m : ℕ) (hm : (m + 1) * β₁ ≤ t)
    (hd : ∀ a b, EntryDominated
      (NormedSpace.exp (energy c (β₁ * s) fun U ↦ β₁ * v U) * gaugeMean src dst (C a b))
      ((ε : ℂ) • (NormedSpace.exp (energy c (β₁ * s) fun U ↦ β₁ * v U) *
        gaugeMean src dst fun _ ↦ 1))) :
    ‖∑ a, (NormedSpace.exp (energy c (t * s) fun U ↦ t * v U) *
        gaugeMean src dst (C a a)).trace‖ ≤ (Fintype.card K * ε) ^ (m + 1) *
      (NormedSpace.exp (energy c (t * s) fun U ↦ t * v U) *
        gaugeMean src dst fun _ ↦ 1).trace.re := by
  set A := energy c s v with hA
  set S := NormedSpace.exp (energy c (β₁ * s) fun U ↦ β₁ * v U) with hS
  set r : ℝ := t - (m + 1) * β₁ with hr
  have hr0 : 0 ≤ r := sub_nonneg.2 hm
  set R := NormedSpace.exp (energy c (r * s) fun U ↦ r * v U) with hR
  have hexp : NormedSpace.exp (energy c (t * s) fun U ↦ t * v U) = R * S ^ (m + 1) := by
    rw [hR, hS, ← Matrix.exp_nsmul, energy_smul, energy_smul, energy_smul, ← hA,
      ← Matrix.exp_add_of_commute]
    · congr 1
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← add_smul]
      congr 1
      rw [hr]
      push_cast
      ring
    · exact (((Commute.refl A).smul_left _).smul_right _).smul_right _
  have hcom : ∀ a : (V → G) → ℂ, gaugeMean src dst a * S = S * gaugeMean src dst a := fun a ↦ by
    have h1 := commute_gaugeMean_energy hc s hv a
    have h2 : Commute (gaugeMean src dst a) (energy c (β₁ * s) fun U ↦ β₁ * v U) := by
      rw [energy_smul]
      exact h1.smul_right _
    exact h2.exp_right.eq
  have hone : gaugeMean src dst (fun _ : V → G ↦ (1 : ℂ)) * gaugeMean src dst (fun _ ↦ 1) =
      gaugeMean (E := E) src dst fun _ ↦ 1 := by
    have h1 := sum_gaugeMean_mul (G := G) (V := V) (E := E) (K := Unit) src dst
      (C := fun _ _ _ ↦ (1 : ℂ))
      (fun _ _ _ _ ↦ by simp) () ()
    simpa using h1
  have hRd : EntryDominated R R := EntryDominated.of_nonneg fun U W ↦ by
    rw [hR, energy_eq_map, exp_map_ofReal, Matrix.map_apply]
    exact Complex.zero_le_real.2 (ClassHeat.exp_apply_nonneg _
      (fun U W hUW ↦ realEnergy_nonneg h (mul_nonneg hr0 hs) _ U W hUW) U W)
  have hsl : ∀ a b, EntryDominated (S ^ (m + 1) * gaugeMean src dst (C a b))
      ((((Fintype.card K : ℝ) ^ m * ε ^ (m + 1) : ℝ) : ℂ) •
        (S ^ (m + 1) * gaugeMean src dst fun _ ↦ 1)) := fun a b ↦
    EntryDominated.slices (P := fun a b ↦ gaugeMean src dst (C a b))
      (sum_gaugeMean_mul src dst hC) hone (fun a b ↦ hcom (C a b)) (hcom _) hd m a b
  have h1 : ∀ a, ‖(R * S ^ (m + 1) * gaugeMean src dst (C a a)).trace‖ ≤
      (Fintype.card K : ℝ) ^ m * ε ^ (m + 1) *
        (R * S ^ (m + 1) * gaugeMean src dst fun _ ↦ 1).trace.re := fun a ↦ by
    have h2 := (hRd.mul (hsl a a)).norm_trace_le
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc] at h2
    exact h2
  rw [hexp]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ ↦ h1 a).trans (le_of_eq ?_))
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

end GroupFold

end LGT

end
