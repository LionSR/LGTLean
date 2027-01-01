/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LocalTail
import LGTLean.States.PEPS.GappedPlanarGauge

/-!
# A cutoff on the square lattice that does not know the size of the lattice

On the links of the `L × L` square lattice let `H = Σ_e u_e(k_e) + Σ_p T_p` with a local interaction
(`LGT.LocalCutoff.IsLocalInteraction`): bounded terms `T_p`, arbitrary operators on the links in
`S_p`, that raise the height of a link by at most one. Let the energy `u_e` of a link grow without
bound with the height. Cut the height of the link `e` at

`M_e = ⌈log (n + d(e, c))⌉`,

with `d(e, c)` the distance of the link from a point `c` (`LGT.PlanarLinks.logHeight`).

**The Hamiltonian that remains has a gap `Δ/2` and a ground state within `n^{-s}` of the exact one,
for every `L`** (`LGT.PlanarLinks.exists_isGapped_boxMatrix_logHeight`). The gap `Δ` is a hypothesis
on all states. It may be that of an operator `d + Σ_p T_p + R` with other energies `d` and with an
additional operator `R` that commutes with the cutoff, for example a penalty for the violation of
Gauss' law; the ground state has to be an eigenvector of `H` for a lower bound of `H`.

*Proof.* The weight on heights above `M_e` decays faster than every exponential in `M_e`, uniformly
in the lattice (`LGT.LocalCutoff.exists_norm_cut_height_le`), so faster than every power of
`n + d(e, c)`, and the sum over the links of the plane converges
(`LGT.PlanarLinks.sum_exp_logHeight_le`). The error of the cutoff is bounded by this sum
(`LGT.LocalCutoff.exists_isGapped_boxMatrix_of_tails`).

No gauge group and no abelian structure enters. Compact QED is an instance,
`LGT.CompactQED.exists_abs_regionEntropy_logHeight_sub_le`, with the flux as the height. It is not
an area law, and no gap is proved here.
-/

open LGT.FluxTail LGT.LocalCutoff Matrix ManyBody Filter
open scoped lp

noncomputable section

namespace LGT

namespace PlanarLinks

/-- `∑_i (n + |i - c|)^{-(s + 2)} ≤ 4 n^{-s}` over the points of a line, whatever its length. -/
theorem sum_inv_pow_abs_sub_le {L n : ℕ} (hn : 1 ≤ n) (c : ℤ) (s : ℕ) :
    ∑ i : Fin L, (((n : ℝ) + |((i : ℕ) : ℝ) - c|) ^ (s + 2))⁻¹ ≤ 4 * ((n : ℝ) ^ s)⁻¹ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 (i : Fin L) : (((n : ℝ) + |((i : ℕ) : ℝ) - c|) ^ (s + 2))⁻¹ ≤
      ((n : ℝ) ^ s)⁻¹ * ((1 + |((i : ℕ) : ℝ) - c|) ^ 2)⁻¹ := by
    rw [← mul_inv, pow_add]
    have := abs_nonneg (((i : ℕ) : ℝ) - c)
    gcongr
    linarith
  refine (Finset.sum_le_sum fun i _ ↦ h1 i).trans ?_
  rw [← Finset.mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  -- the two halves of the line
  have hT (N : ℕ) : ∑ j ∈ Finset.range (N + 1), ((1 + (j : ℝ)) ^ 2)⁻¹ ≤ 2 - 1 / ((N : ℝ) + 1) := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have h2 : ((1 + ((N + 1 : ℕ) : ℝ)) ^ 2)⁻¹ ≤
          1 / ((N : ℝ) + 1) - 1 / (((N + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have : (0 : ℝ) ≤ N := N.cast_nonneg
        nlinarith
      linarith
  have hhalf (P : Fin L → Prop) [DecidablePred P] (hP : ∀ i j, P i → P j →
      ((i : ℕ) - c : ℤ).natAbs = ((j : ℕ) - c : ℤ).natAbs → i = j) :
      ∑ i with P i, ((1 + |((i : ℕ) : ℝ) - c|) ^ 2)⁻¹ ≤ 2 := by
    set N := (Finset.univ.filter P).sup (fun i ↦ ((i : ℕ) - c : ℤ).natAbs)
    have h2 : ∀ i : Fin L, |((i : ℕ) : ℝ) - c| = ((((i : ℕ) - c : ℤ).natAbs : ℕ) : ℝ) := fun i ↦ by
      rw [Nat.cast_natAbs]; push_cast; rfl
    simp only [h2]
    rw [← Finset.sum_image (s := Finset.univ.filter P) (g := fun i ↦ ((i : ℕ) - c : ℤ).natAbs)
      (f := fun j : ℕ ↦ ((1 + (j : ℝ)) ^ 2)⁻¹) fun i hi j hj h ↦
        hP i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2 h]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (N + 1)) (fun j hj ↦ ?_)
      fun _ _ _ ↦ by positivity).trans ((hT N).trans (by
        have : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
        linarith))
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    exact Finset.mem_range.2 (Nat.lt_succ_of_le
      (Finset.le_sup (f := fun i : Fin L ↦ ((i : ℕ) - c : ℤ).natAbs) hi))
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun i : Fin L ↦ c ≤ (i : ℕ)]
  have h3 := hhalf (fun i ↦ c ≤ (i : ℕ)) fun i j hi hj h ↦ Fin.ext (by omega)
  have h4 := hhalf (fun i ↦ ¬c ≤ (i : ℕ)) fun i j hi hj h ↦ Fin.ext (by omega)
  linarith

/-- **A cutoff that grows with the logarithm of the distance**: `⌈log (n + d(e, c))⌉`, with
`d(e, c)` the larger of the two coordinate distances of the link `e` from the point `c`. -/
def logHeight {L : ℕ} (n : ℕ) (c : ℤ × ℤ) (e : Link L) : ℕ :=
  ⌈Real.log (n + max |((e.1.1 : ℕ) : ℝ) - c.1| |((e.1.2 : ℕ) : ℝ) - c.2|)⌉₊

/-- The weights `e^{-2 (s + 2) M_e}` of the links add up to at most `32 / n^{2 s}`, for every `L`.
-/
theorem sum_exp_logHeight_le {L n : ℕ} (hn : 1 ≤ n) (c : ℤ × ℤ) (s : ℕ) :
    ∑ e : Link L, Real.exp (-(((2 * (s + 2) : ℕ) : ℝ) * logHeight n c e)) ≤
      32 * ((n : ℝ) ^ (2 * s))⁻¹ := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 (e : Link L) : Real.exp (-(((2 * (s + 2) : ℕ) : ℝ) * logHeight n c e)) ≤
      (((n : ℝ) + |((e.1.1 : ℕ) : ℝ) - c.1|) ^ (s + 2))⁻¹ *
        (((n : ℝ) + |((e.1.2 : ℕ) : ℝ) - c.2|) ^ (s + 2))⁻¹ := by
    set a := |((e.1.1 : ℕ) : ℝ) - c.1|
    set b := |((e.1.2 : ℕ) : ℝ) - c.2|
    have ha : 0 ≤ a := abs_nonneg _
    have hb : 0 ≤ b := abs_nonneg _
    have hm : 0 < (n : ℝ) + max a b := by have := le_max_left a b; linarith
    have h2 : Real.log (n + max a b) ≤ logHeight n c e := Nat.le_ceil _
    calc _ ≤ Real.exp (-(((2 * (s + 2) : ℕ) : ℝ) * Real.log (n + max a b))) := by gcongr
      _ = (((n : ℝ) + max a b) ^ (2 * (s + 2)))⁻¹ := by
        rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hm]
      _ ≤ _ := by
        rw [← mul_inv, ← mul_pow, pow_mul]
        have h3 : (n + a) * (n + b) ≤ ((n : ℝ) + max a b) ^ 2 := by
          rw [sq]
          gcongr
          exacts [le_max_left a b, le_max_right a b]
        gcongr
  refine (Finset.sum_le_sum fun e _ ↦ h1 e).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have h2 := sum_inv_pow_abs_sub_le (L := L) hn c.1 s
  have h3 := sum_inv_pow_abs_sub_le (L := L) hn c.2 s
  have h4 := mul_le_mul h2 h3 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  have h5 : 4 * ((n : ℝ) ^ s)⁻¹ * (4 * ((n : ℝ) ^ s)⁻¹) = 16 * ((n : ℝ) ^ (2 * s))⁻¹ := by
    rw [two_mul, pow_add, mul_inv]; ring
  push_cast
  linarith

/-- **A cutoff of the order of `log n` near a region of size `n`, without the size of the lattice.**
Let `Λ` tend to infinity. For every power `s` there is `n₀`, which depends on `Λ`, `u₀`, `τ`, `m`,
`Δ` and `s` only, with the following property. Let `Σ_p T_p` be a local interaction on the links of
the `L × L` square lattice, for any `L`, with at most `m` terms of norm at most `τ` at a link, and
let `u_e(l) ≥ Λ (f l)`, `u_e(o) ≤ u₀`. Let `Ω` be an eigenvector of `H = Σ_e u_e(k_e) + Σ_p T_p`
for a lower bound `E₀` of `H`, and a normalized ground state with gap `Δ` of `d + Σ_p T_p + R` on
all states, where `R` commutes with the cutoff. Then for `n ≥ n₀` and every point `c` the
Hamiltonian `d + Σ_p T_p + R` on the configurations with heights at most `⌈log (n + d(e, c))⌉` has a
unique ground state `Φ`, with a gap of at least `Δ/2`, and `‖Ω - Φ‖ ≤ n^{-s}` for a suitable phase
of `Φ`. -/
theorem exists_isGapped_boxMatrix_logHeight {Λ : ℕ → ℝ} (hΛ : Tendsto Λ atTop atTop) (u₀ : ℝ)
    {τ : ℝ} (hτ : 0 ≤ τ) (m : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) (s : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ {L : ℕ} {κ P I : Type*} [Fintype P] [Fintype I] [DecidableEq I]
      {T : P → ConfigL2 (Link L) κ →L[ℂ] ConfigL2 (Link L) κ} {S : P → Finset (Link L)}
      {f : κ → ℕ} {u : Link L → κ → ℝ} {o : κ} {d : (Link L → κ) → ℝ}
      {R : ConfigL2 (Link L) κ →L[ℂ] ConfigL2 (Link L) κ} {Ω : ConfigL2 (Link L) κ} {E₀ : ℝ}
      (c : ℤ × ℤ), IsLocalInteraction T S f τ m →
      (∀ e l, Λ (f l) ≤ u e l) → (∀ e, u e o ≤ u₀) →
      (∀ y : ConfigL2 (Link L) κ, (Function.support y).Finite →
        E₀ * ‖y‖ ^ 2 ≤ energyForm (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) y) →
      (∀ k, ((∑ e, u e (k e) : ℝ) : ℂ) * Ω k + (∑ p, T p) Ω k = E₀ * Ω k) →
      IsSelfAdjoint R →
      (∀ ψ, cut (heightBox f (logHeight n c)) (R ψ) = R (cut (heightBox f (logHeight n c)) ψ)) →
      FluxTail.IsGappedGroundState d (∑ p, T p + R) Ω E₀ Δ →
      ∀ e : I ↪ (Link L → κ), Set.range e = heightBox f (logHeight n c) →
        ∃ (E₁ : ℝ) (Φ : EuclideanSpace ℂ I), ‖Φ‖ = 1 ∧
          IsGapped (boxMatrix e d (∑ p, T p + R)) E₁ (Δ / 2) ∧
          groundSpace (boxMatrix e d (∑ p, T p + R)) E₁ = Submodule.span ℂ {Φ} ∧
          ‖Ω - boxIncl e Φ‖ ≤ ((n : ℝ) ^ s)⁻¹ := by
  obtain ⟨M₀, hM₀⟩ := exists_norm_cut_height_le hΛ u₀ hτ m ((2 * (s + 1 + 2) : ℕ) : ℝ)
  set D : ℝ := 2 + 4 * (m * τ) / Δ with hD
  have hD0 : 0 < D := by positivity
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (max (Real.exp M₀) (32 * D))
  refine ⟨max n₁ 1, fun n hn L κ P I _ _ _ T S f u o d R Ω E₀ c hT hu ho hE hact hR hcomm hΩ e he ↦
    ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnn : (n₁ : ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have hexp : Real.exp M₀ ≤ n := (le_max_left _ _).trans (hn₁.trans hnn)
  have hbig : 32 * D ≤ n := (le_max_right _ _).trans (hn₁.trans hnn)
  -- the tails of the links
  have hMge (e : Link L) : M₀ ≤ logHeight n c e := by
    have h1 : (M₀ : ℝ) ≤
        Real.log (n + max |((e.1.1 : ℕ) : ℝ) - c.1| |((e.1.2 : ℕ) : ℝ) - c.2|) := by
      have h2 := (abs_nonneg (((e.1.1 : ℕ) : ℝ) - c.1)).trans (le_max_left _
        |((e.1.2 : ℕ) : ℝ) - c.2|)
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith
    exact (Nat.cast_le (α := ℝ)).1 (h1.trans (Nat.le_ceil _))
  set w : ℝ := 32 * ((n : ℝ) ^ (2 * (s + 1)))⁻¹ with hw
  have hw0 : 0 ≤ w := by positivity
  have hsum : ∑ e, ‖cut (aboveHeight f (logHeight n c) e) Ω‖ ≤ w := by
    refine (Finset.sum_le_sum fun e _ ↦ ?_).trans (sum_exp_logHeight_le (L := L) hn1 c (s + 1))
    have h1 := hM₀ hT hu ho hE hact e _ (hMge e)
    rwa [hΩ.norm_eq_one, mul_one] at h1
  have hwD : w * D ≤ ((n : ℝ) ^ s)⁻¹ := by
    calc _ = 32 * D * ((n : ℝ) ^ (2 * (s + 1)))⁻¹ := by rw [hw]; ring
      _ ≤ n * ((n : ℝ) ^ (2 * (s + 1)))⁻¹ := by gcongr
      _ ≤ _ := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
          le_div_iff₀ (by positivity), ← pow_succ']
        exact pow_le_pow_right₀ hn1' (by omega)
  have hle1 : ((n : ℝ) ^ s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hn1')
  have hsplit : w * D = 2 * w + 4 * (m * τ * w) / Δ := by rw [hD]; ring
  have hpos : 0 ≤ 4 * (m * τ * w) / Δ := by positivity
  obtain ⟨E₁, Φ, -, hΦ, hgap, hspan, hdist⟩ := exists_isGapped_boxMatrix_of_tails
    ((isSelfAdjoint_sum _ fun p _ ↦ hT.isSelfAdjoint p).add hR) hT.mem hT.norm_le hτ hT.card_le
    hcomm hΔ hΩ hsum (by linarith) (by rw [← div_le_one hΔ]; linarith) e he
  exact ⟨E₁, Φ, hΦ, hgap, hspan, hdist.trans (hsplit.symm.le.trans hwD)⟩

/-- **The cutoff of the order of `log n`, from a gap alone.** This is
`LGT.PlanarLinks.exists_isGapped_boxMatrix_logHeight` for a normalized ground state `Ω` of
`H = Σ_e u_e(k_e) + Σ_p T_p` with a gap `Δ` on all states. Penalty terms are among the `T_p`. -/
theorem exists_isGapped_boxMatrix_logHeight_of_gap {Λ : ℕ → ℝ} (hΛ : Tendsto Λ atTop atTop)
    (u₀ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (m : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) (s : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ {L : ℕ} {κ P I : Type*} [Fintype P] [Fintype I] [DecidableEq I]
      {T : P → ConfigL2 (Link L) κ →L[ℂ] ConfigL2 (Link L) κ} {S : P → Finset (Link L)}
      {f : κ → ℕ} {u : Link L → κ → ℝ} {o : κ} {Ω : ConfigL2 (Link L) κ} {E₀ : ℝ} (c : ℤ × ℤ),
      IsLocalInteraction T S f τ m → (∀ e l, Λ (f l) ≤ u e l) → (∀ e, u e o ≤ u₀) →
      FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ →
      ∀ e : I ↪ (Link L → κ), Set.range e = heightBox f (logHeight n c) →
        ∃ (E₁ : ℝ) (Φ : EuclideanSpace ℂ I), ‖Φ‖ = 1 ∧
          IsGapped (boxMatrix e (fun k ↦ ∑ e, u e (k e)) (∑ p, T p)) E₁ (Δ / 2) ∧
          groundSpace (boxMatrix e (fun k ↦ ∑ e, u e (k e)) (∑ p, T p)) E₁ =
            Submodule.span ℂ {Φ} ∧
          ‖Ω - boxIncl e Φ‖ ≤ ((n : ℝ) ^ s)⁻¹ := by
  obtain ⟨n₀, hn₀⟩ := exists_isGapped_boxMatrix_logHeight hΛ u₀ hτ m hΔ s
  refine ⟨n₀, fun n hn L κ P I _ _ _ T S f u o Ω E₀ c hT hu ho hΩ e he ↦ ?_⟩
  have h1 := hn₀ n hn (R := 0) c hT hu ho (fun y hy ↦ hΩ.mul_norm_sq_le_energy
    (isSelfAdjoint_sum _ fun p _ ↦ hT.isSelfAdjoint p) hΔ.le hy) hΩ.eigen (.zero _)
    (fun ψ ↦ by simp) (by rw [add_zero]; exact hΩ) e he
  rw [add_zero] at h1
  exact h1

end PlanarLinks

end LGT

end
