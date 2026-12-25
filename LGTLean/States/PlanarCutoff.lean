/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LocalHamiltonian
import LGTLean.States.PEPS.LogHeightCutoff

/-!
# A cutoff for planar Hamiltonians that does not know the size of the region

Let `H = Σ_e u_e(k_e) + Σ_p T_p` be a planar Hamiltonian
(`LGT.LocalCutoff.IsPlanarHamiltonian`) with links in a finite region `Λ` of the plane, of any shape
and size, and let `Ω` be a normalized ground state with a gap `Δ` on all states. Cut the height of
the link `e` at

`M_e = ⌈log (n + d(e, c))⌉`,

with `d(e, c)` the distance of the position of `e` from a point `c`
(`LGT.LocalCutoff.posHeight`). **The Hamiltonian that remains has a gap `Δ/2` and a ground state
within `n^{-s}` of `Ω`**, for `n ≥ n₀`, with `n₀` a function of the bounds of the Hamiltonian, of
`Δ` and of `s` only (`LGT.LocalCutoff.exists_isGapped_boxMatrix_posHeight`). The weight of `Ω` on
heights above `M_e + j` at a link is at most `(n + d(e, c))^{-s} e^{-s j}`
(`LGT.LocalCutoff.exists_norm_cut_posHeight_le`).

This is `LGT.PlanarLinks.exists_isGapped_boxMatrix_logHeight` with an arbitrary region in place of
the square lattice. **The gap is a hypothesis.** The statements mention no gauge theory.
-/

open LGT.FluxTail Matrix ManyBody Filter
open scoped lp

noncomputable section

namespace LGT

namespace LocalCutoff

/-! ### The sum over the plane -/

/-- `∑_x (n + |x - c|)^{-(s + 2)} ≤ 4 n^{-s}` over any finite set of integers. -/
theorem sum_inv_pow_abs_sub_int_le (F : Finset ℤ) {n : ℕ} (hn : 1 ≤ n) (c : ℤ) (s : ℕ) :
    ∑ x ∈ F, (((n : ℝ) + |(x : ℝ) - c|) ^ (s + 2))⁻¹ ≤ 4 * ((n : ℝ) ^ s)⁻¹ := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ x ∈ F, x.natAbs ≤ m :=
    ⟨F.sup Int.natAbs, fun x hx ↦ Finset.le_sup (f := Int.natAbs) hx⟩
  refine le_trans ?_ (PlanarLinks.sum_inv_pow_abs_sub_le (L := 2 * m + 1) hn (c + m) s)
  have hx (x : ℤ) (hx : x ∈ F) : (x + m).toNat < 2 * m + 1 := by
    have := hm x hx
    omega
  refine Finset.sum_le_sum_of_injOn
    (fun x ↦ if h : x ∈ F then ⟨(x + m).toNat, hx x h⟩ else ⟨0, by omega⟩)
    (fun x hxF y hyF h ↦ ?_) (fun _ _ ↦ Finset.mem_univ _) (fun x hxF ↦ le_of_eq ?_)
      fun _ _ _ ↦ by positivity
  · simp only [dite_eq_left (Finset.mem_coe.1 hxF), dite_eq_left (Finset.mem_coe.1 hyF),
      Fin.mk.injEq] at h
    have h1 := hm x hxF
    have h2 := hm y hyF
    omega
  · simp only [dite_eq_left hxF]
    have h1 := hm x hxF
    have h2 : (((x + m).toNat : ℕ) : ℝ) = x + m := by
      have h3 : (((x + m).toNat : ℕ) : ℤ) = x + m := Int.toNat_of_nonneg (by omega)
      exact_mod_cast congrArg (fun z : ℤ ↦ (z : ℝ)) h3
    simp only [h2]
    push_cast
    rw [add_sub_add_right_eq_sub]

/-- **A cutoff that grows with the logarithm of the distance** of the position of a link from the
point `c`. -/
def posHeight {𝔼 : Type*} {Λ : Finset (ℤ × ℤ)} (pos : 𝔼 → ↥Λ) (n : ℕ) (c : ℤ × ℤ) (e : 𝔼) : ℕ :=
  ⌈Real.log (n + (supDist (pos e).val c : ℝ))⌉₊

section Heights

variable {𝔼 : Type*} {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ}

theorem log_le_posHeight (n : ℕ) (c : ℤ × ℤ) (e : 𝔼) :
    Real.log (n + (supDist (pos e).val c : ℝ)) ≤ posHeight pos n c e := Nat.le_ceil _

theorem le_posHeight {n M₀ : ℕ} (hn : Real.exp M₀ ≤ n) (c : ℤ × ℤ) (e : 𝔼) :
    M₀ ≤ posHeight pos n c e := by
  have h0 : (0 : ℝ) ≤ supDist (pos e).val c := Nat.cast_nonneg _
  have h1 : (M₀ : ℝ) ≤ Real.log (n + (supDist (pos e).val c : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by linarith [Real.exp_pos (M₀ : ℝ)])]
    linarith
  exact_mod_cast h1.trans (log_le_posHeight n c e)

/-- `e^{-s M_e} ≤ (n + d(e, c))^{-s}`. -/
theorem exp_neg_posHeight_le {n : ℕ} (hn : 1 ≤ n) (c : ℤ × ℤ) (e : 𝔼) (s : ℕ) :
    Real.exp (-((s : ℝ) * posHeight pos n c e)) ≤
      (((n : ℝ) + supDist (pos e).val c) ^ s)⁻¹ := by
  have hm : 0 < (n : ℝ) + supDist (pos e).val c := by positivity
  calc _ ≤ Real.exp (-((s : ℝ) * Real.log (n + (supDist (pos e).val c : ℝ)))) := by
        gcongr
        exact log_le_posHeight n c e
    _ = _ := by rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hm]

/-- **The weights `e^{-2 (s + 2) M_e}` of the links add up to at most `16 b / n^{2 s}`**, for every
finite region and at most `b` links at a position. -/
theorem sum_exp_posHeight_le [Fintype 𝔼] {b : ℕ}
    (hb : ∀ v, (Finset.univ.filter fun e ↦ pos e = v).card ≤ b) {n : ℕ} (hn : 1 ≤ n) (c : ℤ × ℤ)
    (s : ℕ) : ∑ e, Real.exp (-(((2 * (s + 2) : ℕ) : ℝ) * posHeight pos n c e)) ≤
      16 * b * ((n : ℝ) ^ (2 * s))⁻¹ := by
  classical
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let g : ℤ × ℤ → ℝ := fun v ↦ (((n : ℝ) + |(v.1 : ℝ) - c.1|) ^ (s + 2))⁻¹ *
    (((n : ℝ) + |(v.2 : ℝ) - c.2|) ^ (s + 2))⁻¹
  have hg0 (v) : 0 ≤ g v := by positivity
  have h1 (e : 𝔼) : Real.exp (-(((2 * (s + 2) : ℕ) : ℝ) * posHeight pos n c e)) ≤
      g (pos e).val := by
    refine (exp_neg_posHeight_le hn c e _).trans ?_
    rw [cast_supDist]
    simp only [g]
    set a := |((pos e).val.1 : ℝ) - c.1|
    set b := |((pos e).val.2 : ℝ) - c.2|
    have ha : 0 ≤ a := abs_nonneg _
    have hb : 0 ≤ b := abs_nonneg _
    rw [← mul_inv, ← mul_pow, pow_mul]
    have h3 : (n + a) * (n + b) ≤ ((n : ℝ) + max a b) ^ 2 := by
      rw [sq]
      gcongr
      exacts [le_max_left a b, le_max_right a b]
    gcongr
  have h2 : ∑ e, g (pos e).val ≤ ∑ v : ↥Λ, (b : ℝ) * g v.val := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := pos) (t := Finset.univ)
      fun _ _ ↦ Finset.mem_univ _]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.1 he).2], Finset.sum_const,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb v) (hg0 _)
  have h3 : ∑ v : ↥Λ, g v.val ≤ 4 * ((n : ℝ) ^ s)⁻¹ * (4 * ((n : ℝ) ^ s)⁻¹) := by
    rw [Finset.sum_coe_sort Λ g]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Λ.image Prod.fst ×ˢ Λ.image Prod.snd)
      (fun v hv ↦ Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hv, Finset.mem_image_of_mem _ hv⟩)
        fun v _ _ ↦ hg0 v).trans ?_
    rw [Finset.sum_product]
    simp only [g, ← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_le_mul (sum_inv_pow_abs_sub_int_le _ hn c.1 s) (sum_inv_pow_abs_sub_int_le _ hn c.2 s)
      (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  refine (Finset.sum_le_sum fun e _ ↦ h1 e).trans (h2.trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg b)).trans (le_of_eq ?_)
  rw [two_mul s, pow_add, mul_inv]
  ring

end Heights

/-! ### The tails and the cutoff -/

/-- **The weight above the cutoff at a link.** For every power `s` there is `n₀`, which depends on
the bounds of the Hamiltonian and on `s` only, such that for `n ≥ n₀` the part of the ground state
on heights above `M_e + j` at the link `e` has norm at most `e^{-s (M_e + j)}`. -/
theorem exists_norm_cut_posHeight_le (D : PlanarBounds) (s : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype P]
      {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ} {Ω : ConfigL2 𝔼 κ} {E₀ Δ : ℝ},
      IsPlanarHamiltonian D pos T S f u o → 0 ≤ Δ →
      FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ →
      ∀ (c : ℤ × ℤ) (e : 𝔼) (j : ℕ),
        ‖cut {k : 𝔼 → κ | posHeight pos n c e + j < f (k e)} Ω‖ ≤
          Real.exp (-((s : ℝ) * ((posHeight pos n c e + j : ℕ) : ℝ))) := by
  obtain ⟨M₀, hM₀⟩ := exists_norm_cut_height_le_of_gap D.tendsto_growth 0 D.τ_nonneg D.n (s : ℝ)
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (Real.exp M₀)
  refine ⟨n₁, fun n hn 𝔼 κ P _ _ _ Λ pos T S f u o Ω E₀ Δ h hΔ hΩ c e j ↦ ?_⟩
  exact hM₀ h.toIsLocalInteraction h.growth_le (fun e ↦ (h.energy_vacuum e).le) hΔ hΩ e _
    ((le_posHeight (hn₁.trans (by exact_mod_cast hn)) c e).trans (Nat.le_add_right _ _))

/-- **A cutoff of the order of `log n` near a region of size `n`, without the size of `Λ`.** For all
bounds `D`, every gap `Δ > 0` and every power `s` there is `n₀` with the following property. Let `Ω`
be a normalized ground state with gap `Δ` of a planar Hamiltonian with the bounds `D`, on links in
any finite region `Λ`. Let `n ≥ n₀`, let `c` be a point, and cut the height of every link `e` at
`⌈log (n + d(e, c))⌉`. The Hamiltonian that remains has a unique ground state `Φ`, with a gap of at
least `Δ/2`, and `‖Ω - Φ‖ ≤ n^{-s}`. **The gap `Δ` is a hypothesis.** -/
theorem exists_isGapped_boxMatrix_posHeight (D : PlanarBounds) {Δ : ℝ} (hΔ : 0 < Δ) (s : ℕ) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ]
      [Fintype P] {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
      {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ},
      Nonempty 𝔼 → IsPlanarHamiltonian D pos T S f u o →
      FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ →
      ∀ c : ℤ × ℤ, ∃ (E₁ : ℝ) (Φ : EuclideanSpace ℂ (∀ e, states f (posHeight pos n c e))),
        ‖Φ‖ = 1 ∧
        IsGapped (boxMatrix (boxConfig fun e ↦ states f (posHeight pos n c e))
          (fun k ↦ ∑ e, u e (k e)) (∑ p, T p)) E₁ (Δ / 2) ∧
        groundSpace (boxMatrix (boxConfig fun e ↦ states f (posHeight pos n c e))
          (fun k ↦ ∑ e, u e (k e)) (∑ p, T p)) E₁ = Submodule.span ℂ {Φ} ∧
        ‖Ω - boxIncl (boxConfig fun e ↦ states f (posHeight pos n c e)) Φ‖ ≤ ((n : ℝ) ^ s)⁻¹ := by
  obtain ⟨n₂, htail⟩ := exists_norm_cut_posHeight_le D (2 * (s + 1 + 2))
  set B : ℝ := 2 + 4 * (D.n * D.τ) / Δ with hB
  have hτ := D.τ_nonneg
  have hB0 : 0 < B := by positivity
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (16 * D.b * B)
  refine ⟨max (max n₁ n₂) 1, fun n hn 𝔼 κ P _ _ _ _ Λ pos T S f u o Ω E₀ hne h hΩ c ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hbig : 16 * D.b * B ≤ n :=
    hn₁.trans (by exact_mod_cast (le_max_left n₁ n₂).trans ((le_max_left _ _).trans hn))
  set w : ℝ := 16 * D.b * ((n : ℝ) ^ (2 * (s + 1)))⁻¹ with hw
  have hw0 : 0 ≤ w := by positivity
  have hsum : ∑ e, ‖cut (aboveHeight f (posHeight pos n c) e) Ω‖ ≤ w :=
    (Finset.sum_le_sum fun e _ ↦ by
      simpa [aboveHeight] using htail n
        ((le_max_right n₁ n₂).trans ((le_max_left _ _).trans hn)) h hΔ.le hΩ c e 0).trans
      (sum_exp_posHeight_le h.card_pos_le hn1 c (s + 1))
  have hwB : w * B ≤ ((n : ℝ) ^ s)⁻¹ := by
    calc _ = 16 * D.b * B * ((n : ℝ) ^ (2 * (s + 1)))⁻¹ := by rw [hw]; ring
      _ ≤ n * ((n : ℝ) ^ (2 * (s + 1)))⁻¹ := by gcongr
      _ ≤ _ := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
          le_div_iff₀ (by positivity), ← pow_succ']
        exact pow_le_pow_right₀ hn1' (by omega)
  have hle1 : ((n : ℝ) ^ s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hn1')
  have hsplit : w * B = 2 * w + 4 * (D.n * D.τ * w) / Δ := by rw [hB]; ring
  have hpos : 0 ≤ 4 * (D.n * D.τ * w) / Δ := by positivity
  have hT : IsSelfAdjoint (∑ p, T p) :=
    isSelfAdjoint_sum (R := ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) _ fun p _ ↦ h.isSelfAdjoint p
  obtain ⟨E₁, Φ, -, hΦ, hgap, hspan, hdist⟩ := exists_isGapped_boxMatrix_of_tails (R := 0)
    (f := f) (M := posHeight pos n c)
    (by rw [add_zero]; exact hT) h.mem h.norm_le hτ h.card_le
    (fun ψ ↦ by simp) hΔ (by rw [add_zero]; exact hΩ) hsum (by linarith)
    (by rw [← div_le_one hΔ]; linarith) (boxConfig fun e ↦ states f (posHeight pos n c e))
    (h.range_boxConfig_states _)
  rw [add_zero] at hgap hspan
  exact ⟨E₁, Φ, hΦ, hgap, hspan, hdist.trans (hsplit.symm.le.trans hwB)⟩

end LocalCutoff

end LGT
