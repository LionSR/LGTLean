/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.AdjointSeries
import LGTLean.Reduction.LocalTruncation

/-!
# The exponential of a bounded operator and an unbounded energy

Let `d` be a real function of the configurations, as an unbounded diagonal operator, and let `S` be
a bounded operator whose commutator with `d` is the bounded operator `G`: if `d ψ` is square
summable, then `d (S ψ) = S (d ψ) - G ψ` (`LGT.HasEnergyCommutator`). Then `e^S` preserves the
domain of `d`, and

`e^S d e^{-S} = d + ∑_{n ≥ 1} ad_S^{n-1}(G) / n!`

(`LGT.HasEnergyCommutator.exp_apply`). The proof exponentiates the bounded operator
`(ψ, φ) ↦ (S ψ, S φ - G ψ)`, which preserves the closed graph of `d`.

The file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology NormedSpace ManyBody
open scoped lp

noncomputable section

namespace LGT

/-! ### An unbounded energy -/

section Energy

variable {X : Type*} {d : X → ℝ} {S G F : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- `[S, d] = G` on the domain of `d`, which `S` preserves. -/
def HasEnergyCommutator (d : X → ℝ) (S G : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : Prop :=
  ∀ ψ φ : ℓ²(X, ℂ), (∀ x, φ x = d x * ψ x) → ∀ x, (S φ - G ψ) x = d x * S ψ x

theorem HasEnergyCommutator.add {S' G' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (h : HasEnergyCommutator d S G)
    (h' : HasEnergyCommutator d S' G') : HasEnergyCommutator d (S + S') (G + G') :=
  fun ψ φ hφ x ↦ by
  have h1 := h ψ φ hφ x
  have h2 := h' ψ φ hφ x
  change S φ x - G ψ x = _ at h1
  change S' φ x - G' ψ x = _ at h2
  change S φ x + S' φ x - (G ψ x + G' ψ x) = d x * (S ψ x + S' ψ x)
  linear_combination h1 + h2

/-- **The conjugation of the energy.** `F` is the sum of `ad_S^{n-1}(G) / n!`. -/
theorem HasEnergyCommutator.exp_apply (h : HasEnergyCommutator d S G)
    (hF : HasSum (fun n : ℕ ↦ ((n + 1).factorial : ℂ)⁻¹ • ((adMap S) ^ n) G) F)
    {ψ φ : ℓ²(X, ℂ)} (hφ : ∀ x, φ x = d x * ψ x) (x : X) :
    (exp S φ) x = d x * (exp S ψ) x + (F (exp S ψ)) x := by
  let H := ℓ²(X, ℂ)
  -- block operators
  let blk : (H →L[ℂ] H) → (H × H →L[ℂ] H × H) := fun A ↦
    (ContinuousLinearMap.inr ℂ H H).comp (A.comp (ContinuousLinearMap.fst ℂ H H))
  let T : H × H →L[ℂ] H × H := S.prodMap S - blk G
  let D : H × H →L[ℂ] H × H :=
    (ContinuousLinearMap.inl ℂ H H).comp (ContinuousLinearMap.fst ℂ H H)
  have hTa : ∀ p, T p = (S p.1, S p.2 - G p.1) := fun p ↦ by
    refine Prod.ext ?_ ?_
    · change S p.1 - 0 = _; rw [sub_zero]
    · rfl
  -- the graph is preserved
  let Γ : Set (H × H) := {p | ∀ x, p.2 x = d x * p.1 x}
  have hΓc : IsClosed Γ := by
    have h1 : Γ = ⋂ x, {p : H × H | p.2 x = d x * p.1 x} := by ext p; simp [Γ]
    rw [h1]
    refine isClosed_iInter fun x ↦ isClosed_eq ?_ ?_
    · exact (lp.evalCLM ℂ (fun _ : X ↦ ℂ) 2 x).continuous.comp continuous_snd
    · exact continuous_const.mul
        ((lp.evalCLM ℂ (fun _ : X ↦ ℂ) 2 x).continuous.comp continuous_fst)
  have hTΓ : ∀ p ∈ Γ, T p ∈ Γ := fun p hp x ↦ by rw [hTa]; exact h p.1 p.2 hp x
  have hpow : ∀ (n : ℕ) p, p ∈ Γ → (T ^ n) p ∈ Γ := fun n ↦ by
    induction n with
    | zero => exact fun p hp ↦ hp
    | succ n ih =>
      intro p hp
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      exact hTΓ _ (ih p hp)
  have hadd : ∀ (s : Finset ℕ) (f : ℕ → H × H), (∀ n ∈ s, f n ∈ Γ) → ∑ n ∈ s, f n ∈ Γ := by
    intro s f hf x
    rw [Prod.snd_sum, Prod.fst_sum, lp.coeFn_sum, lp.coeFn_sum, Finset.sum_apply, Finset.sum_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun n hn ↦ hf n hn x
  have hexp : ∀ p ∈ Γ, exp T p ∈ Γ := fun p hp ↦ by
    have h1 := (exp_series_hasSum_exp' (𝕂 := ℂ) T).mapL (ContinuousLinearMap.apply ℂ (H × H) p)
    refine hΓc.mem_of_tendsto h1 (Eventually.of_forall fun s ↦ hadd s _ fun n _ x ↦ ?_)
    have h2 := hpow n p hp x
    change (n.factorial : ℂ)⁻¹ * ((T ^ n) p).2 x = d x * ((n.factorial : ℂ)⁻¹ * ((T ^ n) p).1 x)
    rw [h2]; ring
  -- the first component of the exponential
  have hfst : ∀ p, (exp T p).1 = exp S p.1 := fun p ↦ by
    have h1 := ((exp_series_hasSum_exp' (𝕂 := ℂ) T).mapL
      (ContinuousLinearMap.apply ℂ (H × H) p)).mapL (ContinuousLinearMap.fst ℂ H H)
    have h2 := (exp_series_hasSum_exp' (𝕂 := ℂ) S).mapL (ContinuousLinearMap.apply ℂ H p.1)
    refine h1.unique (h2.congr_fun fun n ↦ ?_)
    have h3 : ∀ n : ℕ, ((T ^ n) p).1 = (S ^ n) p.1 := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', ContinuousLinearMap.mul_apply, hTa, pow_succ', ContinuousLinearMap.mul_apply]
        exact congrArg S ih
    change (n.factorial : ℂ)⁻¹ • ((T ^ n) p).1 = (n.factorial : ℂ)⁻¹ • (S ^ n) p.1
    rw [h3]
  -- a vector in the second component
  have hinr : ∀ φ, exp T (0, φ) = (0, exp S φ) := fun φ ↦ by
    have h1 := (exp_series_hasSum_exp' (𝕂 := ℂ) T).mapL
      (ContinuousLinearMap.apply ℂ (H × H) ((0 : H), φ))
    have h2 := ((exp_series_hasSum_exp' (𝕂 := ℂ) S).mapL (ContinuousLinearMap.apply ℂ H φ)).mapL
      (ContinuousLinearMap.inr ℂ H H)
    refine h1.unique (h2.congr_fun fun n ↦ ?_)
    have h3 : ∀ n : ℕ, (T ^ n) ((0 : H), φ) = (0, (S ^ n) φ) := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', ContinuousLinearMap.mul_apply, ih, hTa, pow_succ',
          ContinuousLinearMap.mul_apply]
        simp
    change (n.factorial : ℂ)⁻¹ • (T ^ n) ((0 : H), φ) = ((0 : H), (n.factorial : ℂ)⁻¹ • (S ^ n) φ)
    rw [h3]
    exact Prod.ext (smul_zero _) rfl
  -- the conjugation of `D`
  have hadD : ∀ n : ℕ, ((adMap T) ^ (n + 1)) D = -blk (((adMap S) ^ n) G) := fun n ↦ by
    induction n with
    | zero =>
      rw [zero_add, pow_one, pow_zero, adMap_apply]
      refine ContinuousLinearMap.ext fun p ↦ ?_
      change T (D p) - D (T p) = -blk G p
      rw [hTa, hTa]
      refine Prod.ext ?_ ?_
      · change S p.1 - S p.1 = -0; simp
      · change S 0 - G p.1 - 0 = -(G p.1); simp
    | succ n ih =>
      rw [pow_succ', ContinuousLinearMap.mul_apply, ih, pow_succ', ContinuousLinearMap.mul_apply,
        adMap_apply, adMap_apply]
      refine ContinuousLinearMap.ext fun p ↦ ?_
      set A := ((adMap S) ^ n) G
      change T (-blk A p) - -blk A (T p) = -blk (S * A - A * S) p
      rw [hTa, hTa]
      refine Prod.ext ?_ ?_
      · change S (-0) - -0 = -0; simp
      · change S (-(A p.1)) - G (-0) - -(A (S p.1)) = -(S (A p.1) - A (S p.1))
        simp only [map_neg, map_zero, neg_zero, sub_zero]
        abel
  have hblk : exp T * D * exp (-T) = D - blk F := by
    rw [← exp_adMap_apply]
    have h1 := (exp_series_hasSum_exp' (𝕂 := ℂ) (adMap T)).mapL
      (ContinuousLinearMap.apply ℂ (H × H →L[ℂ] H × H) D)
    have h2 : HasSum (fun n : ℕ ↦ ((n + 1).factorial : ℂ)⁻¹ • ((adMap T) ^ (n + 1)) D)
        (-blk F) := by
      let Bk : (H →L[ℂ] H) →L[ℂ] (H × H →L[ℂ] H × H) :=
        (ContinuousLinearMap.compL ℂ (H × H) H (H × H) (ContinuousLinearMap.inr ℂ H H)).comp
          ((ContinuousLinearMap.compL ℂ (H × H) H H).flip (ContinuousLinearMap.fst ℂ H H))
      refine (hF.mapL (-Bk)).congr_fun fun n ↦ ?_
      rw [hadD, map_smul]
      rfl
    have h3 := (hasSum_nat_add_iff (f := fun n : ℕ ↦ ((n).factorial : ℂ)⁻¹ • ((adMap T) ^ n) D)
      1).1 h2
    refine h1.unique ?_
    convert h3 using 1
    · rfl
    have h4 : (((0 : ℕ).factorial : ℂ))⁻¹ • ((adMap T) ^ 0) D = D := by
      rw [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero]; rfl
    rw [Finset.sum_range_one, h4, sub_eq_neg_add]
  -- the conclusion
  have hee : exp (-T) * exp T = 1 := by
    let _ : NormedAlgebra ℚ (H × H →L[ℂ] H × H) := .restrictScalars ℚ ℂ _
    rw [← exp_add_of_commute (Commute.neg_left (Commute.refl T)), neg_add_cancel, exp_zero]
  have h5 : exp T (ψ, (0 : H)) = (exp S ψ, -(F (exp S ψ))) := by
    have h6 : exp T * D = (D - blk F) * exp T := by
      rw [← hblk, mul_assoc, hee, mul_one]
    have h7 := DFunLike.congr_fun h6 (ψ, (0 : H))
    change exp T (ψ, (0 : H)) = (D - blk F) (exp T (ψ, (0 : H))) at h7
    rw [h7]
    refine Prod.ext ?_ ?_
    · change (exp T (ψ, (0 : H))).1 - 0 = _
      rw [sub_zero, hfst]
    · change (0 : H) - F (exp T (ψ, (0 : H))).1 = _
      rw [hfst, zero_sub]
  have h8 : exp T (ψ, φ) = (exp S ψ, exp S φ - F (exp S ψ)) := by
    have h9 : (ψ, φ) = (ψ, (0 : H)) + ((0 : H), φ) := by simp
    rw [h9, map_add, h5, hinr]
    refine Prod.ext (by simp) ?_
    change -(F (exp S ψ)) + exp S φ = _
    abel
  have h10 := hexp (ψ, φ) hφ x
  rw [h8] at h10
  change exp S φ x - F (exp S ψ) x = d x * exp S ψ x at h10
  linear_combination h10

end Energy

end LGT

end
