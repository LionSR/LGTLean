/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.PlaneMomentum
import LGTLean.Net.Winding.Counting

/-!
# Counting with transverse translations

Use one twisted orbit for each value of a transverse label. Apply the
product test to the full family of translates. In the other branch we
take even powers of a single two-dimensional Fourier coefficient. Its
energy is controlled by the average variation across both directions.
-/

open Finset AddChar
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section

namespace LGT.Winding.TwistedOrbit

variable {N K L M : ℕ} [NeZero N] [NeZero K] {Ω ι J : Type*}
  [Fintype Ω] [Fintype ι] [Fintype J] {ψ : EuclideanSpace ℂ Ω} {U : Ω → Ω}
  {B : ZMod N → ZMod K → Ω → ℂ} {τ : ι → Ω → Ω} {T S : Equiv.Perm Ω}
  {v : J → EuclideanSpace ℂ Ω} {r b e e₁ e₂ s d q R u : ℝ}

variable (P : ∀ k, TwistedOrbit ψ T U (fun j ↦ B j k) τ L r e e₁ s d)
  (hvar : ∀ x, ∑ a, (𝔼 j, 𝔼 k, ‖B j k (τ a x) - B j k x‖) ^ 2 ≤ e₂)

include P hvar in
theorem transverse_orbit (t : ZMod K) :
    TwistedOrbit ψ T U (fun j ↦ mode (B j) t) τ L r
      (Fintype.card ι * 2 ^ 2) e₂ 2 0 := by
  have hb (j x) : ‖mode (B j) t x‖ ≤ 1 := by
    unfold mode
    refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty fun k _ ↦ ?_)
    rw [norm_mul, AddChar.norm_apply, one_mul]
    exact (P k).bounded _ _
  have hd (j x y) : ‖mode (B j) t x - mode (B j) t y‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (hb _ _) (hb _ _)).trans_eq (by norm_num))
  refine ⟨(P 0).unit, (P 0).invariant, (P 0).twist,
    transverse_translate (fun j k ↦ (P k).translate j) t,
    fun j ↦ mode_odd (fun k ↦ (P k).odd j) t, hb, sq_nonneg _, ?_,
    (P 0).flips, (P 0).ratio, ?_, ?_⟩
  · intro j x
    exact (norm_sub_le _ _).trans ((add_le_add (hb _ _) (hb _ _)).trans_eq (by norm_num))
  · intro j x
    exact (sum_le_sum (s := univ) (fun a _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (hd j (τ a x) x) 2)).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])
  intro x
  exact (sum_le_sum (s := univ) (fun a _ ↦ pow_le_pow_left₀
    (expect_nonneg fun _ _ ↦ norm_nonneg _)
    (expect_le_expect (s := univ) (fun j _ ↦ norm_mode_sub_le (B := B j) t (τ a x) x)) 2)).trans
      (hvar x)

include P hvar in
/-- The counting inequality with an additional translation. The first
difference is taken along the twisted direction alone. -/
theorem count_plane (W : WindowTest ψ U τ b u v)
    (hS : ∀ x, ψ (S x) = ψ x) (h₂ : ∀ j k x, B j k (S x) = B j (k + 1) x)
    (hd : 0 ≤ d) (hu : 0 < u) (hb : 0 ≤ b) (hr : 0 ≤ r) (he : 0 ≤ e₂)
    (hq : 0 ≤ q) (hL : 0 < L) (hR : 0 ≤ R) (hs : (R * s) ^ 2 ≤ d ^ 2 / 4)
    (hsep : ∀ k : ℕ, k ∣ L → Odd (L / k) → 2 * R < k → M ≤ k)
    (hprod : b * (r * (4 * e)) ≤ u * d ^ 2 / 2)
    (hpow : b * (2 * r * e₂ * (2 * (M : ℝ)) ^ 2) ≤ u * q / 2) :
    d ^ 2 ≤ 4 * Fintype.card J * q ∨ (M : ℝ) ≤ 2 * Fintype.card J := by
  by_cases hm : ∀ p t, R * ‖ZMod.stdAddChar p - 1‖ < 1 →
      ‖trial ψ (mode (fun j ↦ mode (B j) t) p)‖ ^ 2 ≤ q
  · have h₁ (j k x) : B j k (T x) = B (j + 1) k x := (P k).translate _ _
    exact Or.inl (product_count_of_inner_bound (B := fun jk : ZMod N × ZMod K ↦ B jk.1 jk.2)
      (step := fun jk ↦ (jk.1 + 1, jk.2)) W (P 0).unit (fun j ↦ (P j.2).ordered_translate j.1)
      (fun j ↦ (P j.2).odd j.1) (fun j ↦ (P j.2).bounded j.1) (fun j ↦ (P j.2).step j.1)
      (P 0).ratio (fun j ↦ (P j.2).variation j.1) hd hu hb hr hq hprod hs
      (plane_inner_sq_le (P 0).invariant hS h₁ h₂ hq hm))
  push Not at hm
  obtain ⟨p, t, hz, hp⟩ := hm
  exact Or.inr ((transverse_orbit P hvar t).power_count W hu hb hr he hq hL hR hsep hpow p hz hp)

end LGT.Winding.TwistedOrbit
