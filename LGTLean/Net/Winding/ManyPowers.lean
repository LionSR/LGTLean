/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.Lengths
import LGTLean.Net.Winding.Rays
import LGTLean.Net.Winding.PlaneCount

/-!
# Counting low energy states by the powers of many Fourier modes

The setting is that of `LGT.Winding.TwistedOrbit.count_plane`: `ψ ∈ ℓ²(Ω)` is a unit vector
invariant under two translations `T` and `S`, and `B_{jk}`, `j, k ∈ ℤ/N`, are the translates of an
order parameter, with `‖B_{jk} ψ‖² ≥ d` and differences at most `s` in both directions. By
`LGT.Winding.mass_shortArc` the Fourier modes with small momenta carry at least the total weight
`d/2`, but no single mode needs to be large. From the mode `p` we take the even powers
`2, 4, …, 2K_p`, with `K_p²` proportional to its weight. All these powers have energy less than half
of the width `u`.

For small momenta the pair of arguments of the two translation eigenvalues of the `2k`-th power is
`k · frequency p`, where `frequency p ∈ ℝ²` is twice the pair of arguments for `p`. By
`LGT.Winding.sqrt_sum_sq_le_rays` the number of distinct multiples is at least
`(∑_p K_p²)^{1/2} / 14 ≥ M/14`. Trial vectors with distinct momenta are orthogonal, so a family
`v` of vectors with the estimate `LGT.Winding.WindowTest` at the width `u` has at least `M/28`
members.

## Main definitions

* `LGT.Winding.frequency`: twice the pair of arguments of the characters.

## Main results

* `LGT.Winding.TwistedOrbit.count_many_powers`: the lower bound `M/28`.
-/

open Finset AddChar
open scoped BigOperators InnerProductSpace

noncomputable section

namespace LGT.Winding

variable {N L M R : ℕ} [NeZero N] {Ω ι J : Type*}
  [Fintype Ω] [Fintype ι] [Fintype J] {ψ : EuclideanSpace ℂ Ω} {U : Ω → Ω}
  {B : ZMod N → ZMod N → Ω → ℂ} {τ : ι → Ω → Ω} {T S : Equiv.Perm Ω}
  {v : J → EuclideanSpace ℂ Ω} {r b e e₁ e₂ s d A u : ℝ}

private theorem count_angles (hT : ∀ x, ψ (T x) = ψ x) (hS : ∀ x, ψ (S x) = ψ x)
    (hv : ∀ j, ‖v j‖ = 1) (D : Finset (ℝ × ℝ))
    (h : ∀ y ∈ D, ∃ (f : Ω → ℂ) (z w : ℂ),
      y = (z.arg, w.arg) ∧ ‖z‖ = 1 ∧ ‖w‖ = 1 ∧
        (∀ x, f (T x) = z * f x) ∧ (∀ x, f (S x) = w * f x) ∧
        0 < ‖trial ψ f‖ ^ 2 ∧
        ‖trial ψ f‖ ^ 2 ≤ 2 * ∑ j, ‖⟪v j, trial ψ f⟫_ℂ‖ ^ 2) :
    (#D : ℝ) ≤ 2 * Fintype.card J := by
  let y (i : Fin #D) := D.equivFin.symm i
  choose f z w he hz hw hf hg hn hp using fun i ↦ h (y i) (y i).property
  refine count_orthogonal (w := fun i ↦ trial ψ (f i)) ?_ hn hv hp
  intro i j hij
  by_cases h : z i = z j
  · have h' : w i ≠ w j := by
      intro hw'
      apply hij
      apply D.equivFin.symm.injective
      apply Subtype.ext
      change (y i).val = (y j).val
      rw [he i, he j, h, hw']
    exact inner_trial_eq_zero hS (hg i) (hg j) (hw i) h'
  exact inner_trial_eq_zero hT (hf i) (hf j) (hz i) h

private theorem unit_eq_of_arg {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (h : 2 * z.arg = 2 * w.arg) : z = w := by
  have he (v : ℂ) (hv : ‖v‖ = 1) : Complex.exp (v.arg * Complex.I) = v := by
    simpa [hv] using Complex.norm_mul_exp_arg_mul_I v
  have ha : z.arg = w.arg := by linarith
  calc
    _ = _ := (he z hz).symm
    _ = _ := by rw [ha, he w hw]

/-- Twice the pair of the principal arguments of `exp (2πi p₁ / N)` and `exp (2πi p₂ / N)`. -/
def frequency (p : ZMod N × ZMod N) : ℝ × ℝ :=
  (2 * (ZMod.stdAddChar p.1).arg, 2 * (ZMod.stdAddChar p.2).arg)

/-- Distinct pairs of momenta have distinct values of `frequency`. -/
theorem frequency_inj : Function.Injective (frequency (N := N)) := by
  intro p q hpq
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hpq
  exact Prod.ext (ZMod.injective_stdAddChar (unit_eq_of_arg (norm_apply _ _) (norm_apply _ _) h₁))
    (ZMod.injective_stdAddChar (unit_eq_of_arg (norm_apply _ _) (norm_apply _ _) h₂))

/-- If `exp (2πi p₁ / N)^L = -1`, then `frequency p ≠ 0`. -/
theorem frequency_ne_zero {p : ZMod N × ZMod N} (h : ZMod.stdAddChar p.1 ^ L = -1) :
    frequency p ≠ 0 := by
  intro he
  have h₁ : 2 * (ZMod.stdAddChar p.1).arg = 0 := congrArg Prod.fst he
  have hz : ZMod.stdAddChar p.1 = 1 :=
    unit_eq_of_arg (norm_apply _ _) norm_one (by rw [h₁, Complex.arg_one, mul_zero])
  rw [hz, one_pow] at h
  norm_num at h

/-- For momenta in `shortArc N R` and `k ≤ R`, the vector `k · frequency p` is the pair of
principal arguments of the `2k`-th powers of the two characters. -/
theorem frequency_smul {k : ℕ} (p : ZMod N × ZMod N)
    (hp : p ∈ shortArc N R ×ˢ shortArc N R) (hk : k ≤ R) :
    k • frequency p = ((ZMod.stdAddChar p.1 ^ (2 * k)).arg,
      (ZMod.stdAddChar p.2 ^ (2 * k)).arg) := by
  obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
  have he (j : ZMod N) (hj : j ∈ shortArc N R) :
      (ZMod.stdAddChar j ^ (2 * k)).arg = k • (2 * (ZMod.stdAddChar j).arg) :=
    arg_short_power (norm_apply _ _) ((mem_shortArc j).mp hj) hk
  rw [he p.1 hp₁, he p.2 hp₂]
  rfl

namespace TwistedOrbit

/-- Let every `j ↦ B_{jk}` be a twisted orbit, permuted by `S` in the index `k`, with steps at
most `s` in both directions and with the squared change under flips, averaged over both indices,
at most `e₂`. Let `M ≤ R ≤ N`, `2 (2Rs)² ≤ d/2`, `4 (M² + (4N/R)²) ≤ A d` and
`8 b r e₂ A ≤ u / 2`. Then a family `v` satisfying `WindowTest` at the width `u` has at least
`M/28` members. -/
theorem count_many_powers
    (P : ∀ k, TwistedOrbit ψ T U (fun j ↦ B j k) τ L r e e₁ s d)
    (hvar : ∀ x, ∑ a, (𝔼 j, 𝔼 k, ‖B j k (τ a x) - B j k x‖) ^ 2 ≤ e₂)
    (W : WindowTest ψ U τ b u v)
    (hS : ∀ x, ψ (S x) = ψ x) (h₂ : ∀ j k x, B j k (S x) = B j (k + 1) x)
    (hs : ∀ j k x, ‖B j (k + 1) x - B j k x‖ ≤ s)
    (hu : 0 < u) (hb : 0 ≤ b) (hr : 0 ≤ r) (he : 0 ≤ e₂)
    (hM : M ≤ R) (hR : 0 < R) (hN : R ≤ N)
    (hcut : 2 * (2 * (R : ℝ) * s) ^ 2 ≤ d / 2)
    (hA : 0 ≤ A) (ha : 4 * ((M : ℝ) ^ 2 + (4 * (N : ℝ) / R) ^ 2) ≤ A * d)
    (hpow : b * (2 * r * e₂ * (2 : ℝ) ^ 2) * A ≤ u / 2) :
    (M : ℝ) ≤ 28 * Fintype.card J := by
  let m (p) := ‖trial ψ (planeMode B p)‖ ^ 2
  have hm := mass_shortArc (B := B) (P 0).unit (fun j k ↦ (P k).ordered_translate j)
    (fun j k ↦ (P k).step j) hs hcut
  obtain ⟨I, K, hK, hI⟩ := exists_lengths m hR hN (fun _ ↦ sq_nonneg _) hm hA ha
  have hP := transverse_orbit P hvar
  have hn (p) (hp : p ∈ I) : frequency p ≠ 0 :=
    frequency_ne_zero ((hP p.2).momentum_twisted p.1 (hI p hp).2.1)
  let D := I.biUnion fun i ↦ ray (frequency i) (K i)
  have hc : (M : ℝ) ≤ 14 * #D :=
    (Real.le_sqrt_of_sq_le hK).trans (sqrt_sum_sq_le_rays I K frequency frequency_inj.injOn hn)
  have hd : (#D : ℝ) ≤ 2 * Fintype.card J := by
    refine count_angles (P 0).invariant hS W.orthonormal.1 D fun y hy ↦ ?_
    obtain ⟨p, hp, h⟩ := mem_biUnion.mp hy
    obtain ⟨k, hk, rfl⟩ := mem_image.mp h
    obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
    obtain ⟨hpm, hpos, hk', hpow'⟩ := hI p hp
    have hkR : k ≤ R := hk₂.trans (hk'.trans hM)
    have h₁ (j l x) : B j l (T x) = B (j + 1) l x := (P l).translate j x
    refine ⟨planeMode B p ^ (2 * k), ZMod.stdAddChar p.1 ^ (2 * k),
      ZMod.stdAddChar p.2 ^ (2 * k), ?_, ?_, ?_, ?_, ?_,
      trial_pow_pos (f := planeMode B p) (P 0).unit hpos (2 * k), ?_⟩
    · exact frequency_smul p hpm hkR
    · rw [norm_pow, norm_apply, one_pow]
    · rw [norm_pow, norm_apply, one_pow]
    · intro x
      rw [Pi.pow_apply, Pi.pow_apply, planeMode, mode_translate (transverse_translate h₁ p.2),
        mul_pow]
    · intro x
      rw [Pi.pow_apply, Pi.pow_apply, planeMode, transverse_eigen h₂, mul_pow]
    refine (hP p.2).projected_power W hu hb hr he (q := m p) (M := K p) ?_ p.1 le_rfl hk₁ hk₂
    calc
      _ = b * (2 * r * e₂ * (2 : ℝ) ^ 2) * (K p : ℝ) ^ 2 := by ring
      _ ≤ b * (2 * r * e₂ * (2 : ℝ) ^ 2) * (A * m p) := by gcongr
      _ = b * (2 * r * e₂ * (2 : ℝ) ^ 2) * A * m p := by ring
      _ ≤ u / 2 * m p := mul_le_mul_of_nonneg_right hpow hpos.le
      _ = _ := by ring
  linarith only [hc, hd]

end TwistedOrbit

end LGT.Winding
