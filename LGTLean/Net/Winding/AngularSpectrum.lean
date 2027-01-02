/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.JointSpectrum
import LGTLean.Net.Winding.ManyPowers

/-!
# Excited states from the angular powers of many Fourier modes

Let `H` be a Hamiltonian on `ℓ²(Ω)` with simple ground state `ψ` and energy `E`
(`LGT.Winding.IsFlipHamiltonian`), which commutes with two translations `T` and `S`, and let `T^L`
be the global spin flip `U`. Let `B_{jk}`, `j, k ∈ ℤ/N`, be functions odd under `U` and permuted
by the translations, `B_{jk} ∘ T = B_{j+1,k}`, `B_{jk} ∘ S = B_{j,k+1}`, with Fourier modes
`f_p = planeMode B p`. Put

`response ψ τ f = ∑_{a,x} |ψ(x)|² |f(τ_a x) - f(x)|²`.

For `p` in a finite set `I` of pairs of momenta let `K_p` be a natural number such that both
components of `p` lie in `shortArc N K_p`, `f_p ψ ≠ 0`, and
`4 b K_p² response ψ τ f_p ≤ u ‖f_p ψ‖²`. Then there are at least `(∑_{p ∈ I} K_p²)^{1/2} / 14`
orthonormal excited eigenstates of `H`, invariant under `U`, with distinct pairs of momenta and
energies in `(E, E + u]`.

The trial states are `|f_p| (f_p/|f_p|)^{2k} ψ`, `1 ≤ k ≤ K_p`, whose pairs of momenta are
multiples of vectors in `ℝ²` and are counted by `LGT.Winding.sqrt_sum_sq_le_rays`. No bound on the
quotients of neighbouring amplitudes of `ψ` is needed.

## Main definitions

* `LGT.Winding.response`: the mean squared change under flips.

## Main results

* `LGT.Winding.IsFlipHamiltonian.exists_angular_spectrum`: the statement above.
-/

open Finset AddChar
open scoped InnerProductSpace

noncomputable section

namespace LGT.Winding

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]
  {ψ : EuclideanSpace ℂ Ω} {U : Ω → Ω} {τ : ι → Ω → Ω}
  {H : Module.End ℂ (EuclideanSpace ℂ Ω)} {T S : Equiv.Perm Ω} {b E u : ℝ}
  {L N : ℕ} [NeZero N]
  {B : ZMod N → ZMod N → Ω → ℂ}

/-- The squared change of `f` under each single flip, averaged with the probability `|ψ(x)|²` and
summed over the flips. -/
def response (ψ : EuclideanSpace ℂ Ω) (τ : ι → Ω → Ω) (f : Ω → ℂ) : ℝ :=
  ∑ a, ∑ x, ‖ψ x‖ ^ 2 * ‖f (τ a x) - f x‖ ^ 2

theorem response_nonneg (ψ : EuclideanSpace ℂ Ω) (τ : ι → Ω → Ω) (f : Ω → ℂ) :
    0 ≤ response ψ τ f := by unfold response; positivity

/-- Let `T^L = U` and let the family `B` be odd under `U` and permuted by `T`. If the mode of
momenta `p` does not vanish on `ψ`, then `exp (2πi p₁ / N)^L = -1`. -/
theorem planeMode_twist (ht : ∀ x, T^[L] x = U x)
    (h₁ : ∀ j k x, B j k (T x) = B (j + 1) k x)
    (ho : ∀ j k x, B j k (U x) = -B j k x)
    (p : ZMod N × ZMod N) (hm : 0 < ‖trial ψ (planeMode B p)‖ ^ 2) :
    ZMod.stdAddChar p.1 ^ L = -1 := by
  obtain ⟨x, hx⟩ : ∃ x, planeMode B p x ≠ 0 := by
    by_contra! h
    rw [norm_trial_sq] at hm
    simp [h] at hm
  have he := perm_iterate (mode_translate (transverse_translate h₁ p.2) p.1) L x
  rw [ht, mode_odd (fun j ↦ mode_odd (ho j) p.2)] at he
  apply mul_right_cancel₀ hx
  rw [neg_one_mul]
  exact he.symm

private theorem nontrivial_power {p : ZMod N × ZMod N} {k R : ℕ}
    (hp : p ∈ shortArc N R ×ˢ shortArc N R) (hk : k ≤ R) (hk' : 0 < k)
    (ht : ZMod.stdAddChar p.1 ^ L = -1) :
    ZMod.stdAddChar p.1 ^ (2 * k) ≠ 1 := by
  intro h
  have ha := congrArg Prod.fst (frequency_smul p hp hk)
  change k • (2 * (ZMod.stdAddChar p.1).arg) = (ZMod.stdAddChar p.1 ^ (2 * k)).arg at ha
  rw [h, Complex.arg_one, nsmul_eq_mul] at ha
  have he := (mul_eq_zero.mp ha).resolve_left (by positivity)
  have he' : (ZMod.stdAddChar p.1).arg = 0 := by linarith
  have hz := Complex.norm_mul_exp_arg_mul_I (ZMod.stdAddChar p.1)
  simp only [norm_apply, he', Complex.ofReal_zero, Complex.ofReal_one, zero_mul,
    Complex.exp_zero, one_mul] at hz
  rw [← hz, one_pow] at ht
  norm_num at ht

/-- Let `I` be a finite set of pairs of momenta and `K_p ∈ ℕ` such that for `p ∈ I` both
components lie in `shortArc N K_p`, the mode `f_p` does not vanish on `ψ`, and
`4 b K_p² response ψ τ f_p ≤ u ‖f_p ψ‖²`. Then `H` has at least `(∑_{p ∈ I} K_p²)^{1/2} / 14`
orthonormal eigenstates, invariant under `U`, with distinct pairs of momenta and energies in
`(E, E + u]`. -/
theorem IsFlipHamiltonian.exists_angular_spectrum
    (A : IsFlipHamiltonian H ψ U τ b E)
    (hT : ∀ x, ψ (T x) = ψ x) (hS : ∀ x, ψ (S x) = ψ x)
    (ht : ∀ x, T^[L] x = U x) (hHT : PreservesMomenta H T) (hHS : PreservesMomenta H S)
    (hτ : ∀ a, Function.Involutive (τ a)) (hb : 0 ≤ b)
    (h₁ : ∀ j k x, B j k (T x) = B (j + 1) k x)
    (h₂ : ∀ j k x, B j k (S x) = B j (k + 1) x)
    (ho : ∀ j k x, B j k (U x) = -B j k x)
    (I : Finset (ZMod N × ZMod N)) (K : ZMod N × ZMod N → ℕ)
    (hs : ∀ p ∈ I, p ∈ shortArc N (K p) ×ˢ shortArc N (K p))
    (hm : ∀ p ∈ I, 0 < ‖trial ψ (planeMode B p)‖ ^ 2)
    (he : ∀ p ∈ I, 4 * b * (K p : ℝ) ^ 2 * response ψ τ (planeMode B p) ≤
      u * ‖trial ψ (planeMode B p)‖ ^ 2) :
    HasMomentumStates H U T S E (Real.sqrt (∑ p ∈ I, (K p : ℝ) ^ 2) / 14) u := by
  have htw (p) (hp : p ∈ I) := planeMode_twist ht h₁ ho p (hm p hp)
  have hne (p) (hp : p ∈ I) := frequency_ne_zero (htw p hp)
  let D := I.biUnion fun i ↦ ray (frequency i) (K i)
  have hc : Real.sqrt (∑ p ∈ I, (K p : ℝ) ^ 2) / 14 ≤ #D :=
    (div_le_iff₀' (by norm_num : (0 : ℝ) < 14)).mpr
      (sqrt_sum_sq_le_rays I K frequency frequency_inj.injOn hne)
  refine hasMomentumStates_of_args D hc fun y hy ↦ ?_
  obtain ⟨p, hp, h⟩ := mem_biUnion.mp hy
  obtain ⟨k, hk, rfl⟩ := mem_image.mp h
  obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
  let f := angularPower (2 * k) ∘ planeMode B p
  let z := ZMod.stdAddChar p.1 ^ (2 * k)
  let w := ZMod.stdAddChar p.2 ^ (2 * k)
  have hz : z ≠ 1 := nontrivial_power (hs p hp) hk₂ hk₁ (htw p hp)
  have hzL : z ^ L = 1 := by
    rw [show z = _ from rfl, ← pow_mul, mul_comm, pow_mul, htw p hp, pow_mul]
    norm_num
  have hf (x) : f (T x) = z * f x := by
    simp only [f, z, Function.comp_apply, planeMode, mode_translate (transverse_translate h₁ p.2),
      angularPower_rotate (norm_apply _ _)]
  have hg (x) : f (S x) = w * f x := by
    simp only [f, w, Function.comp_apply, planeMode, transverse_eigen h₂,
      angularPower_rotate (norm_apply _ _)]
  have hn : ‖trial ψ f‖ ^ 2 = ‖trial ψ (planeMode B p)‖ ^ 2 := norm_trial_angularPower _ _ _
  have hkpos : 0 < 2 * k := by omega
  have hub : b * flipForm ψ τ f ≤ u * ‖trial ψ f‖ ^ 2 := by
    rw [hn]
    have hr := response_nonneg ψ τ (planeMode B p)
    calc
      _ ≤ b * (((2 * k : ℕ) : ℝ) ^ 2 * response ψ τ (planeMode B p)) :=
        mul_le_mul_of_nonneg_left (flipForm_angularPower hτ le_rfl hkpos) hb
      _ = 4 * b * (k : ℝ) ^ 2 * response ψ τ (planeMode B p) := by push_cast; ring
      _ ≤ 4 * b * (K p : ℝ) ^ 2 * response ψ τ (planeMode B p) := by gcongr
      _ ≤ _ := he p hp
  obtain ⟨v, e, hv, hU, hl, hu, heig, hvT, hvS⟩ := A.exists_joint_state hT hS ht hHT hHS hz hzL
    hf hg ((hm p hp).trans_eq hn.symm) hub
  refine ⟨v, e, z, w, frequency_smul p (hs p hp) hk₂, ?_, ?_, hv, hU, hl, hu, heig, hz, hvT, hvS⟩
  · rw [show z = _ from rfl, norm_pow, norm_apply, one_pow]
  rw [show w = _ from rfl, norm_pow, norm_apply, one_pow]

end LGT.Winding
