/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.Winding.Sensitive

/-!
# Excited levels from a local function of the dual spins

Consider the `ℤ₂` gauge theory `a Σ_e (1 - X_e) - b Σ_p W_p` on the `L × L` torus in a nontrivial
sector `s ≠ 1` of the two 't Hooft loops. Its dual is an Ising model in a transverse field on the
torus whose couplings have the sign `-1` across a line for every nontrivial component of `s`; let
`ψ` be the ground state of this model and `⟨·⟩` the mean in the probabilities `ψ(x)²`. Let `f` be
a function of the spins with `|f| ≤ 1`, odd under the reversal of all spins, which depends only on
the spins in the square `[0, r)²`, and which changes by at most `c / r²` if one spin is flipped.
Assume:

* the mean number of sites at which a flip changes `f` is at most `η r²`;
* the average `f̄` of the translates of `f` over a square of side `n`, `r + n ≤ L`, satisfies
  `⟨|f̄|²⟩ ≥ d > 0`.

Then the sector has, for `M ≤ R ≤ n` with `R² ≤ d n² / 64`, excited states with momenta
`p, 2p, …, M p`, and the energy of the `k`-th one exceeds the lowest energy of the sector by at
most

`256 b c² η k² / (d R²)`.

If `n ≥ ε L` and `η ≤ C / L`, this is a constant times `k² / L³`, for all `k ≤ M`, where `M` is of
order `L`. The existence of such an `f` with constants that do not depend on `L` is a hypothesis.

*Proof.* Translates of `f` that cross the line of negative couplings are given the corresponding
signs. Their Fourier components, multiplied by `ψ`, are trial states, and
`LGT.Z2.hasSectorProgression_of_sensitive` bounds their energies.

## Main definitions

* `LGT.Z2.testMean`: the average of the translates of `f` over a square.

## Main results

* `LGT.Z2.hasSectorProgression_of_local_test`, `LGT.Z2.hasSectorProgression_inverse_cubic`.
-/

open Matrix Finset
open scoped BigOperators

noncomputable section

namespace LGT.Z2

open GroupElement Ising Winding

local notation "ℤ₂" => Multiplicative (ZMod 2)
variable {L M n R r : ℕ} [NeZero L] {a b d c η : ℝ} {s : ℤˣ × ℤˣ}
local notation "𝕍" => Fin 2 → ZMod L
local notation "𝒮" => (Fin 2 → ZMod L) → ℤ₂
local notation "ℐ" => ZMod (2 * L)

variable (μ : Fin 2) {S : Equiv.Perm ((Fin 2 → ZMod L) → ℤ₂)}
  {f : ((Fin 2 → ZMod L) → ℤ₂) → ℂ}

private def translateTest (μ : Fin 2) (S : Equiv.Perm 𝒮) (f : 𝒮 → ℂ)
    (j k : ℐ) (x : 𝒮) := f ((signedTranslation L μ)^[j.val] (S^[k.val] x))

private theorem translateTest_flip
    (hs : ∀ (x : 𝒮) (p : 𝕍) (k : ℕ),
      S^[k] (flipSpin (p + (Pi.single (μ + 1) (k : ZMod L) : 𝕍)) x) = flipSpin p (S^[k] x))
    (j k : ℐ) (p : 𝕍) (x : 𝒮) :
    translateTest μ S f j k (flipSpin p x) =
      f (flipSpin (p - (Pi.single (μ + 1) (k.val : ZMod L) : 𝕍) -
          (Pi.single μ (j.val : ZMod L) : 𝕍))
        ((signedTranslation L μ)^[j.val] (S^[k.val] x))) := by
  let q := p - (Pi.single (μ + 1) (k.val : ZMod L) : 𝕍)
  have he := hs x q k.val
  rw [show q + (Pi.single (μ + 1) (k.val : ZMod L) : 𝕍) = p from sub_add_cancel _ _] at he
  have ht := signedTranslation_flip μ (S^[k.val] x) (q - (Pi.single μ (j.val : ZMod L) : 𝕍)) j.val
  rw [sub_add_cancel] at ht
  rw [translateTest, he, ht]

private theorem sensitive_site
    (hs : ∀ (x : 𝒮) (p : 𝕍) (k : ℕ),
      S^[k] (flipSpin (p + (Pi.single (μ + 1) (k : ZMod L) : 𝕍)) x) = flipSpin p (S^[k] x))
    (hr : r ≤ L)
    (hloc : ∀ x y, (∀ p : 𝕍, (∀ ν, (p ν).val < r) → x p = y p) → f x = f y)
    (p : 𝕍) (x : 𝒮) :
    (𝔼 j, 𝔼 k, if translateTest μ S f j k (flipSpin p x) = translateTest μ S f j k x then
      (0 : ℝ) else 1) ≤ (r : ℝ) ^ 2 / (L : ℝ) ^ 2 := by
  have he (j k : ℐ) :
      (if translateTest μ S f j k (flipSpin p x) = translateTest μ S f j k x then
        (0 : ℝ) else 1) ≤
      mask r (p (μ + 1) - (k.val : ZMod L)) * mask r (p μ - (j.val : ZMod L)) := by
    split_ifs with h
    · exact mul_nonneg (mask_nonneg _ _) (mask_nonneg _ _)
    let q := p - (Pi.single (μ + 1) (k.val : ZMod L) : 𝕍) - (Pi.single μ (j.val : ZMod L) : 𝕍)
    have hq : ∀ ν, (q ν).val < r := by
      by_contra hn
      apply h
      rw [translateTest_flip μ hs]
      refine hloc _ _ fun t ht ↦ ?_
      have htq : t ≠ q := fun h' ↦ hn (h' ▸ ht)
      rw [flipSpin, Function.update_of_ne htq]
    have hu := hq μ
    have hv := hq (μ + 1)
    simp only [q, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne (transverse_ne μ),
      Pi.single_eq_of_ne (transverse_ne μ).symm, sub_zero] at hu hv
    rw [mask_eq_one hv hr, mask_eq_one hu hr, one_mul]
  refine (expect_le_expect (s := univ) (fun j _ ↦
    expect_le_expect (s := univ) (fun k _ ↦ he j k))).trans_eq ?_
  simp only [← expect_mul, ← mul_expect, expect_mask, sq, div_mul_div_comm]

private theorem sensitive_translate {ψ : EuclideanSpace ℂ 𝒮} {m : ℝ}
    (ht : ∀ x, ψ (signedTranslation L μ x) = ψ x)
    (hS : ∀ x, ψ (S x) = ψ x)
    (hs : ∀ (x : 𝒮) (p : 𝕍) (k : ℕ),
      S^[k] (flipSpin (p + (Pi.single (μ + 1) (k : ZMod L) : 𝕍)) x) = flipSpin p (S^[k] x))
    (hm : ∑ p, ∑ x, ‖ψ x‖ ^ 2 * (if f (flipSpin p x) = f x then (0 : ℝ) else 1) ≤ m)
    (j k : ℐ) :
    ∑ p, ∑ x, ‖ψ x‖ ^ 2 *
      (if translateTest μ S f j k (flipSpin p x) = translateTest μ S f j k x then
        (0 : ℝ) else 1) ≤ m := by
  let T := signedTranslation L μ
  have hi {A : Equiv.Perm 𝒮} (h : ∀ x, ψ (A x) = ψ x) (t : ℕ) (x : 𝒮) :
      ψ (A^[t] x) = ψ x := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Function.iterate_succ_apply', h, ih]
  refine le_trans (le_of_eq ?_) hm
  let d : 𝕍 := (Pi.single (μ + 1) (k.val : ZMod L) : 𝕍) + (Pi.single μ (j.val : ZMod L) : 𝕍)
  refine Fintype.sum_equiv (Equiv.subRight d) _ _ fun p ↦ ?_
  refine Fintype.sum_bijective (T^[j.val] ∘ S^[k.val])
    ((T.bijective.iterate _).comp (S.bijective.iterate _)) _ _ fun x ↦ ?_
  rw [translateTest_flip μ hs, Function.comp_apply, hi ht, hi hS]
  simp only [translateTest, T, Equiv.subRight_apply, d, sub_add_eq_sub_sub]
  apply congrArg (‖ψ x‖ ^ 2 * ·)
  exact if_congr Iff.rfl rfl rfl

/-- The average of the translates of a function `f` of the spins over the displacements in the
square `[0, n)²`. -/
def testMean (n : ℕ) (f : 𝒮 → ℂ) (x : 𝒮) : ℂ :=
  𝔼 i ∈ range n, 𝔼 j ∈ range n, f (fun p ↦ x (Block.shift p i j))

private theorem testMean_eq_window
    (hs : ∀ (z : 𝒮) (p : 𝕍), p (μ + 1) = 0 → ∀ {k : ℕ}, k < L →
      S^[k] z p = z (p + (Pi.single (μ + 1) (k : ZMod L) : 𝕍)))
    (hn : r + n ≤ L)
    (hloc : ∀ x y, (∀ p : 𝕍, (∀ ν, (p ν).val < r) → x p = y p) → f x = f y) :
    spatialWindow n (translateTest μ S f) 0 0 = testMean n f := by
  let shift (p : 𝕍) (i j : ℕ) := p + (Pi.single μ (i : ZMod L) : 𝕍) +
    (Pi.single (μ + 1) (j : ZMod L) : 𝕍)
  ext1 x
  have he (i j : ℕ) (hi : i < n) (hj : j < n) :
      translateTest μ S f (i : ℐ) (j : ℐ) x = f (fun p ↦ x (shift p i j)) := by
    unfold translateTest
    rw [ZMod.val_natCast_of_lt (by omega : i < 2 * L),
      ZMod.val_natCast_of_lt (by omega : j < 2 * L)]
    refine hloc _ _ fun p hp ↦ ?_
    have h₁ : (p μ).val + i < L := by have := hp μ; omega
    rw [signedTranslation_nowrap μ _ _ h₁, nowrap_of_axis (μ + 1) hs]
    simp only [Pi.add_apply, Pi.single_eq_of_ne (transverse_ne μ).symm, add_zero]
    have := hp (μ + 1)
    omega
  rw [spatialWindow, expect_product]
  simp only [zero_add]
  trans 𝔼 i ∈ range n, 𝔼 j ∈ range n, f (fun p ↦ x (shift p i j))
  · exact expect_congr rfl fun i hi ↦ expect_congr rfl fun j hj ↦
      he _ _ (mem_range.mp hi) (mem_range.mp hj)
  unfold testMean
  have h : μ = 0 ∨ μ = 1 := by exact (by decide : ∀ t : Fin 2, t = 0 ∨ t = 1) μ
  rcases h with h | h
  · have h₁ (p i j) : shift p i j = Block.shift p i j := by
      funext t
      fin_cases t <;> simp [shift, h, Block.shift]
    simp only [h₁]
  have h₂ (p i j) : shift p i j = Block.shift p j i := by
    funext t
    fin_cases t <;> simp [shift, h, Block.shift, show (1 : Fin 2) + 1 = 0 by decide]
  simp only [h₂]
  rw [expect_comm]

/-- **Excited levels from a local function.** Let `s ≠ 1`, and let `f`, `|f| ≤ 1`, be an odd
function of the spins in a square of side `r` that changes by at most `c / r²` under the flip of
one spin. Assume that in the ground state of the dual model with the signs `s` the mean number of
sites at which a flip changes `f` is at most `η r²`, and that the average of the translates of `f`
over a square of side `n`, `r + n ≤ L`, has a second moment of at least `d`. If `M ≤ R ≤ n` and
`R² ≤ d n² / 64`, the sector `s` contains excited states with momenta `p, 2p, …, M p`, whose
energies exceed the lowest one by at most `256 b c² η k² / (d R²)` for the `k`-th state. The
function `f` may depend on `L`. -/
theorem hasSectorProgression_of_local_test (hb : 0 < b) (hd : 0 < d) (hs : s ≠ 1)
    {i : 𝒮} (hi : ∀ j, sectorEigenvalue (L := L) a b ![s.2, s.1] j ≤
      sectorEigenvalue a b ![s.2, s.1] i)
    (hn : 0 < n) (hr : 0 < r) (hL : r + n ≤ L) (hR : 0 < R) (hRn : R ≤ n)
    (hsep : (R : ℝ) ^ 2 ≤ d * (n : ℝ) ^ 2 / 64) (hM : M ≤ R)
    (hloc : ∀ x y, (∀ p : 𝕍, (∀ ν, (p ν).val < r) → x p = y p) → f x = f y)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : ∀ x, f (flipAll x) = -f x)
    (hchange : ∀ p x, ‖f (flipSpin p x) - f x‖ ≤ c / (r : ℝ) ^ 2)
    (hη : 0 ≤ η) (hcount : ∑ p, ∑ x, ‖twistedEigenstate (torusSign ![s.2, s.1]) a b i x‖ ^ 2 *
      (if f (flipSpin p x) = f x then (0 : ℝ) else 1) ≤ η * (r : ℝ) ^ 2)
    (ho : d ≤ ‖trial (twistedEigenstate (torusSign ![s.2, s.1]) a b i)
      (testMean n f)‖ ^ 2) :
    HasSectorProgression L a b s M (256 * b * c ^ 2 * η / (d * (R : ℝ) ^ 2)) := by
  obtain ⟨μ, hμ⟩ := (by decide : ∀ s : ℤˣ × ℤˣ, s ≠ 1 →
    ∃ μ : Fin 2, (![s.2, s.1] : Fin 2 → ℤˣ) μ = -1) s hs
  obtain ⟨S, hsp, hS, _, hcomm, hper, hcov, haxis⟩ := exists_transverse_shift μ hb hi
  let T := signedTranslation L μ
  let B := translateTest μ S f
  have h₁ (j k x) : B j k (T x) = B (j + 1) k x := by
    unfold B translateTest
    rw [hcomm.iterate_left k.val x, iterate_periodic_shift (signedTranslation_double_period μ)]
  have h₂ (j k x) : B j k (S x) = B j (k + 1) x := by
    unfold B translateTest
    rw [iterate_periodic_shift hper]
  have h₃ (j k x) : B j k (flipAll x) = -B j k x := by
    unfold B translateTest
    rw [← signedTranslation_period μ, (hcomm.iterate_left k.val).iterate_right L x,
      signedTranslation_period μ, signedTranslation_even, hu]
  have h₄ (j k p x) : ‖B j k (flipSpin p x) - B j k x‖ ≤ c / (r : ℝ) ^ 2 := by
    unfold B
    rw [translateTest_flip μ hcov]
    exact hchange _ _
  have h₅ := sensitive_site μ hcov (show r ≤ L by omega) hloc
  have h₆ := sensitive_translate μ (twistedEigenstate_signedTranslation μ hμ hb hi)
    hS hcov hcount
  rw [← testMean_eq_window μ haxis hL hloc] at ho
  have h := hasSectorProgression_of_sensitive hb hd μ hμ hi hn hR (by omega) hsep hM hsp hS B
    h₁ h₂ h₃ (fun _ _ _ ↦ hf _) h₄ (by positivity) h₅ (by positivity) h₆ ho
  have hL' := NeZero.pos L
  convert h using 1
  push_cast
  field_simp
  ring

/-- **Energies of order `k² / L³` from a local function.** In the situation of
`LGT.Z2.hasSectorProgression_of_local_test` let `n ≥ ε L`, let the mean number of sites at which a
flip changes `f` be at most `(C / L) r²`, and let `0 < M ≤ d ε L / 16`, `d ≤ 1`. Then the sector
`s` contains excited states with momenta `p, 2p, …, M p`, and the energy of the `k`-th one exceeds
the lowest energy of the sector by at most `65536 b C c² k² / (d³ ε² L³)`. -/
theorem hasSectorProgression_inverse_cubic {ε C : ℝ} (hb : 0 < b) (hd : 0 < d)
    (hd' : d ≤ 1) (hs : s ≠ 1) (hε : 0 < ε) (hC : 0 ≤ C)
    {i : 𝒮} (hi : ∀ j, sectorEigenvalue (L := L) a b ![s.2, s.1] j ≤
      sectorEigenvalue a b ![s.2, s.1] i)
    (hn : ε * L ≤ n) (hr : 0 < r) (hL : r + n ≤ L)
    (hM : 0 < M) (hsize : (M : ℝ) ≤ d * ε * L / 16)
    (hloc : ∀ x y, (∀ p : 𝕍, (∀ ν, (p ν).val < r) → x p = y p) → f x = f y)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hu : ∀ x, f (flipAll x) = -f x)
    (hchange : ∀ p x, ‖f (flipSpin p x) - f x‖ ≤ c / (r : ℝ) ^ 2)
    (hcount : ∑ p, ∑ x, ‖twistedEigenstate (torusSign ![s.2, s.1]) a b i x‖ ^ 2 *
      (if f (flipSpin p x) = f x then (0 : ℝ) else 1) ≤ C / L * (r : ℝ) ^ 2)
    (ho : d ≤ ‖trial (twistedEigenstate (torusSign ![s.2, s.1]) a b i)
      (testMean n f)‖ ^ 2) :
    HasSectorProgression L a b s M
      (65536 * b * C * c ^ 2 / (d ^ 3 * ε ^ 2) / (L : ℝ) ^ 3) := by
  let R := ⌊d * ε * L / 8⌋₊
  have hl := NeZero.pos L
  have hm : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hR : d * ε * L / 16 ≤ R := by
    unfold R
    linarith only [Nat.lt_floor_add_one (d * ε * L / 8), hsize, hm]
  have h₁ : (R : ℝ) ≤ d * n / 8 :=
    (Nat.floor_le (by positivity)).trans (by rw [mul_assoc]; gcongr)
  have h₂ : R ≤ n := by
    have := mul_le_of_le_one_left (show 0 ≤ (n : ℝ) by positivity) hd'
    exact_mod_cast (show (R : ℝ) ≤ n by linarith)
  have h₃ : M ≤ R := by exact_mod_cast hsize.trans hR
  have h₄ : (R : ℝ) ^ 2 ≤ d * (n : ℝ) ^ 2 / 64 := by
    calc
      _ ≤ (d * n / 8) ^ 2 := by gcongr
      _ = d ^ 2 * (n : ℝ) ^ 2 / 64 := by ring
      _ ≤ _ := by gcongr; nlinarith
  have h :=
    hasSectorProgression_of_local_test hb hd hs hi (hM.trans_le (h₃.trans h₂)) hr hL
      (hM.trans_le h₃) h₂ h₄ h₃ hloc hf hu hchange (by positivity) hcount ho
  apply h.mono
  calc
    _ ≤ 256 * b * c ^ 2 * (C / L) / (d * (d * ε * L / 16) ^ 2) := by
      gcongr
    _ = _ := by field_simp; ring

end LGT.Z2
