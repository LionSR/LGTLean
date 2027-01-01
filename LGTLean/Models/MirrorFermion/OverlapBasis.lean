/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.MirrorFermion.VectorSpin

/-!
# Mirror fermions coupled to an `SO(6)` vector spin field: the basis of the source

Y. Kikukawa, arXiv:1710.11101v4, `mirrorGWF2-replace3.tex`, gives at zero gauge coupling an explicit
basis of the chiral fermions on the `N × N` lattice: plane waves times the spinors `u(p)` of
`chiral-basis-u-planewave`, the eigenvectors with negative eigenvalue of the free Hermitian
Wilson–Dirac operator of mass `-m₀`, `0 < m₀ < 2`. This file checks for this basis the two
hypotheses of `LGT.MirrorFermion.exists_det_vectorSpin_eq_ofReal`: the
columns are orthonormal, and the
projection `P` on their span has `σ₁ conj P σ₁ = 1 - P`. The conclusion is

  `det (u† i Γ⁶ Γ^a E^a u) ≥ 0`

for every spin field and for the periodic and the antiperiodic boundary condition
(`LGT.MirrorFermion.exists_det_overlapBasis_eq_ofReal`). The source argues for this with an
assumption on the zeros of the determinant.

The charge conjugation changes the sign of the momentum, `p ↦ -p` modulo `2π`.
-/

open Matrix ComplexConjugate
open scoped Kronecker

noncomputable section

namespace LGT

namespace MirrorFermion

/-! ### Plane waves times spinors -/

section Abstract

variable {S K : Type*} [Fintype S] [DecidableEq S] [Fintype K] [DecidableEq K]

/-- The columns `r e_n(x) v_n`. -/
def waveBasis (r : ℝ) (e : K → S → ℂ) (v : K → Fin 2 → ℂ) : Matrix (S × Fin 2) K ℂ :=
  of fun y n ↦ r * e n y.1 * v n y.2

omit [DecidableEq S] [Fintype K] in
theorem waveBasis_orthonormal {r : ℝ} {e : K → S → ℂ} {v : K → Fin 2 → ℂ}
    (he : ∀ n n', (r : ℂ) ^ 2 * ∑ x, conj (e n x) * e n' x = if n = n' then 1 else 0)
    (hv : ∀ n, ∑ a, conj (v n a) * v n a = 1) :
    (waveBasis r e v)ᴴ * waveBasis r e v = 1 := by
  ext n n'
  have h : ((waveBasis r e v)ᴴ * waveBasis r e v) n n' =
      ((r : ℂ) ^ 2 * ∑ x, conj (e n x) * e n' x) * ∑ a, conj (v n a) * v n' a := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [waveBasis, conjTranspose_apply, of_apply, RCLike.star_def, map_mul,
      Complex.conj_ofReal]
    ring
  rw [h, he, Matrix.one_apply]
  by_cases hn : n = n'
  · subst hn
    simp [hv]
  · simp [hn]

omit [Fintype S] [DecidableEq S] [DecidableEq K] in
theorem waveBasis_mul_apply (r : ℝ) (e : K → S → ℂ) (v : K → Fin 2 → ℂ) (y y' : S × Fin 2) :
    (waveBasis r e v * (waveBasis r e v)ᴴ) y y' =
      (r : ℂ) ^ 2 * ∑ n, e n y.1 * conj (e n y'.1) * (v n y.2 * conj (v n y'.2)) := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [waveBasis, conjTranspose_apply, of_apply, RCLike.star_def, map_mul,
    Complex.conj_ofReal]
  ring

theorem spinFlip_mul_apply {k : Type*} (M : Matrix (S × Fin 2) k ℂ) (x : S) (a : Fin 2) (j : k) :
    (spinFlip S * M) (x, a) j = M (x, a + 1) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x (fun z _ hz ↦ by
    simp [spinFlip_apply, hz.symm]) (by simp)]
  fin_cases a <;> simp [spinFlip_apply, SpinCover.pauli_zero]

theorem mul_spinFlip_apply {k : Type*} (M : Matrix k (S × Fin 2) ℂ) (x : S) (a : Fin 2) (j : k) :
    (M * spinFlip S) j (x, a) = M j (x, a + 1) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x (fun z _ hz ↦ by
    simp [spinFlip_apply, hz]) (by simp)]
  fin_cases a <;> simp [spinFlip_apply, SpinCover.pauli_zero]

omit [DecidableEq K] in
/-- The charge conjugation of the projection, from a map `ν` of the labels that conjugates the
waves. -/
theorem waveBasis_conj {r : ℝ} {e : K → S → ℂ} {v : K → Fin 2 → ℂ} (ν : K ≃ K)
    (he : ∀ x x', (r : ℂ) ^ 2 * ∑ n, e n x * conj (e n x') = if x = x' then 1 else 0)
    (hν : ∀ n x, e (ν n) x = conj (e n x))
    (hv : ∀ n a b, conj (v (ν n) (a + 1)) * v (ν n) b =
      (if a = b + 1 then 1 else 0) - v n a * conj (v n (b + 1))) :
    spinFlip S * (waveBasis r e v * (waveBasis r e v)ᴴ).map conj =
      (1 - waveBasis r e v * (waveBasis r e v)ᴴ) * spinFlip S := by
  ext ⟨x, a⟩ ⟨x', b⟩
  rw [spinFlip_mul_apply, mul_spinFlip_apply, Matrix.map_apply, Matrix.sub_apply,
    waveBasis_mul_apply, waveBasis_mul_apply, map_mul, map_pow, Complex.conj_ofReal, map_sum,
    ← Equiv.sum_comp ν]
  have h1 : ((1 : Matrix (S × Fin 2) (S × Fin 2) ℂ) (x, a) (x', b + 1)) =
      (r : ℂ) ^ 2 * ∑ n, e n x * conj (e n x') * (if a = b + 1 then 1 else 0) := by
    rw [← Finset.sum_mul, ← mul_assoc, he, Matrix.one_apply]
    by_cases h : x = x' <;> by_cases h' : a = b + 1 <;> simp [h, h']
  rw [h1, ← mul_sub, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun n _ ↦ ?_)
  have := hv n a b
  simp only [map_mul, hν, Complex.conj_conj]
  linear_combination (e n x * conj (e n x')) * this

end Abstract

/-! ### The spinors of the source -/

/-- `b(p) = ∑_μ (1 - cos p_μ) - m₀`. Source: after `chiral-basis-u-planewave`. -/
def overlapB (m₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 - Real.cos p.1) + (1 - Real.cos p.2) - m₀

/-- `c(p) = i sin p₀ + sin p₁`. Source: after `chiral-basis-u-planewave`. -/
def overlapC (p : ℝ × ℝ) : ℂ :=
  Complex.I * Real.sin p.1 + Real.sin p.2

/-- `ω(p) = √(∑_μ sin² p_μ + b(p)²)`. Source: after `chiral-basis-u-planewave`. -/
def overlapOmega (m₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  √(Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2 + overlapB m₀ p ^ 2)

/-- **The spinor `u(p)`.** Source: `chiral-basis-u-planewave`. -/
def overlapSpinor (m₀ : ℝ) (p : ℝ × ℝ) : Fin 2 → ℂ :=
  open Classical in
  if p = 0 then ![1, 0] else
    ![-overlapC p / (√(2 * overlapOmega m₀ p * (overlapOmega m₀ p + overlapB m₀ p)) : ℝ),
      ((overlapOmega m₀ p + overlapB m₀ p : ℝ) : ℂ) /
        (√(2 * overlapOmega m₀ p * (overlapOmega m₀ p + overlapB m₀ p)) : ℝ)]

theorem overlapC_mul_conj (m₀ : ℝ) (p : ℝ × ℝ) : overlapC p * conj (overlapC p) =
    ((overlapOmega m₀ p ^ 2 - overlapB m₀ p ^ 2 : ℝ) : ℂ) := by
  rw [overlapOmega, Real.sq_sqrt (by positivity), overlapC]
  generalize Real.sin p.1 = s
  generalize Real.sin p.2 = t
  simp only [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  linear_combination (-(s : ℂ) ^ 2) * Complex.I_sq

theorem overlap_pos {m₀ : ℝ} (h₂ : m₀ < 2) {p : ℝ × ℝ}
    (hp : ¬(Real.cos p.1 = 1 ∧ Real.cos p.2 = 1)) :
    0 < overlapOmega m₀ p ∧ 0 < overlapOmega m₀ p + overlapB m₀ p := by
  have hs : 0 ≤ Real.sin p.1 ^ 2 + Real.sin p.2 ^ 2 := by positivity
  rcases hs.eq_or_lt with h | h
  · have h1 : Real.sin p.1 = 0 := by nlinarith [sq_nonneg (Real.sin p.1), sq_nonneg (Real.sin p.2)]
    have h2 : Real.sin p.2 = 0 := by nlinarith [sq_nonneg (Real.sin p.1), sq_nonneg (Real.sin p.2)]
    have hb : 0 < overlapB m₀ p := by
      rw [overlapB]
      rcases Real.sin_eq_zero_iff_cos_eq.1 h1 with h3 | h3 <;>
        rcases Real.sin_eq_zero_iff_cos_eq.1 h2 with h4 | h4
      · exact absurd ⟨h3, h4⟩ hp
      all_goals rw [h3, h4]; linarith
    have hω : 0 < overlapOmega m₀ p := Real.sqrt_pos.2 (by positivity)
    exact ⟨hω, by positivity⟩
  · have h1 : |overlapB m₀ p| < overlapOmega m₀ p := by
      rw [overlapOmega, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    exact ⟨(abs_nonneg _).trans_lt h1, by linarith [neg_abs_le (overlapB m₀ p)]⟩

/-- The products of the components of the spinor and of the one at the opposite momentum. -/
theorem overlapSpinor_conj {m₀ : ℝ} (h₂ : m₀ < 2) {p p' : ℝ × ℝ}
    (hp : p = 0 ↔ Real.cos p.1 = 1 ∧ Real.cos p.2 = 1)
    (hp' : p' = 0 ↔ Real.cos p'.1 = 1 ∧ Real.cos p'.2 = 1)
    (hc₁ : Real.cos p'.1 = Real.cos p.1) (hc₂ : Real.cos p'.2 = Real.cos p.2)
    (hs₁ : Real.sin p'.1 = -Real.sin p.1) (hs₂ : Real.sin p'.2 = -Real.sin p.2) (a b : Fin 2) :
    conj (overlapSpinor m₀ p' (a + 1)) * overlapSpinor m₀ p' b =
      (if a = b + 1 then 1 else 0) - overlapSpinor m₀ p a * conj (overlapSpinor m₀ p (b + 1)) := by
  have hpp : p' = 0 ↔ p = 0 := by rw [hp, hp', hc₁, hc₂]
  by_cases h : p = 0
  · rw [overlapSpinor, overlapSpinor, ite_eq_left h, ite_eq_left (hpp.2 h)]
    fin_cases a <;> fin_cases b <;> simp
  · obtain ⟨hω, hωb⟩ := overlap_pos h₂ fun h' ↦ h (hp.2 h')
    have hb' : overlapB m₀ p' = overlapB m₀ p := by rw [overlapB, overlapB, hc₁, hc₂]
    have hω' : overlapOmega m₀ p' = overlapOmega m₀ p := by
      rw [overlapOmega, overlapOmega, hb', hs₁, hs₂, neg_sq, neg_sq]
    have hc' : overlapC p' = -overlapC p := by
      rw [overlapC, overlapC, hs₁, hs₂]
      push_cast
      ring
    rw [overlapSpinor, overlapSpinor, ite_eq_right h, ite_eq_right (mt hpp.1 h), hb', hω', hc']
    have hcc := overlapC_mul_conj m₀ p
    have hsq := Real.sq_sqrt (show 0 ≤ 2 * overlapOmega m₀ p *
      (overlapOmega m₀ p + overlapB m₀ p) by positivity)
    have hne : √(2 * overlapOmega m₀ p * (overlapOmega m₀ p + overlapB m₀ p)) ≠ 0 :=
      (Real.sqrt_pos.2 (by positivity)).ne'
    generalize √(2 * overlapOmega m₀ p * (overlapOmega m₀ p + overlapB m₀ p)) = s at hsq hne
    generalize overlapC p = c at hcc
    generalize overlapOmega m₀ p = ω at *
    generalize overlapB m₀ p = β at *
    have hne' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hne
    have hsq' : (s : ℂ) ^ 2 = 2 * ω * (ω + β) := by exact_mod_cast hsq
    push_cast at hcc
    fin_cases a <;> fin_cases b <;> simp <;> field_simp
    · linear_combination hcc - hsq'
    · linear_combination hcc - hsq'

theorem overlapSpinor_norm {m₀ : ℝ} (h₂ : m₀ < 2) {p : ℝ × ℝ}
    (hp : p = 0 ↔ Real.cos p.1 = 1 ∧ Real.cos p.2 = 1) :
    ∑ a, conj (overlapSpinor m₀ p a) * overlapSpinor m₀ p a = 1 := by
  by_cases h : p = 0
  · rw [overlapSpinor, ite_eq_left h]
    simp
  · obtain ⟨hω, hωb⟩ := overlap_pos h₂ fun h' ↦ h (hp.2 h')
    rw [overlapSpinor, ite_eq_right h]
    have hcc := overlapC_mul_conj m₀ p
    have hsq := Real.sq_sqrt (show 0 ≤ 2 * overlapOmega m₀ p *
      (overlapOmega m₀ p + overlapB m₀ p) by positivity)
    have hne : √(2 * overlapOmega m₀ p * (overlapOmega m₀ p + overlapB m₀ p)) ≠ 0 :=
      (Real.sqrt_pos.2 (by positivity)).ne'
    generalize √(2 * overlapOmega m₀ p * (overlapOmega m₀ p + overlapB m₀ p)) = s at hsq hne
    have hne' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hne
    have hsq' : (s : ℂ) ^ 2 = 2 * overlapOmega m₀ p * (overlapOmega m₀ p + overlapB m₀ p) := by
      exact_mod_cast hsq
    push_cast at hcc
    rw [Fin.sum_univ_two]
    simp
    field_simp
    linear_combination hcc - hsq'

/-! ### The momenta and the plane waves -/

variable {N : ℕ} [NeZero N]

/-- The momentum `2π (n + a/2) / N` for the label `n = 0, …, N - 1`: `a = 0` is the periodic and
`a = 1` the antiperiodic boundary condition. -/
def overlapMomentum (a : Fin 2) (n : ZMod N) : ℝ :=
  2 * Real.pi * (n.val + (a : ℕ) / 2) / N

/-- The two components of the momentum. -/
def overlapMomenta (a : Fin 2) (n : Site N) : ℝ × ℝ :=
  (overlapMomentum a n.1, overlapMomentum a n.2)

/-- The plane wave `e^{i p x}` at the site `x`, whose coordinates are `0, …, N - 1`. -/
def overlapWave (a : Fin 2) (n x : Site N) : ℂ :=
  Complex.exp (Complex.I * (overlapMomentum a n.1 * x.1.val + overlapMomentum a n.2 * x.2.val))

/-- **The basis `u_j(x) = N⁻¹ e^{i p x} u(p)`.** Source: `chiral-basis-u-free`. -/
def overlapBasis (a : Fin 2) (m₀ : ℝ) : Matrix (Site N × Fin 2) (Site N) ℂ :=
  waveBasis (N : ℝ)⁻¹ (overlapWave a) fun n ↦ overlapSpinor m₀ (overlapMomenta a n)

theorem overlapMomentum_eq_zero (a : Fin 2) (n : ZMod N) :
    overlapMomentum a n = 0 ↔ Real.cos (overlapMomentum a n) = 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h1 : (n.val : ℝ) + 1 ≤ N := by exact_mod_cast ZMod.val_lt n
  have h2 : ((a : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 a.isLt
  have h3 : 0 ≤ overlapMomentum a n := by rw [overlapMomentum]; positivity
  have h4 : overlapMomentum a n < 2 * Real.pi := by
    rw [overlapMomentum, div_lt_iff₀ hN]
    exact mul_lt_mul_of_pos_left (by linarith) Real.two_pi_pos
  exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.two_pi_pos]) h4).symm

theorem overlapMomenta_eq_zero (a : Fin 2) (n : Site N) : overlapMomenta a n = 0 ↔
    Real.cos (overlapMomenta a n).1 = 1 ∧ Real.cos (overlapMomenta a n).2 = 1 := by
  rw [Prod.ext_iff]
  exact and_congr (overlapMomentum_eq_zero a n.1) (overlapMomentum_eq_zero a n.2)

/-- The label of the opposite momentum. -/
def negLabel (a : Fin 2) : ZMod N ≃ ZMod N :=
  Equiv.subLeft (-((a : ℕ) : ZMod N))

theorem exists_overlapMomentum_negLabel (a : Fin 2) (n : ZMod N) :
    ∃ k : ℤ, overlapMomentum a (negLabel a n) = k * (2 * Real.pi) - overlapMomentum a n := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h : (((negLabel a n).val + n.val + (a : ℕ) : ℤ) : ZMod N) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, negLabel, Equiv.subLeft_apply]
    ring
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h
  refine ⟨k, ?_⟩
  have hk' : ((negLabel a n).val : ℝ) + n.val + (a : ℕ) = N * k := by exact_mod_cast hk
  rw [overlapMomentum, overlapMomentum]
  field_simp
  linear_combination 2 * hk'

theorem cos_negLabel (a : Fin 2) (n : ZMod N) :
    Real.cos (overlapMomentum a (negLabel a n)) = Real.cos (overlapMomentum a n) := by
  obtain ⟨k, hk⟩ := exists_overlapMomentum_negLabel a n
  rw [hk, Real.cos_int_mul_two_pi_sub]

theorem sin_negLabel (a : Fin 2) (n : ZMod N) :
    Real.sin (overlapMomentum a (negLabel a n)) = -Real.sin (overlapMomentum a n) := by
  obtain ⟨k, hk⟩ := exists_overlapMomentum_negLabel a n
  rw [hk, Real.sin_int_mul_two_pi_sub]

theorem overlapWave_negLabel (a : Fin 2) (n x : Site N) :
    overlapWave a ((negLabel a).prodCongr (negLabel a) n) x = conj (overlapWave a n x) := by
  obtain ⟨k, hk⟩ := exists_overlapMomentum_negLabel a n.1
  obtain ⟨l, hl⟩ := exists_overlapMomentum_negLabel a n.2
  rw [overlapWave, overlapWave, ← Complex.exp_conj]
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨k * x.1.val + l * x.2.val, ?_⟩
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, hk, hl, map_mul, map_add,
    Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast]
  push_cast
  ring

/-- The plane wave is a wave of the periodic lattice times a phase that does not depend on the
label. -/
theorem overlapWave_eq (a : Fin 2) (n x : Site N) :
    overlapWave a n x = overlapWave a 0 x * wave n x := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h1 : wave n x = Complex.exp (2 * Real.pi * Complex.I *
      ((n.1.val * x.1.val + n.2.val * x.2.val : ℕ) : ℤ) / N) := by
    rw [← ZMod.stdAddChar_coe, wave]
    push_cast
    simp only [ZMod.natCast_zmod_val]
  rw [h1, overlapWave, overlapWave, ← Complex.exp_add]
  congr 1
  simp only [overlapMomentum, Prod.fst_zero, Prod.snd_zero, ZMod.val_zero]
  push_cast
  field_simp
  ring

omit [NeZero N] in
theorem overlapWave_mul_conj (a : Fin 2) (n x : Site N) :
    overlapWave a n x * conj (overlapWave a n x) = 1 := by
  rw [overlapWave, ← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  simp only [map_mul, map_add, Complex.conj_I, Complex.conj_ofReal, Complex.conj_natCast]
  ring

theorem overlapWave_complete (a : Fin 2) (x x' : Site N) :
    (((N : ℝ)⁻¹ : ℝ) : ℂ) ^ 2 * ∑ n, overlapWave a n x * conj (overlapWave a n x') =
      if x = x' then 1 else 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h1 : ∀ n, overlapWave a n x * conj (overlapWave a n x') =
      overlapWave a 0 x * conj (overlapWave a 0 x') * wave n (x - x') := fun n ↦ by
    have h2 : wave n (x - x') = wave n x * conj (wave n x') := by
      rw [conj_wave, wave_neg_left, wave_comm n x, wave_comm n (-x'), wave_mul_wave, wave_comm,
        sub_eq_add_neg]
    rw [overlapWave_eq a n x, overlapWave_eq a n x', map_mul, h2]
    ring
  rw [Finset.sum_congr rfl fun n _ ↦ h1 n, ← Finset.mul_sum, sum_wave]
  by_cases h : x = x'
  · subst h
    rw [overlapWave_mul_conj, ite_eq_left (sub_self x), ite_eq_left rfl]
    push_cast
    field_simp
  · rw [ite_eq_right (sub_ne_zero.2 h), ite_eq_right h, mul_zero, mul_zero]

theorem overlapWave_orthogonal (a : Fin 2) (n n' : Site N) :
    (((N : ℝ)⁻¹ : ℝ) : ℂ) ^ 2 * ∑ x, conj (overlapWave a n x) * overlapWave a n' x =
      if n = n' then 1 else 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h1 : ∀ x, conj (overlapWave a n x) * overlapWave a n' x = wave x (n' - n) := fun x ↦ by
    rw [overlapWave_eq a n x, overlapWave_eq a n' x, map_mul, conj_wave, wave_comm x,
      sub_eq_add_neg, ← wave_mul_wave]
    linear_combination wave (-n) x * wave n' x * overlapWave_mul_conj a 0 x
  rw [Finset.sum_congr rfl fun x _ ↦ h1 x, sum_wave]
  by_cases h : n = n'
  · subst h
    rw [ite_eq_left (sub_self n), ite_eq_left rfl]
    push_cast
    field_simp
  · rw [ite_eq_right (sub_ne_zero.2 (Ne.symm h)), ite_eq_right h, mul_zero]

/-! ### The determinant -/

/-- The basis of the source is orthonormal. -/
theorem overlapBasis_orthonormal (a : Fin 2) {m₀ : ℝ} (h₂ : m₀ < 2) :
    (overlapBasis a m₀ : Matrix (Site N × Fin 2) (Site N) ℂ)ᴴ *
      (overlapBasis a m₀ : Matrix (Site N × Fin 2) (Site N) ℂ) = 1 :=
  waveBasis_orthonormal (overlapWave_orthogonal a) fun n ↦
    overlapSpinor_norm h₂ (overlapMomenta_eq_zero a n)

/-- The charge conjugation exchanges the two chiral projections. -/
theorem overlapBasis_conj (a : Fin 2) {m₀ : ℝ} (h₂ : m₀ < 2) :
    spinFlip (Site N) * ((overlapBasis a m₀ : Matrix (Site N × Fin 2) (Site N) ℂ) *
        (overlapBasis a m₀)ᴴ).map conj =
      (1 - (overlapBasis a m₀ : Matrix (Site N × Fin 2) (Site N) ℂ) * (overlapBasis a m₀)ᴴ) *
        spinFlip (Site N) :=
  waveBasis_conj ((negLabel a).prodCongr (negLabel a)) (overlapWave_complete a)
    (overlapWave_negLabel a) fun n ↦
      overlapSpinor_conj h₂ (overlapMomenta_eq_zero a n) (overlapMomenta_eq_zero a _)
        (cos_negLabel a n.1) (cos_negLabel a n.2) (sin_negLabel a n.1) (sin_negLabel a n.2)

/-- **The determinant `det (u† i Γ⁶ Γ^a E^a u)` of the mirror fermions is nonnegative at zero gauge
coupling**, for the chiral basis `u` of the source, for every spin field `E` with
`|E(x)| = 1`, on the `N × N` lattice with periodic (`a = 0`) or antiperiodic (`a = 1`) boundary
condition. The source takes `0 < m₀ < 2`; only `m₀ < 2` is used. The source argues for the statement
with an assumption on the zeros of the determinant,
arXiv:1710.11101v4, `mirrorGWF2-replace3.tex`, lines 3415–3520. -/
theorem exists_det_overlapBasis_eq_ofReal (a : Fin 2) {m₀ : ℝ} (h₂ : m₀ < 2)
    {E : Site N → Fin 6 → ℝ} (hE : ∀ x, ∑ i, E x i ^ 2 = 1) :
    ∃ r : ℝ, 0 ≤ r ∧ (vectorSpinMatrix (overlapBasis a m₀) E).det = r :=
  exists_det_vectorSpin_eq_ofReal (overlapBasis_orthonormal a h₂) (overlapBasis_conj a h₂) hE

end MirrorFermion

end LGT

end
