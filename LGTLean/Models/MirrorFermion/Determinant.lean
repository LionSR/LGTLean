/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.MirrorFermion.QuaternionicDet
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Instances.Matrix

/-!
# The mirror fermion determinant of a Yukawa–Higgs model is nonnegative

J. Giedt and E. Poppitz, arXiv:hep-lat/0701004, study a two-dimensional lattice model of a charged
and a neutral Ginsparg–Wilson fermion, whose mirror components are coupled to a unitary Higgs field
`φ_x = e^{iη_x}` by Dirac and Majorana Yukawa couplings `y` and `y h`. In the limit `y → ∞`, where
the kinetic term is dropped, they write in Section 3.3: "There is no sign problem for the fermion
determinant at `h > 1`. We have no analytic proof for arbitrary `φ_x` background", and that not a
single one of tens of millions of configurations gave a negative determinant.

**The determinant has the same sign for every configuration `η` and every `h ≥ 1`**
(`LGT.MirrorFermion.exists_det_mirrorMatrix_eq_ofReal`): with the factor `∏_k (1 - conj λ_k)` of the
fermion measure it is `(-1)^{N²}` times a nonnegative real number. The overall sign depends on
the order of the Grassmann variables and not on `η` or `h`. Zeros are not excluded: the source finds
a zero mode at `h = 1`, and for constant `φ` values of `h > 1` that make the determinant vanish.

## Proof

In momentum space let `X_{kp} = Φ*_{k+p}`, a symmetric unitary matrix, and let `E`, `P`, `Q` be the
diagonal matrices of `e^{iφ_k}`, `1 - λ_k/2` and `λ_k/2`. The matrix has the blocks

  `[[i h E conj X, -E conj X J conj E P], [P X J, i h (P X P conj E - Q conj E X Q)]]`

with the reflection `J` of the momentum. The Schur complement of the first block is
`(i/h) ((h² - 1) P X P conj E - h² Q conj E X Q)`. The Ginsparg–Wilson relation `|λ_k - 1| = 1`
gives `(1 - conj λ) P = conj P` and `(1 - conj λ) Q = -conj Q`. So the determinant is, up to the
sign, that of

  `[[√(h²-1) conj P, -h conj Q conj E X], [h Q E conj X, √(h²-1) P]] = [[U, V], [-conj V, conj U]]`,

which is quaternionic for `h ≥ 1` (`LGT.MirrorFermion.exists_det_fromBlocks_eq_ofReal`). For `h < 1`
the square root is imaginary, and a sign problem was observed. The proof uses nothing else about
`λ_k` and the phases `e^{iφ_k}`. It was not found in the literature; arXiv:1710.11101v4 argues for a
semidefinite mirror determinant in a different model, with an `SO(6)` spin field.

## Reference

* J. Giedt, E. Poppitz, arXiv:hep-lat/0701004v2, `chilatt3.tex`: the matrix, `diracmirror`,
  line 735; the measure, `mirrormeasure`; the claim, line 797.
-/

open Matrix ComplexConjugate

noncomputable section

namespace LGT

namespace MirrorFermion

/-! ### Two determinants of block matrices -/

/-- The determinant of a block matrix whose lower blocks are diagonal. -/
theorem det_fromBlocks_diagonal {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (c d : n → ℂ) : (fromBlocks A B (diagonal c) (diagonal d)).det =
      (A * diagonal d - B * diagonal c).det := by
  have key : ∀ d : n → ℂ, (∀ i, d i ≠ 0) → (fromBlocks A B (diagonal c) (diagonal d)).det =
      (A * diagonal d - B * diagonal c).det := fun d hd ↦ by
    have h : fromBlocks A B (diagonal c) (diagonal d) *
        fromBlocks (diagonal d) 0 (-diagonal c) 1 =
        fromBlocks (A * diagonal d - B * diagonal c) B 0 (diagonal d) := by
      rw [fromBlocks_multiply]
      simp only [mul_neg, mul_zero, mul_one, zero_add, diagonal_mul_diagonal, sub_eq_add_neg]
      congr 1
      rw [← sub_eq_add_neg, sub_eq_zero]
      exact congrArg diagonal (funext fun i ↦ mul_comm _ _)
    have h1 := congrArg det h
    rw [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, mul_one] at h1
    refine mul_right_cancel₀ ?_ h1
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hd i
  have hc : Continuous fun t : ℂ ↦
      (fromBlocks A B (diagonal c) (diagonal fun i ↦ d i + t)).det :=
    (Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const
      (Continuous.matrix_diagonal (by fun_prop))).matrix_det
  have hc' : Continuous fun t : ℂ ↦
      (A * (diagonal fun i ↦ d i + t) - B * diagonal c).det :=
    ((continuous_const.matrix_mul (Continuous.matrix_diagonal (by fun_prop))).sub
      continuous_const).matrix_det
  have hs : Dense (Set.range fun i ↦ -d i)ᶜ :=
    Set.Countable.dense_compl ℝ (Set.finite_range _).countable
  have h := congrFun (hc.ext_on hs hc' fun t ht ↦ key _ fun i hi ↦
    ht ⟨i, by linear_combination -hi⟩) 0
  simpa using h

/-! ### The matrix of the mirror fermions -/

variable (N : ℕ) [NeZero N]

/-- The momenta `k = (k₁, k₂)` and the sites `x` of the periodic `N × N` lattice. -/
abbrev Site : Type := ZMod N × ZMod N

variable {N}

/-- The plane wave `ω_N^{k · x}`, `ω_N = e^{2πi/N}`. -/
def wave (k x : Site N) : ℂ :=
  ZMod.stdAddChar (k.1 * x.1 + k.2 * x.2)

/-- `Φ_k = N⁻² ∑_x ω_N^{-k·x} e^{iη_x}`. Source: `phimomentum`. -/
def higgs (η : Site N → ℝ) (k : Site N) : ℂ :=
  ((N : ℂ) ^ 2)⁻¹ * ∑ x, wave (-k) x * Complex.exp (Complex.I * η x)

/-- `Φ*_k = N⁻² ∑_x ω_N^{-k·x} e^{-iη_x}`. Source: `phimomentum`. -/
def higgsStar (η : Site N → ℝ) (k : Site N) : ℂ :=
  ((N : ℂ) ^ 2)⁻¹ * ∑ x, wave (-k) x * Complex.exp (-(Complex.I * η x))

/-- **The matrix of the Yukawa couplings of the mirror fermions**, the bilinear form
`y⁻¹ (S^Dirac + S^Maj) = (α, ᾱ) M (β, β̄)` in the momentum-space variables of the source, for
eigenvalues `lam k` of the Ginsparg–Wilson operator and phases `e k = e^{iφ_k}`. The rows are
labelled by `α_k`, `ᾱ_k` and the columns by `β_p`, `β̄_p`; the variables anticommute, which gives
the signs of the terms that the source writes as `β̄ α` and `β̄ ᾱ`. Source: `diracmirror`. -/
def mirrorMatrix (lam e : Site N → ℂ) (h : ℝ) (η : Site N → ℝ) :
    Matrix (Site N ⊕ Site N) (Site N ⊕ Site N) ℂ :=
  fromBlocks
    (of fun k p ↦ Complex.I * h * higgs η (-k - p) * e k)
    (of fun p k ↦ -((2 - lam k) / 2 * higgs η (k - p) * (e p / e k)))
    (of fun k p ↦ (2 - lam k) / 2 * higgsStar η (k - p))
    (of fun p k ↦ Complex.I * h * higgsStar η (k + p) *
      (((2 - lam p) * (2 - lam k) / e k - lam p * lam k / e p) / 4))

/-! ### The Higgs field in momentum space -/

theorem conj_wave (k x : Site N) : conj (wave k x) = wave (-k) x := by
  refine (AddChar.map_neg_eq_conj ZMod.stdAddChar (k.1 * x.1 + k.2 * x.2)).symm.trans ?_
  exact congrArg _ (by simp only [Prod.fst_neg, Prod.snd_neg]; ring)

theorem conj_higgsStar (η : Site N → ℝ) (k : Site N) :
    conj (higgsStar η k) = higgs η (-k) := by
  rw [higgsStar, higgs, map_mul, map_inv₀, map_pow, Complex.conj_natCast, map_sum]
  refine congrArg (fun z ↦ ((N : ℂ) ^ 2)⁻¹ * z) (Finset.sum_congr rfl fun x _ ↦ ?_)
  rw [map_mul, conj_wave, ← Complex.exp_conj]
  simp

theorem wave_mul_wave (k p x : Site N) : wave k x * wave p x = wave (k + p) x := by
  refine (AddChar.map_add_eq_mul ZMod.stdAddChar _ _).symm.trans ?_
  exact congrArg _ (by simp only [Prod.fst_add, Prod.snd_add]; ring)

theorem wave_comm (k x : Site N) : wave k x = wave x k := by
  rw [wave, wave, mul_comm k.1, mul_comm k.2]

/-- Orthogonality of the plane waves. -/
theorem sum_wave (x : Site N) : ∑ k, wave k x = if x = 0 then (N : ℂ) ^ 2 else 0 := by
  have h1 : ∀ a : ZMod N, ∑ b : ZMod N, (ZMod.stdAddChar (b * a) : ℂ) =
      if a = 0 then (N : ℂ) else 0 := fun a ↦ by
    have := AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar N)
    rw [this, ZMod.card]
    split_ifs <;> simp
  simp only [wave, AddChar.map_add_eq_mul]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, h1]
  obtain ⟨x₁, x₂⟩ := x
  by_cases h₁ : x₁ = 0 <;> by_cases h₂ : x₂ = 0 <;> simp [h₁, h₂, sq]

theorem wave_neg_left (k x : Site N) : wave (-k) x = wave k (-x) :=
  congrArg (fun a : ZMod N ↦ (ZMod.stdAddChar a : ℂ))
    (by simp only [Prod.fst_neg, Prod.snd_neg]; ring)

/-- **The matrix `Φ*_{k+p}` is unitary**, since `|φ_x| = 1`. -/
theorem sum_higgsStar_mul_higgs (η : Site N → ℝ) (k l : Site N) :
    ∑ p, higgsStar η (k + p) * higgs η (-p - l) = if k = l then 1 else 0 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have h1 : ∀ p, higgsStar η (k + p) * higgs η (-p - l) = ((N : ℂ) ^ 2)⁻¹ * ((N : ℂ) ^ 2)⁻¹ *
      ∑ x, ∑ y, wave (-k) x * wave l y * Complex.exp (Complex.I * (η y - η x)) *
        wave p (y - x) := fun p ↦ by
    rw [higgsStar, higgs, mul_mul_mul_comm, Finset.sum_mul_sum]
    refine congrArg (fun z ↦ ((N : ℂ) ^ 2)⁻¹ * ((N : ℂ) ^ 2)⁻¹ * z)
      (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_)
    have e1 : wave (-(k + p)) x = wave (-k) x * wave (-p) x := by
      rw [wave_mul_wave, neg_add]
    have e2 : wave (-(-p - l)) y = wave l y * wave p y := by
      rw [wave_mul_wave, neg_sub, sub_neg_eq_add]
    have e3 : wave p (y - x) = wave (-p) x * wave p y := by
      rw [wave_neg_left, wave_comm p, wave_comm p, wave_comm p, wave_mul_wave, neg_add_eq_sub]
    have e5 : Complex.exp (Complex.I * (η y - η x)) =
        Complex.exp (-(Complex.I * η x)) * Complex.exp (Complex.I * η y) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [e1, e2, e3, e5]
    ring
  rw [Finset.sum_congr rfl fun p _ ↦ h1 p, ← Finset.mul_sum, Finset.sum_comm]
  have h3 : ∀ x : Site N, ∑ p, ∑ y, wave (-k) x * wave l y *
      Complex.exp (Complex.I * (η y - η x)) * wave p (y - x) =
      wave (-k) x * wave l x * Complex.exp (Complex.I * (η x - η x)) * (N : ℂ) ^ 2 := fun x ↦ by
    rw [Finset.sum_comm, Finset.sum_eq_single x]
    · rw [← Finset.mul_sum, sum_wave, ite_eq_left (sub_self x)]
    · intro y _ hy
      rw [← Finset.mul_sum, sum_wave, ite_eq_right (sub_ne_zero.2 hy), mul_zero]
    · simp
  rw [Finset.sum_congr rfl fun x _ ↦ h3 x]
  have h2 : ∀ x, wave (-k) x * wave l x * Complex.exp (Complex.I * (η x - η x)) * (N : ℂ) ^ 2 =
      (N : ℂ) ^ 2 * wave x (l - k) := fun x ↦ by
    rw [sub_self, mul_zero, Complex.exp_zero, mul_one, wave_mul_wave, wave_comm x, mul_comm,
      show -k + l = l - k by abel]
  rw [Finset.sum_congr rfl fun x _ ↦ h2 x, ← Finset.mul_sum, sum_wave]
  simp only [sub_eq_zero, eq_comm (a := l)]
  split_ifs
  · field_simp
  · simp

/-! ### The sign of the determinant -/

section Sign

variable (lam e : Site N → ℂ) (h : ℝ) (η : Site N → ℝ)

/-- The symmetric unitary matrix `X_{kp} = Φ*_{k+p}`. -/
private def symX : Matrix (Site N) (Site N) ℂ := of fun k p ↦ higgsStar η (k + p)

/-- The complex conjugate of `X`. -/
private def symXbar : Matrix (Site N) (Site N) ℂ := of fun k p ↦ higgs η (-k - p)

private theorem symX_mul_symXbar : symX η * symXbar η = 1 := by
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact sum_higgsStar_mul_higgs η k l

private theorem map_symX : (symX η).map conj = symXbar η := by
  ext k p
  rw [map_apply, symX, symXbar, of_apply, of_apply, conj_higgsStar, neg_add']

/-- The matrix whose determinant is that of the Schur complement. -/
private def schur : Matrix (Site N) (Site N) ℂ :=
  of fun p k ↦ ((h : ℂ) ^ 2 - 1) * ((2 - lam p) / 2 * higgsStar η (k + p) * ((2 - lam k) / 2) /
    e k) - (h : ℂ) ^ 2 * (lam p / 2 / e p * higgsStar η (k + p) * (lam k / 2))

/-- The determinant by the Schur complement of the first block. -/
private theorem det_mirrorMatrix (he : ∀ k, e k ≠ 0) (hh : h ≠ 0) :
    (mirrorMatrix lam e h η).det = (-1) ^ Fintype.card (Site N) *
      ((∏ k, e k) * (symXbar η).det * (schur lam e h η).det) := by
  have hh' : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh
  let Y : Matrix (Site N) (Site N) ℂ :=
    of fun p k ↦ if p = -k then (Complex.I * h)⁻¹ * ((2 - lam k) / 2 / e k) else 0
  have h1 : mirrorMatrix lam e h η * fromBlocks 1 Y 0 1 =
      fromBlocks ((Complex.I * h : ℂ) • (diagonal e * symXbar η)) 0
        (of fun k p ↦ (2 - lam k) / 2 * higgsStar η (k - p))
        ((Complex.I / h : ℂ) • schur lam e h η) := by
    rw [mirrorMatrix, fromBlocks_multiply]
    simp only [mul_one, mul_zero, add_zero]
    congr 1
    · ext k p
      simp only [of_apply, Matrix.smul_apply, diagonal_mul, symXbar, smul_eq_mul]
      ring
    · ext p k
      rw [Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single (-k)]
      · simp only [Y, of_apply, ite_true, Matrix.zero_apply]
        rw [show -p - -k = k - p by abel]
        field_simp
        ring
      · intro q _ hq
        simp [Y, hq]
      · simp
    · ext p k
      rw [Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single (-k)]
      · simp only [Y, of_apply, ite_true, Matrix.smul_apply, schur, smul_eq_mul]
        rw [show p - -k = k + p by abel]
        have hp := he p
        have hk := he k
        field_simp
        ring_nf
        simp only [Complex.I_sq]
        ring
      · intro q _ hq
        simp [Y, hq]
      · simp
  have h2 := congrArg det h1
  rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, one_mul, mul_one, det_smul,
    det_smul, det_mul, det_diagonal] at h2
  rw [h2]
  have h3 : (Complex.I * h) ^ Fintype.card (Site N) * (Complex.I / h) ^ Fintype.card (Site N) =
      (-1) ^ Fintype.card (Site N) := by
    rw [← mul_pow]
    congr 1
    field_simp
    exact Complex.I_sq
  rw [← h3]
  ring

/-- **The mirror fermion determinant has a constant sign for `h ≥ 1`**: for every configuration `η`
of the unitary Higgs field, every `h ≥ 1` and all `λ_k` on the Ginsparg–Wilson circle
`|λ_k - 1| = 1`, the determinant with the factor `∏_k (1 - conj λ_k)` of the fermion measure is
`(-1)^{N²}` times a nonnegative real number. This proves the claim of arXiv:hep-lat/0701004v2,
`chilatt3.tex`, line 797, for the sign; the source found it in simulations. -/
theorem exists_det_mirrorMatrix_eq_ofReal (hlam : ∀ k, ‖lam k - 1‖ = 1) (he : ∀ k, ‖e k‖ = 1)
    (hh : 1 ≤ h) : ∃ r : ℝ, 0 ≤ r ∧
      (mirrorMatrix lam e h η).det * ∏ k, (1 - conj (lam k)) =
        (-1) ^ Fintype.card (Site N) * r := by
  have he0 : ∀ k, e k ≠ 0 := fun k hk ↦ by
    have := he k
    rw [hk, norm_zero] at this
    exact zero_ne_one this
  have hee : ∀ k, e k * conj (e k) = 1 := fun k ↦ by
    rw [Complex.mul_conj', he k]
    simp
  have hl : ∀ k, lam k * conj (lam k) = lam k + conj (lam k) := fun k ↦ by
    have := Complex.mul_conj' (lam k - 1)
    rw [hlam k, map_sub, map_one] at this
    push_cast at this
    linear_combination this
  let a : ℂ := (√(h ^ 2 - 1) : ℝ)
  have ha : a * a = (h : ℂ) ^ 2 - 1 := by
    have : √(h ^ 2 - 1) * √(h ^ 2 - 1) = h ^ 2 - 1 := Real.mul_self_sqrt (by nlinarith)
    simp only [a]
    exact_mod_cast this
  have ha' : conj a = a := Complex.conj_ofReal _
  let U : Matrix (Site N) (Site N) ℂ := diagonal fun k ↦ a * ((2 - conj (lam k)) / 2)
  let V : Matrix (Site N) (Site N) ℂ :=
    of fun p k ↦ -((h : ℂ) * (conj (lam p) / 2 * conj (e p)) * higgsStar η (p + k))
  obtain ⟨r, hr, hdet⟩ := exists_det_fromBlocks_eq_ofReal U V
  refine ⟨r, hr, ?_⟩
  have hU : U.map conj = diagonal fun k ↦ a * ((2 - lam k) / 2) := by
    ext p k
    by_cases hpk : p = k
    · subst hpk
      simp [U, ha', map_ofNat]
    · simp [U, hpk]
  have hV : -V.map conj = diagonal (fun k ↦ (h : ℂ) * (lam k / 2 * e k)) * symXbar η := by
    ext p k
    simp only [V, Matrix.neg_apply, map_apply, of_apply, diagonal_mul, symXbar, map_neg, map_mul,
      map_div₀, Complex.conj_conj, Complex.conj_ofReal, conj_higgsStar, neg_neg, neg_add',
      map_ofNat]
  -- the quaternionic matrix, with the factor `conj X` taken out of the first column
  have h1 : fromBlocks U V (-V.map conj) (U.map conj) =
      fromBlocks (U * symX η) V (diagonal fun k ↦ (h : ℂ) * (lam k / 2 * e k))
        (diagonal fun k ↦ a * ((2 - lam k) / 2)) * fromBlocks (symXbar η) 0 0 1 := by
    rw [fromBlocks_multiply, hU, hV]
    simp only [mul_zero, add_zero, zero_add, mul_one, Matrix.mul_assoc, symX_mul_symXbar]
  have h2 : U * symX η * (diagonal fun k ↦ a * ((2 - lam k) / 2)) -
      V * (diagonal fun k ↦ (h : ℂ) * (lam k / 2 * e k)) =
      diagonal (fun k ↦ 1 - conj (lam k)) * schur lam e h η * diagonal e := by
    ext p k
    simp only [U, V, Matrix.sub_apply, mul_diagonal, diagonal_mul, symX, schur, of_apply]
    have e1 : (e p)⁻¹ = conj (e p) := inv_eq_of_mul_eq_one_right (hee p)
    have e2 := hl p
    have e3 : (e k)⁻¹ * e k = 1 := inv_mul_cancel₀ (he0 k)
    rw [div_eq_mul_inv _ (e p), div_eq_mul_inv _ (e k), e1, add_comm k p]
    linear_combination (higgsStar η (p + k) * (2 - lam k) / 4 * (2 - conj (lam p))) * ha -
      (higgsStar η (p + k) * (2 - lam k) / 4 * ((h : ℂ) ^ 2 - 1) +
        (h : ℂ) ^ 2 * conj (e p) * higgsStar η (p + k) * lam k * e k / 4) * e2 -
      ((1 - conj (lam p)) * ((h : ℂ) ^ 2 - 1) * ((2 - lam p) / 2) * higgsStar η (p + k) *
        ((2 - lam k) / 2)) * e3
  rw [← hdet, h1, det_mul, det_fromBlocks_diagonal, h2, det_mul, det_mul, det_diagonal,
    det_diagonal, det_fromBlocks_zero₁₂, det_one, det_mirrorMatrix lam e h η he0 (by positivity)]
  ring

end Sign

/-! ### The Neuberger operator of the source -/

/-- The functions `a_k`, `b_k`, `c_k` of the free Neuberger operator, `s_μ = sin(π k_μ/N)`,
`c_μ = cos(π k_μ/N)`. Source: `abc`. -/
def neubergerA (k : Site N) : ℝ :=
  1 - (1 - 2 * Real.sin (Real.pi * k.1.val / N) ^ 2 - 2 * Real.sin (Real.pi * k.2.val / N) ^ 2) /
    √(1 + 8 * Real.sin (Real.pi * k.1.val / N) ^ 2 * Real.sin (Real.pi * k.2.val / N) ^ 2)

/-- See `LGT.MirrorFermion.neubergerA`. -/
def neubergerB (k : Site N) : ℝ :=
  2 * Real.sin (Real.pi * k.2.val / N) * Real.cos (Real.pi * k.2.val / N) /
    √(1 + 8 * Real.sin (Real.pi * k.1.val / N) ^ 2 * Real.sin (Real.pi * k.2.val / N) ^ 2)

/-- See `LGT.MirrorFermion.neubergerA`. -/
def neubergerC (k : Site N) : ℝ :=
  2 * Real.sin (Real.pi * k.1.val / N) * Real.cos (Real.pi * k.1.val / N) /
    √(1 + 8 * Real.sin (Real.pi * k.1.val / N) ^ 2 * Real.sin (Real.pi * k.2.val / N) ^ 2)

/-- The eigenvalue `λ_k = a_k + i √(b_k² + c_k²)` of the free Neuberger operator. Source:
`eigenvaluesGW`. -/
def neubergerEigenvalue (k : Site N) : ℂ :=
  neubergerA k + Complex.I * √(neubergerB k ^ 2 + neubergerC k ^ 2)

/-- The phase `e^{iφ_k} = (i b_k + c_k)/√(b_k² + c_k²)`, and `1` where `b_k = c_k = 0`. Source:
`phi`. -/
def neubergerPhase (k : Site N) : ℂ :=
  if neubergerB k ^ 2 + neubergerC k ^ 2 = 0 then 1 else
    (Complex.I * neubergerB k + neubergerC k) / √(neubergerB k ^ 2 + neubergerC k ^ 2)

omit [NeZero N] in
/-- The Ginsparg–Wilson relation: the eigenvalues lie on the circle `|λ - 1| = 1`. -/
theorem norm_neubergerEigenvalue_sub_one (k : Site N) : ‖neubergerEigenvalue k - 1‖ = 1 := by
  have h0 : 0 ≤ neubergerB k ^ 2 + neubergerC k ^ 2 := by positivity
  have h1 : neubergerEigenvalue k - 1 = ((neubergerA k - 1 : ℝ) : ℂ) +
      (√(neubergerB k ^ 2 + neubergerC k ^ 2) : ℝ) * Complex.I := by
    rw [neubergerEigenvalue]
    push_cast
    ring
  have h2 : (neubergerA k - 1) ^ 2 + (neubergerB k ^ 2 + neubergerC k ^ 2) = 1 := by
    have e1 := Real.sin_sq_add_cos_sq (Real.pi * k.1.val / N)
    have e2 := Real.sin_sq_add_cos_sq (Real.pi * k.2.val / N)
    rw [neubergerA, neubergerB, neubergerC]
    generalize Real.sin (Real.pi * k.1.val / N) = s₁ at *
    generalize Real.sin (Real.pi * k.2.val / N) = s₂ at *
    generalize Real.cos (Real.pi * k.1.val / N) = c₁ at *
    generalize Real.cos (Real.pi * k.2.val / N) = c₂ at *
    have hpos : 0 < 1 + 8 * s₁ ^ 2 * s₂ ^ 2 := by positivity
    have hr := Real.sq_sqrt hpos.le
    have hr0 : √(1 + 8 * s₁ ^ 2 * s₂ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    generalize √(1 + 8 * s₁ ^ 2 * s₂ ^ 2) = r at *
    field_simp
    linear_combination 4 * s₁ ^ 2 * e1 + 4 * s₂ ^ 2 * e2 - hr
  rw [h1, Complex.norm_add_mul_I, Real.sq_sqrt h0, h2, Real.sqrt_one]

omit [NeZero N] in
theorem norm_neubergerPhase (k : Site N) : ‖neubergerPhase k‖ = 1 := by
  rw [neubergerPhase]
  split_ifs with h
  · exact norm_one
  · have h0 : 0 < neubergerB k ^ 2 + neubergerC k ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    have h1 : Complex.I * neubergerB k + neubergerC k =
        (neubergerC k : ℂ) + (neubergerB k : ℂ) * Complex.I := by ring
    rw [norm_div, h1, Complex.norm_add_mul_I, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), add_comm (neubergerC k ^ 2)]
    exact div_self (Real.sqrt_pos.2 h0).ne'

/-- **There is no sign problem in the model of Giedt and Poppitz for `h ≥ 1`**: with the free
Neuberger operator of the source, the mirror fermion determinant is `(-1)^{N²}` times a nonnegative
real number for every configuration `φ_x = e^{iη_x}`. Source: arXiv:hep-lat/0701004v2,
`chilatt3.tex`, line 797. -/
theorem exists_det_neuberger_eq_ofReal {h : ℝ} (hh : 1 ≤ h) (η : Site N → ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ (mirrorMatrix neubergerEigenvalue neubergerPhase h η).det *
      ∏ k : Site N, (1 - conj (neubergerEigenvalue k)) = (-1) ^ (N ^ 2) * r := by
  have := exists_det_mirrorMatrix_eq_ofReal neubergerEigenvalue neubergerPhase h η
    norm_neubergerEigenvalue_sub_one norm_neubergerPhase hh
  rwa [Fintype.card_prod, ZMod.card, ← sq] at this

end MirrorFermion

end LGT

end
