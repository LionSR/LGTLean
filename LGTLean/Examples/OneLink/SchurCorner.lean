/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import QICLean.Representation.Partition.Alternant
import QICLean.Representation.Partition.HookFormula

/-!
# Schur polynomials, the Cherednik operator and the corner components

The objects of the character expansion of the Itzykson–Zuber pair correlator proposed by A. Morozov
and H. Sifat, arXiv:2611.34829, Eq. `master201` and the two displays after it (TeX lines 210–255);
also arXiv:2612.07961, Eqs. `ced80`, `master201`, `master301`.  Partitions with at most `N` rows are
antitone maps `p : Fin N → ℕ`, rows being numbered from `0`.

* `schurPoly p` : the Schur polynomial `s_p(X_1, …, X_N)`, by the quotient of alternants;
* `cherednik i` : `X_i ∂_i + ∑_{a ≠ i} X_a / (X_i - X_a) (1 - P_{ia})` on polynomials;
* `corners p` : the rows from which a box can be removed; `content p r` : column minus row of the
  last box of the row `r`;
* `cornerComp i p r` : the component of `∂_i s_p` of the corner `r`, as the source defines it,
  `∏_{s ≠ r} (J_i - c_s) / (c_r - c_s)` applied to `∂_i s_p`;
* `planch p` : `S_p{δ_{k,1}} = f^p / |p|!`, by the formula of Frobenius
  `∏_{i<j} (l_i - l_j) / ∏_i l_i!`, `l_i = p_i + N - 1 - i`.
-/

open Finset MvPolynomial

namespace LGT.OneLink

variable {N : ℕ}

/-- The alternant `det (X_i ^ (p_j + N - 1 - j))`. -/
noncomputable def altPoly (p : Fin N → ℕ) : MvPolynomial (Fin N) ℂ :=
  Partition.alternant (Partition.shiftedPart p) X

open Classical in
/-- **The Schur polynomial** `s_p`: the polynomial with `det (X_i ^ (N-1-j)) s_p = det (X_i ^ (p_j +
N-1-j))`. -/
noncomputable def schurPoly (p : Fin N → ℕ) : MvPolynomial (Fin N) ℂ :=
  if h : ∃ S, altPoly 0 * S = altPoly p then h.choose else 0

/-- The exchange of two variables. -/
noncomputable def exch (i a : Fin N) : MvPolynomial (Fin N) ℂ →ₐ[ℂ] MvPolynomial (Fin N) ℂ :=
  rename (Equiv.swap i a)

theorem X_sub_X_dvd (i a : Fin N) (f : MvPolynomial (Fin N) ℂ) :
    (X i - X a : MvPolynomial (Fin N) ℂ) ∣ f - exch i a f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [exch]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p j hp =>
    have e : p * X j - exch i a (p * X j) =
        (p - exch i a p) * X j + exch i a p * (X j - exch i a (X j)) := by
      rw [map_mul]; ring
    rw [e]
    refine dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ?_ _)
    rw [exch, rename_X]
    rcases eq_or_ne j i with rfl | hi
    · rw [Equiv.swap_apply_left]
    · rcases eq_or_ne j a with rfl | ha
      · rw [Equiv.swap_apply_right]; exact ⟨-1, by ring⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hi ha, sub_self]; exact dvd_zero _

theorem X_sub_X_ne_zero {i a : Fin N} (h : a ≠ i) :
    (X i - X a : MvPolynomial (Fin N) ℂ) ≠ 0 :=
  sub_ne_zero.2 fun e ↦ h (X_injective e).symm

/-- The divided difference `(f - P_{ia} f) / (X_i - X_a)`, `a ≠ i`. -/
noncomputable def divDiff {i a : Fin N} (h : a ≠ i) :
    MvPolynomial (Fin N) ℂ →ₗ[ℂ] MvPolynomial (Fin N) ℂ where
  toFun f := (X_sub_X_dvd i a f).choose
  map_add' f g := by
    refine mul_left_cancel₀ (X_sub_X_ne_zero h) ?_
    rw [mul_add, ← (X_sub_X_dvd i a (f + g)).choose_spec, ← (X_sub_X_dvd i a f).choose_spec,
      ← (X_sub_X_dvd i a g).choose_spec, map_add]
    ring
  map_smul' r f := by
    refine mul_left_cancel₀ (X_sub_X_ne_zero h) ?_
    rw [← (X_sub_X_dvd i a (r • f)).choose_spec, RingHom.id_apply, mul_smul_comm,
      ← (X_sub_X_dvd i a f).choose_spec, map_smul, smul_sub]

theorem X_sub_X_mul_divDiff {i a : Fin N} (h : a ≠ i) (f : MvPolynomial (Fin N) ℂ) :
    (X i - X a) * divDiff h f = f - exch i a f :=
  (X_sub_X_dvd i a f).choose_spec.symm

/-- **The Cherednik operator** `J_i = X_i ∂_i + ∑_{a ≠ i} X_a / (X_i - X_a) (1 - P_{ia})`.

arXiv:2611.34829, Eq. `ced80` (TeX lines 235–250), prints
```
\mathcal J_X =
X_{ii}\frac{\partial}{\partial X_{ii}}
+\sum_{\substack{a=1\\a\ne i}}^N
\frac{X_{aa}}{X_{ii}-X_{aa}}
\left(I-P_{ia}^{(X)}\right),
```
where `P_{ia}^{(X)}` exchanges `X_{ii}` and `X_{aa}`.  Conventions differ between papers in the sign
and in `X_{aa}` against `X_{ii}` in the numerator. -/
noncomputable def cherednik (i : Fin N) : Module.End ℂ (MvPolynomial (Fin N) ℂ) :=
  LinearMap.mulLeft ℂ (X i) ∘ₗ (pderiv i).toLinearMap +
    ∑ a : {a // a ≠ i}, LinearMap.mulLeft ℂ (X a.1) ∘ₗ divDiff a.2

/-- The rows from which a box can be removed. -/
def corners (p : Fin N → ℕ) : Finset (Fin N) :=
  univ.filter fun r ↦ 0 < p r ∧ ∀ b, r < b → p b < p r

/-- Column minus row of the last box of the row `r`. -/
def content (p : Fin N → ℕ) (r : Fin N) : ℂ := (p r : ℂ) - 1 - (r : ℕ)

/-- The partition with a box removed from the row `r`. -/
def removeBox (p : Fin N → ℕ) (r : Fin N) : Fin N → ℕ := Function.update p r (p r - 1)

/-- **The component of `∂_i s_p` of the corner `r`**:
`∏_{s ≠ r} (J_i - c_s) / (c_r - c_s)` applied to `∂_i s_p`. -/
noncomputable def cornerComp (i : Fin N) (p : Fin N → ℕ) (r : Fin N) : MvPolynomial (Fin N) ℂ :=
  Polynomial.aeval (cherednik i) (∏ s ∈ (corners p).erase r,
    Polynomial.C (content p r - content p s)⁻¹ * (Polynomial.X - Polynomial.C (content p s)))
      (pderiv i (schurPoly p))

/-- `S_p{δ_{k,1}} = f^p / |p|!`. -/
noncomputable def planch (p : Fin N → ℕ) : ℂ :=
  ((Partition.hookFormula p / (∑ i, p i).factorial : ℝ) : ℂ)

/-- The partitions of `n` with at most `N` rows. -/
def partsOf (N n : ℕ) : Finset (Fin N → ℕ) :=
  (Finset.piAntidiag univ n).filter Antitone

/-- The part of the character expansion with `|p| = n`. -/
noncomputable def pairTerm (i j : Fin N) (x y : Fin N → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ partsOf N n, ∑ r ∈ corners p,
    planch p ^ 2 / (eval 1 (schurPoly p) * planch (removeBox p r)) *
      (eval x (cornerComp i p r) * eval y (cornerComp j p r))

end LGT.OneLink
