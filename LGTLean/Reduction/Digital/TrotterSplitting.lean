/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.TrotterLocal

/-!
# Trotter errors of the splitting into magnetic, electric, mass and gauge–matter parts

The digital simulation of a lattice gauge theory with fermionic matter splits the Hamiltonian as
`H_LGT = H_B + H_E + H_M + Σ_i H_{GM,i}`, the gauge–matter part divided into classes of hops that
are applied together. This file contains the product-formula arithmetic, for any Hermitian
matrices `H_B, H_E, H_M` and `H_{GM,1}, …, H_{GM,q}` with `H_M` commuting with `H_B` and `H_E`
and `H_B` with every `H_{GM,i}`: the totals `firstordertrott` and `secondordertrott` obtained by
substituting the commutator bounds of the appendix, with `q = 2d`.

**Local fix (firstordertrott and secondordertrott):** the formalized totals differ from the
printed ones of arXiv:1804.02082 in the constant `(2d - 1)/2` in place of `(2d - 1)/4`
(line 571), in the sums over the gauge–matter groups of `‖[H_E, H_{GM,i}]‖` and
`‖[H_M, H_{GM,i}]‖` in place of the commutators with the whole `H_{GM}` (lines 570, 1136 and
1143), and in the nested commutators `[[H_B, H_E], H_{GM}]` and `[[H_E, H_{GM}], H_M]`, which the
second-order formula contains and the source omits (lines 579–586 and 1159–1164). Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`: the splitting `Trott`
(line 560) with the classes of line 401, the formulas `Firstorder`, `ZweiteOrdnung` and
`Secondorder` (lines 536–555), the totals `firstordertrott` (lines 567–573) and
`secondordertrott` (lines 579–586), and Appendix `App:error` (lines 1099–1182).

## Main definitions

* `ProductFormula.splitParts` — the family `H_B, H_E, H_M, H_{GM,1}, …, H_{GM,q}`.
* `ProductFormula.splitGroup` — the part of a plaquette, a link, a vertex or a bond.

## Main results

* `ProductFormula.norm_exp_sub_trotter_lgt_le_of_appendix` — `firstordertrott`, corrected.
* `ProductFormula.norm_exp_sub_symmetricTrotter_lgt_le_of_appendix` — `secondordertrott`, with
  the two omitted nested commutators.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace ProductFormula

/-! ### Counting later positions -/

section Later

/-- `Σ_k #{j | k < j} = q(q - 1)/2` over the `q` classes: the pairs of gauge–matter groups of
arXiv:1804.02082, line 1120. -/
theorem sum_card_lt (q : ℕ) :
    ∑ k : Fin q, ((Finset.univ.filter fun j ↦ k < j).card : ℝ) = q * (q - 1) / 2 := by
  simp only [Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ((q - 1 - i : ℕ) : ℝ)) q,
    Finset.sum_range_reflect (fun i ↦ (i : ℝ)) q]
  induction q with
  | zero => simp
  | succ q ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- The squares of the numbers of later classes add up to `q (q - 1) (2q - 1)/6`.
The sum `Σ_x x²` of arXiv:1804.02082, line 1180. -/
theorem sum_card_lt_sq (q : ℕ) :
    ∑ k : Fin q, ((Finset.univ.filter fun j ↦ k < j).card : ℝ) ^ 2 =
      q * (q - 1) * (2 * q - 1) / 6 := by
  simp only [Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ((q - 1 - i : ℕ) : ℝ) ^ 2) q,
    Finset.sum_range_reflect (fun i ↦ (i : ℝ) ^ 2) q]
  induction q with
  | zero => simp
  | succ q ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- `∑_i ∑_{j > i} ‖[G_i, G_j]‖ ≤ γ q(q - 1)/2` if every `‖[G_i, G_j]‖` is at most `γ`. -/
theorem sum_sum_norm_lie_le {R : Type*} [NormedRing R] {q : ℕ} (A : Fin q → R) {γ : ℝ}
    (hγ : ∀ i j, ‖⁅A i, A j⁆‖ ≤ γ) :
    ∑ i, ∑ j with i < j, ‖⁅A i, A j⁆‖ ≤ γ * (q * (q - 1) / 2) := by
  rw [← sum_card_lt, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ (Finset.sum_le_card_nsmul _ _ _ fun j _ ↦ hγ i j).trans_eq ?_
  rw [nsmul_eq_mul, mul_comm]

/-- The nested commutators of a family against the sums of its later members:
`∑_i (‖[[G_i, R_i], R_i]‖ + ½ ‖[[G_i, R_i], G_i]‖) ≤ γ ((q - 1) q (2q - 1)/6 + (q - 1) q/4)`,
`R_i = ∑_{j > i} G_j`, if every `‖[[G_i, G_j], G_l]‖` is at most `γ`. -/
theorem sum_norm_lie_lie_le {R : Type*} [NormedRing R] {q : ℕ} (A : Fin q → R) {γ : ℝ}
    (hγ : ∀ i j l, ‖⁅⁅A i, A j⁆, A l⁆‖ ≤ γ) :
    ∑ i, (‖⁅⁅A i, ∑ j with i < j, A j⁆, ∑ j with i < j, A j⁆‖ +
        ‖⁅⁅A i, ∑ j with i < j, A j⁆, A i⁆‖ / 2) ≤
      γ * ((q - 1) * q * (2 * q - 1) / 6 + (q - 1) * q / 4) := by
  have e : ((q : ℝ) - 1) * q * (2 * q - 1) / 6 + (q - 1) * q / 4 =
      ∑ i : Fin q, (((Finset.univ.filter fun j ↦ i < j).card : ℝ) ^ 2 +
        ((Finset.univ.filter fun j ↦ i < j).card : ℝ) / 2) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, sum_card_lt, sum_card_lt_sq]; ring
  rw [e, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set s := Finset.univ.filter fun j ↦ i < j
  have h : ∀ l, ‖⁅⁅A i, ∑ j ∈ s, A j⁆, A l⁆‖ ≤ s.card * γ := fun l ↦ by
    rw [lie_finset_sum, finset_sum_lie, ← nsmul_eq_mul]
    exact norm_sum_le_of_le _ (fun j _ ↦ hγ i j l) |>.trans_eq (Finset.sum_const _)
  have h1 : ‖⁅⁅A i, ∑ j ∈ s, A j⁆, ∑ l ∈ s, A l⁆‖ ≤ s.card * (s.card * γ) := by
    rw [lie_finset_sum, ← nsmul_eq_mul]
    exact norm_sum_le_of_le _ (fun l _ ↦ h l) |>.trans_eq (Finset.sum_const _)
  have h2 := h i
  linarith

end Later

/-! ### The parts of the splitting -/

section Parts

variable {q : ℕ}

/-- **The parts `H_B, H_E, H_M, H_{GM,1}, …, H_{GM,q}`** of the splitting
`H_B + H_E + H_M + Σ_i H_{GM,i}` in the order of the appendix of arXiv:1804.02082 (`Trott`,
line 560, and lines 1154–1182). -/
def splitParts {A : Type*} (HB HE HM : A) (HG : Fin q → A) : Fin (q + 3) → A :=
  Fin.cons HB (Fin.cons HE (Fin.cons HM HG))

theorem sum_splitParts {A : Type*} [AddCommMonoid A] (HB HE HM : A) (HG : Fin q → A) :
    ∑ k, splitParts HB HE HM HG k = HB + HE + HM + ∑ i, HG i := by
  simp only [splitParts, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_assoc]

variable {n : Type*} [Fintype n] [DecidableEq n] (HB HE HM : Matrix n n ℂ)
  (HG : Fin q → Matrix n n ℂ)

/-- **The first-order formula of the splitting**, its factors written out. arXiv:1804.02082,
lines 532–534 and 560. -/
theorem trotter_splitParts (t : ℝ) (N : ℕ) :
    trotter (splitParts HB HE HM HG) t N =
      (exp ((-Complex.I * (t / N : ℝ)) • HB) * exp ((-Complex.I * (t / N : ℝ)) • HE) *
        exp ((-Complex.I * (t / N : ℝ)) • HM) *
          (List.ofFn fun i ↦ exp ((-Complex.I * (t / N : ℝ)) • HG i)).prod) ^ N := by
  simp only [trotter, splitParts, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.prod_cons,
    mul_assoc]

/-- **The second-order formula of the splitting**, its factors written out. arXiv:1804.02082,
`ZweiteOrdnung` (lines 543–548) and line 560. -/
theorem symmetricTrotter_splitParts (t : ℝ) (N : ℕ) :
    symmetricTrotter (splitParts HB HE HM HG) t N =
      (exp ((-Complex.I * (t / (2 * N) : ℝ)) • HB) *
        exp ((-Complex.I * (t / (2 * N) : ℝ)) • HE) *
          exp ((-Complex.I * (t / (2 * N) : ℝ)) • HM) *
            (List.ofFn fun i ↦ exp ((-Complex.I * (t / (2 * N) : ℝ)) • HG i)).prod *
        ((List.ofFn fun i ↦ exp ((-Complex.I * (t / (2 * N) : ℝ)) • HG i)).reverse.prod *
          exp ((-Complex.I * (t / (2 * N) : ℝ)) • HM) *
            exp ((-Complex.I * (t / (2 * N) : ℝ)) • HE) *
              exp ((-Complex.I * (t / (2 * N) : ℝ)) • HB))) ^ N := by
  simp only [symmetricTrotter, splitParts, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
    List.prod_cons, List.reverse_cons, List.prod_append, List.prod_nil, mul_one, mul_assoc]

variable {HB HE HM HG}

omit [Fintype n] [DecidableEq n] in
/-- The parts are Hermitian when each of them is. -/
theorem isHermitian_splitParts (hB : HB.IsHermitian) (hE : HE.IsHermitian) (hM : HM.IsHermitian)
    (hG : ∀ i, (HG i).IsHermitian) (k : Fin (q + 3)) : (splitParts HB HE HM HG k).IsHermitian :=
  Fin.cases hB (Fin.cases hE (Fin.cases hM hG)) k

/-! ### The totals of the source -/

/-- **`firstordertrott` from the commutator bounds of the appendix, corrected.** On a lattice
in `d` dimensions with `2d` gauge–matter groups, the bounds of arXiv:1804.02082, Appendix
`App:error` (lines 1120, 1136, 1143 and 1150), with `lB, lE, lGM` for `λ_B, λ_E, λ_{GM}`, `m`
for `M`, `F` for `max_j |f(j)|`, `dU` for `d_U` and `Nl` for `𝒩_links`, give
`‖𝒰(t) - 𝒰_N(t)‖ ≤ t² d_U 𝒩_links/N (λ_B λ_E 4(d - 1) F + λ_{GM} λ_E F + M λ_{GM} +
λ_{GM}² (2d - 1)/2)`.

**Local fix (firstordertrott constant):** the source prints `λ_{GM}² (2d - 1)/4` (line 571);
the `d(2d - 1)` pairs of gauge–matter groups with the bound `λ_{GM}² (𝒩_links/d) d_U` of
line 1120 give `(2d - 1)/2`. The bounds on `[H_E, H_{GM}]` and `[H_M, H_{GM}]` are hypotheses on
the sums over the groups, which the first-order formula needs; the bound of line 1136 holds for
each group with `𝒩_links/(2d)` in place of `𝒩_links`. Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`. -/
theorem norm_exp_sub_trotter_lgt_le_of_appendix {d : ℕ} (hd : 0 < d) (HB HE HM : Matrix n n ℂ)
    (HG : Fin (2 * d) → Matrix n n ℂ)
    (hB : HB.IsHermitian) (hE : HE.IsHermitian) (hM : HM.IsHermitian)
    (hG : ∀ i, (HG i).IsHermitian) (hBM : Commute HB HM) (hEM : Commute HE HM)
    (hBG : ∀ i, Commute HB (HG i)) {lB lE lGM m F dU Nl : ℝ}
    (h₁ : ‖⁅HB, HE⁆‖ ≤ lB * lE * Nl * (8 * (d - 1)) * F * dU)
    (h₂ : ∑ i, ‖⁅HE, HG i⁆‖ ≤ Nl * lGM * lE * F * 2 * dU)
    (h₃ : ∑ i, ‖⁅HM, HG i⁆‖ ≤ 2 * m * lGM * Nl * dU)
    (h₄ : ∀ i j, ‖⁅HG i, HG j⁆‖ ≤ lGM ^ 2 * (Nl / d) * dU) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • (HB + HE + HM + ∑ i, HG i)) - trotter (splitParts HB HE HM HG) t N‖ ≤
      t ^ 2 * dU * Nl / N * (lB * lE * (4 * (d - 1)) * F + lGM * lE * F + m * lGM +
        lGM ^ 2 * ((2 * d - 1) / 2)) := by
  have h := norm_exp_sub_trotter_le _ (isHermitian_splitParts hB hE hM hG) t hN
  rw [sum_splitParts] at h
  simp only [splitParts, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ, sum_filter_zero_lt,
    sum_filter_succ_lt, ← Ring.lie_def, hBM.lie_eq, hEM.lie_eq, fun i ↦ (hBG i).lie_eq,
    norm_zero, Finset.sum_const_zero, zero_add, add_zero] at h
  have h₅ := sum_sum_norm_lie_le HG h₄
  have hc : 0 ≤ t ^ 2 / (2 * N) := by positivity
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add h₁ (add_le_add h₂ (add_le_add h₃ h₅)))
    hc).trans_eq ?_)
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  push_cast
  field_simp
  ring

/-- **`secondordertrott` from the nested commutator bounds of the appendix.** With the bounds of
arXiv:1804.02082, Appendix `App:error` (lines 1159–1164 and 1171), in the notation of
`norm_exp_sub_trotter_lgt_le_of_appendix`, the second-order error is at most the right side of
`secondordertrott` (lines 579–586), with `|t|³` in place of `t³`, plus
`|t|³/(12N²) (a + b)`, where `a` and `b` bound `‖[[H_B, H_E], H_{GM}]‖` and
`‖[[H_E, H_{GM}], H_M]‖`. These two nested commutators occur in the second-order formula for the
order `H_B, H_E, H_M, H_{GM,i}` and are missing from the source; the arithmetic of
`secondordertrott` is otherwise exact. Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`. -/
theorem norm_exp_sub_symmetricTrotter_lgt_le_of_appendix {d : ℕ} (hd : 0 < d)
    (HB HE HM : Matrix n n ℂ) (HG : Fin (2 * d) → Matrix n n ℂ)
    (hB : HB.IsHermitian) (hE : HE.IsHermitian) (hM : HM.IsHermitian)
    (hG : ∀ i, (HG i).IsHermitian) (hBM : Commute HB HM) (hEM : Commute HE HM)
    (hBG : ∀ i, Commute HB (HG i)) {lB lE lGM m F dU Nl a b : ℝ}
    (h₁ : ‖⁅⁅HB, HE⁆, HE⁆‖ ≤ lE ^ 2 * lB * F ^ 2 * Nl * (64 * (d - 1)) * dU)
    (h₂ : ‖⁅⁅HB, HE⁆, HB⁆‖ ≤ lE * lB ^ 2 * F * Nl * (64 * (d - 1) ^ 2) * dU ^ 2)
    (h₃ : ‖⁅⁅HB, HE⁆, ∑ i, HG i⁆‖ ≤ a)
    (h₄ : ‖⁅⁅HE, ∑ i, HG i⁆, ∑ i, HG i⁆‖ ≤
      lGM ^ 2 * lE * F * Nl * (2 * (2 * d - 1) + 1) * 4 * dU ^ 2)
    (h₅ : ‖⁅⁅HE, ∑ i, HG i⁆, HE⁆‖ ≤ lGM * lE ^ 2 * F ^ 2 * Nl * 4 * dU)
    (h₆ : ‖⁅⁅HE, ∑ i, HG i⁆, HM⁆‖ ≤ b)
    (h₇ : ‖⁅⁅HM, ∑ i, HG i⁆, ∑ i, HG i⁆‖ ≤ lGM ^ 2 * m * Nl * (8 * d) * dU)
    (h₈ : ‖⁅⁅HM, ∑ i, HG i⁆, HM⁆‖ ≤ 4 * lGM * m ^ 2 * Nl * dU)
    (hγ : ∀ i j l, ‖⁅⁅HG i, HG j⁆, HG l⁆‖ ≤ lGM ^ 3 * (Nl / d) * 2 * dU) (t : ℝ) {N : ℕ}
    (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • (HB + HE + HM + ∑ i, HG i)) -
        symmetricTrotter (splitParts HB HE HM HG) t N‖ ≤
      |t| ^ 3 * Nl * dU / (6 * N ^ 2) *
          (16 * lE * lB * F * (d - 1) * (2 * lE * F + lB * dU * (d - 1)) +
            lGM * lE * F * (2 * lGM * dU * (2 * (2 * d - 1) + 1) + lE * F) +
            lGM * m * (4 * d * lGM + m) + lGM ^ 3 * (2 * d - 1) * ((4 * d - 1) / 3 + 1 / 2)) +
        |t| ^ 3 / (12 * N ^ 2) * (a + b) := by
  have h := norm_exp_sub_symmetricTrotter_le _ (isHermitian_splitParts hB hE hM hG) t hN
  rw [sum_splitParts] at h
  simp only [splitParts, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ, sum_filter_zero_lt,
    sum_filter_succ_lt, ← Ring.lie_def] at h
  set G := ∑ i, HG i
  have hBG' : Commute HB G := Commute.sum_right _ _ _ fun i _ ↦ hBG i
  have hMC : Commute HM ⁅HB, HE⁆ := by
    rw [Ring.lie_def]
    exact (hBM.symm.mul_right hEM.symm).sub_right (hEM.symm.mul_right hBM.symm)
  have hadd : ∀ x y z : Matrix n n ℂ, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := fun x y z ↦ by
    simp only [Ring.lie_def]; noncomm_ring
  simp only [hadd, hBM.lie_eq, hBG'.lie_eq, hMC.symm.lie_eq, hEM.lie_eq, add_zero, zero_add] at h
  have k₁ := (norm_add_le (⁅⁅HB, HE⁆, HE⁆) (⁅⁅HB, HE⁆, G⁆)).trans (add_le_add h₁ h₃)
  have k₂ := (norm_add_le (⁅⁅HE, G⁆, HM⁆) (⁅⁅HE, G⁆, G⁆)).trans (add_le_add h₆ h₄)
  have k₃ := sum_norm_lie_lie_le HG hγ
  have hc : 0 ≤ |t| ^ 3 / (12 * N ^ 2) := by positivity
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add k₁
    (div_le_div_of_nonneg_right h₂ zero_le_two)) (add_le_add (add_le_add k₂
    (div_le_div_of_nonneg_right h₅ zero_le_two)) (add_le_add (add_le_add h₇
    (div_le_div_of_nonneg_right h₈ zero_le_two)) k₃))) hc).trans_eq ?_)
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  push_cast
  field_simp
  ring

end Parts

/-! ### The local terms of the splitting -/

/-- **The part of a local term.** The local terms of the splitting `H_B + H_E + H_M + Σ_i H_{GM,i}`
are indexed by `P ⊕ E ⊕ V ⊕ L`: the plaquettes, the links, the vertices and the bonds, a bond `l`
belonging to `H_{GM, cls l}`. The parts are numbered as in `splitParts` (arXiv:1804.02082,
lines 1154–1182). -/
def splitGroup {P E V L : Type*} {q : ℕ} (cls : L → Fin q) : P ⊕ E ⊕ V ⊕ L → Fin (q + 3)
  | .inl _ => 0
  | .inr (.inl _) => (0 : Fin (q + 2)).succ
  | .inr (.inr (.inl _)) => (0 : Fin (q + 1)).succ.succ
  | .inr (.inr (.inr l)) => (cls l).succ.succ.succ

/-- **The sums over the parts**: for local terms `fB p`, `fE e`, `fM v` and `fG l`, the terms of
each part add up to that part. -/
theorem sum_filter_splitGroup {P E V L A : Type*} [Fintype P] [Fintype E] [Fintype V] [Fintype L]
    [AddCommMonoid A] {q : ℕ} (cls : L → Fin q) (f : P ⊕ E ⊕ V ⊕ L → A) :
    (fun k ↦ ∑ a with splitGroup cls a = k, f a) =
      splitParts (∑ p, f (.inl p)) (∑ e, f (.inr (.inl e))) (∑ v, f (.inr (.inr (.inl v))))
        fun i ↦ ∑ l with cls l = i, f (.inr (.inr (.inr l))) := by
  have e₀ : ∀ {r : ℕ} (x : Fin r), ((0 : Fin (r + 1)) = x.succ) ↔ False :=
    fun x ↦ iff_false_intro (Fin.succ_ne_zero x).symm
  funext k
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  refine Fin.cases ?_ (fun k ↦ Fin.cases ?_ (fun k ↦ Fin.cases ?_ (fun i ↦ ?_) k) k) k <;>
    simp only [splitGroup, splitParts, Fin.succ_inj, Fin.succ_ne_zero, e₀, ↓reduceIte,
      Finset.sum_const_zero, zero_add, add_zero, Fin.cons_zero, Fin.cons_succ, Finset.sum_filter]

end ProductFormula
