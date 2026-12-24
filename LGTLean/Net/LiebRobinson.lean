/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# A Lieb–Robinson bound in which the on-site terms do not enter

Let `𝒜` be a C*-algebra, such as the bounded operators on a Hilbert space, and
`H = D + Σ_k h_k` a sum of finitely many self-adjoint elements. `D` collects the terms on single
sites, which may have a large norm. All that is asked of it is that its evolution
`h_j ↦ e^{isD} h_j e^{-isD}` does not spoil the locality of the `h_j`: outside a set `N(j)` of
neighbours of `j`, every `h_k` commutes with `e^{isD} h_j e^{-isD}` for all `s`.

Let `B ∈ 𝒜` and let `ρ` be a function of the labels, the distance from `B`, with
`ρ(j) ≤ ρ(k) + 1` for `k ∈ N(j)`, such that `B` commutes with `e^{isD} h_j e^{-isD}` whenever
`ρ(j) ≥ 1`. If `Σ_{k ∈ N(j)} ‖h_k‖ ≤ v` for every `j`, then for all times

`‖[h_j, e^{itH} B e^{-itH}]‖ ≤ 2 ‖h_j‖ ‖B‖ (2 v |t|)^{ρ(j)} / ρ(j)!`

(`ManyBody.norm_lie_conjEvolution_le`), and the same for any element `A` in place of `h_j`
(`ManyBody.norm_lie_conjEvolution_le_of_near`). The norm of `D` does not enter. In a lattice gauge
theory `D` is the electric energy and the mass term, whose norm grows with the truncation of the
links, and the speed of propagation is that of the magnetic and hopping terms only.

The proof removes the terms `R = Σ_{k ∈ N} h_k` near `A` from `H`. The evolution under `H - R`
moves `A` as `D` does, and the difference of the two evolutions of `B` is
`∫₀ᵗ ‖[R, e^{isH} B e^{-isH}]‖ ds`, a sum of the same commutators for the neighbours. The removal
of the on-site terms by the interaction picture is standard; the bound for finite systems without
it is in QICLean, `QICLean/ManyBody/Dynamics/GraphPropagation.lean`.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `ManyBody.conjEvolution` — the evolution `A ↦ e^{itH} A e^{-itH}`.

## Main results

* `ManyBody.conjEvolution_add_eq` — terms that commute with the evolved element do not act on it.
* `ManyBody.norm_lie_conjEvolution_le_add` — one step of the recursion.
* `ManyBody.norm_lie_conjEvolution_le` — **the Lieb–Robinson bound**.
-/

open Set
open scoped Topology

noncomputable section

namespace ManyBody

variable {𝒜 : Type*} [CStarAlgebra 𝒜]

/-! ### The evolution -/

/-- The evolution `e^{itH} A e^{-itH}` in a C*-algebra. -/
def conjEvolution (H : 𝒜) (t : ℝ) (A : 𝒜) : 𝒜 :=
  NormedSpace.exp ((t : ℂ) • (Complex.I • H)) * A * NormedSpace.exp ((-t : ℂ) • (Complex.I • H))

variable {H : 𝒜}

theorem conjEvolution_neg (H : 𝒜) (t : ℝ) (A : 𝒜) :
    conjEvolution H (-t) A = conjEvolution (-H) t A := by
  simp [conjEvolution]

theorem conjEvolution_zero (H A : 𝒜) : conjEvolution H 0 A = A := by
  simp [conjEvolution]

theorem exp_mul_exp_neg (H : 𝒜) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • (Complex.I • H)) * NormedSpace.exp ((-t : ℂ) • (Complex.I • H)) =
      1 := by
  let : NormedAlgebra ℚ 𝒜 := .restrictScalars ℚ ℂ _
  rw [← NormedSpace.exp_add_of_commute ((Commute.refl _).smul_left _ |>.smul_right _),
    ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

theorem exp_neg_mul_exp (H : 𝒜) (t : ℝ) :
    NormedSpace.exp ((-t : ℂ) • (Complex.I • H)) * NormedSpace.exp ((t : ℂ) • (Complex.I • H)) =
      1 := by
  have h := exp_mul_exp_neg H (-t)
  rwa [Complex.ofReal_neg, neg_neg] at h

theorem conjEvolution_conjEvolution_neg (H : 𝒜) (t : ℝ) (A : 𝒜) :
    conjEvolution H t (conjEvolution H (-t) A) = A := by
  have h := exp_mul_exp_neg H t
  rw [conjEvolution, conjEvolution, Complex.ofReal_neg, neg_neg]
  calc _ = (NormedSpace.exp ((t : ℂ) • (Complex.I • H)) *
        NormedSpace.exp ((-t : ℂ) • (Complex.I • H))) * A *
        (NormedSpace.exp ((t : ℂ) • (Complex.I • H)) *
        NormedSpace.exp ((-t : ℂ) • (Complex.I • H))) := by simp only [mul_assoc]
    _ = A := by rw [h, one_mul, mul_one]

theorem conjEvolution_mul (H : 𝒜) (t : ℝ) (A B : 𝒜) :
    conjEvolution H t (A * B) = conjEvolution H t A * conjEvolution H t B := by
  have h := exp_neg_mul_exp H t
  rw [conjEvolution, conjEvolution, conjEvolution]
  calc _ = NormedSpace.exp ((t : ℂ) • (Complex.I • H)) * A * 1 * B *
        NormedSpace.exp ((-t : ℂ) • (Complex.I • H)) := by simp only [mul_assoc, one_mul]
    _ = _ := by rw [← h]; simp only [mul_assoc]

theorem conjEvolution_sub (H : 𝒜) (t : ℝ) (A B : 𝒜) :
    conjEvolution H t (A - B) = conjEvolution H t A - conjEvolution H t B := by
  simp only [conjEvolution, mul_sub, sub_mul]

theorem conjEvolution_lie (H : 𝒜) (t : ℝ) (A B : 𝒜) :
    conjEvolution H t ⁅A, B⁆ = ⁅conjEvolution H t A, conjEvolution H t B⁆ := by
  rw [Ring.lie_def, Ring.lie_def, conjEvolution_sub, conjEvolution_mul, conjEvolution_mul]

theorem exp_mem_unitary (hH : IsSelfAdjoint H) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • (Complex.I • H)) ∈ unitary 𝒜 := by
  have h : (t : ℂ) • (Complex.I • H) ∈ skewAdjoint 𝒜 := by
    rw [skewAdjoint.mem_iff, star_smul, star_smul, hH.star_eq, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, neg_smul, smul_neg]
  let : NormedAlgebra ℚ 𝒜 := .restrictScalars ℚ ℂ _
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint h

theorem norm_conjEvolution (hH : IsSelfAdjoint H) (t : ℝ) (A : 𝒜) :
    ‖conjEvolution H t A‖ = ‖A‖ := by
  have h := exp_mem_unitary hH (-t)
  rw [Complex.ofReal_neg] at h
  rw [conjEvolution, CStarRing.norm_mul_mem_unitary _ h,
    CStarRing.norm_mem_unitary_mul _ (exp_mem_unitary hH t)]

/-- The derivative of `e^{isH} X(s) e^{-isH}`. -/
theorem hasDerivAt_conjEvolution (H : 𝒜) {X : ℝ → 𝒜} {X' : 𝒜} {s : ℝ} (hX : HasDerivAt X X' s) :
    HasDerivAt (fun s ↦ conjEvolution H s (X s))
      (conjEvolution H s (Complex.I • ⁅H, X s⁆ + X')) s := by
  have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s : ℂ) • (Complex.I • H)))
      (NormedSpace.exp ((s : ℂ) • (Complex.I • H)) * (Complex.I • H)) s := by
    simpa [Function.comp_def] using (hasDerivAt_exp_smul_const (𝕂 := ℂ) (Complex.I • H)
      (s : ℂ)).scomp s (Complex.ofRealCLM.hasDerivAt (x := s))
  have h2 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s : ℂ) • (Complex.I • H)))
      (-((Complex.I • H) * NormedSpace.exp ((-s : ℂ) • (Complex.I • H)))) s := by
    have h3 := (hasDerivAt_exp_smul_const' (𝕂 := ℂ) (Complex.I • H) (-s : ℂ)).scomp s
      ((Complex.ofRealCLM.hasDerivAt (x := s)).neg)
    simpa [Function.comp_def] using h3
  refine ((h1.mul hX).mul h2).congr_deriv ?_
  rw [conjEvolution, Ring.lie_def]
  simp only [Pi.mul_apply, mul_add, add_mul, mul_sub, sub_mul, smul_sub, mul_neg, mul_smul_comm,
    smul_mul_assoc, mul_assoc]
  abel

/-- The evolution of a fixed element. -/
theorem hasDerivAt_conjEvolution_const (H A : 𝒜) (s : ℝ) :
    HasDerivAt (fun s ↦ conjEvolution H s A) (Complex.I • ⁅H, conjEvolution H s A⁆) s := by
  refine (hasDerivAt_conjEvolution H (hasDerivAt_const s A)).congr_deriv ?_
  have h : conjEvolution H s H = H := by
    have hc : Commute (NormedSpace.exp ((s : ℂ) • (Complex.I • H))) H :=
      (((Commute.refl H).smul_left Complex.I).smul_left (s : ℂ)).exp_left
    rw [conjEvolution, hc.eq, mul_assoc, exp_mul_exp_neg, mul_one]
  have h1 : ⁅H, conjEvolution H s A⁆ = conjEvolution H s ⁅H, A⁆ := by rw [conjEvolution_lie, h]
  rw [add_zero, h1]
  simp only [conjEvolution, mul_smul_comm, smul_mul_assoc]

/-- **Terms that commute with the evolved element do not act on it**: if `R` commutes with
`e^{isD} A e^{-isD}` for all `s`, then `A` evolves under `D + R` as under `D`. -/
theorem conjEvolution_add_eq {D R A : 𝒜} (h : ∀ s : ℝ, Commute R (conjEvolution D s A)) (t : ℝ) :
    conjEvolution (D + R) t A = conjEvolution D t A := by
  have hderiv : ∀ s, HasDerivAt
      (fun s ↦ conjEvolution (-(D + R)) s (conjEvolution D s A)) 0 s := fun s ↦ by
    refine (hasDerivAt_conjEvolution (-(D + R)) (hasDerivAt_conjEvolution_const D A s)).congr_deriv
      ?_
    have h1 : ⁅-(D + R), conjEvolution D s A⁆ = -⁅D, conjEvolution D s A⁆ := by
      have h2 := (h s).eq
      rw [Ring.lie_def, Ring.lie_def, neg_mul, mul_neg, add_mul, mul_add, h2]
      abel
    rw [h1, smul_neg, neg_add_cancel, conjEvolution, mul_zero, zero_mul]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0
  simp only [conjEvolution_zero] at hconst
  have h2 := congrArg (conjEvolution (D + R) t) hconst
  rwa [← conjEvolution_neg, conjEvolution_conjEvolution_neg, eq_comm] at h2

/-! ### The recursion -/

/-- **One step of the recursion.** Let `H = (D + R') + R`, `R'` commuting with the evolution of `A`
under `D`. If `‖[R, e^{isH} B e^{-isH}]‖ ≤ φ'(s)` for `0 ≤ s ≤ t`, then
`‖[A, e^{itH} B e^{-itH}]‖ ≤ ‖[e^{-itD} A e^{itD}, B]‖ + 2 ‖A‖ (φ(t) - φ(0))`. -/
theorem norm_lie_conjEvolution_le_add {D R R' A B : 𝒜} (hDR : IsSelfAdjoint (D + R'))
    (hA : ∀ s : ℝ, Commute R' (conjEvolution D s A)) {φ φ' : ℝ → ℝ}
    (hφ : ∀ s, HasDerivAt φ (φ' s) s) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Set.Icc 0 t, ‖⁅R, conjEvolution (D + R' + R) s B⁆‖ ≤ φ' s) :
    ‖⁅A, conjEvolution (D + R' + R) t B⁆‖ ≤
      ‖⁅conjEvolution D (-t) A, B⁆‖ + 2 * ‖A‖ * (φ t - φ 0) := by
  set G := D + R' with hG
  -- the evolution of `B`, taken back by the terms far from `A`
  set Y : ℝ → 𝒜 := fun s ↦ conjEvolution (-G) s (conjEvolution (G + R) s B) with hY
  have hderiv : ∀ s, HasDerivAt Y
      (conjEvolution (-G) s (Complex.I • ⁅R, conjEvolution (G + R) s B⁆)) s := fun s ↦ by
    refine (hasDerivAt_conjEvolution (-G) (hasDerivAt_conjEvolution_const (G + R) B s)).congr_deriv
      ?_
    congr 1
    rw [Ring.lie_def, Ring.lie_def, Ring.lie_def, ← smul_add]
    congr 1
    noncomm_ring
  have hYt : ‖Y t - B‖ ≤ φ t - φ 0 := by
    have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := t)
      (f := fun s ↦ Y s - B) (B := fun s ↦ φ s - φ 0) (B' := φ')
      (fun s _ ↦ ((hderiv s).sub_const B).continuousAt.continuousWithinAt)
      (fun s _ ↦ ((hderiv s).sub_const B).hasDerivWithinAt) (by simp [hY, conjEvolution_zero])
      (fun s ↦ (hφ s).sub_const _) (fun s hs ↦ by
        rw [norm_conjEvolution hDR.neg, norm_smul, Complex.norm_I, one_mul]
        exact h s ⟨hs.1, hs.2.le⟩)
    exact h1 ⟨ht, le_rfl⟩
  have hback : ⁅A, conjEvolution (G + R) t B⁆ =
      conjEvolution G t ⁅conjEvolution D (-t) A, Y t⁆ := by
    have h1 : conjEvolution D (-t) A = conjEvolution G (-t) A :=
      (conjEvolution_add_eq hA (-t)).symm
    rw [conjEvolution_lie, h1, conjEvolution_conjEvolution_neg, hY]
    simp only
    rw [← conjEvolution_neg, conjEvolution_conjEvolution_neg]
  have hD : ‖conjEvolution D (-t) A‖ = ‖A‖ := by
    rw [← conjEvolution_add_eq hA (-t), norm_conjEvolution hDR]
  rw [hback, norm_conjEvolution hDR]
  calc ‖⁅conjEvolution D (-t) A, Y t⁆‖
      = ‖⁅conjEvolution D (-t) A, B⁆ + ⁅conjEvolution D (-t) A, Y t - B⁆‖ := by
        congr 1
        simp only [Ring.lie_def]
        noncomm_ring
    _ ≤ ‖⁅conjEvolution D (-t) A, B⁆‖ + 2 * ‖conjEvolution D (-t) A‖ * ‖Y t - B‖ := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [Ring.lie_def]
        refine (norm_sub_le _ _).trans ?_
        have h1 := norm_mul_le (conjEvolution D (-t) A) (Y t - B)
        have h2 := norm_mul_le (Y t - B) (conjEvolution D (-t) A)
        linarith
    _ ≤ _ := by
        rw [hD]
        have := mul_le_mul_of_nonneg_left hYt (by positivity : 0 ≤ 2 * ‖A‖)
        linarith

/-! ### The bound -/

variable {K : Type*} [Fintype K] {D B : 𝒜} {h : K → 𝒜} {N : K → Finset K}
  {ρ : K → ℕ} {v : ℝ}

/-- The derivative of `C (2v)^n s^{n+1} / (n+1)!`. -/
private theorem hasDerivAt_pow_div (C v : ℝ) (n : ℕ) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ C * ((2 * v) ^ n * s ^ (n + 1) / (n + 1).factorial))
      (C * ((2 * v * s) ^ n / n.factorial)) s := by
  refine ((((hasDerivAt_pow (n + 1) s).const_mul ((2 * v) ^ n)).div_const _).const_mul
    C).congr_deriv ?_
  rw [Nat.factorial_succ]
  have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (n.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- One step of the induction, for an element `A` with the neighbours `S`. -/
private theorem step (hD : IsSelfAdjoint D) (hh : ∀ k, IsSelfAdjoint (h k)) {A : 𝒜}
    {S : Finset K} (hA : ∀ k ∉ S, ∀ s : ℝ, Commute (h k) (conjEvolution D s A))
    (hAB : ∀ s : ℝ, Commute (conjEvolution D s A) B) (hv : ∑ k ∈ S, ‖h k‖ ≤ v) {n : ℕ} {t : ℝ}
    (ht : 0 ≤ t)
    (ih : ∀ k ∈ S, ∀ s, 0 ≤ s → ‖⁅h k, conjEvolution (D + ∑ k, h k) s B⁆‖ ≤
      2 * ‖h k‖ * ‖B‖ * ((2 * v * s) ^ n / n.factorial)) :
    ‖⁅A, conjEvolution (D + ∑ k, h k) t B⁆‖ ≤
      2 * ‖A‖ * ‖B‖ * ((2 * v * t) ^ (n + 1) / (n + 1).factorial) := by
  classical
  have hsum : D + ∑ k, h k = D + ∑ k ∈ Sᶜ, h k + ∑ k ∈ S, h k := by
    rw [add_assoc, Finset.sum_compl_add_sum]
  have hv0 : 0 ≤ v := (Finset.sum_nonneg fun k _ ↦ norm_nonneg _).trans hv
  rw [hsum] at ih ⊢
  have h1 := norm_lie_conjEvolution_le_add (A := A) (B := B)
    (hD.add (isSelfAdjoint_sum _ fun k _ ↦ hh k)) (fun s ↦ Commute.sum_left _ _ _ fun k hk ↦
      hA k (Finset.mem_compl.1 hk) s) (hasDerivAt_pow_div (2 * v * ‖B‖) v n) ht fun s hs ↦ by
    have h2 : ⁅∑ k ∈ S, h k, conjEvolution (D + ∑ k ∈ Sᶜ, h k + ∑ k ∈ S, h k) s B⁆ =
        ∑ k ∈ S, ⁅h k, conjEvolution (D + ∑ k ∈ Sᶜ, h k + ∑ k ∈ S, h k) s B⁆ := by
      simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [h2]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk ↦ ih k hk s hs.1).trans ?_)
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    have h3 : 0 ≤ (2 * v * s) ^ n / n.factorial := by
      have := hs.1
      positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv zero_le_two) (norm_nonneg _)) h3
  refine h1.trans (le_of_eq ?_)
  have h4 : ⁅conjEvolution D (-t) A, B⁆ = 0 := by
    rw [Ring.lie_def, (hAB (-t)).eq, sub_self]
  rw [h4, norm_zero]
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    mul_zero, zero_div, sub_zero, zero_add]
  rw [mul_pow (2 * v) t, pow_succ (2 * v) n]
  ring

/-- The trivial bound of a commutator with an evolved element. -/
theorem norm_lie_conjEvolution_le_two_mul (hH : IsSelfAdjoint H) (A B : 𝒜) (t : ℝ) :
    ‖⁅A, conjEvolution H t B⁆‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  rw [Ring.lie_def]
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_mul_le A (conjEvolution H t B)
  have h2 := norm_mul_le (conjEvolution H t B) A
  rw [norm_conjEvolution hH] at h1 h2
  linarith

/-- The bound for nonnegative times, for all `n` up to the distance. -/
private theorem aux (hD : IsSelfAdjoint D) (hh : ∀ k, IsSelfAdjoint (h k))
    (hN : ∀ j, ∀ k ∉ N j, ∀ s : ℝ, Commute (h k) (conjEvolution D s (h j)))
    (hρ : ∀ j, ∀ k ∈ N j, ρ j ≤ ρ k + 1)
    (hB : ∀ j, 1 ≤ ρ j → ∀ s : ℝ, Commute (conjEvolution D s (h j)) B)
    (hv : ∀ j, ∑ k ∈ N j, ‖h k‖ ≤ v) (n : ℕ) : ∀ j, n ≤ ρ j → ∀ t, 0 ≤ t →
      ‖⁅h j, conjEvolution (D + ∑ k, h k) t B⁆‖ ≤
        2 * ‖h j‖ * ‖B‖ * ((2 * v * t) ^ n / n.factorial) := by
  induction n with
  | zero =>
    intro j _ t _
    simpa using norm_lie_conjEvolution_le_two_mul (hD.add (isSelfAdjoint_sum _ fun k _ ↦ hh k)) _ _
      t
  | succ n ih =>
    intro j hj t ht
    exact step hD hh (hN j) (hB j (by omega)) (hv j) ht fun k hk s hs ↦
      ih k (by have := hρ j k hk; omega) s hs

/-- **The Lieb–Robinson bound for an element that is not a term of the Hamiltonian.** Let
`H = D + Σ_k h_k`, let `h_k` commute with the evolution of `h_j` under `D` unless `k` belongs to the
set `N(j)`, let `ρ(j) ≤ ρ(k) + 1` for `k ∈ N(j)`, let `B` commute with the evolution of `h_j` under
`D` if `ρ(j) ≥ 1`, and let `Σ_{k ∈ N(j)} ‖h_k‖ ≤ v` for every `j`. Let the same hold for the element
`A`, the set `S` and the number `r` in place of `h_j`, `N(j)` and `ρ(j)`. Then
`‖[A, e^{itH} B e^{-itH}]‖ ≤ 2 ‖A‖ ‖B‖ (2 v |t|)^r / r!`. -/
theorem norm_lie_conjEvolution_le_of_near (hD : IsSelfAdjoint D) (hh : ∀ k, IsSelfAdjoint (h k))
    (hN : ∀ j, ∀ k ∉ N j, ∀ s : ℝ, Commute (h k) (conjEvolution D s (h j)))
    (hρ : ∀ j, ∀ k ∈ N j, ρ j ≤ ρ k + 1)
    (hB : ∀ j, 1 ≤ ρ j → ∀ s : ℝ, Commute (conjEvolution D s (h j)) B)
    (hv : ∀ j, ∑ k ∈ N j, ‖h k‖ ≤ v) {A : 𝒜} {S : Finset K} {r : ℕ}
    (hA : ∀ k ∉ S, ∀ s : ℝ, Commute (h k) (conjEvolution D s A)) (hr : ∀ k ∈ S, r ≤ ρ k + 1)
    (hAB : 1 ≤ r → ∀ s : ℝ, Commute (conjEvolution D s A) B) (hAv : ∑ k ∈ S, ‖h k‖ ≤ v) (t : ℝ) :
    ‖⁅A, conjEvolution (D + ∑ k, h k) t B⁆‖ ≤
      2 * ‖A‖ * ‖B‖ * ((2 * v * |t|) ^ r / r.factorial) := by
  obtain _ | n := r
  · simpa using norm_lie_conjEvolution_le_two_mul (hD.add (isSelfAdjoint_sum _ fun k _ ↦ hh k)) A B
      t
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact step hD hh hA (hAB (by omega)) hAv ht fun k hk s hs ↦
      aux hD hh hN hρ hB hv n k (by have := hr k hk; omega) s hs
  · rw [abs_of_nonpos ht]
    have hneg : ∀ (s : ℝ) (C : 𝒜), conjEvolution (-D) s (-C) = -conjEvolution D (-s) C :=
      fun s C ↦ by
        rw [conjEvolution_neg]
        simp only [conjEvolution, mul_neg, neg_mul]
    have h1 := step (h := fun k ↦ -h k) (A := -A) (B := B) (S := S) (v := v) (n := n) (t := -t)
      hD.neg (fun k ↦ (hh k).neg)
      (fun k hk s ↦ by rw [hneg]; exact ((hA k hk (-s)).neg_left).neg_right)
      (fun s ↦ by rw [hneg]; exact (hAB (by omega) (-s)).neg_left)
      (by simpa only [norm_neg] using hAv) (by linarith) fun k hk s hs ↦
        aux (h := fun k ↦ -h k) hD.neg (fun k ↦ (hh k).neg) (N := N) (ρ := ρ) (B := B) (v := v)
          (fun j k hk s ↦ by rw [hneg]; exact ((hN j k hk (-s)).neg_left).neg_right) hρ
          (fun j hj s ↦ by rw [hneg]; exact (hB j hj (-s)).neg_left)
          (fun j ↦ by simpa only [norm_neg] using hv j) n k (by have := hr k hk; omega) s hs
    have h2 : conjEvolution (-D + ∑ k, -h k) (-t) B = conjEvolution (D + ∑ k, h k) t B := by
      rw [Finset.sum_neg_distrib, ← neg_add, ← conjEvolution_neg, neg_neg]
    have h3 : ∀ C C' : 𝒜, ‖⁅-C, C'⁆‖ = ‖⁅C, C'⁆‖ := fun C C' ↦ by
      rw [← norm_neg ⁅C, C'⁆]
      congr 1
      simp only [Ring.lie_def, neg_mul, mul_neg, neg_sub]
      abel
    rwa [h2, norm_neg, h3] at h1

/-- **The Lieb–Robinson bound** `‖[h_j, e^{itH} B e^{-itH}]‖ ≤ 2 ‖h_j‖ ‖B‖ (2 v |t|)^{ρ(j)} / ρ(j)!`
for the terms of `H = D + Σ_k h_k`, under the hypotheses of
`ManyBody.norm_lie_conjEvolution_le_of_near`. The norm of `D` does not enter. -/
theorem norm_lie_conjEvolution_le (hD : IsSelfAdjoint D) (hh : ∀ k, IsSelfAdjoint (h k))
    (hN : ∀ j, ∀ k ∉ N j, ∀ s : ℝ, Commute (h k) (conjEvolution D s (h j)))
    (hρ : ∀ j, ∀ k ∈ N j, ρ j ≤ ρ k + 1)
    (hB : ∀ j, 1 ≤ ρ j → ∀ s : ℝ, Commute (conjEvolution D s (h j)) B)
    (hv : ∀ j, ∑ k ∈ N j, ‖h k‖ ≤ v) (j : K) (t : ℝ) :
    ‖⁅h j, conjEvolution (D + ∑ k, h k) t B⁆‖ ≤
      2 * ‖h j‖ * ‖B‖ * ((2 * v * |t|) ^ ρ j / (ρ j).factorial) :=
  norm_lie_conjEvolution_le_of_near hD hh hN hρ hB hv (hN j) (hρ j) (hB j) (hv j) t

end ManyBody
