/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.NoncommRing

/-!
# Bilinears of fermion modes

Identities and norm bounds for the bilinears `ψ†_a W_{ab} χ_b` of fermion modes that satisfy the
canonical anticommutation relations: the commutator of two bilinears is a combination of
bilinears, and in a C*-algebra the tunnelling term `Σ_{ab} ψ†_a W_{ab} χ_b ± h.c.` with a unitary
matrix `W` of commuting coefficients has norm at most the number of components. These are the
steps of arXiv:1804.02082, lines 1104–1122, that mention no gauge theory; they move to QICLean
with the product formulas of `Trotter.lean`.

**Local fix (rewriting by `𝒰_W`):** the source reduces the gauge–matter terms to pure fermionic
tunnelling by conjugation with the unitaries `𝒰_W` (lines 1104–1116). Here the same reduction is
the unitary change of modes `φ_b = Σ_a W̄_{ab} ψ_a`, which needs only that the coefficients commute
with one another, with their adjoints and with the fermions, and that `W† W = 1`. Documented in
`docs/paper-gaps/bzfc18_trotter_constants.tex`.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`: Appendix `App:error`
(lines 1099–1182).

## Main results

* `LGT.mul_mul_sub_mul_mul_of_anticomm` — the commutator of two bilinears.
* `LGT.norm_star_mul_sub_star_mul_le_one` — the bilinears of a pair of modes have norm at most
  one.
* `LGT.norm_star_dotProduct_mulVec_sub_star_le` — the norm `d_U` of a tunnelling term.
-/

open Matrix

namespace LGT

/-! ### Algebraic identities -/

/-- **The commutator of two fermion bilinears**: if `a₁` and `c₂` anticommute to `s`, `a₂` and
`c₁` to `s'`, the creation operators `c₁, c₂` anticommute and so do the annihilation operators
`a₁, a₂`, then `[c₁ a₁, c₂ a₂] = c₁ s a₂ - c₂ s' a₁`. This is the step from the four-fermion
products to the tunnelling terms in arXiv:1804.02082, lines 1104–1116. -/
theorem mul_mul_sub_mul_mul_of_anticomm {R : Type*} [Ring R] {c₁ a₁ c₂ a₂ s s' : R}
    (h₁ : a₁ * c₂ + c₂ * a₁ = s) (h₂ : a₂ * c₁ + c₁ * a₂ = s') (hc : c₁ * c₂ + c₂ * c₁ = 0)
    (ha : a₁ * a₂ + a₂ * a₁ = 0) :
    c₁ * a₁ * (c₂ * a₂) - c₂ * a₂ * (c₁ * a₁) = c₁ * s * a₂ - c₂ * s' * a₁ := by
  have hc' : c₂ * c₁ = -(c₁ * c₂) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hc
  have ha' : a₂ * a₁ = -(a₁ * a₂) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact ha
  have key : c₂ * c₁ * (a₂ * a₁) = c₁ * c₂ * (a₁ * a₂) := by rw [hc', ha', neg_mul_neg]
  rw [← h₁, ← h₂]
  calc c₁ * a₁ * (c₂ * a₂) - c₂ * a₂ * (c₁ * a₁)
      = c₁ * (a₁ * c₂ + c₂ * a₁) * a₂ - c₂ * (a₂ * c₁ + c₁ * a₂) * a₁ -
          (c₁ * c₂ * (a₁ * a₂) - c₂ * c₁ * (a₂ * a₁)) := by noncomm_ring
    _ = _ := by rw [key, sub_self, sub_zero]

/-- The anticommutator of a combination `∑_a k_a X_a` with an element `Z` commuting with the
coefficients. -/
theorem sum_mul_add_mul_sum {R ι : Type*} [Ring R] [Fintype ι] (k X : ι → R) (Z : R)
    (hk : ∀ a, Commute (k a) Z) :
    (∑ a, k a * X a) * Z + Z * ∑ a, k a * X a = ∑ a, k a * (X a * Z + Z * X a) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← mul_assoc Z, ← (hk a).eq]
  noncomm_ring

/-- The anticommutator of two combinations `∑_a k_a X_a` and `∑_b k'_b Y_b` whose coefficients
commute with each other and with the operators of the other combination. -/
theorem sum_mul_sum_add_sum_mul_sum {R ι : Type*} [Ring R] [Fintype ι] (k X k' Y : ι → R)
    (hkk : ∀ a b, Commute (k a) (k' b)) (hk'X : ∀ a b, Commute (k' b) (X a))
    (hkY : ∀ a b, Commute (k a) (Y b)) :
    (∑ a, k a * X a) * (∑ b, k' b * Y b) + (∑ b, k' b * Y b) * (∑ a, k a * X a) =
      ∑ a, ∑ b, k a * k' b * (X a * Y b + Y b * X a) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 1; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have e₁ : k a * X a * (k' b * Y b) = k a * k' b * (X a * Y b) := by
    rw [mul_assoc, ← mul_assoc (X a), ← (hk'X a b).eq]; noncomm_ring
  have e₂ : k' b * Y b * (k a * X a) = k a * k' b * (Y b * X a) := by
    rw [mul_assoc, ← mul_assoc (Y b), ← (hkY a b).eq, (hkk a b).eq]; noncomm_ring
  rw [e₁, e₂, ← mul_add]

/-- Reordering a fourfold sum: the pairs `(c, d)` outside the pairs `(a, b)`. -/
theorem sum_sum_sum_sum_comm {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    (F : ι → ι → ι → ι → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ d, ∑ b, F a b c d := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm

/-! ### Norms in a C*-algebra -/

section CStar

variable {𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜]

/-- In a C*-algebra an element `T` for which `T† T` is idempotent has norm at most one. -/
theorem norm_le_one_of_star_mul_self {T Q : 𝒜} (hT : star T * T = Q) (hQ : Q * Q = Q) :
    ‖T‖ ≤ 1 := by
  have h1 : ‖Q‖ = ‖T‖ * ‖T‖ := by rw [← hT, CStarRing.norm_star_mul_self]
  have hs : star Q = Q := by rw [← hT, star_mul, star_star]
  have h2 : ‖Q‖ = ‖Q‖ * ‖Q‖ := by rw [← CStarRing.norm_star_mul_self, hs, hQ]
  by_contra! h
  have : 1 < ‖Q‖ := by nlinarith
  nlinarith

/-- **The bilinears of one pair of fermion modes have norm at most one**: if `f` and `g` are
annihilation operators of two modes satisfying the canonical anticommutation relations in a
C*-algebra, then `‖f† g - g† f‖ ≤ 1`, `‖f† g + g† f‖ ≤ 1` and `‖f† f - g† g‖ ≤ 1`. For each of them
`T† T = (n_f - n_g)² = n_f + n_g - 2 n_f n_g`, a projection, as is seen by moving the creation
operators to the left. The first two are the bound `‖ψ†_n ψ_n' ± h.c.‖ ≤ 1` for each component
behind the factor `d_U` of arXiv:1804.02082, lines 1120–1122; the third is the commutator
`[f† g, g† f]` behind the factor `d_U` of `[[H_M, H_{GM}], H_{GM}]`, line 1163. -/
theorem norm_star_mul_sub_star_mul_le_one {f g : 𝒜} (hff : f * f = 0) (hgg : g * g = 0)
    (hf : f * star f + star f * f = 1) (hg : g * star g + star g * g = 1)
    (hfg : f * g + g * f = 0) (hfg' : f * star g + star g * f = 0) :
    ‖star f * g - star g * f‖ ≤ 1 ∧ ‖star f * g + star g * f‖ ≤ 1 ∧
      ‖star f * f - star g * g‖ ≤ 1 := by
  have r₁ : f * star f = 1 - star f * f := eq_sub_of_add_eq hf
  have r₂ : g * star g = 1 - star g * g := eq_sub_of_add_eq hg
  have r₃ : f * star g = -(star g * f) := eq_neg_of_add_eq_zero_left hfg'
  have r₄ : g * star f = -(star f * g) := eq_neg_of_add_eq_zero_left
    (by simpa using congrArg star hfg')
  have r₅ : g * f = -(f * g) := eq_neg_of_add_eq_zero_right hfg
  have r₆ : star f * star g = -(star g * star f) := eq_neg_of_add_eq_zero_right
    (by simpa using congrArg star hfg)
  have tail : ∀ {a b e : 𝒜}, a * b = e → ∀ c, a * (b * c) = e * c := fun h c ↦ by
    rw [← mul_assoc, h]
  have key : ∀ T, star T * T = (star f * f - star g * g) * (star f * f - star g * g) →
      ‖T‖ ≤ 1 := fun T hT ↦ norm_le_one_of_star_mul_self hT (by
    simp only [mul_assoc, sub_mul, mul_sub, neg_mul, mul_neg, one_mul, zero_mul,
      mul_zero, r₅, hff, hgg, tail r₁, tail r₂, tail r₃, tail r₄,
      tail r₅, tail r₆, tail hff]
    abel)
  refine ⟨key _ ?_, key _ ?_, key _ ?_⟩ <;>
    simp only [star_sub, star_add, star_mul, star_star, mul_assoc, sub_mul, mul_sub, add_mul,
      mul_add, neg_mul, mul_neg, one_mul, mul_zero, r₅, hff,
      hgg, tail r₁, tail r₂, tail r₃, tail r₄, tail r₆] <;>
    abel

/-- `2 x = 0` gives `x = 0` in a complex algebra. -/
theorem eq_zero_of_add_self_eq_zero {B : Type*} [Ring B] [Algebra ℂ B] {x : B}
    (h : x + x = 0) : x = 0 := by
  calc x = (2 : ℂ)⁻¹ • ((2 : ℂ) • x) := (inv_smul_smul₀ two_ne_zero x).symm
    _ = 0 := by rw [two_smul, h, smul_zero]

/-- An element anticommuting with two elements commutes with their product. -/
theorem commute_mul_of_anticomm {R : Type*} [Ring R] {a b d : R} (hb : a * b = -(b * a))
    (hd : a * d = -(d * a)) : Commute a (b * d) := by
  change a * (b * d) = b * d * a
  rw [← mul_assoc, hb, neg_mul, mul_assoc, hd, mul_neg, neg_neg, mul_assoc]


variable [NormedAlgebra ℂ 𝒜] [StarModule ℂ 𝒜] {n : Type*} [Fintype n] [DecidableEq n]

/-- **The tunnelling term between two sets of modes, dressed by a unitary matrix of commuting
coefficients, has norm at most the number of components**: let `ψ` and `χ` be the
annihilation operators of `n` modes each, jointly satisfying the canonical anticommutation
relations, and let `W` have entries in a commutative star algebra commuting with them and
satisfy `W† W = 1`. Then `Y = Σ_{ab} ψ†_a W_{ab} χ_b` satisfies `‖Y ∓ Y†‖ ≤ #n`. The modes
`φ_b = Σ_a W̄_{ab} ψ_a` again satisfy the canonical anticommutation relations, and
`Y = Σ_b φ†_b χ_b`. This is the bound `d_U` of arXiv:1804.02082, lines 1120–1122: after the
rewriting by the unitaries `𝒰_W`, a gauge–matter term is a fermionic tunnelling term, whose
norm is the dimension `d_U` of the representation. -/
theorem norm_star_dotProduct_mulVec_sub_star_le {A : StarSubalgebra ℂ 𝒜}
    (hA : ∀ a ∈ A, ∀ b ∈ A, Commute a b) {ψ χ : n → 𝒜} (hAψ : ∀ a ∈ A, ∀ c, Commute a (ψ c))
    (hAχ : ∀ a ∈ A, ∀ c, Commute a (χ c)) (hψψ : ∀ a b, ψ a * ψ b + ψ b * ψ a = 0)
    (hψψs : ∀ a b, ψ a * star (ψ b) + star (ψ b) * ψ a = if a = b then 1 else 0)
    (hχχ : ∀ a b, χ a * χ b + χ b * χ a = 0)
    (hχχs : ∀ a b, χ a * star (χ b) + star (χ b) * χ a = if a = b then 1 else 0)
    (hψχ : ∀ a b, ψ a * χ b + χ b * ψ a = 0) (hψχs : ∀ a b, ψ a * star (χ b) + star (χ b) * ψ a = 0)
    {W : Matrix n n 𝒜} (hW : ∀ a b, W a b ∈ A) (hWu : Wᴴ * W = 1) :
    ‖(fun a ↦ star (ψ a)) ⬝ᵥ (W *ᵥ χ) - star ((fun a ↦ star (ψ a)) ⬝ᵥ (W *ᵥ χ))‖ ≤
        Fintype.card n ∧
      ‖(fun a ↦ star (ψ a)) ⬝ᵥ (W *ᵥ χ) + star ((fun a ↦ star (ψ a)) ⬝ᵥ (W *ᵥ χ))‖ ≤
        Fintype.card n := by
  have hWψs : ∀ a b c, Commute (W a b) (star (ψ c)) := fun a b c ↦ by
    simpa only [star_star] using (hAψ _ (star_mem (hW a b)) c).star_star
  have hWχs : ∀ a b c, Commute (W a b) (star (χ c)) := fun a b c ↦ by
    simpa only [star_star] using (hAχ _ (star_mem (hW a b)) c).star_star
  have hsWχs : ∀ a b c, Commute (star (W a b)) (star (χ c)) := fun a b c ↦
    (hAχ _ (hW a b) c).star_star
  set φ : n → 𝒜 := fun b ↦ ∑ a, star (W a b) * ψ a with hφ
  have hφs : ∀ b, star (φ b) = ∑ a, W a b * star (ψ a) := fun b ↦ by
    simp only [hφ, star_sum, star_mul, star_star]
    exact Finset.sum_congr rfl fun a _ ↦ (hWψs a b a).eq.symm
  have hY : (fun a ↦ star (ψ a)) ⬝ᵥ (W *ᵥ χ) = ∑ b, star (φ b) * χ b := by
    simp only [hφs, dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_assoc, ← (hWψs a b a).eq]
  have hYs : star ((fun a ↦ star (ψ a)) ⬝ᵥ (W *ᵥ χ)) = ∑ b, star (χ b) * φ b := by
    rw [hY, star_sum]
    simp only [star_mul, star_star]
  have key := fun b ↦ by
    refine norm_star_mul_sub_star_mul_le_one (f := φ b) (g := χ b) ?_ ?_ ?_ ?_ ?_ ?_
    · refine eq_zero_of_add_self_eq_zero ?_
      rw [hφ]
      dsimp only
      rw [sum_mul_sum_add_sum_mul_sum _ _ _ _ (fun a a' ↦ hA _ (star_mem (hW a b)) _
          (star_mem (hW a' b))) (fun a a' ↦ hAψ _ (star_mem (hW a' b)) a)
        (fun a a' ↦ hAψ _ (star_mem (hW a b)) a')]
      simp only [hψψ, mul_zero, Finset.sum_const_zero]
    · exact eq_zero_of_add_self_eq_zero (hχχ b b)
    · rw [hφs, hφ]
      dsimp only
      rw [sum_mul_sum_add_sum_mul_sum _ _ _ _ (fun a a' ↦ hA _ (star_mem (hW a b)) _ (hW a' b))
        (fun a a' ↦ hAψ _ (hW a' b) a) (fun a a' ↦ (hAψ _ (hW a b) a').star_star)]
      simp only [hψψs, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have := congrFun (congrFun hWu b) b
      simpa only [Matrix.mul_apply, conjTranspose_apply, one_apply_eq] using this
    · simpa only [ite_true] using hχχs b b
    · rw [hφ]
      dsimp only
      rw [sum_mul_add_mul_sum _ _ _ fun a ↦ hAχ _ (star_mem (hW a b)) b]
      simp only [hψχ, mul_zero, Finset.sum_const_zero]
    · rw [hφ]
      dsimp only
      rw [sum_mul_add_mul_sum _ _ _ fun a ↦ hsWχs a b b]
      simp only [hψχs, mul_zero, Finset.sum_const_zero]
  rw [hYs, hY, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  constructor
  · exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ ↦ (key b).1).trans (by simp))
  · exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ ↦ (key b).2.1).trans (by simp))

end CStar

end LGT
