/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductTerms.SiteEntropy
import LGTLean.Net.ProductTerms.SubvolumeLaw

/-!
# The sub-volume law for an on-site energy that grows

`LGT.SubvolumeLaw.exists_regionEntropy_le_rpow` bounds the entropy of a gapped ground state in the
plane on a rectangle of side `r` by `C (1 + s) r^(1 + e₀)`, `e₀ < 1`, with `s` a bound of the
entropy of a single site. Here `s` is bounded by the on-site energy
(`LGT.SiteEntropy.regionEntropy_singleton_le`). Let the on-site term of every site `x` be a function
`f x` of its state, with `f x (o x) = 0` for some state `o x` and `∑ a, exp (-β f x a) ≤ Z`. Then
the bound is `C r^(1 + e₀)` with `C` and `e₀` depending on the range, on the bound `J` of the
interaction and the number `N²` of its products, on the gap, and on `β` and `Z`
(`LGT.SubvolumeLaw.exists_regionEntropy_le_rpow_of_onsite`).

The number of states of a site does not enter. For rotors with `f l = (g²/2) l²`, for the links of
an abelian gauge theory in the flux basis, and for bosons with an on-site repulsion that grows and
an interaction by bounded operators, `Z` is a convergent series, so the bound is uniform in a cutoff
of the site spaces.

The statements mention no gauge theory. They belong in QICLean and are stated here while their form
is unsettled.

## Main results

* `LGT.SubvolumeLaw.exists_regionEntropy_le_rpow_of_onsite` — **the sub-volume law for an on-site
  energy that grows**.
-/

open Matrix ManyBody LGT.ProductTerms
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace SubvolumeLaw

variable {Λ : Finset (ℤ × ℤ)} {q : ↥Λ → ℕ} {R N : ℕ} {J : ℝ}

/-- The support of an on-site term. -/
def site (R : ℕ) (x : ↥Λ) : AdmissibleSupport Λ R := ⟨{x}, isAdmissibleSupport_singleton _ _ _⟩

/-- The terms that act on `x`, other than the on-site term, have total norm at most
`2^(2R(R+1)) J`. -/
theorem sum_norm_term_le (h : SiteInteraction Λ q R)
    (hh : HasProductTerms (n := q) h.term (fun X ↦ X.1) J N) (x : ↥Λ) :
    ∑ i with x ∈ i.1 ∧ i ≠ site R x, ‖h.term i‖ ≤
      ((2 ^ ((1 + 2 * R * (R + 1)) - 1) : ℕ) : ℝ) * J := by
  have hJ := hh.pos.le
  have h1 : ∀ i ∈ Finset.univ.filter (fun i : AdmissibleSupport Λ R ↦ x ∈ i.1 ∧ i ≠ site R x),
      ‖h.term i‖ ≤ J := fun i hi ↦ by
    obtain ⟨-, hx, hne⟩ := Finset.mem_filter.1 hi
    refine hh.norm_le {x} i (mem_crossingTerms.2 ⟨⟨x, hx, Finset.mem_singleton_self x⟩, ?_⟩)
    by_contra hcon
    push Not at hcon
    refine hne (Subtype.ext (Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy ↦ ?_⟩))
    simpa using hcon y hy
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hJ
  exact_mod_cast (Finset.card_le_card fun i hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.1).trans (card_admissibleSupport_containing_le x)

/-- **A sub-volume law in the plane for an on-site energy that grows.** For every range `R`, number
`N`, bound `J > 0`, gap `Δ > 0`, and `β ≥ 0`, `Z`, there are `C ≥ 0` and `e₀ ∈ (0, 1)` with the
following property. Let `H` be a Hamiltonian of range `R` on a finite set `Λ` of sites of the square
lattice, with any numbers `q x` of states of the sites. Let the on-site term of the site `x` be a
function `f x` of its state, with `f x (o x) = 0` for some state `o x` and `∑ a, exp (-β f x a) ≤
Z`, and let the terms across a cut have norm at most `J` and be sums of at most `N²` products of
norm at most `J`. If `H` has a unique ground state `Ω` with gap `Δ`, then for every rectangle `Q` of
side `r`

`S(Λ ∩ Q) ≤ C r^(1 + e₀)`.

Only a global gap is assumed. Neither the `q x`, nor the largest on-site energy, nor the size of `Λ`
enters `C` and `e₀`. -/
theorem exists_regionEntropy_le_rpow_of_onsite (R N : ℕ) {J Δ : ℝ} (hJ : 0 < J) (hΔ : 0 < Δ)
    {β : ℝ} (hβ : 0 ≤ β) (Z : ℝ) :
    ∃ C e₀ : ℝ, 0 ≤ C ∧ 0 < e₀ ∧ e₀ < 1 ∧
      ∀ (Λ : Finset (ℤ × ℤ)) (q : ↥Λ → ℕ) (h : SiteInteraction Λ q R),
        HasProductTerms (n := q) h.term (fun X ↦ X.1) J N →
        ∀ (o : ∀ x, Fin (q x)) (f : ∀ x, Fin (q x) → ℝ), (∀ x, f x (o x) = 0) →
          (∀ x, h.term (site R x) = diagonal fun σ ↦ (f x (σ x) : ℂ)) →
          (∀ x, ∑ a, Real.exp (-(β * f x a)) ≤ Z) →
          ∀ (E₀ : ℝ) (Ω : EuclideanSpace ℂ (∀ x, Fin (q x))), ‖Ω‖ = 1 →
            IsGapped h.hamiltonian E₀ Δ →
            groundSpace h.hamiltonian E₀ = Submodule.span ℂ {Ω} → ∀ Q : IntRect,
              regionEntropy Ω (rectRegion Finset.univ Q) ≤ C * (Q.size : ℝ) ^ (1 + e₀) := by
  classical
  obtain ⟨C, e₀, hC, h0, h1, H⟩ := exists_regionEntropy_le_rpow R N hJ hΔ
  set s : ℝ := max 0 (2 * β * (((2 ^ ((1 + 2 * R * (R + 1)) - 1) : ℕ) : ℝ) * J) + Real.log Z)
  have hs : 0 ≤ s := le_max_left _ _
  refine ⟨C * (1 + s), e₀, by positivity, h0, h1,
    fun Λ q h hh o f hf0 hf hZ E₀ Ω hΩ hgap hspan Q ↦ ?_⟩
  refine H Λ q h hh E₀ Ω hΩ hgap hspan s hs (fun x ↦ ?_) Q
  have hherm := Interaction.isHermitian_hamiltonian (Φ := h) hh.isHermitian
  refine (SiteEntropy.regionEntropy_singleton_le (h := h.term) (S := fun X ↦ X.1) (E₀ := E₀)
    (i₀ := site R x) h.mem hΩ (mem_groundSpace_iff.mp (hspan ▸ Submodule.mem_span_singleton_self Ω))
    (hgap.posSemidef_sub_ground hherm hΔ.le) (hf0 x) (hf x) (sum_norm_term_le h hh x) hβ).trans ?_
  refine le_trans ?_ (le_max_right _ _)
  have hne : Nonempty (Fin (q x)) := ⟨o x⟩
  exact add_le_add le_rfl (Real.log_le_log (Finset.sum_pos
    (fun a _ ↦ Real.exp_pos (-(β * f x a))) Finset.univ_nonempty) (hZ x))

end SubvolumeLaw

end LGT

end
