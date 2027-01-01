/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.QuadraticLevels
import LGTLean.Realization.AbelianFlux

/-!
# The splitting of all electric levels of one link

The electric energy of a single link has infinitely many levels: `γ l²` for the integer flux `l` of
`U(1)`, twofold degenerate for `l ≠ 0`, and `(g² / 2) j (j + 1)` for the spin `j` of `SU(2)`. For
one link `γ = g² / 2`; for the gauge-invariant states of one plaquette with `n` links, where all
fluxes agree up to orientation, `γ = n g² / 2`. The gaps between neighbouring levels grow, and one
unitary transformation splits all levels at once, uniformly in the level.

* **The link variable of `U(1)`.** For `30 π |β| ≤ 2 γ` a unitary `e^S` transforms
  `γ E² + β U + β* U†` to `γ E² + K`, where `K` commutes with `|E|`. Since `U` changes every level,
  there is no first-order term, and on every level `K` has norm at most `60 π |β|² / γ`
  (`LGT.AbelianFlux.exists_all_levels_link`).
* **Terms that grow with the flux.** The same holds for `γ E² + A + A†` with `A |l⟩ = a_l |σ l⟩` and
  `|a_l|² ≤ w² (l² + 1)`, for small `w / γ`, as for the product of the link variable and the
  electric field (`LGT.AbelianFlux.exists_all_levels_link_of_growth`).
* **`SU(2)`.** On a space with a basis of states of definite spin, such as the representation
  basis `|j m n⟩` of the link space or the characters of one plaquette, the energy
  `(g² / 2) j (j + 1)` is split from any bounded self-adjoint `W` with `20 π ‖W‖ ≤ g²`
  (`LGT.exists_all_levels_casimir`), and from operators that grow like `2 j + 1`
  (`LGT.exists_all_levels_casimir_of_growth`).

On a lattice with several links the electric energies `(g² / 2) Σ_e l_e²` still have gaps at least
`g² / 2`, so that the same theorem holds for a bounded total coupling; but the numbers
`√(Σ_e l_e² + 1)` are not separated, and a single level suffices for the ground state, see
`LGTLean/Models/BoseMatter/StrongCoupling.lean`.

The general theorems are in `LGTLean.Net.SchriefferWolff.QuadraticLevels`. The statements are not
taken from a source.
-/

open Real ManyBody
open scoped lp

noncomputable section

namespace LGT

namespace AbelianFlux

variable {γ : ℝ}

/-- The raising and the lowering operator of an integer flux are adjoint. -/
theorem isAdjointPair_raise_lower (u : ℤ) :
    IsAdjointPair (Finsupp.basisSingleOne (R := ℂ) (ι := ℤ)) (raise u) (lower u) (fun _ ↦ 1)
      (fun _ ↦ 1) (· + u) (· - u) where
  left l := by simp only [Finsupp.coe_basisSingleOne, raise_single, one_smul]
  right l := by simp only [Finsupp.coe_basisSingleOne, lower_single, one_smul]
  left_inv l _ := ⟨add_sub_cancel_right l u, (star_one ℂ).symm⟩
  right_inv l _ := ⟨sub_add_cancel l u, (star_one ℂ).symm⟩

/-- The link term `β U + β* U†` on the square-summable functions of the flux of a `U(1)` link. -/
def linkTerm (β : ℂ) : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ) :=
  extendL2 Finsupp.basisSingleOne (β • raise 1 + star β • lower 1)

private theorem isL2Bounded_linkTerm (β : ℂ) :
    IsL2Bounded (Finsupp.basisSingleOne (R := ℂ) (ι := ℤ)) (β • raise 1 + star β • lower 1)
      (2 * ‖β‖) :=
  ((isAdjointPair_raise_lower 1).smul β).isL2Bounded_add_two (norm_nonneg β) fun _ ↦ by simp

theorem norm_linkTerm_le (β : ℂ) : ‖linkTerm β‖ ≤ 2 * ‖β‖ :=
  norm_extendL2_le (by positivity) (isL2Bounded_linkTerm β)

theorem isSelfAdjoint_linkTerm (β : ℂ) : IsSelfAdjoint (linkTerm β) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_extendL2
    (isL2Bounded_linkTerm β) ((isAdjointPair_raise_lower 1).smul β).basisInner_add_apply)

/-- The link term has no matrix element inside a level of the electric energy. -/
theorem linkTerm_block (β : ℂ) (n : ℕ) :
    (cutoffSpace fun l : ℤ ↦ l.natAbs = n).starProjection * linkTerm β *
      (cutoffSpace fun l : ℤ ↦ l.natAbs = n).starProjection = 0 := by
  classical
  set P := (cutoffSpace fun l : ℤ ↦ l.natAbs = n).starProjection
  refine ContinuousLinearMap.ext fun x ↦ ?_
  refine (denseRange_toL2 (Finsupp.basisSingleOne (R := ℂ) (ι := ℤ))).induction_on
    (p := fun x ↦ (P * linkTerm β * P) x = 0) x
    (isClosed_eq (ContinuousLinearMap.continuous _) continuous_const) fun y ↦ ?_
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add y z hy hz => rw [map_add, map_add, hy, hz, add_zero]
  | single l a =>
    have h1 : Finsupp.single l a = a • Finsupp.basisSingleOne (R := ℂ) l := by
      rw [Finsupp.coe_basisSingleOne, Finsupp.smul_single_one]
    have h2 : P (toL2 Finsupp.basisSingleOne (Finsupp.basisSingleOne (R := ℂ) l)) =
        (if l.natAbs = n then (1 : ℂ) else 0) •
          toL2 Finsupp.basisSingleOne (Finsupp.basisSingleOne (R := ℂ) l) := by
      refine lp.ext (funext fun k ↦ ?_)
      rw [starProjection_cutoffSpace_apply, lp.coeFn_smul, Pi.smul_apply, toL2_apply,
        Module.Basis.repr_self, Finsupp.single_apply]
      by_cases h : l = k
      · subst h
        split_ifs <;> simp
      · simp [Ne.symm h]
    rw [h1, map_smul, map_smul]
    refine smul_eq_zero_of_right _ ?_
    change P (linkTerm β (P _)) = 0
    rw [h2, map_smul, map_smul]
    split_ifs with h
    swap
    · exact zero_smul _ _
    rw [one_smul, linkTerm, extendL2_toL2 (isL2Bounded_linkTerm β), LinearMap.add_apply,
      ((isAdjointPair_raise_lower 1).smul β).left, ((isAdjointPair_raise_lower 1).smul β).right]
    refine lp.ext (funext fun k ↦ ?_)
    rw [starProjection_cutoffSpace_apply, toL2_apply, map_add, map_smul, map_smul,
      Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h3 h4 h5 h5
    all_goals first | omega | simp

/-- **All levels of a `U(1)` link at once.** Let `30 π |β| ≤ 2 γ`. There are a bounded antihermitian
`S` and a bounded self-adjoint `K` that commutes with every projection onto a value of `|E|`, with
`e^S (γ E² + β U + β* U†) e^{-S} = γ E² + K` including the domains, `‖S‖ ≤ 2 π |β| / γ`, and `K` is
of second order: its restriction to every level has norm at most `60 π |β|² / γ`. -/
theorem exists_all_levels_link (hγ : 0 < γ) {β : ℂ} (hβ : 30 * π * ‖β‖ ≤ 2 * γ) :
    ∃ S K : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ),
      IsDomainConjugation (diagonalOperator fun l : ℤ ↦ γ * (l.natAbs : ℝ) ^ 2)
        ((linkTerm β).toLinearMap ∘ₗ
          (diagonalOperator fun l : ℤ ↦ γ * (l.natAbs : ℝ) ^ 2).domain.subtype) S
        (K.toLinearMap ∘ₗ
          (diagonalOperator fun l : ℤ ↦ γ * (l.natAbs : ℝ) ^ 2).domain.subtype) ∧
      IsSelfAdjoint K ∧
      (∀ n : ℕ, Commute (cutoffSpace fun l : ℤ ↦ l.natAbs = n).starProjection K) ∧
      ‖S‖ ≤ 2 * π * ‖β‖ / γ ∧
      ∀ n : ℕ, ‖(cutoffSpace fun l : ℤ ↦ l.natAbs = n).starProjection * K *
        (cutoffSpace fun l : ℤ ↦ l.natAbs = n).starProjection‖ ≤ 60 * π * ‖β‖ ^ 2 / γ := by
  have hn := norm_linkTerm_le β
  obtain ⟨S, K, h1, -, h3, h4, h5, h6⟩ := exists_isDomainConjugation_of_levels_bounded
    (fun l : ℤ ↦ l.natAbs) (f := fun n : ℕ ↦ (n : ℝ) ^ 2) hγ one_pos one_le_abs_sq_sub
    (isSelfAdjoint_linkTerm β) (by
      rw [mul_one]
      calc 15 * π * ‖linkTerm β‖ ≤ 15 * π * (2 * ‖β‖) := by gcongr
        _ = 30 * π * ‖β‖ := by ring
        _ ≤ _ := hβ)
  refine ⟨S, K, h1, h3, h4, h5.trans ?_, fun n ↦ ?_⟩
  · calc π / (γ * 1) * ‖linkTerm β‖ ≤ π / (γ * 1) * (2 * ‖β‖) := by gcongr
      _ = _ := by ring
  · have h7 := h6 n
    rw [mul_sub, sub_mul, linkTerm_block, sub_zero] at h7
    refine h7.trans ?_
    calc 15 * π / (γ * 1) * ‖linkTerm β‖ ^ 2 ≤ 15 * π / (γ * 1) * (2 * ‖β‖) ^ 2 := by gcongr
      _ = _ := by ring

/-- **All levels of a `U(1)` link under terms that grow with the flux.** Let `A` and `B` be adjoint
monomial operators, `A |l⟩ = a_l |σ l⟩`, with `|a_l|² ≤ w² (l² + 1)`, the same for `B`, and
`30 (π / (4 (√2 - 1)) + 1) w ≤ γ`. There are a bounded antihermitian `S` and a symmetric `K` on the
domain of `E²` that maps every level of `|E|` to itself, with
`e^S (γ E² + A + B) e^{-S} = γ E² + K` including the domains. -/
theorem exists_all_levels_link_of_growth {M : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis ℤ ℂ M} {A B : Module.End ℂ M} {a a' : ℤ → ℂ} {σ σ' : ℤ → ℤ}
    (h : IsAdjointPair b A B a a' σ σ') (hγ : 0 < γ) {w : ℝ} (hw : 0 ≤ w)
    (ha : ∀ l, ‖a l‖ ^ 2 ≤ w ^ 2 * ((l : ℝ) ^ 2 + 1))
    (ha' : ∀ l, ‖a' l‖ ^ 2 ≤ w ^ 2 * ((l : ℝ) ^ 2 + 1))
    (hv : 30 * (π / (4 * (√2 - 1)) + 1) * w ≤ γ) :
    ∃ (S : ℓ²(ℤ, ℂ) →L[ℂ] ℓ²(ℤ, ℂ))
      (K : (diagonalOperator fun l : ℤ ↦ γ * (l.natAbs : ℝ) ^ 2).domain →ₗ[ℂ] ℓ²(ℤ, ℂ)),
      IsDomainConjugation (diagonalOperator fun l : ℤ ↦ γ * (l.natAbs : ℝ) ^ 2)
        (relExtension b (fun l : ℤ ↦ γ * (l.natAbs : ℝ) ^ 2) (A + B)) S K ∧
      (∀ (n : ℕ) (x : (diagonalOperator fun l : ℤ ↦ γ * (l.natAbs : ℝ) ^ 2).domain)
        (hx : (cutoffSpace fun l : ℤ ↦ l.natAbs = n).starProjection x ∈
          (diagonalOperator fun l : ℤ ↦ γ * (l.natAbs : ℝ) ^ 2).domain),
        K ⟨_, hx⟩ = (cutoffSpace fun l : ℤ ↦ l.natAbs = n).starProjection (K x)) ∧
      ‖S‖ ≤ 4 * (π / (4 * (√2 - 1)) + 1) * w / γ := by
  have h2 : (0 : ℝ) < √2 - 1 := sub_pos.mpr (Real.one_lt_sqrt_two)
  have hl : ∀ l : ℤ, (l.natAbs : ℝ) ^ 2 - -1 = (l : ℝ) ^ 2 + 1 := fun l ↦ by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs, sub_neg_eq_add]
  have h1 : IsSqrtL2Bounded b (fun l : ℤ ↦ (l.natAbs : ℝ) ^ 2) (-1) (A + B) (w + w) :=
    (IsSqrtL2Bounded.of_basis h.left h.injOn hw fun l ↦ by rw [hl]; exact ha l).add
      (.of_basis h.right h.symm.injOn hw fun l ↦ by rw [hl]; exact ha' l)
  obtain ⟨S, K, h3, -, h4, h5⟩ := exists_isDomainConjugation_of_levels (fun l : ℤ ↦ l.natAbs)
    (f := fun n : ℕ ↦ (n : ℝ) ^ 2) (fun n ↦ sq_nonneg _) hγ h2 sqrt_two_sub_one_le_abs_sqrt_sub h1
    (add_nonneg hw hw) h.basisInner_add_apply (by linarith)
  exact ⟨S, K, h3, h4, h5.trans_eq (by ring)⟩

end AbelianFlux

/-! ### The levels of the Casimir operator of `SU(2)` -/

section Casimir

variable {κ : Type*} {g2 : ℝ}

/-- **All levels of the electric energy `(g² / 2) j (j + 1)` of `SU(2)` at once.** Let the basis
state `k` have the spin `j = n(k) / 2`, with any degeneracy, so that the energy is
`(g² / 8) n (n + 2)`, and let `W` be a bounded self-adjoint operator with `20 π ‖W‖ ≤ g²`. There are
a bounded antihermitian `S` and a bounded self-adjoint `K` that commutes with the projections onto
the spins, with `e^S (H_E + W) e^{-S} = H_E + K` including the domains. -/
theorem exists_all_levels_casimir (n : κ → ℕ) (hg : 0 < g2) {W : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    (hW : IsSelfAdjoint W) (hv : 20 * π * ‖W‖ ≤ g2) :
    ∃ S K : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ),
      IsDomainConjugation (diagonalOperator fun k ↦ g2 / 8 * ((n k : ℝ) * (n k + 2)))
        (W.toLinearMap ∘ₗ
          (diagonalOperator fun k ↦ g2 / 8 * ((n k : ℝ) * (n k + 2))).domain.subtype) S
        (K.toLinearMap ∘ₗ
          (diagonalOperator fun k ↦ g2 / 8 * ((n k : ℝ) * (n k + 2))).domain.subtype) ∧
      IsSelfAdjoint K ∧
      (∀ j : ℕ, Commute (cutoffSpace fun k ↦ n k = j).starProjection K) ∧
      ∀ j : ℕ, ‖(cutoffSpace fun k ↦ n k = j).starProjection * (K - W) *
        (cutoffSpace fun k ↦ n k = j).starProjection‖ ≤ 40 * π * ‖W‖ ^ 2 / g2 := by
  obtain ⟨S, K, h1, -, h3, h4, -, h6⟩ := exists_isDomainConjugation_of_levels_bounded n
    (f := fun n : ℕ ↦ (n : ℝ) * (n + 2)) (γ := g2 / 8) (by positivity) three_pos
    three_le_abs_casimir_sub hW (by linarith)
  refine ⟨S, K, h1, h3, h4, fun j ↦ (h6 j).trans_eq ?_⟩
  field_simp
  ring

/-- **All levels of the electric energy of `SU(2)` under terms that grow with the spin.** With the
notation of `LGT.exists_all_levels_casimir`, let `A` be a symmetric operator on the finite
combinations of a basis with `‖A x‖ ≤ w ‖(2 j + 1) x‖` and `120 (π / 4 + 1) w ≤ g²`. Then
`H_E + A` is transformed by one unitary `e^S` to `H_E + K`, where `K` maps the states of every spin
to themselves. -/
theorem exists_all_levels_casimir_of_growth {M : Type*} [AddCommGroup M] [Module ℂ M]
    {b : Module.Basis κ ℂ M} (n : κ → ℕ) (hg : 0 < g2) {A : Module.End ℂ M} {w : ℝ} (hw : 0 ≤ w)
    (hs : ∀ x y, basisInner b (A x) y = basisInner b x (A y))
    (hA : ∀ x, ‖toL2 b (A x)‖ ≤ w * ‖toL2 b (diagonalEnd b (fun k ↦ ((n k : ℂ) + 1)) x)‖)
    (hv : 120 * (π / 4 + 1) * w ≤ g2) :
    ∃ (S : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ))
      (K : (diagonalOperator fun k ↦ g2 / 8 * ((n k : ℝ) * (n k + 2))).domain →ₗ[ℂ] ℓ²(κ, ℂ)),
      IsDomainConjugation (diagonalOperator fun k ↦ g2 / 8 * ((n k : ℝ) * (n k + 2)))
        (relExtension b (fun k ↦ g2 / 8 * ((n k : ℝ) * (n k + 2))) A) S K ∧
      ∀ (j : ℕ) (x : (diagonalOperator fun k ↦ g2 / 8 * ((n k : ℝ) * (n k + 2))).domain)
        (hx : (cutoffSpace fun k ↦ n k = j).starProjection x ∈
          (diagonalOperator fun k ↦ g2 / 8 * ((n k : ℝ) * (n k + 2))).domain),
        K ⟨_, hx⟩ = (cutoffSpace fun k ↦ n k = j).starProjection (K x) := by
  have h1 : IsSqrtL2Bounded b (fun k ↦ (n k : ℝ) * (n k + 2)) (-1) A w := fun x ↦ by
    have h2 : (fun k ↦ (√((n k : ℝ) * (n k + 2) - -1) : ℂ)) = fun k ↦ (n k : ℂ) + 1 :=
      funext fun k ↦ by
        rw [show (n k : ℝ) * (n k + 2) - -1 = (n k + 1) ^ 2 by ring, Real.sqrt_sq (by positivity)]
        push_cast
        rfl
    rw [h2]
    exact hA x
  obtain ⟨S, K, h3, -, h4, -⟩ := exists_isDomainConjugation_of_levels n
    (f := fun n : ℕ ↦ (n : ℝ) * (n + 2)) (fun n ↦ by positivity) (γ := g2 / 8) (by positivity)
    one_pos one_le_abs_sqrt_casimir_sub h1 hw hs (by rw [mul_one]; linarith)
  exact ⟨S, K, h3, h4⟩

end Casimir

end LGT

end
