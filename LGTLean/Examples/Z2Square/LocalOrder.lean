/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.LinkCorrelation
import LGTLean.Examples.Z2Square.LocalIndistinguishability
import LGTLean.Examples.Z2Square.TwoFieldOrder
import LGTLean.Net.LevelBlocks

/-!
# The toric code in two fields: the four low states and the field on one link

`H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e` on the space of all states of the links of
the `L × L` torus, `b = 2 |β|`, `κ < l |β|`, `J > 0`, `|h| ≤ h₀`, as in
`LGTLean/Examples/Z2Square/TwoFieldOrder.lean`. Four levels that are close can also come from a
broken symmetry. What tells the two apart are the matrix elements of local operators between the
four states.

* `LGT.Z2.IsLowStates`: `ψ_1, …, ψ_4` are orthonormal eigenvectors with energies within `C e^{-c L}`
  of a number `E₀`, and all eigenvectors outside of their span have an energy of at least `E₀ + g`.
* `LGT.Z2.IsNearlyScalar`: `⟨ψ_i, O ψ_j⟩ = z δ_{ij}` up to `ε`, for a number `z`. So `O` neither
  splits the four levels nor distinguishes the states in their span.
* `LGT.Z2.exists_lowStates_link`: **for all `|h| ≤ h₀`, all large `L` and every link `e`,
  `⟨ψ_i, Z_e ψ_j⟩ = z_e δ_{ij}` up to `C e^{-c L}`**, with constants that do not depend on `h`, `L`
  and `e`.

*Proof.* The sum of `|⟨ψ_i, Z_e ψ_j⟩ - z δ_{ij}|²` over all levels, with the weights
`e^{-L (E_i + E_j)}`, is the variance of `Z_e` at the times `0` and `L` in the state `e^{-2LH}`
(`Matrix.IsHermitian.sum_sq_element`), which is exponentially small
(`LGT.Z2.linkPair_sub_sq_le`).

**Limits.** This is for one operator `Z_e`, not for products or for `X_e`, `W_p`, `A_v`.

## Main definitions

* `LGT.Z2.IsLowStates`, `LGT.Z2.IsNearlyScalar`.

## Main results

* `LGT.Z2.exists_element_link_le`, `LGT.Z2.exists_lowStates_link`.
-/

open Finset Matrix Filter
open scoped Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement LGT.Ising ManyBody

variable {L : ℕ} [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)

local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ

/-- The inner product as a sum over the configurations of the links. -/
theorem stateInner_eq_sum (φ φ' : 𝓗) :
    stateInner L φ φ' = ∑ g : 𝒞, star (linkFun φ g) * linkFun φ' g := by
  classical
  rw [stateInner, basisInner_eq_sum _ (subset_univ _), ← Equiv.sum_comp
    (Equiv.uniqueProd 𝒞 (ZMod L × ZMod L → Unit)).symm]
  rfl

variable (L) in
/-- **The states of four low levels**: orthonormal eigenvectors with energies within `C e^{-c L}` of
`E₀`, and all eigenvectors outside of their span have an energy of at least `E₀ + g`. -/
def IsLowStates (κ b J h C c g : ℝ) (ψ : Fin 4 → 𝓗) : Prop :=
  (∀ i j, stateInner L (ψ i) (ψ j) = if i = j then 1 else 0) ∧
  ∃ (E₀ : ℝ) (E : Fin 4 → ℝ),
    (∀ i, twoFieldHamiltonian L κ b J h (ψ i) = (E i : ℂ) • ψ i ∧
      |E i - E₀| ≤ C * Real.exp (-(c * L))) ∧
    ∀ φ, φ ≠ 0 → ∀ μ : ℂ, twoFieldHamiltonian L κ b J h φ = μ • φ →
      ∃ x : ℝ, μ = x ∧ (φ ∈ Submodule.span ℂ (Set.range ψ) ∨ E₀ + g ≤ x)

/-- **An operator is a multiple of the identity between the given states**, up to `ε`. -/
def IsNearlyScalar (ψ : Fin 4 → 𝓗) (O : Module.End ℂ 𝓗) (ε : ℝ) : Prop :=
  ∃ z : ℂ, ∀ i j, ‖stateInner L (ψ i) (O (ψ j)) - if i = j then z else 0‖ ≤ ε

/-- The states given by an orthonormal eigenbasis of the matrix of the Hamiltonian are
orthonormal. -/
theorem stateInner_eigenstates {κ b J h : ℝ} {Ψ : 𝒞 → 𝓗}
    (hΨ : ∀ i, linkFun (Ψ i) = (isHermitian_fieldMatrix κ b J h).complexEigenfunction i)
    (i j : 𝒞) : stateInner L (Ψ i) (Ψ j) = if i = j then 1 else 0 := by
  have h1 := congrArg (fun x : ℝ ↦ (x : ℂ))
    ((isHermitian_fieldMatrix (L := L) κ b J h).sum_eigenfunction_mul i j)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal, Complex.ofReal_one,
    Complex.ofReal_zero] at h1
  rw [stateInner_eq_sum, hΨ, hΨ]
  refine Eq.trans (sum_congr rfl fun g _ ↦ ?_) h1
  rw [IsHermitian.complexEigenfunction, IsHermitian.complexEigenfunction, ← starRingEnd_apply,
    Complex.conj_ofReal]

/-- The matrix elements of `Z_e` between eigenstates are those of its matrix between the
eigenfunctions. -/
theorem stateInner_linkZ_eigenstates {κ b J h : ℝ} {Ψ : 𝒞 → 𝓗}
    (hΨ : ∀ i, linkFun (Ψ i) = (isHermitian_fieldMatrix κ b J h).complexEigenfunction i)
    (e : (ZMod L × ZMod L) × Bool) (i j : 𝒞) : stateInner L (Ψ i) (linkZ L e (Ψ j)) =
      ((isHermitian_fieldMatrix κ b J h).element (linkZMatrix e) i j : ℂ) := by
  rw [stateInner_eq_sum, IsHermitian.element]
  push_cast
  refine sum_congr rfl fun g _ ↦ ?_
  rw [linkFun_linkZ, hΨ, hΨ, IsHermitian.complexEigenfunction, IsHermitian.complexEigenfunction,
    ← starRingEnd_apply, Complex.conj_ofReal, linkZMatrix, mulVec_diagonal]
  push_cast
  rfl

/-- **The matrix elements of `Z_e` between the lowest levels**, for the matrix `M` of minus the
Hamiltonian: let `w_i = e^{L λ_i - Λ}` for its eigenvalues `λ_i`, and `Σ_i w_i² ≤ 5`. Between the
eigenvectors with `w_i ≥ 1/2` the matrix of `Z_e` is a multiple of the identity up to
`C e^{-c L}`, with the same constants for all `h ∈ [0, h₀]`, `L ≥ L₀` and `e`. -/
theorem exists_element_link_le {κ b J h₀ : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hbox : HasBoxDecay κ b J h₀) : ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L],
      L₀ ≤ L → ∀ h ∈ Set.Icc 0 h₀, ∀ (Λ : ℝ), ∑ i, Real.exp
        (L * (isHermitian_fieldMatrix (L := L) κ b J h).eigenvalues i - Λ) ^ 2 ≤ 5 →
      ∀ e : (ZMod L × ZMod L) × Bool, ∃ y : ℝ, ∀ i j,
        1 / 2 ≤ Real.exp (L * (isHermitian_fieldMatrix (L := L) κ b J h).eigenvalues i - Λ) →
        1 / 2 ≤ Real.exp (L * (isHermitian_fieldMatrix (L := L) κ b J h).eigenvalues j - Λ) →
          |(isHermitian_fieldMatrix (L := L) κ b J h).element (linkZMatrix e) i j -
            if i = j then y else 0| ≤ C * Real.exp (-(c * L)) := by
  obtain ⟨C, c, hC, hc, L₀, H⟩ := linkPair_sub_sq_le hκ hb hJ hbox
  refine ⟨Real.sqrt (20 * C), c / 2, Real.sqrt_nonneg _, by linarith, L₀,
    fun L _ hL h hh Λ hΛ e ↦ ⟨linkMean κ b J (2 * L) h e, fun i j hi hj ↦ ?_⟩⟩
  set hM := isHermitian_fieldMatrix (L := L) κ b J h
  have ht : (linkZMatrix (L := L) e)ᵀ = linkZMatrix e := diagonal_transpose _
  have hee : NormedSpace.exp ((L : ℝ) • fieldMatrix L κ b J h) *
      NormedSpace.exp ((L : ℝ) • fieldMatrix L κ b J h) =
        NormedSpace.exp ((2 * L : ℝ) • fieldMatrix L κ b J h) := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _)]
    congr 1
    module
  have hv := H L hL h hh e
  rw [linkPair, linkMean, ← fieldMatrix, ← hee] at hv
  have h1 := hM.sq_element_le (linkZMatrix e) (u := L) (Λ := Λ) (a := 1 / 2) (K := 5)
    (v := C * Real.exp (-(c * L))) (by norm_num) (by positivity) hΛ (by rw [ht]; exact hv) hi hj
  rw [linkMean, ← fieldMatrix, ← hee]
  refine abs_le_of_sq_le_sq (h1.trans (le_of_eq ?_)) (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul,
    show ((2 : ℕ) : ℝ) * -(c / 2 * L) = -(c * L) by push_cast; ring]
  ring

/-! ### The other sign of the field -/

theorem stateInner_flipLinks (φ φ' : 𝓗) :
    stateInner L (flipLinks φ) (flipLinks φ') = stateInner L φ φ' := by
  rw [stateInner_eq_sum, stateInner_eq_sum, ← Equiv.sum_comp (Equiv.neg 𝒞)]
  refine sum_congr rfl fun g _ ↦ ?_
  rw [linkFun_flipLinks, linkFun_flipLinks, Equiv.neg_apply, neg_neg]

/-- The product of all `X_e` changes the sign of `Z_e`. -/
theorem linkZ_flipLinks (e : (ZMod L × ZMod L) × Bool) (φ : 𝓗) :
    linkZ L e (flipLinks φ) = -flipLinks (linkZ L e φ) := by
  refine linkFun_injective (funext fun g ↦ ?_)
  have h1 : linkFun (-flipLinks (linkZ L e φ)) g = -linkFun (flipLinks (linkZ L e φ)) g := by
    rw [← neg_one_smul ℂ, linkFun_smul, Pi.smul_apply, neg_one_smul]
  rw [h1, linkFun_linkZ, linkFun_flipLinks, linkFun_flipLinks, linkFun_linkZ]
  simp

/-- The low states for `-h` are the flipped ones. -/
theorem IsLowStates.flip {κ b J h C c g : ℝ} {ψ : Fin 4 → 𝓗} (H : IsLowStates L κ b J h C c g ψ) :
    IsLowStates L κ b J (-h) C c g fun i ↦ flipLinks (ψ i) := by
  obtain ⟨h1, E₀, E, h2, h3⟩ := H
  obtain ⟨-, h4, h5⟩ := levels_of_equiv flipLinks (twoFieldHamiltonian_flipLinks κ b J h)
    (linearIndependent_of_basisInner_eq_ite _ h1) (fun i ↦ (h2 i).1) h3
  exact ⟨fun i j ↦ (stateInner_flipLinks _ _).trans (h1 i j), E₀, E,
    fun i ↦ ⟨h4 i, (h2 i).2⟩, h5⟩

theorem IsNearlyScalar.mono {ψ : Fin 4 → 𝓗} {O : Module.End ℂ 𝓗} {ε ε' : ℝ} (hε : ε ≤ ε')
    (H : IsNearlyScalar ψ O ε) : IsNearlyScalar ψ O ε' := by
  obtain ⟨z, H⟩ := H
  exact ⟨z, fun i j ↦ (H i j).trans hε⟩

theorem IsNearlyScalar.flip {ψ : Fin 4 → 𝓗} {e : (ZMod L × ZMod L) × Bool} {ε : ℝ}
    (H : IsNearlyScalar ψ (linkZ L e) ε) :
    IsNearlyScalar (fun i ↦ flipLinks (ψ i)) (linkZ L e) ε := by
  obtain ⟨z, H⟩ := H
  refine ⟨-z, fun i j ↦ ?_⟩
  rw [linkZ_flipLinks, map_neg, stateInner_flipLinks, ← norm_neg]
  refine (le_of_eq (congrArg _ ?_)).trans (H i j)
  split_ifs <;> ring

/-! ### The theorem -/

/-- **The four low states and the field on one link.** `l` is the critical value of the `ℤ₂` gauge
theory. For every `a < l |β|` and every `J > 0` there is `h₀ > 0` such that for all `|h| ≤ h₀` and
all large `L` there are four orthonormal low states as in `LGT.Z2.exists_uniformTwoFieldOrder`, and
for every link `e` the matrix of `Z_e` between them is a multiple of the identity up to
`C e^{-c L}`. The constants do not depend on `h`, `L` or `e`. -/
theorem exists_lowStates_link : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
      (a < l * |β| → ∀ J : ℝ, 0 < J → ∃ h₀ > 0, ∃ C c g : ℝ, 0 < c ∧ 0 < g ∧
        ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ h : ℝ, |h| ≤ h₀ →
          ∃ ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
            IsLowStates L a (2 * |β|) J h C c g ψ ∧
            ∀ e, IsNearlyScalar ψ (linkZ L e) (C * Real.exp (-(c * L)))) := by
  obtain ⟨l, hl, H⟩ := exists_topologicalOrder_iff
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(H ha hβ).1, fun h1 J hJ ↦ ?_⟩⟩
  have hcrit : HasFiniteCriterion a β :=
    hasFiniteCriterion_of_lt (fun ha hβ h2 ↦ ((H ha hβ).2.1 h2).2) ha hβ h1
  obtain ⟨h₀, hh₀, hbox⟩ := exists_hasBoxDecay_of_criterion ha.le hβ hJ hcrit
  have hb : 0 ≤ -(2 * β) := by linarith
  obtain ⟨c₁, g, hc₁, hg, L₁, H₁⟩ := exists_matrixLevels_of_timeStability ha.le hβ hJ hh₀.le hcrit
    (hasTimeStability_of_boxDecay ha.le hb hJ.le hbox)
  obtain ⟨C₂, c₂, hC₂, hc₂, L₂, H₂⟩ := exists_element_link_le ha.le hb hJ.le hbox
  rw [abs_of_neg hβ, mul_neg]
  set b := -(2 * β)
  set C := max 1 C₂ with hC
  set c := min c₁ c₂ with hc
  have hexp : ∀ (L : ℕ) (C' c' : ℝ), 0 ≤ C' → C' ≤ C → c ≤ c' →
      C' * Real.exp (-(c' * L)) ≤ C * Real.exp (-(c * L)) := fun L C' c' h0 h1 h2 ↦ by
    gcongr
  -- the states for `h ≥ 0`
  have key : ∀ (L : ℕ) [NeZero L], max L₁ L₂ ≤ L → ∀ h ∈ Set.Icc 0 h₀,
      ∃ ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
        IsLowStates L a b J h C c g ψ ∧
        ∀ e, IsNearlyScalar ψ (linkZ L e) (C * Real.exp (-(c * L))) := fun L _ hL h hh ↦ by
    obtain ⟨Λ, S, hcard, hnear, hfar, hsum⟩ := H₁ L ((le_max_left _ _).trans hL) h hh
    obtain ⟨Ψ, hΨ⟩ := exists_eigenstates (L := L) a b J h
    let σ : Fin 4 ≃ S := (S.equivFinOfCardEq hcard).symm
    refine ⟨fun j ↦ Ψ (σ j), ⟨fun i j ↦ ?_, -Λ / L,
      fun j ↦ -(isHermitian_fieldMatrix (L := L) a b J h).eigenvalues (σ j),
      fun j ↦ ⟨twoFieldHamiltonian_eigenstate hΨ _, ?_⟩,
      fun φ hφ μ hμ ↦ mem_span_or_le hΨ hfar σ hφ hμ⟩, fun e ↦ ?_⟩
    · rw [stateInner_eigenstates hΨ]
      exact if_congr (Subtype.val_injective.eq_iff.trans σ.injective.eq_iff) rfl rfl
    · have h2 := hexp L 1 c₁ zero_le_one (le_max_left _ _) (min_le_left _ _)
      rw [one_mul] at h2
      exact (hnear _ (σ j).property).1.trans h2
    · obtain ⟨y, h2⟩ := H₂ L ((le_max_right _ _).trans hL) h hh Λ hsum e
      refine ⟨y, fun i j ↦ ?_⟩
      have h3 := (h2 (σ i) (σ j) (hnear _ (σ i).property).2 (hnear _ (σ j).property).2).trans
        (hexp L C₂ c₂ hC₂ (le_max_right _ _) (min_le_right _ _))
      rw [stateInner_linkZ_eigenstates hΨ]
      have h4 : (if i = j then (y : ℂ) else 0) =
          ((if (σ i : (ZMod L × ZMod L) × Bool → ℤˣ) = σ j then y else 0 : ℝ) : ℂ) := by
        rw [apply_ite Complex.ofReal, Complex.ofReal_zero]
        exact if_congr (Subtype.val_injective.eq_iff.trans σ.injective.eq_iff).symm rfl rfl
      rw [h4, ← Complex.ofReal_sub, Complex.norm_real]
      exact h3
  refine ⟨h₀, hh₀, C, c, g, lt_min hc₁ hc₂, hg, max L₁ L₂, fun L _ hL h hh ↦ ?_⟩
  rcases le_total 0 h with h0 | h0
  · exact key L hL h ⟨h0, (le_abs_self h).trans hh⟩
  · obtain ⟨ψ, h2, h3⟩ := key L hL (-h) ⟨neg_nonneg.2 h0, (neg_le_abs h).trans hh⟩
    refine ⟨fun i ↦ flipLinks (ψ i), ?_, fun e ↦ (h3 e).flip⟩
    have h4 := h2.flip
    rwa [neg_neg] at h4

end LGT.Z2
