/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.StableLocalOrder

/-!
# The toric code in two fields: local indistinguishability near both axes

`H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e`, `b, J > 0`, on the space of all states of
the links of the `L × L` torus.

* `LGT.Z2.HasTwoFieldLocalOrder κ b J h`: for all large `L` four orthonormal eigenvectors with
  energies within `C e^{-c L}` and a gap `g` above them, and every operator with a norm of at most
  `B` on the links of a square of side `r` is a multiple of the identity between them, up to
  `B C_r e^{-c_r L}`. It implies `LGT.Z2.HasTwoFieldOrder`, which says nothing about operators.
* `LGT.Z2.HasTwoFieldLocalOrder.map`: it is carried over by unitary maps that intertwine the two
  Hamiltonians, up to a constant, and map `X_e` and `Z_e` in a square of side `r` to operators in a
  square of side `r + 1`.
* `LGT.Z2.HasTwoFieldLocalOrder.dual`: so it is symmetric under the exchange of the two fields
  together with the exchange of `b` and `J`, since the unitary map of
  `LGTLean/Examples/Z2Square/TwoFieldDuality.lean` maps `X_e` to `Z_{e*}` and `Z_e` to `X_{e*}`
  with `e*` the link of the dual lattice that crosses `e`.
* `LGT.Z2.exists_twoFieldLocalOrder_rectangle`: **for every `κ₀ < l b / 2` there is `h₀ > 0` such
  that this holds in the whole rectangle `|κ| ≤ κ₀`, `|h| ≤ h₀`**, `l` the critical value of the
  `ℤ₂` gauge theory.
* `LGT.Z2.exists_twoFieldLocalPhases`: **the interior of the set of the fields `(κ, h)` with this
  property contains the segments `h = 0`, `|κ| < l b / 2` and `κ = 0`, `|h| < l J / 2`**; the
  property fails for `√(κ² + h²) > 96 e (b + J)`; the set has the symmetries of the region of
  `LGT.Z2.exists_twoFieldPhases`; and every connected set of fields with a point in it and a point
  in strong fields contains a point of its boundary.

The estimates here depend on the side `r` of the square. For uniform estimates on macroscopic
squares see `LGTLean.Examples.Z2Square.MacroscopicOrder`.
The number `h₀` is not explicit. It is not proved that the gap closes at a point of the boundary,
nor that the set here is the same as the set with four levels and a gap.
-/

open Finset Matrix Filter

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.QubitField

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem hadamard_neg_left (x y : ℤˣ) : hadamard (-x) y = ((y : ℤ) : ℝ) * hadamard x y := by
  rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
    simp [hadamard]

/-- A flip on one side of the Hadamard matrix is a sign on the other side. -/
theorem tens_hadamard_flip_left (x y : E → ℤˣ) (e : E) :
    tens (fun _ ↦ hadamard) (x * Pi.mulSingle e (-1)) y =
      ((y e : ℤ) : ℝ) * tens (fun _ ↦ hadamard) x y := by
  have h1 : ∀ i, hadamard ((x * Pi.mulSingle e (-1) : E → ℤˣ) i) (y i) =
      (if i = e then ((y i : ℤ) : ℝ) else 1) * hadamard (x i) (y i) := fun i ↦ by
    by_cases h : i = e
    · subst h
      rw [Pi.mul_apply, Pi.mulSingle_eq_same, mul_neg_one, hadamard_neg_left, ite_eq_left rfl]
    · rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne h, mul_one, ite_eq_right h, one_mul]
  simp only [tens, of_apply, h1]
  rw [prod_mul_distrib, prod_ite_eq' univ e fun i ↦ ((y i : ℤ) : ℝ), ite_eq_left (mem_univ e)]

theorem tens_hadamard_comm (x y : E → ℤˣ) :
    tens (fun _ ↦ hadamard) x y = tens (fun _ ↦ hadamard) y x := by
  simp only [tens, of_apply]
  exact prod_congr rfl fun i _ ↦ congrFun (congrFun hadamard_transpose (y i)) (x i)

end LGT.QubitField

namespace LGT.Z2

open GroupElement LGT.Ising ManyBody

variable {L : ℕ} [NeZero L]

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)

local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ

local notation "ℰ" => (ZMod L × ZMod L) × Bool

/-! ### Local operators under the exchange of the two fields -/

/-- The operator `X_e` reverses the sign of the link `e` in the argument of the wave function. -/
theorem linkFun_linkX (e : ℰ) (φ : 𝓗) (g : 𝒞) :
    linkFun (linkX L e φ) g = linkFun φ (g * Pi.mulSingle e (-1)) := by
  have h1 := linkFun_linkX_prod [e] φ g
  simpa using h1

/-- The exchange of the two fields on the wave functions: the Hadamard transform at every link,
composed with the map to the dual lattice. -/
theorem linkFun_dualEquiv (φ : 𝓗) (g : 𝒞) : linkFun (dualEquiv L φ) g =
    ∑ g' : 𝒞, ((QubitField.tens (fun _ ↦ QubitField.hadamard) (g ∘ crossingLink L) g' : ℝ) : ℂ) *
      linkFun φ g' := by
  have h1 := congrFun (linkEquiv_dualEquiv φ) g
  simp only [linkEquiv_apply] at h1
  exact h1

/-- **The exchange of the fields preserves the inner product.** -/
theorem stateInner_dualEquiv (φ φ' : 𝓗) :
    stateInner L (dualEquiv L φ) (dualEquiv L φ') = stateInner L φ φ' := by
  have h1 : ∀ φ φ' : 𝓗, stateInner L φ φ' = star (linkFun φ) ⬝ᵥ linkFun φ' := fun φ φ' ↦
    stateInner_eq_sum φ φ'
  have h2 : ((QubitField.dualMatrix (crossingLink L)).map ((↑) : ℝ → ℂ))ᴴ =
      (QubitField.dualMatrix (crossingLink L))ᵀ.map ((↑) : ℝ → ℂ) := by
    ext g g'
    simp
  have h3 : ∀ φ : 𝓗, linkFun (dualEquiv L φ) =
      (QubitField.dualMatrix (crossingLink L)).map ((↑) : ℝ → ℂ) *ᵥ linkFun φ := fun φ ↦ by
    simpa only [linkEquiv_apply] using linkEquiv_dualEquiv φ
  rw [h1, h1, h3, h3, Matrix.star_mulVec, h2, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    dual_mul_dual (QubitField.dualMatrix_transpose_mul _), Matrix.one_mulVec]

/-- **`X_e` becomes `Z` on the crossing link.** -/
theorem dualEquiv_linkX (e : ℰ) (φ : 𝓗) :
    dualEquiv L (linkX L e φ) = linkZ L (crossingLink L e) (dualEquiv L φ) := by
  refine linkFun_injective (funext fun g ↦ ?_)
  rw [linkFun_linkZ, linkFun_dualEquiv, linkFun_dualEquiv, mul_sum,
    ← Equiv.sum_comp (Equiv.mulRight (Pi.mulSingle e (-1) : 𝒞))]
  refine sum_congr rfl fun g' _ ↦ ?_
  have h1 : g' * Pi.mulSingle e (-1) * Pi.mulSingle e (-1) = g' := by
    rw [mul_assoc, ← Pi.mulSingle_mul, neg_one_mul, neg_neg, Pi.mulSingle_one, mul_one]
  rw [Equiv.coe_mulRight, linkFun_linkX, h1, QubitField.tens_hadamard_comm,
    QubitField.tens_hadamard_flip_left, QubitField.tens_hadamard_comm]
  push_cast
  rw [mul_assoc]
  rfl

/-- **`Z_e` becomes `X` on the crossing link.** -/
theorem dualEquiv_linkZ (e : ℰ) (φ : 𝓗) :
    dualEquiv L (linkZ L e φ) = linkX L (crossingLink L e) (dualEquiv L φ) := by
  refine linkFun_injective (funext fun g ↦ ?_)
  have h1 : (g * Pi.mulSingle (crossingLink L e) (-1) : 𝒞) ∘ crossingLink L =
      (g ∘ crossingLink L) * Pi.mulSingle e (-1) := funext fun e' ↦ by
    by_cases h : e' = e
    · subst h
      simp
    · simp [h]
  rw [linkFun_linkX, linkFun_dualEquiv, linkFun_dualEquiv, h1]
  refine sum_congr rfl fun g' _ ↦ ?_
  rw [linkFun_linkZ, QubitField.tens_hadamard_flip_left]
  push_cast
  ring

/-- A link in a square lies in every larger square with the same corner. -/
theorem InSquare.mono {v : ZMod L × ZMod L} {r r' : ℕ} (h : r ≤ r') {e : ℰ}
    (H : InSquare v r e) : InSquare v r' e := by
  obtain ⟨i, j, hi, hj, h1⟩ := H
  exact ⟨i, j, hi.trans_le h, hj.trans_le h, h1⟩

/-- The crossing links of a square of side `r` are in a square of side `r + 1`. -/
theorem InSquare.crossingLink_symm {v : ZMod L × ZMod L} {r : ℕ} {e : ℰ} (H : InSquare v r e) :
    InSquare v (r + 1) ((crossingLink L).symm e) := by
  obtain ⟨⟨x, y⟩, t⟩ := e
  obtain ⟨i, j, hi, hj, h1⟩ := H
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  rcases t with _ | _
  · exact ⟨i + 1, j, by omega, by omega, Prod.ext (by
      change v.1 + i + 1 = v.1 + ((i + 1 : ℕ) : ZMod L)
      push_cast
      ring) rfl⟩
  · exact ⟨i, j + 1, by omega, by omega, Prod.ext rfl (by
      change v.2 + j + 1 = v.2 + ((j + 1 : ℕ) : ZMod L)
      push_cast
      ring)⟩

/-! ### The property and unitary maps -/

/-- **Topological order for all local operators** at one point `(κ, h)`: for all large `L` four
orthonormal eigenvectors with exponentially close energies and a uniform gap above them, and every
operator on a square of side `r` with the norm at most `B` is a multiple of the identity between
them up to `B C_r e^{-c_r L}`. -/
def HasTwoFieldLocalOrder (κ b J h : ℝ) : Prop :=
  ∃ C c g : ℝ, 0 < c ∧ 0 < g ∧ ∃ L₀ : ℕ, ∃ (C' c' : ℕ → ℝ) (L' : ℕ → ℕ), (∀ r, 0 < c' r) ∧
    ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∃ ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
        IsLowStates L κ b J h C c g ψ ∧
        ∀ r, L' r ≤ L → ∀ (v : ZMod L × ZMod L), ∀ O ∈ squareAlgebra v r, ∀ B : ℝ, 0 ≤ B →
          HasNormLE O B → IsNearlyScalar ψ O (B * (C' r * Real.exp (-(c' r * L))))

/-- Topological order for all local operators, uniformly for `|h| ≤ h₀`, implies the property at
each of these `h`. -/
theorem HasUniformLocalOrder.hasTwoFieldLocalOrder {κ b J h₀ h : ℝ}
    (H : HasUniformLocalOrder κ b J h₀) (hh : |h| ≤ h₀) : HasTwoFieldLocalOrder κ b J h := by
  obtain ⟨C, c, g, hc, hg, L₀, C', c', L', hc', H⟩ := H
  exact ⟨C, c, g, hc, hg, L₀, C', c', L', hc', fun L _ hL ↦ H L hL h hh⟩

/-- Topological order for all local operators implies four exponentially close levels with a
uniform gap above them. -/
theorem HasTwoFieldLocalOrder.hasTwoFieldOrder {κ b J h : ℝ} (H : HasTwoFieldLocalOrder κ b J h) :
    HasTwoFieldOrder κ b J h := by
  obtain ⟨C, c, g, hc, hg, L₀, _, _, _, _, H⟩ := H
  refine ⟨C, c, g, hc, hg, L₀, fun L _ hL ↦ ?_⟩
  obtain ⟨ψ, ⟨h1, E₀, E, h2, h3⟩, -⟩ := H L hL
  exact ⟨E₀, E, ψ, linearIndependent_of_basisInner_eq_ite _ h1, h2, h3⟩

theorem stateInner_self_eq (φ : 𝓗) :
    stateInner L φ φ = ((∑ g : 𝒞, ‖linkFun φ g‖ ^ 2 : ℝ) : ℂ) := by
  rw [stateInner_eq_sum]
  push_cast
  exact sum_congr rfl fun g _ ↦ by rw [Complex.star_def, Complex.conj_mul']

/-- The low states under a unitary map that intertwines two Hamiltonians up to a constant. -/
theorem IsLowStates.map {κ b J h κ' b' J' h' C c g k : ℝ} {ψ : Fin 4 → 𝓗}
    (H : IsLowStates L κ b J h C c g ψ) (U : 𝓗 ≃ₗ[ℂ] 𝓗)
    (hU : ∀ φ φ', stateInner L (U φ) (U φ') = stateInner L φ φ')
    (hH : ∀ φ, twoFieldHamiltonian L κ' b' J' h' (U φ) =
      U (twoFieldHamiltonian L κ b J h φ + (k : ℂ) • φ)) :
    IsLowStates L κ' b' J' h' C c g fun i ↦ U (ψ i) := by
  obtain ⟨h1, E₀, E, h2, h3⟩ := H
  obtain ⟨-, h4, h5⟩ := levels_of_equiv U hH (e := fun i ↦ E i + k) (x₀ := E₀ + k + g)
    (linearIndependent_of_basisInner_eq_ite _ h1) (fun i ↦ by
      rw [(h2 i).1, ← add_smul]
      push_cast
      rfl) fun φ hφ μ hμ ↦ by
      obtain ⟨x, hx, h6⟩ := h3 φ hφ (μ - k) (by
        have h7 : (μ - k) • φ = μ • φ - (k : ℂ) • φ := sub_smul μ (k : ℂ) φ
        rw [h7]
        exact eq_sub_of_add_eq hμ)
      exact ⟨x + k, by push_cast; linear_combination hx, h6.imp_right fun h7 ↦ by linarith⟩
  exact ⟨fun i j ↦ (hU _ _).trans (h1 i j), E₀ + k, fun i ↦ E i + k,
    fun i ↦ ⟨h4 i, by rw [add_sub_add_right_eq_sub]; exact (h2 i).2⟩, h5⟩

/-- Pull a square observable back by a unitary. A bound on the supports
of the two generators on each link suffices, with no change in operator norm. -/
theorem exists_on_square_of_generators (U : 𝓗 ≃ₗ[ℂ] 𝓗)
    (hU : ∀ φ φ', stateInner L (U φ) (U φ') = stateInner L φ φ')
    {v : ZMod L × ZMod L} {r r' : ℕ}
    (hA : ∀ e : ℰ, InSquare v r e →
      U.symm.conjAlgEquiv ℂ (linkZ L e) ∈ squareAlgebra v r' ∧
      U.symm.conjAlgEquiv ℂ (linkX L e) ∈ squareAlgebra v r')
    {O : Module.End ℂ 𝓗} (hO : O ∈ squareAlgebra v r) {B : ℝ} (hOB : HasNormLE O B) :
    ∃ P ∈ squareAlgebra v r', HasNormLE P B ∧ ∀ φ, U (P φ) = O (U φ) := by
  have h3 : squareAlgebra v r ≤ (squareAlgebra v r').comap
      (U.symm.conjAlgEquiv ℂ).toAlgHom := Algebra.adjoin_le fun O ⟨e, he, h4⟩ ↦ by
    rcases h4 with rfl | rfl
    exacts [(hA e he).1, (hA e he).2]
  have h4 : ∀ φ, U (U.symm.conjAlgEquiv ℂ O φ) = O (U φ) := fun φ ↦ by
    simp [LinearEquiv.conjAlgEquiv]
  have hn : ∀ φ, ∑ g, ‖linkFun (U φ) g‖ ^ 2 = ∑ g, ‖linkFun φ g‖ ^ 2 := fun φ ↦ by
    have h5 := hU φ φ
    rw [stateInner_self_eq, stateInner_self_eq] at h5
    exact_mod_cast h5
  refine ⟨U.symm.conjAlgEquiv ℂ O, h3 hO, fun φ ↦ ?_, h4⟩
  rw [← hn, h4, ← hn φ]
  exact hOB _

/-- **Topological order for all local operators is carried over by unitary maps** that intertwine
two Hamiltonians up to a constant and map local operators to local operators. -/
theorem HasTwoFieldLocalOrder.map {κ b J h κ' b' J' h' : ℝ}
    (H : HasTwoFieldLocalOrder κ b J h)
    (U : ∀ (L : ℕ) [NeZero L], StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool) ≃ₗ[ℂ]
      StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool))
    (k : ∀ (L : ℕ) [NeZero L], ℝ)
    (hU : ∀ (L : ℕ) [NeZero L], ∀ φ φ', stateInner L (U L φ) (U L φ') = stateInner L φ φ')
    (hH : ∀ (L : ℕ) [NeZero L], ∀ φ, twoFieldHamiltonian L κ' b' J' h' (U L φ) =
      U L (twoFieldHamiltonian L κ b J h φ + (k L : ℂ) • φ))
    (hA : ∀ (L : ℕ) [NeZero L], ∀ (v : ZMod L × ZMod L) (r : ℕ) (e : (ZMod L × ZMod L) × Bool),
      InSquare v r e → (U L).symm.conjAlgEquiv ℂ (linkZ L e) ∈ squareAlgebra v (r + 1) ∧
        (U L).symm.conjAlgEquiv ℂ (linkX L e) ∈ squareAlgebra v (r + 1)) :
    HasTwoFieldLocalOrder κ' b' J' h' := by
  obtain ⟨C, c, g, hc, hg, L₀, C', c', L', hc', H⟩ := H
  refine ⟨C, c, g, hc, hg, L₀, fun r ↦ C' (r + 1), fun r ↦ c' (r + 1), fun r ↦ L' (r + 1),
    fun r ↦ hc' _, fun L _ hL ↦ ?_⟩
  obtain ⟨ψ, h1, h2⟩ := H L hL
  refine ⟨fun i ↦ U L (ψ i), h1.map (U L) (hU L) (hH L), fun r hr v O hO B hB hOB ↦ ?_⟩
  obtain ⟨P, hP, hPB, h4⟩ := exists_on_square_of_generators (U L) (hU L) (hA L v r) hO hOB
  obtain ⟨z, h5⟩ := h2 (r + 1) hr v P hP B hB hPB
  refine ⟨z, fun i j ↦ ?_⟩
  have h6 := h5 i j
  rwa [← hU L, h4] at h6

/-- Duality enlarges the side of a square by at most one. -/
theorem dual_square_generators {v : ZMod L × ZMod L} {r : ℕ} (e : ℰ) (he : InSquare v r e) :
    (dualEquiv L).symm.conjAlgEquiv ℂ (linkZ L e) ∈ squareAlgebra v (r + 1) ∧
    (dualEquiv L).symm.conjAlgEquiv ℂ (linkX L e) ∈ squareAlgebra v (r + 1) := by
  constructor
  · have h1 : (dualEquiv L).symm.conjAlgEquiv ℂ (linkZ L e) =
        linkX L ((crossingLink L).symm e) := LinearMap.ext fun φ ↦ (dualEquiv L).injective (by
      rw [dualEquiv_linkX, Equiv.apply_symm_apply]
      simp [LinearEquiv.conjAlgEquiv])
    rw [h1]
    exact Algebra.subset_adjoin ⟨_, he.crossingLink_symm, .inr rfl⟩
  · have h1 : (dualEquiv L).symm.conjAlgEquiv ℂ (linkX L e) =
        linkZ L ((crossingLink L).symm e) := LinearMap.ext fun φ ↦ (dualEquiv L).injective (by
      rw [dualEquiv_linkZ, Equiv.apply_symm_apply]
      simp [LinearEquiv.conjAlgEquiv])
    rw [h1]
    exact Algebra.subset_adjoin ⟨_, he.crossingLink_symm, .inl rfl⟩

/-- **The exchange of the two fields** together with the exchange of the two couplings. -/
theorem HasTwoFieldLocalOrder.dual {κ b J h : ℝ} (H : HasTwoFieldLocalOrder κ b J h) :
    HasTwoFieldLocalOrder h J b κ := by
  exact H.map (fun L _ ↦ dualEquiv L) (fun L _ ↦ (h - κ) * Fintype.card ((ZMod L × ZMod L) × Bool))
    (fun L _ ↦ stateInner_dualEquiv) (fun L _ φ ↦ twoFieldHamiltonian_dualEquiv κ b J h φ)
    fun _ _ _ _ ↦ dual_square_generators

/-- Topological order for all local operators at `(h, J, b, κ)` is equivalent to that at
`(κ, b, J, h)`. -/
theorem hasTwoFieldLocalOrder_dual_iff {κ b J h : ℝ} :
    HasTwoFieldLocalOrder h J b κ ↔ HasTwoFieldLocalOrder κ b J h := ⟨.dual, .dual⟩

theorem linkX_flipLinks (e : ℰ) (φ : 𝓗) :
    linkX L e (flipLinks φ) = flipLinks (linkX L e φ) :=
  linkFun_injective (funext fun g ↦ by
    rw [linkFun_linkX, linkFun_flipLinks, linkFun_flipLinks, linkFun_linkX, neg_mul])

/-- Changing the sign of the second field preserves the square exactly. -/
theorem flip_square_generators {v : ZMod L × ZMod L} {r r' : ℕ} (hr : r ≤ r')
    (e : ℰ) (he : InSquare v r e) :
    flipLinks.symm.conjAlgEquiv ℂ (linkZ L e) ∈ squareAlgebra v r' ∧
    flipLinks.symm.conjAlgEquiv ℂ (linkX L e) ∈ squareAlgebra v r' := by
  constructor
  · have h1 : flipLinks.symm.conjAlgEquiv ℂ (linkZ L e) = (-1 : ℂ) • linkZ L e :=
      LinearMap.ext fun φ ↦ flipLinks.injective (by
        have h2 : flipLinks ((-1 : ℂ) • linkZ L e φ) = linkZ L e (flipLinks φ) := by
          rw [map_smul, linkZ_flipLinks]
          exact neg_one_smul ℂ (flipLinks (linkZ L e φ))
        refine Eq.trans ?_ h2.symm
        simp [LinearEquiv.conjAlgEquiv])
    rw [h1]
    have h2 : linkZ L e ∈ squareAlgebra v r' :=
      Algebra.subset_adjoin ⟨_, he.mono hr, .inl rfl⟩
    exact Subalgebra.smul_mem _ h2 _
  · have h1 : flipLinks.symm.conjAlgEquiv ℂ (linkX L e) = linkX L e :=
      LinearMap.ext fun φ ↦ flipLinks.injective (by
        rw [← linkX_flipLinks]
        simp [LinearEquiv.conjAlgEquiv])
    rw [h1]
    exact Algebra.subset_adjoin ⟨_, he.mono hr, .inr rfl⟩

/-- The property is invariant under `h ↦ -h`. -/
theorem HasTwoFieldLocalOrder.neg_right {κ b J h : ℝ} (H : HasTwoFieldLocalOrder κ b J h) :
    HasTwoFieldLocalOrder κ b J (-h) := by
  refine H.map (fun L _ ↦ flipLinks) (fun _ _ ↦ 0) (fun L _ ↦ stateInner_flipLinks)
    (fun L _ φ ↦ ?_) fun _ _ _ r ↦ flip_square_generators r.le_succ
  · rw [Complex.ofReal_zero, zero_smul, add_zero]
    exact twoFieldHamiltonian_flipLinks κ b J h φ

/-- The property is invariant under `κ ↦ -κ`. -/
theorem HasTwoFieldLocalOrder.neg_left {κ b J h : ℝ} (H : HasTwoFieldLocalOrder κ b J h) :
    HasTwoFieldLocalOrder (-κ) b J h := H.dual.neg_right.dual

/-! ### The phases -/

/-- **Topological order for all local operators in a rectangle around the axis.** Let `l` be the
critical value of the `ℤ₂` gauge theory. For `b, J > 0` and `κ₀ < l b / 2` there is `h₀ > 0` such
that the property holds for all `|κ| ≤ κ₀`, `|h| ≤ h₀`. -/
theorem exists_twoFieldLocalOrder_rectangle : ∃ l : ℝ, 0 < l ∧
    (∀ {κ b : ℝ}, 0 < κ → 0 < b → (HasTopologicalOrder κ b ↔ κ < l * b / 2)) ∧
    ∀ {b J κ₀ : ℝ}, 0 < b → 0 < J → κ₀ < l * b / 2 →
      ∃ h₀ > 0, ∀ κ h : ℝ, |κ| ≤ κ₀ → |h| ≤ h₀ → HasTwoFieldLocalOrder κ b J h := by
  obtain ⟨l, hl, H⟩ := exists_topologicalOrder_iff
  refine ⟨l, hl, fun {κ b} hκ hb ↦ ?_, fun {b J κ₀} hb hJ hκ₀ ↦ ?_⟩
  · have h2 := (H hκ (β := -(b / 2)) (by linarith)).1
    rw [abs_neg, abs_of_pos (by linarith), mul_div_cancel₀ _ two_ne_zero, ← mul_div_assoc] at h2
    exact h2
  · have hβ : -(b / 2) < 0 := by linarith
    have hlb : 0 < l * b / 2 := by positivity
    set κ₁ := (max κ₀ 0 + l * b / 2) / 2 with hκ₁
    have h1 : max κ₀ 0 < l * b / 2 := max_lt hκ₀ hlb
    have h1' : 0 ≤ max κ₀ 0 := le_max_right _ _
    have h2 : κ₀ ≤ κ₁ := by have := le_max_left κ₀ 0; linarith
    have h0 : 0 < κ₁ := by linarith
    have h3 : HasFiniteCriterion κ₁ (-(b / 2)) :=
      hasFiniteCriterion_of_lt (fun ha hβ h2 ↦ ((H ha hβ).2.1 h2).2) h0 hβ (by
        rw [abs_neg, abs_of_pos (by linarith)]
        linarith)
    obtain ⟨h₀, hh₀, h4⟩ := exists_hasUniformLocalOrder h0 hβ hJ h3
    have hb2 : -(2 * -(b / 2)) = b := by ring
    rw [hb2] at h4
    refine ⟨h₀, hh₀, fun κ h hκ hh ↦ ?_⟩
    have key := (h4 |κ| ⟨abs_nonneg κ, hκ.trans h2⟩).hasTwoFieldLocalOrder hh
    rcases abs_choice κ with h5 | h5
    · rwa [h5] at key
    · rw [h5] at key
      simpa using key.neg_left

/-- A connected set that meets a set and its complement meets its frontier. -/
theorem inter_frontier_nonempty {X : Type*} [TopologicalSpace X] {S R : Set X}
    (hS : IsPreconnected S) (h1 : (S ∩ R).Nonempty) (h2 : (S ∩ Rᶜ).Nonempty) :
    (S ∩ frontier R).Nonempty := by
  by_contra hcon
  have hmem : ∀ x ∈ S, x ∈ interior R ∨ x ∈ (closure R)ᶜ := fun x hx ↦ by
    by_contra h3
    rw [not_or, Set.mem_compl_iff, not_not] at h3
    exact hcon ⟨x, hx, h3.2, h3.1⟩
  obtain ⟨p, hp, hp'⟩ := h1
  obtain ⟨q, hq, hq'⟩ := h2
  obtain ⟨x, -, hx, hx'⟩ := hS _ _ isOpen_interior isClosed_closure.isOpen_compl hmem
    ⟨p, hp, (hmem p hp).resolve_right fun h3 ↦ h3 (subset_closure hp')⟩
    ⟨q, hq, (hmem q hq).resolve_left fun h3 ↦ hq' (interior_subset h3)⟩
  exact hx' (subset_closure (interior_subset hx))

/-- The points `(κ, h)` with topological order for all local operators. -/
def localOrderRegion (b J : ℝ) : Set (ℝ × ℝ) := {p | HasTwoFieldLocalOrder p.1 b J p.2}

/-- The region with topological order for all local operators is contained in the region with four
levels and a gap. -/
theorem localOrderRegion_subset (b J : ℝ) : localOrderRegion b J ⊆ orderRegion b J :=
  fun _ h ↦ h.hasTwoFieldOrder

/-- **The phases of the toric code in two fields, with all local operators.** There is a number
`l > 0`, for which the `ℤ₂` gauge theory has topological order if and only if `κ < l b / 2`, such
that for all `b, J > 0`: the interior of the region `localOrderRegion b J` contains the segments
`h = 0`, `|κ| < l b / 2` and `κ = 0`, `|h| < l J / 2`; for `√(κ² + h²) > 96 e (b + J)` there is
one ground state with a gap at least `√(κ² + h²)`, and the point is not in the region; the region
is invariant under `κ ↦ -κ` and `h ↦ -h`, and `(κ, h) ↦ (h, κ)` maps it to the region for
`(J, b)`; and every connected set with points in the region and in strong fields meets its
boundary. -/
theorem exists_twoFieldLocalPhases : ∃ l : ℝ, 0 < l ∧
    (∀ {κ b : ℝ}, 0 < κ → 0 < b → (HasTopologicalOrder κ b ↔ κ < l * b / 2)) ∧
    ∀ {b J : ℝ}, 0 < b → 0 < J →
      Set.Ioo (-(l * b / 2)) (l * b / 2) ×ˢ {0} ⊆ interior (localOrderRegion b J) ∧
      {0} ×ˢ Set.Ioo (-(l * J / 2)) (l * J / 2) ⊆ interior (localOrderRegion b J) ∧
      localOrderRegion b J ⊆ orderRegion b J ∧
      (∀ p : ℝ × ℝ, 96 * Real.exp 1 * (b + J) < √(p.1 ^ 2 + p.2 ^ 2) →
        HasUniqueGap p.1 b J p.2 (√(p.1 ^ 2 + p.2 ^ 2)) ∧ p ∉ localOrderRegion b J) ∧
      (∀ κ h : ℝ, ((-κ, h) ∈ localOrderRegion b J ↔ (κ, h) ∈ localOrderRegion b J) ∧
        ((κ, -h) ∈ localOrderRegion b J ↔ (κ, h) ∈ localOrderRegion b J) ∧
        ((h, κ) ∈ localOrderRegion J b ↔ (κ, h) ∈ localOrderRegion b J)) ∧
      ∀ S : Set (ℝ × ℝ), IsPreconnected S → (S ∩ localOrderRegion b J).Nonempty →
        (∃ q ∈ S, 96 * Real.exp 1 * (b + J) < √(q.1 ^ 2 + q.2 ^ 2)) →
          (S ∩ frontier (localOrderRegion b J)).Nonempty := by
  obtain ⟨l, hl, h1, h2⟩ := exists_twoFieldLocalOrder_rectangle
  -- a point of an axis has a rectangle around it
  have key : ∀ {b J κ : ℝ}, 0 < b → 0 < J → |κ| < l * b / 2 → ∃ r > 0, ∃ h₀ > 0, |κ| < r ∧
      ∀ x y : ℝ, |x| < r → |y| < h₀ → HasTwoFieldLocalOrder x b J y := fun {b J κ} hb hJ hκ ↦ by
    have := abs_nonneg κ
    obtain ⟨h₀, hh₀, h3⟩ := h2 (κ₀ := (|κ| + l * b / 2) / 2) hb hJ (by linarith)
    exact ⟨(|κ| + l * b / 2) / 2, by linarith, h₀, hh₀, by linarith,
      fun x y hx hy ↦ h3 x y hx.le hy.le⟩
  have hopen : ∀ r s : ℝ, IsOpen {p : ℝ × ℝ | |p.1| < r ∧ |p.2| < s} := fun r s ↦
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  refine ⟨l, hl, h1, fun {b J} hb hJ ↦ ?_⟩
  have hstrong : ∀ p : ℝ × ℝ, 96 * Real.exp 1 * (b + J) < √(p.1 ^ 2 + p.2 ^ 2) →
      HasUniqueGap p.1 b J p.2 (√(p.1 ^ 2 + p.2 ^ 2)) ∧ p ∉ localOrderRegion b J := fun p hp ↦ by
    have h4 : 96 * Real.exp 1 * (|b| + |J|) < √(p.1 ^ 2 + p.2 ^ 2) := by
      rwa [abs_of_pos hb, abs_of_pos hJ]
    exact ⟨hasUniqueGap_of_lt h4, fun h5 ↦
      not_hasTwoFieldOrder_of_lt h4 (localOrderRegion_subset b J h5)⟩
  refine ⟨?_, ?_, localOrderRegion_subset b J, hstrong, fun κ h ↦
    ⟨⟨fun h3 ↦ ?_, fun h3 ↦ HasTwoFieldLocalOrder.neg_left h3⟩,
      ⟨fun h3 ↦ ?_, fun h3 ↦ HasTwoFieldLocalOrder.neg_right h3⟩, hasTwoFieldLocalOrder_dual_iff⟩,
    fun S hS hp ⟨q, hq, hq'⟩ ↦ ?_⟩
  · rintro ⟨κ, h⟩ ⟨h4, h5⟩
    obtain rfl : h = 0 := h5
    obtain ⟨r, -, h₀, hh₀, hr, h6⟩ := key hb hJ (abs_lt.2 h4)
    exact mem_interior.2 ⟨{p | |p.1| < r ∧ |p.2| < h₀},
      fun p hp ↦ h6 p.1 p.2 hp.1 hp.2, hopen r h₀, hr, by simpa using hh₀⟩
  · rintro ⟨κ, h⟩ ⟨h4, h5⟩
    obtain rfl : κ = 0 := h4
    obtain ⟨r, -, h₀, hh₀, hr, h6⟩ := key hJ hb (abs_lt.2 h5)
    exact mem_interior.2 ⟨{p | |p.1| < h₀ ∧ |p.2| < r},
      fun p hp ↦ (h6 p.2 p.1 hp.2 hp.1).dual, hopen h₀ r,
      by simpa using hh₀, hr⟩
  · simpa [localOrderRegion] using HasTwoFieldLocalOrder.neg_left h3
  · simpa [localOrderRegion] using HasTwoFieldLocalOrder.neg_right h3
  · exact inter_frontier_nonempty hS hp ⟨q, hq, (hstrong q hq').2⟩

end LGT.Z2

end
