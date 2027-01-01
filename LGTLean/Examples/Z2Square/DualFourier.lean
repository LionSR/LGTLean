/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.TwistedIsingTrace
import LGTLean.Examples.TorusSeam
import LGTLean.Examples.Z2Square.TorusDuality

/-!
# The twisted Ising Hamiltonians in the basis of the couplings

The twisted dual Hamiltonian `κ Σ_e (1 - ε_s(e) σ^x_p σ^x_q) - β Σ_p σ^z_p` of
`LGTLean/Examples/Z2Square/TorusDuality.lean` acts on states in the basis in which `σ^z` is
diagonal. The transform to the basis of the `σ^x`,

`x̂(U) = Σ_μ χ_U(μ) x(μ)`, `χ_U(μ) = Π_p χ(U_p, μ_p)`,

is a bijection (`LGT.Z2.dualFourierEquiv`), and there the Hamiltonian is, up to the constant
`β L²`, the matrix `-LGT.Ising.twistedMatrix` with the signs of antiperiodic boundary conditions
(`LGT.Z2.dualFourier_twistedDualHamiltonian`). The states with `Π_p σ^z_p = 1` are those that are
invariant under the flip of all spins (`LGT.Z2.mem_dualConstraint_of_even`).
-/

open LGT.GroupElement (sgn)
open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open Ising GroupElement

local notation "ℤ₂" => Multiplicative (ZMod 2)

variable {L : ℕ} [NeZero L]

/-- The two notations for the vertices of the torus. -/
def vertexEquiv (L : ℕ) : ZMod L × ZMod L ≃ (Fin 2 → ZMod L) := (finTwoArrowEquiv (ZMod L)).symm

theorem vertexEquiv_apply (p : ZMod L × ZMod L) : vertexEquiv L p = ![p.1, p.2] := rfl

theorem vertexEquiv_add (p : ZMod L × ZMod L) :
    vertexEquiv L p + Pi.single 0 1 = vertexEquiv L (p.1 + 1, p.2) ∧
      vertexEquiv L p + Pi.single 1 1 = vertexEquiv L (p.1, p.2 + 1) := by
  constructor <;> funext μ <;> fin_cases μ <;> simp [vertexEquiv_apply]

/-- The spinPairing of a group element with a sign: the sign itself or one. -/
def spinPairing (g : ℤ₂) (u : ℤˣ) : ℤˣ := if g = 1 then 1 else u

theorem spinPairing_mul (g : ℤ₂) (u u' : ℤˣ) :
    spinPairing g (u * u') = spinPairing g u * spinPairing g u' := by
  unfold spinPairing
  split_ifs <;> simp

/-- The character `χ_U` of the configurations. -/
def spinCharacter (U : (Fin 2 → ZMod L) → ℤ₂) (μ : ZMod L × ZMod L → ℤˣ) : ℤˣ :=
  ∏ p, spinPairing (U (vertexEquiv L p)) (μ p)

theorem spinCharacter_mul (U : (Fin 2 → ZMod L) → ℤ₂) (μ μ' : ZMod L × ZMod L → ℤˣ) :
    spinCharacter U (μ * μ') = spinCharacter U μ * spinCharacter U μ' := by
  simp only [spinCharacter, Pi.mul_apply, spinPairing_mul, prod_mul_distrib]

/-- The flip of one spin. -/
def flipSpin (p : Fin 2 → ZMod L) (U : (Fin 2 → ZMod L) → ℤ₂) : (Fin 2 → ZMod L) → ℤ₂ :=
  Function.update U p (Multiplicative.ofAdd 1 * U p)

theorem spinCharacter_flipSpin (p : ZMod L × ZMod L) (U : (Fin 2 → ZMod L) → ℤ₂)
    (μ : ZMod L × ZMod L → ℤˣ) :
    spinCharacter (flipSpin (vertexEquiv L p) U) μ = μ p * spinCharacter U μ := by
  have h1 : ∀ (g : ℤ₂) (u : ℤˣ),
      spinPairing (Multiplicative.ofAdd 1 * g) u = u * spinPairing g u := by
    unfold spinPairing
    decide
  rw [spinCharacter, spinCharacter, ← mul_prod_erase _ _ (mem_univ p),
    ← mul_prod_erase _ _ (mem_univ p), flipSpin, Function.update_self, h1, mul_assoc]
  congr 2
  refine prod_congr rfl fun q hq ↦ ?_
  rw [Function.update_of_ne fun h ↦ (ne_of_mem_erase hq) ((vertexEquiv L).injective h)]

/-- The flip of all spins. -/
def flipAll : Equiv.Perm ((Fin 2 → ZMod L) → ℤ₂) :=
  Equiv.mulLeft fun _ ↦ Multiplicative.ofAdd 1

theorem spinCharacter_flipAll (U : (Fin 2 → ZMod L) → ℤ₂) (μ : ZMod L × ZMod L → ℤˣ) :
    spinCharacter (flipAll U) μ = (∏ p, μ p) * spinCharacter U μ := by
  have h1 : ∀ (g : ℤ₂) (u : ℤˣ),
      spinPairing (Multiplicative.ofAdd 1 * g) u = u * spinPairing g u := by
    unfold spinPairing
    decide
  rw [spinCharacter, spinCharacter, ← prod_mul_distrib]
  exact prod_congr rfl fun p _ ↦ h1 _ _

/-- The orthogonality of the characters. -/
theorem sum_spinCharacter (μ : ZMod L × ZMod L → ℤˣ) :
    ∑ U : (Fin 2 → ZMod L) → ℤ₂, ((spinCharacter U μ : ℤ) : ℂ) =
      if μ = 1 then (2 : ℂ) ^ Fintype.card (ZMod L × ZMod L) else 0 := by
  have h1 : ∑ U : (Fin 2 → ZMod L) → ℤ₂, ((spinCharacter U μ : ℤ) : ℂ) =
      ∏ p, ∑ g : ℤ₂, ((spinPairing g (μ p) : ℤ) : ℂ) := by
    rw [prod_univ_sum, Fintype.piFinset_univ,
      ← Equiv.sum_comp ((vertexEquiv L).arrowCongr (Equiv.refl ℤ₂))]
    refine sum_congr rfl fun U _ ↦ ?_
    simp only [spinCharacter, Units.coe_prod, Int.cast_prod, Equiv.arrowCongr_apply,
      Function.comp_apply, Equiv.symm_apply_apply, Equiv.refl_apply]
  have h2 : ∀ u : ℤˣ, ∑ g : ℤ₂, ((spinPairing g u : ℤ) : ℂ) = if u = 1 then 2 else 0 := fun u ↦ by
    have h3 : (univ : Finset ℤ₂) = {1, Multiplicative.ofAdd 1} := by decide
    rw [h3, sum_pair (by decide)]
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp [spinPairing]
      norm_num
    · have h4 : ¬ Multiplicative.ofAdd (1 : ZMod 2) = 1 := by decide
      simp [spinPairing, h4]
  rw [h1, prod_congr rfl fun p _ ↦ h2 (μ p)]
  by_cases h : μ = 1
  · subst h
    simp
  · rw [ite_eq_right h]
    obtain ⟨p, hp⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ p) (ite_eq_right hp)

/-- **The transform to the basis of the couplings.** -/
def dualFourier : DualSpace (ZMod L × ZMod L) →ₗ[ℂ] (((Fin 2 → ZMod L) → ℤ₂) → ℂ) :=
  LinearMap.pi fun U ↦ ∑ μ, ((spinCharacter U μ : ℤ) : ℂ) •
    (FunLike.evalLinearMap ℂ (_ →₀ ℂ) μ ∘ₗ (dualBasis (ZMod L × ZMod L)).repr.toLinearMap)

theorem dualFourier_apply (x : DualSpace (ZMod L × ZMod L)) (U : (Fin 2 → ZMod L) → ℤ₂) :
    dualFourier x U = ∑ μ, ((spinCharacter U μ : ℤ) : ℂ) * (dualBasis _).repr x μ := by
  simp [dualFourier, FunLike.evalLinearMap_apply]

theorem dualFourier_injective : Function.Injective (dualFourier (L := L)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine (dualBasis _).ext_elem fun μ ↦ ?_
  rw [map_zero, _root_.zero_apply]
  have h1 : ∑ U, ((spinCharacter U μ : ℤ) : ℂ) * dualFourier x U =
      2 ^ Fintype.card (ZMod L × ZMod L) * (dualBasis _).repr x μ := by
    simp only [dualFourier_apply, mul_sum]
    rw [sum_comm]
    have h2 : ∀ μ', ∑ U : (Fin 2 → ZMod L) → ℤ₂, ((spinCharacter U μ : ℤ) : ℂ) *
        (((spinCharacter U μ' : ℤ) : ℂ) * (dualBasis _).repr x μ') =
          if μ' = μ then 2 ^ Fintype.card (ZMod L × ZMod L) * (dualBasis _).repr x μ' else 0 :=
      fun μ' ↦ by
        have h3 : ∀ U : (Fin 2 → ZMod L) → ℤ₂, ((spinCharacter U μ : ℤ) : ℂ) *
            (((spinCharacter U μ' : ℤ) : ℂ) * (dualBasis _).repr x μ') =
              ((spinCharacter U (μ * μ') : ℤ) : ℂ) * (dualBasis _).repr x μ' := fun U ↦ by
          rw [spinCharacter_mul]
          push_cast
          ring
        have h4 : μ * μ' = 1 ↔ μ' = μ := by
          rw [mul_eq_one_iff_inv_eq, eq_comm]
          have : μ⁻¹ = μ := funext fun p ↦ Int.units_inv_eq_self _
          rw [this]
        rw [sum_congr rfl fun U _ ↦ h3 U, ← sum_mul, sum_spinCharacter]
        simp only [h4]
        split_ifs <;> simp
    rw [sum_congr rfl fun μ' _ ↦ h2 μ']
    simp
  rw [hx] at h1
  simp only [Pi.zero_apply, mul_zero, sum_const_zero] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (by positivity)

/-- The transform as a linear equivalence. -/
def dualFourierEquiv : DualSpace (ZMod L × ZMod L) ≃ₗ[ℂ] (((Fin 2 → ZMod L) → ℤ₂) → ℂ) := by
  have : FiniteDimensional ℂ (DualSpace (ZMod L × ZMod L)) :=
    Module.Finite.of_basis (dualBasis _)
  refine LinearEquiv.ofInjectiveOfFinrankEq dualFourier dualFourier_injective ?_
  rw [Module.finrank_eq_card_basis (dualBasis (ZMod L × ZMod L)),
    Module.finrank_fintype_fun_eq_card]
  exact Fintype.card_congr ((vertexEquiv L).arrowCongr signEquiv.symm)

theorem dualFourierEquiv_apply (x : DualSpace (ZMod L × ZMod L)) :
    dualFourierEquiv x = dualFourier x := rfl

/-- **The dual constraint**: a state whose transform is even has `Π_p σ^z_p = 1`. -/
theorem mem_dualConstraint_of_even {x : DualSpace (ZMod L × ZMod L)}
    (h : ∀ U, dualFourier x (flipAll U) = dualFourier x U) : x ∈ dualConstraint L := by
  have h1 : dualParity x = x := by
    refine dualFourier_injective (funext fun U ↦ ?_)
    rw [← h U, dualFourier_apply, dualFourier_apply]
    refine sum_congr rfl fun μ _ ↦ ?_
    have h2 := (dualBasis _).repr_apply_eq_mul_of_apply_eq_smul dualParity
      (fun μ ↦ (((∏ p, μ p : ℤˣ) : ℤ) : ℂ)) dualParity_dualBasis x μ
    rw [h2, spinCharacter_flipAll]
    push_cast
    ring
  rw [dualConstraint, LinearMap.mem_ker, LinearMap.sub_apply, h1, one_apply_eq_self, sub_self]

/-! ### The Hamiltonian -/

theorem dualFourier_dualZ (p : ZMod L × ZMod L) (x : DualSpace (ZMod L × ZMod L))
    (U : (Fin 2 → ZMod L) → ℤ₂) :
    dualFourier (dualZ p x) U = dualFourier x (flipSpin (vertexEquiv L p) U) := by
  rw [dualFourier_apply, dualFourier_apply]
  refine sum_congr rfl fun μ _ ↦ ?_
  have h2 := (dualBasis _).repr_apply_eq_mul_of_apply_eq_smul (dualZ p)
    (fun μ ↦ ((μ p : ℤ) : ℂ)) (dualZ_dualBasis p) x μ
  rw [h2, spinCharacter_flipSpin]
  push_cast
  ring

/-- The first end of the dual link of a link, and its direction. -/
def dualLink (e : (ZMod L × ZMod L) × Bool) : (Fin 2 → ZMod L) × Fin 2 :=
  if e.2 then (vertexEquiv L (e.1.1 - 1, e.1.2), 0) else (vertexEquiv L (e.1.1, e.1.2 - 1), 1)

theorem dualLink_end (e : (ZMod L × ZMod L) × Bool) :
    (dualLink e).1 + Pi.single (dualLink e).2 1 = vertexEquiv L e.1 := by
  obtain ⟨⟨a, b⟩, d⟩ := e
  cases d
  · exact (vertexEquiv_add (a, b - 1)).2.trans (by simp)
  · exact (vertexEquiv_add (a - 1, b)).1.trans (by simp)

/-- The dual links. -/
def dualLinkEquiv : (ZMod L × ZMod L) × Bool ≃ (Fin 2 → ZMod L) × Fin 2 :=
  Equiv.ofBijective dualLink <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun e e' h ↦ ?_, ?_⟩
    · have h1 := dualLink_end e
      rw [h, dualLink_end e'] at h1
      have h2 : (dualLink e).2 = (dualLink e').2 := by rw [h]
      refine Prod.ext ((vertexEquiv L).injective h1).symm ?_
      obtain ⟨v, d⟩ := e
      obtain ⟨v', d'⟩ := e'
      cases d <;> cases d' <;> simp [dualLink] at h2 ⊢
    · simp [Fintype.card_prod, sq]

/-- The dual bond of a link in the basis of the couplings. -/
theorem spinCharacter_bondSign (U : (Fin 2 → ZMod L) → ℤ₂) (e : (ZMod L × ZMod L) × Bool) :
    ((spinCharacter U (bondSign (squareTorus L) (squareTorusPlaquettes L) e) : ℤ) : ℂ) =
      ((sgn (U (dualLink e).1) * sgn (U ((dualLink e).1 + Pi.single (dualLink e).2 1)) : ℝ) :
        ℂ) := by
  have h1 : ∀ p, spinCharacter U (Pi.mulSingle p (-1)) =
      signEquiv (U (vertexEquiv L p)) := fun p ↦ by
    rw [spinCharacter, prod_eq_single p]
    · rw [Pi.mulSingle_eq_same]
      generalize U (vertexEquiv L p) = g
      revert g
      unfold spinPairing
      decide
    · intro q _ hq
      rw [Pi.mulSingle_eq_of_ne hq, spinPairing, ite_self]
    · exact fun h ↦ (h (mem_univ _)).elim
  obtain ⟨q, hq⟩ : ∃ q, vertexEquiv L q = (dualLink e).1 := (vertexEquiv L).surjective _
  have h2 : bondSign (squareTorus L) (squareTorusPlaquettes L) e =
      Pi.mulSingle q (-1) * Pi.mulSingle e.1 (-1) := by
    have h3 := fluxMap_mul_mulSingle (squareTorus L) (squareTorusPlaquettes L) 1 e
    have h4 : fluxMap (squareTorus L) (squareTorusPlaquettes L) 1 = 1 := funext fun v ↦ by
      rw [fluxMap_torus]
      simp [plaquetteSign]
    rw [h4, one_mul, one_mul] at h3
    rw [← h3]
    funext v
    rw [fluxMap_torus, Pi.mul_apply]
    obtain ⟨⟨a, b⟩, d⟩ := e
    obtain ⟨v₁, v₂⟩ := v
    cases d
    · have hq' : q = (a, b - 1) := (vertexEquiv L).injective hq
      subst hq'
      simp only [plaquetteSign, Pi.mulSingle_apply, Prod.mk.injEq, and_true, Bool.true_eq_false,
        and_false, ite_false, mul_one, eq_sub_iff_add_eq]
      rw [mul_comm]
    · have hq' : q = (a - 1, b) := (vertexEquiv L).injective hq
      subst hq'
      simp only [plaquetteSign, Pi.mulSingle_apply, Prod.mk.injEq, and_true, Bool.false_eq_true,
        and_false, ite_false, mul_one, one_mul, eq_sub_iff_add_eq]
  rw [h2, spinCharacter_mul, h1, h1, hq, dualLink_end, sgn, sgn]
  push_cast
  rfl

theorem dualFourier_dualBond (e : (ZMod L × ZMod L) × Bool) (x : DualSpace (ZMod L × ZMod L))
    (U : (Fin 2 → ZMod L) → ℤ₂) :
    dualFourier (dualBond (squareTorus L) (squareTorusPlaquettes L) e x) U =
      ((sgn (U (dualLink e).1) * sgn (U ((dualLink e).1 + Pi.single (dualLink e).2 1)) : ℝ) :
        ℂ) * dualFourier x U := by
  rw [← spinCharacter_bondSign, dualFourier_apply, dualFourier_apply, mul_sum]
  let τ : (ZMod L × ZMod L → ℤˣ) ≃ (ZMod L × ZMod L → ℤˣ) :=
    Equiv.mulRight (bondSign (squareTorus L) (squareTorusPlaquettes L) e)
  rw [← Equiv.sum_comp τ]
  refine sum_congr rfl fun μ _ ↦ ?_
  have h2 := (dualBasis _).repr_apply_eq_of_apply_eq_basis
    (dualBond (squareTorus L) (squareTorusPlaquettes L) e) τ (dualBond_dualBasis _ _ e) x μ
  rw [h2]
  change ((spinCharacter U (μ * bondSign (squareTorus L)
    (squareTorusPlaquettes L) e) : ℤ) : ℂ) * _ = _
  rw [spinCharacter_mul]
  push_cast
  ring

/-- The twist of a sector as antiperiodic boundary conditions. -/
theorem twistSign_eq (s : ℤˣ × ℤˣ) (e : (ZMod L × ZMod L) × Bool) :
    twistSign s e = torusSign ![s.2, s.1] (dualLink e) := by
  obtain ⟨⟨a, b⟩, d⟩ := e
  obtain ⟨s₁, s₂⟩ := s
  rw [twistSign, winding_mulSingle]
  cases d
  · simp only [dualLink, torusSign, vertexEquiv_apply, sectorSign, signPairing]
    by_cases h : b = 0 <;> simp [h]
  · simp only [dualLink, torusSign, vertexEquiv_apply, sectorSign, signPairing]
    by_cases h : a = 0 <;> simp [h]

/-- The action of the matrix. -/
theorem twistedMatrix_mulVec (J : (Fin 2 → ZMod L) × Fin 2 → ℤˣ) (κ b : ℝ)
    (f : ((Fin 2 → ZMod L) → ℤ₂) → ℂ) (U : (Fin 2 → ZMod L) → ℤ₂) :
    ((twistedMatrix J κ b).map ((↑) : ℝ → ℂ)).mulVec f U =
      -(b * ∑ p, (f U - f (flipSpin p U))) + isingPotential J κ U * f U := by
  rw [twistedMatrix, ← GroupFold.energy_eq_map, GroupFold.energy_mulVec]
  congr 4
  funext p
  have huniv : (univ : Finset ℤ₂) = {1, Multiplicative.ofAdd 1} := by decide
  have hne : (1 : ℤ₂) ≠ Multiplicative.ofAdd 1 := by decide
  have hsum : ∀ f : ℤ₂ → ℝ, ∑ g, f g = f 1 + f (Multiplicative.ofAdd 1) := fun f ↦ by
    rw [huniv, sum_pair hne]
  have w0 : cyclicWeight 2 (1 : ℤ₂) = 0 := by
    unfold cyclicWeight
    exact ite_eq_right (by decide)
  have w1 : cyclicWeight 2 (Multiplicative.ofAdd 1) = 1 := by
    unfold cyclicWeight
    exact ite_eq_left (by decide)
  have c0 : ClassHeat.laplace (cyclicWeight 2) 1 = 1 := by
    rw [ClassHeat.laplace, ite_eq_left rfl, hsum, w0, w1]
    norm_num
  have c1 : ClassHeat.laplace (cyclicWeight 2) (Multiplicative.ofAdd 1) = -1 := by
    rw [ClassHeat.laplace, ite_eq_right hne.symm, w1]
    norm_num
  rw [GroupFold.linkOp, huniv, sum_pair hne, c0, c1, inv_one, one_mul, Function.update_eq_self]
  have h1 : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd 1 := by decide
  rw [h1, flipSpin]
  push_cast
  ring

/-- **The twisted dual Hamiltonian in the basis of the couplings.** -/
theorem dualFourier_twistedDualHamiltonian (s : ℤˣ × ℤˣ) (κ b : ℝ)
    (x : DualSpace (ZMod L × ZMod L)) :
    dualFourier (twistedDualHamiltonian s κ b x) =
      -((twistedMatrix (torusSign (l := L) ![s.2, s.1]) κ b).map ((↑) : ℝ → ℂ)).mulVec
        (dualFourier x) - ((b * L ^ 2 : ℝ) : ℂ) • dualFourier x := by
  funext U
  rw [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, twistedMatrix_mulVec]
  simp only [twistedDualHamiltonian, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    one_apply_eq_self, map_sub, map_smul, map_sum, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply,
    dualFourier_dualZ, dualFourier_dualBond, smul_eq_mul]
  have h1 : ∑ e : (ZMod L × ZMod L) × Bool, (dualFourier x U - ((twistSign s e : ℤ) : ℂ) *
      (((sgn (U (dualLink e).1) * sgn (U ((dualLink e).1 + Pi.single (dualLink e).2 1)) : ℝ) :
        ℂ) * dualFourier x U)) = (∑ e : (Fin 2 → ZMod L) × Fin 2,
          (1 - ((sgnR (torusSign ![s.2, s.1] e) *
            (sgn (U e.1) * sgn (U (e.1 + Pi.single e.2 1))) : ℝ) : ℂ))) * dualFourier x U := by
    rw [← Equiv.sum_comp dualLinkEquiv, sum_mul]
    refine sum_congr rfl fun e _ ↦ ?_
    change _ = (1 - ((sgnR (torusSign ![s.2, s.1] (dualLink e)) * (sgn (U (dualLink e).1) *
      sgn (U ((dualLink e).1 + Pi.single (dualLink e).2 1))) : ℝ) : ℂ)) * _
    rw [twistSign_eq, sgnR]
    push_cast
    ring
  have h2 : ∑ p : ZMod L × ZMod L, dualFourier x (flipSpin (vertexEquiv L p) U) =
      ∑ p : Fin 2 → ZMod L, dualFourier x (flipSpin p U) :=
    Equiv.sum_comp (vertexEquiv L) fun p ↦ dualFourier x (flipSpin p U)
  have h3 : ∑ p : Fin 2 → ZMod L, (dualFourier x U - dualFourier x (flipSpin p U)) =
      L ^ 2 * dualFourier x U - ∑ p : Fin 2 → ZMod L, dualFourier x (flipSpin p U) := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rfl
  rw [h1, h2, h3, isingPotential]
  push_cast
  ring

end LGT.Z2

end
