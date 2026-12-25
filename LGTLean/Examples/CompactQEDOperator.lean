/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDTorus
import LGTLean.Net.Leakage.Monomial
import LGTLean.Net.SchriefferWolff.DiagonalOperator
import LGTLean.Net.VariationalPrinciple

/-!
# The Hamiltonian of compact QED in plaquette variables as a self-adjoint operator

The Hamiltonian `E_C + (1/g²) Σ_p (1 - cos θ_p) + (g²/2) Σ_p Σ_i (…)²` of compact QED on the `L × L`
torus in the plaquette variables (`LGT.CompactQED.plaquetteHamiltonian`, on the finitely supported
wave functions of the height classes `q`) is extended to `ℓ²(ℤ^P / ℤ(1, …, 1))`: the electric energy
`ω(q)` with its maximal domain, plus the bounded magnetic energy
(`LGT.CompactQED.hamiltonianL2`). It is self-adjoint
(`LGT.CompactQED.isSelfAdjoint_hamiltonianL2`), agrees with the plaquette Hamiltonian on the
finitely supported functions (`LGT.CompactQED.toL2_mem_graph_hamiltonianL2`), and acts by
`(H x)(q) = ω(q) x(q) + g⁻² Σ_p (x(q) - ½ (x(q - δ_p) + x(q + δ_p)))`
(`LGT.CompactQED.hamiltonianL2_apply`).

Source: Bender, Emonts, Zohar and Cirac, arXiv:2006.10038v2, `Hamiltonianref`, lines 163–172.
-/

open Finset LGT.AbelianFlux LGT.SquareTorus ManyBody
open scoped lp

noncomputable section

namespace LGT

namespace CompactQED

variable {L : ℕ} [NeZero L]

/-- The basis of the height classes. -/
abbrev heightBasis (L : ℕ) [NeZero L] : Module.Basis (Heights L ℤ) ℂ (Heights L ℤ →₀ ℂ) :=
  Finsupp.basisSingleOne

/-- The electric energy of a height class, with the offset `E_C`. -/
def electricEnergy (g EC : ℝ) (ε : ZMod L × ZMod L → ℝ) (q : Heights L ℤ) : ℝ :=
  EC + g ^ 2 / 2 * transversalEnergy ε q

/-- The magnetic energy `(1/g²) (1 - cos θ_p)` of a plaquette. -/
def magneticTerm (g : ℝ) (p : ZMod L × ZMod L) : Module.End ℂ (Heights L ℤ →₀ ℂ) :=
  (((g ^ 2)⁻¹ : ℝ) : ℂ) • (1 - (1 / 2 : ℂ) • (raise (plaquetteStep p) + lower (plaquetteStep p)))

theorem isAdjointPair_raise (δ : Heights L ℤ) :
    IsAdjointPair (heightBasis L) (raise δ) (lower δ) (fun _ ↦ 1) (fun _ ↦ 1) (· + δ) (· - δ) where
  left q := by simp
  right q := by simp
  left_inv q _ := by simp
  right_inv q _ := by simp

theorem isL2Bounded_magneticTerm (g : ℝ) (p : ZMod L × ZMod L) :
    IsL2Bounded (heightBasis L) (magneticTerm g p) (2 * (g ^ 2)⁻¹) := by
  have h1 : IsL2Bounded (heightBasis L) 1 1 := fun x ↦ by simp
  have h2 := ((isAdjointPair_raise (plaquetteStep p)).isL2Bounded_add_two zero_le_one
    fun _ ↦ by simp).smul (-(1 / 2 : ℂ))
  have h3 := (h1.add h2).smul (((g ^ 2)⁻¹ : ℝ) : ℂ)
  rw [neg_smul, ← sub_eq_add_neg] at h3
  refine h3.mono (le_of_eq ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  norm_num
  ring

/-- **The Hamiltonian is a diagonal operator plus bounded symmetric terms.** -/
theorem isDiagonalAddTerms_plaquetteHamiltonian (g EC : ℝ) (ε : ZMod L × ZMod L → ℝ) :
    IsDiagonalAddTerms (heightBasis L) (plaquetteHamiltonian g EC ε) (electricEnergy g EC ε)
      (magneticTerm g) fun _ ↦ 2 * (g ^ 2)⁻¹ where
  apply_basis q := by
    simp only [plaquetteHamiltonian, magneticTerm, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, smul_sum, Finsupp.coe_basisSingleOne, diagEnd_single, electricEnergy,
      Finsupp.smul_single, smul_eq_mul]
  nonneg _ := by positivity
  bounded := isL2Bounded_magneticTerm g
  symm p x y := by
    have h0 : (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    have h := (isAdjointPair_raise (plaquetteStep p)).basisInner_add_apply x y
    simp only [magneticTerm, LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self,
      map_smulₛₗ, map_sub, h, h0, Complex.conj_ofReal, RingHom.id_apply]

/-- **The Hamiltonian of compact QED in the plaquette variables on `ℓ²`**, with the domain of the
electric energy. -/
def hamiltonianL2 (g EC : ℝ) (ε : ZMod L × ZMod L → ℝ) :
    ℓ²(Heights L ℤ, ℂ) →ₗ.[ℂ] ℓ²(Heights L ℤ, ℂ) :=
  (extendL2 (heightBasis L) (∑ p, magneticTerm g p) :
    ℓ²(Heights L ℤ, ℂ) →ₗ[ℂ] ℓ²(Heights L ℤ, ℂ)) +ᵥ diagonalOperator (electricEnergy g EC ε)

theorem isSelfAdjoint_hamiltonianL2 (g EC : ℝ) (ε : ZMod L × ZMod L → ℝ) :
    IsSelfAdjoint (hamiltonianL2 g EC ε) :=
  (isDiagonalAddTerms_plaquetteHamiltonian g EC ε).isSelfAdjoint_vadd_diagonalOperator

theorem isFormalAdjoint_hamiltonianL2 (g EC : ℝ) (ε : ZMod L × ZMod L → ℝ) :
    (hamiltonianL2 g EC ε).IsFormalAdjoint (hamiltonianL2 g EC ε) :=
  isFormalAdjoint_self (isSelfAdjoint_hamiltonianL2 g EC ε)

/-- On the finitely supported functions it is the plaquette Hamiltonian. -/
theorem toL2_mem_graph_hamiltonianL2 (g EC : ℝ) (ε : ZMod L × ZMod L → ℝ) (x : Heights L ℤ →₀ ℂ) :
    (toL2 (heightBasis L) x, toL2 (heightBasis L) (plaquetteHamiltonian g EC ε x)) ∈
      (hamiltonianL2 g EC ε).graph :=
  (isDiagonalAddTerms_plaquetteHamiltonian g EC ε).toL2_mem_graph x

/-- The magnetic energy on `ℓ²`. -/
theorem extendL2_magneticTerm_apply (g : ℝ) (x : ℓ²(Heights L ℤ, ℂ)) (q : Heights L ℤ) :
    extendL2 (heightBasis L) (∑ p, magneticTerm g p) x q =
      ((g ^ 2)⁻¹ : ℝ) *
        ∑ p, (x q - 1 / 2 * (x (q - plaquetteStep p) + x (q + plaquetteStep p))) := by
  have hc : ∀ q : Heights L ℤ, Continuous fun x : ℓ²(Heights L ℤ, ℂ) ↦ x q := fun q ↦
    (lp.evalCLM ℂ (fun _ : Heights L ℤ ↦ ℂ) 2 q).continuous
  let F : ℓ²(Heights L ℤ, ℂ) → ℂ := fun x ↦
    ((g ^ 2)⁻¹ : ℝ) * ∑ p, (x q - 1 / 2 * (x (q - plaquetteStep p) + x (q + plaquetteStep p)))
  let F' : ℓ²(Heights L ℤ, ℂ) → ℂ := fun x ↦
    extendL2 (heightBasis L) (∑ p, magneticTerm g p) x q
  suffices h : F' = F from congrFun h x
  have hF' : Continuous F' := (hc q).comp (ContinuousLinearMap.continuous _)
  refine (denseRange_toL2 (heightBasis L)).equalizer hF' ?_ (funext fun u ↦ ?_)
  · exact continuous_const.mul (continuous_finsetSum _ fun p _ ↦
      (hc q).sub (continuous_const.mul ((hc _).add (hc _))))
  · have hb : IsL2Bounded (heightBasis L) (∑ p, magneticTerm g p) _ :=
      IsL2Bounded.sum univ fun p _ ↦ isL2Bounded_magneticTerm g p
    simp only [Function.comp_apply, F, F']
    rw [extendL2_toL2 hb]
    simp only [toL2_apply, Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply, magneticTerm,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
      one_apply_eq_self, ← smul_sum, Finsupp.smul_apply, Finsupp.finsetSum_apply,
      Finsupp.sub_apply, Finsupp.add_apply, smul_eq_mul]
    have h1 : ∀ (δ : Heights L ℤ) (u : Heights L ℤ →₀ ℂ) q, raise δ u q = u (q - δ) :=
      fun δ u q ↦ by
        have := Finsupp.mapDomain_apply_of_injective (add_left_injective δ) u (q - δ)
        rwa [sub_add_cancel] at this
    have h2 : ∀ (δ : Heights L ℤ) (u : Heights L ℤ →₀ ℂ) q, lower δ u q = u (q + δ) :=
      fun δ u q ↦ by
        have := Finsupp.mapDomain_apply_of_injective (sub_left_injective (b := δ)) u (q + δ)
        rwa [add_sub_cancel_right] at this
    simp only [h1, h2]

theorem mem_domain_hamiltonianL2 {g EC : ℝ} {ε : ZMod L × ZMod L → ℝ} {x y : ℓ²(Heights L ℤ, ℂ)}
    (h : ∀ q, y q = electricEnergy g EC ε q * x q) : x ∈ (hamiltonianL2 g EC ε).domain :=
  LinearPMap.mem_domain_of_mem_graph (f := diagonalOperator (electricEnergy g EC ε))
    (mem_graph_diagonalOperator.mpr h)

/-- **The action of the Hamiltonian.** -/
theorem hamiltonianL2_apply (g EC : ℝ) (ε : ZMod L × ZMod L → ℝ)
    (x : (hamiltonianL2 g EC ε).domain) (q : Heights L ℤ) :
    hamiltonianL2 g EC ε x q = electricEnergy g EC ε q * (x : ℓ²(Heights L ℤ, ℂ)) q +
      ((g ^ 2)⁻¹ : ℝ) * ∑ p, ((x : ℓ²(Heights L ℤ, ℂ)) q -
        1 / 2 * ((x : ℓ²(Heights L ℤ, ℂ)) (q - plaquetteStep p) +
          (x : ℓ²(Heights L ℤ, ℂ)) (q + plaquetteStep p))) := by
  have h : hamiltonianL2 g EC ε x = extendL2 (heightBasis L) (∑ p, magneticTerm g p) x +
      diagonalOperator (electricEnergy g EC ε) ⟨x, x.property⟩ := rfl
  rw [h, lp.coeFn_add, Pi.add_apply, add_comm]
  congr 1
  · exact mem_graph_diagonalOperator.mp ((diagonalOperator _).mem_graph ⟨x, x.property⟩) q
  · exact extendL2_magneticTerm_apply g x q

end CompactQED

end LGT

end
