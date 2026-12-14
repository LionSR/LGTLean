/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FermionElimination.AuxiliaryModes
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.RingTheory.Flat.Basic

/-!
# Elimination of fermionic matter: the vacuum of the modes of type II is nonzero

Zohar and Cirac project the transformed Hamiltonian onto the vacuum `|Ω_II⟩` of the modes of
type II, the state annihilated by every `f_ℓ` (lines 205–220 and 257–265 of the source); that
such a state exists is taken for granted there. In the realization of
`LGTLean.Reduction.FermionElimination.AuxiliaryModes` the projection onto this vacuum is the
product `Ω = ∏_ℓ f_ℓ f_ℓ†` of the commuting projections `f_ℓ f_ℓ† = ½(1 + i ζ_{x,ℓ} ζ_{y,ℓ})`
(`LGT.FermionElimination.Setup.vacuum`). This file shows that it is nonzero, so that the
identity `𝒰 H 𝒰† Ω = H̃ Ω` of `LGT.GaugeSystem.globalConj_fermionicHamiltonian` is a statement
about a nonzero operator.

**The argument.** In the complex Clifford algebra of `Σ_k x_k²`, let
`p_i = ½(1 + i γ_{a_i} γ_{b_i})` for pairs of modes `(a_i, b_i)` that are all distinct. The
reflection `γ_{b_i} ↦ -γ_{b_i}`, which fixes the other generators, is an algebra automorphism
(`CliffordAlgebra.map` of an isometry of the form); it sends `p_i` to `1 - p_i` and fixes the
other `p_j`. If `p_i T = 0` for a product `T` of the other `p_j`, applying the reflection gives
`(1 - p_i) T = 0`, hence `T = 0`. By induction the product of all `p_i` is nonzero, since the
Clifford algebra of a form over `ℂ` is nontrivial. No representation of the Clifford algebra is
needed.

In `𝒜 ⊗ Cl` the projections `f_ℓ f_ℓ†` are `1 ⊗ p_ℓ`, since the Klein factors square to one, and
`a ↦ 1 ⊗ a` is injective for a nontrivial `𝒜` over the field `ℂ`.

Source: Zohar and Cirac, arXiv:1805.05347, lines 205–220 (the modes of type II and their vacuum,
`f_h |Ω_II⟩ = f_v |Ω_II⟩ = 0`) and lines 257–265 (the projection onto `Ω_II`).

## Main definitions

* `LGT.FermionElimination.majoranaFlip` — the reflection `γ_k ↦ -γ_k` of the Majorana algebra.
* `LGT.FermionElimination.pairProj` — the projection `½(1 + i γ_a γ_b)`.
* `LGT.FermionElimination.majoranaSetup` — the Majorana modes of the Clifford algebra as a
  `LGT.FermionElimination.Setup` with `P = 1`.

## Main results

* `LGT.FermionElimination.noncommProd_pairProj_ne_zero` — a product of the projections of
  disjoint pairs of Majorana modes is nonzero.
* `LGT.FermionElimination.majoranaSetup_vacuum_ne_zero` — the vacuum projection of the modes of
  type II in the Clifford algebra is nonzero.
* `LGT.GaugeSystem.eliminationSetup_vacuum` — the vacuum projection of a gauge system is
  `1 ⊗ Ω`.
* `LGT.GaugeSystem.eliminationSetup_vacuum_ne_zero` — it is nonzero for nontrivial observables.
-/

open scoped TensorProduct

noncomputable section

namespace LGT

namespace FermionElimination

section Reflection

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The linear map of `ℂ^K` negating the coordinate `k`. -/
def negCoord (k : K) : (K → ℂ) →ₗ[ℂ] K → ℂ :=
  LinearMap.pi fun j ↦ if j = k then -LinearMap.proj j else LinearMap.proj j

omit [Fintype K] in
theorem negCoord_apply (k : K) (v : K → ℂ) (j : K) :
    negCoord k v j = if j = k then -v j else v j := by
  by_cases h : j = k <;> simp [negCoord, h]

/-- Negating a coordinate preserves `Σ_k x_k²`. -/
def negCoordIsometry (k : K) : majoranaForm K →qᵢ majoranaForm K where
  toLinearMap := negCoord k
  map_app' v := by
    simp only [QuadraticMap.weightedSumSquares_apply, Pi.one_apply, one_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change negCoord k v j * negCoord k v j = _
    rw [negCoord_apply]
    split_ifs <;> ring

/-- **The reflection `γ_k ↦ -γ_k`** of the Majorana algebra, fixing the other generators. -/
def majoranaFlip (k : K) : MajoranaAlgebra K →ₐ[ℂ] MajoranaAlgebra K :=
  CliffordAlgebra.map (negCoordIsometry k)

theorem majoranaFlip_majorana (k j : K) :
    majoranaFlip k (majorana j) = if j = k then -majorana j else majorana j := by
  rw [majoranaFlip, majorana, CliffordAlgebra.map_apply_ι]
  have h : negCoordIsometry k (Pi.single j 1) =
      if j = k then -Pi.single j (1 : ℂ) else Pi.single j 1 := by
    ext i
    change negCoord k _ i = _
    rw [negCoord_apply]
    by_cases hjk : j = k <;> by_cases hik : i = k <;> by_cases hij : i = j <;>
      simp_all
  rw [h]
  split_ifs <;> simp

end Reflection

section PairProjections

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- **The projection `½(1 + i γ_a γ_b)`** of a pair of Majorana modes, `f f†` for the fermion
`f = ½(γ_a - i γ_b)` (lines 213–216 of the source). -/
def pairProj (a b : K) : MajoranaAlgebra K :=
  projPlus (Complex.I • (majorana a * majorana b))

/-- The reflection of a mode outside the pair fixes the projection of the pair. -/
theorem majoranaFlip_pairProj_of_ne {a b k : K} (ha : a ≠ k) (hb : b ≠ k) :
    majoranaFlip k (pairProj a b) = pairProj a b := by
  simp [pairProj, projPlus, majoranaFlip_majorana, ha, hb]

/-- The reflection of the second mode of the pair sends `½(1 + i γ_a γ_b)` to `½(1 - i γ_a γ_b)`.
-/
theorem majoranaFlip_pairProj {a b : K} (ha : a ≠ b) :
    majoranaFlip b (pairProj a b) = projMinus (Complex.I • (majorana a * majorana b)) := by
  simp [pairProj, projPlus, projMinus, majoranaFlip_majorana, ha, sub_eq_add_neg]

/-- **A product of the projections of disjoint pairs of Majorana modes is nonzero**: for pairs
`(a i, b i)` with distinct second modes `b i` and no first mode `a i` equal to a second mode `b j`,
`∏_{i ∈ s} ½(1 + i γ_{a i} γ_{b i}) ≠ 0`. -/
theorem noncommProd_pairProj_ne_zero {ι : Type*} {a b : ι → K} (hb : Function.Injective b)
    (hab : ∀ i j, a i ≠ b j) (s : Finset ι) (comm) :
    s.noncommProd (fun i ↦ pairProj (a i) (b i)) comm ≠ 0 := by
  classical
  have : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
    set T := s.noncommProd (fun i ↦ pairProj (a i) (b i))
      (comm.mono fun _ ↦ Finset.mem_insert_of_mem)
    have hT : T ≠ 0 := ih _
    intro h
    have hfix : majoranaFlip (b i) T = T := by
      rw [Finset.map_noncommProd]
      refine Finset.noncommProd_congr rfl (fun j hj ↦ ?_) _
      exact majoranaFlip_pairProj_of_ne (hab j i)
        fun e ↦ hi (hb e ▸ hj)
    have h' := congrArg (majoranaFlip (b i)) h
    rw [map_mul, hfix, majoranaFlip_pairProj (hab i i), map_zero] at h'
    apply hT
    have hsum := projPlus_add_projMinus (Complex.I • (majorana (a i) * majorana (b i)))
    calc T = (projPlus (Complex.I • (majorana (a i) * majorana (b i))) +
          projMinus (Complex.I • (majorana (a i) * majorana (b i)))) * T := by
          rw [hsum, one_mul]
      _ = 0 := by rw [add_mul]; rw [pairProj] at h; rw [h, h', add_zero]

end PairProjections

section MajoranaSetup

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] {Λ : Lattice V E}

/-- **The Majorana modes of the Clifford algebra as a `Setup`**: `c_x = γ_x`,
`ζ_{x,ℓ} = γ_{(x,ℓ)}` and `P = 1`. Its vacuum projection is the factor of the vacuum projection
of a gauge system in the Clifford algebra (`LGT.GaugeSystem.eliminationSetup_vacuum`). -/
def majoranaSetup (O : LinkOrder Λ) : Setup O (MajoranaAlgebra (V ⊕ V × E)) where
  c x := majorana (.inl x)
  ζ x ℓ := majorana (.inr (x, ℓ))
  P _ := 1
  c_mul_self _ := majorana_mul_self _
  ζ_mul_self _ _ _ := majorana_mul_self _
  c_anticomm_c _ _ h := majorana_anticomm (Sum.inl_injective.ne h)
  c_anticomm_ζ _ _ _ _ := majorana_anticomm Sum.inl_ne_inr
  ζ_anticomm_ζ _ _ _ _ _ _ h := majorana_anticomm fun e ↦ h (Sum.inr_injective e)
  parity := { commute _ _ := Commute.refl _, mul_self _ := mul_one _ }
  P_c _ _ := Commute.one_left _
  P_ζ _ _ _ := Commute.one_left _

theorem majoranaSetup_ffDag (O : LinkOrder Λ) (ℓ : E) :
    (majoranaSetup O).ffDag ℓ = pairProj (.inr (Λ.src ℓ, ℓ)) (.inr (Λ.dst ℓ, ℓ)) :=
  rfl

/-- **The vacuum projection of the modes of type II is nonzero** in the Clifford algebra: the
pairs `(ζ_{x,ℓ}, ζ_{y,ℓ})` of the links are disjoint. Source: arXiv:1805.05347, lines 205–220
and 257–265. -/
theorem majoranaSetup_vacuum_ne_zero (O : LinkOrder Λ) : (majoranaSetup O).vacuum ≠ 0 := by
  refine noncommProd_pairProj_ne_zero (a := fun ℓ : E ↦ (.inr (Λ.src ℓ, ℓ) : V ⊕ V × E))
    (b := fun ℓ ↦ .inr (Λ.dst ℓ, ℓ)) (fun ℓ ℓ' h ↦ ?_) (fun ℓ ℓ' h ↦ ?_) _ _
  · exact (Prod.ext_iff.1 (Sum.inr_injective h)).2
  · obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 (Sum.inr_injective h)
    exact O.src_ne_dst ℓ h₁

end MajoranaSetup

end FermionElimination

namespace GaugeSystem

open FermionElimination

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (GS : GaugeSystem Λ D AL AM 𝒜) (τ : ∀ v, AM v) (z : G)
  [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (O : LinkOrder Λ)
  (hτ : ∀ v, τ v * τ v = 1) (hz : z * z = 1)

/-- The projection `f_ℓ f_ℓ†` of a gauge system is `1 ⊗ ½(1 + i γ_{x,ℓ} γ_{y,ℓ})`: the Klein
factors of the two modes cancel. -/
theorem eliminationSetup_ffDag (ℓ : E) :
    (GS.eliminationSetup τ z O hτ hz).ffDag ℓ =
      Algebra.TensorProduct.includeRight ((majoranaSetup O).ffDag ℓ) := by
  have h : (GS.eliminationSetup τ z O hτ hz).ζ (Λ.src ℓ) ℓ *
      (GS.eliminationSetup τ z O hτ hz).ζ (Λ.dst ℓ) ℓ =
      Algebra.TensorProduct.includeRight ((majoranaSetup O).ζ (Λ.src ℓ) ℓ *
        (majoranaSetup O).ζ (Λ.dst ℓ) ℓ) := by
    change GS.auxMode τ _ * GS.auxMode τ _ = _
    rw [auxMode, auxMode, Algebra.TensorProduct.tmul_mul_tmul, GS.jwStringOn_mul_self τ hτ,
      Algebra.TensorProduct.includeRight_apply]
    rfl
  rw [Setup.ffDag, Setup.ffDag, h, map_smul, map_add, map_one, map_smul]

/-- **The vacuum projection of a gauge system** is `1 ⊗ Ω` with `Ω` the vacuum projection in the
Clifford algebra. -/
theorem eliminationSetup_vacuum :
    (GS.eliminationSetup τ z O hτ hz).vacuum =
      Algebra.TensorProduct.includeRight (majoranaSetup O).vacuum := by
  rw [Setup.vacuum, Setup.vacuum]
  exact (Finset.noncommProd_congr rfl (fun ℓ _ ↦ GS.eliminationSetup_ffDag τ z O hτ hz ℓ) _).trans
    (Finset.map_noncommProd _ _ _ _).symm

/-- **The vacuum projection of a gauge system is nonzero** when its algebra of observables is
nontrivial, so the transformed Hamiltonian of
`LGT.GaugeSystem.globalConj_fermionicHamiltonian` acts on a nonzero operator, as the source
assumes. Source: arXiv:1805.05347, lines 205–220 and 257–265. -/
theorem eliminationSetup_vacuum_ne_zero [Nontrivial 𝒜] :
    (GS.eliminationSetup τ z O hτ hz).vacuum ≠ 0 := by
  rw [GS.eliminationSetup_vacuum τ z O hτ hz]
  refine fun h ↦ majoranaSetup_vacuum_ne_zero O ?_
  exact Algebra.TensorProduct.includeRight_injective (algebraMap ℂ 𝒜).injective
    (h.trans (map_zero _).symm)

end GaugeSystem

end LGT

end
