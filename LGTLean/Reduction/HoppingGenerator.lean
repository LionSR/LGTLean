/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.StringEnergy
import LGTLean.Reduction.SecondOrderHopping

/-!
# The first generator of the Schrieffer–Wolff transformation of the hopping term

Let `T_e` be the hopping term of a link `e`, `P_e` the projection onto the states without flux at
`e` and `H_E = Σ_e K_e` the electric energy. If a link variable raises the energy of the state
without flux to the same value `E₁` for all matrix entries
(`LGT.GaugeLink.IsFluxEnergy`), then the generator

`S_e = E₁⁻¹ (T_e P_e - P_e T_e)`

(`LGT.GaugeSystem.hopGenerator`) solves its equation exactly, on the whole space and without a
cutoff:

`[H_E, S_e] = T_e P_e + P_e T_e` (`LGT.GaugeSystem.electric_lie_hopGenerator`).

Since `P_e T_e P_e = 0`, what remains of the hopping term is `(1 - P_e) T_e (1 - P_e)`, which acts
between states with flux at `e` (`LGT.GaugeSystem.hopTerm_sub_lie_hopGenerator`). The second order
on the states without flux at `e` is

`½ P_e [S_e, T_e P_e + P_e T_e] P_e = - E₁⁻¹ P_e T_e² P_e`

(`LGT.GaugeSystem.corner_lie_hopGenerator`), with the value given in
`LGTLean/Reduction/SecondOrderHopping.lean`. The commutators of generators and terms of different
links, and the remainder of the series, are not treated here.

The method is that of the local transformation of Bravyi, DiVincenzo and Loss, arXiv:1105.0675, see
`LGTLean/Net/SchriefferWolff/LocalTerms.lean`; the statements here are elementary identities.
-/

open Finset Matrix ManyBody

noncomputable section

namespace LGT

/-- **The energy of one flux quantum**: `K` vanishes on the states of `p`, and the states
`U_{ab} p` and `(U†)_{ab} p` have the energy `E₁`, from both sides. -/
structure GaugeLink.IsFluxEnergy {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    {D : G →* Matrix n n ℂ} {A : Type*} [Ring A] [Algebra ℂ A] (L : GaugeLink D A) (p K : A)
    (E₁ : ℂ) : Prop where
  K_p : K * p = 0
  p_K : p * K = 0
  K_U : ∀ a b, K * (L.U a b * p) = E₁ • (L.U a b * p)
  K_Urev : ∀ a b, K * (L.Urev a b * p) = E₁ • (L.Urev a b * p)
  U_K : ∀ a b, p * L.U a b * K = E₁ • (p * L.U a b)
  Urev_K : ∀ a b, p * L.Urev a b * K = E₁ • (p * L.Urev a b)

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} {M : Type*}
  [AddCommGroup M] [Module ℂ M] [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra ℂ (AM v)] (S : GaugeSystem Λ D AL AM (Module.End ℂ M)) (τ : ∀ v, AM v)
  [LinearOrder V] [Fintype V]

/-- **The first generator** `S_e = E₁⁻¹ (T_e P_e - P_e T_e)`. -/
def hopGenerator (t : E → ℂ) (e : E) (p : AL e) (E₁ : ℂ) : Module.End ℂ M :=
  E₁⁻¹ • (S.hopTerm τ t e * S.linkEmb e p - S.linkEmb e p * S.hopTerm τ t e)

variable {S τ} {e : E} {p K : AL e} {E₁ : ℂ}

private theorem dressedHop_eigen_right {x y : V} {w : Matrix n n (AL e)}
    (h : ∀ a b, K * (w a b * p) = E₁ • (w a b * p)) :
    S.linkEmb e K * (S.dressedHop τ x ((S.linkEmb e).mapMatrix w) y * S.linkEmb e p) =
      E₁ • (S.dressedHop τ x ((S.linkEmb e).mapMatrix w) y * S.linkEmb e p) := by
  rw [S.dressedHop_link]
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have h1 := (S.commute_linkEmb_jwCreation (τ := τ) e p x a).mul_right
    (S.commute_linkEmb_jwAnnihilation (τ := τ) e p y b)
  rw [mul_assoc, ← h1.eq, ← mul_assoc (S.linkEmb e (w a b)), ← map_mul, ← mul_assoc, ← map_mul, h,
    map_smul, smul_mul_assoc]

private theorem dressedHop_eigen_left {x y : V} {w : Matrix n n (AL e)}
    (h : ∀ a b, p * w a b * K = E₁ • (p * w a b)) :
    S.linkEmb e p * S.dressedHop τ x ((S.linkEmb e).mapMatrix w) y * S.linkEmb e K =
      E₁ • (S.linkEmb e p * S.dressedHop τ x ((S.linkEmb e).mapMatrix w) y) := by
  rw [S.dressedHop_link]
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have h1 := (S.commute_linkEmb_jwCreation (τ := τ) e K x a).mul_right
    (S.commute_linkEmb_jwAnnihilation (τ := τ) e K y b)
  rw [← mul_assoc, ← map_mul, mul_assoc, ← h1.eq, ← mul_assoc, ← map_mul, h, map_smul,
    smul_mul_assoc]

/-- The states `T_e P_e Ψ` have the energy `E₁` at `e`. -/
theorem energy_mul_hopTerm (hK : (S.link e).IsFluxEnergy p K E₁) (t : E → ℂ) :
    S.linkEmb e K * (S.hopTerm τ t e * S.linkEmb e p) =
      E₁ • (S.hopTerm τ t e * S.linkEmb e p) := by
  rw [S.hopTerm_eq_dressedHop, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    mul_smul_comm, dressedHop_eigen_right hK.K_U, dressedHop_eigen_right hK.K_Urev]
  module

theorem hopTerm_mul_energy (hK : (S.link e).IsFluxEnergy p K E₁) (t : E → ℂ) :
    S.linkEmb e p * S.hopTerm τ t e * S.linkEmb e K =
      E₁ • (S.linkEmb e p * S.hopTerm τ t e) := by
  rw [S.hopTerm_eq_dressedHop, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
    smul_mul_assoc, dressedHop_eigen_left hK.U_K, dressedHop_eigen_left hK.Urev_K]
  module

/-- **The equation of the first generator** for the energy of its link. -/
theorem energy_lie_hopGenerator (hK : (S.link e).IsFluxEnergy p K E₁) (hE : E₁ ≠ 0) (t : E → ℂ) :
    S.linkEmb e K * S.hopGenerator τ t e p E₁ - S.hopGenerator τ t e p E₁ * S.linkEmb e K =
      S.hopTerm τ t e * S.linkEmb e p + S.linkEmb e p * S.hopTerm τ t e := by
  have h1 : S.linkEmb e K * S.linkEmb e p = 0 := by rw [← map_mul, hK.K_p, map_zero]
  have h2 : S.linkEmb e p * S.linkEmb e K = 0 := by rw [← map_mul, hK.p_K, map_zero]
  rw [hopGenerator, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, energy_mul_hopTerm hK,
    hopTerm_mul_energy hK, ← mul_assoc, h1, zero_mul, mul_assoc, h2, mul_zero, sub_zero, zero_sub,
    smul_neg, sub_neg_eq_add, ← smul_add, ← smul_add, inv_smul_smul₀ hE]

/-- An operator of another link commutes with the hopping term. -/
theorem commute_linkEmb_hopTerm {e' : E} (h : e' ≠ e) (a : AL e') (t : E → ℂ) :
    Commute (S.linkEmb e' a) (S.hopTerm τ t e) := by
  have h1 : ∀ (x y : V) (w : Matrix n n (AL e)),
      Commute (S.linkEmb e' a) (S.dressedHop τ x ((S.linkEmb e).mapMatrix w) y) := fun x y w ↦ by
    rw [S.dressedHop_link]
    exact Commute.sum_right _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦
      (S.link_commute h _ _).mul_right ((S.commute_linkEmb_jwCreation e' a x i).mul_right
        (S.commute_linkEmb_jwAnnihilation e' a y j))
  rw [S.hopTerm_eq_dressedHop]
  exact ((h1 _ _ _).smul_right _).add_right ((h1 _ _ _).smul_right _)

/-- **The equation of the first generator for the electric energy of all links**:
`[H_E, S_e] = T_e P_e + P_e T_e`. -/
theorem electric_lie_hopGenerator [Fintype E] {K : ∀ e, AL e}
    (hK : (S.link e).IsFluxEnergy p (K e) E₁) (hE : E₁ ≠ 0) (t : E → ℂ) :
    S.electric K * S.hopGenerator τ t e p E₁ - S.hopGenerator τ t e p E₁ * S.electric K =
      S.hopTerm τ t e * S.linkEmb e p + S.linkEmb e p * S.hopTerm τ t e := by
  classical
  have h1 : ∀ e' ∈ univ.erase e, Commute (S.linkEmb e' (K e')) (S.hopGenerator τ t e p E₁) :=
    fun e' he' ↦ by
      have h2 := Finset.ne_of_mem_erase he'
      have h3 := commute_linkEmb_hopTerm (S := S) (τ := τ) h2 (K e') t
      have h4 := S.link_commute h2 (K e') p
      exact ((h3.mul_right h4).sub_right (h4.mul_right h3)).smul_right _
  rw [electric, ← Finset.add_sum_erase _ _ (mem_univ e), add_mul, mul_add,
    (Commute.sum_left _ _ _ h1).eq, add_sub_add_right_eq_sub, energy_lie_hopGenerator hK hE]

/-- **What remains of the hopping term** acts between states with flux at the link. -/
theorem hopTerm_sub_lie_hopGenerator (hp : (S.link e).IsFluxFree p) (t : E → ℂ) :
    S.hopTerm τ t e - (S.hopTerm τ t e * S.linkEmb e p + S.linkEmb e p * S.hopTerm τ t e) =
      (1 - S.linkEmb e p) * S.hopTerm τ t e * (1 - S.linkEmb e p) := by
  have h1 := S.corner_hopTerm (τ := τ) hp t
  have h2 : (1 - S.linkEmb e p) * S.hopTerm τ t e * (1 - S.linkEmb e p) =
      S.hopTerm τ t e - (S.hopTerm τ t e * S.linkEmb e p + S.linkEmb e p * S.hopTerm τ t e) +
        S.linkEmb e p * S.hopTerm τ t e * S.linkEmb e p := by noncomm_ring
  rw [h2, h1, add_zero]

/-- **The second order on the states without flux** from the first generator. -/
theorem corner_lie_hopGenerator (hp : (S.link e).IsFluxFree p) (t : E → ℂ) (E₁ : ℂ) :
    (2⁻¹ : ℂ) • (S.linkEmb e p * (S.hopGenerator τ t e p E₁ *
        (S.hopTerm τ t e * S.linkEmb e p + S.linkEmb e p * S.hopTerm τ t e) -
          (S.hopTerm τ t e * S.linkEmb e p + S.linkEmb e p * S.hopTerm τ t e) *
            S.hopGenerator τ t e p E₁) * S.linkEmb e p) =
      (-E₁⁻¹) • (S.linkEmb e p * (S.hopTerm τ t e * S.hopTerm τ t e) * S.linkEmb e p) := by
  have h1 := S.corner_hopTerm (τ := τ) hp t
  have h2 : S.linkEmb e p * S.linkEmb e p = S.linkEmb e p := by rw [← map_mul, hp.mul_self]
  set P := S.linkEmb e p
  set T := S.hopTerm τ t e
  have h3 : P * ((T * P - P * T) * (T * P + P * T) - (T * P + P * T) * (T * P - P * T)) * P =
      (-2 : ℂ) • (P * (T * T) * P) := by
    have h4 : P * ((T * P - P * T) * (T * P + P * T) - (T * P + P * T) * (T * P - P * T)) * P =
        2 • (P * T * (P * P) * T * P) - 2 • ((P * P) * (T * T) * (P * P)) := by noncomm_ring
    rw [h4, h2, h1, zero_mul, zero_mul]
    module
  rw [hopGenerator, smul_mul_assoc, mul_smul_comm, ← smul_sub, mul_smul_comm, smul_mul_assoc, h3,
    smul_smul, smul_smul]
  congr 1
  ring

end GaugeSystem

end LGT

end
