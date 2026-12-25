/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FermionicKogutSusskind
import LGTLean.Gauge.LinkDressing
import LGTLean.Net.BasisAdjoint
import LGTLean.Reduction.Digital.LinkEntries

/-!
# The energy of a state with large electric field

Let `H = H₀ + γ Σ_c E_c²` be a Hamiltonian of a gauge theory with an arbitrary gauge group, `E_c`
the components of the electric field of one link, and `E₀` a lower bound of its energy. The magnetic
terms, the gauge–matter terms and the electric terms of the other links are in `H₀`; they commute
with the entries of the link variable. This file bounds the energy of a state from below by its
electric field, with constants that do not see `H₀` at all: neither its norm, which is of order
`1/g²` for the magnetic terms, nor the size of the lattice.

*The argument.* Attach to the link an auxiliary static charge and couple it by the link variable
(`LGT.dress`; the stator of Zohar and Cirac, arXiv:1607.03656). The coupling `U` is unitary, so the
energy of `H` in the state `U⁻¹ (y ⊗ |a⟩)` is still at least `E₀`. On the other hand
`⟨a| U (H ⊗ 1) U⁻¹ |a⟩ = H + 2 γ V + γ c`, `V = Σ_c (τ_c)_{aa} E_c`: the auxiliary charge has moved
the electric field and has left everything else in place. After `k` charges

`E₀ ‖y‖² ≤ ⟨y, H y⟩ + 2 k γ ⟨y, V y⟩ + γ (k c + k (k - 1) ν) ‖y‖²`

(`ManyBody.IsEnergyBound.le_of_dressing`). For a state in which `V` is of order `-ν Λ` the choice
`k ≈ Λ` gives an energy above `E₀` of order `γ Λ²`: a bound of the electric field by the energy
that is not lost to the magnetic terms.

This is the statement needed to truncate a compact gauge group, the question raised in
arXiv:1804.02082, outlook. For `U(1)` the link variable is a permutation of the flux basis and the
argument is `LGT.FluxTail.gap_mul_le_form`.

The first part mentions no gauge theory and moves to QICLean once its interface is settled.

## Main definitions

* `ManyBody.IsEnergyBound` — a lower bound of the energy of the states of finite support.

## Main results

* `ManyBody.IsEnergyBound.dressAt` — dressing does not lower the energy below `E₀`.
* `ManyBody.IsEnergyBound.le_of_dressing` — **the electric field is bounded by the energy**.
* `LGT.GaugeSystem.KogutSusskind.commute_fermionicHamiltonian_sub_electric` — everything in a
  Kogut–Susskind Hamiltonian except the electric energy of a link commutes with its link variable.
* `LGT.GaugeSystem.KogutSusskind.le_of_isEnergyBound` — the bound for the Kogut–Susskind
  Hamiltonian with fermions, on every lattice.
-/

open Matrix LGT

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **A lower bound of the energy**: `E₀ ‖y‖² ≤ Re ⟨y, H y⟩` for all `y`, the finite combinations
of the vectors of the orthonormal basis `b`. -/
def IsEnergyBound (b : Module.Basis κ ℂ M) (H : Module.End ℂ M) (E₀ : ℝ) : Prop :=
  ∀ y, E₀ * (basisInner b y y).re ≤ (basisInner b y (H y)).re

variable {b : Module.Basis κ ℂ M} {n : Type*} [Fintype n] [DecidableEq n]
  {U Urev : Matrix n n (Module.End ℂ M)}

/-- The dressed operator in the state `y` is the operator in the states `U⁻¹ (y ⊗ |a⟩)`. -/
theorem basisInner_dressAt (hadj : ∀ i j, IsAdjoint b (Urev i j) (U j i)) (X : Module.End ℂ M)
    (a : n) (y : M) : basisInner b y (dressAt ℂ U Urev a X y) =
      ∑ k, basisInner b (Urev k a y) (X (Urev k a y)) := by
  rw [dressAt_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ (hadj k a y _).symm

/-- **Dressing does not lower the energy below `E₀`.** -/
theorem IsEnergyBound.dressAt (hU : U * Urev = 1) (hadj : ∀ i j, IsAdjoint b (Urev i j) (U j i))
    {H : Module.End ℂ M} {E₀ : ℝ} (h : IsEnergyBound b H E₀) (a : n) :
    IsEnergyBound b (dressAt ℂ U Urev a H) E₀ := fun y ↦ by
  have h1 := basisInner_dressAt hadj 1 a y
  rw [dressAt_one hU, one_apply_eq_self] at h1
  rw [h1, basisInner_dressAt hadj, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ h (Urev k a y)

/-- Dressing with `k` charges does not lower the energy below `E₀`. -/
theorem IsEnergyBound.iterate_dressAt (hU : U * Urev = 1)
    (hadj : ∀ i j, IsAdjoint b (Urev i j) (U j i)) {H : Module.End ℂ M} {E₀ : ℝ}
    (h : IsEnergyBound b H E₀) (a : n) (k : ℕ) :
    IsEnergyBound b ((LGT.dressAt ℂ U Urev a)^[k] H) E₀ := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.dressAt hU hadj a

/-- **The electric field is bounded by the energy.** Let `E₀` be a lower bound of the energy of
`H = H₀ + γ Σ_c E_c²`, `H₀` commuting with the entries of the link variable. Then for every state
`y`, every `k` and every state `a` of the auxiliary charge
`E₀ ‖y‖² ≤ ⟨y, H y⟩ + 2 k γ ⟨y, V y⟩ + γ (k c + k (k - 1) ν) ‖y‖²`, `V = Σ_c (τ_c)_{aa} E_c`,
`c = Σ_c (τ_c²)_{aa}`, `ν = Σ_c (τ_c)_{aa}²`. -/
theorem IsEnergyBound.le_of_dressing (hU : U * Urev = 1) (hU' : Urev * U = 1)
    (hadj : ∀ i j, IsAdjoint b (Urev i j) (U j i)) {ι : Type*} [Fintype ι]
    {E : ι → Module.End ℂ M} {τ : ι → Matrix n n ℂ}
    (hτ : ∀ c a b, E c * U a b - U a b * E c = -∑ k, τ c a k • U k b) {H H₀ : Module.End ℂ M}
    (h₀ : ∀ a b, Commute H₀ (U a b)) {γ : ℝ} (hH : H = H₀ + (γ : ℂ) • ∑ c, E c * E c) {E₀ : ℝ}
    (hE : IsEnergyBound b H E₀) (a : n) {c ν : ℝ} (hc : ∑ c, (τ c * τ c) a a = c)
    (hν : ∑ c, τ c a a * τ c a a = ν) (k : ℕ) (y : M) :
    E₀ * (basisInner b y y).re ≤ (basisInner b y (H y)).re +
      2 * k * γ * (basisInner b y ((∑ c, τ c a a • E c) y)).re +
        γ * (k * c + k * (k - 1) * ν) * (basisInner b y y).re := by
  have h := hE.iterate_dressAt hU hadj a k y
  rw [hH, dressAt_iterate_add_smul hU hU' hτ h₀, ← hH, hc, hν] at h
  refine h.trans (le_of_eq ?_)
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    one_apply_eq_self, map_add, map_add, map_smul, map_smul, Complex.add_re, Complex.add_re,
    smul_eq_mul, smul_eq_mul,
    show (2 * k * γ : ℂ) = ((2 * k * γ : ℝ) : ℂ) by push_cast; rfl,
    show (γ * (k * c + k * (k - 1) * ν) : ℂ) = ((γ * (k * c + k * (k - 1) * ν) : ℝ) : ℂ) by
      push_cast; rfl, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

end ManyBody

/-! ### Kogut–Susskind Hamiltonians -/

namespace LGT

namespace GaugeSystem

namespace KogutSusskind

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra ℂ (AM v)] [Ring 𝒜] [Algebra ℂ 𝒜] {S : GaugeSystem Λ D AL AM 𝒜}
  {P L : Type*} (K : S.KogutSusskind P L) [Fintype V] [Fintype E] [Fintype P] [Fintype L]
  [LinearOrder V] (τ : ∀ v, AM v)

/-- **Everything except the electric energy of the link commutes with its link variable**: the
electric terms of the other links, the masses, the magnetic terms and the hopping terms. -/
theorem commute_fermionicHamiltonian_sub_electric (hS : S.LinkEntriesCommute) (e : E) (a b : n) :
    Commute (K.fermionicHamiltonian τ - S.linkEmb e (K.electric e)) (S.U e a b) := by
  classical
  have hW : ∀ {x y : V} (p : Λ.Path x y) (i j : n),
      Commute (S.U e a b) (S.wilsonLine p i j) := fun p i j ↦
    S.commute_wilsonLine_apply_of_forall (fun e' c d ↦ hS.U_U e e' a b c d)
      (fun e' c d ↦ hS.U_Urev e e' a b c d) p i j
  rw [fermionicHamiltonian_eq, add_sub_right_comm, ← Finset.sum_erase_eq_sub (Finset.mem_univ e)]
  refine .add_left (.sum_left _ _ _ fun e' he ↦ ?_) (.add_left (.sum_left _ _ _ fun v _ ↦ ?_)
    (.add_left (.sum_left _ _ _ fun p _ ↦ .smul_left ?_ _)
      (.sum_left _ _ _ fun h _ ↦ .smul_left ?_ _)))
  · exact S.link_commute (Finset.ne_of_mem_erase he) _ _
  · exact (S.link_matter_commute e v _ _).symm
  · exact (Commute.sum_right _ _ _ fun i _ ↦ hW _ i i).symm
  · exact (S.commute_fermionHopping_of_forall τ
      (fun c ↦ S.commute_linkEmb_jwCreation (τ := τ) e _ _ c) (fun c d ↦ hW _ c d)
      (fun d ↦ S.commute_linkEmb_jwAnnihilation (τ := τ) e _ _ d)).symm

end KogutSusskind

end GaugeSystem

section Module

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {κ M : Type*} [AddCommGroup M] [Module ℂ M] {S : GaugeSystem Λ D AL AM (Module.End ℂ M)}
  {P L : Type*} (K : S.KogutSusskind P L) [Fintype V] [Fintype E] [Fintype P] [Fintype L]
  [LinearOrder V] (τ : ∀ v, AM v)

open ManyBody in
/-- **The electric field of a link is bounded by the energy**, for the Kogut–Susskind Hamiltonian
with fermions on every finite lattice and for every gauge group with commuting link entries. Let
the electric energy of the link `e` be `γ Σ_c E_c²` with `[E_c, U_{ab}] = -Σ_k (T_c)_{ak} U_{kb}`,
and `E₀` a lower bound of the energy. Then for every state `y` of finite support and every `k`
`E₀ ‖y‖² ≤ ⟨y, H y⟩ + 2 k γ ⟨y, V y⟩ + γ (k c + k (k - 1) ν) ‖y‖²`, `V = Σ_c (T_c)_{aa} E_c`. -/
theorem GaugeSystem.KogutSusskind.le_of_isEnergyBound (hS : S.LinkEntriesCommute)
    {b : Module.Basis κ ℂ M} {e : E} (he : (S.link e).IsInvertible)
    (hadj : ∀ i j, IsAdjoint b (S.Urev e i j) (S.U e j i)) {ι : Type*} [Fintype ι] {F : ι → AL e}
    {T : ι → Matrix n n ℂ}
    (hT : ∀ c a b, F c * (S.link e).U a b - (S.link e).U a b * F c =
      -∑ k, T c a k • (S.link e).U k b)
    {γ : ℝ} (hγ : K.electric e = (γ : ℂ) • ∑ c, F c * F c) {E₀ : ℝ}
    (hE : IsEnergyBound b (K.fermionicHamiltonian τ) E₀) (a : n) {c ν : ℝ}
    (hc : ∑ c, (T c * T c) a a = c) (hν : ∑ c, T c a a * T c a a = ν) (k : ℕ) (y : M) :
    E₀ * (basisInner b y y).re ≤ (basisInner b y (K.fermionicHamiltonian τ y)).re +
      2 * k * γ * (basisInner b y (S.linkEmb e (∑ c, T c a a • F c) y)).re +
        γ * (k * c + k * (k - 1) * ν) * (basisInner b y y).re := by
  have h := hE.le_of_dressing (S.U_mul_Urev e he) (S.Urev_mul_U e he) hadj
    (E := fun c ↦ S.linkEmb e (F c)) (τ := T) (γ := γ) (fun c a b ↦ by
      have h1 : ∀ i j, S.U e i j = S.linkEmb e ((S.link e).U i j) := fun _ _ ↦ rfl
      rw [h1, ← map_mul, ← map_mul, ← map_sub, hT, map_neg, map_sum]
      simp only [map_smul, h1])
    (K.commute_fermionicHamiltonian_sub_electric τ hS e)
    (by rw [hγ, map_smul, map_sum]; simp only [map_mul, sub_add_cancel]) a hc hν k y
  rw [map_sum]
  simpa only [map_smul] using h

end Module

end LGT
