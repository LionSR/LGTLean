/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ClusteringGap
import LGTLean.Examples.IsingTwoTimes
import LGTLean.Net.SignedInfluence

/-!
# The gap of a quantum Ising model with arbitrary signs is at least that of the ferromagnet

Spins on the vertices `V` of a finite graph with links `E`, couplings `K_e ≥ 0`, signs `J_e = ±1`,
and a transverse field `b > 0`:

`H_J = Σ_e K_e (1 - J_e σ_{src e} σ_{dst e}) + b Σ_p (1 - F_p)`, `F_p` the flip of the spin at `p`

(`LGT.Ising.graphMatrix` is `-H_J`). The lowest level of `H_J` is simple for every `J`.

**Theorem** (`LGT.Ising.graphMatrix_gap`). Let `E₀` be the lowest level of the ferromagnet `H_1`,
and let all its levels with an eigenvector that is odd under the flip of all spins be at least
`E₀ + g`.
Then for **all signs `J`** all levels of `H_J` but the lowest one are at least `g` above it. In
particular the gap of `H_J` is at least that of `H_1` (`LGT.Ising.graphMatrix_gap_of_gap`). The
ferromagnet may have stronger couplings than `H_J`.

*Proof.* Correlations in time of functions of the spins are correlations of a classical model, with
signs, on the product of the graph with a circle. Those of the times `0` and `K` are at most the sum
of the magnetizations at the time `K` of the ferromagnet with all spins fixed to `+` at the time `0`
(`LGT.Ising.abs_signedMean_mul_sub_le_magnetization`, due to C. M. Newman). A spin is odd, so the
magnetization decays with the rate `g`. The rate is a bound for the gap of `H_J`
(`LGT.eigenvalue_le_of_clustering`).

**Literature.** That the ferromagnet has the smallest gap, over all signs of the couplings and also
over real longitudinal fields, which are not treated here, is stated in the abstract of X. Cao and
W. Xiao, *Ferromagnets Minimize the Transverse-Field Ising Gap*, December 2026,
doi:10.20944/preprints202612.1660.v1. Only the abstract was available, so the two statements and
the two proofs are not compared.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Matrix Filter LGT.FieldResponse
open scoped Topology Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

open GroupElement

local notation "ℤ₂" => Multiplicative (ZMod 2)

/-! ### Fixed spins -/

/-- The mean of a spin if the spins in `B` are fixed to `+`: their couplings are fields. -/
theorem coupledMean_sdiff_eq {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {S : E → Finset V} {t : E → ℝ} {B : Finset V} {x : V} (hx : x ∉ B) :
    coupledMean (fun e ↦ S e \ B) t (spin {x}) =
      (∑ σ : V → ℤˣ, (if ∀ b ∈ B, σ b = 1 then 1 else 0) * spin {x} σ * coupledWeight S t σ) /
        ∑ σ : V → ℤˣ, (if ∀ b ∈ B, σ b = 1 then 1 else 0) * coupledWeight S t σ := by
  set c : ℝ := ∑ τ : V → ℤˣ, if ∀ b ∈ B, τ b = 1 then 1 else 0 with hc
  have hc0 : 0 < c := sum_pos' (fun τ _ ↦ by split_ifs <;> norm_num)
    ⟨1, mem_univ _, by simp⟩
  have hN : (0 : ℝ) < Fintype.card (V → ℤˣ) := Nat.cast_pos.2 Fintype.card_pos
  have key : ∀ F : (V → ℤˣ) → ℝ, c * ∑ σ, F (glue B 1 σ) =
      Fintype.card (V → ℤˣ) * ∑ σ, (if ∀ b ∈ B, σ b = 1 then 1 else 0) * F σ := fun F ↦ by
    rw [← sum_glue B, hc, sum_mul]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun σ _ ↦ ?_
    have h1 : (∀ b ∈ B, glue B τ σ b = 1) ↔ ∀ b ∈ B, τ b = 1 :=
      forall₂_congr fun b hb ↦ by simp [glue, hb]
    simp only [h1]
    by_cases h : ∀ b ∈ B, τ b = 1
    · congr 2
      funext v
      by_cases hv : v ∈ B
      · simp [glue, hv, h v hv]
      · simp [glue, hv]
    · rw [ite_eq_right h, zero_mul, zero_mul]
  have hw : ∀ σ, coupledWeight (fun e ↦ S e \ B) t σ = coupledWeight S t (glue B 1 σ) :=
    fun σ ↦ by
      have h1 := coupledWeight_glue S t (fun _ ↦ 1) B 1 σ
      have h2 : ∀ e, sgnR (glueSigns S B 1 (fun _ ↦ 1) e) * t e = t e := fun e ↦ by
        simp [glueSigns, sgnR]
      have h3 : ∀ e : E, sgnR 1 * t e = t e := fun e ↦ by simp [sgnR]
      simp only [h2, h3] at h1
      exact h1.symm
  have hs : ∀ σ : V → ℤˣ, spin {x} σ = spin {x} (glue B 1 σ) := fun σ ↦ by
    simp [spin, glue, hx]
  have h1 := key fun σ ↦ spin {x} σ * coupledWeight S t σ
  have h2 := key (coupledWeight S t)
  simp only [← hw, ← hs, ← mul_assoc] at h1 h2
  rw [coupledMean, ← mul_div_mul_left _ _ hc0.ne', h1, h2, mul_div_mul_left _ _ hN.ne']

/-! ### The model on a graph -/

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- The couplings of the spins, with signs. -/
def graphPotential (src dst : E → V) (J : E → ℤˣ) (K : E → ℝ) (U : V → ℤ₂) : ℝ :=
  -∑ e, K e * (1 - sgnR (J e) * (signR (U (src e)) * signR (U (dst e))))

/-- The matrix `-H_J`. -/
def graphMatrix (src dst : E → V) (J : E → ℤˣ) (K : E → ℝ) (b : ℝ) :
    Matrix (V → ℤ₂) (V → ℤ₂) ℝ :=
  GroupFold.realEnergy (ClassHeat.laplace (cyclicWeight 2)) b (graphPotential src dst J K)

/-- The flip of all spins. -/
def flipGraph : Equiv.Perm (V → ℤ₂) := Equiv.mulLeft fun _ ↦ Multiplicative.ofAdd 1

variable {src dst : E → V} (J : E → ℤˣ) (K : E → ℝ) {b : ℝ}

theorem signR_flip (g : ℤ₂) : signR (Multiplicative.ofAdd 1 * g) = -signR g := by
  have h4 : signEquiv (Multiplicative.ofAdd 1) = -1 := by decide
  rw [signR, signR, signEquiv_mul, h4]
  push_cast
  ring

theorem isHermitian_graphMatrix (b : ℝ) : (graphMatrix src dst J K b).IsHermitian := by
  have hc := (ClassHeat.isReal_laplace (isLaplaceWeight_cyclicWeight 2)).inv
  refine Matrix.IsHermitian.ext fun U U' ↦ ?_
  rw [star_trivial]
  simp only [graphMatrix, GroupFold.realEnergy, Matrix.of_apply]
  have h1 : ∀ e : V, (if ∀ e' ≠ e, U' e' = U e' then
      ClassHeat.laplace (cyclicWeight 2) (U' e * (U e)⁻¹) else 0) =
        if ∀ e' ≠ e, U e' = U' e' then
          ClassHeat.laplace (cyclicWeight 2) (U e * (U' e)⁻¹) else 0 := fun e ↦ by
    have h2 : (∀ e' ≠ e, U' e' = U e') ↔ ∀ e' ≠ e, U e' = U' e' :=
      ⟨fun h e' he ↦ (h e' he).symm, fun h e' he ↦ (h e' he).symm⟩
    simp only [h2]
    rw [← hc (U e * (U' e)⁻¹), _root_.mul_inv_rev, inv_inv]
  rw [sum_congr rfl fun e _ ↦ h1 e]
  by_cases h : U = U'
  · subst h
    rfl
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem laplace_nonpos (g : ℤ₂) (hg : g ≠ 1) : ClassHeat.laplace (cyclicWeight 2) g ≤ 0 := by
  rw [ClassHeat.laplace, ite_eq_right hg, zero_sub]
  exact neg_nonpos.2 ((isLaplaceWeight_cyclicWeight 2).nonneg g)

theorem graphMatrix_nonneg (hb : 0 ≤ b) (U U' : V → ℤ₂) (h : U ≠ U') :
    0 ≤ graphMatrix src dst J K b U U' :=
  GroupFold.realEnergy_nonneg laplace_nonpos hb _ U U' h

/-- The matrix element of a flip of one spin. -/
theorem graphMatrix_update_pos (hb : 0 < b) (p : V) (U : V → ℤ₂) :
    0 < graphMatrix src dst J K b U (Function.update U p (Multiplicative.ofAdd 1 * U p)) := by
  set U' := Function.update U p (Multiplicative.ofAdd 1 * U p) with hU'
  have h0 : ∀ g : ℤ₂, g ≠ Multiplicative.ofAdd 1 * g := by decide
  have h1 : ∀ g : ℤ₂, g * (Multiplicative.ofAdd 1 * g)⁻¹ = Multiplicative.ofAdd 1 := by decide
  have hp : U' p = Multiplicative.ofAdd 1 * U p := Function.update_self _ _ _
  have hne : U ≠ U' := fun h ↦ h0 (U p) ((congrFun h p).trans hp)
  have hl : ClassHeat.laplace (cyclicWeight 2) (Multiplicative.ofAdd 1) = -1 := by
    rw [ClassHeat.laplace, ite_eq_right (by decide), zero_sub, cyclicWeight,
      ite_eq_left (by decide)]
  rw [graphMatrix, GroupFold.realEnergy, of_apply, ite_eq_right hne, add_zero]
  refine neg_pos.2 (mul_neg_of_pos_of_neg hb ?_)
  refine sum_neg' (fun e _ ↦ ?_) ⟨p, mem_univ _, ?_⟩
  · split_ifs with h
    · refine laplace_nonpos _ fun h3 ↦ hne (funext fun e' ↦ ?_)
      by_cases he : e' = e
      · rw [he]; exact mul_inv_eq_one.1 h3
      · exact h e' he
    · exact le_rfl
  · rw [ite_eq_left fun e' he' ↦ (Function.update_of_ne he' _ _).symm, hp, h1, hl]
    norm_num

/-- The matrix connects all configurations, whatever the signs. -/
theorem graphMatrix_connected (hb : 0 < b) (Z : Set (V → ℤ₂)) (U₀ : V → ℤ₂) (hU₀ : U₀ ∈ Z)
    (hZ : ∀ U ∈ Z, ∀ U', 0 < graphMatrix src dst J K b U U' → U ≠ U' → U' ∈ Z)
    (U : V → ℤ₂) : U ∈ Z := by
  have hstep : ∀ p, ∀ W ∈ Z, Function.update W p (Multiplicative.ofAdd 1 * W p) ∈ Z :=
    fun p W hW ↦ hZ W hW _ (graphMatrix_update_pos J K hb p W) fun h ↦ by
      have h2 := congrFun h p
      rw [Function.update_self] at h2
      revert h2
      generalize W p = g
      revert g
      decide
  have h2 : ∀ s : Finset V, (fun p ↦ if p ∈ s then U p else U₀ p) ∈ Z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hU₀
    | insert q s hq ih =>
      set W : V → ℤ₂ := fun p ↦ if p ∈ s then U p else U₀ p with hW
      have h3 : (fun p ↦ if p ∈ insert q s then U p else U₀ p) = Function.update W q (U q) := by
        funext p
        by_cases hp : p = q
        · subst hp
          rw [Function.update_self, ite_eq_left (mem_insert_self _ _)]
        · rw [Function.update_of_ne hp, hW]
          simp only [mem_insert, hp, false_or]
      rw [h3]
      have h4 : ∀ g g' : ℤ₂, g = g' ∨ g = Multiplicative.ofAdd 1 * g' := by decide
      rcases h4 (U q) (W q) with h5 | h5
      · rw [h5, Function.update_eq_self]
        exact ih
      · rw [h5]
        exact hstep q W ih
  simpa using h2 univ

theorem graphMatrix_flip (b : ℝ) (U U' : V → ℤ₂) :
    graphMatrix src dst J K b (flipGraph U) (flipGraph U') = graphMatrix src dst J K b U U' := by
  have h1 : ∀ (U : V → ℤ₂) p, flipGraph U p = Multiplicative.ofAdd 1 * U p := fun _ _ ↦ rfl
  have h2 : ∀ g g' : ℤ₂, Multiplicative.ofAdd 1 * g * (Multiplicative.ofAdd 1 * g')⁻¹ =
      g * g'⁻¹ := by decide
  simp only [graphMatrix, GroupFold.realEnergy, Matrix.of_apply, graphPotential, h1, h2, signR_flip,
    mul_right_inj, neg_mul_neg, (flipGraph (V := V)).injective.eq_iff]

/-! ### Small time steps -/

/-- The matrix of one step in time. -/
def graphStep (src dst : E → V) (J : E → ℤˣ) (K : E → ℝ) (b : ℝ) (m : ℕ) :
    Matrix (V → ℤ₂) (V → ℤ₂) ℝ :=
  .of fun U U' ↦ Real.exp (((m + 1 : ℕ) : ℝ)⁻¹ * graphPotential src dst J K U) *
    ∏ p, ClassHeat.weight (ClassHeat.laplace (cyclicWeight 2)) (((m + 1 : ℕ) : ℝ)⁻¹ * b)
      (U p * (U' p)⁻¹)

/-- **The limit of the steps in a unit of time.** -/
theorem tendsto_graphStep (b : ℝ) : Tendsto (fun m ↦ graphStep src dst J K b m ^ (m + 1)) atTop
    (𝓝 (NormedSpace.exp (graphMatrix src dst J K b))) := by
  have h1 := IsReflectionPositive.tendsto_trotter
    (diagonal fun U : V → ℤ₂ ↦ (graphPotential src dst J K U : ℂ))
    (GroupFold.energy (ClassHeat.laplace (cyclicWeight 2)) b fun _ ↦ 0)
  have h2 : (diagonal fun U : V → ℤ₂ ↦ (graphPotential src dst J K U : ℂ)) +
      GroupFold.energy (ClassHeat.laplace (cyclicWeight 2)) b (fun _ ↦ 0) =
        (graphMatrix src dst J K b).map ((↑) : ℝ → ℂ) := by
    rw [graphMatrix, ← GroupFold.energy_eq_map, GroupFold.energy, GroupFold.energy, add_comm]
    simp
  rw [h2] at h1
  have h3 : ∀ m : ℕ, (NormedSpace.exp (((m + 1 : ℕ) : ℂ)⁻¹ •
      diagonal fun U : V → ℤ₂ ↦ (graphPotential src dst J K U : ℂ)) *
        NormedSpace.exp (((m + 1 : ℕ) : ℂ)⁻¹ •
          GroupFold.energy (ClassHeat.laplace (cyclicWeight 2)) b fun _ ↦ 0)) =
      (graphStep src dst J K b m).map ((↑) : ℝ → ℂ) := fun m ↦ by
    ext U U'
    rw [GroupFold.trotterStep_apply]
    rfl
  have h4 : ∀ m : ℕ, ((graphStep src dst J K b m).map ((↑) : ℝ → ℂ)) ^ (m + 1) =
      (graphStep src dst J K b m ^ (m + 1)).map ((↑) : ℝ → ℂ) := fun m ↦
    (map_pow (Complex.ofRealHom.mapMatrix (m := V → ℤ₂)) _ _).symm
  replace h1 : Tendsto (fun m ↦ (graphStep src dst J K b m ^ (m + 1)).map ((↑) : ℝ → ℂ)) atTop
      (𝓝 ((NormedSpace.exp (graphMatrix src dst J K b)).map ((↑) : ℝ → ℂ))) := by
    rw [← exp_map_ofReal]
    exact Tendsto.congr (fun m ↦ (congrArg (· ^ (m + 1)) (h3 m)).trans (h4 m)) h1
  have h5 : Continuous fun M : Matrix (V → ℤ₂) (V → ℤ₂) ℂ ↦
      M.map Complex.re := continuous_id.matrix_map Complex.continuous_re
  have h6 := (h5.tendsto _).comp h1
  have h7 : ∀ M : Matrix (V → ℤ₂) (V → ℤ₂) ℝ, (M.map ((↑) : ℝ → ℂ)).map Complex.re = M :=
    fun M ↦ by
      ext U U'
      simp
  rw [h7] at h6
  exact h6.congr fun m ↦ h7 _

/-- The couplings in time and in space of the classical model. -/
def graphSets (src dst : E → V) (n : ℕ) :
    (V × Fin (n + 1)) ⊕ (E × Fin (n + 1)) → Finset (V × Fin (n + 1))
  | .inl q => symmDiff {q} {(q.1, q.2 + 1)}
  | .inr q => symmDiff {(src q.1, q.2)} {(dst q.1, q.2)}

/-- The strengths of the couplings. -/
def graphCoupling (K : E → ℝ) (b : ℝ) (m n : ℕ) :
    (V × Fin (n + 1)) ⊕ (E × Fin (n + 1)) → ℝ
  | .inl _ => stepTime b m
  | .inr q => Real.tanh (K q.1 / (m + 1))

/-- The signs of the couplings. -/
def graphSign (J : E → ℤˣ) (n : ℕ) : (V × Fin (n + 1)) ⊕ (E × Fin (n + 1)) → ℤˣ
  | .inl _ => 1
  | .inr q => J q.1

/-- The spins of a path of configurations. -/
def graphSpins (n : ℕ) : (Fin (n + 1) → V → ℤ₂) ≃ (V × Fin (n + 1) → ℤˣ) where
  toFun u q := signEquiv (u q.2 q.1)
  invFun σ z p := signEquiv.symm (σ (p, z))
  left_inv _ := funext fun _ ↦ funext fun _ ↦ signEquiv.symm_apply_apply _
  right_inv _ := funext fun _ ↦ signEquiv.apply_symm_apply _

/-- The factor of one step in time. -/
def graphFactor (V : Type*) [Fintype V] (K : E → ℝ) (m : ℕ) : ℝ :=
  (1 / 2) ^ Fintype.card V * ∏ e, (Real.exp (-(K e / (m + 1))) * Real.cosh (K e / (m + 1)))

theorem graphFactor_pos (m : ℕ) : 0 < graphFactor V K m :=
  mul_pos (by positivity) (prod_pos fun _ _ ↦ mul_pos (Real.exp_pos _) (Real.cosh_pos _))

theorem spin_graphSpins (n : ℕ) (u : Fin (n + 1) → V → ℤ₂) (q q' : V × Fin (n + 1)) :
    spin (symmDiff {q} {q'}) (graphSpins n u) = signR (u q.2 q.1) * signR (u q'.2 q'.1) := by
  rw [← spin_mul_spin, spin, spin, prod_singleton, prod_singleton]
  rfl

/-- The weight of a closed path of configurations. -/
theorem prod_graphStep (b : ℝ) (m n : ℕ) (u : Fin (n + 1) → V → ℤ₂) :
    ∏ i : Fin (n + 1), graphStep src dst J K b m (u i) (u (i + 1)) =
      graphFactor V K m ^ (n + 1) * coupledWeight (graphSets src dst n)
        (fun x ↦ sgnR (graphSign J n x) * graphCoupling K b m n x) (graphSpins n u) := by
  have ht : ∀ x : ℝ, ((m + 1 : ℕ) : ℝ)⁻¹ * x = x / (m + 1) := fun x ↦ by
    push_cast
    ring
  have hs1 : sgnR 1 = 1 := by simp [sgnR]
  have h1 : ∀ z : Fin (n + 1), graphStep src dst J K b m (u z) (u (z + 1)) =
      graphFactor V K m * ((∏ p, (1 + stepTime b m * (signR (u z p) * signR (u (z + 1) p)))) *
        ∏ e, (1 + sgnR (J e) * Real.tanh (K e / (m + 1)) *
          (signR (u z (src e)) * signR (u z (dst e))))) := fun z ↦ by
    have h2 : Real.exp (((m + 1 : ℕ) : ℝ)⁻¹ * graphPotential src dst J K (u z)) =
        ∏ e, (Real.exp (-(K e / (m + 1))) * Real.cosh (K e / (m + 1)) *
          (1 + sgnR (J e) * Real.tanh (K e / (m + 1)) *
            (signR (u z (src e)) * signR (u z (dst e))))) := by
      rw [graphPotential, mul_neg, mul_sum, ← sum_neg_distrib, Real.exp_sum]
      refine prod_congr rfl fun e _ ↦ ?_
      rw [← mul_assoc, ht, exp_neg_mul_one_sub]
      · ring
      · rcases sgnR_eq (J e) with h | h <;> rcases signR_eq (u z (src e)) with h' | h' <;>
          rcases signR_eq (u z (dst e)) with h'' | h'' <;> rw [h, h', h''] <;> norm_num
    rw [graphStep, Matrix.of_apply, h2]
    simp only [weight_two, ht]
    simp only [prod_mul_distrib, prod_const, card_univ, graphFactor, stepTime]
    ring
  rw [prod_congr rfl fun z _ ↦ h1 z, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    prod_mul_distrib, coupledWeight, Fintype.prod_sum_type, Fintype.prod_prod_type_right,
    Fintype.prod_prod_type_right]
  congr 2
  · refine prod_congr rfl fun z _ ↦ prod_congr rfl fun p _ ↦ ?_
    change _ = 1 + sgnR 1 * stepTime b m *
      spin (symmDiff {(p, z)} {(p, z + 1)}) (graphSpins n u)
    rw [spin_graphSpins, hs1, one_mul]
  · refine prod_congr rfl fun z _ ↦ prod_congr rfl fun e _ ↦ ?_
    change _ = 1 + sgnR (J e) * Real.tanh (K e / (m + 1)) *
      spin (symmDiff {(src e, z)} {(dst e, z)}) (graphSpins n u)
    rw [spin_graphSpins]

/-- The configuration at one time. -/
def atStep (n : ℕ) (z : Fin (n + 1)) (σ : V × Fin (n + 1) → ℤˣ) : V → ℤ₂ :=
  (graphSpins n).symm σ z

/-- **Two times**: traces are sums in the classical model with signs. -/
theorem trace_graphStep_eq (b : ℝ) (m : ℕ) {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (Φ Ψ : (V → ℤ₂) → ℝ) :
    (diagonal Φ * graphStep src dst J K b m ^ k * diagonal Ψ *
      graphStep src dst J K b m ^ (n + 1 - k)).trace = graphFactor V K m ^ (n + 1) *
    ∑ σ, (Ψ (atStep n ⟨k, by omega⟩ σ) * Φ (atStep n 0 σ)) * coupledWeight (graphSets src dst n)
      (fun x ↦ sgnR (graphSign J n x) * graphCoupling K b m n x) σ := by
  rw [trace_two_times Φ Ψ _ hk hkn, mul_sum, ← Equiv.sum_comp (graphSpins n)]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [prod_graphStep, atStep, atStep, Equiv.symm_apply_apply]
  ring

variable {J K}

theorem graphCoupling_mem (hK : ∀ e, 0 ≤ K e) (hb : 0 < b) (m n : ℕ)
    (x : (V × Fin (n + 1)) ⊕ (E × Fin (n + 1))) :
    0 ≤ graphCoupling K b m n x ∧ graphCoupling K b m n x < 1 := by
  rcases x with x | x
  · exact ⟨(stepTime_pos b m).le, stepTime_lt_one hb m⟩
  · exact ⟨tanh_nonneg (div_nonneg (hK _) (by positivity)), Real.tanh_lt_one _⟩

/-- **The truncated correlation for a small time step** is at most the sum of the magnetizations of
a ferromagnet with couplings that are at least as strong, and with fixed spins at the time zero. -/
theorem abs_graphStep_correlation_le {K' : E → ℝ} (J : E → ℤˣ) (hK : ∀ e, 0 ≤ K e)
    (hKK : ∀ e, K e ≤ K' e) (hb : 0 < b) (m : ℕ)
    {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (U U' : V → ℤ₂) :
    |(graphStep src dst J K b m ^ k) U U' * (graphStep src dst J K b m ^ (n + 1 - k)) U' U /
          (graphStep src dst J K b m ^ (n + 1)).trace -
      (graphStep src dst J K b m ^ (n + 1)) U U / (graphStep src dst J K b m ^ (n + 1)).trace *
      ((graphStep src dst J K b m ^ (n + 1)) U' U' /
        (graphStep src dst J K b m ^ (n + 1)).trace)| ≤
      ∑ p, (∑ W, (graphStep src dst (fun _ ↦ 1) K' b m ^ k) 1 W * signR (W p) *
        (graphStep src dst (fun _ ↦ 1) K' b m ^ (n + 1 - k)) W 1) /
          (graphStep src dst (fun _ ↦ 1) K' b m ^ (n + 1)) 1 1 := by
  have htr : ∀ (W : V → ℤ₂) (B : Matrix (V → ℤ₂) (V → ℤ₂) ℝ),
      (diagonal (fun Z ↦ if Z = W then (1 : ℝ) else 0) * B).trace = B W W := fun W B ↦ by
    simp [trace, diagonal_mul]
  have hadd : k + (n + 1 - k) = n + 1 := by omega
  have f1 : ∀ (A : Matrix (V → ℤ₂) (V → ℤ₂) ℝ) (W : V → ℤ₂) (Ψ : (V → ℤ₂) → ℝ),
      (diagonal (fun Z ↦ if Z = W then (1 : ℝ) else 0) * A ^ k * diagonal Ψ *
        A ^ (n + 1 - k)).trace = ∑ Z, (A ^ k) W Z * Ψ Z * (A ^ (n + 1 - k)) Z W := fun A W Ψ ↦ by
    rw [mul_assoc, mul_assoc, htr, Matrix.mul_apply]
    refine sum_congr rfl fun Z _ ↦ ?_
    rw [diagonal_mul, mul_assoc]
  have f2 : ∀ (A : Matrix (V → ℤ₂) (V → ℤ₂) ℝ) (W : V → ℤ₂),
      (diagonal (fun Z ↦ if Z = W then (1 : ℝ) else 0) * A ^ k * diagonal (fun _ ↦ (1 : ℝ)) *
        A ^ (n + 1 - k)).trace = (A ^ (n + 1)) W W := fun A W ↦ by
    rw [diagonal_one, mul_one, mul_assoc, ← pow_add, hadd, htr]
  have f3 : ∀ (A : Matrix (V → ℤ₂) (V → ℤ₂) ℝ) (W : V → ℤ₂),
      (diagonal (fun _ ↦ (1 : ℝ)) * A ^ k * diagonal (fun Z ↦ if Z = W then (1 : ℝ) else 0) *
        A ^ (n + 1 - k)).trace = (A ^ (n + 1)) W W := fun A W ↦ by
    rw [diagonal_one, one_mul, trace_mul_comm, ← mul_assoc, ← pow_add, add_comm, hadd,
      trace_mul_comm, htr]
  have f4 : ∀ A : Matrix (V → ℤ₂) (V → ℤ₂) ℝ, (diagonal (fun _ ↦ (1 : ℝ)) * A ^ k *
      diagonal (fun _ ↦ (1 : ℝ)) * A ^ (n + 1 - k)).trace = (A ^ (n + 1)).trace := fun A ↦ by
    rw [diagonal_one, one_mul, mul_one, ← pow_add, hadd]
  set z : Fin (n + 1) := ⟨k, by omega⟩ with hz
  set S := graphSets src dst n with hS
  set t : (V × Fin (n + 1)) ⊕ (E × Fin (n + 1)) → ℝ := graphCoupling K b m n with ht
  have ht0 : ∀ x, 0 ≤ t x := fun x ↦ (graphCoupling_mem hK hb m n x).1
  have ht1 : ∀ x, t x < 1 := fun x ↦ (graphCoupling_mem hK hb m n x).2
  have hfac : graphFactor V K m ^ (n + 1) ≠ 0 := (pow_pos (graphFactor_pos K m) _).ne'
  have hfac' : graphFactor V K' m ^ (n + 1) ≠ 0 := (pow_pos (graphFactor_pos K' m) _).ne'
  -- the stronger couplings
  have hK' : ∀ e, 0 ≤ K' e := fun e ↦ (hK e).trans (hKK e)
  set t' : (V × Fin (n + 1)) ⊕ (E × Fin (n + 1)) → ℝ := graphCoupling K' b m n with ht'
  have ht1' : ∀ x, t' x < 1 := fun x ↦ (graphCoupling_mem hK' hb m n x).2
  have htt : ∀ x, t x ≤ t' x := fun x ↦ by
    rcases x with x | x
    · exact le_rfl
    · exact tanh_mono (div_le_div_of_nonneg_right (hKK _) (by positivity))
  -- traces as means
  have key : ∀ Φ Ψ : (V → ℤ₂) → ℝ, (diagonal Φ * graphStep src dst J K b m ^ k * diagonal Ψ *
      graphStep src dst J K b m ^ (n + 1 - k)).trace / (graphStep src dst J K b m ^ (n + 1)).trace =
        signedMean S t (graphSign J n) fun σ ↦ Ψ (atStep n z σ) * Φ (atStep n 0 σ) := fun Φ Ψ ↦ by
    rw [← f4 (graphStep src dst J K b m), trace_graphStep_eq J K b m hk hkn,
      trace_graphStep_eq J K b m hk hkn, mul_div_mul_left _ _ hfac, signedMean_eq]
    simp only [one_mul]
    rfl
  have e1 := key (fun Z ↦ if Z = U then 1 else 0) fun Z ↦ if Z = U' then 1 else 0
  have e2 := key (fun Z ↦ if Z = U then 1 else 0) fun _ ↦ 1
  have e3 := key (fun _ ↦ 1) fun Z ↦ if Z = U' then 1 else 0
  rw [f1, sum_eq_single U' (fun Z _ hZ ↦ by simp [hZ]) (fun h ↦ (h (mem_univ _)).elim),
    ite_eq_left rfl, mul_one] at e1
  rw [f2] at e2
  rw [f3] at e3
  rw [e1, e2, e3]
  simp only [one_mul, mul_one]
  -- the two slices
  set B : Finset (V × Fin (n + 1)) := univ.image fun p ↦ (p, z) with hB
  set Y : Finset (V × Fin (n + 1)) := univ.image fun p ↦ (p, (0 : Fin (n + 1))) with hY
  have hz0 : z ≠ 0 := fun h ↦ by
    have h1 := congrArg Fin.val h
    simp only [hz, Fin.val_zero] at h1
    omega
  have hBY : Disjoint B Y := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨p, -, rfl⟩ := mem_image.1 hv
    obtain ⟨q, -, hq⟩ := mem_image.1 hv'
    exact hz0 (congrArg Prod.snd hq).symm
  have hosc : ∀ (P : Prop) [Decidable P] (P' : Prop) [Decidable P'],
      |(if P then (1 : ℝ) else 0) - if P' then 1 else 0| ≤ 1 := fun P _ P' _ ↦ by
    split_ifs <;> norm_num
  have main := abs_signedMean_mul_sub_le_magnetization (S := S) ht0 ht1
    (fun x ↦ by
      rcases x with x | x <;> exact (card_le_card symmDiff_subset_union).trans card_le_two)
    (graphSign J n) hBY
    (f := fun σ ↦ if atStep n z σ = U' then (1 : ℝ) else 0)
    (g := fun σ ↦ if atStep n 0 σ = U then (1 : ℝ) else 0) (fun σ σ' ↦ hosc _ _)
    (fun σ σ' h ↦ by
      have h1 : atStep n z σ = atStep n z σ' := funext fun p ↦
        congrArg signEquiv.symm (h _ (mem_image_of_mem _ (mem_univ p)))
      rw [h1])
    (fun σ ↦ by split_ifs <;> norm_num)
    (fun σ σ' h ↦ by
      have h1 : atStep n 0 σ = atStep n 0 σ' := funext fun p ↦
        congrArg signEquiv.symm (h _ (mem_image_of_mem _ (mem_univ p)))
      rw [h1])
  rw [mul_comm (signedMean _ _ _ fun σ ↦ if atStep n 0 σ = U then (1 : ℝ) else 0)]
  refine (main.trans (sum_le_sum fun x _ ↦
    coupledMean_mono ht0 htt ht1' (isPositive_spin _))).trans (le_of_eq ?_)
  rw [hB, sum_image fun p _ q _ h ↦ congrArg Prod.fst h]
  refine sum_congr rfl fun p _ ↦ ?_
  have hpY : (p, z) ∉ Y := Finset.disjoint_left.1 hBY (mem_image_of_mem _ (mem_univ p))
  -- the ferromagnet
  have hferro : (fun x ↦ sgnR (graphSign (V := V) (fun _ : E ↦ 1) n x) * graphCoupling K' b m n x) =
      t' := funext fun x ↦ by rcases x with x | x <;> simp [graphSign, sgnR, ht']
  have hsign : signEquiv (1 : ℤ₂) = 1 := by decide
  have hone : ∀ σ, (if ∀ v ∈ Y, σ v = 1 then (1 : ℝ) else 0) =
      if atStep n 0 σ = 1 then 1 else 0 := fun σ ↦ by
    have h1 : (∀ v ∈ Y, σ v = 1) ↔ atStep n 0 σ = 1 := by
      have h2 : ∀ p, atStep n 0 σ p = signEquiv.symm (σ (p, (0 : Fin (n + 1)))) := fun _ ↦ rfl
      constructor
      · intro h
        funext p
        rw [h2, h _ (mem_image_of_mem _ (mem_univ p))]
        exact signEquiv.symm_apply_eq.2 hsign.symm
      · intro h v hv
        obtain ⟨p, -, rfl⟩ := mem_image.1 hv
        have h3 := congrFun h p
        rw [h2, signEquiv.symm_apply_eq] at h3
        rw [h3]
        exact hsign
    simp only [h1]
  have hsp : ∀ σ, spin {((p, z) : V × Fin (n + 1))} σ = signR (atStep n z σ p) := fun σ ↦ by
    rw [spin, prod_singleton]
    exact congrArg (fun x : ℤˣ ↦ ((x : ℤ) : ℝ)) (signEquiv.apply_symm_apply _).symm
  have g1 := trace_graphStep_eq (src := src) (dst := dst) (fun _ ↦ 1) K' b m hk hkn
    (fun Z ↦ if Z = 1 then 1 else 0) fun Z ↦ signR (Z p)
  have g2 := trace_graphStep_eq (src := src) (dst := dst) (fun _ ↦ 1) K' b m hk hkn
    (fun Z ↦ if Z = 1 then 1 else 0) fun _ ↦ 1
  rw [f1, hferro] at g1
  rw [f2, hferro] at g2
  rw [coupledMean_sdiff_eq hpY, g1, g2, mul_div_mul_left _ _ hfac']
  simp only [hone, hsp, one_mul]
  congr 1
  exact sum_congr rfl fun σ _ ↦ by ring

/-! ### The gap -/

section Gap

variable (hK : ∀ e, 0 ≤ K e) (hb : 0 < b)

/-- **The lowest level is simple**, for all signs. -/
theorem graphMatrix_top (J : E → ℤˣ) (K : E → ℝ) (hb : 0 < b) {i₀ : V → ℤ₂}
    (h₀ : ∀ i, (isHermitian_graphMatrix (src := src) (dst := dst) J K b).eigenvalues i ≤
      (isHermitian_graphMatrix (src := src) (dst := dst) J K b).eigenvalues i₀) :
    (∀ i, i ≠ i₀ → (isHermitian_graphMatrix (src := src) (dst := dst) J K b).eigenvalues i <
      (isHermitian_graphMatrix (src := src) (dst := dst) J K b).eigenvalues i₀) ∧
    (∀ U, (isHermitian_graphMatrix (src := src) (dst := dst) J K b).eigenfunction i₀ U ≠ 0) ∧
    ∀ U, (isHermitian_graphMatrix (src := src) (dst := dst) J K b).eigenfunction i₀ (flipGraph U) =
      (isHermitian_graphMatrix (src := src) (dst := dst) J K b).eigenfunction i₀ U := by
  have hM := isHermitian_graphMatrix (src := src) (dst := dst) J K b
  have h1 := hM.eigenvalue_lt_of_connected (graphMatrix_nonneg J K hb.le)
    (graphMatrix_connected J K hb) h₀
  exact ⟨h1, eigenfunction_ne_zero_of_connected hM (graphMatrix_nonneg J K hb.le)
    (graphMatrix_connected J K hb) h₀,
    hM.top_comp_eq h1 (graphMatrix_nonneg J K hb.le) flipGraph (graphMatrix_flip J K b)⟩

include hK hb in
/-- **The gap for arbitrary signs is at least the lowest odd level of the ferromagnet**, counted
from its lowest level. The ferromagnet can have stronger couplings `K' ≥ K`. -/
theorem graphMatrix_gap {K' : E → ℝ} (hKK : ∀ e, K e ≤ K' e) {Λ g : ℝ}
    (hΛ : IsGreatest (Set.range
      (isHermitian_graphMatrix (src := src) (dst := dst) (fun _ ↦ 1) K' b).eigenvalues) Λ)
    (hodd : ∀ (f : (V → ℤ₂) → ℝ) (x : ℝ), f ≠ 0 → (∀ U, f (flipGraph U) = -f U) →
      graphMatrix src dst (fun _ ↦ 1) K' b *ᵥ f = x • f → x ≤ Λ - g)
    (J : E → ℤˣ) {i₀ : V → ℤ₂}
    (h₀ : ∀ i, (isHermitian_graphMatrix (src := src) (dst := dst) J K b).eigenvalues i ≤
      (isHermitian_graphMatrix (src := src) (dst := dst) J K b).eigenvalues i₀)
    (i : V → ℤ₂) (hi : i ≠ i₀) :
    (isHermitian_graphMatrix (src := src) (dst := dst) J K b).eigenvalues i ≤
      (isHermitian_graphMatrix (src := src) (dst := dst) J K b).eigenvalues i₀ - g := by
  have hM := isHermitian_graphMatrix (src := src) (dst := dst) J K b
  have hF := isHermitian_graphMatrix (src := src) (dst := dst) (fun _ ↦ 1) K' b
  obtain ⟨⟨i₁, hi₁⟩, hmax⟩ := hΛ
  subst hi₁
  obtain ⟨t1, t2, -⟩ := graphMatrix_top (src := src) (dst := dst) J K hb h₀
  obtain ⟨s1, s2, s3⟩ := graphMatrix_top (src := src) (dst := dst) (fun _ ↦ 1) K' hb
    fun i ↦ hmax ⟨i, rfl⟩
  -- a spin is odd
  have hcoef : ∀ (p : V) j, hF.realCoefficient (fun W ↦ signR (W p) * hF.eigenfunction i₁ W) j ≠ 0 →
      hF.eigenvalues j ≤ hF.eigenvalues i₁ - g := fun p j hj ↦ by
    set f : (V → ℤ₂) → ℝ := fun U ↦ hF.eigenfunction j U - hF.eigenfunction j (flipGraph U) with hf
    have hinv : ∀ U : V → ℤ₂, flipGraph (flipGraph U) = U := fun U ↦ funext fun q ↦ by
      change Multiplicative.ofAdd 1 * (Multiplicative.ofAdd 1 * U q) = U q
      generalize U q = x
      revert x
      decide
    refine hodd f _ (fun h0 ↦ hj ?_) (fun U ↦ by simp only [hf, hinv]; ring) ?_
    · -- the coefficient vanishes if the eigenvector is even
      have h1 : ∀ U, hF.eigenfunction j (flipGraph U) = hF.eigenfunction j U := fun U ↦
        (sub_eq_zero.1 (congrFun h0 U)).symm
      have h2 : hF.realCoefficient (fun W ↦ signR (W p) * hF.eigenfunction i₁ W) j =
          -hF.realCoefficient (fun W ↦ signR (W p) * hF.eigenfunction i₁ W) j := by
        conv_lhs => rw [Matrix.IsHermitian.realCoefficient, ← Equiv.sum_comp flipGraph]
        rw [Matrix.IsHermitian.realCoefficient, ← sum_neg_distrib]
        refine sum_congr rfl fun U _ ↦ ?_
        rw [h1, s3, show signR (flipGraph U p) = -signR (U p) from signR_flip _]
        ring
      linarith
    · funext U
      have h1 := hF.mulVec_eigenfunction j
      have h2 : (graphMatrix src dst (fun _ ↦ 1) K' b *ᵥ
          fun U ↦ hF.eigenfunction j (flipGraph U)) U =
          (graphMatrix src dst (fun _ ↦ 1) K' b *ᵥ hF.eigenfunction j) (flipGraph U) := by
        rw [mulVec, mulVec, dotProduct, dotProduct, ← Equiv.sum_comp flipGraph fun W ↦
          graphMatrix src dst (fun _ ↦ 1) K' b (flipGraph U) W * hF.eigenfunction j W]
        exact sum_congr rfl fun W _ ↦ by rw [graphMatrix_flip]
      have h3 : f = hF.eigenfunction j - fun U ↦ hF.eigenfunction j (flipGraph U) := rfl
      rw [h3, mulVec_sub, Pi.sub_apply, h2, h1]
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
  choose D hD using fun p ↦ exists_fixedMean_le hF s1 s2 1 (fun W ↦ signR (W p)) (hcoef p)
  refine eigenvalue_le_of_clustering hM t1 t2 (D := ∑ p, D p) (fun k hk U U' ↦ ?_) i hi
  filter_upwards [eventually_gt_atTop k, eventually_all.2 fun p ↦ hD p k] with T hT hT'
  -- the limit of small time steps
  have hE : ∀ (J : E → ℤˣ) (K : E → ℝ) (T : ℕ),
      NormedSpace.exp ((T : ℝ) • graphMatrix src dst J K b) =
      NormedSpace.exp (graphMatrix src dst J K b) ^ T := fun J K T ↦ by
    rw [Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul]
  have hpow : ∀ (J : E → ℤˣ) (K : E → ℝ) (T : ℕ),
      Tendsto (fun m ↦ graphStep src dst J K b m ^ (T * (m + 1))) atTop
        (𝓝 (NormedSpace.exp ((T : ℝ) • graphMatrix src dst J K b))) := fun J K T ↦ by
    rw [hE]
    refine ((tendsto_graphStep J K b).pow T).congr fun m ↦ ?_
    rw [← pow_mul, mul_comm (m + 1) T]
  have hent : ∀ (J : E → ℤˣ) (K : E → ℝ) (T : ℕ) (U U' : V → ℤ₂),
      Tendsto (fun m ↦ (graphStep src dst J K b m ^ (T * (m + 1))) U U') atTop
        (𝓝 (NormedSpace.exp ((T : ℝ) • graphMatrix src dst J K b) U U')) := fun J K T U U' ↦
    ((continuous_id.matrix_elem U U').tendsto _).comp (hpow J K T)
  have htr : Tendsto (fun m ↦ (graphStep src dst J K b m ^ (T * (m + 1))).trace) atTop
      (𝓝 (NormedSpace.exp ((T : ℝ) • graphMatrix src dst J K b)).trace) :=
    (continuous_id.matrix_trace.tendsto _).comp (hpow J K T)
  have htr0 : (NormedSpace.exp ((T : ℝ) • graphMatrix src dst J K b)).trace ≠ 0 := by
    rw [hM.trace_exp_smul]
    exact (sum_pos (fun _ _ ↦ Real.exp_pos _) univ_nonempty).ne'
  have hdiag : NormedSpace.exp ((T : ℝ) • graphMatrix src dst (fun _ ↦ 1) K' b) 1 1 ≠ 0 := by
    rw [hF.exp_smul_apply]
    refine ne_of_gt (sum_pos' (fun j _ ↦ ?_) ⟨i₁, mem_univ _, ?_⟩)
    · exact mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)
    · exact mul_pos (Real.exp_pos _) (mul_self_pos.2 (s2 1))
  have hlim := ((((hent J K k U U').mul (hent J K (T - k) U' U)).div htr htr0).sub
    (((hent J K T U U).div htr htr0).mul ((hent J K T U' U').div htr htr0))).abs
  have hlim' : Tendsto (fun m ↦ ∑ p,
      (∑ W, (graphStep src dst (fun _ ↦ 1) K' b m ^ (k * (m + 1))) 1 W *
      signR (W p) * (graphStep src dst (fun _ ↦ 1) K' b m ^ ((T - k) * (m + 1))) W 1) /
        (graphStep src dst (fun _ ↦ 1) K' b m ^ (T * (m + 1))) 1 1) atTop
      (𝓝 (∑ p, fixedMean (graphMatrix src dst (fun _ ↦ 1) K' b) T k 1 fun W ↦ signR (W p))) :=
    tendsto_finsetSum _ fun p _ ↦ (tendsto_finsetSum _ fun W _ ↦
      ((hent _ _ k 1 W).mul_const _).mul (hent _ _ (T - k) W 1)).div (hent _ _ T 1 1) hdiag
  have hle := le_of_tendsto_of_tendsto' hlim hlim' fun m ↦ by
    obtain ⟨n, hn⟩ : ∃ n, T * (m + 1) = n + 1 :=
      ⟨T * (m + 1) - 1, (Nat.sub_add_cancel (Nat.mul_pos (by omega) (Nat.succ_pos m))).symm⟩
    have h1 : k * (m + 1) < n + 1 := hn ▸ Nat.mul_lt_mul_of_pos_right hT (Nat.succ_pos m)
    have h2 := abs_graphStep_correlation_le (src := src) (dst := dst) J hK hKK hb m
      (Nat.mul_pos hk (Nat.succ_pos m)) (by omega : k * (m + 1) ≤ n) U U'
    have h3 : (T - k) * (m + 1) = n + 1 - k * (m + 1) := by rw [Nat.sub_mul, hn]
    simpa only [Nat.succ_eq_add_one, Pi.div_apply, hn, h3] using h2
  refine hle.trans ?_
  rw [sum_mul]
  exact sum_le_sum fun p _ ↦ hT' p

include hK hb in
/-- **The gap for arbitrary signs is at least that of the ferromagnet**, also with stronger
couplings. -/
theorem graphMatrix_gap_of_gap {K' : E → ℝ} (hKK : ∀ e, K e ≤ K' e) {i₁ : V → ℤ₂} {g : ℝ}
    (h₁ : ∀ i, i ≠ i₁ →
      (isHermitian_graphMatrix (src := src) (dst := dst) (fun _ ↦ 1) K' b).eigenvalues i ≤
        (isHermitian_graphMatrix (src := src) (dst := dst) (fun _ ↦ 1) K' b).eigenvalues i₁ - g)
    (hg : 0 ≤ g) (J : E → ℤˣ) {i₀ : V → ℤ₂}
    (h₀ : ∀ i, (isHermitian_graphMatrix (src := src) (dst := dst) J K b).eigenvalues i ≤
      (isHermitian_graphMatrix (src := src) (dst := dst) J K b).eigenvalues i₀)
    (i : V → ℤ₂) (hi : i ≠ i₀) :
    (isHermitian_graphMatrix (src := src) (dst := dst) J K b).eigenvalues i ≤
      (isHermitian_graphMatrix (src := src) (dst := dst) J K b).eigenvalues i₀ - g := by
  have hF := isHermitian_graphMatrix (src := src) (dst := dst) (fun _ ↦ 1) K' b
  have hmax : ∀ i, hF.eigenvalues i ≤ hF.eigenvalues i₁ := fun i ↦ by
    by_cases h : i = i₁
    · rw [h]
    · linarith [h₁ i h]
  obtain ⟨s1, -, s3⟩ := graphMatrix_top (src := src) (dst := dst) (fun _ ↦ 1) K' hb hmax
  refine graphMatrix_gap hK hb hKK ⟨⟨i₁, rfl⟩, fun _ ⟨j, hj⟩ ↦ hj ▸ hmax j⟩
    (fun f x hf hodd hx ↦ ?_) J h₀ i hi
  -- an odd eigenvector is orthogonal to the lowest state
  have h2 : hF.realCoefficient f i₁ = 0 := by
    have h3 : hF.realCoefficient f i₁ = -hF.realCoefficient f i₁ := by
      conv_lhs => rw [Matrix.IsHermitian.realCoefficient, ← Equiv.sum_comp flipGraph]
      rw [Matrix.IsHermitian.realCoefficient, ← sum_neg_distrib]
      exact sum_congr rfl fun U _ ↦ by rw [s3, hodd]; ring
    linarith
  obtain ⟨j, hj⟩ : ∃ j, hF.realCoefficient f j ≠ 0 := by
    by_contra! h3
    exact hf (funext fun U ↦ by rw [hF.eq_sum_realCoefficient f U]; simp [h3])
  have h4 : x * hF.realCoefficient f j = hF.eigenvalues j * hF.realCoefficient f j := by
    have h5 : hF.realCoefficient (graphMatrix src dst (fun _ ↦ 1) K' b *ᵥ f) j =
        hF.eigenvalues j * hF.realCoefficient f j := by
      have hs : (graphMatrix src dst (fun _ ↦ 1) K' b)ᵀ = graphMatrix src dst (fun _ ↦ 1) K' b := by
        ext U U'
        have := hF.apply U U'
        rwa [star_trivial] at this
      change hF.eigenfunction j ⬝ᵥ (_ *ᵥ f) = _
      rw [dotProduct_mulVec, ← mulVec_transpose, hs, hF.mulVec_eigenfunction, smul_dotProduct]
      rfl
    rw [← h5, hx]
    simp only [Matrix.IsHermitian.realCoefficient, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun U _ ↦ by ring
  rw [mul_right_cancel₀ hj h4]
  exact h₁ j fun h ↦ hj (h ▸ h2)

end Gap

/-! ### The torus -/

/-- The model on the torus `(ℤ/l)²` is the model on its graph. -/
theorem twistedMatrix_eq_graphMatrix {l : ℕ} [NeZero l] (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ)
    (κ b : ℝ) : twistedMatrix J κ b =
      graphMatrix (fun e : (Fin 2 → ZMod l) × Fin 2 ↦ e.1) (fun e ↦ e.1 + Pi.single e.2 1) J
        (fun _ ↦ κ) b := by
  have h1 : isingPotential J κ = graphPotential (fun e : (Fin 2 → ZMod l) × Fin 2 ↦ e.1)
      (fun e ↦ e.1 + Pi.single e.2 1) J fun _ ↦ κ := funext fun U ↦ by
    rw [isingPotential, graphPotential, mul_sum]
  rw [twistedMatrix, graphMatrix, h1]

/-- **A uniform gap for all signs on the torus**, if the finite criterion for the ferromagnet holds:
`c` does not depend on the size of the torus or on the signs. -/
theorem exists_uniform_signed_gap {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0)
    (h : HasFiniteCriterion a β) : ∃ (c : ℝ) (l₀ : ℕ), 0 < c ∧ ∀ (l : ℕ) [NeZero l], l₀ ≤ l →
      ∀ (J : (Fin 2 → ZMod l) × Fin 2 → ℤˣ) (i₀ : (Fin 2 → ZMod l) → ℤ₂),
        (∀ i, (isHermitian_twistedMatrix J a (-(2 * β))).eigenvalues i ≤
          (isHermitian_twistedMatrix J a (-(2 * β))).eigenvalues i₀) →
        ∀ i, i ≠ i₀ → (isHermitian_twistedMatrix J a (-(2 * β))).eigenvalues i ≤
          (isHermitian_twistedMatrix J a (-(2 * β))).eigenvalues i₀ - c := by
  obtain ⟨_, _, g, _, hg, l₀, H⟩ := exists_low_spectrum ha hβ h
  refine ⟨g, l₀, hg, fun l _ hl J ↦ ?_⟩
  obtain ⟨j, hj⟩ := Finite.exists_max
    (isHermitian_twistedMatrix (l := l) (fun _ ↦ 1) a (-(2 * β))).eigenvalues
  obtain ⟨i₁, h1, -, h3⟩ := H l hl _ ⟨⟨j, rfl⟩, fun _ ⟨i, hi⟩ ↦ hi ▸ hj i⟩ 1
  have hb : 0 < -(2 * β) := by linarith
  simp only [torusSign_one, twistedMatrix_eq_graphMatrix] at h1 h3 hj ⊢
  intro i₀ h₀ i hi
  have hij : j = i₁ := by
    by_contra hne
    linarith [h3 j hne]
  subst hij
  exact graphMatrix_gap_of_gap (fun _ ↦ ha) hb (fun _ ↦ le_rfl) h3 hg.le J h₀ i hi

end LGT.Ising
