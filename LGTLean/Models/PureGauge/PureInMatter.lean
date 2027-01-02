/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.MatterVariables
import LGTLean.Net.NearlyOrthogonal

/-!
# The pure gauge theory as a case of the theory in two fields

For a finite group `G` and a finite lattice let `H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)` with
`a > 0`, `b ≥ 0`, on the gauge-invariant states, and let `J > 0`.

* `LGT.GroupElement.IsPhysicalGround.isLowestTwoField`: **every gauge-invariant ground state of `H`
  is a ground state of `H + J Σ_v (1 - R_v)` on all wave functions of the links**, with the same
  energy.

So theorems on all ground states in two fields hold for the pure theory, with `h = 0`.

*Proof.* `H + J Σ_v (1 - R_v)` has a ground state that is a positive function. Without the last
field it commutes with the gauge transformations, so the mean of this function over them is again a
ground state. It is not zero and has no charges.
-/

open Finset Function
open scoped InnerProductSpace

noncomputable section

namespace LGT.MatterVariables

open GroupElement VariableRates

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {V E P : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] {Λ : Lattice V E}
  (plaq : P → Σ x, Λ.Path x x)

/-- Without the field on the links the operator commutes with the gauge transformations. -/
theorem linkOp_gaugeAct (a b J : ℝ) (k : V → G) (F : (E → G) → ℝ) (g : E → G) :
    linkOp plaq a b J 0 (fun g ↦ F (gaugeAct (Λ := Λ) k g)) g =
      linkOp plaq a b J 0 F (gaugeAct (Λ := Λ) k g) := by
  classical
  have h1 : ∀ e, ∑ x, F (gaugeAct (Λ := Λ) k (update g e x)) =
      ∑ x, F (update (gaugeAct (Λ := Λ) k g) e x) := fun e ↦
    Fintype.sum_equiv ((Equiv.mulLeft (k (Λ.src e))).trans (Equiv.mulRight (k (Λ.dst e))⁻¹)) _ _
      fun x ↦ congrArg F <| funext fun e' ↦ by
        by_cases h : e' = e
        · subst h; simp [gaugeAct]
        · simp [gaugeAct, h]
  have h2 : ∀ p, (plaq p).2.holonomy (gaugeAct (Λ := Λ) k g) = 1 ↔ (plaq p).2.holonomy g = 1 :=
    fun p ↦ by rw [holonomy_gaugeAct, conj_eq_one_iff]
  have h3 : ∀ v, ∑ x, F (gaugeAct (Λ := Λ) k (gaugeAct (Λ := Λ) (Pi.mulSingle v x) g)) =
      ∑ x, F (gaugeAct (Λ := Λ) (Pi.mulSingle v x) (gaugeAct (Λ := Λ) k g)) := fun v ↦
    Fintype.sum_equiv (MulAut.conj (k v)).toEquiv _ _ fun x ↦ by
      rw [gaugeAct_gaugeAct, gaugeAct_gaugeAct]
      congr 2
      funext u
      by_cases h : u = v
      · subst h; simp
      · simp [h]
  simp only [linkOp, h1, h2, h3, zero_mul]

/-- **A positive gauge-invariant eigenvector** of the theory without the field on the links. -/
theorem exists_positive_invariant {a b J l : ℝ} {φ : (E ⊕ V → G) → ℝ}
    (hφ : IsTop (Squares.rate a J) (pot plaq b 0) l φ) :
    ∃ F : (E → G) → ℝ, (∀ g, 0 < F g) ∧ (∀ k g, F (gaugeAct (Λ := Λ) k g) = F g) ∧
      ∀ g, linkOp plaq a b J 0 F g = l * F g := by
  classical
  obtain ⟨F, hF0, hF⟩ := exists_positive plaq hφ
  refine ⟨fun g ↦ ∑ k : V → G, F (gaugeAct (Λ := Λ) k g), fun g ↦ sum_pos (fun _ _ ↦ hF0 _)
    univ_nonempty, fun k g ↦ ?_, fun g ↦ ?_⟩
  · simp only [gaugeAct_gaugeAct]
    exact Fintype.sum_equiv (Equiv.mulRight k) _ _ fun _ ↦ rfl
  · have h1 : linkOp plaq a b J 0 (fun g ↦ ∑ k : V → G, F (gaugeAct (Λ := Λ) k g)) g =
        ∑ k : V → G, linkOp plaq a b J 0 (fun g ↦ F (gaugeAct (Λ := Λ) k g)) g := by
      have h2 : ∀ (Q : Prop) [Decidable Q] (F : (V → G) → ℝ),
          (if Q then ∑ k, F k else 0) = ∑ k, if Q then F k else 0 := fun Q _ F ↦ by
        split_ifs <;> simp
      simp only [linkOp, h2, mul_sum, sum_add_distrib]
      exact congrArg₂ _ (congrArg₂ _ ((sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm) sum_comm)
        (congrArg₂ _ ((sum_congr rfl fun _ _ ↦ sum_comm).trans sum_comm) sum_comm)
    rw [h1, mul_sum]
    exact sum_congr rfl fun k _ ↦ (linkOp_gaugeAct plaq a b J k F g).trans (hF _)

end LGT.MatterVariables

namespace LGT.GroupElement

open MatterVariables

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {V E P : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] {Λ : Lattice V E}
  {plaq : P → Σ x, Λ.Path x x}

/-- There is a ground state in two fields, for all real couplings. -/
theorem exists_isLowestTwoField (a b J h : ℝ) : ∃ (E₀ : ℝ) (f : EuclideanSpace ℂ (E → G)),
    IsLowestTwoField Λ plaq a b J h E₀ f := by
  have h1 : (⊤ : Submodule ℂ (EuclideanSpace ℂ (E → G))) ≠ ⊥ := fun h ↦ by
    have h2 : noFluxState G E ∈ (⊤ : Submodule ℂ (EuclideanSpace ℂ (E → G))) := trivial
    rw [h, Submodule.mem_bot] at h2
    exact noFluxState_ne_zero h2
  obtain ⟨E₀, x, -, hx0, hx, hmin⟩ := exists_lowest
    (isSymmetric_twoFieldHamiltonian (G := G) (Λ := Λ) (plaq := plaq) a b J h)
    (fun _ _ ↦ trivial) h1
  exact ⟨E₀, x, hx0, hx, fun f' ↦ hmin f' trivial⟩

/-- **A gauge-invariant ground state is a ground state among all wave functions**, if the charges
have an energy `J > 0`. -/
theorem IsPhysicalGround.isLowestTwoField {a b J E₀ : ℝ} {φ : PureState ℂ G V E}
    (hφ : IsPhysicalGround Λ plaq a b E₀ φ) (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 < J) :
    IsLowestTwoField Λ plaq a b J 0 E₀ (waveEquiv G V E φ) := by
  classical
  obtain ⟨E₁, f₁, h₁⟩ := exists_isLowestTwoField (G := G) (Λ := Λ) (plaq := plaq) a b J 0
  obtain ⟨l, ψ, hψ⟩ := VariableRates.exists_isTop (G := G)
    (z := Squares.rate (E := E) (V := V) a J) (fun u ↦ by rcases u with e | v; exacts [ha, hJ])
    (pot plaq b 0)
  have hE := lowest_eq plaq ha.le hb hJ.le le_rfl h₁ hψ
  -- the energy of an invariant wave function
  have hinv : ∀ f : EuclideanSpace ℂ (E → G), (∀ k g, f (gaugeAct (Λ := Λ) k g) = f g) →
      twoFieldHamiltonian Λ plaq a b J 0 f = waveHamiltonian Λ plaq a b f := fun f hf ↦ by
    have h1 : ∀ v, vertexAverage Λ v f = f := fun v ↦ by
      ext g
      have hq : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      rw [vertexAverage_apply]
      simp only [hf, sum_const, card_univ, nsmul_eq_mul]
      rw [inv_mul_cancel_left₀ hq]
    simp [twoFieldHamiltonian, h1]
  have hwave : ∀ k g, waveEquiv G V E φ (gaugeAct (Λ := Λ) k g) = waveEquiv G V E φ g :=
    (mem_physicalStates_iff Λ).1 hφ.mem
  have hen : twoFieldHamiltonian Λ plaq a b J 0 (waveEquiv G V E φ) =
      (E₀ : ℂ) • waveEquiv G V E φ := by
    rw [hinv _ hwave, ← waveEquiv_projectionHamiltonian, hφ.energy, map_smul]
  -- an invariant ground state
  obtain ⟨F, hF0, hFG, hF⟩ := exists_positive_invariant plaq hψ
  set f : EuclideanSpace ℂ (E → G) := WithLp.toLp 2 fun g ↦ (F g : ℂ) with hfdef
  have hf0 : f ≠ 0 := fun h0 ↦ (hF0 1).ne' (Complex.ofReal_eq_zero.1
    (congrArg (fun f : EuclideanSpace ℂ (E → G) ↦ f 1) h0))
  have hfG : ∀ k g, f (gaugeAct (Λ := Λ) k g) = f g := fun k g ↦
    congrArg (fun x : ℝ ↦ (x : ℂ)) (hFG k g)
  have hfE : twoFieldHamiltonian Λ plaq a b J 0 f = (E₁ : ℂ) • f := by
    ext g
    rw [hamiltonian_apply]
    have h4 : linkOp plaq (a : ℂ) b J (0 : ℝ) (fun g ↦ f g) g = (l : ℂ) * (F g : ℂ) := by
      rw [← Complex.ofReal_mul, ← hF g]
      exact linkOp_ofReal plaq a b J 0 F g
    rw [h4, PiLp.smul_apply, smul_eq_mul, hE]
    change _ * (F g : ℂ) - _ = _ * (F g : ℂ)
    push_cast
    ring
  have hle : E₀ ≤ E₁ := by
    have h5 : (waveEquiv G V E).symm f ∈ physicalStates G Λ :=
      (mem_physicalWaves_iff f).1 (mem_physicalWaves hfG)
    obtain ⟨x, hx, h6⟩ := hφ.lowest _ h5 (fun h ↦ hf0 ((waveEquiv G V E).symm.map_eq_zero_iff.1 h))
      E₁ (by
        apply (waveEquiv G V E).injective
        rw [waveEquiv_projectionHamiltonian, map_smul, LinearEquiv.apply_symm_apply, ← hinv f hfG,
          hfE])
    have h7 : E₁ = x := by exact_mod_cast hx
    rwa [h7]
  refine ⟨wave_ne_zero hφ.ne_zero, hen, fun f' ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans (h₁.lowest f')

end LGT.GroupElement

end
