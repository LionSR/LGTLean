/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.ChargedScalar.HiggsPotential
import LGTLean.Models.ChargedScalar.Leakage
import LGTLean.Net.Leakage.Energy

/-!
# Cutoffs for a charged scalar field from the conservation of the energy

The Hamiltonian `H_λ` of an abelian gauge theory with a charged scalar field and the quartic terms
`λ_v (φ†_v φ_v)²`, `LGTLean/Models/ChargedScalar/Quartic.lean`, is bounded from below by a multiple
of the occupations and the electric energy: `H_λ ≥ F - A` with
`F = Σ_e (f_e(l_e) - m_e) + 2 δ Σ_v (n^a_v + n^b_v + 1)` (`LGT.ChargedScalar.energyWeight`,
`LGT.ChargedScalar.exists_energyWeight_le`). With `LGTLean/Net/Leakage/Energy.lean` the conservation
of the energy gives, on any finite lattice without links from a vertex to itself:

* `LGT.ChargedScalar.exists_leakage_quartic`, `LGT.ChargedScalar.exists_leakage_higgsU1` — for a
  state `x` in the domain, the sum over all vertices of the probability of more than `N` particles
  and antiparticles, and over all links of the probability of a flux of electric energy at least
  `a ≤ 2 δ (N + 2)`, is at most `(⟨x, H_λ x⟩ + A ‖x‖²) / a` for **all** times. The coefficients of
  the quartic term grow quadratically with the occupations, so that the theorems on the leakage for
  a linear rate do not apply. For energies and constants `A` of the order of the volume `|V|` the
  *mean* over the vertices is bounded without the volume.
* `LGT.ChargedScalar.exists_truncation_of_energy` — without quartic terms, for on-site energies that
  dominate the hopping and the creation of pairs, there is a cutoff `n` in every interval
  `[L, L + N)` for which the truncated evolution has an error of at most `ε`, if
  `N ≥ 4 d (c B τ)² / ε⁴`, and the truncated Hamiltonian is essentially self-adjoint
  (`LGT.ChargedScalar.isSelfAdjoint_closure_cutoff_configHeight`). Here
  `c = (2 T + R + M) / (2 δ)` contains only the couplings at one vertex, and `B = ⟨x, H x⟩ + A ‖x‖²`
  bounds the energy.

*Comparison with* `LGT.ChargedScalar.truncation_cubic`. There the cutoff is of the order
`e^{γ |τ|} (1 + log (|V| / ε))` for all on-site energies; here it is of the order `(B τ)² / ε⁴`, for
on-site energies with `δ > 0`. For a fixed lattice, a fixed error and long times the second one is
smaller.

*Not proved.* There is no explicit rate for the convergence of the truncated evolutions with a
quartic term: they converge (`LGT.ChargedScalar.tendstoUniformlyOn_truncated_quartic`), but the
coefficients across the boundary of the cutoff `N` are of the order `N²`, while the energy bounds
only the first moment of the occupation. The constant `A` is not given in the statements; it is
explicit in the proof of `LGT.ChargedScalar.exists_le_formValue_quarticHamiltonian`. The statements
are not taken from a source.
-/

open scoped lp InnerProductSpace
open ManyBody

noncomputable section

namespace LGT

namespace ChargedScalar

open AbelianFlux PureFlux BoseMatter

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* ℂˣ) (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)
  (s : V → ℤ) {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)

/-! ### The energy bounds the occupations and the fluxes -/

/-- The electric energies above their lower bounds `m_e`, and `2 δ` for every particle, every
antiparticle and every vertex. -/
def energyWeight (f : E → F → ℝ) (m : E → ℝ) (δ : ℝ) (q : Config Bool F V E) : ℝ :=
  ∑ e, (f e (q.2 e) - m e) + ∑ v, 2 * δ * (Boson.level (q.1 v) + 1)

section Weight

variable {f : E → F → ℝ} {m : E → ℝ} {δ : ℝ} (hf : ∀ e l, m e ≤ f e l) (hδ : 0 < δ)
include hf hδ

omit [AddCommGroup F] [DecidableEq V] [DecidableEq E] in
theorem energyWeight_nonneg (q : Config Bool F V E) : 0 ≤ energyWeight f m δ q :=
  add_nonneg (Finset.sum_nonneg fun e _ ↦ sub_nonneg.mpr (hf e _)) (Finset.sum_nonneg fun v _ ↦
    mul_nonneg (by linarith) (by linarith [Boson.level_nonneg (q.1 v)]))

omit hδ in
omit [AddCommGroup F] [DecidableEq V] [DecidableEq E] in
theorem sum_level_le_energyWeight (q : Config Bool F V E) :
    2 * δ * ∑ v, (Boson.level (q.1 v) + 1) ≤ energyWeight f m δ q := by
  rw [energyWeight, Finset.mul_sum]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun e _ ↦ sub_nonneg.mpr (hf e _))

variable {W : V → ℕ → ℕ → ℝ} {r : V → ℝ} {t : E → ℂ} {lam : V → ℝ}

omit hf hδ in
/-- **The bound of the Hamiltonian from below by the occupations and the electric energy.** -/
theorem exists_energyWeight_le (hlam : ∀ v, 0 ≤ lam v)
    (hW : ∀ v, ∃ ρ C : ℝ, (∀ m n : ℕ, ρ * (m + n + 1) - C ≤ W v m n) ∧ 2 * δ ≤ ρ - r v ∧
      (lam v = 0 → 2 * hopRate Λ t v + 2 * δ ≤ ρ + r v)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, formValue (configBasis Bool F V E) (diagonalEnd (configBasis Bool F V E)
        fun q ↦ (energyWeight f m δ q : ℂ)) x ≤
      formValue (configBasis Bool F V E) (quarticHamiltonian χ u hc Λ s plaq β f W r t lam) x +
        A * ‖toL2 (configBasis Bool F V E) x‖ ^ 2 := by
  obtain ⟨C, hC⟩ := exists_le_formValue_quarticHamiltonian χ u hc Λ s plaq β f W r t lam hlam
    (δ := fun _ ↦ δ) hW
  refine ⟨max (C - ∑ e, m e) 0, le_max_right _ _, fun x ↦ ?_⟩
  have h1 : (diagonalEnd (configBasis Bool F V E) fun q ↦ (energyWeight f m δ q : ℂ)) =
      (diagonalEnd (configBasis Bool F V E)
        fun q ↦ (diagEnergy f (fun _ m n ↦ 2 * δ * (m + n + 1)) q : ℂ)) +
      diagonalEnd (configBasis Bool F V E) fun _ ↦ ((-∑ e, m e : ℝ) : ℂ) :=
    (configBasis Bool F V E).ext fun q ↦ by
      rw [LinearMap.add_apply, diagonalEnd_basis, diagonalEnd_basis, diagonalEnd_basis, ← add_smul,
        ← Complex.ofReal_add]
      congr 2
      rw [energyWeight, Finset.sum_sub_distrib]
      simp only [diagEnergy, fockEnergy, Boson.level]
      ring
  rw [h1, formValue_add, formValue_diagonalEnd_const]
  have h2 := hC x
  have h3 := mul_le_mul_of_nonneg_right (le_max_left (C - ∑ e, m e) 0)
    (sq_nonneg ‖toL2 (configBasis Bool F V E) x‖)
  linarith

end Weight

/-! ### The leakage at all times -/

section Leakage

variable {f : E → F → ℝ} {m : E → ℝ} {δ : ℝ} {W : V → ℕ → ℕ → ℝ} {r : V → ℝ} {t : E → ℂ}
  {lam : V → ℝ}

/-- **The occupations and fluxes at all times, with a quartic term.** Let the electric energies be
at least `m_e`, `λ_v ≥ 0` and `δ > 0`, and at every vertex `W_v(m, n) ≥ ρ_v (m + n + 1) - C_v` with
`2 δ ≤ ρ_v - r_v`, and `2 T_v + 2 δ ≤ ρ_v + r_v` for the hopping rate `T_v` if `λ_v = 0`. There is a
constant `A`, such that for every state `x` in the domain of the Hamiltonian, all `N` and
`a ≤ 2 δ (N + 2)` and all times `τ` the sum over the vertices of the weights of the configurations
with more than `N` particles and antiparticles, plus the sum over the links of the weights of the
fluxes `l` with `f_e(l) - m_e ≥ a`, is at most `(⟨x, H_λ x⟩ + A ‖x‖²) / a`. -/
theorem exists_leakage_quartic (h : IsSemibounded Λ f W r t lam) (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hf : ∀ e l, m e ≤ f e l) (hδ : 0 < δ)
    (hW : ∀ v, ∃ ρ C : ℝ, (∀ m n : ℕ, ρ * (m + n + 1) - C ≤ W v m n) ∧ 2 * δ ≤ ρ - r v ∧
      (lam v = 0 → 2 * hopRate Λ t v + 2 * δ ≤ ρ + r v)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x w, (x, w) ∈ (operatorOn (toL2 (configBasis Bool F V E))
        (quarticHamiltonian χ u hc Λ s plaq β f W r t lam)).closure.graph →
      ∀ (N : ℕ) (a : ℝ), a ≤ 2 * δ * (N + 2) → ∀ τ,
        a * (∑ v, ‖quarticEvolution χ u hc Λ s plaq β h hloop τ x -
            (cutoffSpace fun q ↦ q.1 v true + q.1 v false ≤ N).starProjection
              (quarticEvolution χ u hc Λ s plaq β h hloop τ x)‖ ^ 2 +
          ∑ e, ‖quarticEvolution χ u hc Λ s plaq β h hloop τ x -
            (cutoffSpace fun q ↦ f e (q.2 e) - m e < a).starProjection
              (quarticEvolution χ u hc Λ s plaq β h hloop τ x)‖ ^ 2) ≤
          (⟪x, w⟫_ℂ).re + A * ‖x‖ ^ 2 := by
  classical
  obtain ⟨A, hA0, hA⟩ := exists_energyWeight_le χ u hc Λ s plaq β (f := f) (m := m)
    h.quartic_nonneg hW
  refine ⟨A, hA0, fun x w hx N a ha τ ↦ ?_⟩
  let Pn : V ⊕ E → Config Bool F V E → Prop := Sum.elim
    (fun v q ↦ q.1 v true + q.1 v false ≤ N) fun e q ↦ f e (q.2 e) - m e < a
  have h1 := (isGeneratedBy_quarticEvolution χ u hc Λ s plaq β h hloop).leakage_of_form
    (isSelfAdjoint_closure_quarticHamiltonian χ u hc Λ s plaq β h hloop) hx
    (energyWeight_nonneg hf hδ) hA (P := Pn) (Λ := a) (fun q ↦ ?_) τ
  · rwa [Fintype.sum_sum_type] at h1
  · rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_sum_type, mul_add, add_comm, Finset.mul_sum,
      Finset.mul_sum, energyWeight]
    refine add_le_add (Finset.sum_le_sum fun e _ ↦ ?_) (Finset.sum_le_sum fun v _ ↦ ?_)
    · by_cases h2 : Pn (.inr e) q
      · rw [ite_eq_right (not_not.mpr h2), Nat.cast_zero, mul_zero]
        exact sub_nonneg.mpr (hf e _)
      · rw [ite_eq_left h2, Nat.cast_one, mul_one]
        exact not_lt.mp (show ¬f e (q.2 e) - m e < a from h2)
    · by_cases h2 : Pn (.inl v) q
      · rw [ite_eq_right (not_not.mpr h2), Nat.cast_zero, mul_zero]
        exact mul_nonneg (by linarith) (by linarith [Boson.level_nonneg (q.1 v)])
      · rw [ite_eq_left h2, Nat.cast_one, mul_one]
        refine ha.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        have h3 : (N : ℝ) + 1 ≤ q.1 v true + q.1 v false := by
          exact_mod_cast not_le.mp (show ¬q.1 v true + q.1 v false ≤ N from h2)
        rw [Boson.level]
        linarith

/-- **The occupations and fluxes at all times for the potential `μ |φ|² + λ |φ|⁴`** and the gauge
group `U(1)`: let `λ > 0` and `x > 0`, with every real `μ` of either sign, all magnetic couplings
and every background charge. There is a constant `A`, such that for every state `ψ` in the domain of
the Hamiltonian, all `N` and `a ≤ 2 x (N + 2)` and all times `τ`

`Σ_v Prob(n^a_v + n^b_v > N) + Σ_e Prob(l_e² ≥ a) ≤ (⟨ψ, H ψ⟩ + A ‖ψ‖²) / a`

in the state `e^{-iτH} ψ`. -/
theorem exists_leakage_higgsU1 {x lam : ℝ} (μ : ℝ) (hx : 0 < x) (hlam : 0 < lam)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ψ w, (ψ, w) ∈ (operatorOn (toL2 (configBasis Bool ℤ V E))
        (higgsHamiltonianU1 Λ s plaq β x μ lam)).closure.graph →
      ∀ (N : ℕ) (a : ℝ), a ≤ 2 * x * (N + 2) → ∀ τ,
        a * (∑ v, ‖quarticEvolution (integerPairing Circle.toUnits) 1
              (integerPairing_one Circle.toUnits) Λ s plaq β
              (isSemibounded_higgsU1 Λ μ hx.le hlam) hloop τ ψ -
            (cutoffSpace fun q ↦ q.1 v true + q.1 v false ≤ N).starProjection
              (quarticEvolution (integerPairing Circle.toUnits) 1
                (integerPairing_one Circle.toUnits) Λ s plaq β
                (isSemibounded_higgsU1 Λ μ hx.le hlam) hloop τ ψ)‖ ^ 2 +
          ∑ e, ‖quarticEvolution (integerPairing Circle.toUnits) 1
              (integerPairing_one Circle.toUnits) Λ s plaq β
              (isSemibounded_higgsU1 Λ μ hx.le hlam) hloop τ ψ -
            (cutoffSpace fun q ↦ (q.2 e : ℝ) ^ 2 < a).starProjection
              (quarticEvolution (integerPairing Circle.toUnits) 1
                (integerPairing_one Circle.toUnits) Λ s plaq β
                (isSemibounded_higgsU1 Λ μ hx.le hlam) hloop τ ψ)‖ ^ 2) ≤
          (⟪ψ, w⟫_ℂ).re + A * ‖ψ‖ ^ 2 := by
  have h1 := exists_leakage_quartic (integerPairing Circle.toUnits) 1
    (integerPairing_one Circle.toUnits) Λ s plaq β (isSemibounded_higgsU1 Λ μ hx.le hlam) hloop
    (m := fun _ ↦ 0) (fun _ _ ↦ sq_nonneg _) hx fun v ↦
      ⟨x + (μ + 2 * x), 0, fun m n ↦ (sub_zero _).le, by linarith, fun h0 ↦ (hlam.ne' h0).elim⟩
  simpa only [sub_zero] using h1

end Leakage

/-! ### The truncation without a quartic term -/

section Truncation

/-- The largest occupation number and the largest height of a flux. -/
def configHeight (h : F → ℕ) (q : Config Bool F V E) : ℕ :=
  max (Finset.univ.sup fun v ↦ max (q.1 v true) (q.1 v false)) (Finset.univ.sup fun e ↦ h (q.2 e))

omit [AddCommGroup F] [DecidableEq V] [DecidableEq E] in
theorem configHeight_le_iff {h : F → ℕ} {q : Config Bool F V E} {n : ℕ} :
    configHeight h q ≤ n ↔ (∀ v σ, q.1 v σ ≤ n) ∧ ∀ e, h (q.2 e) ≤ n := by
  simp only [configHeight, max_le_iff, Finset.sup_le_iff, Finset.mem_univ, true_implies,
    Bool.forall_bool, and_comm]

omit [Fintype P] in
/-- A term of the Hamiltonian changes the height at most by `d`. -/
theorem configHeight_flowCfg_le {h : F → ℕ} {D d : ℕ} (hD1 : 1 ≤ D)
    (hD : ∀ p e, |(plaq p).2.flow e| ≤ D) (hd1 : 1 ≤ d)
    (hd : ∀ l (z : ℤ), |z| ≤ D → h (l + z • u) ≤ h l + d) (j : (E × Bool × Bool) ⊕ (V ⊕ P))
    (q : Config Bool F V E) :
    configHeight h (flowCfg u Λ plaq j q) ≤ configHeight h q + d ∧
      configHeight h (flowCfgAdj u Λ plaq j q) ≤ configHeight h q + d := by
  obtain ⟨h1, h2⟩ := configHeight_le_iff.mp (le_refl (configHeight h q))
  have hD2 : (1 : ℤ) ≤ D := by exact_mod_cast hD1
  have h3 : ∀ e (z : ℤ), |z| ≤ D → h (q.2 e + z • u) ≤ configHeight h q + d := fun e z hz ↦
    (hd _ z hz).trans (Nat.add_le_add_right (h2 e) d)
  have h4 : ∀ v σ, q.1 v σ ≤ configHeight h q + d := fun v σ ↦ (h1 v σ).trans (Nat.le_add_right _ _)
  have h5 : ∀ e, h (q.2 e) ≤ configHeight h q + d := fun e ↦ (h2 e).trans (Nat.le_add_right _ _)
  -- an occupation number changes at most by one
  have hup : ∀ (n : Bool → ℕ) σ τ, up σ n τ ≤ n τ + 1 := fun n σ τ ↦ by
    cases σ <;> cases τ <;> simp [up, Boson.e]
    omega
  have hdown : ∀ (n : Bool → ℕ) σ τ, down σ n τ ≤ n τ + 1 := fun n σ τ ↦ by
    cases σ <;> cases τ <;> simp [down, Boson.e]
    omega
  have hhop : ∀ e i, configHeight h (hopCfg u Λ e i q) ≤ configHeight h q + d := fun e i ↦ by
    refine configHeight_le_iff.mpr ⟨fun w τ ↦ ?_, fun e' ↦ ?_⟩
    · refine le_trans ?_ (Nat.add_le_add (h1 w τ) hd1)
      simp only [hopCfg, Function.update_apply]
      split_ifs with h6 h7
      · rw [h6]; exact hup _ _ _
      · rw [h7]; exact hdown _ _ _
      · exact Nat.le_succ _
    · rcases eq_or_ne e' e with rfl | he
      · obtain ⟨b, i⟩ := i
        cases b
        · simpa [hopCfg, step, ← sub_eq_add_neg] using h3 e' (-1) (by simpa using hD2)
        · simpa [hopCfg, step] using h3 e' 1 (by simpa using hD2)
      · simpa [hopCfg, Function.update_of_ne he] using h5 e'
  rcases j with ⟨e, i⟩ | v | p
  · exact ⟨hhop e _, hhop e _⟩
  · refine ⟨configHeight_le_iff.mpr ⟨fun w σ ↦ ?_, h5⟩, configHeight_le_iff.mpr ⟨fun w σ ↦ ?_, h5⟩⟩
    · rcases eq_or_ne w v with rfl | hw
      · have h6 := h1 w σ
        cases σ <;> simp [flowCfg, Boson.e] at h6 ⊢ <;> omega
      · simpa [flowCfg, Function.update_of_ne hw] using h4 w σ
    · rcases eq_or_ne w v with rfl | hw
      · have h6 := h1 w σ
        cases σ <;> simp [flowCfgAdj, Boson.e] at h6 ⊢ <;> omega
      · simpa [flowCfgAdj, Function.update_of_ne hw] using h4 w σ
  · refine ⟨configHeight_le_iff.mpr ⟨h4, fun e ↦ h3 e _ (hD p e)⟩,
      configHeight_le_iff.mpr ⟨h4, fun e ↦ ?_⟩⟩
    have h6 := h3 e (-(plaq p).2.flow e) (by rw [abs_neg]; exact hD p e)
    rwa [neg_smul, ← sub_eq_add_neg] at h6

variable {f : E → F → ℝ} {m : E → ℝ} {δ : ℝ} {W : V → ℕ → ℕ → ℝ} {r : V → ℝ} {t : E → ℂ}

omit [AddCommGroup F] [DecidableEq E] in
/-- The sum of the coefficients of all terms is at most
`((2 T + R + M) / (2 δ)) (Σ_e (f_e - m_e) + 2 δ Σ_v (n_v + 1))`. -/
theorem sum_norm_flowAmp_le {T R M : ℝ} (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
    (hf : ∀ e l, m e ≤ f e l)
    (hδ : 0 < δ) (hT : ∀ v, ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ T) (hT0 : 0 ≤ T)
    (hR : ∀ v, |r v| ≤ R) (hR0 : 0 ≤ R) (hM : ∑ p, 2 * ‖β p‖ ≤ M * Fintype.card V) (hM0 : 0 ≤ M)
    (q : Config Bool F V E) :
    ∑ j, (‖flowAmp Λ β r t j q‖ + ‖flowAmpAdj Λ β r t j q‖) ≤
      (2 * T + R + M) / (2 * δ) * energyWeight f m δ q := by
  set g : V → ℝ := fun v ↦ Boson.level (q.1 v) + 1 with hg
  have hg1 : ∀ v, 1 ≤ g v := fun v ↦ le_add_of_nonneg_left (Boson.level_nonneg _)
  have hg0 : ∀ v, 0 ≤ g v := fun v ↦ zero_le_one.trans (hg1 v)
  have h1 : ∑ e, ∑ i : Bool × Bool, (‖flowAmp Λ β r t (.inl (e, i)) q‖ +
      ‖flowAmpAdj Λ β r t (.inl (e, i)) q‖) ≤ 2 * (T * ∑ v, g v) := by
    refine le_trans (Finset.sum_le_sum fun e _ ↦ ?_)
      ((Finset.mul_sum _ _ _).symm.le.trans
        (mul_le_mul_of_nonneg_left (sum_mul_ends_le hloop hT hg0) two_pos.le))
    calc _ = ‖t e‖ * ∑ i : Bool × Bool × Bool, ‖hopAmp Λ e i q‖ := by
          simp only [flowAmp, flowAmpAdj, Sum.elim_inl, norm_mul, norm_orient,
            Fintype.sum_prod_type, Fintype.sum_bool]
          ring
      _ ≤ ‖t e‖ * (2 * linkOcc Λ e q + 4) :=
          mul_le_mul_of_nonneg_left (sum_norm_hopAmp_le Λ e q) (norm_nonneg _)
      _ = _ := by rw [linkOcc, hg]; ring
  have h2 : ∑ v, (‖flowAmp Λ β r t (.inr (.inl v)) q‖ +
      ‖flowAmpAdj Λ β r t (.inr (.inl v)) q‖) ≤ R * ∑ v, g v := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have h3 := norm_pairAmp_le (q.1 v false + 1) (q.1 v true + 1)
    have h4 := norm_pairAmp_le (q.1 v true) (q.1 v false)
    simp only [flowAmp, flowAmpAdj, Sum.elim_inl, Sum.elim_inr, norm_mul (r v : ℂ),
      norm_mul (star (r v : ℂ)), norm_star, Complex.norm_real, Real.norm_eq_abs]
    rw [← mul_add]
    refine mul_le_mul (hR v) ?_ (by positivity) hR0
    push_cast at h3
    simp only [hg, Boson.level]
    linarith
  have h3 : ∑ p, (‖flowAmp Λ β r t (.inr (.inr p)) q‖ +
      ‖flowAmpAdj Λ β r t (.inr (.inr p)) q‖) ≤ M * ∑ v, g v := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun p _ ↦ ?_))
      (hM.trans (mul_le_mul_of_nonneg_left ?_ hM0))
    · simp only [flowAmp, flowAmpAdj, Sum.elim_inr, mul_one, norm_star]
      ring
    · rw [← nsmul_one, ← Finset.card_univ, ← Finset.sum_const]
      exact Finset.sum_le_sum fun v _ ↦ hg1 v
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine (add_le_add h1 (add_le_add h2 h3)).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (sum_level_le_energyWeight hf q)
    (by positivity : 0 ≤ 2 * T + R + M))
  ring

omit [Fintype P] in
/-- The coefficients of the terms that begin or end below the height `n`. -/
private theorem norm_flowAmp_le_of_configHeight (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (h : F → ℕ)
    (n : ℕ) (j : (E × Bool × Bool) ⊕ (V ⊕ P)) (q : Config Bool F V E)
    (hq : configHeight h q ≤ n ∨ configHeight h (flowCfg u Λ plaq j q) ≤ n) :
    ‖flowAmp Λ β r t j q‖ ≤ Sum.elim (fun j ↦ ‖t j.1‖ * (n + 1))
      (Sum.elim (fun v ↦ |r v| * (n + 1)) fun p ↦ ‖β p‖) j :=
  norm_flowAmp_le_of_le u Λ plaq hloop (hq.imp (fun h1 ↦ (configHeight_le_iff.mp h1).1)
    fun h1 ↦ (configHeight_le_iff.mp h1).1)

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [Fintype P] in
private theorem flowBound_nonneg (n : ℕ) (j : (E × Bool × Bool) ⊕ (V ⊕ P)) :
    0 ≤ Sum.elim (fun j ↦ ‖t j.1‖ * ((n : ℝ) + 1))
      (Sum.elim (fun v ↦ |r v| * ((n : ℝ) + 1)) fun p ↦ ‖β p‖) j := by
  rcases j with e | v | p
  · exact mul_nonneg (norm_nonneg _) (by positivity)
  · exact mul_nonneg (abs_nonneg _) (by positivity)
  · exact norm_nonneg _

/-- **The Hamiltonian truncated at the height `n` is essentially self-adjoint**, for all electric
and on-site energies and every function `h` of the fluxes, also if infinitely many fluxes have a
height of at most `n`. So the truncated evolution exists. -/
theorem isSelfAdjoint_closure_cutoff_configHeight (W : V → ℕ → ℕ → ℝ)
    (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (h : F → ℕ) (n : ℕ) :
    IsSelfAdjoint (operatorOn (toL2 (configBasis Bool F V E))
      (cutoffEnd (configBasis Bool F V E) (fun q ↦ configHeight h q ≤ n) *
        hermitianHamiltonian χ u hc Λ s plaq β f W r t *
          cutoffEnd (configBasis Bool F V E) fun q ↦ configHeight h q ≤ n)).closure := by
  rw [hermitianHamiltonian_eq_flowOp]
  exact isSelfAdjoint_closure_cutoff_of_adjointPairs (isAdjointPair_flowOp χ u hc Λ s plaq β r t
    hloop) (flowBound_nonneg β n) (norm_flowAmp_le_of_configHeight u Λ plaq β hloop h n)

/-- **A good cutoff from the energy.** Let the electric energies be at least `m_e` and `δ > 0`, and
at every vertex `W_v(m, n) ≥ ρ_v (m + n + 1) - C_v` with `2 δ ≤ ρ_v - r_v` and
`2 T_v + 2 δ ≤ ρ_v + r_v` for the hopping rate `T_v`. Let the sum of `|t_e|` at every vertex be at
most `T`, `|r_v| ≤ R` and `∑_p 2 |β_p| ≤ M |V|`, and let `V_n` be the evolution with at most `n`
particles and `n` antiparticles at every vertex and fluxes of height `h ≤ n`, where a multiple
`z u` with `|z| ≤ D` changes the height at most by `d`, and every closed path runs at most `D` times
through a link. There is a constant `A`, such that for every state `x` in the domain of the
Hamiltonian with configurations of height at most `L`, and for
`N ≥ 4 d (c B τ)² / ε⁴`, `c = (2 T + R + M) / (2 δ)`, `B = ⟨x, H x⟩ + A ‖x‖²`, the error
`‖e^{-iτH} x - V_n(τ) x‖` is at most `ε` for some `n` with `L ≤ n < L + N`. -/
theorem exists_truncation_of_energy (hloop : ∀ e, Λ.src e ≠ Λ.dst e) (hf : ∀ e l, m e ≤ f e l)
    (hδ : 0 < δ)
    (hW : ∀ v, ∃ ρ C : ℝ, (∀ m n : ℕ, ρ * (m + n + 1) - C ≤ W v m n) ∧ 2 * δ ≤ ρ - r v ∧
      2 * hopRate Λ t v + 2 * δ ≤ ρ + r v) {T R M : ℝ}
    (hT : ∀ v, ∑ e with Λ.src e = v ∨ Λ.dst e = v, ‖t e‖ ≤ T) (hT0 : 0 ≤ T)
    (hR : ∀ v, |r v| ≤ R) (hR0 : 0 ≤ R) (hM : ∑ p, 2 * ‖β p‖ ≤ M * Fintype.card V) (hM0 : 0 ≤ M)
    {h : F → ℕ} {D d : ℕ} (hD1 : 1 ≤ D) (hD : ∀ p e, |(plaq p).2.flow e| ≤ D) (hd1 : 1 ≤ d)
    (hd : ∀ l (z : ℤ), |z| ≤ D → h (l + z • u) ≤ h l + d)
    {U' : ℕ → UnitaryFlow ℓ²(Config Bool F V E, ℂ)}
    (hU' : ∀ n, IsGeneratedBy (configBasis Bool F V E) (U' n)
      (cutoffEnd (configBasis Bool F V E) (fun q ↦ configHeight h q ≤ n) *
        hermitianHamiltonian χ u hc Λ s plaq β f W r t *
          cutoffEnd (configBasis Bool F V E) fun q ↦ configHeight h q ≤ n)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x w, (x, w) ∈ (operatorOn (toL2 (configBasis Bool F V E))
        (hermitianHamiltonian χ u hc Λ s plaq β f W r t)).closure.graph →
      ∀ L : ℕ, x ∈ cutoffSpace (fun q ↦ configHeight h q ≤ L) →
      ∀ (N : ℕ) (ε τ : ℝ), 0 < N → 0 < ε →
        4 * d * ((2 * T + R + M) / (2 * δ) * ((⟪x, w⟫_ℂ).re + A * ‖x‖ ^ 2) * τ) ^ 2 ≤ ε ^ 4 * N →
        ∃ n, L ≤ n ∧ n < L + N ∧
          ‖evolution χ u hc Λ s plaq β f W r t hloop τ x - U' n τ x‖ ≤ ε := by
  obtain ⟨A, hA0, hA⟩ := exists_energyWeight_le χ u hc Λ s plaq β (f := f) (m := m) (lam := 0)
    (fun _ ↦ le_rfl) fun v ↦ by
      obtain ⟨ρ, C, h1, h2, h3⟩ := hW v
      exact ⟨ρ, C, h1, h2, fun _ ↦ h3⟩
  rw [quarticHamiltonian_zero] at hA
  refine ⟨A, hA0, fun x w hx L hxL N ε τ hN0 hε hN ↦ ?_⟩
  have hgen := isGeneratedBy_evolution χ u hc Λ s plaq β f W r t hloop
  have hsa := isSelfAdjoint_closure_hermitianHamiltonian χ u hc Λ s plaq β f W r t hloop
  have hsa' := isSelfAdjoint_closure_cutoff_configHeight χ u hc Λ s plaq β (f := f) (r := r)
    (t := t) W hloop h
  have hp := isAdjointPair_flowOp χ u hc Λ s plaq β r t hloop
  rw [hermitianHamiltonian_eq_flowOp] at hgen hsa hsa' hU' hA hx
  refine hgen.exists_cutoff_norm_sub_le hsa hU' hsa'
    (fun n ↦ ⟨_, isL2Bounded_cross_of_adjointPairs hp (flowBound_nonneg β n)
      (norm_flowAmp_le_of_configHeight u Λ plaq β hloop h n)⟩)
    (energyWeight_nonneg hf hδ) hA0 hA (c := (2 * T + R + M) / (2 * δ)) (by positivity)
    (fun q s hq ↦ (sum_norm_repr_le_of_adjointPairs hp hq).trans
      (sum_norm_flowAmp_le Λ β hloop hf hδ hT hT0 hR hR0 hM hM0 q)) (d := d) (fun q q' hq ↦ ?_) hx
    hxL hN0 hε hN
  rcases exists_of_repr_adjointPairs_ne_zero hp hq with h1 | ⟨j, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · rw [h1]
    exact Nat.le_add_right _ _
  · have h3 := (configHeight_flowCfg_le u Λ plaq hD1 hD hd1 hd j q').2
    rwa [h2, ((hp j).left_inv q h1).1, ← h2] at h3
  · have h3 := (configHeight_flowCfg_le u Λ plaq hD1 hD hd1 hd j q').1
    rwa [h2, ((hp j).right_inv q h1).1, ← h2] at h3

end Truncation

end ChargedScalar

end LGT

end
