/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.CellCorrelation
import LGTLean.Examples.Z2Square.SquareAlgebra
import LGTLean.Examples.Z2Square.TwoFieldPhases

/-!
# The toric code in two fields: topological order for all local operators

`H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e` on the space of all states of the links of
the `L × L` torus, `b = 2 |β|`, `J > 0`.

`LGT.Z2.exists_stableLocalOrder`: **for every `κ < l |β|` and every `J > 0` there is `h₀ > 0` such
that for all `|h| ≤ h₀` and all large `L` there are four orthonormal eigenvectors `ψ_i` with
energies within `C e^{-c L}`, a gap `g > 0` above them, and for every operator `O` on the links of a
square of side `r`**

`|⟨ψ_i, O ψ_j⟩ - z δ_{ij}| ≤ ‖O‖ C_r e^{-c_r L}`

with a number `z` that depends on `O`. The constants do not depend on `h`, `L`, `O` and the place of
the square. So no operator on a region of a fixed size splits the four levels or distinguishes the
states in their span: they do not come from a broken global symmetry with a local order parameter.
`l` is the critical value of the `ℤ₂` gauge theory: there, on the gauge-invariant states and without
the terms `A_v` and `Z_e`, topological order holds if and only if `κ < l |β|`.

*Proof.* By `LGT.Z2.exists_lowStates_local_of_covariance` it is enough that the covariance of the
insertions of a local operator at two times is small (`LGT.Z2.HasCellCovariance`); this is
`LGT.Z2.exists_cell_covariance_le` (`LGT.Z2.exists_hasCellCovariance`).

The links of a square of side `r` are the `2 r²` links that start at its `r²` vertices.

**Limits.** The constants `C_r`, `c_r` and the smallest `L` depend on the side `r`, without a bound,
so this is not a statement for regions that grow with `L`, as in the condition of arXiv:1001.0344.
No value of `h₀` is given.

## Main definitions

* `LGT.Z2.HasUniformLocalOrder` — the property above for all `|h| ≤ h₀`, with the same constants.

## Main results

* `LGT.Z2.exists_hasUniformLocalOrder`, `LGT.Z2.exists_stableLocalOrder`.
-/

open Finset Matrix Filter

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Z2

open GroupElement LGT.Ising LGT.CubicCells LGT.SpinClusters

/-- **The hypotheses of `LGT.Z2.exists_cell_covariance_le` hold** for infinitely many time steps,
small values of the second field and all `κ ≤ κ₀`, with the same constants, if the finite criterion
of the pure gauge theory holds for `κ₀`. -/
theorem exists_cellInputs_of_criterion {κ₀ β J : ℝ} (hκ₀ : 0 ≤ κ₀) (hβ : β < 0) (hJ : 0 < J)
    (h : HasFiniteCriterion κ₀ β) : ∃ M : Set ℕ, (∃ᶠ m in atTop, m ∈ M) ∧ ∃ h₀ > 0,
      ∃ C₀ c₀ C θ : ℝ, 0 ≤ C₀ ∧ 0 < c₀ ∧ 0 ≤ C ∧ 0 < θ ∧ ∀ κ ∈ Set.Icc 0 κ₀,
        RareInnerShellsWith C₀ c₀ M κ (-(2 * β)) J h₀ ∧ CellDecayWith C θ M κ (-(2 * β)) J h₀ := by
  obtain ⟨M, R, hM⟩ := hasFiniteCriterion_iff.1 h
  have hb : 0 < -(2 * β) := by linarith
  obtain ⟨C₁, κ₁, hC₁, hκ₁, hdual⟩ := exists_dualDecayWith M R
  obtain ⟨h₁, hh₁, C₀, c₀, hC₀, hc₀, hbad⟩ := exists_rareBadShells_of_isBox hb hJ hC₁ hκ₁
  obtain ⟨h₂, hh₂, C₂, c₂, hC₂, hc₂, hrare⟩ := exists_rareBadShellsWith hb hJ hC₁ hκ₁
  obtain ⟨C, c, hC, hc, hosc⟩ := exists_smallOscillationWith hβ hJ h₂ M R
  obtain ⟨h₃, hh₃, -, C', θ, hC', hθ, H⟩ :=
    exists_hasCellDecay_uniform hκ₀ hb.le hJ.le hh₂ hC₂ hc₂ hC hc 1 1
  refine ⟨{m | IsGoodStep κ₀ β M R m}, hM, min h₁ h₃, lt_min hh₁ hh₃, C₀, c₀, C', θ, hC₀, hc₀, hC',
    hθ, fun κ hκ ↦ ⟨?_, ?_⟩⟩
  · have h4 := (hbad κ _ hκ.1 (hdual hκ.1 hβ)).mono (min_le_left h₁ h₃)
    exact fun m hm ↦ h4 m (isGoodStep_mono hκ.1 hκ.2 hβ hm)
  · have h4 := (H κ hκ _ (hrare κ _ hκ.1 (hdual hκ.1 hβ)) (hosc κ hκ.1)).mono (min_le_right h₁ h₃)
    exact fun m hm ↦ h4 m (isGoodStep_mono hκ.1 hκ.2 hβ hm)

/-- **The covariance of local insertions at two times is small** up to the critical point. -/
theorem exists_hasCellCovariance {κ₀ β J : ℝ} (hκ₀ : 0 ≤ κ₀) (hβ : β < 0) (hJ : 0 < J)
    (h : HasFiniteCriterion κ₀ β) : ∃ h₀ > 0, HasCellCovariance κ₀ (-(2 * β)) J h₀ := by
  classical
  obtain ⟨M, hM, h₀, hh₀, C₀, c₀, C, θ, hC₀, hc₀, hC, hθ, hin⟩ :=
    exists_cellInputs_of_criterion hκ₀ hβ hJ h
  have hb : 0 ≤ -(2 * β) := by linarith
  refine ⟨h₀, hh₀, fun r ↦ ?_⟩
  obtain ⟨C', c', hC', hc', L₀, H⟩ := exists_cell_covariance_le hκ₀ hb hJ.le hh₀.le hC₀ hc₀ hC
    hθ r
  refine ⟨3 ^ (4 * r ^ 2) * 3 ^ (4 * r ^ 2) * C', c', by positivity, hc', L₀,
    fun κ hκ' L _ hL s hs ↦ hM.mono fun m hm v G F hGF n hn hN ↦ ?_⟩
  have hκ : 0 < κ := hκ'.1
  have hκI : κ ∈ Set.Icc 0 κ₀ := ⟨hκ.le, hκ'.2⟩
  -- the number of the links
  let Q : Finset ((ZMod L × ZMod L) × Bool) :=
    (range r ×ˢ range r ×ˢ (univ : Finset Bool)).image fun q ↦
      ((v.1 + (q.1 : ZMod L), v.2 + (q.2.1 : ZMod L)), q.2.2)
  have hQ : Q.card ≤ 2 * r ^ 2 := by
    refine card_image_le.trans (le_of_eq ?_)
    rw [card_product, card_product, card_range, card_univ, Fintype.card_bool]
    ring
  have hmem : ∀ e, InSquare v r e → e ∈ Q := fun e ⟨i, j, hi, hj, h⟩ ↦
    mem_image.2 ⟨(i, j, e.2), by simp [hi, hj], Prod.ext h.symm rfl⟩
  have hcard : G.card + F.card ≤ 4 * r ^ 2 := by
    have h1 := card_le_card fun e (he : e ∈ G) ↦ hmem e (hGF e (mem_union_left _ he))
    have h2 := card_le_card fun e (he : e ∈ F) ↦ hmem e (hGF e (mem_union_right _ he))
    omega
  have hpow : (3 : ℝ) ^ (G.card + F.card) ≤ 3 ^ (4 * r ^ 2) :=
    pow_le_pow_right₀ (by norm_num) hcard
  have hδ : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
  have hP : ∀ e : (TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n),
      0 ≤ couplingProb (gridCoupling L n κ (-(2 * β)) J s m) e ∧
        couplingProb (gridCoupling L n κ (-(2 * β)) J s m) e ≤ 1 := fun e ↦ by
    have h1 : ∀ e : (TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n),
        0 ≤ gridCoupling L n κ (-(2 * β)) J s m e ∧
          gridCoupling L n κ (-(2 * β)) J s m e ≤ 1 := by
      rintro (⟨x, k⟩ | ⟨x, i⟩)
      exacts [plaqCoupling_mem (mul_nonneg hδ hκ.le) (mul_nonneg hδ hb) k,
        linkCoupling_mem (mul_nonneg hδ hJ.le) (mul_nonneg hδ hs.1.le) i]
    exact ⟨couplingProb_nonneg (fun e ↦ (h1 e).1) (fun e ↦ (h1 e).2) e,
      couplingProb_le_one (fun e ↦ (h1 e).1) (fun e ↦ (h1 e).2) e⟩
  -- the cells of the two insertions
  set N : Fin (n + 1) := ⟨L * (m + 1), by omega⟩ with hNdef
  set N' : Fin (n + 1) := ⟨L * (m + 1) - 1, by omega⟩ with hNdef'
  have hdep : ∀ (z y : Fin (n + 1)) (O O' : Finset ((TorusVertex (timeSides L n) × Fin 3) ⊕
      TorusLink (timeSides L n))), O ∩ (G.image (spaceCell z) ∪ F.image (slabCell y)) =
        O' ∩ (G.image (spaceCell z) ∪ F.image (slabCell y)) →
      localInsertion (gridCoupling L n κ (-(2 * β)) J s m) G F z y O =
        localInsertion (gridCoupling L n κ (-(2 * β)) J s m) G F z y O' := fun z y O O' h1 ↦ by
    have h2 : ∀ c ∈ G.image (spaceCell z) ∪ F.image (slabCell y), c ∈ O ↔ c ∈ O' := fun c hc ↦ by
      have h3 := Finset.ext_iff.1 h1 c
      simpa only [mem_inter, hc, and_true] using h3
    exact localInsertion_congr _
      (fun e he ↦ h2 _ (mem_union_left _ (mem_image_of_mem _ he)))
      fun e he ↦ h2 _ (mem_union_right _ (mem_image_of_mem _ he))
  have key := H κ hκI M (hin κ hκI).1 (hin κ hκI).2 L hL m hm s hs n hn v
    (G.image (spaceCell 0) ∪ F.image (slabCell 0))
    (G.image (spaceCell N) ∪ F.image (slabCell N'))
    (localInsertion (gridCoupling L n κ (-(2 * β)) J s m) G F 0 0)
    (localInsertion (gridCoupling L n κ (-(2 * β)) J s m) G F N N')
    (3 ^ (4 * r ^ 2)) (3 ^ (4 * r ^ 2)) (fun c hc ↦ by
      rcases mem_union.1 hc with hc | hc <;> obtain ⟨e, he, rfl⟩ := mem_image.1 hc
      · obtain ⟨i, j, hi, hj, h1⟩ := hGF e (mem_union_left _ he)
        exact ⟨i, hi, j, hj, congrArg (atTime · 0) h1⟩
      · obtain ⟨i, j, hi, hj, h1⟩ := hGF e (mem_union_right _ he)
        exact ⟨i, hi, j, hj, congrArg (atTime · 0) h1⟩) (fun c hc ↦ by
      rcases mem_union.1 hc with hc | hc <;> obtain ⟨e, he, rfl⟩ := mem_image.1 hc
      · exact ⟨e.1, N, rfl, Nat.le_succ _, le_rfl⟩
      · refine ⟨e.1, N', rfl, ?_, ?_⟩
        · change L * (m + 1) ≤ L * (m + 1) - 1 + 1
          omega
        · change L * (m + 1) - 1 ≤ L * (m + 1)
          omega) (hdep 0 0) (hdep N N') (fun p hp hp1 hpI ↦
      (mean_abs_localInsertion_le hκ hb hJ.le hs.1 m G F 0 0 hp hp1
        (fun e he ↦ hpI _ (mem_union_left _ (mem_image_of_mem _ he)))
        fun e he ↦ hpI _ (mem_union_right _ (mem_image_of_mem _ he))).trans hpow)
    ((mean_abs_localInsertion_le hκ hb hJ.le hs.1 m G F N N' (fun e ↦ (hP e).1)
      (fun e ↦ (hP e).2) (fun _ _ ↦ rfl) fun _ _ ↦ rfl).trans hpow)
  exact (le_abs_self _).trans (key.trans (le_of_eq (by ring)))

/-! ### Topological order for all local operators -/

/-- **Topological order for all local operators**, for the fields `|h| ≤ h₀` with the same
constants: four orthonormal low states with exponentially close energies and a uniform gap above
them, and every operator on a square of side `r` with the norm at most `B` is, between these states,
a multiple of the identity up to `B C_r e^{-c_r L}`. The states do not depend on `r` and the
operator. -/
def HasUniformLocalOrder (κ b J h₀ : ℝ) : Prop :=
  ∃ C c g : ℝ, 0 < c ∧ 0 < g ∧ ∃ L₀ : ℕ, ∃ (C' c' : ℕ → ℝ) (L' : ℕ → ℕ), (∀ r, 0 < c' r) ∧
    ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ h : ℝ, |h| ≤ h₀ →
      ∃ ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
        IsLowStates L κ b J h C c g ψ ∧
        ∀ r, L' r ≤ L → ∀ (v : ZMod L × ZMod L), ∀ O ∈ squareAlgebra v r, ∀ B : ℝ, 0 ≤ B →
          HasNormLE O B → IsNearlyScalar ψ O (B * (C' r * Real.exp (-(c' r * L))))

/-- **Topological order for all local operators at every `κ ≤ κ₀`**, `κ = 0` included, with the same
interval of the second field, if the finite criterion of the pure gauge theory holds for `κ₀`. -/
theorem exists_hasUniformLocalOrder {κ₀ β J : ℝ} (hκ₀ : 0 < κ₀) (hβ : β < 0) (hJ : 0 < J)
    (h : HasFiniteCriterion κ₀ β) :
    ∃ h₀ > 0, ∀ κ ∈ Set.Icc 0 κ₀, HasUniformLocalOrder κ (-(2 * β)) J h₀ := by
  obtain ⟨h₁, hh₁, hcov⟩ := exists_hasCellCovariance hκ₀.le hβ hJ h
  obtain ⟨h₂, hh₂, hbox⟩ := exists_hasBoxDecay_of_criterion_uniform hκ₀.le hβ hJ h
  refine ⟨min h₁ h₂, lt_min hh₁ hh₂, fun κ hκ ↦ ?_⟩
  obtain ⟨C, c, g, hc, hg, L₀, C', c', L', hc', H⟩ :=
    exists_lowStates_local_of_covariance hκ₀ hκ hβ hJ hh₁ hh₂
      (hasFiniteCriterion_mono hκ.1 hκ.2 hβ h) (hbox κ hκ) hcov
  refine ⟨C, c, g, hc, hg, L₀, fun r ↦ 4 ^ (2 * r ^ 2) * |C' r|, c', L', hc',
    fun L _ hL h hh ↦ ?_⟩
  obtain ⟨ψ, h3, h4⟩ := H L hL h hh
  refine ⟨ψ, h3, fun r hr v O hO B hB hOB ↦ ?_⟩
  obtain ⟨x, rfl, hx⟩ := exists_eq_squareOperator hO hB hOB
  refine (h4 r hr v x).mono ?_
  have h5 : 0 ≤ ∑ a, ‖x a‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
  calc (∑ a, ‖x a‖) * (C' r * Real.exp (-(c' r * L)))
      ≤ (∑ a, ‖x a‖) * (|C' r| * Real.exp (-(c' r * L))) := by
        gcongr
        exact le_abs_self _
    _ ≤ (4 ^ (2 * r ^ 2) * B) * (|C' r| * Real.exp (-(c' r * L))) := by gcongr
    _ = _ := by ring

/-- **Topological order for all local operators, stable in a second field, up to the critical
point.** `l` is the critical value of the `ℤ₂` gauge theory. Let `0 < a < l |β|` and `J > 0`. Then
there is `h₀ > 0` such that for all `|h| ≤ h₀` and all large `L` there are four orthonormal low
states with exponentially close energies and a uniform gap above them, and every operator on a
square of side `r` with the norm at most `B` is, between these states, a multiple of the identity up
to `B C_r e^{-c_r L}`. The states do not depend on `r` and the operator. -/
theorem exists_stableLocalOrder : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
      (a < l * |β| → ∀ J : ℝ, 0 < J → ∃ h₀ > 0, ∃ C c g : ℝ, 0 < c ∧ 0 < g ∧ ∃ L₀ : ℕ,
        ∃ (C' c' : ℕ → ℝ) (L' : ℕ → ℕ), (∀ r, 0 < c' r) ∧
          ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ h : ℝ, |h| ≤ h₀ →
            ∃ ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
              IsLowStates L a (2 * |β|) J h C c g ψ ∧
              ∀ r, L' r ≤ L → ∀ (v : ZMod L × ZMod L), ∀ O ∈ squareAlgebra v r, ∀ B : ℝ, 0 ≤ B →
                HasNormLE O B → IsNearlyScalar ψ O (B * (C' r * Real.exp (-(c' r * L))))) := by
  obtain ⟨l, hl, H⟩ := exists_topologicalOrder_iff
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(H ha hβ).1, fun h1 J hJ ↦ ?_⟩⟩
  have hcrit : HasFiniteCriterion a β :=
    hasFiniteCriterion_of_lt (fun ha hβ h2 ↦ ((H ha hβ).2.1 h2).2) ha hβ h1
  obtain ⟨h₀, hh₀, H₂⟩ := exists_hasUniformLocalOrder ha hβ hJ hcrit
  have h2 := H₂ a ⟨ha.le, le_rfl⟩
  rw [abs_of_neg hβ, mul_neg]
  exact ⟨h₀, hh₀, h2⟩

end LGT.Z2

end
