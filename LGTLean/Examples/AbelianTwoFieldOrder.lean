/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianBoxDecay
import LGTLean.Examples.AbelianClusterTraces
import LGTLean.Examples.AbelianOrderEnds

/-!
# The low levels of a finite abelian gauge theory in a second field

`G` is a finite abelian group with `q > 1` elements, on the links of the `L × L` torus. On **all**
functions of the configurations `g` of the links

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`

(`LGT.AbelianFields.twoFieldOperator`): `P_e` is the mean over the value of the link `e`, `Q_p` the
multiplication with `1` or `0` if the holonomy of the plaquette `p` is trivial or not, `R_v` the
mean over the gauge transformations at `v`, and `P'_e` the multiplication with `1{g_e = 1}`. For
`h > 0` neither the Gauss law nor the 't Hooft loops are conserved. The fourth term is diagonal and
commutes with every `Q_p`: it creates, moves and annihilates pairs of charges, not of fluxes.

* `LGT.AbelianFields.exists_lowLevels`: **if the clusters of the dual quantum Potts model decay
  exponentially at the couplings `(a', b)`, then for every `J > 0` there are `h₀, c, g > 0` and `L₀`
  such that for all `0 < a ≤ a'`, `0 ≤ h ≤ h₀` and `L ≥ L₀` the operator `H` has `q²` linearly
  independent eigenvectors with energies within `e^{-c L}` of a number `E₀`, and every other
  eigenvector is a combination of them or has an energy of at least `E₀ + g`.**
* `LGT.AbelianFields.exists_scaled_decay`: the hypothesis holds, for a multiple of the couplings,
  whenever the dual clusters decay at `a' / b`.

`LGT.AbelianFields.exists_twoFieldOrder` (`LGTLean/Examples/AbelianLocalOrder.lean`) adds the local
operators and states the result up to the critical ratio. Only `h ≥ 0` is covered.

*Proof.* At `h = 0` the traces of `e^{-u H}` at the times `u = L, 2 L, 3 L` are `q² e^{-u E}` up to
an exponentially small relative error (`LGT.AbelianFields.exists_chargedTrace`). The mean of `P'_e`
in the state `e^{-u H}` depends on `u ≥ L` by an exponentially small amount only
(`LGT.AbelianFields.exists_unitStability`), since for all these times it lies between two means in
the same box, with free and with fixed links in the surface (`LGT.AbelianFields.exists_cellDecay`).
So the traces have the same form for `h`, and the levels can be read off from the traces at three
times (`LGT.TraceSpectrum.exists_levels_of_mean`).
-/

open Finset Matrix Filter Topology
open scoped Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality GroupElement Z2

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-! ### The means depend little on the time -/

/-- The mean of `P'_e` is continuous in the second field. -/
theorem continuous_unitMean {L : ℕ} [NeZero L] (a b J u : ℝ) (e : TorusLink L L) :
    Continuous fun s ↦ unitMean G L a b J u s e := by
  have h1 : Continuous fun s : ℝ ↦ NormedSpace.exp (u • fieldMatrix G L a b J s) := by
    refine NormedSpace.exp_continuous.comp ?_
    unfold fieldMatrix
    fun_prop
  refine Continuous.div ?_ ?_ fun s ↦ ?_
  · exact (continuous_const.matrix_mul h1).matrix_trace
  · exact h1.matrix_trace
  · exact ((isHermitian_fieldMatrix (G := G) (L := L) a b J s).smul
      (IsSelfAdjoint.all u)).trace_exp_pos.ne'

/-- **Between two means in a box**: the probability for the torus, for `T ≥ 2 R + 1` units of
time. -/
theorem openProb_mem_Icc {L : ℕ} [NeZero L] {a b J s : ℝ} (ha : 0 < a) (hb : 0 < b) (hJ : 0 < J)
    (hs : 0 ≤ s) {R T : ℕ} (m : ℕ) (hR : 0 < R) (hRL : 2 * R + 1 ≤ L) (hRT : 2 * R + 1 ≤ T)
    (e : TorusLink L L) :
    FactorClusters.openProb (CubicCells.torusFactor (timeSides L (T * (m + 1) - 1)) (Additive G))
        (torusProb (Fintype.card G) a b J s ((m : ℝ) + 1))
          (.inr (timeZeroLink (T * (m + 1) - 1) e)) ∈ Set.Icc
      (FactorClusters.openProb (CubicCells.groupFactor (boxSides R m) (Additive G))
        (cellProb (boxSides R m) (Nat.card (Additive G)) a b J s (m + 1))
          (.inr (centerLink hR m e.2)))
      (FactorClusters.openProb (CubicCells.groupFactor (boxSides R m) (Additive G))
        (fixedProb (boxSides R m) (Nat.card (Additive G)) a b J s (m + 1))
          (.inr (centerLink hR m e.2))) := by
  have hn : ∀ j, boxSides R m j + 1 ≤ timeSides L (T * (m + 1) - 1) j := fun j ↦ by
    fin_cases j
    · exact hRL
    · exact hRL
    · change 2 * R * (m + 1) + 1 ≤ T * (m + 1) - 1 + 1
      have h1 := Nat.mul_le_mul_right (m + 1) hRT
      have h2 : 2 * R * (m + 1) + 1 ≤ (2 * R + 1) * (m + 1) := by
        rw [add_mul, one_mul]
        omega
      omega
  set o : CubicCells.TorusVertex (timeSides L (T * (m + 1) - 1)) :=
    fun j ↦ atTime e.1 0 j - ((boxCenter R m j : ℕ) : ZMod _) with ho
  have hq : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have hr : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcard : Nat.card (Additive G) = Fintype.card G := Nat.card_eq_fintype_card.trans
    (Fintype.card_congr Additive.toMul)
  have h1 := CubicCells.torus_openProb_mem_Icc (B := Additive G) hn o
    (p := torusProb (Fintype.card G) a b J s ((m : ℝ) + 1))
    (p₀ := cellProb (boxSides R m) (Nat.card (Additive G)) a b J s (m + 1))
    (fun c ↦ (torusProb_mem hq ha hb hJ hs hr c).1) (fun c ↦ (torusProb_mem hq ha hb hJ hs hr c).2)
    (fun c ↦ by
      rw [hcard]
      rcases c with p | l
      · simp only [cellProb, Nat.cast_add, Nat.cast_one]
        rfl
      · simp only [cellProb, Nat.cast_add, Nat.cast_one]
        rfl) (.inr (centerLink hR m e.2))
  have h2 : CubicCells.cellPlace hn o (.inr (centerLink hR m e.2)) =
      .inr (timeZeroLink (T * (m + 1) - 1) e) :=
    congrArg Sum.inr (Prod.ext (funext fun j ↦ sub_add_cancel _ _) rfl)
  rw [h2] at h1
  exact h1

/-- **The mean of `P'_e` depends little on the length of the time**, if the influence of the surface
of a box decays, for infinitely many numbers of time steps. `A` is a set of couplings `a`. -/
theorem unitStability_of_box {A : Set ℝ} (hA : ∀ a ∈ A, 0 < a) {b J h₀ C θ : ℝ} (hb : 0 < b)
    (hJ : 0 < J) (hh₀ : 0 < h₀) (hC : 0 ≤ C) (hθ : 0 < θ) {P : ℕ → Prop}
    (hfreq : ∃ᶠ m : ℕ in atTop, P m) (hbox : ∀ m, P m → ∀ a ∈ A, ∀ s ∈ Set.Icc 0 h₀,
      ∀ (n : Fin 3 → ℕ) (i : CubicCells.BoxPlaq n ⊕ CubicCells.BoxLink n),
        FactorClusters.openProb (CubicCells.groupFactor n (Additive G))
            (fixedProb n (Nat.card (Additive G)) a b J s (m + 1)) i -
          FactorClusters.openProb (CubicCells.groupFactor n (Additive G))
            (cellProb n (Nat.card (Additive G)) a b J s (m + 1)) i ≤
        C * weight n (Nat.card (Additive G)) a b J s (m + 1) i *
          Real.exp (-(θ * CubicCells.depth 2 (m + 1) (CubicCells.cellCorner i)))) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ a ∈ A,
      ∀ s ∈ Set.Icc 0 h₀, ∀ k : ℕ, 1 ≤ k → ∀ e : TorusLink L L,
        |unitMean G L a b J (k * L) s e - unitMean G L a b J L s e| ≤ C * Real.exp (-(c * L)) := by
  set q : ℝ := (Nat.card (Additive G) : ℝ) with hq
  have hq1 : 1 ≤ q := Nat.one_le_cast.2 Nat.card_pos
  refine ⟨C * q ^ 2 * Real.exp θ, θ / 2, by positivity, by positivity, 4,
    fun L _ hL a ha s hs k hk e ↦ ?_⟩
  -- the case of a positive second field
  suffices key : ∀ s ∈ Set.Ioc 0 h₀, |unitMean G L a b J (k * L) s e - unitMean G L a b J L s e| ≤
      C * q ^ 2 * Real.exp θ * Real.exp (-(θ / 2 * L)) by
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0]
      have h1 : Continuous fun s ↦ |unitMean G L a b J (k * L) s e - unitMean G L a b J L s e| :=
        ((continuous_unitMean a b J _ e).sub (continuous_unitMean a b J _ e)).abs
      refine le_of_tendsto ((h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_
      filter_upwards [Ioc_mem_nhdsGT hh₀] with s hs
      exact key s hs
    · exact key s ⟨h0, hs.2⟩
  intro s hs
  set R := (L - 1) / 2 with hR
  have hR0 : 0 < R := by omega
  have hRL : 2 * R + 1 ≤ L := by omega
  have hLR : L ≤ 2 * R + 2 := by omega
  have hkL : L ≤ k * L := Nat.le_mul_of_pos_left L hk
  have hlim := ((tendsto_openProb (G := G) (L := L) (hA a ha) hb hJ hs.1 (T := k * L)
    (Nat.mul_pos hk (by omega)) e).sub
      (tendsto_openProb (G := G) (L := L) (hA a ha) hb hJ hs.1 (T := L) (by omega) e)).abs
  push_cast at hlim
  refine le_of_tendsto_of_frequently hlim (hfreq.mono fun m hm ↦ ?_)
  have h1 := openProb_mem_Icc (G := G) (hA a ha) hb hJ hs.1.le m hR0 hRL (hRL.trans hkL) e
  have h2 := openProb_mem_Icc (G := G) (hA a ha) hb hJ hs.1.le m hR0 hRL hRL e
  have h3 := hbox m hm a ha s ⟨hs.1.le, hs.2⟩ (boxSides R m)
    (.inr (centerLink hR0 m e.2))
  -- the weight of the link in the middle
  have hnb : ¬CubicCells.IsBoundaryCell (.inr (centerLink hR0 m e.2) :
      CubicCells.BoxPlaq (boxSides R m) ⊕ CubicCells.BoxLink (boxSides R m)) := by
    rintro ⟨j, -, h⟩
    have hR' : 0 < R * (m + 1) := by positivity
    fin_cases j
    · change R = 0 ∨ R = 2 * R at h; omega
    · change R = 0 ∨ R = 2 * R at h; omega
    · change R * (m + 1) = 0 ∨ R * (m + 1) = 2 * R * (m + 1) at h
      rw [mul_assoc] at h
      omega
  set p : ℝ := s / (s + ((m : ℝ) + 1)) with hp
  have hp0 : 0 < p := by have := hs.1; positivity
  have hpc : cellProb (boxSides R m) q a b J s (m + 1) (.inr (centerLink hR0 m e.2)) = p := by
    have h4 : (centerLink hR0 m e.2).val.2 ≠ 2 := by
      change linkDirection e.2 ≠ 2
      unfold linkDirection
      split_ifs <;> decide
    simp only [cellProb, h4, ite_false, Nat.cast_add, Nat.cast_one]
    rfl
  rw [weight, ite_eq_right hnb, hpc] at h3
  have h5 : Real.exp (-(θ * CubicCells.depth 2 (m + 1)
      (CubicCells.cellCorner (.inr (centerLink hR0 m e.2))))) ≤ Real.exp (-(θ * R)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (le_depth_boxCenter R m) hθ.le))
  have h6 : C * (q ^ 2 * (p * (1 - p))) * Real.exp (-(θ * CubicCells.depth 2 (m + 1)
      (CubicCells.cellCorner (.inr (centerLink hR0 m e.2))))) ≤
        C * q ^ 2 * Real.exp (-(θ * R)) * p := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hp0.le (by linarith : 1 - p ≤ 1)) (by positivity)) hC) h5
        (Real.exp_pos _).le (by positivity)).trans (le_of_eq (by ring))
  have h7 : C * q ^ 2 * Real.exp (-(θ * R)) ≤
      C * q ^ 2 * Real.exp θ * Real.exp (-(θ / 2 * L)) := by
    rw [mul_assoc (C * q ^ 2), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h8 : (L : ℝ) ≤ 2 * R + 2 := by exact_mod_cast hLR
    nlinarith
  refine le_trans ?_ h7
  rw [← sub_div, abs_div, abs_of_pos hp0, div_le_iff₀ hp0]
  refine le_trans ?_ (h3.trans h6)
  rw [abs_le]
  obtain ⟨h8, h9⟩ := h1
  obtain ⟨h10, h11⟩ := h2
  constructor <;> linarith

/-- **The mean of `P'_e` depends little on the length of the time**, uniformly in `0 < a ≤ a'` and
`0 ≤ s ≤ h₀`. -/
theorem exists_unitStability {a' b J κ : ℝ}
    (H : SpaceTime.HasDecay (AbelianPotts.Dual G) 2 a' b κ) (ha' : 0 < a') (hb : 0 < b)
    (hJ : 0 < J) (hκ : 0 < κ) : ∃ h₀ C c : ℝ, 0 < h₀ ∧ 0 ≤ C ∧ 0 < c ∧ ∃ L₀ : ℕ,
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ a ∈ Set.Ioc 0 a', ∀ s ∈ Set.Icc 0 h₀, ∀ k : ℕ, 1 ≤ k →
        ∀ e : TorusLink L L, |unitMean G L a b J (k * L) s e - unitMean G L a b J L s e| ≤
          C * Real.exp (-(c * L)) := by
  obtain ⟨h₀, C, θ, hh₀, hC, hθ, hbox⟩ := exists_cellDecay (B := Additive G) ha'.le hb hJ hκ
  obtain ⟨C', c, hC', hc, L₀, h⟩ := unitStability_of_box (G := G) (A := Set.Ioc 0 a')
    (fun a ha ↦ ha.1) hb hJ hh₀ hC hθ (CubicCells.frequently_torusDecay (B := Additive G) H)
      fun m hm a ha ↦ hbox (m + 1) m.succ_pos hm a ha.1 ha.2
  exact ⟨h₀, C', c, hh₀, hC', hc, L₀, h⟩

/-! ### The levels of the matrix -/

theorem perturbedMean_eq {L : ℕ} [NeZero L] (a b J u s : ℝ) :
    TraceSpectrum.perturbedMean (chargedMatrix G L a b J) (∑ e, linkUnit G e) u s =
      ∑ e : TorusLink L L, unitMean G L a b J u s e := by
  simp only [TraceSpectrum.perturbedMean, unitMean, fieldMatrix]
  rw [← sum_div, Matrix.sum_mul, trace_sum]

/-- **The levels of the matrix from the traces without the second field.** `A` is a set of couplings
`a`, and for `h = 0` the traces at three times are those of `N` levels. -/
theorem matrixLevels_of_traces {A : Set ℝ} {N₀ : ℕ} (hN₀ : 1 ≤ N₀) {b J h₀ A₁ C₂ c₁ c₂ : ℝ}
    (hh₀ : 0 < h₀) (hA₁ : 0 ≤ A₁) (hC₂ : 0 ≤ C₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {L₁ L₂ : ℕ}
    (hest : ∀ (L : ℕ) [NeZero L], L₁ ≤ L → ∀ a ∈ A, ∃ Λ : ℝ, ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      |∑ i, Real.exp (k * L * ((isHermitian_chargedMatrix (G := G) (L := L) a b J).eigenvalues i -
        Λ)) - (N₀ : ℝ)| ≤ (N₀ : ℝ) * (Real.exp (A₁ * L ^ 3 * Real.exp (-(c₁ * L))) - 1))
    (hst : ∀ (L : ℕ) [NeZero L], L₂ ≤ L → ∀ a ∈ A, ∀ s ∈ Set.Icc 0 h₀, ∀ k : ℕ, 1 ≤ k →
      ∀ e : TorusLink L L, |unitMean G L a b J (k * L) s e - unitMean G L a b J L s e| ≤
        C₂ * Real.exp (-(c₂ * L))) : ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L],
      L₀ ≤ L → ∀ a ∈ A, ∀ h ∈ Set.Icc 0 h₀,
        ∃ (x₀ : ℝ) (S : Finset (TorusLink L L → G)), S.card = N₀ ∧
          (∀ i ∈ S, |(isHermitian_fieldMatrix (G := G) (L := L) a b J h).eigenvalues i - x₀| ≤
            Real.exp (-(c * L)) ∧ 1 / 2 ≤ Real.exp (L *
              ((isHermitian_fieldMatrix (G := G) (L := L) a b J h).eigenvalues i - x₀))) ∧
          (∀ i ∉ S,
            (isHermitian_fieldMatrix (G := G) (L := L) a b J h).eigenvalues i ≤ x₀ - c) ∧
          ∑ i, Real.exp (L * ((isHermitian_fieldMatrix (G := G) (L := L) a b J h).eigenvalues i -
            x₀)) ^ 2 ≤ 2 * (N₀ : ℝ) := by
  set c := min c₁ c₂ with hc
  have hc0 : 0 < c := lt_min hc₁ hc₂
  set A' := A₁ + 6 * h₀ * C₂ with hA
  have hA0 : 0 ≤ A' := by positivity
  set N : ℝ := ((N₀ : ℕ) : ℝ) with hN
  have hN1 : 1 ≤ N := Nat.one_le_cast.2 hN₀
  obtain ⟨L₃, hsmall⟩ := exists_pow_mul_exp_le A' hc0 (ν := 1 / (2400 * N)) (by positivity)
  refine ⟨c / 4, by linarith, max L₁ (max L₂ L₃),
    fun L _ hL a ha h ⟨hh, hhh₀⟩ ↦ ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨hL1, hL2, hL3⟩ := hL
  obtain ⟨Λ, hΛ⟩ := hest L hL1 a ha
  have hLone : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le (n := L)
  have hL0 : (0 : ℝ) ≤ L := zero_le_one.trans hLone
  have hLpos : (0 : ℝ) < L := by linarith
  set η := A' * L ^ 3 * Real.exp (-(c * L)) with hη
  have hη0 : 0 ≤ η := by positivity
  set q := Real.exp (-(c / 4 * L)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ c / 4 * L := by positivity
    linarith)
  have hqq : Real.exp (-(c / 2 * L)) = q ^ 2 := by
    rw [hq, sq, ← Real.exp_add]
    congr 1
    ring
  have hq2 : q ^ 2 ≤ 1 := pow_le_one₀ hq0.le hq1
  have hNη : N * η ≤ 1 / 2400 * q ^ 2 := by
    have h1 : η ≤ 1 / (2400 * N) * q ^ 2 := hqq ▸ hsmall L hL3
    refine (mul_le_mul_of_nonneg_left h1 (by linarith)).trans (le_of_eq ?_)
    field_simp
  have hη1 : η ≤ N * η := le_mul_of_one_le_left hη0 hN1
  -- the two errors
  set δ := N * (Real.exp η - 1) with hδ
  set ε := 2 * L ^ 2 * (C₂ * Real.exp (-(c₂ * L))) with hε
  have hε0 : 0 ≤ ε := by positivity
  have h0 : ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      |∑ i, Real.exp (k * L * ((isHermitian_chargedMatrix (G := G) (L := L) a b J).eigenvalues i -
        Λ)) - ((N₀ : ℕ) : ℝ)| ≤ δ := fun k hk1 hk3 ↦ by
    refine (hΛ k hk1 hk3).trans ?_
    have h1 : A₁ * L ^ 3 * Real.exp (-(c₁ * L)) ≤ η := by
      have h2 : A₁ ≤ A' := by
        have : 0 ≤ 6 * h₀ * C₂ := by positivity
        linarith
      have h3 : c ≤ c₁ := min_le_left _ _
      rw [hη]
      gcongr
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.2 h1) _) (by linarith)
  have h1 : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ s ∈ Set.Icc 0 h,
      |TraceSpectrum.perturbedMean (chargedMatrix G L a b J) (∑ e, linkUnit G e) (k * L) s -
        TraceSpectrum.perturbedMean (chargedMatrix G L a b J) (∑ e, linkUnit G e) L s| ≤ ε :=
    fun k hk1 _ s hs ↦ by
      rw [perturbedMean_eq, perturbedMean_eq, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      refine (sum_le_sum (g := fun _ ↦ C₂ * Real.exp (-(c₂ * L))) fun e _ ↦
        hst L hL2 a ha s ⟨hs.1, hs.2.trans hhh₀⟩ k hk1 e).trans_eq ?_
      rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool,
        nsmul_eq_mul, hε]
      push_cast
      ring
  have hεη : 3 * L * h * ε ≤ η := by
    have h2 : 6 * h * C₂ ≤ A' := by
      have : h * C₂ ≤ h₀ * C₂ := mul_le_mul_of_nonneg_right hhh₀ hC₂
      linarith
    have h3 : c ≤ c₂ := min_le_right _ _
    calc 3 * L * h * ε = 6 * h * C₂ * L ^ 3 * Real.exp (-(c₂ * L)) := by rw [hε]; ring
      _ ≤ η := by rw [hη]; gcongr
  have hδ' : δ + (((N₀ : ℕ) : ℝ) + δ) * (Real.exp (3 * L * h * ε) - 1) ≤
      1 / 400 * q ^ 2 := by
    rw [← hN]
    have h2 : Real.exp (3 * L * h * ε) ≤ Real.exp η := Real.exp_le_exp.2 hεη
    have h3 : 1 ≤ Real.exp η := Real.one_le_exp hη0
    have h4 : Real.exp η ≤ 1 + 2 * η := by
      have h5 : η ≤ 1 := by linarith
      have h6 := Real.abs_exp_sub_one_le (x := η) (by rwa [abs_of_nonneg hη0])
      rw [abs_of_nonneg hη0] at h6
      linarith [(abs_le.1 h6).2]
    have h6 : δ ≤ 2 * (N * η) := by
      have := mul_le_mul_of_nonneg_left (by linarith : Real.exp η - 1 ≤ 2 * η)
        (by linarith : 0 ≤ N)
      linarith
    have hδ0 : 0 ≤ δ := mul_nonneg (by linarith) (by linarith)
    have h5 : (N + δ) * (Real.exp (3 * L * h * ε) - 1) ≤ (2 * N) * (2 * η) :=
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    linarith
  obtain ⟨Λ', S, hcard, hnear, hfar, hpow⟩ := TraceSpectrum.exists_levels_of_mean
    (isHermitian_chargedMatrix (G := G) (L := L) a b J) isHermitian_sum_linkUnit hL0 hh hε0 h0 h1
      hδ' (by linarith)
  set x := (isHermitian_fieldMatrix (G := G) (L := L) a b J h).eigenvalues with hx
  replace hnear : ∀ i ∈ S, (1 - Real.exp (L * x i - Λ')) ^ 2 ≤ 8 * (1 / 400 * q ^ 2) := hnear
  replace hfar : ∀ i ∉ S, Real.exp (L * x i - Λ') ≤ 16 * (1 / 400 * q ^ 2) := hfar
  have hxΛ : ∀ i, L * (x i - Λ' / L) = L * x i - Λ' := fun i ↦ by field_simp
  refine ⟨Λ' / L, S, hcard, fun i hi ↦ ⟨?_, ?_⟩, fun i hi ↦ ?_, ?_⟩
  · have h2 : |1 - Real.exp (L * x i - Λ')| ≤ q / 2 := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have h3 := hnear i hi
      nlinarith [sq_nonneg q]
    have h3 := SpaceTime.abs_le_of_abs_one_sub_exp (by linarith) h2
    have h4 : x i - Λ' / L = (L * x i - Λ') / L := by field_simp
    rw [h4, abs_div, abs_of_pos hLpos, div_le_iff₀ hLpos]
    nlinarith
  · rw [hxΛ]
    have h2 : |1 - Real.exp (L * x i - Λ')| ≤ q / 2 := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have h3 := hnear i hi
      nlinarith [sq_nonneg q]
    linarith [(abs_le.1 h2).2]
  · have h2 : Real.exp (L * x i - Λ') ≤ Real.exp (-(c / 4 * L)) := by
      refine (hfar i hi).trans ?_
      rw [← hq]
      nlinarith
    have h3 := Real.exp_le_exp.1 h2
    have h4 : Λ' / L - c / 4 = (Λ' - c / 4 * L) / L := by field_simp
    rw [h4, le_div_iff₀ hLpos]
    linarith
  · have h2 := (abs_le.1 (hpow 2 one_le_two (by norm_num))).2
    replace h2 : ∑ i, Real.exp (L * x i - Λ') ^ 2 - N ≤ 1 / 400 * q ^ 2 := h2
    simp only [hxΛ]
    linarith

/-- **The `q²` levels of the matrix**, with the same constants for `0 < a ≤ a'` and
`0 ≤ h ≤ h₀`. -/
theorem exists_matrixLevels {a' b J κ : ℝ}
    (H : SpaceTime.HasDecay (AbelianPotts.Dual G) 2 a' b κ) (ha' : 0 < a') (hb : 0 < b)
    (hJ : 0 < J) (hκ : 0 < κ) : ∃ h₀ c : ℝ, 0 < h₀ ∧ 0 < c ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L],
      L₀ ≤ L → ∀ a ∈ Set.Ioc 0 a', ∀ h ∈ Set.Icc 0 h₀,
        ∃ (x₀ : ℝ) (S : Finset (TorusLink L L → G)), S.card = Fintype.card G ^ 2 ∧
          (∀ i ∈ S, |(isHermitian_fieldMatrix (G := G) (L := L) a b J h).eigenvalues i - x₀| ≤
            Real.exp (-(c * L)) ∧ 1 / 2 ≤ Real.exp (L *
              ((isHermitian_fieldMatrix (G := G) (L := L) a b J h).eigenvalues i - x₀))) ∧
          (∀ i ∉ S,
            (isHermitian_fieldMatrix (G := G) (L := L) a b J h).eigenvalues i ≤ x₀ - c) ∧
          ∑ i, Real.exp (L * ((isHermitian_fieldMatrix (G := G) (L := L) a b J h).eigenvalues i -
            x₀)) ^ 2 ≤ 2 * (Fintype.card G : ℝ) ^ 2 := by
  obtain ⟨A₁, c₁, hA₁, hc₁, L₁, hest⟩ := exists_chargedTrace H hκ hb hJ
  obtain ⟨h₀, C₂, c₂, hh₀, hC₂, hc₂, L₂, hst⟩ := exists_unitStability H ha' hb hJ hκ
  obtain ⟨c, hc, L₀, h⟩ := matrixLevels_of_traces (Nat.pow_pos Fintype.card_pos) hh₀ hA₁ hC₂ hc₁ hc₂
    hest hst
  refine ⟨h₀, c, hh₀, hc, L₀, fun L _ hL a ha s hs ↦ ?_⟩
  have h1 := h L hL a ha s hs
  push_cast at h1
  exact h1

/-! ### The operator -/

variable (G) in
/-- **The Hamiltonian** `a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` on
all functions of the configurations of the links of the `L × L` torus. -/
def twoFieldOperator (L : ℕ) [NeZero L] (a b J h : ℝ) (f : (TorusLink L L → G) → ℂ)
    (g : TorusLink L L → G) : ℂ :=
  a * ∑ e, (f g - (Fintype.card G : ℂ)⁻¹ * ∑ x, f (Function.update g e x)) +
    b * ∑ p, (f g - if flux (torusPlaquettes L L) g p = 1 then f g else 0) +
      J * ∑ v, (f g - (Fintype.card G : ℂ)⁻¹ *
        ∑ x, f (gaugeAct (Λ := rectangularTorus L L) (Pi.mulSingle v x) g)) +
        h * ∑ e, (f g - if g e = 1 then f g else 0)

/-- The operator and the matrix. -/
theorem twoFieldOperator_eq {L : ℕ} [NeZero L] (a b J h : ℝ) (f : (TorusLink L L → G) → ℂ) :
    twoFieldOperator G L a b J h f = (((2 * a + b + J + 2 * h) * L ^ 2 : ℝ) : ℂ) • f -
      (fieldMatrix G L a b J h).map ((↑) : ℝ → ℂ) *ᵥ f := by
  have h1 : (fieldMatrix G L a b J h).map ((↑) : ℝ → ℂ) =
      (groupMatrix G L a b).map ((↑) : ℝ → ℂ) + (J : ℂ) • ((∑ v, (Fintype.card G : ℂ)⁻¹ •
        ∑ x, (gaugeMatrix (L := L) (Pi.mulSingle v x)).map ((↑) : ℝ → ℂ))) +
          (h : ℂ) • ∑ e, (linkUnit G e).map ((↑) : ℝ → ℂ) := by
    ext g g'
    simp only [fieldMatrix, chargedMatrix, chargeSum_eq, Matrix.map_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    push_cast
    rfl
  have h2 : ∀ (k : ZMod L × ZMod L → G) (g : TorusLink L L → G),
      ((gaugeMatrix (L := L) k).map ((↑) : ℝ → ℂ) *ᵥ f) g =
        f (gaugeAct (Λ := rectangularTorus L L) k g) := fun k g ↦ by
    simp only [mulVec, dotProduct, Matrix.map_apply, gaugeMatrix_apply]
    rw [sum_eq_single (gaugeAct (Λ := rectangularTorus L L) k g)]
    · simp
    · intro g' _ hg'
      simp [hg']
    · exact fun h ↦ (h (mem_univ _)).elim
  have h3 : ∀ (e : TorusLink L L) (g : TorusLink L L → G),
      ((linkUnit G e).map ((↑) : ℝ → ℂ) *ᵥ f) g = if g e = 1 then f g else 0 := fun e g ↦ by
    simp only [mulVec, dotProduct, Matrix.map_apply, linkUnit, diagonal_apply]
    rw [sum_eq_single g]
    · by_cases hg : g e = 1 <;> simp [hg]
    · intro g' _ hg'
      simp [hg'.symm]
    · exact fun h ↦ (h (mem_univ _)).elim
  have h4 : (Fintype.card (TorusLink L L) : ℂ) = 2 * L ^ 2 := by
    simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool]
    push_cast
    ring
  have h5 : (Fintype.card (ZMod L × ZMod L) : ℂ) = L ^ 2 := by
    simp only [Fintype.card_prod, ZMod.card]
    push_cast
    ring
  funext g
  rw [Pi.sub_apply, h1, add_mulVec, add_mulVec, Pi.add_apply, Pi.add_apply, groupMatrix_mulVec,
    smul_mulVec, smul_mulVec, sum_mulVec, sum_mulVec, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    Finset.sum_apply, Finset.sum_apply]
  simp only [smul_mulVec, sum_mulVec, Pi.smul_apply, Finset.sum_apply, h2, h3, smul_eq_mul]
  rw [twoFieldOperator, AbelianPotts.gaugeHamiltonian]
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, h4, h5]
  push_cast
  ring

variable (G) in
/-- The functions `ψ_i` are `q²` independent eigenvectors with the energies `E_i`, within
`C e^{-c L}` of `E₀`, and all eigenvectors outside of their span have an energy of at least
`E₀ + g`. -/
def AreLowLevels (L : ℕ) [NeZero L] (a b J h C c g E₀ : ℝ) (E : Fin (Fintype.card G ^ 2) → ℝ)
    (ψ : Fin (Fintype.card G ^ 2) → (TorusLink L L → G) → ℂ) : Prop :=
  LinearIndependent ℂ ψ ∧
    (∀ i, twoFieldOperator G L a b J h (ψ i) = (E i : ℂ) • ψ i ∧
      |E i - E₀| ≤ C * Real.exp (-(c * L))) ∧
    ∀ φ, φ ≠ 0 → ∀ μ : ℂ, twoFieldOperator G L a b J h φ = μ • φ →
      ∃ x : ℝ, μ = x ∧ (φ ∈ Submodule.span ℂ (Set.range ψ) ∨ E₀ + g ≤ x)

variable (G) in
/-- **`q²` low levels on the `L × L` torus**: `q²` independent eigenvectors with energies within
`C e^{-c L}` of `E₀`, and all eigenvectors outside of their span have an energy of at least
`E₀ + g`. -/
def HasLowLevels (L : ℕ) [NeZero L] (a b J h C c g : ℝ) : Prop :=
  ∃ (E₀ : ℝ) (E : Fin (Fintype.card G ^ 2) → ℝ)
    (ψ : Fin (Fintype.card G ^ 2) → (TorusLink L L → G) → ℂ), AreLowLevels G L a b J h C c g E₀ E ψ

/-- The low levels from the eigenvalues of the matrix. -/
theorem areLowLevels_of_matrix {L : ℕ} [NeZero L] {a b J h c x₀ : ℝ}
    {S : Finset (TorusLink L L → G)}
    (hnear : ∀ i ∈ S, |(isHermitian_fieldMatrix (G := G) (L := L) a b J h).eigenvalues i - x₀| ≤
      Real.exp (-(c * L)))
    (hfar : ∀ i ∉ S,
      (isHermitian_fieldMatrix (G := G) (L := L) a b J h).eigenvalues i ≤ x₀ - c)
    (σ : Fin (Fintype.card G ^ 2) ≃ S) :
    AreLowLevels G L a b J h 1 c c ((2 * a + b + J + 2 * h) * L ^ 2 - x₀)
      (fun j ↦ (2 * a + b + J + 2 * h) * L ^ 2 -
        (isHermitian_fieldMatrix (G := G) (L := L) a b J h).eigenvalues (σ j))
      fun j ↦ (isHermitian_fieldMatrix (G := G) (L := L) a b J h).complexEigenfunction (σ j) := by
  set hM := isHermitian_fieldMatrix (G := G) (L := L) a b J h with hMdef
  set K : ℝ := (2 * a + b + J + 2 * h) * L ^ 2 with hK
  refine ⟨hM.linearIndependent_complexEigenfunction.comp _ (Subtype.val_injective.comp σ.injective),
    fun j ↦ ⟨?_, ?_⟩, fun φ hφ μ hμ ↦ ?_⟩
  · rw [twoFieldOperator_eq, hM.mulVec_complexEigenfunction, ← sub_smul, ← Complex.ofReal_sub]
  · rw [one_mul, sub_sub_sub_cancel_left, abs_sub_comm]
    exact hnear _ (σ j).property
  · have h1 : (fieldMatrix G L a b J h).map ((↑) : ℝ → ℂ) *ᵥ φ = ((K : ℂ) - μ) • φ := by
      rw [twoFieldOperator_eq] at hμ
      rw [sub_smul, ← hμ, sub_sub_cancel]
    obtain ⟨i, hi⟩ : ∃ i, hM.coefficient φ i ≠ 0 := by
      by_contra! h2
      exact hφ (funext fun U ↦ by rw [hM.eq_sum_coefficient φ U]; simp [h2])
    have h2 := hM.eigenvalue_eq_of_coefficient_ne_zero h1 hi
    have h3 : μ = ((K - hM.eigenvalues i : ℝ) : ℂ) := by
      push_cast
      rw [← h2]
      ring
    refine ⟨K - hM.eigenvalues i, h3, ?_⟩
    by_cases hall : ∀ j ∉ S, hM.coefficient φ j = 0
    · left
      have h4 := hM.mem_span_of_coefficient hall
      have h5 : (Set.range fun i : S ↦ hM.complexEigenfunction i) =
          Set.range fun j ↦ hM.complexEigenfunction (σ j) :=
        (σ.surjective.range_comp fun i : S ↦ hM.complexEigenfunction i).symm
      rwa [h5] at h4
    · right
      push Not at hall
      obtain ⟨j, hj, h4⟩ := hall
      have h5 := hM.eigenvalue_eq_of_coefficient_ne_zero h1 h4
      have h6 : hM.eigenvalues i = hM.eigenvalues j := by exact_mod_cast h2.symm.trans h5
      have h7 := hfar j hj
      rw [h6]
      linarith

/-- **The `q²` levels and the gap survive a second field**, for decaying clusters of the dual Potts model. See the
module docstring. -/
theorem exists_lowLevels {a' b J κ : ℝ}
    (H : SpaceTime.HasDecay (AbelianPotts.Dual G) 2 a' b κ) (ha' : 0 < a') (hb : 0 < b)
    (hJ : 0 < J) (hκ : 0 < κ) : ∃ h₀ c : ℝ, 0 < h₀ ∧ 0 < c ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L],
      L₀ ≤ L → ∀ a ∈ Set.Ioc 0 a', ∀ h ∈ Set.Icc 0 h₀, HasLowLevels G L a b J h 1 c c := by
  obtain ⟨h₀, c, hh₀, hc, L₀, hlev⟩ := exists_matrixLevels H ha' hb hJ hκ
  refine ⟨h₀, c, hh₀, hc, L₀, fun L _ hL a ha h hh ↦ ?_⟩
  obtain ⟨x₀, S, hcard, hnear, hfar, -⟩ := hlev L hL a ha h hh
  exact ⟨_, _, _, areLowLevels_of_matrix (fun i hi ↦ (hnear i hi).1) hfar
    (S.equivFinOfCardEq hcard).symm⟩

/-! ### Up to the critical point -/

/-- The levels of a multiple of the Hamiltonian. -/
theorem AreLowLevels.of_mul {L : ℕ} [NeZero L] {a b J h C c g r E₀ : ℝ}
    {E : Fin (Fintype.card G ^ 2) → ℝ} {ψ : Fin (Fintype.card G ^ 2) → (TorusLink L L → G) → ℂ}
    (hr : 0 < r) (H : AreLowLevels G L (r * a) (r * b) (r * J) (r * h) C c g E₀ E ψ) :
    AreLowLevels G L a b J h (C / r) c (g / r) (E₀ / r) (fun i ↦ E i / r) ψ := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hop : ∀ f, twoFieldOperator G L (r * a) (r * b) (r * J) (r * h) f =
      (r : ℂ) • twoFieldOperator G L a b J h f := fun f ↦ by
    funext g
    simp only [twoFieldOperator, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hop' : ∀ f (z : ℂ), twoFieldOperator G L (r * a) (r * b) (r * J) (r * h) f = z • f ↔
      twoFieldOperator G L a b J h f = (z / r) • f := fun f z ↦ by
    rw [hop, div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ hr']
  obtain ⟨h1, h2, h3⟩ := H
  refine ⟨h1, fun i ↦ ⟨?_, ?_⟩, fun φ hφ μ hμ ↦ ?_⟩
  · rw [(hop' _ _).1 (h2 i).1]
    push_cast
    rfl
  · rw [← sub_div, abs_div, abs_of_pos hr, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (h2 i).2 hr.le
  · obtain ⟨x, h4, h5⟩ := h3 φ hφ (r * μ) ((hop' _ _).2 (by rw [mul_div_cancel_left₀ _ hr', hμ]))
    refine ⟨x / r, ?_, h5.imp_right fun h6 ↦ ?_⟩
    · push_cast
      rw [← h4, mul_div_cancel_left₀ _ hr']
    · rw [← add_div]
      exact div_le_div_of_nonneg_right h6 hr.le

theorem HasLowLevels.of_mul {L : ℕ} [NeZero L] {a b J h C c g r : ℝ} (hr : 0 < r)
    (H : HasLowLevels G L (r * a) (r * b) (r * J) (r * h) C c g) :
    HasLowLevels G L a b J h (C / r) c (g / r) := by
  obtain ⟨E₀, E, ψ, h1⟩ := H
  exact ⟨_, _, _, h1.of_mul hr⟩

/-- **The decay below the critical point**, for a multiple of the couplings. -/
theorem exists_scaled_decay {a' b : ℝ} (ha' : 0 < a') (hb : 0 < b)
    (H : SpaceTime.Decays (AbelianPotts.Dual G) 2 (Fintype.card (AbelianPotts.Dual G)) 1 1
      (Real.log (b⁻¹ * a' / 1) / 2)) : ∃ r κ : ℝ, 0 < r ∧ 0 < κ ∧
      SpaceTime.HasDecay (AbelianPotts.Dual G) 2 (r * a') (r * b) κ := by
  set t := Real.log (b⁻¹ * a' / 1) / 2 with ht
  obtain ⟨κ, hκ, h5⟩ := SpaceTime.Decays.exists_hasDecay one_pos one_pos H
  rw [one_mul, one_mul] at h5
  set r := Real.exp (-t) * b⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have h6 : r * b = Real.exp (-t) := by rw [hr, inv_mul_cancel_right₀ hb.ne']
  have h7 : r * a' = Real.exp t := by
    have h8 : Real.exp t * Real.exp t = b⁻¹ * a' := by
      rw [← Real.exp_add, ht, add_halves, div_one, Real.exp_log (by positivity)]
    rw [hr, mul_assoc, ← h8, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  exact ⟨r, κ, hr0, hκ, by rwa [h6, h7]⟩
end LGT.AbelianFields

end
