/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NoncommRing

/-!
# The equation for the graph of an isolated band

Let `H = H₀ + W`, let `H₀` be the number `ε₀` on the range of a projection `Q`, and let the rest of
the spectrum of `H₀` have a positive distance from `ε₀`. The range of `Q + X`, `X = (1 - Q) X Q`, is
invariant under `H` if

`(H₀ - ε₀) X = X Q W (Q + X) - (1 - Q) W (Q + X)`.

With `S = (H₀ - ε₀)⁻¹ (1 - Q)` this is a fixed point equation, `X = S X Q W (Q + X) - S W (Q + X)`.
If `W` is only small relative to `H₀`, one multiplies with powers of the energy, and gets
`y = T y Q w (Q + y) - S w (Q + y)` with bounded `S`, `T` and a small bounded `w`.

This file solves the last equation in a complete normed ring (`LGT.exists_bandGraph`). The solution
lies in every closed set that contains zero and is preserved by the right side. So it inherits
symmetries, invariant subspaces, and the decay that is expressed by the norms of conjugates
`e^F y e^{-F}` (`LGT.exists_bandGraph_conj`). The operator `(1 + X* X)^{-1/2}`,
which makes a basis of the band orthonormal, is found in the same way (`LGT.exists_inverse_root`).

The file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology

noncomputable section

namespace LGT

/-- **A fixed point in closed sets.** A continuous map that preserves the ball of the radius `r`
and contracts on it by the factor `1/2` has a fixed point in the ball, which lies in every closed
set that contains zero and that the map preserves. -/
theorem exists_fixedPoint_of_half {𝓐 : Type*} [NormedAddCommGroup 𝓐] [CompleteSpace 𝓐] {Φ : 𝓐 → 𝓐}
    {r : ℝ} (hr0 : 0 ≤ r) (hcont : Continuous Φ) (hΦ : ∀ y, ‖y‖ ≤ r → ‖Φ y‖ ≤ r)
    (hΦ' : ∀ y y', ‖y‖ ≤ r → ‖y'‖ ≤ r → ‖Φ y - Φ y'‖ ≤ 1 / 2 * ‖y - y'‖) :
    ∃ y : 𝓐, Φ y = y ∧ ‖y‖ ≤ r ∧ ∀ M : Set 𝓐, IsClosed M → 0 ∈ M →
      (∀ y ∈ M, ‖y‖ ≤ r → Φ y ∈ M) → y ∈ M := by
  have hball : ∀ n, ‖Φ^[n] 0‖ ≤ r := fun n ↦ by
    induction n with
    | zero => simpa using hr0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hΦ _ ih
  have hstep : ∀ n, dist (Φ^[n] 0) (Φ^[n + 1] 0) ≤ ‖Φ 0‖ * (1 / 2) ^ n := fun n ↦ by
    induction n with
    | zero => simp [dist_eq_norm]
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' Φ (n + 1), dist_eq_norm]
      refine (hΦ' _ _ (hball n) (hball (n + 1))).trans ?_
      rw [dist_eq_norm] at ih
      rw [pow_succ]
      linarith
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2) ‖Φ 0‖ (by norm_num) hstep)
  refine ⟨y, ?_, ?_, fun M hM h0 hΦM ↦ ?_⟩
  · have h1 := (hcont.tendsto y).comp hy
    have h2 : Tendsto (fun n ↦ Φ^[n + 1] 0) atTop (𝓝 y) := hy.comp (tendsto_add_atTop_nat 1)
    refine tendsto_nhds_unique (h1.congr fun n ↦ ?_) h2
    exact (Function.iterate_succ_apply' Φ n 0).symm
  · exact le_of_tendsto hy.norm (.of_forall hball)
  · refine hM.mem_of_tendsto hy (.of_forall fun n ↦ ?_)
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hΦM _ ih (hball n)

variable {𝓐 : Type*} [NormedRing 𝓐]

/-- The right side of the equation for the graph of a band. -/
def bandMap (Q w S T : 𝓐) (y : 𝓐) : 𝓐 := T * y * Q * w * (Q + y) - S * w * (Q + y)

section Bounds

variable {Q w S T : 𝓐} {q s : ℝ} (hQ : ‖Q‖ ≤ 1) (hw : ‖w‖ ≤ s) (hS : ‖S‖ ≤ q) (hT : ‖T‖ ≤ q)
  (hqs : 8 * (q * s) ≤ 1)

include hQ hw hS hT hqs

/-- The ball of the radius `4 q s` is preserved. -/
theorem norm_bandMap_le {y : 𝓐} (hy : ‖y‖ ≤ 4 * (q * s)) :
    ‖bandMap Q w S T y‖ ≤ 4 * (q * s) := by
  have hq : 0 ≤ q := (norm_nonneg _).trans hS
  have hs : 0 ≤ s := (norm_nonneg _).trans hw
  have hp : 0 ≤ q * s := mul_nonneg hq hs
  set r := 4 * (q * s) with hr
  have hr0 : 0 ≤ r := by positivity
  have h1 : ‖Q + y‖ ≤ 1 + r := (norm_add_le _ _).trans (add_le_add hQ hy)
  have h2 : ‖S * w * (Q + y)‖ ≤ q * s * (1 + r) :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hS hw (norm_nonneg _) hq)) h1 (norm_nonneg _) hp)
  have h3 : ‖T * y * Q * w * (Q + y)‖ ≤ q * r * 1 * s * (1 + r) := by
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ h1 (norm_nonneg _) (by positivity))
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ hw (norm_nonneg _) (by positivity))
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ hQ (norm_nonneg _) (by positivity))
    exact (norm_mul_le _ _).trans (mul_le_mul hT hy (norm_nonneg _) hq)
  refine (norm_sub_le _ _).trans ((add_le_add h3 h2).trans ?_)
  have h4 : r ≤ 1 / 2 := by rw [hr]; linarith
  have h5 : q * r * 1 * s * (1 + r) + q * s * (1 + r) = q * s * (1 + r) ^ 2 := by ring
  rw [h5]
  nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (1 + r) ^ 2 ≤ 4) hp]

/-- The right side is a contraction on the ball. -/
theorem norm_bandMap_sub_le {y y' : 𝓐} (hy : ‖y‖ ≤ 4 * (q * s)) (hy' : ‖y'‖ ≤ 4 * (q * s)) :
    ‖bandMap Q w S T y - bandMap Q w S T y'‖ ≤ 1 / 2 * ‖y - y'‖ := by
  have hq : 0 ≤ q := (norm_nonneg _).trans hS
  have hs : 0 ≤ s := (norm_nonneg _).trans hw
  have hp : 0 ≤ q * s := mul_nonneg hq hs
  set r := 4 * (q * s) with hr
  have hr0 : 0 ≤ r := by positivity
  have h4 : r ≤ 1 / 2 := by rw [hr]; linarith
  have h1 : ‖Q + y‖ ≤ 1 + r := (norm_add_le _ _).trans (add_le_add hQ hy)
  set D := ‖y - y'‖ with hD
  have hD0 : 0 ≤ D := norm_nonneg _
  have h0 : bandMap Q w S T y - bandMap Q w S T y' = T * (y - y') * Q * w * (Q + y) +
      T * y' * Q * w * (y - y') - S * w * (y - y') := by
    simp only [bandMap]
    noncomm_ring
  have h2 : ‖T * (y - y') * Q * w * (Q + y)‖ ≤ q * D * 1 * s * (1 + r) := by
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ h1 (norm_nonneg _) (by positivity))
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ hw (norm_nonneg _) (by positivity))
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ hQ (norm_nonneg _) (by positivity))
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hT hD0)
  have h3 : ‖T * y' * Q * w * (y - y')‖ ≤ q * r * 1 * s * D := by
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ hD0)
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ hw (norm_nonneg _) (by positivity))
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ hQ (norm_nonneg _) (by positivity))
    exact (norm_mul_le _ _).trans (mul_le_mul hT hy' (norm_nonneg _) hq)
  have h5 : ‖S * w * (y - y')‖ ≤ q * s * D :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
      (mul_le_mul hS hw (norm_nonneg _) hq)) hD0)
  rw [h0]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h2 h3))
    h5).trans ?_)
  have h6 : q * D * 1 * s * (1 + r) + q * r * 1 * s * D + q * s * D =
      q * s * (2 + 2 * r) * D := by ring
  rw [h6]
  exact mul_le_mul_of_nonneg_right (by nlinarith) hD0

end Bounds

variable [CompleteSpace 𝓐] {Q w S T : 𝓐} {q s : ℝ}

/-- **The graph of an isolated band.** Let `‖Q‖ ≤ 1`, `‖w‖ ≤ s`, `‖S‖, ‖T‖ ≤ q` and `8 q s ≤ 1`.
The equation `y = T y Q w (Q + y) - S w (Q + y)` has a solution with `‖y‖ ≤ 4 q s`, which lies in
every closed set that contains zero and that the right side preserves. -/
theorem exists_bandGraph (hQ : ‖Q‖ ≤ 1) (hw : ‖w‖ ≤ s) (hS : ‖S‖ ≤ q) (hT : ‖T‖ ≤ q)
    (hqs : 8 * (q * s) ≤ 1) : ∃ y : 𝓐, bandMap Q w S T y = y ∧ ‖y‖ ≤ 4 * (q * s) ∧
      ∀ M : Set 𝓐, IsClosed M → 0 ∈ M →
        (∀ y ∈ M, ‖y‖ ≤ 4 * (q * s) → bandMap Q w S T y ∈ M) → y ∈ M := by
  refine exists_fixedPoint_of_half ?_ ?_ (fun y hy ↦ norm_bandMap_le hQ hw hS hT hqs hy)
    fun y y' hy hy' ↦ norm_bandMap_sub_le hQ hw hS hT hqs hy hy'
  · exact mul_nonneg zero_le_four (mul_nonneg ((norm_nonneg _).trans hS) ((norm_nonneg _).trans hw))
  · change Continuous fun y ↦ T * y * Q * w * (Q + y) - S * w * (Q + y)
    fun_prop

/-- **The decay of the graph.** Let `α` be continuous endomorphisms of the ring, for example
conjugations with `e^F`, that fix `Q`, `S`, `T`, and with `‖α w‖ ≤ s`. Then the solution of
`LGT.exists_bandGraph` satisfies `‖α y‖ ≤ 4 q s` for all of them. -/
theorem exists_bandGraph_conj {J : Type*} {α : J → 𝓐 →+* 𝓐} (hα : ∀ j, Continuous (α j))
    (hQ : ‖Q‖ ≤ 1) (hw : ‖w‖ ≤ s) (hS : ‖S‖ ≤ q) (hT : ‖T‖ ≤ q) (hqs : 8 * (q * s) ≤ 1)
    (hαQ : ∀ j, α j Q = Q) (hαS : ∀ j, α j S = S) (hαT : ∀ j, α j T = T)
    (hαw : ∀ j, ‖α j w‖ ≤ s) : ∃ y : 𝓐, bandMap Q w S T y = y ∧ ‖y‖ ≤ 4 * (q * s) ∧
      (∀ j, ‖α j y‖ ≤ 4 * (q * s)) ∧ ∀ M : Set 𝓐, IsClosed M → 0 ∈ M →
        (∀ y ∈ M, ‖y‖ ≤ 4 * (q * s) → bandMap Q w S T y ∈ M) → y ∈ M := by
  have hr0 : 0 ≤ 4 * (q * s) :=
    mul_nonneg zero_le_four (mul_nonneg ((norm_nonneg _).trans hS) ((norm_nonneg _).trans hw))
  obtain ⟨y, h1, h2, h3⟩ := exists_bandGraph hQ hw hS hT hqs
  refine ⟨y, h1, h2, fun j ↦ ?_, h3⟩
  refine h3 {y | ‖α j y‖ ≤ 4 * (q * s)} (isClosed_le (hα j).norm continuous_const)
    (by simpa using hr0) fun y hy _ ↦ ?_
  have h4 : α j (bandMap Q w S T y) = bandMap Q (α j w) S T (α j y) := by
    simp only [bandMap, map_sub, map_mul, map_add, hαQ, hαS, hαT]
  change ‖α j (bandMap Q w S T y)‖ ≤ _
  rw [h4]
  exact norm_bandMap_le hQ (hαw j) hS hT hqs hy

/-! ### The inverse of a square root -/

/-- The right side of the equation `u = -(u² + g (1 + u)²) / 2` for `u = (1 + g)^{-1/2} - 1`. -/
def rootMap {𝓐 : Type*} [NormedRing 𝓐] [NormedAlgebra ℂ 𝓐] (g u : 𝓐) : 𝓐 :=
  (-(1 / 2) : ℂ) • (u * u + g * ((1 + u) * (1 + u)))

/-- The ball of the radius `1/4` is preserved. -/
theorem norm_rootMap_le {𝓐 : Type*} [NormedRing 𝓐] [NormedAlgebra ℂ 𝓐] {g u : 𝓐}
    (h0 : ‖(1 : 𝓐)‖ ≤ 1) (hg : ‖g‖ ≤ 1 / 16) (hu : ‖u‖ ≤ 1 / 4) : ‖rootMap g u‖ ≤ 1 / 4 := by
  have h1 : ‖1 + u‖ ≤ 5 / 4 := (norm_add_le _ _).trans (by linarith)
  have hhalf : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by norm_num
  have h2 : ‖u * u‖ ≤ 1 / 4 * (1 / 4) :=
    (norm_mul_le _ _).trans (mul_le_mul hu hu (norm_nonneg _) (by norm_num))
  have h3 : ‖g * ((1 + u) * (1 + u))‖ ≤ 1 / 16 * (5 / 4 * (5 / 4)) :=
    (norm_mul_le _ _).trans (mul_le_mul hg ((norm_mul_le _ _).trans
      (mul_le_mul h1 h1 (norm_nonneg _) (by norm_num))) (norm_nonneg _)
        (by norm_num))
  rw [rootMap, norm_smul, hhalf]
  linarith [norm_add_le (u * u) (g * ((1 + u) * (1 + u)))]

/-- **The operator `(1 + g)^{-1/2}`** for `‖g‖ ≤ 1/16`: there is `u` with `‖u‖ ≤ 1/4` that commutes
with `g`, with `(1 + g) (1 + u)² = 1`, in every closed set that contains zero and that the map
`LGT.rootMap g` preserves. -/
theorem exists_inverse_root {𝓐 : Type*} [NormedRing 𝓐] [NormedAlgebra ℂ 𝓐] [CompleteSpace 𝓐]
    {g : 𝓐} (h0 : ‖(1 : 𝓐)‖ ≤ 1) (hg : ‖g‖ ≤ 1 / 16) : ∃ u : 𝓐, (1 + g) * ((1 + u) * (1 + u)) = 1 ∧
      Commute g u ∧ ‖u‖ ≤ 1 / 4 ∧ ∀ M : Set 𝓐, IsClosed M → 0 ∈ M →
        (∀ u ∈ M, ‖u‖ ≤ 1 / 4 → rootMap g u ∈ M) → u ∈ M := by
  have h1 : ∀ u : 𝓐, ‖u‖ ≤ 1 / 4 → ‖1 + u‖ ≤ 5 / 4 :=
    fun u hu ↦ (norm_add_le _ _).trans (by linarith)
  have hhalf : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by norm_num
  have hcont : Continuous (rootMap g) := by
    change Continuous fun u ↦ (-(1 / 2) : ℂ) • (u * u + g * ((1 + u) * (1 + u)))
    fun_prop
  obtain ⟨u, hu, hu1, hu2⟩ := exists_fixedPoint_of_half (by norm_num) hcont
    (fun u hu ↦ norm_rootMap_le h0 hg hu)
    fun u u' hu hu' ↦ by
      set D := ‖u - u'‖ with hD
      have hD0 : 0 ≤ D := norm_nonneg _
      have h2 : rootMap g u - rootMap g u' = (-(1 / 2) : ℂ) • (u * (u - u') + (u - u') * u' +
          g * ((1 + u) * (u - u') + (u - u') * (1 + u'))) := by
        rw [rootMap, rootMap, ← smul_sub]
        congr 1
        noncomm_ring
      have h3 : ‖u * (u - u')‖ ≤ 1 / 4 * D :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hu hD0)
      have h4 : ‖(u - u') * u'‖ ≤ D * (1 / 4) :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hu' hD0)
      have h5 : ‖(1 + u) * (u - u') + (u - u') * (1 + u')‖ ≤ 5 / 4 * D + D * (5 / 4) :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (h1 u hu) hD0))
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (h1 u' hu') hD0)))
      have h6 := (norm_mul_le g ((1 + u) * (u - u') + (u - u') * (1 + u'))).trans
        (mul_le_mul hg h5 (norm_nonneg _) (by norm_num))
      have h7 := (norm_add_le (u * (u - u') + (u - u') * u')
        (g * ((1 + u) * (u - u') + (u - u') * (1 + u')))).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add h3 h4)) h6)
      rw [h2, norm_smul, hhalf]
      linarith
  have h2 : (-2 : ℂ) • u = u * u + g * ((1 + u) * (1 + u)) := by
    conv_lhs => rw [← hu, rootMap, smul_smul]
    norm_num
  refine ⟨u, ?_, ?_, hu1, hu2⟩
  · have h3 : (1 + g) * ((1 + u) * (1 + u)) =
        1 + (2 : ℂ) • u + (u * u + g * ((1 + u) * (1 + u))) := by
      rw [two_smul]
      noncomm_ring
    rw [h3, ← h2, neg_smul]
    abel
  · refine hu2 {u | g * u = u * g} (isClosed_eq (by fun_prop) (by fun_prop)) (by simp)
      fun u hu _ ↦ ?_
    have h3 : Commute g u := hu
    have h4 : Commute g (1 + u) := (Commute.one_right g).add_right h3
    exact (((h3.mul_right h3).add_right ((Commute.refl g).mul_right (h4.mul_right h4))).smul_right
      (-(1 / 2) : ℂ))

end LGT

end
