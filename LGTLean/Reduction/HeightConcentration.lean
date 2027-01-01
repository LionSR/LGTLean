/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LocalTail

/-!
# The concentration of the height of a site from a gap on functions of the heights

Let `H = Σ_e u_e(k_e) + Σ_p T_p` on `ℓ²(𝔼 → κ)` with a local interaction
(`LGT.LocalCutoff.IsLocalInteraction`): at most `n` terms, of norm at most `τ`, act on a site, and a
term raises the height `f` of a site by at most one. Let `H Ω = E₀ Ω`. In
`LGTLean/Reduction/LocalTail.lean` the tail of the height in `Ω` is bounded if `E₀` is a lower bound
of the energy of **all** states. In a gauge theory this compares `Ω` with states that violate the
Gauss law.

Here the energy is compared for the vectors `F Ω` only, `F` a real function of the heights
(`LGT.LocalCutoff.HasHeightGap`). In a gauge theory with a gauge-invariant `Ω` they are gauge
invariant, so that **a gap on the gauge-invariant states suffices**. The conclusion is weaker:

* the height of a site is concentrated. If it exceeds `m` with probability at most `1/4`, it
  exceeds `M` with probability at most `16 e^{-t (M - m)}`, with a rate `t > 0` that depends on `n`,
  `τ` and `Δ` only (`LGT.LocalCutoff.exists_norm_cut_height_sq_le`);
* the same holds for each of several nearly degenerate states, if the gap is above their span `W`
  and the bound with `m` holds in all of `W`
  (`LGT.LocalCutoff.exists_norm_cut_height_sq_le_of_gapAbove`);
* **where it is concentrated is not said.** A bound of `m` is a hypothesis. It follows from a bound
  of the mean energy `⟨u_e⟩` of the site, by Markov's inequality
  (`LGT.LocalCutoff.norm_cut_height_sq_le_of_mean_energy`).

*Proof.* Let `ψ = g(f_e) Ω` with `g(j) = e^{t j / 2}` up to a large height, and constant above it.
The on-site energies commute with `g(f_e)`, and so do the terms that do not act on `e`. So the
energy of `ψ` above `E₀` is `-½ Σ (g(i) - g(j))² Re ⟨P_i Ω, T_p P_j Ω⟩`, with `P_i` the projection
onto the height `i`, a sum over neighboring heights, and is at most `n τ s ‖ψ‖²` with `s = e^{t/2}
+ e^{-t/2} - 2`. By the gap `(1 - n τ s / Δ) ‖ψ‖² ≤ ⟨Ω, ψ⟩²`, and `⟨Ω, ψ⟩` is at most `e^{t m / 2}
+ ‖ψ‖ / 2`.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.
-/

open scoped ComplexConjugate lp InnerProductSpace
open Matrix ManyBody LGT.FluxTail Filter Topology

noncomputable section

namespace LGT

namespace LocalCutoff

/-! ### The energy of a function times an eigenvector -/

section Functions

variable {X : Type*} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ω : ℓ²(X, ℂ)} {E₀ : ℝ}

/-- The energy above `E₀` of `G Ω`, for an eigenvector `Ω` and a real function `G`: the diagonal
part of the energy drops out. -/
theorem energyForm_sub_eq (heig : ∀ x, (d x : ℂ) * Ω x + T Ω x = E₀ * Ω x) {G : X → ℝ}
    {y z : ℓ²(X, ℂ)} (hy : ∀ x, y x = G x * Ω x) (hz : ∀ x, z x = (G x : ℂ) ^ 2 * Ω x) :
    energyForm d T y - E₀ * ‖y‖ ^ 2 = (⟪y, T y⟫_ℂ).re - (⟪z, T Ω⟫_ℂ).re := by
  have h1 (x) : d x * ‖y x‖ ^ 2 = E₀ * ‖y x‖ ^ 2 - (⟪z x, T Ω x⟫_ℂ).re := by
    have h2 : T Ω x = ((E₀ - d x : ℝ) : ℂ) * Ω x := by
      push_cast
      linear_combination heig x
    have h3 : ⟪z x, T Ω x⟫_ℂ = ((E₀ - d x) * ‖y x‖ ^ 2 : ℝ) := by
      rw [h2, hz, hy, RCLike.inner_apply, map_mul, map_pow, Complex.conj_ofReal, norm_mul,
        Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
      push_cast
      rw [← Complex.conj_mul' (Ω x)]
      ring
    rw [h3, Complex.ofReal_re]
    ring
  have h4 : Summable fun x ↦ (⟪z x, T Ω x⟫_ℂ).re :=
    (Complex.hasSum_re (lp.summable_inner z (T Ω)).hasSum).summable
  rw [energyForm, tsum_congr h1, ((summable_norm_sq y).mul_left E₀).tsum_sub h4, tsum_mul_left,
    tsum_norm_sq, lp.inner_eq_tsum z, Complex.re_tsum (lp.summable_inner z (T Ω))]
  ring

/-- The restrictions to an increasing sequence of finite sets that exhaust `X` converge. -/
theorem tendsto_cut_of_monotone {B : ℕ → Set X} (hB : ∀ M, (B M).Finite) (hmono : Monotone B)
    (hex : ∀ x, ∃ M, x ∈ B M) (u : ℓ²(X, ℂ)) :
    Tendsto (fun M ↦ cut (B M) u) atTop (𝓝 u) := by
  have h1 : Tendsto (fun M ↦ (hB M).toFinset) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun _ _ h ↦ Set.Finite.toFinset_mono (hmono h)) fun x ↦ by
      obtain ⟨M, hM⟩ := hex x
      exact ⟨M, (hB M).mem_toFinset.2 hM⟩
  refine ((tendsto_cut u).comp h1).congr fun M ↦ ?_
  simp

/-- **The variance of a bounded function is bounded by its energy**, if the gap is known for the
finitely supported restrictions of `G Ω`. Here `P` is the projection onto the low states, and `δ`
bounds the energy of `Ω` above the lowest one. -/
theorem mul_variance_le (heig : ∀ x, (d x : ℂ) * Ω x + T Ω x = E₀ * Ω x) {δ Δ : ℝ}
    (P : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) {G : X → ℝ}
    {ψ χ : ℓ²(X, ℂ)} (hψ : ∀ x, ψ x = G x * Ω x) (hχ : ∀ x, χ x = (G x : ℂ) ^ 2 * Ω x)
    {B : ℕ → Set X} (hB : ∀ M, (B M).Finite) (hmono : Monotone B) (hex : ∀ x, ∃ M, x ∈ B M)
    (hgap : ∀ M, E₀ * ‖cut (B M) ψ‖ ^ 2 +
      Δ * (‖cut (B M) ψ‖ ^ 2 - ‖P (cut (B M) ψ)‖ ^ 2) ≤
        energyForm d T (cut (B M) ψ) + δ * ‖cut (B M) ψ‖ ^ 2) :
    Δ * (‖ψ‖ ^ 2 - ‖P ψ‖ ^ 2) ≤
      (⟪ψ, T ψ⟫_ℂ).re - (⟪χ, T Ω⟫_ℂ).re + δ * ‖ψ‖ ^ 2 := by
  classical
  have h1 (M) : Δ * (‖cut (B M) ψ‖ ^ 2 - ‖P (cut (B M) ψ)‖ ^ 2) ≤
      (⟪cut (B M) ψ, T (cut (B M) ψ)⟫_ℂ).re - (⟪cut (B M) χ, T Ω⟫_ℂ).re +
        δ * ‖cut (B M) ψ‖ ^ 2 := by
    have h2 (x) : cut (B M) ψ x = (((B M).indicator G x : ℝ) : ℂ) * Ω x := by
      by_cases hx : x ∈ B M
      · rw [cut_apply_of_mem hx, Set.indicator_of_mem hx, hψ]
      · rw [cut_apply_of_notMem hx, Set.indicator_of_notMem hx]; simp
    have h3 (x) : cut (B M) χ x = (((B M).indicator G x : ℝ) : ℂ) ^ 2 * Ω x := by
      by_cases hx : x ∈ B M
      · rw [cut_apply_of_mem hx, Set.indicator_of_mem hx, hχ]
      · rw [cut_apply_of_notMem hx, Set.indicator_of_notMem hx]; simp
    rw [← energyForm_sub_eq heig h2 h3]
    linarith [hgap M]
  have hlψ := tendsto_cut_of_monotone hB hmono hex ψ
  have hlχ := tendsto_cut_of_monotone hB hmono hex χ
  refine le_of_tendsto_of_tendsto' (b := atTop) ?_ ?_ h1
  · exact ((hlψ.norm.pow 2).sub (((P.continuous.tendsto ψ).comp hlψ).norm.pow 2)).const_mul Δ
  · exact (((Complex.continuous_re.tendsto _).comp
      (hlψ.inner ((T.continuous.tendsto ψ).comp hlψ))).sub
        ((Complex.continuous_re.tendsto _).comp (hlχ.inner tendsto_const_nhds))).add
          ((hlψ.norm.pow 2).const_mul δ)

end Functions

/-! ### Levels of the height -/

/-- **The double commutator with weights of the levels.** Let `a i j` be symmetric, at most
`τ q i q j`, and zero if `i` and `j` differ by more than one, and let neighboring weights satisfy
`(g i - g (i + 1))² ≤ s g i g (i + 1)`. -/
theorem sum_sub_mul_re_le {K : ℕ} {a : ℕ → ℕ → ℝ} {q g : ℕ → ℝ} {τ s : ℝ} (hτ : 0 ≤ τ)
    (hs : 0 ≤ s) (hsymm : ∀ i j, a i j = a j i) (ha : ∀ i j, |a i j| ≤ τ * (q i * q j))
    (ha0 : ∀ i j, i + 1 < j → a i j = 0) (hg : ∀ i, (g i - g (i + 1)) ^ 2 ≤ s * (g i * g (i + 1)))
    (hq : ∀ i, 0 ≤ q i) :
    ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, (g i * g j - g i ^ 2) * a i j ≤
      τ * s * ∑ i ∈ Finset.range K, (g i * q i) ^ 2 := by
  -- symmetrize
  have h1 : ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, (g i * g j - g i ^ 2) * a i j =
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, -((g i - g j) ^ 2 / 2 * a i j) := by
    have h2 : ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, (g i * g j - g i ^ 2) * a i j =
        ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, (g i * g j - g j ^ 2) * a i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsymm j i, mul_comm (g j)]
    have h3 : ∀ x y : ℝ, x = y → x = (x + y) / 2 := fun x y h ↦ by rw [h]; ring
    refine (h3 _ _ h2).trans ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  -- one pair of levels
  have h4 (i j) : -((g i - g j) ^ 2 / 2 * a i j) ≤ if j = i + 1 ∨ i = j + 1 then
      τ * s / 4 * ((g i * q i) ^ 2 + (g j * q j) ^ 2) else 0 := by
    have hadj (i) : -((g i - g (i + 1)) ^ 2 / 2 * a i (i + 1)) ≤
        τ * s / 4 * ((g i * q i) ^ 2 + (g (i + 1) * q (i + 1)) ^ 2) := by
      have h5 := (abs_le.1 (ha i (i + 1))).1
      have h6 : 0 ≤ q i * q (i + 1) := mul_nonneg (hq _) (hq _)
      calc -((g i - g (i + 1)) ^ 2 / 2 * a i (i + 1)) ≤
            (g i - g (i + 1)) ^ 2 / 2 * (τ * (q i * q (i + 1))) := by
              have := mul_le_mul_of_nonneg_left (neg_le.1 h5)
                (by positivity : 0 ≤ (g i - g (i + 1)) ^ 2 / 2)
              linarith
        _ ≤ s * (g i * g (i + 1)) / 2 * (τ * (q i * q (i + 1))) := by
              have h7 : 0 ≤ τ * (q i * q (i + 1)) := mul_nonneg hτ h6
              have := hg i
              gcongr
        _ = τ * s / 2 * ((g i * q i) * (g (i + 1) * q (i + 1))) := by ring
        _ ≤ _ := by
              have h8 : 0 ≤ τ * s := mul_nonneg hτ hs
              nlinarith [two_mul_le_add_sq (g i * q i) (g (i + 1) * q (i + 1))]
    split_ifs with h
    · rcases h with rfl | rfl
      · exact hadj i
      · have h5 := hadj j
        rw [hsymm (j + 1) j, add_comm ((g (j + 1) * q (j + 1)) ^ 2)]
        convert h5 using 3
        ring
    · have h5 : (g i - g j) ^ 2 / 2 * a i j = 0 := by
        rcases lt_trichotomy i j with h6 | rfl | h6
        · rw [ha0 i j (by omega), mul_zero]
        · ring
        · rw [hsymm, ha0 j i (by omega), mul_zero]
      rw [h5, neg_zero]
  rw [h1]
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h4 i j).trans ?_
  -- every level has at most two neighbors
  set x : ℕ → ℝ := fun i ↦ (g i * q i) ^ 2 with hx
  have hx0 (i) : 0 ≤ x i := sq_nonneg _
  have hc : 0 ≤ τ * s / 4 := by positivity
  have hcount (i) (c : ℝ) (hc : 0 ≤ c) :
      ∑ j ∈ Finset.range K, (if j = i + 1 ∨ i = j + 1 then c else 0) ≤ 2 * c := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hc
    have h5 : (Finset.range K).filter (fun j ↦ j = i + 1 ∨ i = j + 1) ⊆ {i + 1, i - 1} :=
      fun j hj ↦ by
        have := (Finset.mem_filter.1 hj).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
    exact_mod_cast (Finset.card_le_card h5).trans Finset.card_le_two
  have h5 : ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, (if j = i + 1 ∨ i = j + 1 then
      τ * s / 4 * (x i + x j) else 0) =
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
        (if j = i + 1 ∨ i = j + 1 then τ * s / 4 * x i else 0) +
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
        (if j = i + 1 ∨ i = j + 1 then τ * s / 4 * x i else 0) := by
    have h6 : ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
        (if j = i + 1 ∨ i = j + 1 then τ * s / 4 * x j else 0) =
        ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
          (if j = i + 1 ∨ i = j + 1 then τ * s / 4 * x i else 0) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        if_congr or_comm rfl rfl
    rw [← h6]
    nth_rewrite 2 [h6]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  change ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, (if j = i + 1 ∨ i = j + 1 then
      τ * s / 4 * (x i + x j) else 0) ≤ τ * s * ∑ i ∈ Finset.range K, x i
  rw [h5]
  have h7 : ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
      (if j = i + 1 ∨ i = j + 1 then τ * s / 4 * x i else 0) ≤
        ∑ i ∈ Finset.range K, 2 * (τ * s / 4 * x i) :=
    Finset.sum_le_sum fun i _ ↦ hcount i _ (mul_nonneg hc (hx0 i))
  have h8 : ∑ i ∈ Finset.range K, 2 * (τ * s / 4 * x i) =
      τ * s / 2 * ∑ i ∈ Finset.range K, x i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-! ### The concentration of the height -/

section Concentration

variable {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype P]

/-- **A gap for the functions of the heights**: `H = d + T` satisfies
`⟨y, H y⟩ ≥ E₀ ‖y‖² + Δ (‖y‖² - |⟨Ω, y⟩|²)` for all finitely supported `y = F Ω`, with `F` a real
function of the heights of the sites. If the heights and `Ω` are gauge invariant, so is `F Ω`, and a
gap on the gauge-invariant states is enough. -/
def HasHeightGap (f : κ → ℕ) (d : (𝔼 → κ) → ℝ) (T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)
    (Ω : ConfigL2 𝔼 κ) (E₀ Δ : ℝ) : Prop :=
  ∀ (F : (𝔼 → ℕ) → ℝ) (y : ConfigL2 𝔼 κ), (Function.support y).Finite →
    (∀ k, y k = F (fun e ↦ f (k e)) * Ω k) →
      E₀ * ‖y‖ ^ 2 + Δ * (‖y‖ ^ 2 - ‖⟪Ω, y⟫_ℂ‖ ^ 2) ≤ energyForm d T y

/-- **Terms that leave the states of the other sites unchanged**: this is less than
`LGT.LocalCutoff.IsLocalInteraction`, since the matrix elements of a term may depend on the other
sites. So it holds for the even operators of fermions, with their Jordan–Wigner strings. -/
structure IsHeightInteraction (T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (S : P → Finset 𝔼)
    (f : κ → ℕ) (τ : ℝ) (n : ℕ) : Prop where
  /-- A term does not change the states of the sites outside of `S_p`. -/
  apply_eq_zero : ∀ p {x y : 𝔼 → κ}, (∃ e ∉ S p, x e ≠ y e) → T p (ketL2 y) x = 0
  /-- The terms are self-adjoint. -/
  isSelfAdjoint : ∀ p, IsSelfAdjoint (T p)
  /-- The norm of a term. -/
  norm_le : ∀ p, ‖T p‖ ≤ τ
  /-- The number of the terms at a site. -/
  card_le : ∀ e, (Finset.univ.filter fun p ↦ e ∈ S p).card ≤ n
  /-- The heights are raised by at most one. -/
  raises : ∀ p e N ψ, cut {k : 𝔼 → κ | N < f (k e)} (T p (cut {k | f (k e) < N} ψ)) = 0

omit [Fintype 𝔼] in
theorem IsLocalInteraction.isHeightInteraction {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {S : P → Finset 𝔼} {f : κ → ℕ} {τ : ℝ} {n : ℕ} (h : IsLocalInteraction T S f τ n) :
    IsHeightInteraction T S f τ n where
  apply_eq_zero p {x y} hxy := (mem_configNet_region_iff.1 (h.mem p)).1 x y hxy
  isSelfAdjoint := h.isSelfAdjoint
  norm_le := h.norm_le
  card_le := h.card_le
  raises := h.raises

omit [Fintype 𝔼] [DecidableEq 𝔼] in
/-- An operator commutes with the restriction to a set of configurations, if its matrix elements
between the set and the complement vanish. -/
theorem cut_apply_comm_of_apply_eq_zero {T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {U : Set (𝔼 → κ)}
    (hU : ∀ x y : 𝔼 → κ, T (ketL2 y) x ≠ 0 → (x ∈ U ↔ y ∈ U)) (ψ : ConfigL2 𝔼 κ) :
    cut U (T ψ) = T (cut U ψ) := by
  classical
  have key : cut U ∘L T = T ∘L cut U := ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ by
    have hy : cut U (ketL2 y) = if y ∈ U then ketL2 y else 0 := lp.ext (funext fun z ↦ by
      by_cases hz : z ∈ U <;> by_cases hyU : y ∈ U
      · rw [cut_apply_of_mem hz, ite_eq_left hyU]
      · rw [cut_apply_of_mem hz, ite_eq_right hyU, ketL2_apply,
          ite_eq_right fun h : z = y ↦ hyU (h ▸ hz)]
        rfl
      · rw [cut_apply_of_notMem hz, ite_eq_left hyU, ketL2_apply,
          ite_eq_right fun h : z = y ↦ hz (h ▸ hyU)]
      · rw [cut_apply_of_notMem hz, ite_eq_right hyU]
        rfl)
    change cut U (T (ketL2 y)) x = T (cut U (ketL2 y)) x
    rw [hy]
    by_cases h0 : T (ketL2 y) x = 0
    · have h1 : cut U (T (ketL2 y)) x = 0 := by
        by_cases hx : x ∈ U
        · rw [cut_apply_of_mem hx, h0]
        · exact cut_apply_of_notMem hx _
      rw [h1]
      split_ifs
      · exact h0.symm
      · rw [map_zero]
        rfl
    · by_cases hx : x ∈ U
      · rw [cut_apply_of_mem hx, ite_eq_left ((hU x y h0).1 hx)]
      · rw [cut_apply_of_notMem hx, ite_eq_right fun h ↦ hx ((hU x y h0).2 h), map_zero]
        rfl)
  exact DFunLike.congr_fun key ψ

omit [Fintype 𝔼] [DecidableEq 𝔼] in
/-- The norm of a projection is the overlap with a normalized vector of the subspace. -/
theorem exists_norm_starProjection_eq {W : Submodule ℂ (ConfigL2 𝔼 κ)} [W.HasOrthogonalProjection]
    {ψ : ConfigL2 𝔼 κ} (h0 : W.starProjection ψ ≠ 0) :
    ∃ w ∈ W, ‖w‖ = 1 ∧ ‖W.starProjection ψ‖ = ‖⟪w, ψ⟫_ℂ‖ := by
  have hn0 : (‖W.starProjection ψ‖ : ℂ) ≠ 0 := by simpa using h0
  refine ⟨(‖W.starProjection ψ‖ : ℂ)⁻¹ • W.starProjection ψ,
    W.smul_mem _ (W.starProjection_apply_mem ψ), ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  · have h5 := (Submodule.mem_orthogonal _ _).1 (W.sub_starProjection_mem_orthogonal ψ) _
      (W.starProjection_apply_mem ψ)
    rw [inner_sub_right, sub_eq_zero] at h5
    rw [inner_smul_left, h5, inner_self_eq_norm_sq_to_K, map_inv₀, Complex.conj_ofReal]
    change _ = ‖(‖W.starProjection ψ‖ : ℂ)⁻¹ * (‖W.starProjection ψ‖ : ℂ) ^ 2‖
    rw [sq, inv_mul_cancel_left₀ hn0, Complex.norm_real, norm_norm]

/-- **A gap above a space `W` of low states, for the functions of the heights.** Here `Ω` has the
energy `E₁`, and the lowest energy may be less by `δ`: for all finitely supported `y = F Ω`, with
`F` a real function of the heights of the sites,
`E₁ ‖y‖² + Δ (‖y‖² - ‖P_W y‖²) ≤ ⟨y, H y⟩ + δ ‖y‖²`. For `W = ℂ Ω` and `δ = 0` this is
`LGT.LocalCutoff.HasHeightGap`. -/
def HasHeightGapAbove (W : Submodule ℂ (ConfigL2 𝔼 κ)) [W.HasOrthogonalProjection] (f : κ → ℕ)
    (d : (𝔼 → κ) → ℝ) (T : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (Ω : ConfigL2 𝔼 κ) (E₁ δ Δ : ℝ) :
    Prop :=
  ∀ (F : (𝔼 → ℕ) → ℝ) (y : ConfigL2 𝔼 κ), (Function.support y).Finite →
    (∀ k, y k = F (fun e ↦ f (k e)) * Ω k) →
      E₁ * ‖y‖ ^ 2 + Δ * (‖y‖ ^ 2 - ‖W.starProjection y‖ ^ 2) ≤ energyForm d T y + δ * ‖y‖ ^ 2

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem norm_le_mul_of_forall_norm_le {a b : ConfigL2 𝔼 κ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, ‖a k‖ ≤ C * ‖b k‖) : ‖a‖ ≤ C * ‖b‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← tsum_norm_sq, ← tsum_norm_sq, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) (summable_norm_sq a) ((summable_norm_sq b).mul_left _)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h k) 2

omit [Fintype 𝔼] [DecidableEq 𝔼] in
/-- The double commutator of a term with a function of the height of the site `e`. The levels are
the heights below `K`, and all heights from `K` on are one level. -/
theorem re_inner_sub_le_of_mem {f : κ → ℕ} {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {τ s : ℝ}
    (hA : IsSelfAdjoint A) (hτ : ‖A‖ ≤ τ) (e : 𝔼)
    (hraise : ∀ N ψ, cut {k : 𝔼 → κ | N < f (k e)} (A (cut {k | f (k e) < N} ψ)) = 0) (hs : 0 ≤ s)
    {g : ℕ → ℝ} (hg : ∀ i, (g i - g (i + 1)) ^ 2 ≤ s * (g i * g (i + 1))) (K : ℕ)
    (Ω : ConfigL2 𝔼 κ) :
    let v : ℕ → ConfigL2 𝔼 κ := fun i ↦ cut {k | min (f (k e)) K = i} Ω
    ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
      (g i * g j - g i ^ 2) * (⟪v i, A (v j)⟫_ℂ).re ≤
        τ * s * ∑ i ∈ Finset.range (K + 1), (g i * ‖v i‖) ^ 2 := by
  intro v
  have hsymm (x y : ConfigL2 𝔼 κ) : ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, hA.adjoint_eq]
  refine sum_sub_mul_re_le ((norm_nonneg A).trans hτ) hs (fun i j ↦ ?_) (fun i j ↦ ?_)
    (fun i j hij ↦ ?_) hg fun i ↦ norm_nonneg _
  · rw [← hsymm, ← inner_conj_symm, Complex.conj_re]
  · refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    calc ‖v i‖ * ‖A (v j)‖ ≤ ‖v i‖ * (τ * ‖v j‖) := by
          gcongr
          exact (A.le_opNorm _).trans (by gcongr)
      _ = _ := by ring
  · -- the levels are not neighbors
    by_cases hi : i < K
    · have h1 : cut {k : 𝔼 → κ | f (k e) < i + 1} (v i) = v i := by
        rw [cut_cut]
        congr 2
        ext k
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        omega
      have h2 : cut {k : 𝔼 → κ | i + 1 < f (k e)} (v j) = v j := by
        rw [cut_cut]
        congr 2
        ext k
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        omega
      rw [← hsymm, ← h2, ← inner_cut_left, ← h1, hraise, inner_zero_left, Complex.zero_re]
    · have h1 : v j = 0 := lp.ext (funext fun k ↦ cut_apply_of_notMem (fun h ↦ by
        have : min (f (k e)) K = j := h
        omega) Ω)
      rw [h1, map_zero, inner_zero_right, Complex.zero_re]

/-- **The height of a site is concentrated in every low state, given a gap above the space `W` of
the low states.** For all bounds `τ`, `n` and every `Δ > 0` there is a rate `t > 0` with the
following property. Let `H = Σ_e u_e(k_e) + Σ_p T_p` on `ℓ²(𝔼 → κ)` with terms with these bounds
that leave the other sites unchanged (`LGT.LocalCutoff.IsHeightInteraction`), let `Ω` be a
normalized vector with `H Ω = E₁ Ω`, and let `H` have the gap `Δ` above `W` on the functions of the
heights times `Ω` (`LGT.LocalCutoff.HasHeightGapAbove`), with a splitting `δ ≤ Δ / 4`.
If the height of the site `e` exceeds `m` with probability at most `1/4` **in every
normalized vector of `W`**, then it exceeds `M` with probability at most `16 e^{-t (M - m)}` in `Ω`.

A function of the heights can map one of the low states to another one, so that the bound in `Ω`
alone is not enough. -/
theorem exists_norm_cut_height_sq_le_of_gapAbove {τ Δ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) (hΔ : 0 < Δ) :
    ∃ t : ℝ, 0 < t ∧ ∀ {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype P]
      {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {f : κ → ℕ}
      {d : (𝔼 → κ) → ℝ} {W : Submodule ℂ (ConfigL2 𝔼 κ)} [W.HasOrthogonalProjection]
      {Ω : ConfigL2 𝔼 κ} {E₁ δ : ℝ}, IsHeightInteraction T S f τ n →
      (∀ M, {l | f l ≤ M}.Finite) → ‖Ω‖ = 1 →
      (∀ k, (d k : ℂ) * Ω k + (∑ p, T p) Ω k = E₁ * Ω k) → δ ≤ Δ / 4 →
      HasHeightGapAbove W f d (∑ p, T p) Ω E₁ δ Δ →
      ∀ (e : 𝔼) (m : ℕ),
        (∀ w ∈ W, ‖w‖ = 1 → ‖cut {k : 𝔼 → κ | m < f (k e)} w‖ ^ 2 ≤ 1 / 4) → ∀ M : ℕ,
        ‖cut {k : 𝔼 → κ | M < f (k e)} Ω‖ ^ 2 ≤ 16 * Real.exp (-(t * (M - m))) := by
  classical
  -- the rate
  obtain ⟨t, ht0, ht⟩ : ∃ t : ℝ, 0 < t ∧
      n * τ * (Real.exp (t / 2) + Real.exp (-(t / 2)) - 2) ≤ 3 / 16 * Δ := by
    have h1 : Tendsto (fun t : ℝ ↦ n * τ * (Real.exp (t / 2) + Real.exp (-(t / 2)) - 2))
        (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous fun t : ℝ ↦ n * τ * (Real.exp (t / 2) + Real.exp (-(t / 2)) - 2) := by
        fun_prop
      have h3 := h2.tendsto 0
      norm_num at h3
      exact h3.mono_left nhdsWithin_le_nhds
    obtain ⟨t, h2, h3⟩ := ((h1.eventually (ge_mem_nhds (by positivity : 0 < 3 / 16 * Δ))).and
      self_mem_nhdsWithin).exists
    exact ⟨t, h3, h2⟩
  refine ⟨t, ht0, ?_⟩
  intro 𝔼 κ P _ _ _ T S f d W _ Ω E₁ δ hT hfin hΩ heig hδ hgap e m hm M
  set s := Real.exp (t / 2) + Real.exp (-(t / 2)) - 2 with hsdef
  have hs : 0 ≤ s := by
    have h1 := Real.add_one_le_exp (t / 2)
    have h2 := Real.add_one_le_exp (-(t / 2))
    rw [hsdef]
    linarith
  -- the weights of the levels
  set g : ℕ → ℝ := fun i ↦ Real.exp (t / 2 * i) with hgdef
  have hg0 (i) : 0 < g i := Real.exp_pos _
  have hgmono : Monotone g := fun i j hij ↦ Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hij) (by linarith))
  have hg (i) : (g i - g (i + 1)) ^ 2 ≤ s * (g i * g (i + 1)) := by
    have h1 : g (i + 1) = g i * Real.exp (t / 2) := by
      rw [hgdef, ← Real.exp_add]
      push_cast
      ring_nf
    have h2 : Real.exp (-(t / 2)) * Real.exp (t / 2) = 1 := by rw [← Real.exp_add]; simp
    rw [h1, hsdef]
    apply le_of_eq
    linear_combination (-(g i) ^ 2) * h2
  set K := M + 1 with hK
  let L (i : ℕ) : Set (𝔼 → κ) := {k | min (f (k e)) K = i}
  let v (i : ℕ) : ConfigL2 𝔼 κ := cut (L i) Ω
  let ψ : ConfigL2 𝔼 κ := ∑ i ∈ Finset.range (K + 1), (g i : ℂ) • v i
  let χ : ConfigL2 𝔼 κ := ∑ i ∈ Finset.range (K + 1), ((g i ^ 2 : ℝ) : ℂ) • v i
  have hlev (c : ℕ → ℂ) (k) : (∑ i ∈ Finset.range (K + 1), c i • v i) k =
      c (min (f (k e)) K) * Ω k := by
    rw [lp.coeFn_sum, Finset.sum_apply,
      Finset.sum_eq_single_of_mem (min (f (k e)) K) (Finset.mem_range.2 (by omega))
        fun i _ hi ↦ ?_]
    · change c _ * cut (L _) Ω k = _
      rw [cut_apply_of_mem (show k ∈ L (min (f (k e)) K) from rfl)]
    · change c _ * cut (L _) Ω k = _
      rw [cut_apply_of_notMem (show k ∉ L i from fun h ↦ hi h.symm), mul_zero]
  have hψ (k) : ψ k = (g (min (f (k e)) K) : ℂ) * Ω k := hlev (fun i ↦ (g i : ℂ)) k
  have hχ (k) : χ k = (g (min (f (k e)) K) : ℂ) ^ 2 * Ω k := by
    refine (hlev (fun i ↦ ((g i ^ 2 : ℝ) : ℂ)) k).trans ?_
    push_cast
    rfl
  have hΩv : Ω = ∑ j ∈ Finset.range (K + 1), v j := lp.ext (funext fun k ↦ by
    have h1 := hlev (fun _ ↦ 1) k
    simp only [one_smul, one_mul] at h1
    exact h1.symm)
  -- the variance
  have hvar := mul_variance_le (T := ∑ p, T p) heig W.starProjection hψ hχ
    (B := fun N ↦ {k : 𝔼 → κ | ∀ e, f (k e) ≤ N})
    (fun N ↦ by
      have := Set.Finite.pi' fun _ : 𝔼 ↦ hfin N
      exact this)
    (fun N N' h k hk e ↦ (hk e).trans h)
    (fun k ↦ ⟨Finset.univ.sup fun e ↦ f (k e), fun e ↦
      Finset.le_sup (f := fun e ↦ f (k e)) (Finset.mem_univ e)⟩)
    (fun N ↦ hgap (fun x ↦ if ∀ e, x e ≤ N then g (min (x e) K) else 0) _
      ((Set.Finite.pi' fun _ : 𝔼 ↦ hfin N).subset fun k hk ↦ by
        by_contra h
        exact hk (cut_apply_of_notMem h ψ)) fun k ↦ by
        by_cases hk : ∀ e, f (k e) ≤ N
        · rw [cut_apply_of_mem (show k ∈ {k : 𝔼 → κ | ∀ e, f (k e) ≤ N} from hk), hψ,
            ite_eq_left hk]
        · rw [cut_apply_of_notMem (show k ∉ {k : 𝔼 → κ | ∀ e, f (k e) ≤ N} from hk),
            ite_eq_right hk, Complex.ofReal_zero, zero_mul])
  -- the terms, one by one
  have hexp (A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : (⟪ψ, A ψ⟫_ℂ).re - (⟪χ, A Ω⟫_ℂ).re =
      ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
        (g i * g j - g i ^ 2) * (⟪v i, A (v j)⟫_ℂ).re := by
    conv_lhs => rw [hΩv]
    simp only [ψ, χ, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Complex.re_sum, Complex.conj_ofReal, Complex.re_ofReal_mul]
    rw [← Finset.sum_sub_distrib]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have horth (i j) (hij : i ≠ j) : ⟪v i, v j⟫_ℂ = 0 := by
    change ⟪cut (L i) Ω, cut (L j) Ω⟫_ℂ = 0
    rw [inner_cut_left, cut_cut, show L i ∩ L j = ∅ from
      Set.eq_empty_of_forall_notMem fun k hk ↦ hij (hk.1.symm.trans hk.2),
      show cut (∅ : Set (𝔼 → κ)) Ω = 0 from
        lp.ext (funext fun k ↦ cut_apply_of_notMem (Set.notMem_empty k) Ω), inner_zero_right]
  have hnorm : ∑ i ∈ Finset.range (K + 1), (g i * ‖v i‖) ^ 2 = ‖ψ‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, sum_inner, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum, Finset.sum_eq_single_of_mem i hi fun j _ hj ↦ by
      rw [inner_smul_left, inner_smul_right, horth i j (Ne.symm hj), mul_zero, mul_zero],
      inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal, mul_pow]
    change _ = ((g i : ℂ) * ((g i : ℂ) * (‖v i‖ : ℂ) ^ 2)).re
    rw [show (g i : ℂ) * ((g i : ℂ) * (‖v i‖ : ℂ) ^ 2) = ((g i ^ 2 * ‖v i‖ ^ 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re]
  have hterm (p) : (⟪ψ, T p ψ⟫_ℂ).re - (⟪χ, T p Ω⟫_ℂ).re ≤
      if e ∈ S p then τ * s * ‖ψ‖ ^ 2 else 0 := by
    rw [hexp]
    split_ifs with he
    · rw [← hnorm]
      exact re_inner_sub_le_of_mem (hT.isSelfAdjoint p) (hT.norm_le p) e (hT.raises p e) hs hg K Ω
    · refine le_of_eq (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_)
      by_cases hij : i = j
      · rw [hij]; ring
      · have h1 : T p (v j) = cut (L j) (T p Ω) := (cut_apply_comm_of_apply_eq_zero (fun x y h ↦ by
          change min (f (x e)) K = j ↔ min (f (y e)) K = j
          rw [by_contra fun hne ↦ h (hT.apply_eq_zero p ⟨e, he, hne⟩)]) Ω).symm
        have h2 : ⟪v i, T p (v j)⟫_ℂ = 0 := by
          rw [h1, ← inner_cut_left]
          change ⟪cut (L j) (cut (L i) Ω), _⟫_ℂ = 0
          rw [cut_cut, show L j ∩ L i = ∅ from
            Set.eq_empty_of_forall_notMem fun k hk ↦ hij (hk.2.symm.trans hk.1),
            show cut (∅ : Set (𝔼 → κ)) Ω = 0 from
              lp.ext (funext fun k ↦ cut_apply_of_notMem (Set.notMem_empty k) Ω), inner_zero_left]
        rw [h2, Complex.zero_re, mul_zero]
  have hsum : (⟪ψ, (∑ p, T p) ψ⟫_ℂ).re - (⟪χ, (∑ p, T p) Ω⟫_ℂ).re ≤ 3 / 16 * Δ * ‖ψ‖ ^ 2 := by
    rw [_root_.sum_apply, _root_.sum_apply, inner_sum, inner_sum, Complex.re_sum, Complex.re_sum,
      ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_sum fun p _ ↦ hterm p).trans ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h1 : ((Finset.univ.filter fun p ↦ e ∈ S p).card : ℝ) ≤ n := by
      exact_mod_cast hT.card_le e
    have h2 : 0 ≤ τ * s * ‖ψ‖ ^ 2 := by positivity
    calc _ ≤ (n : ℝ) * (τ * s * ‖ψ‖ ^ 2) := mul_le_mul_of_nonneg_right h1 h2
      _ = n * τ * s * ‖ψ‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ht (sq_nonneg _)
  -- the part in `W`
  have h1 : 3 / 4 * ‖ψ‖ ≤ ‖W.starProjection ψ‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right hδ (sq_nonneg ‖ψ‖)
    have h3 : Δ * (9 / 16 * ‖ψ‖ ^ 2) ≤ Δ * ‖W.starProjection ψ‖ ^ 2 := by nlinarith
    have h4 := le_of_mul_le_mul_left h3 hΔ
    rw [mul_pow]
    linarith
  have h2 : ‖W.starProjection ψ‖ ≤ g m + 1 / 2 * ‖ψ‖ := by
    rcases eq_or_ne (W.starProjection ψ) 0 with h0 | h0
    · rw [h0, norm_zero]
      exact add_nonneg (hg0 m).le (by positivity)
    obtain ⟨w, hwW, hw1, hwψ⟩ := exists_norm_starProjection_eq h0
    rw [hwψ]
    set U : Set (𝔼 → κ) := {k | m < f (k e)} with hU
    have h3 : ψ = cut Uᶜ ψ + cut U ψ := by rw [← sub_cut_apply]; abel
    have h4 : ‖cut U w‖ ≤ 1 / 2 := le_of_sq_le_sq ((hm w hwW hw1).trans (by norm_num)) (by norm_num)
    have h5 : ‖cut Uᶜ ψ‖ ≤ g m := by
      have h6 := norm_le_mul_of_forall_norm_le (a := cut Uᶜ ψ) (b := Ω) (hg0 m).le fun k ↦ by
        by_cases hk : k ∈ Uᶜ
        · rw [cut_apply_of_mem hk, hψ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg0 _).le]
          have hk' : f (k e) ≤ m := not_lt.1 hk
          exact mul_le_mul_of_nonneg_right (hgmono ((min_le_left _ _).trans hk')) (norm_nonneg _)
        · rw [cut_apply_of_notMem hk, norm_zero]
          exact mul_nonneg (hg0 m).le (norm_nonneg _)
      rwa [hΩ, mul_one] at h6
    conv_lhs => rw [h3]
    rw [inner_add_right, ← inner_cut_left U]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_inner_le_norm _ _).trans ?_
      rwa [hw1, one_mul]
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))
  have h3 : ‖ψ‖ ≤ 4 * g m := by linarith
  -- the weight above `M`
  have h4 : ‖cut {k : 𝔼 → κ | M < f (k e)} Ω‖ ≤ (g M)⁻¹ * ‖ψ‖ :=
    norm_le_mul_of_forall_norm_le (inv_nonneg.2 (hg0 M).le) fun k ↦ by
      by_cases hk : M < f (k e)
      · rw [cut_apply_of_mem (show k ∈ {k : 𝔼 → κ | M < f (k e)} from hk), hψ, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (hg0 _).le, ← mul_assoc]
        refine le_mul_of_one_le_left (norm_nonneg _) ?_
        rw [inv_mul_eq_div, one_le_div (hg0 M)]
        exact hgmono (by omega)
      · rw [cut_apply_of_notMem (show k ∉ {k : 𝔼 → κ | M < f (k e)} from hk), norm_zero]
        exact mul_nonneg (inv_nonneg.2 (hg0 M).le) (norm_nonneg _)
  have h5 : ‖cut {k : 𝔼 → κ | M < f (k e)} Ω‖ ≤ 4 * Real.exp (-(t / 2 * (M - m))) := by
    calc _ ≤ (g M)⁻¹ * (4 * g m) := h4.trans (by have := hg0 M; gcongr)
      _ = 4 * (Real.exp (-(t / 2 * M)) * Real.exp (t / 2 * m)) := by
          rw [hgdef, ← Real.exp_neg]; ring
      _ = _ := by rw [← Real.exp_add]; ring_nf
  calc _ ≤ (4 * Real.exp (-(t / 2 * (M - m)))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    _ = _ := by rw [mul_pow, ← Real.exp_natCast_mul]; push_cast; ring_nf

/-- **The height of a site is concentrated, given a gap for the functions of the heights.** For all
bounds `τ`, `n` and every `Δ > 0` there is a rate `t > 0` with the following property. Let
`H = Σ_e u_e(k_e) + Σ_p T_p` on `ℓ²(𝔼 → κ)` with a local interaction with these bounds, let `Ω` be a
normalized vector with `H Ω = E₀ Ω`, and let `H` have the gap `Δ` on the functions of the heights
times `Ω` (`LGT.LocalCutoff.HasHeightGap`). If the height of the site `e` exceeds `m` with
probability at most `1/4` in `Ω`, then it exceeds `M` with probability at most `16 e^{-t (M - m)}`.

The rate depends neither on the lattice, nor on the energies `u_e`, nor on `m`. **The bound `m` is a
hypothesis**; a gap does not say where the height is concentrated. -/
theorem exists_norm_cut_height_sq_le {τ Δ : ℝ} (hτ : 0 ≤ τ) (n : ℕ) (hΔ : 0 < Δ) :
    ∃ t : ℝ, 0 < t ∧ ∀ {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype P]
      {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {f : κ → ℕ}
      {d : (𝔼 → κ) → ℝ} {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ}, IsLocalInteraction T S f τ n →
      (∀ M, {l | f l ≤ M}.Finite) → ‖Ω‖ = 1 →
      (∀ k, (d k : ℂ) * Ω k + (∑ p, T p) Ω k = E₀ * Ω k) →
      HasHeightGap f d (∑ p, T p) Ω E₀ Δ →
      ∀ (e : 𝔼) (m : ℕ), ‖cut {k : 𝔼 → κ | m < f (k e)} Ω‖ ^ 2 ≤ 1 / 4 → ∀ M : ℕ,
        ‖cut {k : 𝔼 → κ | M < f (k e)} Ω‖ ^ 2 ≤ 16 * Real.exp (-(t * (M - m))) := by
  obtain ⟨t, ht, H⟩ := exists_norm_cut_height_sq_le_of_gapAbove hτ n hΔ
  refine ⟨t, ht, ?_⟩
  intro 𝔼 κ P _ _ _ T S f d Ω E₀ hT hfin hΩ heig hgap e m hm M
  refine H (W := Submodule.span ℂ {Ω}) (δ := 0) hT.isHeightInteraction hfin hΩ heig (by positivity)
    (fun F y hy hF ↦ ?_) e m (fun w hw hw1 ↦ ?_) M
  · have h1 := hgap F y hy hF
    rwa [Submodule.starProjection_unit_singleton ℂ hΩ, norm_smul, hΩ, mul_one, zero_mul, add_zero]
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [norm_smul, hΩ, mul_one] at hw1
    rwa [map_smul, norm_smul, hw1, one_mul]

omit [Fintype 𝔼] [DecidableEq 𝔼] in
/-- **Markov's inequality** for a function `w ≥ 0` of the state of the site `e`: if its mean is at
most `ε`, the states with `w ≥ 4 ε` have a probability of at most `1/4`. -/
theorem norm_cut_sq_le_of_mean_energy {w : κ → ℝ} {Ω : ConfigL2 𝔼 κ} {ε : ℝ}
    (hε : 0 < ε) (hw : ∀ l, 0 ≤ w l) (e : 𝔼) (hsum : Summable fun k ↦ w (k e) * ‖Ω k‖ ^ 2)
    (hmean : ∑' k, w (k e) * ‖Ω k‖ ^ 2 ≤ ε) {B : Set κ}
    (hB : ∀ l ∈ B, 4 * ε ≤ w l) :
    ‖cut {k : 𝔼 → κ | k e ∈ B} Ω‖ ^ 2 ≤ 1 / 4 := by
  have h1 : 4 * ε * ‖cut {k : 𝔼 → κ | k e ∈ B} Ω‖ ^ 2 ≤ ε := by
    refine le_trans ?_ hmean
    rw [← tsum_norm_sq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun k ↦ ?_) ((summable_norm_sq _).mul_left _) hsum
    by_cases hk : k e ∈ B
    · rw [cut_apply_of_mem (show k ∈ {k : 𝔼 → κ | k e ∈ B} from hk)]
      exact mul_le_mul_of_nonneg_right (hB _ hk) (sq_nonneg _)
    · rw [cut_apply_of_notMem (show k ∉ {k : 𝔼 → κ | k e ∈ B} from hk), norm_zero]
      have := mul_nonneg (hw (k e)) (sq_nonneg ‖Ω k‖)
      simpa using this
  nlinarith

omit [Fintype 𝔼] [DecidableEq 𝔼] in
/-- **A bound of the mean energy of a site bounds where its height is concentrated**: if
`⟨u_e⟩ ≤ ε` and `u_e ≥ 4 ε > 0` on the heights above `m`, then the height exceeds `m` with
probability at most `1/4`. -/
theorem norm_cut_height_sq_le_of_mean_energy {f : κ → ℕ} {w : κ → ℝ} {Ω : ConfigL2 𝔼 κ} {ε : ℝ}
    (hε : 0 < ε) (hw : ∀ l, 0 ≤ w l) (e : 𝔼) (hsum : Summable fun k ↦ w (k e) * ‖Ω k‖ ^ 2)
    (hmean : ∑' k, w (k e) * ‖Ω k‖ ^ 2 ≤ ε) {m : ℕ} (hm : ∀ l, m < f l → 4 * ε ≤ w l) :
    ‖cut {k : 𝔼 → κ | m < f (k e)} Ω‖ ^ 2 ≤ 1 / 4 :=
  norm_cut_sq_le_of_mean_energy hε hw e hsum hmean (B := {l | m < f l}) hm

end Concentration

end LocalCutoff

end LGT

end
