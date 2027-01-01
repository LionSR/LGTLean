/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.Norm.MatrixToEuclidean
import LGTLean.Net.LocalIntertwiner
import LGTLean.Net.LocalOperatorEntropy
import TNLean.PEPS.AreaLaw.AreaLawExplicitConstant
import QICLean.Analysis.FunctionalCalculus.ModularExpectation

/-!
# The area law for several vacua that a local observable distinguishes

Let `H` be a Hamiltonian of finite range on a finite region of the plane, with `q` states at every
site, and let `W` be a space of low states: `W` is spanned by the orthonormal vectors `v_1, …, v_k`
and invariant under `H`, the energies on `W` lie in `[E₀, E₀ + δ]`, and the energy of the vectors
orthogonal to `W` is at least `E₀ + Δ` (`LGT.IsGappedVacua`). Let `A` be an observable on a ball of
radius `ℓ`, `‖A‖ ≤ 1`, that is diagonal between the `v_i`, with values at mutual distance at least
`ε`, for example an order parameter.

**The theorem** (`LGT.exists_regionEntropy_le_of_orderParameter`). There are `δ₀ > 0` and `C`,
functions of the bounds of the interaction, `Δ`, `k`, `ℓ` and `ε`, such that for `δ ≤ δ₀` **every
unit vector `φ` of `W` satisfies `S(R; φ) ≤ C (|∂R| + 1)`** for every set `R` of sites. The
splitting `δ` of the vacua need not go to zero with the size of the region. The summand `1` is
needed when the region of the plane is not connected, since then `|∂R|` may be zero while the vacua
are superposed.

**The gap above `W` and the observable are hypotheses.**

*Proof.* The filtered observable `Ã` maps `W` to `W`. So `H_j = H + (4 Δ/ε²) (Ã_l - m_j)²`, with a
local approximation `Ã_l` of `Ã`, has a unique ground state `χ_j` near `v_j`, with a gap `Δ/2`
(`LGT.IsGappedVacua.exists_groundState_penalty`). The area law for a unique ground state,
`TNLean.PEPS.AreaLaw.uniformAreaLaw_closed`, applies to `χ_j`. The filtered intertwiner `K_j` of `H`
and `H_j` is nearly local, so that `K_j χ_j` satisfies the area law as well
(`LGT.LocalOperatorEntropy.weighted_sum_le`), and these vectors span `W`.

The file mentions no gauge theory and belongs in TNLean.
-/

open Matrix SpectralFilter ManyBody
open scoped InnerProductSpace ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace OrderParameter

variable {Λ : Finset (ℤ × ℤ)} {q R : ℕ}

/-! ### An interaction with one more term -/

open Classical in
/-- **An interaction with one more term** `B` on the set `S` of sites. -/
def addTerm (h : PlaneInteraction Λ q R) (R' : ℕ) {S : Finset ↥Λ}
    {B : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ} (hB : B ∈ supportedOperators (fun _ ↦ Fin q) S) :
    PlaneInteraction Λ q R' where
  term X := (if hX : IsAdmissibleSupport Λ R X.val then h.term ⟨X.val, hX⟩ else 0) +
    if X.val = S then B else 0
  mem X := by
    refine add_mem ?_ ?_
    · split_ifs with hX
      · exact h.mem ⟨X.val, hX⟩
      · exact zero_mem _
    · split_ifs with hX
      · rw [hX]
        exact hB
      · exact zero_mem _

theorem isAdmissibleSupport_mono {R R' : ℕ} (hR : R ≤ R') {S : Finset ↥Λ}
    (hS : IsAdmissibleSupport Λ R S) : IsAdmissibleSupport Λ R' S :=
  ⟨hS.1, fun x hx y hy ↦ (hS.2 x hx y hy).imp fun _ hp ↦ hp.trans hR⟩

theorem hamiltonian_addTerm (h : PlaneInteraction Λ q R) {R' : ℕ} (hR : R ≤ R') {S : Finset ↥Λ}
    (hS : IsAdmissibleSupport Λ R' S) {B : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ}
    (hB : B ∈ supportedOperators (fun _ ↦ Fin q) S) :
    (addTerm h R' hB).hamiltonian = h.hamiltonian + B := by
  classical
  change ∑ X : AdmissibleSupport Λ R',
    ((if hX : IsAdmissibleSupport Λ R X.val then h.term ⟨X.val, hX⟩ else 0) +
    if X.val = S then B else 0) = ∑ X, h.term X + B
  rw [Finset.sum_add_distrib]
  congr 1
  · refine (Fintype.sum_of_injective (fun X : AdmissibleSupport Λ R ↦
      (⟨X.val, isAdmissibleSupport_mono hR X.property⟩ : AdmissibleSupport Λ R'))
      (fun X Y hXY ↦ Subtype.ext (congrArg
        (fun Z : AdmissibleSupport Λ R' ↦ Z.val) hXY)) _ _ (fun X hX ↦ ?_) fun X ↦ ?_).symm
    · rw [dite_eq_right]
      exact fun h1 ↦ absurd ⟨⟨X.val, h1⟩, rfl⟩ hX
    · rw [dite_eq_left X.property]
  · rw [Fintype.sum_eq_single (⟨S, hS⟩ : AdmissibleSupport Λ R') fun X hX ↦
      ite_eq_right fun h1 ↦ hX (Subtype.ext h1)]
    exact ite_eq_left rfl

theorem isHermitian_addTerm {h : PlaneInteraction Λ q R} (hh : ∀ X, (h.term X).IsHermitian)
    (R' : ℕ) {S : Finset ↥Λ} {B : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ}
    (hB : B ∈ supportedOperators (fun _ ↦ Fin q) S) (hBh : B.IsHermitian)
    (X : AdmissibleSupport Λ R') : ((addTerm h R' hB).term X).IsHermitian := by
  classical
  refine IsHermitian.add ?_ ?_
  · split_ifs with hX
    · exact hh _
    · exact isHermitian_zero
  · split_ifs
    · exact hBh
    · exact isHermitian_zero

theorem norm_addTerm_le {h : PlaneInteraction Λ q R} {J b : ℝ} (hJ : 0 ≤ J) (hb0 : 0 ≤ b)
    (hhJ : ∀ X, ‖h.term X‖ ≤ J) (R' : ℕ) {S : Finset ↥Λ}
    {B : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ} (hB : B ∈ supportedOperators (fun _ ↦ Fin q) S)
    (hb : ‖B‖ ≤ b) (X : AdmissibleSupport Λ R') : ‖(addTerm h R' hB).term X‖ ≤ J + b := by
  classical
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · split_ifs with hX
    · exact hhJ _
    · rwa [norm_zero]
  · split_ifs
    · exact hb
    · rwa [norm_zero]

theorem isAdmissibleSupport_graphBall (a : ↥Λ) {l R' : ℕ} (hR : 2 * l ≤ R') :
    IsAdmissibleSupport Λ R' (graphBall (planeDomainGraph Λ) a l) := by
  refine ⟨⟨a, by simp [mem_graphBall]⟩, fun x hx y hy ↦
    (exists_walk_length_le_iff_edist_le Λ R' x y).2 ?_⟩
  rw [mem_graphBall] at hx hy
  refine (SimpleGraph.edist_triangle (v := a)).trans ?_
  rw [SimpleGraph.edist_comm]
  refine (add_le_add hx hy).trans ?_
  exact_mod_cast (by omega : l + l ≤ R')

/-! ### The entropy of the image of a ground state -/

/-- The bounds of the pieces of a nearly local operator. -/
def pieceBound (L C c α : ℝ) : ℕ → ℝ
  | 0 => L + 1
  | r + 1 => 2 * (C + 1) * Real.exp (-c * (r : ℝ) ^ α)

theorem pieceBound_pos {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (c α : ℝ) (r : ℕ) :
    0 < pieceBound L C c α r := by
  cases r <;> simp only [pieceBound] <;> positivity

theorem pieceBound_le {L C c α : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (hc : 0 ≤ c) (r : ℕ) :
    pieceBound L C c α r ≤ L + 2 * C + 2 := by
  cases r with
  | zero => simp only [pieceBound]; linarith
  | succ r =>
    have h1 : Real.exp (-c * (r : ℝ) ^ α) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 ≤ (r : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg r) _
      nlinarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (C + 1))
    simp only [pieceBound]
    linarith

theorem summable_pieceBound (L C : ℝ) {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Summable fun r : ℕ ↦ ((r : ℝ) + 2) ^ 4 * pieceBound L C c α r := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_nonneg_of_le (f := fun r : ℕ ↦ 2 * |C + 1| * 3 ^ 4 *
    ((1 + (r : ℝ)) ^ 4 * Real.exp (-c * (r : ℝ) ^ α))) (g := fun r : ℕ ↦
      |((r + 1 : ℕ) + 2 : ℝ) ^ 4 * pieceBound L C c α (r + 1)|)
    (fun r ↦ abs_nonneg _) (fun r ↦ ?_)
    ((Real.summable_nat_pow_mul_exp_neg_mul_rpow 4 hc hα).mul_left _) |>.of_abs
  simp only [pieceBound]
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_two,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((r + 1 : ℕ) + 2 : ℝ) ^ 4)]
  have h1 : ((r + 1 : ℕ) + 2 : ℝ) ^ 4 ≤ (3 * (1 + (r : ℝ))) ^ 4 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 4
    push_cast
    linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  calc _ ≤ (3 * (1 + (r : ℝ))) ^ 4 * (2 * |C + 1| * Real.exp (-c * (r : ℝ) ^ α)) := by gcongr
    _ = _ := by ring

/-- **The entropy after an operator that is nearly local about a site `a`**: if `‖K‖ ≤ L` and `K` is
within `C e^{-c l^α}` of its expectation onto the ball of radius `l`, for all `l`, then
`S(R; K χ) ≤ b T (S(R; χ) + 4 log q) + 2 T + (b T)²` with `b = L + 2 C + 2` and
`T = ∑_r (r + 2)⁴ d_r`. -/
theorem weighted_apply_le (hq : 1 ≤ q) {K : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ} {L C c α : ℝ}
    (hL : ‖K‖ ≤ L) (hC : 0 ≤ C) (hc : 0 < c) (hα : 0 < α) (a : ↥Λ)
    (hK : ∀ l : ℕ, ‖K - regionExpectation (graphBall (planeDomainGraph Λ) a l) K‖ ≤
      C * Real.exp (-(c * (l : ℝ) ^ α))) (R : Finset ↥Λ)
    {χ : EuclideanSpace ℂ (↥Λ → Fin q)} (hχ : ‖χ‖ = 1) :
    let b := L + 2 * C + 2
    let T := ∑' r : ℕ, ((r : ℝ) + 2) ^ 4 * pieceBound L C c α r
    LocalOperatorEntropy.weighted (toEuclideanLin K χ) R ≤
      b * T * (regionEntropy χ R + 4 * Real.log q) + (2 * T + (b * T) ^ 2) := by
  intro b T
  have : NeZero q := ⟨by omega⟩
  have hL0 : 0 ≤ L := (norm_nonneg _).trans hL
  set ball := graphBall (planeDomainGraph Λ) a with hball
  -- the balls are constant for large radii, so `K` acts on one of them
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition
    (⟨ball, graphBall_mono _ a⟩ : ℕ →o Finset ↥Λ)
  have hKN : regionExpectation (ball N) K = K := by
    have h1 : ∀ l : ℕ, ‖K - regionExpectation (ball N) K‖ ≤ C * Real.exp (-(c * (l : ℝ) ^ α)) :=
      fun l ↦ by
        have h2 : ball N = ball (max N l) := hN _ (le_max_left _ _)
        rw [h2]
        refine (hK _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hC)
        refine mul_le_mul_of_nonneg_left ?_ hc.le
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast le_max_right N l) hα.le
    have h2 : Filter.Tendsto (fun l : ℕ ↦ C * Real.exp (-(c * (l : ℝ) ^ α))) Filter.atTop
        (nhds 0) := by
      have h3 : Filter.Tendsto (fun l : ℕ ↦ c * (l : ℝ) ^ α) Filter.atTop Filter.atTop :=
        ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h3).const_mul C
    have h3 := ge_of_tendsto' h2 h1
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h3)).symm
  set D : ℕ → Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ := fun r ↦ match r with
    | 0 => regionExpectation (ball 0) K
    | r + 1 => regionExpectation (ball (r + 1)) K - regionExpectation (ball r) K with hD
  have hDsum : ∀ N, ∑ r ∈ Finset.range (N + 1), D r = regionExpectation (ball N) K := fun N ↦ by
    induction N with
    | zero => simp [hD]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp [hD]
  have hDsupp : ∀ r, D r ∈ supportedOperators (fun _ : ↥Λ ↦ Fin q) (ball r) := fun r ↦ by
    cases r with
    | zero => exact regionExpectation_mem_supportedOperators _ _
    | succ r =>
      exact sub_mem (regionExpectation_mem_supportedOperators _ _) (supportedOperators_mono
        (graphBall_mono _ a (Nat.le_succ r)) (regionExpectation_mem_supportedOperators _ _))
  have hDn : ∀ r, ‖D r‖ ≤ pieceBound L C c α r := fun r ↦ by
    cases r with
    | zero =>
      have h1 := norm_regionExpectation_le (D := ball 0) K
      simp only [hD, pieceBound]
      linarith
    | succ r =>
      have h1 := hK (r + 1)
      have h2 := hK r
      have h3 : Real.exp (-(c * ((r + 1 : ℕ) : ℝ) ^ α)) ≤ Real.exp (-(c * (r : ℝ) ^ α)) := by
        refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hc.le))
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_succ r) hα.le
      have h4 := mul_le_mul_of_nonneg_left h3 hC
      have h5 : D (r + 1) = (K - regionExpectation (ball r) K) -
          (K - regionExpectation (ball (r + 1)) K) := by
        simp only [hD]
        abel
      rw [h5]
      refine (norm_sub_le _ _).trans ?_
      simp only [pieceBound, neg_mul]
      have h6 := Real.exp_pos (-(c * (r : ℝ) ^ α))
      linarith
  have hsum := summable_pieceBound L C hc hα
  have h1 := LocalOperatorEntropy.weighted_sum_le hq R (N := N + 1)
    (fun r ↦ card_graphBall_planeDomainGraph_le a r) hDsupp
    (fun r ↦ pieceBound_pos hL0 hC c α r) hDn (fun r ↦ pieceBound_le hL0 hC hc.le r)
    (hsum.sum_le_tsum _ fun r _ ↦ by have := pieceBound_pos hL0 hC c α r; positivity) hχ
  rwa [hDsum, hKN] at h1

/-! ### One vacuum -/

/-- The bound of the penalty term. -/
def penaltyBound (Δ ε : ℝ) : ℝ := 4 * Δ / ε ^ 2 * (filterL1 1 (Δ / 2) + 1) ^ 2

/-- The constant in the entropy of the image of a ground state, for a penalty on a ball of radius
`l`. -/
def vacuumConst (q R l : ℕ) (J Δ ε : ℝ) : ℝ :=
  let C := filterLocalityConst 1 (Δ / 2)
    (LocalIntertwiner.relativePrefactor R l (penaltyBound Δ ε)) (1 / 4)
  let c := filterLocalityRate 1 (Δ / 2) (LocalIntertwiner.velocity R l J + 1) (1 / 4)
  let b := filterL1 1 (Δ / 2) + 2 * C + 2
  let T := ∑' r : ℕ, ((r : ℝ) + 2) ^ 4 *
    pieceBound (filterL1 1 (Δ / 2)) C c (kernelExponent 1) r
  b * T * (TNLean.PEPS.AreaLaw.uniformAreaLawConstantClosed q (max R (2 * l))
    (J + penaltyBound Δ ε) (Δ / 2) + 4 * Real.log q) + (2 * T + (b * T) ^ 2)

set_option maxRecDepth 4096

/-- **Near every vacuum there is a vector of `W` with an area law.** The hypotheses on the numbers
are: the filter is within `κ` of one up to `δ` and within `κ'` of one up to `max δ (2 θ Δ)`, and the
filtered observable is within `θ ε / 4` of its expectation onto the ball of radius `l`. -/
theorem exists_vector_near_vacuum (hq : 1 ≤ q) {J Δ ε : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) (hε : 0 < ε)
    {k ℓ l : ℕ} {θ κ κ' : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 1 / 512) (hκ0 : 0 ≤ κ) (hκ0' : 0 ≤ κ')
    (hκθ : κ * k ^ 2 ≤ θ * ε / 4)
    (hl : filterLocalityConst 1 (Δ / 2) (LocalIntertwiner.prefactor R ℓ) (1 / 2) *
      Real.exp (-(filterLocalityRate 1 (Δ / 2) (LocalIntertwiner.velocity R ℓ J) (1 / 2) *
        (l : ℝ) ^ kernelExponent 1)) ≤ θ * ε / 4)
    (h : PlaneInteraction Λ q R) (hh : ∀ X, (h.term X).IsHermitian)
    (hhJ : ∀ X, ‖h.term X‖ ≤ J) {v : Fin k → EuclideanSpace ℂ (↥Λ → Fin q)} {E₀ δ : ℝ}
    (hv : IsGappedVacua h.hamiltonian v E₀ δ Δ) (hδθ : δ ≤ θ * Δ) (hδΔ : δ ≤ Δ / 2)
    (hκ : ∀ ω, |ω| ≤ δ → |spectralCutoff 1 (Δ / 2) ω - 1| ≤ κ)
    (hκ' : ∀ ω, |ω| ≤ max δ (2 * θ * Δ) → |spectralCutoff 1 (Δ / 2) ω - 1| ≤ κ')
    {A : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ} {S : Finset ↥Λ} {a : ↥Λ}
    (hS : ∀ x ∈ S, (planeDomainGraph Λ).edist a x ≤ ℓ)
    (hAS : A ∈ supportedOperators (fun _ ↦ Fin q) S) (hA : A.IsHermitian) (hA1 : ‖A‖ ≤ 1)
    {m : Fin k → ℝ}
    (hdiag : ∀ i j, ⟪v i, toEuclideanLin A (v j)⟫_ℂ = if i = j then (m j : ℂ) else 0)
    (hsep : ∀ i j, i ≠ j → ε ≤ |m i - m j|) (j : Fin k) :
    ∃ u ∈ Submodule.span ℂ (Set.range v), ‖u - v j‖ ≤ κ' + √(8 * θ) ∧ ∀ D : Finset ↥Λ,
      LocalOperatorEntropy.weighted u D ≤ vacuumConst q R l J Δ ε *
        ((edgeBoundary (planeDomainGraph Λ) D).card + 1) := by
  have : NeZero q := ⟨by omega⟩
  set s := Δ / 2 with hs
  have hs0 : 0 < s := half_pos hΔ
  have hlt : δ < Δ := by linarith
  have hsΔ : s ≤ Δ - δ := by linarith
  set H := h.hamiltonian with hH
  have hHh : H.IsHermitian := Interaction.isHermitian_hamiltonian hh
  set F := filterIntegral 1 s H A with hF
  set ball := graphBall (planeDomainGraph Λ) a l with hball
  set X := regionExpectation ball F with hX
  have hXh : X.IsHermitian :=
    isHermitian_regionExpectation (isHermitian_filterIntegral 1 s hHh hA)
  have hXs : X ∈ supportedOperators (fun _ : ↥Λ ↦ Fin q) ball :=
    regionExpectation_mem_supportedOperators _ _
  have hL1 := filterL1_nonneg 1 s
  have hFn : ‖F‖ ≤ filterL1 1 s := (norm_filterIntegral_le le_rfl hs0 hHh A).trans
    (mul_le_of_le_one_right hL1 hA1)
  have hXn : ‖X‖ ≤ filterL1 1 s := (norm_regionExpectation_le _).trans hFn
  have hη : ‖F - X‖ ≤ θ * ε / 4 := by
    refine (LocalIntertwiner.norm_filterIntegral_sub_le hq hJ h hh hhJ hS hAS le_rfl hs0 l).trans
      ((mul_le_of_le_one_right ?_ hA1).trans hl)
    exact mul_nonneg (filterLocalityConst_nonneg 1 hs0 (LocalIntertwiner.prefactor_nonneg R ℓ) _)
      (Real.exp_pos _).le
  have hθ1 : κ * Fintype.card (Fin k) ^ 2 + θ * ε / 4 ≤ θ * ε / 2 := by
    rw [Fintype.card_fin]
    linarith
  -- the ground state of the Hamiltonian with the penalty
  obtain ⟨χ, E', hχ, hMh, hχE, hE₀, hE', hgap, hgs, hov⟩ :=
    hv.exists_groundState_penalty hΔ le_rfl hs0 hsΔ hκ hκ0 hA hA1 hdiag hε hsep hXh hη
      (by linarith) hθ1 hδθ j
  set B : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ :=
    ((4 * Δ / ε ^ 2 : ℝ) : ℂ) • ((X - (m j : ℂ) • 1) * (X - (m j : ℂ) • 1)) with hB
  have hYs : X - (m j : ℂ) • 1 ∈ supportedOperators (fun _ : ↥Λ ↦ Fin q) ball :=
    sub_mem hXs ((supportedOperators (fun _ : ↥Λ ↦ Fin q) ball).smul_mem (one_mem _) _)
  have hBs : B ∈ supportedOperators (fun _ : ↥Λ ↦ Fin q) ball :=
    (supportedOperators (fun _ : ↥Λ ↦ Fin q) ball).smul_mem (mul_mem hYs hYs) _
  have hBh : B.IsHermitian := by
    have h1 := hMh.sub hHh
    rwa [add_sub_cancel_left] at h1
  have hv1 : ∀ i, ‖v i‖ = 1 := hv.orthonormal.1
  have hm1 : |m j| ≤ 1 := by
    have h1 := hdiag j j
    rw [ite_eq_left rfl] at h1
    have h2 : ‖((m j : ℝ) : ℂ)‖ ≤ 1 := by
      rw [← h1]
      refine (norm_inner_le_norm _ _).trans ?_
      have h3 := Matrix.norm_toEuclideanLin_apply_le A (v j)
      rw [hv1, mul_one] at h3
      rw [hv1, one_mul]
      exact h3.trans hA1
    rwa [Complex.norm_real, Real.norm_eq_abs] at h2
  have hb0 : 0 ≤ penaltyBound Δ ε := by unfold penaltyBound; positivity
  have hBn : ‖B‖ ≤ penaltyBound Δ ε := by
    have h1 : ‖X - (m j : ℂ) • (1 : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ)‖ ≤
        filterL1 1 s + 1 := by
      refine (norm_sub_le _ _).trans (add_le_add hXn ((norm_smul_one_le _).trans ?_))
      rwa [Complex.norm_real, Real.norm_eq_abs]
    rw [hB, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), penaltyBound]
    refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (by positivity)
    refine (mul_le_mul h1 h1 (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← hs, sq]
  -- its area law
  have hadm : IsAdmissibleSupport Λ (max R (2 * l)) ball :=
    isAdmissibleSupport_graphBall a (le_max_right _ _)
  have hham := hamiltonian_addTerm h (le_max_left R (2 * l)) hadm hBs
  have harea : ∀ D : Finset ↥Λ, regionEntropy χ D ≤
      TNLean.PEPS.AreaLaw.uniformAreaLawConstantClosed q (max R (2 * l))
        (J + penaltyBound Δ ε) (Δ / 2) * (edgeBoundary (planeDomainGraph Λ) D).card := by
    refine (TNLean.PEPS.AreaLaw.uniformAreaLaw_closed q (max R (2 * l)) hq
      (add_nonneg hJ hb0) (half_pos hΔ)).2 Λ (addTerm h _ hBs) (isHermitian_addTerm hh _ hBs hBh)
      (norm_addTerm_le hJ hb0 hhJ _ hBs hBn) E' χ hχ ?_ ?_
    · rw [hham]
      exact hgap
    · rw [hham]
      exact hgs
  have hC₁ := (TNLean.PEPS.AreaLaw.uniformAreaLaw_closed q (max R (2 * l)) hq
      (add_nonneg hJ hb0) (half_pos hΔ)).1
  -- the phase of the ground state
  obtain ⟨c, hc, hcv⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ ‖c • χ - v j‖ ≤ √(8 * θ) := by
    set z := ⟪χ, v j⟫_ℂ with hz
    have hz1 : ‖z‖ ≤ 1 := by
      refine (norm_inner_le_norm _ _).trans ?_
      rw [hχ, hv1, one_mul]
    have hz0 : 0 < ‖z‖ := by
      by_contra! h0
      have h1 : ‖z‖ = 0 := le_antisymm h0 (norm_nonneg _)
      rw [h1] at hov
      linarith
    refine ⟨z / ‖z‖, ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, norm_norm, div_self hz0.ne']
    · refine Real.le_sqrt_of_sq_le ?_
      have h1 : (⟪(z / ‖z‖) • χ, v j⟫_ℂ).re = ‖z‖ := by
        rw [inner_smul_left, ← hz, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
          Complex.conj_mul', sq, mul_div_assoc,
          div_self (Complex.ofReal_ne_zero.2 hz0.ne'), mul_one, Complex.ofReal_re]
      have h2 : ‖(z / ‖z‖) • χ‖ = 1 := by
        rw [norm_smul, norm_div, Complex.norm_real, norm_norm, div_self hz0.ne', hχ, one_mul]
      have h3 := norm_sub_sq (𝕜 := ℂ) ((z / ‖z‖) • χ) (v j)
      rw [h2, hv1] at h3
      have h4 : RCLike.re ⟪(z / ‖z‖) • χ, v j⟫_ℂ = ‖z‖ := h1
      rw [h4] at h3
      rw [h3]
      nlinarith
  -- the image in `W`
  set K := filteredIntertwiner 1 s H (H + B) with hK
  have hcχ : toEuclideanLin (H + B) (c • χ) = (E' : ℂ) • c • χ := by
    rw [map_smul, hχE, smul_comm]
  have hE'2 : E' ≤ E₀ + Δ - s := by nlinarith
  refine ⟨toEuclideanLin K (c • χ), hv.filteredIntertwiner_mem hlt le_rfl hs0 hMh hcχ hE'2, ?_,
    fun D ↦ ?_⟩
  · have h1 := hv.norm_filteredIntertwiner_sub_le hlt le_rfl hs0 hMh hcχ hE'2 hκ0'
      (fun ω h1 h2 ↦ hκ' ω (abs_le.2 ⟨?_, ?_⟩)) (Submodule.subset_span (Set.mem_range_self j))
    · rw [norm_smul, hc, hχ, one_mul, mul_one] at h1
      linarith
    · linarith [le_max_right δ (2 * θ * Δ)]
    · linarith [le_max_left δ (2 * θ * Δ)]
  · rw [map_smul, LocalOperatorEntropy.weighted_smul, hc, one_pow, one_mul]
    set CK := filterLocalityConst 1 s
      (LocalIntertwiner.relativePrefactor R l (penaltyBound Δ ε)) (1 / 4) with hCK
    set cK := filterLocalityRate 1 s (LocalIntertwiner.velocity R l J + 1) (1 / 4) with hcK
    have hCK0 : 0 ≤ CK := filterLocalityConst_nonneg 1 hs0
      (LocalIntertwiner.relativePrefactor_nonneg R l hb0) _
    have hcK0 : 0 < cK := filterLocalityRate_pos le_rfl hs0
      (add_pos (LocalIntertwiner.velocity_pos R l J) one_pos) (by norm_num)
    have h1 := weighted_apply_le hq (norm_filteredIntertwiner_le le_rfl hs0 hHh hMh) hCK0 hcK0
      (kernelExponent_pos le_rfl) a (LocalIntertwiner.norm_filteredIntertwiner_sub_le hq hJ h hh
        hhJ (fun x hx ↦ mem_graphBall.1 hx) hBs hBh hBn le_rfl hs0) D hχ
    refine h1.trans ?_
    have hT : 0 ≤ ∑' r : ℕ, ((r : ℝ) + 2) ^ 4 *
        pieceBound (filterL1 1 s) CK cK (kernelExponent 1) r := tsum_nonneg fun r ↦ by
      have := pieceBound_pos hL1 hCK0 cK (kernelExponent 1) r
      positivity
    simp only [vacuumConst]
    rw [← hs, ← hCK, ← hcK]
    set T := ∑' r : ℕ, ((r : ℝ) + 2) ^ 4 *
      pieceBound (filterL1 1 s) CK cK (kernelExponent 1) r
    set b := filterL1 1 s + 2 * CK + 2
    have hb : 0 ≤ b := by positivity
    set n : ℝ := ((edgeBoundary (planeDomainGraph Λ) D).card : ℝ) with hn
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
    have h2 := harea D
    set C₁ := TNLean.PEPS.AreaLaw.uniformAreaLawConstantClosed q (max R (2 * l))
      (J + penaltyBound Δ ε) s
    have h3 : regionEntropy χ D + 4 * Real.log q ≤ (C₁ + 4 * Real.log q) * (n + 1) := by
      have h4 : 0 ≤ Real.log q * n := mul_nonneg hlog hn0
      have h5 : regionEntropy χ D ≤ C₁ * n := h2
      have h6 : 0 ≤ C₁ := hC₁
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hb hT)
    have h5 : 2 * T + (b * T) ^ 2 ≤ (2 * T + (b * T) ^ 2) * (n + 1) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith

theorem vacuumConst_nonneg (hq : 1 ≤ q) (l : ℕ) {J Δ ε : ℝ} (hJ : 0 ≤ J) (hΔ : 0 < Δ) :
    0 ≤ vacuumConst q R l J Δ ε := by
  have hb0 : 0 ≤ penaltyBound Δ ε := by unfold penaltyBound; positivity
  have hs0 := half_pos hΔ
  have hL1 := filterL1_nonneg 1 (Δ / 2)
  have hC := filterLocalityConst_nonneg 1 hs0
    (LocalIntertwiner.relativePrefactor_nonneg R l hb0) (1 / 4)
  have hC₁ := (TNLean.PEPS.AreaLaw.uniformAreaLaw_closed q (max R (2 * l)) hq
      (add_nonneg hJ hb0) hs0).1
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hT : 0 ≤ ∑' r : ℕ, ((r : ℝ) + 2) ^ 4 * pieceBound (filterL1 1 (Δ / 2))
      (filterLocalityConst 1 (Δ / 2)
        (LocalIntertwiner.relativePrefactor R l (penaltyBound Δ ε)) (1 / 4))
      (filterLocalityRate 1 (Δ / 2) (LocalIntertwiner.velocity R l J + 1) (1 / 4))
      (kernelExponent 1) r := tsum_nonneg fun r ↦ by
    have := pieceBound_pos hL1 hC (filterLocalityRate 1 (Δ / 2)
      (LocalIntertwiner.velocity R l J + 1) (1 / 4)) (kernelExponent 1) r
    positivity
  simp only [vacuumConst]
  positivity

/-- A number up to which the filter is within `κ` of one. -/
theorem exists_abs_spectralCutoff_sub_one_le {s κ : ℝ} (hs : 0 < s) (hκ : 0 < κ) :
    ∃ ω₀ : ℝ, 0 < ω₀ ∧ ∀ ω, |ω| ≤ ω₀ → |spectralCutoff 1 s ω - 1| ≤ κ := by
  have h1 := (continuous_spectralCutoff le_rfl hs (p := 1)).tendsto 0
  rw [spectralCutoff_zero 1 hs] at h1
  obtain ⟨r, hr, h2⟩ := Metric.tendsto_nhds_nhds.1 h1 κ hκ
  refine ⟨r / 2, half_pos hr, fun ω hω ↦ ?_⟩
  have h3 := h2 (x := ω) (by rw [Real.dist_eq, sub_zero]; linarith)
  rw [Real.dist_eq] at h3
  exact h3.le

end OrderParameter

open OrderParameter

/-- **The area law for several nearly degenerate vacua that a local observable distinguishes.** For
a number `q` of states at a site, a range `R`, a radius `ℓ`, a number `k` of vacua, a bound `J` of
the terms, a gap `Δ > 0` and a separation `ε > 0` there are `C ≥ 0` and `δ₀ > 0` with the following
property. Let `H` be a Hamiltonian of range `R` with terms of norm at most `J` on any finite region
`Λ` of the plane. Let `v_1, …, v_k` be orthonormal vectors whose span `W` is invariant under `H`,
with energies in `[E₀, E₀ + δ]` on `W`, `δ ≤ δ₀`, and at least `E₀ + Δ` on the orthogonal
complement. Let `A` be a Hermitian operator on sites within distance `ℓ` of a site `a`, `‖A‖ ≤ 1`,
with `⟨v_i, A v_j⟩ = m_j δ_{ij}` and `|m_i - m_j| ≥ ε` for `i ≠ j`.

Then every unit vector `φ` of `W` satisfies `S(D; φ) ≤ C (|∂D| + 1)` for every set `D` of sites.

`C` and `δ₀` do not depend on the region `Λ`. **The gap above `W` and the observable `A` are
hypotheses.** -/
theorem exists_regionEntropy_le_of_orderParameter {q : ℕ} (hq : 1 ≤ q) (R ℓ k : ℕ) {J Δ ε : ℝ}
    (hJ : 0 ≤ J) (hΔ : 0 < Δ) (hε : 0 < ε) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∀ {Λ : Finset (ℤ × ℤ)} (h : PlaneInteraction Λ q R),
      (∀ X, (h.term X).IsHermitian) → (∀ X, ‖h.term X‖ ≤ J) →
      ∀ {v : Fin k → EuclideanSpace ℂ (↥Λ → Fin q)} {E₀ δ : ℝ}, δ ≤ δ₀ →
      IsGappedVacua h.hamiltonian v E₀ δ Δ →
      ∀ {A : Matrix (↥Λ → Fin q) (↥Λ → Fin q) ℂ} {S : Finset ↥Λ} {a : ↥Λ} {m : Fin k → ℝ},
      (∀ x ∈ S, (planeDomainGraph Λ).edist a x ≤ ℓ) →
      A ∈ supportedOperators (fun _ ↦ Fin q) S → A.IsHermitian → ‖A‖ ≤ 1 →
      (∀ i j, ⟪v i, toEuclideanLin A (v j)⟫_ℂ = if i = j then (m j : ℂ) else 0) →
      (∀ i j, i ≠ j → ε ≤ |m i - m j|) →
      ∀ φ ∈ Submodule.span ℂ (Set.range v), ‖φ‖ = 1 → ∀ D : Finset ↥Λ,
        regionEntropy φ D ≤ C * ((edgeBoundary (planeDomainGraph Λ) D).card + 1) := by
  have hs0 := half_pos hΔ
  -- the choice of the numbers
  set κ' : ℝ := 1 / (8 * (k + 1)) with hκ'
  have hκ0' : 0 < κ' := by positivity
  obtain ⟨ω₂, hω₂, hω₂'⟩ := exists_abs_spectralCutoff_sub_one_le hs0 hκ0'
  set θ : ℝ := min (1 / (512 * (k + 1))) (ω₂ / (2 * Δ)) with hθdef
  have hθ0 : 0 < θ := lt_min (by positivity) (by positivity)
  have hθ1 : θ ≤ 1 / (512 * (k + 1)) := min_le_left _ _
  have hθ2 : 2 * θ * Δ ≤ ω₂ := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right (1 / (512 * ((k : ℝ) + 1))) (ω₂ / (2 * Δ)))
      (by positivity : 0 ≤ 2 * Δ)
    rw [div_mul_cancel₀ _ (by positivity)] at h1
    linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hθ3 : θ ≤ 1 / 512 := hθ1.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  set κ : ℝ := θ * ε / (4 * (k + 1) ^ 2) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκθ : κ * k ^ 2 ≤ θ * ε / 4 := by
    have h1 : (k : ℝ) ^ 2 ≤ (k + 1) ^ 2 := by gcongr; linarith
    calc κ * k ^ 2 ≤ κ * (k + 1) ^ 2 := by gcongr
      _ = θ * ε / 4 := by rw [hκ]; field_simp
  obtain ⟨ω₁, hω₁, hω₁'⟩ := exists_abs_spectralCutoff_sub_one_le hs0 hκ0
  obtain ⟨l, hl⟩ : ∃ l : ℕ,
      filterLocalityConst 1 (Δ / 2) (LocalIntertwiner.prefactor R ℓ) (1 / 2) *
      Real.exp (-(filterLocalityRate 1 (Δ / 2) (LocalIntertwiner.velocity R ℓ J) (1 / 2) *
        (l : ℝ) ^ kernelExponent 1)) ≤ θ * ε / 4 := by
    have hc := filterLocalityRate_pos (p := 1) le_rfl hs0 (LocalIntertwiner.velocity_pos R ℓ J)
      one_half_pos
    have h1 : Filter.Tendsto (fun l : ℕ ↦
        filterLocalityRate 1 (Δ / 2) (LocalIntertwiner.velocity R ℓ J) (1 / 2) *
          (l : ℝ) ^ kernelExponent 1) Filter.atTop Filter.atTop :=
      ((tendsto_rpow_atTop (kernelExponent_pos le_rfl)).comp
        tendsto_natCast_atTop_atTop).const_mul_atTop hc
    have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul
      (filterLocalityConst 1 (Δ / 2) (LocalIntertwiner.prefactor R ℓ) (1 / 2))
    rw [mul_zero] at h2
    exact (h2.eventually_le_const (by positivity : 0 < θ * ε / 4)).exists
  set Y := vacuumConst q R l J Δ ε with hY
  have hY0 : 0 ≤ Y := vacuumConst_nonneg hq l hJ hΔ
  have hklog : 0 ≤ (k : ℝ) * Real.log k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hk))
  refine ⟨16 * (k * Y + k * Real.log k), min (min ω₁ ω₂) (min (θ * Δ) (Δ / 2)), by positivity,
    by positivity, ?_⟩
  intro Λ h hh hhJ v E₀ δ hδ hv A S a m hS hAS hA hA1 hdiag hsep φ hφ hφ1 D
  have hδ1 : δ ≤ ω₁ := hδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ2 : δ ≤ ω₂ := hδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ3 : δ ≤ θ * Δ := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ4 : δ ≤ Δ / 2 := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hne : Nonempty (Fin k) := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hφ
    rw [hφ, norm_zero] at hφ1
    exact zero_ne_one hφ1
  -- the vectors near the vacua
  choose u huW huv hu using exists_vector_near_vacuum hq hJ hΔ hε hθ0 hθ3 hκ0.le hκ0'.le hκθ hl h
    hh hhJ hv hδ3 hδ4 (fun ω hω ↦ hω₁' ω (hω.trans hδ1))
    (fun ω hω ↦ hω₂' ω (hω.trans (max_le hδ2 hθ2))) hS hAS hA hA1 hdiag hsep
  have hσ : (κ' + √(8 * θ)) ^ 2 ≤ 1 / (16 * (k + 1)) := by
    have h1 : √(8 * θ) ^ 2 = 8 * θ := Real.sq_sqrt (by positivity)
    have h2 : κ' ^ 2 ≤ 1 / (64 * (k + 1)) := by
      rw [hκ', div_pow, one_pow]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith only [hk1, sq_nonneg ((k : ℝ) + 1 - 1)]
    have h3 : 8 * θ ≤ 1 / (64 * (k + 1)) := by
      calc 8 * θ ≤ 8 * (1 / (512 * (k + 1))) := by gcongr
        _ = _ := by field_simp; norm_num
    have h4 : (1 : ℝ) / (16 * (k + 1)) = 4 * (1 / (64 * (k + 1))) := by field_simp; norm_num
    rw [h4]
    nlinarith only [h1, h2, h3, sq_nonneg (κ' - √(8 * θ))]
  have hσk : Fintype.card (Fin k) * (κ' + √(8 * θ)) ^ 2 ≤ 1 / 4 := by
    rw [Fintype.card_fin]
    calc (k : ℝ) * (κ' + √(8 * θ)) ^ 2 ≤ (k + 1) * (1 / (16 * (k + 1))) := by gcongr; linarith
      _ ≤ 1 / 4 := by
        rw [show ((k : ℝ) + 1) * (1 / (16 * (k + 1))) = 1 / 16 by field_simp]
        norm_num
  obtain ⟨z, hz, rfl⟩ := exists_eq_sum_smul hv.orthonormal huW huv hσk hφ hφ1
  have hσ1 : κ' + √(8 * θ) ≤ 1 := by
    have h1 : (1 : ℝ) / (16 * (k + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    exact (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 (hσ.trans h1)
  have hun : ∀ j, ‖u j‖ ≤ 2 := fun j ↦ by
    have h1 := norm_add_le (u j - v j) (v j)
    rw [sub_add_cancel, hv.orthonormal.1 j] at h1
    linarith [huv j]
  -- the superposition
  set n : ℝ := ((edgeBoundary (planeDomainGraph Λ) D).card : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have h1 := SiteEntropy.weightedEntropy_sum_smul_le (z := fun j ↦ z j / 2)
    (by
      have h2 : ∀ j, ‖z j / 2‖ ^ 2 = ‖z j‖ ^ 2 / 4 := fun j ↦ by
        rw [norm_div, div_pow]
        norm_num
      simp only [h2, ← Finset.sum_div]
      linarith)
    (fun j ↦ cutMatrix (X := fun _ : ↥Λ ↦ Fin q) D (WithLp.ofLp (((1 / 2 : ℝ) : ℂ) • u j)))
    fun j ↦ by
      rw [LocalOperatorEntropy.trace_cutMatrix, Complex.ofReal_re, norm_smul, Complex.norm_real]
      norm_num
      nlinarith only [hun j, norm_nonneg (u j)]
  have h2 : (∑ j, (z j / 2) • cutMatrix (X := fun _ : ↥Λ ↦ Fin q) D
      (WithLp.ofLp (((1 / 2 : ℝ) : ℂ) • u j))) =
      cutMatrix D (WithLp.ofLp (((1 / 4 : ℝ) : ℂ) • ∑ j, z j • u j)) := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.smul_apply, cutMatrix_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  rw [h2, Fintype.card_fin] at h1
  change LocalOperatorEntropy.weighted (((1 / 4 : ℝ) : ℂ) • ∑ j, z j • u j) D ≤
    ∑ j, LocalOperatorEntropy.weighted (((1 / 2 : ℝ) : ℂ) • u j) D + _ at h1
  simp only [LocalOperatorEntropy.weighted_smul, Complex.norm_real] at h1
  rw [LocalOperatorEntropy.weighted_of_norm_eq_one hφ1] at h1
  have h3 : ∑ j, ‖(1 / 2 : ℝ)‖ ^ 2 * LocalOperatorEntropy.weighted (u j) D ≤
      k * (Y * (n + 1)) := by
    calc _ ≤ ∑ _j : Fin k, Y * (n + 1) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h4 := hu j D
          have h5 : 0 ≤ Y * (n + 1) := by positivity
          norm_num
          linarith
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h4 : ‖(1 / 4 : ℝ)‖ ^ 2 = 1 / 16 := by norm_num
  rw [h4] at h1
  have h5 : (k : ℝ) * Real.log k ≤ k * Real.log k * (n + 1) :=
    le_mul_of_one_le_right hklog (by linarith)
  linarith

end LGT

end
