/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.Norm.MatrixToEuclidean
import LGTLean.Net.InvariantFilter.Optimum
import QICLean.ManyBody.Entropy.Filter.BufferDiscount
import QICLean.Entropy.VonNeumann.EntropySubadditivity
import QICLean.Analysis.FunctionalCalculus.ModularExpectation

/-!
# The entropy of a region from the norms of nested invariant filters

QICLean bounds from below the largest norm of `K_{m-1} ⋯ K_0 Ω`, for filters `K_j` on `X ∪ T_j`, by
`-2 log B ≤ S(X) + ∑ a_j S(T_j)` (`Entropy.neg_two_mul_log_le_entropy`, a step of Lemma 3.2 of the
area-law manuscript). The trial filters are `|u⟩⟨u| ⊗ M_j`, with `u` an eigenvector of the state on
`X`. For the filters that are invariant under an on-site symmetry this is not allowed, since
`|u⟩⟨u|` is not invariant.

Here the projection `|u⟩⟨u|` is replaced by an invariant projection `p` of rank `d` on an eigenspace
of the state on `X`. The normalized filter is `(p/d)^{a_j/2} ⊗ M_j`. For a resolution of the
identity by such projections `p_i`, of ranks `d_i` and with eigenvalues `λ_i`, the entropy of the
weights `λ_i d_i` is `S(X) - ∑ λ_i d_i log d_i`, and the result is, for `∑ a_j = 2`,

`-2 log B ≤ S(X) + ∑ a_j S(T_j) + ∑ λ_i d_i log d_i`

(`Entropy.neg_two_mul_log_le_entropy_of_pins`). So the symmetry costs the mean of `log d`
(`Entropy.HasInvariantPins`). For a commutative symmetry one can take `d_i = 1`. For a gauge theory
with a nonabelian group, `d` is the dimension of the representation of the gauge transformations at
the boundary of `X`.

The filters `M_j` are functions of the state of `p_i Ω` on `T_j`, which is invariant. The bound for
them follows from the three-lines lemma as in QICLean; the unitary matrices that occur there are
products of imaginary powers of the `M_j`, hence invariant.

The statements mention no gauge theory and belong in QICLean.

## References

* OpenAI, *A two-dimensional area law from a global spectral gap*, September 24, 2026, Lemma 3.2, as
  formalized in QICLean. The manuscript was not consulted for this file; the number is that recorded
  in QICLean. The pins of higher rank are the library's own.
-/

open Complex Matrix ManyBody Filter Topology
open scoped InnerProductSpace ComplexOrder Kronecker Matrix.Norms.L2Operator
open ManyBody (regionUnionEquiv)

noncomputable section

namespace Entropy

variable {V : Type*} [Fintype V] [DecidableEq V] {n : V → ℕ}
  {G : OnsiteSymmetry fun v ↦ Fin (n v)}

/-! ### The three-lines bound -/

section Power

variable {T : ℕ → Finset V}
  {W : ∀ j, Matrix (RegionConfig (fun v ↦ Fin (n v)) (T j))
    (RegionConfig (fun v ↦ Fin (n v)) (T j)) ℂ}
  {l : ∀ j, RegionConfig (fun v ↦ Fin (n v)) (T j) → ℝ}

theorem isInvariant_specPow (hW : ∀ j, (W j)ᴴ * W j = 1)
    (hG : ∀ j, G.IsInvariant (T j) (W j * diagonal (fun x ↦ (l j x : ℂ)) * (W j)ᴴ)) (j : ℕ)
    (z : ℂ) : G.IsInvariant (T j) (specPow (W j) (l j) z) :=
  isInvariant_conj_diagonal (hW j) (hG j) (hG j) fun i i' h _ ↦ by rw [h]

/-- The matrix on `T j` of a nested product of imaginary powers is invariant. -/
theorem commute_chainPow (hW : ∀ j, (W j)ᴴ * W j = 1)
    (hG : ∀ j, G.IsInvariant (T j) (W j * diagonal (fun x ↦ (l j x : ℂ)) * (W j)ᴴ)) (z : ℂ)
    {u : Matrix (∀ v, Fin (n v)) (∀ v, Fin (n v)) ℂ} (hu : u ∈ G.carrier) :
    ∀ k, Commute u (chainPow T W l k z)
  | 0 => by rw [chainPow_zero_length]; exact Commute.one_right u
  | k + 1 => by
    rw [chainPow_succ]
    exact (isInvariant_specPow hW hG k z u hu).mul_right (commute_chainPow hW hG z hu k)

/-- **Moving the imaginary powers to the left**, `Entropy.chainPow_one_add` for invariant filters:
the unitary matrices `V_j` are invariant. -/
theorem chainPow_one_add_invariant (σ₀ : ∀ v, Fin (n v)) (hT : ∀ i j, i ≤ j → T i ⊆ T j)
    (hW : ∀ j, (W j)ᴴ * W j = 1) (hW' : ∀ j, W j * (W j)ᴴ = 1) (hl : ∀ j x, 0 < l j x)
    (hG : ∀ j, G.IsInvariant (T j) (W j * diagonal (fun x ↦ (l j x : ℂ)) * (W j)ᴴ)) (y : ℝ) :
    ∃ Mc : ∀ j, Matrix (RegionConfig (fun v ↦ Fin (n v)) (T j))
        (RegionConfig (fun v ↦ Fin (n v)) (T j)) ℂ,
      (∀ j, ∃ Vj : Matrix (RegionConfig (fun v ↦ Fin (n v)) (T j))
          (RegionConfig (fun v ↦ Fin (n v)) (T j)) ℂ, Vjᴴ * Vj = 1 ∧ G.IsInvariant (T j) Vj ∧
        Mc j = Vjᴴ * (W j * diagonal (fun x ↦ (l j x : ℂ)) * (W j)ᴴ) * Vj) ∧
      ∀ k, chainPow T W l k (1 + y * I) =
        chainPow T W l k (y * I) * liftProd (chainList T (fun i : Fin k ↦ Mc i) fun _ ↦ True) := by
  have hsupp : ∀ j, IsSupportedOn (chainPow T W l j (y * I)) (T j) := fun j ↦ by
    refine isSupportedOn_liftProd σ₀ fun q hq ↦ ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
    exact hT i j i.isLt.le
  choose Vt hVt using fun j ↦ exists_eq_place_of_mem_supportedOperators (hsupp j)
  have hVu : ∀ j, (Vt j)ᴴ * Vt j = 1 := fun j ↦ by
    have : ∀ v, Nonempty (Fin (n v)) := fun v ↦ ⟨σ₀ v⟩
    refine place_injective (T j) ?_
    rw [place_mul, place_conjTranspose, ← hVt, place_one,
      chainPow_conjTranspose_mul_self hW hW' y j]
  refine ⟨fun j ↦ (Vt j)ᴴ * (W j * diagonal (fun x ↦ (l j x : ℂ)) * (W j)ᴴ) * Vt j,
    fun j ↦ ⟨Vt j, hVu j, fun u hu ↦ hVt j ▸ commute_chainPow hW hG _ hu j, rfl⟩, fun k ↦ ?_⟩
  induction k with
  | zero => simp [chainPow_zero_length, chainList]
  | succ k ih =>
    set Mk := W k * diagonal (fun x ↦ (l k x : ℂ)) * (W k)ᴴ
    set Q := liftProd (chainList T (fun i : Fin k ↦ (Vt i)ᴴ *
      (W i * diagonal (fun x ↦ (l i x : ℂ)) * (W i)ᴴ) * Vt i) fun _ ↦ True)
    have hMc : place (T k) ((Vt k)ᴴ * Mk * Vt k) =
        (chainPow T W l k (y * I))ᴴ * place (T k) Mk * chainPow T W l k (y * I) := by
      rw [place_mul, place_mul, place_conjTranspose, ← hVt]
    have hsp : specPow (W k) (l k) (1 + y * I) = specPow (W k) (l k) (y * I) * Mk := by
      rw [add_comm, specPow_add (hW k), specPow_one (W k) (hl k)]
    have hu := chainPow_mul_conjTranspose_self (T := T) (l := l) hW hW' y k
    rw [chainPow_succ, ih, chainPow_succ, liftProd_chainList_succ]
    change place (T k) (specPow (W k) (l k) (1 + y * I)) * (chainPow T W l k (y * I) * Q) =
      place (T k) (specPow (W k) (l k) (y * I)) * chainPow T W l k (y * I) *
        (place (T k) ((Vt k)ᴴ * Mk * Vt k) * Q)
    rw [hMc, hsp, place_mul]
    calc place (T k) (specPow (W k) (l k) (y * I)) * place (T k) Mk *
          (chainPow T W l k (y * I) * Q)
        = place (T k) (specPow (W k) (l k) (y * I)) *
          (chainPow T W l k (y * I) * (chainPow T W l k (y * I))ᴴ) * place (T k) Mk *
          (chainPow T W l k (y * I) * Q) := by rw [hu, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- **The three-lines bound for invariant filters**, `Entropy.norm_toEuclideanLin_chainPow_le_rpow`
with the bound `B` assumed for the conjugates by invariant unitary matrices only. -/
theorem norm_toEuclideanLin_chainPow_le_rpow_invariant (σ₀ : ∀ v, Fin (n v))
    (hT : ∀ i j, i ≤ j → T i ⊆ T j) (hW : ∀ j, (W j)ᴴ * W j = 1)
    (hW' : ∀ j, W j * (W j)ᴴ = 1) (hl : ∀ j x, 0 < l j x)
    (hG : ∀ j, G.IsInvariant (T j) (W j * diagonal (fun x ↦ (l j x : ℂ)) * (W j)ᴴ)) (k : ℕ)
    {ξ : EuclideanSpace ℂ (∀ v, Fin (n v))} (hξ : ‖ξ‖ = 1) {B : ℝ}
    (hB : ∀ M : ∀ j, Matrix (RegionConfig (fun v ↦ Fin (n v)) (T j))
        (RegionConfig (fun v ↦ Fin (n v)) (T j)) ℂ,
      (∀ j, ∃ Vj : Matrix (RegionConfig (fun v ↦ Fin (n v)) (T j))
          (RegionConfig (fun v ↦ Fin (n v)) (T j)) ℂ, Vjᴴ * Vj = 1 ∧ G.IsInvariant (T j) Vj ∧
        M j = Vjᴴ * (W j * diagonal (fun x ↦ (l j x : ℂ)) * (W j)ᴴ) * Vj) →
      ‖toEuclideanLin (liftProd (chainList T (fun i : Fin k ↦ M i) fun _ ↦ True)) ξ‖ ≤ B)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ‖toEuclideanLin (chainPow T W l k x) ξ‖ ≤ B ^ x := by
  set f : ℂ → EuclideanSpace ℂ (∀ v, Fin (n v)) := fun z ↦ toEuclideanLin (chainPow T W l k z) ξ
  have hf : Differentiable ℂ f := (applyCLM ξ).differentiable.comp (differentiable_chainPow k)
  have hbdd : BddAbove ((norm ∘ f) '' HadamardThreeLines.verticalClosedStrip 0 1) := by
    refine ⟨∏ i ∈ Finset.range k, Real.exp ‖fun x ↦ Real.log (l i x)‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [HadamardThreeLines.verticalClosedStrip, Set.mem_preimage, Set.mem_Icc] at hz
    refine (Matrix.norm_toEuclideanLin_apply_le _ _).trans ?_
    rw [hξ, mul_one]
    exact norm_chainPow_le hW k hz.1 hz.2
  have h0 : ∀ z ∈ re ⁻¹' {0}, ‖f z‖ ≤ 1 := by
    intro z hz
    have hz' : z = (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [show z.re = 0 from hz]
    simp only [f]
    rw [hz', norm_toEuclideanLin_of_conjTranspose_mul_self
      (chainPow_conjTranspose_mul_self hW hW' z.im k), hξ]
  have h1 : ∀ z ∈ re ⁻¹' {1}, ‖f z‖ ≤ B := by
    intro z hz
    have hz' : z = 1 + (z.im : ℂ) * I := by
      apply Complex.ext <;> simp [show z.re = 1 from hz]
    obtain ⟨Mc, hMc, heq⟩ := chainPow_one_add_invariant σ₀ hT hW hW' hl hG z.im
    simp only [f]
    rw [hz', heq k, toEuclideanLin_mul_apply, norm_toEuclideanLin_of_conjTranspose_mul_self
      (chainPow_conjTranspose_mul_self hW hW' z.im k)]
    exact hB Mc hMc
  have hmem : (x : ℂ) ∈ HadamardThreeLines.verticalClosedStrip 0 1 := by
    simp [HadamardThreeLines.verticalClosedStrip, hx0, hx1]
  simpa using HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' f hmem
    hf.diffContOnCl hbdd h0 h1

/-- **The derivative of the three-lines bound**, `Entropy.sum_re_inner_log_le` for invariant
filters. -/
theorem sum_re_inner_log_le_invariant (σ₀ : ∀ v, Fin (n v)) (hT : ∀ i j, i ≤ j → T i ⊆ T j)
    (hW : ∀ j, (W j)ᴴ * W j = 1) (hW' : ∀ j, W j * (W j)ᴴ = 1) (hl : ∀ j x, 0 < l j x)
    (hG : ∀ j, G.IsInvariant (T j) (W j * diagonal (fun x ↦ (l j x : ℂ)) * (W j)ᴴ)) (k : ℕ)
    {ξ : EuclideanSpace ℂ (∀ v, Fin (n v))} (hξ : ‖ξ‖ = 1) {B : ℝ} (hB0 : 0 < B)
    (hB : ∀ M : ∀ j, Matrix (RegionConfig (fun v ↦ Fin (n v)) (T j))
        (RegionConfig (fun v ↦ Fin (n v)) (T j)) ℂ,
      (∀ j, ∃ Vj : Matrix (RegionConfig (fun v ↦ Fin (n v)) (T j))
          (RegionConfig (fun v ↦ Fin (n v)) (T j)) ℂ, Vjᴴ * Vj = 1 ∧ G.IsInvariant (T j) Vj ∧
        M j = Vjᴴ * (W j * diagonal (fun x ↦ (l j x : ℂ)) * (W j)ᴴ) * Vj) →
      ‖toEuclideanLin (liftProd (chainList T (fun i : Fin k ↦ M i) fun _ ↦ True)) ξ‖ ≤ B) :
    ∑ i ∈ Finset.range k, (⟪ξ, toEuclideanLin (place (T i)
      (W i * diagonal (fun x ↦ (Real.log (l i x) : ℂ)) * (W i)ᴴ)) ξ⟫_ℂ).re ≤ Real.log B := by
  set L := ∑ i ∈ Finset.range k,
    place (T i) (W i * diagonal (fun x ↦ (Real.log (l i x) : ℂ)) * (W i)ᴴ)
  -- the real part of `⟨ξ, F(x) ξ⟩` and its derivative at `0`
  have hF : HasDerivAt (fun x : ℝ ↦ (⟪ξ, toEuclideanLin (chainPow T W l k x) ξ⟫_ℂ).re)
      (⟪ξ, toEuclideanLin L ξ⟫_ℂ).re 0 := by
    have h := ((innerSL ℂ ξ).comp (applyCLM ξ)).hasFDerivAt.comp_hasDerivAt (0 : ℂ)
      (hasDerivAt_chainPow_zero (T := T) (l := l) hW' k)
    exact HasDerivAt.real_of_complex (z := 0) h
  have hF0 : toEuclideanLin (chainPow T W l k ((0 : ℝ) : ℂ)) ξ = ξ := by
    rw [Complex.ofReal_zero, chainPow_zero hW', toLpLin_one, LinearMap.id_apply]
  have he : HasDerivAt (fun x : ℝ ↦ Real.exp (x * Real.log B)) (Real.log B) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const (Real.log B)).exp
    simpa using this
  have hd := deriv_nonpos_of_le_right (hF.sub he) one_pos fun x hx ↦ by
    have h3 := norm_toEuclideanLin_chainPow_le_rpow_invariant σ₀ hT hW hW' hl hG k hξ hB hx.1.le
      hx.2.le
    rw [Real.rpow_def_of_pos hB0, mul_comm] at h3
    have h4 : (⟪ξ, toEuclideanLin (chainPow T W l k x) ξ⟫_ℂ).re ≤
        ‖toEuclideanLin (chainPow T W l k x) ξ‖ := by
      refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq ?_)
      rw [hξ, one_mul]
    have h5 : (⟪ξ, ξ⟫_ℂ).re = 1 := by
      rw [← RCLike.re_to_complex, ← @norm_sq_eq_re_inner ℂ, hξ, one_pow]
    simp only [Pi.sub_apply, hF0, h5, zero_mul, Real.exp_zero, sub_self]
    linarith
  have hsum : (⟪ξ, toEuclideanLin L ξ⟫_ℂ).re = ∑ i ∈ Finset.range k,
      (⟪ξ, toEuclideanLin (place (T i)
        (W i * diagonal (fun x ↦ (Real.log (l i x) : ℂ)) * (W i)ᴴ)) ξ⟫_ℂ).re := by
    simp only [L, map_sum, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  linarith

end Power

/-! ### The trial filters on the buffer -/

/-- **The trial filters**, `Entropy.exists_trial_filter` for an invariant vector: the filter
`((1-δ) ρ + δ/d)^{a/2}` is a function of the state `ρ` on `T`, hence invariant. -/
theorem exists_trial_filter_invariant (T : Finset V) {ξ : EuclideanSpace ℂ (∀ v, Fin (n v))}
    (hξ : ‖ξ‖ = 1) (hξG : G.IsInvariantVector ξ) {a : ℝ} (ha : 0 < a) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ (W : Matrix (RegionConfig (fun v ↦ Fin (n v)) T) (RegionConfig (fun v ↦ Fin (n v)) T) ℂ)
        (l : RegionConfig (fun v ↦ Fin (n v)) T → ℝ),
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ (∀ x, 0 < l x) ∧
      IsFeasibleFilter 0 a (W * diagonal (fun x ↦ (l x : ℂ)) * Wᴴ) ∧
      G.IsInvariant T (W * diagonal (fun x ↦ (l x : ℂ)) * Wᴴ) ∧
      a / 2 * (Real.log (1 - δ) - regionEntropy ξ T) ≤
        (⟪ξ, toEuclideanLin (place T
          (W * diagonal (fun x ↦ (Real.log (l x) : ℂ)) * Wᴴ)) ξ⟫_ℂ).re := by
  set ρ := regionState ξ T
  have hρ : ρ.IsHermitian := regionState_isHermitian T ξ
  set W : Matrix (RegionConfig (fun v ↦ Fin (n v)) T)
      (RegionConfig (fun v ↦ Fin (n v)) T) ℂ := ↑hρ.eigenvectorUnitary
  set q := hρ.eigenvalues
  have hW : Wᴴ * W = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hW' : W * Wᴴ = 1 := mul_eq_one_comm.1 hW
  have hρeq : ρ = W * diagonal (fun x ↦ (q x : ℂ)) * Wᴴ := by
    conv_lhs => rw [hρ.spectral_theorem]
    simp [W, q, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
  have hq : ∀ x, 0 ≤ q x := (regionState_posSemidef T ξ).eigenvalues_nonneg
  have hqs : ∑ x, q x = 1 :=
    sum_eigenvalues_partialTraceRight_eq_one (by rw [norm_cutVector, hξ])
      (regionState_eq_partialTraceRight_cutVector T ξ).symm hρ
  have hne : Nonempty (RegionConfig (fun v ↦ Fin (n v)) T) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hqs
  have hd : (0 : ℝ) < Fintype.card (RegionConfig (fun v ↦ Fin (n v)) T) := by
    exact_mod_cast Fintype.card_pos
  set y : RegionConfig (fun v ↦ Fin (n v)) T → ℝ := fun x ↦
      (1 - δ) * q x + δ / Fintype.card (RegionConfig (fun v ↦ Fin (n v)) T)
  have hy1 : ∀ x, (1 - δ) * q x < y x := fun x ↦ by
    have := div_pos hδ0 hd
    simp only [y]; linarith
  have hy : ∀ x, 0 < y x := fun x ↦ (mul_nonneg (by linarith) (hq x)).trans_lt (hy1 x)
  have hρG : G.IsInvariant T (W * diagonal (fun x ↦ (q x : ℂ)) * Wᴴ) := hρeq ▸ hξG.regionState T
  refine ⟨W, fun x ↦ y x ^ (a / 2), hW, hW', fun x ↦ Real.rpow_pos_of_pos (hy x) _,
    (isFeasibleFilter_floorRaise hδ1.le hW hq hqs).mono_floor (div_nonneg hδ0.le hd.le),
    isInvariant_conj_diagonal hW hρG hρG fun i j h _ ↦ by simp only [y, h], ?_⟩
  -- the expectation of the logarithm
  rw [inner_place]
  change _ ≤ ((ρ * _).trace).re
  rw [hρeq, trace_conj_diagonal_mul hW, Complex.re_sum]
  have hS : regionEntropy ξ T = ∑ x, Real.negMulLog (q x) := rfl
  have hrhs : a / 2 * (Real.log (1 - δ) - ∑ x, Real.negMulLog (q x)) =
      ∑ x, a / 2 * (q x * Real.log (1 - δ) - Real.negMulLog (q x)) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hqs, one_mul]
  rw [hS, hrhs]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [Real.log_rpow (hy x), ← Complex.ofReal_mul, Complex.ofReal_re]
  rcases (hq x).lt_or_eq with hqx | hqx
  · have hlog := Real.log_le_log (mul_pos (by linarith) hqx) (hy1 x).le
    rw [Real.log_mul (by linarith) hqx.ne'] at hlog
    rw [Real.negMulLog]
    have := mul_le_mul_of_nonneg_left hlog hqx.le
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ a / 2)]
  · rw [← hqx]
    simp

/-- **The norm of the trial filters**, `Entropy.neg_sum_le_log_of_trial` for an invariant vector
and invariant filters. -/
theorem neg_sum_le_log_of_trial_invariant (σ₀ : ∀ v, Fin (n v)) (T : ℕ → Finset V)
    (hT : ∀ i j, i ≤ j → T i ⊆ T j) {ξ : EuclideanSpace ℂ (∀ v, Fin (n v))} (hξ : ‖ξ‖ = 1)
    (hξG : G.IsInvariantVector ξ) (a : ℕ → ℝ) (ha : ∀ j, 0 < a j) (m : ℕ) {B : ℝ} (hB0 : 0 < B)
    (hB : ∀ M : ∀ j, Matrix (RegionConfig (fun v ↦ Fin (n v)) (T j))
        (RegionConfig (fun v ↦ Fin (n v)) (T j)) ℂ,
      (∀ j, IsFeasibleFilter 0 (a j) (M j)) → (∀ j, G.IsInvariant (T j) (M j)) →
      ‖toEuclideanLin (liftProd (chainList T (fun i : Fin m ↦ M i) fun _ ↦ True)) ξ‖ ≤ B) :
    -∑ j ∈ Finset.range m, a j / 2 * regionEntropy ξ (T j) ≤ Real.log B := by
  -- for each `δ ∈ (0,1)` the trial filters give the bound up to `log (1 - δ)`
  have hδ : ∀ δ, 0 < δ → δ < 1 →
      (∑ j ∈ Finset.range m, a j / 2) * Real.log (1 - δ) -
        ∑ j ∈ Finset.range m, a j / 2 * regionEntropy ξ (T j) ≤ Real.log B := by
    intro δ hδ0 hδ1
    choose W l hW hW' hl hfeas hinv hlow using fun j ↦
      exists_trial_filter_invariant (T j) hξ hξG (ha j) hδ0 hδ1
    have h := sum_re_inner_log_le_invariant (W := W) (l := l) σ₀ hT hW hW' hl hinv m hξ hB0
      fun M hM ↦ by
        refine hB M (fun j ↦ ?_) fun j ↦ ?_
        · obtain ⟨Vj, hVj, -, hMj⟩ := hM j
          have := (hfeas j).conj (V := Vjᴴ)
            (by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hVj)
          rwa [conjTranspose_conjTranspose, ← hMj] at this
        · obtain ⟨Vj, -, hVG, hMj⟩ := hM j
          rw [hMj]
          exact (hVG.conjTranspose.mul (hinv j)).mul hVG
    calc (∑ j ∈ Finset.range m, a j / 2) * Real.log (1 - δ) -
          ∑ j ∈ Finset.range m, a j / 2 * regionEntropy ξ (T j)
        = ∑ j ∈ Finset.range m, a j / 2 * (Real.log (1 - δ) - regionEntropy ξ (T j)) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ hlow j
      _ ≤ Real.log B := h
  -- let `δ ↓ 0`
  have hlim : Tendsto (fun δ : ℝ ↦ (∑ j ∈ Finset.range m, a j / 2) * Real.log (1 - δ) -
      ∑ j ∈ Finset.range m, a j / 2 * regionEntropy ξ (T j)) (𝓝[>] 0)
      (𝓝 (-∑ j ∈ Finset.range m, a j / 2 * regionEntropy ξ (T j))) := by
    have hc : ContinuousAt (fun δ : ℝ ↦ (∑ j ∈ Finset.range m, a j / 2) * Real.log (1 - δ) -
        ∑ j ∈ Finset.range m, a j / 2 * regionEntropy ξ (T j)) 0 := by
      refine ContinuousAt.sub (ContinuousAt.mul continuousAt_const ?_) continuousAt_const
      exact (Real.continuousAt_log (by norm_num)).comp (by fun_prop)
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ'
  exact hδ δ hδ'.1 hδ'.2

/-! ### Pins of higher rank -/

section Projection

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- If `ρ p = λ p` for a Hermitian `ρ`, then `f(ρ) p = f(λ) p`. -/
theorem cfc_mul_eq_smul {ρ p : Matrix m m ℂ} (hρ : ρ.IsHermitian) {lam : ℝ}
    (h : ρ * p = (lam : ℂ) • p) (f : ℝ → ℝ) : cfc f ρ * p = (f lam : ℂ) • p := by
  set U : Matrix m m ℂ := ↑hρ.eigenvectorUnitary
  set q := hρ.eigenvalues
  have hU : Uᴴ * U = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.1 hU
  have hρeq : ρ = U * diagonal (fun x ↦ (q x : ℂ)) * Uᴴ := by
    conv_lhs => rw [hρ.spectral_theorem]
    simp [U, q, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
  have h1 : diagonal (fun x ↦ (q x : ℂ)) * (Uᴴ * p) = (lam : ℂ) • (Uᴴ * p) := by
    rw [← Matrix.mul_smul, ← h, hρeq]
    calc _ = (Uᴴ * U) * (diagonal (fun x ↦ (q x : ℂ)) * (Uᴴ * p)) := by rw [hU, Matrix.one_mul]
      _ = _ := by simp only [Matrix.mul_assoc]
  have h2 : diagonal (fun x ↦ (f (q x) : ℂ)) * (Uᴴ * p) = (f lam : ℂ) • (Uᴴ * p) := by
    ext a b
    have h3 := congrFun (congrFun h1 a) b
    simp only [diagonal_mul, Matrix.smul_apply, smul_eq_mul] at h3 ⊢
    rcases mul_eq_mul_right_iff.1 h3 with h4 | h4
    · rw [Complex.ofReal_injective h4]
    · rw [h4, mul_zero, mul_zero]
  rw [hρeq, cfc_conj_diagonal hU, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_smul,
    ← Matrix.mul_assoc, hU', Matrix.one_mul]

/-- A Hermitian idempotent of trace `d` in an eigenbasis. -/
theorem exists_conj_diagonal_of_projection {p : Matrix m m ℂ} (hp : p.IsHermitian)
    (hp2 : p * p = p) {d : ℕ} (hd : p.trace = d) :
    ∃ (U : Matrix m m ℂ) (ε : m → ℝ), Uᴴ * U = 1 ∧ p = U * diagonal (fun x ↦ (ε x : ℂ)) * Uᴴ ∧
      (∀ x, ε x = 0 ∨ ε x = 1) ∧ ∑ x, ε x = d := by
  set U : Matrix m m ℂ := ↑hp.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  have hpeq : p = U * diagonal (fun x ↦ (hp.eigenvalues x : ℂ)) * Uᴴ := by
    conv_lhs => rw [hp.spectral_theorem]
    simp [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
  refine ⟨U, hp.eigenvalues, hU, hpeq, fun x ↦ ?_, ?_⟩
  · have h1 : ∀ c : m → ℂ, Uᴴ * (U * diagonal c * Uᴴ) * U = diagonal c := fun c ↦ by
      rw [show Uᴴ * (U * diagonal c * Uᴴ) * U = (Uᴴ * U) * diagonal c * (Uᴴ * U) by
        simp only [Matrix.mul_assoc], hU, Matrix.one_mul, Matrix.mul_one]
    have h2 := hp2
    rw [hpeq, conj_diagonal_mul_conj_diagonal hU] at h2
    have h3 := congrArg (fun M ↦ Uᴴ * M * U) h2
    simp only [h1] at h3
    have h4 := congrFun (diagonal_injective h3) x
    have h5 : hp.eigenvalues x * hp.eigenvalues x = hp.eigenvalues x := by exact_mod_cast h4
    rcases mul_eq_zero.1 (show hp.eigenvalues x * (hp.eigenvalues x - 1) = 0 by linarith) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · have h1 := hp.trace_eq_sum_eigenvalues
    rw [hd] at h1
    simpa using (congrArg Complex.re h1).symm

end Projection

omit [Fintype V] in
/-- **The normalized pins are feasible.** For a projection `p` of rank `d > 0` on `X` and a filter
`M` on `T` feasible at floor zero, `d^{-a/2} p ⊗ M` is feasible at floor zero on `X ∪ T`. -/
theorem isFeasibleFilter_union_projection {X T : Finset V} (hXT : Disjoint X T) {a : ℝ}
    (ha : 0 < a) {p : Matrix (RegionConfig (fun v ↦ Fin (n v)) X)
      (RegionConfig (fun v ↦ Fin (n v)) X) ℂ} (hp : p.IsHermitian) (hp2 : p * p = p) {d : ℕ}
    (hd : p.trace = d) (hd0 : 0 < d) {M : Matrix (RegionConfig (fun v ↦ Fin (n v)) T)
      (RegionConfig (fun v ↦ Fin (n v)) T) ℂ} (hM : IsFeasibleFilter 0 a M) :
    IsFeasibleFilter 0 a ((((d : ℝ) ^ (-(a / 2)) : ℝ) : ℂ) •
      reindex (regionUnionEquiv hXT).symm (regionUnionEquiv hXT).symm (p ⊗ₖ M)) := by
  obtain ⟨U, ε, hU, hpU, hε, hεs⟩ := exists_conj_diagonal_of_projection hp hp2 hd
  obtain ⟨W, z, hW, hz, hzs, rfl⟩ := hM
  have hd1 : (0 : ℝ) < d := by exact_mod_cast hd0
  have hha : a / 2 ≠ 0 := by positivity
  have hε0 : ∀ x, 0 ≤ ε x := fun x ↦ by rcases hε x with h | h <;> rw [h]; exact zero_le_one
  set e := regionUnionEquiv (β := fun v ↦ Fin (n v)) hXT
  set y : RegionConfig (fun v ↦ Fin (n v)) (X ∪ T) → ℝ := fun σ ↦ ε (e σ).1 / d * z (e σ).2
  refine ⟨reindex e.symm e.symm (U ⊗ₖ W), y, ?_, fun σ ↦ ?_, ?_, ?_⟩
  · rw [conjTranspose_reindex, reindex_apply, reindex_apply, submatrix_mul_equiv,
      conjTranspose_kronecker, ← mul_kronecker_mul, hU, hW, one_kronecker_one,
      submatrix_one_equiv]
  · exact mul_nonneg (div_nonneg (hε0 _) hd1.le) (hz _)
  · rw [← Equiv.sum_comp e.symm]
    simp only [y, Equiv.apply_symm_apply, Fintype.sum_prod_type, ← Finset.mul_sum, hzs, mul_one]
    rw [← Finset.sum_div, hεs, div_self hd1.ne']
  · have hdiag : diagonal (fun σ ↦ ((y σ ^ (a / 2) : ℝ) : ℂ)) = (((d : ℝ) ^ (-(a / 2)) : ℝ) : ℂ) •
        reindex e.symm e.symm (diagonal (fun k ↦ (ε k : ℂ)) ⊗ₖ
          diagonal (fun l ↦ ((z l ^ (a / 2) : ℝ) : ℂ))) := by
      rw [diagonal_kronecker_diagonal, reindex_apply, Equiv.symm_symm, submatrix_diagonal_equiv,
        ← diagonal_smul]
      congr 1
      funext σ
      simp only [y, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
      rcases hε (e σ).1 with h | h
      · simp [h, Real.zero_rpow hha]
      · rw [h, one_div, Real.mul_rpow (by positivity) (hz _), Real.rpow_neg hd1.le,
          Real.inv_rpow hd1.le]
        push_cast
        ring
    rw [hdiag, hpU, conjTranspose_reindex, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [reindex_apply, reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv,
      submatrix_mul_equiv, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

/-- Scalars in the factors of a nested product. -/
theorem liftProd_chainList_smul (D : ℕ → Finset V) (c : ℕ → ℂ) : ∀ {m : ℕ}
    (K : (i : Fin m) → Matrix (RegionConfig (fun v ↦ Fin (n v)) (D i))
      (RegionConfig (fun v ↦ Fin (n v)) (D i)) ℂ),
    liftProd (chainList D (fun i : Fin m ↦ c i • K i) fun _ ↦ True) =
      (∏ j ∈ Finset.range m, c j) • liftProd (chainList D K fun _ ↦ True)
  | 0, K => by simp [chainList]
  | m + 1, K => by
    rw [liftProd_chainList_succ, liftProd_chainList_succ, Finset.prod_range_succ]
    have := liftProd_chainList_smul D c fun i : Fin m ↦ K i.castSucc
    simp only [Fin.val_castSucc, Fin.val_last] at this ⊢
    rw [this, place_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

/-- **The norm of the trial filters with a projection.** For filters `p ⊗ M_j` on `X ∪ T_j`, the
nested product applied to `Ω` is at least as long as that of the `M_j` applied to `p Ω`. This is
`Entropy.norm_liftProd_trial_ge` for a projection of any rank. -/
theorem norm_liftProd_projection_ge {m : ℕ} {X : Finset V} (T : ℕ → Finset V)
    (hXT : ∀ j, Disjoint X (T j)) {p : Matrix (RegionConfig (fun v ↦ Fin (n v)) X)
      (RegionConfig (fun v ↦ Fin (n v)) X) ℂ} (hp : p.IsHermitian) (hp2 : p * p = p)
    (M : (j : Fin m) → Matrix (RegionConfig (fun v ↦ Fin (n v)) (T j))
        (RegionConfig (fun v ↦ Fin (n v)) (T j)) ℂ)
    (Ω : EuclideanSpace ℂ (∀ v, Fin (n v))) :
    ‖toEuclideanLin (liftProd (chainList T M fun _ ↦ True)) (toEuclideanLin (place X p) Ω)‖ ≤
      ‖toEuclideanLin (liftProd (chainList (fun j ↦ X ∪ T j)
        (fun j : Fin m ↦ reindex (regionUnionEquiv (hXT j)).symm (regionUnionEquiv (hXT j)).symm
          (p ⊗ₖ M j)) fun _ ↦ True)) Ω‖ := by
  set Q := place (X := fun v ↦ Fin (n v)) X p
  set idx := ((List.finRange m).filter fun _ ↦ decide True).reverse
  have hQ : Q * Q = Q := by rw [← place_mul, hp2]
  have hQh : Qᴴ = Q := by rw [← place_conjTranspose, hp.eq]
  have hcomm : ∀ B ∈ idx.map (fun j : Fin m ↦ place (T j) (M j)), Q * B = B * Q := by
    intro B hB
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hB
    exact commute_of_mem_supportedOperators_of_disjoint (place_mem_supportedOperators p)
      (place_mem_supportedOperators (M j)) (hXT j)
  have hL : liftProd (chainList (fun j ↦ X ∪ T j)
      (fun j : Fin m ↦ reindex (regionUnionEquiv (hXT j)).symm (regionUnionEquiv (hXT j)).symm
        (p ⊗ₖ M j)) fun _ ↦ True) =
      ((idx.map fun j : Fin m ↦ place (T j) (M j)).map fun B ↦ Q * B).prod := by
    simp only [liftProd, chainList, List.map_map, Function.comp_def, idx]
    congr 1
    exact List.map_congr_left fun j _ ↦ place_union_kronecker (hXT j) _ _
  have hM : liftProd (chainList T M fun _ ↦ True) =
      (idx.map fun j : Fin m ↦ place (T j) (M j)).prod := by
    simp only [liftProd, chainList, List.map_map, Function.comp_def, idx]
  calc ‖toEuclideanLin (liftProd (chainList T M fun _ ↦ True)) (toEuclideanLin Q Ω)‖
      = ‖toEuclideanLin Q (toEuclideanLin (liftProd (chainList (fun j ↦ X ∪ T j)
          (fun j : Fin m ↦ reindex (regionUnionEquiv (hXT j)).symm
            (regionUnionEquiv (hXT j)).symm (p ⊗ₖ M j)) fun _ ↦ True)) Ω)‖ := by
        rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, hL,
          mul_prod_map_mul_of_idempotent hQ hcomm, hM, mul_prod_eq_prod_mul hcomm]
    _ ≤ _ := norm_toEuclideanLin_le_of_proj hQh hQ _

/-- **Invariant pins on a region `X`**: a resolution of the identity by invariant projections `p_i`
of rank `d_i`, each on an eigenspace of the state of `Ω` on `X`, with the eigenvalue `λ_i`. -/
structure IsInvariantPins (G : OnsiteSymmetry fun v ↦ Fin (n v))
    (Ω : EuclideanSpace ℂ (∀ v, Fin (n v))) (X : Finset V) {k : ℕ}
    (p : Fin k → Matrix (RegionConfig (fun v ↦ Fin (n v)) X)
      (RegionConfig (fun v ↦ Fin (n v)) X) ℂ) (lam : Fin k → ℝ) (d : Fin k → ℕ) : Prop where
  isHermitian : ∀ i, (p i).IsHermitian
  mul_self : ∀ i, p i * p i = p i
  isInvariant : ∀ i, G.IsInvariant X (p i)
  sum_eq_one : ∑ i, p i = 1
  regionState_mul : ∀ i, regionState Ω X * p i = (lam i : ℂ) • p i
  trace_eq : ∀ i, (p i).trace = d i

/-- **The cost of the symmetry on `X` is at most `δ`**: there are invariant pins with
`∑ λ_i d_i log d_i ≤ δ`. The number `λ_i d_i` is the probability of `p_i` in the state `Ω`. -/
def HasInvariantPins (G : OnsiteSymmetry fun v ↦ Fin (n v))
    (Ω : EuclideanSpace ℂ (∀ v, Fin (n v))) (X : Finset V) (δ : ℝ) : Prop :=
  ∃ (k : ℕ) (p : Fin k → Matrix (RegionConfig (fun v ↦ Fin (n v)) X)
      (RegionConfig (fun v ↦ Fin (n v)) X) ℂ) (lam : Fin k → ℝ) (d : Fin k → ℕ),
    IsInvariantPins G Ω X p lam d ∧ ∑ i, lam i * d i * Real.log (d i) ≤ δ

theorem HasInvariantPins.mono {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))} {X : Finset V} {δ δ' : ℝ}
    (h : HasInvariantPins G Ω X δ) (hδ : δ ≤ δ') : HasInvariantPins G Ω X δ' := by
  obtain ⟨k, p, lam, d, h1, h2⟩ := h
  exact ⟨k, p, lam, d, h1, h2.trans hδ⟩

/-- Without a symmetry the eigenvectors of the state are pins, and the cost is zero. -/
theorem hasInvariantPins_trivial (Ω : EuclideanSpace ℂ (∀ v, Fin (n v))) (X : Finset V) :
    HasInvariantPins (OnsiteSymmetry.trivial _) Ω X 0 := by
  have hρ := regionState_isHermitian X Ω
  set U : Matrix (RegionConfig (fun v ↦ Fin (n v)) X)
      (RegionConfig (fun v ↦ Fin (n v)) X) ℂ := ↑hρ.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := by rw [← star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  obtain ⟨q, hρeq⟩ : ∃ q : RegionConfig (fun v ↦ Fin (n v)) X → ℝ,
      regionState Ω X = U * diagonal (fun x ↦ (q x : ℂ)) * Uᴴ := by
    refine ⟨hρ.eigenvalues, ?_⟩
    conv_lhs => rw [hρ.spectral_theorem]
    simp [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def]
  let e := (Fintype.equivFin (RegionConfig (fun v ↦ Fin (n v)) X)).symm
  refine ⟨_, fun i ↦ pinProj U (e i), fun i ↦ q (e i), fun _ ↦ 1,
    ⟨fun i ↦ pinProj_conjTranspose U _, fun i ↦ pinProj_mul_self hU _,
      fun i ↦ OnsiteSymmetry.isInvariant_trivial, ?_, fun i ↦ ?_, fun i ↦ ?_⟩, by simp⟩
  · rw [Equiv.sum_comp e fun x ↦ pinProj U x, sum_pinProj (mul_eq_one_comm.1 hU)]
  · rw [hρeq, pinProj, conj_diagonal_mul_conj_diagonal hU, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← diagonal_smul]
    congr 3
    funext x
    by_cases h : x = e i <;> simp [h]
  · rw [pinProj, trace_mul_cycle, hU, Matrix.one_mul, trace_diagonal]
    simp

namespace IsInvariantPins

variable {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))} {X : Finset V} {k : ℕ}
  {p : Fin k → Matrix (RegionConfig (fun v ↦ Fin (n v)) X)
    (RegionConfig (fun v ↦ Fin (n v)) X) ℂ} {lam : Fin k → ℝ} {d : Fin k → ℕ}

/-- The probability of a pin. -/
theorem norm_sq (h : IsInvariantPins G Ω X p lam d) (i : Fin k) :
    ‖toEuclideanLin (place X (p i)) Ω‖ ^ 2 = lam i * d i := by
  rw [norm_toEuclideanLin_sq, ← place_conjTranspose, ← place_mul, (h.isHermitian i).eq,
    h.mul_self, inner_place, h.regionState_mul, trace_smul, h.trace_eq, smul_eq_mul]
  norm_cast

/-- The entropy of `X` in terms of the pins. -/
theorem regionEntropy_eq (h : IsInvariantPins G Ω X p lam d) :
    regionEntropy Ω X = ∑ i, d i * Real.negMulLog (lam i) := by
  have h1 : regionEntropy Ω X = (cfc Real.negMulLog (regionState Ω X)).trace.re :=
    vonNeumannEntropy_eq_re_trace_cfc _ _
  rw [h1, ← Matrix.mul_one (cfc Real.negMulLog (regionState Ω X)), ← h.sum_eq_one, Finset.mul_sum,
    trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [cfc_mul_eq_smul (regionState_isHermitian X Ω) (h.regionState_mul i), trace_smul, h.trace_eq,
    smul_eq_mul, mul_comm]
  norm_cast

/-- On a region disjoint from `X`, the state is the sum of the states of the vectors `p_i Ω`. -/
theorem sum_regionState (h : IsInvariantPins G Ω X p lam d) {T : Finset V} (hXT : Disjoint X T) :
    ∑ i, regionState (toEuclideanLin (place X (p i)) Ω) T = regionState Ω T := by
  refine Matrix.ext_iff_trace_mul_right.mpr fun A ↦ ?_
  rw [Finset.sum_mul, trace_sum, ← inner_place]
  have hcomm : ∀ i, place X (p i) * place T A = place T A * place X (p i) := fun i ↦
    commute_of_mem_supportedOperators_of_disjoint (place_mem_supportedOperators (p i))
      (place_mem_supportedOperators A) hXT
  have hterm : ∀ i, (regionState (toEuclideanLin (place X (p i)) Ω) T * A).trace =
      ⟪Ω, toEuclideanLin (place T A * place X (p i)) Ω⟫_ℂ := fun i ↦ by
    rw [← inner_place, ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← place_conjTranspose, (h.isHermitian i).eq, ← toEuclideanLin_mul_apply,
      ← toEuclideanLin_mul_apply, hcomm, Matrix.mul_assoc, ← place_mul, h.mul_self]
  simp_rw [hterm]
  rw [← inner_sum, ← LinearMap.sum_apply, ← map_sum, ← Finset.mul_sum, ← place_sum, h.sum_eq_one,
    place_one, Matrix.mul_one]

end IsInvariantPins

/-- **The entropy from the norms of nested invariant filters.** Let `Ω` be an invariant unit vector,
`X` a region with invariant pins of cost `δ`, `T_0 ⊆ T_1 ⊆ ⋯` regions disjoint from `X`, and
`a_j > 0` weights of sum two. If all nested products of invariant filters on the regions `X ∪ T_j`,
feasible at floor zero, map `Ω` to a vector of norm at most `B`, then
`-2 log B ≤ S(X) + δ + ∑ a_j S(T_j)`. For the trivial symmetry this is
`Entropy.neg_two_mul_log_le_entropy`. -/
theorem neg_two_mul_log_le_entropy_of_pins (σ₀ : ∀ v, Fin (n v)) (X : Finset V) (T : ℕ → Finset V)
    (hT : ∀ i j, i ≤ j → T i ⊆ T j) (hXT : ∀ j, Disjoint X (T j)) (a : ℕ → ℝ)
    (ha : ∀ j, 0 < a j) (m : ℕ) (hmass : ∑ j ∈ Finset.range m, a j = 2)
    {Ω : EuclideanSpace ℂ (∀ v, Fin (n v))} (hΩ : ‖Ω‖ = 1) (hΩG : G.IsInvariantVector Ω) {δ : ℝ}
    (hpin : HasInvariantPins G Ω X δ) {B : ℝ} (hB0 : 0 < B)
    (hB : ∀ K : (i : Fin m) → Matrix (RegionConfig (fun v ↦ Fin (n v)) (X ∪ T i))
        (RegionConfig (fun v ↦ Fin (n v)) (X ∪ T i)) ℂ,
      (∀ j : Fin m, IsFeasibleFilter 0 (a j) (K j)) →
      (∀ j : Fin m, G.IsInvariant (X ∪ T j) (K j)) →
      ‖toEuclideanLin (liftProd (chainList (fun j ↦ X ∪ T j) K fun _ ↦ True)) Ω‖ ≤ B) :
    -2 * Real.log B ≤ regionEntropy Ω X + δ +
      ∑ j ∈ Finset.range m, a j * regionEntropy Ω (T j) := by
  obtain ⟨k, p, lam, d, hp, hδ⟩ := hpin
  set φ : Fin k → EuclideanSpace ℂ (∀ v, Fin (n v)) := fun i ↦ toEuclideanLin (place X (p i)) Ω
  have hφp : ∀ i, ‖φ i‖ ^ 2 = lam i * d i := hp.norm_sq
  set ξ : Fin k → EuclideanSpace ℂ (∀ v, Fin (n v)) := fun i ↦ ((‖φ i‖⁻¹ : ℝ) : ℂ) • φ i
  -- the bound for one pin
  have hone : ∀ i, ‖φ i‖ ^ 2 * -(∑ j ∈ Finset.range m, a j / 2 * regionEntropy (ξ i) (T j)) ≤
      ‖φ i‖ ^ 2 * Real.log B + (d i * Real.negMulLog (lam i) +
        lam i * d i * Real.log (d i)) / 2 := by
    intro i
    rcases eq_or_ne (φ i) 0 with h0 | h0
    · have h1 := hφp i
      rw [h0, norm_zero, zero_pow two_ne_zero] at h1
      rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul, zero_mul]
      rcases mul_eq_zero.1 h1.symm with h | h <;> simp [h]
    have hpos : 0 < ‖φ i‖ := norm_pos_iff.mpr h0
    have hprod : 0 < lam i * d i := hφp i ▸ pow_pos hpos 2
    have hd1 : (0 : ℝ) < d i := lt_of_le_of_ne (Nat.cast_nonneg _) fun h ↦ by
      rw [← h, mul_zero] at hprod
      exact lt_irrefl _ hprod
    have hlam : 0 < lam i := pos_of_mul_pos_left hprod hd1.le
    have hd0 : 0 < d i := by exact_mod_cast hd1
    have hξ : ‖ξ i‖ = 1 := by
      simp only [ξ]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hpos.ne']
    have hξG : G.IsInvariantVector (ξ i) := ((hp.isInvariant i).place_apply hΩG).smul _
    -- the product of the normalizations of the pins
    have hnorm : ∏ j ∈ Finset.range m, (((d i : ℝ) ^ (-(a j / 2)) : ℝ) : ℂ) =
        (((d i : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_prod, ← Real.rpow_sum_of_pos hd1, Finset.sum_neg_distrib,
        ← Finset.sum_div, hmass, div_self two_ne_zero, Real.rpow_neg_one]
    have hBi : ∀ M : ∀ j, Matrix (RegionConfig (fun v ↦ Fin (n v)) (T j))
        (RegionConfig (fun v ↦ Fin (n v)) (T j)) ℂ,
        (∀ j, IsFeasibleFilter 0 (a j) (M j)) → (∀ j, G.IsInvariant (T j) (M j)) →
        ‖toEuclideanLin (liftProd (chainList T (fun k : Fin m ↦ M k) fun _ ↦ True)) (ξ i)‖ ≤
          B * d i / ‖φ i‖ := by
      intro M hM hMG
      have htrial := norm_liftProd_projection_ge T hXT (hp.isHermitian i) (hp.mul_self i)
        (fun k : Fin m ↦ M k) Ω
      have hfeas := hB (fun j : Fin m ↦ (((d i : ℝ) ^ (-(a j / 2)) : ℝ) : ℂ) •
        reindex (regionUnionEquiv (hXT j)).symm (regionUnionEquiv (hXT j)).symm (p i ⊗ₖ M j))
        (fun j ↦ isFeasibleFilter_union_projection (hXT j) (ha j) (hp.isHermitian i)
          (hp.mul_self i) (hp.trace_eq i) hd0 (hM j)) fun j ↦ by
          refine OnsiteSymmetry.IsInvariant.smul (fun u hu ↦ ?_) _
          have h1 : place (X ∪ T j) (reindex (regionUnionEquiv (hXT j)).symm
              (regionUnionEquiv (hXT j)).symm (p i ⊗ₖ M j)) = place X (p i) * place (T j) (M j) :=
            place_union_kronecker (hXT j) _ _
          rw [h1]
          exact (hp.isInvariant i u hu).mul_right (hMG j u hu)
      rw [liftProd_chainList_smul (fun j ↦ X ∪ T j)
        (fun j ↦ (((d i : ℝ) ^ (-(a j / 2)) : ℝ) : ℂ)), hnorm, map_smul, LinearMap.smul_apply,
        norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hd1,
        inv_mul_le_iff₀ hd1] at hfeas
      have h1 := htrial.trans hfeas
      simp only [ξ, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
      rw [le_div_iff₀ hpos, mul_comm, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_comm B]
      exact h1
    have hlog := neg_sum_le_log_of_trial_invariant σ₀ T hT hξ hξG a ha m
      (div_pos (mul_pos hB0 hd1) hpos) hBi
    rw [Real.log_div (mul_pos hB0 hd1).ne' hpos.ne', Real.log_mul hB0.ne' hd1.ne'] at hlog
    have hη : 2 * Real.log ‖φ i‖ = Real.log (lam i) + Real.log (d i) := by
      rw [← Real.log_mul hlam.ne' hd1.ne', ← hφp i, Real.log_pow]
      push_cast
      ring
    have := mul_le_mul_of_nonneg_left hlog hprod.le
    rw [hφp i, Real.negMulLog]
    refine this.trans_eq ?_
    rw [show Real.log ‖φ i‖ = (Real.log (lam i) + Real.log (d i)) / 2 by linarith]
    ring
  -- concavity on each `T_j`
  have hconc : ∀ j, ∑ i, ‖φ i‖ ^ 2 * regionEntropy (ξ i) (T j) ≤ regionEntropy Ω (T j) :=
    fun j ↦ sum_norm_sq_mul_regionEntropy_le (T j) hΩ φ (hp.sum_regionState (hXT j))
  -- the probabilities sum to one
  have hps : ∑ i, ‖φ i‖ ^ 2 = 1 := by
    have h1 := congrArg Matrix.trace (congrArg (regionState Ω X * ·) hp.sum_eq_one)
    simp only [Finset.mul_sum, trace_sum, hp.regionState_mul, trace_smul, hp.trace_eq, smul_eq_mul,
      Matrix.mul_one, trace_regionState_eq_one hΩ] at h1
    simp only [hφp]
    exact_mod_cast h1
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hone i
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_add_distrib, hps,
    one_mul, ← hp.regionEntropy_eq] at hsum
  have hswap : ∑ i, ‖φ i‖ ^ 2 * -(∑ j ∈ Finset.range m, a j / 2 * regionEntropy (ξ i) (T j)) =
      -∑ j ∈ Finset.range m, a j / 2 * ∑ i, ‖φ i‖ ^ 2 * regionEntropy (ξ i) (T j) := by
    simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hswap] at hsum
  have hconc' : ∑ j ∈ Finset.range m, a j / 2 * ∑ i, ‖φ i‖ ^ 2 * regionEntropy (ξ i) (T j) ≤
      ∑ j ∈ Finset.range m, a j / 2 * regionEntropy Ω (T j) :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hconc j) (by linarith [ha j])
  have h2 : ∑ j ∈ Finset.range m, a j * regionEntropy Ω (T j) =
      2 * ∑ j ∈ Finset.range m, a j / 2 * regionEntropy Ω (T j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h2]
  linarith

end Entropy

end
