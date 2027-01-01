/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.HeightConcentration
import LGTLean.Reduction.Propagator

/-!
# The evolution raises the heights slowly

Let `H = d + ∑_p T_p` on the functions of the configurations of finitely many sites, where `d` is
any function and the terms are bounded, leave the other sites unchanged and change the height `f` of
a site by at most one (`LGT.LocalCutoff.IsHeightInteraction`). Then for `s > 0`

`‖e^{s f_e} e^{-itH} ψ‖ ≤ e^{2 n τ sinh(s) |t|} ‖e^{s f_e} ψ‖`

(`LGT.LocalCutoff.norm_exp_height_propagator_le`, with `min(f_e, K)` in place of `f_e`, for every
`K`, so that all vectors are in `ℓ²`). The on-site energies `d` do not enter, since they commute
with the heights, and neither does the number of the sites. So the probability of the heights above
`M` in `e^{-itH} ψ` stays exponentially small as long as `|t|` is less than a multiple of `M`.

*Proof.* The derivative of `‖e^{s f_e} e^{-itH} ψ‖²` is a sum over the terms that act on `e`, and
over pairs of neighboring heights `i`, `j`, with the factors `e^{2 s i} - e^{2 s j}`, of modulus
`2 sinh(s) e^{s i} e^{s j}`.

A bound of this kind for hopping amplitudes that grow with the height is in
`LGTLean/Net/Leakage/ExponentialWeight.lean`, for Hamiltonians given on finite combinations of
configurations. The form here is for the terms and the evolution of
`LGTLean/Reduction/HeightConcentration.lean`.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.UniformTrotter LGT.Propagator
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

/-! ### A weight that commutes with the diagonal part -/

section Weight

variable {X : Type*} {d : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- **Growth of a weight.** Let `G` be a bounded function and `|Im ⟨G u, G T u⟩| ≤ v ‖G u‖²` for
all `u`. Then `‖G e^{-it(d + T)} ψ‖ ≤ e^{v |t|} ‖G ψ‖`. -/
theorem norm_mulOp_propagator_le (hT : IsSelfAdjoint T) {G : X → ℝ} {C : ℝ} (hG : ∀ x, |G x| ≤ C)
    {v : ℝ} (hv : ∀ u, |(⟪mulOp G C hG u, mulOp G C hG (T u)⟫_ℂ).im| ≤ v * ‖mulOp G C hG u‖ ^ 2)
    (ψ : ℓ²(X, ℂ)) (t : ℝ) :
    ‖mulOp G C hG (propagator d hT t ψ)‖ ≤ Real.exp (v * |t|) * ‖mulOp G C hG ψ‖ := by
  set A := mulOp G C hG with hA
  set w := solution d T ψ with hw
  let : InnerProductSpace ℝ ℓ²(X, ℂ) := InnerProductSpace.rclikeToReal ℂ _
  have hcomm : ∀ s u, A (phase d s u) = phase d s (A u) := fun s u ↦ lp.ext (funext fun x ↦ by
    change (G x : ℂ) * phase d s u x = phase d s (A u) x
    rw [phase_apply, phase_apply]
    change _ = _ * ((G x : ℂ) * u x)
    ring)
  have hnorm : ∀ s, ‖A (propagator d hT s ψ)‖ = ‖A (w s)‖ := fun s ↦ by
    rw [propagator_apply, hcomm, norm_phase_apply]
  -- the derivative of the square of the norm
  set F : ℝ → ℝ := fun s ↦ ‖A (w s)‖ ^ 2 with hF
  have hd : ∀ s, ∃ F', HasDerivAt F F' s ∧ |F'| ≤ 2 * v * F s := fun s ↦ by
    have h1 : HasDerivAt (fun s ↦ A (w s)) (A (field d T s (w s))) s :=
      (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_solution d T ψ s)
    refine ⟨_, h1.norm_sq, ?_⟩
    have h2 : inner ℝ (A (w s)) (A (field d T s (w s))) =
        (⟪A (phase d s (w s)), A (T (phase d s (w s)))⟫_ℂ).im := by
      rw [real_inner_eq_re_inner ℂ, field_apply, map_smul, hcomm, inner_smul_right,
        ← inner_phase_left, ← hcomm]
      simp
    rw [h2, abs_mul, abs_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hv _).trans (le_of_eq ?_)) zero_le_two
    rw [hcomm, norm_phase_apply]
  choose F' hF' hFb using hd
  have hF0 : F 0 = ‖A ψ‖ ^ 2 := by simp only [hF, hw, solution_zero]
  have key : F t ≤ Real.exp (2 * v * |t|) * F 0 := by
    have hexp : ∀ c s : ℝ, HasDerivAt (fun s ↦ Real.exp (c * s) * F s)
        (Real.exp (c * s) * (c * F s + F' s)) s := fun c s ↦ by
      refine ((((hasDerivAt_id s).const_mul c).exp).mul (hF' s)).congr_deriv ?_
      simp only [id, mul_one]
      ring
    rcases le_total 0 t with ht | ht
    · have h1 : AntitoneOn (fun s ↦ Real.exp (-(2 * v) * s) * F s) Set.univ :=
        antitoneOn_of_deriv_nonpos convex_univ
          (fun s _ ↦ (hexp _ s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hexp _ s).differentiableAt.differentiableWithinAt) fun s _ ↦ by
            rw [(hexp _ s).deriv]
            refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
            linarith [(abs_le.1 (hFb s)).2]
      have h2 := h1 (Set.mem_univ 0) (Set.mem_univ t) ht
      simp only [mul_zero, Real.exp_zero, one_mul] at h2
      rw [abs_of_nonneg ht]
      calc F t = Real.exp (2 * v * t) * (Real.exp (-(2 * v) * t) * F t) := by
            rw [← mul_assoc, ← Real.exp_add]
            simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    · have h1 : MonotoneOn (fun s ↦ Real.exp (2 * v * s) * F s) Set.univ :=
        monotoneOn_of_deriv_nonneg convex_univ
          (fun s _ ↦ (hexp _ s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hexp _ s).differentiableAt.differentiableWithinAt) fun s _ ↦ by
            rw [(hexp _ s).deriv]
            refine mul_nonneg (Real.exp_pos _).le ?_
            linarith [(abs_le.1 (hFb s)).1]
      have h2 := h1 (Set.mem_univ t) (Set.mem_univ 0) ht
      simp only [mul_zero, Real.exp_zero, one_mul] at h2
      rw [abs_of_nonpos ht]
      calc F t = Real.exp (2 * v * -t) * (Real.exp (2 * v * t) * F t) := by
            rw [← mul_assoc, ← Real.exp_add]
            simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  rw [hnorm]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, ← Real.exp_natCast_mul, ← hF0]
  refine key.trans (le_of_eq ?_)
  congr 2
  push_cast
  ring

end Weight

namespace LocalCutoff

/-! ### Neighboring heights -/

/-- **The commutator with weights of the levels.** Let `a i j` be antisymmetric, at most
`τ q i q j` in modulus, and zero if `i` and `j` differ by more than one. Then
`|∑_{ij} e^{2 s i} a i j| ≤ 2 τ sinh(s) ∑_i (e^{s i} q i)²`. -/
theorem abs_sum_exp_mul_le {K : ℕ} {a : ℕ → ℕ → ℝ} {q : ℕ → ℝ} {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 < s)
    (hanti : ∀ i j, a i j = -a j i) (ha : ∀ i j, |a i j| ≤ τ * (q i * q j))
    (ha0 : ∀ i j, i + 1 < j → a i j = 0) (hq : ∀ i, 0 ≤ q i) :
    |∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, Real.exp (s * i) ^ 2 * a i j| ≤
      2 * τ * Real.sinh s * ∑ i ∈ Finset.range K, (Real.exp (s * i) * q i) ^ 2 := by
  set g : ℕ → ℝ := fun i ↦ Real.exp (s * i) with hgdef
  set r := Real.exp s with hr
  have hr1 : 1 < r := Real.one_lt_exp_iff.2 hs
  have hr0 : 0 < r := by linarith
  have hg0 : ∀ i, 0 < g i := fun i ↦ Real.exp_pos _
  have hgs : ∀ i, g (i + 1) = g i * r := fun i ↦ by
    rw [hgdef, hr, ← Real.exp_add]
    push_cast
    ring_nf
  have hsymm : ∀ i j, |a i j| = |a j i| := fun i j ↦ by rw [hanti, abs_neg]
  -- the symmetric form
  have h1 : ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, g i ^ 2 * a i j =
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, (g i ^ 2 - g j ^ 2) / 2 * a i j := by
    have h2 : ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, g i ^ 2 * a i j =
        ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, -(g j ^ 2 * a i j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hanti j i, mul_neg]
    have h3 : ∀ x y : ℝ, x = y → x = (x + y) / 2 := fun x y h ↦ by rw [h]; ring
    refine (h3 _ _ h2).trans ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  -- comparison with the double commutator
  set c := (r + 1) / (r - 1) with hc
  have hc0 : 0 < c := div_pos (by linarith) (by linarith)
  have hadj : ∀ i, |g i ^ 2 - g (i + 1) ^ 2| = c * (g i - g (i + 1)) ^ 2 := fun i ↦ by
    have h2 : g i ^ 2 - g (i + 1) ^ 2 = -(g i ^ 2 * ((r + 1) * (r - 1))) := by rw [hgs]; ring
    have h3 : 0 < (r + 1) * (r - 1) := mul_pos (by linarith) (by linarith)
    rw [h2, abs_neg, abs_of_pos (mul_pos (pow_pos (hg0 i) 2) h3), hgs, hc]
    have h4 : r - 1 ≠ 0 := by linarith
    field_simp
    ring
  have hle : ∀ i j, |(g i ^ 2 - g j ^ 2) / 2 * a i j| ≤ c * ((g i - g j) ^ 2 / 2 * |a i j|) := by
    intro i j
    have h2 : a i j = 0 ∨ |g i ^ 2 - g j ^ 2| = c * (g i - g j) ^ 2 := by
      rcases lt_trichotomy i j with h3 | rfl | h3
      · rcases Nat.lt_or_ge (i + 1) j with h4 | h4
        · exact Or.inl (ha0 i j h4)
        · obtain rfl : j = i + 1 := by omega
          exact Or.inr (hadj i)
      · right
        simp
      · rcases Nat.lt_or_ge (j + 1) i with h4 | h4
        · exact Or.inl (by rw [hanti, ha0 j i h4, neg_zero])
        · obtain rfl : i = j + 1 := by omega
          right
          rw [abs_sub_comm, hadj j]
          ring
    rcases h2 with h2 | h2
    · rw [h2]
      simp
    · rw [abs_mul, abs_div, h2, abs_two]
      exact le_of_eq (by ring)
  have h2 := sum_sub_mul_re_le (K := K) (a := fun i j ↦ -|a i j|) (q := q) (g := g) (τ := τ)
    (s := (r - 1) ^ 2 / r) hτ (by positivity) (fun i j ↦ by rw [hsymm]) (fun i j ↦ by
      rw [abs_neg, abs_abs]
      exact ha i j) (fun i j h ↦ by rw [ha0 i j h, abs_zero, neg_zero]) (fun i ↦ by
      rw [hgs]
      refine le_of_eq ?_
      field_simp
      ring) hq
  have h3 : ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, (g i * g j - g i ^ 2) * -|a i j| =
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, (g i - g j) ^ 2 / 2 * |a i j| := by
    have h4 : ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, (g i * g j - g i ^ 2) * -|a i j| =
        ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, (g i * g j - g j ^ 2) * -|a i j| := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsymm j i, mul_comm (g j)]
    have h5 : ∀ x y : ℝ, x = y → x = (x + y) / 2 := fun x y h ↦ by rw [h]; ring
    refine (h5 _ _ h4).trans ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h3] at h2
  rw [h1]
  calc _ ≤ ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, |(g i ^ 2 - g j ^ 2) / 2 * a i j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ c * ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, (g i - g j) ^ 2 / 2 * |a i j| := by
        simp only [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          simpa only [Finset.mul_sum] using hle i j
    _ ≤ c * (τ * ((r - 1) ^ 2 / r) * ∑ i ∈ Finset.range K, (g i * q i) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 hc0.le
    _ = _ := by
        have h4 : c * ((r - 1) ^ 2 / r) = 2 * Real.sinh s := by
          rw [Real.sinh_eq, Real.exp_neg, ← hr, hc]
          have h5 : r - 1 ≠ 0 := by linarith
          field_simp
          ring
        linear_combination (τ * ∑ i ∈ Finset.range K, (g i * q i) ^ 2) * h4

/-! ### The growth of the heights -/

variable {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype P]
  {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {f : κ → ℕ} {τ : ℝ} {n : ℕ}

/-- The weight `e^{s min(f_e, K)}`. -/
def heightWeight (f : κ → ℕ) (e : 𝔼) (s : ℝ) (K : ℕ) (k : 𝔼 → κ) : ℝ :=
  Real.exp (s * (min (f (k e)) K : ℕ))

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem abs_heightWeight_le (f : κ → ℕ) (e : 𝔼) {s : ℝ} (hs : 0 ≤ s) (K : ℕ) (k : 𝔼 → κ) :
    |heightWeight f e s K k| ≤ Real.exp (s * K) := by
  rw [heightWeight, Real.abs_exp]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right _ _) hs)

/-- The commutator of a term with the weight. -/
theorem abs_im_inner_heightWeight_le (hT : IsHeightInteraction T S f τ n) (hτ : 0 ≤ τ) (e : 𝔼)
    {s : ℝ} (hs : 0 < s) (K : ℕ) (u : ConfigL2 𝔼 κ) :
    |(⟪mulOp (heightWeight f e s K) _ (abs_heightWeight_le f e hs.le K) u,
      mulOp (heightWeight f e s K) _ (abs_heightWeight_le f e hs.le K) ((∑ p, T p) u)⟫_ℂ).im| ≤
      2 * n * τ * Real.sinh s *
        ‖mulOp (heightWeight f e s K) _ (abs_heightWeight_le f e hs.le K) u‖ ^ 2 := by
  classical
  set A := mulOp (heightWeight f e s K) _ (abs_heightWeight_le f e hs.le K) with hA
  have hAs : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := fun x y ↦
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (isSelfAdjoint_mulOp _ _ _)) x y
  have hTs : ∀ p x y, ⟪T p x, y⟫_ℂ = ⟪x, T p y⟫_ℂ := fun p x y ↦
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (hT.isSelfAdjoint p)) x y
  have hsh : 0 < Real.sinh s := Real.sinh_pos_iff.2 hs
  let L (i : ℕ) : Set (𝔼 → κ) := {k | min (f (k e)) K = i}
  set g : ℕ → ℝ := fun i ↦ Real.exp (s * i) with hg
  -- the levels of a vector
  have hlev : ∀ (c : ℕ → ℂ) (x : ConfigL2 𝔼 κ) (k),
      (∑ i ∈ Finset.range (K + 1), c i • cut (L i) x) k = c (min (f (k e)) K) * x k := by
    intro c x k
    rw [lp.coeFn_sum, Finset.sum_apply,
      Finset.sum_eq_single_of_mem (min (f (k e)) K) (Finset.mem_range.2 (by omega))
        fun i _ hi ↦ ?_]
    · change c _ * cut (L _) x k = _
      rw [cut_apply_of_mem (show k ∈ L (min (f (k e)) K) from rfl)]
    · change c _ * cut (L _) x k = _
      rw [cut_apply_of_notMem (show k ∉ L i from fun h ↦ hi h.symm), mul_zero]
  have hAu : ∀ x, A x = ∑ i ∈ Finset.range (K + 1), (g i : ℂ) • cut (L i) x := fun x ↦
    lp.ext (funext fun k ↦ ((hlev (fun i ↦ (g i : ℂ)) x k).trans rfl).symm)
  have hu : u = ∑ i ∈ Finset.range (K + 1), cut (L i) u := lp.ext (funext fun k ↦ by
    have h1 := hlev (fun _ ↦ 1) u k
    simp only [one_smul, one_mul] at h1
    exact h1.symm)
  have horth : ∀ {i j}, i ≠ j → ∀ x y, ⟪cut (L i) x, cut (L j) y⟫_ℂ = 0 := fun {i j} hij x y ↦ by
    rw [inner_cut_left, cut_cut, show L i ∩ L j = ∅ from
      Set.eq_empty_of_forall_notMem fun k hk ↦ hij (hk.1.symm.trans hk.2),
      show cut (∅ : Set (𝔼 → κ)) y = 0 from
        lp.ext (funext fun k ↦ cut_apply_of_notMem (Set.notMem_empty k) y), inner_zero_right]
  have hnorm : ‖A u‖ ^ 2 = ∑ i ∈ Finset.range (K + 1), (g i * ‖cut (L i) u‖) ^ 2 := by
    rw [hAu, @norm_sq_eq_re_inner ℂ, sum_inner, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum, Finset.sum_eq_single_of_mem i hi fun j _ hj ↦ by
      rw [inner_smul_left, inner_smul_right, horth (Ne.symm hj), mul_zero, mul_zero],
      inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal, mul_pow]
    change ((g i : ℂ) * ((g i : ℂ) * (‖cut (L i) u‖ : ℂ) ^ 2)).re = _
    rw [show (g i : ℂ) * ((g i : ℂ) * (‖cut (L i) u‖ : ℂ) ^ 2) =
      ((g i ^ 2 * ‖cut (L i) u‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  -- one term
  have hterm : ∀ p, |(⟪A u, A (T p u)⟫_ℂ).im| ≤
      if e ∈ S p then 2 * τ * Real.sinh s * ‖A u‖ ^ 2 else 0 := fun p ↦ by
    split_ifs with he
    · have h1 : (⟪A u, A (T p u)⟫_ℂ).im = ∑ i ∈ Finset.range (K + 1),
          ∑ j ∈ Finset.range (K + 1), g i ^ 2 * (⟪cut (L i) u, T p (cut (L j) u)⟫_ℂ).im := by
        have h2 : A (A u) = ∑ i ∈ Finset.range (K + 1), ((g i ^ 2 : ℝ) : ℂ) • cut (L i) u :=
          lp.ext (funext fun k ↦ by
            rw [hlev (fun i ↦ ((g i ^ 2 : ℝ) : ℂ)) u k]
            change (heightWeight f e s K k : ℂ) * ((heightWeight f e s K k : ℂ) * u k) = _
            push_cast
            rw [sq, mul_assoc]
            rfl)
        have h3 : T p u = ∑ j ∈ Finset.range (K + 1), T p (cut (L j) u) :=
          (congrArg (T p) hu).trans (map_sum _ _ _)
        rw [← hAs, h2, h3]
        simp only [sum_inner, inner_sum, inner_smul_left, Complex.im_sum, Complex.conj_ofReal,
          Complex.im_ofReal_mul]
        exact Finset.sum_comm
      rw [h1, hnorm]
      refine abs_sum_exp_mul_le hτ hs (fun i j ↦ ?_) (fun i j ↦ ?_) (fun i j hij ↦ ?_)
        fun i ↦ norm_nonneg _
      · rw [← hTs, ← inner_conj_symm, Complex.conj_im]
      · refine (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
        calc _ ≤ ‖cut (L i) u‖ * (τ * ‖cut (L j) u‖) := by
              gcongr
              exact (T p).le_of_opNorm_le (hT.norm_le p) _
          _ = _ := by ring
      · by_cases hj : j ≤ K
        · have h2 : cut {k : 𝔼 → κ | f (k e) < i + 1} (cut (L i) u) = cut (L i) u := by
            rw [cut_cut]
            congr 2
            ext k
            simp only [L, Set.mem_inter_iff, Set.mem_ofPred_eq]
            omega
          have h3 : cut {k : 𝔼 → κ | i + 1 < f (k e)} (cut (L j) u) = cut (L j) u := by
            rw [cut_cut]
            congr 2
            ext k
            simp only [L, Set.mem_inter_iff, Set.mem_ofPred_eq]
            omega
          rw [← hTs, ← h3, ← inner_cut_left, ← h2, hT.raises p e, inner_zero_left, Complex.zero_im]
        · have h2 : cut (L j) u = 0 := lp.ext (funext fun k ↦ cut_apply_of_notMem (fun h ↦ by
            have h3 : min (f (k e)) K = j := h
            omega) u)
          rw [h2, map_zero, inner_zero_right, Complex.zero_im]
    · -- the weight commutes with the term
      have h1 : A (T p u) = T p (A u) := by
        rw [hAu, hAu, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, cut_apply_comm_of_apply_eq_zero fun x y h ↦ ?_]
        change min (f (x e)) K = i ↔ min (f (y e)) K = i
        rw [by_contra fun hne ↦ h (hT.apply_eq_zero p ⟨e, he, hne⟩)]
      have h2 : (⟪A u, T p (A u)⟫_ℂ).im = 0 :=
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
          (hT.isSelfAdjoint p)).im_inner_self_apply _
      rw [h1, h2, abs_zero]
  rw [_root_.sum_apply, map_sum, inner_sum, Complex.im_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ ↦ hterm p).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h1 : ((Finset.univ.filter fun p ↦ e ∈ S p).card : ℝ) ≤ n := by exact_mod_cast hT.card_le e
  calc _ ≤ (n : ℝ) * (2 * τ * Real.sinh s * ‖A u‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

/-- **The evolution raises the heights slowly.** Let `H = d + ∑_p T_p` with any function `d`, terms
of norm at most `τ`, at most `n` at every site, that leave the other sites unchanged and change the
heights by at most one. Then for `s > 0`, every site `e` and every `K`

`‖e^{s min(f_e, K)} e^{-itH} ψ‖ ≤ e^{2 n τ sinh(s) |t|} ‖e^{s min(f_e, K)} ψ‖`. -/
theorem norm_exp_height_propagator_le {d : (𝔼 → κ) → ℝ} (hT : IsHeightInteraction T S f τ n)
    (hτ : 0 ≤ τ) (hTs : IsSelfAdjoint (∑ p, T p)) (e : 𝔼) {s : ℝ} (hs : 0 < s) (K : ℕ)
    (ψ : ConfigL2 𝔼 κ) (t : ℝ) :
    ‖mulOp (heightWeight f e s K) _ (abs_heightWeight_le f e hs.le K) (propagator d hTs t ψ)‖ ≤
      Real.exp (2 * n * τ * Real.sinh s * |t|) *
        ‖mulOp (heightWeight f e s K) _ (abs_heightWeight_le f e hs.le K) ψ‖ :=
  norm_mulOp_propagator_le hTs _ (abs_im_inner_heightWeight_le hT hτ e hs K) ψ t

end LocalCutoff

end LGT

end
