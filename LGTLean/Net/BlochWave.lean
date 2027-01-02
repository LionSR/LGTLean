/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ApproximateEigenvector
import LGTLean.Net.StoneTheorem

/-!
# A bounded wave in a frame gives a point of the spectrum

Let `x_l`, `l ∈ ι`, be vectors in the domain of the generator `H` of a unitary group, with

* `m² Σ |c_l|² ≤ ‖Σ c_l x_l‖²` for finite sums;
* `(H - E) x_l` in the closed span `S` of the `x_l`;
* `|⟪x_l, (H - E) x_{l'}⟫| ≤ C e^{-α d(l, l')}` for a pseudometric `d` on `ι` in which the number of
  points in a ball grows slower than exponentially.

Let `w` be a bounded function on `ι` with `Σ_{l'} ⟪x_l, (H - E) x_{l'}⟫ w_{l'} = 0` for all `l`,
such as a plane wave. It is not square summable, and `Σ w_l x_l` is not a vector. But with a slow
exponential decay, `Σ_l e^{-s d(l, 0)} w_l x_l`, it is almost an eigenvector for `s → 0`, if `w`
does not become small at large distances. So `E` is in the spectrum of `H`
(`ManyBody.mem_spectrumSet_of_bounded_wave`).
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {ι : Type*}

omit [CompleteSpace E] in
/-- The norm of a vector in the closed span from its inner products with the vectors, for finite
sums. -/
theorem norm_le_of_sum_inner_sq_le {x : ι → E} {m B : ℝ} (hm : 0 < m) (hB : 0 ≤ B)
    (hx : ∀ (s : Finset ι) (c : ι → ℂ), m ^ 2 * ∑ l ∈ s, ‖c l‖ ^ 2 ≤ ‖∑ l ∈ s, c l • x l‖ ^ 2)
    {y : E} (hy : y ∈ closure (Submodule.span ℂ (Set.range x) : Set E))
    (h : ∀ s : Finset ι, ∑ l ∈ s, ‖⟪x l, y⟫_ℂ‖ ^ 2 ≤ B ^ 2) : m * ‖y‖ ≤ B := by
  -- the bound of the inner product with a vector of the span
  have h1 : ∀ v ∈ Submodule.span ℂ (Set.range x), m * ‖⟪v, y⟫_ℂ‖ ≤ B * ‖v‖ := fun v hv ↦ by
    obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hv
    set s := c.support
    have h2 : ‖⟪∑ l ∈ s, c l • x l, y⟫_ℂ‖ ≤ ∑ l ∈ s, ‖c l‖ * ‖⟪x l, y⟫_ℂ‖ := by
      rw [sum_inner]
      refine norm_sum_le_of_le _ fun l _ ↦ ?_
      rw [inner_smul_left, norm_mul, RCLike.norm_conj]
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq s (fun l ↦ ‖c l‖) fun l ↦ ‖⟪x l, y⟫_ℂ‖
    change m * ‖⟪∑ l ∈ s, c l • x l, y⟫_ℂ‖ ≤ B * ‖∑ l ∈ s, c l • x l‖
    refine le_trans (mul_le_mul_of_nonneg_left h2 hm.le) (le_of_sq_le_sq ?_ (by positivity))
    have h4 := hx s c
    have h5 : 0 ≤ ∑ l ∈ s, ‖c l‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ by positivity
    calc (m * ∑ l ∈ s, ‖c l‖ * ‖⟪x l, y⟫_ℂ‖) ^ 2 =
          m ^ 2 * (∑ l ∈ s, ‖c l‖ * ‖⟪x l, y⟫_ℂ‖) ^ 2 := by ring
      _ ≤ m ^ 2 * ((∑ l ∈ s, ‖c l‖ ^ 2) * ∑ l ∈ s, ‖⟪x l, y⟫_ℂ‖ ^ 2) := by gcongr
      _ ≤ m ^ 2 * ((∑ l ∈ s, ‖c l‖ ^ 2) * B ^ 2) := by gcongr; exact h s
      _ = B ^ 2 * (m ^ 2 * ∑ l ∈ s, ‖c l‖ ^ 2) := by ring
      _ ≤ B ^ 2 * ‖∑ l ∈ s, c l • x l‖ ^ 2 := by gcongr
      _ = _ := by ring
  have h2 : m * ‖⟪y, y⟫_ℂ‖ ≤ B * ‖y‖ := by
    refine closure_minimal (t := {v | m * ‖⟪v, y⟫_ℂ‖ ≤ B * ‖v‖}) h1 ?_ hy
    exact isClosed_le (by fun_prop) (by fun_prop)
  rcases eq_or_ne y 0 with rfl | hy0
  · rwa [norm_zero, mul_zero]
  · rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq, ← mul_assoc] at h2
    exact le_of_mul_le_mul_right h2 (norm_pos_iff.2 hy0)

/-- The change of a slow exponential against a fast one. -/
theorem exp_mul_abs_sub_le {α s p q r : ℝ} (hα : 0 < α) (hs : 0 ≤ s) (hsα : s ≤ α / 2) (hr : 0 ≤ r)
    (h : |p - q| ≤ r) : Real.exp (-(α * r)) * |Real.exp (-(s * q)) - Real.exp (-(s * p))| ≤
      s * (4 / α) * (Real.exp (-(α / 4 * r)) * Real.exp (-(s * p))) := by
  have h1 : |Real.exp (-(s * q)) - Real.exp (-(s * p))| ≤
      Real.exp (-(s * p)) * (s * r * Real.exp (s * r)) := by
    have h2 : Real.exp (-(s * q)) - Real.exp (-(s * p)) =
        Real.exp (-(s * p)) * (Real.exp (s * (p - q)) - 1) := by
      rw [mul_sub, ← Real.exp_add, mul_one]
      congr 2
      ring
    have h3 : |s * (p - q)| ≤ s * r := by rw [abs_mul, abs_of_nonneg hs]; gcongr
    have h4 : |Real.exp (s * (p - q)) - 1| ≤ s * r * Real.exp (s * r) := by
      have h5 := abs_le.1 h3
      have h6 := Real.add_one_le_exp (s * (p - q))
      have h7 := Real.add_one_le_exp (-(s * r))
      have h8 : Real.exp (s * (p - q)) ≤ Real.exp (s * r) := Real.exp_le_exp.2 h5.2
      have h9 : Real.exp (-(s * r)) * Real.exp (s * r) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h10 : 0 ≤ s * r := by positivity
      have h11 : 1 ≤ Real.exp (s * r) := Real.one_le_exp h10
      refine abs_le.2 ⟨?_, ?_⟩
      · nlinarith
      · nlinarith [Real.exp_pos (s * r)]
    rw [h2, abs_mul, abs_of_pos (Real.exp_pos _)]
    gcongr
  have h2 : r ≤ 4 / α * Real.exp (α / 4 * r) := by
    have h3 := Real.add_one_le_exp (α / 4 * r)
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    nlinarith
  have h3 : Real.exp (-(α * r)) * Real.exp (s * r) * Real.exp (α / 4 * r) ≤
      Real.exp (-(α / 4 * r)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith
  calc _ ≤ Real.exp (-(α * r)) * (Real.exp (-(s * p)) * (s * r * Real.exp (s * r))) := by gcongr
    _ ≤ Real.exp (-(α * r)) * (Real.exp (-(s * p)) *
          (s * (4 / α * Real.exp (α / 4 * r)) * Real.exp (s * r))) := by gcongr
    _ = s * (4 / α) * Real.exp (-(s * p)) *
          (Real.exp (-(α * r)) * Real.exp (s * r) * Real.exp (α / 4 * r)) := by ring
    _ ≤ s * (4 / α) * Real.exp (-(s * p)) * Real.exp (-(α / 4 * r)) := by gcongr
    _ = _ := by ring

/-- **The cut-off wave.** One step of `ManyBody.mem_spectrumSet_of_bounded_wave`: the inner products
of `(H - e)` on the cut-off wave are of the order of the rate `s` of the cutoff. -/
theorem norm_tsum_cutoff_le {P : ι → ℂ} {C α T s : ℝ} (hC : 0 ≤ C) (hα : 0 < α) (hs : 0 ≤ s)
    (hsα : s ≤ α / 2) {d : ι → ℝ} {q : ι → ℝ} {l : ι} (hd0 : ∀ l', 0 ≤ d l')
    (hq : ∀ l', |q l - q l'| ≤ d l') (hP : ∀ l', ‖P l'‖ ≤ C * Real.exp (-(α * d l')))
    (hT : Summable fun l' ↦ Real.exp (-(α / 4 * d l')))
    (hT' : ∑' l', Real.exp (-(α / 4 * d l')) ≤ T)
    {w : ι → ℂ} (hw : ∀ l, ‖w l‖ ≤ 1) (hPw : ∑' l', P l' * w l' = 0) :
    ‖∑' l', (Real.exp (-(s * q l')) : ℂ) * w l' * P l'‖ ≤
      s * (4 / α) * C * T * Real.exp (-(s * q l)) := by
  have hPs : Summable fun l' ↦ P l' * w l' := by
    refine Summable.of_norm_bounded (hT.mul_left C) fun l' ↦ ?_
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hw l')).trans ((hP l').trans ?_)
    gcongr
    · exact hd0 l'
    · linarith
  have hb : ∀ l', ‖((Real.exp (-(s * q l')) - Real.exp (-(s * q l)) : ℝ) : ℂ) * (P l' * w l')‖ ≤
      s * (4 / α) * C * Real.exp (-(s * q l)) * Real.exp (-(α / 4 * d l')) := fun l' ↦ by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := exp_mul_abs_sub_le hα hs hsα (hd0 l') (hq l')
    calc _ ≤ |Real.exp (-(s * q l')) - Real.exp (-(s * q l))| *
          (C * Real.exp (-(α * d l')) * 1) := by
          gcongr
          exacts [hP l', hw l']
      _ = C * (Real.exp (-(α * d l')) *
          |Real.exp (-(s * q l')) - Real.exp (-(s * q l))|) := by ring
      _ ≤ C * (s * (4 / α) * (Real.exp (-(α / 4 * d l')) * Real.exp (-(s * q l)))) := by gcongr
      _ = _ := by ring
  have hsum : Summable fun l' ↦
      ((Real.exp (-(s * q l')) - Real.exp (-(s * q l)) : ℝ) : ℂ) * (P l' * w l') :=
    Summable.of_norm_bounded (hT.mul_left _) hb
  have h1 : ∑' l', (Real.exp (-(s * q l')) : ℂ) * w l' * P l' =
      ∑' l', ((Real.exp (-(s * q l')) - Real.exp (-(s * q l)) : ℝ) : ℂ) * (P l' * w l') := by
    have h2 := hsum.tsum_add (hPs.mul_left (Real.exp (-(s * q l)) : ℂ))
    rw [tsum_mul_left, hPw, mul_zero, add_zero] at h2
    rw [← h2]
    refine tsum_congr fun l' ↦ ?_
    push_cast
    ring
  rw [h1]
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ((hsum.norm.tsum_le_tsum hb
    (hT.mul_left _)).trans ?_)
  rw [tsum_mul_left]
  calc _ ≤ s * (4 / α) * C * Real.exp (-(s * q l)) * T := by gcongr
    _ = _ := by ring

omit [CompleteSpace E] in
/-- **The norm of a cut-off wave** `Σ_l e^{-s q(l)} w_l z_l`, for vectors `z_l` whose inner products
`⟪x_l, z_{l'}⟫` are a kernel that is zero on `w`. -/
theorem mul_norm_cutoff_le {x z : ι → E} {m C α T s : ℝ} (hm : 0 < m) (hC : 0 ≤ C) (hα : 0 < α)
    (hs : 0 ≤ s) (hsα : s ≤ α / 2) (hT0 : 0 ≤ T)
    (hx : ∀ (s : Finset ι) (c : ι → ℂ), m ^ 2 * ∑ l ∈ s, ‖c l‖ ^ 2 ≤ ‖∑ l ∈ s, c l • x l‖ ^ 2)
    (hz : ∀ l, z l ∈ closure (Submodule.span ℂ (Set.range x) : Set E))
    {d : ι → ι → ℝ} {q : ι → ℝ} (hd0 : ∀ l l', 0 ≤ d l l') (hq : ∀ l l', |q l - q l'| ≤ d l l')
    (hP : ∀ l l', ‖⟪x l, z l'⟫_ℂ‖ ≤ C * Real.exp (-(α * d l l')))
    (hT : ∀ l, Summable fun l' ↦ Real.exp (-(α / 4 * d l l')))
    (hT' : ∀ l, ∑' l', Real.exp (-(α / 4 * d l l')) ≤ T)
    (hφ2 : Summable fun l ↦ Real.exp (-(s * q l)) ^ 2)
    {w : ι → ℂ} (hw : ∀ l, ‖w l‖ ≤ 1) (hPw : ∀ l, ∑' l', ⟪x l, z l'⟫_ℂ * w l' = 0) {b : E}
    (hb : HasSum (fun l ↦ ((Real.exp (-(s * q l)) : ℂ) * w l) • z l) b) :
    m * ‖b‖ ≤ s * (4 / α) * C * T * √(∑' l, Real.exp (-(s * q l)) ^ 2) := by
  refine norm_le_of_sum_inner_sq_le hm (by positivity) hx ?_ fun S ↦ ?_
  · exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hb
      (Eventually.of_forall fun S ↦ Submodule.sum_mem (Submodule.span ℂ
        (Set.range x)).topologicalClosure fun l _ ↦ Submodule.smul_mem _ _ (hz l))
  · have h3 : ∀ l, ‖⟪x l, b⟫_ℂ‖ ≤ s * (4 / α) * C * T * Real.exp (-(s * q l)) := fun l ↦ by
      have h4 := hb.mapL (innerSL ℂ (x l))
      have h5 : ⟪x l, b⟫_ℂ = ∑' l', (Real.exp (-(s * q l')) : ℂ) * w l' * ⟪x l, z l'⟫_ℂ := by
        refine h4.tsum_eq.symm.trans (tsum_congr fun l' ↦ ?_)
        exact inner_smul_right _ _ _
      rw [h5]
      exact norm_tsum_cutoff_le hC hα hs hsα (hd0 l) (hq l) (hP l) (hT l) (hT' l) hw (hPw l)
    calc _ ≤ ∑ l ∈ S, (s * (4 / α) * C * T * Real.exp (-(s * q l))) ^ 2 := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          gcongr
          exact h3 l
      _ = (s * (4 / α) * C * T) ^ 2 * ∑ l ∈ S, Real.exp (-(s * q l)) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (s * (4 / α) * C * T) ^ 2 * ∑' l, Real.exp (-(s * q l)) ^ 2 := by
          gcongr
          exact hφ2.sum_le_tsum S fun _ _ ↦ by positivity
      _ = _ := by rw [mul_pow _ (√_), Real.sq_sqrt (tsum_nonneg fun _ ↦ by positivity)]

/-- **A bounded wave gives a point of the spectrum.** See the description of the file. The function
`q` is the distance from a fixed point, `d` the distance of two points, and the last hypothesis
says that `w` does not become small at large distances. -/
theorem mem_spectrumSet_of_bounded_wave {V : UnitaryFlow E} {x y : ι → E}
    (hxy : ∀ l, (x l, y l) ∈ V.generator.graph) {e : ℝ} {m M C α T c₀ : ℝ} (hm : 0 < m)
    (hC : 0 ≤ C) (hα : 0 < α) (hc₀ : 0 < c₀) (hM : ∀ l, ‖x l‖ ≤ M) (hM' : ∀ l, ‖y l‖ ≤ M)
    (hx : ∀ (s : Finset ι) (c : ι → ℂ), m ^ 2 * ∑ l ∈ s, ‖c l‖ ^ 2 ≤ ‖∑ l ∈ s, c l • x l‖ ^ 2)
    (hS : ∀ l, y l ∈ closure (Submodule.span ℂ (Set.range x) : Set E))
    {d : ι → ι → ℝ} {q : ι → ℝ} (hd0 : ∀ l l', 0 ≤ d l l') (hq : ∀ l l', |q l - q l'| ≤ d l l')
    (hP : ∀ l l', ‖⟪x l, y l' - (e : ℂ) • x l'⟫_ℂ‖ ≤ C * Real.exp (-(α * d l l')))
    (hT : ∀ l, Summable fun l' ↦ Real.exp (-(α / 4 * d l l')))
    (hT' : ∀ l, ∑' l', Real.exp (-(α / 4 * d l l')) ≤ T)
    (hφ : ∀ s : ℝ, 0 < s → Summable fun l ↦ Real.exp (-(s * q l)))
    {w : ι → ℂ} (hw : ∀ l, ‖w l‖ ≤ 1) (hPw : ∀ l, ∑' l', ⟪x l, y l' - (e : ℂ) • x l'⟫_ℂ * w l' = 0)
    (hw0 : ∀ s : ℝ, 0 < s → s ≤ 1 → c₀ ^ 2 * ∑' l, Real.exp (-(s * q l)) ^ 2 ≤
      ∑' l, (Real.exp (-(s * q l)) * ‖w l‖) ^ 2) (hne : Nonempty ι) :
    (e : ℂ) ∈ spectrumSet V.generator := by
  have hT0 : 0 ≤ T := (tsum_nonneg fun _ ↦ (Real.exp_pos _).le).trans (hT' hne.some)
  refine mem_spectrumSet_of_approx V.isSelfAdjoint_generator.isClosed fun ε hε ↦ ?_
  set K := 4 / α * C * T / (m ^ 2 * c₀) with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨s, hs, hs1, hsα, hsε⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s ≤ α / 2 ∧ s * K ≤ ε := by
    refine ⟨min (min 1 (α / 2)) (ε / (K + 1)), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    have h1 := min_le_right (min 1 (α / 2)) (ε / (K + 1))
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 ≤ min (min 1 (α / 2)) (ε / (K + 1)) := by positivity
    linarith
  set φ : ι → ℝ := fun l ↦ Real.exp (-(s * q l)) with hφd
  have hφ0 : ∀ l, 0 < φ l := fun l ↦ Real.exp_pos _
  set c : ι → ℂ := fun l ↦ (φ l : ℂ) * w l with hc
  have hcn : ∀ l, ‖c l‖ = φ l * ‖w l‖ := fun l ↦ by
    rw [hc, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφ0 l).le]
  have hsum : ∀ v : ι → E, (∀ l, ‖v l‖ ≤ M) → Summable fun l ↦ c l • v l := fun v hv ↦ by
    refine Summable.of_norm_bounded ((hφ s hs).mul_right M) fun l ↦ ?_
    rw [norm_smul, hcn]
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hv l)
    calc φ l * ‖w l‖ * ‖v l‖ ≤ φ l * 1 * M := by
          gcongr
          exacts [hw l, hv l]
      _ = _ := by rw [mul_one]
  have ha := (hsum x hM).hasSum
  have hy := (hsum y hM').hasSum
  set a := ∑' l, c l • x l
  set b' := ∑' l, c l • y l
  have hgraph : (a, b') ∈ V.generator.graph := by
    refine V.isSelfAdjoint_generator.isClosed.mem_of_tendsto (ha.prodMk_nhds hy)
      (Eventually.of_forall fun S ↦ ?_)
    have h1 : (∑ l ∈ S, c l • x l, ∑ l ∈ S, c l • y l) = ∑ l ∈ S, c l • (x l, y l) := by
      rw [Prod.ext_iff]
      simp [Prod.fst_sum, Prod.snd_sum]
    rw [h1]
    exact Submodule.sum_mem _ fun l _ ↦ V.generator.graph.smul_mem _ (hxy l)
  have hb : HasSum (fun l ↦ c l • (y l - (e : ℂ) • x l)) (b' - (e : ℂ) • a) := by
    refine (hy.sub (ha.const_smul (e : ℂ))).congr_fun fun l ↦ ?_
    rw [smul_sub, smul_comm (c l)]
  -- the squares
  have hφ2 : Summable fun l ↦ φ l ^ 2 := by
    refine (hφ (2 * s) (by positivity)).congr fun l ↦ ?_
    rw [hφd, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hc2 : Summable fun l ↦ ‖c l‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun l ↦ ?_) hφ2
    rw [hcn]
    have := mul_le_of_le_one_right (hφ0 l).le (hw l)
    have h0 := mul_nonneg (hφ0 l).le (norm_nonneg (w l))
    gcongr
  set N := ∑' l, φ l ^ 2 with hN
  have hN0 : 0 < N := hφ2.tsum_pos (fun _ ↦ by positivity) hne.some (pow_pos (hφ0 _) 2)
  have h1 : m ^ 2 * (c₀ ^ 2 * N) ≤ ‖a‖ ^ 2 := by
    have h2 : m ^ 2 * ∑' l, ‖c l‖ ^ 2 ≤ ‖a‖ ^ 2 :=
      le_of_tendsto_of_tendsto' (hc2.hasSum.const_mul (m ^ 2)) (ha.norm.pow 2) fun S ↦ hx S c
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h2
    refine (hw0 s hs hs1).trans (le_of_eq (tsum_congr fun l ↦ ?_))
    rw [hcn]
  have h1' : m * c₀ * √N ≤ ‖a‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [mul_pow, mul_pow, Real.sq_sqrt hN0.le]
    linarith
  have ha0 : a ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h1')
  -- the error
  have h2 : m * ‖b' - (e : ℂ) • a‖ ≤ s * (4 / α) * C * T * √N := by
    have hspan : ∀ l, y l - (e : ℂ) • x l ∈ closure (Submodule.span ℂ (Set.range x) : Set E) :=
      fun l ↦ Submodule.sub_mem (Submodule.span ℂ (Set.range x)).topologicalClosure (hS l)
        (Submodule.smul_mem _ _ (Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨l, rfl⟩)))
    exact mul_norm_cutoff_le hm hC hα hs.le hsα hT0 hx hspan hd0 hq hP hT hT' hφ2 hw hPw hb
  refine ⟨a, b', hgraph, ha0, ?_⟩
  have h3 : s * (4 / α) * C * T * √N = s * K * m * (m * c₀ * √N) := by
    rw [hK]
    field_simp
  rw [h3] at h2
  have h4 : s * K * m * (m * c₀ * √N) ≤ m * (ε * ‖a‖) := by
    calc s * K * m * (m * c₀ * √N) ≤ ε * m * ‖a‖ := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left (h2.trans h4) hm

end ManyBody

end
