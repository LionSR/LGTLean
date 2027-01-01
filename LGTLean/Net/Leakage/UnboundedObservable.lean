/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.LocalObservable

/-!
# The truncation error of an unbounded observable

In the setting of `LGTLean.Net.Leakage.LocalObservable`, let the observable be unbounded, such as
the occupation number of a boson mode or the energy `l²` of the flux of a link. The error of its
expectation value when all heights are cut off at `Λ = k + m` has two parts.

* *The observable cut off at `Λ`* is bounded, and the bound for local bounded observables applies,
  with the norm `G(Λ)` of the observable on heights at most `Λ`.
* *The tail.* In the untruncated evolution, the state has at time `t` an amplitude at most
  `(χ|t|)^n / n!` on heights at least `k + n` (`ManyBody.IsGeneratedBy.leakage`), and the observable
  contributes at most its size `G(k + n)` there.

*Functions of the configuration* (`ManyBody.IsGeneratedBy.abs_tsum_sub_tsum_truncation_le`). Let `w`
be a real function of the configuration with `|w| ≤ G(max_{i ∈ X} f_i)` for a finite set `X` of
heights and an increasing `G`. For a state `x` of heights at most `k`

`|⟨w⟩_{U(t)x} - ⟨w⟩_{U'(t)x}| ≤ (4 G(Λ) (√n C_R |t| (χ|t|)^m/(m+1)! + C₀ |t| e^{2μg|t|}/μ^R) +
  |X| ∑_{l > m} G(k + l) ((χ|t|)^l / l!)²) ‖x‖²`,

with the constants of `ManyBody.IsGeneratedBy.norm_inner_sub_inner_truncation_le`. The amplitude
enters the tail squared, because `w` is diagonal. The bound depends on the number `|X|` of heights
that the observable reads, not on the volume. For polynomial `G` the tail is at most twice its first
term once `m` exceeds a multiple of `χ|t|` (`ManyBody.summable_and_tsum_tail_le`), and the error is
at most `(ε G(Λ) + 2 |X| e^{-2(m+1)} G(Λ + 1)) ‖x‖²` for the cutoff of the bounded case
(`ManyBody.IsGeneratedBy.abs_tsum_sub_tsum_truncation_le_of_le`). The argument does not depend on
how the bound for bounded observables was obtained
(`ManyBody.IsGeneratedBy.abs_tsum_sub_tsum_le_of_bounded`), and serves for product formulas as well.

*Other operators* (`ManyBody.IsGeneratedBy.exists_tendsto_inner_and_norm_sub_le`). Let `A` be any
operator on the finite linear combinations of configurations whose restriction to heights at most
`l`, on both sides, has norm at most `G(l)`. The expectation values of the restrictions converge as
`l → ∞`, and the same bound holds for the limit, with the tail
`2 √|X| ∑_{l > m} G(k + l) (χ|t|)^l / l!`.

These statements mention no gauge theory and belong in QICLean.

*Source.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`, line 486,
raise the question of the error of unbounded observables, naming "the boson occupation number and
the electric field value". The amplitude of large heights is that of `thm:long_time_bound2`, lines
898–904.
-/

open LGT ProductFormula
open scoped lp Nat InnerProductSpace

noncomputable section

namespace ManyBody

/-! ### Expectation values of functions of the configuration -/

section Expectation

variable {κ : Type*}

/-- The expectation value of a bounded multiplication operator. -/
theorem _root_.ProductFormula.IsMultiplication.inner_eq_tsum {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    {w : κ → ℝ} (h : IsMultiplication O w) (y : ℓ²(κ, ℂ)) :
    ⟪y, O y⟫_ℂ = ((∑' j, w j * ‖y j‖ ^ 2 : ℝ) : ℂ) := by
  rw [lp.inner_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun j ↦ ?_
  rw [h, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

/-- The expectation value of a function of the configuration in the states of a cutoff is
unchanged if the function is cut off. -/
theorem tsum_mul_norm_sq_eq_of_mem {p : κ → Prop} [DecidablePred p] {y : ℓ²(κ, ℂ)}
    (hy : y ∈ cutoffSpace p) (w : κ → ℝ) :
    ∑' j, (if p j then w j else 0) * ‖y j‖ ^ 2 = ∑' j, w j * ‖y j‖ ^ 2 :=
  tsum_congr fun j ↦ by
    split_ifs with hj
    · rfl
    · rw [hy j hj, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]

/-- **The tail of an unbounded observable.** Let `|w j| ≤ G (v j)` for a height `v`, and let the
part of `y` of heights at least `L + 1 + n` have norm squared at most `a n`. If
`∑_n G(L + 1 + n) a n` converges, it bounds `∑_{v j > L} |w j| |y j|²`. -/
theorem summable_tail_and_tsum_le {v : κ → ℕ} {w : κ → ℝ} {G a : ℕ → ℝ} {L : ℕ}
    (hG : ∀ n, 0 ≤ G n) (hw : ∀ j, |w j| ≤ G (v j)) {y : ℓ²(κ, ℂ)}
    (ha : ∀ n, ‖y - (cutoffSpace fun j ↦ v j < L + 1 + n).starProjection y‖ ^ 2 ≤ a n)
    (hs : Summable fun n ↦ G (L + 1 + n) * a n) :
    Summable (fun j ↦ if v j ≤ L then 0 else |w j| * ‖y j‖ ^ 2) ∧
      ∑' j, (if v j ≤ L then 0 else |w j| * ‖y j‖ ^ 2) ≤ ∑' n, G (L + 1 + n) * a n := by
  classical
  have ha0 : ∀ n, 0 ≤ a n := fun n ↦ (sq_nonneg _).trans (ha n)
  have h0 : ∀ j, 0 ≤ if v j ≤ L then 0 else |w j| * ‖y j‖ ^ 2 := fun j ↦ by
    split_ifs
    · exact le_rfl
    · positivity
  -- the weight of one height
  have hlayer : ∀ (S : Finset κ) n, ∑ j ∈ S with v j = L + 1 + n, ‖y j‖ ^ 2 ≤ a n := fun S n ↦ by
    refine le_trans ?_ (ha n)
    set z := y - (cutoffSpace fun j ↦ v j < L + 1 + n).starProjection y with hz
    refine le_trans (Finset.sum_le_sum fun j hj ↦ le_of_eq ?_)
      (sum_le_hasSum (S.filter fun j ↦ v j = L + 1 + n) (fun _ _ ↦ sq_nonneg _)
        (LGT.FluxTail.hasSum_norm_sq z))
    rw [hz, lp.coeFn_sub, Pi.sub_apply, starProjection_cutoffSpace_apply,
      ite_eq_right (by rw [(Finset.mem_filter.1 hj).2]; exact lt_irrefl _), sub_zero]
  have key : ∀ S : Finset κ, ∑ j ∈ S, (if v j ≤ L then 0 else |w j| * ‖y j‖ ^ 2) ≤
      ∑' n, G (L + 1 + n) * a n := fun S ↦ by
    have h1 : ∑ j ∈ S, (if v j ≤ L then 0 else |w j| * ‖y j‖ ^ 2) =
        ∑ j ∈ S with ¬v j ≤ L, |w j| * ‖y j‖ ^ 2 := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> rfl
    set S' := S.filter fun j ↦ ¬v j ≤ L with hS'
    have hS'v : ∀ j ∈ S', v j = L + 1 + (v j - (L + 1)) := fun j hj ↦ by
      have := (Finset.mem_filter.1 hj).2; omega
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (t := S'.image fun j ↦ v j - (L + 1))
      (g := fun j ↦ v j - (L + 1)) fun j hj ↦ Finset.mem_image_of_mem _ hj]
    refine le_trans (Finset.sum_le_sum fun n _ ↦ ?_)
      (hs.sum_le_tsum _ fun n _ ↦ mul_nonneg (hG _) (ha0 n))
    calc _ ≤ ∑ j ∈ S' with v j - (L + 1) = n, G (L + 1 + n) * ‖y j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have h2 := hS'v j (Finset.mem_filter.1 hj).1
          rw [(Finset.mem_filter.1 hj).2] at h2
          have := hw j
          rw [h2] at this
          gcongr
      _ = G (L + 1 + n) * ∑ j ∈ S' with v j - (L + 1) = n, ‖y j‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
            fun _ _ _ ↦ sq_nonneg _) (hlayer S n)) (hG _)
          intro j hj
          have h2 := hS'v j (Finset.mem_filter.1 hj).1
          rw [(Finset.mem_filter.1 hj).2] at h2
          exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hj).1).1, h2⟩
  exact ⟨summable_of_sum_le h0 key, (summable_of_sum_le h0 key).tsum_le_of_sum_le key⟩

/-- **The size of the tail**: if `G` grows at most by the factor `K` in one step and
`2 K y² ≤ (m + 2)²`, the tail is at most twice its first term. For `G l = l^p` one can take
`K = 2^p`. -/
theorem summable_and_tsum_tail_le {G : ℕ → ℝ} (hG : ∀ n, 0 ≤ G n) {k m : ℕ} {K y : ℝ}
    (hK : ∀ l, k + m < l → G (l + 1) ≤ K * G l) (hy : 2 * K * y ^ 2 ≤ (m + 2) ^ 2) :
    Summable (fun l ↦ G (k + (m + 1 + l)) * (y ^ (m + 1 + l) / (m + 1 + l)!) ^ 2) ∧
      ∑' l, G (k + (m + 1 + l)) * (y ^ (m + 1 + l) / (m + 1 + l)!) ^ 2 ≤
        2 * (G (k + (m + 1)) * (y ^ (m + 1) / (m + 1)!) ^ 2) := by
  set u : ℕ → ℝ := fun l ↦ G (k + (m + 1 + l)) * (y ^ (m + 1 + l) / (m + 1 + l)!) ^ 2 with hu
  have hu0 : ∀ l, 0 ≤ u l := fun l ↦ mul_nonneg (hG _) (sq_nonneg _)
  have hstep : ∀ l, u (l + 1) ≤ 1 / 2 * u l := fun l ↦ by
    have h1 : ((m + 1 + (l + 1))! : ℝ) = (m + 1 + l + 1) * (m + 1 + l)! := by
      rw [← add_assoc, Nat.factorial_succ]; push_cast; ring
    have h2 := hK (k + (m + 1 + l)) (by omega)
    have h3 : K * y ^ 2 / (m + 1 + l + 1) ^ 2 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : ((m : ℝ) + 2) ^ 2 ≤ (m + 1 + l + 1) ^ 2 := by
        have := (Nat.cast_nonneg l : (0 : ℝ) ≤ l)
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      linarith
    calc u (l + 1) = G (k + (m + 1 + l) + 1) *
          ((y ^ (m + 1 + l) / (m + 1 + l)!) ^ 2 * (y ^ 2 / (m + 1 + l + 1) ^ 2)) := by
          simp only [hu]
          rw [h1, show m + 1 + (l + 1) = m + 1 + l + 1 by ring, ← add_assoc, pow_succ y (m + 1 + l)]
          field_simp
      _ ≤ K * G (k + (m + 1 + l)) *
          ((y ^ (m + 1 + l) / (m + 1 + l)!) ^ 2 * (y ^ 2 / (m + 1 + l + 1) ^ 2)) := by gcongr
      _ = K * y ^ 2 / (m + 1 + l + 1) ^ 2 * u l := by simp only [hu]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (hu0 l)
  have hgeo : ∀ l, u l ≤ u 0 * (1 / 2) ^ l := fun l ↦ by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ]; linarith [hstep l]
  have hs := Summable.of_nonneg_of_le hu0 hgeo (summable_geometric_two.mul_left (u 0))
  refine ⟨hs, (hs.tsum_le_tsum hgeo (summable_geometric_two.mul_left (u 0))).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_two, mul_comm]

/-- The condition on the cutoff in `ManyBody.summable_and_tsum_tail_le` for functions that grow at
most as fast as a square, `K ≤ 4`, follows from `m ≥ e² y`. -/
theorem two_mul_mul_sq_le_of_exp_le {K y : ℝ} (hK : K ≤ 4) (hy : 0 ≤ y) {m : ℕ}
    (hm : Real.exp 2 * y ≤ m) : 2 * K * y ^ 2 ≤ (m + 2) ^ 2 := by
  have h1 : 3 * y ≤ m := (mul_le_mul_of_nonneg_right
    (by linarith [Real.add_one_le_exp 2]) hy).trans hm
  have h2 : (3 * y) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  nlinarith [sq_nonneg y, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

end Expectation

/-! ### The truncation error -/

section Truncation

variable {κ M τ I ι : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {D : I → Module.End ℂ M} {T : τ → Module.End ℂ M} {c : τ → ℝ} {ω : I → κ → ℝ}
  {r : I → Finset τ} {f : ι → κ → ℕ} {s : ι → Finset τ}
  {rel : τ → τ → Prop} [Fintype τ] [Fintype I]

/-- **The part of a state outside a cutoff of finitely many heights** of the set `X`, in the
untruncated evolution: its norm squared is at most `|X| ((χ|t|)^{n+1}/(n+1)!)² ‖x‖²` for heights
greater than `k + n`. -/
theorem IsGeneratedBy.norm_sub_starProjection_sup_sq_le {U : UnitaryFlow ℓ²(κ, ℂ)}
    (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a)) (h : ChargeTerms b D T c ω r f s rel)
    {χ : ℝ} (X : Finset ι) (hχ : ∀ i ∈ X, ∑ a ∈ s i, c a ≤ χ) {k : ℕ} {x : ℓ²(κ, ℂ)}
    (hx : ∀ i ∈ X, x ∈ cutoffSpace fun j ↦ f i j ≤ k) (n : ℕ) (t : ℝ) :
    ‖U t x - (cutoffSpace fun j ↦ (X.sup fun i ↦ f i j) < k + (n + 1)).starProjection (U t x)‖ ^ 2 ≤
      X.card * ((χ * |t|) ^ (n + 1) / (n + 1)!) ^ 2 * ‖x‖ ^ 2 := by
  classical
  let K : X → Submodule ℂ ℓ²(κ, ℂ) := fun i ↦ cutoffSpace fun j ↦ f i j ≤ k + n
  have h1 := norm_sub_starProjection_iInf_sq_le (K := K)
    (fun i j z ↦ starProjection_cutoffSpace_comm _ _ z) (U t x)
  have h2 : (cutoffSpace fun j ↦ (X.sup fun i ↦ f i j) < k + (n + 1)) = ⨅ i, K i := by
    rw [iInf_cutoffSpace]
    congr 1; funext j
    exact propext (Nat.lt_succ_iff.trans (Finset.sup_le_iff.trans
      ⟨fun h i ↦ h i i.property, fun h i hi ↦ h ⟨i, hi⟩⟩))
  rw [starProjection_congr h2]
  refine h1.trans ((Finset.sum_le_sum (g := fun _ ↦
    ((χ * |t|) ^ (n + 1) / (n + 1)!) ^ 2 * ‖x‖ ^ 2) fun i _ ↦ ?_).trans_eq ?_)
  · rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((hU.leakage h.isDiagonalAddTerms (h.height i)
      (hx i i.property) n t).trans ?_) 2
    have := Finset.sum_nonneg fun a (_ : a ∈ s i) ↦ h.nonneg a
    have := hχ i i.property
    gcongr
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_assoc]

omit [Fintype τ] [Fintype I] in
/-- **The truncated terms preserve the cutoff of a single height**: the evolution with a sum of
diagonal terms and of terms truncated at `L` preserves the states with `f_i ≤ L`, whatever the other
heights are. -/
theorem ChargeTerms.preserves_truncated_height (h : ChargeTerms b D T c ω r f s rel)
    {L : ℕ} [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L] (sD : Finset I) (sT : Finset τ)
    {V : UnitaryFlow ℓ²(κ, ℂ)}
    (hV : IsGeneratedBy b V (∑ i ∈ sD, D i + ∑ a ∈ sT, ChargeTerms.truncatedTerm b T f s L a))
    (i : ι) : V.Preserves (cutoffSpace fun j ↦ f i j ≤ L) := by
  have hTb := IsL2Bounded.sum sT fun a _ ↦ h.isL2Bounded_truncatedTerm L a
  have hTs : ∀ x y, basisInner b ((∑ a ∈ sT, ChargeTerms.truncatedTerm b T f s L a) x) y =
      basisInner b x ((∑ a ∈ sT, ChargeTerms.truncatedTerm b T f s L a) y) := fun x y ↦ by
    simp only [LinearMap.sum_apply, map_sum, ChargeTerms.truncatedTerm,
      basisInner_cutoff _ (h.symm _)]
  rw [hV.eq_perturb (ω := fun k ↦ ∑ i ∈ sD, ω i k) (fun k ↦ by
    simp only [LinearMap.add_apply, LinearMap.sum_apply, h.diag, Finset.sum_smul,
      Complex.ofReal_sum]) hTb (isSymmetric_extendL2 hTb hTs)]
  refine (preserves_cutoffSpace _ _).perturb _ (fun y hy ↦ extendL2_mem_cutoffSpace hTb
    (fun k hk j hj ↦ ?_) hy)
  rw [LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply] at hj
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  by_cases hi : a ∈ s i
  · rw [truncatedTerm, repr_cutoffEnd_mul_mul] at ha
    split_ifs at ha with h1 h2
    · exact h1 i hi
    · exact absurd rfl ha
    · exact absurd rfl ha
  · rw [h.height_eq hi (ChargeTerms.repr_truncatedTerm_ne_zero L ha)]
    exact hk

section Bounded

variable {χ : ℝ} {k m : ℕ} {U : UnitaryFlow ℓ²(κ, ℂ)} {S₀ : Set τ}
  {w : κ → ℝ} {X : Finset ι} {G : ℕ → ℝ} {x y : ℓ²(κ, ℂ)} {t η : ℝ}

/-- **Unbounded observables from bounded ones.** Let `U` be generated by `H = ∑_i D_i + ∑_a T_a`,
and let `y` be a state, such as the result of a simulation, whose heights in the finite set `X` are
at most `Λ = k + m`. Suppose that `|⟨U(t)x, O U(t)x⟩ - ⟨y, O y⟩| ≤ η ‖O‖ ‖x‖²` for every bounded
observable `O` from which the terms outside `S₀` are away.

Let `w` be a real function of the configuration with `|w| ≤ G(max_{i ∈ X} f_i)` for an increasing
`G ≥ 0`, and let the terms outside `S₀` change neither `w` nor the heights in `X`. If the state `x`
has the heights in `X` at most `k`, and the terms that change one of them have total norm at most
`χ`, the expectation value of `w` in the state `U(t) x` converges, if the series below does, and
differs from that in the state `y` by at most
`(η G(Λ) + |X| ∑_{l > m} G(k + l) ((χ|t|)^l/l!)²) ‖x‖²`. -/
theorem IsGeneratedBy.abs_tsum_sub_tsum_le_of_bounded
    (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a)) (h : ChargeTerms b D T c ω r f s rel)
    (hη : 0 ≤ η) (hO : ∀ O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), (∀ a ∉ S₀, IsAwayFrom b T ω r f s O a) →
      ‖⟪U t x, O (U t x)⟫_ℂ - ⟪y, O y⟫_ℂ‖ ≤ η * ‖O‖ * ‖x‖ ^ 2)
    (hχ : ∀ i ∈ X, ∑ a ∈ s i, c a ≤ χ) (hG0 : 0 ≤ G 0) (hG : Monotone G)
    (hw : ∀ j, |w j| ≤ G (X.sup fun i ↦ f i j)) (hX : ∀ i ∈ X, ↑(s i) ⊆ S₀)
    (hwT : ∀ a ∉ S₀, ∀ l j, b.repr (T a (b l)) j ≠ 0 → w j = w l)
    (hx : ∀ i ∈ X, x ∈ cutoffSpace fun j ↦ f i j ≤ k)
    (hy : ∀ i ∈ X, y ∈ cutoffSpace fun j ↦ f i j ≤ k + m)
    (hs : Summable fun l ↦ G (k + (m + 1 + l)) * ((χ * |t|) ^ (m + 1 + l) / (m + 1 + l)!) ^ 2) :
    Summable (fun j ↦ w j * ‖U t x j‖ ^ 2) ∧
    |∑' j, w j * ‖U t x j‖ ^ 2 - ∑' j, w j * ‖y j‖ ^ 2| ≤ (η * G (k + m) +
      X.card * ∑' l, G (k + (m + 1 + l)) * ((χ * |t|) ^ (m + 1 + l) / (m + 1 + l)!) ^ 2) *
        ‖x‖ ^ 2 := by
  classical
  have hGn : ∀ l, 0 ≤ G l := fun l ↦ hG0.trans (hG (Nat.zero_le l))
  set v : κ → ℕ := fun j ↦ X.sup fun i ↦ f i j with hv
  -- the observable cut off
  set w' : κ → ℝ := fun j ↦ if v j ≤ k + m then w j else 0 with hw'
  have hw'G : ∀ j, |w' j| ≤ G (k + m) := fun j ↦ by
    simp only [hw']
    split_ifs with hj
    · exact (hw j).trans (hG hj)
    · simpa using hGn _
  set A : Module.End ℂ M := b.constr ℂ fun k ↦ (w' k : ℂ) • b k with hA
  have hAd : ∀ k, A (b k) = (w' k : ℂ) • b k := fun k ↦ b.constr_basis ℂ _ k
  have hAb : IsL2Bounded b A (G (k + m)) := isL2Bounded_of_diagonal hAd (hGn _) hw'G
  have hAm := isMultiplication_extendL2 hAd hAb
  have hAn : ‖extendL2 b A‖ ≤ G (k + m) := norm_extendL2_le (hGn _) hAb
  have h1 := hO (extendL2 b A) fun a ha ↦ h.isAwayFrom_of_diagonal hAd hAb fun l j hj ↦ by
    have h2 : v j = v l := Finset.sup_congr rfl fun i hi ↦
      h.height_eq (fun hai ↦ ha (hX i hi hai)) hj
    simp only [hw', h2, hwT a ha l j hj]
  rw [hAm.inner_eq_tsum, hAm.inner_eq_tsum, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at h1
  -- the heights of `y` do not exceed the cutoff
  have h2 : y ∈ cutoffSpace fun j ↦ v j ≤ k + m := fun j hj ↦ by
    obtain ⟨i, hi, hij⟩ : ∃ i ∈ X, ¬f i j ≤ k + m := by
      by_contra! h3
      exact hj (Finset.sup_le h3)
    exact hy i hi j hij
  have h3 : ∑' j, w' j * ‖y j‖ ^ 2 = ∑' j, w j * ‖y j‖ ^ 2 := tsum_mul_norm_sq_eq_of_mem h2 w
  rw [h3] at h1
  -- the tail
  have hs' : Summable fun l ↦ G (k + m + 1 + l) *
      (X.card * ((χ * |t|) ^ (m + 1 + l) / (m + 1 + l)!) ^ 2 * ‖x‖ ^ 2) := by
    refine (hs.mul_left (X.card * ‖x‖ ^ 2)).congr fun l ↦ ?_
    rw [show k + m + 1 + l = k + (m + 1 + l) by ring]; ring
  obtain ⟨h4, h5⟩ := summable_tail_and_tsum_le (v := v) (L := k + m) hGn hw (y := U t x)
    (fun l ↦ by
      have h6 := hU.norm_sub_starProjection_sup_sq_le h X hχ hx (m + l) t
      rw [show k + (m + l + 1) = k + m + 1 + l by ring, show m + l + 1 = m + 1 + l by ring] at h6
      exact h6) hs'
  have h7 : Summable fun j ↦ w' j * ‖U t x j‖ ^ 2 := by
    refine Summable.of_norm_bounded ((LGT.FluxTail.hasSum_norm_sq (U t x)).summable.mul_left
      (G (k + m)))
      fun j ↦ ?_
    rw [norm_mul, norm_pow, norm_norm, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hw'G j) (sq_nonneg _)
  have h8 : ∀ j, ‖(if v j ≤ k + m then 0 else w j) * ‖U t x j‖ ^ 2‖ ≤
      if v j ≤ k + m then 0 else |w j| * ‖U t x j‖ ^ 2 := fun j ↦ by
    rw [norm_mul, norm_pow, norm_norm, Real.norm_eq_abs]
    split_ifs
    · simp
    · exact le_rfl
  have h9 : ∀ j, w' j * ‖U t x j‖ ^ 2 + (if v j ≤ k + m then 0 else w j) * ‖U t x j‖ ^ 2 =
      w j * ‖U t x j‖ ^ 2 := fun j ↦ by
    simp only [hw']; split_ifs <;> ring
  have h10 := Summable.of_norm_bounded h4 h8
  refine ⟨(h7.add h10).congr h9, ?_⟩
  rw [← tsum_congr h9, h7.tsum_add h10, add_sub_right_comm, add_mul]
  refine (abs_add_le _ _).trans (add_le_add (h1.trans (by gcongr)) ?_)
  refine (tsum_of_norm_bounded h4.hasSum h8).trans (h5.trans_eq ?_)
  rw [← tsum_mul_left, ← tsum_mul_right]
  refine tsum_congr fun l ↦ ?_
  rw [show k + m + 1 + l = k + (m + 1 + l) by ring]; ring

/-- **Unbounded observables from bounded ones, with the tail estimated.** In the situation of
`ManyBody.IsGeneratedBy.abs_tsum_sub_tsum_le_of_bounded`, let `G` grow by at most the factor `K` in
one step beyond the cutoff `Λ = k + m`, such as `K = 2^p` for `G(l) = l^p`. If `m ≥ e² χ|t|` and
`(m + 2)² ≥ 2 K (χ|t|)²`, the expectation values of `w` in the states `U(t) x` and `y` differ by at
most `(η G(Λ) + 2 |X| e^{-2(m+1)} G(Λ + 1)) ‖x‖²`. -/
theorem IsGeneratedBy.abs_tsum_sub_tsum_le_of_bounded_of_le
    (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a)) (h : ChargeTerms b D T c ω r f s rel)
    (hη : 0 ≤ η) (hO : ∀ O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), (∀ a ∉ S₀, IsAwayFrom b T ω r f s O a) →
      ‖⟪U t x, O (U t x)⟫_ℂ - ⟪y, O y⟫_ℂ‖ ≤ η * ‖O‖ * ‖x‖ ^ 2) (hχ0 : 0 ≤ χ)
    (hχ : ∀ i ∈ X, ∑ a ∈ s i, c a ≤ χ) (hG0 : 0 ≤ G 0) (hG : Monotone G)
    (hw : ∀ j, |w j| ≤ G (X.sup fun i ↦ f i j)) (hX : ∀ i ∈ X, ↑(s i) ⊆ S₀)
    (hwT : ∀ a ∉ S₀, ∀ l j, b.repr (T a (b l)) j ≠ 0 → w j = w l)
    (hx : ∀ i ∈ X, x ∈ cutoffSpace fun j ↦ f i j ≤ k)
    (hy : ∀ i ∈ X, y ∈ cutoffSpace fun j ↦ f i j ≤ k + m) (hm : Real.exp 2 * (χ * |t|) ≤ m)
    {K : ℝ} (hK : ∀ l, k + m < l → G (l + 1) ≤ K * G l)
    (hKm : 2 * K * (χ * |t|) ^ 2 ≤ (m + 2) ^ 2) :
    |∑' j, w j * ‖U t x j‖ ^ 2 - ∑' j, w j * ‖y j‖ ^ 2| ≤
      (η * G (k + m) + 2 * X.card * Real.exp (-(2 * (m + 1))) * G (k + (m + 1))) * ‖x‖ ^ 2 := by
  have hGn : ∀ l, 0 ≤ G l := fun l ↦ hG0.trans (hG (Nat.zero_le l))
  obtain ⟨hs, hs'⟩ := summable_and_tsum_tail_le hGn (k := k) hK hKm
  refine (hU.abs_tsum_sub_tsum_le_of_bounded h hη hO hχ hG0 hG hw hX hwT hx hy hs).2.trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (sq_nonneg _))
  have h1 := pow_div_factorial_le_exp_neg (y := χ * |t|) (by positivity) (M := m + 1)
    (by push_cast; linarith)
  have h2 : ((χ * |t|) ^ (m + 1) / (m + 1)!) ^ 2 ≤ Real.exp (-(2 * (m + 1))) := by
    refine (pow_le_pow_left₀ (by positivity) h1 2).trans_eq ?_
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  calc _ ≤ X.card * (2 * (G (k + (m + 1)) * Real.exp (-(2 * (m + 1))))) := by
        have := hGn (k + (m + 1))
        exact mul_le_mul_of_nonneg_left (hs'.trans (by gcongr)) (Nat.cast_nonneg _)
    _ = _ := by ring

end Bounded

variable [Finite ι] [DecidableRel rel] {χ g : ℝ} {k m R n : ℕ} {d : τ → ℕ} {t₀ : Set τ}
  [DecidablePred (· ∈ t₀)] [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ k + m]
  {U U' : UnitaryFlow ℓ²(κ, ℂ)}

/-- **The truncation error of an unbounded local observable, independent of the volume.** Let `U` be
generated by `H = ∑_i D_i + ∑_a T_a` and `U'` by the Hamiltonian with the terms truncated at heights
`Λ = k + m`, under the hypotheses of
`ManyBody.IsGeneratedBy.norm_inner_sub_inner_truncation_le`. Let `w` be a real function of the
configuration such that

* `|w| ≤ G(max_{i ∈ X} f_i)` for a finite set `X` of heights and an increasing `G ≥ 0`;
* the terms outside the set `t₀` change neither `w` nor the heights in `X`.

For a state `x` of heights at most `k` the expectation value of `w` in the state `U(t) x` converges,
if the series below does, and differs from that in the state `U'(t) x` by at most
`(4 G(Λ) (√n ∑_{a : d_a < R} c_a |t| (χ|t|)^m/(m+1)! + ∑_{a ∈ t₀} c_a |t| e^{2μg|t|}/μ^R) +
  |X| ∑_{l > m} G(k + l) ((χ|t|)^l/l!)²) ‖x‖²`. -/
theorem IsGeneratedBy.abs_tsum_sub_tsum_truncation_le
    (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a)) (h : ChargeTerms b D T c ω r f s rel)
    (hU' : IsGeneratedBy b U' (∑ i, D i + ∑ a, ChargeTerms.truncatedTerm b T f s (k + m) a))
    (hχ0 : 0 ≤ χ) (hχ : ∀ i, ∑ a ∈ s i, c a ≤ χ)
    (hn : ∀ a, {i | a ∈ s i}.ncard ≤ n) (hrel : ∀ a a', rel a a' → rel a' a) (hg0 : 0 ≤ g)
    (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hd : ∀ a a', rel a a' → d a' ≤ d a + 1)
    (hdO : ∀ a ∈ t₀, d a = 0) {w : κ → ℝ} {X : Finset ι} {G : ℕ → ℝ} (hG0 : 0 ≤ G 0)
    (hG : Monotone G) (hw : ∀ j, |w j| ≤ G (X.sup fun i ↦ f i j)) (hX : ∀ i ∈ X, ↑(s i) ⊆ t₀)
    (hwT : ∀ a ∉ t₀, ∀ l j, b.repr (T a (b l)) j ≠ 0 → w j = w l) {μ : ℝ}
    (hμ : 1 ≤ μ) {x : ℓ²(κ, ℂ)} (hx : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ k) (t : ℝ)
    (hs : Summable fun l ↦ G (k + (m + 1 + l)) * ((χ * |t|) ^ (m + 1 + l) / (m + 1 + l)!) ^ 2) :
    Summable (fun j ↦ w j * ‖U t x j‖ ^ 2) ∧
    |∑' j, w j * ‖U t x j‖ ^ 2 - ∑' j, w j * ‖U' t x j‖ ^ 2| ≤
      (4 * G (k + m) * (√n * (∑ a with d a < R, c a) * (|t| * (χ * |t|) ^ m / (m + 1)!) +
        (∑ a with a ∈ t₀, c a) * (|t| * (Real.exp (2 * (μ * g) * |t|) / μ ^ R))) +
        X.card * ∑' l, G (k + (m + 1 + l)) *
          ((χ * |t|) ^ (m + 1 + l) / (m + 1 + l)!) ^ 2) * ‖x‖ ^ 2 := by
  have h1 : 0 ≤ 4 * (√n * (∑ a with d a < R, c a) * (|t| * (χ * |t|) ^ m / (m + 1)!) +
      (∑ a with a ∈ t₀, c a) * (|t| * (Real.exp (2 * (μ * g) * |t|) / μ ^ R))) := by
    have h2 := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ.filter fun a ↦ d a < R) ↦ h.nonneg a
    have h3 := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ.filter (· ∈ t₀)) ↦ h.nonneg a
    have : 0 < μ := zero_lt_one.trans_le hμ
    positivity
  obtain ⟨h2, h3⟩ := hU.abs_tsum_sub_tsum_le_of_bounded h h1 (fun O hO ↦
    (hU.norm_inner_sub_inner_truncation_le (R := R) h hU' hχ0 hχ hn hrel hg0 hg hd hdO hO hμ hx
      t).trans_eq (by ring))
    (fun i _ ↦ hχ i) hG0 hG hw hX hwT (fun i _ ↦ hx i) (fun i _ ↦
      h.preserves_truncated_height _ _ hU' i t x
        (monotone_cutoffSpace (f i) (Nat.le_add_right k m) (hx i))) hs
  exact ⟨h2, h3.trans_eq (by ring)⟩

/-- **The cutoff for an unbounded local observable, independent of the volume.** In the situation of
`ManyBody.IsGeneratedBy.abs_tsum_sub_tsum_truncation_le`, let `G` grow by at most the factor `K` in
one step beyond the cutoff `Λ = k + m`, such as `K = 2^p` for `G(l) = l^p`. The error is at most
`(ε G(Λ) + 2 |X| e^{-2(m+1)} G(Λ + 1)) ‖x‖²` if `R ≥ 2 e g|t| + log(8 ∑_{a ∈ t₀} c_a |t| / ε)`,
`m ≥ e² χ|t|`, `m ≥ log(8 √n ∑_{a : d_a < R} c_a |t| / ε)` and `(m + 2)² ≥ 2 K (χ|t|)²`. -/
theorem IsGeneratedBy.abs_tsum_sub_tsum_truncation_le_of_le
    (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a)) (h : ChargeTerms b D T c ω r f s rel)
    (hU' : IsGeneratedBy b U' (∑ i, D i + ∑ a, ChargeTerms.truncatedTerm b T f s (k + m) a))
    (hχ0 : 0 ≤ χ) (hχ : ∀ i, ∑ a ∈ s i, c a ≤ χ)
    (hn : ∀ a, {i | a ∈ s i}.ncard ≤ n) (hrel : ∀ a a', rel a a' → rel a' a) (hg0 : 0 ≤ g)
    (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hd : ∀ a a', rel a a' → d a' ≤ d a + 1)
    (hdO : ∀ a ∈ t₀, d a = 0) {w : κ → ℝ} {X : Finset ι} {G : ℕ → ℝ} (hG0 : 0 ≤ G 0)
    (hG : Monotone G) (hw : ∀ j, |w j| ≤ G (X.sup fun i ↦ f i j)) (hX : ∀ i ∈ X, ↑(s i) ⊆ t₀)
    (hwT : ∀ a ∉ t₀, ∀ l j, b.repr (T a (b l)) j ≠ 0 → w j = w l)
    {x : ℓ²(κ, ℂ)} (hx : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ k) {t ε K : ℝ} (hε : 0 < ε)
    (hR : 2 * Real.exp 1 * g * |t| +
      Real.log (8 * (∑ a with a ∈ t₀, c a) * |t| / ε) ≤ R)
    (hm : Real.exp 2 * (χ * |t|) ≤ m)
    (hm' : Real.log (8 * √n * (∑ a with d a < R, c a) * |t| / ε) ≤ m)
    (hK : ∀ l, k + m < l → G (l + 1) ≤ K * G l)
    (hKm : 2 * K * (χ * |t|) ^ 2 ≤ (m + 2) ^ 2) :
    |∑' j, w j * ‖U t x j‖ ^ 2 - ∑' j, w j * ‖U' t x j‖ ^ 2| ≤
      (ε * G (k + m) + 2 * X.card * Real.exp (-(2 * (m + 1))) * G (k + (m + 1))) * ‖x‖ ^ 2 :=
  hU.abs_tsum_sub_tsum_le_of_bounded_of_le h hε.le (fun _ hO ↦
    hU.norm_inner_sub_inner_truncation_le_of_le h hU' hχ0 hχ hn hrel hg0 hg hd hdO hO hx hε hR hm
      hm') hχ0 (fun i _ ↦ hχ i) hG0 hG hw hX hwT (fun i _ ↦ hx i) (fun i _ ↦
      h.preserves_truncated_height _ _ hU' i t x
        (monotone_cutoffSpace (f i) (Nat.le_add_right k m) (hx i))) hm hK hKm

/-- **The truncation error of an unbounded local observable that is not diagonal.** In the situation
of `ManyBody.IsGeneratedBy.abs_tsum_sub_tsum_truncation_le`, let `A` be an operator on the finite
linear combinations of configurations and `P_l` the projection onto the configurations of the
heights in `X` at most `l`, with `‖P_l A P_l‖ ≤ G(l)`. Let `A` commute with the terms outside `t₀`
and preserve the energies and heights that they change, and let these terms preserve the heights in
`X`. The expectation values of `P_l A P_l` in the state `U(t) x` converge as `l → ∞`, and the limit
differs from the expectation value of `P_Λ A P_Λ` in the state `U'(t) x` by at most
`(4 G(Λ) (√n ∑_{a : d_a < R} c_a |t| (χ|t|)^m/(m+1)! + ∑_{a ∈ t₀} c_a |t| e^{2μg|t|}/μ^R) +
  2 √|X| ∑_{l > m} G(k + l) (χ|t|)^l/l!) ‖x‖²`.
The state `U'(t) x` has no heights above `Λ` (`ManyBody.ChargeTerms.preserves_truncated_height`), so
that any larger cutoff of `A` has the same expectation value there. -/
theorem IsGeneratedBy.exists_tendsto_inner_and_norm_sub_le
    (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a)) (h : ChargeTerms b D T c ω r f s rel)
    (hU' : IsGeneratedBy b U' (∑ i, D i + ∑ a, ChargeTerms.truncatedTerm b T f s (k + m) a))
    (hχ0 : 0 ≤ χ) (hχ : ∀ i, ∑ a ∈ s i, c a ≤ χ)
    (hn : ∀ a, {i | a ∈ s i}.ncard ≤ n) (hrel : ∀ a a', rel a a' → rel a' a) (hg0 : 0 ≤ g)
    (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hd : ∀ a a', rel a a' → d a' ≤ d a + 1)
    (hdO : ∀ a ∈ t₀, d a = 0) {A : Module.End ℂ M} {X : Finset ι} {G : ℕ → ℝ}
    (hG : ∀ l, 0 ≤ G l) [∀ l, DecidablePred fun j ↦ (X.sup fun i ↦ f i j) ≤ l]
    (hA : ∀ l, IsL2Bounded b (cutoffEnd b (fun j ↦ (X.sup fun i ↦ f i j) ≤ l) * A *
      cutoffEnd b fun j ↦ (X.sup fun i ↦ f i j) ≤ l) (G l)) (hX : ∀ i ∈ X, ↑(s i) ⊆ t₀)
    (hAc : ∀ a ∉ t₀, Commute (T a) A)
    (hAq : ∀ a ∉ t₀, ∀ i, a ∈ r i → ∀ l j, b.repr (A (b l)) j ≠ 0 → ω i j = ω i l)
    (hAf : ∀ a ∉ t₀, ∀ i, a ∈ s i → ∀ l j, b.repr (A (b l)) j ≠ 0 → f i j = f i l) {μ : ℝ}
    (hμ : 1 ≤ μ) {x : ℓ²(κ, ℂ)} (hx : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ k) (t : ℝ)
    (hs : Summable fun l ↦ G (k + (m + 1 + l)) * ((χ * |t|) ^ (m + 1 + l) / (m + 1 + l)!)) :
    ∃ e : ℂ, Filter.Tendsto (fun l ↦ ⟪U t x, extendL2 b
        (cutoffEnd b (fun j ↦ (X.sup fun i ↦ f i j) ≤ l) * A *
          cutoffEnd b fun j ↦ (X.sup fun i ↦ f i j) ≤ l) (U t x)⟫_ℂ) Filter.atTop (nhds e) ∧
      ‖e - ⟪U' t x, extendL2 b (cutoffEnd b (fun j ↦ (X.sup fun i ↦ f i j) ≤ k + m) * A *
          cutoffEnd b fun j ↦ (X.sup fun i ↦ f i j) ≤ k + m) (U' t x)⟫_ℂ‖ ≤
        (4 * G (k + m) * (√n * (∑ a with d a < R, c a) * (|t| * (χ * |t|) ^ m / (m + 1)!) +
          (∑ a with a ∈ t₀, c a) * (|t| * (Real.exp (2 * (μ * g) * |t|) / μ ^ R))) +
          2 * √X.card * ∑' l, G (k + (m + 1 + l)) *
            ((χ * |t|) ^ (m + 1 + l) / (m + 1 + l)!)) * ‖x‖ ^ 2 := by
  classical
  set v : κ → ℕ := fun j ↦ X.sup fun i ↦ f i j with hv
  set P : ℕ → Module.End ℂ M := fun l ↦ cutoffEnd b fun j ↦ v j ≤ l with hP
  set O : ℕ → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := fun l ↦ extendL2 b (P l * A * P l) with hO
  have hOn : ∀ l, ‖O l‖ ≤ G l := fun l ↦ norm_extendL2_le (hG l) (hA l)
  have haway : ∀ a ∉ t₀, IsAwayFrom b T ω r f s (O (k + m)) a := fun a ha ↦ by
    have hTP : Commute (T a) (P (k + m)) := (commute_cutoffEnd_of_iff fun l j hj ↦ by
      have h2 : v j = v l := Finset.sup_congr rfl fun i hi ↦
        h.height_eq (fun hai ↦ ha (hX i hi hai)) hj
      rw [h2]).symm
    have hrepr : ∀ l j, O (k + m) (toL2 b (b l)) j ≠ 0 → b.repr (A (b l)) j ≠ 0 := fun l j hj ↦ by
      change extendL2 b _ (toL2 b (b l)) j ≠ 0 at hj
      rw [extendL2_toL2 (hA (k + m)), toL2_apply, repr_cutoffEnd_mul_mul] at hj
      split_ifs at hj
      · exact hj
      · exact absurd rfl hj
      · exact absurd rfl hj
    refine ⟨?_, fun i hi l j hj ↦ hAq a ha i hi l j (hrepr l j hj),
      fun i hi l j hj ↦ hAf a ha i hi l j (hrepr l j hj)⟩
    change extendL2 b _ * extendL2 b _ = extendL2 b _ * extendL2 b _
    rw [← extendL2_mul (h.nonneg a) (h.bounded a) (hA (k + m)),
      ← extendL2_mul (hG _) (hA (k + m)) (h.bounded a),
      ((hTP.mul_right (hAc a ha)).mul_right hTP).eq]
  have h1 := hU.norm_inner_sub_inner_truncation_le (R := R) h hU' hχ0 hχ hn hrel hg0 hg hd hdO
    haway hμ hx t
  -- the increments of the cut off expectation value
  set ψ := U t x with hψ
  have hψn : ‖ψ‖ = ‖x‖ := (U t).norm_map x
  have hinc : ∀ l, ⟪ψ, O l ψ⟫_ℂ = ⟪(cutoffSpace fun j ↦ v j ≤ l).starProjection ψ,
      O (l + 1) ((cutoffSpace fun j ↦ v j ≤ l).starProjection ψ)⟫_ℂ := fun l ↦ by
    have h2 : O l = Leakage.compress (cutoffSpace fun j ↦ v j ≤ l) (O (l + 1)) := by
      rw [← extendL2_cutoff (hG _) (hA (l + 1))]
      change extendL2 b (P l * A * P l) = extendL2 b (P l * (P (l + 1) * A * P (l + 1)) * P l)
      have h3 : P l * P (l + 1) = P l := b.ext fun j ↦ by
        simp only [hP, mul_apply_eq_comp, cutoffEnd_basis]
        by_cases hj : v j ≤ l
        · rw [ite_eq_left (hj.trans (Nat.le_succ l)), cutoffEnd_basis, ite_eq_left hj]
        · rw [ite_eq_right hj]
          split_ifs
          · rw [cutoffEnd_basis, ite_eq_right hj]
          · rw [map_zero]
      have h4 : P (l + 1) * P l = P l := b.ext fun j ↦ by
        simp only [hP, mul_apply_eq_comp, cutoffEnd_basis]
        by_cases hj : v j ≤ l
        · rw [ite_eq_left hj, cutoffEnd_basis, ite_eq_left (hj.trans (Nat.le_succ l))]
        · rw [ite_eq_right hj, map_zero]
      rw [show P l * (P (l + 1) * A * P (l + 1)) * P l =
        (P l * P (l + 1)) * A * (P (l + 1) * P l) by noncomm_ring, h3, h4]
    rw [h2]
    exact (Submodule.inner_starProjection_left_eq_right _ _ _).symm
  -- the part of the state outside the cutoffs
  have hout : ∀ l, ‖ψ - (cutoffSpace fun j ↦ v j ≤ k + m + l).starProjection ψ‖ ≤
      √X.card * ((χ * |t|) ^ (m + 1 + l) / (m + 1 + l)!) * ‖x‖ := fun l ↦ by
    have h3 := hU.norm_sub_starProjection_sup_sq_le h X (fun i _ ↦ hχ i) (fun i _ ↦ hx i) (m + l) t
    have h4 : (cutoffSpace fun j ↦ v j ≤ k + m + l) =
        cutoffSpace fun j ↦ (X.sup fun i ↦ f i j) < k + (m + l + 1) := by
      congr 1; funext j; exact propext (by
        change v j ≤ _ ↔ v j < _; omega)
    rw [show m + l + 1 = m + 1 + l by ring] at h3 h4
    rw [starProjection_congr h4]
    refine (abs_le_of_sq_le_sq' (h3.trans_eq ?_) (by positivity)).2
    rw [mul_pow _ ‖x‖, mul_pow (√_), Real.sq_sqrt (Nat.cast_nonneg _)]
  have hdist : ∀ l, dist ⟪ψ, O (k + m + l) ψ⟫_ℂ ⟪ψ, O (k + m + (l + 1)) ψ⟫_ℂ ≤
      G (k + (m + 1 + l)) * ((χ * |t|) ^ (m + 1 + l) / (m + 1 + l)!) *
        (2 * √X.card * ‖x‖ ^ 2) := fun l ↦ by
    have h3 := norm_inner_apply_sub_le (O (k + m + l + 1))
      ((cutoffSpace fun j ↦ v j ≤ k + m + l).starProjection ψ) ψ
    have h4 : ‖(cutoffSpace fun j ↦ v j ≤ k + m + l).starProjection ψ‖ ≤ ‖x‖ :=
      ((cutoffSpace _).norm_starProjection_apply_le _).trans_eq hψn
    have h5 := hOn (k + m + l + 1)
    rw [dist_eq_norm, hinc]
    refine h3.trans ?_
    rw [norm_sub_rev, hψn]
    calc _ ≤ G (k + m + l + 1) * (‖x‖ + ‖x‖) *
          (√X.card * ((χ * |t|) ^ (m + 1 + l) / (m + 1 + l)!) * ‖x‖) := by
          have := hG (k + m + l + 1)
          gcongr
          exact hout l
      _ = _ := by rw [show k + m + l + 1 = k + (m + 1 + l) by ring]; ring
  have hs' := hs.mul_right (2 * √X.card * ‖x‖ ^ 2)
  obtain ⟨e, he⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable _ hdist hs')
  have h3 := dist_le_tsum_of_dist_le_of_tendsto₀ _ hdist hs' he
  refine ⟨e, (Filter.tendsto_add_atTop_iff_nat (k + m)).1 (he.congr fun l ↦ by
    rw [add_comm l]), ?_⟩
  rw [dist_comm, dist_eq_norm, add_zero, tsum_mul_right] at h3
  refine (norm_sub_le_norm_sub_add_norm_sub e ⟪ψ, O (k + m) ψ⟫_ℂ _).trans ?_
  rw [add_comm, add_mul]
  refine add_le_add (h1.trans ?_) (h3.trans_eq (by ring))
  have h11 : 0 ≤ √n * (∑ a with d a < R, c a) * (|t| * (χ * |t|) ^ m / (m + 1)!) +
      (∑ a with a ∈ t₀, c a) * (|t| * (Real.exp (2 * (μ * g) * |t|) / μ ^ R)) := by
    have h12 := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ.filter fun a ↦ d a < R) ↦ h.nonneg a
    have h13 := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ.filter (· ∈ t₀)) ↦ h.nonneg a
    have : 0 < μ := zero_lt_one.trans_le hμ
    positivity
  have := hOn (k + m)
  gcongr

end Truncation

end ManyBody

end
