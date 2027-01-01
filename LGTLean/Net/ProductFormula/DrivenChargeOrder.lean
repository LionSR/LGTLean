/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.ChargeOrder
import LGTLean.Net.ProductFormula.DrivenLocalOrder

/-!
# Time-dependent Hamiltonians with unbounded energies of charges

Let `H(s) = ∑_i f_i(s) E_i + ∑_a β_a(s) T_a`, where the `E_i` are energies of charges, bounded or
not, with the derivatives `h_i` and the curvatures `σ_i` along the bounded symmetric terms `T_a`,
`a ∈ r_i` (`ManyBody.ChargeSteps`), and the coefficients have values in `[-1, 1]` and change by at
most `osc + lip |s - s'|` within a step (`ManyBody.SlowCoefficients`). In each of the `N` steps of
length `t/N` the coefficients are replaced by their means, and the step is a product formula of
order `p ≥ 1`, as in `LGTLean/Net/ProductFormula/DrivenUnbounded.lean`. The weights
`|h_i| + 4 p (1 + γ χ t) σ_i` satisfy the hypotheses of the general theorems, and the errors are
given by the function (`ManyBody.drivenTrotterError`)

`𝓔(A) = γ^{p+1}/(p+1) t^{p+1}/N^p p! A^p + (osc t²/(6 N) + lip t³/(12 N²)) A`.

* `ManyBody.ChargeSteps.norm_sub_drivenFormula_le`: for a state with `‖|h_i|^p x‖ ≤ m_i^p ‖x‖` the
  error is at most `2 e ∑_a c_a 𝓔(2 (2 g + 3 δ_a)) ‖x‖`, where `δ_a` bounds the sums
  `∑_{i : b ∈ r_i} (m_i + 4 p (1 + γ χ t) σ_i)` for the terms `b` within `p` steps of `a`;
  `ManyBody.ChargeSteps.norm_sub_drivenFormula_le_of_le` has uniform constants.
* `ManyBody.ChargeSteps.norm_inner_drivenFormula_sub_le`: the expectation value of a bounded
  observable, with weights of the terms, and moments for the charges on an arbitrary set of terms;
* `ManyBody.ChargeSteps.norm_inner_drivenFormula_sub_le_volume`: the bound by the volume of the
  light cone of the observable, for balls of polynomial growth. No constant depends on the number of
  terms or charges.

These statements mention no gauge theory and belong in QICLean. They are not taken from a source.
-/

open Filter ManyBody ProductFormula
open scoped lp InnerProductSpace Nat Topology

noncomputable section

namespace ManyBody

/-! ### Sums of the weights in a light cone -/

section Weights

variable {τ : Type*} [Fintype τ]

open scoped Classical in
/-- If every term is related to at most `q` terms, at most `(q + 1)^p` terms are within `p` steps of
it. -/
theorem card_near_le {rel : τ → τ → Prop} {q : ℕ}
    (hq : ∀ a', ({a | rel a a'} : Finset τ).card ≤ q) (p : ℕ) (a' : τ) :
    ({a | Near rel p a a'} : Finset τ).card ≤ (q + 1) ^ p := by
  induction p generalizing a' with
  | zero =>
    refine (Finset.card_le_card (t := {a'}) fun a ha ↦ ?_).trans (by simp)
    have h1 : a' = a := (Finset.mem_filter.1 ha).2
    exact Finset.mem_singleton.2 h1.symm
  | succ p ih =>
    have h1 : ({a | Near rel (p + 1) a a'} : Finset τ) ⊆ ({a | Near rel p a a'} : Finset τ) ∪
        ({a₁ | rel a₁ a'} : Finset τ).biUnion fun a₁ ↦ ({a | Near rel p a a₁} : Finset τ) := by
      intro a ha
      rcases (Finset.mem_filter.1 ha).2 with h2 | ⟨a₁, h2, h3⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ a, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a₁, by simpa using h3, by
          simpa using h2⟩)
    refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
    have h2 := Finset.card_biUnion_le_card_mul ({a₁ | rel a₁ a'} : Finset τ)
      (fun a₁ ↦ ({a | Near rel p a a₁} : Finset τ)) _ fun a₁ _ ↦ ih a₁
    calc _ ≤ (q + 1) ^ p + q * (q + 1) ^ p :=
          add_le_add (ih a') (h2.trans (Nat.mul_le_mul_right _ (hq a')))
      _ = _ := by ring

/-- **The weights of the terms within some steps** have at most `(q + 1)^p` times the total weight
of the terms in the light cone, if every term is related to at most `q` terms. -/
theorem sum_min_nearWeight_le {rel : τ → τ → Prop} [DecidableRel rel] {q : ℕ}
    (hq : ∀ a', ({a | rel a a'} : Finset τ).card ≤ q) {ω : τ → ℝ} (hω : ∀ a, 0 ≤ ω a) (ρ : ℝ)
    (p : ℕ) : ∑ a, min 1 (Real.exp ρ * nearWeight rel ω p a) ≤
      (q + 1) ^ p * coneSum Finset.univ ω ρ := by
  classical
  have h0 : ∀ a, 0 ≤ min 1 (Real.exp ρ * ω a) := fun a ↦
    le_min zero_le_one (mul_nonneg (Real.exp_pos _).le (hω a))
  have h1 : ∀ a, min 1 (Real.exp ρ * nearWeight rel ω p a) ≤
      ∑ a' with Near rel p a a', min 1 (Real.exp ρ * ω a') := fun a ↦ by
    by_cases h2 : ∃ a', Near rel p a a' ∧ 1 ≤ Real.exp ρ * ω a'
    · obtain ⟨a', h3, h4⟩ := h2
      refine (min_le_left _ _).trans ((le_min le_rfl h4).trans ?_)
      exact Finset.single_le_sum (f := fun a' ↦ min 1 (Real.exp ρ * ω a')) (fun a _ ↦ h0 a)
        (Finset.mem_filter.2 ⟨Finset.mem_univ a', h3⟩)
    · push Not at h2
      refine (min_le_right _ _).trans ?_
      rw [nearWeight, Finset.mul_sum]
      refine Finset.sum_le_sum fun a' ha' ↦ le_min (h2 a' ?_).le le_rfl
      simpa using ha'
  refine (Finset.sum_le_sum fun a _ ↦ h1 a).trans ?_
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun a' ↦ {a | Near rel p a a'}) (by simp),
    coneSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a' _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (h0 a')
  exact_mod_cast card_near_le (rel := rel) (fun a' ↦ by convert hq a') p a'

omit [Fintype τ] in
/-- **The weights of the distance outside a ball** are exponentially small: if every ball of radius
`r` around a term of `S₀` has at most `C (1 + r)^d` terms, the sum of `min (1, e^ρ ω_a)`,
`ω_a = ∑_{a₀ ∈ S₀} e^{-μ d(a, a₀)}`, over terms at distance more than `ℓ` from `S₀` is at most
`|S₀| e^{ρ - μ ℓ / 2} C d! (1 - e^{-μ/2})^{-(d + 1)} 2^d`. -/
theorem sum_min_distWeight_far_le {Γ : SimpleGraph τ} {μ : ℝ} (hμ : 0 < μ) {S₀ : Finset τ} {C : ℝ}
    {d : ℕ} (hball : HasBallGrowth Γ S₀ C d) (ρ : ℝ) (ℓ : ℕ) {F : Finset τ}
    (hF : ∀ a ∈ F, ∀ a₀ ∈ S₀, ¬Γ.edist a₀ a ≤ ℓ) :
    ∑ a ∈ F, min 1 (Real.exp ρ * distWeight Γ μ S₀ a) ≤
      S₀.card * (Real.exp (ρ - μ * ℓ / 2) * coneVolume C (μ / 2) d 0) := by
  have h1 : ∀ a ∈ F, ∀ a₀ ∈ S₀, distDecay Γ μ a₀ a ≤
      Real.exp (-(μ * ℓ / 2)) * distDecay Γ (μ / 2) a₀ a := fun a ha a₀ ha₀ ↦ by
    unfold distDecay
    split_ifs with h2
    · rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 : (ℓ : ℝ) ≤ Γ.dist a₀ a := by
        have h4 := hF a ha a₀ ha₀
        rw [← h2.coe_dist_eq_edist, not_le] at h4
        exact_mod_cast h4.le
      nlinarith
    · rw [mul_zero]
  have h2 : ∀ a₀ ∈ S₀, ∑ a ∈ F, distDecay Γ (μ / 2) a₀ a ≤ coneVolume C (μ / 2) d 0 := by
    intro a₀ ha₀
    have h3 := coneSum_distWeight_le (half_pos hμ) (S₀ := {a₀})
      (fun y hy ↦ hball y (by rwa [Finset.mem_singleton.1 hy])) le_rfl F
    rw [Finset.card_singleton, Nat.cast_one, one_mul] at h3
    refine le_trans (Finset.sum_le_sum fun a _ ↦ ?_) h3
    rw [mul_zero, Real.exp_zero, one_mul, distWeight, Finset.sum_singleton]
    refine le_min ?_ le_rfl
    unfold distDecay
    split_ifs
    · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    · exact zero_le_one
  calc ∑ a ∈ F, min 1 (Real.exp ρ * distWeight Γ μ S₀ a)
      ≤ ∑ a ∈ F, ∑ a₀ ∈ S₀, Real.exp (ρ - μ * ℓ / 2) * distDecay Γ (μ / 2) a₀ a := by
        refine Finset.sum_le_sum fun a ha ↦ (min_le_right _ _).trans ?_
        rw [distWeight, Finset.mul_sum]
        refine Finset.sum_le_sum fun a₀ ha₀ ↦ ?_
        rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
        exact mul_le_mul_of_nonneg_left (h1 a ha a₀ ha₀) (Real.exp_pos _).le
    _ = ∑ a₀ ∈ S₀, Real.exp (ρ - μ * ℓ / 2) * ∑ a ∈ F, distDecay Γ (μ / 2) a₀ a := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a₀ _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ _a₀ ∈ S₀, Real.exp (ρ - μ * ℓ / 2) * coneVolume C (μ / 2) d 0 :=
        Finset.sum_le_sum fun a₀ ha₀ ↦
          mul_le_mul_of_nonneg_left (h2 a₀ ha₀) (Real.exp_pos _).le
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Weights

/-! ### The error function -/

/-- **The error of `N` steps for time-dependent coefficients**, for nested commutators of size
`A^p`: `γ^{p+1}/(p+1) t^{p+1}/N^p p! A^p + (osc t²/(6 N) + lip t³/(12 N²)) A`. The first term is the
error of a product formula of order `p`, the second one that of the means of coefficients that
change by at most `osc + lip |s - s'|` within a step. -/
def drivenTrotterError (γ : ℝ) (p : ℕ) (osc lip t : ℝ) (N : ℕ) (A : ℝ) : ℝ :=
  γ ^ (p + 1) / (p + 1) * (t ^ (p + 1) / N ^ p) * (p ! * A ^ p) +
    (osc * t ^ 2 / (6 * N) + lip * t ^ 3 / (12 * N ^ 2)) * A

theorem drivenTrotterError_nonneg {γ osc lip t A : ℝ} (hγ : 0 ≤ γ) (hosc : 0 ≤ osc) (hlip : 0 ≤ lip)
    (ht : 0 ≤ t) (hA : 0 ≤ A) (p N : ℕ) : 0 ≤ drivenTrotterError γ p osc lip t N A := by
  unfold drivenTrotterError; positivity

theorem continuous_drivenTrotterError (γ : ℝ) (p : ℕ) (osc lip t : ℝ) (N : ℕ) :
    Continuous (drivenTrotterError γ p osc lip t N) := by
  unfold drivenTrotterError; fun_prop

/-- A bound that depends continuously on the curvatures holds for vanishing curvatures. -/
private theorem le_of_forall_pos {a : ℝ} {F : ℝ → ℝ} (hF : Continuous F)
    (h : ∀ η, 0 < η → a ≤ F η) : a ≤ F 0 := by
  refine ge_of_tendsto (x := 𝓝[>] 0) (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with η hη using h η hη

private theorem sum_add_curvature_le {I : Type*} [Fintype I] (F : Finset I) {m σ : I → ℝ}
    {s η δ : ℝ} (hs : 0 ≤ s) (hη : 0 ≤ η) (h : ∑ i ∈ F, (m i + s * σ i) ≤ δ) :
    ∑ i ∈ F, (m i + s * (σ i + η)) ≤ δ + Fintype.card I * (s * η) := by
  have h1 : (F.card : ℝ) ≤ Fintype.card I := by exact_mod_cast F.card_le_univ
  calc _ = ∑ i ∈ F, (m i + s * σ i) + F.card * (s * η) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ _ := by gcongr

/-! ### Sums with time-dependent coefficients -/

section Coefficients

variable {κ M I τ K : Type*} [AddCommGroup M] [Module ℂ M] [Fintype I] [Fintype τ] [DecidableEq K]

/-- **The unitary groups of the parts for the mean coefficients**: `W_{n,k}` is generated by the sum
of the energies `D_i` and terms `T_a` of the part `k`, with the means of the coefficients `f_i` and
`β_a` over the step `n` of length `σ`. -/
def IsMeanFlow (b : Module.Basis κ ℂ M) (D : I → Module.End ℂ M) (T : τ → Module.End ℂ M)
    (grpD : I → K) (grp : τ → K) (f : I → ℝ → ℝ) (β : τ → ℝ → ℝ) (σ : ℝ)
    (W : ℕ → K → UnitaryFlow ℓ²(κ, ℂ)) : Prop :=
  ∀ n k, IsGeneratedBy b (W n k)
    (∑ i with grpD i = k, ((stepMean (f i) σ n : ℝ) : ℂ) • D i +
      ∑ a with grp a = k, ((stepMean (β a) σ n : ℝ) : ℂ) • T a)

/-- **The solutions for time-dependent coefficients**: `ψ` is a solution of `i ψ' = H(s) ψ`,
`ψ(0) = x`, with `H(s) = ∑_i f_i(s) E_i + ∑_a β_a(s) T_a`, in the integrated form
`ManyBody.IsDrivenSolution`. -/
def IsCoefficientSolution (b : Module.Basis κ ℂ M) (E : I → κ → ℝ) (T : τ → Module.End ℂ M)
    (f : I → ℝ → ℝ) (β : τ → ℝ → ℝ) (x : ℓ²(κ, ℂ)) (ψ : ℝ → ℓ²(κ, ℂ)) : Prop :=
  IsDrivenSolution (fun s k ↦ ∑ i, f i s * E i k) (fun s ↦ ∑ a, β a s • extendL2 b (T a)) x ψ

end Coefficients

/-! ### The errors -/

namespace ChargeSteps

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M} {I τ : Type*}
  {T : τ → Module.End ℂ M} {E h : I → κ → ℝ} {σ : I → ℝ} {r : I → Finset τ}
  (hs : ChargeSteps b T E h σ r) {c : τ → ℝ} (hc : ∀ a, 0 ≤ c a)
  (hT : ∀ a, IsL2Bounded b (T a) (c a))
  (hTs : ∀ a x y, basisInner b (T a x) y = basisInner b x (T a y)) {rel : τ → τ → Prop}
  (hcomm : ∀ a a', ¬rel a a' → Commute (T a) (T a'))
  (hdisj : ∀ a a', ¬rel a a' → ∀ i, a ∈ r i → a' ∉ r i)
  [Fintype I] [Fintype τ] [∀ a i, Decidable (a ∈ r i)] [DecidableRel rel] {g χ : ℝ}
  (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hχ0 : 0 ≤ χ) (hχ : ∀ i, ∑ a ∈ r i, c a ≤ χ)
  {K : Type*} [DecidableEq K] [Fintype K] (grpD : I → K) (grp : τ → K) {D : I → Module.End ℂ M}
  (hD : ∀ i k, D i (b k) = (E i k : ℂ) • b k) {f : I → ℝ → ℝ} {β : τ → ℝ → ℝ} {osc lip t : ℝ}
  {N : ℕ} (hf : SlowCoefficients f (t / N) osc lip N) (hβ : SlowCoefficients β (t / N) osc lip N)
  (ht : 0 ≤ t) (hN : 0 < N) {W : ℕ → K → UnitaryFlow ℓ²(κ, ℂ)}
  (hW : IsMeanFlow b D T grpD grp f β (t / N) W)
  {x : ℓ²(κ, ℂ)} {ψ : ℝ → ℓ²(κ, ℂ)} (hψ : IsCoefficientSolution b E T f β x ψ)
  {l : List (ℝ × K)} {γ : ℝ} (hγ : 1 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
  (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), IsOrder (productFormula A l) (∑ k, A k) p)
include hs hc hT hTs hcomm hdisj hg hχ0 hχ hD hf hβ ht hN hW hψ hγ hl hp hS

/-- **The error of a product formula of any order for time-dependent coefficients and unbounded
energies of charges.** Let `ψ` be a solution of `i ψ' = H(s) ψ`, `ψ(0) = x`, and
`‖|h_i|^p x‖ ≤ m_i^p ‖x‖` for the energies that are changed by some term. If `δ_a` bounds the sums
`∑_{i : b ∈ r_i} (m_i + 4 p (1 + γ χ t) σ_i)` for the terms `b` within `p` steps of `a`, then
`‖ψ(t) - 𝒮_{N-1} ⋯ 𝒮_0 x‖ ≤ 2 e ∑_a c_a 𝓔(2 (2 g + 3 δ_a)) ‖x‖`, with `𝓔` the
`ManyBody.drivenTrotterError`. -/
theorem norm_sub_drivenFormula_le {m : I → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hx : ∀ i, (r i).Nonempty → MulNormLE (fun k ↦ |h i k| ^ p) (m i ^ p * ‖x‖) x) {δ : τ → ℝ}
    (hδ : ∀ a a', Near rel p a a' →
      ∑ i with a' ∈ r i, (m i + 4 * p * (1 + γ * χ * t) * σ i) ≤ δ a) :
    ‖ψ t - UnitaryFlow.drivenFormula W l (t / N) N x‖ ≤
      2 * Real.exp 1 *
        (∑ a, c a * drivenTrotterError γ p osc lip t N (2 * (2 * g + 3 * δ a))) * ‖x‖ := by
  obtain ⟨hs4, ε, hε0, hε, hε2, hεt⟩ := exists_growth_rate hp (zero_le_one.trans hγ) hχ0 ht
  set s : ℝ := 4 * p * (1 + γ * χ * t) with hsdef
  have hs0 : 0 < s := by linarith
  -- positive curvatures `σ + η` with `η → 0`
  have hF := le_of_forall_pos (a := ‖ψ t - UnitaryFlow.drivenFormula W l (t / N) N x‖)
    (F := fun η ↦ 2 * Real.exp 1 * (∑ a, c a * drivenTrotterError γ p osc lip t N
      (2 * (2 * g + 3 * (δ a + Fintype.card I * (s * η))))) * ‖x‖)
    (by have := continuous_drivenTrotterError γ p osc lip t N; fun_prop) fun η hη ↦ ?_
  · simpa only [mul_zero, add_zero] using hF
  have hσ : ∀ i, 0 < σ i + η := fun i ↦ by linarith [hs.nonneg i]
  refine (((hs.mono (σ' := fun i ↦ σ i + η) fun i ↦ by linarith).weightedSteps hc hT hTs hcomm hdisj
    hσ hs4).norm_sub_drivenFormula_le hf hβ hε0 (fun i k ↦ ?_) hχ hg hp hε2
    (μ := fun i ↦ m i + s * (σ i + η)) (δ := fun a ↦ 3 * (δ a + Fintype.card I * (s * η)))
    (fun i ↦ add_pos_of_nonneg_of_pos (hm i) (mul_pos hs0 (hσ i))) (fun a a' ha ↦ ?_) grpD grp hγ hl
    hS hD ht hN rfl hW hψ hεt fun i hi ↦
      (hx i hi).add_const_pow (fun k ↦ abs_nonneg _) (hm i) (mul_pos hs0 (hσ i))).trans_eq ?_
  · rw [mul_add ε, ← mul_assoc, hε]
    exact le_add_of_nonneg_left (by positivity)
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_add_curvature_le _ hs0.le hη.le (hδ a a' ha)) (by norm_num)
  · simp only [drivenTrotterError, mul_add, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- **The error with uniform constants**: if every term belongs to at most `L` of the sets `r_i`,
`σ_i ≤ σ₀` and `‖|h_i|^p x‖ ≤ m^p ‖x‖`, then `‖ψ(t) - 𝒮_{N-1} ⋯ 𝒮_0 x‖ ≤ 2 e 𝓔(A) ∑_a c_a ‖x‖` with
`A = 2 (2 g + 3 L (m + 4 p (1 + γ χ t) σ₀))`. -/
theorem norm_sub_drivenFormula_le_of_le {m σ₀ : ℝ} (hm : 0 ≤ m) (hσ₀ : ∀ i, σ i ≤ σ₀)
    (hσ0 : 0 ≤ σ₀) (hx : ∀ i, (r i).Nonempty → MulNormLE (fun k ↦ |h i k| ^ p) (m ^ p * ‖x‖) x)
    {L : ℕ} (hL : ∀ a, ({i | a ∈ r i} : Finset I).card ≤ L) :
    ‖ψ t - UnitaryFlow.drivenFormula W l (t / N) N x‖ ≤
      2 * Real.exp 1 * drivenTrotterError γ p osc lip t N
        (2 * (2 * g + 3 * (L * (m + 4 * p * (1 + γ * χ * t) * σ₀)))) * (∑ a, c a) * ‖x‖ := by
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  refine (hs.norm_sub_drivenFormula_le hc hT hTs hcomm hdisj hg hχ0 hχ grpD grp hD hf hβ ht hN hW hψ
    hγ hl hp hS (m := fun _ ↦ m) (fun _ ↦ hm) hx
    (δ := fun _ ↦ L * (m + 4 * p * (1 + γ * χ * t) * σ₀)) fun a a' _ ↦ ?_).trans_eq ?_
  · refine (Finset.sum_le_card_nsmul _ _ (m + 4 * p * (1 + γ * χ * t) * σ₀) fun i _ ↦ ?_).trans ?_
    · have := hσ₀ i
      gcongr
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hL a')) (by positivity)
  · rw [← Finset.sum_mul]
    ring

section Weights

variable {ω : τ → ℝ} (hω : ∀ a, 0 ≤ ω a) {J : ℝ} (hJ : 0 ≤ J)
  (hJω : ∀ a, ∑ a' with rel a a', c a' * ω a' ≤ J * ω a) {S₀ : Set τ} (hω1 : ∀ a ∈ S₀, 1 ≤ ω a)
  {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
  (hO : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ (influenceSet b T E r a))
include hω hJ hJω hω1 hO

open scoped Classical in
/-- **The error in a local observable for time-dependent coefficients and unbounded energies of
charges.** In the setting of `ManyBody.ChargeSteps.norm_sub_drivenFormula_le` with `n` parts, let
`O` be a bounded observable that commutes with the influence sets of the terms outside `S₀`, let `ω`
be nonnegative weights with `ω_a ≥ 1` on `S₀` and `∑_{b ~ a} c_b ω_b ≤ J ω_a`, and let
`t + n γ t / N ≤ T'`. Let `R` be any set of terms, and let the moments and the numbers `δ_a` be
given for the charges and terms of `R` alone. With the sum `Ω_a` of the `ω_b` over the terms within
`p` steps of `a`, the expectation values of `O` after `N` steps and in `ψ(t)` differ by at most
`2 ‖O‖ ‖x‖²` times `2 e ∑_{a ∈ R} min (1, e^{2 J T'} Ω_a) c_a 𝓔(2 (2 g + 3 δ_a))
+ (1 + γ) t ∑_{a ∉ R} c_a min (1, e^{2 J T'} ω_a)`.
For the set `R` of all terms the last sum is zero. -/
theorem norm_inner_drivenFormula_sub_le {T' : ℝ} (hT' : t + Fintype.card K * γ * t / N ≤ T')
    (R : Finset τ) {m : I → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hx : ∀ i, (∃ a ∈ R, a ∈ r i) → MulNormLE (fun k ↦ |h i k| ^ p) (m i ^ p * ‖x‖) x) {δ : τ → ℝ}
    (hδ : ∀ a ∈ R, ∀ a' ∈ R, Near rel p a a' →
      ∑ i with a' ∈ r i, (m i + 4 * p * (1 + γ * χ * t) * σ i) ≤ δ a) :
    ‖⟪UnitaryFlow.drivenFormula W l (t / N) N x,
        O (UnitaryFlow.drivenFormula W l (t / N) N x)⟫_ℂ - ⟪ψ t, O (ψ t)⟫_ℂ‖ ≤
      2 * ‖O‖ * (2 * Real.exp 1 * (∑ a ∈ R, min 1 (Real.exp (2 * J * T') * nearWeight rel ω p a) *
          (c a * drivenTrotterError γ p osc lip t N (2 * (2 * g + 3 * δ a)))) +
        (1 + γ) * t * ∑ a with a ∉ R, c a * min 1 (Real.exp (2 * J * T') * ω a)) * ‖x‖ ^ 2 := by
  obtain ⟨hs4, ε, hε0, hε, hε2, hεt⟩ := exists_growth_rate hp (zero_le_one.trans hγ) hχ0 ht
  set s : ℝ := 4 * p * (1 + γ * χ * t) with hsdef
  have hs0 : 0 < s := by linarith
  -- positive curvatures `σ + η` with `η → 0`
  have hF := le_of_forall_pos (a := ‖⟪UnitaryFlow.drivenFormula W l (t / N) N x,
      O (UnitaryFlow.drivenFormula W l (t / N) N x)⟫_ℂ - ⟪ψ t, O (ψ t)⟫_ℂ‖)
    (F := fun η ↦ 2 * ‖O‖ * (2 * Real.exp 1 * (∑ a ∈ R,
        min 1 (Real.exp (2 * J * T') * nearWeight rel ω p a) * (c a *
          drivenTrotterError γ p osc lip t N
            (2 * (2 * g + 3 * (δ a + Fintype.card I * (s * η)))))) +
      (1 + γ) * t * ∑ a with a ∉ R, c a * min 1 (Real.exp (2 * J * T') * ω a)) * ‖x‖ ^ 2)
    (by have := continuous_drivenTrotterError γ p osc lip t N; fun_prop) fun η hη ↦ ?_
  · simpa only [mul_zero, add_zero] using hF
  have hσ : ∀ i, 0 < σ i + η := fun i ↦ by linarith [hs.nonneg i]
  refine (((hs.mono (σ' := fun i ↦ σ i + η) fun i ↦ by linarith).weightedSteps hc hT hTs hcomm hdisj
    hσ hs4).norm_inner_drivenFormula_sub_le hf hβ hε0 (fun i k ↦ ?_) hχ hg hp hε2
    (μ := fun i ↦ m i + s * (σ i + η)) (δ := fun a ↦ 3 * (δ a + Fintype.card I * (s * η)))
    (fun i ↦ add_pos_of_nonneg_of_pos (hm i) (mul_pos hs0 (hσ i))) hω hJ hJω grpD grp R
    (fun a ha a' ha' haa ↦ ?_) hγ hl hS hD ht hN rfl hW hψ hεt (fun i hi ↦
      (hx i hi).add_const_pow (fun k ↦ abs_nonneg _) (hm i) (mul_pos hs0 (hσ i))) hω1 hO
        hT').trans_eq ?_
  · rw [mul_add ε, ← mul_assoc, hε]
    exact le_add_of_nonneg_left (by positivity)
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_add_curvature_le _ hs0.le hη.le (hδ a ha a' ha' haa))
      (by norm_num)
  · have e : ∀ F : ℝ, ∑ a ∈ R, min 1 (Real.exp (2 * J * T') * nearWeight rel ω p a) * (c a *
        drivenTrotterError γ p osc lip t N
          (2 * (2 * g + 3 * (δ a + Fintype.card I * (s * η))))) * F =
        γ ^ (p + 1) / (p + 1) * (t ^ (p + 1) / N ^ p) * (p ! * ∑ a ∈ R,
          min 1 (Real.exp (2 * J * T') * nearWeight rel ω p a) * (c a *
            (2 * (2 * g + 3 * (δ a + Fintype.card I * (s * η)))) ^ p)) * F +
        (osc * t ^ 2 / (6 * N) + lip * t ^ 3 / (12 * N ^ 2)) * (∑ a ∈ R,
          min 1 (Real.exp (2 * J * T') * nearWeight rel ω p a) * (c a *
            (2 * (2 * g + 3 * (δ a + Fintype.card I * (s * η)))))) * F := fun F ↦ by
      simp only [drivenTrotterError, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    have e1 := e 1
    simp only [mul_one] at e1
    rw [e1]
    have e2 : ∀ P : τ → ℝ, ∑ a ∈ R, min 1 (Real.exp (2 * J * T') * nearWeight rel ω p a) *
        (2 * c a * P a) = 2 * ∑ a ∈ R, min 1 (Real.exp (2 * J * T') * nearWeight rel ω p a) *
          (c a * P a) := fun P ↦ by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [e2, e2]
    ring

end Weights

/-! ### The bound by the volume of the light cone -/

variable {Γ : SimpleGraph τ} (hrel : ∀ a a', rel a a' → a' = a ∨ Γ.Adj a a') {q : ℕ}
  (hq : ∀ a', ({a | rel a a'} : Finset τ).card ≤ q) (hg0 : 0 ≤ g) {c₀ : ℝ} (hc₀ : ∀ a, c a ≤ c₀)
  (hc0 : 0 ≤ c₀) {L : ℕ} (hL : ∀ a, ({i | a ∈ r i} : Finset I).card ≤ L) {S₀ : Finset τ}
  {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
  (hO : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ (influenceSet b T E r a)) {μ : ℝ} (hμ : 0 < μ)
  {C : ℝ} {d : ℕ} (hball : HasBallGrowth Γ S₀ C d) (hosc : 0 ≤ osc) (hlip : 0 ≤ lip)
include hrel hq hg0 hc₀ hc0 hL hO hμ hball hosc hlip

/-- **The error in a local observable does not depend on the number of terms and charges, for
time-dependent coefficients and unbounded energies.** In the setting of
`ManyBody.ChargeSteps.norm_inner_drivenFormula_sub_le` let the related terms be equal or neighbours
in a graph `Γ` in which every ball of radius `r` around a term of `S₀` has at most `C (1 + r)^d`
elements. Let every term be related to at most `q` terms and change at most `L` charges, let
`c_a ≤ c₀` and `σ_i ≤ σ₀`, and let `‖|h_i|^p x‖ ≤ m^p ‖x‖` for the charges on the terms at distance
at most `ℓ` from `S₀`. With `ρ = 2 e^μ g (1 + n γ) t`,
`V_μ(s) = C d! (2 + s)^d / (1 - e^{-μ})^{d+1}` and `A = 2 (2 g + 3 L (m + 4 p (1 + γ χ t) σ₀))` the
difference of the expectation values is at most `2 ‖O‖ c₀ |S₀| ‖x‖²` times
`2 e 𝓔(A) (q + 1)^p V_μ(ρ/μ) + (1 + γ) t e^{ρ - μ ℓ / 2} V_{μ/2}(0)`. -/
theorem norm_inner_drivenFormula_sub_le_volume {m σ₀ : ℝ} (hm : 0 ≤ m) (hσ₀ : ∀ i, σ i ≤ σ₀)
    (hσ0 : 0 ≤ σ₀) (ℓ : ℕ) (hx : ∀ i, (∃ a ∈ r i, ∃ a₀ ∈ S₀, Γ.edist a₀ a ≤ ℓ) →
      MulNormLE (fun k ↦ |h i k| ^ p) (m ^ p * ‖x‖) x) :
    ‖⟪UnitaryFlow.drivenFormula W l (t / N) N x,
        O (UnitaryFlow.drivenFormula W l (t / N) N x)⟫_ℂ - ⟪ψ t, O (ψ t)⟫_ℂ‖ ≤
      2 * ‖O‖ * c₀ * S₀.card * (2 * Real.exp 1 * drivenTrotterError γ p osc lip t N
          (2 * (2 * g + 3 * (L * (m + 4 * p * (1 + γ * χ * t) * σ₀)))) *
          ((q + 1) ^ p * coneVolume C μ d
            (2 * (Real.exp μ * g) * ((1 + Fintype.card K * γ) * t) / μ)) +
        (1 + γ) * t * (Real.exp (2 * (Real.exp μ * g) * ((1 + Fintype.card K * γ) * t) -
          μ * ℓ / 2) * coneVolume C (μ / 2) d 0)) * ‖x‖ ^ 2 := by
  classical
  have hγ0 : 0 ≤ γ := zero_le_one.trans hγ
  have hw := isSlowWeight_distWeight (Γ := Γ) hμ.le S₀
  set T' : ℝ := (1 + Fintype.card K * γ) * t with hT'
  set ρ : ℝ := 2 * (Real.exp μ * g) * T' with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set A : ℝ := m + 4 * p * (1 + γ * χ * t) * σ₀ with hA
  have hA0 : 0 ≤ A := by positivity
  set R : Finset τ := {a | ∃ a₀ ∈ S₀, Γ.edist a₀ a ≤ ℓ} with hR
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine (hs.norm_inner_drivenFormula_sub_le hc hT hTs hcomm hdisj hg hχ0 hχ grpD grp hD hf hβ ht hN
    hW hψ hγ hl hp hS hw.nonneg (J := Real.exp μ * g) (by positivity) (sum_mul_distWeight_le hμ.le
      (rel := fun a ↦ {a' | rel a a'}) (fun a a' ha ↦ hrel a a' (by simpa using ha)) hc hg)
    (S₀ := S₀) hw.one_le hO (T' := T') ?_ R (m := fun _ ↦ m) (fun _ ↦ hm)
    (fun i hi ↦ hx i ?_) (δ := fun _ ↦ L * A) fun a _ a' _ _ ↦ ?_).trans ?_
  · rw [hT', one_add_mul]
    exact add_le_add_right (div_le_self (by positivity) hN1) _
  · obtain ⟨a, ha, hi⟩ := hi
    exact ⟨a, hi, by simpa [hR] using ha⟩
  · refine (Finset.sum_le_card_nsmul _ _ A fun i _ ↦ ?_).trans ?_
    · have := hσ₀ i
      rw [hA]
      gcongr
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hL a')) hA0
  · rw [← hρ]
    set B : ℝ := drivenTrotterError γ p osc lip t N (2 * (2 * g + 3 * (L * A))) with hB
    have hB0 : 0 ≤ B := drivenTrotterError_nonneg hγ0 hosc hlip ht (by positivity) p N
    have hW0 : ∀ a, 0 ≤ min 1 (Real.exp ρ * nearWeight rel (distWeight Γ μ S₀) p a) := fun a ↦
      le_min zero_le_one (mul_nonneg (Real.exp_pos _).le (nearWeight_nonneg hw.nonneg p a))
    have hW1 : ∀ a, 0 ≤ min 1 (Real.exp ρ * distWeight Γ μ S₀ a) := fun a ↦
      le_min zero_le_one (mul_nonneg (Real.exp_pos _).le (hw.nonneg a))
    have h1 : ∑ a ∈ R, min 1 (Real.exp ρ * nearWeight rel (distWeight Γ μ S₀) p a) *
        (c a * B) ≤ c₀ * B * ((q + 1) ^ p * (S₀.card * coneVolume C μ d (ρ / μ))) := by
      have h2 := coneSum_distWeight_le hμ hball (div_nonneg hρ0 hμ.le) Finset.univ
      rw [mul_div_cancel₀ _ hμ.ne'] at h2
      calc _ ≤ ∑ a ∈ R, c₀ * B *
            min 1 (Real.exp ρ * nearWeight rel (distWeight Γ μ S₀) p a) := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [mul_comm]
            have := hc₀ a
            have := hW0 a
            gcongr
        _ ≤ ∑ a, c₀ * B *
            min 1 (Real.exp ρ * nearWeight rel (distWeight Γ μ S₀) p a) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R) fun a _ _ ↦
            mul_nonneg (by positivity) (hW0 a)
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ((sum_min_nearWeight_le hq hw.nonneg ρ p).trans ?_)
            (by positivity)
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have h3 : ∑ a with a ∉ R, c a * min 1 (Real.exp ρ * distWeight Γ μ S₀ a) ≤
        c₀ * (S₀.card * (Real.exp (ρ - μ * ℓ / 2) * coneVolume C (μ / 2) d 0)) := by
      refine (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hc₀ a) (hW1 a)).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_min_distWeight_far_le hμ hball ρ ℓ
        fun a ha a₀ ha₀ h4 ↦ ?_) hc0
      exact (Finset.mem_filter.1 ha).2 (by simpa [hR] using ⟨a₀, ha₀, h4⟩)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc _ ≤ 2 * ‖O‖ * (2 * Real.exp 1 *
          (c₀ * B * ((q + 1) ^ p * (S₀.card * coneVolume C μ d (ρ / μ)))) +
        (1 + γ) * t * (c₀ * (S₀.card * (Real.exp (ρ - μ * ℓ / 2) *
          coneVolume C (μ / 2) d 0)))) := by gcongr
      _ = _ := by ring

end ChargeSteps

end ManyBody

end
