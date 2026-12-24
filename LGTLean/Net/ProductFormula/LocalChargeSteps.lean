/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LightCone
import LGTLean.Net.ProductFormula.ChargeTerms
import LGTLean.Net.ProductFormula.LocalUnbounded
import LGTLean.Net.ProductFormula.QuadraticCharges

/-!
# Trotter errors of local observables for an unbounded energy of charges

Let `H = D + ∑_a T_a` with `D = ∑_i E_i` as in `ManyBody.ChargeSteps`: the energies `E_i` are real
functions of the configurations, bounded or not, that only the terms `a ∈ r_i` change, with a
derivative `h_i` and a curvature `σ_i`. For a bounded observable `O` this file compares the
expectation values of `O` after `N` steps of a product formula over `D` and `∑_a T_a` and after the
exact evolution. There is no cutoff of the charges, and the bounds depend on the state through the
moments of `h_i` for the charges in the light cone of `O` alone.

The influence set of the term `a` consists of `T_a` and the exponentials of the energies that `T_a`
changes (`ManyBody.influenceSet`). An observable that commutes with `T_a` and preserves the energies
of `T_a` commutes with this set (`ManyBody.mem_centralizer_influenceSet`). Let `w` be weights of the
terms with `∑_{a' ∈ rel a} c_{a'} w_{a'} ≤ J w_a` that are at least `1` on the terms near `O`, and
let `λ_i = ∑_{a ∈ r_i} c_a min (1, e^{2JT} w_a)` (`ManyBody.coneWeight`). For `x` in the domain of
`D`, the difference of the expectation values is at most

* `‖O‖ ‖x‖ ∑_i λ_i (‖h_i x‖ + σ_i (1 + 2 χ_i |t|) ‖x‖) t² / N` in first order, with `T = |t|`
  (`ManyBody.ChargeSteps.norm_inner_lieStep_iterate_sub_le`),
* `2 ‖O‖ ‖x‖ ∑_i λ_i m_i |t|³ / N²` for the symmetric formula, with `T = |t| + |t| / N` and `m_i` a
  combination of `‖h_i² x‖`, `‖h_i x‖` and `‖x‖`
  (`ManyBody.ChargeSteps.norm_inner_strangStep_iterate_sub_le`).

These are the bounds in the norm of `ManyBody.ChargeSteps`, times `2 ‖O‖ ‖x‖`, with the rate
`χ_i` in front of the moments replaced by the weight `λ_i` of the charge in the light cone. For the
weight `∑_{a₀ ∈ S₀} e^{-μ d(a, a₀)}` in the graph of the relation of the terms, and balls of at most
`C (1 + r)^d` terms, the sum of the weights is at most a constant times the volume
`(2 + v |t|)^d` (`ManyBody.sum_coneWeight_distWeight_mul_le`). The bounds are then independent of
the size of the system, and polynomial in `t`.

For functions of integer charges, `ManyBody.ChargeTerms`, the bounds with these weights are
`ManyBody.ChargeTerms.norm_inner_lieStep_iterate_sub_le` and
`ManyBody.ChargeTerms.norm_inner_strangStep_iterate_sub_le`.

This file mentions no gauge theory and belongs in QICLean.

*Sources.* Childs, Su, Tran, Wiebe and Zhu, arXiv:1912.08854, `local-observable.tex`, for bounded
Hamiltonians; the question for lattice gauge theories is in Tong, Albert, McClean, Preskill and Su,
arXiv:2110.06942, `main_quantum.tex`, line 486. The bound without a cutoff is in neither.
-/

open LGT ManyBody.UnitaryFlow ProductFormula
open scoped lp InnerProductSpace

noncomputable section

namespace ManyBody

/-! ### The commutant of an influence set -/

section InfluenceSet

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M} {I τ : Type*}

/-- The unitary group of a function `ω` commutes with the operators that preserve `ω`. -/
theorem commute_toCLM_diagonalFlow {ω : κ → ℝ} {X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    (hX : ∀ k j, X (toL2 b (b k)) j ≠ 0 → ω j = ω k) (t : ℝ) :
    Commute ((diagonalFlow ω).toCLM t) X := by
  refine ext_matrixElement b fun j k ↦ ?_
  change diagonalFlow ω t (X (toL2 b (b k))) j = X (diagonalFlow ω t (toL2 b (b k))) j
  rw [diagonalFlow_toL2_basis, map_smul, diagonalFlow_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul]
  by_cases hj : X (toL2 b (b k)) j = 0
  · rw [hj, mul_zero, mul_zero]
  · rw [hX k j hj]

theorem commute_diagonalFlow (ω ω' : κ → ℝ) (s t : ℝ) :
    Commute ((diagonalFlow ω).toCLM s) ((diagonalFlow ω').toCLM t) :=
  ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun j ↦ by
    change diagonalFlow ω s (diagonalFlow ω' t x) j = diagonalFlow ω' t (diagonalFlow ω s x) j
    simp only [diagonalFlow_apply]
    ring)

theorem diagonalFlow_add (ω ω' : κ → ℝ) (t : ℝ) :
    (diagonalFlow (ω + ω')).toCLM t = (diagonalFlow ω).toCLM t * (diagonalFlow ω').toCLM t :=
  ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun j ↦ by
    change diagonalFlow (ω + ω') t x j = diagonalFlow ω t (diagonalFlow ω' t x) j
    simp only [diagonalFlow_apply]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    rw [Pi.add_apply]
    push_cast
    ring)

/-- An operator that commutes with the unitary groups of several functions commutes with that of
their sum. -/
theorem commute_diagonalFlow_sum {E : I → κ → ℝ} {X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} (s : Finset I)
    {t : ℝ} (hX : ∀ i ∈ s, Commute ((diagonalFlow (E i)).toCLM t) X) :
    Commute ((diagonalFlow (∑ i ∈ s, E i)).toCLM t) X := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have : (diagonalFlow (0 : κ → ℝ)).toCLM t = 1 := ContinuousLinearMap.ext fun x ↦
      lp.ext (funext fun j ↦ by
        change diagonalFlow (0 : κ → ℝ) t x j = x j
        rw [diagonalFlow_apply]
        simp)
    rw [this]
    exact Commute.one_left X
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, diagonalFlow_add]
    exact (hX i (Finset.mem_insert_self i s)).mul_left
      (ih fun j hj ↦ hX j (Finset.mem_insert_of_mem hj))

variable (b) in
/-- **The influence set of the term `a`**: the term and the exponentials of the energies that it
changes. -/
def influenceSet (T : τ → Module.End ℂ M) (E : I → κ → ℝ) (r : I → Finset τ) (a : τ) :
    Set (ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) :=
  insert (extendL2 b (T a)) {X | ∃ i, a ∈ r i ∧ ∃ t, X = (diagonalFlow (E i)).toCLM t}

variable {T : τ → Module.End ℂ M} {E : I → κ → ℝ} {r : I → Finset τ} {a : τ}
  {X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}

theorem mem_centralizer_influenceSet_iff :
    X ∈ Subalgebra.centralizer ℂ (influenceSet b T E r a) ↔ Commute (extendL2 b (T a)) X ∧
      ∀ i, a ∈ r i → ∀ t, Commute ((diagonalFlow (E i)).toCLM t) X := by
  rw [Subalgebra.mem_centralizer_iff]
  refine ⟨fun h ↦ ⟨h _ (Set.mem_insert _ _), fun i hi t ↦
    h _ (Set.mem_insert_of_mem _ ⟨i, hi, t, rfl⟩)⟩, fun h ↦ ?_⟩
  rintro Y (rfl | ⟨i, hi, t, rfl⟩)
  exacts [h.1, h.2 i hi t]

/-- **Observables away from a term.** An observable that commutes with `T_a` and preserves the
energies that `T_a` changes commutes with the influence set of `a`. -/
theorem mem_centralizer_influenceSet (hc : Commute (extendL2 b (T a)) X)
    (hE : ∀ i, a ∈ r i → ∀ k j, X (toL2 b (b k)) j ≠ 0 → E i j = E i k) :
    X ∈ Subalgebra.centralizer ℂ (influenceSet b T E r a) :=
  mem_centralizer_influenceSet_iff.2 ⟨hc, fun i hi t ↦ commute_toCLM_diagonalFlow (hE i hi) t⟩

/-- An observable that commutes with the influence sets of the terms outside `S₀` has influences at
most `‖O‖ w_a`, for weights that are at least `1` on `S₀`. -/
theorem commutantDist_le_mul_weight {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {S : τ → Set A}
    {O : A} {w : τ → ℝ} (hw : ∀ a, 0 ≤ w a) {S₀ : Set τ} (h1 : ∀ a ∈ S₀, 1 ≤ w a)
    (hO : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ (S a)) (a : τ) :
    commutantDist (S a) O ≤ ‖O‖ * w a := by
  by_cases ha : a ∈ S₀
  · exact (commutantDist_le_norm _ _).trans (le_mul_of_one_le_right (norm_nonneg _) (h1 a ha))
  · rw [commutantDist_eq_zero (hO a ha)]
    exact mul_nonneg (norm_nonneg _) (hw a)

end InfluenceSet

/-! ### Weights of the charges in a light cone -/

section ConeWeight

variable {I τ : Type*}

/-- **The weight of the charge `i` in the light cone**, `λ_i = ∑_{a ∈ r_i} c_a min (1, e^ρ w_a)`. -/
def coneWeight (c : τ → ℝ) (r : I → Finset τ) (w : τ → ℝ) (ρ : ℝ) (i : I) : ℝ :=
  ∑ a ∈ r i, c a * min 1 (Real.exp ρ * w a)

variable {c : τ → ℝ} {r : I → Finset τ} {w : τ → ℝ}

theorem coneWeight_nonneg (hc : ∀ a, 0 ≤ c a) (hw : ∀ a, 0 ≤ w a) (ρ : ℝ) (i : I) :
    0 ≤ coneWeight c r w ρ i := Finset.sum_nonneg fun a _ ↦ by
  have := hc a; have := hw a
  positivity

/-- The weight is at most the total norm of the terms that change the charge. -/
theorem coneWeight_le (hc : ∀ a, 0 ≤ c a) (ρ : ℝ) (i : I) :
    coneWeight c r w ρ i ≤ ∑ a ∈ r i, c a :=
  Finset.sum_le_sum fun a _ ↦ mul_le_of_le_one_right (hc a) (min_le_left _ _)

theorem sum_coneWeight_mul [Fintype I] [Fintype τ] [DecidableEq τ] (ρ : ℝ) (X : I → ℝ) :
    ∑ i, coneWeight c r w ρ i * X i =
      ∑ a, min 1 (Real.exp ρ * w a) * (c a * ∑ i with a ∈ r i, X i) := by
  simp only [coneWeight, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun a ↦ Finset.univ.filter fun i ↦ a ∈ r i)
    (by simp)]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- **The total weight of the charges** is at most a constant times the number of terms in the light
cone. -/
theorem sum_coneWeight_mul_le [Fintype I] [Fintype τ] [DecidableEq τ] (hw : ∀ a, 0 ≤ w a) (ρ : ℝ)
    {X : I → ℝ} {m c₀ : ℝ} (hX : ∀ i, X i ≤ m) (hm : 0 ≤ m) (hc : ∀ a, 0 ≤ c a)
    (hc₀ : ∀ a, c a ≤ c₀) {L : ℕ} (hL : ∀ a, (Finset.univ.filter fun i ↦ a ∈ r i).card ≤ L) :
    ∑ i, coneWeight c r w ρ i * X i ≤ c₀ * (L * m) * coneSum Finset.univ w ρ := by
  rw [sum_coneWeight_mul, coneSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have h1 : ∑ i with a ∈ r i, X i ≤ L * m := (Finset.sum_le_card_nsmul _ _ m fun i _ ↦ hX i).trans
    (by rw [nsmul_eq_mul]; gcongr; exact hL a)
  have := hw a
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (mul_le_mul_of_nonneg_left h1 (hc a)).trans
    (mul_le_mul_of_nonneg_right (hc₀ a) (by positivity))

variable {Γ : SimpleGraph τ} {μ : ℝ} {S₀ : Finset τ}

/-- The weights `∑_{a₀ ∈ S₀} e^{-μ d(a, a₀)}` of the vertices of a graph vary by at most `e^μ`
between neighbours. -/
theorem sum_mul_distWeight_le (hμ : 0 ≤ μ) {rel : τ → Finset τ}
    (hrel : ∀ a, ∀ a' ∈ rel a, a' = a ∨ Γ.Adj a a') (hc : ∀ a, 0 ≤ c a) {g : ℝ}
    (hg : ∀ a, ∑ a' ∈ rel a, c a' ≤ g) (a : τ) :
    ∑ a' ∈ rel a, c a' * distWeight Γ μ S₀ a' ≤ Real.exp μ * g * distWeight Γ μ S₀ a := by
  classical
  have hs := isSlowWeight_distWeight (Γ := Γ) hμ S₀
  have h1 : ∀ a' ∈ rel a, distWeight Γ μ S₀ a' ≤ Real.exp μ * distWeight Γ μ S₀ a :=
    fun a' ha' ↦ by
      rcases hrel a a' ha' with rfl | h2
      · exact le_mul_of_one_le_left (hs.nonneg _) (Real.one_le_exp hμ)
      · have h3 := hs.le_mul {a, a'} (by
          rw [IsConnectedIn, Finset.coe_pair]
          exact (SimpleGraph.induce_pair_connected_of_adj h2).preconnected) a (by simp) a' (by simp)
        rwa [Finset.card_pair h2.ne, show μ * (((2 : ℕ) : ℝ) - 1) = μ by push_cast; ring] at h3
  have := hs.nonneg a
  calc _ ≤ ∑ a' ∈ rel a, c a' * (Real.exp μ * distWeight Γ μ S₀ a) :=
        Finset.sum_le_sum fun a' ha' ↦ mul_le_mul_of_nonneg_left (h1 a' ha') (hc a')
    _ = (∑ a' ∈ rel a, c a') * (Real.exp μ * distWeight Γ μ S₀ a) := by rw [Finset.sum_mul]
    _ ≤ g * (Real.exp μ * distWeight Γ μ S₀ a) := by gcongr; exact hg a
    _ = _ := by ring

/-- **The total weight of the charges in terms of the volume of the light cone**: if the balls of
radius `r` around the terms of `S₀` have at most `C (1 + r)^d` terms, then for `X_i ≤ m`, terms of
norm at most `c₀` that change at most `L` charges each, and `ρ ≥ 0`,
`∑_i λ_i X_i ≤ c₀ L m |S₀| C d! (1 - e^{-μ})^{-(d + 1)} (2 + ρ / μ)^d`, with `λ_i` the weights at
`e^ρ`. -/
theorem sum_coneWeight_distWeight_mul_le [Fintype I] [Finite τ] [DecidableEq τ] (hμ : 0 < μ)
    {C : ℝ} {d : ℕ} (hball : HasBallGrowth Γ S₀ C d) {ρ : ℝ} (hρ : 0 ≤ ρ) {X : I → ℝ}
    {m c₀ : ℝ} (hX : ∀ i, X i ≤ m) (hm : 0 ≤ m)
    (hc : ∀ a, 0 ≤ c a) (hc₀ : ∀ a, c a ≤ c₀) {L : ℕ}
    (hL : ∀ a, (Finset.univ.filter fun i ↦ a ∈ r i).card ≤ L) :
    ∑ i, coneWeight c r (distWeight Γ μ S₀) ρ i * X i ≤
      c₀ * (L * m) * (S₀.card * coneVolume C μ d (ρ / μ)) := by
  have := Fintype.ofFinite τ
  have hw := (isSlowWeight_distWeight (Γ := Γ) hμ.le S₀).nonneg
  rcases isEmpty_or_nonempty τ with hτ | ⟨⟨a₀⟩⟩
  · have hS : S₀ = ∅ := Finset.eq_empty_of_isEmpty _
    have hr : ∀ i, r i = ∅ := fun i ↦ Finset.eq_empty_of_isEmpty _
    simp [coneWeight, hS, hr]
  · have := (hc a₀).trans (hc₀ a₀)
    have h1 := coneSum_distWeight_le hμ hball (div_nonneg hρ hμ.le) Finset.univ
    rw [mul_div_cancel₀ _ hμ.ne'] at h1
    exact (sum_coneWeight_mul_le hw _ hX hm hc hc₀ hL).trans
      (mul_le_mul_of_nonneg_left h1 (by positivity))

end ConeWeight

/-! ### The product formulas -/

namespace ChargeSteps

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M} {ω : κ → ℝ}
  {I τ : Type*}

section Moments

variable (b ω) (h : I → κ → ℝ) (σ χ : I → ℝ)

/-- **The moment of one charge in the first-order formula**,
`(‖h_i x‖ + σ_i (1 + 2 χ_i |t|) ‖x‖) / 2`. -/
def lieMoment (x : (diagonalFlow ω).generatorGraph) (t : ℝ) (i : I) : ℝ :=
  (moment b ω h i x + σ i * (1 + 2 * χ i * |t|) * ‖x.val.1‖) / 2

/-- **The moment of one charge in the symmetric second-order formula**, `K₂ / 12 + K₁ / 24` with
* `K₂ = 2 g (‖h_i x‖ + 2 σ_i (1 + 2 χ_i |t|) ‖x‖)`,
* `K₁ = L m_i + 2 s (‖h_i x‖ + 2 σ_i χ_i |t| ‖x‖) + s σ_i ‖x‖`,
* `m_i = ‖h_i² x‖ + 4 σ_i χ_i |t| ‖h_i x‖ + 4 σ_i² χ_i |t| (χ_i |t| + 1) ‖x‖`. -/
def strangMoment (L : ℕ) (s g : ℝ) (x : (diagonalFlow ω).generatorGraph) (t : ℝ) (i : I) : ℝ :=
  2 * g * (moment b ω h i x + 2 * σ i * (1 + 2 * χ i * |t|) * ‖x.val.1‖) / 12 +
    (L * (moment₂ b ω h i x + 4 * σ i * χ i * |t| * moment b ω h i x +
        4 * σ i ^ 2 * χ i * |t| * (χ i * |t| + 1) * ‖x.val.1‖) +
      2 * s * (moment b ω h i x + 2 * σ i * χ i * |t| * ‖x.val.1‖) + s * σ i * ‖x.val.1‖) / 24

/-- The constant of the first-order formula in the norm is the sum of the moments of the charges
with the weights `χ_i`. -/
theorem lieConstant_eq_sum [Fintype I] (x : (diagonalFlow ω).generatorGraph) (t : ℝ) :
    lieConstant b ω h σ χ x t = ∑ i, χ i * lieMoment b ω h σ χ x t i := by
  rw [lieConstant, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [lieMoment]; ring

/-- The constant of the symmetric formula in the norm is the sum of the moments of the charges with
the weights `χ_i`. -/
theorem strangConstant_eq_sum [Fintype I] (L : ℕ) (s g : ℝ)
    (x : (diagonalFlow ω).generatorGraph) (t : ℝ) :
    strangConstant b ω h σ χ L s g x t = ∑ i, χ i * strangMoment b ω h σ χ L s g x t i := by
  rw [strangConstant, Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [strangMoment]; ring

end Moments

variable [Fintype τ] [Fintype I] {H : Module.End ℂ M} {T : τ → Module.End ℂ M} {c : τ → ℝ}
  {E h : I → κ → ℝ} {σ : I → ℝ} {r : I → Finset τ}
  (hs : ChargeSteps b T E h σ r) (hH : IsDiagonalAddTerms b H ω T c) (hω : ∀ k, ω k = ∑ i, E i k)
  {rel : τ → Finset τ}
  (hcomm : ∀ a, ∀ a' ∉ rel a, Commute (T a') (T a) ∧ ∀ i, a ∈ r i → a' ∉ r i)

include hs hH hω hcomm

/-- **Terms that change energies are local** with respect to their influence sets. -/
theorem localTerms : (diagonalFlow ω).LocalTerms (fun a ↦ extendL2 b (T a)) c
    (influenceSet b T E r) rel where
  selfAdjoint a := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2
    (isSymmetric_extendL2 (hH.bounded a) (hH.symm a))
  norm_le a := norm_extendL2_le (hH.nonneg a) (hH.bounded a)
  commute a X hX := (mem_centralizer_influenceSet_iff.1 hX).1
  far a a' ha := by
    obtain ⟨h1, h2⟩ := hcomm a a' ha
    refine mem_centralizer_influenceSet ?_ fun i hi k j hj ↦ ?_
    · change _ * _ = _ * _
      rw [← extendL2_mul (hH.nonneg _) (hH.bounded _) (hH.bounded _),
        ← extendL2_mul (hH.nonneg _) (hH.bounded _) (hH.bounded _), h1.eq]
    · rw [extendL2_toL2 (hH.bounded a'), toL2_apply] at hj
      exact (hs.eq_of_notMem i a' (h2 i hi) k j hj).1
  conj_mem a t X hX := by
    classical
    obtain ⟨h1, h2⟩ := mem_centralizer_influenceSet_iff.1 hX
    -- the energies that the term changes, and the others
    set s := Finset.univ.filter fun i ↦ a ∈ r i with hsdef
    set ω₁ : κ → ℝ := ∑ i ∈ s, E i with hω₁
    set ω₂ : κ → ℝ := ∑ i ∈ sᶜ, E i with hω₂
    have h3 : ω = ω₁ + ω₂ := by
      rw [hω₁, hω₂, Finset.sum_add_sum_compl]
      exact funext fun k ↦ by rw [hω, Finset.sum_apply]
    have h4 : ∀ t, Commute ((diagonalFlow ω₁).toCLM t) X := fun t ↦
      commute_diagonalFlow_sum s fun i hi ↦ h2 i (Finset.mem_filter.1 hi).2 t
    have h5 : ∀ t, Commute (extendL2 b (T a)) ((diagonalFlow ω₂).toCLM t) := fun t ↦
      (commute_toCLM_diagonalFlow (b := b) (fun k j hj ↦ by
        rw [extendL2_toL2 (hH.bounded a), toL2_apply] at hj
        rw [hω₂, Finset.sum_apply, Finset.sum_apply]
        exact Finset.sum_congr rfl fun i hi ↦
          (hs.eq_of_notMem i a (by simpa [hsdef] using hi) k j hj).1) t).symm
    have h6 : (diagonalFlow ω).conj t X =
        (diagonalFlow ω₂).toCLM (-t) * X * (diagonalFlow ω₂).toCLM t := by
      have h7 : (diagonalFlow ω₁).toCLM (-t) * (diagonalFlow ω₁).toCLM t = 1 :=
        ContinuousLinearMap.ext fun x ↦ (diagonalFlow ω₁).neg_apply_apply t x
      rw [UnitaryFlow.conj, h3, diagonalFlow_add, diagonalFlow_add,
        (commute_diagonalFlow ω₁ ω₂ (-t) (-t)).eq]
      calc _ = (diagonalFlow ω₂).toCLM (-t) * (((diagonalFlow ω₁).toCLM (-t) * X) *
            (diagonalFlow ω₁).toCLM t) * (diagonalFlow ω₂).toCLM t := by simp only [mul_assoc]
        _ = _ := by rw [(h4 (-t)).eq, mul_assoc X, h7, mul_one]
    rw [h6]
    exact mem_centralizer_influenceSet_iff.2 ⟨((h5 (-t)).mul_right h1).mul_right (h5 t),
      fun i hi u ↦ ((commute_diagonalFlow _ _ _ _).mul_right (h2 i hi u)).mul_right
        (commute_diagonalFlow _ _ _ _)⟩

variable {α A : ℝ} (hα : 0 ≤ α) (hA : 0 ≤ A) (hrel : ∀ i k, h i k ^ 2 ≤ α * |ω k| + A)
  {U : UnitaryFlow ℓ²(κ, ℂ)} (hU : IsGeneratedBy b U H)
  {w : τ → ℝ} (hw : ∀ a, 0 ≤ w a) {J : ℝ} (hJ : 0 ≤ J)
  (hJw : ∀ a, ∑ a' ∈ rel a, c a' * w a' ≤ J * w a) {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
  (hO : ∀ a, commutantDist (influenceSet b T E r a) O ≤ ‖O‖ * w a)

include hα hA hrel hU hw hJ hJw hO

/-- **The first-order product formula in a local observable, for an unbounded energy of charges.**
Let `H = D + ∑_a T_a`, `D = ∑_i E_i`, as in `ManyBody.ChargeSteps`, with
`∑_{a ∈ r_i} c_a ≤ χ_i`. Let `O` be a bounded observable whose distance from the commutant of the
influence set of `a` is at most `‖O‖ w_a`, with `∑_{a' ∈ rel a} c_{a'} w_{a'} ≤ J w_a`, and let
`λ_i = ∑_{a ∈ r_i} c_a min (1, e^{2J|t|} w_a)`. For every `x` in the domain of `D` the expectation
values of `O` after `N` steps `e^{-itD/N} e^{-itB/N}` and in `e^{-itH} x` differ by at most
`‖O‖ ‖x‖ ∑_i λ_i (‖h_i x‖ + σ_i (1 + 2 χ_i |t|) ‖x‖) t² / N`. -/
theorem norm_inner_lieStep_iterate_sub_le {χ : I → ℝ} (hχ₀ : ∀ i, ∑ a ∈ r i, c a ≤ χ i)
    (x : (diagonalFlow ω).generatorGraph) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖⟪(fun y ↦ diagonalFlow ω (t / N) (boundedFlow (extendL2 b (∑ a, T a))
          (hH.isSymmetric_sum _) (t / N) y))^[N] x.val.1,
        O ((fun y ↦ diagonalFlow ω (t / N) (boundedFlow (extendL2 b (∑ a, T a))
          (hH.isSymmetric_sum _) (t / N) y))^[N] x.val.1)⟫_ℂ -
      ⟪U t x.val.1, O (U t x.val.1)⟫_ℂ‖ ≤
      2 * ‖O‖ * ‖x.val.1‖ * (∑ i, coneWeight c r w (2 * J * |t|) i *
        lieMoment b ω h σ χ x t i) * (|t| ^ 2 / N) := by
  classical
  have hσ0 := hs.nonneg
  have hχ : ∀ i, 0 ≤ ∑ a ∈ r i, c a := fun i ↦ hH.sum_nonneg _
  have hL := hs.localTerms hH hω hcomm
  have he : extendL2 b (∑ a, T a) = ∑ a, extendL2 b (T a) := extendL2_sum _ fun a _ ↦ hH.bounded a
  rw [hU.eq_perturb hH.apply_basis' (hH.isL2Bounded_sum _) (hH.isSymmetric_sum _)]
  obtain ⟨C, hC, h1, -⟩ := hs.exists_isCommutator_term hH hω hα hA hrel
  have key := hL.norm_inner_lieStep_iterate_sub_le hw hJ hJw hO x.val.1 t
    (κ := fun a ↦ c a * ∑ i with a ∈ r i, 2 * lieMoment b ω h σ χ x t i) (fun a ρ s hst ↦ ?_) hN
  · simp only [← he] at key
    refine key.trans_eq ?_
    rw [sum_coneWeight_mul]
    simp only [← Finset.mul_sum, mul_left_comm _ (2 : ℝ)]
    ring
  · obtain ⟨v, hv, -⟩ := exists_perturb_mem_generatorGraph hL.isSymmetric_sum x.property s
    set y : (diagonalFlow ω).generatorGraph := ⟨_, hv⟩ with hy
    refine ((hC a).norm_conj_sub_le (fun ρ z ↦ ?_) (h1 a) y ρ).trans ?_
    · simp only [moment_applyGraph hα hA hrel]
      congr 2; funext i; congr 2
      exact LinearIsometry.norm_map _ _
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ ?_) (hH.nonneg a)) (abs_nonneg _)
      have h2 := hs.moment_le hH hα hA hrel i x y s 0 0 (by
        rw [UnitaryFlow.map_zero, UnitaryFlow.map_zero]
        simp only [hy, he])
      have h3 : ‖y.val.1‖ = ‖x.val.1‖ := LinearIsometry.norm_map _ _
      rw [h3, lieMoment]
      have := hσ0 i; have := hχ i; have := hχ₀ i; have := (hχ i).trans (hχ₀ i)
      calc _ ≤ moment b ω h i x + 2 * σ i * χ i * (|t| + |0|) * ‖x.val.1‖ +
            σ i * ‖x.val.1‖ := by
            refine add_le_add_left (h2.trans ?_) _
            gcongr
        _ = _ := by rw [abs_zero]; ring

/-- **The symmetric second-order product formula in a local observable, for an unbounded energy of
charges.** In the notation of `ManyBody.ChargeSteps.norm_inner_lieStep_iterate_sub_le`, let a term
change at most `L` charges, with the sum of their `σ_i` at most `s`, let the terms related to a
given one have total norm at most `J`, and let
`λ_i = ∑_{a ∈ r_i} c_a min (1, e^{2JT'} w_a)` with `(1 + 1 / N) |t| ≤ T'`. The expectation values of
`O` after `N` steps `e^{-itD/2N} e^{-itB/N} e^{-itD/2N}` and in `e^{-itH} x` differ by at most
`2 ‖O‖ ‖x‖ ∑_i λ_i m_i |t|³ / N²`, with `m_i` the `ManyBody.ChargeSteps.strangMoment` for
`g = 2J`. -/
theorem norm_inner_strangStep_iterate_sub_le [DecidableEq τ] {χ : I → ℝ}
    (hχ₀ : ∀ i, ∑ a ∈ r i, c a ≤ χ i) {L : ℕ} {s : ℝ}
    (hL : ∀ a, (Finset.univ.filter fun i ↦ a ∈ r i).card ≤ L)
    (hsσ : ∀ a, ∑ i with a ∈ r i, σ i ≤ s) (hs0 : 0 ≤ s) (hg : ∀ a, ∑ a' ∈ rel a, c a' ≤ J)
    (x : (diagonalFlow ω).generatorGraph) (t : ℝ) {N : ℕ} (hN : 0 < N) {T' : ℝ}
    (hT' : |t| + |t / N| ≤ T') :
    ‖⟪(fun y ↦ diagonalFlow ω (t / N / 2) (boundedFlow (extendL2 b (∑ a, T a))
          (hH.isSymmetric_sum _) (t / N) (diagonalFlow ω (t / N / 2) y)))^[N] x.val.1,
        O ((fun y ↦ diagonalFlow ω (t / N / 2) (boundedFlow (extendL2 b (∑ a, T a))
          (hH.isSymmetric_sum _) (t / N) (diagonalFlow ω (t / N / 2) y)))^[N] x.val.1)⟫_ℂ -
      ⟪U t x.val.1, O (U t x.val.1)⟫_ℂ‖ ≤
      2 * ‖O‖ * ‖x.val.1‖ * (∑ i, coneWeight c r w (2 * J * T') i *
        strangMoment b ω h σ χ L s (2 * J) x t i) * (|t| ^ 3 / N ^ 2) := by
  have hσ0 := hs.nonneg
  have hχ : ∀ i, 0 ≤ ∑ a ∈ r i, c a := fun i ↦ hH.sum_nonneg _
  have hχ' : ∀ i, 0 ≤ χ i := fun i ↦ (hχ i).trans (hχ₀ i)
  have hc := hH.nonneg
  have hLT := hs.localTerms hH hω hcomm
  have he : extendL2 b (∑ a, T a) = ∑ a, extendL2 b (T a) := extendL2_sum _ fun a _ ↦ hH.bounded a
  have hm0 : ∀ i z, 0 ≤ moment b ω h i z := fun _ _ ↦ norm_nonneg _
  rw [hU.eq_perturb hH.apply_basis' (hH.isL2Bounded_sum _) (hH.isSymmetric_sum _)]
  obtain ⟨C, hC, h1, h2⟩ := hs.exists_isCommutator_term hH hω hα hA hrel
  -- the moments along the steps
  set X₁ : I → ℝ := fun i ↦ moment b ω h i x + 4 * σ i * χ i * |t| * ‖x.val.1‖ with hX₁
  set X₂ : I → ℝ := fun i ↦ L * (moment₂ b ω h i x + 4 * σ i * χ i * |t| * moment b ω h i x +
        4 * σ i ^ 2 * χ i * |t| * (χ i * |t| + 1) * ‖x.val.1‖) +
      2 * s * (moment b ω h i x + 2 * σ i * χ i * |t| * ‖x.val.1‖) + s * σ i * ‖x.val.1‖ with hX₂
  have hX₁0 : ∀ i, 0 ≤ X₁ i := fun i ↦ by
    have := hσ0 i; have := hχ' i; have := hm0 i x
    positivity
  have key := hLT.norm_inner_strangStep_iterate_sub_le hC hw hJ hg hJw hO x.property t
    (m := fun a ↦ c a * ∑ i with a ∈ r i, (X₁ i + σ i * ‖x.val.1‖))
    (m' := fun a ↦ c a * ∑ i with a ∈ r i, (X₁ i + 3 * σ i * ‖x.val.1‖))
    (κ := fun a ↦ c a * ∑ i with a ∈ r i, X₂ i)
    (fun a ↦ mul_nonneg (hc a) (Finset.sum_nonneg fun i _ ↦ by
      have := hX₁0 i; have := hσ0 i; positivity))
    (fun a z v ρ u hv hu hz ↦ ?_) (fun a z v ρ u hv hz ↦ ?_) hN hT'
  · simp only [← he] at key
    refine key.trans ?_
    have hw' : ∀ a, 0 ≤ min 1 (Real.exp (2 * J * T') * w a) := fun a ↦ by
      have := hw a; positivity
    rw [sum_coneWeight_mul]
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun a _ ↦ ?_) (by positivity)) (by positivity)
    have h3 : 3 * (c a * ∑ i with a ∈ r i, (X₁ i + σ i * ‖x.val.1‖)) +
        c a * ∑ i with a ∈ r i, (X₁ i + 3 * σ i * ‖x.val.1‖) ≤
        4 * (c a * ∑ i with a ∈ r i, (X₁ i + 2 * σ i * ‖x.val.1‖)) := by
      have h4 : 3 * ∑ i with a ∈ r i, (X₁ i + σ i * ‖x.val.1‖) +
          ∑ i with a ∈ r i, (X₁ i + 3 * σ i * ‖x.val.1‖) ≤
            4 * ∑ i with a ∈ r i, (X₁ i + 2 * σ i * ‖x.val.1‖) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have := mul_nonneg (hσ0 i) (norm_nonneg x.val.1)
        nlinarith
      have := mul_le_mul_of_nonneg_left h4 (hc a)
      linarith
    have h5 : ∑ i with a ∈ r i, strangMoment b ω h σ χ L s (2 * J) x t i =
        4 * J / 12 * ∑ i with a ∈ r i, (X₁ i + 2 * σ i * ‖x.val.1‖) +
          (∑ i with a ∈ r i, X₂ i) / 24 := by
      rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [strangMoment, hX₁, hX₂]
      ring
    rw [h5]
    calc _ ≤ J * (min 1 (Real.exp (2 * J * T') * w a) *
          (4 * (c a * ∑ i with a ∈ r i, (X₁ i + 2 * σ i * ‖x.val.1‖)))) / 12 +
          min 1 (Real.exp (2 * J * T') * w a) * (c a * ∑ i with a ∈ r i, X₂ i) / 24 := by
          have := hw' a
          gcongr
      _ = _ := by ring
  · -- the commutators and the commutators after a term
    have hz' := hz
    simp only [← he] at hz'
    have h3 : ‖z.val.1‖ = ‖x.val.1‖ := by
      rw [← LinearIsometry.norm_map (boundedFlow _ hLT.isSymmetric_sum u), hz,
        LinearIsometry.norm_map, LinearIsometry.norm_map]
    have h4 : ∀ i, moment b ω h i z ≤ X₁ i := fun i ↦ by
      refine (hs.moment_le hH hα hA hrel i x z v ρ u hz').trans ?_
      have := hσ0 i; have := hχ i; have := hχ₀ i; have := (hχ i).trans (hχ₀ i)
      calc _ ≤ moment b ω h i x + 2 * σ i * χ i * (|t| + |t|) * ‖x.val.1‖ := by gcongr
        _ = _ := by rw [hX₁]; ring
    refine ⟨(h1 a z).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (hc a)),
      fun a' _ ↦ (h1 a _).trans ?_⟩
    · rw [h3]; exact add_le_add_left (h4 i) _
    · have h5 : ‖extendL2 b (T a') z.val.1‖ ≤ c a' * ‖x.val.1‖ := by
        rw [← h3]; exact ContinuousLinearMap.le_of_opNorm_le _ (hLT.norm_le a') _
      rw [mul_left_comm (c a')]
      refine mul_le_mul_of_nonneg_left ?_ (hc a)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h6 := hs.moment_term_le hH hα hA hrel (hC a') i z
      rw [h3] at h6
      have := hc a'; have := hσ0 i; have := h4 i
      calc _ ≤ c a' * (X₁ i + 2 * σ i * ‖x.val.1‖) + σ i * (c a' * ‖x.val.1‖) :=
            add_le_add (h6.trans (by gcongr)) (mul_le_mul_of_nonneg_left h5 (hσ0 i))
        _ = _ := by ring
  · -- the second commutators with the energy
    refine (h2 L s hL hsσ a u z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ ?_) (hc a)) (abs_nonneg _))
    set y := (diagonalFlow ω).applyGraph (-ρ) z with hy
    have hy1 : y.val.1 = (diagonalFlow ω).perturb (extendL2 b (∑ a, T a))
        (hH.isSymmetric_sum _) v x.val.1 := by
      change diagonalFlow ω (-ρ) z.val.1 = _
      rw [hz, UnitaryFlow.neg_apply_apply]
      simp only [he]
    have h3 : ‖z.val.1‖ = ‖x.val.1‖ := by
      rw [hz, LinearIsometry.norm_map, LinearIsometry.norm_map]
    rw [h3, ← moment_applyGraph hα hA hrel i (-ρ) z, ← moment₂_applyGraph hα hA hrel i (-ρ) z,
      ← hy, hX₂]
    have h4 := hs.moment_le hH hα hA hrel i x y v 0 0 (by
      rw [UnitaryFlow.map_zero, UnitaryFlow.map_zero, hy1])
    have h5 := hs.moment₂_le hH hα hA hrel i x y v hy1
    have := hσ0 i; have := hχ i; have := hχ₀ i; have := hχ' i; have := hm0 i x
    rw [abs_zero, add_zero] at h4
    have h6 : moment b ω h i y ≤ moment b ω h i x + 2 * σ i * χ i * |t| * ‖x.val.1‖ :=
      h4.trans (by gcongr)
    have h7 : moment₂ b ω h i y ≤ moment₂ b ω h i x +
        4 * σ i * χ i * |t| * moment b ω h i x +
          4 * σ i ^ 2 * χ i * |t| * (χ i * |t| + 1) * ‖x.val.1‖ := by
      refine h5.trans ?_
      calc _ ≤ moment₂ b ω h i x + 2 * (2 * σ i * χ i) * |t| * moment b ω h i x +
              ((2 * σ i * χ i * |t|) ^ 2 + 2 * σ i * (2 * σ i * χ i) * |t|) * ‖x.val.1‖ := by
            gcongr
        _ = _ := by ring
    dsimp only
    gcongr

end ChargeSteps

/-! ### Observables -/

section Observables

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M} {I τ : Type*}
  {T : τ → Module.End ℂ M} {E : I → κ → ℝ} {r : I → Finset τ} {a : τ}

/-- **Functions of the configuration as observables**: a bounded function `f` that the term `a` does
not change commutes with the influence set of `a`. -/
theorem diagonalEnd_mem_centralizer_influenceSet {f : κ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ k, |f k| ≤ C) {c : ℝ} (hT : IsL2Bounded b (T a) c)
    (ha : ∀ k j, b.repr (T a (b k)) j ≠ 0 → f j = f k) :
    extendL2 b (diagonalEnd b fun k ↦ (f k : ℂ)) ∈
      Subalgebra.centralizer ℂ (influenceSet b T E r a) := by
  have hb : IsL2Bounded b (diagonalEnd b fun k ↦ (f k : ℂ)) C :=
    isL2Bounded_diagonalEnd hC fun k ↦ by rw [Complex.norm_real]; exact hf k
  refine mem_centralizer_influenceSet
    ((isMultiplication_extendL2 (diagonalEnd_basis _) hb).commute_of_apply_ne_zero (b := b)
      fun k j hj ↦ ?_).symm fun i _ k j hj ↦ ?_
  · rw [extendL2_toL2 hT, toL2_apply] at hj
    exact ha k j hj
  · rw [extendL2_toL2 hb, toL2_apply] at hj
    rw [eq_of_repr_diagonalEnd_ne_zero hj]

end Observables

/-! ### Functions of integer charges -/

namespace ChargeTerms

variable {κ M τ I ι : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {D : I → Module.End ℂ M} {T : τ → Module.End ℂ M} {c : τ → ℝ} {ω : I → κ → ℝ}
  {q : I → κ → ℤ} {F : I → ℤ → ℝ} {r : I → Finset τ} {f : ι → κ → ℕ} {s : ι → Finset τ}
  {rel : τ → τ → Prop} (h : ChargeTerms b D T c ω r f s rel)

include h

/-- **The terms of the Hamiltonian as observables**: a term commutes with the influence sets of the
terms unrelated to it. -/
theorem extendL2_mem_centralizer_influenceSet {a a' : τ} (haa : ¬rel a a') :
    extendL2 b (T a') ∈ Subalgebra.centralizer ℂ (influenceSet b T ω r a) := by
  refine mem_centralizer_influenceSet ?_ fun i hi k j hj ↦ ?_
  · change _ * _ = _ * _
    rw [← extendL2_mul (h.nonneg _) (h.bounded _) (h.bounded _),
      ← extendL2_mul (h.nonneg _) (h.bounded _) (h.bounded _), (h.commute a a' haa).eq]
  · rw [extendL2_toL2 (h.bounded a'), toL2_apply] at hj
    rw [h.energy_eq i a' (h.notMem_energy a a' haa i hi) k j hj]

variable (hq : IntegerCharges b T ω q F r) {σ : I → ℝ}
  (hσ : ∀ i n, |halfSecondDiff (F i) n| ≤ σ i) [Fintype I] [Fintype τ]
  (hF : ∀ i, BddBelow (Set.range (F i)) ∨ ∃ B : ℤ, ∀ k, |q i k| ≤ B)
  {U W : UnitaryFlow ℓ²(κ, ℂ)} (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a))
  (hW : IsGeneratedBy b W (∑ a, T a)) {χ : I → ℝ} (hχ : ∀ i, ∑ a ∈ r i, c a ≤ χ i)
  [DecidableRel rel] {g : ℝ} (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hg0 : 0 ≤ g)
  {μ : ℝ} (hμ : 0 ≤ μ) {S₀ : Finset τ} {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
  (hO : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ (influenceSet b T ω r a))

omit h [Fintype I] [Fintype τ] [DecidableRel rel] in
private theorem adj_fromRel {a a' : τ} (haa : rel a a') :
    a' = a ∨ (SimpleGraph.fromRel rel).Adj a a' := by
  by_cases h1 : a' = a
  · exact .inl h1
  · exact .inr ((SimpleGraph.fromRel_adj _ _ _).2 ⟨Ne.symm h1, .inl haa⟩)

include hq hσ hF hU hW hχ hg hg0 hμ hO

/-- **The first-order product formula in a local observable for functions of integer charges,
without a cutoff.** Let `H = ∑_i F_i(q_i) + ∑_a T_a` as in
`ManyBody.ChargeTerms.norm_lieStep_iterate_sub_le`, let the terms related to a given one have total
norm at most `g`, and let the bounded observable `O` commute with the terms outside the finite set
`S₀` and with the energies that these terms change. For `μ ≥ 0` let
`λ_i = ∑_{a ∈ r_i} c_a min (1, e^{2 e^μ g |t|} ∑_{a₀ ∈ S₀} e^{-μ d(a, a₀)})`, with the distance in
the graph of the relation. For every state `x` in the domain of the diagonal energy the expectation
values of `O` after `N` steps and after the exact evolution differ by at most
`‖O‖ ‖x‖ ∑_i λ_i (‖h_i x‖ + σ_i (1 + 2 χ_i |t|) ‖x‖) t² / N`. -/
theorem norm_inner_lieStep_iterate_sub_le
    (x : (diagonalFlow fun k ↦ ∑ i, ω i k).generatorGraph) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖⟪(fun y ↦ diagonalFlow (fun k ↦ ∑ i, ω i k) (t / N) (W (t / N) y))^[N] x.val.1,
        O ((fun y ↦ diagonalFlow (fun k ↦ ∑ i, ω i k) (t / N) (W (t / N) y))^[N] x.val.1)⟫_ℂ -
      ⟪U t x.val.1, O (U t x.val.1)⟫_ℂ‖ ≤
      2 * ‖O‖ * ‖x.val.1‖ * (∑ i, coneWeight c r (distWeight (SimpleGraph.fromRel rel) μ S₀)
          (2 * (Real.exp μ * g) * |t|) i *
        ChargeSteps.lieMoment b _ (fun i k ↦ centralDiff (F i) (q i k)) σ χ x t i) *
          (|t| ^ 2 / N) := by
  classical
  obtain ⟨α, A, hα, hA, hrel⟩ := hq.exists_relative_bound hσ hF
  have hw := isSlowWeight_distWeight (Γ := SimpleGraph.fromRel rel) hμ S₀
  rw [h.isDiagonalAddTerms.eq_boundedFlow hW]
  exact (hq.chargeSteps hσ).norm_inner_lieStep_iterate_sub_le h.isDiagonalAddTerms (fun _ ↦ rfl)
    (rel := fun a ↦ Finset.univ.filter (rel a)) (fun a a' ha ↦ by
      have h1 : ¬rel a a' := by simpa using ha
      exact ⟨(h.commute a a' h1).symm, h.notMem_energy a a' h1⟩)
    hα hA hrel hU hw.nonneg (by positivity)
    (sum_mul_distWeight_le hμ (fun a a' ha ↦ adj_fromRel (Finset.mem_filter.1 ha).2) h.nonneg hg)
    (commutantDist_le_mul_weight hw.nonneg (S₀ := S₀) (fun a ha ↦ hw.one_le a ha) hO) hχ x t hN

/-- **The symmetric second-order product formula in a local observable for functions of integer
charges, without a cutoff.** In the notation of
`ManyBody.ChargeTerms.norm_inner_lieStep_iterate_sub_le`, let a term change at most `L` charges,
with the sum of their `σ_i` at most `S`, and let the weights `λ_i` be those of the time `2 |t|`. The
expectation values differ by at most `2 ‖O‖ ‖x‖ ∑_i λ_i m_i |t|³ / N²`, with `m_i` the
`ManyBody.ChargeSteps.strangMoment` for `2 e^μ g`. -/
theorem norm_inner_strangStep_iterate_sub_le [DecidableEq τ] {L : ℕ} {S : ℝ}
    (hL : ∀ a, (Finset.univ.filter fun i ↦ a ∈ r i).card ≤ L)
    (hS : ∀ a, ∑ i with a ∈ r i, σ i ≤ S) (hS0 : 0 ≤ S)
    (x : (diagonalFlow fun k ↦ ∑ i, ω i k).generatorGraph) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖⟪(fun y ↦ diagonalFlow (fun k ↦ ∑ i, ω i k) (t / N / 2)
          (W (t / N) (diagonalFlow (fun k ↦ ∑ i, ω i k) (t / N / 2) y)))^[N] x.val.1,
        O ((fun y ↦ diagonalFlow (fun k ↦ ∑ i, ω i k) (t / N / 2)
          (W (t / N) (diagonalFlow (fun k ↦ ∑ i, ω i k) (t / N / 2) y)))^[N] x.val.1)⟫_ℂ -
      ⟪U t x.val.1, O (U t x.val.1)⟫_ℂ‖ ≤
      2 * ‖O‖ * ‖x.val.1‖ * (∑ i, coneWeight c r (distWeight (SimpleGraph.fromRel rel) μ S₀)
          (2 * (Real.exp μ * g) * (2 * |t|)) i *
        ChargeSteps.strangMoment b _ (fun i k ↦ centralDiff (F i) (q i k)) σ χ L S
          (2 * (Real.exp μ * g)) x t i) * (|t| ^ 3 / N ^ 2) := by
  obtain ⟨α, A, hα, hA, hrel⟩ := hq.exists_relative_bound hσ hF
  have hw := isSlowWeight_distWeight (Γ := SimpleGraph.fromRel rel) hμ S₀
  rw [h.isDiagonalAddTerms.eq_boundedFlow hW]
  refine (hq.chargeSteps hσ).norm_inner_strangStep_iterate_sub_le h.isDiagonalAddTerms
    (fun _ ↦ rfl) (rel := fun a ↦ Finset.univ.filter (rel a)) (fun a a' ha ↦ by
      have h1 : ¬rel a a' := by simpa using ha
      exact ⟨(h.commute a a' h1).symm, h.notMem_energy a a' h1⟩)
    hα hA hrel hU hw.nonneg (by positivity)
    (sum_mul_distWeight_le hμ (fun a a' ha ↦ adj_fromRel (Finset.mem_filter.1 ha).2) h.nonneg hg)
    (commutantDist_le_mul_weight hw.nonneg (S₀ := S₀) (fun a ha ↦ hw.one_le a ha) hO) hχ hL hS hS0
    (fun a ↦ (hg a).trans (le_mul_of_one_le_left hg0 (Real.one_le_exp hμ))) x t hN ?_
  rw [two_mul, abs_div, Nat.abs_cast]
  exact add_le_add_right (div_le_self (abs_nonneg t) (by exact_mod_cast hN)) _

end ChargeTerms

end ManyBody

end
