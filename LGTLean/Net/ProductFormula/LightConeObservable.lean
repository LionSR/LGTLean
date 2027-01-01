/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CommutantPropagation
import LGTLean.Net.LightCone
import LGTLean.Net.ProductFormula.DrivenTerms
import LGTLean.Net.ProductFormula.LocalObservable
import LGTLean.Net.ProductFormula.SizedTerms

/-!
# Trotter errors of a local observable and the volume of its light cone

The error of a product formula on an observable `O` in the Heisenberg picture is bounded in
`LGTLean.Net.ProductFormula.LocalObservable` by a constant that grows exponentially in time. Here
the constant is proportional to the volume of the light cone of `O`, so that for interactions of
finite range or with exponential decay the error is polynomial in time, also for a time-dependent
Hamiltonian `H(s) = ∑_k H_k(s)` with the evolution `U`: for the steps
`S = 𝒮_{N-1}(t/N) ⋯ 𝒮_0(t/N)` of a product formula of order `p ≥ 1` for any parts of `H`,

`‖S* O S - U(t)* O U(t)‖ ≤ 2 E M ‖O‖ vol(O, t)`,
`E = γ^{p+1}/(p+1) p! (4M/η)^p t^{p+1}/N^p + (4M/η) (ω t²/(6N) + L t³/(12N²)) + δ t`,

with explicit constants that do not depend on the finite region on which `H` is defined. The three
terms of `E` are explained in `LGTLean.Net.ProductFormula.DrivenTerms`: the first is the error for
time-independent terms, and only this term is left for them.

**The setting.** The sites are any type `V`, and every part of `H` is the sum
`∑_{Y ⊆ Λ} Φ_k(s)(Y)` of a potential on a net of local algebras, for a finite region `Λ`. The bounds
`‖Φ_k(s)(Y)‖ ≤ f_k(Y)` satisfy `∑_{Y ∋ x} e^{η|Y|} ∑_k f_k(Y) ≤ M`, so that the regions `Y` need not
have a bounded number of sites. The propagation is measured by weights `w(x) ≥ 0`, at least `1` on
the region of `O`, with `∑_{Y ∋ x, |Y| > 1} ∑_k f_k(Y) ∑_{y ∈ Y} w(y) ≤ J w(x)`; the volume is
`∑_{x ∈ Λ} min(1, e^{2Jt(1 + ‖a‖₁/N)} w(x))`, with `‖a‖₁` the sum of the absolute values of the
coefficients of `𝒮`. The number `N` of steps is arbitrary.

* On a graph, for regions that are connected, `w` is the sum of `e^{-μ d(x, y)}` over the sites `y`
  of `O`. If the balls of radius `r` have at most `C (1 + r)^d` sites, the volume is at most
  `|S₀| C d! (1 - e^{-μ})^{-(d+1)} (2 + vt(1 + ‖a‖₁/N))^d`: the error is polynomial in time.
* For a kernel `F` with `∑_y F(x, y) F(y, z) ≤ C F(x, z)`, such as `(1 + d(x, y))^{-α}` in any
  metric space in which `∑_y (1 + d(x, y))^{-α}` is bounded, `w` is the sum of `F(x, y)` over the
  sites `y` of `O`. This covers power laws: on `ℤ^d` for every `α > d`. The error has the same power
  of `N` and does not depend on `Λ`, but here the bound of the volume grows exponentially in time.

**The proof** is that of `ProductFormula.norm_conj_drivenFormula_sub_le`: a telescoping sum over the
steps, in which the *exact* evolution is applied to `O` first, so that one step is compared with the
exact evolution on an observable in the light cone. The order condition gives the integral of nested
commutators of `p + 1` terms along the path of the exponentials of the formula. A nested commutator
is bounded by the norms of the terms and the commutator of the observable on this path with one of
its terms, and this commutator is at most the distance of the observable to the commutant of the
algebra of the region of the term (`ManyBody.IsEvolution.commutantDist_conj_le`), which is small
outside the light cone. Only the full exponentials of the formula and the light cone of the full `H`
occur, and no term of the formula is dropped.

**On-site terms of any size**, which would enter `M` with their norm, are treated for
time-independent terms `h_a` of bounded strength as in
`LGTLean.Net.ProductFormula.OnSiteObservable`; the condition `N ≥ 8gγ|t|` is needed there. The
distance is then that in a graph on the terms.

**Comparison with the source.** See `LGTLean.Net.ProductFormula.LocalObservable`.

These statements mention no gauge theory and belong in QICLean.

*Sources.* Childs, Su, Tran, Wiebe and Zhu, "A Theory of Trotter Error", arXiv:1912.08854,
`local-observable.tex` and `app.tex`, lines 198–317, for the question. The class of kernels `F` is
that of Nachtergaele, Ogata and Sims, arXiv:math-ph/0603064. The bounds are not in these sources.

## Main results

* `ProductFormula.norm_heisenberg_drivenFormula_sub_le_of_potential` — time-dependent potentials on
  a net, and any weights.
* `ProductFormula.norm_heisenberg_drivenFormula_sub_le_of_graph`,
  `ProductFormula.norm_heisenberg_suzuki_driven_sub_le_of_graph` — the polynomial light cone.
* `ProductFormula.norm_heisenberg_drivenFormula_sub_le_of_kernel`,
  `ProductFormula.norm_heisenberg_drivenFormula_sub_le_of_powerLaw` — power laws.
* `ProductFormula.norm_heisenberg_productFormula_pow_sub_le_of_graph`,
  `ProductFormula.norm_heisenberg_productFormula_pow_sub_le_of_powerLaw` — the powers of a formula
  for a time-independent Hamiltonian and times of any sign, as instances.
* `ProductFormula.norm_heisenberg_onSite_productFormula_pow_sub_le_of_graph`,
  `ProductFormula.norm_heisenberg_productFormula_pow_sub_le_of_termGraph` — terms on a graph, with
  and without on-site terms of any size.
-/

open NormedSpace Set Finset ManyBody MeasureTheory
open scoped Nat

namespace ProductFormula

/-! ### Potentials on a net of local algebras -/

section Potential

open ManyBody.Potential

variable {V : Type*} [DecidableEq V] {A : Type*} [CStarAlgebra A] {𝔄 : LocalNet ℂ V A}
  {κ : Type*} [Fintype κ] [DecidableEq κ] {Λ : Finset V}
  {Φ : κ → ℝ → Finset V → A} {Ψ : ℕ → κ → Finset V → A} {f : κ → Finset V → ℝ} {ω L δ : ℝ}

omit [DecidableEq V] [DecidableEq κ] in
private theorem sum_parts_eq {R : Type*} [AddCommMonoid R] (F : κ → Finset V → R) :
    ∑ a : κ × Λ.powerset, F a.1 a.2 = ∑ Y ∈ Λ.powerset, ∑ k, F k Y := by
  rw [Fintype.sum_prod_type_right]
  exact sum_coe_sort Λ.powerset fun Y ↦ ∑ k, F k Y

omit [DecidableEq V] in
private theorem sum_part_eq {R : Type*} [AddCommMonoid R] (F : κ → Finset V → R) (k : κ) :
    ∑ a : κ × Λ.powerset with a.1 = k, F a.1 a.2 = totalOn Λ (F k) := by
  rw [sum_filter, Fintype.sum_prod_type_right]
  simp only [sum_ite_eq', Finset.mem_univ, ite_true]
  exact sum_coe_sort Λ.powerset fun Y ↦ F k Y

/-- The operators that commute with the commutant of the algebra of the region `Z`, a closed
subspace that contains this algebra. -/
private def closedRegion (𝔄 : LocalNet ℂ V A) (Z : Finset V) : Submodule ℂ A :=
  Subalgebra.toSubmodule
    (Subalgebra.centralizer ℂ (Subalgebra.centralizer ℂ (𝔄.region Z : Set A) : Set A))

omit [DecidableEq V] in
private theorem closedRegion_le_centralizer {Y Z : Finset V} (h : Disjoint Y Z) {X : A}
    (hX : X ∈ closedRegion 𝔄 Y) : X ∈ Subalgebra.centralizer ℂ (𝔄.region Z : Set A) := by
  refine (Subalgebra.mem_centralizer_iff ℂ).2 fun X' hX' ↦ ?_
  exact (Subalgebra.mem_centralizer_iff ℂ).1 hX X' ((Subalgebra.mem_centralizer_iff ℂ).2
    fun X'' hX'' ↦ (𝔄.commute_of_disjoint h hX'' hX').eq)

/-- **The error of a product formula on a local observable, for time-dependent potentials on a net
of local algebras.** Let the parts of `H(s)` be the sums `∑_{Y ⊆ Λ} Φ_k(s)(Y)` of self-adjoint local
potentials, and let `Ψ_{n,k}` be the potentials in the step `n < N` of length `t/N`, with
`‖Φ_k(s)(Y)‖, ‖Ψ_{n,k}(Y)‖ ≤ f_k(Y)` and the other bounds of `ProductFormula.SampledTerms`. Let
`∑_{Y ∋ x} e^{η|Y|} ∑_k f_k(Y) ≤ M`, let `O` be localized in `S₀`, and let the weights `w(x) ≥ 0`,
with `w ≥ 1` on `S₀`, satisfy `∑_{Y ∋ x, |Y| > 1} ∑_k f_k(Y) ∑_{y ∈ Y} w(y) ≤ J w(x)`. For a formula
of order `p ≥ 1` with `∑_{j : k_j = k} |a_j| ≤ γ` and any number `N` of steps, with
`S = 𝒮_{N-1}(t/N) ⋯ 𝒮_0(t/N)` and the evolution `U`,

`‖S* O S - U(t)* O U(t)‖ ≤ 2 E M ‖O‖ ∑_{x ∈ Λ} min(1, e^{2J(t + (t/N) ∑_j |a_j|)} w(x))`,
`E = γ^{p+1}/(p+1) p! (4M/η)^p t^{p+1}/N^p + (4M/η) (ω t²/(6N) + L t³/(12N²)) + δ t`.

The terms on one site do not enter the velocity `J`. -/
theorem norm_heisenberg_drivenFormula_sub_le_of_potential {t : ℝ} {N : ℕ}
    (hY : SampledTerms (fun a : κ × Finset V ↦ f a.1 a.2) (fun a s ↦ Φ a.1 s a.2)
      (fun n a ↦ Ψ n a.1 a.2) (t / N) ω L δ N) (ht : 0 < t) (hN : 0 < N)
    (hΦ : ∀ k s, IsLocal 𝔄 (Φ k s)) (hΨ : ∀ n k, IsLocal 𝔄 (Ψ n k)) {η M : ℝ} (hη : 0 < η)
    (hM0 : 0 ≤ M) (hM : NormLE η (fun Z ↦ ∑ k, f k Z) M) {w : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ x, ∑ Y ∈ Λ.powerset with x ∈ Y ∧ 1 < #Y, (∑ k, f k Y) * ∑ y ∈ Y, w y ≤ J * w x)
    {S₀ : Finset V} (hS₀ : ∀ x ∈ S₀, 1 ≤ w x) {B : A} (hB : B ∈ 𝔄.region S₀)
    {l : List (ℝ × κ)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : ∀ n, IsOrder (productFormula (fun k ↦ (-Complex.I) • totalOn Λ (Ψ n k)) l)
      ((-Complex.I) • ∑ k, totalOn Λ (Ψ n k)) p) {U : ℝ → A}
    (hU : IsEvolution (fun s ↦ ∑ k, totalOn Λ (Φ k s)) U) :
    ‖star (drivenFormula (fun n k ↦ totalOn Λ (Ψ n k)) l (t / N) N) * B *
          drivenFormula (fun n k ↦ totalOn Λ (Ψ n k)) l (t / N) N - star (U t) * B * U t‖ ≤
      2 * drivenError γ p (4 * M / η) ω L δ t N * M *
        (‖B‖ * coneSum Λ w (2 * J * (t + t / N * (l.map fun x ↦ |x.1|).sum))) := by
  have hf : ∀ k Z, 0 ≤ f k Z := fun k Z ↦ hY.nonneg (k, Z)
  have hf' : ∀ Z, ‖∑ k, f k Z‖ = ∑ k, f k Z := fun Z ↦
    Real.norm_of_nonneg (sum_nonneg fun k _ ↦ hf k Z)
  have hpart : ∀ (F : κ → Finset V → A) k,
      ∑ a : κ × Λ.powerset with a.1 = k, F a.1 a.2 = totalOn Λ (F k) := sum_part_eq
  have htot : ∀ F : κ → Finset V → A, ∑ a : κ × Λ.powerset, F a.1 a.2 = ∑ k, totalOn Λ (F k) :=
    fun F ↦ by
      rw [sum_parts_eq F, sum_comm]
      rfl
  have hle : ∀ Z, 𝔄.region Z ≤ Subalgebra.centralizer ℂ
      (Subalgebra.centralizer ℂ (𝔄.region Z : Set A) : Set A) := fun Z ↦
    Set.subset_centralizer_centralizer
  set E := 2 * J * (t + t / N * (l.map fun x ↦ |x.1|).sum) with hE
  -- the terms that meet a region
  have hmeet : ∀ (f : Finset V → ℝ) (_ : ∀ Y, 0 ≤ f Y) (C : V → ℝ) (Z : Finset V),
      (∀ x, ∑ Y ∈ Λ.powerset with x ∈ Y, f Y ≤ C x) →
      ∑ Y ∈ Λ.powerset with ¬Disjoint Y Z, f Y ≤ ∑ x ∈ Z, C x := fun f hf C Z hC ↦
    (sum_not_disjoint_le_sum hf Z).trans (sum_le_sum fun x _ ↦ hC x)
  have key := norm_heisenberg_drivenFormula_sub_le (grp := Prod.fst)
    (W := fun a : κ × Λ.powerset ↦ closedRegion 𝔄 a.2.val)
    (r := fun a b ↦ ¬Disjoint b.2.val a.2.val) (n := fun a ↦ #a.2.val) (η := η) (M := M)
    (S := fun a ↦ (𝔄.region a.2.val : Set A))
    (rel := fun a ↦ {b | ¬Disjoint b.2.val a.2.val ∧ ¬b.2.val ⊆ a.2.val})
    (w := fun a ↦ ∑ x ∈ a.2.val, w x) (J := J) (O := B) (l := l) (γ := γ) (p := p) (U := U)
    (hY.comp fun a : κ × Λ.powerset ↦ (a.1, a.2.val)) ht hN
    (fun a ↦ Set.isClosed_centralizer _) (fun a s ↦ hle _ (hΦ a.1 s a.2.val))
    (fun n a ↦ hle _ (hΨ n a.1 a.2.val))
    (fun a b hab X hX X' hX' ↦ ((Subalgebra.mem_centralizer_iff ℂ).1 hX X'
      (closedRegion_le_centralizer (not_not.mp hab) hX')).symm)
    (fun a b hab h' ↦ hab h'.symm) (fun a ↦ Nat.cast_nonneg _) hM0 hη (fun a ↦ ?_)
    (fun a X hX C hC ↦ ((Subalgebra.mem_centralizer_iff ℂ).1 hX C hC).symm)
    (fun a b hb X hX C hC ↦ ?_)
    (fun a ↦ sum_nonneg fun x _ ↦ hw x) hJ0 (fun a ↦ ?_) (fun a ↦ ?_) hγ hl hp
    (fun n ↦ by simpa only [hpart (Ψ n), htot (Ψ n)] using hS n)
    ((congrArg (IsEvolution · U) (funext fun s ↦ htot fun k ↦ Φ k s)).mpr hU)
  · simp only [hpart (Ψ _)] at key
    refine key.trans ?_
    have h1 : ∑ a : κ × Λ.powerset, Real.exp (η * #a.2.val) * f a.1 a.2.val *
        min 1 (Real.exp E * ∑ x ∈ a.2.val, w x) ≤ M * coneSum Λ w E := by
      set m : V → ℝ := fun x ↦ min 1 (Real.exp E * w x) with hm
      have hm0 : ∀ x, 0 ≤ m x := fun x ↦
        le_min zero_le_one (mul_nonneg (Real.exp_pos _).le (hw x))
      have h2 : ∀ Z : Finset V, min 1 (Real.exp E * ∑ x ∈ Z, w x) ≤ ∑ x ∈ Z, m x := fun Z ↦ by
        by_cases hx : ∃ x ∈ Z, 1 ≤ Real.exp E * w x
        · obtain ⟨x, hxZ, hx1⟩ := hx
          have h4 : m x = 1 := min_eq_left hx1
          exact (min_le_left _ _).trans
            (h4.symm.trans_le (single_le_sum (fun y _ ↦ hm0 y) hxZ))
        · push Not at hx
          rw [mul_sum, sum_congr rfl fun x hxZ ↦ min_eq_right (hx x hxZ).le]
          exact min_le_right _ _
      calc _ ≤ ∑ a : κ × Λ.powerset, Real.exp (η * #a.2.val) * f a.1 a.2 *
              ∑ x ∈ a.2.val, m x := sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (h2 _) (mul_nonneg (Real.exp_pos _).le (hf _ _))
        _ = ∑ Y ∈ Λ.powerset, ∑ x ∈ Y, m x * (Real.exp (η * #Y) * ∑ k, f k Y) := by
            rw [sum_parts_eq fun k Y ↦ Real.exp (η * #Y) * f k Y * ∑ x ∈ Y, m x]
            refine sum_congr rfl fun Y _ ↦ ?_
            rw [← sum_mul, ← mul_sum, ← sum_mul, mul_comm]
        _ = ∑ x ∈ Λ, m x * ∑ Y ∈ Λ.powerset with x ∈ Y, Real.exp (η * #Y) * ∑ k, f k Y := by
            simp only [mul_sum _ _ (m _), sum_filter]
            rw [sum_comm]
            refine sum_congr rfl fun Z hZ ↦ ?_
            simp only [mul_ite, mul_zero]
            rw [← sum_filter, filter_mem_eq_inter, Finset.inter_eq_right.mpr (mem_powerset.mp hZ)]
        _ ≤ ∑ x ∈ Λ, m x * M := by
            refine sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hm0 x)
            simpa [hf'] using hM x Λ
        _ = _ := by rw [← sum_mul, mul_comm]; rfl
    have h3 := drivenError_nonneg hγ (by positivity : 0 ≤ 4 * M / η) hY.nonneg_osc hY.nonneg_lip
      hY.nonneg_step ht.le p N
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (norm_nonneg B))
      (by positivity)).trans_eq (by ring)
  · -- the sizes
    have h1 := hmeet (fun Y ↦ Real.exp (η * #Y) * ∑ k, f k Y)
      (fun Y ↦ mul_nonneg (Real.exp_pos _).le (sum_nonneg fun k _ ↦ hf k Y))
      (fun _ ↦ M) a.2 fun x ↦ by simpa [hf'] using hM x Λ
    rw [sum_const, nsmul_eq_mul] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [sum_filter, sum_parts_eq fun k Y ↦
      if ¬Disjoint Y a.2.val then Real.exp (η * #Y) * f k Y else 0, sum_filter]
    refine sum_congr rfl fun Y _ ↦ ?_
    split_ifs
    · simp
    · rw [mul_sum]
  · -- terms that do not meet the region, or are contained in it
    rcases not_and_or.mp fun h' ↦ hb (mem_filter.mpr ⟨Finset.mem_univ _, h'⟩) with h1 | h1
    · have h2 := closedRegion_le_centralizer (not_not.mp h1) hX
      rw [Ring.lie_def]
      exact sub_mem (mul_mem h2 hC) (mul_mem hC h2)
    · have h2 : Commute X C := ((Subalgebra.mem_centralizer_iff ℂ).1 hX C
        ((Subalgebra.mem_centralizer_iff ℂ).2 fun Y hY ↦
          (Subalgebra.mem_centralizer_iff ℂ).1 hC Y (𝔄.mono (not_not.mp h1) hY))).symm
      rw [h2.lie_eq]
      exact zero_mem _
  · -- the rate
    have h1 := hmeet (fun Y ↦ if 1 < #Y then (∑ k, f k Y) * ∑ y ∈ Y, w y else 0)
      (fun Y ↦ by
        split_ifs
        · exact mul_nonneg (sum_nonneg fun k _ ↦ hf k Y) (sum_nonneg fun y _ ↦ hw y)
        · exact le_rfl) (fun x ↦ J * w x) a.2 fun x ↦ by
        rw [← sum_filter, filter_filter]
        exact hJ x
    rw [← mul_sum] at h1
    refine le_trans ?_ h1
    rw [sum_filter, sum_parts_eq fun k Y ↦ if ¬Disjoint Y a.2.val ∧ ¬Y ⊆ a.2.val then
      f k Y * ∑ x ∈ Y, w x else 0, sum_filter]
    refine sum_le_sum fun Y _ ↦ ?_
    by_cases h2 : Disjoint Y a.2.val
    · simp [h2]
    have h0 : 0 ≤ (∑ k, f k Y) * ∑ y ∈ Y, w y :=
      mul_nonneg (sum_nonneg fun k _ ↦ hf k Y) (sum_nonneg fun y _ ↦ hw y)
    by_cases h3 : Y ⊆ a.2.val
    · simp only [h2, h3, not_true_eq_false, and_false, ite_false, sum_const_zero, not_false_eq_true,
        ite_true]
      split_ifs
      exacts [h0, le_rfl]
    · -- a region that meets another one and is not contained in it has two sites
      obtain ⟨x, hx, hxa⟩ := not_disjoint_iff.mp h2
      obtain ⟨y, hy, hya⟩ := Finset.not_subset.mp h3
      have h4 : 1 < #Y := one_lt_card.mpr ⟨x, hx, y, hy, fun h' ↦ hya (h' ▸ hxa)⟩
      simp only [h2, h3, not_false_eq_true, and_self, ite_true, h4, sum_mul, le_refl]
  · -- the observable
    by_cases h1 : Disjoint a.2.val S₀
    · rw [commutantDist_eq_zero ((Subalgebra.mem_centralizer_iff ℂ).2 fun Y hY ↦
        (𝔄.commute_of_disjoint h1 hY hB).eq)]
      exact mul_nonneg (norm_nonneg B) (sum_nonneg fun x _ ↦ hw x)
    · obtain ⟨x, hx, hx0⟩ := not_disjoint_iff.mp h1
      exact (commutantDist_le_norm _ B).trans (le_mul_of_one_le_right (norm_nonneg B)
        ((hS₀ x hx0).trans (single_le_sum (fun y _ ↦ hw y) hx)))

/-- **The error of a product formula on a local observable is polynomial in time**, for
time-dependent potentials on connected regions of a graph. The potentials are those of
`ProductFormula.norm_heisenberg_drivenFormula_sub_le_of_potential`, with
`∑_{Y ∋ x} e^{η|Y|} ∑_k f_k(Y) ≤ M` and `0 < μ < η`, and `f_k(Y) = 0` if `Y` is not connected; let
the balls of radius `r` around the sites of `S₀` have at most `C (1 + r)^d` sites. For a formula of
order `p ≥ 1` over `m` parts with `∑_{j : k_j = k} |a_j| ≤ γ`, and `O ∈ 𝔄(S₀)`, the error of any
number `N` of steps is at most

`2 E M ‖O‖ |S₀| C d! (1 - e^{-μ})^{-(d+1)} (2 + vt(1 + mγ/N))^d`,
`E = γ^{p+1}/(p+1) p! (4M/η)^p t^{p+1}/N^p + (4M/η) (ω t²/(6N) + L t³/(12N²)) + δ t`,

with the Lieb–Robinson velocity `v` of the bounds `f` (`ManyBody.lrVelocity`). The region `Λ` does
not enter. -/
theorem norm_heisenberg_drivenFormula_sub_le_of_graph {Γ : SimpleGraph V} {t : ℝ} {N : ℕ}
    (hY : SampledTerms (fun a : κ × Finset V ↦ f a.1 a.2) (fun a s ↦ Φ a.1 s a.2)
      (fun n a ↦ Ψ n a.1 a.2) (t / N) ω L δ N) (ht : 0 < t) (hN : 0 < N)
    (hΦ : ∀ k s, IsLocal 𝔄 (Φ k s)) (hΨ : ∀ n k, IsLocal 𝔄 (Ψ n k))
    (hfc : ∀ k Z, ¬IsConnectedIn Γ Z → f k Z = 0) {η μ M : ℝ} (hμ : 0 < μ) (hμη : μ < η)
    (hM0 : 0 ≤ M) (hM : NormLE η (fun Z ↦ ∑ k, f k Z) M) {S₀ : Finset V} {C : ℝ} {d : ℕ}
    (hball : HasBallGrowth Γ S₀ C d) {B : A} (hB : B ∈ 𝔄.region S₀)
    {l : List (ℝ × κ)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : ∀ n, IsOrder (productFormula (fun k ↦ (-Complex.I) • totalOn Λ (Ψ n k)) l)
      ((-Complex.I) • ∑ k, totalOn Λ (Ψ n k)) p) {U : ℝ → A}
    (hU : IsEvolution (fun s ↦ ∑ k, totalOn Λ (Φ k s)) U) :
    ‖star (drivenFormula (fun n k ↦ totalOn Λ (Ψ n k)) l (t / N) N) * B *
          drivenFormula (fun n k ↦ totalOn Λ (Ψ n k)) l (t / N) N - star (U t) * B * U t‖ ≤
      2 * drivenError γ p (4 * M / η) ω L δ t N * M *
        (‖B‖ * (#S₀ * coneVolume C μ d
          (lrVelocity M η μ * (t + t / N * (Fintype.card κ * γ))))) := by
  have hw := isSlowWeight_distWeight (Γ := Γ) hμ.le S₀
  have hη : 0 < η := hμ.trans hμη
  have hf : ∀ Z, 0 ≤ ∑ k, f k Z := fun Z ↦ sum_nonneg fun k _ ↦ hY.nonneg (k, Z)
  have hE := drivenError_nonneg hγ (by positivity : 0 ≤ 4 * M / η) hY.nonneg_osc hY.nonneg_lip
    hY.nonneg_step ht.le p N
  have hJ0 : 0 ≤ Real.exp (-μ) * M / (Real.exp 1 * (η - μ)) := by
    have := sub_pos.mpr hμη
    positivity
  have h1 := norm_heisenberg_drivenFormula_sub_le_of_potential (Λ := Λ) hY ht hN hΦ hΨ hη hM0 hM
    hw.nonneg hJ0 (fun x ↦ ?_) hw.one_le hB hγ hl hp hS hU
  · refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg B))
      (by positivity))
    have h2 : (l.map fun x ↦ |x.1|).sum ≤ Fintype.card κ * γ := by
      have h3 := sum_map_abs_mul_eq l fun _ ↦ 1
      simp only [mul_one] at h3
      rw [h3, ← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun k _ ↦ hl k
    have h4 : 0 ≤ t + t / N * (Fintype.card κ * γ) := by positivity
    have h5 := coneSum_lrRate_le (Γ := Γ) hM0 hμ hμη hball Λ
      (t + t / N * (Fintype.card κ * γ))
    rw [abs_of_nonneg h4] at h5
    refine le_trans (coneSum_mono hw.nonneg ?_) h5
    rw [lrRate]
    gcongr
  · have h2 := hw.sum_mul_sum_le (Λ := Λ) hμη (fun Z hZ ↦ sum_eq_zero fun k _ ↦ hfc k Z hZ) hM x
    refine le_trans ?_ h2
    simp only [Real.norm_of_nonneg (hf _)]
    exact sum_le_sum_of_subset_of_nonneg (fun Y hY ↦ mem_filter.mpr
      ⟨(mem_filter.mp hY).1, (mem_filter.mp hY).2.1⟩) fun Y _ _ ↦
        mul_nonneg (hf Y) (sum_nonneg fun y _ ↦ hw.nonneg y)

omit [DecidableEq κ] in
/-- **Suzuki's formulas and local observables, polynomially in time.** The bound of
`ProductFormula.norm_heisenberg_drivenFormula_sub_le_of_graph` for `𝒮_{2k+2}` with any order of the
parts, where `γ = (7/3)^k` and `p = 2k + 2`. The second-order formula is the case `k = 0`. -/
theorem norm_heisenberg_suzuki_driven_sub_le_of_graph {Γ : SimpleGraph V} {t : ℝ} {N : ℕ}
    (hY : SampledTerms (fun a : κ × Finset V ↦ f a.1 a.2) (fun a s ↦ Φ a.1 s a.2)
      (fun n a ↦ Ψ n a.1 a.2) (t / N) ω L δ N) (ht : 0 < t) (hN : 0 < N)
    (hΦ : ∀ k s, IsLocal 𝔄 (Φ k s)) (hΨ : ∀ n k, IsLocal 𝔄 (Ψ n k))
    (hfc : ∀ k Z, ¬IsConnectedIn Γ Z → f k Z = 0) {η μ M : ℝ} (hμ : 0 < μ) (hμη : μ < η)
    (hM0 : 0 ≤ M) (hM : NormLE η (fun Z ↦ ∑ k, f k Z) M) {S₀ : Finset V} {C : ℝ} {d : ℕ}
    (hball : HasBallGrowth Γ S₀ C d) {B : A} (hB : B ∈ 𝔄.region S₀) {order : List κ}
    (horder : order.Perm univ.toList) (k : ℕ) {U : ℝ → A}
    (hU : IsEvolution (fun s ↦ ∑ k, totalOn Λ (Φ k s)) U) :
    ‖star (drivenFormula (fun n k ↦ totalOn Λ (Ψ n k)) (suzukiList order k) (t / N) N) * B *
          drivenFormula (fun n k ↦ totalOn Λ (Ψ n k)) (suzukiList order k) (t / N) N -
        star (U t) * B * U t‖ ≤
      2 * drivenError ((7 / 3) ^ k) (2 * k + 2) (4 * M / η) ω L δ t N * M *
        (‖B‖ * (#S₀ * coneVolume C μ d
          (lrVelocity M η μ * (t + t / N * (Fintype.card κ * (7 / 3) ^ k))))) := by
  classical
  have hcount : ∀ j, order.count j = 1 := fun j ↦ by
    rw [horder.count_eq, List.count_eq_one_of_mem (nodup_toList _) (mem_toList.mpr (mem_univ j))]
  refine norm_heisenberg_drivenFormula_sub_le_of_graph (γ := (7 / 3) ^ k) hY ht hN hΦ hΨ hfc hμ hμη
    hM0 hM hball hB (by positivity) (fun j ↦ ?_) (by omega) (fun n ↦ ?_) hU
  · simpa [hcount j] using weight_suzukiList_le order k j
  · have hS := isOrder_suzukiList (fun k ↦ (-Complex.I) • totalOn Λ (Ψ n k)) order k
    rwa [gen_smul, gen_eq_sum _ horder] at hS

/-- **The error of a product formula on a local observable, for interactions with the decay of a
kernel.** Let `F ≥ 0` with `F(x, x) ≥ 1`, `∑_{y ∈ Λ} F(x, y) F(y, z) ≤ C F(x, z)` and
`∑_{x ∈ Λ} F(x, z) ≤ F₀` (arXiv:math-ph/0603064, up to the normalization). For the potentials of
`ProductFormula.norm_heisenberg_drivenFormula_sub_le_of_potential` with
`∑_{Y ∋ x, y} ∑_k f_k(Y) ≤ J F(x, y)` and `∑_{Y ∋ x} e^{η|Y|} ∑_k f_k(Y) ≤ M`, a formula of order
`p ≥ 1` and any number `N` of steps, the error on `O ∈ 𝔄(S₀)` is at most
`2 E M ‖O‖ |S₀| F₀ e^{2JC(t + (t/N) ∑_j |a_j|)}`. The region `Λ` enters only through `C` and
`F₀`. -/
theorem norm_heisenberg_drivenFormula_sub_le_of_kernel {F : V → V → ℝ} {t : ℝ} {N : ℕ}
    (hY : SampledTerms (fun a : κ × Finset V ↦ f a.1 a.2) (fun a s ↦ Φ a.1 s a.2)
      (fun n a ↦ Ψ n a.1 a.2) (t / N) ω L δ N) (ht : 0 < t) (hN : 0 < N)
    (hF : ∀ x y, 0 ≤ F x y) (hF1 : ∀ x, 1 ≤ F x x) {C F₀ : ℝ} (hC : 0 ≤ C)
    (hFC : ∀ x z, ∑ y ∈ Λ, F x y * F y z ≤ C * F x z) (hF₀ : ∀ z, ∑ x ∈ Λ, F x z ≤ F₀)
    (hΦ : ∀ k s, IsLocal 𝔄 (Φ k s)) (hΨ : ∀ n k, IsLocal 𝔄 (Ψ n k)) {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ x y, ∑ Y ∈ Λ.powerset with x ∈ Y ∧ y ∈ Y, ∑ k, f k Y ≤ J * F x y) {η M : ℝ}
    (hη : 0 < η) (hM0 : 0 ≤ M) (hM : NormLE η (fun Z ↦ ∑ k, f k Z) M) {S₀ : Finset V} {B : A}
    (hB : B ∈ 𝔄.region S₀) {l : List (ℝ × κ)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ)
    {p : ℕ} (hp : 1 ≤ p)
    (hS : ∀ n, IsOrder (productFormula (fun k ↦ (-Complex.I) • totalOn Λ (Ψ n k)) l)
      ((-Complex.I) • ∑ k, totalOn Λ (Ψ n k)) p) {U : ℝ → A}
    (hU : IsEvolution (fun s ↦ ∑ k, totalOn Λ (Φ k s)) U) :
    ‖star (drivenFormula (fun n k ↦ totalOn Λ (Ψ n k)) l (t / N) N) * B *
          drivenFormula (fun n k ↦ totalOn Λ (Ψ n k)) l (t / N) N - star (U t) * B * U t‖ ≤
      2 * drivenError γ p (4 * M / η) ω L δ t N * M *
        (‖B‖ * (#S₀ * F₀ * Real.exp (2 * (J * C) * (t + t / N * (l.map fun x ↦ |x.1|).sum))))
      := by
  set w : V → ℝ := fun x ↦ ∑ z ∈ S₀, F x z with hw
  have hw0 : ∀ x, 0 ≤ w x := fun x ↦ sum_nonneg fun z _ ↦ hF x z
  have h1 := norm_heisenberg_drivenFormula_sub_le_of_potential (Λ := Λ) (w := w) hY ht hN hΦ hΨ hη
    hM0 hM hw0 (mul_nonneg hJ0 hC) (fun x ↦ ?_)
    (fun x hx ↦ (hF1 x).trans (single_le_sum (fun z _ ↦ hF x z) hx)) hB hγ hl hp hS hU
  · have hE := drivenError_nonneg hγ (by positivity : 0 ≤ 4 * M / η) hY.nonneg_osc hY.nonneg_lip
      hY.nonneg_step ht.le p N
    refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg B))
      (by positivity))
    refine (sum_le_sum fun x _ ↦ min_le_right _ _).trans ?_
    rw [← mul_sum, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [sum_comm, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun z _ ↦ hF₀ z
  · -- the regions that contain `x` and `y`
    set f' : Finset V → ℝ := fun Y ↦ ∑ k, f k Y with hf'
    have hf0 : ∀ Y, 0 ≤ f' Y := fun Y ↦ sum_nonneg fun k _ ↦ hY.nonneg (k, Y)
    calc _ ≤ ∑ Y ∈ Λ.powerset with x ∈ Y, f' Y * ∑ y ∈ Y, w y :=
          sum_le_sum_of_subset_of_nonneg (fun Y hY ↦ mem_filter.mpr
            ⟨(mem_filter.mp hY).1, (mem_filter.mp hY).2.1⟩) fun Y _ _ ↦
              mul_nonneg (hf0 Y) (sum_nonneg fun y _ ↦ hw0 y)
      _ = ∑ y ∈ Λ, (∑ Y ∈ Λ.powerset with x ∈ Y ∧ y ∈ Y, f' Y) * w y := by
          simp only [sum_mul, ← filter_filter]
          simp only [sum_filter (fun Y : Finset V ↦ _ ∈ Y) (fun Y ↦ f' Y * w _)]
          rw [sum_comm]
          refine sum_congr rfl fun Y hY ↦ ?_
          rw [← sum_filter, filter_mem_eq_inter, Finset.inter_eq_right.mpr
            (mem_powerset.mp (mem_filter.mp hY).1), mul_sum]
      _ ≤ ∑ y ∈ Λ, J * F x y * w y :=
          sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hJ x y) (hw0 y)
      _ = J * ∑ z ∈ S₀, ∑ y ∈ Λ, F x y * F y z := by
          simp only [hw, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun z _ ↦ sum_congr rfl fun y _ ↦ mul_assoc _ _ _
      _ ≤ J * ∑ z ∈ S₀, C * F x z :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun z _ ↦ hFC x z) hJ0
      _ = _ := by rw [← mul_sum, mul_assoc]

omit [DecidableEq V] in
/-- **The convolution of a power law with itself.** If `∑_{y ∈ Λ} (1 + d(x, y))^{-α} ≤ F₀` for every
`x`, then `∑_{y ∈ Λ} (1 + d(x, y))^{-α} (1 + d(y, z))^{-α} ≤ 2^{α + 1} F₀ (1 + d(x, z))^{-α}`: one
of `d(x, y)` and `d(y, z)` is at least `d(x, z) / 2`. -/
theorem sum_powerLaw_mul_le [PseudoMetricSpace V] {α F₀ : ℝ} (hα : 0 ≤ α)
    (hF₀ : ∀ x, ∑ y ∈ Λ, (1 + dist x y) ^ (-α) ≤ F₀) (x z : V) :
    ∑ y ∈ Λ, (1 + dist x y) ^ (-α) * (1 + dist y z) ^ (-α) ≤
      2 ^ (α + 1) * F₀ * (1 + dist x z) ^ (-α) := by
  have h0 : ∀ a b : V, 0 ≤ (1 + dist a b) ^ (-α) := fun a b ↦ by positivity
  have h1 : ∀ a b : V, dist x z ≤ 2 * dist a b →
      (1 + dist a b) ^ (-α) ≤ 2 ^ α * (1 + dist x z) ^ (-α) := fun a b hab ↦ by
    have h2 : (1 + dist x z) / 2 ≤ 1 + dist a b := by linarith
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h2 (neg_nonpos.mpr hα)).trans_eq ?_
    rw [Real.div_rpow (by positivity) zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
      mul_comm]
  have h3 : ∀ y, (1 + dist x y) ^ (-α) * (1 + dist y z) ^ (-α) ≤
      2 ^ α * (1 + dist x z) ^ (-α) * ((1 + dist x y) ^ (-α) + (1 + dist z y) ^ (-α)) := fun y ↦ by
    have := h0 x y; have := h0 z y; have := h0 x z
    have h4 := dist_triangle x y z
    rw [dist_comm y z] at h4 ⊢
    rcases le_total (dist x y) (dist z y) with h5 | h5
    · have := h1 z y (by linarith)
      calc _ ≤ (1 + dist x y) ^ (-α) * (2 ^ α * (1 + dist x z) ^ (-α)) := by gcongr
        _ ≤ _ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (h0 z y)) (by positivity)
    · have := h1 x y (by linarith)
      calc _ ≤ 2 ^ α * (1 + dist x z) ^ (-α) * (1 + dist z y) ^ (-α) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (h0 x y)) (by positivity)
  refine (sum_le_sum fun y _ ↦ h3 y).trans ?_
  rw [← mul_sum, sum_add_distrib]
  have := h0 x z
  refine (mul_le_mul_of_nonneg_left (add_le_add (hF₀ x) (hF₀ z)) (by positivity)).trans_eq ?_
  rw [Real.rpow_add_one two_ne_zero]
  ring

/-- **The error of a product formula on a local observable, for time-dependent power laws.** The
sites are any pseudometric space with `∑_{y ∈ Λ} (1 + d(x, y))^{-α} ≤ F₀`, such as `ℤ^d` with
`α > d`, for which `F₀` does not depend on `Λ`. Let the terms act on at most `n` sites each, with
`∑_{Y ∋ x, y} ∑_k f_k(Y) ≤ J (1 + d(x, y))^{-α}`. For a formula of order `p ≥ 1` and any number `N`
of steps the error on `O ∈ 𝔄(S₀)` is at most
`2 E eJ ‖O‖ |S₀| F₀ e^{2^{α+2}F₀J(t + (t/N) ∑_j |a_j|)}` with
`E = γ^{p+1}/(p+1) p! (4neJ)^p t^{p+1}/N^p + 4neJ (ω t²/(6N) + L t³/(12N²)) + δ t`. -/
theorem norm_heisenberg_drivenFormula_sub_le_of_powerLaw [PseudoMetricSpace V] {α F₀ t : ℝ}
    {N : ℕ}
    (hY : SampledTerms (fun a : κ × Finset V ↦ f a.1 a.2) (fun a s ↦ Φ a.1 s a.2)
      (fun n a ↦ Ψ n a.1 a.2) (t / N) ω L δ N) (ht : 0 < t) (hN : 0 < N)
    (hα : 0 ≤ α) (hF₀ : ∀ x, ∑ y ∈ Λ, (1 + dist x y) ^ (-α) ≤ F₀)
    (hΦ : ∀ k s, IsLocal 𝔄 (Φ k s)) (hΨ : ∀ n k, IsLocal 𝔄 (Ψ n k)) {n : ℕ} (hn : 1 ≤ n)
    (hfn : ∀ k Z, n < #Z → f k Z = 0) {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ (Λ : Finset V) (x y : V),
      ∑ Y ∈ Λ.powerset with x ∈ Y ∧ y ∈ Y, ∑ k, f k Y ≤ J * (1 + dist x y) ^ (-α))
    {S₀ : Finset V} {B : A} (hB : B ∈ 𝔄.region S₀) {l : List (ℝ × κ)} {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : ∀ n, IsOrder (productFormula (fun k ↦ (-Complex.I) • totalOn Λ (Ψ n k)) l)
      ((-Complex.I) • ∑ k, totalOn Λ (Ψ n k)) p) {U : ℝ → A}
    (hU : IsEvolution (fun s ↦ ∑ k, totalOn Λ (Φ k s)) U) :
    ‖star (drivenFormula (fun n k ↦ totalOn Λ (Ψ n k)) l (t / N) N) * B *
          drivenFormula (fun n k ↦ totalOn Λ (Ψ n k)) l (t / N) N - star (U t) * B * U t‖ ≤
      2 * drivenError γ p (4 * n * (Real.exp 1 * J)) ω L δ t N * (Real.exp 1 * J) *
        (‖B‖ * (#S₀ * F₀ * Real.exp (2 ^ (α + 2) * F₀ * J *
          (t + t / N * (l.map fun x ↦ |x.1|).sum)))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hM : NormLE (n : ℝ)⁻¹ (fun Z ↦ ∑ k, f k Z) (Real.exp 1 * J) := fun x Λ ↦ by
    have h1 := hJ Λ x x
    simp only [and_self, dist_self, add_zero, Real.one_rpow, mul_one] at h1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le)
    rw [mul_sum]
    refine sum_le_sum fun Y _ ↦ ?_
    rw [Real.norm_of_nonneg (sum_nonneg fun k _ ↦ hY.nonneg (k, _)), Pi.one_apply, one_mul]
    have h2 : 0 ≤ ∑ k, f k Y := sum_nonneg fun k _ ↦ hY.nonneg (k, _)
    by_cases hY : #Y ≤ n
    · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) h2
      rw [inv_mul_le_iff₀ hn', mul_one]
      exact Nat.cast_le.mpr hY
    · have h3 : ∑ k, f k Y = 0 := sum_eq_zero fun k _ ↦ hfn k Y (not_le.mp hY)
      rw [h3, mul_zero, mul_zero]
  wlog hF0 : 0 ≤ F₀ generalizing F₀
  · rcases isEmpty_or_nonempty V with hV | ⟨⟨x₀⟩⟩
    · refine (this (F₀ := 0) (fun x ↦ hV.elim x) le_rfl).trans_eq ?_
      simp [Finset.eq_empty_of_isEmpty S₀]
    · exact absurd ((sum_nonneg fun y _ ↦ by positivity).trans (hF₀ x₀)) hF0
  refine (norm_heisenberg_drivenFormula_sub_le_of_kernel
    (F := fun x y ↦ (1 + dist x y) ^ (-α)) (C := 2 ^ (α + 1) * F₀) (F₀ := F₀) (Λ := Λ)
    hY ht hN (fun x y ↦ by positivity) (fun x ↦ by simp) (by positivity)
    (sum_powerLaw_mul_le hα hF₀)
    (fun z ↦ by simpa only [dist_comm] using hF₀ z) hΦ hΨ hJ0 (hJ Λ) (inv_pos.mpr hn')
    (by positivity) hM hB hγ hl hp hS hU).trans_eq ?_
  rw [show 2 * (J * (2 ^ (α + 1) * F₀)) = 2 ^ (α + 2) * F₀ * J by
    rw [show α + 2 = α + 1 + 1 by ring, Real.rpow_add_one two_ne_zero (α + 1)]
    ring, div_inv_eq_mul, show 4 * (Real.exp 1 * J) * n = 4 * n * (Real.exp 1 * J) by ring]

/-! ### Time-independent potentials -/

omit [Fintype κ] [DecidableEq κ] [DecidableEq V] in
private theorem isSelfAdjoint_totalOn {Φ : κ → Finset V → A} (hΦs : ∀ k, star (Φ k) = Φ k) (k : κ) :
    IsSelfAdjoint (totalOn Λ (Φ k)) :=
  isSelfAdjoint_sum _ fun Z _ ↦ congrFun (hΦs k) Z

omit [DecidableEq V] in
private theorem smul_mem_region (ε : ℝ) {X : A} {Z : Finset V} (hX : X ∈ 𝔄.region Z) :
    ε • X ∈ 𝔄.region Z :=
  (Subalgebra.toSubmodule (𝔄.region Z)).smul_of_tower_mem ε hX

omit [Fintype κ] [DecidableEq κ] [DecidableEq V] in
private theorem smul_totalOn (ε : ℝ) (Φ : Finset V → A) :
    ε • totalOn Λ Φ = totalOn Λ fun Z ↦ ε • Φ Z := smul_sum

omit [Fintype κ] [DecidableEq κ] [DecidableEq V] in
private theorem sampledTerms_const {Φ : κ → Finset V → A} (hΦs : ∀ k, star (Φ k) = Φ k) {ε : ℝ}
    (hε : |ε| = 1) {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : 0 < N) :
    SampledTerms (fun a : κ × Finset V ↦ ‖Φ a.1 a.2‖) (fun a _ ↦ ε • Φ a.1 a.2)
      (fun _ a ↦ ε • Φ a.1 a.2) (t / N) 0 0 0 N :=
  .const (h := fun a : κ × Finset V ↦ ε • Φ a.1 a.2) (fun a ↦ (IsSelfAdjoint.all ε).smul
      (show IsSelfAdjoint (Φ a.1 a.2) from congrFun (hΦs a.1) a.2))
    (fun a ↦ by rw [norm_smul, Real.norm_eq_abs, hε, one_mul])
    (div_pos ht (Nat.cast_pos.mpr hN)).ne' N

/-- **The error of a product formula on a local observable is polynomial in time** for potentials on
connected regions of a graph. Let `∑_{Y ∋ x} e^{η|Y|} ∑_k ‖Φ_k(Y)‖ ≤ M` and `0 < μ < η`, and let the
balls of radius `r` around the sites of `S₀` have at most `C (1 + r)^d` sites. For a formula of
order `p ≥ 1` over `m` parts with `∑_{j : k_j = k} |a_j| ≤ γ`, and `O ∈ 𝔄(S₀)`, the error of any
number `N` of steps is at most

`2 γ^{p+1}/(p+1) p! (4M/η)^p M |t|^{p+1}/N^p ‖O‖ |S₀| C d! (1 - e^{-μ})^{-(d+1)}
  (2 + v|t|(1 + mγ/N))^d`,

with the Lieb–Robinson velocity `v` of `H` (`ManyBody.lrVelocity`). The region `Λ` does not enter.
For `m γ ≤ N` this is a polynomial in `|t|` of degree `p + 1 + d`, times `N^{-p}`. -/
theorem norm_heisenberg_productFormula_pow_sub_le_of_graph {Γ : SimpleGraph V}
    {Φ : κ → Finset V → A}
    (hΦ : ∀ k, IsLocal 𝔄 (Φ k)) (hΦs : ∀ k, star (Φ k) = Φ k)
    (hΦc : ∀ k, SupportedOn (IsConnectedIn Γ) (Φ k)) {η μ M : ℝ} (hμ : 0 < μ) (hμη : μ < η)
    (hM0 : 0 ≤ M) (hM : NormLE η (fun Z ↦ ∑ k, ‖Φ k Z‖) M) {S₀ : Finset V} {C : ℝ} {d : ℕ}
    (hball : HasBallGrowth Γ S₀ C d) {B : A} (hB : B ∈ 𝔄.region S₀)
    {l : List (ℝ × κ)} {γ : ℝ} (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ (-Complex.I) • totalOn Λ (Φ k)) l)
      ((-Complex.I) • ∑ k, totalOn Λ (Φ k)) p) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • totalOn Λ (Φ k)) l (t / N) ^ N) * B *
          productFormula (fun k ↦ (-Complex.I) • totalOn Λ (Φ k)) l (t / N) ^ N -
        exp ((Complex.I * t) • ∑ k, totalOn Λ (Φ k)) * B *
          exp ((-Complex.I * t) • ∑ k, totalOn Λ (Φ k))‖ ≤
      2 * γ ^ (p + 1) / (p + 1) * p ! * (4 * M / η) ^ p * M * (|t| ^ (p + 1) / N ^ p) *
        (‖B‖ * (#S₀ * coneVolume C μ d
          (lrVelocity M η μ * (|t| + |t / N| * (Fintype.card κ * γ))))) := by
  refine norm_heisenberg_productFormula_pow_sub_le_of_driven (H := fun k ↦ totalOn Λ (Φ k))
    (isSelfAdjoint_totalOn hΦs) hS (fun h ↦ by simp [h]) fun ht ε hε hSε U hU ↦ ?_
  simp only [smul_totalOn] at hSε hU ⊢
  refine (norm_heisenberg_drivenFormula_sub_le_of_graph (sampledTerms_const hΦs hε ht hN) ht hN
    (fun k _ Z ↦ smul_mem_region ε (hΦ k Z))
    (fun _ k Z ↦ smul_mem_region ε (hΦ k Z))
    (fun k Z hZ ↦ by rw [hΦc k Z hZ, norm_zero]) hμ hμη hM0 hM hball hB hγ hl hp (fun _ ↦ hSε)
    hU).trans_eq ?_
  rw [drivenError_const, abs_div, Nat.abs_cast]
  ring

/-- **The error of a product formula on a local observable, for power laws.** The sites are any
pseudometric space with `∑_{y ∈ Λ} (1 + d(x, y))^{-α} ≤ F₀`, such as `ℤ^d` with `α > d`, for which
`F₀` does not depend on `Λ`. Let the terms act on at most `n` sites each, with
`∑_{Y ∋ x, y} ∑_k ‖Φ_k(Y)‖ ≤ J (1 + d(x, y))^{-α}`. For a formula of order `p ≥ 1` and any number
`N` of steps the error on `O ∈ 𝔄(S₀)` is at most `2 γ^{p+1}/(p+1) p! (4neJ)^p eJ |t|^{p+1}/N^p ‖O‖
|S₀| F₀ e^{2^{α+2}F₀J(|t| + |t/N| ∑_j |a_j|)}`.

Compare arXiv:1912.08854, `prop:pf-local-obs`, for `α > 2d`: see
`docs/paper-gaps/cstwz19_local_observables.tex`. -/
theorem norm_heisenberg_productFormula_pow_sub_le_of_powerLaw [PseudoMetricSpace V]
    {Φ : κ → Finset V → A} {α F₀ : ℝ}
    (hα : 0 ≤ α) (hF₀ : ∀ x, ∑ y ∈ Λ, (1 + dist x y) ^ (-α) ≤ F₀)
    (hΦ : ∀ k, IsLocal 𝔄 (Φ k)) (hΦs : ∀ k, star (Φ k) = Φ k) {n : ℕ} (hn : 1 ≤ n)
    (hΦn : ∀ k, SupportedOn (#· ≤ n) (Φ k)) {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ (Λ : Finset V) (x y : V),
      ∑ Y ∈ Λ.powerset with x ∈ Y ∧ y ∈ Y, ∑ k, ‖Φ k Y‖ ≤ J * (1 + dist x y) ^ (-α))
    {S₀ : Finset V} {B : A} (hB : B ∈ 𝔄.region S₀) {l : List (ℝ × κ)} {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ (-Complex.I) • totalOn Λ (Φ k)) l)
      ((-Complex.I) • ∑ k, totalOn Λ (Φ k)) p) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • totalOn Λ (Φ k)) l (t / N) ^ N) * B *
          productFormula (fun k ↦ (-Complex.I) • totalOn Λ (Φ k)) l (t / N) ^ N -
        exp ((Complex.I * t) • ∑ k, totalOn Λ (Φ k)) * B *
          exp ((-Complex.I * t) • ∑ k, totalOn Λ (Φ k))‖ ≤
      2 * γ ^ (p + 1) / (p + 1) * p ! * (4 * n * (Real.exp 1 * J)) ^ p * (Real.exp 1 * J) *
        (|t| ^ (p + 1) / N ^ p) * (‖B‖ * (#S₀ * F₀ * Real.exp (2 ^ (α + 2) * F₀ * J *
          (|t| + |t / N| * (l.map fun x ↦ |x.1|).sum)))) := by
  refine norm_heisenberg_productFormula_pow_sub_le_of_driven (H := fun k ↦ totalOn Λ (Φ k))
    (isSelfAdjoint_totalOn hΦs) hS (fun h ↦ by simp [h]) fun ht ε hε hSε U hU ↦ ?_
  simp only [smul_totalOn] at hSε hU ⊢
  refine (norm_heisenberg_drivenFormula_sub_le_of_powerLaw (sampledTerms_const hΦs hε ht hN) ht hN
    hα hF₀ (fun k _ Z ↦ smul_mem_region ε (hΦ k Z))
    (fun _ k Z ↦ smul_mem_region ε (hΦ k Z)) hn
    (fun k Z hZ ↦ by rw [hΦn k Z (not_le.mpr hZ), norm_zero]) hJ0 hJ hB hγ hl hp (fun _ ↦ hSε)
    hU).trans_eq ?_
  rw [drivenError_const, abs_div, Nat.abs_cast]
  ring

end Potential

/-! ### On-site terms of any size, and the graph of the terms -/

section Terms

variable {τ : Type*} {c : τ → ℝ} {Γ : SimpleGraph τ} {μ : ℝ} {S₀ : Finset τ}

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
          rw [IsConnectedIn, coe_pair]
          exact (SimpleGraph.induce_pair_connected_of_adj h2).preconnected) a (by simp) a' (by simp)
        rwa [card_pair h2.ne, show μ * (((2 : ℕ) : ℝ) - 1) = μ by push_cast; ring] at h3
  have := hs.nonneg a
  calc _ ≤ ∑ a' ∈ rel a, c a' * (Real.exp μ * distWeight Γ μ S₀ a) :=
        sum_le_sum fun a' ha' ↦ mul_le_mul_of_nonneg_left (h1 a' ha') (hc a')
    _ = (∑ a' ∈ rel a, c a') * (Real.exp μ * distWeight Γ μ S₀ a) := by rw [sum_mul]
    _ ≤ g * (Real.exp μ * distWeight Γ μ S₀ a) := by gcongr; exact hg a
    _ = _ := by ring

variable {𝔸 : Type*} [CStarAlgebra 𝔸] {κ : Type*} [Fintype τ] [Finite κ] [DecidableEq κ]
  {h : τ → 𝔸} {grp : τ → κ} {r : τ → τ → Prop} [DecidableRel r]

/-- **The error of a product formula on a local observable is polynomial in time, with on-site terms
of any size.** The hypotheses on the terms `h_a` and the on-site terms `D_i` are those of
`ProductFormula.norm_heisenberg_onSite_productFormula_pow_sub_le_of_weight`. Let `Γ` be a graph on
the terms in which related terms are equal or neighbours, with at most `C (1 + r)^n` terms within
distance `r` of a term of `S₀`, let `c_a ≤ c₀`, and let `O` commute with the terms outside `S₀` and
the on-site terms that belong to them. Then `N ≥ 8gγ|t|` steps have error at most

`2 e γ p! (2(g + δ)γ)^p |t|^{p+1}/N^p ‖O‖ c₀ |S₀| C n! (1 - e^{-μ})^{-(n+1)}
  (2 + 2e^μ g|t|/μ)^n`

for every `μ > 0`. No norm of an on-site term appears. -/
theorem norm_heisenberg_onSite_productFormula_pow_sub_le_of_graph {I : Type*} [Fintype I]
    {D : I → 𝔸} {grpD : I → κ} {m : τ → I → Prop} (hh : ∀ a, IsSelfAdjoint (h a))
    (hDs : ∀ i, IsSelfAdjoint (D i)) (hDD : ∀ i j, Commute (D i) (D j))
    (hcomm : ∀ a b, ¬r a b → Commute (h a) (h b)) (hr : ∀ a b, r a b → r b a)
    (hm : ∀ a i, ¬m a i → Commute (h a) (D i))
    (hrm : ∀ a b, ¬r a b → ∀ i, m a i → Commute (D i) (h b)) {d : τ → I → ℝ}
    (hd : ∀ a i, 0 ≤ d a i) (hb : ∀ a w, ‖adWord D w (h a)‖ ≤ c a * (w.map (d a)).prod)
    {g δ c₀ : ℝ} (hg : ∀ a, ∑ b with r a b, c b ≤ g) (hδ : ∀ a, ∑ i, d a i ≤ δ)
    (hc₀ : ∀ a, c a ≤ c₀) (hrΓ : ∀ a b, r a b → b = a ∨ Γ.Adj a b) (hμ : 0 < μ) {C : ℝ} {n : ℕ}
    (hball : HasBallGrowth Γ S₀ C n) {l : List (ℝ × κ)} {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ (-Complex.I) •
        (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a)) l)
      ((-Complex.I) • (∑ i, D i + ∑ a, h a)) p) {t : ℝ} {N : ℕ} (hN0 : 0 < N)
    (hN : 8 * g * γ * |t| ≤ N) {O : 𝔸} (hO : ∀ a ∉ S₀, Commute (h a) O)
    (hDO : ∀ a ∉ S₀, ∀ i, m a i → Commute (D i) O) :
    ‖star (productFormula (fun k ↦ (-Complex.I) •
            (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a)) l (t / N) ^ N) * O *
          productFormula (fun k ↦ (-Complex.I) •
            (∑ i with grpD i = k, D i + ∑ a with grp a = k, h a)) l (t / N) ^ N -
        exp ((Complex.I * t) • (∑ i, D i + ∑ a, h a)) * O *
          exp ((-Complex.I * t) • (∑ i, D i + ∑ a, h a))‖ ≤
      2 * Real.exp 1 * γ * p ! * (2 * (g + δ) * γ) ^ p * (|t| ^ (p + 1) / N ^ p) *
        (‖O‖ * (c₀ * (#S₀ * coneVolume C μ n (2 * (Real.exp μ * g) * |t| / μ)))) := by
  classical
  have hω := isSlowWeight_distWeight (Γ := Γ) hμ.le S₀
  have hc0 : ∀ a, 0 ≤ c a := fun a ↦ by simpa using (norm_nonneg _).trans (hb a [])
  have h1 := norm_heisenberg_onSite_productFormula_pow_sub_le_of_weight (s := (S₀ : Set τ)) hh hDs
    hDD hcomm hr hm hrm hd hb hg hδ hγ hl hp hS hN0 hN hO hDO hω.nonneg
    (sum_mul_distWeight_le (rel := fun a ↦ univ.filter (r a)) hμ.le
      (fun a b hab ↦ hrΓ a b (mem_filter.mp hab).2) hc0 hg) hω.one_le
  rcases isEmpty_or_nonempty τ with hτ | ⟨⟨a₀⟩⟩
  · refine h1.trans_eq ?_
    simp [Finset.eq_empty_of_isEmpty S₀]
  have hc₀0 : 0 ≤ c₀ := (hc0 a₀).trans (hc₀ a₀)
  have hg0 : 0 ≤ g := (sum_nonneg fun b _ ↦ hc0 b).trans (hg a₀)
  have hδ0 : 0 ≤ δ := (sum_nonneg fun i _ ↦ hd a₀ i).trans (hδ a₀)
  refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (norm_nonneg O))
    (by positivity))
  have h2 := coneSum_distWeight_le hμ hball (ρ := 2 * (Real.exp μ * g) * |t| / μ) (by positivity)
    univ
  rw [mul_div_cancel₀ _ hμ.ne'] at h2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 hc₀0)
  rw [coneSum, mul_sum]
  exact sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hc₀ a)
    (le_min zero_le_one (mul_nonneg (Real.exp_pos _).le (hω.nonneg a)))

/-- **The error of a product formula on a local observable is polynomial in time, for terms on a
graph.** Let the parts `∑_{grp a = k} h_a` be self-adjoint; the terms need not be, as for the loops
of a lattice gauge theory that are listed with both orientations. Let `h_a` commute with `h_b` and
`h_b^*` unless `r a b`, let related terms be equal or neighbours in the graph `Γ`, with
`∑_{b : r a b} ‖h_b‖ ≤ g` and `‖h_a‖ ≤ c₀`, let at most `C (1 + R)^n` terms be within distance `R`
of each term of `S₀`, and let `O` commute with `h_a` and `h_a^*` for `a ∉ S₀`. Then `N ≥ 8gγ|t|`
steps have error at most `2 e γ p! (2gγ)^p |t|^{p+1}/N^p ‖O‖ c₀ |S₀| C n! (1 - e^{-μ})^{-(n+1)} (2 +
2e^μ g|t|/μ)^n` for every `μ > 0`. -/
theorem norm_heisenberg_productFormula_pow_sub_le_of_termGraph
    (hh : ∀ k, IsSelfAdjoint (∑ a with grp a = k, h a))
    (hcomm : ∀ a b, ¬r a b → Commute (h a) (h b) ∧ Commute (h a) (star (h b)))
    (hr : ∀ a b, r a b → r b a) {g c₀ : ℝ} (hg : ∀ a, ∑ b with r a b, ‖h b‖ ≤ g)
    (hc₀ : ∀ a, ‖h a‖ ≤ c₀) (hrΓ : ∀ a b, r a b → b = a ∨ Γ.Adj a b) (hμ : 0 < μ) {C : ℝ} {n : ℕ}
    (hball : HasBallGrowth Γ S₀ C n) {l : List (ℝ × κ)} {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (productFormula (fun k ↦ (-Complex.I) • ∑ a with grp a = k, h a) l)
      ((-Complex.I) • ∑ a, h a) p) {t : ℝ} {N : ℕ} (hN0 : 0 < N) (hN : 8 * g * γ * |t| ≤ N) {O : 𝔸}
    (hO : ∀ a ∉ S₀, Commute (h a) O ∧ Commute (star (h a)) O) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • ∑ a with grp a = k, h a) l (t / N) ^ N) * O *
          productFormula (fun k ↦ (-Complex.I) • ∑ a with grp a = k, h a) l (t / N) ^ N -
        exp ((Complex.I * t) • ∑ a, h a) * O * exp ((-Complex.I * t) • ∑ a, h a)‖ ≤
      2 * Real.exp 1 * γ * p ! * (2 * g * γ) ^ p * (|t| ^ (p + 1) / N ^ p) *
        (‖O‖ * (c₀ * (#S₀ * coneVolume C μ n (2 * (Real.exp μ * g) * |t| / μ)))) := by
  have := Fintype.ofFinite κ
  -- the terms are replaced by their real parts
  set h' : τ → 𝔸 := fun a ↦ (2⁻¹ : ℝ) • (h a + star (h a)) with hh'
  have hsa : ∀ a, IsSelfAdjoint (h' a) := fun a ↦
    (IsSelfAdjoint.all (2⁻¹ : ℝ)).smul (IsSelfAdjoint.add_star_self (h a))
  have hpart : ∀ k, ∑ a with grp a = k, h' a = ∑ a with grp a = k, h a := fun k ↦ by
    rw [hh', ← smul_sum, sum_add_distrib, ← star_sum, (hh k).star_eq, ← two_smul ℝ, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have htot : ∑ a, h' a = ∑ a, h a := by
    rw [← sum_fiberwise univ grp h', ← sum_fiberwise univ grp h]
    exact sum_congr rfl fun k _ ↦ hpart k
  have hnorm : ∀ a, ‖h' a‖ ≤ ‖h a‖ := fun a ↦ by
    rw [hh', norm_smul, Real.norm_of_nonneg (by positivity)]
    have := (norm_add_le (h a) (star (h a))).trans_eq (by rw [norm_star])
    linarith
  have key := norm_heisenberg_onSite_productFormula_pow_sub_le_of_graph (I := Fin 0) (h := h')
    (D := fun i ↦ i.elim0) (grpD := fun i ↦ i.elim0) (m := fun _ _ ↦ False)
    (d := fun _ i ↦ i.elim0) (δ := 0) (grp := grp) (r := r) (c := fun a ↦ ‖h a‖) (l := l) (γ := γ)
    (p := p) (g := g) (t := t) (N := N) (O := O) (S₀ := S₀) (c₀ := c₀) hsa (fun i ↦ i.elim0)
    (fun i ↦ i.elim0) (fun a b hab ↦ ?_) hr (fun _ i ↦ i.elim0) (fun _ _ _ i ↦ i.elim0)
    (fun _ i ↦ i.elim0) (fun a w ↦ by
      rcases w with - | ⟨i, w⟩
      · simpa using hnorm a
      · exact i.elim0) hg (fun _ ↦ by simp) hc₀ hrΓ hμ hball hγ hl hp
  · simp only [univ_eq_empty, filter_empty, sum_empty, zero_add, add_zero, hpart, htot] at key
    exact key hS hN0 hN (fun a ha ↦ ((hO a ha).1.add_left (hO a ha).2).smul_left _)
      fun _ _ i ↦ i.elim0
  · obtain ⟨h1, h2⟩ := hcomm a b hab
    have h3 : Commute (star (h a)) (star (h b)) := h1.star_star
    have h4 : Commute (star (h a)) (h b) := by simpa using h2.star_star
    exact (((h1.add_right h2).add_left (h4.add_right h3)).smul_left _).smul_right _

end Terms

end ProductFormula
