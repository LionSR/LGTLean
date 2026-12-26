/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Group.AddChar
import Mathlib.MeasureTheory.Integral.Pi

/-!
# An area law for independent variables with a weak coupling

Let `ω_e ∈ X`, `e ∈ E`, be independent with finite measures `μ_e` that are preserved by a map `τ` of
`X`, and let the weight be `Π_p F_p`, over a finite set of "plaquettes" `p`. Every `F_p > 0` depends
on the variables of a few `e` and is close to one:

`F_p = 1 + Σ_a f_{p,a}`, `|f_{p,a}| ≤ ε`,

where `f_{p,a}` has the charge `a ∂_p(e)` under the map `τ` of the variable `ω_e`, that is, it is
multiplied by `ψ(a ∂_p(e))` for a faithful character `ψ` of a finite commutative ring `A`. Let `Φ`,
`|Φ| ≤ M`, have the charge `c(e)`. If every `j : P → A` with `c + Σ_p j_p ∂_p = 0` is nonzero for at
least `N` plaquettes, then

`|∫ Φ Π_p F_p| ≤ M q^N K^{|supp Φ|} ∫ Π_p F_p`

(`LGT.IsSurfaceCoupling.norm_integral_mul_surface_le`), with constants `q < 1` and `K` that do not
depend on the number of the variables, for small `ε`. No expansion of the partition function is
needed: only ratios of the integrals with and without some of the factors occur.

*Proof.* Induction on the number of plaquettes. Expand the factors `F_p` of the plaquettes that meet
the support of `Φ`. A term is zero if the variables with a charge do not occur in the remaining
factors. Otherwise it has `D ≥ 1` factors `f_{p,a}`, each with a factor `ε`, and is an integral of
the same kind for an observable with a charge for which at least `N - D` plaquettes are needed.
The removal of the other factors costs a constant for every plaquette.

This file mentions no gauge theory; it belongs in QICLean.
-/

open MeasureTheory Finset Function

noncomputable section

namespace LGT

variable {E P X : Type*} [Fintype E] [DecidableEq E] [Fintype P] [DecidableEq P]
  [MeasurableSpace X] {A : Type*} [CommRing A] [Fintype A] [DecidableEq A]

omit [Fintype A] [DecidableEq A] in
theorem addChar_sum {ι : Type*} (ψ : AddChar A ℂ) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [sum_cons, prod_cons, AddChar.map_add_eq_mul, ih]

/-- The map `τ` applied to one variable. -/
def twistAt (τ : X → X) (e : E) (x : E → X) : E → X := update x e (τ (x e))

theorem measurePreserving_twistAt {μ : E → Measure X} [∀ e, IsFiniteMeasure (μ e)] {τ : X → X}
    (hτ : ∀ e, MeasurePreserving τ (μ e) (μ e)) (e : E) :
    MeasurePreserving (twistAt τ e) (Measure.pi μ) (Measure.pi μ) := by
  have h1 := measurePreserving_pi μ μ (f := fun e' ↦ if e' = e then τ else id) fun e' ↦ by
    split_ifs
    exacts [hτ e', .id _]
  convert h1 using 1
  funext x e'
  by_cases h : e' = e
  · subst h
    simp [twistAt]
  · simp [twistAt, h]

/-- **Independent variables with a weak coupling.** -/
structure IsSurfaceCoupling (μ : E → Measure X) (τ : X → X) (ψ : AddChar A ℂ) (bd : P → E → A)
    (S : P → Finset E) (F : P → (E → X) → ℝ) (f : P → A → (E → X) → ℂ) (ε r : ℝ) : Prop where
  preserving : ∀ e, MeasurePreserving τ (μ e) (μ e)
  faithful : ∀ a, ψ a = 1 → a = 0
  measurable_F : ∀ p, Measurable (F p)
  measurable_f : ∀ p a, Measurable (f p a)
  boundary : ∀ p, ∀ e ∉ S p, bd p e = 0
  pos : ∀ p x, 0 < F p x
  one_le : ∀ p x, 1 ≤ r * F p x
  bounded : ∃ C, ∀ p x, F p x ≤ C
  eq : ∀ p x, (F p x : ℂ) = 1 + ∑ a, f p a x
  local_f : ∀ p a x y, (∀ e ∈ S p, x e = y e) → f p a x = f p a y
  charge : ∀ p a e x, f p a (twistAt τ e x) = ψ (a * bd p e) * f p a x
  norm_le : ∀ p a x, ‖f p a x‖ ≤ ε

namespace IsSurfaceCoupling

variable {μ : E → Measure X} [∀ e, IsFiniteMeasure (μ e)] {τ : X → X} {ψ : AddChar A ℂ}
  {bd : P → E → A} {S : P → Finset E} {F : P → (E → X) → ℝ} {f : P → A → (E → X) → ℂ} {ε r : ℝ}
  (h : IsSurfaceCoupling μ τ ψ bd S F f ε r)

include h

omit [Fintype E] [Fintype P] [DecidableEq P] [DecidableEq A] [∀ e, IsFiniteMeasure (μ e)] in
theorem local_F (p : P) (x y : E → X) (hxy : ∀ e ∈ S p, x e = y e) : F p x = F p y := by
  have h1 : (F p x : ℂ) = F p y := by
    rw [h.eq, h.eq]
    exact congrArg _ (sum_congr rfl fun a _ ↦ h.local_f p a x y hxy)
  exact_mod_cast h1

omit [Fintype P] [DecidableEq P] [DecidableEq A] in
theorem integrable_prod (B : Finset P) : Integrable (fun x ↦ ∏ p ∈ B, F p x) (Measure.pi μ) := by
  obtain ⟨C, hC⟩ := h.bounded
  refine Integrable.of_bound
    (Finset.measurable_prod _ fun p _ ↦ h.measurable_F p).aestronglyMeasurable
    (∏ _p ∈ B, C) (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (prod_nonneg fun p _ ↦ (h.pos p x).le)]
  exact prod_le_prod₀ (fun p _ ↦ (h.pos p x).le) fun p _ ↦ hC p x

omit [Fintype P] [DecidableEq P] [DecidableEq A] in
theorem integrable_mul {Φ : (E → X) → ℂ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ x, ‖Φ x‖ ≤ M)
    (B : Finset P) : Integrable (fun x ↦ Φ x * ((∏ p ∈ B, F p x : ℝ) : ℂ)) (Measure.pi μ) :=
  (h.integrable_prod B).ofReal.bdd_mul hΦ.aestronglyMeasurable (.of_forall hM)

omit [Fintype P] [DecidableEq P] [DecidableEq A] in
theorem norm_integral_le {Φ : (E → X) → ℂ} {M : ℝ} (hM : ∀ x, ‖Φ x‖ ≤ M) (B : Finset P) :
    ‖∫ x, Φ x * ((∏ p ∈ B, F p x : ℝ) : ℂ) ∂Measure.pi μ‖ ≤
      M * ∫ x, ∏ p ∈ B, F p x ∂Measure.pi μ := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((h.integrable_prod B).const_mul M) (.of_forall fun x ↦ ?_)
  have h1 : 0 ≤ ∏ p ∈ B, F p x := prod_nonneg fun p _ ↦ (h.pos p x).le
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1]
  exact mul_le_mul_of_nonneg_right (hM x) h1

/-- The removal of factors. -/
theorem integral_sdiff_le (hr : 0 ≤ r) (B C : Finset P) (hC : C ⊆ B) :
    ∫ x, ∏ p ∈ B \ C, F p x ∂Measure.pi μ ≤ r ^ #C * ∫ x, ∏ p ∈ B, F p x ∂Measure.pi μ := by
  rw [← integral_const_mul]
  refine integral_mono (h.integrable_prod _) ((h.integrable_prod _).const_mul _) fun x ↦ ?_
  have h1 : 0 ≤ ∏ p ∈ B \ C, F p x := prod_nonneg fun p _ ↦ (h.pos p x).le
  have h2 : (1 : ℝ) ≤ ∏ p ∈ C, r * F p x := one_le_prod₀ fun p _ ↦ h.one_le p x
  calc ∏ p ∈ B \ C, F p x ≤ (∏ p ∈ B \ C, F p x) * ∏ p ∈ C, r * F p x :=
        le_mul_of_one_le_right h1 h2
    _ = r ^ #C * ∏ p ∈ B, F p x := by
        rw [prod_mul_distrib, prod_const, ← prod_sdiff hC]
        ring

/-- **An observable with a charge that the weight does not see has the mean zero.** -/
theorem integral_eq_zero {Φ : (E → X) → ℂ} {c : E → A}
    (hc : ∀ e x, Φ (twistAt τ e x) = ψ (c e) * Φ x) {B : Finset P} {e : E} (he : c e ≠ 0)
    (hB : ∀ p ∈ B, e ∉ S p) :
    ∫ x, Φ x * ((∏ p ∈ B, F p x : ℝ) : ℂ) ∂Measure.pi μ = 0 := by
  set I := ∫ x, Φ x * ((∏ p ∈ B, F p x : ℝ) : ℂ) ∂Measure.pi μ with hI
  by_cases hmeas : AEStronglyMeasurable (fun x ↦ Φ x * ((∏ p ∈ B, F p x : ℝ) : ℂ)) (Measure.pi μ)
  swap
  · exact integral_non_aestronglyMeasurable hmeas
  have hmp := measurePreserving_twistAt h.preserving e
  have h1 : ∫ x, Φ (twistAt τ e x) * ((∏ p ∈ B, F p (twistAt τ e x) : ℝ) : ℂ) ∂Measure.pi μ =
      I := by
    have h2 := integral_map (φ := twistAt τ e) (μ := Measure.pi μ)
      hmp.measurable.aemeasurable (f := fun x ↦ Φ x * ((∏ p ∈ B, F p x : ℝ) : ℂ))
      (by rw [hmp.map_eq]; exact hmeas)
    rw [hmp.map_eq] at h2
    exact h2.symm
  have h2 : ∀ x, Φ (twistAt τ e x) * ((∏ p ∈ B, F p (twistAt τ e x) : ℝ) : ℂ) =
      ψ (c e) * (Φ x * ((∏ p ∈ B, F p x : ℝ) : ℂ)) := fun x ↦ by
    have h3 : ∏ p ∈ B, F p (twistAt τ e x) = ∏ p ∈ B, F p x := prod_congr rfl fun p hp ↦
      h.local_F p _ _ fun e' he' ↦ update_of_ne (fun h4 : e' = e ↦ hB p hp (by rwa [h4] at he')) _ _
    rw [h3, hc]
    ring
  simp only [h2] at h1
  rw [integral_const_mul, ← hI] at h1
  by_contra h3
  exact he (h.faithful _ (mul_right_cancel₀ h3 (by rw [h1, one_mul])))

/-- **The area law.** Let every variable occur in at most `k` factors and every factor contain at
most `l` variables. The induction is on the number of the factors; the remaining factors meet the
support `T` of the observable only in `R`. -/
theorem norm_integral_mul_surface_le {q K : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hK : 1 ≤ K)
    (hε : 0 ≤ ε) (hr : 1 ≤ r) {k l : ℕ} (hk : ∀ e, #{p | e ∈ S p} ≤ k) (hl : ∀ p, #(S p) ≤ l)
    (hcond : (r * (1 + Fintype.card A * (ε * K ^ l / q))) ^ k ≤ K) :
    ∀ (s : ℕ) (B : Finset P), #B ≤ s → ∀ (T R : Finset E), R ⊆ T →
      (∀ p ∈ B, ∀ e ∈ S p, e ∈ T → e ∈ R) → ∀ (Φ : (E → X) → ℂ) (c : E → A) (N : ℕ) (M : ℝ),
      Measurable Φ → (∀ x, ‖Φ x‖ ≤ M) → (∀ e x, Φ (twistAt τ e x) = ψ (c e) * Φ x) →
      (∀ e ∉ T, c e = 0) → (∀ j : P → A, (∀ e, c e + ∑ p, j p * bd p e = 0) → N ≤ #{p | j p ≠ 0}) →
      ‖∫ x, Φ x * ((∏ p ∈ B, F p x : ℝ) : ℂ) ∂Measure.pi μ‖ ≤
        M * (q ^ N * K ^ #R) * ∫ x, ∏ p ∈ B, F p x ∂Measure.pi μ := by
  classical
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro B hBs T R hRT hBR Φ c N M hΦm hΦ hΦc hcT hfill
  rcases isEmpty_or_nonempty (E → X) with hemp | ⟨⟨x₀⟩⟩
  · simp [integral_of_isEmpty]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hΦ x₀)
  have hI0 : ∀ B : Finset P, 0 ≤ ∫ x, ∏ p ∈ B, F p x ∂Measure.pi μ := fun B ↦
    integral_nonneg fun x ↦ prod_nonneg fun p _ ↦ (h.pos p x).le
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine (h.norm_integral_le (Φ := Φ) hΦ B).trans (mul_le_mul_of_nonneg_right ?_ (hI0 B))
    rw [pow_zero, one_mul]
    exact le_mul_of_one_le_right hM0 (one_le_pow₀ hK)
  -- a variable with a charge
  obtain ⟨e₀, he₀⟩ : ∃ e, c e ≠ 0 := by
    by_contra! h1
    have h2 := hfill 0 fun e ↦ by simp [h1 e]
    simp at h2
    omega
  have he₀T : e₀ ∈ T := by_contra fun h1 ↦ he₀ (hcT e₀ h1)
  -- the factors that meet the support
  set C := B.filter fun p ↦ ∃ e ∈ S p, e ∈ T with hC
  have hCB : C ⊆ B := filter_subset _ _
  have hB' : ∀ p ∈ B \ C, ∀ e ∈ S p, e ∉ T := fun p hp e he heT ↦ by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hp
    exact h2 (mem_filter.2 ⟨h1, e, he, heT⟩)
  set g : P → Option A → (E → X) → ℂ := fun p o x ↦ o.elim 1 fun a ↦ f p a x with hg
  set t : P → Finset (Option A) := fun p ↦ if p ∈ C then univ else {none} with ht
  have hprod : ∀ x, ((∏ p ∈ B, F p x : ℝ) : ℂ) =
      (∑ a ∈ Fintype.piFinset t, ∏ p, g p (a p) x) * ((∏ p ∈ B \ C, F p x : ℝ) : ℂ) := fun x ↦ by
    rw [← Finset.prod_univ_sum t fun p o ↦ g p o x, ← prod_sdiff hCB, Complex.ofReal_mul, mul_comm]
    congr 1
    have h1 : ∀ p, ∑ o ∈ t p, g p o x = if p ∈ C then (F p x : ℂ) else 1 := fun p ↦ by
      by_cases hp : p ∈ C
      · simp only [ht, hp, ite_true, Fintype.sum_option, hg, Option.elim]
        exact (h.eq p x).symm
      · simp [ht, hp, hg]
    simp only [h1]
    rw [prod_ite_mem, univ_inter, Complex.ofReal_prod]
  set Ψ : (P → Option A) → (E → X) → ℂ := fun a x ↦ Φ x * ∏ p, g p (a p) x with hΨ
  set W : (P → Option A) → Finset P := fun a ↦ univ.filter fun p ↦ a p ≠ none with hW
  have hΨm : ∀ a, Measurable (Ψ a) := fun a ↦ hΦm.mul (Finset.measurable_prod _ fun p _ ↦ by
    rcases a p with _ | b
    exacts [measurable_const, h.measurable_f p b])
  have hΨM : ∀ a x, ‖Ψ a x‖ ≤ M * ε ^ #(W a) := fun a x ↦ by
    rw [hΨ]
    simp only [norm_mul, norm_prod]
    refine mul_le_mul (hΦ x) ?_ (prod_nonneg fun p _ ↦ norm_nonneg _) hM0
    calc ∏ p, ‖g p (a p) x‖ ≤ ∏ p, if a p ≠ none then ε else 1 := by
          refine prod_le_prod₀ (fun p _ ↦ norm_nonneg _) fun p _ ↦ ?_
          rcases hp : a p with _ | b
          · simp [hg]
          · simpa [hg] using h.norm_le p b x
      _ = ε ^ #(W a) := by rw [prod_ite, prod_const, prod_const_one, mul_one]
  have hsplit : ∫ x, Φ x * ((∏ p ∈ B, F p x : ℝ) : ℂ) ∂Measure.pi μ =
      ∑ a ∈ Fintype.piFinset t, ∫ x, Ψ a x * ((∏ p ∈ B \ C, F p x : ℝ) : ℂ) ∂Measure.pi μ := by
    rw [← integral_finsetSum _ fun a _ ↦ h.integrable_mul (hΨm a) (hΨM a) _]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [hΨ]
    rw [hprod, ← sum_mul, ← mul_sum, mul_assoc]
  set y := ε * K ^ l / q with hy
  have hy0 : 0 ≤ y := by positivity
  -- one term
  have hterm : ∀ a ∈ Fintype.piFinset t,
      ‖∫ x, Ψ a x * ((∏ p ∈ B \ C, F p x : ℝ) : ℂ) ∂Measure.pi μ‖ ≤
        M * (q ^ N * y ^ #(W a)) * ∫ x, ∏ p ∈ B \ C, F p x ∂Measure.pi μ := fun a ha ↦ by
    have haC : ∀ p ∈ W a, p ∈ C := fun p hp ↦ by
      by_contra h1
      have h2 := Fintype.mem_piFinset.1 ha p
      simp only [ht, h1, ite_false, mem_singleton] at h2
      exact (mem_filter.1 hp).2 h2
    rcases (W a).eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
    · have h1 : Ψ a = Φ := funext fun x ↦ by
        have h2 : ∀ p, a p = none := fun p ↦ by
          by_contra h3
          have h4 : p ∈ W a := mem_filter.2 ⟨mem_univ _, h3⟩
          rw [h0] at h4
          exact notMem_empty _ h4
        simp [hΨ, h2, hg]
      rw [h1, h.integral_eq_zero hΦc he₀ fun p hp he ↦ hB' p hp e₀ he he₀T, norm_zero]
      exact mul_nonneg (by positivity) (hI0 _)
    · -- the new observable
      have hlt : #(B \ C) < s := (card_lt_card (sdiff_ssubset hCB ⟨p₀, haC p₀ hp₀⟩)).trans_le hBs
      set j₀ : P → A := fun p ↦ (a p).getD 0 with hj₀
      have hgc : ∀ p e x, g p (a p) (twistAt τ e x) = ψ (j₀ p * bd p e) * g p (a p) x :=
        fun p e x ↦ by
          rcases hp : a p with _ | b
          · simp [hg, hj₀, hp]
          · simp [hg, hj₀, hp, h.charge]
      have h1 := ih _ hlt (B \ C) le_rfl (T ∪ (W a).biUnion S) ((W a).biUnion S \ T)
        (fun e he ↦ mem_union_right _ (mem_sdiff.1 he).1)
        (fun p hp e he heT ↦ by
          have h2 := hB' p hp e he
          exact mem_sdiff.2 ⟨(mem_union.1 heT).resolve_left h2, h2⟩)
        (Ψ a) (fun e ↦ c e + ∑ p, j₀ p * bd p e) (N - #(W a)) (M * ε ^ #(W a)) (hΨm a) (hΨM a)
        (fun e x ↦ by
          simp only [hΨ, hgc, hΦc, prod_mul_distrib]
          rw [AddChar.map_add_eq_mul, addChar_sum]
          ring)
        (fun e he ↦ by
          rw [hcT e fun h2 ↦ he (mem_union_left _ h2), zero_add]
          refine sum_eq_zero fun p _ ↦ ?_
          by_cases hp : p ∈ W a
          · rw [h.boundary p e fun h2 ↦ he (mem_union_right _ (mem_biUnion.2 ⟨p, hp, h2⟩)),
              mul_zero]
          · have h2 : a p = none := by_contra fun h3 ↦ hp (mem_filter.2 ⟨mem_univ _, h3⟩)
            simp [hj₀, h2])
        (fun j hj ↦ by
          have h2 := hfill (j₀ + j) fun e ↦ by
            rw [← hj e, add_assoc, ← sum_add_distrib]
            simp only [Pi.add_apply, add_mul]
          have h3 : (univ.filter fun p ↦ (j₀ + j) p ≠ 0) ⊆
              W a ∪ univ.filter fun p ↦ j p ≠ 0 := fun p hp ↦ by
            by_contra h4
            simp only [mem_union, hW, mem_filter, mem_univ, true_and, not_or, not_not] at h4
            exact (mem_filter.1 hp).2 (by simp [hj₀, h4.1, h4.2])
          have h4 := (card_le_card h3).trans (card_union_le _ _)
          omega)
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hI0 _))
      have h2 : #((W a).biUnion S \ T) ≤ l * #(W a) := by
        refine (card_le_card sdiff_subset).trans (card_biUnion_le.trans ?_)
        refine (sum_le_sum fun p _ ↦ hl p).trans (le_of_eq ?_)
        rw [sum_const, smul_eq_mul, mul_comm]
      have h3 : q ^ (N - #(W a)) ≤ q ^ N / q ^ #(W a) := by
        rw [le_div_iff₀ (by positivity), ← pow_add]
        exact pow_le_pow_of_le_one hq0.le hq1 (by omega)
      calc M * ε ^ #(W a) * (q ^ (N - #(W a)) * K ^ #((W a).biUnion S \ T)) ≤
          M * ε ^ #(W a) * (q ^ N / q ^ #(W a) * K ^ (l * #(W a))) := by gcongr
        _ = M * (q ^ N * y ^ #(W a)) := by
            rw [hy, div_pow, mul_pow, ← pow_mul]
            ring
  -- the sum over the terms
  have hsum : ∑ a ∈ Fintype.piFinset t, y ^ #(W a) = (1 + Fintype.card A * y) ^ #C := by
    have h1 : ∀ a : P → Option A, y ^ #(W a) = ∏ p, if a p ≠ none then y else 1 := fun a ↦ by
      rw [prod_ite, prod_const, prod_const_one, mul_one]
    simp only [h1]
    rw [← Finset.prod_univ_sum t fun _ o ↦ if o ≠ none then y else 1]
    have h2 : ∀ p, ∑ o ∈ t p, (if o ≠ none then y else 1) =
        if p ∈ C then 1 + Fintype.card A * y else 1 := fun p ↦ by
      by_cases hp : p ∈ C <;> simp [ht, hp, Fintype.sum_option]
    simp only [h2]
    rw [prod_ite_mem, univ_inter, prod_const]
  have hCk : #C ≤ k * #R := by
    have h1 : C ⊆ R.biUnion fun e ↦ univ.filter fun p ↦ e ∈ S p := fun p hp ↦ by
      obtain ⟨h2, e, he, heT⟩ := mem_filter.1 hp
      exact mem_biUnion.2 ⟨e, hBR p h2 e he heT, mem_filter.2 ⟨mem_univ _, he⟩⟩
    refine (card_le_card h1).trans (card_biUnion_le.trans ((sum_le_sum fun e _ ↦ hk e).trans ?_))
    rw [sum_const, smul_eq_mul, mul_comm]
  have hbase : 1 ≤ r * (1 + Fintype.card A * y) := by
    have h1 : 0 ≤ (Fintype.card A : ℝ) * y := by positivity
    nlinarith
  rw [hsplit]
  calc _ ≤ ∑ a ∈ Fintype.piFinset t,
        M * (q ^ N * y ^ #(W a)) * ∫ x, ∏ p ∈ B \ C, F p x ∂Measure.pi μ :=
        (norm_sum_le _ _).trans (sum_le_sum hterm)
    _ = M * q ^ N * (1 + Fintype.card A * y) ^ #C * ∫ x, ∏ p ∈ B \ C, F p x ∂Measure.pi μ := by
        rw [← sum_mul, ← hsum, mul_sum]
        congr 1
        exact sum_congr rfl fun a _ ↦ by ring
    _ ≤ M * q ^ N * (1 + Fintype.card A * y) ^ #C *
        (r ^ #C * ∫ x, ∏ p ∈ B, F p x ∂Measure.pi μ) :=
        mul_le_mul_of_nonneg_left (h.integral_sdiff_le (zero_le_one.trans hr) B C hCB)
          (by positivity)
    _ = M * q ^ N * (r * (1 + Fintype.card A * y)) ^ #C * ∫ x, ∏ p ∈ B, F p x ∂Measure.pi μ := by
        rw [mul_pow]
        ring
    _ ≤ M * q ^ N * K ^ #R * ∫ x, ∏ p ∈ B, F p x ∂Measure.pi μ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hI0 B)
        calc _ ≤ (r * (1 + Fintype.card A * y)) ^ (k * #R) := pow_le_pow_right₀ hbase hCk
          _ = ((r * (1 + Fintype.card A * y)) ^ k) ^ #R := pow_mul _ _ _
          _ ≤ _ := pow_le_pow_left₀ (by positivity) hcond _
    _ = _ := by ring

end IsSurfaceCoupling

end LGT

end
