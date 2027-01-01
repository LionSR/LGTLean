/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.CutNorm
import LGTLean.Reduction.ProductVacuum.GroundVector

/-!
# An area law for weakly perturbed product vacua, uniform in the dimensions of the sites

Let `H(c) = Σ_e ε_e + Σ_i c_i V_i` be a weak perturbation of a product vacuum in the norm of the
column sums, with couplings `|c_i| ≤ ρ < 1`. For a set `A` of sites the entropy of the ground vector
on `A` is at most `(2/k) Σ_{e ∈ A} ρ^{ℓ(e)}`, with `ℓ(e)` the number of terms needed to connect the
site `e` with the complement of `A`. If every site is linked by the terms to at most `D` others and
`ρ D < 1`, the sum is at most `ρ |∂A| / (1 - ρ D)`, with `∂A` the sites of `A` in a common term with
a site outside. So

`S(A) ≤ S_{1/2}(A) ≤ 2 ρ |∂A| / (k (1 - ρ D))`.

The constant depends neither on the number of sites nor on the dimensions of the sites, and there is
no assumption on the geometry of the interaction, in particular none on the dimension of space.

*Proof.* The ground vector is `e^{a†(T)} |o⟩`, and by
`LGTLean/Reduction/ProductVacuum/CutNorm.lean` its entropy is at most four times the sum of `|T(x)|`
over the configurations excited on both sides of the cut. Multiply the couplings of the terms that
connect `{ℓ ≤ j}` with its complement, for the distance `ℓ` from a site `e`, by a complex number
`z_j`. The dressing is analytic in every `z_j`. When some `z_j` is zero, no configuration of `T`
is excited both at `e` and at a distance more than `j`. The Schwarz lemma in every variable bounds
the sum of `|T(x)|` over the configurations excited at `e` and at a distance at least `n` by
`(1/(2k)) ρ^n`.

The support of `T(x)` need not be connected, since a term may remove excitations; this is why the
decay is proved in the couplings and not by a count of connected sets.

This file mentions no gauge theory; it belongs in QICLean.

## Main definitions

* `LGT.ProductVacuum.termBall` — the sites connected with a set by at most `j` terms.
* `LGT.ProductVacuum.termBoundary` — the sites of a region in a common term with a site outside.

## Main results

* `LGT.ProductVacuum.IsWeakPerturbationIn.sum_dressing_far_le` — the decay of the dressing.
* `LGT.ProductVacuum.IsWeakPerturbationIn.regionEntropy_le_sum_pow` — the entropy as a sum over the
  sites of the region.
* `LGT.ProductVacuum.IsWeakPerturbationIn.regionEntropy_le_boundary` — the area law.
* `LGT.ProductVacuum.IsWeakPerturbation.exists_areaLaw` — the unique ground state, its gap and the
  area law, for the Hamiltonian without separate couplings.
-/

open ManyBody Metric
open scoped ENNReal Matrix

noncomputable section

namespace LGT

namespace ProductVacuum

variable {E : Type*} [Fintype E] [DecidableEq E] {X : E → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {o : Config X} {ι : Type*} [Fintype ι] {S : ι → Finset E}
  {ε : ∀ e, X e → ℝ} {Φ : Interaction X S} {Δ v : ℝ} {k d : ℕ} {lev : E → ℕ} {n : ℕ}

/-! ### Decay of the dressing -/

omit [Fintype ι] in
/-- The sum of `|T(x)|` over the configurations excited at a site is bounded by the weight there. -/
theorem sum_norm_le_siteNorm (T : Config X → ℂ) (e : E) :
    ∑ x with x e ≠ o e, ‖T x‖ ≤ siteNorm o 1 T e := by
  rw [siteNorm, blockNorm_one_eq, Finset.sum_filter]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  split_ifs with hx
  · have h1 : (1 : ℝ) ≤ (excited o x).card := by
      exact_mod_cast one_le_card_excited o fun h ↦ hx (congrFun h e)
    rw [weigh, ite_eq_left ((mem_excited o).2 hx), norm_mul, Complex.norm_real, Real.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) h1
  · exact norm_nonneg _

/-- **The decay of the dressing.** Let `lev` be a function of the sites that varies by at most one
on the support of every term and vanishes at `e`. The sum of `|T(x)|` over the configurations
excited at `e` and at a site of level at least `n` is at most `(1/(2k)) ρ^n`. -/
theorem IsWeakPerturbationIn.sum_dressing_far_le
    (h : IsWeakPerturbationIn (.trivial o) 1 ε S Φ.term Δ v k d)
    (hlev : IsLevel S lev) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) {c : ι → ℂ} (hc : ‖c‖ ≤ ρ) {e : E}
    (he : lev e = 0) (P : Finset (Config X))
    (hP : ∀ x ∈ P, x e ≠ o e ∧ ∃ e', x e' ≠ o e' ∧ n ≤ lev e') :
    ∑ x ∈ P, ‖dressing o ε Φ c x‖ ≤ 1 / (2 * k) * ρ ^ n := by
  classical
  have hr : 1 < ρ⁻¹ := (one_lt_inv₀ hρ0).2 hρ
  -- The phases of the values of the dressing.
  choose θ hθ1 hθ using fun x ↦ show ∃ θ : ℂ, ‖θ‖ ≤ 1 ∧ θ * dressing o ε Φ c x =
      (‖dressing o ε Φ c x‖ : ℂ) from by
    by_cases h0 : dressing o ε Φ c x = 0
    · exact ⟨0, by simp, by simp [h0]⟩
    · have h1 : (‖dressing o ε Φ c x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
      refine ⟨(‖dressing o ε Φ c x‖ : ℂ) / dressing o ε Φ c x, ?_, div_mul_cancel₀ _ h0⟩
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
  have key := norm_le_mul_prod_of_shells (κ := Fin n) (r := ρ⁻¹) (M := 1 / (2 * k))
    (G := fun z ↦ ∑ x ∈ P, θ x * dressing o ε Φ (shellCouplings S lev c z) x) (inv_pos.2 hρ0)
    (fun z hz ↦ ?_) (fun z j hz ↦ ?_) (fun z j hz hj ↦ ?_) (z := fun _ ↦ 1)
    (fun j ↦ by simpa using hr)
  · have h1 : ∏ _j : Fin n, (‖(1 : ℂ)‖ / ρ⁻¹) = ρ ^ n := by simp
    simp only [shellCouplings_one, hθ, h1] at key
    rwa [← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at key
  · have hc1 := norm_shellCouplings_lt hlev hρ0 hρ hc hz
    refine (norm_sum_le _ _).trans (le_trans ?_ ((h.dressing_mem hc1).2 e))
    refine le_trans ?_ (sum_norm_le_siteNorm _ e)
    refine (Finset.sum_le_sum fun x _ ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ ?_) fun _ _ _ ↦ norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hθ1 x)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ x, (hP x hx).1⟩
  · have h1 : DifferentiableOn ℂ (fun w ↦ dressing o ε Φ
        (shellCouplings S lev c (Function.update z j w))) (ball 0 ρ⁻¹) := by
      refine h.differentiableOn_dressing isOpen_ball
        (differentiable_shellCouplings_update c z j).differentiableOn fun w hw ↦ ?_
      refine norm_shellCouplings_lt hlev hρ0 hρ hc fun j' ↦ ?_
      rcases eq_or_ne j' j with rfl | hj
      · simpa using hw
      · simpa [hj] using hz j'
    exact DifferentiableOn.fun_sum fun x _ ↦ (differentiableOn_pi.1 h1 x).const_mul (θ x)
  · refine Finset.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨h1, e', h2, h3⟩ := hP x hx
    have hs := (h.isSplit_dressing (norm_shellCouplings_lt hlev hρ0 hρ hc hz)
      (splitsAt_shellCouplings c hj)).dressing x
    by_contra h0
    rcases hs (right_ne_zero_of_mul h0) with h4 | h4
    · have h5 := (Finset.mem_filter.1 (h4 ((mem_excited o).2 h2))).2
      have := j.isLt
      omega
    · refine Finset.mem_compl.1 (h4 ((mem_excited o).2 h1)) ?_
      simp [he]

/-! ### The area law -/

/-- **The entropy as a sum over the sites of the region.** Let `m(e)` be such that every site
outside `A` has distance at least `m(e)` from `e ∈ A`, for some function that varies by at most one
on every term. Then the entropy of the ground vector on `A` is at most `(2/k) Σ_{e ∈ A} ρ^{m(e)}`.
-/
theorem IsWeakPerturbationIn.regionEntropy_le_sum_pow
    (h : IsWeakPerturbationIn (.trivial o) 1 ε S Φ.term Δ v k d)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) {c : ι → ℂ} (hc : ‖c‖ ≤ ρ) {A : Finset E} {m : E → ℕ}
    (hm : ∀ e ∈ A, ∃ lev : E → ℕ, IsLevel S lev ∧ lev e = 0 ∧ ∀ e' ∉ A, m e ≤ lev e')
    {χ : EuclideanSpace ℂ (Config X)} (hχ : ‖χ‖ = 1) {r : ℂ}
    (hr : ∀ x, χ x = r * NormedSpace.exp (creation (.trivial o) (dressing o ε Φ c)) (ket o) x) :
    regionEntropy χ A ≤ renyiEntropy (regionState χ A) (regionState_isHermitian A χ) (1 / 2) ∧
      renyiEntropy (regionState χ A) (regionState_isHermitian A χ) (1 / 2) ≤
        2 / k * ∑ e ∈ A, ρ ^ m e := by
  classical
  obtain ⟨h1, h2⟩ := regionEntropy_dressed_le (A := A) _ hχ hr
  refine ⟨h1, h2.trans ?_⟩
  have hk : (0 : ℝ) < k := by exact_mod_cast h.one_le
  let P : E → Finset (Config X) := fun e ↦
    Finset.univ.filter fun x ↦ x e ≠ o e ∧ ∃ e', x e' ≠ o e' ∧ e' ∉ A
  have h3 : ∑ x, ‖crossing o A (dressing o ε Φ c) x‖ ≤
      ∑ e ∈ A, ∑ x ∈ P e, ‖dressing o ε Φ c x‖ := by
    have h4 : ∀ x, ‖crossing o A (dressing o ε Φ c) x‖ ≤
        ∑ e ∈ A, if x ∈ P e then ‖dressing o ε Φ c x‖ else 0 := fun x ↦ by
      have hnn : ∀ e ∈ A, 0 ≤ if x ∈ P e then ‖dressing o ε Φ c x‖ else 0 := fun e _ ↦ by
        split_ifs
        exacts [norm_nonneg _, le_rfl]
      rw [crossing]
      split_ifs with hx
      · rw [norm_zero]
        exact Finset.sum_nonneg hnn
      · push Not at hx
        obtain ⟨e', he', he'A⟩ := Finset.not_subset.1 hx.1
        obtain ⟨e, he, heA⟩ := Finset.not_subset.1 hx.2
        have heA' : e ∈ A := by simpa using heA
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum hnn heA')
        rw [ite_eq_left]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ x, (mem_excited o).1 he, e',
          (mem_excited o).1 he', he'A⟩
    refine (Finset.sum_le_sum fun x _ ↦ h4 x).trans (le_of_eq ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have h5 : ∑ e ∈ A, ∑ x ∈ P e, ‖dressing o ε Φ c x‖ ≤ ∑ e ∈ A, 1 / (2 * k) * ρ ^ m e := by
    refine Finset.sum_le_sum fun e he ↦ ?_
    obtain ⟨lev, hlev, h0, hout⟩ := hm e he
    refine h.sum_dressing_far_le hlev hρ0 hρ hc h0 _ fun x hx ↦ ?_
    obtain ⟨-, hx1, e', hx2, hx3⟩ := Finset.mem_filter.1 hx
    exact ⟨hx1, e', hx2, hout e' hx3⟩
  calc _ ≤ 4 * ∑ e ∈ A, 1 / (2 * k) * ρ ^ m e := by linarith
    _ = _ := by
        rw [← Finset.mul_sum, ← mul_assoc]
        congr 1
        field_simp
        norm_num

/-! ### Layers -/

section Layers

variable (S)

open Classical in
/-- The sites connected with a set `Z` of sites by at most `j` terms. -/
def termBall (Z : Finset E) : ℕ → Finset E
  | 0 => Z
  | j + 1 => Finset.univ.filter fun e ↦ e ∈ termBall Z j ∨ ∃ i, e ∈ S i ∧ ∃ e' ∈ S i,
      e' ∈ termBall Z j

open Classical in
/-- **The boundary of a region**: the sites of `A` in a common term with a site outside `A`. -/
def termBoundary (A : Finset E) : Finset E :=
  A.filter fun e ↦ ∃ i, e ∈ S i ∧ ∃ e' ∈ S i, e' ∉ A

open Classical in
/-- The number of terms needed to connect a site with `Z`, or `M` if it is at least `M`. -/
def termLevel (Z : Finset E) (M : ℕ) (e : E) : ℕ :=
  ((Finset.range M).filter fun j ↦ e ∉ termBall S Z j).card

variable {S} {Z Z' : Finset E} {M : ℕ}

theorem mem_termBall_succ {j : ℕ} {e : E} : e ∈ termBall S Z (j + 1) ↔
    e ∈ termBall S Z j ∨ ∃ i, e ∈ S i ∧ ∃ e' ∈ S i, e' ∈ termBall S Z j := by
  simp [termBall]

theorem termBall_mono : Monotone (termBall S Z) :=
  monotone_nat_of_le_succ fun _ _ h ↦ mem_termBall_succ.2 (Or.inl h)

theorem termBall_subset (h : Z ⊆ Z') (j : ℕ) : termBall S Z j ⊆ termBall S Z' j := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro e he
    refine mem_termBall_succ.2 ((mem_termBall_succ.1 he).imp (fun h ↦ ih h) ?_)
    exact fun ⟨i, h1, e', h2, h3⟩ ↦ ⟨i, h1, e', h2, ih h3⟩

/-- One more term on the side of the set. -/
theorem mem_termBall_succ_of_mem {i : ι} {a b e : E} (ha : a ∈ S i) (hb : b ∈ S i) {j : ℕ}
    (he : e ∈ termBall S {a} j) : e ∈ termBall S {b} (j + 1) := by
  induction j generalizing e with
  | zero =>
    obtain rfl := Finset.mem_singleton.1 he
    exact mem_termBall_succ.2 (Or.inr ⟨i, ha, b, hb, Finset.mem_singleton_self b⟩)
  | succ j ih =>
    refine mem_termBall_succ.2 ((mem_termBall_succ.1 he).imp ih ?_)
    exact fun ⟨i', h1, e', h2, h3⟩ ↦ ⟨i', h1, e', h2, ih h3⟩

theorem mem_termBall_symm {a b : E} {j : ℕ} (h : b ∈ termBall S {a} j) :
    a ∈ termBall S {b} j := by
  induction j generalizing b with
  | zero =>
    obtain rfl := Finset.mem_singleton.1 h
    exact h
  | succ j ih =>
    rcases mem_termBall_succ.1 h with h1 | ⟨i, h1, e', h2, h3⟩
    · exact mem_termBall_succ.2 (Or.inl (ih h1))
    · exact mem_termBall_succ_of_mem h2 h1 (ih h3)

theorem isLevel_termLevel : IsLevel S (termLevel S Z M) := by
  classical
  intro i e he e' he'
  rw [termLevel, termLevel]
  have h : ((Finset.range M).filter fun j ↦ e ∉ termBall S Z j) ⊆
      insert 0 (((Finset.range M).filter fun j ↦ e' ∉ termBall S Z j).image (· + 1)) := by
    intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
    rw [Finset.mem_insert]
    rcases j with _ | j
    · exact Or.inl rfl
    · refine Or.inr (Finset.mem_image.2 ⟨j, Finset.mem_filter.2
        ⟨Finset.mem_range.2 (by have := Finset.mem_range.1 h1; omega), fun h3 ↦ h2 ?_⟩, rfl⟩)
      exact mem_termBall_succ.2 (Or.inr ⟨i, he, e', he', h3⟩)
  refine (Finset.card_le_card h).trans ((Finset.card_insert_le _ _).trans ?_)
  exact Nat.succ_le_succ Finset.card_image_le

theorem termLevel_eq_zero {e : E} (he : e ∈ Z) : termLevel S Z M e = 0 := by
  classical
  rw [termLevel, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun j _ h ↦ h (termBall_mono (Nat.zero_le j) he)

/-- The level of a site for `Z` is at most the level of a site of `Z` for the first one. -/
theorem termLevel_le {e e' : E} (he : e' ∈ Z) : termLevel S Z M e ≤ termLevel S {e} M e' := by
  classical
  refine Finset.card_le_card fun j hj ↦ ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
  refine Finset.mem_filter.2 ⟨h1, fun h3 ↦ h2 ?_⟩
  exact termBall_subset (Finset.singleton_subset_iff.2 he) j (mem_termBall_symm h3)

open Classical in
/-- The powers `ρ^{level}` sorted by the layers. -/
theorem pow_termLevel_eq (ρ : ℝ) {e : E} (he : e ∉ Z) : ρ ^ termLevel S Z M e =
    ∑ j ∈ Finset.range M, (if e ∈ termBall S Z (j + 1) \ termBall S Z j then ρ ^ (j + 1) else 0) +
      if e ∈ termBall S Z M then 0 else ρ ^ M := by
  induction M with
  | zero => simp [termLevel, termBall, he]
  | succ M ih =>
    have h1 : termLevel S Z (M + 1) e = termLevel S Z M e +
        if e ∈ termBall S Z M then 0 else 1 := by
      rw [termLevel, termLevel, Finset.range_add_one, Finset.filter_insert]
      by_cases h : e ∈ termBall S Z M <;> simp [h]
    rw [Finset.sum_range_succ, h1]
    by_cases h : e ∈ termBall S Z M
    · rw [ite_eq_left h, add_zero] at ih ⊢
      rw [ih, ite_eq_right fun h' ↦ (Finset.mem_sdiff.1 h').2 h,
        ite_eq_left (termBall_mono M.le_succ h), add_zero, add_zero]
    · have h2 : termLevel S Z M e = M := by
        rw [termLevel, Finset.filter_true_of_mem, Finset.card_range]
        exact fun j hj h3 ↦ h (termBall_mono (Finset.mem_range.1 hj).le h3)
      have h3 : ∑ j ∈ Finset.range M,
          (if e ∈ termBall S Z (j + 1) \ termBall S Z j then ρ ^ (j + 1) else 0) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ ite_eq_right fun h4 ↦
          h (termBall_mono (Finset.mem_range.1 hj) (Finset.mem_sdiff.1 h4).1)
      rw [h2, h3]
      by_cases h5 : e ∈ termBall S Z (M + 1) <;> simp [h, h5]

open Classical in
/-- **The layers grow at most by the number of neighbours.** -/
theorem card_layer_le {A : Finset E} {D : ℕ}
    (hD : ∀ e, (Finset.univ.filter fun e' ↦ ∃ i, e ∈ S i ∧ e' ∈ S i).card ≤ D) (j : ℕ) :
    (termBall S Aᶜ (j + 1) \ termBall S Aᶜ j).card ≤ (termBoundary S A).card * D ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, mul_one]
    refine Finset.card_le_card fun e he ↦ ?_
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 he
    obtain ⟨i, h3, e', h4, h5⟩ := (mem_termBall_succ.1 h1).resolve_left h2
    exact Finset.mem_filter.2 ⟨by simpa [termBall] using h2, i, h3, e', h4,
      by simpa [termBall] using h5⟩
  | succ j ih =>
    rw [pow_succ, ← mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_right D ih)
    refine le_trans (Finset.card_le_card fun e he ↦ ?_) (Finset.card_biUnion_le_card_mul
      (termBall S Aᶜ (j + 1) \ termBall S Aᶜ j)
      (fun e ↦ Finset.univ.filter fun e' ↦ ∃ i, e ∈ S i ∧ e' ∈ S i) D fun e _ ↦ hD e)
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 he
    obtain ⟨i, h3, e', h4, h5⟩ := (mem_termBall_succ.1 h1).resolve_left h2
    refine Finset.mem_biUnion.2 ⟨e', Finset.mem_sdiff.2 ⟨h5, fun h6 ↦ h2 ?_⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, i, h4, h3⟩⟩
    exact mem_termBall_succ.2 (Or.inr ⟨i, h3, e', h4, h6⟩)

/-- The sum of `ρ^{level}` over a region is at most a constant times its boundary, up to a term that
vanishes for large `M`. -/
theorem sum_pow_termLevel_le {A : Finset E} {D : ℕ}
    (hD : ∀ e, (Finset.univ.filter fun e' ↦ ∃ i, e ∈ S i ∧ e' ∈ S i).card ≤ D) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρD : ρ * D < 1) (M : ℕ) :
    ∑ e ∈ A, ρ ^ termLevel S Aᶜ M e ≤
      ρ / (1 - ρ * D) * (termBoundary S A).card + A.card * ρ ^ M := by
  classical
  have h1 : ∀ e ∈ A, e ∉ Aᶜ := fun e he h ↦ Finset.mem_compl.1 h he
  rw [Finset.sum_congr rfl fun e he ↦ pow_termLevel_eq (S := S) (M := M) ρ (h1 e he),
    Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_comm]
    have h2 : ∀ j ∈ Finset.range M, ∑ e ∈ A,
        (if e ∈ termBall S Aᶜ (j + 1) \ termBall S Aᶜ j then ρ ^ (j + 1) else 0) ≤
          ρ * (termBoundary S A).card * (ρ * D) ^ j := fun j _ ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have h3 : ((A.filter fun e ↦ e ∈ termBall S Aᶜ (j + 1) \ termBall S Aᶜ j).card : ℝ) ≤
          (termBoundary S A).card * D ^ j := by
        have h4 : (A.filter fun e ↦ e ∈ termBall S Aᶜ (j + 1) \ termBall S Aᶜ j) ⊆
            termBall S Aᶜ (j + 1) \ termBall S Aᶜ j := fun e he ↦ (Finset.mem_filter.1 he).2
        exact_mod_cast (Finset.card_le_card h4).trans (card_layer_le (by convert hD) j)
      refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
      rw [mul_pow, pow_succ]
      ring
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.mul_sum]
    have h3 : ∑ j ∈ Finset.range M, (ρ * D) ^ j ≤ (1 - ρ * D)⁻¹ := by
      rw [← tsum_geometric_of_lt_one (by positivity) hρD]
      exact (summable_geometric_of_lt_one (by positivity) hρD).sum_le_tsum _
        fun _ _ ↦ by positivity
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
    rw [div_eq_mul_inv]
    ring
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    split_ifs
    exacts [by positivity, le_rfl]

end Layers

open Classical in
/-- **The area law for weakly perturbed product vacua, uniform in the dimensions of the sites.**
Let every site be in a common term with at most `D` sites, itself included, and let the couplings be
at most `ρ` with `ρ D < 1`. Then the entropy of the ground vector on every set `A` of sites is at
most `2 ρ / (k (1 - ρ D))` times the number of sites of `A` in a common term with a site outside.
The bound holds for the Rényi entropy of order `1/2`, hence for the von Neumann entropy. -/
theorem IsWeakPerturbationIn.regionEntropy_le_boundary
    (h : IsWeakPerturbationIn (.trivial o) 1 ε S Φ.term Δ v k d)
    {D : ℕ} (hD : ∀ e, (Finset.univ.filter fun e' ↦ ∃ i, e ∈ S i ∧ e' ∈ S i).card ≤ D)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1) (hρD : ρ * D < 1) {c : ι → ℂ} (hc : ‖c‖ ≤ ρ)
    (A : Finset E) {χ : EuclideanSpace ℂ (Config X)} (hχ : ‖χ‖ = 1) {r : ℂ}
    (hr : ∀ x, χ x = r * NormedSpace.exp (creation (.trivial o) (dressing o ε Φ c)) (ket o) x) :
    regionEntropy χ A ≤ renyiEntropy (regionState χ A) (regionState_isHermitian A χ) (1 / 2) ∧
      renyiEntropy (regionState χ A) (regionState_isHermitian A χ) (1 / 2) ≤
        2 * ρ / (k * (1 - ρ * D)) * (termBoundary S A).card := by
  have hk : (0 : ℝ) < k := by exact_mod_cast h.one_le
  have key : ∀ M : ℕ, _ := fun M ↦ h.regionEntropy_le_sum_pow (A := A)
    (m := termLevel S Aᶜ M) hρ0 hρ hc (fun e _ ↦ ⟨termLevel S {e} M, isLevel_termLevel,
      termLevel_eq_zero (Finset.mem_singleton_self e), fun e' he' ↦
        termLevel_le (Finset.mem_compl.2 he')⟩) hχ hr
  refine ⟨(key 0).1, ?_⟩
  have h1 : Filter.Tendsto (fun M : ℕ ↦ 2 / (k : ℝ) *
      (ρ / (1 - ρ * D) * (termBoundary S A).card + A.card * ρ ^ M)) Filter.atTop
      (nhds (2 / (k : ℝ) * (ρ / (1 - ρ * D) * (termBoundary S A).card + A.card * 0))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ).const_mul _ |>.const_add _).const_mul _
  refine (ge_of_tendsto' h1 fun M ↦ (key M).2.trans ?_).trans (le_of_eq ?_)
  · exact mul_le_mul_of_nonneg_left (sum_pow_termLevel_le hD hρ0.le hρD M) (by positivity)
  · rw [mul_zero, add_zero, ← mul_assoc, div_mul_div_comm]

open Classical in
/-- **The area law for the ground state of `Σ_e ε_e + Σ_i V_i`, uniform in the number of sites and
in their dimensions.** Let the terms `V_i` be a weak perturbation of a product vacuum, with column
sums at most `v`, supports of at most `k` sites and at most `d` terms at a site, and let
`2 e v d (k + 1) ≤ ρ Δ` with `0 < ρ < 1` and `2 ρ k d ≤ 1`. If the Hamiltonian is Hermitian, it has
a unique ground state with gap at least `Δ k / (k + 1)`, and the entropy of the ground state on
every set `A` of sites is at most `4 ρ / k` times the number of sites of `A` in a common term with
a site outside. The bound holds for the Rényi entropy of order `1/2`, hence for the von Neumann
entropy. -/
theorem IsWeakPerturbation.exists_areaLaw (h : IsWeakPerturbation o ε Φ Δ v k d) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ : ρ < 1) (hstrong : 2 * Real.exp 1 * v * d * (k + 1) ≤ ρ * Δ)
    (hρk : 2 * ρ * (k * d) ≤ 1)
    (hH : (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + Φ.hamiltonian).IsHermitian) :
    ∃ (E₀ : ℝ) (ψ : EuclideanSpace ℂ (Config X)), ‖ψ‖ = 1 ∧
      IsGapped (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + Φ.hamiltonian) E₀
        (Δ * (k / (k + 1))) ∧
      groundSpace (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + Φ.hamiltonian) E₀ =
        Submodule.span ℂ {ψ} ∧
      ∀ χ ∈ groundSpace (Matrix.diagonal (fun x ↦ (energy ε x : ℂ)) + Φ.hamiltonian) E₀,
        ‖χ‖ = 1 → ∀ A : Finset E,
          regionEntropy χ A ≤ renyiEntropy (regionState χ A) (regionState_isHermitian A χ) (1 / 2) ∧
          renyiEntropy (regionState χ A) (regionState_isHermitian A χ) (1 / 2) ≤
            4 * ρ / k * (termBoundary S A).card := by
  have hk : (0 : ℝ) < k := by exact_mod_cast h.one_le
  have hΔ := h.gap_pos
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  have hstrong' : 2 * Real.exp 1 * (v / ρ) * d * (k + 1) ≤ Δ := by
    have h1 : 2 * Real.exp 1 * (v / ρ) * d * (k + 1) =
        2 * Real.exp 1 * v * d * (k + 1) / ρ := by ring
    rw [h1, div_le_iff₀ hρ0]
    linarith
  -- The interaction with terms `V_i / ρ` and the couplings `ρ`.
  set Φ' : Interaction X S := coupled Φ fun _ ↦ (ρ : ℂ)⁻¹ with hΦ'
  have hw : IsWeakPerturbation o ε Φ' Δ (v / ρ) k d :=
    { h.toIsWeakCoupling with
      nonneg := div_nonneg h.nonneg hρ0.le
      weak := hstrong'
      column_sum_le := fun p y ↦ by
        simp only [hΦ', coupled_term, Matrix.smul_apply, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hρ0.le]
        rw [← Finset.mul_sum, inv_mul_eq_div]
        exact div_le_div_of_nonneg_right (h.column_sum_le p y) hρ0.le }
  have hΦ : coupled Φ' (fun _ ↦ (ρ : ℂ)) = Φ := by
    refine ManyBody.LocalInteraction.ext (funext fun i ↦ ?_)
    rw [coupled_term, hΦ', coupled_term, smul_smul, mul_inv_cancel₀ hρc, one_smul]
  have hwi := hw.isWeakPerturbationIn
  have hc : ‖fun _ : ι ↦ (ρ : ℂ)‖ ≤ ρ := (pi_norm_le_iff_of_nonneg hρ0.le).2 fun _ ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  have hT := hwi.isClusterSolution_dressing (hc.trans_lt hρ)
  have hD := (hT.isDressing (hwi.withCouplings (hc.trans hρ.le))).isDressedVacuum
  rw [hΦ] at hD
  obtain ⟨hgap, hspan⟩ := hD.isGapped hH
  set f := NormedSpace.exp (creation (.trivial o) (dressing o ε Φ' fun _ ↦ (ρ : ℂ))) (ket o) with hf
  have hf0 : ‖WithLp.toLp 2 (WithLp.ofLp f)‖ ≠ 0 := norm_ne_zero_iff.2 fun h0 ↦
    hD.ne_zero ((WithLp.toLp_eq_zero 2).1 h0)
  have hr0 : ((‖WithLp.toLp 2 (WithLp.ofLp f)‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (inv_ne_zero hf0)
  refine ⟨_, ((‖WithLp.toLp 2 (WithLp.ofLp f)‖⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (WithLp.ofLp f), ?_,
    hgap.mono ?_, ?_, fun χ hχ hχ1 A ↦ ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hf0]
  · have h1 : 2 * Real.exp 1 * (v / ρ) * d ≤ Δ / (k + 1) := by
      rwa [le_div_iff₀ (by positivity)]
    have h2 : Δ * (k / (k + 1)) = Δ - Δ / (k + 1) := by
      field_simp
      ring
    linarith
  · rw [hspan, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 hr0)]
  · rw [hspan, Submodule.mem_span_singleton] at hχ
    obtain ⟨r, rfl⟩ := hχ
    have hcard : ∀ e, (Finset.univ.filter fun e' ↦ ∃ i, e ∈ S i ∧ e' ∈ S i).card ≤ k * d := by
      intro e
      calc _ ≤ ((Finset.univ.filter fun i ↦ e ∈ S i).biUnion S).card :=
            Finset.card_le_card fun e' he' ↦ by
              obtain ⟨i, h1, h2⟩ := (Finset.mem_filter.1 he').2
              exact Finset.mem_biUnion.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, h1⟩, h2⟩
        _ ≤ (Finset.univ.filter fun i ↦ e ∈ S i).card * k :=
            Finset.card_biUnion_le_card_mul _ _ _ fun i _ ↦ h.card_support_le i
        _ ≤ d * k := Nat.mul_le_mul_right k (h.card_terms_le e)
        _ = k * d := mul_comm _ _
    have hρD : ρ * ((k * d : ℕ) : ℝ) ≤ 1 / 2 := by
      push_cast
      linarith
    obtain ⟨h1, h2⟩ := hwi.regionEntropy_le_boundary hcard hρ0 hρ (by linarith) hc A hχ1
      (r := r) fun x ↦ rfl
    refine ⟨h1, h2.trans ?_⟩
    gcongr ?_ * _
    rw [div_le_div_iff₀ (mul_pos hk (by linarith)) hk]
    have h3 : 0 ≤ 2 * ρ * k * (1 - 2 * (ρ * ((k * d : ℕ) : ℝ))) :=
      mul_nonneg (by positivity) (by linarith)
    linarith

end ProductVacuum

end LGT

end
