/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.FunctionalCalculus.CfcConjugation
import QICLean.Entropy.Relative.KleinInequality
import QICLean.ManyBody.Entropy.RegionEntropy
import QICLean.Spectral.Filter.PositiveReplacement
import QICLean.ManyBody.Hamiltonian.GroundSpace

/-!
# The entropy of one site in a ground state, from its on-site energy

Let `χ` be a ground state of `H = ∑ i, h i` on finitely many sites. Let the on-site term of a site
`x` be a function `f ≥ 0` of its state, with `f o = 0`, and let `k` be the sum of the norms of the
other terms that act on `x`. Then

`⟨f⟩ ≤ 2 k` (`LGT.SiteEntropy.sum_mul_norm_sq_le`),

because `x` can be moved to the state `o`, whatever its state, without changing the terms that do
not act on `x`. The Gibbs inequality turns this into a bound of the entropy of the site,

`S(x) ≤ 2 β k + log ∑ a, exp (-β f a)` (`LGT.SiteEntropy.regionEntropy_singleton_le`).

Neither a gap nor the number of states of the site enters: for an on-site energy that grows, the
sum over the states is bounded uniformly in a cutoff. For a rotor with `f l = (g²/2) l²` it is a
theta function.

The statements mention no gauge theory. They belong in QICLean and are stated here while their form
is unsettled.

## Main definitions

* `LGT.SiteEntropy.moveSite` — the operator that moves a site from the state `a` to the state `o`.

## Main results

* `LGT.SiteEntropy.vonNeumannEntropy_le_sum_add_log` — the Gibbs inequality for a diagonal energy.
* `LGT.SiteEntropy.sum_mul_norm_sq_le` — the on-site energy of a site in a ground state.
* `LGT.SiteEntropy.regionEntropy_singleton_le` — **the entropy of a site in a ground state**.
-/

open Matrix ManyBody
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace SiteEntropy

/-! ### The Gibbs inequality -/

/-- **The Gibbs inequality for a diagonal energy**: the entropy of a density matrix `ρ` is at most
`∑ i, ρ_ii f_i + log ∑ i, exp (-f_i)`. -/
theorem vonNeumannEntropy_le_sum_add_log {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (f : n → ℝ) :
    vonNeumannEntropy ρ hρ.isHermitian ≤
      ∑ i, (ρ i i).re * f i + Real.log (∑ i, Real.exp (-f i)) := by
  classical
  have hne : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Matrix.trace] at htr
  set Z : ℝ := ∑ i, Real.exp (-f i) with hZ
  have hZ0 : 0 < Z := Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty
  set d : n → ℝ := fun i ↦ Real.exp (-f i) / Z with hd
  have hd0 : ∀ i, 0 < d i := fun i ↦ div_pos (Real.exp_pos _) hZ0
  set σ : Matrix n n ℂ := diagonal fun i ↦ (d i : ℂ) with hσ
  have hσp : σ.PosSemidef := posSemidef_diagonal_iff.2 fun i ↦ by
    exact_mod_cast (hd0 i).le
  have hσt : σ.trace = 1 := by
    rw [hσ, trace_diagonal, ← Complex.ofReal_sum, ← Finset.sum_div, div_self hZ0.ne',
      Complex.ofReal_one]
  have hσu : IsUnit σ.det := by
    rw [hσ, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ by exact_mod_cast (hd0 i).ne'
  have h1 := quantumRelativeEntropy_nonneg hρ htr hσp hσt hσu
  rw [quantumRelativeEntropy_eq_trace_mul_log_sub] at h1
  have h2 := vonNeumannEntropy_eq_neg_trace_mul_log hρ.isHermitian
  have hlog : CFC.log σ = diagonal fun i ↦ (Real.log (d i) : ℂ) := by
    rw [CFC.log, hσ]
    exact cfc_diagonal d Real.log
  have h3 : (trace (ρ * CFC.log σ)).re = -∑ i, (ρ i i).re * f i - Real.log Z := by
    have h4 : ∑ i, (ρ i i).re = 1 := by
      have := congrArg Complex.re htr
      simpa [Matrix.trace] using this
    rw [hlog, Matrix.trace, Complex.re_sum]
    have h5 : ∀ i, (Matrix.diag (ρ * diagonal fun i ↦ (Real.log (d i) : ℂ)) i).re =
        -((ρ i i).re * f i) - (ρ i i).re * Real.log Z := fun i ↦ by
      rw [Matrix.diag_apply, mul_diagonal, Complex.re_mul_ofReal, hd,
        Real.log_div (Real.exp_pos _).ne' hZ0.ne', Real.log_exp]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ h5 i, Finset.sum_sub_distrib, ← Finset.sum_mul, h4,
      Finset.sum_neg_distrib, one_mul]
  rw [h3] at h1
  linarith

/-! ### Moving a site to a fixed state -/

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {x : V}

/-- The operator that moves the site `x` from the state `a` to the state `o`. -/
def moveSite (x : V) (o a : X x) : Matrix (Config X) (Config X) ℂ :=
  Matrix.of fun σ τ ↦ if σ x = o ∧ τ = Function.update σ x a then 1 else 0

theorem moveSite_mulVec (o a : X x) (χ : Config X → ℂ) (σ : Config X) :
    (moveSite x o a *ᵥ χ) σ = if σ x = o then χ (Function.update σ x a) else 0 := by
  by_cases h : σ x = o <;> simp [moveSite, mulVec, dotProduct, h]

theorem moveSite_mem (o a : X x) : moveSite x o a ∈ supportedOperators X {x} := by
  refine mem_supportedOperators_iff.2 ⟨fun σ τ ⟨v, hv, hne⟩ ↦ ?_, fun σ τ σ' τ' h1 h2 h3 h4 ↦ ?_⟩
  · have hvx : v ≠ x := by simpa using hv
    rw [moveSite, of_apply, ite_eq_right]
    rintro ⟨-, rfl⟩
    exact hne (by rw [Function.update_of_ne hvx])
  · have e1 := h1 x (Finset.mem_singleton_self x)
    have e2 := h2 x (Finset.mem_singleton_self x)
    simp only [moveSite, of_apply]
    congr 1
    rw [eq_iff_iff, e1]
    refine and_congr_right fun _ ↦ ?_
    rw [Function.eq_update_iff, Function.eq_update_iff, e2]
    refine and_congr_right fun _ ↦ ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
    · exact (h4 v (by simpa using hv)).symm
    · exact (h3 v (by simpa using hv)).symm

/-- The moved states have total weight one. -/
theorem sum_conjTranspose_moveSite_mul (o : X x) :
    ∑ a, (moveSite x o a)ᴴ * moveSite x o a = 1 := by
  ext σ τ
  rw [Matrix.sum_apply]
  have h : ∀ a, ((moveSite x o a)ᴴ * moveSite x o a) σ τ =
      if a = σ x then (if σ = τ then 1 else 0) else 0 := fun a ↦ by
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, moveSite, of_apply, apply_ite star, star_one, star_zero,
      ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (Function.update σ x o)]
    · simp only [Function.update_self, Function.update_idem, true_and]
      by_cases ha : a = σ x
      · subst ha
        simp [eq_comm]
      · rw [ite_eq_right (c := a = σ x) ha, ite_eq_right]
        exact fun h ↦ ha (by have := congrFun h x; simpa using this.symm)
    · intro κ _ hκ
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      refine hκ ?_
      rw [h2, Function.update_idem, ← h1, Function.update_eq_self]
    · simp
  rw [Finset.sum_congr rfl fun a _ ↦ h a]
  simp [Matrix.one_apply]

/-! ### The on-site energy of a ground state -/

variable {ι : Type*} [Fintype ι] {h : ι → Matrix (Config X) (Config X) ℂ} {S : ι → Finset V}
  {χ : EuclideanSpace ℂ (Config X)} {E₀ : ℝ}

/-- The expectation of `A`, as a real number. -/
def expect (χ : EuclideanSpace ℂ (Config X)) (A : Matrix (Config X) (Config X) ℂ) : ℝ :=
  (star (WithLp.ofLp χ) ⬝ᵥ A *ᵥ WithLp.ofLp χ).re

omit [∀ v, DecidableEq (X v)] in
theorem expect_sum {κ : Type*} (s : Finset κ) (A : κ → Matrix (Config X) (Config X) ℂ) :
    expect χ (∑ i ∈ s, A i) = ∑ i ∈ s, expect χ (A i) := by
  simp only [expect, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]

theorem abs_expect_le (hχ : ‖χ‖ = 1) (A : Matrix (Config X) (Config X) ℂ) :
    |expect χ A| ≤ ‖A‖ :=
  (Complex.abs_re_le_norm _).trans (SpectralFilter.norm_star_dotProduct_mulVec_le hχ A)

theorem expect_diagonal (f : Config X → ℝ) :
    expect χ (diagonal fun σ ↦ (f σ : ℂ)) = ∑ σ, ‖χ σ‖ ^ 2 * f σ := by
  rw [expect, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_left_comm, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

/-- **The on-site energy of a site in a ground state.** Let `χ` be a unit vector of energy `E₀` for
`∑ i, h i ≥ E₀`. Let `h i₀` be a function `f` of the state of the site `x` that vanishes at `o`, and
let the norms of the other terms that act on `x` sum to at most `k`. Then the expectation of `f` is
at most `2 k`. -/
theorem sum_mul_norm_sq_le [DecidableEq ι]
    (hsupp : ∀ i, h i ∈ supportedOperators X (S i)) (hχ : ‖χ‖ = 1)
    (heig : toEuclideanLin (∑ i, h i) χ = (E₀ : ℂ) • χ)
    (hpos : ((∑ i, h i) - (E₀ : ℂ) • 1).PosSemidef) {o : X x} {f : X x → ℝ} (hf0 : f o = 0)
    {i₀ : ι} (hi₀ : h i₀ = diagonal fun σ ↦ (f (σ x) : ℂ)) {k : ℝ}
    (hk : ∑ i with x ∈ S i ∧ i ≠ i₀, ‖h i‖ ≤ k) :
    ∑ σ, ‖χ σ‖ ^ 2 * f (σ x) ≤ 2 * k := by
  classical
  -- the state in which the site `x` is moved to `o`
  let Φ : Matrix (Config X) (Config X) ℂ → Matrix (Config X) (Config X) ℂ := fun A ↦
    ∑ a, (moveSite x o a)ᴴ * A * moveSite x o a
  have hΦsum : Φ (∑ i, h i) = ∑ i, Φ (h i) := by
    simp only [Φ, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  have hΦone : Φ 1 = 1 := by
    simpa only [Φ, Matrix.mul_one] using sum_conjTranspose_moveSite_mul (X := X) o
  have hconj : ∀ (a : X x) (A : Matrix (Config X) (Config X) ℂ),
      expect χ ((moveSite x o a)ᴴ * A * moveSite x o a) =
        (star (moveSite x o a *ᵥ WithLp.ofLp χ) ⬝ᵥ A *ᵥ (moveSite x o a *ᵥ WithLp.ofLp χ)).re :=
    fun a A ↦ by
      rw [expect, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.star_mulVec,
        Matrix.dotProduct_mulVec _ (moveSite x o a)ᴴ]
  -- the moved state has energy at least `E₀`
  have h1 : E₀ ≤ expect χ (Φ (∑ i, h i)) := by
    have h2 : 0 ≤ expect χ (Φ ((∑ i, h i) - (E₀ : ℂ) • 1)) := by
      rw [show Φ ((∑ i, h i) - (E₀ : ℂ) • 1) = ∑ a, (moveSite x o a)ᴴ *
        ((∑ i, h i) - (E₀ : ℂ) • 1) * moveSite x o a from rfl, expect_sum]
      refine Finset.sum_nonneg fun a _ ↦ ?_
      rw [hconj]
      exact hpos.re_dotProduct_nonneg _
    have h3 : Φ ((∑ i, h i) - (E₀ : ℂ) • 1) = Φ (∑ i, h i) - (E₀ : ℂ) • 1 := by
      conv_rhs => rw [← hΦone]
      simp only [Φ, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib, Matrix.mul_smul,
        Matrix.smul_mul, Finset.smul_sum]
    have h4 : expect χ ((E₀ : ℂ) • 1) = E₀ := by
      have := expect_diagonal (χ := χ) fun _ ↦ E₀
      rw [show (diagonal fun _ : Config X ↦ (E₀ : ℂ)) = (E₀ : ℂ) • 1 by
        rw [Matrix.smul_one_eq_diagonal], ← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq, hχ] at this
      simpa using this
    have h5 : expect χ (Φ (∑ i, h i) - (E₀ : ℂ) • 1) = expect χ (Φ (∑ i, h i)) - E₀ := by
      conv_rhs => rw [← h4]
      simp only [expect, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    rw [h3, h5] at h2
    linarith
  have h2 : expect χ (∑ i, h i) = E₀ := by
    have h3 := congrArg WithLp.ofLp heig
    simp only [toLpLin_apply, WithLp.ofLp_smul] at h3
    rw [expect, h3, dotProduct_smul]
    have h4 := EuclideanSpace.inner_eq_star_dotProduct χ χ
    rw [inner_self_eq_norm_sq_to_K, hχ, dotProduct_comm] at h4
    rw [← h4]
    simp
  -- term by term
  have hoff : ∀ i, x ∉ S i → Φ (h i) = h i := fun i hi ↦ by
    have hc : ∀ a, h i * moveSite x o a = moveSite x o a * h i := fun a ↦
      commute_of_mem_supportedOperators_of_disjoint (hsupp i) (moveSite_mem o a)
        (Finset.disjoint_singleton_right.2 hi)
    calc Φ (h i) = ∑ a, (moveSite x o a)ᴴ * moveSite x o a * h i :=
          Finset.sum_congr rfl fun a _ ↦ by rw [Matrix.mul_assoc, hc, Matrix.mul_assoc]
      _ = h i := by rw [← Finset.sum_mul, sum_conjTranspose_moveSite_mul, Matrix.one_mul]
  have hon : Φ (h i₀) = 0 := Finset.sum_eq_zero fun a _ ↦ by
    have h3 : h i₀ * moveSite x o a = 0 := by
      ext σ τ
      rw [hi₀, diagonal_mul, moveSite, of_apply]
      by_cases hσ : σ x = o
      · rw [hσ, hf0]
        simp
      · simp [hσ]
    rw [Matrix.mul_assoc, h3, Matrix.mul_zero]
  have hcross : ∀ i, expect χ (Φ (h i)) ≤ ‖h i‖ := fun i ↦ by
    rw [show Φ (h i) = ∑ a, (moveSite x o a)ᴴ * h i * moveSite x o a from rfl, expect_sum]
    have h3 : ∑ a, ‖WithLp.toLp 2 (moveSite x o a *ᵥ WithLp.ofLp χ)‖ ^ 2 = 1 := by
      have h4 : ∑ a, expect χ ((moveSite x o a)ᴴ * 1 * moveSite x o a) = 1 := by
        rw [← expect_sum, show ∑ a, (moveSite x o a)ᴴ * 1 * moveSite x o a = Φ 1 from rfl, hΦone]
        have := expect_diagonal (χ := χ) fun _ ↦ 1
        simpa [← EuclideanSpace.norm_sq_eq, hχ] using this
      rw [← h4]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hconj, Matrix.one_mulVec, ← inner_self_eq_norm_sq (𝕜 := ℂ),
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    calc _ ≤ ∑ a, ‖h i‖ * ‖WithLp.toLp 2 (moveSite x o a *ᵥ WithLp.ofLp χ)‖ ^ 2 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [hconj]
          set v := WithLp.toLp 2 (moveSite x o a *ᵥ WithLp.ofLp χ) with hv
          have h5 : star (moveSite x o a *ᵥ WithLp.ofLp χ) ⬝ᵥ
              h i *ᵥ (moveSite x o a *ᵥ WithLp.ofLp χ) = ⟪v, toEuclideanLin (h i) v⟫_ℂ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
            rfl
          rw [h5]
          calc _ ≤ ‖⟪v, toEuclideanLin (h i) v⟫_ℂ‖ := Complex.re_le_norm _
            _ ≤ ‖v‖ * ‖toEuclideanLin (h i) v‖ := norm_inner_le_norm _ _
            _ ≤ ‖v‖ * (‖h i‖ * ‖v‖) := by
              gcongr
              exact Matrix.l2_opNorm_mulVec (h i) v
            _ = _ := by ring
      _ = ‖h i‖ := by rw [← Finset.mul_sum, h3, mul_one]
  -- the difference of the energies
  rw [hΦsum, expect_sum] at h1
  rw [expect_sum] at h2
  have h3 : ∑ i, (expect χ (Φ (h i)) - expect χ (h i)) ≤
      ∑ i, ((if x ∈ S i ∧ i ≠ i₀ then 2 * ‖h i‖ else 0) -
        if i = i₀ then expect χ (h i₀) else 0) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i = i₀
    · subst hi
      rw [hon]
      simp [expect]
    · by_cases hx : x ∈ S i
      · have h4 := hcross i
        have h5 := (abs_le.1 (abs_expect_le hχ (h i))).1
        simp only [hx, hi, ne_eq, not_false_eq_true, and_self, ite_true, ite_false]
        linarith
      · rw [hoff i hx]
        simp [hx, hi]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h2, ← Finset.sum_filter, ← Finset.mul_sum,
    Finset.sum_ite_eq' Finset.univ i₀, ite_eq_left (Finset.mem_univ _), hi₀,
    expect_diagonal (fun σ ↦ f (σ x))] at h3
  linarith

/-- **The entropy of a site from its mean energy**: `S(x) ≤ β ⟨f⟩ + log ∑ a, exp (-β f a)` for
every function `f` of the state of the site. -/
theorem regionEntropy_singleton_le_mean {χ : EuclideanSpace ℂ (Config X)} (hχ : ‖χ‖ = 1)
    (f : X x → ℝ) (β : ℝ) : regionEntropy χ {x} ≤
      β * ∑ σ, ‖χ σ‖ ^ 2 * f (σ x) + Real.log (∑ a, Real.exp (-(β * f a))) := by
  classical
  let x' : {v // v ∈ ({x} : Finset V)} := ⟨x, Finset.mem_singleton_self x⟩
  have h2 := vonNeumannEntropy_le_sum_add_log (regionState_posSemidef {x} χ)
    (trace_regionState_eq_one hχ) fun b ↦ β * f (b x')
  have h3 : ∑ b, (regionState χ {x} b b).re * (β * f (b x')) =
      β * ∑ σ, ‖χ σ‖ ^ 2 * f (σ x) := by
    rw [← (cutEquiv X {x}).symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [regionState, regionMatrix_apply, Complex.re_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      Complex.ofReal_re, cutEquiv_symm_apply_mem _ _ (Finset.mem_singleton_self x)]
    ring
  have h4 : ∑ b : RegionConfig X {x}, Real.exp (-(β * f (b x'))) =
      ∑ a, Real.exp (-(β * f a)) := by
    let e : RegionConfig X {x} ≃ X x :=
      { toFun b := b x'
        invFun a v := (Finset.mem_singleton.1 v.property).symm ▸ a
        left_inv b := by
          funext ⟨v, hv⟩
          obtain rfl := Finset.mem_singleton.1 hv
          rfl
        right_inv a := rfl }
    exact e.sum_comp fun a ↦ Real.exp (-(β * f a))
  rwa [h3, h4] at h2

/-- **The entropy of a site in a ground state** is bounded by the norms of the interaction terms
that act on it and by the partition function of its on-site energy: under the hypotheses of
`sum_mul_norm_sq_le`, for every `β ≥ 0`, `S(x) ≤ 2 β k + log ∑ a, exp (-β f a)`. Neither the number
of states of the site nor a gap enters. -/
theorem regionEntropy_singleton_le [DecidableEq ι]
    (hsupp : ∀ i, h i ∈ supportedOperators X (S i)) (hχ : ‖χ‖ = 1)
    (heig : toEuclideanLin (∑ i, h i) χ = (E₀ : ℂ) • χ)
    (hpos : ((∑ i, h i) - (E₀ : ℂ) • 1).PosSemidef) {o : X x} {f : X x → ℝ} (hf0 : f o = 0)
    {i₀ : ι} (hi₀ : h i₀ = diagonal fun σ ↦ (f (σ x) : ℂ)) {k : ℝ}
    (hk : ∑ i with x ∈ S i ∧ i ≠ i₀, ‖h i‖ ≤ k) {β : ℝ} (hβ : 0 ≤ β) :
    regionEntropy χ {x} ≤ 2 * β * k + Real.log (∑ a, Real.exp (-(β * f a))) := by
  classical
  have h1 := sum_mul_norm_sq_le hsupp hχ heig hpos hf0 hi₀ hk
  refine (regionEntropy_singleton_le_mean hχ f β).trans ?_
  have := mul_le_mul_of_nonneg_left h1 hβ
  linarith

end SiteEntropy

end LGT

end
