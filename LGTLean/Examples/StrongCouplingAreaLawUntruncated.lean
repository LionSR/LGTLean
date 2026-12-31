/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureFlux.StrongCouplingAreaLaw
import LGTLean.Examples.ZNLimitEvolution
import LGTLean.Net.GroundVectorExistence
import LGTLean.Net.GroundVectorLimit
import QICLean.Analysis.TraceNorm.SubmatrixTraceNorm

/-!
# The entanglement area law of compact QED without a flux cutoff

The bound of `LGTLean/Models/PureFlux/StrongCouplingAreaLaw.lean` for compact QED with the fluxes cut off
at `|l_e| ≤ M` does not depend on `M`. Here the cutoff is removed. The Kogut–Susskind Hamiltonian
acts on the finitely supported wave functions of the integer fluxes, and its ground vector `Ω` is a
unit vector of `ℓ²(ℤ^E)`, an eigenvector of the closure of the Hamiltonian
(`ManyBody.IsGroundVector`). For a set `A` of links `Ω` is an operator between the square-summable
functions of the fluxes of `A` and those of the fluxes outside, with infinitely many singular values
in general. The theorem bounds their sum, by a bound for all finite sections of this operator:

`Σ_i s_i(Ω) ≤ exp((2 ρ / k) |∂A|)`,

with `∂A` the links of `A` that share a plaquette with a link outside `A`. The Rényi entropy of
order `1/2` of the regional state is `2 log Σ_i s_i(Ω)`, and it bounds the von Neumann entropy. For
the entropy itself the statement is made for the restrictions of `Ω` to the fluxes `|l_e| ≤ M`,
normalized: the limit superior as `M → ∞` is at most `(4 ρ / k) |∂A|`. The constants do not depend
on the size or the dimension of the lattice.

**Scope restriction (strong coupling, fixed lattice spacing):** `g` is larger than an explicit
constant. The entropy of a density operator on an infinite-dimensional space is not defined here.
See `docs/paper-gaps/area_law_strong_coupling.tex` and `docs/conjectures/area_law_2d.md`.

## Main definitions

* `LGT.StrongCoupling.restrictVector` — the restriction of a vector to the fluxes in a finite set.

## Main results

* `LGT.StrongCoupling.cutNorm_restrictVector_le_of_tendsto` — a bound for the sum of the Schmidt
  coefficients passes to a limit.
* `LGT.StrongCoupling.exists_groundVector_hamiltonianKS` — the ground vector exists.
* `LGT.StrongCoupling.cutNorm_groundVector_hamiltonianKS_le`,
  `LGT.StrongCoupling.eventually_regionEntropy_hamiltonianKS_le` — the area law.
-/

open ManyBody LGT.ZNLimit LGT.AbelianFlux LGT.PureFlux LGT.Compression Real Filter Topology
open LGT.ProductVacuum (L1 cutNorm cutMatrix cutSeminorm)
open scoped Matrix InnerProductSpace lp

noncomputable section

namespace LGT

namespace StrongCoupling

variable {E F : Type*} [Fintype E] [DecidableEq E] [DecidableEq F] {A : Finset E}

/-! ### Finite sections -/

variable (E) in
/-- The configurations with fluxes in `K` among all configurations. -/
def windowEmb (K : Finset F) : Config (fun _ : E ↦ K) ↪ (E → F) :=
  ⟨fun y e ↦ y e, fun _ _ h ↦ funext fun e ↦ Subtype.ext (congrFun h e)⟩

/-- **The restriction of a vector to the configurations with fluxes in `K`.** -/
def restrictVector (K : Finset F) : ℓ²(E → F, ℂ) →ₗ[ℂ] L1 (Config fun _ : E ↦ K) where
  toFun Ω := WithLp.toLp 1 fun y ↦ Ω (windowEmb E K y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype E] [DecidableEq E] [DecidableEq F] in
theorem restrictVector_apply (K : Finset F) (Ω : ℓ²(E → F, ℂ)) (y : Config fun _ : E ↦ K) :
    restrictVector K Ω y = Ω (windowEmb E K y) := rfl

/-- The restriction to fewer fluxes does not increase the sum of the Schmidt coefficients. -/
theorem cutNorm_restrictVector_finiteL2_le {K K' : Finset F} (hK : K ⊆ K')
    (χ : Config (fun _ : E ↦ K') → ℂ) :
    cutNorm A (restrictVector K (finiteL2 (windowEmb E K') χ)) ≤ cutNorm A (WithLp.toLp 1 χ) := by
  have h : cutMatrix A (restrictVector K (finiteL2 (windowEmb E K') χ)) =
      (cutMatrix A (WithLp.toLp 1 χ)).submatrix (fun a e ↦ ⟨a e, hK (a e).property⟩)
        fun a e ↦ ⟨a e, hK (a e).property⟩ := by
    ext a b
    rw [Matrix.submatrix_apply, cutMatrix, cutMatrix, Matrix.of_apply, Matrix.of_apply,
      restrictVector_apply]
    refine Eq.trans ?_ (finiteL2_apply (windowEmb E K') χ _)
    refine congrArg (fun x ↦ (finiteL2 (windowEmb E K') χ : ℓ²(E → F, ℂ)) x) (funext fun e ↦ ?_)
    change ((cutEquiv (fun _ : E ↦ K) A).symm (a, b) e : F) =
      ((cutEquiv (fun _ : E ↦ K') A).symm (fun e ↦ ⟨a e, hK (a e).property⟩,
        fun e ↦ ⟨b e, hK (b e).property⟩) e : F)
    by_cases he : e ∈ A <;> simp [he]
  rw [cutNorm, h]
  refine Matrix.traceNorm_submatrix_le_of_injective _ _ _ ?_ ?_ <;>
  · intro a a' haa
    funext e
    have := congrArg Subtype.val (congrFun haa e)
    exact Subtype.ext this

/-- **A bound for the sum of the Schmidt coefficients passes to a limit.** Let unit vectors `χ_i` of
finitely many fluxes approach the unit vector `Ω`, up to phases, and let the sum of the Schmidt
coefficients of `χ_i` be at most `C`. Then it is at most `C` for every finite section of `Ω`. -/
theorem cutNorm_restrictVector_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {Ω : ℓ²(E → F, ℂ)} (hΩ : ‖Ω‖ = 1) {K : ι → Finset F}
    {χ : ∀ i, Config (fun _ : E ↦ K i) → ℂ} (hχ : ∀ i, ‖WithLp.toLp 2 (χ i)‖ = 1)
    (h : Tendsto (fun i ↦ ‖⟪Ω, finiteL2 (windowEmb E (K i)) (χ i)⟫_ℂ‖ ^ 2) l (𝓝 1)) {C : ℝ}
    (hC : ∀ i, cutNorm A (WithLp.toLp 1 (χ i)) ≤ C) {K₀ : Finset F} (hK : ∀ᶠ i in l, K₀ ⊆ K i) :
    cutNorm A (restrictVector K₀ Ω) ≤ C := by
  set v : ι → ℓ²(E → F, ℂ) := fun i ↦ finiteL2 (windowEmb E (K i)) (χ i) with hv
  have hv1 : ∀ i, ‖v i‖ = 1 := fun i ↦ (norm_finiteL2 _ _).trans (hχ i)
  set z : ι → ℂ := fun i ↦ ⟪Ω, v i⟫_ℂ with hz
  set r : ι → ℓ²(E → F, ℂ) := fun i ↦ v i - z i • Ω with hr
  -- The distance from the multiples of `Ω` tends to zero.
  have hr0 : Tendsto (fun i ↦ ‖r i‖) l (𝓝 0) := by
    have h2 : Tendsto (fun i ↦ √(1 - ‖z i‖ ^ 2)) l (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp (h.const_sub 1)
    refine h2.congr fun i ↦ ?_
    rw [← norm_sub_inner_smul_sq hΩ (hv1 i), Real.sqrt_sq (norm_nonneg _)]
  have hN : Continuous (cutSeminorm (fun _ : E ↦ K₀) A) := ProductVacuum.continuous_seminorm _
  have hr1 : Tendsto (fun i ↦ cutSeminorm (fun _ : E ↦ K₀) A (restrictVector K₀ (r i))) l
      (𝓝 0) := by
    have h3 : Tendsto (fun i ↦ restrictVector K₀ (r i)) l (𝓝 0) := by
      have h4 : Tendsto (fun i ↦ WithLp.ofLp (restrictVector K₀ (r i))) l (𝓝 0) := by
        rw [tendsto_pi_nhds]
        intro y
        refine squeeze_zero_norm (fun i ↦ ?_) hr0
        exact lp.norm_apply_le_norm two_ne_zero (r i) _
      exact ((PiLp.continuous_toLp 1 _).tendsto _).comp h4
    have h5 := (hN.tendsto 0).comp h3
    rw [map_zero] at h5
    exact h5
  have hz1 : Tendsto (fun i ↦ ‖z i‖) l (𝓝 1) := by
    have h2 := (Real.continuous_sqrt.tendsto _).comp h
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h2
  have h5 : ∀ᶠ i in l, ‖z i‖ * cutNorm A (restrictVector K₀ Ω) ≤
      C + cutSeminorm (fun _ : E ↦ K₀) A (restrictVector K₀ (r i)) := by
    filter_upwards [hK] with i hi
    have h6 : z i • restrictVector K₀ Ω = restrictVector K₀ (v i) - restrictVector K₀ (r i) := by
      rw [← map_smul, ← map_sub, hr, sub_sub_cancel]
    calc _ = cutSeminorm (fun _ : E ↦ K₀) A (z i • restrictVector K₀ Ω) := by
          rw [map_smul_eq_mul]
          rfl
      _ ≤ cutSeminorm (fun _ : E ↦ K₀) A (restrictVector K₀ (v i)) +
          cutSeminorm (fun _ : E ↦ K₀) A (restrictVector K₀ (r i)) := by
          rw [h6]
          exact map_sub_le_add _ _ _
      _ ≤ _ := by
          gcongr
          exact (cutNorm_restrictVector_finiteL2_le hi (χ i)).trans (hC i)
  have h7 := le_of_tendsto_of_tendsto (hz1.mul_const _) (hr1.const_add C) h5
  simpa using h7

/-- The operator inequality of a gapped unique ground state, `H ≥ E₀ + δ (1 - |Ω⟩⟨Ω|)`, as an
inequality of quadratic forms. -/
theorem le_re_dotProduct_of_isGapped {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    {E₀ δ : ℝ} {ψ : EuclideanSpace ℂ n} (hH : H.IsHermitian) (hψ : ‖ψ‖ = 1)
    (hgap : IsGapped H E₀ δ) (hspan : groundSpace H E₀ = Submodule.span ℂ {ψ}) (φ : n → ℂ) :
    E₀ * ‖WithLp.toLp 2 φ‖ ^ 2 +
        δ * (‖WithLp.toLp 2 φ‖ ^ 2 - ‖star (WithLp.ofLp ψ) ⬝ᵥ φ‖ ^ 2) ≤
      (star φ ⬝ᵥ (H *ᵥ φ)).re := by
  have key := (hgap.posSemidef_sub_smul_one hH hψ hspan).re_dotProduct_nonneg φ
  have h2 : star φ ⬝ᵥ φ = ((‖WithLp.toLp 2 φ‖ ^ 2 : ℝ) : ℂ) := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 φ)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    simpa using h
  have h3 : star φ ⬝ᵥ (Matrix.vecMulVec (fun x ↦ ψ x) (star fun x ↦ ψ x) *ᵥ φ) =
      ((‖star (WithLp.ofLp ψ) ⬝ᵥ φ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.vecMulVec_mulVec, dotProduct_smul]
    have h4 : star φ ⬝ᵥ (fun x ↦ ψ x) = star (star (WithLp.ofLp ψ) ⬝ᵥ φ) := by
      rw [← Matrix.star_dotProduct_star, star_star, dotProduct_comm]
    rw [h4, op_smul_eq_smul, smul_eq_mul, mul_comm]
    change (starRingEnd ℂ) _ * _ = _
    rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_sub, dotProduct_smul,
    dotProduct_smul, dotProduct_sub, h2, h3, smul_eq_mul, smul_eq_mul, ← Complex.ofReal_sub,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul] at key
  simp only [RCLike.re_to_complex, Complex.sub_re, Complex.ofReal_re] at key
  linarith

omit [DecidableEq F] in
/-- The Rényi entropy of order `1/2` bounds the sum of the Schmidt coefficients. -/
theorem cutNorm_le_exp_of_renyiEntropy_le {X : E → Type*} [∀ e, Fintype (X e)]
    [∀ e, DecidableEq (X e)] (χ : EuclideanSpace ℂ (Config X)) {c : ℝ}
    (h : renyiEntropy (regionState χ A) (regionState_isHermitian A χ) (1 / 2) ≤ 2 * c) :
    cutNorm A (WithLp.toLp 1 (WithLp.ofLp χ)) ≤ exp c := by
  rw [ProductVacuum.renyiEntropy_half_eq _ _ (ProductVacuum.regionState_eq_cutMatrix χ)] at h
  rcases (show 0 ≤ cutNorm A (WithLp.toLp 1 (WithLp.ofLp χ)) from
    apply_nonneg (cutSeminorm X A) _).eq_or_lt with h0 | h0
  · rw [← h0]
    exact (exp_pos _).le
  · rw [← Real.log_le_iff_le_exp h0]
    exact le_of_mul_le_mul_left h two_pos

omit [DecidableEq F] in
/-- The entropy of a normalized vector in terms of the sum of the Schmidt coefficients. -/
theorem regionEntropy_normalize_le {X : E → Type*} [∀ e, Fintype (X e)]
    [∀ e, DecidableEq (X e)] {f : L1 (Config X)} {n c : ℝ}
    (hn : n = ‖WithLp.toLp 2 (WithLp.ofLp f)‖)
    (hpos : 0 < n) (hn1 : n ≤ 1) (hc : 0 ≤ c) (h : cutNorm A f ≤ exp c) :
    regionEntropy (((n⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (WithLp.ofLp f)) A ≤ 2 * c + -2 * log n := by
  set χ : EuclideanSpace ℂ (Config X) := ((n⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (WithLp.ofLp f) with hχ
  have hχ1 : ‖χ‖ = 1 := by
    rw [hχ, norm_smul, Complex.norm_real, norm_inv, Real.norm_of_nonneg hpos.le, ← hn,
      inv_mul_cancel₀ hpos.ne']
  have h3 := ProductVacuum.vonNeumannEntropy_le_two_mul_log_traceNorm _
    (regionState_isHermitian A χ) (ProductVacuum.regionState_eq_cutMatrix χ)
    (trace_regionState_eq_one hχ1)
  have h4 : cutNorm A (WithLp.toLp 1 (WithLp.ofLp χ)) = n⁻¹ * cutNorm A f := by
    have h5 : (WithLp.toLp 1 (WithLp.ofLp χ) : L1 (Config X)) = ((n⁻¹ : ℝ) : ℂ) • f := rfl
    rw [h5, ProductVacuum.cutNorm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h6 : Real.log (cutNorm A (WithLp.toLp 1 (WithLp.ofLp χ))) ≤ c - Real.log n := by
    rw [h4]
    rcases (show 0 ≤ cutNorm A f from apply_nonneg (cutSeminorm X A) f).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, Real.log_zero]
      have h8 := Real.log_nonpos hpos.le hn1
      linarith
    · rw [Real.log_mul (inv_ne_zero hpos.ne') h0.ne', Real.log_inv]
      have h7 := (Real.log_le_iff_le_exp h0).2 h
      linarith
  refine h3.trans ?_
  change 2 * Real.log (cutNorm A (WithLp.toLp 1 (WithLp.ofLp χ))) ≤ _
  linarith

/-! ### Compact QED -/

variable {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P] (Λ : Lattice V E)
  (plaq : P → Σ x : V, Λ.Path x x) {g : ℝ}

/-- **The ground vector of compact QED exists**, on every finite lattice and at every coupling
`g ≠ 0`, without a cutoff. -/
theorem exists_groundVector_hamiltonianKS (hg : g ≠ 0) :
    ∃ E₀ Ω, IsGroundVector (fluxBasis ℤ E) (hamiltonianKS Λ plaq g) E₀ Ω := by
  rw [hamiltonianKS_eq_hermitianHamiltonian]
  refine (isDiagonalAddTerms _ _ _ Λ plaq _ _).exists_isGroundVector fun a ↦ ?_
  have hg2 : 0 < g ^ 2 / 2 := by positivity
  -- An energy bound restricts the fluxes to a window.
  obtain ⟨M, hM⟩ := exists_nat_ge (a / (g ^ 2 / 2))
  refine (window E M).finite_toSet.subset fun l hl ↦ ?_
  rw [Finset.mem_coe, mem_window]
  intro e
  have h1 : g ^ 2 / 2 * (l e : ℝ) ^ 2 ≤ a :=
    (Finset.single_le_sum (f := fun e ↦ g ^ 2 / 2 * (l e : ℝ) ^ 2) (fun _ _ ↦ by positivity)
      (Finset.mem_univ e)).trans hl
  have h2 : (l e : ℝ) ^ 2 ≤ M := ((le_div_iff₀' hg2).2 h1).trans hM
  have h3 : |l e| ≤ l e ^ 2 := by
    rw [← sq_abs]
    rcases (abs_nonneg (l e)).eq_or_lt with h | h
    · rw [← h]; norm_num
    · nlinarith
  exact h3.trans (by exact_mod_cast h2)

/-- **The area law of compact QED without a flux cutoff.** Let every plaquette have at most `k`
links, let every link lie in at most `d` plaquettes, and let `4 e d (k + 1) ≤ ρ g⁴` with
`0 < ρ < 1` and `2 ρ k d ≤ 1`. For every ground vector `Ω` of the Kogut–Susskind Hamiltonian on
all integer fluxes and every set `A` of links, the sum of the Schmidt coefficients of `Ω` for the
cut along `A` is at most `exp((2 ρ / k) |∂A|)`, with `∂A` the links of `A` that share a plaquette
with a link outside: this holds for the restriction of `Ω` to the fluxes in any finite set `K`. No
constant depends on the lattice. -/
theorem cutNorm_groundVector_hamiltonianKS_le (hg : g ≠ 0) {k d : ℕ} (hk : 1 ≤ k)
    (hplaq : ∀ p, (plaq p).2.links.card ≤ k)
    (hlink : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ < 1) (hstrong : 4 * exp 1 * d * (k + 1) ≤ ρ * g ^ 4) (hρk : 2 * ρ * (k * d) ≤ 1)
    {E₀ : ℝ} {Ω : ℓ²(E → ℤ, ℂ)}
    (hΩ : IsGroundVector (fluxBasis ℤ E) (hamiltonianKS Λ plaq g) E₀ Ω) (A : Finset E)
    (K : Finset ℤ) :
    cutNorm A (restrictVector K Ω) ≤
      exp (2 * ρ / k * (ProductVacuum.termBoundary (fun p ↦ (plaq p).2.links) A).card) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hδ : 0 < g ^ 2 / 2 * (k / (k + 1)) := by positivity
  choose En ψ hψ1 hgap hspan hS using
    hasAreaLaw_hamiltonianKS Λ plaq hg hk hplaq hlink hρ0 hρ hstrong hρk
  have hH : ∀ M : ℕ, (configMatrix (E := E) (Finset.Icc (-(M : ℤ)) M)
      (hamiltonianKS Λ plaq g)).IsHermitian := fun M ↦ by
    ext x y
    rw [Matrix.conjTranspose_apply, configMatrix, Matrix.of_apply, Matrix.of_apply,
      isHermitianKernel_hamiltonianKS Λ plaq g]
    exact star_star _
  have hev : ∀ k : E → ℤ, ∀ᶠ M : ℕ in atTop, k ∈ Set.range
      (windowEmb E (Finset.Icc (-(M : ℤ)) M)) := fun l ↦ by
    filter_upwards [eventually_ge_atTop (Finset.univ.sup fun e ↦ (l e).natAbs)] with M hM
    refine ⟨fun e ↦ ⟨l e, ?_⟩, rfl⟩
    have h1 : (l e).natAbs ≤ M :=
      (Finset.le_sup (f := fun e ↦ (l e).natAbs) (Finset.mem_univ e)).trans hM
    rw [Finset.mem_Icc]
    omega
  have hlim := hΩ.tendsto_norm_inner (l := (atTop : Filter ℕ))
    (χ := fun M ↦ finiteL2 (windowEmb E (Finset.Icc (-(M : ℤ)) M)) (WithLp.ofLp (ψ M)))
    (E := En) (δ := g ^ 2 / 2 * (k / (k + 1))) (fun M ↦ (norm_finiteL2 _ _).trans (hψ1 M))
    (fun M ↦ hΩ.le_truncated_energy (windowEmb E (Finset.Icc (-(M : ℤ)) M)) (hψ1 M)
      (mulVec_eq_of_groundSpace_eq_span (hspan M))) hδ
    (eventually_gap_of_truncation (fun M : ℕ ↦ windowEmb E (Finset.Icc (-(M : ℤ)) M)) hev
      fun M φ ↦ le_re_dotProduct_of_isGapped (hH M) (hψ1 M) (hgap M) (hspan M) φ)
  refine cutNorm_restrictVector_le_of_tendsto (l := (atTop : Filter ℕ)) hΩ.norm_eq_one
    (K := fun M : ℕ ↦ Finset.Icc (-(M : ℤ)) M) (χ := fun M ↦ WithLp.ofLp (ψ M)) hψ1 hlim
    (fun M ↦ ?_) ?_
  · -- The bound with a cutoff.
    refine cutNorm_le_exp_of_renyiEntropy_le (ψ M) ?_
    refine (hS M (ψ M) (hspan M ▸ Submodule.mem_span_singleton_self _) (hψ1 M) A).2.trans
      (le_of_eq ?_)
    ring
  · filter_upwards [eventually_ge_atTop (K.sup Int.natAbs)] with M hM a ha
    have h1 : a.natAbs ≤ M := (Finset.le_sup (f := Int.natAbs) ha).trans hM
    rw [Finset.mem_Icc]
    omega

/-- The squared norm of the restriction of a vector to the fluxes `|l_e| ≤ M`. -/
theorem norm_sq_restrictVector (Ω : ℓ²(E → ℤ, ℂ)) (M : ℕ) : ‖WithLp.toLp 2
    (WithLp.ofLp (restrictVector (Finset.Icc (-(M : ℤ)) M) Ω))‖ ^ 2 =
      ∑ l ∈ window E M, ‖Ω l‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_bij (fun y _ ↦ windowEmb E _ y) (fun y _ ↦ ?_)
    (fun y _ y' _ h ↦ (windowEmb E _).injective h) (fun l hl ↦ ?_) fun y _ ↦ rfl
  · rw [mem_window]
    exact fun e ↦ abs_le.2 (Finset.mem_Icc.1 (y e).property)
  · rw [mem_window] at hl
    exact ⟨fun e ↦ ⟨l e, Finset.mem_Icc.2 (abs_le.1 (hl e))⟩, Finset.mem_univ _, rfl⟩

omit [Fintype E] [DecidableEq E] in
theorem LGT.FluxTail.hasSum_norm_sq (Ω : ℓ²(E → ℤ, ℂ)) : HasSum (fun l ↦ ‖Ω l‖ ^ 2) (‖Ω‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) Ω
  simpa using h

/-- The norms of the restrictions of a vector to the fluxes `|l_e| ≤ M` tend to its norm. -/
theorem tendsto_norm_restrictVector (Ω : ℓ²(E → ℤ, ℂ)) :
    Tendsto (fun M : ℕ ↦ ‖WithLp.toLp 2
      (WithLp.ofLp (restrictVector (Finset.Icc (-(M : ℤ)) M) Ω))‖) atTop (𝓝 ‖Ω‖) := by
  have hmono : Monotone fun M : ℕ ↦ window E M := fun M M' hM l hl ↦ by
    rw [mem_window] at hl ⊢
    exact fun e ↦ (hl e).trans (by exact_mod_cast hM)
  have h2 : Tendsto (fun M : ℕ ↦ window E M) atTop atTop := by
    refine tendsto_atTop_finset_of_monotone hmono fun l ↦ ?_
    refine ⟨Finset.univ.sup fun e ↦ (l e).natAbs, mem_window.2 fun e ↦ ?_⟩
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Finset.le_sup (f := fun e ↦ (l e).natAbs) (Finset.mem_univ e)
  have h4 := (Real.continuous_sqrt.tendsto _).comp ((LGT.FluxTail.hasSum_norm_sq Ω).comp h2)
  rw [Real.sqrt_sq (norm_nonneg _)] at h4
  refine h4.congr fun M ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, ← norm_sq_restrictVector,
    Real.sqrt_sq (norm_nonneg _)]

/-- **The entropy in the ground state of compact QED without a cutoff.** In the setting of
`LGT.StrongCoupling.cutNorm_groundVector_hamiltonianKS_le` let `Ω_M` be the normalized restriction
of the ground vector to the fluxes `|l_e| ≤ M`. For every `ε > 0` and all large `M` the entropy of
`Ω_M` on a set `A` of links is at most `(4 ρ / k) |∂A| + ε`. -/
theorem eventually_regionEntropy_hamiltonianKS_le (hg : g ≠ 0) {k d : ℕ} (hk : 1 ≤ k)
    (hplaq : ∀ p, (plaq p).2.links.card ≤ k)
    (hlink : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ d) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ < 1) (hstrong : 4 * exp 1 * d * (k + 1) ≤ ρ * g ^ 4) (hρk : 2 * ρ * (k * d) ≤ 1)
    {E₀ : ℝ} {Ω : ℓ²(E → ℤ, ℂ)}
    (hΩ : IsGroundVector (fluxBasis ℤ E) (hamiltonianKS Λ plaq g) E₀ Ω) (A : Finset E) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, regionEntropy (((‖WithLp.toLp 2 (WithLp.ofLp (restrictVector
        (Finset.Icc (-(M : ℤ)) M) Ω))‖⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (WithLp.ofLp (restrictVector
        (Finset.Icc (-(M : ℤ)) M) Ω))) A ≤
      4 * ρ / k * (ProductVacuum.termBoundary (fun p ↦ (plaq p).2.links) A).card + ε := by
  have h1 := tendsto_norm_restrictVector Ω
  rw [hΩ.norm_eq_one] at h1
  have h2 : Tendsto (fun M : ℕ ↦ -2 * Real.log ‖WithLp.toLp 2 (WithLp.ofLp (restrictVector
      (Finset.Icc (-(M : ℤ)) M) Ω))‖) atTop (𝓝 0) := by
    simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).const_mul (-2)
  filter_upwards [h2.eventually_lt_const hε, h1.eventually_const_lt zero_lt_one] with M hM hpos
  have hn1 : ‖WithLp.toLp 2 (WithLp.ofLp (restrictVector
      (Finset.Icc (-(M : ℤ)) M) Ω))‖ ≤ 1 := by
    have h := sum_le_hasSum (window E M) (fun _ _ ↦ sq_nonneg _) (LGT.FluxTail.hasSum_norm_sq Ω)
    rw [hΩ.norm_eq_one, one_pow] at h
    rw [← sq_le_one_iff₀ hpos.le, norm_sq_restrictVector]
    exact h
  refine (regionEntropy_normalize_le rfl hpos hn1 (by positivity)
    (cutNorm_groundVector_hamiltonianKS_le Λ plaq hg hk hplaq hlink hρ0 hρ hstrong hρk hΩ A
      (Finset.Icc (-(M : ℤ)) M))).trans ?_
  have h3 : 4 * ρ / k * ((ProductVacuum.termBoundary (fun p ↦ (plaq p).2.links) A).card : ℝ) =
      2 * (2 * ρ / k * ((ProductVacuum.termBoundary (fun p ↦ (plaq p).2.links) A).card : ℝ)) := by
    ring
  rw [h3]
  linarith

end StrongCoupling

end LGT

end
