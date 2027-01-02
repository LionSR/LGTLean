/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GappedPure
import LGTLean.Net.LimitGroundState

/-!
# The gap of finite systems in the limit, and pure limit states

Let finite systems converge term by term to an infinite one (`ManyBody.ConvergesTermwise`), let
`ψ_n` be unit eigenvectors, and let the energies orthogonal to `ψ_n` exceed that of `ψ_n` by at
least `m > 0`, with the same `m` for all `n`.

* `ManyBody.ConvergesTermwise.hasGap`: **if the means in `ψ_n` converge, the limit state has the gap
  `m`** for the dynamics of the infinite system (`ManyBody.HasGap`).
* `ManyBody.ConvergesTermwise.mem_extremePoints`: **the limit state is pure.**

In contrast to `ManyBody.ConvergesLocally` the couplings can change with `n`. Nothing is said about
other limits: systems with couplings on two sides of a transition can have two different limits, and
each of them is pure.
-/

open Filter Topology MeasureTheory LGT
open scoped ComplexOrder InnerProductSpace lp

noncomputable section

namespace ManyBody

private theorem norm_sum_smul_sq {E ν : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Fintype ν] {v : ν → E} (hv : Orthonormal ℂ v) (c : ν → ℂ) :
    ‖∑ k, c k • v k‖ ^ 2 = ∑ k, ‖c k‖ ^ 2 := by
  have h1 := hv.inner_sum c c Finset.univ
  rw [inner_self_eq_norm_sq_to_K] at h1
  have h2 : ∀ k, (starRingEnd ℂ) (c k) * c k = ((‖c k‖ ^ 2 : ℝ) : ℂ) := fun k ↦ by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  simp only [h2] at h1
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_pow]
  exact h1

/-- The correlation function of two vectors, if the second one is a combination of finitely many
eigenvectors with energies of at least `m`. -/
theorem UnitaryFlow.norm_integral_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (V : UnitaryFlow E) {F : Submodule ℂ E} {ν : Type*} [Fintype ν]
    (b : OrthonormalBasis ν ℂ F) {a : ν → ℝ} {m ε : ℝ} (ha : ∀ k, m ≤ a k)
    (hV : ∀ k t, V t (b k : E) = Complex.exp (((-(a k * t) : ℝ) : ℂ) * Complex.I) • (b k : E))
    {f : ℝ → ℂ} (hf : Integrable f)
    (hε : ∀ a : ℝ, m ≤ a → ‖∫ t, f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I)‖ ≤ ε)
    (x : E) {y : E} (hy : y ∈ F) :
    ‖∫ t, f t * ⟪x, V (-t) y⟫_ℂ‖ ≤ ε * (‖x‖ * ‖y‖) := by
  set c : ν → ℂ := fun k ↦ ⟪(b k : E), y⟫_ℂ with hc
  set T : ℝ → ℂ := fun a ↦ ∫ t, f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) with hT
  have hys : y = ∑ k, c k • (b k : E) := by
    have h1 := congrArg (fun y : F ↦ (y : E)) (b.sum_repr ⟨y, hy⟩)
    simp only [b.repr_apply_apply] at h1
    rw [Submodule.coe_sum] at h1
    exact h1.symm
  have hon : Orthonormal ℂ fun k ↦ (b k : E) := b.orthonormal.comp_linearIsometry F.subtypeₗᵢ
  have h1 : ∀ t : ℝ, f t * ⟪x, V (-t) y⟫_ℂ = ∑ k, c k * ⟪x, (b k : E)⟫_ℂ *
      (f t * Complex.exp (((t * a k : ℝ) : ℂ) * Complex.I)) := fun t ↦ by
    conv_lhs => rw [hys]
    rw [map_sum, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, hV, smul_smul, inner_smul_right, show -(a k * -t) = t * a k by ring]
    ring
  have h2 : ∫ t, f t * ⟪x, V (-t) y⟫_ℂ = ⟪x, ∑ k, (T (a k) * c k) • (b k : E)⟫_ℂ := by
    simp only [h1]
    rw [integral_finsetSum _ fun k _ ↦ (hf.mul_bdd (c := 1)
      (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun t ↦ by rw [Complex.norm_exp_ofReal_mul_I])).const_mul _, inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, inner_smul_right]
    ring
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε m le_rfl)
  have h3 : ‖∑ k, (T (a k) * c k) • (b k : E)‖ ≤ ε * ‖y‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    conv_rhs => rw [hys]
    rw [mul_pow, norm_sum_smul_sq hon, norm_sum_smul_sq hon, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [norm_mul, mul_pow]
    gcongr
    exact hε _ (ha k)
  rw [h2]
  calc _ ≤ ‖x‖ * (ε * ‖y‖) := (norm_inner_le_norm _ _).trans (by gcongr)
    _ = _ := by ring

namespace ConvergesTermwise

variable {𝔼 κ I : Type*} {l : Filter I} [DecidableEq 𝔼]
  {Φ : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {ρ : 𝔼 → ℕ} {s q : ℕ} {χ K : ℝ}
  {Λ : I → Finset 𝔼} {Φ' : I → Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
  (h : ConvergesTermwise l Φ' Λ Φ ρ s q χ K) {ψ : I → ConfigL2 𝔼 κ} {e : I → ℝ}
  {F : I → Submodule ℂ (ConfigL2 𝔼 κ)} [∀ i, FiniteDimensional ℂ (F i)] {m : ℝ}
include h

/-- **The gap in a finite system**, for two vectors of its space. -/
theorem norm_integral_inner_sub_le (hψ1 : ∀ i, ‖ψ i‖ = 1)
    (hψe : ∀ i, Potential.totalOn (Λ i) (Φ' i) (ψ i) = (e i : ℂ) • ψ i)
    (hF : ∀ i, ∀ x ∈ F i, Potential.totalOn (Λ i) (Φ' i) x ∈ F i)
    (hgap : ∀ i, ∀ x ∈ F i, ⟪ψ i, x⟫_ℂ = 0 →
      (e i + m) * ‖x‖ ^ 2 ≤ (⟪x, Potential.totalOn (Λ i) (Φ' i) x⟫_ℂ).re) {f : ℝ → ℂ} {ε : ℝ}
    (hf : Integrable f)
    (hε : ∀ a : ℝ, m ≤ a → ‖∫ t, f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I)‖ ≤ ε) (i : I)
    (hψF : ψ i ∈ F i) (x : ConfigL2 𝔼 κ) {y : ConfigL2 𝔼 κ} (hy : y ∈ F i) :
    ‖∫ t, f t * (⟪x, ((onSiteFlow (fun _ _ ↦ 0) (h.finite i).star_eq (Λ i)).rotate (e i)) (-t) y⟫_ℂ
      - ⟪x, ψ i⟫_ℂ * ⟪ψ i, y⟫_ℂ)‖ ≤ ε * (‖x‖ * ‖y‖) := by
  set V := (onSiteFlow (fun _ _ ↦ 0) (h.finite i).star_eq (Λ i)).rotate (e i) with hV
  set H := Potential.totalOn (Λ i) (Φ' i) with hH
  have hVψ : ∀ t, V t (ψ i) = ψ i := UnitaryFlow.mem_generator_graph_zero_iff.1
    ((mem_generator_graph_rotate_onSiteFlow_zero_iff _ _ _).2 (by rw [hψe, sub_self]))
  have hsymH := isSymmetric_totalOn (h.finite i).star_eq (Λ i)
  set F' : Submodule ℂ (ConfigL2 𝔼 κ) := F i ⊓ (ℂ ∙ ψ i)ᗮ with hF'
  have : FiniteDimensional ℂ F' := Submodule.finiteDimensional_of_le inf_le_left
  have hort : ∀ {z : ConfigL2 𝔼 κ}, z ∈ F' ↔ z ∈ F i ∧ ⟪ψ i, z⟫_ℂ = 0 := by
    intro z
    rw [hF', Submodule.mem_inf, Submodule.mem_orthogonal_singleton_iff_inner_right]
  have hinv : ∀ z ∈ F', (H : ConfigL2 𝔼 κ →ₗ[ℂ] ConfigL2 𝔼 κ) z ∈ F' := fun z hz ↦ by
    obtain ⟨h1, h2⟩ := hort.1 hz
    refine hort.2 ⟨hF i z h1, ?_⟩
    have h3 := hsymH (ψ i) z
    change ⟪H (ψ i), z⟫_ℂ = ⟪ψ i, H z⟫_ℂ at h3
    change ⟪ψ i, H z⟫_ℂ = 0
    rw [← h3, hψe, inner_smul_left, h2, mul_zero]
  have hsym := hsymH.restrict_invariant hinv
  set b := hsym.eigenvectorBasis rfl
  have hb : ∀ k, H (b k : ConfigL2 𝔼 κ) =
      ((hsym.eigenvalues rfl k : ℝ) : ℂ) • (b k : ConfigL2 𝔼 κ) := fun k ↦
    congrArg (fun y : F' ↦ (y : ConfigL2 𝔼 κ)) (hsym.apply_eigenvectorBasis rfl k)
  -- the part orthogonal to the eigenvector
  set y' := y - ⟪ψ i, y⟫_ℂ • ψ i with hy'
  have hψψ : ⟪ψ i, ψ i⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ1]
    simp
  have hy0 : ⟪ψ i, y'⟫_ℂ = 0 := by
    rw [hy', inner_sub_right, inner_smul_right, hψψ, mul_one, sub_self]
  have hyF : y' ∈ F' := hort.2 ⟨sub_mem hy (Submodule.smul_mem _ _ hψF), hy0⟩
  have hyn : ‖y'‖ ≤ ‖y‖ := by
    have h1 : ‖y‖ ^ 2 = ‖y'‖ ^ 2 + ‖⟪ψ i, y⟫_ℂ • ψ i‖ ^ 2 := by
      have h2 := norm_add_sq (𝕜 := ℂ) y' (⟪ψ i, y⟫_ℂ • ψ i)
      rw [inner_smul_right, inner_eq_zero_symm.1 hy0, mul_zero, map_zero, mul_zero, add_zero] at h2
      rw [← h2, hy', sub_add_cancel]
    exact le_of_sq_le_sq (by rw [h1]; linarith [sq_nonneg ‖⟪ψ i, y⟫_ℂ • ψ i‖]) (norm_nonneg _)
  have h1 : ∀ t, ⟪x, V (-t) y⟫_ℂ - ⟪x, ψ i⟫_ℂ * ⟪ψ i, y⟫_ℂ = ⟪x, V (-t) y'⟫_ℂ := fun t ↦ by
    rw [hy', map_sub, map_smul, hVψ, inner_sub_right, inner_smul_right, mul_comm ⟪ψ i, y⟫_ℂ]
  simp only [h1]
  refine (UnitaryFlow.norm_integral_inner_le V b (a := fun k ↦ hsym.eigenvalues rfl k - e i)
    (fun k ↦ ?_) (fun k t ↦ ?_) hf hε x hyF).trans ?_
  · have h3 := hgap i _ (hort.1 (b k).property).1 (hort.1 (b k).property).2
    have h4 : ‖(b k : ConfigL2 𝔼 κ)‖ = 1 := b.orthonormal.1 k
    rw [← hH, hb, inner_smul_right, inner_self_eq_norm_sq_to_K, h4] at h3
    simp only [one_pow, mul_one, RCLike.ofReal_one, Complex.ofReal_re] at h3
    linarith
  · rw [hV, UnitaryFlow.rotate_apply, onSiteFlow_zero_apply_of_eigenvector _ _ (hb k), smul_smul,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε m le_rfl)
    gcongr

/-- The gap in the limit, if the second operator is local. -/
theorem norm_integral_apply_sub_le [l.NeBot] [l.IsCountablyGenerated] (hψ1 : ∀ i, ‖ψ i‖ = 1)
    (hψe : ∀ i, Potential.totalOn (Λ i) (Φ' i) (ψ i) = (e i : ℂ) • ψ i)
    (hF : ∀ i, ∀ x ∈ F i, Potential.totalOn (Λ i) (Φ' i) x ∈ F i)
    (hgap : ∀ i, ∀ x ∈ F i, ⟪ψ i, x⟫_ℂ = 0 →
      (e i + m) * ‖x‖ ^ 2 ≤ (⟪x, Potential.totalOn (Λ i) (Φ' i) x⟫_ℂ).re)
    (hloc : ∀ S₀, ∀ᶠ i in l, ∀ X ∈ (configNet 𝔼 κ).region S₀, X (ψ i) ∈ F i)
    {ω : quasiLocalStarAlgebra 𝔼 κ →L[ℂ] ℂ}
    (hω : ∀ X, Tendsto (fun i ↦ ⟪ψ i, X.val (ψ i)⟫_ℂ) l (𝓝 (ω X)))
    {f : ℝ → ℂ} {ε : ℝ} (hf : Integrable f)
    (hε : ∀ a : ℝ, m ≤ a → ‖∫ t, f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I)‖ ≤ ε)
    {S₁ : Finset 𝔼} {X Y : quasiLocalStarAlgebra 𝔼 κ}
    (hY : Y.val ∈ (configNet 𝔼 κ).region S₁) :
    ‖∫ t, f t * (ω (star X * h.limit.isDecayingPotential.starDynamics (fun _ _ ↦ 0) t Y) -
      ω (star X) * ω Y)‖ ≤ ε * (‖X‖ * ‖Y‖) := by
  obtain ⟨ω', -, hω'⟩ := exists_limitState hψ1 fun _ X _ ↦ ⟨ω X, hω X⟩
  have hωω : ∀ X, ω' X = ω X := fun X ↦ tendsto_nhds_unique (hω' X) (hω X)
  have hv := h.isVacuumLimit hψ1 hψe hω'
  set τ := fun t ↦ h.limit.isDecayingPotential.starDynamics (fun _ _ ↦ 0) t with hτ
  have hn : ∀ i (X : quasiLocalStarAlgebra 𝔼 κ), ‖X.val (ψ i)‖ ≤ ‖X‖ := fun i X ↦ by
    have h1 := X.val.le_opNorm (ψ i)
    rwa [hψ1, mul_one] at h1
  have hψF : ∀ᶠ i in l, ψ i ∈ F i := by
    filter_upwards [hloc ∅] with i hi
    exact hi 1 (one_mem _)
  set V := fun i ↦ (onSiteFlow (fun _ _ ↦ 0) (h.finite i).star_eq (Λ i)).rotate (e i)
  have hstar : ∀ i, ⟪X.val (ψ i), ψ i⟫_ℂ = ⟪ψ i, (star X).val (ψ i)⟫_ℂ := fun i ↦ by
    change _ = ⟪ψ i, (star X.val) (ψ i)⟫_ℂ
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hlim : ∀ t, Tendsto (fun i ↦ f t * (⟪X.val (ψ i), V i (-t) (Y.val (ψ i))⟫_ℂ -
      ⟪X.val (ψ i), ψ i⟫_ℂ * ⟪ψ i, Y.val (ψ i)⟫_ℂ)) l
      (𝓝 (f t * (ω (star X * τ t Y) - ω (star X) * ω Y))) := fun t ↦ by
    have h2 := hv.tendsto_inner (-t) Y X
    rw [neg_neg, hωω] at h2
    simp only [hstar]
    exact (h2.sub ((hω (star X)).mul (hω Y))).const_mul _
  have h2 := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := l)
    (F := fun i t ↦ f t * (⟪X.val (ψ i), V i (-t) (Y.val (ψ i))⟫_ℂ -
      ⟪X.val (ψ i), ψ i⟫_ℂ * ⟪ψ i, Y.val (ψ i)⟫_ℂ)) (fun t ↦ ‖f t‖ * (‖X‖ * ‖Y‖ + ‖X‖ * ‖Y‖))
    (Eventually.of_forall fun i ↦ hf.aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable ((continuous_const.inner
        ((UnitaryFlow.continuous (V i) _).comp continuous_neg)).sub continuous_const)))
    (Eventually.of_forall fun i ↦ ae_of_all _ fun t ↦ by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
        (norm_nonneg _)
      · refine (norm_inner_le_norm _ _).trans ?_
        rw [LinearIsometry.norm_map]
        exact mul_le_mul (hn i X) (hn i Y) (norm_nonneg _) (norm_nonneg _)
      · rw [norm_mul]
        refine mul_le_mul ((norm_inner_le_norm _ _).trans ?_)
          ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _) (norm_nonneg _)
        · rw [hψ1, mul_one]
          exact hn i X
        · rw [hψ1, one_mul]
          exact hn i Y)
    (hf.norm.mul_const _) (ae_of_all _ hlim)
  refine le_of_tendsto h2.norm ?_
  filter_upwards [hloc S₁, hψF] with i hi hi'
  refine (h.norm_integral_inner_sub_le hψ1 hψe hF hgap hf hε i hi' _ (hi _ hY)).trans ?_
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε m le_rfl)
  gcongr
  · exact hn i X
  · exact hn i Y

/-- **A uniform gap of the finite systems is a gap of the limit state.** -/
theorem hasGap [l.NeBot] [l.IsCountablyGenerated] (hψ1 : ∀ i, ‖ψ i‖ = 1)
    (hψe : ∀ i, Potential.totalOn (Λ i) (Φ' i) (ψ i) = (e i : ℂ) • ψ i)
    (hF : ∀ i, ∀ x ∈ F i, Potential.totalOn (Λ i) (Φ' i) x ∈ F i)
    (hgap : ∀ i, ∀ x ∈ F i, ⟪ψ i, x⟫_ℂ = 0 →
      (e i + m) * ‖x‖ ^ 2 ≤ (⟪x, Potential.totalOn (Λ i) (Φ' i) x⟫_ℂ).re)
    (hloc : ∀ S₀, ∀ᶠ i in l, ∀ X ∈ (configNet 𝔼 κ).region S₀, X (ψ i) ∈ F i)
    {ω : quasiLocalStarAlgebra 𝔼 κ →L[ℂ] ℂ}
    (hω : ∀ X, Tendsto (fun i ↦ ⟪ψ i, X.val (ψ i)⟫_ℂ) l (𝓝 (ω X))) :
    HasGap (fun t X ↦ h.limit.isDecayingPotential.starDynamics (fun _ _ ↦ 0) t X) ω m := by
  intro A B f ε hf hε
  set τ := fun t ↦ h.limit.isDecayingPotential.starDynamics (fun _ _ ↦ 0) t with hτ
  have hτn : ∀ t X, ‖τ t X‖ = ‖X‖ := fun t X ↦
    h.limit.isDecayingPotential.norm_dynamics (fun _ _ ↦ 0) t ⟨X.val, X.property⟩
  -- approximation by local operators
  have happ : ∀ X : quasiLocalStarAlgebra 𝔼 κ, ∃ Y : ℕ → quasiLocalStarAlgebra 𝔼 κ,
      (∀ n, ∃ S₀, (Y n).val ∈ (configNet 𝔼 κ).region S₀) ∧ Tendsto Y atTop (𝓝 X) := fun X ↦ by
    choose S Y hY hXY using fun n : ℕ ↦ exists_local_near X
      (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨Y, fun n ↦ ⟨S n, hY n⟩, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [norm_sub_rev]
    exact (hXY n).le
  obtain ⟨Y, hY, hYB⟩ := happ B
  obtain ⟨N, hN⟩ := hYB.norm.bddAbove_range
  have hN' : ∀ n, ‖Y n‖ ≤ N := fun n ↦ hN ⟨n, rfl⟩
  have hτc : ∀ Z, Continuous fun t ↦ τ t Z := h.limit.continuous_starDynamics
  have h2 := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun n t ↦ f t * (ω (A * τ t (Y n)) - ω A * ω (Y n)))
    (f := fun t ↦ f t * (ω (A * τ t B) - ω A * ω B))
    (fun t ↦ ‖f t‖ * (‖ω‖ * (‖A‖ * N) + ‖ω A‖ * (‖ω‖ * N)))
    (fun n ↦ hf.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable
      ((ω.continuous.comp (continuous_const.mul (hτc _))).sub continuous_const)))
    (hf.norm.mul_const _) (fun n ↦ ae_of_all _ fun t ↦ by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
        (norm_nonneg _)
      · refine (ω.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          ((norm_mul_le _ _).trans ?_) (norm_nonneg _))
        rw [hτn]
        exact mul_le_mul_of_nonneg_left (hN' n) (norm_nonneg _)
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((ω.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hN' n) (norm_nonneg _))) (norm_nonneg _))
    (ae_of_all _ fun t ↦ by
      refine Tendsto.const_mul _ (Tendsto.sub ((ω.continuous.tendsto _).comp
        (Tendsto.const_mul _ ?_)) (((ω.continuous.tendsto _).comp hYB).const_mul _))
      refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
      simp only [← map_sub, hτn]
      exact tendsto_iff_norm_sub_tendsto_zero.1 hYB)
  refine le_of_tendsto_of_tendsto' h2.norm ((hYB.norm.const_mul ‖A‖).const_mul ε) fun n ↦ ?_
  obtain ⟨S₁, hS₁⟩ := hY n
  have h3 := h.norm_integral_apply_sub_le hψ1 hψe hF hgap hloc hω hf hε (X := star A) hS₁
  rwa [star_star, norm_star] at h3

/-- **The limit state is pure**, if the finite systems have a uniform gap `m > 0`. -/
theorem mem_extremePoints [l.NeBot] [l.IsCountablyGenerated] (hm : 0 < m) (hψ1 : ∀ i, ‖ψ i‖ = 1)
    (hψe : ∀ i, Potential.totalOn (Λ i) (Φ' i) (ψ i) = (e i : ℂ) • ψ i)
    (hF : ∀ i, ∀ x ∈ F i, Potential.totalOn (Λ i) (Φ' i) x ∈ F i)
    (hgap : ∀ i, ∀ x ∈ F i, ⟪ψ i, x⟫_ℂ = 0 →
      (e i + m) * ‖x‖ ^ 2 ≤ (⟪x, Potential.totalOn (Λ i) (Φ' i) x⟫_ℂ).re)
    (hloc : ∀ S₀, ∀ᶠ i in l, ∀ X ∈ (configNet 𝔼 κ).region S₀, X (ψ i) ∈ F i)
    {ω : quasiLocalStarAlgebra 𝔼 κ →L[ℂ] ℂ}
    (hω : ∀ X, Tendsto (fun i ↦ ⟪ψ i, X.val (ψ i)⟫_ℂ) l (𝓝 (ω X)))
    (hωs : IsState ω) :
    ω ∈ Set.extremePoints ℝ {ρ : quasiLocalStarAlgebra 𝔼 κ →L[ℂ] ℂ | IsState ρ} :=
  (h.hasGap hψ1 hψe hF hgap hloc hω).mem_extremePoints hm hωs
    (fun X ↦ Subtype.ext (congrArg (fun Y ↦ Y.val)
      (h.limit.isDecayingPotential.dynamics_zero _ ⟨X.val, X.property⟩)))
    h.limit.continuous_starDynamics
    (fun t X ↦ (h.limit.isDecayingPotential.norm_dynamics (fun _ _ ↦ 0) t
      ⟨X.val, X.property⟩).le) fun _ X ↦ map_star _ X

end ConvergesTermwise

end ManyBody

end
