/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.InfiniteVolume
import LGTLean.Reduction.LimitState

/-!
# Ground states in infinite volume

Let `d + Σ_k h_k` be the formal Hamiltonian of an infinite system on `ℓ²(X)`, with an unbounded
on-site term `d` and infinitely many bounded local terms `h_k`, and let `τ_t` be its dynamics on the
C*-algebra of the local operators (`LGT.limitDynamics`). For a finite set `F` of terms let `ψ_F` be
a normalized ground state of `H_F = d + Σ_{k ∈ F} h_k` (`LGT.IsVolumeGroundState`).

Let the states `⟨ψ_{F_n}, · ψ_{F_n}⟩` converge on every element of the algebra to a functional `ω`,
where every `k` belongs to `F_n` for large `n`. Then

* `ω(τ_t(A)) = ω(A)` (`LGT.limitDynamics_invariant_of_tendsto`), and
* `∫ f(t) ω(A* τ_t(A)) dt ≥ 0` for every integrable `f` with `∫ f(t) e^{i t a} dt ≥ 0` for all
  `a ≥ 0` (`LGT.integral_nonneg_of_tendsto`). Applied to `f` and `-f` this gives
  `∫ f(t) ω(A* τ_t(A)) dt = 0` if the Fourier transform of `f` vanishes on `[0, ∞)`.

For the flux nets of `LGT.FluxTail.fluxNet` and a tight sequence of states the functions
`t ↦ ω(A τ_t(B))` are continuous (`LGT.FluxTail.IsLocallyNormal.continuous_mul_limitDynamics`),
although `t ↦ τ_t(B)` is not continuous in the norm. So `ω` is a ground state for `τ`
(`LGT.FluxTail.IsTight.isGroundState`), and by compactness there is one along a subsequence of every
exhausting sequence of volumes (`LGT.FluxTail.IsTight.exists_isGroundState`).

*The argument.* In the volume `F` the function `t ↦ ⟨ψ_F, A* τ^F_t(A) ψ_F⟩` is
`⟨A ψ_F, e^{i t (H_F - E_F)} A ψ_F⟩`, and `H_F ≥ E_F`. The norm distance of `τ^F_t(A)` and `τ_t(A)`
goes to zero for each `t`, and the functions are bounded by `‖A‖²`, so that the integrals converge.

That a limit of ground states of finite volumes is a ground state is standard for quantum spin
systems. For Hamiltonian quantum chromodynamics on `ℤ³` it is Theorem 3.9 of Grundling and Rudolph,
arXiv:1512.06319, for weak*-limit points of the ground states of cubes. The statement here is for
interactions of finite range of any kind on a flux net and for subsequences, with tightness as a
hypothesis; its proof through the truncations of the Hamiltonian
(`LGT.integral_inner_heisenberg_nonneg`) and the continuity from tightness are the library's own.

The statements mention no gauge theory; the file moves to QICLean with `ManyBody.LocalNet`.

## Main definitions

* `LGT.IsVolumeGroundState` — the normalized ground states of finitely many terms.

## Main results

* `LGT.limitDynamics_invariant_of_tendsto`, `LGT.integral_nonneg_of_tendsto` — **a limit of ground
  states of finite volumes** is invariant and has nonnegative energies.
* `LGT.FluxTail.IsTight.isGroundState` — **the limit is a ground state**.
* `LGT.FluxTail.IsTight.exists_isGroundState` — **existence**.
-/

open Filter Finset ManyBody MeasureTheory Topology
open scoped lp ComplexOrder

noncomputable section

namespace LGT

open FluxTail UniformTrotter LocalNet

section Limit

variable {X V K : Type*} {𝔄 : LocalNet ℂ V (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))} {S : K → Finset V}
  {Φ : 𝔄.Interaction S} {d : X → ℝ} {n q : ℕ} {J : ℝ}

variable (Φ d) in
/-- **A normalized ground state of the Hamiltonian of finitely many terms**, `H_F = d + Σ_{k ∈ F}
h_k`: `H_F ψ = E ψ` with a number `E` that is a lower bound of the energy of the states of finite
support. -/
structure IsVolumeGroundState (F : Finset K) (ψ : ℓ²(X, ℂ)) : Prop where
  norm_eq_one : ‖ψ‖ = 1
  exists_energy : ∃ E : ℝ, (∀ x, d x * ψ x + Φ.hamiltonianOn F ψ x = E * ψ x) ∧
    ∀ y ∈ trialStates (Set.univ : Set X), E * ‖y‖ ^ 2 ≤ energy d (Φ.hamiltonianOn F) y

/-- Mean values in normalized states of operators that converge in the norm. -/
private theorem tendsto_vectorFunctional_mul {ι : Type*} {l : Filter ι} {ψ : ι → ℓ²(X, ℂ)}
    (hψ : ∀ i, ‖ψ i‖ = 1) {A T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {T' : ι → ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (hT : Tendsto T' l (𝓝 T)) {a : ℂ}
    (h : Tendsto (fun i ↦ vectorFunctional (ψ i) (A * T)) l (𝓝 a)) :
    Tendsto (fun i ↦ vectorFunctional (ψ i) (A * T' i)) l (𝓝 a) := by
  have h1 := (hT.sub_const T).norm.const_mul ‖A‖
  rw [sub_self, norm_zero, mul_zero] at h1
  have h2 := h.add (squeeze_zero_norm (f := fun i ↦ vectorFunctional (ψ i) (A * (T' i - T)))
    (fun i ↦ by
      refine (norm_vectorFunctional_apply_le _ _).trans ?_
      rw [hψ i, one_pow, mul_one]
      exact norm_mul_le _ _) h1)
  rw [add_zero] at h2
  refine h2.congr fun i ↦ ?_
  rw [mul_sub, map_sub]
  exact add_sub_cancel _ _

variable (h𝔄 : 𝔄.IsCommutantNet) (hΦ : Φ.IsUniform n q J) (hd : IsOnSite 𝔄 d)
  {ι : Type*} {l : Filter ι} {F : ι → Finset K} (hF : Tendsto F l atTop)
  {ψ : ι → ℓ²(X, ℂ)} (hψ : ∀ i, IsVolumeGroundState Φ d (F i) (ψ i))
  {ω : starQuasiLocal h𝔄 →L[ℂ] ℂ} (hlim : ∀ A, Tendsto (fun i ↦ vectorState _ (ψ i) A) l (𝓝 (ω A)))

include hF hψ hlim

/-- **The correlation functions of the finite volumes converge**: `⟨ψ_F, A τ^F_t(B) ψ_F⟩` goes to
`ω(A τ_t(B))`. -/
theorem tendsto_vectorFunctional_mul_localDynamics (t : ℝ) (A B : starQuasiLocal h𝔄) :
    Tendsto (fun i ↦ vectorFunctional (ψ i) ((A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) *
      localDynamics d hΦ.isSelfAdjoint_term (F i) t (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)))) l
      (𝓝 (ω (A * limitDynamics h𝔄 hΦ hd t B))) :=
  tendsto_vectorFunctional_mul (fun i ↦ (hψ i).norm_eq_one)
    ((tendsto_limitDynamics h𝔄 hΦ hd t B).comp hF) (hlim (A * limitDynamics h𝔄 hΦ hd t B))

/-- **The limit is invariant** under the dynamics in infinite volume, `ω ∘ τ_t = ω`. -/
theorem limitDynamics_invariant_of_tendsto [l.NeBot] (t : ℝ) (A : starQuasiLocal h𝔄) :
    ω (limitDynamics h𝔄 hΦ hd t A) = ω A := by
  have h1 := tendsto_vectorFunctional_mul_localDynamics h𝔄 hΦ hd hF hψ hlim t 1 A
  rw [one_mul] at h1
  refine tendsto_nhds_unique h1 ((hlim A).congr fun i ↦ ?_)
  obtain ⟨E, hE, -⟩ := (hψ i).exists_energy
  change inner ℂ (ψ i) _ = inner ℂ (ψ i) ((1 * localDynamics d hΦ.isSelfAdjoint_term (F i) t
    (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) (ψ i))
  rw [one_mul, localDynamics, inner_heisenberg, propagator_apply_of_eigen _ hE, map_smul,
    inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  simp

/-- **The limit has nonnegative energies**: if `f` is integrable and `∫ f(t) e^{i t a} dt ≥ 0` for
all `a ≥ 0`, then `∫ f(t) ω(A* τ_t(A)) dt ≥ 0`. -/
theorem integral_nonneg_of_tendsto [Countable X] [l.NeBot] [l.IsCountablyGenerated] {f : ℝ → ℂ}
    (hf : Integrable f)
    (hf0 : ∀ a : ℝ, 0 ≤ a → 0 ≤ ∫ t, f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I))
    (A : starQuasiLocal h𝔄) : 0 ≤ ∫ t, f t * ω (star A * limitDynamics h𝔄 hΦ hd t A) := by
  refine ge_of_tendsto (x := l) (f := fun i ↦ ∫ t, f t * vectorFunctional (ψ i)
    (star (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) *
      localDynamics d hΦ.isSelfAdjoint_term (F i) t (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)))) ?_
    (Eventually.of_forall fun i ↦ ?_)
  · refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f t‖ *
      (‖star (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))‖ * ‖(A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))‖))
      (Eventually.of_forall fun i ↦ ?_) (Eventually.of_forall fun i ↦ ae_of_all _ fun t ↦ ?_)
      (hf.norm.mul_const _) (ae_of_all _ fun t ↦ ?_)
    · refine hf.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)
      have h1 : Continuous fun t ↦ localDynamics d hΦ.isSelfAdjoint_term (F i) t
        (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (ψ i) := continuous_heisenberg_apply _ _ _ (ψ i)
      exact Continuous.inner continuous_const
        ((star (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))).continuous.comp h1)
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_vectorFunctional_apply_le _ _).trans ?_)
        (norm_nonneg _)
      rw [(hψ i).norm_eq_one, one_pow, mul_one]
      refine (norm_mul_le _ _).trans (le_of_eq ?_)
      rw [norm_localDynamics]
    · exact (tendsto_vectorFunctional_mul_localDynamics h𝔄 hΦ hd hF hψ hlim t (star A)
        A).const_mul _
  · obtain ⟨E, hE, hE'⟩ := (hψ i).exists_energy
    exact integral_inner_heisenberg_nonneg _ hE' hE hf hf0 _

/-- If the Fourier transform of `f` vanishes on `[0, ∞)`, then `∫ f(t) ω(A* τ_t(A)) dt = 0`. -/
theorem integral_eq_zero_of_tendsto [Countable X] [l.NeBot] [l.IsCountablyGenerated] {f : ℝ → ℂ}
    (hf : Integrable f)
    (hf0 : ∀ a : ℝ, 0 ≤ a → ∫ t, f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) = 0)
    (A : starQuasiLocal h𝔄) : ∫ t, f t * ω (star A * limitDynamics h𝔄 hΦ hd t A) = 0 := by
  have h1 := integral_nonneg_of_tendsto h𝔄 hΦ hd hF hψ hlim hf (fun a ha ↦ (hf0 a ha).ge) A
  have h2 := integral_nonneg_of_tendsto h𝔄 hΦ hd hF hψ hlim (f := fun t ↦ -f t) hf.neg
    (fun a ha ↦ by simp only [neg_mul, integral_neg, hf0 a ha, neg_zero, le_refl]) A
  simp only [neg_mul, integral_neg] at h2
  exact le_antisymm (neg_nonneg.1 h2) h1

end Limit

/-! ### Flux nets -/

namespace FluxTail

variable {X E 𝓕 K : Type*} [AddCommGroup X] [AddCommGroup 𝓕] {c : FluxConfig X E 𝓕}
  {S : K → Finset E} {Φ : (fluxNet c).Interaction S} {d : X → ℝ} {n q : ℕ} {J : ℝ}
  (hΦ : Φ.IsUniform n q J) (hd : IsOnSite (fluxNet c) d)

/-- With finitely many terms the correlation functions of local operators are continuous. -/
private theorem IsLocallyNormal.continuous_mul_localDynamics
    {ω : starQuasiLocal (isCommutantNet c) →L[ℂ] ℂ} (hω : IsLocallyNormal ω)
    {A B : starQuasiLocal (isCommutantNet c)} {Y Z : Finset E}
    (hA : (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) ∈ (fluxNet c).region Y)
    (hB : (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) ∈ (fluxNet c).region Z) (F : Finset K) :
    Continuous fun t ↦ ω (A * ⟨localDynamics d hΦ.isSelfAdjoint_term F t B,
      localDynamics_mem_quasiLocal _ hd _ F t B.2⟩) := by
  classical
  refine hω.continuous (Y := Y ∪ (Z ∪ F.biUnion S)) (M := ‖A‖ * ‖B‖) (fun t ↦ ?_) (fun t ↦ ?_)
    fun x z ↦ ?_
  · exact mul_mem ((fluxNet c).mem_region_of_subset subset_union_left hA)
      ((fluxNet c).mem_region_of_subset subset_union_right (localDynamics_mem_region _
        (isCommutantNet c) hd (fun k hk ↦ (subset_biUnion_of_mem S hk).trans subset_union_right)
          subset_union_left hB t))
  · refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (norm_nonneg _))
    exact norm_localDynamics hΦ.isSelfAdjoint_term F t _
  · have h1 := (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)).continuous.comp (continuous_heisenberg_apply d
      (Interaction.isSelfAdjoint_hamiltonianOn hΦ.isSelfAdjoint_term F)
        (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (lp.single 2 z 1))
    exact (lp.evalCLM ℂ (fun _ : X ↦ ℂ) 2 x).continuous.comp h1

/-- The difference of two products. -/
private theorem norm_mul_sub_mul_le {𝓡 : Type*} [NormedRing 𝓡] {A a T T' : 𝓡} {δ : ℝ} (hδ : δ ≤ 1)
    (h1 : ‖A - a‖ ≤ δ) (h2 : ‖T - T'‖ ≤ 2 * δ) :
    ‖A * T - a * T'‖ ≤ δ * ‖T‖ + (‖A‖ + 1) * (2 * δ) := by
  have h3 : ‖a‖ ≤ ‖A‖ + 1 := by
    rw [norm_sub_rev] at h1
    linarith [norm_sub_norm_le a A]
  calc ‖A * T - a * T'‖ = ‖(A - a) * T + a * (T - T')‖ := by
        rw [sub_mul, mul_sub, sub_add_sub_cancel]
    _ ≤ δ * ‖T‖ + (‖A‖ + 1) * (2 * δ) :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)))
          ((norm_mul_le _ _).trans (mul_le_mul h3 h2 (norm_nonneg _) (by positivity))))

/-- Correlation functions are continuous if those of the elements of a dense set are, up to an error
in the norm that is small locally uniformly in the time. -/
private theorem continuous_mul_of_approx {𝓡 : Type*} [NormedRing 𝓡] [NormedAlgebra ℂ 𝓡]
    (ω : 𝓡 →L[ℂ] ℂ) {τ : ℝ → 𝓡 → 𝓡} (hτ : ∀ t B, ‖τ t B‖ = ‖B‖)
    (hτs : ∀ t B B', τ t (B - B') = τ t B - τ t B') {M : Set 𝓡}
    (hM : ∀ A, ∀ δ : ℝ, 0 < δ → ∃ a ∈ M, ‖A - a‖ < δ)
    (happ : ∀ a ∈ M, ∀ b ∈ M, ∀ t, ∀ δ : ℝ, 0 < δ → ∃ σ : ℝ → 𝓡,
      (∀ᶠ s in 𝓝 t, ‖τ s b - σ s‖ < δ) ∧ Continuous fun s ↦ ω (a * σ s)) (A B : 𝓡) :
    Continuous fun t ↦ ω (A * τ t B) := by
  refine continuous_of_locally_uniform_approx_of_continuousAt fun t u hu ↦ ?_
  obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.1 hu
  -- the accuracy of the approximations
  obtain ⟨δ, hδ, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ‖ω‖ * (δ * ‖B‖ + (‖A‖ + 1) * (2 * δ)) < ε := by
    have h1 : Tendsto (fun δ : ℝ ↦ ‖ω‖ * (δ * ‖B‖ + (‖A‖ + 1) * (2 * δ))) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have h2 : Continuous fun δ : ℝ ↦ ‖ω‖ * (δ * ‖B‖ + (‖A‖ + 1) * (2 * δ)) := by fun_prop
      simpa using h2.tendsto 0
    obtain ⟨δ, h2, h3⟩ := ((h1.eventually_lt_const hε).and
      (Ioc_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
    exact ⟨δ, h3.1, h3.2, h2⟩
  obtain ⟨a, ha, hAa⟩ := hM A δ hδ
  obtain ⟨b, hb, hBb⟩ := hM B δ hδ
  obtain ⟨σ, hσ, hc⟩ := happ a ha b hb t δ hδ
  refine ⟨{s | ‖τ s b - σ s‖ < δ}, hσ, _, hc.continuousAt, fun s hs ↦ hu ?_⟩
  have h1 : ‖τ s B - τ s b‖ ≤ δ := by
    rw [← hτs, hτ]
    exact hBb.le
  have h3 := norm_mul_sub_mul_le hδ1 (A := A) (a := a) hAa.le
    ((norm_sub_le_norm_sub_add_norm_sub (τ s B) (τ s b) (σ s)).trans
      ((add_le_add h1 (le_of_lt hs)).trans_eq (two_mul δ).symm))
  rw [hτ] at h3
  rw [dist_eq_norm, ← map_sub]
  exact ((ω.le_opNorm _).trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))).trans_lt hδε

/-- **The correlation functions of a locally normal functional are continuous in the time**,
`t ↦ ω(A τ_t(B))`, although `t ↦ τ_t(B)` is not continuous in the norm. -/
theorem IsLocallyNormal.continuous_mul_limitDynamics
    {ω : starQuasiLocal (isCommutantNet c) →L[ℂ] ℂ} (hω : IsLocallyNormal ω)
    (A B : starQuasiLocal (isCommutantNet c)) :
    Continuous fun t ↦ ω (A * limitDynamics (isCommutantNet c) hΦ hd t B) := by
  refine continuous_mul_of_approx ω (τ := fun t B ↦ limitDynamics (isCommutantNet c) hΦ hd t B)
    (fun t B ↦ StarAlgEquiv.norm_map (limitDynamics (isCommutantNet c) hΦ hd t) B)
    (fun t B B' ↦ map_sub _ B B')
    (M := {A | ∃ Y, (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) ∈ (fluxNet c).region Y})
    (fun A δ hδ ↦ ?_) ?_ A B
  · obtain ⟨Y, a, ha, h⟩ := exists_norm_sub_lt _ A.2 hδ
    exact ⟨⟨a, mem_starQuasiLocal_of_mem_region _ ha⟩, ⟨Y, ha⟩, h⟩
  · rintro a ⟨Y, ha⟩ b ⟨Z, hb⟩ t δ hδ
    obtain ⟨F, hF⟩ := (Metric.tendstoUniformlyOn_iff.1
      (tendstoUniformlyOn_limitDynamics (isCommutantNet c) hΦ hd b (|t| + 1)) δ hδ).exists
    refine ⟨_, ?_, hω.continuous_mul_localDynamics hΦ hd ha hb F⟩
    filter_upwards [Icc_mem_nhds (a := -(|t| + 1)) (b := |t| + 1) (by linarith [neg_abs_le t])
      (by linarith [le_abs_self t])] with s hs
    have h1 := hF s hs
    rwa [dist_eq_norm] at h1

/-- **The limit of the ground states of finite volumes is a ground state** of the dynamics in
infinite volume. Let `ψ_n` be a tight sequence of normalized ground states of the Hamiltonians
`d + Σ_{k ∈ F_n} h_k`, where every `k` belongs to `F_n` for large `n`. If `⟨ψ_n, A ψ_n⟩` converges
to `ω(A)` along a subsequence for every element `A` of the C*-algebra of the local operators, then
`ω` is a ground state for `τ_t`. -/
theorem IsTight.isGroundState [Countable X] {ψ : ℕ → ℓ²(X, ℂ)} (h : IsTight c ψ)
    {F : ℕ → Finset K} (hF : Tendsto F atTop atTop) (hψ : ∀ n, IsVolumeGroundState Φ d (F n) (ψ n))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ω : starQuasiLocal (isCommutantNet c) →L[ℂ] ℂ}
    (hlim : ∀ A, Tendsto (fun n ↦ vectorState _ (ψ (φ n)) A) atTop (𝓝 (ω A))) :
    IsGroundState (fun t A ↦ limitDynamics (isCommutantNet c) hΦ hd t A) ω where
  toIsState := isState_of_tendsto_vectorState hlim fun n ↦ (hψ (φ n)).norm_eq_one
  invariant := limitDynamics_invariant_of_tendsto _ hΦ hd (hF.comp hφ.tendsto_atTop)
    (fun n ↦ hψ (φ n)) hlim
  continuous := (h.isLocallyNormal (fun n ↦ (hψ n).norm_eq_one)
    hlim).continuous_mul_limitDynamics hΦ hd
  integral_eq_zero A _ hf hf0 := integral_eq_zero_of_tendsto _ hΦ hd (hF.comp hφ.tendsto_atTop)
    (fun n ↦ hψ (φ n)) hlim hf hf0 A

/-- **Existence of ground states in infinite volume.** Let `ψ_n` be a tight sequence of normalized
ground states of the Hamiltonians `d + Σ_{k ∈ F_n} h_k`, where every `k` belongs to `F_n` for large
`n`, over countably many links. There is a subsequence along which `⟨ψ_n, A ψ_n⟩` converges for
every element `A` of the C*-algebra of the local operators, and the limit is a ground state for the
dynamics `τ_t` in infinite volume. -/
theorem IsTight.exists_isGroundState [Countable E] [Countable X] {ψ : ℕ → ℓ²(X, ℂ)}
    (h : IsTight c ψ) {F : ℕ → Finset K} (hF : Tendsto F atTop atTop)
    (hψ : ∀ n, IsVolumeGroundState Φ d (F n) (ψ n)) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ ω : starQuasiLocal (isCommutantNet c) →L[ℂ] ℂ,
        (∀ A, Tendsto (fun n ↦ vectorState _ (ψ (φ n)) A) atTop (𝓝 (ω A))) ∧
          IsGroundState (fun t A ↦ limitDynamics (isCommutantNet c) hΦ hd t A) ω := by
  obtain ⟨φ, hφ, ω, hlim⟩ := h.exists_tendsto_vectorState fun n ↦ (hψ n).norm_eq_one
  exact ⟨φ, hφ, ω, hlim, h.isGroundState hΦ hd hF hψ hφ hlim⟩

end FluxTail

end LGT
