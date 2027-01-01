/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.GapDynamics
import LGTLean.Reduction.InfiniteVolumeGroundState

/-!
# The gap in infinite volume

Let `ψ_i` be ground states of the Hamiltonians `H_{F_i} = d + Σ_{k ∈ F_i} h_k` of finite volumes
that exhaust an infinite system, all with a gap of at least `m`, and let `⟨ψ_i, A ψ_i⟩ → ω(A)` for
every element `A` of the C*-algebra of the local operators. Then the state `ω` has the gap `m` for
the dynamics `τ_t` in infinite volume, in two forms.

* `|∫ f(t) (ω(A τ_t(B)) - ω(A) ω(B)) dt| ≤ ε ‖A‖ ‖B‖` for every integrable `f` with
  `|∫ f(t) e^{i t a} dt| ≤ ε` for all `a ≥ m` (`LGT.hasGap_of_tendsto`). In the representation of
  the state this says that the generator of the dynamics has no spectrum in `(0, m)` and a
  one-dimensional kernel, see `ManyBody.HasGap`.
* `ω(A* [H, A]) ≥ m (ω(A* A) - |ω(A)|²)` for the local operators `A` with a bounded commutator
  `[d, A]` (`LGT.mul_variance_le_of_tendsto`), where `[H, A]` is the commutator with the formal
  Hamiltonian of the infinite system.

That a uniform gap of finite volumes persists in the limit in this sense is standard; the form for
an unbounded diagonal term and the proofs are the library's own. The statements mention no gauge
theory; the file moves to QICLean with `ManyBody.LocalNet`.

## Main results

* `LGT.hasGap_of_tendsto`, `LGT.mul_variance_le_of_tendsto` — **the gap in infinite volume**.
-/

open Filter Finset ManyBody MeasureTheory Topology
open scoped ComplexOrder lp

noncomputable section

namespace LGT

open FluxTail LocalNet

variable {X V K : Type*} {𝔄 : LocalNet ℂ V (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))} {S : K → Finset V}
  {Φ : 𝔄.Interaction S} {d : X → ℝ} {n q : ℕ} {J m : ℝ}

/-- A ground state with a gap `m ≥ 0` of the Hamiltonian of finitely many terms is a ground state in
the sense of `LGT.IsVolumeGroundState`. -/
theorem FluxTail.IsGappedGroundState.isVolumeGroundState {F : Finset K} {ψ : ℓ²(X, ℂ)} {E : ℝ}
    (h : IsGappedGroundState d (Φ.hamiltonianOn F) ψ E m)
    (hsa : ∀ k, IsSelfAdjoint (Φ.term k)) (hm : 0 ≤ m) : IsVolumeGroundState Φ d F ψ where
  norm_eq_one := h.norm_eq_one
  exists_energy := ⟨E, h.eigen, fun _ hy ↦
    h.mul_norm_sq_le_energy (Interaction.isSelfAdjoint_hamiltonianOn hsa F) hm hy.1⟩

variable (h𝔄 : 𝔄.IsCommutantNet) (hm : 0 ≤ m) {ι : Type*} {l : Filter ι} [l.NeBot]
  {F : ι → Finset K} (hF : Tendsto F l atTop) {ψ : ι → ℓ²(X, ℂ)}
  (hψ : ∀ i, ∃ E, IsGappedGroundState d (Φ.hamiltonianOn (F i)) (ψ i) E m)
  {ω : starQuasiLocal h𝔄 →L[ℂ] ℂ} (hlim : ∀ A, Tendsto (fun i ↦ vectorState _ (ψ i) A) l (𝓝 (ω A)))

include hm hF hψ hlim

/-- **The gap in infinite volume, in terms of the dynamics.** A limit of ground states of finite
volumes with gaps of at least `m` has the gap `m` for the dynamics in infinite volume. -/
theorem hasGap_of_tendsto [Countable X] [l.IsCountablyGenerated] (hΦ : Φ.IsUniform n q J)
    (hd : IsOnSite 𝔄 d) : HasGap (fun t A ↦ limitDynamics h𝔄 hΦ hd t A) ω m := by
  intro A B f ε hf hf0
  have hψ' : ∀ i, IsVolumeGroundState Φ d (F i) (ψ i) := fun i ↦
    (hψ i).elim fun _ h ↦ h.isVolumeGroundState hΦ.isSelfAdjoint_term hm
  refine le_of_tendsto (x := l) (f := fun i ↦ ‖∫ t, f t * (vectorFunctional (ψ i)
    ((A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) *
      localDynamics d hΦ.isSelfAdjoint_term (F i) t (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) -
        vectorFunctional (ψ i) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) *
          vectorFunctional (ψ i) (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)))‖) (Tendsto.norm ?_)
    (Eventually.of_forall fun i ↦ ?_)
  · have h1 : ∀ i (C : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)), ‖vectorFunctional (ψ i) C‖ ≤ ‖C‖ := fun i C ↦ by
      simpa [(hψ' i).norm_eq_one] using norm_vectorFunctional_apply_le (ψ i) C
    refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f t‖ *
      (‖(A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))‖ * ‖(B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))‖ +
        ‖(A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))‖ * ‖(B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))‖))
      (Eventually.of_forall fun i ↦ ?_) (Eventually.of_forall fun i ↦ ae_of_all _ fun t ↦ ?_)
      (hf.norm.mul_const _) (ae_of_all _ fun t ↦ ?_)
    · refine hf.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_)
      have h2 : Continuous fun t ↦ localDynamics d hΦ.isSelfAdjoint_term (F i) t
        (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (ψ i) := continuous_heisenberg_apply _ _ _ (ψ i)
      exact (Continuous.inner continuous_const
        ((A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)).continuous.comp h2)).sub continuous_const
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
      · refine (h1 i _).trans ((norm_mul_le _ _).trans (le_of_eq ?_))
        rw [norm_localDynamics]
      · rw [norm_mul]
        exact mul_le_mul (h1 i _) (h1 i _) (norm_nonneg _) (norm_nonneg _)
    · exact ((tendsto_vectorFunctional_mul_localDynamics h𝔄 hΦ hd hF hψ' hlim t A B).sub
        ((hlim A).mul (hlim B))).const_mul _
  · obtain ⟨E, hE⟩ := hψ i
    exact hE.hasGap (Interaction.isSelfAdjoint_hamiltonianOn hΦ.isSelfAdjoint_term (F i)) _ _ f ε hf
      hf0

omit hm in
/-- **The gap in infinite volume, in terms of commutators.** Let `ω` be a limit of ground states of
finite volumes with gaps of at least `m`. Let `A` be localized in the region `Y` with a bounded
commutator `D = [d, A]`, and let the finite set `T` contain all terms whose supports meet `Y`. Then
`ω(A* [H, A]) ≥ m (ω(A* A) - |ω(A)|²)` for the commutator `[H, A] = D + Σ_{k ∈ T} [h_k, A]` with the
formal Hamiltonian of the infinite system. -/
theorem mul_variance_le_of_tendsto [DecidableEq X] (hsa : ∀ k, IsSelfAdjoint (Φ.term k))
    {A D : starQuasiLocal h𝔄} {Y : Finset V} (hA : (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) ∈ 𝔄.region Y)
    (hD : IsDiagCommutator d (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) D) {T : Finset K}
    (hT : ∀ k ∉ T, Disjoint (S k) Y) :
    m * (ω (star A * A) - ‖ω A‖ ^ 2) ≤
      ω (star A * (D + (termsOn Φ h𝔄 T * A - A * termsOn Φ h𝔄 T))) := by
  have h1 : Tendsto (fun i ↦ (m : ℂ) * (vectorState _ (ψ i) (star A * A) -
      (‖vectorState (starQuasiLocal h𝔄) (ψ i) A‖ : ℂ) ^ 2)) l
        (𝓝 (m * (ω (star A * A) - (‖ω A‖ : ℂ) ^ 2))) :=
    ((hlim (star A * A)).sub
      (((Complex.continuous_ofReal.tendsto _).comp (hlim A).norm).pow 2)).const_mul _
  refine le_of_tendsto_of_tendsto h1 (hlim _) ((hF.eventually_ge_atTop T).mono fun i hi ↦ ?_)
  obtain ⟨E, hE⟩ := hψ i
  have h2 := hE.mul_variance_le (Interaction.isSelfAdjoint_hamiltonianOn hsa (F i)) hD
  rw [hamiltonianOn_mul_sub_mul hA hT hi] at h2
  exact h2

omit hm in
/-- `LGT.mul_variance_le_of_tendsto` for a commutator `[d, A]` that is the commutator `[B, A]` with
a local observable `B`: `ω(A* [h, A]) ≥ m (ω(A* A) - |ω(A)|²)` for `h = B + Σ_{k ∈ T} h_k`. -/
theorem mul_variance_le_of_tendsto_of_local [DecidableEq X] (hsa : ∀ k, IsSelfAdjoint (Φ.term k))
    {A B : starQuasiLocal h𝔄} {Y : Finset V} (hA : (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) ∈ 𝔄.region Y)
    (hB : IsDiagCommutator d (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))
      ((B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) * A - A * B)) {T : Finset K}
    (hT : ∀ k ∉ T, Disjoint (S k) Y) :
    m * (ω (star A * A) - ‖ω A‖ ^ 2) ≤
      ω (star A * ((B + termsOn Φ h𝔄 T) * A - A * (B + termsOn Φ h𝔄 T))) := by
  have h1 := mul_variance_le_of_tendsto h𝔄 hF hψ hlim hsa (D := B * A - A * B) hA hB hT
  refine h1.trans_eq ?_
  rw [add_mul B, mul_add A, add_sub_add_comm]

end LGT
