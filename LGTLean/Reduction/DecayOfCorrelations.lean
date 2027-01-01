/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ExponentialClustering
import LGTLean.Reduction.InfiniteVolumeGap

/-!
# Exponential decay of correlations in ground states with a gap

Let `H_F = d + Σ_{k ∈ F} h_k` on `ℓ²(X)` with an arbitrary on-site term `d`, which may be unbounded,
and self-adjoint terms `h_k` of norm at most `J` with at most `q` sites in every support, every site
in at most `n` supports. Let `A` and `B` be bounded operators localized in the disjoint finite
regions `Z` and `Y`, and let no term reached from `Y` in fewer than `r ≥ 1` steps through
overlapping supports have a site in `Z`. With `v = 2 e q n J`,

`|ω(A B) - ω(A) ω(B)| ≤ ‖A‖ ‖B‖ (1 + |Z| √r) e^{-r m²/(m² + 2 v²)}`

* for the ground state `ω` of `H_F` if it has the gap `m > 0`
  (`LGT.FluxTail.IsGappedGroundState.norm_vectorFunctional_mul_sub_le`); neither `d` nor the number
  of the terms in `F` enters,
* for every limit `ω` of ground states of finite sets `F_i` of terms with gaps of at least `m`
  (`LGT.norm_mul_sub_le_of_tendsto`),
* for every ground state `ω` with the gap `m` for the dynamics in infinite volume, in the sense of
  `ManyBody.IsGroundState` and `ManyBody.HasGap` (`LGT.norm_mul_sub_le_of_hasGap`).

The bound is `ManyBody.HasGap.norm_apply_mul_sub_le_exp` with the Lieb–Robinson bound for arbitrary
on-site terms. For quantum spin systems it is known, see that file; the constants are the library's
own and not optimal. The statements mention no gauge theory; the file moves to QICLean with
`ManyBody.LocalNet`.

## Main results

* `LGT.FluxTail.IsGappedGroundState.norm_vectorFunctional_mul_sub_le`,
  `LGT.norm_mul_sub_le_of_tendsto`, `LGT.norm_mul_sub_le_of_hasGap` — **exponential decay of
  correlations**.
-/

open Filter Finset ManyBody Topology
open scoped ComplexOrder lp

noncomputable section

namespace LGT

open FluxTail LocalNet

variable {X V K : Type*} {𝔄 : LocalNet ℂ V (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))} {S : K → Finset V}
  {Φ : 𝔄.Interaction S} {d : X → ℝ} {n q : ℕ} {J m : ℝ}
  {A B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Y Z : Finset V} {r : ℕ}

/-- The state of an eigenvector is invariant under the dynamics. -/
theorem FluxTail.vectorFunctional_heisenberg {V : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} (hV : IsSelfAdjoint V)
    {ψ : ℓ²(X, ℂ)} {E : ℝ} (h : ∀ x, d x * ψ x + V ψ x = E * ψ x) (t : ℝ)
    (C : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    vectorFunctional ψ (heisenberg d hV t C) = vectorFunctional ψ C := by
  rw [vectorFunctional_apply, inner_heisenberg, propagator_apply_of_eigen _ h, map_smul,
    inner_smul_left, inner_smul_right, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, vectorFunctional_apply]
  simp

variable [DecidableEq K] [IsLocallyFinite S]

/-- The Lieb–Robinson bound in the form used for the decay of correlations. -/
private theorem lie_bound_le (hJ : 0 ≤ J) (t : ℝ) :
    4 * ‖A‖ * ‖B‖ * (Z.card * n * (J * |t|)) *
        ((2 * (q * n) * (J * |t|)) ^ r / (r + 1).factorial) ≤
      4 * ‖A‖ * ‖B‖ * (Z.card * (n * J * |t|)) *
        ((2 * q * (n * J * |t|)) ^ r / r.factorial) := by
  rw [show (Z.card : ℝ) * n * (J * |t|) = Z.card * (n * J * |t|) by ring,
    show 2 * ((q : ℝ) * n) * (J * |t|) = 2 * q * (n * J * |t|) by ring]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    (by positivity)
  exact_mod_cast Nat.factorial_le (Nat.le_succ r)

/-- **Exponential decay of correlations in a finite volume.** Let `ψ` be a ground state with the gap
`m > 0` of `H_F = d + Σ_{k ∈ F} h_k`, `d` an arbitrary on-site term, the `h_k` of norm at most `J`
with at most `q ≥ 1` sites in every support and every site in at most `n` supports. Let `A` and `B`
be localized in the disjoint regions `Z` and `Y`, and let no term reached from `Y` in fewer than
`r ≥ 1` steps have a site in `Z`. Then, with `v = 2 e q n J`,
`|⟨A B⟩ - ⟨A⟩ ⟨B⟩| ≤ ‖A‖ ‖B‖ (1 + |Z| √r) e^{-r m²/(m² + 2 v²)}` in the state `ψ`, uniformly in `F`
and `d`. -/
theorem FluxTail.IsGappedGroundState.norm_vectorFunctional_mul_sub_le [Countable X] {F : Finset K}
    {ψ : ℓ²(X, ℂ)} {E : ℝ} (h : IsGappedGroundState d (Φ.hamiltonianOn F) ψ E m) (hm : 0 < m)
    (hΦ : Φ.IsUniform n q J) (hq : 0 < q) (hd : IsOnSite 𝔄 d) (hA : A ∈ 𝔄.region Z)
    (hB : B ∈ 𝔄.region Y) (hZY : Disjoint Z Y) (hr0 : 0 < r)
    (hr : ∀ k ∈ ball S Y r, Disjoint (S k) Z) :
    ‖vectorFunctional ψ (A * B) - vectorFunctional ψ A * vectorFunctional ψ B‖ ≤
      ‖A‖ * ‖B‖ * (1 + Z.card * √r) *
        Real.exp (-(r * (m ^ 2 / (m ^ 2 + 2 * (2 * Real.exp 1 * q * (n * J)) ^ 2)))) := by
  have hJ := hΦ.bound_nonneg
  have hV := Interaction.isSelfAdjoint_hamiltonianOn hΦ.isSelfAdjoint_term F
  have hc : ∀ C D : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ),
      Continuous fun t ↦ vectorFunctional ψ (C * heisenberg d hV t D) := fun C D ↦ by
    simp only [vectorFunctional_apply, mul_apply_eq_comp]
    exact continuous_const.inner (C.continuous.comp (continuous_heisenberg_apply d hV D ψ))
  have h1 : ‖vectorFunctional ψ‖ ≤ 1 :=
    (norm_vectorFunctional_le ψ).trans_eq (by rw [h.norm_eq_one, one_pow])
  have h2 : ∀ t, vectorFunctional ψ (heisenberg d hV t B * A) =
      vectorFunctional ψ (B * heisenberg d hV (-t) A) := fun t ↦ by
    have h3 : heisenberg d hV t (B * heisenberg d hV (-t) A) = heisenberg d hV t B * A := by
      rw [map_mul, ← heisenberg_add, add_neg_cancel, heisenberg_zero]
    rw [← h3, vectorFunctional_heisenberg hV h.eigen]
  have h3 : ∀ t, ‖vectorFunctional ψ (A * heisenberg d hV t B - heisenberg d hV t B * A)‖ ≤
      4 * ‖A‖ * ‖B‖ * (Z.card * (n * J * |t|)) * ((2 * q * (n * J * |t|)) ^ r / r.factorial) :=
    fun t ↦ ((vectorFunctional ψ).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) h1).trans
        ((norm_lie_localDynamics_le_of_isUniform hΦ hd hA hB hZY F hr t).trans
          (lie_bound_le hJ t)))
  exact (h.hasGap hV).norm_apply_mul_sub_le_exp (A := A) (B := B) (N := Z.card)
    (u := n * J) (q := q) hm h1 (heisenberg_zero d hV B)
    (fun t ↦ (norm_heisenberg d hV t B).le) h2 (hc A B) (hc B A)
    (𝔄.commute_of_disjoint hZY hA hB).eq (Nat.cast_nonneg _) (by positivity) (by exact_mod_cast hq)
    hr0 h3

/-- **Exponential decay of correlations in infinite volume.** Let `ω` be a limit of ground states of
finite sets of terms, all with gaps of at least `m > 0`. Under the assumptions of
`LGT.FluxTail.IsGappedGroundState.norm_vectorFunctional_mul_sub_le` on the terms, the regions and
`r`, `|ω(A B) - ω(A) ω(B)| ≤ ‖A‖ ‖B‖ (1 + |Z| √r) e^{-r m²/(m² + 2 v²)}` with `v = 2 e q n J`. -/
theorem norm_mul_sub_le_of_tendsto [Countable X] (h𝔄 : 𝔄.IsCommutantNet) (hm : 0 < m)
    {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → Finset K} {ψ : ι → ℓ²(X, ℂ)}
    (hψ : ∀ i, ∃ E, IsGappedGroundState d (Φ.hamiltonianOn (F i)) (ψ i) E m)
    {ω : starQuasiLocal h𝔄 →L[ℂ] ℂ}
    (hlim : ∀ A, Tendsto (fun i ↦ vectorState _ (ψ i) A) l (𝓝 (ω A)))
    (hΦ : Φ.IsUniform n q J) (hq : 0 < q) (hd : IsOnSite 𝔄 d) {A B : starQuasiLocal h𝔄}
    (hA : (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) ∈ 𝔄.region Z)
    (hB : (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) ∈ 𝔄.region Y) (hZY : Disjoint Z Y) (hr0 : 0 < r)
    (hr : ∀ k ∈ ball S Y r, Disjoint (S k) Z) :
    ‖ω (A * B) - ω A * ω B‖ ≤ ‖A‖ * ‖B‖ * (1 + Z.card * √r) *
      Real.exp (-(r * (m ^ 2 / (m ^ 2 + 2 * (2 * Real.exp 1 * q * (n * J)) ^ 2)))) := by
  refine le_of_tendsto ((hlim (A * B)).sub ((hlim A).mul (hlim B))).norm
    (Eventually.of_forall fun i ↦ ?_)
  obtain ⟨E, hE⟩ := hψ i
  exact hE.norm_vectorFunctional_mul_sub_le hm hΦ hq hd hA hB hZY hr0 hr

/-- **A ground state with a gap in infinite volume has exponentially decaying correlations**: the
bound of `LGT.norm_mul_sub_le_of_tendsto` for every ground state `ω` of the dynamics in infinite
volume with the gap `m > 0`. That the norm of the state is at most one follows from its positivity
in the C*-algebra; it is a hypothesis here. -/
theorem norm_mul_sub_le_of_hasGap (h𝔄 : 𝔄.IsCommutantNet) (hm : 0 < m) (hΦ : Φ.IsUniform n q J)
    (hq : 0 < q) (hd : IsOnSite 𝔄 d) {ω : starQuasiLocal h𝔄 →L[ℂ] ℂ} (hω1 : ‖ω‖ ≤ 1)
    (hω : IsGroundState (fun t A ↦ limitDynamics h𝔄 hΦ hd t A) ω)
    (hgap : HasGap (fun t A ↦ limitDynamics h𝔄 hΦ hd t A) ω m)
    (hA : A ∈ 𝔄.region Z) (hB : B ∈ 𝔄.region Y) (hZY : Disjoint Z Y) (hr0 : 0 < r)
    (hr : ∀ k ∈ ball S Y r, Disjoint (S k) Z) :
    ‖ω (⟨A, mem_starQuasiLocal_of_mem_region h𝔄 hA⟩ * ⟨B, mem_starQuasiLocal_of_mem_region h𝔄 hB⟩) -
        ω ⟨A, mem_starQuasiLocal_of_mem_region h𝔄 hA⟩ *
          ω ⟨B, mem_starQuasiLocal_of_mem_region h𝔄 hB⟩‖ ≤
      ‖A‖ * ‖B‖ * (1 + Z.card * √r) *
        Real.exp (-(r * (m ^ 2 / (m ^ 2 + 2 * (2 * Real.exp 1 * q * (n * J)) ^ 2)))) := by
  have hJ := hΦ.bound_nonneg
  set A' : starQuasiLocal h𝔄 := ⟨A, mem_starQuasiLocal_of_mem_region h𝔄 hA⟩ with hA'
  set B' : starQuasiLocal h𝔄 := ⟨B, mem_starQuasiLocal_of_mem_region h𝔄 hB⟩ with hB'
  refine hgap.norm_apply_mul_sub_le_exp (A := A') (B := B') hm hω1 (limitDynamics_zero h𝔄 hΦ hd B')
    (fun t ↦ (norm_limitDynamics h𝔄 hΦ hd t B').le) (fun t ↦ ?_)
    (hω.continuous A' B') (hω.continuous B' A')
    (Subtype.ext (𝔄.commute_of_disjoint hZY hA hB)) (Nat.cast_nonneg _) (by positivity)
    (by exact_mod_cast hq) hr0 fun t ↦ ?_
  · have h1 := hω.invariant t (B' * limitDynamics h𝔄 hΦ hd (-t) A')
    simp only [map_mul, ← limitDynamics_add, add_neg_cancel, limitDynamics_zero] at h1
    exact h1
  · refine (ω.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hω1).trans ?_)
    exact (norm_lie_limitDynamics_le h𝔄 hΦ hd hA hB hZY hr t).trans (lie_bound_le hJ t)

end LGT
