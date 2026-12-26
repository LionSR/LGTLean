/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LocalPerturbation

/-!
# The limit of infinite volume of gapped ground states

Let `Φ` be an interaction with infinitely many terms `h_k` and an unbounded on-site term `d`, and
let `H_F = d + Σ_{k ∈ F} h_k`, for every finite set `F` of terms, have a normalized ground state
`ψ_F` with a gap of at least `m > 0` that does not depend on `F`. By compactness there are sequences
of volumes along which the mean values of all local observables converge. Here the terms are, in
addition, small compared with the gap, `‖h_k‖ ≤ m/4`, and the number of terms at a given distance
grows so slowly that `Σ_j e^{-μ r(j)} < ∞`, where `r(j)` is a number of steps needed to reach `h_j`
from a finite region and `μ` is the rate of `LGT.norm_vectorFunctional_insert_sub_le`. Then **the
mean values converge along all finite sets `F`** (`LGT.exists_tendsto_vectorState`): the state in
infinite volume does not depend on the choice of the volumes. For an operator `A` localized in the
region `Y` the error of a finite volume is at most

`|ω(A) - ⟨ψ_F, A ψ_F⟩| ≤ 8 ‖A‖ Σ_{j ∉ F} e^{-μ r(j)}`

(`LGT.norm_sub_vectorState_le_tsum`).

For quantum spin systems with a gap along a path of Hamiltonians S. Bachmann, S. Michalakis,
B. Nachtergaele and R. Sims, arXiv:1102.0842, Theorem 5.5, prove that the flow which connects the
ground states of the finite volumes along the path has a limit in infinite volume and maps the
limits of ground states at one end to those at the other. The statement here is a different one: the
volume changes, not the interaction, there is no path, and the on-site terms are unbounded. It, the
condition `‖h_k‖ ≤ m/4` and the constants are the library's own. The statement says that the *limits
of ground states of finite volumes with these boundary conditions* agree. It does not say that there
are no other ground states in infinite volume.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main results

* `LGT.exists_tendsto_vectorState` — **the limit along all finite sets of terms**.
* `LGT.norm_sub_vectorState_le_tsum` — the error of a finite volume.
-/

open Filter Finset ManyBody Topology
open scoped lp

noncomputable section

namespace LGT

open FluxTail LocalNet

variable {X V K : Type*} [Countable X] {𝔄 : LocalNet ℂ V (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))}
  {S : K → Finset V} {Φ : 𝔄.Interaction S} {d : X → ℝ} {n q : ℕ} {J m : ℝ} [DecidableEq K]
  [IsLocallyFinite S] (h𝔄 : 𝔄.IsCommutantNet) {ψ : Finset K → ℓ²(X, ℂ)}
  (hψ : ∀ F, ∃ E, IsGappedGroundState d (Φ.hamiltonianOn F) (ψ F) E m) (hm : 0 < m)
  (hΦ : Φ.IsUniform n q J) (hJm : 4 * J ≤ m) (hn : 0 < n) (hq : 0 < q) (hd : IsOnSite 𝔄 d)

include hψ hm hΦ hJm hn hq hd

/-- **The limit of infinite volume exists.** Let every `H_F = d + Σ_{k ∈ F} h_k` have a normalized
ground state `ψ_F` with a gap of at least `m > 0`, let the terms have norm at most `J ≤ m/4`, at
most `q` sites in every support and every site in at most `n` supports. For every finite region `Y`
let there be numbers `r(j)` such that `h_j` is not reached from `Y` in fewer than `r(j)` steps
through overlapping supports, and `Σ_j e^{-μ r(j)} < ∞` for `μ = m²/(m² + 2 v²)`, `v = 2 e q n J`.
Then the states `⟨ψ_F, · ψ_F⟩` converge on all quasi-local operators along the directed set of all
finite sets `F` of terms. -/
theorem exists_tendsto_vectorState
    (hsum : ∀ Y : Finset V, ∃ r : K → ℕ, (∀ j, j ∉ ball S Y (r j)) ∧ Summable fun j ↦
      Real.exp (-(r j * (m ^ 2 / (m ^ 2 + 2 * (2 * Real.exp 1 * q * (n * J)) ^ 2))))) :
    ∃ ω : starQuasiLocal h𝔄 →L[ℂ] ℂ,
      ∀ A, Tendsto (fun F ↦ vectorState (starQuasiLocal h𝔄) (ψ F) A) atTop (𝓝 (ω A)) := by
  have h1 : ∀ F, ‖ψ F‖ = 1 := fun F ↦ (hψ F).elim fun _ h ↦ h.norm_eq_one
  have h2 : ∀ F C, ‖vectorFunctional (ψ F) C‖ ≤ ‖C‖ := fun F C ↦
    ((vectorFunctional (ψ F)).le_opNorm C).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((norm_vectorFunctional_le _).trans_eq (by rw [h1, one_pow])))
  -- the mean values converge
  have h3 : ∀ A : starQuasiLocal h𝔄, ∃ z,
      Tendsto (fun F ↦ vectorState (starQuasiLocal h𝔄) (ψ F) A) atTop (𝓝 z) := fun A ↦ by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_)
    obtain ⟨Y, B, hB, hAB⟩ := exists_norm_sub_lt h𝔄 A.2 (by positivity : 0 < ε / 4)
    obtain ⟨r, hr, hs⟩ := hsum Y
    obtain ⟨F₀, hF₀⟩ := summable_iff_vanishing_norm.1 hs (ε / (4 * (8 * ‖B‖ + 1))) (by positivity)
    refine ⟨F₀, fun F hF ↦ ?_⟩
    have h4 := norm_vectorFunctional_sub_le_of_subset hψ hm hΦ hJm hn hq hd hB hr hF
    have h5 := (le_abs_self _).trans_lt (hF₀ (F \ F₀) sdiff_disjoint)
    have h6 : 8 * ‖B‖ * (ε / (4 * (8 * ‖B‖ + 1))) ≤ ε / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [norm_nonneg B]
    have h7 := h4.trans ((mul_le_mul_of_nonneg_left h5.le (by positivity)).trans h6)
    have h8 := h2 F (A - B)
    have h9 := h2 F₀ (A - B)
    rw [map_sub] at h8 h9
    change dist (vectorFunctional (ψ F) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)))
      (vectorFunctional (ψ F₀) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) < ε
    rw [dist_eq_norm]
    calc _ = ‖(vectorFunctional (ψ F) A - vectorFunctional (ψ F) B) +
          (vectorFunctional (ψ F) B - vectorFunctional (ψ F₀) B) -
            (vectorFunctional (ψ F₀) A - vectorFunctional (ψ F₀) B)‖ := by
          congr 1
          ring
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ < ε := by linarith
  choose f hf using h3
  have h4 : Tendsto (fun F A ↦
      (vectorState (starQuasiLocal h𝔄) (ψ F) : starQuasiLocal h𝔄 →ₗ[ℂ] ℂ) A) atTop (𝓝 f) :=
    tendsto_pi_nhds.2 hf
  exact ⟨(linearMapOfTendsto f _ h4).mkContinuous 1 fun A ↦ by
    rw [one_mul]
    exact le_of_tendsto' (hf A).norm fun F ↦ h2 F A, hf⟩

/-- **The error of a finite volume.** Let `ω` be the limit of the ground states along all finite
sets of terms, under the assumptions of `LGT.exists_tendsto_vectorState`. For every finite set `F`
of terms and every operator `A` localized in `Y`,
`|ω(A) - ⟨ψ_F, A ψ_F⟩| ≤ 8 ‖A‖ Σ_{j ∉ F} e^{-μ r(j)}`. -/
theorem norm_sub_vectorState_le_tsum {ω : starQuasiLocal h𝔄 →L[ℂ] ℂ}
    (hω : ∀ A, Tendsto (fun F ↦ vectorState (starQuasiLocal h𝔄) (ψ F) A) atTop (𝓝 (ω A)))
    {Y : Finset V} {r : K → ℕ} (hr : ∀ j, j ∉ ball S Y (r j)) (hs : Summable fun j ↦
      Real.exp (-(r j * (m ^ 2 / (m ^ 2 + 2 * (2 * Real.exp 1 * q * (n * J)) ^ 2)))))
    {A : starQuasiLocal h𝔄} (hA : (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) ∈ 𝔄.region Y) (F : Finset K) :
    ‖ω A - vectorState (starQuasiLocal h𝔄) (ψ F) A‖ ≤ 8 * ‖A‖ * ∑' j : ((F : Set K)ᶜ : Set K),
      Real.exp (-(r j * (m ^ 2 / (m ^ 2 + 2 * (2 * Real.exp 1 * q * (n * J)) ^ 2)))) := by
  refine le_of_tendsto ((hω A).sub_const _).norm ?_
  filter_upwards [eventually_ge_atTop F] with G hG
  refine (norm_vectorFunctional_sub_le_of_subset hψ hm hΦ hJm hn hq hd hA hr hG).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h1 := hs.sum_add_tsum_compl (s := F)
  have h2 := hs.sum_le_tsum G fun _ _ ↦ (Real.exp_nonneg _)
  have h3 := sum_sdiff hG (f := fun j ↦
    Real.exp (-(r j * (m ^ 2 / (m ^ 2 + 2 * (2 * Real.exp 1 * q * (n * J)) ^ 2)))))
  linarith

end LGT
