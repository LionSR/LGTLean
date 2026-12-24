/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.LocalObservables
import LGTLean.Reduction.GaussPenaltyConservation

/-!
# Local observables under the protection of the Gauss laws

Let `G_v` be Gauss laws with integer spectrum over the vertices of a graph, `N = Σ_v c_v G_v` with
integer coefficients, and `H` a self-adjoint sum of terms on connected sets of vertices that need
not be gauge invariant. For `λ ≥ n λ₁` there is a Hamiltonian `D̂` on connected sets of vertices,
whose terms commute with `N`, such that every observable `B` of a region `S₀` evolves under
`λ N + H` as under `λ N + D̂` up to
```
4 ‖B‖ ‖H‖_{κ₀} (2 π / λ + |t| 2^{-n}) |S₀| C (2 + v |t|)^d
```
if the balls of the graph have at most `b (1 + r)^d` vertices
(`LGT.IsGaussFamily.exists_local_approx`). For the penalty `λ Σ_v G_v²` take `G_v²` for `G_v` and
`c = 1` (`LGT.IsGaussFamily.square`). If the coefficients separate the values of the Gauss laws on
the regions with at most `R` vertices, the terms of `D̂` on such regions are gauge invariant
(`LGT.commute_of_separates`), so that `D̂` is a lattice gauge theory up to terms on more than `R`
vertices, of norm at most `3 e^{-κ' (R + 1)} ‖H‖_{κ₀}` per vertex.

**Corrected (false-source, local observables at long times):** arXiv:2007.00668, lines 240–247,
quotes from arXiv:1509.05386, lines 838–848, the bound `K / λ` with `K` independent of `λ` and of
the volume, up to exponentially long times. For general observables this is false; the factor
`(2 + v |t|)^d` is needed. For the Gauss laws themselves a bound uniform in time holds, see
`LGT.IsGaussFamily.linear_protection`. See `docs/paper-gaps/adhh15_local_observables.tex`.

## Main results

* `LGT.IsGaussFamily.exists_local_approx`.
-/

open Finset

namespace LGT

open ManyBody ManyBody.Potential PeriodicAverage

namespace IsGaussFamily

variable {V : Type*} {A : Type*} [CStarAlgebra A] [Fintype V] [DecidableEq V] {𝔄 : LocalNet ℂ V A}
  {G : V → A} (hG : IsGaussFamily 𝔄 G)
include hG

omit [DecidableEq V] in
/-- The evolution under `Σ_v c_v G_v` does not enlarge the region of an observable. -/
theorem flow_linear_mem (c : V → ℤ) {S₀ : Finset V} {B : A} (hB : B ∈ 𝔄.region S₀) (s : ℝ) :
    flow (∑ v, (c v : ℝ) • G v) s B ∈ 𝔄.closure.region S₀ := by
  refine flow_sum_mem_region (T := fun v ↦ {v}) (S := S₀) (fun v ↦ ?_)
    (fun u v ↦ ((hG.commute u v).smul_left _).smul_right _) (𝔄.isClosed_closure S₀)
    (Subset.refl _) (fun v hv ↦ ?_) (𝔄.region_le_closure _ hB) s
  · rw [← Complex.coe_smul]
    exact (𝔄.closure.region {v}).smul_mem (𝔄.region_le_closure _ (hG.mem_region v)) _
  · rwa [disjoint_singleton_left, not_not, ← singleton_subset_iff] at hv

omit [DecidableEq V] in
/-- **Local observables under the linear protection.** Let `H` be a sum of terms on connected
regions of a graph, `n ≥ 1`, `λ ≥ n λ₁` and `0 < μ < κ' < κ₀`. Then there is a self-adjoint `D̂` on
connected regions with `[Σ_v c_v G_v, D̂_Z] = 0` and `‖D̂‖_{κ'} ≤ 3 ‖H‖_{κ₀}` such that for every
region `S₀` around whose sites the balls of radius `r` have at most `b (1 + r)^d` sites, every
`B ∈ 𝔄(S₀)` and every `t` the evolutions of `B` under `λ Σ_v c_v G_v + H` and
`λ Σ_v c_v G_v + D̂` differ by at most
`4 ‖B‖ ‖H‖_{κ₀} (2 π / λ + |t| 2^{-n}) |S₀| C (2 + v |t|)^d`. -/
theorem exists_local_approx {H : Finset V → A} (hH : IsLocal 𝔄 H) (hHs : star H = H)
    {κ₀ κ' lam μ : ℝ} {n : ℕ} (hl : 0 < lam) (hμ0 : 0 < μ) (hμ : μ < κ') (h : κ' < κ₀)
    (hn : 0 < n) (hlam : n * protectionScale H κ₀ κ' ≤ lam) {Γ : SimpleGraph V}
    (hP : SupportedOn (IsConnectedIn Γ) H) (c : V → ℤ) :
    ∃ D' : Finset V → A, IsLocal 𝔄.closure D' ∧ star D' = D' ∧ SupportedOn (IsConnectedIn Γ) D' ∧
      (∀ Z, Commute (∑ v, (c v : ℝ) • G v) (D' Z)) ∧ localNorm κ' D' ≤ 3 * localNorm κ₀ H ∧
      ∀ {S₀ : Finset V} {b : ℝ} {d : ℕ},
        HasBallGrowth Γ S₀ b d →
        ∀ B ∈ 𝔄.region S₀, ∀ t,
          ‖flow (lam • ∑ v, (c v : ℝ) • G v + total H) t B -
              flow (lam • ∑ v, (c v : ℝ) • G v + total D') t B‖ ≤
            4 * ‖B‖ * localNorm κ₀ H * (2 * Real.pi / lam + |t| * (1 / 2) ^ n) *
              (#S₀ * coneVolume b μ d (lrVelocity (3 * localNorm κ₀ H) κ' μ * |t|)) := by
  classical
  have hκ' : 0 ≤ κ' := (hμ0.trans hμ).le
  set C := hG.linearSolution c with hC
  have hstar : C.IsStar := hG.isStar_linearSolution c
  have hs : n * C.scale H κ₀ κ' ≤ lam :=
    mul_scale_le_of_protectionScale one_pos (by ring) C.toLocalSplitting H h (by rwa [one_mul])
  have hu : ∀ Z₁ Z₂, IsConnectedIn Γ Z₁ → IsConnectedIn Γ Z₂ → ¬Disjoint Z₁ Z₂ →
      IsConnectedIn Γ (Z₁ ∪ Z₂) := fun _ _ ↦ IsConnectedIn.union
  have hHl : IsLocal 𝔄.closure H := fun Z ↦ 𝔄.region_le_closure Z (hH Z)
  obtain ⟨h1, h2⟩ := localNorm_parts_le C.toLocalSplitting κ₀ H
  have h3 := localNorm_nonneg κ₀ H
  have h4 := localNorm_nonneg κ₀ (fun Z ↦ H Z - C.diag Z (H Z))
  have h5 := localNorm_nonneg κ₀ (fun Z ↦ C.diag Z (H Z))
  refine ⟨C.diagPot lam H n, C.isLocal_diagPot 𝔄.isClosed_closure hHl n, hstar.star_diagPot hHs n,
    (C.supportedOn_pairPot hP hu n).1,
    fun Z ↦ C.commute_diagPot 𝔄.isClosed_closure hHl n (Subset.refl Z),
    (C.localNorm_diagPot_le_add hl hκ' h hn hs).trans (by linarith),
    fun {S₀ b d} hball B hB t ↦ ?_⟩
  have hω := isSlowWeight_distWeight (Γ := Γ) hμ0.le S₀
  have h0 := CommutatorSolution.norm_flow_sub_flow_effective_le (Λ := univ) hstar
    (hG.isSelfAdjoint_linear c) 𝔄.isClosed_closure hHl hHs hl hκ' h hn hs (.of_finite _ _ _) hω hμ
    hP hu (hG.flow_linear_mem c hB) t
  rw [totalOn_univ, totalOn_univ] at h0
  refine h0.trans ?_
  have h6 := (coneSum_mono hω.nonneg (mul_le_mul_of_nonneg_right
    (lrRate_mono (show localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) +
      localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) ≤ 3 * localNorm κ₀ H by linarith) hμ)
        (abs_nonneg t))).trans
      (coneSum_lrRate_le (by positivity) hμ0 hμ hball univ t)
  have h7 := coneSum_nonneg (Λ := univ) hω.nonneg (lrRate (localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) +
    localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z))) κ' μ * |t|)
  have hπ := Real.pi_pos
  calc _ ≤ 2 * ‖B‖ * (2 * localNorm κ₀ H) * (4 * (Real.pi / 2) / lam + |t| * (1 / 2) ^ n) *
        (#S₀ * coneVolume b μ d (lrVelocity (3 * localNorm κ₀ H) κ' μ * |t|)) :=
        mul_le_mul (by gcongr) h6 h7 (by positivity)
    _ = _ := by ring

end IsGaussFamily

end LGT
