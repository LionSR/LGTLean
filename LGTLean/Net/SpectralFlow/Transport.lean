/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.Norm.MatrixToEuclidean
import LGTLean.Net.SpectralFlow.Bands
import QICLean.Analysis.FunctionalCalculus.ModularExpectation

/-!
# Spectral transport by products of unitaries

Along the straight path with tangent `B`, take successive steps of size `1/N` with the
instantaneous generator. The distance to the low space at the end is at most
`(m₁² + m₂) ‖B‖² / N` on unit ground vectors. The intermediate low spaces can have arbitrary
internal degeneracies. No regularity of the given eigenvectors or their energies is required.

Any accumulation point transports the initial ground space into the final low space. This
formulation keeps estimates uniform in the subdivision available for the locality proof.
This file belongs with the filters in QICLean once the transport interface is stable.
-/

open Matrix SpectralFilter LGT Filter Topology
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.SpectralFlow

variable {n : Type*} [Fintype n] [DecidableEq n] {H : ℝ → Matrix n n ℂ} {B U : Matrix n n ℂ}
  {p : ℕ} {s d : ℝ}

/-- The first `j` factors of the transport, in chronological order from right to left. -/
def walk (p : ℕ) (s : ℝ) (H : ℝ → Matrix n n ℂ) (B : Matrix n n ℂ) (d : ℝ) :
    ℕ → Matrix n n ℂ
  | 0 => 1
  | j + 1 => hermitianUnitaryPath (generator p s (H (j * d)) B) d * walk p s H B d j

theorem walk_mem_unitary (p : ℕ) (s : ℝ) (hH : ∀ t, (H t).IsHermitian) (hB : B.IsHermitian)
    (d : ℝ) (j : ℕ) : walk p s H B d j ∈ unitary (Matrix n n ℂ) := by
  induction j with
  | zero => exact one_mem _
  | succ j ih =>
    exact mul_mem (hermitianUnitaryPath_mem_unitary
      (generator_selfAdjoint p s (hH (j * d)) hB) d) ih

/-- A norm limit along a subsequence of uniform subdivisions. -/
def IsTransport (p : ℕ) (s : ℝ) (H : ℝ → Matrix n n ℂ) (B U : Matrix n n ℂ) : Prop :=
  U ∈ unitary (Matrix n n ℂ) ∧ ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
    Tendsto (fun k ↦ walk p s H B (1 / (φ k : ℝ)) (φ k)) atTop (𝓝 U)

/-- **Existence of a transport**, without a gap assumption. -/
theorem exists_transport (p : ℕ) (s : ℝ) (hH : ∀ t, (H t).IsHermitian) (hB : B.IsHermitian) :
    ∃ U, IsTransport p s H B U := by
  let f := fun N : ℕ ↦ walk p s H B (1 / (N : ℝ)) N
  have hf (N) : f N ∈ unitary (Matrix n n ℂ) := walk_mem_unitary p s hH hB _ _
  have hball (N) : f N ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact CStarRing.norm_le_one_of_mem_unitary (hf N)
  obtain ⟨U, -, φ, hm, ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hball
  refine ⟨U, ?_, φ, hm.tendsto_atTop, ht⟩
  rw [Unitary.mem_iff]
  exact ⟨tendsto_nhds_unique (ht.star.mul ht) (tendsto_const_nhds.congr fun k ↦
    (Unitary.star_mul_self_of_mem (hf (φ k))).symm),
    tendsto_nhds_unique (ht.mul ht.star) (tendsto_const_nhds.congr fun k ↦
      (Unitary.mul_star_self_of_mem (hf (φ k))).symm)⟩

theorem norm_apply_unitary_le (hU : U ∈ unitary (Matrix n n ℂ)) (x : EuclideanSpace ℂ n) :
    ‖toEuclideanLin U x‖ ≤ ‖x‖ :=
  (Matrix.norm_toEuclideanLin_apply_le U x).trans (mul_le_of_le_one_left (norm_nonneg _)
    (CStarRing.norm_le_one_of_mem_unitary hU))

/-- A unitary within `ε` of a map from `W` to `W'` increases the distance by at most `ε ‖x‖`. -/
theorem projection_error_le {F : Matrix n n ℂ} {ε : ℝ}
    {W W' : Submodule ℂ (EuclideanSpace ℂ n)} (hU : U ∈ unitary (Matrix n n ℂ))
    (hF : W ≤ W'.comap (toEuclideanLin F)) (hε : ‖U - F‖ ≤ ε) (x : EuclideanSpace ℂ n) :
    ‖toEuclideanLin U x - W'.starProjection (toEuclideanLin U x)‖ ≤
      ‖x - W.starProjection x‖ + ε * ‖x‖ := by
  let y := W.starProjection x
  have hy : toEuclideanLin F y ∈ W' := hF (W.starProjection_apply_mem x)
  rw [Submodule.starProjection_minimal]
  refine (ciInf_le (f := fun z : W' ↦ ‖toEuclideanLin U x - z‖)
    ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩ ⟨_, hy⟩).trans ?_
  change ‖toEuclideanLin U x - toEuclideanLin F y‖ ≤ _
  have h1 : toEuclideanLin U x - toEuclideanLin F y =
      toEuclideanLin U (x - y) + toEuclideanLin (U - F) y := by
    rw [map_sub, map_sub, LinearMap.sub_apply]
    abel
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add (norm_apply_unitary_le hU _) ?_)
  exact (Matrix.norm_toEuclideanLin_apply_le _ _).trans (mul_le_mul hε (W.norm_starProjection_apply_le x)
    (norm_nonneg _) ((norm_nonneg _).trans hε))

variable {J : Type*} [Nonempty J] {E : ℝ → ℝ}
  {W : ℝ → Submodule ℂ (EuclideanSpace ℂ n)}

/-- **Finite subdivision error.** Only positive parameters need a gap. At zero one can take
any subspace of the ground space. -/
theorem walk_error_le (hp : 1 ≤ p) (hs : 0 < s) (hH : ∀ t, (H t).IsHermitian)
    (hB : B.IsHermitian) (hpath : ∀ t d : ℝ, H (t + d) = H t + d • B)
    (hmin : ∀ x, E 0 * ‖x‖ ^ 2 ≤ (⟪x, toEuclideanLin (H 0) x⟫_ℂ).re)
    (hzero : W 0 ≤ groundSpace (H 0) (E 0))
    (hW : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ v : J → EuclideanSpace ℂ n,
      W t = Submodule.span ℂ (Set.range v) ∧ IsGappedVacua (H t) v (E t) s (4 * s))
    (hd : 0 < d) (hd' : d * ‖B‖ ≤ s) {x : EuclideanSpace ℂ n} (hx : x ∈ W 0)
    (j : ℕ) (hj : j * d ≤ 1) :
    ‖toEuclideanLin (walk p s H B d j) x -
      (W (j * d)).starProjection (toEuclideanLin (walk p s H B d j) x)‖ ≤
        j * (((moment p s 1 ^ 2 + moment p s 2) * ‖B‖ ^ 2) * d ^ 2) * ‖x‖ := by
  induction j with
  | zero =>
    simp only [walk, toLpLin_one, LinearMap.id_apply, Nat.cast_zero, zero_mul,
      Submodule.starProjection_eq_self_iff.2 hx, sub_self, norm_zero, le_refl]
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hj
    let t := (j : ℝ) * d
    have ht : 0 ≤ t := by unfold t; positivity
    obtain ⟨v, hv, hgap⟩ := hW (t + d) ⟨by linarith, hj⟩
    have h1 : (∀ y, E t * ‖y‖ ^ 2 ≤ (⟪y, toEuclideanLin (H t) y⟫_ℂ).re) ∧
        W t ≤ Submodule.span ℂ
          {y | ∃ r : ℝ, r ≤ E t + s ∧ toEuclideanLin (H t) y = (r : ℂ) • y} := by
      rcases ht.eq_or_lt with ht | ht
      · rw [← ht]
        refine ⟨hmin, fun y hy ↦ Submodule.subset_span ⟨E 0, by linarith, ?_⟩⟩
        exact mem_groundSpace_iff.1 (hzero hy)
      · obtain ⟨w, hw, h⟩ := hW t ⟨ht, (le_add_of_nonneg_right hd.le).trans hj⟩
        rw [hw]
        exact ⟨h.le_inner (by positivity), h.le_span_low (by linarith)⟩
    have h2 : ‖H t - H (t + d)‖ ≤ s := by
      rw [hpath, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hd.le]
      exact hd'
    have h3 := IsGappedVacua.mapsTo_balancedIntertwiner hp hs (hH t) hgap h1.1 h2 h1.2
    rw [← hv, hpath] at h3
    have h4 := projection_error_le (hermitianUnitaryPath_mem_unitary
      (generator_selfAdjoint p s (hH t) hB) d) h3
      (norm_step_sub_intertwiner_le hp hs (hH t) hB d) (toEuclideanLin (walk p s H B d j) x)
    rw [walk, toEuclideanLin_mul_apply, Nat.cast_succ, add_mul _ 1 d, one_mul]
    refine h4.trans ((add_le_add (ih (by linarith)) (mul_le_mul_of_nonneg_left
      (norm_apply_unitary_le (walk_mem_unitary p s hH hB d j) x) ?_)).trans (le_of_eq (by ring)))
    have := moment_nonneg p s 2
    positivity

omit [Nonempty J] in
private theorem mem_of_limit {M : ℕ → Matrix n n ℂ} (hlim : Tendsto M atTop (𝓝 U))
    (K : Submodule ℂ (EuclideanSpace ℂ n)) (x : EuclideanSpace ℂ n)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (A : ℝ)
    (h : ∀ᶠ k in atTop, ‖toEuclideanLin (M k) x - K.starProjection (toEuclideanLin (M k) x)‖ ≤
      A / (φ k : ℝ)) : toEuclideanLin U x ∈ K := by
  let err := fun M : Matrix n n ℂ ↦
    ‖toEuclideanLin M x - K.starProjection (toEuclideanLin M x)‖
  have hc : Continuous fun M : Matrix n n ℂ ↦ toEuclideanLin M x :=
    ((LinearMap.applyₗ x).comp toEuclideanLin.toLinearMap).continuous_of_finiteDimensional
  have he : Continuous err := (hc.sub (K.starProjection.continuous.comp hc)).norm
  have h1 : err U ≤ 0 := le_of_tendsto_of_tendsto (he.continuousAt.tendsto.comp hlim)
    ((tendsto_const_div_atTop_nhds_zero_nat A).comp hφ) h
  exact Submodule.starProjection_eq_self_iff.1 (sub_eq_zero.1
    (norm_le_zero_iff.1 h1)).symm

/-- **A limit of the products carries every initial ground vector into the final band.** -/
theorem IsTransport.mapsTo (hU : IsTransport p s H B U)
    (hp : 1 ≤ p) (hs : 0 < s) (hH : ∀ t, (H t).IsHermitian)
    (hB : B.IsHermitian) (hpath : ∀ t d : ℝ, H (t + d) = H t + d • B)
    (hmin : ∀ x, E 0 * ‖x‖ ^ 2 ≤ (⟪x, toEuclideanLin (H 0) x⟫_ℂ).re)
    (hzero : W 0 ≤ groundSpace (H 0) (E 0))
    (hW : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ v : J → EuclideanSpace ℂ n,
      W t = Submodule.span ℂ (Set.range v) ∧ IsGappedVacua (H t) v (E t) s (4 * s)) :
    W 0 ≤ (W 1).comap (toEuclideanLin U) := by
  obtain ⟨-, φ, hφ, hlim⟩ := hU
  intro x hx
  let A := ((moment p s 1 ^ 2 + moment p s 2) * ‖B‖ ^ 2) * ‖x‖
  refine mem_of_limit hlim (W 1) x hφ A ?_
  have ht := ((tendsto_const_div_atTop_nhds_zero_nat ‖B‖).comp hφ).eventually
    (gt_mem_nhds hs)
  filter_upwards [ht, hφ.eventually (eventually_gt_atTop 0)] with k hk hk0
  have h0 : 0 < (φ k : ℝ) := by exact_mod_cast hk0
  have hd : 1 / (φ k : ℝ) * ‖B‖ ≤ s := by
    rw [one_div_mul_eq_div]
    exact le_of_lt hk
  have heq : (φ k : ℝ) * (1 / (φ k : ℝ)) = 1 := by field_simp
  have h2 := walk_error_le hp hs hH hB hpath hmin hzero hW (by positivity) hd hx (φ k) heq.le
  rw [heq] at h2
  exact h2.trans (le_of_eq (by unfold A; field_simp))
end ManyBody.SpectralFlow

end
