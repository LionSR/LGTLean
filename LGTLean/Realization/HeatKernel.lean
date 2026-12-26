/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CasimirPartition

/-!
# The kernel of a function of the Casimir operator

Let `b_k` be an orthonormal basis of the representative functions of a compact group `G` of matrices
with `C b_k = ev_k b_k` for the Casimir operator `C`. For a finite set `F` of indices that contains
with `k` all `l` with `ev_l = ev_k`, and a function `w`, the kernel

`S(u, v) = Σ_{k ∈ F} w(ev_k) (b_k(u))* b_k(v)`

is invariant: `S(g u, g v) = S(u, v)` (`LGT.RepFunctions.levelKernel_mul_left`), and so
`S(u, u) = Σ_{k ∈ F} w(ev_k)` for all `u` (`LGT.RepFunctions.levelKernel_self`). For
`w(x) = e^{-s x}` these are the partial sums of the heat kernel of the electric energy of a link.
-/

open Matrix MeasureTheory ManyBody

noncomputable section

namespace LGT

namespace RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {T : ι → lieAlgebra D} {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}

/-- The kernel `Σ_{k ∈ F} w(ev_k) (b_k(u))* b_k(v)`. -/
def levelKernel (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (w : ℝ → ℝ) (F : Finset κ)
    (u v : G) : ℂ :=
  ∑ k ∈ F, (w (ev k) : ℂ) * (star ((b k).val u) * (b k).val v)

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
theorem eq_sum_repr_of_mem {F : Finset κ} {f : Space D} (h : ∀ k, b.repr f k ≠ 0 → k ∈ F) :
    f = ∑ k ∈ F, b.repr f k • b k := by
  conv_lhs => rw [← b.linearCombination_repr f, Finsupp.linearCombination_apply]
  exact Finset.sum_subset (fun k hk ↦ h k (Finsupp.mem_support_iff.1 hk)) fun k _ hk ↦ by
    simp only [Finsupp.notMem_support_iff.1 hk, zero_smul]

variable (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
  (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (hT : IsColourBasis T)

include hev hT

omit [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G]
  [IsTopologicalGroup G] [TopologicalSpace G] in
/-- A left translation has matrix elements only between functions of the same energy. -/
theorem ev_eq_of_leftHom {g : G} {k l : κ} (h : b.repr (leftHom D g (b k)) l ≠ 0) :
    ev l = ev k := by
  classical
  have h1 := congrArg (fun f ↦ b.repr f l) (LinearMap.congr_fun (commute_casimir_leftHom hT g).eq
    (b k))
  simp only [mul_apply_eq_comp, hev, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  have h2 : b.repr (casimir T (leftHom D g (b k))) l =
      (ev l : ℂ) * b.repr (leftHom D g (b k)) l := by
    have h3 : casimir T = diagonalEnd b fun k ↦ (ev k : ℂ) := b.ext fun k ↦ by
      rw [hev, diagonalEnd_basis]
    rw [h3, repr_diagonalEnd]
  rw [h2] at h1
  exact_mod_cast mul_right_cancel₀ h h1

include hb

/-- **The kernels are invariant under left translations.** -/
theorem levelKernel_mul_left {F : Finset κ} (hF : ∀ k ∈ F, ∀ l, ev l = ev k → l ∈ F) (w : ℝ → ℝ)
    (g u v : G) : levelKernel b ev w F (g * u) (g * v) = levelKernel b ev w F u v := by
  classical
  -- the matrix elements of the translation by `g⁻¹`
  set M : κ → κ → ℂ := fun l k ↦ b.repr (leftHom D g⁻¹ (b k)) l with hM
  have hMF : ∀ k ∈ F, ∀ l, M l k ≠ 0 → l ∈ F := fun k hk l h ↦
    hF k hk l (ev_eq_of_leftHom hev hT h)
  have hMF' : ∀ l ∈ F, ∀ k, M l k ≠ 0 → k ∈ F := fun l hl k h ↦
    hF l hl k (ev_eq_of_leftHom hev hT h).symm
  have hval : ∀ k ∈ F, ∀ u, (b k).val (g * u) = ∑ l ∈ F, M l k * (b l).val u := fun k hk u ↦ by
    have h1 : (b k).val (g * u) = (leftHom D g⁻¹ (b k)).val u := by
      rw [leftHom_apply, leftTranslate_apply, inv_inv]
    rw [h1, eq_sum_repr_of_mem (hMF k hk)]
    exact sum_smul_apply _ _ _ _
  -- unitarity
  have hinner : ∀ f k, b.repr f k = haarInner μ hD hU (b k) f := fun f k ↦ by
    rw [hb, basisInner_basis_left]
  have hadj : ∀ l k, star (M l k) = b.repr (leftHom D g (b l)) k := fun l k ↦ by
    rw [hM]
    dsimp only
    rw [hinner, hinner, star_haarInner]
    have h2 := haarInner_leftHom μ hD hU g (leftHom D g⁻¹ (b k)) (b l)
    rw [← h2, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have hunit : ∀ l ∈ F, ∀ m, ∑ k ∈ F, star (M l k) * M m k = if l = m then 1 else 0 :=
    fun l hl m ↦ by
      have h1 : b.repr (leftHom D g⁻¹ (leftHom D g (b l))) m = if l = m then 1 else 0 := by
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self,
          Module.Basis.repr_self, Finsupp.single_apply]
      rw [← h1]
      have h2 : ∀ k, b.repr (leftHom D g (b l)) k ≠ 0 → k ∈ F := fun k hk ↦
        hMF' l hl k fun h3 ↦ hk (by rw [← hadj, h3, star_zero])
      rw [eq_sum_repr_of_mem h2, map_sum, map_sum, Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, hadj]
  calc levelKernel b ev w F (g * u) (g * v)
      = ∑ k ∈ F, ∑ l ∈ F, ∑ m ∈ F, (w (ev l) : ℂ) * (star ((b l).val u) * (b m).val v) *
          (star (M l k) * M m k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hval k hk, hval k hk, star_sum, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases h0 : M l k = 0
        · simp [h0]
        · rw [ev_eq_of_leftHom hev hT h0, star_mul']
          ring
    _ = ∑ l ∈ F, ∑ m ∈ F, (w (ev l) : ℂ) * (star ((b l).val u) * (b m).val v) *
          ∑ k ∈ F, star (M l k) * M m k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
    _ = _ := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        simp only [hunit l hl, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq, ite_eq_left hl]

/-- **The kernels are constant on the diagonal.** -/
theorem levelKernel_self {F : Finset κ} (hF : ∀ k ∈ F, ∀ l, ev l = ev k → l ∈ F) (w : ℝ → ℝ)
    (u : G) : levelKernel b ev w F u u = ((∑ k ∈ F, w (ev k) : ℝ) : ℂ) := by
  have h1 : ∀ v, levelKernel b ev w F v v = levelKernel b ev w F u u := fun v ↦ by
    have h2 := levelKernel_mul_left hb hev hT hF w (v * u⁻¹) u u
    rwa [inv_mul_cancel_right] at h2
  have hbo : ∀ k, haarInner μ hD hU (b k) (b k) = 1 := fun k ↦ by
    rw [hb, basisInner_basis_left, Module.Basis.repr_self, Finsupp.single_eq_same]
  have h3 : ∫ v, levelKernel b ev w F v v ∂μ = ((∑ k ∈ F, w (ev k) : ℝ) : ℂ) := by
    simp only [levelKernel]
    rw [integral_finsetSum _ fun k _ ↦ ?_]
    · push_cast
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, ← haarInner_eq μ hD hU, hbo, mul_one]
    · exact (integrable μ hD (conj hU (b k) * b k)).const_mul _
  simp only [h1] at h3
  simpa using h3

end RepFunctions

end LGT
