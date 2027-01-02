/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LocalVacuumLimit
import LGTLean.Reduction.SectorBox
import LGTLean.Reduction.SilentBand

/-!
# An isolated band in a part of the system

Two systems contain the same box (`LGT.FluxTail.ContainsBox`), for example a torus and an infinite
lattice, and their interactions act in the box only. The Hamiltonian of the first one has an
isolated band of eigenvalues above its ground state. This file moves the band to the second system,
as a subspace that the time evolution preserves.

* `LGT.boxTransfer`: the partial isometry from the states of the first system to those of the
  second one that moves the extended states of the box. It intertwines the Hamiltonians
  (`LGT.mem_generator_boxTransfer`).
* `LGT.mul_norm_le_of_eigenvectors`: **the distance of a number `λ` to the spectrum in a subspace**,
  in terms of finitely many eigenvalues and of a lower bound on the rest.
* `LGT.PatternGap.IsIsolatedBand.cut_mem`: the projection on the extended states of the box
  preserves the band.
* `LGT.PatternGap.IsIsolatedBand.isMovedBand`: **the band in the second system**
  (`LGT.movedBand`, `LGT.IsMovedBand`), with the rest of the spectrum.
* `LGT.exists_band_part`: **the part in the band of a state of the box, in the second system**.
-/

open ManyBody LGT.FluxTail Module
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

/-! ### The transfer of the states of a box -/

section Transfer

variable {X₁ X₂ Z : Type*} {d₁ : X₁ → ℝ} {d₂ : X₂ → ℝ} {dZ : Z → ℝ} {a₁ a₂ : ℝ}
  {V₁ : ℓ²(X₁, ℂ) →L[ℂ] ℓ²(X₁, ℂ)} {V₂ : ℓ²(X₂, ℂ) →L[ℂ] ℓ²(X₂, ℂ)} {W : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}
  (j₁ : Z ↪ X₁) (j₂ : Z ↪ X₂)

/-- **The transfer of the states of a box** from one system to another. -/
def boxTransfer : ℓ²(X₁, ℂ) →L[ℂ] ℓ²(X₂, ℂ) :=
  (embedL2 j₂).toContinuousLinearMap ∘L
    ContinuousLinearMap.adjoint (embedL2 j₁).toContinuousLinearMap

theorem boxTransfer_apply (ψ : ℓ²(X₁, ℂ)) : boxTransfer j₁ j₂ ψ =
    embedL2 j₂ (ContinuousLinearMap.adjoint (embedL2 j₁).toContinuousLinearMap ψ) := rfl

theorem boxTransfer_embedL2 (φ : ℓ²(Z, ℂ)) : boxTransfer j₁ j₂ (embedL2 j₁ φ) = embedL2 j₂ φ := by
  rw [boxTransfer_apply, ManyBody.adjoint_embedL2_apply]

/-- On the extended states it preserves the scalar products with all states. -/
theorem inner_boxTransfer (ψ : ℓ²(X₁, ℂ)) (φ : ℓ²(Z, ℂ)) :
    ⟪boxTransfer j₁ j₂ ψ, embedL2 j₂ φ⟫_ℂ = ⟪ψ, embedL2 j₁ φ⟫_ℂ := by
  rw [boxTransfer_apply, (embedL2 j₂).inner_map_map]
  exact ContinuousLinearMap.adjoint_inner_left (embedL2 j₁).toContinuousLinearMap φ ψ

theorem norm_boxTransfer_le (ψ : ℓ²(X₁, ℂ)) : ‖boxTransfer j₁ j₂ ψ‖ ≤ ‖ψ‖ := by
  rw [boxTransfer_apply, (embedL2 j₂).norm_map]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg _) (embedL2 j₁).norm_toContinuousLinearMap_le

/-- The transfers in the two directions are adjoint. -/
theorem inner_boxTransfer_right (ψ : ℓ²(X₁, ℂ)) (φ : ℓ²(X₂, ℂ)) :
    ⟪boxTransfer j₁ j₂ ψ, φ⟫_ℂ = ⟪ψ, boxTransfer j₂ j₁ φ⟫_ℂ := by
  rw [boxTransfer_apply, boxTransfer_apply]
  exact (ContinuousLinearMap.adjoint_inner_right (embedL2 j₂).toContinuousLinearMap _ φ).symm.trans
    (ContinuousLinearMap.adjoint_inner_left (embedL2 j₁).toContinuousLinearMap _ ψ)

/-- The states outside the box are not transferred. -/
theorem boxTransfer_cut (ψ : ℓ²(X₁, ℂ)) :
    boxTransfer j₁ j₂ (cut (Set.range j₁) ψ) = boxTransfer j₁ j₂ ψ := by
  rw [boxTransfer_apply, boxTransfer_apply]
  congr 1
  refine lp.ext (funext fun z ↦ ?_)
  rw [adjoint_embedL2_component, adjoint_embedL2_component, cut_apply_of_mem (Set.mem_range_self z)]

variable {j₁ j₂} (hV₁ : IsSelfAdjoint V₁) (hV₂ : IsSelfAdjoint V₂)
  (h₁ : ∀ φ, V₁ (embedL2 j₁ φ) = embedL2 j₁ (W φ))
  (h₂ : ∀ φ, V₂ (embedL2 j₂ φ) = embedL2 j₂ (W φ))
  (hd₁ : ∀ z, d₁ (j₁ z) = dZ z + a₁) (hd₂ : ∀ z, d₂ (j₂ z) = dZ z + a₂)

include h₁ h₂ hd₁ hd₂ in
/-- **The transfer intertwines the Hamiltonians**, up to the difference of the energies. -/
theorem mem_generator_boxTransfer {e₁ e₂ : ℝ} (he : e₁ - a₁ = e₂ - a₂) {x y : ℓ²(X₁, ℂ)}
    (hxy : (x, y) ∈ ((propagatorFlow d₁ hV₁).rotate e₁).generator.graph) :
    (boxTransfer j₁ j₂ x, boxTransfer j₁ j₂ y) ∈
      ((propagatorFlow d₂ hV₂).rotate e₂).generator.graph := by
  rw [mem_generator_rotate_propagatorFlow] at hxy ⊢
  intro k
  by_cases hk : k ∈ Set.range j₂
  · obtain ⟨z, rfl⟩ := hk
    have h3 := congrArg (fun φ : ℓ²(Z, ℂ) ↦ φ z) (adjoint_embedL2_intertwine hV₁ h₁ x)
    dsimp only at h3
    rw [adjoint_embedL2_component] at h3
    rw [boxTransfer_apply, boxTransfer_apply, h₂, embedL2_apply_map, embedL2_apply_map,
      embedL2_apply_map, ← h3, adjoint_embedL2_component, adjoint_embedL2_component, hxy, hd₁, hd₂,
      show e₂ = e₁ - a₁ + a₂ by linarith]
    push_cast
    ring
  · rw [boxTransfer_apply, boxTransfer_apply, h₂, embedL2_apply_of_notMem_range _ hk,
      embedL2_apply_of_notMem_range _ hk, embedL2_apply_of_notMem_range _ hk]
    ring

end Transfer

/-! ### Isolated bands of a unitary group -/

section Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {V : UnitaryFlow E}
  {m : ℕ} {F : Submodule ℂ E} {Ψ : Fin (m + 1) → E} {e : Fin (m + 1) → ℝ} {lam s : ℝ}

/-- **The distance to the spectrum in a subspace.** Let `Ψ_k` be finitely many orthonormal
eigenvectors in `F`, and let `⟨x, A x⟩ ≥ (λ + s) ‖x‖²` for `x ∈ F` orthogonal to them. Then
`‖(A - λ) u‖ ≥ s ‖u‖` for `u ∈ F`, if the eigenvalues of the `Ψ_k` that are not orthogonal to `u`
have a distance of at least `s` from `λ`. -/
theorem mul_norm_le_of_eigenvectors (hF : ∀ k, Ψ k ∈ F) (ho : Orthonormal ℂ Ψ)
    (he : ∀ k, (Ψ k, (e k : ℂ) • Ψ k) ∈ V.generator.graph) (hs : 0 ≤ s)
    (hgap : ∀ x y, (x, y) ∈ V.generator.graph → x ∈ F → (∀ k, ⟪Ψ k, x⟫_ℂ = 0) →
      (lam + s) * ‖x‖ ^ 2 ≤ (⟪x, y⟫_ℂ).re) {u w : E} (huw : (u, w) ∈ V.generator.graph)
    (hu : u ∈ F) (hes : ∀ k, ⟪Ψ k, u⟫_ℂ ≠ 0 → s ≤ |e k - lam|) :
    s * ‖u‖ ≤ ‖w - (lam : ℂ) • u‖ := by
  set c : Fin (m + 1) → ℂ := fun k ↦ ⟪Ψ k, u⟫_ℂ with hc
  set u' := u - ∑ k, c k • Ψ k with hu'
  set w' := w - (lam : ℂ) • u - ∑ k, (((e k - lam : ℝ) : ℂ) * c k) • Ψ k with hw'
  have h1 : ∀ k, ⟪Ψ k, u'⟫_ℂ = 0 := fun k ↦ by
    rw [hu', inner_sub_right, ho.inner_right_fintype, sub_self]
  have h2 : (u', w' + (lam : ℂ) • u') ∈ V.generator.graph := by
    have h3 : (∑ k, c k • Ψ k, ∑ k, c k • (e k : ℂ) • Ψ k) ∈ V.generator.graph := by
      have h4 := Submodule.sum_mem V.generator.graph (t := Finset.univ)
        (f := fun k ↦ c k • (Ψ k, (e k : ℂ) • Ψ k)) fun k _ ↦ Submodule.smul_mem _ _ (he k)
      convert h4 using 1
      rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
      exact ⟨rfl, rfl⟩
    convert V.generator.graph.sub_mem huw h3 using 1
    refine Prod.ext rfl ?_
    change w' + (lam : ℂ) • u' = w - ∑ k, c k • (e k : ℂ) • Ψ k
    have h5 : ∑ k, (((e k - lam : ℝ) : ℂ) * c k) • Ψ k =
        ∑ k, c k • (e k : ℂ) • Ψ k - (lam : ℂ) • ∑ k, c k • Ψ k := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      module
    rw [hw', hu', h5]
    module
  have h3 : ∀ k, ⟪Ψ k, w'⟫_ℂ = 0 := fun k ↦ by
    have h4 := UnitaryFlow.inner_comm_of_mem_graph h2 (he k)
    rw [inner_add_right, inner_smul_right, inner_smul_left, h1, mul_zero, mul_zero, add_zero] at h4
    exact h4.symm
  have h4 : s * ‖u'‖ ≤ ‖w'‖ := by
    have h5 := hgap _ _ h2 (F.sub_mem hu (F.sum_mem fun k _ ↦ F.smul_mem _ (hF k))) h1
    rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
      show (⟪u', u'⟫_ℂ).re = ‖u'‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) u'] at h5
    have h6 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) u' w')
    rcases (norm_nonneg u').eq_or_lt with h7 | h7
    · rw [← h7, mul_zero]
      exact norm_nonneg _
    · refine le_of_mul_le_mul_left ?_ h7
      nlinarith
  -- the theorem of Pythagoras
  have key : ∀ (g : Fin (m + 1) → ℂ) (x : E), (∀ k, ⟪Ψ k, x⟫_ℂ = 0) →
      ‖x + ∑ k, g k • Ψ k‖ ^ 2 = ‖x‖ ^ 2 + ∑ k, ‖g k‖ ^ 2 := fun g x hx ↦ by
    have h5 : ⟪x, ∑ k, g k • Ψ k⟫_ℂ = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [inner_smul_right, ← inner_conj_symm, hx, map_zero, mul_zero]
    have h6 : ‖∑ k, g k • Ψ k‖ ^ 2 = ∑ k, ‖g k‖ ^ 2 := by
      have h7 := ho.inner_sum g g Finset.univ
      rw [inner_self_eq_norm_sq_to_K] at h7
      simp only [Complex.conj_mul'] at h7
      refine Complex.ofReal_injective ?_
      push_cast
      exact h7
    rw [norm_add_sq (𝕜 := ℂ), h5, h6, map_zero, mul_zero, add_zero]
  have h5 := key c u' h1
  have h6 := key (fun k ↦ ((e k - lam : ℝ) : ℂ) * c k) w' h3
  rw [hu', sub_add_cancel] at h5
  rw [hw', sub_add_cancel] at h6
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, h5, h6, mul_add, Finset.mul_sum]
  refine add_le_add ?_ (Finset.sum_le_sum fun k _ ↦ ?_)
  · rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h4 2
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    by_cases hk : c k = 0
    · rw [hk, norm_zero]
      simp
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs (hes k hk) 2) (by positivity)

/-- The span of eigenvectors is preserved. -/
theorem preserves_span_of_eigenvectors [CompleteSpace E] {ι : Type*} {Φ : ι → E} {c : ι → ℝ}
    (h : ∀ i, (Φ i, (c i : ℂ) • Φ i) ∈ V.generator.graph) :
    V.Preserves (Submodule.span ℂ (Set.range Φ)) := fun t x hx ↦ by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have h1 := UnitaryFlow.mem_generator_graph_rotate (c i) (h i)
    rw [sub_self] at h1
    have h2 := UnitaryFlow.mem_generator_graph_zero_iff.1 h1 t
    rw [UnitaryFlow.rotate_apply] at h2
    have h3 : V t (Φ i) = (Complex.exp ((c i * t : ℝ) * Complex.I))⁻¹ • Φ i := by
      nth_rewrite 2 [← h2]
      rw [smul_smul, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_smul]
    rw [h3]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end Flow

/-! ### The band and the box -/

namespace PatternGap.IsIsolatedBand

variable {X I Z : Type*} [Fintype I] {m : ℕ} {F : Submodule ℂ ℓ²(X, ℂ)} {d : X → ℝ}
  {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {Ψ : Fin (m + 1) → ℓ²(X, ℂ)} {E : Fin (m + 1) → ℝ}
  {Φ : I → ℓ²(X, ℂ)} {t : Matrix I I ℂ} {γ : ℝ} (h : IsIsolatedBand F d T Ψ E Φ t γ)
  (hT : IsSelfAdjoint T)
include h

/-- The eigenvectors as elements of the graph of the generator, for the energy relative to that of
the ground state. -/
theorem mem_graph (k : Fin (m + 1)) : (Ψ k, ((E k - E 0 : ℝ) : ℂ) • Ψ k) ∈
    ((propagatorFlow d hT).rotate (E 0)).generator.graph :=
  (mem_generator_rotate_propagatorFlow hT).2 fun x ↦ by
    rw [h.eigen, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring

/-- **The distance of `λ` to the spectrum** on the subspace. -/
theorem mul_norm_le {lam s : ℝ} (hs : 0 ≤ s)
    (hγ : lam + s ≤ γ - E 0) {u w : ℓ²(X, ℂ)}
    (huw : (u, w) ∈ ((propagatorFlow d hT).rotate (E 0)).generator.graph) (hu : u ∈ F)
    (hE : ∀ k, ⟪Ψ k, u⟫_ℂ ≠ 0 → s ≤ |E k - E 0 - lam|) : s * ‖u‖ ≤ ‖w - (lam : ℂ) • u‖ := by
  refine mul_norm_le_of_eigenvectors h.mem h.orthonormal (h.mem_graph hT) hs
    (fun x y hxy hx hx₀ ↦ ?_) huw hu hE
  have h1 := h.gap x hx hx₀ (y + (E 0 : ℂ) • x) fun k ↦ by
    rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      (mem_generator_rotate_propagatorFlow hT).1 hxy, sub_add_cancel]
  rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul,
    show (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) x] at h1
  nlinarith [mul_le_mul_of_nonneg_right hγ (sq_nonneg ‖x‖)]

include hT in
/-- **An eigenvector of the subspace below the gap, with an energy that is not that of the ground
state, belongs to the band.** -/
theorem mem_band_of_eigen {x : ℓ²(X, ℂ)} {e : ℝ} (hx : x ∈ F)
    (hxe : ∀ k, (d k : ℂ) * x k + T x k = e * x k) (he₀ : E 0 ≠ e) (he : e < γ) :
    x ∈ Submodule.span ℂ (Set.range fun k : Fin m ↦ Ψ k.succ) := by
  have hc : ∀ k, ((E k - e : ℝ) : ℂ) * ⟪Ψ k, x⟫_ℂ = 0 := fun k ↦ by
    have h1 : (x, ((e - E 0 : ℝ) : ℂ) • x) ∈
        ((propagatorFlow d hT).rotate (E 0)).generator.graph :=
      (mem_generator_rotate_propagatorFlow hT).2 fun x' ↦ by
        rw [hxe, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        push_cast
        ring
    have h2 := UnitaryFlow.inner_comm_of_mem_graph h1 (h.mem_graph hT k)
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h2
    push_cast at h2 ⊢
    linear_combination h2
  set y := x - ∑ k, ⟪Ψ k, x⟫_ℂ • Ψ k with hy
  have hy0 : y = 0 := by
    have h1 : ∀ k, ⟪Ψ k, y⟫_ℂ = 0 := fun k ↦ by
      rw [hy, inner_sub_right, h.orthonormal.inner_right_fintype, sub_self]
    have h2 := h.gap y (F.sub_mem hx (F.sum_mem fun k _ ↦ F.smul_mem _ (h.mem k))) h1
      ((e : ℂ) • y) fun k ↦ by
        have h3 : ∑ j, ⟪Ψ j, x⟫_ℂ * ((d k : ℂ) * Ψ j k + T (Ψ j) k) =
            e * ∑ j, ⟪Ψ j, x⟫_ℂ * Ψ j k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h4 := hc j
          rw [h.eigen]
          push_cast at h4
          linear_combination Ψ j k * h4
        have h5 : y k = x k - ∑ j, ⟪Ψ j, x⟫_ℂ * Ψ j k := by
          rw [hy, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply]
          rfl
        have h6 : T y k = T x k - ∑ j, ⟪Ψ j, x⟫_ℂ * T (Ψ j) k := by
          rw [hy, map_sub, map_sum, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sum, Finset.sum_apply]
          simp only [map_smul]
          rfl
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, h6, h5]
        simp only [mul_add, Finset.sum_add_distrib] at h3
        have h7 : ∑ j, ⟪Ψ j, x⟫_ℂ * ((d k : ℂ) * Ψ j k) = d k * ∑ j, ⟪Ψ j, x⟫_ℂ * Ψ j k := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h7] at h3
        linear_combination h3 - hxe k
    rw [inner_smul_right, Complex.re_ofReal_mul,
      show (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) y] at h2
    have h3 : ‖y‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖y‖]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _)))
  have hc0 : ⟪Ψ 0, x⟫_ℂ = 0 := (mul_eq_zero.1 (hc 0)).resolve_left
    (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 he₀))
  rw [sub_eq_zero.1 hy0, Fin.sum_univ_succ, hc0, zero_smul, zero_add]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

include hT in
/-- **The projection on the extended states of a box preserves the band**, if the interaction acts
in the box and the projection preserves the subspace. -/
theorem cut_mem {j : Z ↪ X} {W : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}
    (hW : ∀ φ, T (embedL2 j φ) = embedL2 j (W φ))
    (hF : ∀ ψ ∈ F, cut (Set.range j) ψ ∈ F) (hE : ∀ k : Fin m, E 0 ≠ E k.succ ∧ E k.succ < γ)
    {ψ : ℓ²(X, ℂ)} (hψ : ψ ∈ Submodule.span ℂ (Set.range fun k : Fin m ↦ Ψ k.succ)) :
    cut (Set.range j) ψ ∈ Submodule.span ℂ (Set.range fun k : Fin m ↦ Ψ k.succ) := by
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    refine h.mem_band_of_eigen hT (hF _ (h.mem _)) (fun x ↦ ?_) (hE k).1 (hE k).2
    dsimp only
    rw [commute_cut_range hT hW]
    by_cases hx : x ∈ Set.range j
    · rw [cut_apply_of_mem hx, cut_apply_of_mem hx, h.eigen]
    · rw [cut_apply_of_notMem hx, cut_apply_of_notMem hx]
      ring
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- **The Hamiltonian is close to a number on the band.** -/
theorem exists_apply {lam δ : ℝ} (hδ : 0 ≤ δ) (hE : ∀ k : Fin m, |E k.succ - E 0 - lam| ≤ δ)
    {v : ℓ²(X, ℂ)} (hv : v ∈ Submodule.span ℂ (Set.range fun k : Fin m ↦ Ψ k.succ)) :
    ∃ w ∈ Submodule.span ℂ (Set.range fun k : Fin m ↦ Ψ k.succ),
      (v, w) ∈ ((propagatorFlow d hT).rotate (E 0)).generator.graph ∧
        ‖w - (lam : ℂ) • v‖ ≤ δ * ‖v‖ := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hv
  have ho : Orthonormal ℂ fun k : Fin m ↦ Ψ k.succ := h.orthonormal.comp _ (Fin.succ_injective m)
  have hn : ∀ c : Fin m → ℂ, ‖∑ k, c k • Ψ k.succ‖ ^ 2 = ∑ k, ‖c k‖ ^ 2 := fun c ↦ by
    have h1 := ho.inner_sum c c Finset.univ
    rw [inner_self_eq_norm_sq_to_K] at h1
    simp only [Complex.conj_mul'] at h1
    refine Complex.ofReal_injective ?_
    push_cast
    exact h1
  refine ⟨∑ k, c k • ((E k.succ - E 0 : ℝ) : ℂ) • Ψ k.succ, Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)), ?_, ?_⟩
  · have h1 := Submodule.sum_mem _ (t := Finset.univ)
      (f := fun k : Fin m ↦ c k • (Ψ k.succ, ((E k.succ - E 0 : ℝ) : ℂ) • Ψ k.succ))
      fun k _ ↦ Submodule.smul_mem _ _ (h.mem_graph hT k.succ)
    convert h1 using 1
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
    exact ⟨rfl, rfl⟩
  · have h1 : ∑ k, c k • ((E k.succ - E 0 : ℝ) : ℂ) • Ψ k.succ - (lam : ℂ) • ∑ k, c k • Ψ k.succ =
        ∑ k, (((E k.succ - E 0 - lam : ℝ) : ℂ) * c k) • Ψ k.succ := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast
      module
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [h1, mul_pow, hn, hn, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hE k) 2) (sq_nonneg _)

end PatternGap.IsIsolatedBand

section Part

variable {X₁ X₂ Z : Type*} {d₁ : X₁ → ℝ} {d₂ : X₂ → ℝ} {dZ : Z → ℝ} {a₁ a₂ : ℝ}
  {V₁ : ℓ²(X₁, ℂ) →L[ℂ] ℓ²(X₁, ℂ)} {V₂ : ℓ²(X₂, ℂ) →L[ℂ] ℓ²(X₂, ℂ)} {W : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}
  {j₁ : Z ↪ X₁} {j₂ : Z ↪ X₂}

/-- **The projection on the transferred space.** On the extended states of the box it is the
transfer of the projection in the first system. -/
theorem starProjection_map_boxTransfer {G : Submodule ℂ ℓ²(X₁, ℂ)} [FiniteDimensional ℂ G]
    (hGj : ∀ ψ ∈ G, cut (Set.range j₁) ψ ∈ G) (χ : ℓ²(Z, ℂ)) :
    (G.map (boxTransfer j₁ j₂ : ℓ²(X₁, ℂ) →ₗ[ℂ] ℓ²(X₂, ℂ))).starProjection (embedL2 j₂ χ) =
      boxTransfer j₁ j₂ (G.starProjection (embedL2 j₁ χ)) ∧
    ∃ χ', embedL2 j₁ χ' = G.starProjection (embedL2 j₁ χ) := by
  have hcut : cut (Set.range j₁) (G.starProjection (embedL2 j₁ χ)) =
      G.starProjection (embedL2 j₁ χ) := by
    have h3 := DFunLike.congr_fun (commute_starProjection_cut hGj).eq (embedL2 j₁ χ)
    rw [mul_apply_eq_comp, mul_apply_eq_comp] at h3
    rw [← h3]
    congr 1
    refine lp.ext (funext fun x ↦ ?_)
    by_cases hx : x ∈ Set.range j₁
    · rw [cut_apply_of_mem hx]
    · rw [cut_apply_of_notMem hx, embedL2_apply_of_notMem_range _ hx]
  obtain ⟨χ', hχ'⟩ := exists_eq_embedL2 (j := j₁) (ψ := G.starProjection (embedL2 j₁ χ))
    fun x hx ↦ by rw [← hcut, cut_apply_of_notMem hx]
  refine ⟨Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ⟨_, G.starProjection_apply_mem _, rfl⟩ ?_, χ', hχ'⟩
  rintro _ ⟨k, hk, rfl⟩
  rw [← hχ', boxTransfer_embedL2, ← map_sub]
  have h4 := inner_boxTransfer j₁ j₂ k (χ - χ')
  rw [map_sub (embedL2 j₁), hχ', (Submodule.mem_orthogonal _ _).1
    (G.sub_starProjection_mem_orthogonal _) k hk] at h4
  rw [← inner_conj_symm]
  exact (congrArg _ h4).trans (map_zero _)

/-- **The part in the band of a state of a box, in another system that contains the box.** The space
`G` of the first system is preserved by the time evolution and by the projection on the extended
states of the box, and the Hamiltonian is `λ` on `G` up to `δ`. In the second system there is a
preserved closed subspace with the same property, and the part `v` in it of an extended state `χ`
is at least as large as the component of `χ` along any unit vector of `G`. -/
theorem exists_band_part (hV₁ : IsSelfAdjoint V₁) (hV₂ : IsSelfAdjoint V₂)
    (h₁ : ∀ φ, V₁ (embedL2 j₁ φ) = embedL2 j₁ (W φ))
    (h₂ : ∀ φ, V₂ (embedL2 j₂ φ) = embedL2 j₂ (W φ)) (hd₁ : ∀ z, d₁ (j₁ z) = dZ z + a₁)
    (hd₂ : ∀ z, d₂ (j₂ z) = dZ z + a₂) {e₁ e₂ : ℝ} (he : e₁ - a₁ = e₂ - a₂)
    {G : Submodule ℂ ℓ²(X₁, ℂ)} [FiniteDimensional ℂ G]
    (hG : ((propagatorFlow d₁ hV₁).rotate e₁).Preserves G)
    (hGj : ∀ ψ ∈ G, cut (Set.range j₁) ψ ∈ G) {lam δ : ℝ}
    (hGδ : ∀ v ∈ G, ∃ w, (v, w) ∈ ((propagatorFlow d₁ hV₁).rotate e₁).generator.graph ∧
      ‖w - (lam : ℂ) • v‖ ≤ δ * ‖v‖) (χ : ℓ²(Z, ℂ)) {u : ℓ²(X₁, ℂ)} (hu : u ∈ G) (hu₁ : ‖u‖ = 1) :
    ∃ (B : Submodule ℂ ℓ²(X₂, ℂ)) (v w : ℓ²(X₂, ℂ)),
      ((propagatorFlow d₂ hV₂).rotate e₂).Preserves B ∧ IsClosed (B : Set ℓ²(X₂, ℂ)) ∧
      (v, w) ∈ ((propagatorFlow d₂ hV₂).rotate e₂).generator.graph ∧ v ∈ B ∧
      (∀ k ∈ B, ⟪k, embedL2 j₂ χ - v⟫_ℂ = 0) ∧ ‖w - (lam : ℂ) • v‖ ≤ δ * ‖v‖ ∧
      ‖⟪u, embedL2 j₁ χ⟫_ℂ‖ ≤ ‖v‖ := by
  set v₁ := G.starProjection (embedL2 j₁ χ) with hv₁
  have hv₁G : v₁ ∈ G := Submodule.starProjection_apply_mem _ _
  obtain ⟨w₁, hw₁, hwδ⟩ := hGδ v₁ hv₁G
  have horth : ∀ k ∈ G, ⟪k, embedL2 j₁ χ - v₁⟫_ℂ = 0 := fun k hk ↦
    (Submodule.mem_orthogonal _ _).1 (G.sub_starProjection_mem_orthogonal _) k hk
  obtain ⟨-, χ', hχ'⟩ := starProjection_map_boxTransfer (j₂ := j₂) hGj χ
  rw [← hv₁] at hχ'
  have hT : ∀ x y, (x, y) ∈ ((propagatorFlow d₁ hV₁).rotate e₁).generator.graph →
      (boxTransfer j₁ j₂ x, boxTransfer j₁ j₂ y) ∈
        ((propagatorFlow d₂ hV₂).rotate e₂).generator.graph := fun x y hxy ↦
    mem_generator_boxTransfer hV₁ hV₂ h₁ h₂ hd₁ hd₂ he hxy
  have hTv : boxTransfer j₁ j₂ v₁ = embedL2 j₂ χ' := by rw [← hχ', boxTransfer_embedL2]
  have hn : ‖embedL2 j₂ χ'‖ = ‖v₁‖ := by
    rw [← hχ', LinearIsometry.norm_map, LinearIsometry.norm_map]
  refine ⟨G.map (boxTransfer j₁ j₂ : ℓ²(X₁, ℂ) →ₗ[ℂ] ℓ²(X₂, ℂ)), embedL2 j₂ χ',
    boxTransfer j₁ j₂ w₁, ?_, Submodule.isClosed_of_finiteDimensional _, ?_, ?_, ?_, ?_, ?_⟩
  · rintro t _ ⟨x, hx, rfl⟩
    exact ⟨_, hG t x hx, UnitaryFlow.map_flow_of_mem_graph hT t x⟩
  · rw [← hTv]
    exact hT _ _ hw₁
  · exact ⟨v₁, hv₁G, hTv⟩
  · rintro _ ⟨k, hk, rfl⟩
    rw [← map_sub]
    refine (inner_boxTransfer j₁ j₂ k (χ - χ')).trans ?_
    rw [map_sub, hχ']
    exact horth k hk
  · rw [← hTv, ← map_smul, ← map_sub, hTv, hn]
    exact (norm_boxTransfer_le j₁ j₂ _).trans hwδ
  · rw [hn]
    have h3 : ⟪u, embedL2 j₁ χ⟫_ℂ = ⟪u, v₁⟫_ℂ := by
      have h4 := horth u hu
      rwa [inner_sub_right, sub_eq_zero] at h4
    rw [h3]
    exact (norm_inner_le_norm _ _).trans_eq (by rw [hu₁, one_mul])

end Part

/-! ### The whole band in the second system -/

section Band

variable {X₁ X₂ Z I : Type*} [Fintype I] {d₁ : X₁ → ℝ} {d₂ : X₂ → ℝ} {dZ : Z → ℝ} {a₁ a₂ : ℝ}
  {V₁ : ℓ²(X₁, ℂ) →L[ℂ] ℓ²(X₁, ℂ)} {V₂ : ℓ²(X₂, ℂ) →L[ℂ] ℓ²(X₂, ℂ)} {W : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}
  {j₁ : Z ↪ X₁} {j₂ : Z ↪ X₂} {m : ℕ} {F : Submodule ℂ ℓ²(X₁, ℂ)} {F' : Submodule ℂ ℓ²(X₂, ℂ)}
  {Ψ : Fin (m + 1) → ℓ²(X₁, ℂ)} {E : Fin (m + 1) → ℝ} {Φ : I → ℓ²(X₁, ℂ)} {t : Matrix I I ℂ}
  {γ lam δ : ℝ}

variable (j₁ j₂ Ψ) in
/-- **The space of a band, moved to another system that contains the box.** -/
def movedBand : Submodule ℂ ℓ²(X₂, ℂ) :=
  (Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ)).map
    (boxTransfer j₁ j₂ : ℓ²(X₁, ℂ) →ₗ[ℂ] ℓ²(X₂, ℂ))

instance : FiniteDimensional ℂ (movedBand j₁ j₂ Ψ) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  unfold movedBand
  infer_instance

/-- **The moved band** has in the second system, on the subspace `F'` of the states of the box, the
properties of the band in the first one. -/
structure IsMovedBand (N : UnitaryFlow ℓ²(X₂, ℂ)) (F' B : Submodule ℂ ℓ²(X₂, ℂ))
    (lam δ γ : ℝ) : Prop where
  /-- The group preserves the band. -/
  preserves : N.Preserves B
  /-- The generator on the band is `λ` up to `δ`. -/
  apply : ∀ w ∈ B, ∃ y ∈ B, (w, y) ∈ N.generator.graph ∧ ‖y - (lam : ℂ) • w‖ ≤ δ * ‖w‖
  /-- The band is in the subspace. -/
  le : B ≤ F'
  /-- The rest of the subspace has the energies `0` and those in `[γ, ∞)`. -/
  rest : ∀ {μ s : ℝ}, 0 ≤ s → s ≤ |μ| → μ + s ≤ γ → ∀ {u w : ℓ²(X₂, ℂ)},
    (u, w) ∈ N.generator.graph → u ∈ F' → u ∈ Bᗮ → s * ‖u‖ ≤ ‖w - (μ : ℂ) • u‖

/-- The states of the box orthogonal to the moved band. -/
theorem PatternGap.IsIsolatedBand.mul_norm_le_of_orthogonal
    (hI : PatternGap.IsIsolatedBand F d₁ V₁ Ψ E Φ t (E 0 + γ)) (hV₁ : IsSelfAdjoint V₁)
    (hV₂ : IsSelfAdjoint V₂) (h₁ : ∀ φ, V₁ (embedL2 j₁ φ) = embedL2 j₁ (W φ))
    (h₂ : ∀ φ, V₂ (embedL2 j₂ φ) = embedL2 j₂ (W φ)) (hd₁ : ∀ z, d₁ (j₁ z) = dZ z + a₁)
    (hd₂ : ∀ z, d₂ (j₂ z) = dZ z + a₂) {e₂ : ℝ} (he : E 0 - a₁ = e₂ - a₂)
    (hF' : ∀ u ∈ F', ∃ χ, embedL2 j₂ χ = u ∧ embedL2 j₁ χ ∈ F) {μ s : ℝ} (hs : 0 ≤ s)
    (h0 : s ≤ |μ|) (hγ : μ + s ≤ γ) {u w : ℓ²(X₂, ℂ)}
    (huw : (u, w) ∈ ((propagatorFlow d₂ hV₂).rotate e₂).generator.graph) (hu : u ∈ F')
    (huB : u ∈ (movedBand j₁ j₂ Ψ)ᗮ) : s * ‖u‖ ≤ ‖w - (μ : ℂ) • u‖ := by
  obtain ⟨χ, hχu, hχ⟩ := hF' u hu
  have h6 : boxTransfer j₂ j₁ u = embedL2 j₁ χ := by rw [← hχu, boxTransfer_embedL2]
  have h3 : (embedL2 j₁ χ, boxTransfer j₂ j₁ w) ∈
      ((propagatorFlow d₁ hV₁).rotate (E 0)).generator.graph := by
    rw [← h6]
    exact mem_generator_boxTransfer hV₂ hV₁ h₂ h₁ hd₂ hd₁ he.symm huw
  have h4 : ∀ j : Fin m, ⟪Ψ j.succ, embedL2 j₁ χ⟫_ℂ = 0 := fun j ↦ by
    rw [← h6, ← inner_boxTransfer_right]
    exact (Submodule.mem_orthogonal _ _).1 huB _ ⟨_, Submodule.subset_span ⟨j, rfl⟩, rfl⟩
  have h7 : ∀ k, ⟪Ψ k, embedL2 j₁ χ⟫_ℂ ≠ 0 → s ≤ |E k - E 0 - μ| := by
    refine Fin.cases (fun _ ↦ ?_) fun j hj ↦ absurd (h4 j) hj
    rwa [sub_self, zero_sub, abs_neg]
  have h5 := hI.mul_norm_le hV₁ hs (by linarith) h3 hχ h7
  have h8 : ‖u‖ = ‖embedL2 j₁ χ‖ := by
    rw [← hχu, LinearIsometry.norm_map, LinearIsometry.norm_map]
  rw [h8]
  refine h5.trans ?_
  rw [← h6, ← map_smul, ← map_sub]
  exact norm_boxTransfer_le _ _ _

/-- The transfer of a state is that of its part in the box. -/
theorem exists_box_part (j₁ : Z ↪ X₁) (j₂ : Z ↪ X₂) (w : ℓ²(X₁, ℂ)) :
    ∃ χ, embedL2 j₁ χ = cut (Set.range j₁) w ∧ boxTransfer j₁ j₂ w = embedL2 j₂ χ := by
  obtain ⟨χ, hχ⟩ := exists_eq_embedL2 (j := j₁) (ψ := cut (Set.range j₁) w) fun x hx ↦
    cut_apply_of_notMem hx _
  exact ⟨χ, hχ, by rw [← boxTransfer_cut, ← hχ, boxTransfer_embedL2]⟩

/-- The generator on the moved band. -/
theorem exists_apply_movedBand {N₁ : UnitaryFlow ℓ²(X₁, ℂ)} {N₂ : UnitaryFlow ℓ²(X₂, ℂ)}
    (hT : ∀ x y, (x, y) ∈ N₁.generator.graph →
      (boxTransfer j₁ j₂ x, boxTransfer j₁ j₂ y) ∈ N₂.generator.graph)
    (hcut : ∀ ψ ∈ Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ),
      cut (Set.range j₁) ψ ∈ Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ))
    (happly : ∀ w ∈ Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ),
      ∃ y ∈ Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ), (w, y) ∈ N₁.generator.graph ∧
        ‖y - (lam : ℂ) • w‖ ≤ δ * ‖w‖) {w : ℓ²(X₂, ℂ)} (hw : w ∈ movedBand j₁ j₂ Ψ) :
    ∃ y ∈ movedBand j₁ j₂ Ψ, (w, y) ∈ N₂.generator.graph ∧ ‖y - (lam : ℂ) • w‖ ≤ δ * ‖w‖ := by
  obtain ⟨v, hv, hvw⟩ := hw
  obtain ⟨χ, hχ, hw'⟩ := exists_box_part j₁ j₂ v
  have h0 : w = embedL2 j₂ χ := hvw.symm.trans hw'
  have h1 := hcut v hv
  rw [← hχ] at h1
  obtain ⟨y, hy, hwy, hn⟩ := happly _ h1
  have h3 := hT _ _ hwy
  rw [boxTransfer_embedL2, ← h0] at h3
  refine ⟨boxTransfer j₁ j₂ y, ⟨y, hy, rfl⟩, h3, ?_⟩
  have h4 : boxTransfer j₁ j₂ y - (lam : ℂ) • w =
      boxTransfer j₁ j₂ (y - (lam : ℂ) • embedL2 j₁ χ) := by
    rw [map_sub, map_smul, boxTransfer_embedL2, h0]
  have h5 : ‖w‖ = ‖embedL2 j₁ χ‖ := by rw [h0, LinearIsometry.norm_map, LinearIsometry.norm_map]
  rw [h4, h5]
  exact (norm_boxTransfer_le _ _ _).trans hn

/-- **The band of the first system moves to the second one.** -/
theorem PatternGap.IsIsolatedBand.isMovedBand
    (hI : PatternGap.IsIsolatedBand F d₁ V₁ Ψ E Φ t (E 0 + γ)) (hV₁ : IsSelfAdjoint V₁)
    (hV₂ : IsSelfAdjoint V₂) (h₁ : ∀ φ, V₁ (embedL2 j₁ φ) = embedL2 j₁ (W φ))
    (h₂ : ∀ φ, V₂ (embedL2 j₂ φ) = embedL2 j₂ (W φ)) (hd₁ : ∀ z, d₁ (j₁ z) = dZ z + a₁)
    (hd₂ : ∀ z, d₂ (j₂ z) = dZ z + a₂) {e₂ : ℝ} (he : E 0 - a₁ = e₂ - a₂)
    (hcut : ∀ ψ ∈ F, cut (Set.range j₁) ψ ∈ F) (hE : ∀ k : Fin m, |E k.succ - E 0 - lam| ≤ δ)
    (hδ : 0 ≤ δ) (hδ₀ : δ < lam) (hδγ : lam + δ < γ)
    (hF : ∀ χ, embedL2 j₁ χ ∈ F → embedL2 j₂ χ ∈ F')
    (hF' : ∀ u ∈ F', ∃ χ, embedL2 j₂ χ = u ∧ embedL2 j₁ χ ∈ F) :
    IsMovedBand ((propagatorFlow d₂ hV₂).rotate e₂) F' (movedBand j₁ j₂ Ψ) lam δ γ := by
  have hT : ∀ x y, (x, y) ∈ ((propagatorFlow d₁ hV₁).rotate (E 0)).generator.graph →
      (boxTransfer j₁ j₂ x, boxTransfer j₁ j₂ y) ∈
        ((propagatorFlow d₂ hV₂).rotate e₂).generator.graph := fun x y hxy ↦
    mem_generator_boxTransfer hV₁ hV₂ h₁ h₂ hd₁ hd₂ he hxy
  have hcutB : ∀ ψ ∈ Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ),
      cut (Set.range j₁) ψ ∈ Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ) := fun ψ hψ ↦
    hI.cut_mem hV₁ h₁ hcut (fun j ↦ by
      have h3 := abs_le.1 (hE j)
      exact ⟨by linarith, by linarith⟩) hψ
  refine ⟨?_, fun w hw ↦ ?_, ?_, fun {_ _} hs h0 hγ {_ _} huw hu huB ↦
    hI.mul_norm_le_of_orthogonal hV₁ hV₂ h₁ h₂ hd₁ hd₂ he hF' hs h0 hγ huw hu huB⟩
  · rintro s _ ⟨w, hw, rfl⟩
    exact ⟨_, preserves_span_of_eigenvectors (fun j : Fin m ↦ hI.mem_graph hV₁ j.succ) s w hw,
      UnitaryFlow.map_flow_of_mem_graph hT s w⟩
  · exact exists_apply_movedBand hT hcutB (fun w hw ↦ hI.exists_apply hV₁ hδ hE hw) hw
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨χ, hχ, hw'⟩ := exists_box_part j₁ j₂ w
    have hle : Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ) ≤ F :=
      Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hI.mem j.succ)
    have h9 := hle (hcutB w hw)
    rw [← hχ] at h9
    have h10 := hF χ h9
    rw [← hw'] at h10
    exact h10

/-- **Combinations of the parts of states of the box in the band** have in the second system at most
the norm that they have in the first one, and the same scalar products. -/
theorem norm_combination_movedBand_le
    (hG : ∀ ψ ∈ Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ),
      cut (Set.range j₁) ψ ∈ Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ))
    [FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ))]
    (χ χ' : ℓ²(Z, ℂ)) {ι : Type*} (S : Finset ι) (c : ι → ℂ) (ξ : ι → ℓ²(Z, ℂ)) :
    ‖(movedBand j₁ j₂ Ψ).starProjection (embedL2 j₂ χ) -
      ∑ i ∈ S, c i • (movedBand j₁ j₂ Ψ).starProjection (embedL2 j₂ (ξ i))‖ ≤
    ‖(Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ)).starProjection (embedL2 j₁ χ) -
      ∑ i ∈ S, c i • (Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ)).starProjection
        (embedL2 j₁ (ξ i))‖ ∧
    ⟪(movedBand j₁ j₂ Ψ).starProjection (embedL2 j₂ χ),
      (movedBand j₁ j₂ Ψ).starProjection (embedL2 j₂ χ')⟫_ℂ =
    ⟪(Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ)).starProjection (embedL2 j₁ χ),
      (Submodule.span ℂ (Set.range fun j : Fin m ↦ Ψ j.succ)).starProjection
        (embedL2 j₁ χ')⟫_ℂ := by
  have h1 := fun χ ↦ (starProjection_map_boxTransfer (j₂ := j₂) hG χ).1
  constructor
  · simp only [movedBand, h1, ← map_smul, ← map_sum, ← map_sub]
    exact norm_boxTransfer_le _ _ _
  · simp only [movedBand, h1]
    obtain ⟨-, χ₁, h2⟩ := starProjection_map_boxTransfer (j₂ := j₂) hG χ
    obtain ⟨-, χ₂, h3⟩ := starProjection_map_boxTransfer (j₂ := j₂) hG χ'
    rw [← h2, ← h3, boxTransfer_embedL2, boxTransfer_embedL2, LinearIsometry.inner_map_map,
      LinearIsometry.inner_map_map]

end Band

end LGT

end
