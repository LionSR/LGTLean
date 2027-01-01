/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.VacuumPenaltyGap

/-!
# The low eigenvectors from a space of trial states

Let `H = d + T` on `ℓ²(X)` with a real function `d` that tends to infinity and a bounded
self-adjoint `T`, and let `K` be a closed subspace that `H` preserves. For a gauge theory `K` is the
space of the gauge-invariant states.

* `LGT.FluxTail.exists_groundState_mem`: if `K` is not zero, `H` has a ground state in `K`.
* `LGT.FluxTail.exists_eigenvector_orthogonal`: the same in the orthogonal complement in `K` of
  finitely many eigenvectors.
* `LGT.FluxTail.exists_isGappedGroundSpaceOn_of_trialStates`: **let `e_i`, `i ∈ ι`, be linearly
  independent vectors in `K` such that the energy is at most `μ` on their span and at least `γ > μ`
  on the vectors of `K` that are orthogonal to all of them. Then `H` has exactly `|ι|` eigenvectors
  in `K` with energies below `γ`**: there are `|ι|` orthonormal eigenvectors with energies of at
  most `μ`, and the energy is at least `γ` on the vectors orthogonal to them.

This is the minimax principle. The eigenvectors are found one after the other: a multiple of the
projection on the eigenvectors that are already known is added to `H`.

The file mentions no gauge theory and belongs in QICLean.
-/

open Filter ManyBody Topology LGT.LocalCutoff LGT.UniformTrotter
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

variable {X : Type*} {d d' : X → ℝ} {T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {K : Submodule ℂ ℓ²(X, ℂ)}
  {B : ℕ → Set X} {S : Set X}

/-- **A ground state in a closed subspace.** Let `d'` agree with `d` on the configurations `S` that
occur in `K` and tend to infinity, let `K` be closed and invariant under `T`, the phases of `d` and
the restrictions to finite sets that exhaust the configurations, and let `v` be a normalized vector
in `K` and in the domain of `H = d + T`. Then `H` has a normalized eigenvector in `K` whose
eigenvalue is the least energy of the states in `K`. -/
theorem exists_groundState_mem [K.HasOrthogonalProjection] (hd' : Tendsto d' cofinite atTop)
    (hdd : ∀ x ∈ S, d' x = d x) (hKS : ∀ ψ ∈ K, ∀ x ∉ S, ψ x = 0) (hT : IsSelfAdjoint T)
    (hTK : ∀ ψ ∈ K, T ψ ∈ K) (hdK : ∀ s, ∀ ψ ∈ K, phase d s ψ ∈ K) (hB : ∀ M, (B M).Finite)
    (hmono : Monotone B) (hex : ∀ x, ∃ M, x ∈ B M) {v z : ℓ²(X, ℂ)} (hv : v ∈ K) (hv1 : ‖v‖ = 1)
    (hz : ∀ k, z k = d k * v k + T v k) :
    ∃ (y : ℓ²(X, ℂ)) (E₁ : ℝ), y ∈ K ∧ ‖y‖ = 1 ∧ (∀ k, d k * y k + T y k = E₁ * y k) ∧
      ∀ w u : ℓ²(X, ℂ), w ∈ K → (∀ k, u k = d k * w k + T w k) →
        E₁ * ‖w‖ ^ 2 ≤ (⟪w, u⟫_ℂ).re := by
  -- on `K` the two functions are the same
  have hdiag : ∀ ψ ∈ K, ∀ k, (d' k : ℂ) * ψ k = d k * ψ k := fun ψ hψ k ↦ by
    by_cases hk : k ∈ S
    · rw [hdd k hk]
    · rw [hKS ψ hψ k hk, mul_zero, mul_zero]
  have hdK' : ∀ s, ∀ ψ ∈ K, phase d' s ψ ∈ K := fun s ψ hψ ↦ by
    have h1 : phase d' s ψ = phase d s ψ := lp.ext (funext fun k ↦ by
      rw [phase_apply, phase_apply]
      by_cases hk : k ∈ S
      · rw [hdd k hk]
      · rw [hKS ψ hψ k hk, mul_zero, mul_zero])
    rw [h1]
    exact hdK s ψ hψ
  have hvX : Nonempty X := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    have h1 : v = 0 := lp.ext (funext fun k ↦ (h0.false k).elim)
    rw [h1, norm_zero] at hv1
    exact zero_ne_one hv1
  obtain ⟨x₀, hx₀⟩ := hd'.exists_forall_le
  -- a penalty for the complement of `K`
  set P := K.starProjection with hP
  have hPs : IsSelfAdjoint P := isSelfAdjoint_starProjection K
  set C : ℝ := (⟪v, z⟫_ℂ).re - d' x₀ + ‖T‖ + 1 with hC
  set Q : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) := (C : ℂ) • (1 - P) with hQ
  have hQa : ∀ ψ, Q ψ = (C : ℂ) • (ψ - P ψ) := fun ψ ↦ rfl
  have hPK : ∀ ψ ∈ K, P ψ = ψ := fun ψ hψ ↦ K.starProjection_eq_self_iff.2 hψ
  have hQK : ∀ ψ ∈ K, Q ψ = 0 := fun ψ hψ ↦ by rw [hQa, hPK ψ hψ, sub_self, smul_zero]
  have hQs : IsSelfAdjoint Q :=
    (show IsSelfAdjoint (C : ℂ) from Complex.conj_ofReal C).smul ((IsSelfAdjoint.one _).sub hPs)
  obtain ⟨y₁, hy1, -, hy2⟩ := exists_apply_eq_groundEnergy hd' (hT.add hQs)
    (S := Set.univ) Set.univ_nonempty fun y _ x hx ↦ absurd (Set.mem_univ x) hx
  set E₁ := groundEnergy d' (T + Q) Set.univ with hE₁
  -- the least energy
  have hmin : ∀ w u : ℓ²(X, ℂ), w ∈ K → (∀ k, u k = d k * w k + T w k) →
      E₁ * ‖w‖ ^ 2 ≤ (⟪w, u⟫_ℂ).re := fun w u hw hu ↦ by
    have h1 := form_le_of_forall_eq (d := d') (T := T + Q) (K := ⊤) (a := E₁) (c := 0) (v := 0)
      hB hmono hex (fun _ _ _ ↦ trivial) (fun y _ hy ↦ by
        have h2 := groundEnergy_mul_le (d := d') hx₀ (T + Q) (S := Set.univ) (y := y)
          ⟨hy, Set.subset_univ _⟩
        rw [zero_mul, add_zero]
        exact h2) (x := w) (z := u) trivial fun k ↦ by
          rw [_root_.add_apply, hQK w hw, add_zero, hu, hdiag w hw]
    rwa [zero_mul, add_zero] at h1
  have hE₁le : E₁ ≤ (⟪v, z⟫_ℂ).re := by
    have h1 := hmin v z hv hz
    rwa [hv1, one_pow, mul_one] at h1
  -- the ground state lies in `K`
  have hgraph := fun {a b : ℓ²(X, ℂ)} ↦ mem_graph_diagonalAddFlow (d := d') hT (x := a) (y := b)
  set r := y₁ - P y₁ with hr
  have hPV : ∀ t ψ, P (diagonalAddFlow d' hT t ψ) = diagonalAddFlow d' hT t (P ψ) := fun t ψ ↦
    (preserves_diagonalAddFlow hT hTK hdK').starProjection_apply t ψ
  have hy3 : (y₁, (E₁ : ℂ) • y₁ - (C : ℂ) • r) ∈ (diagonalAddFlow d' hT).generator.graph :=
    hgraph.2 fun k ↦ by
      have h1 := hy2 k
      rw [add_apply, hQa, lp.coeFn_add, Pi.add_apply] at h1
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← h1]
      ring
  have hPgraph : ∀ {a b}, (a, b) ∈ (diagonalAddFlow d' hT).generator.graph →
      (P a, P b) ∈ (diagonalAddFlow d' hT).generator.graph := fun {a b} hab ↦ by
    rw [UnitaryFlow.mem_graph_generator, UnitaryFlow.mem_generatorGraph] at hab ⊢
    have h1 := (P.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hab
    refine (h1.congr_deriv (map_smul P _ _)).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    exact (hPV t a).symm
  have hrP : P r = 0 := by
    rw [hr, map_sub, hPK _ (K.starProjection_apply_mem y₁), sub_self]
  have hrg : (r, ((E₁ - C : ℝ) : ℂ) • r) ∈ (diagonalAddFlow d' hT).generator.graph := by
    have h1 := (diagonalAddFlow d' hT).generator.graph.sub_mem hy3 (hPgraph hy3)
    have h2 : (E₁ : ℂ) • y₁ - (C : ℂ) • r - P ((E₁ : ℂ) • y₁ - (C : ℂ) • r) =
        ((E₁ - C : ℝ) : ℂ) • r := by
      rw [map_sub, map_smul, map_smul, hrP, hr]
      push_cast
      module
    rw [← h2]
    exact h1
  have hr0 : r = 0 := by
    by_contra h0
    have h1 : 0 < ‖r‖ ^ 2 := pow_pos (norm_pos_iff.2 h0) 2
    have h2 := form_le_of_forall_eq (d := d') (T := T) (K := ⊤) (a := d' x₀ - ‖T‖) (c := 0)
      (v := 0) hB hmono hex (fun _ _ _ ↦ trivial) (fun y _ hy ↦ by
        rw [zero_mul, add_zero, energyForm]
        have h3 : d' x₀ * ‖y‖ ^ 2 ≤ ∑' x, d' x * ‖y x‖ ^ 2 := by
          rw [← tsum_norm_sq, ← tsum_mul_left]
          exact Summable.tsum_le_tsum (fun x ↦ mul_le_mul_of_nonneg_right (hx₀ x) (sq_nonneg _))
            ((FluxTail.summable_norm_sq y).mul_left _) (summable_diag hy d')
        have h4 : -(‖T‖ * ‖y‖ ^ 2) ≤ (⟪y, T y⟫_ℂ).re := by
          have h5 := (abs_le.1 ((Complex.abs_re_le_norm _).trans
            ((norm_inner_le_norm (𝕜 := ℂ) y (T y)).trans
              (mul_le_mul_of_nonneg_left (T.le_opNorm y) (norm_nonneg y))))).1
          linarith [h5, show ‖y‖ * (‖T‖ * ‖y‖) = ‖T‖ * ‖y‖ ^ 2 by ring]
        linarith) (x := r) (z := ((E₁ - C : ℝ) : ℂ) • r) trivial (hgraph.1 hrg)
    have h3 : (⟪r, ((E₁ - C : ℝ) : ℂ) • r⟫_ℂ).re = (E₁ - C) * ‖r‖ ^ 2 := by
      rw [inner_smul_right, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re,
        inner_self_eq_norm_sq]
    rw [h3, zero_mul, add_zero] at h2
    have h4 := le_of_mul_le_mul_right h2 h1
    linarith
  have hyK : y₁ ∈ K := by
    have h1 : P y₁ = y₁ := (sub_eq_zero.1 hr0).symm
    exact K.starProjection_eq_self_iff.1 h1
  have heig : ∀ k, (d k : ℂ) * y₁ k + T y₁ k = E₁ * y₁ k := fun k ↦ by
    rw [← hdiag y₁ hyK, ← hy2 k, add_apply, hQK y₁ hyK, add_zero]
  exact ⟨y₁, E₁, hyK, hy1, heig, hmin⟩

/-- **The next eigenvector.** Let `Ψ_j` be finitely many orthonormal eigenvectors of `H = d + T` in
`K`, and let `v` be a normalized vector in `K` and in the domain of `H` that is orthogonal to all of
them. Then `H` has a normalized eigenvector in `K` that is orthogonal to all of them, and its
eigenvalue is the least energy of the states in `K` orthogonal to all of them. -/
theorem exists_eigenvector_orthogonal [K.HasOrthogonalProjection]
    (hd' : Tendsto d' cofinite atTop) (hdd : ∀ x ∈ S, d' x = d x)
    (hKS : ∀ ψ ∈ K, ∀ x ∉ S, ψ x = 0) (hT : IsSelfAdjoint T) (hTK : ∀ ψ ∈ K, T ψ ∈ K)
    (hdK : ∀ s, ∀ ψ ∈ K, phase d s ψ ∈ K) (hB : ∀ M, (B M).Finite) (hmono : Monotone B)
    (hex : ∀ x, ∃ M, x ∈ B M) {J : Type*} [Fintype J] {Ψ : J → ℓ²(X, ℂ)} {E : J → ℝ}
    (hΨK : ∀ j, Ψ j ∈ K) (hΨ : Orthonormal ℂ Ψ)
    (hE : ∀ j k, d k * Ψ j k + T (Ψ j) k = E j * Ψ j k) {v z : ℓ²(X, ℂ)} (hv : v ∈ K)
    (hv1 : ‖v‖ = 1) (hvΨ : ∀ j, ⟪Ψ j, v⟫_ℂ = 0) (hz : ∀ k, z k = d k * v k + T v k) :
    ∃ (y : ℓ²(X, ℂ)) (E₁ : ℝ), y ∈ K ∧ ‖y‖ = 1 ∧ (∀ k, d k * y k + T y k = E₁ * y k) ∧
      (∀ j, ⟪Ψ j, y⟫_ℂ = 0) ∧ ∀ w u : ℓ²(X, ℂ), w ∈ K → (∀ j, ⟪Ψ j, w⟫_ℂ = 0) →
        (∀ k, u k = d k * w k + T w k) → E₁ * ‖w‖ ^ 2 ≤ (⟪w, u⟫_ℂ).re := by
  classical
  -- a multiple of the projection on the known eigenvectors
  set lam : ℝ := (⟪v, z⟫_ℂ).re + ∑ j, |E j| + 1 with hlam
  set Q : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
    (lam : ℂ) • ∑ j, InnerProductSpace.rankOne ℂ (Ψ j) (Ψ j) with hQ
  have hQa : ∀ w, Q w = (lam : ℂ) • ∑ j, ⟪Ψ j, w⟫_ℂ • Ψ j := fun w ↦ by
    rw [hQ, _root_.smul_apply, _root_.sum_apply]
    simp only [InnerProductSpace.rankOne_apply]
  have hQs : IsSelfAdjoint Q := by
    refine (show IsSelfAdjoint (lam : ℂ) from Complex.conj_ofReal lam).smul ?_
    refine isSelfAdjoint_sum _ fun j _ ↦ ?_
    rw [ContinuousLinearMap.isSelfAdjoint_iff', InnerProductSpace.adjoint_rankOne]
  have hQ0 : ∀ w, (∀ j, ⟪Ψ j, w⟫_ℂ = 0) → Q w = 0 := fun w hw ↦ by
    rw [hQa]
    simp [hw]
  have hQK : ∀ w ∈ K, Q w ∈ K := fun w _ ↦ by
    rw [hQa]
    exact K.smul_mem _ (K.sum_mem fun j _ ↦ K.smul_mem _ (hΨK j))
  have hQΨ : ∀ j, Q (Ψ j) = (lam : ℂ) • Ψ j := fun j ↦ by
    rw [hQa]
    simp [orthonormal_iff_ite.1 hΨ]
  obtain ⟨y, E₁, hyK, hy1, hyE, hy⟩ := exists_groundState_mem hd' hdd hKS (hT.add hQs)
    (fun ψ hψ ↦ K.add_mem (hTK ψ hψ) (hQK ψ hψ)) hdK hB hmono hex hv hv1 (z := z) fun k ↦ by
      rw [_root_.add_apply, hQ0 v hvΨ, add_zero, hz]
  have hE₁ : E₁ ≤ (⟪v, z⟫_ℂ).re := by
    have h1 := hy v z hv fun k ↦ by rw [_root_.add_apply, hQ0 v hvΨ, add_zero, hz]
    rwa [hv1, one_pow, mul_one] at h1
  have hyΨ : ∀ j, ⟪Ψ j, y⟫_ℂ = 0 := fun j ↦ by
    have hgraph := fun {a b : ℓ²(X, ℂ)} ↦
      mem_graph_diagonalAddFlow (d := d) (hT.add hQs) (x := a) (y := b)
    have hg1 : ∀ k, (((E j + lam : ℝ) : ℂ) • Ψ j) k = d k * Ψ j k + (T + Q) (Ψ j) k := fun k ↦ by
      have h2 := hE j k
      rw [_root_.add_apply, hQΨ]
      change ((E j + lam : ℝ) : ℂ) * Ψ j k = d k * Ψ j k + (T (Ψ j) k + lam * Ψ j k)
      push_cast
      linear_combination -h2
    have hg2 : ∀ k, ((E₁ : ℂ) • y) k = d k * y k + (T + Q) y k := fun k ↦ (hyE k).symm
    have h1 := UnitaryFlow.inner_generator _ (hgraph.2 hg1) (hgraph.2 hg2)
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← sub_eq_zero, ← sub_mul] at h1
    refine (mul_eq_zero.1 h1).resolve_left ?_
    have h2 : -|E j| ≤ E j := neg_abs_le _
    have h3 : |E j| ≤ ∑ j, |E j| :=
      Finset.single_le_sum (f := fun j ↦ |E j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
    have h4 : E j + lam - E₁ ≠ 0 := by
      have : 0 < E j + lam - E₁ := by rw [hlam]; linarith
      exact this.ne'
    exact_mod_cast h4
  refine ⟨y, E₁, hyK, hy1, fun k ↦ ?_, hyΨ, fun w u hw hwΨ hu ↦ hy w u hw fun k ↦ ?_⟩
  · have h1 := hyE k
    rwa [_root_.add_apply, hQ0 y hyΨ, add_zero] at h1
  · rw [_root_.add_apply, hQ0 w hwΨ, add_zero, hu]

/-- A further vector orthogonal to an orthonormal family. -/
theorem orthonormal_snoc {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {n : ℕ}
    {Ψ : Fin n → F} (hΨ : Orthonormal ℂ Ψ) {y : F} (hy : ‖y‖ = 1) (h : ∀ j, ⟪Ψ j, y⟫_ℂ = 0) :
    Orthonormal ℂ (Fin.snoc Ψ y : Fin (n + 1) → F) := by
  constructor
  · intro j
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · rwa [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]; exact hΨ.1 j
  · intro i j
    refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · exact fun h0 ↦ absurd rfl h0
    · intro _
      rw [Fin.snoc_last, Fin.snoc_castSucc, ← inner_conj_symm, h, map_zero]
    · intro _
      rw [Fin.snoc_last, Fin.snoc_castSucc, h]
    · intro h0
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hΨ.2 fun h1 ↦ h0 (congrArg _ h1)

/-- Among more than `|ι|` orthonormal vectors there is a normalized combination that is orthogonal
to `|ι|` given vectors. -/
theorem exists_mem_span_orthogonal {F α β : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [Fintype α] [Fintype β] {a : α → F} (ha : LinearIndependent ℂ a) (b : β → F)
    (h : Fintype.card β < Fintype.card α) :
    ∃ w ∈ Submodule.span ℂ (Set.range a), ‖w‖ = 1 ∧ ∀ j, ⟪b j, w⟫_ℂ = 0 := by
  let L : (α → ℂ) →ₗ[ℂ] (β → ℂ) :=
    (LinearMap.pi fun j ↦ (innerₛₗ ℂ (b j) : F →ₗ[ℂ] ℂ)) ∘ₗ Fintype.linearCombination ℂ a
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by simpa using h))
  set w := ∑ i, c i • a i with hw
  have hw0 : w ≠ 0 := fun h0 ↦ hc0 (funext (Fintype.linearIndependent_iff.1 ha c h0))
  have hwS : w ∈ Submodule.span ℂ (Set.range a) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨((‖w‖⁻¹ : ℝ) : ℂ) • w, Submodule.smul_mem _ _ hwS, ?_, fun j ↦ ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
  · have h1 : ⟪b j, w⟫_ℂ = 0 := congrFun (LinearMap.mem_ker.1 hc) j
    rw [inner_smul_right, h1, mul_zero]

/-- The energy of a combination of orthonormal eigenvectors is at most their greatest energy. -/
theorem exists_energy_le_of_mem_span {J : Type*} [Fintype J] {Ψ : J → ℓ²(X, ℂ)} {E : J → ℝ}
    (hΨ : Orthonormal ℂ Ψ) (hE : ∀ j k, d k * Ψ j k + T (Ψ j) k = E j * Ψ j k) {μ : ℝ}
    (hμ : ∀ j, E j ≤ μ) {w : ℓ²(X, ℂ)} (hw : w ∈ Submodule.span ℂ (Set.range Ψ)) :
    ∃ z ∈ Submodule.span ℂ (Set.range Ψ), (∀ k, z k = d k * w k + T w k) ∧
      (⟪w, z⟫_ℂ).re ≤ μ * ‖w‖ ^ 2 := by
  have h : IsGappedGroundSpaceOn (Submodule.span ℂ (Set.range Ψ)) d T Ψ E (-∑ j, |E j|)
      (μ + ∑ j, |E j|) 0 :=
    { mem := fun j ↦ Submodule.subset_span ⟨j, rfl⟩
      orthonormal := hΨ
      eigen := hE
      le_energy := fun j ↦ (neg_le_neg (Finset.single_le_sum (f := fun j ↦ |E j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))).trans (neg_abs_le _)
      energy_le := fun j ↦ by linarith [hμ j]
      gap := fun y hy _ h0 ↦ by
        have h1 : y = 0 := by
          have h2 : y ∈ (Submodule.span ℂ (Set.range Ψ))ᗮ := by
            rw [Submodule.mem_orthogonal]
            intro u hu
            induction hu using Submodule.span_induction with
            | mem x hx => obtain ⟨j, rfl⟩ := hx; exact h0 j
            | zero => exact inner_zero_left _
            | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
            | smul c a _ ha => rw [inner_smul_left, ha, mul_zero]
          exact inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 h2 y hy)
        rw [h1]
        simp }
  obtain ⟨z, hz, h1, -, h2⟩ := h.exists_energy_of_mem_span hw
  exact ⟨z, hz, h1, h2.trans (le_of_eq (by ring))⟩

/-- **The low eigenvectors from a space of trial states.** Let `d`, `T` and `K` be as in
`LGT.FluxTail.exists_groundState_mem`. Let `e_i` be linearly independent vectors in `K` whose span
is in the domain of `H = d + T` with energies of at most `μ`, let the energy be at least `m` on `K`,
and at least `γ > μ` on the vectors in `K` that are orthogonal to all `e_i`. Then there are
orthonormal eigenvectors `Ψ_i` of `H` in `K`, as many as the `e_i`, with energies in `[m, μ]`, and
the energy is at least `γ` on the vectors of `K` that are orthogonal to all `Ψ_i`. -/
theorem exists_isGappedGroundSpaceOn_of_trialStates [K.HasOrthogonalProjection]
    (hd' : Tendsto d' cofinite atTop) (hdd : ∀ x ∈ S, d' x = d x)
    (hKS : ∀ ψ ∈ K, ∀ x ∉ S, ψ x = 0) (hT : IsSelfAdjoint T) (hTK : ∀ ψ ∈ K, T ψ ∈ K)
    (hdK : ∀ s, ∀ ψ ∈ K, phase d s ψ ∈ K) (hB : ∀ M, (B M).Finite) (hmono : Monotone B)
    (hex : ∀ x, ∃ M, x ∈ B M) {ι : Type*} [Fintype ι] {e : ι → ℓ²(X, ℂ)}
    (heK : ∀ i, e i ∈ K) (he : LinearIndependent ℂ e) {m μ γ : ℝ} (hμγ : μ < γ)
    (hlow : ∀ w ∈ Submodule.span ℂ (Set.range e), ∃ z : ℓ²(X, ℂ),
      (∀ k, z k = d k * w k + T w k) ∧ (⟪w, z⟫_ℂ).re ≤ μ * ‖w‖ ^ 2)
    (hm : ∀ w ∈ K, ∀ z : ℓ²(X, ℂ), (∀ k, z k = d k * w k + T w k) →
      m * ‖w‖ ^ 2 ≤ (⟪w, z⟫_ℂ).re)
    (hγ : ∀ w ∈ K, (∀ i, ⟪e i, w⟫_ℂ = 0) → ∀ z : ℓ²(X, ℂ), (∀ k, z k = d k * w k + T w k) →
      γ * ‖w‖ ^ 2 ≤ (⟪w, z⟫_ℂ).re) :
    ∃ (Ψ : ι → ℓ²(X, ℂ)) (E : ι → ℝ), IsGappedGroundSpaceOn K d T Ψ E m (μ - m) (γ - m) := by
  classical
  have heS : Submodule.span ℂ (Set.range e) ≤ K := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact heK i
  -- the eigenvectors, one after the other
  have key : ∀ n : ℕ, n ≤ Fintype.card ι → ∃ (Ψ : Fin n → ℓ²(X, ℂ)) (E : Fin n → ℝ),
      (∀ j, Ψ j ∈ K) ∧ Orthonormal ℂ Ψ ∧ (∀ j k, d k * Ψ j k + T (Ψ j) k = E j * Ψ j k) ∧
        ∀ j, E j ≤ μ := by
    intro n
    induction n with
    | zero => exact fun _ ↦ ⟨Fin.elim0, Fin.elim0, fun j ↦ j.elim0,
        ⟨fun j ↦ j.elim0, fun j ↦ j.elim0⟩, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
    | succ n ih =>
      intro hn
      obtain ⟨Ψ, E, h1, h2, h3, h4⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨v, hv, hv1, hvΨ⟩ := exists_mem_span_orthogonal he Ψ (by simpa using hn)
      obtain ⟨z, hz, hzμ⟩ := hlow v hv
      obtain ⟨y, E₁, hyK, hy1, hyE, hyΨ, hy⟩ := exists_eigenvector_orthogonal hd' hdd hKS hT hTK hdK
        hB hmono hex h1 h2 h3 (heS hv) hv1 hvΨ hz
      have h5 := hy v z (heS hv) hvΨ hz
      rw [hv1, one_pow, mul_one] at h5 hzμ
      refine ⟨Fin.snoc Ψ y, Fin.snoc E E₁, fun j ↦ ?_, orthonormal_snoc h2 hy1 hyΨ, fun j ↦ ?_,
        fun j ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun j ↦ ?_) j
        · rwa [Fin.snoc_last]
        · rw [Fin.snoc_castSucc]; exact h1 j
      · refine Fin.lastCases ?_ (fun j ↦ ?_) j
        · simpa only [Fin.snoc_last] using hyE
        · simpa only [Fin.snoc_castSucc] using h3 j
      · refine Fin.lastCases ?_ (fun j ↦ ?_) j
        · rw [Fin.snoc_last]; linarith
        · rw [Fin.snoc_castSucc]; exact h4 j
  obtain ⟨Ψ, E, h1, h2, h3, h4⟩ := key _ le_rfl
  let σ := Fintype.equivFin ι
  refine ⟨Ψ ∘ σ, E ∘ σ, ⟨fun i ↦ h1 _, h2.comp _ σ.injective, fun i ↦ h3 _, fun i ↦ ?_,
    fun i ↦ by simpa using h4 (σ i), fun y hy hfin hyΨ ↦ ?_⟩⟩
  · have h5 := hm _ (h1 (σ i)) ((E (σ i) : ℂ) • Ψ (σ i)) fun k ↦ (h3 (σ i) k).symm
    rwa [inner_smul_right, Complex.re_ofReal_mul, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq,
      h2.1, one_pow, mul_one, mul_one] at h5
  · -- the gap
    have hyΨ' : ∀ j, ⟪Ψ j, y⟫_ℂ = 0 := fun j ↦ by simpa using hyΨ (σ.symm j)
    obtain ⟨η, hη⟩ := exists_diag_of_finite (d := d) hfin
    have hu : ∀ k, (η + T y) k = d k * y k + T y k := fun k ↦ by
      rw [lp.coeFn_add, Pi.add_apply, hη]
    have h5 : ∑' x, d x * ‖y x‖ ^ 2 + (⟪y, T y⟫_ℂ).re = (⟪y, η + T y⟫_ℂ).re := by
      rw [tsum_diag_eq_inner hη, inner_add_right, Complex.add_re]
    rw [h5, add_sub_cancel]
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    have hy0' : 0 < ‖y‖ := norm_pos_iff.2 hy0
    -- a normalized vector
    set r : ℂ := ((‖y‖⁻¹ : ℝ) : ℂ) with hr
    have hv1 : ‖r • y‖ = 1 := by
      rw [norm_smul, hr, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hy0'.ne']
    obtain ⟨y₁, E₁, hyK, hy1, hyE, hyΨ₁, hymin⟩ := exists_eigenvector_orthogonal hd' hdd hKS hT hTK
      hdK hB hmono hex h1 h2 h3 (K.smul_mem r hy) hv1
      (fun j ↦ by rw [inner_smul_right, hyΨ', mul_zero]) (z := r • (η + T y)) fun k ↦ by
        rw [map_smul, lp.coeFn_smul, Pi.smul_apply, hu, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_smul,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (hymin y _ hy hyΨ' hu)
    -- otherwise there are too many low eigenvectors
    by_contra hlt
    push Not at hlt
    have h6 : Orthonormal ℂ (Fin.snoc Ψ y₁ : Fin (Fintype.card ι + 1) → ℓ²(X, ℂ)) :=
      orthonormal_snoc h2 hy1 hyΨ₁
    obtain ⟨w, hw, hw1, hwe⟩ := exists_mem_span_orthogonal h6.linearIndependent e (by simp)
    obtain ⟨z, -, hz, hzE⟩ := exists_energy_le_of_mem_span (d := d) (T := T) h6
      (E := (Fin.snoc E E₁ : Fin (Fintype.card ι + 1) → ℝ)) (μ := max μ E₁) (fun j ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) j
        · simpa only [Fin.snoc_last] using hyE
        · simpa only [Fin.snoc_castSucc] using h3 j) (fun j ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) j
        · rw [Fin.snoc_last]; exact le_max_right _ _
        · rw [Fin.snoc_castSucc]; exact (h4 j).trans (le_max_left _ _)) hw
    have hwK : w ∈ K := by
      refine (Submodule.span_le.2 ?_ : Submodule.span ℂ _ ≤ K) hw
      rintro _ ⟨j, rfl⟩
      refine Fin.lastCases ?_ (fun j ↦ ?_) j
      · rwa [Fin.snoc_last]
      · rw [Fin.snoc_castSucc]; exact h1 j
    have h7 := (hγ w hwK hwe z hz).trans hzE
    rw [hw1, one_pow, mul_one, mul_one] at h7
    exact absurd h7 (not_le.2 (max_lt hμγ hlt))

end FluxTail

end LGT

end
