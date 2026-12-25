/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.DiagonalEnd
import LGTLean.Net.SimultaneousCutoff
import LGTLean.Net.TailAsymptotics
import LGTLean.Net.UnitaryEquivalence

/-!
# A cutoff that suffices for all systems with the same local constants

Consider operators `H` on systems of `N` sites, with a height `f i` for every site `i`, such that a
state with height above `j` at one site has energy at least `E₀ + d j`, where `E₀` is a lower bound
of `H`, and such that the coupling of the tails is at most `χ`. The function `d` and the number `χ`
are the same for all systems, and `d` grows at least linearly. Then for every `ε > 0` and every
bound `B` on the excitation energy, the cutoff `f i ≤ n` at all sites with
`n ≥ log N / log log N` leaves the weight `ε` outside and changes the eigenvalues below `E₀ + B` by
at most `ε`, if `N` is sufficiently large (`ManyBody.exists_card_cutoff_le`).

The second part expresses the distance of a vector to the states of a cutoff without a basis: for an
operator `A` that is diagonal in the basis, the vectors with `A ≤ r` are the sums of eigenvectors
with eigenvalues at most `r` (`ManyBody.energyCutoff`).

This file mentions no gauge theory and belongs in QICLean.
-/

open Filter Topology LGT Real
open scoped InnerProductSpace lp

universe u v w

noncomputable section

namespace ManyBody

/-- **One cutoff for all systems with the same local constants.** -/
theorem exists_card_cutoff_le {χ a B ε : ℝ} (hχ : 0 ≤ χ) (ha : 0 < a) (hB : 0 ≤ B) (hε : 0 < ε)
    {d : ℕ → ℝ} (hd : ∀ᶠ j : ℕ in atTop, a * (j + 1) + B ≤ d j) :
    ∃ N₀ : ℝ, ∀ (κ : Type u) (M : Type v) (ι : Type w) [AddCommGroup M] [Module ℂ M] [Fintype ι]
      (b : Module.Basis κ ℂ M) (H : Module.End ℂ M) (L : Submodule ℂ M) (f : ι → κ → ℕ) (E₀ : ℝ),
      (∀ i, HasTailEnergy b H (f i) χ fun n ↦ E₀ + d n) →
      (∀ x, E₀ * ‖toL2 b x‖ ^ 2 ≤ (basisInner b x (H x)).re) → ∀ hH : ∀ x ∈ L, H x ∈ L,
      N₀ ≤ Fintype.card ι → ∀ n : ℕ, log (Fintype.card ι) / log (log (Fintype.card ι)) ≤ n →
        (∀ (Ψ : L2Closure b L) (μ : ℝ), (Ψ, (μ : ℂ) • Ψ) ∈
            (operatorOn (M := L) (toL2Closure b L) (H.restrict hH)).closure.graph → μ ≤ E₀ + B →
          ‖(Ψ : ℓ²(κ, ℂ)) - (cutoffSpace fun k ↦ ∀ i, f i k ≤ n).starProjection
            (Ψ : ℓ²(κ, ℂ))‖ ^ 2 ≤ ε * ‖Ψ‖ ^ 2) ∧
        ((∀ s : Finset κ, ∃ q : κ → Prop, {k | q k}.Finite ∧ (∀ k ∈ s, q k) ∧
            ∀ [DecidablePred q], ∀ x ∈ L, cutoffEnd b q x ∈ L) →
          (∀ x ∈ L, cutoffEnd b (fun k ↦ ∀ i, f i k ≤ n) x ∈ L) →
          ∀ k, (minMaxBoundsOn b H L k).Nonempty → minMaxValueOn b H L k ≤ E₀ + B →
            minMaxValueOn b H (L ⊓ cutoffSpan b fun k ↦ ∀ i, f i k ≤ n) k ≤
              minMaxValueOn b H L k + ε) := by
  obtain ⟨m, hm, h⟩ := exists_eventually_cutoffError_le hχ hB ha hd hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  refine ⟨N₀, fun κ M ι _ _ _ b H L f E₀ hf hE₀ hH hN n hn ↦ ⟨fun Ψ μ hΨ h2 ↦ ?_,
    fun hq hPL k hne h2 ↦ ?_⟩⟩
  · by_cases h0 : Ψ = 0
    · simp [h0]
    have h1 : E₀ ≤ μ := le_of_mem_closure_graph hE₀ hΨ h0
    obtain ⟨-, h3, -⟩ := hN₀ _ hN n hn (μ - E₀) (sub_nonneg.2 h1) (by linarith)
    have h4 : ∀ j, E₀ + d j - μ = d j - (μ - E₀) := fun j ↦ by ring
    refine (HasTailEnergy.norm_sub_starProjection_forall_sq_le hf hΨ (m := m) n fun j hj ↦ ?_).trans
      ?_
    · have := hm j (Finset.mem_Ico.1 hj).1
      linarith
    · simp only [h4]
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  · have h1 : E₀ ≤ minMaxValueOn b H L k :=
      le_csInf hne fun e he ↦ le_of_mem_minMaxBoundsOn_of_forall hE₀ he
    obtain ⟨h3, -, h4⟩ := hN₀ _ hN n hn (minMaxValueOn b H L k - E₀) (sub_nonneg.2 h1)
      (by linarith)
    have h5 : ∀ j, E₀ + d j - minMaxValueOn b H L k = d j - (minMaxValueOn b H L k - E₀) :=
      fun j ↦ by ring
    have h6 := HasTailEnergy.minMaxValueOn_cutoff_forall_le hf hE₀ hH hq (k := k) (m := m) (n := n)
      hPL hne fun j hj ↦ by
        have := hm j (Finset.mem_Ico.1 hj).1
        linarith
    simp only [h5] at h6
    exact (h6 h3).trans (add_le_add_right h4 _)

/-! ### Cutoffs without a basis -/

section EnergyCutoff

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

/-- **The states with `A ≤ r`**: the sums of eigenvectors of `A` with real eigenvalues at most
`r`. -/
def energyCutoff (A : Module.End ℂ M) (r : ℝ) : Submodule ℂ M :=
  ⨆ t : {t : ℝ // t ≤ r}, A.eigenspace (t.val : ℂ)

/-- In a basis in which `A` is diagonal, the states with `A ≤ r` are the combinations of the basis
vectors with eigenvalue at most `r`. -/
theorem energyCutoff_eq_cutoffSpan {A : Module.End ℂ M} {ω : κ → ℝ}
    (hA : ∀ k, A (b k) = (ω k : ℂ) • b k) (r : ℝ) :
    energyCutoff A r = cutoffSpan b fun k ↦ ω k ≤ r := by
  refine le_antisymm (iSup_le fun t x hx ↦ mem_cutoffSpan.2 fun k hk ↦ ?_) fun x hx ↦ ?_
  · rw [Module.End.mem_eigenspace_iff] at hx
    have h1 : A = diagonalEnd b fun k ↦ (ω k : ℂ) :=
      b.ext fun k ↦ by rw [hA, diagonalEnd_basis]
    have h2 : (ω k : ℂ) * b.repr x k = (t.val : ℂ) * b.repr x k := by
      rw [← repr_diagonalEnd (b := b) (fun k ↦ (ω k : ℂ)), ← h1, hx, map_smul, Finsupp.smul_apply,
        smul_eq_mul]
    have h3 : ω k = t.val := by exact_mod_cast mul_right_cancel₀ hk h2
    exact h3.le.trans t.property
  · rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.mem_iSup_of_mem
      ⟨ω k, mem_cutoffSpan.1 hx k (Finsupp.mem_support_iff.1 hk)⟩
      (Module.End.mem_eigenspace_iff.2 (hA k))

/-- **The Hilbert space of `L` in the coefficients of an orthonormal basis.** Let `J` be a dense
embedding of `L` in a Hilbert space that preserves the inner product in which `b` is orthonormal. If
`T` has a compact resolvent on `L`, a unitary map identifies the closure of `L` in `ℓ²` with the
Hilbert space, and the closures of `T`. -/
theorem exists_unitary_l2Closure {L : Submodule ℂ M} {T : Module.End ℂ M} (hL : ∀ x ∈ L, T x ∈ L)
    {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] {J : L →ₗ[ℂ] 𝓗}
    (hJ : DenseRange J) (hin : ∀ x y : L, ⟪J x, J y⟫_ℂ = basisInner b (x : M) y) {s : ℝ}
    {R : 𝓗 →L[ℂ] 𝓗} (h : IsCompactResolvent J (T.restrict hL) s R) :
    ∃ W : L2Closure b L ≃ₗᵢ[ℂ] 𝓗, (∀ x, W (toL2Closure b L x) = J x) ∧
      ∀ u v, (W u, W v) ∈ (operatorOn J (T.restrict hL)).closure.graph ↔
        (u, v) ∈ (operatorOn (M := L) (toL2Closure b L) (T.restrict hL)).closure.graph := by
  obtain ⟨W, hW⟩ := exists_unitary_of_inner (denseRange_toL2Closure b L) hJ (LinearEquiv.refl ℂ L)
    fun x y ↦ by rw [inner_toL2Closure]; exact hin x y
  refine ⟨W, hW, fun u v ↦ ?_⟩
  have key := h.mem_graph_closure_map_iff (e := LinearEquiv.refl ℂ L) (W := W.symm)
    (J' := toL2Closure b L) (T' := T.restrict hL)
    (fun x ↦ by rw [LinearIsometryEquiv.symm_apply_eq]; exact (hW x).symm) (fun _ ↦ rfl) (W u) (W v)
  rw [W.symm_apply_apply, W.symm_apply_apply] at key
  exact key.symm

/-- **The distance to the states of a cutoff** in the closure of a space `L` of vectors is at most
the norm of the part outside the cutoff, if the cutoff preserves `L`. The distance is measured
after an isometry `W` that maps the dense vectors to vectors `J x` of another space. -/
theorem infDist_le_norm_sub_starProjection {L : Submodule ℂ M} {p : κ → Prop} [DecidablePred p]
    (hPL : ∀ x ∈ L, cutoffEnd b p x ∈ L) {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    {J : L →ₗ[ℂ] 𝓗} (W : L2Closure b L ≃ₗᵢ[ℂ] 𝓗) (hW : ∀ x, W (toL2Closure b L x) = J x)
    (Ψ : L2Closure b L) :
    Metric.infDist (W Ψ) (J '' {x | (x : M) ∈ cutoffSpan b p}) ≤
      ‖(Ψ : ℓ²(κ, ℂ)) - (cutoffSpace p).starProjection (Ψ : ℓ²(κ, ℂ))‖ := by
  refine (denseRange_toL2Closure b L).induction_on (p := fun Ψ ↦
    Metric.infDist (W Ψ) (J '' {x | (x : M) ∈ cutoffSpan b p}) ≤
      ‖(Ψ : ℓ²(κ, ℂ)) - (cutoffSpace p).starProjection (Ψ : ℓ²(κ, ℂ))‖) Ψ
    (isClosed_le ((Metric.continuous_infDist_pt _).comp W.continuous) (by fun_prop)) fun x ↦ ?_
  let y : L := ⟨cutoffEnd b p x, hPL x x.property⟩
  refine (Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem J
    (show y ∈ {x : L | (x : M) ∈ cutoffSpan b p} from cutoffEnd_mem _))).trans (le_of_eq ?_)
  rw [← hW, W.dist_map, dist_eq_norm]
  change ‖toL2 b (x : M) - toL2 b (cutoffEnd b p x)‖ = _
  rw [toL2_cutoffEnd]
  rfl

end EnergyCutoff

end ManyBody

end
