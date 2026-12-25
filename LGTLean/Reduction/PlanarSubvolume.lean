/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConfigEntropy
import LGTLean.Net.ProductTerms.GroupedSubvolumeLaw
import LGTLean.Net.RegisterCircuit
import LGTLean.Reduction.LocalHamiltonian

/-!
# The sub-volume law for planar Hamiltonians with infinitely many states at a link

Let `H = Σ_e u_e(k_e) + Σ_p T_p` be a planar Hamiltonian with the bounds `D`
(`LGT.LocalCutoff.IsPlanarHamiltonian`), on the square-summable functions of the configurations
`𝔼 → κ`, with links in a finite region `Λ` of the plane, of any shape and size. Let every `T_p` be a
sum of `N` products of operators on the single links with coefficients at most `J`
(`ManyBody.HasSiteProducts`), and let `Ω` be a normalized ground state with a gap `Δ` on all states.
Then the entropy of the links with positions in a rectangle of side `r` is at most

`C r^(1 + e₀)`, `e₀ < 1`,

with `C` and `e₀` depending on `D`, `J`, `N` and `Δ` only
(`LGT.LocalCutoff.exists_configEntropy_le_rpow`). The number of states of a link does not enter: it
may be infinite, and enters through the partition function `Z` of the energy of a link.

The same holds for the normalized restriction of `Ω` to finitely many states at every link, in any
finite sets `s e` that contain at least three quarters of the weight, with the links at a position
taken together (`LGT.LocalCutoff.exists_positionState_bounds`). These are the bounds of a position
and of the rectangles from which `LGT.AreaLawInterface.exists_regionEntropy_le_of_scan` starts.

*Proof.* For finitely many states this is
`LGT.SubvolumeLaw.exists_regionEntropy_filter_le_rpow`. On a fixed lattice the Hamiltonian with
heights at most `M` has, for large `M`, a unique ground state with gap `Δ/2`, which converges to `Ω`
as `M → ∞`; how large `M` has to be depends on the lattice, but the bound does not depend on `M`. A
bound of the entropy passes to the limit (`ManyBody.configEntropy_le_of_approx`).
-/

open Matrix ManyBody LGT.FluxTail Filter Topology
open scoped lp ENNReal

noncomputable section

namespace LGT

namespace LocalCutoff

variable {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype P] [DecidableEq κ]

/-! ### The Hamiltonian on finitely many states -/

omit [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ] in
/-- The matrix of an operator on a box, in the two notations. -/
theorem of_apply_boxIncl_single {I : Type*} [Fintype I] [DecidableEq I] (e : I ↪ (𝔼 → κ))
    (O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :
    (Matrix.of fun i j ↦ O (boxIncl e (EuclideanSpace.single j 1)) (e i)) =
      compressMatrix e O := by
  ext i j
  rw [of_apply, compressMatrix_apply]
  have h1 : boxIncl e (EuclideanSpace.single j 1) = ketL2 (e j) := lp.ext (funext fun x ↦ by
    rw [ketL2_apply]
    by_cases hx : x ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hx
      rw [boxIncl_apply_self]
      by_cases hk : k = j
      · subst hk
        simp
      · simp [hk]
    · rw [boxIncl_apply_of_notMem _ _ hx, ite_eq_right]
      rintro rfl
      exact hx ⟨j, rfl⟩)
  rw [h1]

omit [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ] in
/-- The matrix of a self-adjoint operator on a box is Hermitian. -/
theorem isHermitian_compressMatrix {I : Type*} [Fintype I] [DecidableEq I] (e : I ↪ (𝔼 → κ))
    {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hO : IsSelfAdjoint O) :
    (compressMatrix e O).IsHermitian := by
  have h1 := isHermitian_boxMatrix (e := e) (d := fun _ ↦ 0) hO
  rw [boxMatrix, of_apply_boxIncl_single] at h1
  simpa using h1

omit [DecidableEq κ] [Fintype P] [DecidableEq 𝔼] [Fintype 𝔼] in
/-- The weight outside heights `M` tends to zero. -/
theorem exists_norm_cut_compl_heightBox_lt [Finite 𝔼] (f : κ → ℕ) (Ω : ConfigL2 𝔼 κ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → ‖cut (heightBox f fun _ : 𝔼 ↦ M)ᶜ Ω‖ < ε := by
  classical
  have := Fintype.ofFinite 𝔼
  obtain ⟨F, hF⟩ := (Metric.tendsto_atTop.1 (tendsto_cut Ω)) ε hε
  refine ⟨F.sup fun k ↦ Finset.univ.sup fun e ↦ f (k e), fun M hM ↦ ?_⟩
  have h1 := hF F le_rfl
  rw [dist_comm, dist_eq_norm, sub_cut_apply] at h1
  have h2 : (F : Set (𝔼 → κ)) ⊆ heightBox f fun _ : 𝔼 ↦ M := fun k hk e ↦
    ((Finset.le_sup (f := fun e ↦ f (k e)) (Finset.mem_univ e)).trans
      (Finset.le_sup (f := fun k ↦ Finset.univ.sup fun e ↦ f (k e)) hk)).trans hM
  exact (norm_cut_le_of_subset (Set.compl_subset_compl.2 h2) Ω).trans_lt h1

/-! ### The sub-volume law -/

/-- **The sub-volume law for planar Hamiltonians.** For all bounds `D`, `N`, `J ≥ 0` and `Δ > 0`
there are `C ≥ 0` and `e₀ ∈ (0, 1)` with the following property. Let
`H = Σ_e u_e(k_e) + Σ_p T_p` be a planar Hamiltonian with the bounds `D` and links in a finite
region `Λ` of the plane, let every `T_p` be a sum of at most `N` products of operators on the links
with coefficients at most `J`, and let `Ω` be a normalized ground state with gap `Δ` on all states.
Then for every set `A` of positions and every rectangle `Q` of side `r` at a distance more than
`(2R + 11) r` from the boundary of `A`, the entropy of the links with positions in `A ∩ Q` is at
most `C r^(1 + e₀)`. For `A = Λ` every rectangle is allowed (`LGT.SubvolumeLaw.isSafe_univ`).

`C` and `e₀` do not depend on `Λ`, on the number of links or on the number of states of a link,
which may be infinite. **The gap is a hypothesis.** -/
theorem exists_configEntropy_le_rpow (D : PlanarBounds) (N : ℕ) {J Δ : ℝ} (hJ : 0 ≤ J)
    (hΔ : 0 < Δ) :
    ∃ C e₀ : ℝ, 0 ≤ C ∧ 0 < e₀ ∧ e₀ < 1 ∧
      ∀ {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Nonempty 𝔼] [Fintype P]
        {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
        {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ},
        IsPlanarHamiltonian D pos T S f u o → (∀ p, HasSiteProducts (S p) (T p) J N) →
        ∀ {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ},
          FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ →
          ∀ (A : Finset ↥Λ) (Q : IntRect), IsSafe Λ A (2 * D.R + 11) Q →
            configEntropy Ω (Finset.univ.filter fun e ↦ pos e ∈ rectRegion A Q) ≤
              ENNReal.ofReal (C * (Q.size : ℝ) ^ (1 + e₀)) := by
  classical
  obtain ⟨C, e₀, hC, h0, h1, H⟩ := SubvolumeLaw.exists_regionEntropy_filter_le_rpow D.b D.R D.n N hJ
    (half_pos hΔ) D.β_nonneg D.Z
  refine ⟨C, e₀, hC, h0, h1, ?_⟩
  intro 𝔼 κ P _ _ _ _ Λ pos T S f u o h hT Ω E₀ hΩ A Q hQ
  refine configEntropy_le_of_approx fun δ hδ K ↦ ?_
  set τ := ‖∑ p, T p‖
  have hτ : 0 ≤ τ := norm_nonneg _
  -- heights with a small weight outside
  set η := min (1 / 2) (min (Δ / (4 * (τ + 1))) (δ / (4 * (1 + 2 * τ / Δ)))) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨M₀, hM₀⟩ := exists_norm_cut_compl_heightBox_lt f Ω hη0
  set M := max M₀ (max (f o) (K.sup f)) with hM
  have h2 := hM₀ M (le_max_left _ _)
  let s : 𝔼 → Finset κ := fun _ ↦ states f M
  have hs : Set.range (boxConfig s) = heightBox f fun _ ↦ M := h.range_boxConfig_states fun _ ↦ M
  rw [← hs] at h2
  have hsa : IsSelfAdjoint (∑ p, T p) := isSelfAdjoint_sum _ fun p _ ↦ h.isSelfAdjoint p
  have h3 : 4 * τ * η ≤ Δ := by
    have h4 : η ≤ Δ / (4 * (τ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h4
    nlinarith
  obtain ⟨E, Φ, -, hΦ, hgap, hspan, hd⟩ := exists_isGapped_boxMatrix (e := boxConfig s) hsa le_rfl
    hΔ hΩ h2.le (min_le_left _ _) h3
  refine ⟨s, Φ, boxIncl (boxConfig s) Φ, fun e l hl ↦ h.mem_states.2 ((Finset.le_sup hl).trans
    ((le_max_right _ _).trans (le_max_right _ _))), hΦ,
    fun x ↦ (boxIncl_apply_self (boxConfig s) Φ x).symm, hd.trans_lt ?_, ?_⟩
  · have h4 : η ≤ δ / (4 * (1 + 2 * τ / Δ)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h4
    linarith
  have hbox : boxMatrix (boxConfig s) (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) =
      diagonal (fun k : ∀ e, s e ↦ ((∑ e, u e (k e) : ℝ) : ℂ)) +
        ∑ p, compressMatrix (boxConfig s) (T p) := by
    rw [boxMatrix, of_apply_boxIncl_single, compressMatrix_sum]
    rfl
  rw [hbox] at hgap hspan
  exact H Λ pos S (fun p ↦ compressMatrix (boxConfig s) (T p)) (fun e l ↦ u e l)
    (fun e ↦ ⟨o, h.mem_states.2 ((le_max_left _ _).trans (le_max_right _ _))⟩) h.card_pos_le
    h.edist_le h.card_le (fun p ↦ (hT p).hasKroneckerTerms s)
    (fun p ↦ isHermitian_compressMatrix _ (h.isSelfAdjoint p)) h.energy_vacuum
    (fun e ↦ (Finset.sum_coe_sort (s e) fun l ↦ Real.exp (-(D.β * u e l))).trans_le
      (h.sum_exp_le e (s e))) E Φ hΦ hgap hspan A Q hQ

/-! ### Finitely many states at every link -/

/-- **The normalized restriction of `Ω` to the states `s e` of the links**, with the links at a
position taken together. -/
def positionState {V : Type*} [Fintype V] [DecidableEq V] (pos : 𝔼 → V) (s : 𝔼 → Finset κ)
    (Ω : ConfigL2 𝔼 κ) : EuclideanSpace ℂ (∀ v, Fin (groupDim pos (fun e ↦ s e) v)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (groupEquiv pos fun e ↦ s e)
    ((‖boxRestr (boxConfig s) Ω‖ : ℂ)⁻¹ • boxRestr (boxConfig s) Ω)

omit [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ] in
theorem half_le_norm_boxRestr {I : Type*} [Fintype I] {e : I ↪ (𝔼 → κ)} {Ω : ConfigL2 𝔼 κ}
    (hΩ : ‖Ω‖ = 1) (h : ‖cut (Set.range e)ᶜ Ω‖ ≤ 1 / 2) : 1 / 2 ≤ ‖boxRestr e Ω‖ := by
  rw [← (boxIncl e).norm_map, boxIncl_boxRestr]
  have h1 := norm_sub_norm_le Ω (cut (Set.range e) Ω)
  rw [sub_cut_apply, hΩ] at h1
  linarith

/-- **The bounds from which the scan starts.** For all bounds `D`, `N`, `J ≥ 0` and `Δ > 0` there
are `C ≥ 0` and `e₀ ∈ (0, 1)` with the following property. Let `Ω` be a normalized ground state with
gap `Δ` on all states of a planar Hamiltonian with the bounds `D`, whose terms are sums of at most
`N` products of operators on the links with coefficients at most `J`. Let `s e` be finite sets of
states of the links such that the weight of `Ω` outside is at most `1/4`, and let `Ψ` be the
normalized restriction of `Ω`, with the links at a position taken together. Then `Ψ` is a unit
vector, the entropy of every position is at most `C`, and the entropy of `A ∩ Q` is at most
`C r^(1 + e₀)` for every set `A` of positions and every rectangle `Q` of side `r` at a distance more
than `(2R + 11) r` from the boundary of `A`. **The gap is a hypothesis.** -/
theorem exists_positionState_bounds (D : PlanarBounds) (N : ℕ) {J Δ : ℝ} (hJ : 0 ≤ J)
    (hΔ : 0 < Δ) :
    ∃ C e₀ : ℝ, 0 ≤ C ∧ 0 < e₀ ∧ e₀ < 1 ∧
      ∀ {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ] [Nonempty 𝔼] [Fintype P]
        {Λ : Finset (ℤ × ℤ)} {pos : 𝔼 → ↥Λ} {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
        {S : P → Finset 𝔼} {f : κ → ℕ} {u : 𝔼 → κ → ℝ} {o : κ},
        IsPlanarHamiltonian D pos T S f u o → (∀ p, HasSiteProducts (S p) (T p) J N) →
        ∀ {Ω : ConfigL2 𝔼 κ} {E₀ : ℝ},
          FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) Ω E₀ Δ →
          ∀ s : 𝔼 → Finset κ, ‖cut (Set.range (boxConfig s))ᶜ Ω‖ ≤ 1 / 2 →
            ‖positionState pos s Ω‖ = 1 ∧
            (∀ x, regionEntropy (positionState pos s Ω) {x} ≤ C) ∧
            ∀ (A : Finset ↥Λ) (Q : IntRect), IsSafe Λ A (2 * D.R + 11) Q →
              regionEntropy (positionState pos s Ω) (rectRegion A Q) ≤
                C * (Q.size : ℝ) ^ (1 + e₀) := by
  obtain ⟨C, e₀, hC, h0, h1, H⟩ := exists_configEntropy_le_rpow D N hJ hΔ
  refine ⟨4 * C, e₀, by positivity, h0, h1, ?_⟩
  intro 𝔼 κ P _ _ _ _ _ Λ pos T S f u o h hT Ω E₀ hΩ s hs
  have hhalf := half_le_norm_boxRestr hΩ.norm_eq_one hs
  have key : ∀ (A : Finset ↥Λ) (Q : IntRect), IsSafe Λ A (2 * D.R + 11) Q →
      regionEntropy (positionState pos s Ω) (rectRegion A Q) ≤
        4 * C * (Q.size : ℝ) ^ (1 + e₀) := fun A Q hQ ↦ by
    rw [positionState, regionEntropy_groupEquiv, mul_assoc]
    exact regionEntropy_le_four_mul (fun x ↦ boxRestr_apply _ _ x) hhalf (by positivity)
      (H h hT hΩ A Q hQ)
  refine ⟨?_, fun x ↦ ?_, key⟩
  · rw [positionState, LinearIsometryEquiv.norm_map]
    exact norm_smul_inv_norm (𝕜 := ℂ) (norm_pos_iff.1 (by linarith))
  · let Q : IntRect := ⟨x.val.1, x.val.1, x.val.2, x.val.2, le_rfl, le_rfl⟩
    have hx : rectRegion Finset.univ Q = {x} := by
      ext u
      simp only [mem_rectRegion, Finset.mem_univ, true_and, IntRect.mem_toFinset,
        Finset.mem_singleton, Q]
      constructor
      · rintro h
        exact Subtype.ext (Prod.ext (by omega) (by omega))
      · rintro rfl
        omega
    have hs : Q.size = 1 := by simp [IntRect.size, Q]
    have h2 := key Finset.univ Q (SubvolumeLaw.isSafe_univ Λ _ Q)
    rwa [hx, hs, Nat.cast_one, Real.one_rpow, mul_one] at h2

end LocalCutoff

end LGT

end
