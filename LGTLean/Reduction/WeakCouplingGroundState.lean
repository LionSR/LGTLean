/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.RegisterCircuit
import LGTLean.Reduction.BoxCompression
import LGTLean.Reduction.GroundStateLimit
import LGTLean.Reduction.ProductVacuum.GroundVector
import LGTLean.Reduction.ProductVacuum.OperatorNorm

/-!
# The gap at weak coupling of the sites, with any number of states of a site

Let `H = Σ_e u_e(k_e) + Σ_p T_p` on `ℓ²(𝔼 → κ)`, with a finite set `𝔼` of sites and any set `κ` of
states of a site. Let `u_e` vanish on one state `o` and be at least `Δ > 0` on the others, and let
the `T_p` be self-adjoint operators on at most `k` sites, at most `d` of them at a site, of norm
**less** than `v`, by a factor `ρ < 1`, with `2 e 2^{k/2} v d (k + 1) ≤ Δ`. **Then `H` has a
normalized ground state with a gap of at least `δ = Δ - 2 e 2^{k/2} v d > 0` on all states**
(`LGT.LocalCutoff.exists_isGappedGroundState_of_isWeakCoupling`). Neither the number of sites nor
that of the states of a site enters, and the energies `u_e` may have infinitely many states below a
level.

*Proof.* On finitely many states of a site this is
`LGT.ProductVacuum.IsWeakPerturbationIn.exists_unit_groundVector`. The ground states of the boxes
converge (`LGT.FluxTail.exists_isGappedGroundState_of_directed`).

The file mentions no gauge theory and belongs in QICLean.
-/

open Filter ManyBody Matrix LGT.FluxTail LGT.ProductVacuum
open scoped lp InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace LocalCutoff

variable {𝔼 κ P : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype P]
  {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {S : P → Finset 𝔼} {u : 𝔼 → κ → ℝ} {o : κ}
  {Δ v ρ : ℝ} {k d : ℕ}

/-- The quadratic form of the matrix on a box is the energy. -/
theorem _root_.LGT.FluxTail.energyForm_boxIncl {X I : Type*} [Fintype I] [DecidableEq I]
    (j : I ↪ X) (d : X → ℝ) (T : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (φ : EuclideanSpace ℂ I) :
    energyForm d T (boxIncl j φ) =
      (star (WithLp.ofLp φ) ⬝ᵥ (boxMatrix j d T *ᵥ WithLp.ofLp φ)).re := by
  rw [energyForm, ← re_inner_boxMatrix, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-- **The ground state on a box**: finitely many states of a site, among them `o`. -/
theorem exists_box_groundState (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (h : IsWeakCoupling (fun _ : 𝔼 ↦ o) u S Δ (√2 ^ k * v) k d)
    (hmem : ∀ p, T p ∈ (configNet 𝔼 κ).region (S p)) (hsa : ∀ p, IsSelfAdjoint (T p))
    (hT : ∀ p, ‖T p‖ ≤ ρ * v) {s : 𝔼 → Finset κ} (ho : ∀ e, o ∈ s e) :
    ∃ (ω : ConfigL2 𝔼 κ) (E : ℝ), ‖ω‖ = 1 ∧ Function.support ω ⊆ Set.range (boxConfig s) ∧
      energyForm (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) ω = E ∧
      (∀ x ∈ Set.range (boxConfig s), ((∑ e, u e (x e) : ℝ) : ℂ) * ω x + (∑ p, T p) ω x =
        E * ω x) ∧
      ∀ y : ConfigL2 𝔼 κ, Function.support y ⊆ Set.range (boxConfig s) →
        E * ‖y‖ ^ 2 + (Δ - 2 * Real.exp 1 * (√2 ^ k * v) * d) *
            (‖y‖ ^ 2 - ‖⟪ω, y⟫_ℂ‖ ^ 2) ≤
          energyForm (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) y := by
  classical
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ0.ne'
  let Φ : Interaction (fun e ↦ s e) S :=
    { term := fun p ↦ (ρ : ℂ)⁻¹ • compressMatrix (boxConfig s) (T p)
      mem := fun p ↦ Subalgebra.smul_mem _ (compressMatrix_boxConfig_mem (hmem p) s) _ }
  have hw : IsWeakCoupling (fun e ↦ (⟨o, ho e⟩ : s e)) (fun e a ↦ u e a) S Δ (√2 ^ k * v) k d :=
    { energy_vacuum := h.energy_vacuum
      le_energy := fun e a ha ↦ h.le_energy e a fun h' ↦ ha (Subtype.ext h')
      gap_pos := h.gap_pos
      card_support_le := h.card_support_le
      one_le := h.one_le
      card_terms_le := h.card_terms_le
      nonneg := h.nonneg
      weak := h.weak }
  have hv (p : P) : ‖Φ.term p‖ ≤ v := by
    refine (norm_smul_le _ _).trans ?_
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hρ0.le, inv_mul_le_iff₀ hρ0]
    exact (norm_compressMatrix_le _ _).trans (hT p)
  have hp := hw.isWeakPerturbationIn (σ := .trivial _)
    (fun p ↦ isLocal_of_mem_supportedOperators (Φ.mem p)) hv
  have hH : Matrix.diagonal (fun x ↦ (energy (fun e (a : s e) ↦ u e a) x : ℂ)) +
      (coupled Φ fun _ ↦ (ρ : ℂ)).hamiltonian =
        boxMatrix (boxConfig s) (fun k ↦ ∑ e, u e (k e)) (∑ p, T p) := by
    rw [boxMatrix_eq_add_compressMatrix, compressMatrix_sum]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun p _ ↦ ?_)
    change (ρ : ℂ) • ((ρ : ℂ)⁻¹ • compressMatrix (boxConfig s) (T p)) = _
    rw [smul_smul, mul_inv_cancel₀ hρc, one_smul]
  have hc : ‖fun _ : P ↦ (ρ : ℂ)‖ < 1 :=
    (pi_norm_const_le _).trans_lt (by rwa [Complex.norm_real, Real.norm_of_nonneg hρ0.le])
  obtain ⟨E, χ, h1, h2, -, h4⟩ := hp.exists_unit_groundVector hc
    (by rw [hH]; exact isHermitian_boxMatrix (isSelfAdjoint_sum _ fun p _ ↦ hsa p))
  rw [hH] at h2
  have hω : ∀ φ : EuclideanSpace ℂ (Config fun e ↦ s e),
      Function.support (boxIncl (boxConfig s) φ) ⊆ Set.range (boxConfig s) := fun φ x hx ↦
    by_contra fun h' ↦ hx (boxIncl_apply_of_notMem _ _ h')
  refine ⟨boxIncl (boxConfig s) (WithLp.toLp 2 χ), E, ?_, hω _, ?_, ?_, fun y hy ↦ ?_⟩
  · rw [LinearIsometry.norm_map, h1]
  · rw [energyForm_boxIncl, WithLp.ofLp_toLp, h2, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul]
    have h5 : star χ ⬝ᵥ χ = ((‖WithLp.toLp 2 χ‖ ^ 2 : ℝ) : ℂ) := by
      have h6 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 χ)
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h6
      rw [Complex.ofReal_pow]
      exact h6
    rw [h5, h1]
    simp
  · rintro _ ⟨i, rfl⟩
    have h5 := toEuclideanLin_boxMatrix (e := boxConfig s) (d := fun k ↦ ∑ e, u e (k e))
      (T := ∑ p, T p) (WithLp.toLp 2 χ) i
    rw [boxIncl_apply_self]
    refine h5.symm.trans ?_
    rw [toLpLin_apply, WithLp.ofLp_toLp, h2]
    rfl
  · have h5 : boxIncl (boxConfig s) (boxRestr (boxConfig s) y) = y := by
      rw [boxIncl_boxRestr]
      refine lp.ext (funext fun x ↦ ?_)
      by_cases hx : x ∈ Set.range (boxConfig s)
      · rw [cut_apply_of_mem hx]
      · rw [cut_apply_of_notMem hx]
        by_contra h'
        exact hx (hy (Ne.symm h'))
    have h6 := h4 (WithLp.ofLp (boxRestr (boxConfig s) y))
    rw [hH, ← energyForm_boxIncl, WithLp.toLp_ofLp, h5] at h6
    have h7 : ‖boxRestr (boxConfig s) y‖ = ‖y‖ := by
      rw [← (boxIncl (boxConfig s)).norm_map, h5]
    have h8 : ⟪boxIncl (boxConfig s) (WithLp.toLp 2 χ), y⟫_ℂ =
        star χ ⬝ᵥ WithLp.ofLp (boxRestr (boxConfig s) y) := by
      rw [inner_boxIncl, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rwa [h7, ← h8] at h6

/-- **The gap at weak coupling, with any number of states of a site.** Let `u_e` vanish on `o` and
be at least `Δ > 0` on the other states of a site, and let the self-adjoint terms `T_p` act on at
most `k` sites, at most `d` of them at a site, with `‖T_p‖ ≤ ρ v`, `ρ < 1`, and
`2 e 2^{k/2} v d (k + 1) ≤ Δ`. Then `H = Σ_e u_e + Σ_p T_p` has a ground state with the gap
`δ = Δ - 2 e 2^{k/2} v d` on all states. The numbers of sites and of states do not enter. -/
theorem exists_isGappedGroundState_of_isWeakCoupling (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (h : IsWeakCoupling (fun _ : 𝔼 ↦ o) u S Δ (√2 ^ k * v) k d)
    (hmem : ∀ p, T p ∈ (configNet 𝔼 κ).region (S p)) (hsa : ∀ p, IsSelfAdjoint (T p))
    (hT : ∀ p, ‖T p‖ ≤ ρ * v) :
    ∃ (Ω : ConfigL2 𝔼 κ) (E₀ : ℝ), FluxTail.IsGappedGroundState (fun k ↦ ∑ e, u e (k e))
      (∑ p, T p) Ω E₀ (Δ - 2 * Real.exp 1 * (√2 ^ k * v) * d) := by
  classical
  have hu (e : 𝔼) (l : κ) : 0 ≤ u e l := by
    by_cases hl : l = o
    · rw [hl, h.energy_vacuum]
    · exact h.gap_pos.le.trans (h.le_energy e l hl)
  choose ω E h1 h2 h3 h4 h5 using fun s : Finset κ ↦
    exists_box_groundState hρ0 hρ h hmem hsa hT (s := fun _ ↦ insert o s)
      fun _ ↦ Finset.mem_insert_self o s
  have hrange {s : Finset κ} {x : 𝔼 → κ} (hx : ∀ e, x e ∈ s) :
      x ∈ Set.range (boxConfig fun _ : 𝔼 ↦ insert o s) :=
    ⟨fun e ↦ ⟨x e, Finset.mem_insert_of_mem (hx e)⟩, rfl⟩
  have hmono {s t : Finset κ} (hst : s ≤ t) : Set.range (boxConfig fun _ : 𝔼 ↦ insert o s) ⊆
      Set.range (boxConfig fun _ : 𝔼 ↦ insert o t) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨fun e ↦ ⟨x e, Finset.insert_subset_insert o hst (x e).property⟩, rfl⟩
  refine exists_isGappedGroundState_of_directed (ω := ω) (E := E)
    (fun x ↦ Finset.sum_nonneg fun e _ ↦ hu e _) h.gapConstant_pos h1 h3 (fun s t hst ↦ ?_)
    (fun x ↦ ?_) fun y hy ↦ ?_
  · have h6 := h5 t (ω s) ((h2 s).trans (hmono hst))
    rwa [h1, one_pow, mul_one, h3] at h6
  · filter_upwards [eventually_ge_atTop (Finset.univ.image x)] with s hs
    exact h4 s x (hrange fun e ↦ hs (Finset.mem_image_of_mem x (Finset.mem_univ e)))
  · filter_upwards [eventually_ge_atTop (hy.toFinset.biUnion fun x ↦ Finset.univ.image x)] with s hs
    exact h5 s y fun x hx ↦ hrange fun e ↦ hs (Finset.mem_biUnion.2
      ⟨x, hy.mem_toFinset.2 hx, Finset.mem_image_of_mem x (Finset.mem_univ e)⟩)

end LocalCutoff

end LGT

end
