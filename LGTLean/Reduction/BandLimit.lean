/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BandResolvent
import LGTLean.Reduction.LocalLimits

/-!
# The entire isolated band in a local limit

Subtract a reference energy in the band. In finite volume the operator has norm at most
`δ` on the band and is bounded below in norm by `γ` on its orthogonal complement in
the sector. Under convergence on a common core, both estimates hold for the space of
local limits of the bands. In particular the second estimate excludes additional
states in the same energy window.

The point is that the finite projections and the Hamiltonian applied to them preserve
convergence in the sense of `TendstoLocally`. First use a core of *converging families*
to obtain asymptotic locality, then use completeness. The part orthogonal to the band
therefore also converges, and approximates the entire orthogonal complement in the limit.

This file belongs in QICLean together with `IsIsolatedBand`.
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace LGT

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- **An isolated spectral subspace in a sector.** The operator is measured relative to
the centre of the energy window. The last condition is on the graph restricted to the
sector. For a self-adjoint operator there, invariance and the two bounds separate the
two parts of the spectrum whenever `δ < γ`. -/
structure IsIsolatedSubspace (A : K →ₗ.[ℂ] K) (M B : Submodule ℂ K) (δ γ : ℝ) : Prop where
  /-- The subspace is closed. -/
  closed : IsClosed (B : Set K)
  /-- It lies in the chosen sector. -/
  le : B ≤ M
  /-- The operator maps the whole subspace to itself, with norm at most `δ`. -/
  apply : ∀ x ∈ B, ∃ z ∈ B, (x, z) ∈ A.graph ∧ ‖z‖ ≤ δ * ‖x‖
  /-- The orthogonal complement in the sector is separated in energy. -/
  gap : ∀ x z, (x, z) ∈ A.graph → x ∈ M ⊓ Bᗮ → z ∈ M → γ * ‖x‖ ≤ ‖z‖

/-- **Maximality of the isolated band.** Every invariant subspace of the sector
on which the shifted Hamiltonian is bounded by a number strictly below the separation
scale lies in this band. The competing subspace need not be closed. -/
theorem IsIsolatedSubspace.maximal [CompleteSpace K] {A : K →ₗ.[ℂ] K}
    {M B W : Submodule ℂ K} {δ γ r : ℝ} (h : IsIsolatedSubspace A M B δ γ)
    (ha : IsSelfAdjoint A) (hr : 0 ≤ r) (hrγ : r < γ) (hle : W ≤ M)
    (hw : ∀ x ∈ W, ∃ y ∈ W, (x, y) ∈ A.graph ∧ ‖y‖ ≤ r * ‖x‖) : W ≤ B := by
  have : CompleteSpace B := h.closed.completeSpace_coe
  have hγ := hr.trans_lt hrγ
  -- Projecting away the band commutes with the operator.
  have step {x y : K} (hx : x ∈ W) (hy : y ∈ W) (hxy : (x, y) ∈ A.graph) :
      γ * ‖x - B.starProjection x‖ ≤ ‖y - B.starProjection y‖ := by
    have hp := B.starProjection_apply_mem x
    obtain ⟨v, hv, hpv, -⟩ := h.apply _ hp
    have hd : (x - B.starProjection x, y - v) ∈ A.graph := A.graph.sub_mem hxy hpv
    have he : B.starProjection y = v := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv fun w hw ↦ ?_
      obtain ⟨u, hu, hwu, -⟩ := h.apply _ hw
      rw [ha.mem_graph_iff_inner.1 hwu _ _ hd]
      exact (Submodule.mem_orthogonal' _ _).1 (B.sub_starProjection_mem_orthogonal x) _ hu
    rw [he]
    exact h.gap _ _ hd ⟨M.sub_mem (hle hx) (h.le hp), B.sub_starProjection_mem_orthogonal x⟩
      (M.sub_mem (hle hy) (h.le hv))
  have hpow (n : ℕ) : ∀ x ∈ W, ‖x - B.starProjection x‖ ≤ (r / γ) ^ n * ‖x‖ := by
    induction n with
    | zero =>
      intro x _
      rw [pow_zero, one_mul, ← Submodule.starProjection_orthogonal_val]
      exact Bᗮ.norm_starProjection_apply_le x
    | succ n ih =>
      intro x hx
      obtain ⟨y, hy, hxy, hnorm⟩ := hw _ hx
      apply le_of_mul_le_mul_left _ hγ
      refine (step hx hy hxy).trans ((ih _ hy).trans ?_)
      refine (mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ (r / γ) ^ n)).trans ?_
      rw [pow_succ]
      apply le_of_eq
      field_simp
  intro x hx
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr hγ.le)
    ((div_lt_one hγ).2 hrγ)).mul_const ‖x‖
  rw [zero_mul] at ht
  have he := ge_of_tendsto ht (.of_forall fun n ↦ hpow n x hx)
  exact B.starProjection_eq_self_iff.1 (sub_eq_zero.1 (norm_le_zero_iff.1 he)).symm

variable {I : Type*} {l : Filter I} {H : I → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)] [CompleteSpace K]
  {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜]
  {v : ∀ i, 𝒜 →ₗ[ℂ] H i} {u : 𝒜 →ₗ[ℂ] K}
  {A : ∀ i, H i →ₗ.[ℂ] H i} {A' : K →ₗ.[ℂ] K}
  {F : ∀ i, Submodule ℂ (H i)} {M : Submodule ℂ K} {m : I → ℕ}
  {Ψ : ∀ i, Fin (m i + 1) → H i} {lam : ∀ i, Fin (m i + 1) → ℝ}
  {δ γ : ℝ}

/-- Assumptions on the finite-volume approximation. The comparison maps only have
to be given on a common space of local operators. -/
structure IsBandApproximation (l : Filter I) (v : ∀ i, 𝒜 →ₗ[ℂ] H i) (u : 𝒜 →ₗ[ℂ] K)
    (A : ∀ i, H i →ₗ.[ℂ] H i) (A' : K →ₗ.[ℂ] K) (F : ∀ i, Submodule ℂ (H i))
    (M : Submodule ℂ K) (Ψ : ∀ i, Fin (m i + 1) → H i) (lam : ∀ i, Fin (m i + 1) → ℝ)
    (δ γ : ℝ) : Prop where
  /-- Self-adjointness in finite volumes. -/
  finite : ∀ i, IsSelfAdjoint (A i)
  /-- Self-adjointness in the limit. -/
  infinite : IsSelfAdjoint A'
  /-- The norms of local vectors converge. -/
  norms : ∀ X, Tendsto (fun i ↦ ‖v i X‖) l (𝓝 ‖u X‖)
  /-- Common core for the resolvents. -/
  core : ∀ r : ℝ, r ≠ 0 → ∀ Y : 𝒜, ∀ ε > 0, ∃ O C : 𝒜, (u O, u C) ∈ A'.graph ∧
    ‖u C + (r * Complex.I) • u O - u Y‖ ≤ ε ∧ ∀ᶠ i in l, (v i O, v i C) ∈ (A i).graph ∧
      ‖v i C + (r * Complex.I) • v i O - v i Y‖ ≤ ε
  /-- Finite-volume sectors are preserved by the resolvents. -/
  resolvent : ∀ r : ℝ, ∀ hr : r ≠ 0, ∀ i, ∀ w ∈ F i, (finite i).resolventI hr w ∈ F i
  /-- The limiting sector is closed. -/
  closed : IsClosed (M : Set K)
  /-- The limiting sector is preserved by the resolvents. -/
  preserves : ∀ r : ℝ, ∀ hr : r ≠ 0, ∀ x ∈ M, infinite.resolventI hr x ∈ M
  /-- Every vector of the limiting sector is approximable in the finite sectors. -/
  near : ∀ x ∈ M, ∀ ε > 0, ∃ X, ‖x - u X‖ ≤ ε ∧ ∀ᶠ i in l, ∃ w ∈ F i, ‖v i X - w‖ ≤ ε
  /-- Uniform isolation of the finite bands. -/
  band : ∀ i, IsIsolatedBand (A i) (F i) (Ψ i) (lam i) δ γ
  /-- The half-width is nonnegative. -/
  nonneg : 0 ≤ δ
  /-- The separating scale is positive. -/
  pos : 0 < γ
  /-- A convenient choice of window for the resolvent approximation. -/
  separated : 4 * δ ≤ γ

namespace IsBandApproximation

variable [l.NeBot] (h : IsBandApproximation l v u A A' F M Ψ lam δ γ)

include h

/-- Local limits of vectors and their images belong to the limiting graph. -/
theorem mem_graph {w y : ∀ i, H i} {x z : K} (hw : TendstoLocally l v u w x)
    (hy : TendstoLocally l v u y z) (hwy : ∀ i, (w i, y i) ∈ (A i).graph) :
    (x, z) ∈ A'.graph := by
  let r : ℂ := ((1 : ℝ) : ℂ) * Complex.I
  have h₁ := (hy.add (hw.smul r)).resolventI h.finite h.infinite one_ne_zero
    (h.core 1 one_ne_zero)
  have h₂ : h.infinite.resolventI one_ne_zero (z + r • x) = x :=
    (h₁.congr' (.of_forall fun i ↦ (h.finite i).resolventI_apply_add one_ne_zero
      (hwy i))).unique h.norms hw
  have h₃ := h.infinite.resolventI_mem_graph one_ne_zero (z + r • x)
  rw [h₂, show ((1 : ℝ) : ℂ) * Complex.I = r from rfl, add_sub_cancel_right] at h₃
  exact h₃

/-- **Convergence of the band part and its energy.** Given `s i → t`, write `w i` for its
band part and `y i = A i (w i)`. Their limits `x, z` are in the limiting band,
`z = A' x`, and `t - x` is orthogonal to the entire limiting band. -/
theorem projection {s w y : ∀ i, H i} {t : K} (ht : t ∈ M)
    (hs : TendstoLocally l v u s t) (hw : ∀ i, w i ∈ bandSpan (Ψ i))
    (hy : ∀ i, y i ∈ bandSpan (Ψ i))
    (ho : ∀ i, s i - w i ∈ F i ⊓ (bandSpan (Ψ i))ᗮ)
    (hwy : ∀ i, (w i, y i) ∈ (A i).graph) :
    ∃ x ∈ localLimitSpace l v u M (fun i ↦ bandSpan (Ψ i)),
      ∃ z ∈ localLimitSpace l v u M (fun i ↦ bandSpan (Ψ i)),
      TendstoLocally l v u w x ∧ TendstoLocally l v u y z ∧ (x, z) ∈ A'.graph ∧
      t - x ∈ (localLimitSpace l v u M (fun i ↦ bandSpan (Ψ i)))ᗮ := by
  let X : limitFamilies l v u M := ⟨s, t, ht, hs⟩
  have hc := fun r hr ↦ isLocalCore_limitFamilies h.finite h.infinite hr
    (h.core r hr) (h.preserves r hr)
  obtain ⟨hw', hy'⟩ := isAsymptoticallyLocal_band_part h.finite hc h.nonneg h.pos
    h.separated h.band h.resolvent hw hy ho hwy (X := X) (.of_forall fun _ ↦ rfl)
    ((hs.tendsto_norm h.norms).eventually_le_const (lt_add_one _))
  obtain ⟨x, hx, h₁⟩ := hw'.exists_tendstoLocally h.norms h.closed
  obtain ⟨z, hz, h₂⟩ := hy'.exists_tendstoLocally h.norms h.closed
  refine ⟨x, ⟨hx, w, hw, h₁⟩, z, ⟨hz, y, hy, h₂⟩, h₁, h₂, h.mem_graph h₁ h₂ hwy,
    (Submodule.mem_orthogonal _ _).2 ?_⟩
  rintro b ⟨-, a, ha, h₃⟩
  have he := h₃.tendsto_inner h.norms (hs.sub h₁)
  exact tendsto_nhds_unique he (tendsto_const_nhds.congr fun i ↦
    ((Submodule.mem_orthogonal _ _).1 (ho i).2 _ (ha i)).symm)

/-- The shifted operator leaves the limiting band invariant with the finite norm bound. -/
theorem exists_apply {x : K} (hx : x ∈ localLimitSpace l v u M (fun i ↦ bandSpan (Ψ i))) :
    ∃ z ∈ localLimitSpace l v u M (fun i ↦ bandSpan (Ψ i)), (x, z) ∈ A'.graph ∧
      ‖z‖ ≤ δ * ‖x‖ := by
  obtain ⟨hx, w, hw, hw'⟩ := hx
  choose y hy hwy hn using fun i ↦ (h.band i).exists_apply h.nonneg (hw i)
  obtain ⟨x', -, z, hz, h₁, h₂, h₃, -⟩ := h.projection hx hw' hw hy
    (fun i ↦ by rw [sub_self]; exact Submodule.zero_mem _) hwy
  rw [h₁.unique h.norms hw'] at h₃
  exact ⟨z, hz, h₃, le_of_tendsto_of_tendsto' (h₂.tendsto_norm h.norms)
    ((hw'.tendsto_norm h.norms).const_mul δ) hn⟩

/-- The entire orthogonal complement is recovered from the finite orthogonal complements. -/
theorem exists_rest {P : I → ℕ} (hP : Tendsto P l atTop) {x : K}
    (hx : x ∈ M ⊓ (localLimitSpace l v u M (fun i ↦ bandSpan (Ψ i)))ᗮ) :
    ∃ s : ∀ i, H i, (∀ i, s i ∈ F i ⊓ (bandSpan (Ψ i))ᗮ) ∧ TendstoLocally l v u s x := by
  obtain ⟨s, hs, hs'⟩ := TendstoLocally.exists_of_near hP h.norms (h.near x hx.1)
  have he : ∀ i, ∃ w ∈ bandSpan (Ψ i), s i - w ∈ F i ⊓ (bandSpan (Ψ i))ᗮ := by
    intro i
    have : FiniteDimensional ℂ (bandSpan (Ψ i)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have hle : bandSpan (Ψ i) ≤ F i :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun j ↦ (h.band i).mem j.succ)
    have hm := (bandSpan (Ψ i)).starProjection_apply_mem (s i)
    exact ⟨_, hm, (F i).sub_mem (hs i) (hle hm),
      (bandSpan (Ψ i)).sub_starProjection_mem_orthogonal _⟩
  choose w hw ho using he
  choose y hy hwy _ using fun i ↦ (h.band i).exists_apply h.nonneg (hw i)
  obtain ⟨b, hb, _, -, hw', -, -, hb'⟩ := h.projection hx.1 hs' hw hy ho hwy
  have hb₀ : b = 0 := by
    have h₁ := (Submodule.mem_orthogonal _ _).1 hb' _ hb
    have h₂ := (Submodule.mem_orthogonal _ _).1 hx.2 _ hb
    simpa only [inner_sub_right, h₂, zero_sub, neg_eq_zero, inner_self_eq_zero] using h₁
  exact ⟨_, ho, by simpa only [hb₀, sub_zero] using hs'.sub hw'⟩

/-- **Local limits of the finite bands form an isolated spectral subspace.** -/
theorem isIsolatedSubspace {P : I → ℕ} (hP : Tendsto P l atTop) :
    IsIsolatedSubspace A' M (localLimitSpace l v u M (fun i ↦ bandSpan (Ψ i))) δ γ := by
  refine ⟨isClosed_localLimitSpace hP h.norms h.closed _, fun _ hx ↦ hx.1,
    fun _ hx ↦ h.exists_apply hx, ?_⟩
  intro x z hxz hx hz
  have hzo : z ∈ (localLimitSpace l v u M (fun i ↦ bandSpan (Ψ i)))ᗮ := by
    refine (Submodule.mem_orthogonal _ _).2 fun b hb ↦ ?_
    obtain ⟨a, ha, hba, -⟩ := h.exists_apply hb
    rw [← h.infinite.mem_graph_iff_inner.1 hxz _ _ hba]
    exact (Submodule.mem_orthogonal _ _).1 hx.2 _ ha
  refine le_norm_of_finite_volumes h.finite h.infinite h.norms (h.core 1 one_ne_zero)
    (F := fun i ↦ F i ⊓ (bandSpan (Ψ i))ᗮ) (fun i w hw ↦ (h.band i).resolventI_mem_rest
      (h.finite i) one_ne_zero (h.resolvent 1 one_ne_zero i) hw) h.pos.le
    (.of_forall fun i w y hwy hw ↦ ?_) ?_ hxz hx ⟨hz, hzo⟩
  · have h₁ := (h.band i).sq_mul_norm_sq_le (h.finite i) hwy hw
    rw [← mul_pow] at h₁
    exact le_of_sq_le_sq h₁ (norm_nonneg _)
  · intro b hb ε hε
    obtain ⟨s, hs, hs'⟩ := h.exists_rest hP hb
    obtain ⟨X, hX, h₁⟩ := hs' ε hε
    exact ⟨X, hX, h₁.mono fun i hi ↦ ⟨s i, hs i, by rwa [norm_sub_rev]⟩⟩

end IsBandApproximation

end LGT

end
