/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InvariantSector
import LGTLean.Reduction.AsymptoticBand

/-!
# Vectors of finite volumes with a limit in infinite volume

Let `v_i(X) = X Ω_i ∈ H_i` be the vectors of the local operators `X ∈ 𝒜` in finite volumes, as in
`LGT.IsAsymptoticallyLocal`, and `u(X) = X Ω ∈ K` those in the Hilbert space of the infinite volume,
with `‖v_i(X)‖ → ‖u(X)‖`. A family `y_i ∈ H_i` *converges locally* to `x ∈ K` if one local operator
approximates `y_i`, for all large `i`, and `x`, up to any `ε > 0` (`LGT.TendstoLocally`). Then
`‖y_i‖ → ‖x‖`, and the resolvents of Hamiltonians with a common core preserve the convergence
(`LGT.TendstoLocally.resolventI`).

For a subspace `M` of `K` the families with a limit in `M` form a vector space
(`LGT.limitFamilies`). If the resolvents of the Hamiltonian in infinite volume preserve `M`, this
space takes the place of the local operators: it is a common core of the Hamiltonians
(`LGT.isLocalCore_limitFamilies`), so the theorems on isolated bands apply to it, and approximate
eigenvectors that are approximated by such families give approximate eigenvectors in `M`
(`LGT.exists_mem_graph_of_limitFamilies`). For the subspace of the gauge-invariant vectors no
gauge-invariant local operators have to be constructed. Conversely, lower bounds for `‖A_i w‖` in
finite volumes pass to infinite volume (`LGT.le_norm_of_finite_volumes`).
-/

open Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace ManyBody.UnitaryFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {V : UnitaryFlow E}
  {K : Submodule ℂ E}

theorem Preserves.rotate (h : V.Preserves K) (r : ℝ) : (V.rotate r).Preserves K := fun t x hx ↦ by
  rw [rotate_apply]
  exact K.smul_mem _ (h t x hx)

/-- The resolvents of the generator preserve a closed subspace that the unitary group preserves. -/
theorem Preserves.resolventI_mem [CompleteSpace E] [CompleteSpace K] (h : V.Preserves K)
    (hA : IsSelfAdjoint V.generator) {μ : ℝ} (hμ : μ ≠ 0) {x : E} (hx : x ∈ K) :
    hA.resolventI hμ x ∈ K := by
  have hW := (V.restrict h).isSelfAdjoint_generator
  set z := hW.resolventI hμ ⟨x, hx⟩ with hz
  have h1 := (mem_generator_graph_restrict h).1 (hW.resolventI_mem_graph hμ ⟨x, hx⟩)
  rw [← hz] at h1
  have h2 := hA.resolventI_apply_add hμ h1
  have h3 : ((⟨x, hx⟩ - (μ * Complex.I) • z : K) : E) + (μ * Complex.I) • (z : E) = x := by
    rw [Submodule.coe_sub, Submodule.coe_smul, sub_add_cancel]
  rw [h3] at h2
  rw [h2]
  exact z.property

/-- The generator maps the vectors of a preserved closed subspace into the subspace. -/
theorem Preserves.snd_mem_of_mem_graph (h : V.Preserves K) (hK : IsClosed (K : Set E)) {x y : E}
    (hxy : (x, y) ∈ V.generator.graph) (hx : x ∈ K) : y ∈ K := by
  rw [mem_graph_generator, mem_generatorGraph, hasDerivAt_iff_tendsto_slope] at hxy
  have h1 := hK.mem_of_tendsto hxy (.of_forall fun t ↦ ?_)
  · have h2 := K.smul_mem Complex.I h1
    dsimp only at h2
    rwa [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] at h2
  · rw [slope_def_module]
    exact (K.restrictScalars ℝ).smul_mem _ (K.sub_mem (h t x hx) (h 0 x hx))

end ManyBody.UnitaryFlow

namespace LGT

variable {I : Type*} {l : Filter I} {H : I → Type*} [∀ i, NormedAddCommGroup (H i)]
  [∀ i, InnerProductSpace ℂ (H i)] {𝒜 : Type*} [AddCommGroup 𝒜] [Module ℂ 𝒜]
  {v : ∀ i, 𝒜 →ₗ[ℂ] H i} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {u : 𝒜 →ₗ[ℂ] K}

/-- **Local convergence** of vectors `y_i` of finite volumes to a vector `x` in infinite volume. -/
def TendstoLocally (l : Filter I) (v : ∀ i, 𝒜 →ₗ[ℂ] H i) (u : 𝒜 →ₗ[ℂ] K) (y : ∀ i, H i) (x : K) :
    Prop :=
  ∀ ε > 0, ∃ X : 𝒜, ‖x - u X‖ ≤ ε ∧ ∀ᶠ i in l, ‖y i - v i X‖ ≤ ε

namespace TendstoLocally

variable {y y' : ∀ i, H i} {x x' : K}

theorem of_local (X : 𝒜) : TendstoLocally l v u (fun i ↦ v i X) (u X) := fun ε hε ↦
  ⟨X, by rw [sub_self, norm_zero]; exact hε.le,
    .of_forall fun i ↦ by rw [sub_self, norm_zero]; exact hε.le⟩

theorem add (h : TendstoLocally l v u y x) (h' : TendstoLocally l v u y' x') :
    TendstoLocally l v u (fun i ↦ y i + y' i) (x + x') := fun ε hε ↦ by
  obtain ⟨X, hx, hX⟩ := h (ε / 2) (by positivity)
  obtain ⟨X', hx', hX'⟩ := h' (ε / 2) (by positivity)
  refine ⟨X + X', ?_, (hX.and hX').mono fun i hi ↦ ?_⟩
  · rw [map_add, add_sub_add_comm]
    exact (norm_add_le _ _).trans (by linarith)
  · rw [map_add, add_sub_add_comm]
    exact (norm_add_le _ _).trans (by linarith [hi.1, hi.2])

theorem smul (h : TendstoLocally l v u y x) (r : ℂ) :
    TendstoLocally l v u (fun i ↦ r • y i) (r • x) := fun ε hε ↦ by
  obtain ⟨X, hx, hX⟩ := h (ε / (‖r‖ + 1)) (by positivity)
  have h1 : ‖r‖ * (ε / (‖r‖ + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg r]
  refine ⟨r • X, ?_, hX.mono fun i hi ↦ ?_⟩
  · rw [map_smul, ← smul_sub, norm_smul]
    exact (mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans h1
  · rw [map_smul, ← smul_sub, norm_smul]
    exact (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans h1

/-- The norms converge. -/
theorem tendsto_norm (hu : ∀ X, Tendsto (fun i ↦ ‖v i X‖) l (𝓝 ‖u X‖))
    (h : TendstoLocally l v u y x) : Tendsto (fun i ↦ ‖y i‖) l (𝓝 ‖x‖) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨X, hx, hX⟩ := h (ε / 4) (by positivity)
  filter_upwards [hX, Metric.tendsto_nhds.1 (hu X) (ε / 4) (by positivity)] with i h1 h2
  rw [Real.dist_eq] at h2 ⊢
  have h3 := (abs_norm_sub_norm_le (y i) (v i X)).trans h1
  have h4 := (abs_norm_sub_norm_le x (u X)).trans hx
  rw [abs_le] at h3 h4
  rw [abs_lt] at h2 ⊢
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

variable [∀ i, CompleteSpace (H i)] [CompleteSpace K] {A : ∀ i, H i →ₗ.[ℂ] H i}
  (hA : ∀ i, IsSelfAdjoint (A i)) {A' : K →ₗ.[ℂ] K} (hA' : IsSelfAdjoint A')

private theorem norm_resolventI_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {B : E →ₗ.[ℂ] E} (hB : IsSelfAdjoint B) {μ : ℝ} (hμ : μ ≠ 0) {o c w y : E}
    (hoc : (o, c) ∈ B.graph) {ε : ℝ} (h1 : ‖y - w‖ ≤ |μ| * (ε / 2))
    (h2 : ‖c + (μ * Complex.I) • o - w‖ ≤ |μ| * (ε / 2)) : ‖hB.resolventI hμ y - o‖ ≤ ε := by
  have h3 := hB.mul_norm_resolventI_le hμ (y - (c + (μ * Complex.I) • o))
  rw [map_sub, hB.resolventI_apply_add hμ hoc] at h3
  refine le_of_mul_le_mul_left (h3.trans ?_) (abs_pos.2 hμ)
  have h4 : y - (c + (μ * Complex.I) • o) = (y - w) - (c + (μ * Complex.I) • o - w) := by abel
  rw [h4]
  exact (norm_sub_le _ _).trans (by linarith)

/-- **The resolvents preserve the local convergence**, if the local operators are a common core of
the Hamiltonians in finite and in infinite volume. -/
theorem resolventI {μ : ℝ} (hμ : μ ≠ 0)
    (hc : ∀ Y : 𝒜, ∀ ε > 0, ∃ O C : 𝒜, (u O, u C) ∈ A'.graph ∧
      ‖u C + (μ * Complex.I) • u O - u Y‖ ≤ ε ∧ ∀ᶠ i in l, (v i O, v i C) ∈ (A i).graph ∧
        ‖v i C + (μ * Complex.I) • v i O - v i Y‖ ≤ ε) (h : TendstoLocally l v u y x) :
    TendstoLocally l v u (fun i ↦ (hA i).resolventI hμ (y i)) (hA'.resolventI hμ x) := by
  intro ε hε
  have hμ0 := abs_pos.2 hμ
  obtain ⟨Y, hx, hY⟩ := h (|μ| * (ε / 2)) (by positivity)
  obtain ⟨O, C, h1, h2, h3⟩ := hc Y (|μ| * (ε / 2)) (by positivity)
  exact ⟨O, norm_resolventI_sub_le hA' hμ h1 hx h2,
    (hY.and h3).mono fun i hi ↦ norm_resolventI_sub_le (hA i) hμ hi.2.1 hi.1 hi.2.2⟩

end TendstoLocally

variable (l v u) in
/-- **The families of vectors with a limit in a subspace** `M` of the infinite volume. -/
def limitFamilies (M : Submodule ℂ K) : Submodule ℂ (∀ i, H i) where
  carrier := {y | ∃ x ∈ M, TendstoLocally l v u y x}
  zero_mem' := ⟨0, M.zero_mem, by
    have h := TendstoLocally.of_local (l := l) (v := v) (u := u) 0
    simp only [map_zero] at h
    exact h⟩
  add_mem' := by
    rintro y y' ⟨x, hx, h⟩ ⟨x', hx', h'⟩
    exact ⟨x + x', M.add_mem hx hx', h.add h'⟩
  smul_mem' := by
    rintro r y ⟨x, hx, h⟩
    exact ⟨r • x, M.smul_mem r hx, h.smul r⟩

variable (l v u) in
/-- The member of a family in the volume `i`. -/
def familyVector (M : Submodule ℂ K) (i : I) : limitFamilies l v u M →ₗ[ℂ] H i :=
  LinearMap.proj i ∘ₗ (limitFamilies l v u M).subtype

section Core

variable [∀ i, CompleteSpace (H i)] [CompleteSpace K] {A : ∀ i, H i →ₗ.[ℂ] H i}
  (hA : ∀ i, IsSelfAdjoint (A i)) {A' : K →ₗ.[ℂ] K} (hA' : IsSelfAdjoint A') {M : Submodule ℂ K}

include hA in
/-- **The families with a limit in `M` are a common core**, if the resolvents of the Hamiltonian in
infinite volume preserve `M`. -/
theorem isLocalCore_limitFamilies {μ : ℝ} (hμ : μ ≠ 0)
    (hc : ∀ Y : 𝒜, ∀ ε > 0, ∃ O C : 𝒜, (u O, u C) ∈ A'.graph ∧
      ‖u C + (μ * Complex.I) • u O - u Y‖ ≤ ε ∧ ∀ᶠ i in l, (v i O, v i C) ∈ (A i).graph ∧
        ‖v i C + (μ * Complex.I) • v i O - v i Y‖ ≤ ε)
    (hM : ∀ x ∈ M, hA'.resolventI hμ x ∈ M) :
    IsLocalCore l (familyVector l v u M) A μ := by
  rintro ⟨y, x, hx, hy⟩ ε hε
  let O : limitFamilies l v u M := ⟨fun i ↦ (hA i).resolventI hμ (y i),
    hA'.resolventI hμ x, hM x hx, hy.resolventI hA hA' hμ hc⟩
  refine ⟨O, ⟨y, x, hx, hy⟩ - (μ * Complex.I) • O, .of_forall fun i ↦ ⟨?_, ?_⟩⟩
  · rw [map_sub, map_smul]
    exact (hA i).resolventI_mem_graph hμ (y i)
  · rw [map_sub, map_smul, sub_add_cancel, sub_self, norm_zero]
    exact hε.le

include hA in
/-- **Approximate eigenvectors in `M`.** If `y_i` and `y'_i = A_i y_i` are approximated by families
with a limit in `M`, with `r ≤ ‖y_i‖` and `‖y'_i‖ ≤ s` for all large `i`, then the operator `A'` in
infinite volume has a vector `x ∈ M` with `‖x‖ ≥ r - ε` and `‖A' x‖ ≤ s + ε`. -/
theorem exists_mem_graph_of_limitFamilies [l.NeBot]
    (hu : ∀ X, Tendsto (fun i ↦ ‖v i X‖) l (𝓝 ‖u X‖))
    (hc : ∀ Y : 𝒜, ∀ ε > 0, ∃ O C : 𝒜, (u O, u C) ∈ A'.graph ∧
      ‖u C + (((1 : ℝ) : ℂ) * Complex.I) • u O - u Y‖ ≤ ε ∧
        ∀ᶠ i in l, (v i O, v i C) ∈ (A i).graph ∧
          ‖v i C + (((1 : ℝ) : ℂ) * Complex.I) • v i O - v i Y‖ ≤ ε)
    (hM : ∀ x ∈ M, hA'.resolventI one_ne_zero x ∈ M) {y y' : ∀ i, H i}
    (hy : IsAsymptoticallyLocal l (familyVector l v u M) y)
    (hy' : IsAsymptoticallyLocal l (familyVector l v u M) y')
    (hyy' : ∀ᶠ i in l, (y i, y' i) ∈ (A i).graph) {r s : ℝ} (hr : ∀ᶠ i in l, r ≤ ‖y i‖)
    (hs : ∀ᶠ i in l, ‖y' i‖ ≤ s) {ε : ℝ} (hε : 0 < ε) :
    ∃ x z, (x, z) ∈ A'.graph ∧ x ∈ M ∧ r - ε ≤ ‖x‖ ∧ ‖z‖ ≤ s + ε := by
  obtain ⟨⟨w, x, hx, hw⟩, hY⟩ := (hy'.add (hy.smul (((1 : ℝ) : ℂ) * Complex.I))) (ε / 2)
    (by positivity)
  have h1 := hw.resolventI hA hA' one_ne_zero hc
  have h2 := hw.add (h1.smul (-(((1 : ℝ) : ℂ) * Complex.I)))
  have key : ∀ᶠ i in l, ‖(hA i).resolventI one_ne_zero (w i) - y i‖ ≤ ε / 2 ∧
      ‖w i + -(((1 : ℝ) : ℂ) * Complex.I) • (hA i).resolventI one_ne_zero (w i) - y' i‖ ≤ ε := by
    filter_upwards [hY, hyy'] with i k1 k2
    change ‖y' i + (((1 : ℝ) : ℂ) * Complex.I) • y i - w i‖ ≤ ε / 2 at k1
    have k3 := (hA i).resolventI_apply_add one_ne_zero k2
    have k4 := (hA i).mul_norm_resolventI_le one_ne_zero
      (w i - (y' i + (((1 : ℝ) : ℂ) * Complex.I) • y i))
    rw [map_sub, k3, abs_one, one_mul, norm_sub_rev (w i)] at k4
    have k5 := k4.trans k1
    refine ⟨k5, ?_⟩
    have k6 : w i + -(((1 : ℝ) : ℂ) * Complex.I) • (hA i).resolventI one_ne_zero (w i) - y' i =
        -(y' i + (((1 : ℝ) : ℂ) * Complex.I) • y i - w i) - (((1 : ℝ) : ℂ) * Complex.I) •
          ((hA i).resolventI one_ne_zero (w i) - y i) := by
      module
    rw [k6]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_smul (((1 : ℝ) : ℂ) * Complex.I), norm_mul, Complex.norm_I,
      Complex.norm_real, norm_one, one_mul, one_mul]
    linarith
  refine ⟨hA'.resolventI one_ne_zero x,
    x + -(((1 : ℝ) : ℂ) * Complex.I) • hA'.resolventI one_ne_zero x, ?_, hM x hx,
    ge_of_tendsto (h1.tendsto_norm hu) ?_, le_of_tendsto (h2.tendsto_norm hu) ?_⟩
  · have h3 := hA'.resolventI_mem_graph one_ne_zero x
    rwa [sub_eq_add_neg, ← neg_smul] at h3
  · filter_upwards [key, hr] with i k1 k2
    have k3 := norm_sub_norm_le (y i) ((hA i).resolventI one_ne_zero (w i))
    rw [norm_sub_rev] at k3
    linarith [k1.1]
  · filter_upwards [key, hs] with i k1 k2
    have k3 := norm_sub_norm_le
      (w i + -(((1 : ℝ) : ℂ) * Complex.I) • (hA i).resolventI one_ne_zero (w i)) (y' i)
    linarith [k1.2]

include hA hA' in
/-- **A lower bound passes to infinite volume.** Let `c ‖w‖ ≤ ‖A_i w‖` for the vectors `w` of
subspaces `F_i` that the resolvents preserve, for all large `i`. If every vector of `M` is
approximated by local operators whose vectors in all large volumes are close to vectors of `F_i`,
then `c ‖x‖ ≤ ‖A' x‖` for `x ∈ M` with `A' x ∈ M`. -/
theorem le_norm_of_finite_volumes [l.NeBot]
    (hu : ∀ X, Tendsto (fun i ↦ ‖v i X‖) l (𝓝 ‖u X‖))
    (hc : ∀ Y : 𝒜, ∀ ε > 0, ∃ O C : 𝒜, (u O, u C) ∈ A'.graph ∧
      ‖u C + (((1 : ℝ) : ℂ) * Complex.I) • u O - u Y‖ ≤ ε ∧
        ∀ᶠ i in l, (v i O, v i C) ∈ (A i).graph ∧
          ‖v i C + (((1 : ℝ) : ℂ) * Complex.I) • v i O - v i Y‖ ≤ ε)
    {F : ∀ i, Submodule ℂ (H i)}
    (hF : ∀ i, ∀ w ∈ F i, (hA i).resolventI one_ne_zero w ∈ F i) {c : ℝ} (hc0 : 0 ≤ c)
    (hb : ∀ᶠ i in l, ∀ w y, (w, y) ∈ (A i).graph → w ∈ F i → c * ‖w‖ ≤ ‖y‖)
    (hM : ∀ x ∈ M, ∀ ε > 0, ∃ Y : 𝒜, ‖x - u Y‖ ≤ ε ∧ ∀ᶠ i in l, ∃ w ∈ F i, ‖v i Y - w‖ ≤ ε)
    {x z : K} (hxz : (x, z) ∈ A'.graph) (hx : x ∈ M) (hz : z ∈ M) : c * ‖x‖ ≤ ‖z‖ := by
  refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
  set ε : ℝ := ε' / (2 * c + 4) with hε
  have hε0 : 0 < ε := by positivity
  set q : ℂ := ((1 : ℝ) : ℂ) * Complex.I with hq
  have hqn : ‖q‖ = 1 := by simp [hq]
  obtain ⟨Y, h1, h2⟩ := hM (z + q • x) (M.add_mem hz (M.smul_mem _ hx)) ε hε0
  -- the resolvents of the local vector
  have h3 := (TendstoLocally.of_local (l := l) (v := v) (u := u) Y).resolventI hA hA' one_ne_zero hc
  have h4 := (TendstoLocally.of_local (l := l) (v := v) (u := u) Y).add (h3.smul (-q))
  have key : ∀ᶠ i in l, c * ‖(hA i).resolventI one_ne_zero (v i Y)‖ ≤
      ‖v i Y + -q • (hA i).resolventI one_ne_zero (v i Y)‖ + (c + 2) * ε := by
    filter_upwards [hb, h2] with i k1 ⟨w, hw, k2⟩
    set R := (hA i).resolventI one_ne_zero with hR
    have k3 := k1 _ _ ((hA i).resolventI_mem_graph one_ne_zero w) (hF i w hw)
    rw [← hR, ← hq] at k3
    have k4 : ‖R (v i Y) - R w‖ ≤ ε := by
      rw [← map_sub]
      exact ((by simpa using (hA i).mul_norm_resolventI_le one_ne_zero (v i Y - w) :
        ‖R (v i Y - w)‖ ≤ ‖v i Y - w‖)).trans k2
    have k5 : ‖R (v i Y)‖ ≤ ‖R w‖ + ε := by
      have := norm_sub_norm_le (R (v i Y)) (R w)
      linarith
    have k6 : ‖w - q • R w‖ ≤ ‖v i Y + -q • R (v i Y)‖ + 2 * ε := by
      have k7 : w - q • R w = (v i Y + -q • R (v i Y)) - (v i Y - w) + q • (R (v i Y) - R w) := by
        module
      rw [k7]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, hqn, one_mul]
      have := norm_sub_le (v i Y + -q • R (v i Y)) (v i Y - w)
      linarith
    have k8 := mul_le_mul_of_nonneg_left k5 hc0
    linarith
  have h5 := le_of_tendsto_of_tendsto ((h3.tendsto_norm hu).const_mul c)
    ((h4.tendsto_norm hu).add_const ((c + 2) * ε)) key
  -- comparison with `x` and `z`
  have h6 := hA'.resolventI_apply_add one_ne_zero hxz
  rw [← hq] at h6
  set R := hA'.resolventI one_ne_zero with hR
  have h7 : ‖x - R (u Y)‖ ≤ ε := by
    rw [← h6, ← map_sub]
    exact ((by simpa using hA'.mul_norm_resolventI_le one_ne_zero (z + q • x - u Y) :
      ‖R (z + q • x - u Y)‖ ≤ ‖z + q • x - u Y‖)).trans h1
  have h8 : ‖u Y + -q • R (u Y)‖ ≤ ‖z‖ + 2 * ε := by
    have h9 : u Y + -q • R (u Y) = z - (z + q • x - u Y) + q • (x - R (u Y)) := by module
    rw [h9]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hqn, one_mul]
    have := norm_sub_le z (z + q • x - u Y)
    linarith
  have h10 : ‖x‖ ≤ ‖R (u Y)‖ + ε := by
    have := norm_sub_norm_le x (R (u Y))
    linarith
  have h11 := mul_le_mul_of_nonneg_left h10 hc0
  have h12 : (2 * c + 4) * ε = ε' := by
    rw [hε]
    field_simp
  linarith

end Core

end LGT

end
