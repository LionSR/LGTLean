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

is invariant: `S(g u, g v) = S(u, v)` (`LGT.RepFunctions.levelKernel_mul_left`,
`LGT.RepFunctions.levelKernel_mul_right`), and so
`S(u, u) = Σ_{k ∈ F} w(ev_k)` for all `u` (`LGT.RepFunctions.levelKernel_self`). For
`w(x) = e^{-s x}` these are the partial sums of the heat kernel of the electric energy of a link.

If `Σ_k w(ev_k) < ∞` the partial sums converge uniformly to a continuous kernel
(`LGT.RepFunctions.limitKernel`), which is the kernel of the operator `w(C)`
(`LGT.RepFunctions.integral_limitKernel_mul`), and the kernels multiply like the functions
(`LGT.RepFunctions.integral_limitKernel_mul_limitKernel`).
-/

open Matrix MeasureTheory ManyBody

noncomputable section

namespace LGT

/-- Functions whose increments are bounded by those of a convergent sequence converge uniformly. -/
theorem tendstoUniformly_of_norm_sub_le {Ω : Type*} {F : ℕ → Ω → ℂ} {t : ℕ → ℝ} (ht : CauchySeq t)
    (h : ∀ {m m'}, m ≤ m' → ∀ p, ‖F m' p - F m p‖ ≤ t m' - t m) :
    TendstoUniformly F (fun p ↦ Filter.limUnder Filter.atTop fun m ↦ F m p) Filter.atTop := by
  have hcau : UniformCauchySeqOn F Filter.atTop Set.univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.1 ht) ε hε
    refine ⟨N, fun m hm m' hm' p _ ↦ ?_⟩
    have key : ∀ {m m' : ℕ}, N ≤ m → N ≤ m' → m ≤ m' → dist (F m' p) (F m p) < ε :=
      fun {m m'} h1 h2 h' ↦ by
        rw [dist_eq_norm]
        refine (h h' p).trans_lt ?_
        have h3 := hN m' h2 m h1
        rw [Real.dist_eq] at h3
        exact (le_abs_self _).trans_lt h3
    rcases le_total m m' with h' | h'
    · rw [dist_comm]
      exact key hm hm' h'
    · exact key hm' hm h'
  exact tendstoUniformlyOn_univ.1 (hcau.tendstoUniformlyOn_of_tendsto fun p hp ↦
    (hcau.cauchySeq hp).tendsto_limUnder)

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

omit hT [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [TopologicalSpace G] in
/-- An operator that commutes with the Casimir operator has matrix elements only between functions
of the same energy. -/
theorem ev_eq_of_commute {A : Module.End ℂ (Space D)} (hA : Commute (casimir T) A) {k l : κ}
    (h : b.repr (A (b k)) l ≠ 0) : ev l = ev k := by
  classical
  have h1 := congrArg (fun f ↦ b.repr f l) (LinearMap.congr_fun hA.eq (b k))
  simp only [mul_apply_eq_comp, hev, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
  have h2 : b.repr (casimir T (A (b k))) l = (ev l : ℂ) * b.repr (A (b k)) l := by
    have h3 : casimir T = diagonalEnd b fun k ↦ (ev k : ℂ) := b.ext fun k ↦ by
      rw [hev, diagonalEnd_basis]
    rw [h3, repr_diagonalEnd]
  rw [h2] at h1
  exact_mod_cast mul_right_cancel₀ h h1

include hb

omit hT [μ.IsMulLeftInvariant] in
/-- **The kernels are invariant under a map of the group** that acts on the functions by a unitary
operator commuting with the Casimir operator. -/
theorem levelKernel_map {F : Finset κ} (hF : ∀ k ∈ F, ∀ l, ev l = ev k → l ∈ F) (w : ℝ → ℝ)
    {A A' : Module.End ℂ (Space D)} {φ : G → G} (hφ : ∀ f u, (A f).val u = f.val (φ u))
    (hA : Commute (casimir T) A) (h1 : A' * A = 1) (h2 : A * A' = 1)
    (hA' : ∀ f f', haarInner μ hD hU (A' f) (A' f') = haarInner μ hD hU f f') (u v : G) :
    levelKernel b ev w F (φ u) (φ v) = levelKernel b ev w F u v := by
  classical
  -- the matrix elements of the operator
  set M : κ → κ → ℂ := fun l k ↦ b.repr (A (b k)) l with hM
  have hMF : ∀ k ∈ F, ∀ l, M l k ≠ 0 → l ∈ F := fun k hk l h ↦
    hF k hk l (ev_eq_of_commute hev hA h)
  have hMF' : ∀ l ∈ F, ∀ k, M l k ≠ 0 → k ∈ F := fun l hl k h ↦
    hF l hl k (ev_eq_of_commute hev hA h).symm
  have hval : ∀ k ∈ F, ∀ u, (b k).val (φ u) = ∑ l ∈ F, M l k * (b l).val u := fun k hk u ↦ by
    rw [← hφ, eq_sum_repr_of_mem (hMF k hk)]
    exact sum_smul_apply _ _ _ _
  -- unitarity
  have hinner : ∀ f k, b.repr f k = haarInner μ hD hU (b k) f := fun f k ↦ by
    rw [hb, basisInner_basis_left]
  have hadj : ∀ l k, star (M l k) = b.repr (A' (b l)) k := fun l k ↦ by
    rw [hM]
    dsimp only
    rw [hinner, hinner, star_haarInner]
    rw [← hA' (A (b k)) (b l), ← mul_apply_eq_comp A' A, h1, one_apply_eq_self]
  have hunit : ∀ l ∈ F, ∀ m, ∑ k ∈ F, star (M l k) * M m k = if l = m then 1 else 0 :=
    fun l hl m ↦ by
      have h3 : b.repr (A (A' (b l))) m = if l = m then 1 else 0 := by
        rw [← mul_apply_eq_comp, h2, one_apply_eq_self, Module.Basis.repr_self,
          Finsupp.single_apply, eq_comm (a := m) (b := l)]
      rw [← h3]
      have h4 : ∀ k, b.repr (A' (b l)) k ≠ 0 → k ∈ F := fun k hk ↦
        hMF' l hl k fun h5 ↦ hk (by rw [← hadj, h5, star_zero])
      rw [eq_sum_repr_of_mem h4, map_sum, map_sum, _root_.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [map_smul, map_smul, _root_.smul_apply, smul_eq_mul, hadj]
  calc levelKernel b ev w F (φ u) (φ v)
      = ∑ k ∈ F, ∑ l ∈ F, ∑ m ∈ F, (w (ev l) : ℂ) * (star ((b l).val u) * (b m).val v) *
          (star (M l k) * M m k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [hval k hk, hval k hk, star_sum, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        by_cases h0 : M l k = 0
        · simp [h0]
        · rw [ev_eq_of_commute hev hA h0, star_mul']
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

/-- **The kernels are invariant under left translations.** -/
theorem levelKernel_mul_left {F : Finset κ} (hF : ∀ k ∈ F, ∀ l, ev l = ev k → l ∈ F) (w : ℝ → ℝ)
    (g u v : G) : levelKernel b ev w F (g * u) (g * v) = levelKernel b ev w F u v :=
  levelKernel_map hb hev hF w (A := leftHom D g⁻¹) (A' := leftHom D g) (φ := (g * ·))
    (fun f u ↦ by rw [leftHom_apply, leftTranslate_apply, inv_inv]) (commute_casimir_leftHom hT _)
    (by rw [← map_mul, mul_inv_cancel, map_one]) (by rw [← map_mul, inv_mul_cancel, map_one])
    (haarInner_leftHom μ hD hU g) u v

/-- **The kernels are invariant under right translations.** -/
theorem levelKernel_mul_right {F : Finset κ} (hF : ∀ k ∈ F, ∀ l, ev l = ev k → l ∈ F) (w : ℝ → ℝ)
    (g u v : G) : levelKernel b ev w F (u * g) (v * g) = levelKernel b ev w F u v := by
  have hright : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  exact levelKernel_map hb hev hF w (A := rightHom D g) (A' := rightHom D g⁻¹) (φ := (· * g))
    (fun f u ↦ by rw [rightHom_apply, rightTranslate_apply]) (commute_casimir_rightHom T g)
    (by rw [← map_mul, inv_mul_cancel, map_one]) (by rw [← map_mul, mul_inv_cancel, map_one])
    (haarInner_rightHom μ hD hU g⁻¹) u v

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

/-! ### The heat kernel -/

omit hb hev hT [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  [TopologicalSpace G] [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] in
theorem norm_levelKernel_le {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x) (F : Finset κ) (u v : G) :
    ‖levelKernel b ev w F u v‖ ≤
      ((levelKernel b ev w F u u).re + (levelKernel b ev w F v v).re) / 2 := by
  have h1 : ∀ u, (levelKernel b ev w F u u).re = ∑ k ∈ F, w (ev k) * ‖(b k).val u‖ ^ 2 := fun u ↦ by
    rw [levelKernel, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [h1, h1, ← Finset.sum_add_distrib, Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (hw _)]
  nlinarith [mul_nonneg (hw (ev k)) (sq_nonneg (‖(b k).val u‖ - ‖(b k).val v‖))]

variable (hfin : ∀ r, {k | ev k ≤ r}.Finite)

/-- The functions of energy at most `m`. -/
def levelSet (hfin : ∀ r, {k | ev k ≤ r}.Finite) (m : ℕ) : Finset κ := (hfin m).toFinset

omit hb hev hT [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  [TopologicalSpace G] [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] in
theorem mem_levelSet {m : ℕ} {k : κ} : k ∈ levelSet hfin m ↔ ev k ≤ m := by simp [levelSet]

omit hb hev hT [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  [TopologicalSpace G] [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] in
theorem levelSet_saturated (m : ℕ) :
    ∀ k ∈ levelSet hfin m, ∀ l, ev l = ev k → l ∈ levelSet hfin m := fun k hk l h ↦ by
  rw [mem_levelSet] at hk ⊢
  rwa [h]

omit hb hev hT [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  [TopologicalSpace G] [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] in
theorem tendsto_levelSet : Filter.Tendsto (levelSet hfin) Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_finset_of_monotone (fun m m' h k hk ↦ ?_) fun k ↦ ?_
  · rw [mem_levelSet] at hk ⊢
    exact hk.trans (Nat.cast_le.2 h)
  · obtain ⟨m, hm⟩ := exists_nat_ge (ev k)
    exact ⟨m, (mem_levelSet hfin).2 hm⟩

/-- The partial sums are close to each other, uniformly on the group. -/
theorem norm_levelKernel_sub_le {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x) {m m' : ℕ} (h : m ≤ m') (u v : G) :
    ‖levelKernel b ev w (levelSet hfin m') u v - levelKernel b ev w (levelSet hfin m) u v‖ ≤
      ∑ k ∈ levelSet hfin m', w (ev k) - ∑ k ∈ levelSet hfin m, w (ev k) := by
  classical
  have hsub : levelSet hfin m ⊆ levelSet hfin m' := fun k hk ↦ by
    rw [mem_levelSet] at hk ⊢
    exact hk.trans (Nat.cast_le.2 h)
  have h1 : ∀ u v, levelKernel b ev w (levelSet hfin m') u v -
      levelKernel b ev w (levelSet hfin m) u v =
        levelKernel b ev w (levelSet hfin m' \ levelSet hfin m) u v := fun u v ↦ by
    simp only [levelKernel]
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have h2 : ∀ u, (levelKernel b ev w (levelSet hfin m' \ levelSet hfin m) u u).re =
      ∑ k ∈ levelSet hfin m', w (ev k) - ∑ k ∈ levelSet hfin m, w (ev k) := fun u ↦ by
    rw [← h1, levelKernel_self hb hev hT (levelSet_saturated hfin m'),
      levelKernel_self hb hev hT (levelSet_saturated hfin m), Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_re]
  rw [h1]
  refine (norm_levelKernel_le hw _ u v).trans_eq ?_
  rw [h2, h2]
  ring

omit hb hev hT [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  [TopologicalSpace G] [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] in
/-- **The kernel of `w(C)`** as the limit of the partial sums, for a summable `w(ev_k)`. -/
def limitKernel (b : Module.Basis κ ℂ (Space D)) (hfin : ∀ r, {k | ev k ≤ r}.Finite) (w : ℝ → ℝ)
    (u v : G) : ℂ :=
  Filter.limUnder Filter.atTop fun m ↦ levelKernel b ev w (levelSet hfin m) u v

/-- **The partial sums converge uniformly on the group.** -/
theorem tendstoUniformly_levelKernel {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hs : Summable fun k ↦ w (ev k)) :
    TendstoUniformly (fun m (p : G × G) ↦ levelKernel b ev w (levelSet hfin m) p.1 p.2)
      (fun p ↦ limitKernel b hfin w p.1 p.2) Filter.atTop := by
  have hlim : Filter.Tendsto (fun m ↦ ∑ k ∈ levelSet hfin m, w (ev k)) Filter.atTop
      (nhds (∑' k, w (ev k))) := hs.hasSum.comp (tendsto_levelSet hfin)
  exact tendstoUniformly_of_norm_sub_le hlim.cauchySeq fun {m m'} h p ↦
    norm_levelKernel_sub_le hb hev hT hfin hw h p.1 p.2

theorem tendsto_levelKernel {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x) (hs : Summable fun k ↦ w (ev k))
    (u v : G) : Filter.Tendsto (fun m ↦ levelKernel b ev w (levelSet hfin m) u v) Filter.atTop
      (nhds (limitKernel b hfin w u v)) :=
  (tendstoUniformly_levelKernel hb hev hT hfin hw hs).tendsto_at (u, v)

/-- **The kernel is continuous.** -/
theorem continuous_limitKernel {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x) (hs : Summable fun k ↦ w (ev k)) :
    Continuous fun p : G × G ↦ limitKernel b hfin w p.1 p.2 := by
  refine (tendstoUniformly_levelKernel hb hev hT hfin hw hs).continuous (.of_forall fun m ↦ ?_)
  refine continuous_finsetSum _ fun k _ ↦ continuous_const.mul ?_
  exact ((continuous hD (b k)).comp continuous_fst).star.mul
    ((continuous hD (b k)).comp continuous_snd)

theorem limitKernel_mul_left {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x) (hs : Summable fun k ↦ w (ev k))
    (g u v : G) : limitKernel b hfin w (g * u) (g * v) = limitKernel b hfin w u v := by
  refine tendsto_nhds_unique (tendsto_levelKernel hb hev hT hfin hw hs _ _) ?_
  simp only [levelKernel_mul_left hb hev hT (levelSet_saturated hfin _)]
  exact tendsto_levelKernel hb hev hT hfin hw hs _ _

theorem limitKernel_mul_right {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x) (hs : Summable fun k ↦ w (ev k))
    (g u v : G) : limitKernel b hfin w (u * g) (v * g) = limitKernel b hfin w u v := by
  refine tendsto_nhds_unique (tendsto_levelKernel hb hev hT hfin hw hs _ _) ?_
  simp only [levelKernel_mul_right hb hev hT (levelSet_saturated hfin _)]
  exact tendsto_levelKernel hb hev hT hfin hw hs _ _

/-- **The value on the diagonal** is `Σ_k w(ev_k)`. -/
theorem limitKernel_self {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x) (hs : Summable fun k ↦ w (ev k)) (u : G) :
    limitKernel b hfin w u u = ((∑' k, w (ev k) : ℝ) : ℂ) := by
  refine tendsto_nhds_unique (tendsto_levelKernel hb hev hT hfin hw hs _ _) ?_
  simp only [levelKernel_self hb hev hT (levelSet_saturated hfin _)]
  exact (Complex.continuous_ofReal.tendsto _).comp (hs.hasSum.comp (tendsto_levelSet hfin))

/-- **The kernel is largest on the diagonal.** -/
theorem norm_limitKernel_le {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x) (hs : Summable fun k ↦ w (ev k))
    (u v : G) : ‖limitKernel b hfin w u v‖ ≤ ∑' k, w (ev k) := by
  refine le_of_tendsto' (tendsto_levelKernel hb hev hT hfin hw hs u v).norm fun m ↦ ?_
  refine (norm_levelKernel_le hw _ u v).trans ?_
  rw [levelKernel_self hb hev hT (levelSet_saturated hfin m),
    levelKernel_self hb hev hT (levelSet_saturated hfin m), Complex.ofReal_re, add_self_div_two]
  exact hs.sum_le_tsum _ fun _ _ ↦ hw _

/-- The kernel is Hermitian. -/
theorem star_limitKernel {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x) (hs : Summable fun k ↦ w (ev k))
    (u v : G) : star (limitKernel b hfin w u v) = limitKernel b hfin w v u := by
  refine tendsto_nhds_unique ((Complex.continuous_conj.tendsto _).comp
    (tendsto_levelKernel hb hev hT hfin hw hs u v)) ?_
  refine (tendsto_levelKernel hb hev hT hfin hw hs v u).congr fun m ↦ ?_
  simp only [levelKernel, Function.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_mul, Complex.conj_ofReal, Complex.star_def, Complex.conj_conj]
  ring

/-- **The kernel reproduces the operator**: `∫ K(v, u) f(v) dv = (w(C) f)(u)` for a representative
function `f`. -/
theorem integral_limitKernel_mul {w : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x) (hs : Summable fun k ↦ w (ev k))
    (f : Space D) (u : G) : ∫ v, limitKernel b hfin w v u * f.val v ∂μ =
      (diagonalEnd b (fun k ↦ (w (ev k) : ℂ)) f).val u := by
  classical
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous hD f).continuousOn
  have hC' : ∀ v, ‖f.val v‖ ≤ C := fun v ↦ hC v (Set.mem_univ _)
  set Z₀ := ∑' k, w (ev k) with hZ₀
  have hlev : ∀ m, Continuous fun v ↦ levelKernel b ev w (levelSet hfin m) v u * f.val v := fun m ↦
    (continuous_finsetSum _ fun k _ ↦ continuous_const.mul
      ((continuous hD (b k)).star.mul continuous_const)).mul (continuous hD f)
  -- the partial sums
  have h1 : Filter.Tendsto
      (fun m ↦ ∫ v, levelKernel b ev w (levelSet hfin m) v u * f.val v ∂μ) Filter.atTop
      (nhds (∫ v, limitKernel b hfin w v u * f.val v ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ Z₀ * C)
      (fun m ↦ (hlev m).aestronglyMeasurable) (integrable_const _) (fun m ↦ .of_forall fun v ↦ ?_)
      (.of_forall fun v ↦ (tendsto_levelKernel hb hev hT hfin hw hs v u).mul_const _)
    rw [norm_mul]
    refine mul_le_mul ?_ (hC' v) (norm_nonneg _) (tsum_nonneg fun _ ↦ hw _)
    refine (norm_levelKernel_le hw _ v u).trans ?_
    rw [levelKernel_self hb hev hT (levelSet_saturated hfin m),
      levelKernel_self hb hev hT (levelSet_saturated hfin m), Complex.ofReal_re, add_self_div_two]
    exact hs.sum_le_tsum _ fun _ _ ↦ hw _
  have h2 : ∀ m, ∫ v, levelKernel b ev w (levelSet hfin m) v u * f.val v ∂μ =
      ∑ k ∈ levelSet hfin m, (w (ev k) : ℂ) * b.repr f k * (b k).val u := fun m ↦ by
    have h3 : ∀ v, levelKernel b ev w (levelSet hfin m) v u * f.val v =
        ∑ k ∈ levelSet hfin m, (w (ev k) : ℂ) * (b k).val u * (star ((b k).val v) * f.val v) :=
      fun v ↦ by
        rw [levelKernel, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp only [h3]
    have hi : ∀ k, Integrable (fun v ↦ (w (ev k) : ℂ) * (b k).val u *
        (star ((b k).val v) * f.val v)) μ := fun k ↦
      (integrable μ hD (conj hU (b k) * f)).const_mul _
    rw [integral_finsetSum _ fun k _ ↦ hi k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, ← haarInner_eq μ hD hU, hb, basisInner_basis_left]
    ring
  -- the sums are finally constant
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, ∀ m ≥ m₀, (b.repr f).support ⊆ levelSet hfin m :=
    Filter.eventually_atTop.1 ((tendsto_levelSet hfin).eventually_ge_atTop (b.repr f).support)
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop m₀] with m hm
  rw [h2]
  have h4 : ∀ k, b.repr (diagonalEnd b (fun k ↦ (w (ev k) : ℂ)) f) k ≠ 0 → k ∈ levelSet hfin m :=
    fun k hk ↦ hm₀ m hm (Finsupp.mem_support_iff.2 fun h ↦ hk (by
      rw [repr_diagonalEnd, h, mul_zero]))
  rw [eq_sum_repr_of_mem h4]
  refine (sum_smul_apply _ _ _ _).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [repr_diagonalEnd]

/-- **The product of two kernels**: `∫ K_w(u, y) K_{w'}(y, v) dy = K_{w w'}(u, v)`. -/
theorem integral_limitKernel_mul_limitKernel {w w' : ℝ → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hs : Summable fun k ↦ w (ev k)) (hw' : ∀ x, 0 ≤ w' x) (hs' : Summable fun k ↦ w' (ev k))
    (hs'' : Summable fun k ↦ w (ev k) * w' (ev k)) (u v : G) :
    ∫ y, limitKernel b hfin w u y * limitKernel b hfin w' y v ∂μ =
      limitKernel b hfin (fun x ↦ w x * w' x) u v := by
  classical
  have hww : ∀ x, 0 ≤ w x * w' x := fun x ↦ mul_nonneg (hw x) (hw' x)
  have hlev : ∀ (w : ℝ → ℝ) m, Continuous fun p : G × G ↦
      levelKernel b ev w (levelSet hfin m) p.1 p.2 := fun w m ↦
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul
      (((continuous hD (b k)).comp continuous_fst).star.mul
        ((continuous hD (b k)).comp continuous_snd))
  have hbd : ∀ {w : ℝ → ℝ}, (∀ x, 0 ≤ w x) → (Summable fun k ↦ w (ev k)) → ∀ m u v,
      ‖levelKernel b ev w (levelSet hfin m) u v‖ ≤ ∑' k, w (ev k) := fun {w} hw hs m u v ↦ by
    refine (norm_levelKernel_le hw _ u v).trans ?_
    rw [levelKernel_self hb hev hT (levelSet_saturated hfin m),
      levelKernel_self hb hev hT (levelSet_saturated hfin m), Complex.ofReal_re, add_self_div_two]
    exact hs.sum_le_tsum _ fun _ _ ↦ hw _
  have h1 : Filter.Tendsto (fun m ↦ ∫ y, levelKernel b ev w (levelSet hfin m) u y *
      levelKernel b ev w' (levelSet hfin m) y v ∂μ) Filter.atTop
      (nhds (∫ y, limitKernel b hfin w u y * limitKernel b hfin w' y v ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ (∑' k, w (ev k)) * ∑' k, w' (ev k))
      (fun m ↦ (((hlev w m).comp (continuous_const.prodMk continuous_id)).mul
        ((hlev w' m).comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
      (integrable_const _) (fun m ↦ .of_forall fun y ↦ ?_)
      (.of_forall fun y ↦ (tendsto_levelKernel hb hev hT hfin hw hs u y).mul
        (tendsto_levelKernel hb hev hT hfin hw' hs' y v))
    rw [norm_mul]
    exact mul_le_mul (hbd hw hs m u y) (hbd hw' hs' m y v) (norm_nonneg _)
      (tsum_nonneg fun _ ↦ hw _)
  have hbo : ∀ k l, haarInner μ hD hU (b l) (b k) = if l = k then 1 else 0 := fun k l ↦ by
    rw [hb, basisInner_basis]
  have h2 : ∀ m, ∫ y, levelKernel b ev w (levelSet hfin m) u y *
      levelKernel b ev w' (levelSet hfin m) y v ∂μ =
        levelKernel b ev (fun x ↦ w x * w' x) (levelSet hfin m) u v := fun m ↦ by
    have h3 : ∀ y, levelKernel b ev w (levelSet hfin m) u y *
        levelKernel b ev w' (levelSet hfin m) y v = ∑ k ∈ levelSet hfin m, ∑ l ∈ levelSet hfin m,
          (w (ev k) : ℂ) * w' (ev l) * star ((b k).val u) * (b l).val v *
            (star ((b l).val y) * (b k).val y) := fun y ↦ by
      rw [levelKernel, levelKernel, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    simp only [h3]
    have hi : ∀ k l, Integrable (fun y ↦ (w (ev k) : ℂ) * w' (ev l) * star ((b k).val u) *
        (b l).val v * (star ((b l).val y) * (b k).val y)) μ := fun k l ↦
      (integrable μ hD (conj hU (b l) * b k)).const_mul _
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hi k l]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hi k l]
    have h4 : ∀ l, ∫ y, (w (ev k) : ℂ) * w' (ev l) * star ((b k).val u) * (b l).val v *
        (star ((b l).val y) * (b k).val y) ∂μ =
          if l = k then (w (ev k) : ℂ) * w' (ev l) * star ((b k).val u) * (b l).val v else 0 :=
      fun l ↦ by
        rw [integral_const_mul, ← haarInner_eq μ hD hU, hbo]
        split_ifs <;> simp
    simp only [h4]
    rw [Finset.sum_ite_eq', ite_eq_left hk]
    push_cast
    ring
  simp only [h2] at h1
  exact tendsto_nhds_unique h1 (tendsto_levelKernel hb hev hT hfin hww hs'' u v)

end RepFunctions

end LGT
