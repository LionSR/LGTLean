/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.RelativelyBounded

/-!
# Second-order perturbation theory for a relatively bounded perturbation

Let `T` be a self-adjoint operator with a domain and `c` an isolated eigenvalue, at the distance
`Δ` from the rest of the spectrum, with the projection `p₀` of any rank. Let `V` be symmetric on
the domain of `T` with `‖V x‖ ≤ a ‖x‖ + b ‖(T - c) x‖`, and `v = a + b Δ` with `10 v ≤ Δ`.

* **The effective Hamiltonian** on the level is `p₀ V p₀ - p₀ V R V p₀`, with the reduced resolvent
  `R = (T - c)⁻¹ (1 - p₀)`, up to `200 v³ / Δ²`
  (`ManyBody.IsSpectralSeparation.exists_level_effective`).
* **A nondegenerate ground state.** If `Ω` is a unit vector with `T Ω = c Ω` and `T ≥ c + Δ` on the
  complement of `Ω`, then `T + V` has an eigenvalue
  `e = c + ⟨Ω, V Ω⟩ - ⟨V Ω, R V Ω⟩ + O(v³ / Δ²)` with a one-dimensional eigenspace, and all other
  eigenvalues are at least `c + Δ - 2 v`, however large the norm of `V` on states of high energy
  (`ManyBody.exists_groundState_of_relBounded`).

The vector `w = R V x` occurs in the statements through its properties, `p₀ w = 0` and
`(T - c) w = V x - p₀ V x`, so that no operator `R` is needed.

The formula for the second order is that of S. Bravyi, D. P. DiVincenzo and D. Loss,
arXiv:1105.0675, `Heff` and `H1`, lines 981 and 1003 of `longSWpaper_v5.tex`, for matrices.
Unbounded operators and the error bounds are not in this source. The file states no gauge theory
and belongs in QICLean.

## Main results

* `ManyBody.IsSpectralSeparation.exists_level_effective` — the effective Hamiltonian of a level.
* `ManyBody.exists_groundState_of_relBounded` — a nondegenerate ground state.
-/

open scoped InnerProductSpace

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {T : E →ₗ.[ℂ] E} {c Δ : ℝ}

private theorem inner_sub_level (hT : IsSelfAdjoint T) (x y : T.domain) :
    ⟪T x - (c : ℂ) • (x : E), y⟫_ℂ = ⟪(x : E), T y - (c : ℂ) • (y : E)⟫_ℂ := by
  rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    hT.mem_graph_iff_inner.mp (T.mem_graph y) _ _ (T.mem_graph x)]

/-- **The effective Hamiltonian of a level to second order.** Let `p₀` be the projection onto the
eigenspace of `T` for `c`, of any dimension, and let the rest of the spectrum have distance at least
`Δ` from `c`. For a symmetric `V` with `‖V x‖ ≤ a ‖x‖ + b ‖(T - c) x‖` and `v = a + b Δ`,
`10 v ≤ Δ`, the operator `K` of `e^S (T + V) e^{-S} = T + K` satisfies
`‖K x - (p₀ V x - p₀ V R V x)‖ ≤ 200 v³ / Δ² ‖x‖` on the level, where `w = R V x` is the vector with
`p₀ w = 0` and `(T - c) w = V x - p₀ V x`. -/
theorem IsSpectralSeparation.exists_level_effective {p₀ : E →L[ℂ] E}
    (h : IsSpectralSeparation T p₀ c 0 Δ) (hT : IsSelfAdjoint T) (hp : IsStarProjection p₀)
    (hΔ : 0 < Δ) {V : T.domain →ₗ[ℂ] E} (hs : ∀ x y : T.domain, ⟪V x, y⟫_ℂ = ⟪(x : E), V y⟫_ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hV : ∀ x, ‖V x‖ ≤ a * ‖(x : E)‖ + b * ‖T x - (c : ℂ) • (x : E)‖)
    (hv : 10 * (a + b * Δ) ≤ Δ) :
    ∃ (S : E →L[ℂ] E) (K : T.domain →ₗ[ℂ] E), IsBlockDiagonalization T p₀ V S K ∧
      ‖S‖ ≤ 2 * (a + b * Δ) / Δ ∧
      (∀ x, ‖K x‖ ≤ 2 * (a + b * Δ) *
        max ‖(x : E)‖ (Δ⁻¹ * ‖T x - (c : ℂ) • (x : E)‖)) ∧
      ∀ x w : T.domain, p₀ x = x → p₀ w = 0 → T w - (c : ℂ) • (w : E) = V x - p₀ (V x) →
        ‖K x - (p₀ (V x) - p₀ (V w))‖ ≤ 200 * (a + b * Δ) ^ 3 / Δ ^ 2 * ‖(x : E)‖ := by
  have hpa : ∀ x y, ⟪p₀ x, y⟫_ℂ = ⟪x, p₀ y⟫_ℂ := fun x y ↦ hp.isSelfAdjoint.isSymmetric x y
  have hpp : ∀ x, p₀ (p₀ x) = p₀ x := fun x ↦
    congrArg (fun A : E →L[ℂ] E ↦ A x) hp.isIdempotentElem
  obtain ⟨S, K, h1, h2, h3, -, S₁, hS₁, hS₁o, h4⟩ :=
    h.exists_isBlockDiagonalization hT hp le_rfl hΔ hs ha hb hV (by rwa [zero_add])
  rw [zero_add] at h2 h3 h4
  refine ⟨S, K, h1, h2, h3, fun x w hx hw hwT ↦ ?_⟩
  have hlevel : ∀ x : T.domain, p₀ x = x → T x = (c : ℂ) • (x : E) := fun x hx ↦ by
    have h5 := h.norm_sub_le (T.mem_graph x) hx
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h5
  have hoff : ∀ x, p₀ x = x → p₀ (S₁ x) = 0 := fun x hx ↦ by
    have h6 := congrArg (fun A : E →L[ℂ] E ↦ A x) hS₁o.mul_left_eq
    change p₀ (S₁ x) = S₁ (x - p₀ x) at h6
    rw [h6, hx, sub_self, map_zero]
  obtain ⟨hx1, h5, h6⟩ := h4 x hx
  rw [hlevel x hx, map_smul] at h5
  -- `S₁ x = w`
  have h7 : S₁ x = w := by
    refine sub_eq_zero.mp (h.eq_zero_of_mem (by rwa [zero_add]) ?_ (by
      rw [map_sub, hoff x hx, hw, sub_self]))
    have h8 := T.graph.sub_mem (T.mem_graph ⟨S₁ x, hx1⟩) (T.mem_graph w)
    rw [Prod.mk_sub_mk, h5, ← hwT] at h8
    convert h8 using 2
    module
  have h8 : (⟨S₁ x, hx1⟩ : T.domain) = w := Subtype.ext h7
  rw [h8] at h6
  -- `p₀ S₁ V x = - p₀ V w`
  have h9 : p₀ (S₁ (V x)) = -p₀ (V w) := by
    refine hT.dense_domain.eq_of_inner_right ℂ fun z hz ↦ ?_
    have hz1 : p₀ z ∈ T.domain :=
      LinearPMap.mem_domain_of_mem_graph (h.map_mem (T.mem_graph ⟨z, hz⟩))
    obtain ⟨hx2, h10, -⟩ := h4 ⟨p₀ z, hz1⟩ (hpp z)
    rw [hlevel ⟨p₀ z, hz1⟩ (hpp z), map_smul] at h10
    have h11 : ∀ u y, ⟪u, S₁ y⟫_ℂ = -⟪S₁ u, y⟫_ℂ := fun u y ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hS₁,
        neg_apply, inner_neg_left]
    have h12 : ⟪S₁ (p₀ z), V x⟫_ℂ = ⟪S₁ (p₀ z), T w - (c : ℂ) • (w : E)⟫_ℂ := by
      rw [hwT, inner_sub_right, ← hpa, hoff _ (hpp z), inner_zero_left, sub_zero]
    rw [← hpa, h11, h12, ← inner_sub_level hT ⟨_, hx2⟩ w, h10, add_sub_cancel_left, inner_sub_left,
      hpa _ (w : E), hw, inner_zero_right, sub_zero, hs ⟨p₀ z, hz1⟩ w, inner_neg_right, hpa]
  refine le_trans (le_of_eq (congrArg norm ?_)) h6
  rw [map_sub p₀ (S₁ (V x)), h9]
  module

/-- **A nondegenerate ground state under a relatively bounded perturbation.** Let the self-adjoint
`T` have the unit vector `Ω` as an eigenvector for `c`, and let `⟨x, T x⟩ ≥ (c + Δ) ‖x‖²` for all
`x` of the domain orthogonal to `Ω`. Let `V` be symmetric on the domain with
`‖V x‖ ≤ a ‖x‖ + b ‖(T - c) x‖`, and let `v = a + b Δ` satisfy `10 v ≤ Δ`. Then `T + V` is
self-adjoint on the domain of `T` and has an eigenvector `x₀` for an `e` with `|e - c| ≤ 2 v`. Every
other eigenvector, that is, one not proportional to `x₀`, has an eigenvalue at least `c + Δ - 2 v`.
With the vector `w` orthogonal to `Ω` such that `(T - c) w = V Ω - ⟨Ω, V Ω⟩ Ω`,

`|e - (c + ⟨Ω, V Ω⟩ - ⟨V Ω, w⟩)| ≤ 200 v³ / Δ²`. -/
theorem exists_groundState_of_relBounded (hT : IsSelfAdjoint T) (hΔ : 0 < Δ) (Ω : T.domain)
    (hΩ : ‖(Ω : E)‖ = 1) (hΩT : T Ω = (c : ℂ) • (Ω : E))
    (hgap : ∀ x : T.domain, ⟪(Ω : E), x⟫_ℂ = 0 → (c + Δ) * ‖(x : E)‖ ^ 2 ≤ (⟪(x : E), T x⟫_ℂ).re)
    {V : T.domain →ₗ[ℂ] E} (hs : ∀ x y : T.domain, ⟪V x, y⟫_ℂ = ⟪(x : E), V y⟫_ℂ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hV : ∀ x, ‖V x‖ ≤ a * ‖(x : E)‖ + b * ‖T x - (c : ℂ) • (x : E)‖)
    (hv : 10 * (a + b * Δ) ≤ Δ) :
    IsSelfAdjoint (addOn T V) ∧ ∃ (e : ℝ) (x₀ : E), ‖x₀‖ = 1 ∧
      (x₀, (e : ℂ) • x₀) ∈ (addOn T V).graph ∧ |e - c| ≤ 2 * (a + b * Δ) ∧
      (∀ (z : ℂ) (x : E), x ≠ 0 → (x, z • x) ∈ (addOn T V).graph →
        z.im = 0 ∧ (z = e ∧ x ∈ Submodule.span ℂ {x₀} ∨ c + Δ - 2 * (a + b * Δ) ≤ z.re)) ∧
      ∀ w : T.domain, ⟪(Ω : E), w⟫_ℂ = 0 →
        T w - (c : ℂ) • (w : E) = V Ω - ⟪(Ω : E), V Ω⟫_ℂ • (Ω : E) →
        |e - (c + (⟪(Ω : E), V Ω⟫_ℂ).re - (⟪V Ω, w⟫_ℂ).re)| ≤ 200 * (a + b * Δ) ^ 3 / Δ ^ 2 := by
  set v := a + b * Δ with hvdef
  have hv0 : 0 ≤ v := by positivity
  set p₀ : E →L[ℂ] E := InnerProductSpace.rankOne ℂ (Ω : E) (Ω : E) with hp₀
  have hpx : ∀ x, p₀ x = ⟪(Ω : E), x⟫_ℂ • (Ω : E) := fun x ↦ InnerProductSpace.rankOne_apply _ _ _
  have hp : IsStarProjection p₀ := InnerProductSpace.isStarProjection_rankOne_self hΩ
  have hΩΩ : ⟪(Ω : E), Ω⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hΩ]
    simp
  have hΩ0 : (Ω : E) ≠ 0 := norm_ne_zero_iff.mp (by rw [hΩ]; exact one_ne_zero)
  have hpΩ : p₀ Ω = Ω := by rw [hpx, hΩΩ, one_smul]
  have hp0 : ∀ x, p₀ x = 0 ↔ ⟪(Ω : E), x⟫_ℂ = 0 := fun x ↦ by
    rw [hpx, smul_eq_zero, or_iff_left hΩ0]
  -- the energy above `c` on the complement
  have hform : ∀ x : T.domain, p₀ x = 0 →
      Δ * ‖(x : E)‖ ^ 2 ≤ (⟪(x : E), T x - (c : ℂ) • (x : E)⟫_ℂ).re := fun x hx ↦ by
    rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul,
      show (⟪(x : E), x⟫_ℂ).re = ‖(x : E)‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
    linarith [hgap x ((hp0 _).mp hx)]
  have hnorm : ∀ x : T.domain, p₀ x = 0 → Δ * ‖(x : E)‖ ≤ ‖T x - (c : ℂ) • (x : E)‖ :=
    fun x hx ↦ by
      rcases (norm_nonneg (x : E)).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]
        exact norm_nonneg _
      · refine le_of_mul_le_mul_left ?_ h0
        calc _ = Δ * ‖(x : E)‖ ^ 2 := by ring
          _ ≤ _ := (hform x hx).trans ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
  have h : IsSpectralSeparation T p₀ c 0 Δ := by
    refine ⟨fun {x y} hxy ↦ ?_, fun {x y} hxy hx ↦ ?_, fun {x y} hxy hx ↦ ?_⟩
    · have h1 := hT.mem_graph_iff_inner.mp hxy _ _ (T.mem_graph Ω)
      rw [hΩT, inner_smul_left, Complex.conj_ofReal] at h1
      have h2 := T.graph.smul_mem ⟪(Ω : E), x⟫_ℂ (T.mem_graph Ω)
      rw [Prod.smul_mk, hΩT, smul_smul, mul_comm, h1] at h2
      rwa [hpx, hpx]
    · have h2 := T.graph.smul_mem ⟪(Ω : E), x⟫_ℂ (T.mem_graph Ω)
      rw [Prod.smul_mk, hΩT, smul_comm, ← hpx, hx] at h2
      rw [T.mem_graph_snd_inj hxy h2 rfl, sub_self, norm_zero, zero_mul]
    · obtain ⟨x, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).mp hxy
      rw [zero_add]
      exact hnorm x hx
  obtain ⟨S, K, h1, -, h3, h4⟩ := h.exists_level_effective hT hp hΔ hs ha hb hV hv
  rw [← hvdef] at h3 h4
  have h5 := h.addOn_of_norm_le_max le_rfl hΔ h1.map_proj (k := 2 * v) (by linarith)
    (fun x ↦ by rw [zero_add]; exact h3 x)
  refine ⟨h1.isSelfAdjoint_perturbed, ?_⟩
  have hU := h1.exp_mem_unitary
  set U := NormedSpace.exp S
  have hUU : ∀ x, U (star U x) = x := fun x ↦
    congrArg (fun A : E →L[ℂ] E ↦ A x) (Unitary.mul_star_self_of_mem hU)
  have hUU' : ∀ x, star U (U x) = x := fun x ↦
    congrArg (fun A : E →L[ℂ] E ↦ A x) (Unitary.star_mul_self_of_mem hU)
  -- the eigenvalue
  have hKΩ : K Ω = ⟪(Ω : E), K Ω⟫_ℂ • (Ω : E) := by
    have h6 := h1.map_proj Ω (by rw [hpΩ]; exact Ω.property)
    rw [show (⟨p₀ Ω, by rw [hpΩ]; exact Ω.property⟩ : T.domain) = Ω from Subtype.ext hpΩ] at h6
    rw [← hpx]
    exact h6
  have hreal : ((⟪(Ω : E), K Ω⟫_ℂ).re : ℂ) = ⟪(Ω : E), K Ω⟫_ℂ := by
    refine Complex.conj_eq_iff_re.mp ?_
    rw [inner_conj_symm]
    exact h1.symm Ω Ω
  set κ := (⟪(Ω : E), K Ω⟫_ℂ).re with hκ
  have hκv : |κ| ≤ 2 * v := by
    have h6 := h3 Ω
    rw [hΩT, sub_self, norm_zero, mul_zero, hΩ, max_eq_left zero_le_one, mul_one] at h6
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rwa [hΩ, one_mul]
  have hΩK : ((Ω : E), ((c + κ : ℝ) : ℂ) • (Ω : E)) ∈ (addOn T K).graph := by
    have h6 := mem_graph_addOn_self K Ω
    rwa [hΩT, hKΩ, ← hreal, ← add_smul, ← Complex.ofReal_add] at h6
  refine ⟨c + κ, star U Ω, ?_, ?_, by rwa [add_sub_cancel_left], fun z x hx0 hx ↦ ?_,
    fun w hw hwT ↦ ?_⟩
  · have h6 := (Unitary.norm_map ⟨star U, Unitary.star_mem hU⟩ (Ω : E))
    exact h6.trans hΩ
  · rw [h1.mem_graph_iff, map_smul, hUU]
    exact hΩK
  · have hre : z.im = 0 := by
      have h6 := h1.isSelfAdjoint_perturbed.mem_graph_iff_inner.mp hx _ _ hx
      rw [inner_smul_left, inner_smul_right] at h6
      exact Complex.conj_eq_iff_im.mp (mul_right_cancel₀ (inner_self_ne_zero.mpr hx0) h6)
    refine ⟨hre, ?_⟩
    have hx1 := h1.mem_graph_iff.mp hx
    rw [map_smul] at hx1
    change (U x, z • U x) ∈ _ at hx1
    have hx2 := h5.map_mem hx1
    rw [map_smul] at hx2
    have hx3 := (addOn T K).graph.sub_mem hx1 hx2
    rw [Prod.mk_sub_mk, ← smul_sub] at hx3
    by_cases hy : U x - p₀ (U x) = 0
    · refine .inl ⟨?_, ?_⟩
      · have h6 : U x = ⟪(Ω : E), U x⟫_ℂ • (Ω : E) := by rw [← hpx, ← sub_eq_zero, hy]
        have h7 : ⟪(Ω : E), U x⟫_ℂ ≠ 0 := fun h8 ↦ hx0 (by
          rw [← hUU' x, h6, h8, zero_smul, map_zero])
        have h8 := (addOn T K).graph.smul_mem ⟪(Ω : E), U x⟫_ℂ hΩK
        rw [Prod.smul_mk, smul_comm, ← h6] at h8
        have h9 := (addOn T K).mem_graph_snd_inj hx1 h8 rfl
        exact smul_left_injective ℂ (fun h10 ↦ h7 (by rw [h10, inner_zero_right])) h9
      · have h6 : x = ⟪(Ω : E), U x⟫_ℂ • star U Ω := by
          rw [← map_smul, ← hpx, ← sub_eq_zero.mp hy, hUU']
        rw [h6]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · refine .inr ?_
      obtain ⟨hyd, hyT⟩ := mem_graph_addOn.mp hx3
      set y : T.domain := ⟨U x - p₀ (U x), hyd⟩ with hydef
      have hy0 : 0 < ‖(y : E)‖ := norm_pos_iff.mpr hy
      have hyp : p₀ y = 0 := by
        change p₀ (U x - p₀ (U x)) = 0
        rw [map_sub, sub_eq_zero]
        exact (congrArg (fun A : E →L[ℂ] E ↦ A (U x)) hp.isIdempotentElem).symm
      have h6 := hform y hyp
      have h7 := hnorm y hyp
      set A := T y - (c : ℂ) • (y : E) with hA
      have h8 : A - ((z.re - c : ℝ) : ℂ) • (y : E) = -K y := by
        have h9 : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hre)
        change T y + K y = z • (y : E) at hyT
        rw [h9] at hyT
        rw [hA, Complex.ofReal_sub, sub_smul, ← hyT]
        abel
      have h9 : ‖K y‖ ≤ 2 * v / Δ * ‖A‖ := (h3 y).trans_eq (by
        rw [max_eq_right ((le_inv_mul_iff₀ hΔ).mpr h7)]
        ring)
      have h10 := congrArg norm h8
      rw [norm_neg] at h10
      have hq : 2 * v / Δ < 1 := by
        rw [div_lt_one hΔ]
        linarith
      have hA0 : 0 < ‖A‖ := (mul_pos hΔ hy0).trans_le h7
      rcases le_or_gt (z.re - c) 0 with hl | hl
      · exfalso
        have h11 : ‖A‖ ≤ ‖A - ((z.re - c : ℝ) : ℂ) • (y : E)‖ := by
          have h12 : RCLike.re ⟪A, ((z.re - c : ℝ) : ℂ) • (y : E)⟫_ℂ =
              (z.re - c) * (⟪(y : E), A⟫_ℂ).re := by
            rw [inner_smul_right, ← inner_conj_symm A]
            exact (Complex.re_ofReal_mul _ _).trans (by rw [Complex.conj_re])
          have h13 : (z.re - c) * (⟪(y : E), A⟫_ℂ).re ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hl (le_trans (by positivity) h6)
          refine le_of_sq_le_sq ?_ (norm_nonneg _)
          rw [@norm_sub_sq ℂ _ _ _ _ A, h12]
          linarith [sq_nonneg ‖((z.re - c : ℝ) : ℂ) • (y : E)‖]
        rw [h10] at h11
        exact absurd (h11.trans h9) (not_le.mpr (mul_lt_of_lt_one_left hA0 hq))
      · have h11 := norm_sub_norm_le A (((z.re - c : ℝ) : ℂ) • (y : E))
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hl.le, h10] at h11
        have h12 : (1 - 2 * v / Δ) * (Δ * ‖(y : E)‖) ≤ (z.re - c) * ‖(y : E)‖ :=
          (mul_le_mul_of_nonneg_left h7 (by linarith)).trans (by linarith)
        rw [← mul_assoc] at h12
        have h13 := le_of_mul_le_mul_right h12 hy0
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hΔ.ne'] at h13
        linarith
  · have h6 := h4 Ω w hpΩ ((hp0 _).mpr hw) (by rw [hwT, hpx])
    rw [hΩ, mul_one] at h6
    refine le_trans ?_ h6
    have h7 : ⟪(Ω : E), K Ω - (p₀ (V Ω) - p₀ (V w))⟫_ℂ =
        κ - (⟪(Ω : E), V Ω⟫_ℂ - ⟪V Ω, w⟫_ℂ) := by
      rw [inner_sub_right, inner_sub_right, hpx, hpx, inner_smul_right, inner_smul_right, hΩΩ,
        mul_one, mul_one, hs Ω w, hreal]
    have h8 := (Complex.abs_re_le_norm _).trans
      (norm_inner_le_norm (𝕜 := ℂ) (Ω : E) (K Ω - (p₀ (V Ω) - p₀ (V w))))
    rw [hΩ, one_mul, h7, Complex.sub_re, Complex.sub_re, Complex.ofReal_re] at h8
    refine le_trans (le_of_eq (congrArg abs ?_)) h8
    ring

end ManyBody
