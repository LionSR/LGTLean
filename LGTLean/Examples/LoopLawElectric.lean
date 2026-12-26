/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LoopLawReflection
import LGTLean.Net.ProductSum
import LGTLean.Realization.HeatKernel

/-!
# The law of the Polyakov loops of the electric energy alone

For the pure gauge theory with `H = Σ_e a_e E_e²`, `a_e > 0`, on a finite lattice, without a cutoff
of the links, the weight `Z(g) = Tr (e^{-β₀ H} Γ(g))` of the Polyakov loops is a product over the
links,

`Z(g) = Π_{e : v → w} K_{β₀ a_e}(g_v, g_w)`, `K_s(x, y) = ∫ k_s(u, x⁻¹ u y) du`,

where `k_s(u, v) = Σ_k e^{-s ev_k} (b_k(u))* b_k(v)` is the kernel of `e^{-s E²}`
(`LGT.RepFunctions.limitKernel`): `LGT.YangMills.loopPartition_electric`. With `p_s(v) = k_s(v, 1)`
this is the loop kernel `K_s(x, y) = ∫ p_s(x u y⁻¹ u⁻¹) du`
(`LGT.YangMills.electricLinkWeight_eq_integral`). That `p_s` is real, nonnegative and a heat family
is not proved in this file.

The proof uses the basis states of the links, which are eigenvectors of `H`, and that `Z(g)` does
not depend on the eigenvectors. Every compact matrix group is allowed.
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

section Link

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c₀)

/-- **The weight of a link** between the Polyakov loops `x` and `y`: the mean of the kernel of
`e^{-s E²}`, `K_s(x, y) = ∫ k_s(u, x⁻¹ u y) du`. -/
def electricLinkWeight (hb : IsLinkBasis μ hD hU T b ev o c₀) (s : ℝ) (x y : G) : ℂ :=
  ∫ u, limitKernel b hb.finite (fun t ↦ Real.exp (-(s * t))) u (x⁻¹ * u * y) ∂μ

include hb in
theorem summable_exp_ev (hT : IsColourBasis T) {s : ℝ} (hs : 0 < s) :
    Summable fun k ↦ Real.exp (-(s * ev k)) := by
  obtain ⟨Z, hZ⟩ := exists_sum_exp_casimir_le μ hD hU hT hs
  exact summable_of_sum_le (fun _ ↦ (Real.exp_pos _).le) (hZ hb.haarInner_eq hb.casimir_eq)

omit [μ.IsOpenPosMeasure] in
include hb in
/-- The matrix elements of the translations are at most one. -/
theorem norm_repr_leftHom_rightHom_le (x y : G) (k : κ) :
    ‖b.repr ((leftHom D x * rightHom D y) (b k)) k‖ ≤ 1 := by
  have hr := isMulRightInvariant_of_compactSpace μ
  set A := leftHom D x * rightHom D y with hA
  have h1 : ∀ f, ‖toL2 b (A f)‖ = ‖toL2 b f‖ := fun f ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_toL2, norm_sq_toL2,
      ← hb.haarInner_eq, ← hb.haarInner_eq, hA, mul_apply_eq_comp, haarInner_leftHom,
      haarInner_rightHom]
  have h2 : b.repr (A (b k)) k = ⟪toL2 b (b k), toL2 b (A (b k))⟫_ℂ := by
    rw [inner_toL2, basisInner_basis_left]
  have h3 : ‖toL2 b (b k)‖ = 1 := by
    rw [toL2_basis_eq_ketL2]
    exact orthonormal_ketL2.1 k
  rw [h2]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [h1, h3, one_mul]

/-- **The trace of a link** with the translations by `x` and `y` is its weight. -/
theorem hasSum_electricLinkWeight (hT : IsColourBasis T) {s : ℝ} (hs : 0 < s) (x y : G) :
    HasSum (fun k ↦ (Real.exp (-(s * ev k)) : ℂ) *
      b.repr ((leftHom D x * rightHom D y) (b k)) k) (electricLinkWeight hb s x y) := by
  classical
  have hs1 := summable_exp_ev hb hT hs
  have hw : ∀ t : ℝ, 0 ≤ Real.exp (-(s * t)) := fun t ↦ (Real.exp_pos _).le
  have hsum : Summable fun k ↦ (Real.exp (-(s * ev k)) : ℂ) *
      b.repr ((leftHom D x * rightHom D y) (b k)) k :=
    Summable.of_norm_bounded hs1 fun k ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw _)]
      exact mul_le_of_le_one_right (hw _) (norm_repr_leftHom_rightHom_le hb x y k)
  have hmap : Continuous fun u : G ↦ (u, x⁻¹ * u * y) := by fun_prop
  have hlev : ∀ m, Continuous fun u : G ↦ levelKernel b ev (fun t ↦ Real.exp (-(s * t)))
      (levelSet hb.finite m) u (x⁻¹ * u * y) := fun m ↦
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul
      ((RepFunctions.continuous hD (b k)).star.mul ((RepFunctions.continuous hD (b k)).comp
        ((continuous_const.mul continuous_id).mul continuous_const)))
  have h1 : Filter.Tendsto (fun m ↦ ∫ u, levelKernel b ev (fun t ↦ Real.exp (-(s * t)))
      (levelSet hb.finite m) u (x⁻¹ * u * y) ∂μ) Filter.atTop
        (nhds (electricLinkWeight hb s x y)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ∑' k, Real.exp (-(s * ev k)))
      (fun m ↦ (hlev m).aestronglyMeasurable) (integrable_const _) (fun m ↦ .of_forall fun u ↦ ?_)
      (.of_forall fun u ↦ tendsto_levelKernel hb.haarInner_eq hb.casimir_eq hT hb.finite hw hs1 _ _)
    refine (norm_levelKernel_le hw _ _ _).trans ?_
    rw [levelKernel_self hb.haarInner_eq hb.casimir_eq hT (levelSet_saturated hb.finite m),
      levelKernel_self hb.haarInner_eq hb.casimir_eq hT (levelSet_saturated hb.finite m),
      Complex.ofReal_re, add_self_div_two]
    exact hs1.sum_le_tsum _ fun _ _ ↦ hw _
  have h2 : ∀ m, ∫ u, levelKernel b ev (fun t ↦ Real.exp (-(s * t)))
      (levelSet hb.finite m) u (x⁻¹ * u * y) ∂μ = ∑ k ∈ levelSet hb.finite m,
        (Real.exp (-(s * ev k)) : ℂ) * b.repr ((leftHom D x * rightHom D y) (b k)) k := fun m ↦ by
    have h3 : ∀ (k : κ) (u : G), (b k).val (x⁻¹ * u * y) =
        ((leftHom D x * rightHom D y) (b k)).val u := fun k u ↦ by
      rw [mul_apply_eq_comp, leftHom_apply, leftTranslate_apply, rightHom_apply,
        rightTranslate_apply]
    simp only [levelKernel, h3]
    have hi : ∀ k, Integrable (fun u ↦ (Real.exp (-(s * ev k)) : ℂ) * (star ((b k).val u) *
        ((leftHom D x * rightHom D y) (b k)).val u)) μ := fun k ↦
      (integrable μ hD (conj hU (b k) * (leftHom D x * rightHom D y) (b k))).const_mul _
    rw [integral_finsetSum _ fun k _ ↦ hi k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, ← haarInner_eq μ hD hU, hb.haarInner_eq, basisInner_basis_left]
  simp only [h2] at h1
  exact tendsto_nhds_unique (hsum.hasSum.comp (tendsto_levelSet hb.finite)) h1 ▸ hsum.hasSum

/-- **The weight of a link as a loop kernel**: `K_s(x, y) = ∫ p_s(x u y⁻¹ u⁻¹) du` with
`p_s(v) = k_s(v, 1)`, as in `LGT.TransferMatrix.loopKernel`. -/
theorem electricLinkWeight_eq_integral (hT : IsColourBasis T) {s : ℝ} (hs : 0 < s) (x y : G) :
    electricLinkWeight hb s x y = ∫ u, limitKernel b hb.finite (fun t ↦ Real.exp (-(s * t)))
      (x * u * y⁻¹ * u⁻¹) 1 ∂μ := by
  have hs1 := summable_exp_ev hb hT hs
  have hw : ∀ t : ℝ, 0 ≤ Real.exp (-(s * t)) := fun t ↦ (Real.exp_pos _).le
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [← limitKernel_mul_left hb.haarInner_eq hb.casimir_eq hT hb.finite hw hs1 x,
    ← limitKernel_mul_right hb.haarInner_eq hb.casimir_eq hT hb.finite hw hs1 (y⁻¹ * u⁻¹)]
  congr 1 <;> group

end Link

section Lattice

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}
  {hb : IsLinkBasis μ hD hU T b ev o c₀} {V E P η : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] [Fintype P] {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ}
  {β₀ : ℝ} {ψ : η → ConfigL2 E κ} {lam p : η → ℝ} {z : ℝ}

/-- **The basis states are eigenvectors of the electric energy.** -/
theorem isPureThermal_ketL2 (hT : IsColourBasis T) (ha : ∀ e, 0 < a e) (hβ₀ : 0 < β₀) :
    IsPureThermal hb Λ plaq a (fun _ ↦ 0) β₀ (fun x : E → κ ↦ ketL2 x) (fun x ↦ ∑ e, a e * ev (x e))
      (fun x ↦ Real.exp (-(β₀ * ∑ e, a e * ev (x e))) /
        ∑' x : E → κ, Real.exp (-(β₀ * ∑ e, a e * ev (x e))))
      (∑' x : E → κ, Real.exp (-(β₀ * ∑ e, a e * ev (x e)))) := by
  have h1 : Summable fun x : E → κ ↦ Real.exp (-(β₀ * ∑ e, a e * ev (x e))) :=
    summable_exp_neg_sum (β := β₀) (u := fun e k ↦ a e * ev k) fun e ↦
      (summable_exp_ev hb hT (mul_pos hβ₀ (ha e))).congr fun k ↦ by rw [mul_assoc]
  have hz : 0 < ∑' x : E → κ, Real.exp (-(β₀ * ∑ e, a e * ev (x e))) :=
    h1.tsum_pos (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ o) (Real.exp_pos _)
  refine ⟨⟨orthonormal_ketL2, fun k x ↦ ?_, hz, fun _ ↦ rfl, ?_⟩, fun x ↦ ?_⟩
  · have h2 : ∑ i, hb.magneticOperator ((fun _ : P ↦ (0 : ℂ)) i) (plaq i).2.steps = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [IsLinkBasis.magneticOperator]
    rw [h2, ketL2_apply]
    by_cases hx : x = k
    · subst hx
      simp
    · simp [hx]
  · have h2 := h1.hasSum.div_const (∑' x : E → κ, Real.exp (-(β₀ * ∑ e, a e * ev (x e))))
    rwa [div_self hz.ne'] at h2
  · simp only [inner_ketL2]
    exact FluxTail.hasSum_norm_sq x

/-- **The law of the Polyakov loops of the electric energy is a product over the links.** Let
`H = Σ_e a_e E_e²`, `a_e > 0`, on a finite lattice, without a cutoff of the links. Then for every
inverse temperature `β₀ > 0` and every compact matrix group

`Tr (e^{-β₀ H} Γ(g)) = Π_{e : v → w} K_{β₀ a_e}(g_v, g_w)`, `K_s(x, y) = ∫ k_s(u, x⁻¹ u y) du`,

where `k_s` is the kernel of `e^{-s E²}` for one link. -/
theorem loopPartition_electric (h : IsPureThermal hb Λ plaq a (fun _ ↦ 0) β₀ ψ lam p z)
    (hT : IsColourBasis T) (ha : ∀ e, 0 < a e) (hβ₀ : 0 < β₀) (g : V → G) :
    loopPartition b Λ β₀ ψ lam g =
      ∏ e, electricLinkWeight hb (β₀ * a e) (g (Λ.src e)) (g (Λ.dst e)) := by
  have h1 := fun e ↦ hasSum_electricLinkWeight hb hT (mul_pos hβ₀ (ha e)) (g (Λ.src e))
    (g (Λ.dst e))
  have h2 := hasSum_prod_pi (E := E) (f := fun e k ↦ (Real.exp (-(β₀ * a e * ev k)) : ℂ) *
    b.repr ((leftHom D (g (Λ.src e)) * rightHom D (g (Λ.dst e))) (b k)) k) fun e ↦
      (h1 e).summable.norm
  simp only [(h1 _).tsum_eq] at h2
  rw [loopPartition_eq hb h (isPureThermal_ketL2 hT ha hβ₀) g, loopPartition, twistedPartition,
    ← h2.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  rw [inner_ketL2, linksGaugeL2_ketL2 hb, Finset.prod_mul_distrib]
  congr 1
  rw [← Complex.ofReal_prod, ← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]
  simp only [mul_assoc]

end Lattice

end YangMills

end LGT

end
