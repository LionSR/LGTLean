/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Rep.LinkGaugeAction
import LGTLean.States.GroundStatePEPS.GridConstraint
import LGTLean.States.GroundStatePEPS.LabelSum

/-!
# The average of a projected entangled pair state over the gauge group

Let the variables `i` of a state sit at the vertices of a square grid, and let a gauge
transformation `γ` act on `i` by a unitary matrix `θ_i(γ(x), γ(y))`, `x` the vertex of `i` and `y` a
second end, which is `x` itself or the next vertex to the right or above
(`LGT.GroundStatePEPS.IsNextVertex`). The links of a lattice and matter at the vertices have this
form, for every group, abelian or not.

* `LGT.GroundStatePEPS.stateCoeff_labelSum_averageKernel` — **the average of a projected entangled
  pair state over the gauge group is a projected entangled pair state**, with `m` times the bond
  dimension, if the average at every vertex is a sum of `m` terms. The bonds hand the group element
  of a vertex to the links that end there.
* `LGT.GroundStatePEPS.exists_isGridPEPS_of_isAveraging` — so an approximation of a gauge-invariant
  vector by projected entangled pair states can be made gauge invariant. The error is doubled.

By `LGT.exists_isAveraging_linkGaugeAction` the number `m` depends only on the dimension of the
space of the variables with an end at the vertex. Gauge-invariant projected entangled pair states
are constructed in arXiv:1511.08426, and obtained from states with a global symmetry in
arXiv:1407.1025; here no symmetry of the single tensors is claimed, only the vector is invariant.
The statements are the library's own. Untruncated links of a compact group are treated in
`LGTLean/Examples/CompactGroupPEPS.lean` and `LGTLean/Examples/CompactGroupSymmetricPEPS.lean`.
-/

open Finset ManyBody TNLean.PEPS TNLean.PEPS.Approximation Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace GroundStatePEPS

/-- **A contraction improves an approximation.** Let `P` be a linear contraction that maps the unit
vector `Ω` to the unit vector `Ω'`, and let `u ≠ 0` be, after normalization and up to a phase,
within `δ ≤ 1/2` of `Ω`. Then a multiple of `P u` is a unit vector within `2 δ` of `Ω'`. -/
theorem exists_smul_norm_sub_le {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] (P : E →ₗ[ℂ] E') (hP : ∀ x, ‖P x‖ ≤ ‖x‖) {Ω : E}
    {Ω' : E'} (hΩ : ‖Ω'‖ = 1) (hPΩ : P Ω = Ω') {u : E} (hu : u ≠ 0) {δ θ : ℝ} (hδ : δ ≤ 1 / 2)
    (h : ‖(((‖u‖⁻¹ : ℝ) : ℂ)) • u - Complex.exp ((θ : ℂ) * Complex.I) • Ω‖ ≤ δ) :
    ∃ r : ℂ, ‖r • P u‖ = 1 ∧ ‖r • P u - Ω'‖ ≤ 2 * δ := by
  set a : ℂ := Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * ((‖u‖⁻¹ : ℝ) : ℂ) with ha
  set φ := a • u with hφ
  have h1 : ‖φ - Ω‖ ≤ δ := by
    refine le_trans (le_of_eq ?_) h
    have h2 : φ - Ω = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) •
        ((((‖u‖⁻¹ : ℝ) : ℂ)) • u - Complex.exp ((θ : ℂ) * Complex.I) • Ω) := by
      rw [smul_sub, smul_smul, smul_smul, ← Complex.exp_add, hφ, ha]
      push_cast
      rw [show -(θ : ℂ) * Complex.I + θ * Complex.I = 0 by ring, Complex.exp_zero, one_smul]
    rw [h2, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2 : ‖φ‖ = 1 := by
    rw [hφ, norm_smul, ha, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]
  have h3 : ‖P φ - Ω'‖ ≤ δ := by
    rw [← hPΩ, ← map_sub]
    exact (hP _).trans h1
  have h5 : ‖P φ‖ ≤ 1 := (hP φ).trans_eq h2
  have h6 : 1 - δ ≤ ‖P φ‖ := by
    have := norm_sub_norm_le Ω' (P φ)
    rw [norm_sub_rev, hΩ] at this
    linarith
  have h7 : 0 < ‖P φ‖ := by linarith
  set b : ℂ := ((‖P φ‖⁻¹ : ℝ) : ℂ) with hb
  have h8 : (b * a) • P u = b • P φ := by rw [hφ, map_smul, smul_smul]
  refine ⟨b * a, ?_, ?_⟩
  · rw [h8, norm_smul, hb, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h7.ne']
  · -- normalization changes the vector by at most `δ`
    rw [h8]
    have h10 : ‖b • P φ - P φ‖ ≤ δ := by
      have h11 : b • P φ - P φ = (b - 1) • P φ := by rw [sub_smul, one_smul]
      rw [h11, norm_smul, hb, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 ((one_le_inv₀ h7).2 h5)), sub_mul,
        inv_mul_cancel₀ h7.ne', one_mul]
      linarith
    have h12 := norm_add_le (b • P φ - P φ) (P φ - Ω')
    rw [sub_add_sub_cancel] at h12
    linarith

variable {L k q m : ℕ} {I B 𝒢 : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Group 𝒢]

/-- **The second end of a variable** on the grid: its vertex, or the second end of an edge that
starts there. -/
def IsNextVertex (pos : I ↪ SquareLatticeVertex L L × Fin k) (tgt : I → SquareLatticeVertex L L) :
    Prop :=
  ∀ i, tgt i = (pos i).1 ∨
    ∃ e : Edge (squareLatticeGraph L L), e.val.1 = (pos i).1 ∧ e.val.2 = tgt i

open Classical in
/-- The label at the second end of a variable, as it is known at the vertex `v` of the variable. -/
def nextLabel (v u : SquareLatticeVertex L L) (h : Fin m)
    (μ : IncidentEdge (squareLatticeGraph L L) v → Fin m) : Fin m :=
  if hu : ∃ ie : IncidentEdge (squareLatticeGraph L L) v, ie.val.val.1 = v ∧ ie.val.val.2 = u then
    μ hu.choose else h

omit [Fintype I] [DecidableEq I] in
theorem nextLabel_eq {pos : I ↪ SquareLatticeVertex L L × Fin k}
    {tgt : I → SquareLatticeVertex L L} (ht : IsNextVertex pos tgt)
    (h : SquareLatticeVertex L L → Fin m) (i : I) :
    nextLabel (pos i).1 (tgt i) (h (pos i).1) (fun ie ↦ h ie.val.val.2) = h (tgt i) := by
  rw [nextLabel]
  split_ifs with hu
  · exact congrArg h hu.choose_spec.2
  · rcases ht i with h1 | ⟨e, h1, h2⟩
    · rw [h1]
    · exact (hu ⟨⟨e, Or.inl h1⟩, h1, h2⟩).elim

open Classical in
/-- The operator at a vertex in the average over the gauge group: the group acts on the variables of
the vertex, and the places without a variable are projected to the value `b₀`. -/
def averageKernel (pos : I ↪ SquareLatticeVertex L L × Fin k) (tgt : I → SquareLatticeVertex L L)
    (b₀ : B) (θ : I → 𝒢 × 𝒢 →* Matrix B B ℂ) (w : SquareLatticeVertex L L → Fin m → ℂ)
    (g : SquareLatticeVertex L L → Fin m → 𝒢) (σ : Fin q ≃ (Fin k → B))
    (v : SquareLatticeVertex L L) (h : Fin m)
    (μ : IncidentEdge (squareLatticeGraph L L) v → Fin m) (p p' : Fin q) : ℂ :=
  w v h * ((∏ i with (pos i).1 = v,
      θ i (g v h, g (tgt i) (nextLabel v (tgt i) h μ)) (σ p (pos i).2) (σ p' (pos i).2)) *
    ∏ s : Dummy pos with s.val.1 = v, if σ p s.val.2 = b₀ ∧ σ p' s.val.2 = b₀ then 1 else 0)

/-- **The average of a projected entangled pair state over the gauge group.** The sum of the gauge
transformations of a state of the variables, with weights that are products over the vertices, is
the contraction of a network with `m` times the bond dimension. -/
theorem stateCoeff_labelSum_averageKernel (pos : I ↪ SquareLatticeVertex L L × Fin k)
    {tgt : I → SquareLatticeVertex L L} (ht : IsNextVertex pos tgt) (b₀ : B)
    (θ : I → 𝒢 × 𝒢 →* Matrix B B ℂ) (w : SquareLatticeVertex L L → Fin m → ℂ)
    (g : SquareLatticeVertex L L → Fin m → 𝒢) (σ : Fin q ≃ (Fin k → B))
    (A : Tensor (squareLatticeGraph L L) q) (c : SquareLatticeVertex L L → Fin q) :
    stateCoeff (A.labelSum (averageKernel pos tgt b₀ θ w g σ)) c =
      gridState pos σ b₀ (WithLp.toLp 2 ((∑ h : SquareLatticeVertex L L → Fin m, (∏ v, w v (h v)) •
        linkGaugeAction (fun i ↦ (pos i).1) tgt θ fun v ↦ g v (h v)) *ᵥ
          fun l ↦ stateCoeff A ((gridEquiv pos σ).symm (l, fun _ ↦ b₀)))) c := by
  classical
  set l := (gridEquiv pos σ c).1 with hl
  set s₀ := (gridEquiv pos σ c).2 with hs₀
  have h1 (h : SquareLatticeVertex L L → Fin m) (l' : I → B) (s' : Dummy pos → B) :
      ∏ v, averageKernel pos tgt b₀ θ w g σ v (h v) (fun ie ↦ h ie.val.val.2) (c v)
        ((gridEquiv pos σ).symm (l', s') v) = (∏ v, w v (h v)) *
          ((∏ i, θ i (g (pos i).1 (h (pos i).1), g (tgt i) (h (tgt i))) (l i) (l' i)) *
            if (s₀ = fun _ ↦ b₀) ∧ s' = fun _ ↦ b₀ then 1 else 0) := by
    simp only [averageKernel]
    rw [prod_mul_distrib, prod_mul_distrib]
    refine congrArg _ (congrArg₂ _ ?_ ?_)
    · rw [← prod_fiberwise univ (fun i ↦ (pos i).1)]
      refine prod_congr rfl fun v _ ↦ prod_congr rfl fun i hi ↦ ?_
      obtain rfl := (mem_filter.1 hi).2
      rw [nextLabel_eq ht h i]
      have h2 := congrFun (congrArg Prod.fst ((gridEquiv pos σ).apply_symm_apply (l', s'))) i
      exact congrArg _ h2
    · refine (prod_congr rfl fun v _ ↦ prod_congr rfl fun s hs ↦ by
        rw [← (mem_filter.1 hs).2]).trans
          ((prod_fiberwise univ (fun s : Dummy pos ↦ s.val.1) fun s ↦
          if σ (c s.val.1) s.val.2 = b₀ ∧
              σ ((gridEquiv pos σ).symm (l', s') s.val.1) s.val.2 = b₀ then
            (1 : ℂ) else 0).trans ?_)
      have h2 := congrArg Prod.snd ((gridEquiv pos σ).apply_symm_apply (l', s'))
      by_cases h3 : (s₀ = fun _ ↦ b₀) ∧ s' = fun _ ↦ b₀
      · rw [ite_eq_left h3]
        exact prod_eq_one fun s _ ↦ ite_eq_left ⟨congrFun h3.1 s, congrFun (h2.trans h3.2) s⟩
      · rw [ite_eq_right h3]
        have h4 : ∃ s : Dummy pos, ¬(σ (c s.val.1) s.val.2 = b₀ ∧
            σ ((gridEquiv pos σ).symm (l', s') s.val.1) s.val.2 = b₀) := by
          by_contra! h4
          exact h3 ⟨funext fun s ↦ (h4 s).1, h2.symm.trans (funext fun s ↦ (h4 s).2)⟩
        obtain ⟨s, hs⟩ := h4
        exact prod_eq_zero (mem_univ s) (ite_eq_right hs)
  rw [stateCoeff_labelSum]
  change _ = ((∑ h : SquareLatticeVertex L L → Fin m, (∏ v, w v (h v)) •
        linkGaugeAction (fun i ↦ (pos i).1) tgt θ fun v ↦ g v (h v)) *ᵥ
          fun l ↦ stateCoeff A ((gridEquiv pos σ).symm (l, fun _ ↦ b₀))) l *
            if s₀ = fun _ ↦ b₀ then 1 else 0
  rw [Matrix.sum_mulVec, Finset.sum_apply, sum_mul]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [← (gridEquiv pos σ).symm.sum_comp, Fintype.sum_prod_type, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, mul_assoc, sum_mul, mul_sum]
  refine sum_congr rfl fun l' _ ↦ ?_
  rw [sum_eq_single (fun _ ↦ b₀) (fun s' _ hs' ↦ by
    rw [h1, ite_eq_right fun h2 ↦ hs' h2.2, mul_zero, mul_zero, zero_mul]) (by simp), h1,
    linkGaugeAction_apply, piKronecker_apply]
  simp only [and_true]
  ring

/-- **The gauge-invariant approximation.** Let the gauge group act on variables on a grid by unitary
matrices, let its average at every vertex be a finite sum with `m` terms, and let the
gauge-invariant unit vector `Ω` have an approximation by a projected entangled pair state of bond
dimension `C L^c` with the error `1/L`. Then there is a gauge-invariant unit vector within `2/L` of
`Ω` that is a projected entangled pair state of bond dimension `m C L^c`. -/
theorem exists_isGridPEPS_of_isAveraging {pos : I ↪ SquareLatticeVertex L L × Fin k}
    {tgt : I → SquareLatticeVertex L L} (ht : IsNextVertex pos tgt) {b₀ : B}
    {θ : I → 𝒢 × 𝒢 →* Matrix B B ℂ} (hθ : ∀ i g, (θ i g)ᴴ * θ i g = 1)
    {w : SquareLatticeVertex L L → Fin m → ℂ} {g : SquareLatticeVertex L L → Fin m → 𝒢}
    (hw : ∀ v, GroupAverage.IsAveraging ((linkGaugeAction (fun i ↦ (pos i).1) tgt θ).comp
      (MonoidHom.mulSingle (fun _ ↦ 𝒢) v)) (w v) (g v)) (hm : 0 < m) (hL : 2 ≤ L)
    (σ : Fin q ≃ (Fin k → B)) {C c : ℝ} {Ω : EuclideanSpace ℂ (I → B)} (hΩ : ‖Ω‖ = 1)
    (hinv : ∀ γ, linkGaugeAction (fun i ↦ (pos i).1) tgt θ γ *ᵥ Ω.ofLp = Ω.ofLp)
    (h : HasPEPSApproximation C c L q (gridState pos σ b₀ Ω)) :
    ∃ Ψ : EuclideanSpace ℂ (I → B), ‖Ψ‖ = 1 ∧ ‖Ψ - Ω‖ ≤ 2 / L ∧
      (∀ γ, linkGaugeAction (fun i ↦ (pos i).1) tgt θ γ *ᵥ Ψ.ofLp = Ψ.ofLp) ∧
      IsGridPEPS pos b₀ (C * (L : ℝ) ^ c * m) Ψ := by
  classical
  obtain ⟨A, hA0, hA, hne, ϑ, hϑ⟩ := h
  have hav := GroupAverage.IsAveraging.pi hw
  set T := ∑ h : SquareLatticeVertex L L → Fin m, (∏ v, w v (h v)) •
    linkGaugeAction (fun i ↦ (pos i).1) tgt θ fun v ↦ g v (h v) with hT
  have hT1 : ‖T‖ ≤ 1 := (hav.isStarProjection
    (conjTranspose_linkGaugeAction_mul (fun i ↦ (pos i).1) tgt hθ)).norm_le
  -- the average of the restriction to the variables
  let P : EuclideanSpace ℂ (Config (Qudits (SquareLatticeVertex L L) q)) →ₗ[ℂ]
      EuclideanSpace ℂ (I → B) :=
    { toFun := fun u ↦ WithLp.toLp 2 (T *ᵥ fun l ↦ u ((gridEquiv pos σ).symm (l, fun _ ↦ b₀)))
      map_add' := fun u v ↦ congrArg (WithLp.toLp 2) (T.mulVec_add
        (fun l ↦ u ((gridEquiv pos σ).symm (l, fun _ ↦ b₀)))
        fun l ↦ v ((gridEquiv pos σ).symm (l, fun _ ↦ b₀)))
      map_smul' := fun a u ↦ congrArg (WithLp.toLp 2) (T.mulVec_smul a
        fun l ↦ u ((gridEquiv pos σ).symm (l, fun _ ↦ b₀))) }
  have hP (u) : ‖P u‖ ≤ ‖u‖ := by
    let u₁ : EuclideanSpace ℂ (I → B) :=
      WithLp.toLp 2 fun l ↦ u ((gridEquiv pos σ).symm (l, fun _ ↦ b₀))
    have h1 : ‖u₁‖ ≤ ‖u‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      rw [← (gridEquiv pos σ).symm.sum_comp, Fintype.sum_prod_type]
      exact sum_le_sum fun l _ ↦ single_le_sum
        (f := fun s ↦ ‖u ((gridEquiv pos σ).symm (l, s))‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (mem_univ fun _ ↦ b₀)
    calc ‖P u‖ ≤ ‖T‖ * ‖u₁‖ := Matrix.l2_opNorm_mulVec T u₁
      _ ≤ 1 * ‖u‖ := mul_le_mul hT1 h1 (norm_nonneg _) zero_le_one
      _ = ‖u‖ := one_mul _
  have hPΩ : P (gridState pos σ b₀ Ω) = Ω := by
    have h1 : (fun l ↦ gridState pos σ b₀ Ω ((gridEquiv pos σ).symm (l, fun _ ↦ b₀))) = Ω.ofLp := by
      funext l
      simp [gridState]
    change WithLp.toLp 2 (T *ᵥ fun l ↦ gridState pos σ b₀ Ω _) = Ω
    rw [h1, hT, hav.sum_mulVec hinv]
  have hL2 : (L : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos (by exact_mod_cast hL)
  obtain ⟨r, h1, h2⟩ := exists_smul_norm_sub_le P hP hΩ hPΩ hne hL2 hϑ
  refine ⟨r • P (pepsVector A), h1, by rwa [div_eq_mul_inv], fun γ ↦ ?_, ?_⟩
  · change linkGaugeAction _ _ _ γ *ᵥ (r • (T *ᵥ _)) = r • (T *ᵥ _)
    rw [Matrix.mulVec_smul, hT, hav.mulVec_sum]
  · have hL1 : 0 < L := by omega
    let v₀ : SquareLatticeVertex L L := (⟨0, hL1⟩, ⟨0, hL1⟩)
    refine ⟨q, σ, A.labelSum (averageKernel pos tgt b₀ θ
      (fun v h ↦ (if v = v₀ then r else 1) * w v h) g σ), fun e ↦ ⟨Nat.mul_pos (hA0 e) hm, ?_⟩,
      fun c ↦ ?_⟩
    · change ((A.bondDim e * m : ℕ) : ℝ) ≤ _
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_right (hA e) (Nat.cast_nonneg _)
    · rw [stateCoeff_labelSum_averageKernel pos ht]
      refine congrArg (fun Φ : EuclideanSpace ℂ (I → B) ↦ gridState pos σ b₀ Φ c) ?_
      change _ = WithLp.toLp 2 (r • (T *ᵥ fun l ↦ stateCoeff A _))
      rw [← Matrix.smul_mulVec, hT, smul_sum]
      refine congrArg (fun M : Matrix (I → B) (I → B) ℂ ↦ WithLp.toLp 2 (M *ᵥ _))
        (sum_congr rfl fun h _ ↦ ?_)
      rw [prod_mul_distrib, prod_ite_eq' univ v₀, ite_eq_left (mem_univ _), mul_smul]

end GroundStatePEPS

end LGT
