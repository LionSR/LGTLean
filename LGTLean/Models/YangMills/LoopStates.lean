/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.CenterGroundState
import LGTLean.Models.YangMills.LinkPermutation
import LGTLean.Models.YangMills.VacuumLink

/-!
# States of one Wilson loop

Let a Wilson loop `W_l` along different links act on the state without flux `1`.

* `W_l 1` is supported on the configurations with flux exactly on the links of `l`, each with the
  electric energy of the defining representation
  (`LGT.YangMills.IsLinkBasis.loopOperator_vacuum_apply_ne_zero`).
* `‖W_l 1‖ = 1` if the commutant of the representation is the scalars
  (`LGT.YangMills.IsLinkBasis.norm_loopOperator_of_vacuum`).
* `W_l 1` is orthogonal to `W_l† 1` if a central element acts by a number `ζ` with `ζ² ≠ 1`
  (`LGT.YangMills.IsLinkBasis.inner_loopOperator_reverse_eq_zero`). For `SU(N)` this is the case
  for `N ≥ 3`, and for `N = 2` the two states are the same.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.ProductVacuum
  LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

/-- An eigenvector of an operator that is diagonal in a basis has components only along the basis
vectors with its eigenvalue. -/
theorem eq_of_repr_ne_zero_of_eigen {κ M : Type*} [AddCommGroup M] [Module ℂ M]
    (b : Module.Basis κ ℂ M) {K : Module.End ℂ M} {ev : κ → ℝ}
    (hK : ∀ k, K (b k) = (ev k : ℂ) • b k) {f : M} {C : ℝ} (hf : K f = (C : ℂ) • f) {k : κ}
    (hk : b.repr f k ≠ 0) : ev k = C := by
  have h4 : b.coord k ∘ₗ K = (ev k : ℂ) • b.coord k := b.ext fun l ↦ by
    change b.repr (K (b l)) k = ev k * b.repr (b l) k
    rw [hK, map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self]
    by_cases hlk : l = k
    · rw [hlk]
    · rw [Finsupp.single_eq_of_ne' hlk, mul_zero, mul_zero]
  have h2 : b.repr (K f) k = ev k * b.repr f k := LinearMap.congr_fun h4 f
  rw [hf, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
  exact_mod_cast (mul_right_cancel₀ hk h2).symm

namespace YangMills

open MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι' : Type*} [Fintype ι'] {T : ι' → lieAlgebra D} {κ 𝔼 : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ hD hU T b ev o c)

include hb

/-- A link variable creates the electric energy of the defining representation on a link without
flux. -/
theorem IsLinkBasis.ev_eq_of_repr_stepMatrix_vacuum {C : ℝ}
    (hC : ∑ e, (T e).val * (T e).val = (C : ℂ) • 1) {s : Bool} {i j : n} {k : κ}
    (hk : b.repr (stepMatrix D s i j (b o)) k ≠ 0) : ev k = C := by
  have h0 : vacuumProj D (b o) = b o := by
    obtain ⟨r, hr⟩ := hb.vacuum
    rw [hr, Algebra.algebraMap_eq_smul_one, map_smul, vacuumProj_one]
  have h1 := LinearMap.congr_fun (casimir_mul_linkU_mul_vacuumProj hC i j) (b o)
  have h2 := LinearMap.congr_fun (casimir_mul_linkUrev_mul_vacuumProj hC i j) (b o)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.smul_apply, mul_apply_eq_comp, h0] at h1 h2
  cases s
  · exact eq_of_repr_ne_zero_of_eigen b (K := casimir T) (f := linkU D i j (b o))
      hb.casimir_eq h1 hk
  · exact eq_of_repr_ne_zero_of_eigen b (K := casimir T) (f := linkUrev D i j (b o))
      hb.casimir_eq h2 hk

/-- **A line along different links on the state without flux** creates flux exactly on its links,
with the electric energy of the defining representation. -/
theorem IsLinkBasis.lineOperator_vacuum_apply_ne_zero {C : ℝ}
    (hC : ∑ e, (T e).val * (T e).val = (C : ℂ) • 1) {l : List (𝔼 × Bool)}
    (hl : (l.map Prod.fst).Nodup) {i j : n} {x : 𝔼 → κ}
    (hx : hb.lineOperator l i j (ketL2 fun _ ↦ o) x ≠ 0) :
    (∀ e ∈ l.map Prod.fst, ev (x e) = C) ∧ ∀ e ∉ l.map Prod.fst, x e = o := by
  classical
  induction l generalizing i x with
  | nil =>
    refine ⟨fun e he ↦ absurd he List.not_mem_nil, fun e _ ↦ ?_⟩
    have h1 : x = fun _ ↦ o := by
      by_contra hne
      refine hx ?_
      rw [IsLinkBasis.lineOperator, List.map_nil, List.prod_nil, Matrix.one_apply]
      split_ifs
      · change ketL2 _ x = 0
        rw [ketL2_apply, ite_eq_right hne]
      · rfl
    rw [h1]
  | cons t l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    rw [IsLinkBasis.lineOperator, List.map_cons, List.prod_cons, Matrix.mul_apply,
      _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply] at hx
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨z, hz, hzy⟩ := PatternGap.exists_ne_zero_of_apply_ne_zero
      (A := hb.linkOperator t i m) (φ := hb.lineOperator l m j (ketL2 fun _ ↦ o)) hm
    obtain ⟨h1, h2⟩ := ih hl.2 hzy
    have h3 : hb.linkOperator t i m (ketL2 z) =
        (b.repr (stepMatrix D t.2 i m (b (z t.1)))).sum fun k w ↦
          w • ketL2 (Function.update z t.1 k) :=
      siteOperator_ketL2_eq_sum (hb.isIsometricMatrix t.2) t.1 i m z
    rw [h3, Finsupp.sum, lp.coeFn_sum, Finset.sum_apply] at hz
    obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    have h4 : x = Function.update z t.1 k := by
      by_contra hne
      refine hk' ?_
      rw [lp.coeFn_smul, Pi.smul_apply, ketL2_apply, ite_eq_right hne, smul_zero]
    have h5 := Finsupp.mem_support_iff.1 hk
    rw [h2 _ hl.1] at h5
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
    · rw [h4]
      by_cases het : e = t.1
      · rw [het, Function.update_self]
        exact hb.ev_eq_of_repr_stepMatrix_vacuum hC h5
      · rw [Function.update_of_ne het]
        exact h1 e ((List.mem_cons.1 he).resolve_left het)
    · rw [List.map_cons, List.mem_cons, not_or] at he
      rw [h4, Function.update_of_ne he.1]
      exact h2 e he.2

/-- **The state of one Wilson loop** has flux exactly on the links of the loop, with the electric
energy of the defining representation. -/
theorem IsLinkBasis.loopOperator_vacuum_apply_ne_zero {C : ℝ}
    (hC : ∑ e, (T e).val * (T e).val = (C : ℂ) • 1) {l : List (𝔼 × Bool)}
    (hl : (l.map Prod.fst).Nodup) {x : 𝔼 → κ}
    (hx : hb.loopOperator l (ketL2 fun _ ↦ o) x ≠ 0) :
    (∀ e ∈ l.map Prod.fst, ev (x e) = C) ∧ ∀ e ∉ l.map Prod.fst, x e = o := by
  rw [IsLinkBasis.loopOperator, Matrix.trace, _root_.sum_apply, lp.coeFn_sum,
    Finset.sum_apply] at hx
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact hb.lineOperator_vacuum_apply_ne_zero hC hl hi

variable [Fintype 𝔼] [μ.IsMulLeftInvariant] {V : Type*} [Fintype V] {Λ : Lattice V 𝔼}

/-- **The states of a loop and of the reversed loop are orthogonal** if there are central elements
`γ_e` that act by numbers with a phase `ζ` of the loop, `ζ² ≠ 1`. -/
theorem IsLinkBasis.inner_loopOperator_reverse_eq_zero [DecidableEq ι'] (hc : 0 < c)
    (hT : IsColourBasis T) {γ : 𝔼 → G} {θ : 𝔼 → ℂˣ} (hθ : ∀ e, D (γ e) = (θ e : ℂ) • 1) {x : V}
    {p : Λ.Path x x} (hp : (linePhase θ p.steps : ℂ) ^ 2 ≠ 1) :
    ⟪hb.loopOperator p.steps (ketL2 fun _ ↦ o),
      hb.loopOperator (reverseSteps p.steps) (ketL2 fun _ ↦ o)⟫_ℂ = 0 := by
  classical
  have h1 : reverseSteps p.steps = p.reverse.steps := by
    rw [reverseSteps, Lattice.Path.steps_reverse]
  set z : ℂˣ := linePhase θ p.steps with hz
  have h2 : linePhase θ p.reverse.steps = z⁻¹ := by
    rw [← h1, reverseSteps, linePhase_reverse]
  -- the state without flux
  set S := translationL2 b V γ with hS
  set v : ConfigL2 𝔼 κ := ketL2 fun _ ↦ o with hv
  have h3 : S v = S v (fun _ ↦ o) • v := lp.ext (funext fun x ↦ by
    change S v x = S v (fun _ ↦ o) * v x
    by_cases hx : x = fun _ ↦ o
    · rw [hx, hv, ketL2_apply, ite_eq_left rfl, mul_one]
    · rw [hv, ketL2_apply, ite_eq_right hx, mul_zero, ← hv]
      by_contra h0
      refine hx (funext fun e ↦ ?_)
      by_contra h4
      have h5 := hb.ev_eq_of_translationL2_ne_zero hT h0 e
      rw [hb.ev_vacuum] at h5
      linarith [hb.le_ev _ h4])
  set w := S v (fun _ ↦ o) with hw
  have hSn : ∀ f, ‖S f‖ = ‖f‖ := hb.norm_translationL2_apply V γ
  have hw1 : ‖w‖ = 1 := by
    have h4 := hSn v
    rwa [h3, norm_smul, hv, LocalCutoff.norm_ketL2_eq_one, mul_one] at h4
  have hSi : ∀ f f', ⟪S f, S f'⟫_ℂ = ⟪f, f'⟫_ℂ := fun f f' ↦
    (⟨S.toLinearMap, hSn⟩ : ConfigL2 𝔼 κ →ₗᵢ[ℂ] ConfigL2 𝔼 κ).inner_map_map f f'
  have h5 : S (hb.loopOperator p.steps v) = ((z : ℂ) * w) • hb.loopOperator p.steps v := by
    rw [hS, hb.translationL2_loopOperator hθ, ← hS, h3, map_smul, smul_smul]
  have h6 : S (hb.loopOperator p.reverse.steps v) =
      (((z⁻¹ : ℂˣ) : ℂ) * w) • hb.loopOperator p.reverse.steps v := by
    rw [hS, hb.translationL2_loopOperator hθ, ← hS, h3, map_smul, smul_smul, h2]
  rw [h1]
  have h7 := hSi (hb.loopOperator p.steps v) (hb.loopOperator p.reverse.steps v)
  rw [h5, h6, inner_smul_left, inner_smul_right] at h7
  by_contra h0
  -- the phases
  have h8 : (starRingEnd ℂ) ((z : ℂ) * w) * (((z⁻¹ : ℂˣ) : ℂ) * w) = 1 := by
    refine mul_right_cancel₀ h0 ?_
    rw [one_mul, mul_assoc]
    exact h7
  have hz1 : ‖(z : ℂ)‖ = 1 := by
    have h9 := hSn (hb.loopOperator p.steps v)
    have h10 : ‖hb.loopOperator p.steps v‖ ≠ 0 := fun h ↦ h0 (by
      rw [norm_eq_zero.1 h, inner_zero_left])
    rw [h5, norm_smul, norm_mul, hw1, mul_one] at h9
    exact mul_right_cancel₀ h10 (h9.trans (one_mul _).symm)
  have h11 : (starRingEnd ℂ) (z : ℂ) * ((z⁻¹ : ℂˣ) : ℂ) = 1 := by
    have h12 : (starRingEnd ℂ) w * w = 1 := by rw [Complex.conj_mul', hw1]; norm_num
    calc _ = (starRingEnd ℂ) (z : ℂ) * ((z⁻¹ : ℂˣ) : ℂ) * ((starRingEnd ℂ) w * w) := by
          rw [h12, mul_one]
      _ = (starRingEnd ℂ) ((z : ℂ) * w) * (((z⁻¹ : ℂˣ) : ℂ) * w) := by rw [map_mul]; ring
      _ = 1 := h8
  have h13 : (starRingEnd ℂ) (z : ℂ) = z := by
    rwa [Units.val_inv_eq_inv_val, mul_inv_eq_one₀ z.ne_zero] at h11
  refine hp ?_
  rw [sq]
  nth_rewrite 1 [← h13]
  rw [Complex.conj_mul', hz1]
  norm_num

end YangMills

end LGT

end
