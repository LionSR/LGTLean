/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith

/-!
# Solutions of linear systems remaining in a cone under deformation

Let `L t : E → F`, `0 ≤ t ≤ 1`, be a continuous family of linear maps of finite-dimensional real
spaces with `dim F < dim E`, so that every kernel is nonzero. Let `C` be a closed subset of `E`,
`D ⊆ C` an open one, and `p` a linear functional that is positive on `D`. In the application `C` is
a cone defined by weak inequalities and `D` is given by the corresponding strict ones. Suppose that

* every `v ∈ ker (L 0)` with `p v ≥ 0` lies in `C`, and
* for each `t`, every nonzero `v ∈ ker (L t) ∩ C` lies in `D`.

Then every nonzero `v ∈ ker (L 1)` with `p v ≥ 0` lies in `D` (`continue_kernel`). The dimension of
the kernel may change along the deformation. The set of parameters for which the conclusion holds
is shown to be open and closed in the interval.

This is an auxiliary result for coupled difference equations. The intended application is the
multiplicity question of Kadam, Naskar, Raychowdhury and Stryker (arXiv:2407.19181v2,
lines 883–885).
-/

open Set Module

namespace ManyBody.Pentadiagonal

private theorem interval_separation {C D : Set ℝ} (hc : IsClosed C) (hd : IsClosed D)
    (hcover : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ C ∨ t ∈ D)
    (hdisj : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ C → t ∉ D) (h0 : (0 : ℝ) ∈ C) :
    (1 : ℝ) ∈ C := by
  by_contra h1
  have hc' : Icc (0 : ℝ) 1 ⊆ Dᶜ ∪ Cᶜ := by
    intro t ht
    exact or_iff_not_imp_right.mpr fun h ↦ hdisj t ht (not_not.mp h)
  obtain ⟨t, ht, htD, htC⟩ := isPreconnected_Icc Dᶜ Cᶜ hd.isOpen_compl hc.isOpen_compl hc'
    ⟨0, left_mem_Icc.mpr zero_le_one, hdisj 0 (left_mem_Icc.mpr zero_le_one) h0⟩
    ⟨1, right_mem_Icc.mpr zero_le_one, h1⟩
  exact (hcover t ht).elim htC htD

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At fixed parameter, the line segment from a strict solution to any solution of the
chosen sign cannot go through zero before its endpoint. -/
private theorem segment_mem {L : E →ₗ[ℝ] F} {p : E →ₗ[ℝ] ℝ} {C D : Set E}
    (hc : IsClosed C) (hd : IsOpen D) (hsub : D ⊆ C)
    (hint : ∀ v, v ≠ 0 → L v = 0 → v ∈ C → v ∈ D)
    {v w : E} (hv : L v = 0) (hvc : v ∈ C) (hpv : 0 < p v)
    (hw : L w = 0) (hn : w ≠ 0) (hpw : 0 ≤ p w) : w ∈ C := by
  let g : ℝ → E := fun t ↦ (1 - t) • v + t • w
  have hg : Continuous g := (continuous_const.sub continuous_id).smul continuous_const |>.add
    (continuous_id.smul continuous_const)
  have he : (1 : ℝ) ∈ g ⁻¹' C := by
    refine interval_separation (hc.preimage hg) (hd.isClosed_compl.preimage hg) ?_ ?_ ?_
    · intro t _
      exact (em (g t ∈ D)).imp (fun h ↦ hsub h) (fun h ↦ h)
    · intro t ht htC htD
      have hne : g t ≠ 0 := by
        rcases ht.2.eq_or_lt with rfl | h
        · simpa [g]
        have hpos : 0 < p (g t) := by
          simp only [g, map_add, map_smul, smul_eq_mul]
          exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) hpv)
            (mul_nonneg ht.1 hpw)
        exact fun e ↦ by simp [e] at hpos
      exact htD (hint (g t) hne (by simp [g, hv, hw]) htC)
    · simpa [g] using hvc
  simpa [g] using he

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private def hits (L : ℝ → E →ₗ[ℝ] F) (C : Set E) : Set ℝ :=
  {t | t ∈ Icc (0 : ℝ) 1 ∧ ∃ x ∈ C, ‖x‖ = 1 ∧ L t x = 0}

omit [FiniteDimensional ℝ F] in
private theorem isClosed_hits {L : ℝ → E →ₗ[ℝ] F}
    (hL : Continuous fun p : ℝ × E ↦ L p.1 p.2) {C : Set E} (hc : IsClosed C) :
    IsClosed (hits L C) := by
  have h : IsCompact ((Icc (0 : ℝ) 1 ×ˢ (Metric.sphere (0 : E) 1 ∩ C)) ∩
      {z : ℝ × E | L z.1 z.2 = 0}) :=
    (isCompact_Icc.prod ((isCompact_sphere _ _).inter_right hc)).inter_right
      (isClosed_eq hL continuous_const)
  convert (h.image continuous_fst).isClosed using 1
  ext t
  simp [hits, and_assoc, and_left_comm, and_comm]
  grind

/-- **Continuation for rectangular linear systems.** Let `L t : E → F` be continuous in
`t ∈ [0, 1]` with `dim F < dim E`, let `D ⊆ C` with `D` open and `C` closed, and let the functional
`p` be positive on `D`. If the vectors of `ker (L 0)` with `p ≥ 0` lie in `C`, and for every `t`
the nonzero vectors of `ker (L t) ∩ C` lie in `D`, then the nonzero vectors of `ker (L 1)` with
`p ≥ 0` lie in `D`. -/
theorem continue_kernel (L : ℝ → E →ₗ[ℝ] F) (p : E →ₗ[ℝ] ℝ)
    (hdim : finrank ℝ F < finrank ℝ E)
    (hL : Continuous fun z : ℝ × E ↦ L z.1 z.2)
    {C D : Set E} (hc : IsClosed C) (hd : IsOpen D) (hsub : D ⊆ C)
    (hsign : ∀ v ∈ D, 0 < p v)
    (hinit : ∀ v, L 0 v = 0 → 0 ≤ p v → v ∈ C)
    (hint : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, v ≠ 0 → L t v = 0 → v ∈ C → v ∈ D)
    {v : E} (hn : v ≠ 0) (hv : L 1 v = 0) (hp : 0 ≤ p v) : v ∈ D := by
  let B := {x | 0 ≤ p x} ∩ Dᶜ
  have hB : IsClosed B :=
    (isClosed_le continuous_const p.continuous_of_finiteDimensional).inter hd.isClosed_compl
  have unitSol (t : ℝ) : ∃ x, ‖x‖ = 1 ∧ L t x = 0 ∧ 0 ≤ p x := by
    obtain ⟨x, hx, hn⟩ := (Submodule.ne_bot_iff _).mp
      (LinearMap.ker_ne_bot_of_finrank_lt (f := L t) hdim)
    let w := ‖x‖⁻¹ • x
    have h1 : ‖w‖ = 1 := by
      unfold w
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
    have hw : L t w = 0 := by simp [w, LinearMap.mem_ker.mp hx]
    rcases le_total 0 (p w) with h | h
    · exact ⟨w, h1, hw, h⟩
    · exact ⟨-w, by simpa using h1, by simp [hw], by simpa using h⟩
  have h1 : (1 : ℝ) ∈ hits L C := by
    refine interval_separation (isClosed_hits hL hc) (isClosed_hits hL hB) ?_ ?_ ?_
    · intro t ht
      obtain ⟨w, hnw, hw, hpw⟩ := unitSol t
      by_cases h : w ∈ D
      · exact Or.inl ⟨ht, w, hsub h, hnw, hw⟩
      · exact Or.inr ⟨ht, w, ⟨hpw, h⟩, hnw, hw⟩
    · rintro t ht ⟨_, x, hxc, hnx, hx⟩ ⟨_, y, ⟨hpy, hyD⟩, hny, hy⟩
      have hxD := hint t ht x (by intro h; simp [h] at hnx) hx hxc
      have hne : y ≠ 0 := by intro h; simp [h] at hny
      exact hyD (hint t ht y hne hy (segment_mem hc hd hsub (hint t ht)
        hx hxc (hsign x hxD) hy hne hpy))
    · obtain ⟨w, hnw, hw, hpw⟩ := unitSol 0
      exact ⟨left_mem_Icc.mpr zero_le_one, w, hinit _ hw hpw, hnw, hw⟩
  obtain ⟨ht, x, hxc, hnx, hx⟩ := h1
  have hxD := hint 1 ht x (by intro h; simp [h] at hnx) hx hxc
  exact hint 1 ht v hn hv (segment_mem hc hd hsub (hint 1 ht) hx hxc (hsign x hxD) hv hn hp)

end ManyBody.Pentadiagonal
