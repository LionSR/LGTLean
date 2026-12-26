/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.Blocks
import LGTLean.Net.SchriefferWolff.VacuumEnergy

/-!
# Local terms that are block-diagonalized by local projections

The splitting `V_a = D_a + [H₀, S_a]` of the local Schrieffer–Wolff transformation for given
projections `P_a`: the kept part `D_a = P_a V_a P_a + (1 - P_a) V_a (1 - P_a)` is block-diagonal,
and `S_a = Y_a - Y_a*` where `Y_a` maps the range of `P_a` to its complement and
`[H₀, Y_a] = (1 - P_a) V_a P_a` (`ManyBody.LocalStep.ofBlocks`). If the term `V_a` creates from the
range of `P_a` states of one energy `e_a`, that is
`[H₀, (1 - P_a) V_a P_a] = e_a (1 - P_a) V_a P_a`, then `Y_a = e_a⁻¹ (1 - P_a) V_a P_a`
(`ManyBody.LocalStep.ofEnergy`).

For a local vacuum the hypotheses on the vacuum expectation values in
`ManyBody.IsLocalVacuum.abs_lowestEnergy_sub_le` are consequences of locality. The operators outside
a region `Z` are given by a set `𝒞 Z`; an operator acts in `Z` if it commutes with `𝒞 Z`. If the
operators outside `Z` create from the vacuum all states that are in the vacuum on `Z`
(`ManyBody.IsLocalVacuumNet`), every operator `Y` that acts in `Z` has `P_Z Y P_Z = ⟨Ω, Y Ω⟩ P_Z`
(`ManyBody.IsLocalVacuumNet.isVacuumScalar`). The ground state energy of `T + Σ_a V_a` is then
```
e₀ + Σ_a ⟨Ω, V_a Ω⟩ - Σ_{a, b} e_a⁻¹ Re ⟨V_a Ω - ⟨Ω, V_a Ω⟩ Ω, V_b Ω⟩
```
up to `8 (c k J)² Σ_a ‖V_a‖` (`ManyBody.IsLocalVacuumNet.abs_lowestEnergy_sub_le_of_energy`). The
statement in terms of commutants needs no tensor product of site spaces, so that it applies to
fermions, whose operators on different sites anticommute.

This file mentions no gauge theory and belongs in QICLean.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, lines 1799–1900 (the projections `P_A` and the local inverse of the
commutator) and `thm:local`, line 1938.

**Scope restriction (nondegenerate local vacuum, second order):** the statement on the ground state
energy has the restrictions of `docs/paper-gaps/bdl11_local_vacuum.tex`.

## Main definitions

* `ManyBody.blockGen` — the generator for terms that create one energy.
* `ManyBody.IsLocalVacuumNet` — a local vacuum with the operators outside every region.

## Main results

* `ManyBody.LocalStep.ofBlocks`, `ManyBody.LocalStep.ofEnergy` — the splitting of the terms.
* `ManyBody.IsLocalVacuumNet.isVacuumScalar` — local operators in the vacuum.
* `ManyBody.IsLocalVacuumNet.abs_lowestEnergy_sub_le_of_energy` — the ground state energy.
-/

open NormedSpace Finset
open scoped InnerProductSpace

namespace ManyBody

/-! ### The splitting by local projections -/

section Blocks

variable {A : Type*} [CStarAlgebra A] {ι : Type*} {δ : A →ₗ.[ℂ] A} {r : ι → ι → Prop}
  {P V Y : ι → A} {v e : ι → ℝ} {c : ℝ}

/-- **The splitting of local terms by local projections**, `V_a = 𝒟_a(V_a) + δ(Y_a - Y_a*)` with
`δ(Y_a) = (1 - P_a) V_a P_a`. Source: arXiv:1105.0675, lines 1840–1880. -/
theorem LocalStep.ofBlocks (hδ : IsSkewSymmetric δ) (hc : 0 ≤ c)
    (hP : ∀ a, IsStarProjection (P a)) (hV : ∀ a, IsSelfAdjoint (V a)) (hv : ∀ a, ‖V a‖ ≤ v a)
    (hY : ∀ a, (Y a, (1 - P a) * V a * P a) ∈ δ.graph)
    (hYP : ∀ a, (1 - P a) * Y a * P a = Y a) (hYn : ∀ a, ‖Y a‖ ≤ c * v a)
    (hYV : ∀ a b, ¬r a b → Commute (Y a) (V b)) (hPY : ∀ a b, ¬r a b → Commute (P b) (Y a))
    (hYY : ∀ a b, ¬r a b → Commute (Y a) (Y b))
    (hYY' : ∀ a b, ¬r a b → Commute (Y a) (star (Y b))) :
    LocalStep δ r V (fun a ↦ diag (P a) (V a)) (fun a ↦ Y a - star (Y a)) v c := by
  have hsub : ∀ a, V a - diag (P a) (V a) = offDiag (P a) (V a) := fun a ↦ by
    rw [sub_eq_iff_eq_add', diag_add_offDiag]
  have hYV' : ∀ a b, ¬r a b → Commute (star (Y a)) (V b) := fun a b hab ↦ by
    simpa only [(hV b).star_eq] using (hYV a b hab).star_star
  have hPY' : ∀ a b, ¬r a b → Commute (P b) (star (Y a)) := fun a b hab ↦ by
    simpa only [(hP b).isSelfAdjoint.star_eq] using (hPY a b hab).star_star
  have hst : ∀ a, P a * star (Y a) * (1 - P a) = star (Y a) := fun a ↦ by
    conv_rhs => rw [← hYP a]
    simp only [star_mul, star_sub, star_one, (hP a).isSelfAdjoint.star_eq, mul_assoc]
  have h1P : ∀ a, (1 - P a) * P a = 0 := fun a ↦ (hP a).one_sub_mul_self
  have hP1 : ∀ a, P a * (1 - P a) = 0 := fun a ↦ (hP a).mul_one_sub_self
  refine ⟨hc, hv, fun a ↦ (_root_.ManyBody.norm_diag_le (hP a) _).trans (hv a), fun a ↦ ?_,
    fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_, fun a b hab ↦ ?_,
    fun a b hab ↦ (hYV a b hab).sub_left (hYV' a b hab),
    fun a b hab ↦ ?_⟩
  · rw [hsub]
    exact (_root_.ManyBody.norm_offDiag_le (hP a) _).trans (hv a)
  · have h1 : P a * (Y a - star (Y a)) * (1 - P a) = -star (Y a) := by
      rw [mul_sub (P a), sub_mul (P a * Y a), hst, ← hYP a]
      simp only [← mul_assoc, hP1, zero_mul, zero_sub]
    have h2 : (1 - P a) * (Y a - star (Y a)) * P a = Y a := by
      rw [mul_sub (1 - P a), sub_mul ((1 - P a) * Y a), hYP, ← hst a]
      simp only [← mul_assoc, h1P, zero_mul, sub_zero]
    have h3 : offDiag (P a) (Y a - star (Y a)) = Y a - star (Y a) := by
      rw [offDiag, h1, h2]
      abel
    rw [← h3, norm_offDiag (hP a), h1, h2, norm_neg, norm_star, max_self]
    exact hYn a
  · rw [star_sub, star_star, neg_sub]
  · have h1 := δ.graph.sub_mem (hY a) (hδ (hY a))
    rw [Prod.mk_sub_mk, sub_neg_eq_add] at h1
    convert h1 using 2
    rw [hsub, offDiag, star_mul, star_mul, star_sub, star_one, (hP a).isSelfAdjoint.star_eq,
      (hV a).star_eq, mul_assoc (P a), add_comm]
  · have h1 : Commute (star (Y a)) (star (Y b)) := (hYY a b hab).star_star
    have h2 : Commute (star (Y a)) (Y b) := by simpa using (hYY' a b hab).star_star
    exact ((hYY a b hab).sub_right (hYY' a b hab)).sub_left (h2.sub_right h1)
  · have h1 : Commute (Y a - star (Y a)) (P b) :=
      ((hPY a b hab).symm.sub_left (hPY' a b hab).symm)
    have h2 : Commute (Y a - star (Y a)) (V b) := (hYV a b hab).sub_left (hYV' a b hab)
    have h3 : Commute (Y a - star (Y a)) (1 - P b) := (Commute.one_right _).sub_right h1
    exact ((h1.mul_right h2).mul_right h1).add_right ((h3.mul_right h2).mul_right h3)

/-- The generator `e⁻¹ ((1 - p) x p - p x* (1 - p))` for a term `x` that creates the energy `e` from
the range of the projection `p`. -/
noncomputable def blockGen (p x : A) (e : ℝ) : A :=
  ((e⁻¹ : ℝ) : ℂ) • ((1 - p) * x * p) - star (((e⁻¹ : ℝ) : ℂ) • ((1 - p) * x * p))

theorem star_smul_block {p x : A} (hp : IsStarProjection p) (hx : IsSelfAdjoint x) (e : ℝ) :
    star (((e⁻¹ : ℝ) : ℂ) • ((1 - p) * x * p)) = ((e⁻¹ : ℝ) : ℂ) • (p * x * (1 - p)) := by
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, star_mul, star_mul, star_sub, star_one,
    hp.isSelfAdjoint.star_eq, hx.star_eq, mul_assoc]

/-- Operators that commute with the projection and the term commute with the blocks. -/
private theorem commute_smul_block {p x y : A} (e : ℂ) (hp : Commute y p) (hx : Commute y x) :
    Commute y (e • ((1 - p) * x * p)) ∧ Commute y (e • (p * x * (1 - p))) :=
  have h := (Commute.one_right y).sub_right hp
  ⟨((h.mul_right hx).mul_right hp).smul_right _, ((hp.mul_right hx).mul_right h).smul_right _⟩

theorem commute_blockGen {p x y : A} (hp : IsStarProjection p) (hx : IsSelfAdjoint x) (e : ℝ)
    (h : Commute y p) (h' : Commute y x) : Commute y (blockGen p x e) := by
  rw [blockGen, star_smul_block hp hx]
  exact (commute_smul_block _ h h').1.sub_right (commute_smul_block _ h h').2

theorem commute_diag_of_commute {p x y : A} (h : Commute y p) (h' : Commute y x) :
    Commute y (diag p x) :=
  have h2 := (Commute.one_right y).sub_right h
  ((h.mul_right h').mul_right h).add_right ((h2.mul_right h').mul_right h2)

/-- **The splitting of terms that create one energy**:
`δ((1 - P_a) V_a P_a) = e_a (1 - P_a) V_a P_a` with `c⁻¹ ≤ e_a`. -/
theorem LocalStep.ofEnergy (hδ : IsSkewSymmetric δ) (hc : 0 < c)
    (hP : ∀ a, IsStarProjection (P a)) (hV : ∀ a, IsSelfAdjoint (V a)) (hv : ∀ a, ‖V a‖ ≤ v a)
    (he : ∀ a, c⁻¹ ≤ e a)
    (hY : ∀ a, ((1 - P a) * V a * P a, (e a : ℂ) • ((1 - P a) * V a * P a)) ∈ δ.graph)
    (hVV : ∀ a b, ¬r a b → Commute (V a) (V b)) (hPV : ∀ a b, ¬r a b → Commute (P a) (V b))
    (hVP : ∀ a b, ¬r a b → Commute (V a) (P b)) (hPP : ∀ a b, ¬r a b → Commute (P a) (P b)) :
    LocalStep δ r V (fun a ↦ diag (P a) (V a)) (fun a ↦ blockGen (P a) (V a) (e a)) v c := by
  have he0 : ∀ a, 0 < e a := fun a ↦ (inv_pos.mpr hc).trans_le (he a)
  have h1 : ∀ a b, ¬r a b → ∀ u : ℂ, Commute (P b) (u • ((1 - P a) * V a * P a)) ∧
      Commute (V b) (u • ((1 - P a) * V a * P a)) := fun a b hab u ↦
    ⟨(commute_smul_block u (hPP a b hab).symm (hVP a b hab).symm).1,
      (commute_smul_block u (hPV a b hab).symm (hVV a b hab).symm).1⟩
  refine .ofBlocks hδ hc.le hP hV hv (fun a ↦ ?_) (fun a ↦ ?_) (fun a ↦ ?_)
    (fun a b hab ↦ (h1 a b hab _).2.symm) (fun a b hab ↦ (h1 a b hab _).1)
    (fun a b hab ↦ (commute_smul_block _ (h1 a b hab _).1.symm (h1 a b hab _).2.symm).1)
    fun a b hab ↦ ?_
  · have h1 := δ.graph.smul_mem (((e a)⁻¹ : ℝ) : ℂ) (hY a)
    rwa [Prod.smul_mk, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (he0 a).ne',
      Complex.ofReal_one, one_smul] at h1
  · rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    have h1 := (hP a).one_sub.isIdempotentElem.eq
    have h2 := (hP a).isIdempotentElem.eq
    calc _ = ((1 - P a) * (1 - P a)) * V a * (P a * P a) := by noncomm_ring
      _ = _ := by rw [h1, h2]
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr (he0 a)).le]
    refine mul_le_mul (inv_le_of_inv_le₀ hc (he a)) ?_ (norm_nonneg _) hc.le
    refine le_trans ?_ (hv a)
    refine (norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hP a).norm_le).trans ?_)
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hP a).one_sub.norm_le)
  · rw [star_smul_block (hP b) (hV b)]
    exact (commute_smul_block _ (h1 a b hab _).1.symm (h1 a b hab _).2.symm).2

end Blocks

/-! ### The energy to second order -/

section SecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {Ω : E}
  {ι : Type*} [Fintype ι] {V D S : ι → E →L[ℂ] E} {u : ι → ℝ}

omit [CompleteSpace E] in
theorem IsVacuumScalar.apply_vacuum {P Y : E →L[ℂ] E} (h : IsVacuumScalar P Ω Y) (hΩ : P Ω = Ω) :
    P (Y Ω) = ⟪Ω, Y Ω⟫_ℂ • Ω := by
  have h1 := congrArg (fun A : E →L[ℂ] E ↦ A Ω) h
  change P (Y (P Ω)) = ⟪Ω, Y Ω⟫_ℂ • P Ω at h1
  rwa [hΩ] at h1

omit [CompleteSpace E] in
/-- The kept part has the vacuum as an eigenvector. -/
theorem diag_apply_vacuum {P Y : E →L[ℂ] E} (hΩ : P Ω = Ω) (h : IsVacuumScalar P Ω Y) :
    diag P Y Ω = ⟪Ω, Y Ω⟫_ℂ • Ω := by
  change P (Y (P Ω)) + (1 - P) (Y (Ω - P Ω)) = _
  rw [hΩ, sub_self, map_zero, map_zero, add_zero, h.apply_vacuum hΩ]

/-- The generator creates `e⁻¹ (Y Ω - ⟨Ω, Y Ω⟩ Ω)` from the vacuum. -/
theorem blockGen_apply_vacuum {P Y : E →L[ℂ] E} (hP : IsStarProjection P) (hY : IsSelfAdjoint Y)
    (e : ℝ) (hΩ : P Ω = Ω) (h : IsVacuumScalar P Ω Y) :
    blockGen P Y e Ω = ((e⁻¹ : ℝ) : ℂ) • (Y Ω - ⟪Ω, Y Ω⟫_ℂ • Ω) := by
  rw [blockGen, star_smul_block hP hY]
  change ((e⁻¹ : ℝ) : ℂ) • (Y (P Ω) - P (Y (P Ω))) - ((e⁻¹ : ℝ) : ℂ) • P (Y (Ω - P Ω)) = _
  rw [hΩ, sub_self, map_zero, map_zero, smul_zero, sub_zero, h.apply_vacuum hΩ]

/-- **The energy to second order** if the kept parts have the vacuum as an eigenvector and the
generators create from the vacuum `u_a (V_a Ω - ⟨Ω, V_a Ω⟩ Ω)`. -/
theorem secondOrderEnergy_eq (hΩ : ‖Ω‖ = 1) (e₀ : ℝ) (hV : ∀ a, IsSelfAdjoint (V a))
    (hD : ∀ a, IsSelfAdjoint (D a)) (hS : ∀ a, star (S a) = -S a)
    (hDΩ : ∀ a, D a Ω = ⟪Ω, V a Ω⟫_ℂ • Ω)
    (hSΩ : ∀ a, S a Ω = (u a : ℂ) • (V a Ω - ⟪Ω, V a Ω⟫_ℂ • Ω)) :
    IsLocalVacuum.secondOrderEnergy Ω e₀ V D S = e₀ + ∑ a, (⟪Ω, V a Ω⟫_ℂ).re -
      ∑ a, ∑ b, u a * (⟪V a Ω - ⟪Ω, V a Ω⟫_ℂ • Ω, V b Ω⟫_ℂ).re := by
  have hΩΩ : ⟪Ω, Ω⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hΩ]
    simp
  have hreal : ∀ a, (starRingEnd ℂ) ⟪Ω, V a Ω⟫_ℂ = ⟪Ω, V a Ω⟫_ℂ := fun a ↦ by
    rw [inner_conj_symm]
    exact (hV a).isSymmetric Ω Ω
  have hXΩ : ∀ a b, (⟪Ω, LocalStep.secondTerm V D S (a, b) Ω⟫_ℂ).re =
      -(u a * (⟪V a Ω - ⟪Ω, V a Ω⟫_ℂ • Ω, V b Ω⟫_ℂ).re) := fun a b ↦ by
    have hSs : ∀ x, ⟪Ω, S a x⟫_ℂ = -⟪S a Ω, x⟫_ℂ := fun x ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        hS, neg_apply, inner_neg_left]
    have h0 : ⟪S a Ω, Ω⟫_ℂ = 0 := by
      rw [hSΩ, inner_smul_left, inner_sub_left, inner_smul_left, hΩΩ, mul_one, hreal]
      have : ⟪V a Ω, Ω⟫_ℂ = ⟪Ω, V a Ω⟫_ℂ := (hV a).isSymmetric Ω Ω
      rw [this, sub_self, mul_zero]
    have h1 : ⟪Ω, V b (S a Ω)⟫_ℂ = ⟪V b Ω, S a Ω⟫_ℂ := ((hV b).isSymmetric Ω _).symm
    have h2 : ⟪Ω, D b (S a Ω)⟫_ℂ = ⟪D b Ω, S a Ω⟫_ℂ := ((hD b).isSymmetric Ω _).symm
    have h3 : ⟪Ω, S a Ω⟫_ℂ = 0 := by rw [hSs, h0, neg_zero]
    have h4 : LocalStep.secondTerm V D S (a, b) Ω =
        (2⁻¹ : ℝ) • (S a (V b Ω + D b Ω) - (V b (S a Ω) + D b (S a Ω))) := rfl
    rw [h4, ← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul, inner_sub_right,
      inner_add_right, h1, h2, map_add, inner_add_right, hSs, hSs, hDΩ, inner_smul_right, h0,
      inner_smul_left, h3, mul_zero, mul_zero, neg_zero, add_zero, add_zero, Complex.sub_re,
      Complex.neg_re, show (⟪V b Ω, S a Ω⟫_ℂ).re = (⟪S a Ω, V b Ω⟫_ℂ).re from
        inner_re_symm (𝕜 := ℂ) _ _, hSΩ, inner_smul_left, Complex.conj_ofReal,
      Complex.re_ofReal_mul]
    ring
  rw [IsLocalVacuum.secondOrderEnergy, Fintype.sum_prod_type]
  simp only [hXΩ, hDΩ, inner_smul_right, hΩΩ, mul_one, sum_neg_distrib]
  ring

end SecondOrder

/-! ### Operators outside a region -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {Λ : Type*} [Fintype Λ]

/-- **A local vacuum with the operators outside every region**: `𝒞 Z` is a set of operators that act
outside the region `Z`; they commute with the projection `P_Z` onto the vacuum of `Z`, contain the
projections `P_W` for `W` disjoint from `Z`, and create from the vacuum `Ω` a dense set of
combinations of the states that are in the vacuum on `Z`. The vacuum is the only state that is in
the vacuum on every site. In a tensor product of site spaces `𝒞 Z` can be all operators on the
complement of `Z`. -/
structure IsLocalVacuumNet (T : E →ₗ.[ℂ] E) (P : Finset Λ → E →L[ℂ] E) (Ω : E) (e₀ Δ : ℝ)
    (𝒞 : Finset Λ → Set (E →L[ℂ] E)) : Prop extends IsLocalVacuum T P Ω e₀ Δ where
  /-- The operators outside a region are outside every smaller one. -/
  anti {Z Z'} : Z ⊆ Z' → 𝒞 Z' ⊆ 𝒞 Z
  /-- The projection onto the vacuum of `Z` acts in `Z`. -/
  commute_proj Z : ∀ C ∈ 𝒞 Z, Commute C (P Z)
  /-- The projections for the regions outside `Z` act outside `Z`. -/
  proj_mem {Z W} : Disjoint Z W → P W ∈ 𝒞 Z
  /-- The vacuum of a region is the vacuum of its sites. -/
  proj_mul {Z l} : l ∈ Z → P {l} * P Z = P Z
  /-- There is one vacuum. -/
  mem_span x : (∀ l, P {l} x = x) → x ∈ Submodule.span ℂ {Ω}
  /-- The operators outside `Z` create all states that are in the vacuum on `Z`. -/
  dense Z x : P Z x = x → x ∈ (Submodule.span ℂ
    {y | ∃ C ∈ Submonoid.closure (𝒞 Z), C Ω = y}).topologicalClosure

namespace IsLocalVacuumNet

variable {T : E →ₗ.[ℂ] E} {P : Finset Λ → E →L[ℂ] E} {Ω : E} {e₀ Δ : ℝ}
  {𝒞 : Finset Λ → Set (E →L[ℂ] E)} (hv : IsLocalVacuumNet T P Ω e₀ Δ 𝒞)
include hv

/-- **Local operators in the vacuum**: if `Y` commutes with the operators outside `Z`, then
`P_Z Y P_Z = ⟨Ω, Y Ω⟩ P_Z`. -/
theorem isVacuumScalar (hΔ : 0 < Δ) {Z : Finset Λ} {Y : E →L[ℂ] E}
    (hY : ∀ C ∈ 𝒞 Z, Commute C Y) : IsVacuumScalar (P Z) Ω Y := by
  classical
  have hΩ := hv.apply_vacuum hΔ
  have hPZ := hv.isStarProjection Z
  -- the vacuum
  have h1 : P Z (Y Ω) = ⟪Ω, Y Ω⟫_ℂ • Ω := by
    have h2 : P Z (Y Ω) ∈ Submodule.span ℂ {Ω} := hv.mem_span _ fun l ↦ by
      by_cases hl : l ∈ Z
      · exact congrArg (fun A : E →L[ℂ] E ↦ A (Y Ω)) (hv.proj_mul hl)
      · have hm := hv.proj_mem (Finset.disjoint_singleton_right.mpr hl)
        have h3 : P {l} (P Z (Y Ω)) = P Z (P {l} (Y Ω)) :=
          congrArg (fun A : E →L[ℂ] E ↦ A (Y Ω)) (hv.commute_proj Z _ hm).eq
        have h4 : P {l} (Y Ω) = Y (P {l} Ω) :=
          congrArg (fun A : E →L[ℂ] E ↦ A Ω) (hY _ hm).eq
        rw [h3, h4, hΩ]
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h2
    have h3 : ⟪Ω, P Z (Y Ω)⟫_ℂ = ⟪Ω, Y Ω⟫_ℂ := by
      have h4 : ⟪P Z Ω, Y Ω⟫_ℂ = ⟪Ω, P Z (Y Ω)⟫_ℂ := hPZ.isSelfAdjoint.isSymmetric Ω (Y Ω)
      rw [← h4, hΩ]
    rw [← ha, inner_smul_right, inner_self_eq_norm_sq_to_K, hv.norm_vacuum] at h3
    rw [← ha, ← h3]
    simp
  -- the states that are in the vacuum on `Z`
  have h2 : ∀ x, P Z x = x → P Z (Y x) = ⟪Ω, Y Ω⟫_ℂ • x := fun x hx ↦ by
    have h3 : IsClosed {x : E | P Z (Y x) = ⟪Ω, Y Ω⟫_ℂ • x} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    refine closure_minimal ?_ h3 (hv.dense Z x hx)
    refine fun y hy ↦ Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨C, hC, rfl⟩
      have h4 : Commute C (P Z * Y) := by
        have h5 : Submonoid.closure (𝒞 Z) ≤ Submonoid.centralizer {P Z * Y} := by
          rw [Submonoid.closure_le]
          rintro C hC _ rfl
          exact ((hv.commute_proj Z C hC).mul_right (hY C hC)).symm
        exact (h5 hC _ rfl).symm
      have h5 : P Z (Y (C Ω)) = C (P Z (Y Ω)) :=
        congrArg (fun A : E →L[ℂ] E ↦ A Ω) h4.eq.symm
      change P Z (Y (C Ω)) = _
      rw [h5, h1, map_smul]
    · simp
    · intro y z _ _ hy hz
      change P Z (Y (y + z)) = _
      rw [map_add, map_add, hy, hz, smul_add]
    · intro a y _ hy
      change P Z (Y (a • y)) = _
      rw [map_smul, map_smul, hy, smul_comm]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  exact h2 (P Z x) (congrArg (fun A : E →L[ℂ] E ↦ A x) hPZ.isIdempotentElem)

variable [DecidableEq Λ] {ι : Type*} [Fintype ι] {supp : ι → Finset Λ} {V : ι → E →L[ℂ] E}
  {v e : ι → ℝ} {c J : ℝ} {k : ℕ}

/-- **The ground state energy of local terms that create one energy.** Let `T` be self-adjoint with
a local vacuum `Ω` of energy `e₀` and the energy `Δ` for every excited site, and let `V_a` be
self-adjoint terms with `‖V_a‖ ≤ v_a` that act in regions of at most `k` sites, with
`Σ_{a ∋ l} v_a ≤ J` for every site `l`, such that terms in disjoint regions commute. Suppose that
`V_a` creates from states that are in the vacuum on its region states of the energy `e_a ≥ c⁻¹`. If
`8 J ≤ Δ` and `4 c k J ≤ 1`, the lowest energy of `T + Σ_a V_a` is
`e₀ + Σ_a ⟨Ω, V_a Ω⟩ - Σ_{a, b} e_a⁻¹ Re ⟨V_a Ω - ⟨Ω, V_a Ω⟩ Ω, V_b Ω⟩` up to
`8 (c k J)² Σ_a v_a`. Source: arXiv:1105.0675, `thm:local`, line 1938. -/
theorem abs_lowestEnergy_sub_le_of_energy (hT : IsSelfAdjoint T) (hΔ : 0 < Δ)
    (hV : ∀ a, IsSelfAdjoint (V a)) (hvV : ∀ a, ‖V a‖ ≤ v a)
    (hloc : ∀ a, ∀ C ∈ 𝒞 (supp a), Commute C (V a))
    (hVV : ∀ a b, Disjoint (supp a) (supp b) → Commute (V a) (V b)) (hc : 0 < c)
    (he : ∀ a, c⁻¹ ≤ e a)
    (hE : ∀ a, ((1 - P (supp a)) * V a * P (supp a),
      (e a : ℂ) • ((1 - P (supp a)) * V a * P (supp a))) ∈ (operatorDerivation T).graph)
    (hk : ∀ a, #(supp a) ≤ k) (hJ0 : 0 ≤ J) (hJ : ∀ l, ∑ a with l ∈ supp a, v a ≤ J)
    (hJΔ : 8 * J ≤ Δ) (hcJ : 4 * (c * (k * J)) ≤ 1) :
    |lowestEnergy (((∑ a, V a : E →L[ℂ] E) : E →ₗ[ℂ] E) +ᵥ T) -
        (e₀ + ∑ a, (⟪Ω, V a Ω⟫_ℂ).re -
          ∑ a, ∑ b, (e a)⁻¹ * (⟪V a Ω - ⟪Ω, V a Ω⟫_ℂ • Ω, V b Ω⟫_ℂ).re)| ≤
      8 * (c * (k * J)) ^ 2 * ∑ a, v a := by
  have hPs := fun a ↦ hv.isStarProjection (supp a)
  have hPC : ∀ a b, Disjoint (supp a) (supp b) → P (supp b) ∈ 𝒞 (supp a) := fun a b hab ↦
    hv.proj_mem hab
  have h := LocalStep.ofEnergy (r := fun a b ↦ ¬Disjoint (supp a) (supp b))
    (P := fun a ↦ P (supp a)) (V := V) (e := e) (v := v)
    (isSkewSymmetric_operatorDerivation hT) hc hPs hV hvV he hE
    (fun a b hab ↦ hVV a b (not_not.mp hab))
    (fun a b hab ↦ hloc b _ (hPC b a (not_not.mp hab).symm))
    (fun a b hab ↦ (hloc a _ (hPC a b (not_not.mp hab))).symm)
    (fun a b hab ↦ hv.commute_proj _ _ (hPC b a (not_not.mp hab).symm))
  have hDs : ∀ a, IsSelfAdjoint (diag (P (supp a)) (V a)) := fun a ↦ by
    rw [IsSelfAdjoint, star_diag (hPs a).isSelfAdjoint, (hV a).star_eq]
  -- the kept parts and the generators act in the region of the term
  have hD𝒞 : ∀ a, ∀ C ∈ 𝒞 (supp a), Commute C (diag (P (supp a)) (V a)) := fun a C hC ↦
    commute_diag_of_commute (hv.commute_proj _ C hC) (hloc a C hC)
  have key := hv.toIsLocalVacuum.abs_lowestEnergy_sub_le h hV hDs
    (fun a ↦ commute_diag (hPs a).isIdempotentElem (V a))
    (fun a ↦ hv.isVacuumScalar hΔ (hD𝒞 a))
    (fun a b _ ↦ hv.isVacuumScalar hΔ fun C hC ↦
      have ha := hv.anti subset_union_left hC
      have hb := hv.anti subset_union_right hC
      have h1 := (hloc b C hb).add_right (hD𝒞 b C hb)
      have h2 := commute_blockGen (hPs a) (hV a) (e a) (hv.commute_proj _ C ha) (hloc a C ha)
      ((h2.mul_right h1).sub_right (h1.mul_right h2)).smul_right _) hk hJ0 hJ hT hJΔ hcJ
  have hΩ := hv.apply_vacuum hΔ
  rwa [secondOrderEnergy_eq hv.norm_vacuum e₀ hV hDs h.star_gen
    (fun a ↦ diag_apply_vacuum (hΩ _) (hv.isVacuumScalar hΔ (hloc a)))
    (fun a ↦ blockGen_apply_vacuum (hPs a) (hV a) (e a) (hΩ _)
      (hv.isVacuumScalar hΔ (hloc a)))] at key

end IsLocalVacuumNet

end ManyBody
