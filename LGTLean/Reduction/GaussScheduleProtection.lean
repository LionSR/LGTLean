/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.UnitaryGauge
import LGTLean.Net.ProductFormula.LocalGroupProtection
import LGTLean.Reduction.GaussPenaltyLattice
import LGTLean.Rep.GaussProjectorNet

/-!
# Gauge transformations between the steps of a digital simulation, for a finite group

Let `H = Σ_i D_i + Σ_j W_j` with gauge-invariant terms `D_i`, and terms `W_j` that break the gauge
invariance and are localized in sets `T_j` of vertices. The gauge group is a finite group `G`,
abelian or not, that acts by unitaries. Between the steps of a product formula, of length `τ`, act
gauge transformations `Θ_{g_{n+1} g_n⁻¹}`, whose values at a vertex depend only on its colour, for a
colouring of the vertices with finitely many colours. If the vertices of every `T_j` have different
colours, one sequence `g_n` of the period `L = |G|^{#colours}` has the following property: after `N`
steps, `T = N τ`,
```
‖W† P_v W - P_v‖ ≤ 2 τ w ((L + 2 γ) + 6 r J T γ (L + 3 γ))
```
at every vertex `v`, where `P_v` is the projection on the states that are invariant at `v`, `w`
bounds the sum of the `‖W_j‖` with `v ∈ T_j`, `r` the number of vertices of a `T_j`, `J` the sum of
the norms of all terms at a vertex, and `γ` the total length of the exponentials of a group of terms
in a step, `γ = 1` for the first-order formula
(`LGT.GaugeSystem.exists_protecting_schedule`). For a Kogut–Susskind Hamiltonian `J = J(0)` is the
strength of `LGT.GaugeSystem.KogutSusskind.TermBounds`
(`LGT.GaugeSystem.KogutSusskind.exists_protecting_schedule`).

* The number of vertices does not enter, nor does the error of the product formula.
* The transformations are products of transformations at the vertices, by elements of the group. The
  commuting projections `P_v` allow for one repeated unitary and an exponentially long time
  (`LGT.GaugeSystem.KogutSusskind.exists_rotation_protection`), but that unitary is not a gauge
  transformation. The bound here is linear in `T`, and small if `τ ≪ 1 / (r J w L T)`.
* The terms are bounded. The link spaces of a finite group have finite dimension, but the algebra
  may be any C*-algebra.

Source: Tran, Su, Carney and Taylor, arXiv:2006.16248, `main-arxiv.tex`, lines 247–315 and 722–850,
use products of gauge transformations between the steps, and study the local symmetries numerically,
for `U(1)`. The statement is not in the source.

## Main results

* `LGT.GaugeSystem.exists_protecting_schedule`.
* `LGT.GaugeSystem.KogutSusskind.exists_protecting_schedule`.
-/

open Finset NormedSpace
open scoped NNReal

namespace LGT

open ManyBody ProductFormula

namespace GaugeSystem

variable {G : Type*} [Group G] [Fintype G] [Invertible (Fintype.card G : ℂ)] {n : Type*}
  [Fintype n] [DecidableEq n] {V E : Type*} [LinearOrder V] [Fintype V] [Fintype E]
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [CStarAlgebra 𝒜] {S : GaugeSystem Λ D AL AM 𝒜} (hU : S.IsUnitaryAction)
  {τ : ∀ v, AM v} (hτ : ∀ v, τ v * τ v = 1) (hτi : ∀ v, τ v ∈ (S.matter v).invariants)
include hU

theorem IsUnitaryAction.norm_gaussProjector_le (v : V) : ‖S.gaussProjector v‖ ≤ 1 :=
  IsStarProjection.norm_le _ ⟨S.isIdempotentElem_gaussProjector v,
    S.isSelfAdjoint_gaussProjector fun g ↦ by rw [hU.star_gauge, ← Pi.mulSingle_inv]⟩

include hτ hτi

omit [Fintype G] [Invertible (Fintype.card G : ℂ)] [Fintype V] [Fintype E] hU hτ hτi in
/-- The terms that meet a set of vertices have at most the sum of the strengths at its vertices. -/
private theorem sum_meeting_le {ι : Type*} [Fintype ι] (Z : ι → Finset V) {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (s : Finset V) :
    ∑ i with ¬Disjoint (Z i) s, f i ≤ ∑ x ∈ s, ∑ i with x ∈ Z i, f i := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun i _ ↦ ?_
  have h0 : ∀ x ∈ s, 0 ≤ if x ∈ Z i then f i else 0 := fun x _ ↦ by
    split_ifs; exacts [hf i, le_rfl]
  by_cases h : Disjoint (Z i) s
  · rw [ite_eq_right (not_not.2 h)]
    exact sum_nonneg h0
  · rw [ite_eq_left h]
    obtain ⟨x, hx, hxs⟩ := not_disjoint_iff.1 h
    exact (ite_eq_left hx).symm.le.trans
      (single_le_sum (f := fun x ↦ if x ∈ Z i then f i else 0) h0 hxs)

/-- **Gauge transformations of a finite group between the steps protect the gauge invariance at
every vertex.** Let the finite group `G`, abelian or not, act by unitaries, and let `c` colour the
vertices. There is a sequence `g_n` of gauge transformations that depend on the colour only, with
`g_0 = 1` and the period `L = |G|^{#colours}`, with the following property. Let the `D_i` be gauge
invariant and localized in `Y_i`, let `W_j` be localized in `T_j`, whose vertices, at most `r` of
them, have different colours, let the norms of the terms at every vertex have a sum of at most `J`,
and those of the `W_j` at `v` a sum of at most `w`. Let `𝒮` be the step, of length `t`, of a product
formula over a grouping of the terms into self-adjoint sums, with weights
`Σ_{k_i = k} a_i = 1`, `Σ_{k_i = k} |a_i| ≤ γ`. With
`𝒞 = Θ_{g_N g_{N-1}⁻¹} 𝒮 ⋯ Θ_{g_1 g_0⁻¹} 𝒮`
`‖𝒞† P_v 𝒞 - P_v‖ ≤ 2 t w ((L + 2 γ) + 6 r J N t γ (L + 3 γ))`. -/
theorem exists_protecting_schedule {χ : Type*} [Fintype χ] (c : V → χ) :
    ∃ g : ℕ → V → G, g 0 = 1 ∧ (∀ n, g (n + Fintype.card G ^ Fintype.card χ) = g n) ∧
      (∀ n u v, c u = c v → g n u = g n v) ∧
      ∀ {δ ι κ : Type*} [Fintype δ] [Fintype ι] [DecidableEq κ] {X : δ → 𝒜} {W : ι → 𝒜}
        {Y : δ → Finset V} {T : ι → Finset V}, (∀ g i, Commute (S.gauge g : 𝒜) (X i)) →
        (∀ i, X i ∈ (S.vertexNet hτ (S.isGaussLaw_one_sub_gaussProjector hτi)).region (Y i)) →
        (∀ j, W j ∈ (S.vertexNet hτ (S.isGaussLaw_one_sub_gaussProjector hτi)).region (T j)) →
        (∀ j, Set.InjOn c (T j)) → ∀ {r : ℕ} {J w : ℝ}, (∀ j, #(T j) ≤ r) →
        (∀ x, ∑ i with x ∈ Y i, ‖X i‖ + ∑ j with x ∈ T j, ‖W j‖ ≤ J) →
        ∀ {v : V}, ∑ j with v ∈ T j, ‖W j‖ ≤ w → ∀ (gX : δ → κ) (gW : ι → κ),
        (∀ k, IsSelfAdjoint (∑ i with gX i = k, X i + ∑ j with gW j = k, W j)) →
        ∀ {l : List (ℝ × κ)}, (∀ k, (l.map fun x ↦ if x.2 = k then x.1 else 0).sum = 1) →
        ∀ {γ : ℝ}, 0 ≤ γ → (∀ k, weight l k ≤ γ) → ∀ {t : ℝ}, 0 ≤ t → ∀ {𝒮 : unitary 𝒜},
        (𝒮 : 𝒜) = productFormula (fun k ↦ (-Complex.I) •
          (∑ i with gX i = k, X i + ∑ j with gW j = k, W j)) l t → ∀ N : ℕ,
        ‖conjIsometry (stepProd (fun n ↦ hU.gaugeUnitary (g (n + 1) * (g n)⁻¹) * 𝒮) N)
            (S.gaussProjector v) - S.gaussProjector v‖ ≤
          2 * t * w * (((Fintype.card G ^ Fintype.card χ : ℕ) + 2 * γ) +
            6 * r * J * (N * t) * (γ * ((Fintype.card G ^ Fintype.card χ : ℕ) + 3 * γ))) := by
  classical
  obtain ⟨g, hg0, hgp, hgc, key⟩ := ManyBody.exists_protecting_schedule hU.gaugeUnitary c
  refine ⟨g, hg0, hgp, hgc, ?_⟩
  intro δ ι κ _ _ _ X W Y T hX hXY hWT hinj r J w hr hJ v hw gX gW hsa l hl γ hγ0 hγ t ht 𝒮 h𝒮 N
  set 𝔄 := S.vertexNet hτ (S.isGaussLaw_one_sub_gaussProjector hτi) with h𝔄
  have h1 := key (D := X) (T := W) (Z := T) (v := v) (O := S.gaussProjector v) hX
    (fun j g hg ↦ commute_gauge_of_mem_vertexNet hτ hτi (S.isGaussLaw_one_sub_gaussProjector hτi)
      (fun v ↦ (Commute.one_right _).sub_right (S.commute_gauge_gaussProjector g v)) hg (hWT j))
    hinj (fun i j hij ↦ 𝔄.commute_of_disjoint hij (hWT i) (hWT j))
    (fun g ↦ S.commute_gauge_gaussProjector g v)
    (fun X hX ↦ S.commute_gaussProjector_of_forall_commute hX) (t₀ := {j | v ∈ T j})
    (fun j hj ↦ (mem_filter.1 hj).2) (fun j hj ↦ by
      have hv : v ∉ T j := fun hv ↦ hj (mem_filter.2 ⟨mem_univ _, hv⟩)
      have h2 := 𝔄.commute_of_disjoint (disjoint_singleton_right.2 hv) (hWT j)
        (gaussLaw_mem_vertexNet hτ (S.isGaussLaw_one_sub_gaussProjector hτi) v)
      have h3 := (Commute.one_right (W j)).sub_right h2
      rwa [sub_sub_cancel] at h3)
    gX gW hsa hl hγ0 hγ ht h𝒮 N
  refine h1.trans ?_
  have hw0 : 0 ≤ w := (sum_nonneg fun j _ ↦ norm_nonneg (W j)).trans hw
  have hP := hU.norm_gaussProjector_le v
  have hterm : ∀ j, ∑ i, ‖⁅X i, W j⁆‖ + 6 * ∑ i with ¬Disjoint (T i) (T j), ‖W i‖ * ‖W j‖ ≤
      6 * r * J * ‖W j‖ := by
    intro j
    have h2 : ∑ i, ‖⁅X i, W j⁆‖ ≤ (∑ i with ¬Disjoint (Y i) (T j), ‖X i‖) * (2 * ‖W j‖) := by
      rw [sum_filter, sum_mul]
      refine sum_le_sum fun i _ ↦ ?_
      by_cases h : Disjoint (Y i) (T j)
      · rw [Ring.lie_def, sub_eq_zero.2 (𝔄.commute_of_disjoint h (hXY i) (hWT j)).eq]
        simp [h]
      · rw [Ring.lie_def, ite_eq_left h]
        refine (norm_sub_le _ _).trans ?_
        linarith [norm_mul_le (X i) (W j), norm_mul_le (W j) (X i), mul_comm ‖W j‖ ‖X i‖]
    have h3 : ∑ i with ¬Disjoint (Y i) (T j), ‖X i‖ + ∑ i with ¬Disjoint (T i) (T j), ‖W i‖ ≤
        r * J := by
      have hJ0 : ∀ x ∈ T j, 0 ≤ J := fun x _ ↦ (add_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)
        (sum_nonneg fun _ _ ↦ norm_nonneg _)).trans (hJ x)
      refine (add_le_add (sum_meeting_le Y (fun _ ↦ norm_nonneg _) _)
        (sum_meeting_le T (fun _ ↦ norm_nonneg _) _)).trans ?_
      rw [← sum_add_distrib]
      refine (sum_le_card_nsmul _ _ J fun x _ ↦ hJ x).trans ?_
      rw [nsmul_eq_mul]
      rcases (T j).eq_empty_or_nonempty with h | ⟨x, hx⟩
      · have : 0 ≤ J := (add_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)
          (sum_nonneg fun _ _ ↦ norm_nonneg _)).trans (hJ v)
        rw [h, card_empty, Nat.cast_zero, zero_mul]
        positivity
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr j) (hJ0 x hx)
    rw [← sum_mul]
    have h4 : 0 ≤ ∑ i with ¬Disjoint (Y i) (T j), ‖X i‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
    have h5 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (W j))
    nlinarith [mul_nonneg h4 (norm_nonneg (W j))]
  have hJ0 : 0 ≤ J := (add_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)
    (sum_nonneg fun _ _ ↦ norm_nonneg _)).trans (hJ v)
  have hsum : ∑ j with v ∈ T j, (∑ i, ‖⁅X i, W j⁆‖ +
      6 * ∑ i with ¬Disjoint (T i) (T j), ‖W i‖ * ‖W j‖) ≤ 6 * r * J * w := by
    refine (sum_le_sum fun j _ ↦ hterm j).trans ?_
    rw [← mul_sum]
    gcongr
  set P : ℝ := ((Fintype.card G ^ Fintype.card χ : ℕ) : ℝ) with hPdef
  have hP0 : 0 ≤ P := Nat.cast_nonneg _
  calc _ ≤ 2 * 1 * t * ((P + 2 * γ) * w + N * t * (γ * (P + 3 * γ) * (6 * r * J * w))) := by
        gcongr
    _ = _ := by ring

namespace KogutSusskind

variable {P H : Type*} [Fintype P] [Fintype H] {K : S.KogutSusskind P H}

omit hτi in
/-- **Gauge transformations between the steps, for a Kogut–Susskind Hamiltonian of a finite group**,
abelian or not, with fermions or any other matter with string elements `τ_v`, on any lattice. The
sequence is that of `LGT.GaugeSystem.exists_protecting_schedule`. Let the perturbation `Σ_j W_j`
have at most `b` terms at a vertex, of norm at most `δ`, localized in sets `T_j` of at most `r`
vertices of different colours, and let `J(0)` be the strength of the Hamiltonian at a vertex. With
the period `L = |G|^{#colours}` and `N` steps of length `t`
`‖𝒞† P_v 𝒞 - P_v‖ ≤ 2 t b δ ((L + 2 γ) + 6 r J(0) N t γ (L + 3 γ))`. -/
theorem exists_protecting_schedule (hJW : ∀ v, (S.matter v).IsJWString (τ v)) {χ : Type*}
    [Fintype χ] (c : V → χ) :
    ∃ g : ℕ → V → G, g 0 = 1 ∧ (∀ n, g (n + Fintype.card G ^ Fintype.card χ) = g n) ∧
      (∀ n u v, c u = c v → g n u = g n v) ∧
      ∀ {ι κ : Type*} [Fintype ι] [DecidableEq κ] {W : ι → 𝒜} {T : ι → Finset V}
        (B : K.TermBounds (K.fermionicTerm τ) T W), (∀ v, Commute (τ v) (K.mass v)) →
        (∀ j, W j ∈ (S.vertexNet hτ (S.isGaussLaw_one_sub_gaussProjector
          fun v ↦ (hJW v).mem_invariants)).region (T j)) →
        (∀ j, Set.InjOn c (T j)) → ∀ (gX : E ⊕ V ⊕ P ⊕ H → κ) (gW : ι → κ),
        (∀ k, IsSelfAdjoint (∑ i with gX i = k, K.fermionicTerm τ i +
          ∑ j with gW j = k, W j)) →
        ∀ {l : List (ℝ × κ)}, (∀ k, (l.map fun x ↦ if x.2 = k then x.1 else 0).sum = 1) →
        ∀ {γ : ℝ}, 0 ≤ γ → (∀ k, weight l k ≤ γ) → ∀ {t : ℝ}, 0 ≤ t → ∀ {𝒮 : unitary 𝒜},
        (𝒮 : 𝒜) = productFormula (fun k ↦ (-Complex.I) •
          (∑ i with gX i = k, K.fermionicTerm τ i + ∑ j with gW j = k, W j)) l t →
        ∀ (v : V) (N : ℕ),
        ‖conjIsometry (stepProd (fun n ↦ hU.gaugeUnitary (g (n + 1) * (g n)⁻¹) * 𝒮) N)
            (S.gaussProjector v) - S.gaussProjector v‖ ≤
          2 * t * (B.breaking * B.breakingStrength) *
            (((Fintype.card G ^ Fintype.card χ : ℕ) + 2 * γ) +
              6 * B.breakingSize * B.strength 0 * (N * t) *
                (γ * ((Fintype.card G ^ Fintype.card χ : ℕ) + 3 * γ))) := by
  obtain ⟨g, hg0, hgp, hgc, key⟩ := GaugeSystem.exists_protecting_schedule hU hτ
    (fun v ↦ (hJW v).mem_invariants) c
  refine ⟨g, hg0, hgp, hgc, ?_⟩
  intro ι κ _ _ W T B hM hWT hinj gX gW hsa l hl γ hγ0 hγ t ht 𝒮 h𝒮 v N
  refine key (fun g i ↦ commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ)
      (K.conj_gauge_fermionicTerm τ (fun v ↦ (hJW v).mem_invariants) g i))
    (K.fermionicTerm_mem_vertexNet hJW hM _) hWT hinj B.card_support (fun x ↦ ?_) ?_ gX gW hsa hl
    hγ0 hγ ht h𝒮 N
  · have h1 := B.siteStrength_le le_rfl x
    simp only [zero_mul, Real.exp_zero, one_mul, sum_filter] at h1
    rw [Fintype.sum_sum_type] at h1
    simp only [sum_filter]
    convert h1 using 3 <;> rfl
  · refine (sum_le_card_nsmul _ _ _ fun j _ ↦ B.norm_breaking j).trans ?_
    rw [nsmul_eq_mul]
    gcongr
    exact B.card_breaking v

end KogutSusskind

end GaugeSystem

end LGT
