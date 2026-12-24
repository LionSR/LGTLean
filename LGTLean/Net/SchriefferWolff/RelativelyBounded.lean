/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.DomainConjugation
import LGTLean.Net.SchriefferWolff.GraphNorm

/-!
# The Schrieffer–Wolff transformation for a relatively bounded perturbation

Let `T` be a self-adjoint operator with a domain on a complex Hilbert space and `p₀` a projection
that separates the spectrum of `T` in `[c - r, c + r]` from the rest with the gap `Δ`
(`ManyBody.IsSpectralSeparation`). The perturbation `V` is a symmetric operator on the domain of `T`
with `‖V x‖ ≤ a ‖x‖ + b ‖(T - c) x‖`; it need not be bounded. If

`10 (a + b (r + Δ)) ≤ Δ`,

there are a bounded antihermitian block-off-diagonal `S` and a symmetric operator `K` on the domain
of `T` that commutes with `p₀` such that `e^S (T + V) e^{-S} = T + K`
(`ManyBody.IsSpectralSeparation.exists_isBlockDiagonalization`). The unitary `e^S` maps the domain
of `T` onto itself, and `T + V` and `T + K` are self-adjoint on this domain by the Kato–Rellich
theorem. Only the part of the perturbation that couples the two blocks has to be small
(`ManyBody.IsSpectralSeparation.exists_isBlockDiagonalization_add`): a block-diagonal part, which
may also be unbounded, changes only the gap.

## The proof

This is the transformation in a bimodule (`ManyBody.BlockSplitting.exists_bimodule_transformation`).
The bimodule `E` consists of the bounded operators from the domain, with the norm
`|x| = max (‖x‖, ‖(T - c) x‖ / (r + Δ))`, to the space; `T` and `V` are elements of `E`, and
`‖V‖ ≤ a + b (r + Δ)`. The algebra `A` consists of the operators that are bounded on the space and
on the domain. The point to prove is that the commutator with `T` has on the block-off-diagonal part
of `E` an inverse of norm `1 / Δ` with values in `A`
(`ManyBody.IsSpectralSeparation.exists_blockSplitting`), as it has for bounded operators.

For this it is enough to solve the equation with an operator from the space to the domain. Let `g`
be the reduced resolvent `(T - c)⁻¹ (1 - p₀)`, `a = (T - c) p₀`, and `L` the solution of the
commutator equation for bounded operators. The two blocks of the solution for `X ∈ E` are

* `g W₁` with `W₁ = (1 - p₀) L(Y₁) a + Y₁` and `Y₁ = (1 - p₀) X p₀`,
* `p₀ W₂` with `W₂ = a L(Y₂) (1 - p₀) - Y₂` and `Y₂ = p₀ X g`.

Here `Y₁` and `Y₂` are bounded operators on the space, with `‖Y₁‖ ≤ ‖X‖` and
`‖Y₂‖ ≤ ‖X‖ / (r + Δ)`. Hence `‖W₁‖ ≤ (r / Δ + 1) ‖X‖ = (r + Δ) ‖X‖ / Δ` and
`‖W₂‖ ≤ (r / Δ + 1) ‖X‖ / (r + Δ) = ‖X‖ / Δ`, which gives the constant `1 / Δ` in both components of
the norm of the domain. The choice of `r + Δ` in the norm makes the constant the same as for bounded
operators.

That `T - c` is bounded on the range of `p₀` is used in the bounds of `W₁` and `W₂`; the other block
may have unbounded energy.

The transformation for finite matrices is that of S. Bravyi, D. P. DiVincenzo and D. Loss,
arXiv:1105.0675, lines 884–981 of `longSWpaper_v5.tex`. Unbounded operators and relatively bounded
perturbations are not in this source. The file states no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.IsBlockDiagonalization` — `e^S (T + V) e^{-S} = T + K` with the properties of `S` and
  `K`.

## Main results

* `ManyBody.IsSpectralSeparation.exists_blockSplitting` — the inverse of the commutator with norm
  `1 / Δ`.
* `ManyBody.IsSpectralSeparation.exists_isBlockDiagonalization` — the transformation.
* `ManyBody.IsSpectralSeparation.exists_isBlockDiagonalization_add` — smallness only of the part
  that couples the blocks.
* `ManyBody.IsSpectralSeparation.addOn_of_norm_le_max` — the gap of the transformed operator.
-/

open Finset ManyBody.intertwinerAlgebra
open scoped InnerProductSpace

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {T : E →ₗ.[ℂ] E}
  {p₀ : E →L[ℂ] E} {c r Δ : ℝ}

private theorem norm_half_le {x y : E} {k : ℝ} (hx : ‖x‖ ≤ k) (hy : ‖y‖ ≤ k) :
    ‖(1 / 2 : ℂ) • (x + y)‖ ≤ k := by
  rw [norm_smul]
  have := norm_add_le x y
  norm_num
  linarith

private theorem apply_apply [CompleteSpace E] (hp : IsStarProjection p₀) (x : E) :
    p₀ (p₀ x) = p₀ x :=
  congrArg (fun A : E →L[ℂ] E ↦ A x) hp.isIdempotentElem

private theorem inner_apply [CompleteSpace E] (hp : IsStarProjection p₀) (x y : E) :
    ⟪p₀ x, y⟫_ℂ = ⟪x, p₀ y⟫_ℂ := hp.isSelfAdjoint.isSymmetric x y

private theorem norm_apply_le [CompleteSpace E] (hp : IsStarProjection p₀) (x : E) :
    ‖p₀ x‖ ≤ ‖x‖ :=
  (p₀.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hp.norm_le)

private theorem norm_sub_apply_le [CompleteSpace E] (hp : IsStarProjection p₀) (x : E) :
    ‖x - p₀ x‖ ≤ ‖x‖ :=
  (((1 : E →L[ℂ] E) - p₀).le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) hp.one_sub.norm_le)

/-- Two orthogonal vectors bounded by the two components of `x`. -/
private theorem norm_add_le_of_orthogonal [CompleteSpace E] (hp : IsStarProjection p₀) {u w x : E}
    {k : ℝ} (hk : 0 ≤ k) (hu : p₀ u = 0) (hw : p₀ w = w) (h1 : ‖u‖ ≤ k * ‖p₀ x‖)
    (h2 : ‖w‖ ≤ k * ‖x - p₀ x‖) : ‖u + w‖ ≤ k * ‖x‖ := by
  have hps := inner_apply hp
  have hpp := apply_apply hp
  have h3 : ‖u + w‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    have := norm_add_pow_two (𝕜 := ℂ) u w
    rw [this, ← hw, ← hps, hu]
    simp
  have h4 : ‖x‖ ^ 2 = ‖p₀ x‖ ^ 2 + ‖x - p₀ x‖ ^ 2 := by
    have := norm_add_pow_two (𝕜 := ℂ) (p₀ x) (x - p₀ x)
    rw [add_sub_cancel, hps, map_sub, hpp, sub_self] at this
    simpa using this
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
  rw [h3, mul_pow, h4, mul_add, ← mul_pow, ← mul_pow]
  gcongr

/-- **The Schrieffer–Wolff transformation of `T + V`** for two blocks: `e^S (T + V) e^{-S} = T + K`
in the sense of `ManyBody.IsDomainConjugation`, with `S` block-off-diagonal and `K` commuting with
`p₀`. -/
structure IsBlockDiagonalization [CompleteSpace E] (T : E →ₗ.[ℂ] E) (p₀ : E →L[ℂ] E)
    (V : T.domain →ₗ[ℂ] E) (S : E →L[ℂ] E) (K : T.domain →ₗ[ℂ] E) : Prop
    extends IsDomainConjugation T V S K where
  /-- `S` is block-off-diagonal. -/
  isOffDiag : IsOffDiag p₀ S
  /-- `K` commutes with `p₀`. -/
  map_proj (x : T.domain) (hx : p₀ x ∈ T.domain) : K ⟨p₀ x, hx⟩ = p₀ (K x)

namespace IsSpectralSeparation

variable (h : IsSpectralSeparation T p₀ c r Δ)

/-- The projection `p₀` on the domain with the graph norm. -/
def domainProj (s : ℂ) : scaledGraph T c s →L[ℂ] scaledGraph T c s :=
  (((p₀ ∘L ContinuousLinearMap.fst ℂ E E).prod (p₀ ∘L ContinuousLinearMap.snd ℂ E E)) ∘L
    (scaledGraph T c s).subtypeL).codRestrict _ fun z ↦ by
      have h1 := h.map_mem (mem_scaledGraph.mp z.property)
      rwa [map_add, map_smul, map_smul] at h1

theorem domainProj_val (s : ℂ) (z : scaledGraph T c s) :
    (h.domainProj s z).val = (p₀ z.val.1, p₀ z.val.2) := rfl

theorem scaledOp_domainProj (s : ℂ) (z : scaledGraph T c s) :
    scaledOp T c s (h.domainProj s z) = p₀ (scaledOp T c s z) := by
  simp only [scaledOp_apply, domainProj_val, map_add, map_smul]

/-- **The block-diagonal part** `X ↦ p₀ X p₀ + (1 - p₀) X (1 - p₀)` of the operators from the
domain to the space. -/
noncomputable def domainPinching (s : ℂ) :
    (scaledGraph T c s →L[ℂ] E) →L[ℂ] (scaledGraph T c s →L[ℂ] E) :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ p₀ ∘L X ∘L h.domainProj s + (1 - p₀) ∘L X ∘L (1 - h.domainProj s)
      map_add' := fun X Y ↦ by ext z; simp; abel
      map_smul' := fun a X ↦ by ext z; simp [smul_sub] }
    (‖p₀‖ * ‖h.domainProj s‖ + ‖1 - p₀‖ * ‖1 - h.domainProj s‖) fun X ↦ by
      have h1 : ∀ (A : E →L[ℂ] E) (B : scaledGraph T c s →L[ℂ] scaledGraph T c s),
          ‖A ∘L X ∘L B‖ ≤ ‖A‖ * ‖B‖ * ‖X‖ := fun A B ↦
        (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)).trans_eq (by ring))
      rw [add_mul]
      exact (norm_add_le _ _).trans (add_le_add (h1 _ _) (h1 _ _))

theorem domainPinching_apply (s : ℂ) (X : scaledGraph T c s →L[ℂ] E) (z : scaledGraph T c s) :
    h.domainPinching s X z = p₀ (X (h.domainProj s z)) +
      (X (z - h.domainProj s z) - p₀ (X (z - h.domainProj s z))) := rfl

/-- The block-diagonal part commutes with `p₀`. -/
theorem domainPinching_domainProj (hp : IsIdempotentElem p₀) (s : ℂ)
    (X : scaledGraph T c s →L[ℂ] E) (z : scaledGraph T c s) :
    h.domainPinching s X (h.domainProj s z) = p₀ (h.domainPinching s X z) := by
  have hpp : ∀ x, p₀ (p₀ x) = p₀ x := fun x ↦ congrArg (fun A : E →L[ℂ] E ↦ A x) hp
  have h1 : h.domainProj s (h.domainProj s z) = h.domainProj s z :=
    Subtype.ext (by rw [domainProj_val, domainProj_val, hpp, hpp])
  rw [domainPinching_apply, domainPinching_apply, h1]
  simp only [sub_self, map_zero, add_zero, map_add, map_sub, hpp]

theorem sub_domainPinching_apply (s : ℂ) (X : scaledGraph T c s →L[ℂ] E)
    (z : scaledGraph T c s) :
    X z - h.domainPinching s X z = (X (h.domainProj s z) - p₀ (X (h.domainProj s z))) +
      p₀ (X (z - h.domainProj s z)) := by
  rw [domainPinching_apply, map_sub, map_sub]
  abel

section Norms

variable [CompleteSpace E] (hp : IsStarProjection p₀)
include hp

private theorem norm_reflection (x : E) : ‖(2 : ℂ) • p₀ x - x‖ = ‖x‖ := by
  have hps := inner_apply hp
  have hpp := apply_apply hp
  have h1 := norm_add_pow_two (𝕜 := ℂ) (p₀ x) (x - p₀ x)
  have h2 := norm_sub_pow_two (𝕜 := ℂ) (p₀ x) (x - p₀ x)
  have h3 : ⟪p₀ x, x - p₀ x⟫_ℂ = 0 := by rw [hps, map_sub, hpp, sub_self, inner_zero_right]
  have h4 : (2 : ℂ) • p₀ x - x = p₀ x - (x - p₀ x) := by rw [two_smul]; abel
  rw [h3, add_sub_cancel] at h1
  rw [h3] at h2
  rw [h4]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by rw [h1, h2]; simp)

private theorem norm_reflection_domain (s : ℂ) (z : scaledGraph T c s) :
    ‖(2 : ℂ) • h.domainProj s z - z‖ = ‖z‖ :=
  congrArg₂ max (norm_reflection hp z.val.1) (norm_reflection hp z.val.2)

theorem norm_domainPinching_le (s : ℂ) (X : scaledGraph T c s →L[ℂ] E) :
    ‖h.domainPinching s X‖ ≤ ‖X‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
  have h1 : h.domainPinching s X z = (1 / 2 : ℂ) • (X z +
      ((2 : ℂ) • p₀ (X ((2 : ℂ) • h.domainProj s z - z)) -
        X ((2 : ℂ) • h.domainProj s z - z))) := by
    rw [domainPinching_apply]
    simp only [map_sub, map_smul]
    module
  rw [h1]
  refine norm_half_le (X.le_opNorm z) ?_
  rw [norm_reflection hp]
  exact (X.le_opNorm _).trans_eq (by rw [h.norm_reflection_domain hp])

theorem norm_sub_domainPinching_le (s : ℂ) (X : scaledGraph T c s →L[ℂ] E) :
    ‖X - h.domainPinching s X‖ ≤ ‖X‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
  have h1 : (X - h.domainPinching s X) z = (1 / 2 : ℂ) • (X z +
      -((2 : ℂ) • p₀ (X ((2 : ℂ) • h.domainProj s z - z)) -
        X ((2 : ℂ) • h.domainProj s z - z))) := by
    rw [sub_apply, domainPinching_apply]
    simp only [map_sub, map_smul]
    module
  rw [h1]
  refine norm_half_le (X.le_opNorm z) ?_
  rw [norm_neg, norm_reflection hp]
  exact (X.le_opNorm _).trans_eq (by rw [h.norm_reflection_domain hp])

end Norms

/-! ### The splitting -/

variable [CompleteSpace E] (hT : IsSelfAdjoint T) (hp : IsStarProjection p₀)
include h hT hp

/-- The operators `(T - c) p₀` and the reduced resolvent `g`, and `p₀` and `g` as operators from the
space to the domain with the norm `max (‖x‖, ‖(T - c) x‖ / (r + Δ))`, where they have norm at most
`1` and `1 / (r + Δ)`. -/
private theorem exists_domain_maps (hr : 0 ≤ r) (hΔ : 0 < Δ) :
    ∃ (a g : E →L[ℂ] E) (jh gh : E →L[ℂ] scaledGraph T c ((r + Δ : ℝ) : ℂ)),
      ‖a‖ ≤ r ∧ ‖g‖ ≤ (r + Δ)⁻¹ ∧ (∀ x, (p₀ x, a x + (c : ℂ) • p₀ x) ∈ T.graph) ∧
      (∀ x, p₀ (g x) = 0 ∧ (g x, x - p₀ x + (c : ℂ) • g x) ∈ T.graph) ∧
      (∀ x, (jh x).val = (p₀ x, (((r + Δ : ℝ) : ℂ)⁻¹) • a x)) ∧
      (∀ x, (gh x).val = (g x, (((r + Δ : ℝ) : ℂ)⁻¹) • (x - p₀ x))) ∧
      (∀ x, ‖jh x‖ ≤ ‖p₀ x‖) ∧ ∀ x, ‖gh x‖ ≤ (r + Δ)⁻¹ * ‖x - p₀ x‖ := by
  have hs : 0 < r + Δ := by positivity
  set s : ℂ := ((r + Δ : ℝ) : ℂ) with hsdef
  have hsn : ‖s‖ = r + Δ := by rw [hsdef, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hs0 : s ≠ 0 := norm_pos_iff.mp (hsn ▸ hs)
  obtain ⟨a, ha, haT⟩ := h.exists_inner hT hp hr
  obtain ⟨g, hg, hgT⟩ := h.exists_resolvent hT hp hs
  have hap := (h.apply_inner hp haT).2.1
  have hgp := (h.apply_resolvent hp hs hgT).1
  set jh : E →L[ℂ] scaledGraph T c s := (p₀.prod (s⁻¹ • a)).codRestrict _ fun x ↦ by
    have h1 := haT x
    rw [add_comm] at h1
    rw [mem_scaledGraph]
    change (p₀ x, (c : ℂ) • p₀ x + s • s⁻¹ • a x) ∈ T.graph
    rwa [smul_inv_smul₀ hs0]
  set gh : E →L[ℂ] scaledGraph T c s := (g.prod (s⁻¹ • (1 - p₀))).codRestrict _ fun x ↦ by
    have h1 := (hgT x).2
    rw [add_comm] at h1
    rw [mem_scaledGraph]
    change (g x, (c : ℂ) • g x + s • s⁻¹ • (x - p₀ x)) ∈ T.graph
    rwa [smul_inv_smul₀ hs0]
  have hjv : ∀ x, (jh x).val = (p₀ x, s⁻¹ • a x) := fun _ ↦ rfl
  have hgv : ∀ x, (gh x).val = (g x, s⁻¹ • (x - p₀ x)) := fun _ ↦ rfl
  refine ⟨a, g, jh, gh, ha, hg, haT, hgT, hjv, hgv, fun x ↦ ?_, fun x ↦ ?_⟩
  · refine max_le le_rfl ?_
    change ‖s⁻¹ • a x‖ ≤ _
    rw [← hap, norm_smul, norm_inv, hsn, inv_mul_le_iff₀ hs]
    exact (a.le_opNorm _).trans (by gcongr; exact ha.trans (by linarith))
  · refine max_le ?_ ?_
    · change ‖g x‖ ≤ _
      have h1 : g x = g (x - p₀ x) := by rw [map_sub, hgp, sub_zero]
      rw [h1]
      exact (g.le_opNorm _).trans (by gcongr)
    · change ‖s⁻¹ • (x - p₀ x)‖ ≤ _
      rw [norm_smul, norm_inv, hsn]

/-- **The inverse of the commutator on the operators from the domain to the space.** With the norm
`max (‖x‖, ‖(T - c) x‖ / (r + Δ))` of the domain, the commutator with `T` has on the
block-off-diagonal bounded operators from the domain to the space an inverse of norm at most
`1 / Δ`, with values in the operators from the space to the domain. -/
theorem exists_lift (hr : 0 ≤ r) (hΔ : 0 < Δ) :
    ∃ Lh : (scaledGraph T c ((r + Δ : ℝ) : ℂ) →L[ℂ] E) →ₗ[ℂ]
        (E →L[ℂ] scaledGraph T c ((r + Δ : ℝ) : ℂ)),
      (∀ X, ‖Lh X‖ ≤ Δ⁻¹ * ‖X‖) ∧
      (∀ X, Lh (h.domainPinching _ X) = 0) ∧
      (∀ X, IsOffDiag p₀ (scaledIncl T c _ ∘L Lh X)) ∧
      ∀ X z, scaledOp T c _ (Lh X (scaledIncl T c _ z)) -
        scaledIncl T c _ (Lh X (scaledOp T c _ z)) = X z - h.domainPinching _ X z := by
  have hs : 0 < r + Δ := by positivity
  set s : ℂ := ((r + Δ : ℝ) : ℂ) with hsdef
  have hsn : ‖s‖ = r + Δ := by rw [hsdef, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hs0 : s ≠ 0 := norm_pos_iff.mp (hsn ▸ hs)
  obtain ⟨a, g, jh, gh, ha, hg, haT, hgT, hjv, hgv, hjn, hgn⟩ := h.exists_domain_maps hT hp hr hΔ
  have hrs : r ≤ r + Δ := by linarith
  obtain ⟨L, hL⟩ := h.exists_derivationInverse hT hp hr hΔ
  have hLT : ∀ (Y : E →L[ℂ] E) {x y}, (x, y) ∈ T.graph →
      (L Y x, L Y y + offDiag p₀ Y x) ∈ T.graph := fun Y ↦
    (mem_graph_operatorDerivation hT.dense_domain).mp (hL.mem_graph Y) _ _
  have hpp := apply_apply hp
  have hpn := norm_apply_le hp
  have hqn := norm_sub_apply_le hp
  obtain ⟨hpa, hap, haT'⟩ := h.apply_inner hp haT
  obtain ⟨hgp, hgT'⟩ := h.apply_resolvent hp hs hgT
  -- the two blocks of the solution, multiplied by `T - c`
  set Y₁ : (scaledGraph T c s →L[ℂ] E) → (E →L[ℂ] E) := fun X ↦ (1 - p₀) ∘L X ∘L jh with hY₁
  set Y₂ : (scaledGraph T c s →L[ℂ] E) → (E →L[ℂ] E) := fun X ↦ p₀ ∘L X ∘L gh with hY₂
  have hY₁v : ∀ X x, Y₁ X x = X (jh x) - p₀ (X (jh x)) := fun _ _ ↦ rfl
  have hY₂v : ∀ X x, Y₂ X x = p₀ (X (gh x)) := fun _ _ ↦ rfl
  set W₁ : (scaledGraph T c s →L[ℂ] E) → (E →L[ℂ] E) := fun X ↦
    (1 - p₀) ∘L L (Y₁ X) ∘L a + Y₁ X with hW₁
  set W₂ : (scaledGraph T c s →L[ℂ] E) → (E →L[ℂ] E) := fun X ↦
    a ∘L L (Y₂ X) ∘L (1 - p₀) - Y₂ X with hW₂
  have hW₁v : ∀ X x, W₁ X x = L (Y₁ X) (a x) - p₀ (L (Y₁ X) (a x)) + Y₁ X x := fun _ _ ↦ rfl
  have hW₂v : ∀ X x, W₂ X x = a (L (Y₂ X) (x - p₀ x)) - Y₂ X x := fun _ _ ↦ rfl
  have hjp : ∀ x, jh (p₀ x) = jh x := fun x ↦ Subtype.ext (by rw [hjv, hjv, hpp, hap])
  have hgp' : ∀ x, gh (p₀ x) = 0 := fun x ↦ Subtype.ext (by
    rw [hgv, hpp, sub_self, smul_zero, hgp]; rfl)
  have hpW₁ : ∀ X x, p₀ (W₁ X x) = 0 := fun X x ↦ by
    rw [hW₁v, hY₁v]; simp only [map_add, map_sub, hpp, sub_self, add_zero]
  have hpW₂ : ∀ X x, p₀ (W₂ X x) = W₂ X x := fun X x ↦ by
    rw [hW₂v, hY₂v, map_sub, hpa, hpp]
  have hW₁p : ∀ X x, W₁ X (p₀ x) = W₁ X x := fun X x ↦ by
    simp only [hW₁v, hY₁v, hap, hjp]
  have hW₂p : ∀ X x, W₂ X (p₀ x) = 0 := fun X x ↦ by
    simp only [hW₂v, hY₂v, hpp, sub_self, map_zero, hgp']
  -- the bounds
  have hk : Δ⁻¹ * r + 1 = (r + Δ) * Δ⁻¹ := by field_simp
  have hY₁n : ∀ X x, ‖Y₁ X x‖ ≤ ‖X‖ * ‖p₀ x‖ := fun X x ↦
    (hqn _).trans ((X.le_opNorm _).trans (by gcongr; exact hjn x))
  have hY₂n : ∀ X x, ‖Y₂ X x‖ ≤ ‖X‖ * ((r + Δ)⁻¹ * ‖x - p₀ x‖) := fun X x ↦
    (hpn _).trans ((X.le_opNorm _).trans (by gcongr; exact hgn x))
  have hY₁o : ∀ X, ‖Y₁ X‖ ≤ ‖X‖ := fun X ↦ ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    fun x ↦ (hY₁n X x).trans (by gcongr; exact hpn x)
  have hY₂o : ∀ X, ‖Y₂ X‖ ≤ ‖X‖ * (r + Δ)⁻¹ := fun X ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ (hY₂n X x).trans (by
      rw [mul_assoc]
      gcongr
      exact hqn x)
  have hW₁n : ∀ X x, ‖W₁ X x‖ ≤ (r + Δ) * (Δ⁻¹ * ‖X‖) * ‖p₀ x‖ := fun X x ↦ by
    have h1 : ‖L (Y₁ X) (a x)‖ ≤ Δ⁻¹ * ‖X‖ * (r * ‖p₀ x‖) := by
      refine ((L (Y₁ X)).le_opNorm _).trans ?_
      gcongr
      · exact (hL.norm_le _).trans (by gcongr; exact hY₁o X)
      · rw [← hap]
        exact (a.le_opNorm _).trans (by gcongr)
    calc ‖W₁ X x‖ ≤ Δ⁻¹ * ‖X‖ * (r * ‖p₀ x‖) + ‖X‖ * ‖p₀ x‖ :=
          (norm_add_le _ _).trans (add_le_add ((hqn _).trans h1) (hY₁n X x))
      _ = (Δ⁻¹ * r + 1) * (‖X‖ * ‖p₀ x‖) := by ring
      _ = _ := by rw [hk]; ring
  have hW₂n : ∀ X x, ‖W₂ X x‖ ≤ Δ⁻¹ * ‖X‖ * ‖x - p₀ x‖ := fun X x ↦ by
    have h1 : ‖L (Y₂ X) (x - p₀ x)‖ ≤ Δ⁻¹ * (‖X‖ * (r + Δ)⁻¹) * ‖x - p₀ x‖ := by
      refine ((L (Y₂ X)).le_opNorm _).trans ?_
      gcongr
      exact (hL.norm_le _).trans (by gcongr; exact hY₂o X)
    calc ‖W₂ X x‖ ≤ r * (Δ⁻¹ * (‖X‖ * (r + Δ)⁻¹) * ‖x - p₀ x‖) +
          ‖X‖ * ((r + Δ)⁻¹ * ‖x - p₀ x‖) :=
          (_root_.norm_sub_le _ _).trans (add_le_add ((a.le_opNorm _).trans
            (mul_le_mul ha h1 (norm_nonneg _) hr)) (hY₂n X x))
      _ = (Δ⁻¹ * r + 1) * (r + Δ)⁻¹ * (‖X‖ * ‖x - p₀ x‖) := by ring
      _ = Δ⁻¹ * ‖X‖ * ‖x - p₀ x‖ := by
          rw [hk, mul_right_comm (r + Δ), mul_inv_cancel₀ hs.ne']
          ring
  -- the equations
  have hoff₁ : ∀ X x, offDiag p₀ (Y₁ X) x = Y₁ X x := fun X x ↦ by
    change p₀ (Y₁ X (x - p₀ x)) + (Y₁ X (p₀ x) - p₀ (Y₁ X (p₀ x))) = _
    simp only [hY₁v, map_sub, hpp, hjp, sub_self, zero_add, sub_zero]
  have hoff₂ : ∀ X x, offDiag p₀ (Y₂ X) x = Y₂ X x := fun X x ↦ by
    change p₀ (Y₂ X (x - p₀ x)) + (Y₂ X (p₀ x) - p₀ (Y₂ X (p₀ x))) = _
    simp only [hY₂v, map_sub, hpp, hgp', map_zero, sub_zero, add_zero]
  have hgW₁ : ∀ X x, g (W₁ X x) = L (Y₁ X) (p₀ x) - p₀ (L (Y₁ X) (p₀ x)) := fun X x ↦ by
    have h1 := hLT (Y₁ X) (haT x)
    have h2 := hgT' h1
    rw [hoff₁, hY₁v, hjp, map_add, map_add, map_add, map_smul, map_smul] at h2
    have h3 : g (W₁ X x) = g (L (Y₁ X) (a x)) + g (X (jh x)) := by
      rw [hW₁v, hY₁v]
      simp only [map_add, map_sub, hgp, sub_zero]
    rw [map_sub, hgp, sub_zero] at h2
    rw [h3]
    refine add_right_cancel (b := (c : ℂ) • g (L (Y₁ X) (p₀ x))) (Eq.trans ?_ h2)
    abel
  have hE₁ : ∀ X {x y}, (x, y) ∈ T.graph →
      W₁ X x + (c : ℂ) • g (W₁ X x) - g (W₁ X y) = Y₁ X x := fun X {x y} hxy ↦ by
    rw [hgW₁, hgW₁, haT' hxy, hW₁v]
    simp only [map_add, map_smul, smul_sub]
    abel
  have hE₂ : ∀ X {x y}, (x, y) ∈ T.graph →
      (c : ℂ) • W₂ X x + a (W₂ X x) - W₂ X y = Y₂ X y - (c : ℂ) • Y₂ X x := fun X {x y} hxy ↦ by
    have h1 := haT' (hLT (Y₂ X) (T.graph.sub_mem hxy (h.map_mem hxy)))
    simp only at h1
    rw [hoff₂, map_add, map_sub (Y₂ X),
      show Y₂ X (p₀ x) = 0 by rw [hY₂v, hgp', map_zero, map_zero],
      sub_zero, show p₀ (Y₂ X x) = Y₂ X x by rw [hY₂v, hpp]] at h1
    have h2 : a (W₂ X x) = a (L (Y₂ X) (y - p₀ y)) - (c : ℂ) • a (L (Y₂ X) (x - p₀ x)) := by
      have h3 : W₂ X x = p₀ (L (Y₂ X) (y - p₀ y)) - (c : ℂ) • p₀ (L (Y₂ X) (x - p₀ x)) := by
        rw [hW₂v, sub_eq_sub_iff_add_eq_add, ← h1]
      rw [h3, map_sub, map_smul, hap, hap]
    rw [h2, hW₂v, hW₂v, smul_sub]
    abel
  have hR : ∀ X x, (gh (W₁ X x) + jh (W₂ X x)).val =
      (g (W₁ X x) + W₂ X x, s⁻¹ • (W₁ X x + a (W₂ X x))) := fun X x ↦ by
    change (gh (W₁ X x)).val + (jh (W₂ X x)).val = _
    rw [hgv, hjv, hpW₁, hpW₂, sub_zero, Prod.mk_add_mk, smul_add]
  refine ⟨{ toFun := fun X ↦ gh ∘L W₁ X + jh ∘L W₂ X, map_add' := fun X X' ↦ ?_,
            map_smul' := fun t X ↦ ?_ }, fun X ↦ ?_, fun X ↦ ?_, fun X ↦ ?_, fun X z ↦ ?_⟩
  · have h1 : Y₁ (X + X') = Y₁ X + Y₁ X' := by
      ext x; simp only [hY₁v, add_apply, map_add]; abel
    have h2 : Y₂ (X + X') = Y₂ X + Y₂ X' := by
      ext x; simp only [hY₂v, add_apply, map_add]
    have h3 : W₁ (X + X') = W₁ X + W₁ X' := by
      ext x; simp only [hW₁v, h1, add_apply, map_add]; abel
    have h4 : W₂ (X + X') = W₂ X + W₂ X' := by
      ext x; simp only [hW₂v, h2, add_apply, map_add]; abel
    simp only [h3, h4, ContinuousLinearMap.comp_add]
    abel
  · have h1 : Y₁ (t • X) = t • Y₁ X := by
      ext x; simp only [hY₁v, smul_apply, map_smul, smul_sub]
    have h2 : Y₂ (t • X) = t • Y₂ X := by
      ext x; simp only [hY₂v, smul_apply, map_smul]
    have h3 : W₁ (t • X) = t • W₁ X := by
      ext x; simp only [hW₁v, h1, smul_apply, map_smul, smul_sub, smul_add]
    have h4 : W₂ (t • X) = t • W₂ X := by
      ext x; simp only [hW₂v, h2, smul_apply, map_smul, smul_sub]
    simp only [h3, h4, ContinuousLinearMap.comp_smul, RingHom.id_apply, smul_add]
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    change ‖(gh (W₁ X x) + jh (W₂ X x)).val‖ ≤ _
    rw [hR]
    refine max_le ?_ ?_
    · refine norm_add_le_of_orthogonal hp (by positivity) (hgT _).1 (hpW₂ X x) ?_ (hW₂n X x)
      calc ‖g (W₁ X x)‖ ≤ (r + Δ)⁻¹ * ((r + Δ) * (Δ⁻¹ * ‖X‖) * ‖p₀ x‖) :=
            (g.le_opNorm _).trans (by gcongr; exact hW₁n X x)
        _ = _ := by rw [mul_assoc (r + Δ), inv_mul_cancel_left₀ hs.ne']
    · change ‖s⁻¹ • (W₁ X x + a (W₂ X x))‖ ≤ _
      rw [norm_smul, norm_inv, hsn, inv_mul_le_iff₀ hs, ← mul_assoc]
      refine norm_add_le_of_orthogonal hp (by positivity) (hpW₁ X x) (hpa _) (hW₁n X x) ?_
      calc ‖a (W₂ X x)‖ ≤ (r + Δ) * (Δ⁻¹ * ‖X‖ * ‖x - p₀ x‖) :=
            (a.le_opNorm _).trans (by gcongr; exacts [ha.trans hrs, hW₂n X x])
        _ = _ := by ring
  · have h1 : Y₁ (h.domainPinching s X) = 0 := by
      ext x
      have h2 : h.domainProj s (jh x) = jh x := Subtype.ext (by
        rw [domainProj_val, hjv, hpp, map_smul, hpa])
      rw [hY₁v, domainPinching_apply, h2]
      simp only [sub_self, map_zero, add_zero, hpp, zero_apply]
    have h2 : Y₂ (h.domainPinching s X) = 0 := by
      ext x
      have h3 : h.domainProj s (gh x) = 0 := Subtype.ext (by
        rw [domainProj_val, hgv, (hgT x).1, map_smul, map_sub, hpp, sub_self, smul_zero]; rfl)
      rw [hY₂v, domainPinching_apply, h3]
      simp only [sub_zero, map_zero, zero_add, map_sub, hpp, sub_self, zero_apply]
    have h3 : W₁ (h.domainPinching s X) = 0 := by
      ext x
      rw [hW₁v, h1, map_zero]
      simp only [zero_apply, map_zero, sub_zero, add_zero]
    have h4 : W₂ (h.domainPinching s X) = 0 := by
      ext x
      rw [hW₂v, h2, map_zero]
      simp only [zero_apply, map_zero, sub_zero]
    change gh ∘L W₁ _ + jh ∘L W₂ _ = 0
    rw [h3, h4, ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero, add_zero]
  · ext x
    change p₀ (gh (W₁ X x) + jh (W₂ X x)).val.1 + (gh (W₁ X (p₀ x)) + jh (W₂ X (p₀ x))).val.1 =
      (gh (W₁ X x) + jh (W₂ X x)).val.1
    rw [hR, hR, hW₁p, hW₂p]
    change p₀ (g _ + _) + (g _ + 0) = g _ + _
    rw [map_add, (hgT _).1, hpW₂]
    abel
  · have hz := mem_graph_scaledOp z
    set x := scaledIncl T c s z with hx
    set y := scaledOp T c s z with hy
    change (c : ℂ) • (gh (W₁ X x) + jh (W₂ X x)).val.1 +
      s • (gh (W₁ X x) + jh (W₂ X x)).val.2 - (gh (W₁ X y) + jh (W₂ X y)).val.1 = _
    have h1 : jh x = h.domainProj s z := scaledGraph_ext hs0 (by rw [hjv]; rfl)
    have h2 : gh y = (z - h.domainProj s z) + (c : ℂ) • gh x := scaledGraph_ext hs0 (by
      change (gh y).val.1 = (x - p₀ x) + (c : ℂ) • (gh x).val.1
      rw [hgv, hgv]
      exact hgT' hz)
    have h3 := hE₁ X hz
    have h4 := hE₂ X hz
    rw [hY₁v, h1] at h3
    rw [hY₂v, hY₂v, h2, map_add, map_smul, map_add, map_smul, add_sub_cancel_right] at h4
    rw [sub_domainPinching_apply, ← h3, ← h4]
    simp only [hR, smul_inv_smul₀ hs0, smul_add]
    abel

/-- **The splitting for a relatively bounded perturbation.** On the bounded operators from the
domain of `T`, with the norm `max (‖x‖, ‖(T - c) x‖ / (r + Δ))`, to the space, the commutator with
`T` has a splitting with the block-diagonal part of `p₀` and the constants `q = 1`,
`ℓ = 1 / Δ`. Its solutions are block-off-diagonal, and `L 𝒟 = 0`. -/
theorem exists_blockSplitting (hr : 0 ≤ r) (hΔ : 0 < Δ) :
    ∃ P : BlockSplitting (bimoduleDerivation
        (A := intertwinerAlgebra (scaledIncl T c ((r + Δ : ℝ) : ℂ)))
        (scaledOp T c ((r + Δ : ℝ) : ℂ))),
      P.HasBounds 1 Δ⁻¹ ∧ P.diag = h.domainPinching _ ∧ (∀ X, P.prim (P.diag X) = 0) ∧
        ∀ X, IsOffDiag p₀ (onSpace (P.prim X)) := by
  obtain ⟨Lh, h1, h2, h3, h4⟩ := h.exists_lift hT hp hr hΔ
  refine ⟨.ofLift (h.domainPinching _) (Lh.mkContinuous _ h1) h4, ⟨le_rfl, by positivity,
    fun X ↦ ?_, fun X ↦ ?_⟩, rfl, fun X ↦ ?_, h3⟩
  · rw [one_mul]
    exact h.norm_sub_domainPinching_le hp _ X
  · refine (norm_intertwinerOfLift_le (Lh X)).trans ?_
    calc _ ≤ 1 * (Δ⁻¹ * ‖X‖) := by gcongr; exacts [norm_scaledIncl_le, h1 X]
      _ = _ := one_mul _
  · refine (congrArg (intertwinerOfLift _) (h2 X)).trans (Subtype.ext (Prod.ext ?_ ?_))
    · exact ContinuousLinearMap.zero_comp _
    · exact ContinuousLinearMap.comp_zero _

/-! ### Symmetric perturbations -/

omit [CompleteSpace E] h hT hp in
/-- The symmetric operators from the domain to the space, a real subspace. -/
def _root_.ManyBody.symmetricHom (T : E →ₗ.[ℂ] E) (c s : ℂ) :
    Submodule ℝ (scaledGraph T c s →L[ℂ] E) where
  carrier := {X | ∀ z z', ⟪X z, z'.val.1⟫_ℂ = ⟪z.val.1, X z'⟫_ℂ}
  zero_mem' z z' := by simp
  add_mem' {X X'} hX hX' z z' := by
    rw [add_apply, add_apply, inner_add_left, inner_add_right, hX, hX']
  smul_mem' t X hX z z' := by
    change ⟪(t : ℂ) • X z, _⟫_ℂ = ⟪_, (t : ℂ) • X z'⟫_ℂ
    rw [inner_smul_left, inner_smul_right, hX, Complex.conj_ofReal]

omit [CompleteSpace E] h hT hp in
/-- The skew-symmetric elements of the algebra, a real subspace. -/
def _root_.ManyBody.skewHom (T : E →ₗ.[ℂ] E) (c s : ℂ) :
    Submodule ℝ (intertwinerAlgebra (scaledIncl T c s)) where
  carrier := {S | ∀ x y, ⟪onSpace S x, y⟫_ℂ = -⟪x, onSpace S y⟫_ℂ}
  zero_mem' x y := by simp
  add_mem' {S S'} hS hS' x y := by
    rw [map_add, add_apply, add_apply, inner_add_left, inner_add_right, hS, hS', neg_add]
  smul_mem' t S hS x y := by
    change ⟪(t : ℂ) • onSpace S x, _⟫_ℂ = -⟪_, (t : ℂ) • onSpace S y⟫_ℂ
    rw [inner_smul_left, inner_smul_right, hS, Complex.conj_ofReal, mul_neg]

omit [CompleteSpace E] h hT hp in
theorem _root_.ManyBody.isClosed_symmetricHom {s : ℂ} :
    IsClosed (symmetricHom T c s : Set (scaledGraph T c s →L[ℂ] E)) := by
  have h1 : (symmetricHom T c s : Set (scaledGraph T c s →L[ℂ] E)) =
      ⋂ z, ⋂ z', {X | ⟪X z, z'.val.1⟫_ℂ = ⟪z.val.1, X z'⟫_ℂ} := by
    ext X
    simp only [Set.mem_iInter]
    rfl
  rw [h1]
  exact isClosed_iInter fun z ↦ isClosed_iInter fun z' ↦ isClosed_eq (by fun_prop) (by fun_prop)

omit h hT hp in
/-- `[S, X]` is symmetric for a skew-symmetric `S` and a symmetric `X`. -/
theorem _root_.ManyBody.bimoduleLie_mem_symmetricHom {s : ℂ}
    {S : intertwinerAlgebra (scaledIncl T c s)} (hS : S ∈ skewHom T c s)
    {X : scaledGraph T c s →L[ℂ] E} (hX : X ∈ symmetricHom T c s) :
    bimoduleLie S X ∈ symmetricHom T c s := fun z z' ↦ by
  change ⟪onSpace S (X z) - X (onDomain S z), z'.val.1⟫_ℂ =
    ⟪z.val.1, onSpace S (X z') - X (onDomain S z')⟫_ℂ
  have h1 : ∀ z, (onDomain S z).val.1 = onSpace S z.val.1 := incl_onDomain S
  have h2 := hS (X z) z'.val.1
  have h3 := hS z.val.1 (X z')
  have h4 := hX (onDomain S z) z'
  have h5 := hX z (onDomain S z')
  rw [h1] at h4 h5
  rw [inner_sub_left, inner_sub_right, h2, h4, h3, h5]
  ring

omit hT in
theorem domainPinching_mem_symmetricHom {s : ℂ} {X : scaledGraph T c s →L[ℂ] E}
    (hX : X ∈ symmetricHom T c s) : h.domainPinching s X ∈ symmetricHom T c s := fun z z' ↦ by
  have h1 : ∀ z z', ⟪X z, z'.val.1⟫_ℂ = ⟪z.val.1, X z'⟫_ℂ := hX
  have h2 := h1 (h.domainProj s z) (h.domainProj s z')
  have h3 := h1 (z - h.domainProj s z) (z' - h.domainProj s z')
  have h4 := inner_apply hp
  change ⟪_, p₀ z'.val.1⟫_ℂ = ⟪p₀ z.val.1, _⟫_ℂ at h2
  change ⟪_, z'.val.1 - p₀ z'.val.1⟫_ℂ = ⟪z.val.1 - p₀ z.val.1, _⟫_ℂ at h3
  rw [domainPinching_apply, domainPinching_apply, inner_add_left, inner_add_right,
    inner_sub_left (X _), inner_sub_right _ (X _), h4, h2, ← h4, h4 (X (z - _)),
    ← h4 z.val.1 (X (z' - _)), ← inner_sub_right (X _), ← inner_sub_left (z.val.1), h3]

/-- The solution of the commutator equation for a symmetric perturbation is skew-symmetric. -/
theorem prim_mem_skewHom (hr : 0 ≤ r) (hΔ : 0 < Δ) {s : ℂ} (hs : s ≠ 0)
    {P : BlockSplitting (bimoduleDerivation (A := intertwinerAlgebra (scaledIncl T c s))
      (scaledOp T c s))} (hd : P.diag = h.domainPinching s)
    (ho : ∀ X, IsOffDiag p₀ (onSpace (P.prim X))) {X : scaledGraph T c s →L[ℂ] E}
    (hX : X ∈ symmetricHom T c s) : P.prim X ∈ skewHom T c s := by
  obtain ⟨L, hL⟩ := h.exists_derivationInverse hT hp hr hΔ
  have hZ : X - P.diag X ∈ symmetricHom T c s :=
    (symmetricHom T c s).sub_mem hX (hd ▸ h.domainPinching_mem_symmetricHom hp hX)
  set S := onSpace (P.prim X) with hS
  -- the commutator on the domain
  have h1 : ∀ z : scaledGraph T c s,
      (S (scaledIncl T c s z), S (scaledOp T c s z) + (X - P.diag X) z) ∈ T.graph := fun z ↦ by
    have h2 := congrArg (fun Y : scaledGraph T c s →L[ℂ] E ↦ Y z)
      (mem_graph_bimoduleDerivation.mp (P.mem_graph X))
    change scaledOp T c s (onDomain (P.prim X) z) - S (scaledOp T c s z) = _ at h2
    rw [← h2, add_sub_cancel, ← incl_onDomain]
    exact mem_graph_scaledOp _
  have h2 : ∀ x y, (x, y) ∈ T.graph → ∃ z : scaledGraph T c s, z.val.1 = x ∧
      scaledOp T c s z = y := fun x y hxy ↦ by
    obtain ⟨w, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).mp hxy
    exact ⟨toScaledGraph T c hs w, rfl, scaledOp_toScaledGraph hs w⟩
  have h3 : (S + star S, 0) ∈ (operatorDerivation T).graph := by
    refine (mem_graph_operatorDerivation hT.dense_domain).mpr fun x y hxy ↦ ?_
    rw [zero_apply, add_zero, hT.mem_graph_iff_inner]
    intro a b hab
    obtain ⟨z, rfl, rfl⟩ := h2 x y hxy
    obtain ⟨z', rfl, rfl⟩ := h2 a b hab
    have h4 := hT.mem_graph_iff_inner.mp (h1 z) _ _ hab
    have h5 := hT.mem_graph_iff_inner.mp hxy _ _ (h1 z')
    have h6 : ⟪(X - P.diag X) z', z.val.1⟫_ℂ = ⟪z'.val.1, (X - P.diag X) z⟫_ℂ := hZ z' z
    change ⟪_, S z.val.1⟫_ℂ = _ at h4
    change _ = ⟪S z'.val.1, _⟫_ℂ at h5
    rw [inner_add_right] at h4
    rw [inner_add_left] at h5
    rw [add_apply, add_apply, inner_add_right, inner_add_right,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, h4, ← h5, h6]
    ring
  have h4 : IsOffDiag p₀ (S + star S) := by
    have h5 : IsOffDiag p₀ (star S) := by
      have h6 := congrArg star (ho X)
      rwa [star_add, star_mul, star_mul, hp.isSelfAdjoint.star_eq, add_comm] at h6
    have h6 : p₀ * S + S * p₀ = S := ho X
    have h7 : p₀ * star S + star S * p₀ = star S := h5
    change p₀ * (S + star S) + (S + star S) * p₀ = S + star S
    rw [mul_add, add_mul, add_add_add_comm, h6, h7]
  have h5 := hL.apply_eq h4 h3
  rw [map_zero] at h5
  intro x y
  have h6 : star S = -S := eq_neg_of_add_eq_zero_right h5.symm
  change ⟪S x, y⟫_ℂ = -⟪x, S y⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, h6,
    neg_apply, inner_neg_right]

/-! ### The transformation -/

omit [CompleteSpace E] hT hp in
/-- `p₀` commutes with `T + V` if it commutes with `V`. -/
theorem map_mem_addOn {V : T.domain →ₗ[ℂ] E}
    (hV : ∀ (x : T.domain) (hx : p₀ x ∈ T.domain), V ⟨p₀ x, hx⟩ = p₀ (V x)) {x y : E}
    (hxy : (x, y) ∈ (addOn T V).graph) : (p₀ x, p₀ y) ∈ (addOn T V).graph := by
  obtain ⟨hd, rfl⟩ := mem_graph_addOn.mp hxy
  obtain ⟨⟨z, hz⟩, rfl, h1⟩ := (LinearPMap.mem_graph_iff _).mp (h.map_mem (T.mem_graph ⟨x, hd⟩))
  exact mem_graph_addOn.mpr ⟨hz, by rw [h1, hV ⟨x, hd⟩ hz, map_add]⟩

/-- The transformation in terms of the bounded operators from the domain, with the norm
`max (‖x‖, ‖(T - c) x‖ / s)`, `s = r + Δ`, to the space. -/
private theorem exists_generator (hr : 0 ≤ r) (hΔ : 0 < Δ) {s : ℂ} (hsdef : s = ((r + Δ : ℝ) : ℂ))
    (hs0 : s ≠ 0) {V : scaledGraph T c s →L[ℂ] E} (hVs : V ∈ symmetricHom T c s) {v : ℝ}
    (hVn : ‖V‖ ≤ v) (hv : 10 * v ≤ Δ) :
    ∃ (S : intertwinerAlgebra (scaledIncl T c s)) (Y : scaledGraph T c s →L[ℂ] E),
      S ∈ skewHom T c s ∧ h.domainPinching s Y ∈ symmetricHom T c s ∧
      IsOffDiag p₀ (onSpace S) ∧ ‖S‖ ≤ 2 * v / Δ ∧ ‖h.domainPinching s Y‖ ≤ 2 * v ∧
      ‖h.domainPinching s Y - h.domainPinching s V‖ ≤ 20 * v ^ 2 / Δ ∧
      NormedSpace.exp S • (scaledOp T c s + V) =
        MulOpposite.op (NormedSpace.exp S) • (scaledOp T c s + h.domainPinching s Y) ∧
      ∃ S₁ : intertwinerAlgebra (scaledIncl T c s), S₁ ∈ skewHom T c s ∧
        IsOffDiag p₀ (onSpace S₁) ∧
        (∀ z, scaledOp T c s (onDomain S₁ z) - onSpace S₁ (scaledOp T c s z) =
          V z - h.domainPinching s V z) ∧
        ‖h.domainPinching s Y - (h.domainPinching s V + (1 / 2 : ℂ) •
          h.domainPinching s (bimoduleLie S₁ (V + h.domainPinching s V)))‖ ≤
            200 * v ^ 3 / Δ ^ 2 := by
  have hP := h.exists_blockSplitting hT hp hr hΔ
  rw [← hsdef] at hP
  obtain ⟨P, hB, hd, -, ho⟩ := hP
  have : CompleteSpace (scaledGraph T c s) :=
    (isClosed_scaledGraph hT.isClosed).completeSpace_coe
  have hθ : 5 * (1 + 1) * Δ⁻¹ * ‖V‖ ≤ 1 := by
    rw [mul_right_comm, ← div_eq_mul_inv, div_le_one hΔ]
    linarith
  obtain ⟨Y, h1, h2, h3, h4, h5, h7, h6⟩ := P.exists_bimodule_transformation hB hθ
    (d := 1) zero_le_one (fun X ↦ by rw [hd, one_mul]; exact h.norm_domainPinching_le hp s X)
    (I := skewHom T c s) (fun S hS X hX ↦ bimoduleLie_mem_symmetricHom hS hX)
    (fun X hX ↦ hd ▸ h.domainPinching_mem_symmetricHom hp hX)
    (fun X hX ↦ h.prim_mem_skewHom hT hp hr hΔ hs0 hd ho hX) isClosed_symmetricHom hVs
  rw [hd] at h2 h4 h5 h6 h7
  refine ⟨P.prim Y, Y, h1, h2, ho Y, h3.trans ?_, h4.trans ?_, h5.trans ?_, h6, P.prim V,
    h.prim_mem_skewHom hT hp hr hΔ hs0 hd ho hVs, ho V, fun z ↦ ?_, h7.trans ?_⟩
  · rw [div_eq_mul_inv, mul_right_comm]
    gcongr
  · rw [mul_one]
    gcongr
  · calc 2 * 1 * ‖V‖ * (5 * (1 + 1) * Δ⁻¹ * ‖V‖) = 20 * ‖V‖ ^ 2 / Δ := by ring
      _ ≤ _ := by gcongr
  · rw [← hd]
    exact congrArg (fun Y : scaledGraph T c s →L[ℂ] E ↦ Y z)
      (mem_graph_bimoduleDerivation.mp (P.mem_graph V))
  · calc 2 * 1 * ‖V‖ * (5 * (1 + 1) * Δ⁻¹ * ‖V‖) ^ 2 = 200 * ‖V‖ ^ 3 / Δ ^ 2 := by ring
      _ ≤ _ := by gcongr

/-- **The Schrieffer–Wolff transformation for a relatively bounded perturbation.** Let `T` be
self-adjoint, `p₀` a projection that separates the spectrum of `T` in `[c - r, c + r]` from the rest
with the gap `Δ`, and `V` a symmetric operator on the domain of `T` with
`‖V x‖ ≤ a ‖x‖ + b ‖(T - c) x‖`. If `v = a + b (r + Δ)` satisfies `10 v ≤ Δ`, there are a bounded
antihermitian block-off-diagonal `S` and a symmetric block-diagonal `K` on the domain of `T` with
`e^S (T + V) e^{-S} = T + K`, see `ManyBody.IsBlockDiagonalization`. With
`|x| = max (‖x‖, ‖(T - c) x‖ / (r + Δ))`, the bounds are `‖S‖ ≤ 2 v / Δ` and `‖K x‖ ≤ 2 v |x|`, and
`K` differs from the block-diagonal part of `V` by at most `(20 v² / Δ) |x|`.

**The effective Hamiltonian to second order.** There is a bounded antihermitian block-off-diagonal
`S₁` with `[T, S₁] = V_od` such that, on the range of `p₀`,
`K = p₀ V p₀ + (1 / 2) p₀ [S₁, V_od] p₀` up to `200 v³ / Δ²`. Source: arXiv:1105.0675, `Heff` and
`H1`, lines 981 and 1003, for matrices and without the bound. -/
theorem exists_isBlockDiagonalization (hr : 0 ≤ r) (hΔ : 0 < Δ) {V : T.domain →ₗ[ℂ] E}
    (hs : ∀ x y : T.domain, ⟪V x, y⟫_ℂ = ⟪(x : E), V y⟫_ℂ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hV : ∀ x, ‖V x‖ ≤ a * ‖(x : E)‖ + b * ‖T x - (c : ℂ) • (x : E)‖)
    (hv : 10 * (a + b * (r + Δ)) ≤ Δ) :
    ∃ (S : E →L[ℂ] E) (K : T.domain →ₗ[ℂ] E), IsBlockDiagonalization T p₀ V S K ∧
      ‖S‖ ≤ 2 * (a + b * (r + Δ)) / Δ ∧
      (∀ x, ‖K x‖ ≤ 2 * (a + b * (r + Δ)) *
        max ‖(x : E)‖ ((r + Δ)⁻¹ * ‖T x - (c : ℂ) • (x : E)‖)) ∧
      (∀ (x : T.domain) (hx : p₀ x ∈ T.domain),
        ‖K x - (p₀ (V ⟨p₀ x, hx⟩) + (V (x - ⟨p₀ x, hx⟩) - p₀ (V (x - ⟨p₀ x, hx⟩))))‖ ≤
          20 * (a + b * (r + Δ)) ^ 2 / Δ *
            max ‖(x : E)‖ ((r + Δ)⁻¹ * ‖T x - (c : ℂ) • (x : E)‖)) ∧
      ∃ S₁ : E →L[ℂ] E, star S₁ = -S₁ ∧ IsOffDiag p₀ S₁ ∧
        ∀ x : T.domain, p₀ x = x → ∃ hx : S₁ x ∈ T.domain,
          T ⟨S₁ x, hx⟩ = S₁ (T x) + (V x - p₀ (V x)) ∧
          ‖K x - (p₀ (V x) + (1 / 2 : ℂ) • p₀ (S₁ (V x) - V ⟨S₁ x, hx⟩))‖ ≤
            200 * (a + b * (r + Δ)) ^ 3 / Δ ^ 2 * ‖(x : E)‖ := by
  have hR : 0 < r + Δ := by positivity
  obtain ⟨s, hsdef⟩ : ∃ s : ℂ, s = ((r + Δ : ℝ) : ℂ) := ⟨_, rfl⟩
  have hsn : ‖s‖ = r + Δ := by rw [hsdef, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hs0 : s ≠ 0 := norm_pos_iff.mp (hsn ▸ hR)
  have : CompleteSpace (scaledGraph T c s) :=
    (isClosed_scaledGraph hT.isClosed).completeSpace_coe
  set v := a + b * (r + Δ) with hvdef
  have hv0 : 0 ≤ v := by positivity
  obtain ⟨S, Y, hSs, hKs, ho, hSn, hKn, hK1, hconj, S₁, hS₁, ho₁, hS₁T, hK2⟩ :=
    h.exists_generator hT hp hr hΔ hsdef hs0 (V := ofRelBounded T c s V hV ha hb)
      (fun z z' ↦ hs ⟨_, (apply_scaledIncl z).choose⟩ ⟨_, (apply_scaledIncl z').choose⟩)
      ((norm_ofRelBounded_le hV ha hb).trans_eq (by rw [hsn])) hv
  have hneg := exp_neg_smul_eq hconj
  -- the operator `K`
  set K := toDomainMap c hs0 (h.domainPinching s Y) with hK
  have hnorm : ∀ (X : scaledGraph T c s →L[ℂ] E) {k : ℝ}, ‖X‖ ≤ k → ∀ x : T.domain,
      ‖toDomainMap c hs0 X x‖ ≤
        k * max ‖(x : E)‖ ((r + Δ)⁻¹ * ‖T x - (c : ℂ) • (x : E)‖) := fun X k hX x ↦ by
    rw [← hsn]
    exact (norm_toDomainMap_le hs0 X x).trans (by gcongr)
  have hproj : ∀ (x : T.domain) (hx : p₀ x ∈ T.domain),
      toScaledGraph T c hs0 ⟨p₀ x, hx⟩ = h.domainProj s (toScaledGraph T c hs0 x) := fun x hx ↦
    scaledGraph_ext hs0 rfl
  have hKsym : ∀ x y : T.domain, ⟪K x, y⟫_ℂ = ⟪(x : E), K y⟫_ℂ := fun x y ↦
    hKs (toScaledGraph T c hs0 x) (toScaledGraph T c hs0 y)
  have hstar : ∀ S ∈ skewHom T c s, star (onSpace S) = -onSpace S := fun S hS ↦ by
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hS y x,
      neg_apply, inner_neg_right]
  refine ⟨onSpace S, K, ⟨⟨hstar S hSs, fun {x y} ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩, hKsym,
    ?_, ?_⟩, ho, fun x hx ↦ ?_⟩, (norm_onSpace_le S).trans hSn, hnorm (h.domainPinching s Y) hKn,
    fun x hx ↦ ?_, onSpace S₁, hstar S₁ hS₁, ho₁, fun x hx ↦ ?_⟩
  · have h1 := mem_graph_addOn_of_smul_eq hs0 (V := ofRelBounded T c s V hV ha hb) hconj hxy
    rwa [onSpace_exp] at h1
  · have h1 := mem_graph_addOn_of_smul_eq hs0 (K := ofRelBounded T c s V hV ha hb) hneg hxy
    have h2 : ∀ x, NormedSpace.exp (-onSpace S) (NormedSpace.exp (onSpace S) x) = x := fun x ↦ by
      let _ : NormedAlgebra ℚ (E →L[ℂ] E) := NormedAlgebra.restrictScalars ℚ ℂ _
      rw [← mul_apply_eq_comp, ← NormedSpace.exp_add_of_commute
        (Commute.neg_left (Commute.refl _)), neg_add_cancel, NormedSpace.exp_zero,
        one_apply_eq_self]
    rwa [onSpace_exp, map_neg, h2, h2] at h1
  · refine isSelfAdjoint_addOn_of_sub hT hs hb ?_ hV
    nlinarith
  · have hk : 2 * v * (r + Δ)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hR]
      linarith
    refine isSelfAdjoint_addOn_of_sub hT hKsym (a := 2 * v) (c := c) (by positivity) hk fun x ↦
      (hnorm (h.domainPinching s Y) hKn x).trans ?_
    rw [mul_assoc (2 * v), ← mul_add]
    gcongr
    exact max_le_add_of_nonneg (norm_nonneg _) (by positivity)
  · rw [hK, toDomainMap_apply, hproj, toDomainMap_apply,
      h.domainPinching_domainProj hp.isIdempotentElem]
  · refine le_trans (le_of_eq (congrArg norm ?_)) (hnorm _ hK1 x)
    rw [hK, toDomainMap_apply, toDomainMap_apply]
    change _ = h.domainPinching s Y _ - h.domainPinching s _ _
    rw [domainPinching_apply, ← hproj x hx]
    rfl
  · set z := toScaledGraph T c hs0 x with hz
    have hz1 : h.domainProj s z = z := scaledGraph_ext hs0 hx
    have hz2 : (onDomain S₁ z).val.1 = onSpace S₁ x := incl_onDomain S₁ z
    obtain ⟨h1, h2⟩ := apply_scaledIncl (onDomain S₁ z)
    have h3 : onSpace S₁ x ∈ T.domain := hz2 ▸ h1
    have h4 : T ⟨onSpace S₁ x, h3⟩ = scaledOp T c s (onDomain S₁ z) := by
      rw [← h2]
      congr 2
      exact hz2.symm
    have hD : ∀ X : scaledGraph T c s →L[ℂ] E, h.domainPinching s X z = p₀ (X z) := fun X ↦ by
      rw [domainPinching_apply, hz1, sub_self, map_zero, map_zero, sub_self, add_zero]
    have hVz : ofRelBounded T c s V hV ha hb z = V x := rfl
    have hVS : ofRelBounded T c s V hV ha hb (onDomain S₁ z) = V ⟨onSpace S₁ x, h3⟩ := by
      rw [ofRelBounded_apply _ _ _ _ h1]
      congr 2
    have hpp := apply_apply hp
    have h5 : p₀ (onSpace S₁ x) = 0 := by
      have h6 := congrArg (fun A : E →L[ℂ] E ↦ A x) ho₁.mul_left_eq
      change p₀ (onSpace S₁ x) = onSpace S₁ (x - p₀ x) at h6
      rw [h6, hx, sub_self, map_zero]
    have h6 : ∀ y, p₀ (onSpace S₁ (p₀ y)) = 0 := fun y ↦ by
      have h7 := congrArg (fun A : E →L[ℂ] E ↦ A (p₀ y)) ho₁.mul_left_eq
      change p₀ (onSpace S₁ (p₀ y)) = onSpace S₁ (p₀ y - p₀ (p₀ y)) at h7
      rw [h7, hpp, sub_self, map_zero]
    have h7 : p₀ (h.domainPinching s (ofRelBounded T c s V hV ha hb) (onDomain S₁ z)) = 0 := by
      rw [← h.domainPinching_domainProj hp.isIdempotentElem]
      have h8 : h.domainProj s (onDomain S₁ z) = 0 := scaledGraph_ext hs0 (by
        change p₀ (onDomain S₁ z).val.1 = 0
        rw [hz2, h5])
      rw [h8, map_zero]
    refine ⟨h3, ?_, ?_⟩
    · have h8 := hS₁T z
      rw [← h4, scaledOp_toScaledGraph, hD, hVz] at h8
      rw [← h8, add_sub_cancel]
    · have h8 := hnorm _ hK2 x
      have h9 : max ‖(x : E)‖ ((r + Δ)⁻¹ * ‖T x - (c : ℂ) • (x : E)‖) = ‖(x : E)‖ := by
        refine max_eq_left ((inv_mul_le_iff₀ hR).mpr ((h.norm_sub_le (T.mem_graph x) hx).trans ?_))
        gcongr
        linarith
      rw [h9] at h8
      refine le_trans (le_of_eq (congrArg norm ?_)) h8
      rw [hK, toDomainMap_apply, toDomainMap_apply, ← hz, sub_apply, add_apply, smul_apply, hD, hD,
        hD, hVz]
      congr 3
      change _ = p₀ (onSpace S₁ (ofRelBounded T c s V hV ha hb z +
        h.domainPinching s (ofRelBounded T c s V hV ha hb) z) -
          (ofRelBounded T c s V hV ha hb (onDomain S₁ z) +
            h.domainPinching s (ofRelBounded T c s V hV ha hb) (onDomain S₁ z)))
      rw [hD, hVz, hVS, map_sub, map_sub, map_add, map_add, map_add, h6, h7, add_zero, add_zero]

omit [CompleteSpace E] hT hp in
/-- **The gap of the transformed operator.** If `K` commutes with `p₀` and
`‖K x‖ ≤ k max (‖x‖, ‖(T - c) x‖ / (r + Δ))` with `k ≤ r + Δ`, then `p₀` separates the spectrum of
`T + K` in `[c - r - k, c + r + k]` from the rest with the gap `Δ - 2 k`. -/
theorem addOn_of_norm_le_max (hr : 0 ≤ r) (hΔ : 0 < Δ) {K : T.domain →ₗ[ℂ] E}
    (hK : ∀ (x : T.domain) (hx : p₀ x ∈ T.domain), K ⟨p₀ x, hx⟩ = p₀ (K x)) {k : ℝ}
    (hk : k ≤ r + Δ)
    (hn : ∀ x, ‖K x‖ ≤ k * max ‖(x : E)‖ ((r + Δ)⁻¹ * ‖T x - (c : ℂ) • (x : E)‖)) :
    IsSpectralSeparation (addOn T K) p₀ c (r + k) (Δ - 2 * k) := by
  have hR : 0 < r + Δ := by positivity
  refine ⟨h.map_mem_addOn hK, fun {x y} hxy hx ↦ ?_, fun {x y} hxy hx ↦ ?_⟩
  · obtain ⟨hd, rfl⟩ := mem_graph_addOn.mp hxy
    have h1 := h.norm_sub_le (T.mem_graph ⟨x, hd⟩) hx
    have h2 : (r + Δ)⁻¹ * ‖T ⟨x, hd⟩ - (c : ℂ) • x‖ ≤ ‖x‖ := by
      rw [inv_mul_le_iff₀ hR]
      exact h1.trans (by gcongr; linarith)
    have h3 := hn ⟨x, hd⟩
    simp only [max_eq_left h2] at h3
    rw [add_sub_right_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add h1 h3)
  · obtain ⟨hd, rfl⟩ := mem_graph_addOn.mp hxy
    have h1 := h.le_norm_sub (T.mem_graph ⟨x, hd⟩) hx
    have h2 : ‖x‖ ≤ (r + Δ)⁻¹ * ‖T ⟨x, hd⟩ - (c : ℂ) • x‖ := by rwa [le_inv_mul_iff₀ hR]
    have h3 := hn ⟨x, hd⟩
    simp only [max_eq_right h2] at h3
    have h4 := norm_sub_le_norm_add (T ⟨x, hd⟩ - (c : ℂ) • x) (K ⟨x, hd⟩)
    rw [add_sub_right_comm]
    refine le_trans ?_ h4
    have h5 : (r + Δ - k) * ‖x‖ ≤ (r + Δ - k) * ((r + Δ)⁻¹ * ‖T ⟨x, hd⟩ - (c : ℂ) • x‖) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have h6 : (r + Δ - k) * ((r + Δ)⁻¹ * ‖T ⟨x, hd⟩ - (c : ℂ) • x‖) =
        ‖T ⟨x, hd⟩ - (c : ℂ) • x‖ - k * ((r + Δ)⁻¹ * ‖T ⟨x, hd⟩ - (c : ℂ) • x‖) := by
      rw [sub_mul, mul_inv_cancel_left₀ hR.ne']
    have h7 : (r + k + (Δ - 2 * k)) * ‖x‖ = (r + Δ - k) * ‖x‖ := by ring
    linarith

omit [CompleteSpace E] hT hp in
/-- **A block-diagonal perturbation.** If `V` commutes with `p₀` and
`‖V x‖ ≤ a ‖x‖ + b ‖(T - c) x‖` with `b ≤ 1`, then `p₀` separates the spectrum of `T + V` in
`[c - r', c + r']`, `r' = r + a + b r`, from the rest with the gap `Δ - 2 a - b (2 r + Δ)`. -/
theorem addOn_of_norm_le_add {V : T.domain →ₗ[ℂ] E}
    (hV : ∀ (x : T.domain) (hx : p₀ x ∈ T.domain), V ⟨p₀ x, hx⟩ = p₀ (V x)) {a b : ℝ}
    (hb0 : 0 ≤ b) (hb : b ≤ 1)
    (hn : ∀ x, ‖V x‖ ≤ a * ‖(x : E)‖ + b * ‖T x - (c : ℂ) • (x : E)‖) :
    IsSpectralSeparation (addOn T V) p₀ c (r + a + b * r) (Δ - 2 * a - b * (2 * r + Δ)) := by
  refine ⟨h.map_mem_addOn hV, fun {x y} hxy hx ↦ ?_, fun {x y} hxy hx ↦ ?_⟩
  · obtain ⟨hd, rfl⟩ := mem_graph_addOn.mp hxy
    have h1 := h.norm_sub_le (T.mem_graph ⟨x, hd⟩) hx
    have h2 := mul_le_mul_of_nonneg_left h1 hb0
    have h3 := norm_add_le (T ⟨x, hd⟩ - (c : ℂ) • x) (V ⟨x, hd⟩)
    have h4 := hn ⟨x, hd⟩
    simp only at h4
    rw [add_sub_right_comm]
    linarith
  · obtain ⟨hd, rfl⟩ := mem_graph_addOn.mp hxy
    have h1 := mul_le_mul_of_nonneg_left (h.le_norm_sub (T.mem_graph ⟨x, hd⟩) hx)
      (sub_nonneg.mpr hb)
    have h3 := norm_sub_le_norm_add (T ⟨x, hd⟩ - (c : ℂ) • x) (V ⟨x, hd⟩)
    have h4 := hn ⟨x, hd⟩
    simp only at h4
    rw [add_sub_right_comm]
    linarith

/-- **Smallness only of the part that couples the blocks.** Let `V` be symmetric and block-diagonal
with `‖V x‖ ≤ a ‖x‖ + b ‖(T - c) x‖`, and `W` symmetric with
`‖W x‖ ≤ a' ‖x‖ + b' ‖(T - c) x‖`. The perturbation `V` changes only the gap, to
`Δ' = Δ - 2 a - b (2 r + Δ)`. If `Δ' > 0` and `v = a' + b' (r + Δ)` satisfies `10 v ≤ Δ'`, there is
a transformation `e^S (T + V + W) e^{-S} = T + V + K` with `‖S‖ ≤ 2 v / Δ'` and
`‖K x‖ ≤ 2 v |x|`, and `K` differs from the block-diagonal part of `W`, which vanishes if `W` is
block-off-diagonal, by at most `(20 v² / Δ') |x|`. Here
`|x| = max (‖x‖, ‖(T + V - c) x‖ / R)` with `R = (1 - b) (r + Δ) - a`. -/
theorem exists_isBlockDiagonalization_add (hr : 0 ≤ r) (hΔ : 0 < Δ) {V W : T.domain →ₗ[ℂ] E}
    (hVs : ∀ x y : T.domain, ⟪V x, y⟫_ℂ = ⟪(x : E), V y⟫_ℂ)
    (hVp : ∀ (x : T.domain) (hx : p₀ x ∈ T.domain), V ⟨p₀ x, hx⟩ = p₀ (V x)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hV : ∀ x, ‖V x‖ ≤ a * ‖(x : E)‖ + b * ‖T x - (c : ℂ) • (x : E)‖)
    (hWs : ∀ x y : T.domain, ⟪W x, y⟫_ℂ = ⟪(x : E), W y⟫_ℂ) {a' b' : ℝ} (ha' : 0 ≤ a')
    (hb' : 0 ≤ b') (hW : ∀ x, ‖W x‖ ≤ a' * ‖(x : E)‖ + b' * ‖T x - (c : ℂ) • (x : E)‖)
    {Δ' v R : ℝ} (hΔ' : Δ' = Δ - 2 * a - b * (2 * r + Δ)) (h0 : 0 < Δ')
    (hv : v = a' + b' * (r + Δ)) (hv' : 10 * v ≤ Δ') (hR : R = (1 - b) * (r + Δ) - a) :
    ∃ (S : E →L[ℂ] E) (K : T.domain →ₗ[ℂ] E), IsBlockDiagonalization T p₀ (V + W) S (V + K) ∧
      ‖S‖ ≤ 2 * v / Δ' ∧
      (∀ x, ‖K x‖ ≤ 2 * v * max ‖(x : E)‖ (R⁻¹ * ‖T x + V x - (c : ℂ) • (x : E)‖)) ∧
      ∀ (x : T.domain) (hx : p₀ x ∈ T.domain),
        ‖K x - (p₀ (W ⟨p₀ x, hx⟩) + (W (x - ⟨p₀ x, hx⟩) - p₀ (W (x - ⟨p₀ x, hx⟩))))‖ ≤
          20 * v ^ 2 / Δ' * max ‖(x : E)‖ (R⁻¹ * ‖T x + V x - (c : ℂ) • (x : E)‖) := by
  have hb1 : b < 1 := by
    by_contra hb1
    nlinarith
  have hb2 : 0 < 1 - b := by linarith
  have hT' : IsSelfAdjoint (addOn T V) := isSelfAdjoint_addOn_of_sub hT hVs hb hb1 hV
  have h' := h.addOn_of_norm_le_add hVp hb hb1.le hV
  rw [← hΔ'] at h'
  have hRe : r + a + b * r + Δ' = R := by rw [hΔ', hR]; ring
  have hve : a' + b' * a / (1 - b) + b' / (1 - b) * R = v := by
    rw [hR, hv]
    field_simp
    ring
  have hW' : ∀ x : (addOn T V).domain, ‖W x‖ ≤ (a' + b' * a / (1 - b)) * ‖(x : E)‖ +
      b' / (1 - b) * ‖addOn T V x - (c : ℂ) • (x : E)‖ := fun x ↦ by
    have h1 := norm_sub_le_norm_add (T x - (c : ℂ) • (x : E)) (V x)
    have h2 : ‖T x - (c : ℂ) • (x : E)‖ ≤
        (1 - b)⁻¹ * (‖T x - (c : ℂ) • (x : E) + V x‖ + a * ‖(x : E)‖) := by
      rw [le_inv_mul_iff₀ hb2]
      linarith [hV x]
    have h3 : addOn T V x - (c : ℂ) • (x : E) = T x - (c : ℂ) • (x : E) + V x :=
      add_sub_right_comm _ _ _
    rw [h3]
    refine (hW x).trans ((add_le_add_right (mul_le_mul_of_nonneg_left h2 hb') _).trans_eq ?_)
    ring
  obtain ⟨S, K, h1, h2, h3, h4, -⟩ := h'.exists_isBlockDiagonalization hT' hp (V := W)
    (by positivity) h0 hWs (a := a' + b' * a / (1 - b)) (b := b' / (1 - b)) (by positivity)
    (by positivity) hW' (by rwa [hRe, hve])
  rw [hRe, hve] at h2 h3 h4
  obtain ⟨K', hK'⟩ : ∃ K' : T.domain →ₗ[ℂ] E, K' = K := ⟨K, rfl⟩
  subst hK'
  have h5 : ∀ x y : T.domain, ⟪K' x, y⟫_ℂ = ⟪(x : E), K' y⟫_ℂ := h1.symm
  have h6 : ∀ (x : T.domain) (hx : p₀ x ∈ T.domain), K' ⟨p₀ x, hx⟩ = p₀ (K' x) := h1.map_proj
  refine ⟨S, K', ⟨⟨h1.star_eq, fun {x y} ↦ ?_, fun x y ↦ ?_, ?_, ?_⟩, h1.isOffDiag, fun x hx ↦ ?_⟩,
    h2, h3, h4⟩
  · rw [← addOn_addOn V W, ← addOn_addOn V K']
    exact h1.mem_graph_iff
  · rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, hVs, h5]
  · rw [← addOn_addOn V W]
    exact h1.isSelfAdjoint_perturbed
  · rw [← addOn_addOn V K']
    exact h1.isSelfAdjoint_effective
  · rw [LinearMap.add_apply, LinearMap.add_apply, map_add, hVp, h6]

end IsSpectralSeparation

end ManyBody
