/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.Perturbation
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# The Schrieffer–Wolff transformation of an unbounded self-adjoint operator

Let `T` be a self-adjoint operator with a domain on a Hilbert space `E`, `V` a bounded self-adjoint
operator, and `p₀` a projection that reduces `T`, such that `‖(T - c) x‖ ≤ r ‖x‖` on the range of
`p₀` and `‖(T - c) x‖ ≥ (r + Δ) ‖x‖` on the part of the domain in its kernel
(`ManyBody.IsSpectralSeparation`): `p₀` is the spectral projection of `T` for the spectrum in the
interval `[c - r, c + r]`, and the rest of the spectrum has distance at least `Δ` from the interval.

* The commutator with `T` is a closed skew-symmetric derivation of the bounded operators
  (`ManyBody.operatorDerivation`), and has on the block-off-diagonal operators an inverse of norm
  at most `1 / Δ` (`ManyBody.IsSpectralSeparation.exists_derivationInverse`). Hence all of
  `LGTLean.Net.SchriefferWolff.Perturbation` applies for `5 ‖ε V‖ ≤ Δ`.
* The unitary `e^S` maps the domain of `T` onto itself, and `e^S (T + ε V) e^{-S} = T + B(ε)` there,
  with `B(ε)` bounded, self-adjoint and commuting with `p₀`
  (`ManyBody.SchriefferWolff.mem_graph_exp_iff`).
* `P = e^{-S} p₀ e^S` is the spectral projection of `T + ε V` for the spectrum in
  `[c - r - δ, c + r + δ]`, `δ = (13 / 8) ‖ε V‖`, and the rest of the spectrum has distance at least
  `Δ - 2 δ > 0` from this interval
  (`ManyBody.SchriefferWolff.isSpectralSeparation_perturbed`). These properties determine `P`
  (`ManyBody.IsSpectralSeparation.unique`).
* If `T` is the scalar `c` on `p₀`, the eigenvectors of `T + ε V` for eigenvalues `z` with
  `|z - c| < Δ - δ` are the vectors `e^{-S} φ` with `φ` in the range of `p₀` and
  `(c + p₀ B(ε) p₀) φ = z φ` (`ManyBody.SchriefferWolff.eigenvector_iff`), and the second order is
  `-p₀ V R V p₀` with the reduced resolvent `R` of `T`
  (`ManyBody.SchriefferWolff.effectiveCoeff_two_eq_resolvent`).

Statements on `T` are in terms of its graph: `(x, y) ∈ T.graph` says that `x` is in the domain and
`T x = y`. A bounded operator is the case of the full domain, where the derivation is
`ManyBody.innerDerivation` (`ManyBody.operatorDerivation_toPMap`).

The file states no gauge theory and belongs in QICLean.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, lines 768–1090, for finite matrices. The extension to unbounded `H₀` is not
in the source.

## Main definitions

* `ManyBody.operatorDerivation` — the commutator with an operator with a domain.
* `ManyBody.IsSpectralSeparation` — the spectral projection for an interval, with a margin.
-/

open Finset
open scoped InnerProductSpace

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ### The commutator with an operator with a domain -/

section Derivation

variable {T : E →ₗ.[ℂ] E}

/-- The pairs `(X, Y)` of bounded operators such that `X` maps the domain of `T` to itself and
`T X x - X T x = Y x` there. -/
def commutatorGraph (T : E →ₗ.[ℂ] E) : Submodule ℂ ((E →L[ℂ] E) × (E →L[ℂ] E)) where
  carrier := {Z | ∀ x y, (x, y) ∈ T.graph → (Z.1 x, Z.1 y + Z.2 x) ∈ T.graph}
  zero_mem' x y _ := by
    simp only [Prod.fst_zero, Prod.snd_zero, zero_apply, add_zero]
    exact T.graph.zero_mem
  add_mem' {Z W} hZ hW x y h := by
    have h1 := T.graph.add_mem (hZ x y h) (hW x y h)
    rw [Prod.mk_add_mk] at h1
    convert h1 using 2
    simp only [Prod.fst_add, Prod.snd_add, add_apply]
    abel
  smul_mem' a Z hZ x y h := by
    have h1 := T.graph.smul_mem a (hZ x y h)
    rwa [Prod.smul_mk, smul_add] at h1

/-- **The derivation `X ↦ [T, X]`** of the bounded operators, for an operator `T` with a dense
domain. Its domain consists of the bounded operators `X` that map the domain of `T` to itself and
for which `T X - X T` is bounded there. -/
noncomputable def operatorDerivation (T : E →ₗ.[ℂ] E) :
    (E →L[ℂ] E) →ₗ.[ℂ] (E →L[ℂ] E) :=
  (commutatorGraph T).toLinearPMap

theorem graph_operatorDerivation (hd : Dense (T.domain : Set E)) :
    (operatorDerivation T).graph = commutatorGraph T := by
  refine Submodule.toLinearPMap_graph_eq _ ?_
  rintro ⟨X, Y⟩ h (rfl : X = 0)
  refine ContinuousLinearMap.ext_on (s := T.domain) (by simpa using hd) fun x hx ↦ ?_
  have h1 := h x (T ⟨x, hx⟩) (T.mem_graph ⟨x, hx⟩)
  simp only [zero_apply, zero_add] at h1 ⊢
  exact T.graph_fst_eq_zero_snd h1 rfl

theorem mem_graph_operatorDerivation (hd : Dense (T.domain : Set E)) {X Y : E →L[ℂ] E} :
    (X, Y) ∈ (operatorDerivation T).graph ↔
      ∀ x y, (x, y) ∈ T.graph → (X x, X y + Y x) ∈ T.graph := by
  rw [graph_operatorDerivation hd]
  rfl

/-- The commutator with a closed operator is a closed derivation. -/
theorem isClosedDerivation_operatorDerivation (hd : Dense (T.domain : Set E)) (hT : T.IsClosed) :
    IsClosedDerivation (operatorDerivation T) where
  isClosed := by
    rw [LinearPMap.IsClosed, graph_operatorDerivation hd]
    have h : (commutatorGraph T : Set ((E →L[ℂ] E) × (E →L[ℂ] E))) =
        ⋂ (z : T.graph), {Z | (Z.1 z.val.1, Z.1 z.val.2 + Z.2 z.val.1) ∈ T.graph} := by
      ext Z
      simp only [Set.mem_iInter, Subtype.forall, Prod.forall, Set.mem_ofPred_eq]
      rfl
    rw [h]
    exact isClosed_iInter fun z ↦ IsClosed.preimage (by fun_prop) hT
  one_mem := by
    rw [mem_graph_operatorDerivation hd]
    intro x y h
    simpa using h
  leibniz {X Y X' Y'} hX hY := by
    rw [mem_graph_operatorDerivation hd] at *
    change ∀ x y, _ → (_, (X * Y) y + (X' * Y + X * Y') x) ∈ _
    intro x y h
    have h1 := hX _ _ (hY _ _ h)
    rw [map_add, add_assoc] at h1
    rwa [mul_apply_eq_comp, mul_apply_eq_comp, add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      add_comm (X' _)]

variable [CompleteSpace E]

/-- For a bounded operator, defined everywhere, the derivation is `X ↦ [H₀, X]`. -/
theorem operatorDerivation_toPMap (H₀ : E →L[ℂ] E) :
    operatorDerivation ((H₀ : E →ₗ[ℂ] E).toPMap ⊤) = innerDerivation H₀ := by
  have hg : ∀ x y : E, (x, y) ∈ ((H₀ : E →ₗ[ℂ] E).toPMap ⊤).graph ↔ H₀ x = y := fun x y ↦ by
    rw [LinearPMap.mem_graph_iff]
    exact ⟨by rintro ⟨z, rfl, h⟩; exact h, fun h ↦ ⟨⟨x, trivial⟩, rfl, h⟩⟩
  refine LinearPMap.eq_of_eq_graph (Submodule.ext ?_)
  rintro ⟨X, Y⟩
  rw [mem_graph_operatorDerivation (by simp), mem_graph_innerDerivation]
  constructor
  · intro h
    ext x
    have h1 := (hg _ _).mp (h x _ ((hg _ _).mpr rfl))
    rw [Ring.lie_def, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, h1, add_sub_cancel_left]
  · rintro rfl x y h
    rw [hg] at h ⊢
    rw [← h, Ring.lie_def, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, add_sub_cancel]

theorem _root_.IsSelfAdjoint.mem_graph_iff_inner (hT : IsSelfAdjoint T) {x y : E} :
    (x, y) ∈ T.graph ↔ ∀ a b, (a, b) ∈ T.graph → ⟪b, x⟫_ℂ = ⟪a, y⟫_ℂ := by
  have h := LinearPMap.adjoint_graph_eq_graph_adjoint hT.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hT] at h
  have h1 : (x, y) ∈ T.graph ↔ (x, y) ∈ T.graph.adjoint := by rw [← h]
  rw [h1, Submodule.mem_adjoint_iff]
  simp only [sub_eq_zero]

/-- The commutator with a self-adjoint operator is skew-symmetric. -/
theorem isSkewSymmetric_operatorDerivation (hT : IsSelfAdjoint T) :
    IsSkewSymmetric (operatorDerivation T) := by
  intro X Y h
  rw [mem_graph_operatorDerivation hT.dense_domain] at *
  intro x y hxy
  rw [hT.mem_graph_iff_inner]
  intro a b hab
  have h1 := hT.mem_graph_iff_inner.mp hxy _ _ (h a b hab)
  rw [inner_add_left] at h1
  rw [neg_apply, inner_add_right, inner_neg_right, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right, ← h1]
  ring

omit [CompleteSpace E] in
/-- The graph of `T + f` for `f` defined everywhere. -/
theorem _root_.LinearPMap.mem_graph_vadd_iff {f : E →ₗ[ℂ] E} {x y : E} :
    (x, y) ∈ (f +ᵥ T).graph ↔ (x, y - f x) ∈ T.graph := by
  rw [LinearPMap.mem_graph_iff, LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨z, rfl, h⟩
    refine ⟨z, rfl, ?_⟩
    change _ = y - f z
    rw [← show (f +ᵥ T) z = y from h, LinearPMap.vadd_apply, add_sub_cancel_left]
  · rintro ⟨z, rfl, h⟩
    refine ⟨z, rfl, ?_⟩
    change (f +ᵥ T) ⟨z, z.property⟩ = y
    rw [LinearPMap.vadd_apply, show T ⟨z, z.property⟩ = y - f z from h, add_sub_cancel]

/-- A bounded self-adjoint operator plus a self-adjoint operator is self-adjoint on the domain of
the latter. -/
theorem _root_.IsSelfAdjoint.vadd (hT : IsSelfAdjoint T) {B : E →L[ℂ] E} (hB : IsSelfAdjoint B) :
    IsSelfAdjoint ((B : E →ₗ[ℂ] E) +ᵥ T) := by
  have hd : Dense (((B : E →ₗ[ℂ] E) +ᵥ T).domain : Set E) := hT.dense_domain
  refine LinearPMap.eq_of_eq_graph (Submodule.ext ?_)
  rintro ⟨x, y⟩
  change _ ∈ (((B : E →ₗ[ℂ] E) +ᵥ T).adjoint).graph ↔ _
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hd, Submodule.mem_adjoint_iff,
    LinearPMap.mem_graph_vadd_iff, hT.mem_graph_iff_inner]
  have h1 : ∀ a, ⟪B a, x⟫_ℂ = ⟪a, B x⟫_ℂ := fun a ↦ hB.isSymmetric a x
  constructor
  · intro h a b hab
    have h2 := h a (b + B a) (by rwa [LinearPMap.mem_graph_vadd_iff, ContinuousLinearMap.coe_coe,
      add_sub_cancel_right])
    rw [inner_add_left, h1, sub_eq_zero] at h2
    rw [inner_sub_right, ContinuousLinearMap.coe_coe, ← h2, add_sub_cancel_right]
  · intro h a b hab
    have h2 := h _ _ (LinearPMap.mem_graph_vadd_iff.mp hab)
    rw [inner_sub_left, inner_sub_right, ContinuousLinearMap.coe_coe, h1] at h2
    exact sub_eq_zero.mpr (sub_left_injective h2)

end Derivation

/-! ### Separated parts of the spectrum -/

/-- **The projection `p₀` separates the spectrum of `T`**: it reduces `T`, and `T - c` has norm at
most `r` on its range and is bounded below by `r + Δ` on its kernel. For a self-adjoint `T` this
says that `p₀` is the spectral projection for `[c - r, c + r]` and that the rest of the spectrum
has distance at least `Δ` from this interval; it determines `p₀`, see
`ManyBody.IsSpectralSeparation.unique`. The projection of an unbounded operator is described in
this way since Mathlib has no functional calculus for unbounded operators. -/
structure IsSpectralSeparation (T : E →ₗ.[ℂ] E) (p₀ : E →L[ℂ] E) (c r Δ : ℝ) : Prop where
  /-- `p₀` maps the domain to itself and commutes with `T`. -/
  map_mem {x y : E} (h : (x, y) ∈ T.graph) : (p₀ x, p₀ y) ∈ T.graph
  /-- `T - c` is bounded by `r` on the range of `p₀`. -/
  norm_sub_le {x y : E} (h : (x, y) ∈ T.graph) (hx : p₀ x = x) : ‖y - (c : ℂ) • x‖ ≤ r * ‖x‖
  /-- `T - c` is bounded below by `r + Δ` on the kernel of `p₀`. -/
  le_norm_sub {x y : E} (h : (x, y) ∈ T.graph) (hx : p₀ x = 0) :
    (r + Δ) * ‖x‖ ≤ ‖y - (c : ℂ) • x‖

namespace IsSpectralSeparation

variable {T : E →ₗ.[ℂ] E} {p₀ : E →L[ℂ] E} {c r Δ : ℝ} (h : IsSpectralSeparation T p₀ c r Δ)
include h

/-- `T` has no eigenvector for the eigenvalue `c` in the kernel of `p₀`. -/
theorem eq_zero_of_mem (hR : 0 < r + Δ) {x : E} (hx : (x, (c : ℂ) • x) ∈ T.graph)
    (hp : p₀ x = 0) : x = 0 := by
  have h1 := h.le_norm_sub hx hp
  rw [sub_self, norm_zero] at h1
  exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h1 hR) (norm_nonneg _))

/-- An eigenvector of `T` for an eigenvalue `z` with `|z - c| < r + Δ` lies in the range of
`p₀`. -/
theorem apply_eq_self (hp : IsIdempotentElem p₀) {x : E} {z : ℂ} (hz : ‖z - c‖ < r + Δ)
    (hx : (x, z • x) ∈ T.graph) : p₀ x = x := by
  have h1 := T.graph.sub_mem hx (h.map_mem hx)
  rw [Prod.mk_sub_mk, map_smul, ← smul_sub] at h1
  have h2 := h.le_norm_sub h1 (by
    rw [map_sub, ← mul_apply_eq_comp, hp.eq, sub_self])
  rw [← sub_smul, norm_smul] at h2
  by_contra h3
  have h4 : 0 < ‖x - p₀ x‖ := norm_pos_iff.mpr fun h5 ↦ h3 (sub_eq_zero.mp h5).symm
  exact absurd (le_of_mul_le_mul_right h2 h4) (not_le.mpr hz)

variable [CompleteSpace E] (hT : IsSelfAdjoint T) (hp : IsStarProjection p₀)
include hT hp

/-- The range of `p₀` is in the domain, and `(T - c) p₀` is bounded by `r`. -/
theorem exists_inner (hr : 0 ≤ r) :
    ∃ a : E →L[ℂ] E, ‖a‖ ≤ r ∧ ∀ x, (p₀ x, a x + (c : ℂ) • p₀ x) ∈ T.graph := by
  set f : T.domain →ₗ[ℂ] E :=
    (p₀ : E →ₗ[ℂ] E).comp T.toFun - (c : ℂ) • (p₀ : E →ₗ[ℂ] E).comp T.domain.subtype
  have hf : ∀ x : T.domain, f x = p₀ (T x) - (c : ℂ) • p₀ x := fun _ ↦ rfl
  have hd : DenseRange T.domain.subtype := hT.dense_domain.denseRange_subtypeVal
  have hpp : ∀ x, p₀ (p₀ x) = p₀ x := fun x ↦
    congrArg (fun A : E →L[ℂ] E ↦ A x) hp.isIdempotentElem
  have hn : ∀ x : T.domain, ‖f x‖ ≤ r * ‖T.domain.subtype x‖ := fun x ↦ by
    rw [hf]
    refine (h.norm_sub_le (h.map_mem (T.mem_graph x)) (hpp _)).trans ?_
    gcongr
    exact (p₀.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hp.norm_le)
  refine ⟨f.extendOfNorm T.domain.subtype, ContinuousLinearMap.opNorm_le_bound _ hr
    (LinearMap.norm_extendOfNorm_apply_le hd r hn), fun x ↦ ?_⟩
  refine hd.induction_on x (IsClosed.preimage (by fun_prop) hT.isClosed) fun y ↦ ?_
  rw [LinearMap.extendOfNorm_eq hd ⟨r, hn⟩, hf]
  simpa using h.map_mem (T.mem_graph y)

/-- **The reduced resolvent**: a bounded operator `g` of norm at most `1 / (r + Δ)` that inverts
`T - c` on the kernel of `p₀` and vanishes on its range. -/
theorem exists_resolvent (hR : 0 < r + Δ) :
    ∃ g : E →L[ℂ] E, ‖g‖ ≤ (r + Δ)⁻¹ ∧
      ∀ x, p₀ (g x) = 0 ∧ (g x, x - p₀ x + (c : ℂ) • g x) ∈ T.graph := by
  have hpp : ∀ x, p₀ (p₀ x) = p₀ x := fun x ↦
    congrArg (fun A : E →L[ℂ] E ↦ A x) hp.isIdempotentElem
  have hps : ∀ x y, ⟪p₀ x, y⟫_ℂ = ⟪x, p₀ y⟫_ℂ := fun x y ↦
    hp.isSelfAdjoint.isSymmetric x y
  set N : Submodule ℂ E :=
    { carrier := {w | ∃ x, p₀ x = 0 ∧ (x, w - p₀ w + (c : ℂ) • x) ∈ T.graph}
      zero_mem' := ⟨0, map_zero _, by simp⟩
      add_mem' := by
        rintro w w' ⟨x, hx, hw⟩ ⟨x', hx', hw'⟩
        refine ⟨x + x', by rw [map_add, hx, hx', add_zero], ?_⟩
        have h1 := T.graph.add_mem hw hw'
        rw [Prod.mk_add_mk] at h1
        convert h1 using 2
        rw [map_add, smul_add]
        abel
      smul_mem' := by
        rintro a w ⟨x, hx, hw⟩
        refine ⟨a • x, by rw [map_smul, hx, smul_zero], ?_⟩
        have h1 := T.graph.smul_mem a hw
        rw [Prod.smul_mk] at h1
        convert h1 using 2
        rw [map_smul, smul_add, smul_sub, smul_comm a] } with hN
  -- the solutions are unique
  have huniq : ∀ {x x' w}, p₀ x = 0 → p₀ x' = 0 → (x, w + (c : ℂ) • x) ∈ T.graph →
      (x', w + (c : ℂ) • x') ∈ T.graph → x = x' := by
    intro x x' w hx hx' h1 h2
    refine sub_eq_zero.mp (h.eq_zero_of_mem hR ?_ (by rw [map_sub, hx, hx', sub_zero]))
    have h3 := T.graph.sub_mem h1 h2
    rwa [Prod.mk_sub_mk, add_sub_add_left_eq_sub, ← smul_sub] at h3
  -- the right-hand sides are dense
  have hdense : DenseRange N.subtype := by
    have h1 : Nᗮ = ⊥ := by
      refine (Submodule.eq_bot_iff _).mpr fun w hw ↦ ?_
      have hw' := (Submodule.mem_orthogonal _ _).mp hw
      have hpw : p₀ w = 0 := by
        have h2 := hw' (p₀ w) ⟨0, map_zero _, by simp [hpp]⟩
        rw [← hpp, hps] at h2
        exact inner_self_eq_zero.mp h2
      refine h.eq_zero_of_mem hR (hT.mem_graph_iff_inner.mpr fun x y hxy ↦ ?_) hpw
      have h2 := T.graph.sub_mem hxy (h.map_mem hxy)
      rw [Prod.mk_sub_mk] at h2
      have h3 := hw' (y - p₀ y - (c : ℂ) • (x - p₀ x)) ⟨x - p₀ x, by
        rw [map_sub, hpp, sub_self], by
          convert h2 using 2
          simp only [map_sub, map_smul, hpp, sub_self, smul_zero, sub_zero]
          abel⟩
      rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_sub_left, hps, hps, hpw,
        inner_zero_right, inner_zero_right, sub_zero, sub_zero, Complex.conj_ofReal,
        sub_eq_zero] at h3
      rw [h3, inner_smul_right]
    have h2 := (Submodule.dense_iff_topologicalClosure_eq_top).mpr
      (Submodule.topologicalClosure_eq_top_iff.mpr h1)
    exact h2.denseRange_subtypeVal
  choose φ hφ0 hφ using fun w : N ↦ w.property
  set f : N →ₗ[ℂ] E :=
    { toFun := φ
      map_add' := fun w w' ↦ by
        refine huniq (hφ0 _) (by rw [map_add, hφ0, hφ0, add_zero]) (hφ (w + w')) ?_
        have h1 := T.graph.add_mem (hφ w) (hφ w')
        rw [Prod.mk_add_mk] at h1
        convert h1 using 2
        rw [Submodule.coe_add, map_add, smul_add]
        abel
      map_smul' := fun a w ↦ by
        refine huniq (hφ0 _) (by rw [RingHom.id_apply, map_smul, hφ0, smul_zero]) (hφ (a • w)) ?_
        have h1 := T.graph.smul_mem a (hφ w)
        rw [Prod.smul_mk] at h1
        convert h1 using 2
        rw [Submodule.coe_smul, map_smul, smul_add, smul_sub, smul_comm a, RingHom.id_apply] }
  have hf : ∀ w, f w = φ w := fun _ ↦ rfl
  have hq : ∀ w, ‖w - p₀ w‖ ≤ ‖w‖ := fun w ↦
    (((1 - p₀).le_opNorm w).trans
      (mul_le_of_le_one_left (norm_nonneg _) hp.one_sub.norm_le))
  have hn : ∀ w : N, ‖f w‖ ≤ (r + Δ)⁻¹ * ‖N.subtype w‖ := fun w ↦ by
    have h1 := h.le_norm_sub (hφ w) (hφ0 w)
    rw [add_sub_cancel_right] at h1
    rw [hf, inv_mul_eq_div, le_div_iff₀ hR, mul_comm]
    exact h1.trans (hq _)
  have hcl : IsClosed {x : E | p₀ (f.extendOfNorm N.subtype x) = 0 ∧
      (f.extendOfNorm N.subtype x, x - p₀ x + (c : ℂ) • f.extendOfNorm N.subtype x) ∈
        T.graph} :=
    (isClosed_eq (by fun_prop) continuous_const).inter
      (IsClosed.preimage (by fun_prop) hT.isClosed)
  refine ⟨f.extendOfNorm N.subtype, ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr hR).le
    (LinearMap.norm_extendOfNorm_apply_le hdense _ hn), fun x ↦
      hdense.induction_on x hcl fun w ↦ ?_⟩
  rw [LinearMap.extendOfNorm_eq hdense ⟨_, hn⟩]
  exact ⟨hφ0 w, hφ w⟩

omit hT in
/-- The operator `a = (T - c) p₀` of `ManyBody.IsSpectralSeparation.exists_inner` against `p₀` and
`T`: `p₀ a = a p₀ = a`, and `p₀ T x = a x + c p₀ x` on the domain. -/
theorem apply_inner {a : E →L[ℂ] E} (haT : ∀ x, (p₀ x, a x + (c : ℂ) • p₀ x) ∈ T.graph) :
    (∀ x, p₀ (a x) = a x) ∧ (∀ x, a (p₀ x) = a x) ∧
      ∀ {x y}, (x, y) ∈ T.graph → p₀ y = a x + (c : ℂ) • p₀ x := by
  have hpp : ∀ x, p₀ (p₀ x) = p₀ x := fun x ↦
    congrArg (fun A : E →L[ℂ] E ↦ A x) hp.isIdempotentElem
  have hsnd : ∀ {x y z}, (x, y) ∈ T.graph → (x, z) ∈ T.graph → y = z := fun h1 h2 ↦
    T.mem_graph_snd_inj h1 h2 rfl
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun hxy ↦ hsnd (h.map_mem hxy) (haT _)⟩
  · have h1 := h.map_mem (haT x)
    rw [hpp, map_add, map_smul, hpp] at h1
    exact add_right_cancel (hsnd h1 (haT x))
  · have h1 := haT (p₀ x)
    rw [hpp] at h1
    exact add_right_cancel (hsnd h1 (haT x))

omit hT in
/-- The reduced resolvent `g` of `ManyBody.IsSpectralSeparation.exists_resolvent` against `p₀` and
`T`: `g p₀ = 0`, and `g T x = x - p₀ x + c g x` on the domain. -/
theorem apply_resolvent (hR : 0 < r + Δ) {g : E →L[ℂ] E}
    (hgT : ∀ x, p₀ (g x) = 0 ∧ (g x, x - p₀ x + (c : ℂ) • g x) ∈ T.graph) :
    (∀ x, g (p₀ x) = 0) ∧
      ∀ {x y}, (x, y) ∈ T.graph → g y = x - p₀ x + (c : ℂ) • g x := by
  have hpp : ∀ x, p₀ (p₀ x) = p₀ x := fun x ↦
    congrArg (fun A : E →L[ℂ] E ↦ A x) hp.isIdempotentElem
  refine ⟨fun x ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · have h1 := hgT (p₀ x)
    rw [hpp, sub_self, zero_add] at h1
    exact h.eq_zero_of_mem hR h1.2 h1.1
  · have h1 := T.graph.sub_mem (T.graph.sub_mem hxy (h.map_mem hxy)) (hgT (y - (c : ℂ) • x)).2
    rw [Prod.mk_sub_mk, Prod.mk_sub_mk] at h1
    have h2 := h.eq_zero_of_mem hR (x := x - p₀ x - g (y - (c : ℂ) • x)) (by
      convert h1 using 2
      simp only [map_sub, map_smul, smul_sub]
      abel) (by rw [map_sub, map_sub, hpp, sub_self, (hgT _).1, sub_zero])
    rw [map_sub, map_smul, sub_eq_zero] at h2
    rw [h2, sub_add_cancel]

/-- **The inverse of the commutator with an unbounded self-adjoint operator**, of norm at most
`1 / Δ`. Source: arXiv:1105.0675, `L0inv`, line 928, for matrices. -/
theorem exists_derivationInverse (hr : 0 ≤ r) (hΔ : 0 < Δ) :
    ∃ L : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E),
      IsDerivationInverse p₀ (operatorDerivation T) Δ⁻¹ L := by
  have hR : 0 < r + Δ := by positivity
  have hδ := isClosedDerivation_operatorDerivation hT.dense_domain hT.isClosed
  have hmem {X Y : E →L[ℂ] E} :=
    mem_graph_operatorDerivation hT.dense_domain (X := X) (Y := Y)
  obtain ⟨a, ha, haT⟩ := h.exists_inner hT hp hr
  obtain ⟨g, hg, hgT⟩ := h.exists_resolvent hT hp hR
  have hpp : ∀ x, p₀ (p₀ x) = p₀ x := fun x ↦
    congrArg (fun A : E →L[ℂ] E ↦ A x) hp.isIdempotentElem
  have hsnd : ∀ {x y z}, (x, y) ∈ T.graph → (x, z) ∈ T.graph → y = z := fun h1 h2 ↦
    T.mem_graph_snd_inj h1 h2 rfl
  have hp₀ : (p₀, 0) ∈ (operatorDerivation T).graph := hmem.mpr fun x y hxy ↦ by
    simpa using h.map_mem hxy
  obtain ⟨hpa, hap, haT'⟩ := h.apply_inner hp haT
  obtain ⟨hgp, hgT'⟩ := h.apply_resolvent hp hR hgT
  suffices h5 : ∃ L : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E),
      IsDerivationInverse p₀ (operatorDerivation T) (r + Δ - r)⁻¹ L by
    rwa [add_sub_cancel_left] at h5
  refine exists_isDerivationInverse (a := a) (g := g) hδ hp hp₀ hr
    (lt_add_of_pos_right r hΔ) ha (by ext x; exact hpa x) (by ext x; exact hap x) hg
    (by ext x; exact (hgT x).1) (by ext x; exact hgp x)
    (fun X ↦ hmem.mpr fun x y hxy ↦ ?_) (fun X ↦ hmem.mpr fun x y hxy ↦ ?_)
    (fun Y Z hYZ hY hY' ↦ ?_) fun Y Z hYZ hY hY' ↦ ?_
  · refine (congrArg (fun z ↦ (p₀ (X (g x)), z) ∈ T.graph) ?_).mpr (haT (X (g x)))
    change p₀ (X (g y)) + (a (X (g x)) - p₀ (X (x - p₀ x))) = _
    rw [hgT' hxy]
    simp only [map_add, map_smul]
    abel
  · refine (congrArg (fun z ↦ (g (X (p₀ x)), z) ∈ T.graph) ?_).mpr (hgT (X (p₀ x))).2
    change g (X (p₀ y)) + (X (p₀ x) - p₀ (X (p₀ x)) - g (X (a x))) = _
    rw [haT' hxy]
    simp only [map_add, map_smul]
    abel
  · ext x
    have hYx : ∀ x, p₀ (Y x) = Y x := fun x ↦ congrArg (fun A : E →L[ℂ] E ↦ A x) hY
    have hYx' : ∀ x, Y (p₀ x) = 0 := fun x ↦ congrArg (fun A : E →L[ℂ] E ↦ A x) hY'
    have h1 := hmem.mp hYZ _ _ (hgT x).2
    have h2 := haT (Y (g x))
    rw [hYx] at h2
    have h3 := hsnd h1 h2
    rw [map_add, map_sub, map_smul, hYx', sub_zero] at h3
    change a (Y (g x)) - Y x = Z (g x)
    rw [sub_eq_iff_eq_add]
    refine add_right_cancel (b := (c : ℂ) • Y (g x)) (h3.symm.trans ?_)
    abel
  · have hYx : ∀ x, Y (p₀ x) = Y x := fun x ↦ congrArg (fun A : E →L[ℂ] E ↦ A x) hY
    have hYx' : ∀ x, p₀ (Y x) = 0 := fun x ↦ congrArg (fun A : E →L[ℂ] E ↦ A x) hY'
    have hZ : Z * p₀ = Z := by
      have h1 := hδ.mul_mem hYZ hp₀
      rw [hY, mul_zero, add_zero] at h1
      exact (operatorDerivation T).mem_graph_snd_inj h1 hYZ rfl
    ext x
    have h1 := hgT' (hmem.mp hYZ _ _ (haT x))
    have h2 : Z (p₀ x) = Z x := congrArg (fun A : E →L[ℂ] E ↦ A x) hZ
    rw [hYx, hYx', sub_zero, map_add, map_add, map_smul, hYx, map_add, map_smul, h2] at h1
    change Y x - g (Y (a x)) = g (Z x)
    rw [sub_eq_iff_eq_add]
    refine add_right_cancel (b := (c : ℂ) • g (Y x)) (h1.symm.trans ?_)
    abel

private theorem mul_eq_self {q : E →L[ℂ] E} (hq : IsStarProjection q) {r' Δ' : ℝ}
    (h' : IsSpectralSeparation T q c r' Δ') (hr : 0 ≤ r) (h1 : r < r' + Δ') : q * p₀ = p₀ := by
  obtain ⟨a, ha, haT⟩ := h.exists_inner hT hp hr
  have hpp : ∀ x, p₀ (p₀ x) = p₀ x := fun x ↦
    congrArg (fun A : E →L[ℂ] E ↦ A x) hp.isIdempotentElem
  have hqq : ∀ x, q (q x) = q x := fun x ↦
    congrArg (fun A : E →L[ℂ] E ↦ A x) hq.isIdempotentElem
  have hR : 0 < r' + Δ' := hr.trans_lt h1
  have hpa : ∀ x, p₀ (a x) = a x := fun x ↦ by
    have h2 := h.map_mem (haT x)
    rw [hpp, map_add, map_smul, hpp] at h2
    exact add_right_cancel (T.mem_graph_snd_inj h2 (haT x) rfl)
  -- iterate `T - c`
  have hn : ∀ (n : ℕ) (x : E), p₀ x = x → (r' + Δ') ^ n * ‖x - q x‖ ≤ r ^ n * ‖x‖ := by
    intro n
    induction n with
    | zero =>
      intro x _
      rw [pow_zero, pow_zero, one_mul, one_mul]
      exact ((1 - q).le_opNorm x).trans
        (mul_le_of_le_one_left (norm_nonneg _) hq.one_sub.norm_le)
    | succ n ih =>
      intro x hx
      have h2 := haT x
      rw [hx] at h2
      have h3 := T.graph.sub_mem h2 (h'.map_mem h2)
      rw [Prod.mk_sub_mk] at h3
      have h4 := h'.le_norm_sub h3 (by rw [map_sub, hqq, sub_self])
      have h5 : a x + (c : ℂ) • x - q (a x + (c : ℂ) • x) - (c : ℂ) • (x - q x) =
          a x - q (a x) := by
        rw [map_add, map_smul, smul_sub]
        abel
      rw [h5] at h4
      calc (r' + Δ') ^ (n + 1) * ‖x - q x‖
          = (r' + Δ') ^ n * ((r' + Δ') * ‖x - q x‖) := by ring
        _ ≤ (r' + Δ') ^ n * ‖a x - q (a x)‖ := by gcongr
        _ ≤ r ^ n * ‖a x‖ := ih _ (hpa x)
        _ ≤ r ^ n * (r * ‖x‖) := by
            gcongr
            exact (a.le_opNorm x).trans (by gcongr)
        _ = r ^ (n + 1) * ‖x‖ := by ring
  ext x
  change q (p₀ x) = p₀ x
  have h2 : Filter.Tendsto (fun n : ℕ ↦ (r / (r' + Δ')) ^ n * ‖p₀ x‖) Filter.atTop
      (nhds (0 * ‖p₀ x‖)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hR).mpr h1)).mul_const _
  rw [zero_mul] at h2
  have h3 : ‖p₀ x - q (p₀ x)‖ ≤ 0 := ge_of_tendsto' h2 fun n ↦ by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    exact hn n _ (hpp x)
  exact (sub_eq_zero.mp (norm_le_zero_iff.mp h3)).symm

/-- **The projection is determined by the interval**: two projections that separate the spectrum
of a self-adjoint `T` for intervals with the same centre, each with the end in the gap of the
other, are equal. -/
theorem unique {q : E →L[ℂ] E} (hq : IsStarProjection q) {r' Δ' : ℝ}
    (h' : IsSpectralSeparation T q c r' Δ') (hr : 0 ≤ r) (hr' : 0 ≤ r') (h1 : r < r' + Δ')
    (h2 : r' < r + Δ) : p₀ = q := by
  have h3 := h.mul_eq_self hT hp hq h' hr h1
  have h4 := h'.mul_eq_self hT hq hp h hr' h2
  have h5 := congrArg star h3
  rw [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] at h5
  exact h5.symm.trans h4

/-- If `T` is the scalar `c` on the range of `p₀`, the commutator vanishes on `p₀ X p₀`. -/
theorem isScalarOn (hr : r = 0) :
    SchriefferWolff.IsScalarOn p₀ (operatorDerivation T) := by
  intro X Y hXY hX
  have hpp : p₀ * p₀ = p₀ := hp.isIdempotentElem
  obtain ⟨a, ha, haT⟩ := h.exists_inner hT hp hr.ge
  have ha0 : a = 0 := norm_le_zero_iff.mp (ha.trans hr.le)
  have hmem := (mem_graph_operatorDerivation hT.dense_domain).mp hXY
  have hδ := isClosedDerivation_operatorDerivation hT.dense_domain hT.isClosed
  have hY : Y * p₀ = Y := by
    have h1 := hδ.mul_mem hXY (Y := p₀) (Y' := 0)
      ((mem_graph_operatorDerivation hT.dense_domain).mpr fun x y hxy ↦ by
        simpa using h.map_mem hxy)
    rw [mul_zero, add_zero] at h1
    exact (operatorDerivation T).mem_graph_snd_inj h1 hXY (by
      rw [← hX, mul_assoc, hpp])
  have hXp : ∀ x, p₀ (X x) = X x := fun x ↦ congrArg (fun A : E →L[ℂ] E ↦ A x)
    (show p₀ * X = X by rw [← hX, ← mul_assoc, ← mul_assoc, hpp])
  rw [← hY]
  ext x
  have h1 := hmem _ _ (haT x)
  have h2 := haT (X (p₀ x))
  rw [hXp] at h2
  have h3 := T.mem_graph_snd_inj h1 h2 rfl
  rw [ha0] at h3
  simpa using h3

end IsSpectralSeparation

/-! ### The transformation -/

namespace SchriefferWolff

variable [CompleteSpace E] {T : E →ₗ.[ℂ] E} {p₀ V : E →L[ℂ] E} {κ ε : ℝ}
  {L : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E)} (hT : IsSelfAdjoint T) (hV : IsSelfAdjoint V)
  (hp : IsStarProjection p₀) (hL : IsDerivationInverse p₀ (operatorDerivation T) κ L)
  (hκ : 0 ≤ κ) (hε : 5 * κ * ‖V‖ * |ε| ≤ 1)

/-- The perturbed operator `T + ε V`, with the domain of `T`. -/
noncomputable def perturbed (T : E →ₗ.[ℂ] E) (V : E →L[ℂ] E) (ε : ℝ) : E →ₗ.[ℂ] E :=
  (((ε : ℂ) • V : E →L[ℂ] E) : E →ₗ[ℂ] E) +ᵥ T

/-- The transformed operator `T + B(ε)`, with the domain of `T`. -/
noncomputable def transformed (T : E →ₗ.[ℂ] E) (p₀ : E →L[ℂ] E)
    (L : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E)) (V : E →L[ℂ] E) (ε : ℝ) : E →ₗ.[ℂ] E :=
  ((transformedPerturbation p₀ L V ε : E →L[ℂ] E) : E →ₗ[ℂ] E) +ᵥ T

include hT hV in
theorem isSelfAdjoint_perturbed : IsSelfAdjoint (perturbed T V ε) := by
  refine hT.vadd ?_
  rw [IsSelfAdjoint, star_smul, hV.star_eq, Complex.star_def, Complex.conj_ofReal]

include hT hV hp hL hκ hε

/-- **The Schrieffer–Wolff transformation of an unbounded operator**,
`e^S (T + ε V) e^{-S} = T + B(ε)`: the unitary `e^S` maps the graph of `T + ε V`, whose domain is
that of `T`, onto the graph of `T + B(ε)`. Source: arXiv:1105.0675, `transformed1`, line 921, for
matrices. -/
theorem mem_graph_exp_iff {x y : E} :
    (NormedSpace.exp (generatorSum p₀ L V ε) x, NormedSpace.exp (generatorSum p₀ L V ε) y) ∈
        (transformed T p₀ L V ε).graph ↔
      (x, y) ∈ (perturbed T V ε).graph := by
  have hd := hT.dense_domain
  have hδ := isSkewSymmetric_operatorDerivation hT
  have h1 := exp_generatorSum_mem_graph hp hL hκ hε
    (isClosedDerivation_operatorDerivation hd hT.isClosed)
  have h2 := hδ h1
  have hB := (isSelfAdjoint_transformedPerturbation hp hL hκ hε hδ hV).star_eq
  have hεV : star ((ε : ℂ) • V) = (ε : ℂ) • V := by
    rw [star_smul, hV.star_eq, Complex.star_def, Complex.conj_ofReal]
  rw [DirectRotation.star_exp (star_generatorSum hp hL hκ hε hδ hV), star_sub, star_mul,
    star_mul, hB, hεV, DirectRotation.star_exp (star_generatorSum hp hL hκ hε hδ hV)] at h2
  rw [mem_graph_operatorDerivation hd] at h1 h2
  set U := NormedSpace.exp (generatorSum p₀ L V ε)
  set U' := NormedSpace.exp (-generatorSum p₀ L V ε)
  set B := transformedPerturbation p₀ L V ε
  have hU : ∀ x, U' (U x) = x := fun x ↦ congrArg (fun A : E →L[ℂ] E ↦ A x)
    (DirectRotation.exp_neg_mul_exp (generatorSum p₀ L V ε))
  rw [transformed, perturbed, LinearPMap.mem_graph_vadd_iff, LinearPMap.mem_graph_vadd_iff]
  constructor
  · intro h
    have h3 := h2 _ _ h
    rw [hU] at h3
    convert h3 using 2
    change y - ((ε : ℂ) • V) x =
      U' (U y - B (U x)) + -(((ε : ℂ) • V) (U' (U x)) - U' (B (U x)))
    rw [map_sub, hU, hU]
    abel
  · intro h
    convert h1 _ _ h using 2
    change U y - B (U x) = U (y - ((ε : ℂ) • V) x) + (U (((ε : ℂ) • V) x) - B (U x))
    rw [map_sub]
    abel

omit hT hV in
/-- The transformed operator is reduced by `p₀`, and `p₀` separates its spectrum. -/
theorem isSpectralSeparation_transformed {c r Δ : ℝ} (h : IsSpectralSeparation T p₀ c r Δ) :
    IsSpectralSeparation (transformed T p₀ L V ε) p₀ c (r + 13 / 8 * (|ε| * ‖V‖))
      (Δ - 13 / 4 * (|ε| * ‖V‖)) := by
  have hc := commute_transformedPerturbation hp hL hκ hε
  have hn := norm_transformedPerturbation_le hp hL hκ hε
  have hB : ∀ x, ‖transformedPerturbation p₀ L V ε x‖ ≤ 13 / 8 * (|ε| * ‖V‖) * ‖x‖ := fun x ↦
    (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
  refine ⟨fun {x y} hxy ↦ ?_, fun {x y} hxy hx ↦ ?_, fun {x y} hxy hx ↦ ?_⟩ <;>
    rw [transformed, LinearPMap.mem_graph_vadd_iff] at hxy
  · rw [transformed, LinearPMap.mem_graph_vadd_iff]
    convert h.map_mem hxy using 2
    rw [map_sub]
    congr 1
    exact (congrArg (fun A : E →L[ℂ] E ↦ A x) hc.eq).symm
  · have h1 := h.norm_sub_le hxy hx
    have h2 := norm_add_le (y - transformedPerturbation p₀ L V ε x - (c : ℂ) • x)
      (transformedPerturbation p₀ L V ε x)
    rw [show y - transformedPerturbation p₀ L V ε x - (c : ℂ) • x +
      transformedPerturbation p₀ L V ε x = y - (c : ℂ) • x by abel] at h2
    rw [ContinuousLinearMap.coe_coe] at h1
    linarith [hB x]
  · have h1 := h.le_norm_sub hxy hx
    have h2 := norm_sub_le (y - (c : ℂ) • x) (transformedPerturbation p₀ L V ε x)
    rw [show y - (c : ℂ) • x - transformedPerturbation p₀ L V ε x =
      y - transformedPerturbation p₀ L V ε x - (c : ℂ) • x by abel] at h2
    rw [ContinuousLinearMap.coe_coe] at h1
    linarith [hB x]

/-- **The spectral projection of the perturbed operator** is `P = e^{-S} p₀ e^S`: it separates the
spectrum of `T + ε V` for the interval `[c - r - δ, c + r + δ]`, `δ = (13 / 8) ‖ε V‖`, with the gap
`Δ - 2 δ`. Since `T + ε V` is self-adjoint (`ManyBody.SchriefferWolff.isSelfAdjoint_perturbed`),
`P` is the only such projection (`ManyBody.IsSpectralSeparation.unique`). Source:
arXiv:1105.0675, lines 783–786, for matrices. -/
theorem isSpectralSeparation_perturbed {c r Δ : ℝ} (h : IsSpectralSeparation T p₀ c r Δ) :
    IsSpectralSeparation (perturbed T V ε)
      (NormedSpace.exp (-generatorSum p₀ L V ε) * p₀ *
        NormedSpace.exp (generatorSum p₀ L V ε))
      c (r + 13 / 8 * (|ε| * ‖V‖)) (Δ - 13 / 4 * (|ε| * ‖V‖)) := by
  have hiff := @mem_graph_exp_iff _ _ _ _ T p₀ V κ ε L hT hV hp hL hκ hε
  have h' := isSpectralSeparation_transformed hp hL hκ hε h
  have hS := star_generatorSum hp hL hκ hε (isSkewSymmetric_operatorDerivation hT) hV
  set S := generatorSum p₀ L V ε
  have hU : ∀ x, NormedSpace.exp S (NormedSpace.exp (-S) x) = x := fun x ↦
    congrArg (fun A : E →L[ℂ] E ↦ A x) (DirectRotation.exp_mul_exp_neg S)
  have hU' : ∀ x, NormedSpace.exp (-S) (NormedSpace.exp S x) = x := fun x ↦
    congrArg (fun A : E →L[ℂ] E ↦ A x) (DirectRotation.exp_neg_mul_exp S)
  have hiso : ∀ x, ‖NormedSpace.exp S x‖ = ‖x‖ := by
    have hu : star (NormedSpace.exp S) * NormedSpace.exp S = 1 := by
      rw [DirectRotation.star_exp hS, DirectRotation.exp_neg_mul_exp]
    exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mpr hu
  have hP : ∀ x, NormedSpace.exp S ((NormedSpace.exp (-S) * p₀ * NormedSpace.exp S) x) =
      p₀ (NormedSpace.exp S x) := fun x ↦ hU _
  refine ⟨fun {x y} hxy ↦ ?_, fun {x y} hxy hx ↦ ?_, fun {x y} hxy hx ↦ ?_⟩
  · rw [← hiff, hP, hP]
    exact h'.map_mem (hiff.mpr hxy)
  · have h1 := h'.norm_sub_le (hiff.mpr hxy) (by rw [← hP, hx])
    rwa [← map_smul, ← map_sub, hiso, hiso] at h1
  · have h1 := h'.le_norm_sub (hiff.mpr hxy) (by rw [← hP, hx, map_zero])
    rwa [← map_smul, ← map_sub, hiso, hiso] at h1

/-- **The low-energy eigenvectors.** Let `T` be the scalar `c` on the range of `p₀`, with gap `Δ`,
and let `|z - c| < Δ - (13 / 8) ‖ε V‖`. Then `x` is an eigenvector of `T + ε V` for `z` if and only
if `φ = e^S x` lies in the range of `p₀` and is an eigenvector of the effective Hamiltonian
`c + p₀ B(ε) p₀` for `z`. Source: arXiv:1105.0675, lines 115–121, for matrices. -/
theorem eigenvector_iff {c Δ : ℝ} (h : IsSpectralSeparation T p₀ c 0 Δ) {z : ℂ}
    (hz : ‖z - c‖ < Δ - 13 / 8 * (|ε| * ‖V‖)) {x : E} :
    (x, z • x) ∈ (perturbed T V ε).graph ↔
      p₀ (NormedSpace.exp (generatorSum p₀ L V ε) x) =
          NormedSpace.exp (generatorSum p₀ L V ε) x ∧
        (c : ℂ) • NormedSpace.exp (generatorSum p₀ L V ε) x +
            effectivePerturbation p₀ L V ε (NormedSpace.exp (generatorSum p₀ L V ε) x) =
          z • NormedSpace.exp (generatorSum p₀ L V ε) x := by
  have h' := isSpectralSeparation_transformed hp hL hκ hε h
  have hc := commute_transformedPerturbation hp hL hκ hε
  obtain ⟨a, ha, haT⟩ := h.exists_inner hT hp le_rfl
  have ha0 : a = 0 := norm_le_zero_iff.mp ha
  rw [← mem_graph_exp_iff hT hV hp hL hκ hε, map_smul]
  set φ := NormedSpace.exp (generatorSum p₀ L V ε) x
  -- on the range of `p₀` the transformed operator is the effective Hamiltonian
  have h1 : p₀ φ = φ → ∀ y, (φ, y) ∈ (transformed T p₀ L V ε).graph ↔
      (c : ℂ) • φ + effectivePerturbation p₀ L V ε φ = y := by
    intro hφ y
    have h2 : effectivePerturbation p₀ L V ε φ = transformedPerturbation p₀ L V ε φ := by
      change p₀ (transformedPerturbation p₀ L V ε (p₀ φ)) = _
      rw [hφ]
      have h3 : p₀ (transformedPerturbation p₀ L V ε φ) =
          transformedPerturbation p₀ L V ε (p₀ φ) := congrArg (fun A : E →L[ℂ] E ↦ A φ) hc.eq
      rw [h3, hφ]
    have h3 := haT φ
    rw [ha0, hφ, zero_apply, zero_add] at h3
    rw [transformed, LinearPMap.mem_graph_vadd_iff, h2, ContinuousLinearMap.coe_coe]
    constructor
    · intro h4
      rw [T.mem_graph_snd_inj h3 h4 rfl, sub_add_cancel]
    · rintro rfl
      rwa [add_sub_cancel_right]
  constructor
  · intro h2
    have h3 := h'.apply_eq_self hp.isIdempotentElem (by linarith) h2
    exact ⟨h3, (h1 h3 _).mp h2⟩
  · rintro ⟨h2, h3⟩
    exact (h1 h2 _).mpr h3

omit hV hκ hε in
/-- **The second order** is `-p₀ V R V p₀` when `T` is the scalar `c` on the range of `p₀`, with the
reduced resolvent `R` of `T` at `c`, for instance that of
`ManyBody.IsSpectralSeparation.exists_resolvent`. Source: arXiv:1105.0675, `H1`, line 1003. -/
theorem effectiveCoeff_two_eq_resolvent {c Δ : ℝ} (hΔ : 0 < Δ)
    (h : IsSpectralSeparation T p₀ c 0 Δ) {R : E →L[ℂ] E}
    (hR : ∀ x, p₀ (R x) = 0 ∧ (R x, x - p₀ x + (c : ℂ) • R x) ∈ T.graph) :
    effectiveCoeff p₀ L V 2 = -(p₀ * V * R * V * p₀) := by
  have hmem {X Y : E →L[ℂ] E} :=
    mem_graph_operatorDerivation hT.dense_domain (X := X) (Y := Y)
  have hpp : ∀ x, p₀ (p₀ x) = p₀ x := fun x ↦
    congrArg (fun A : E →L[ℂ] E ↦ A x) hp.isIdempotentElem
  obtain ⟨a, ha, haT⟩ := h.exists_inner hT hp le_rfl
  have ha0 : a = 0 := norm_le_zero_iff.mp ha
  have hp₀ : (p₀, 0) ∈ (operatorDerivation T).graph := hmem.mpr fun x y hxy ↦ by
    simpa using h.map_mem hxy
  rw [effectiveCoeff_two_eq_neg_mul hp.isIdempotentElem
    (isClosedDerivation_operatorDerivation hT.dense_domain hT.isClosed) hL hp₀
    (h.isScalarOn hT hp rfl)]
  have h1 : L V * p₀ = R * V * p₀ := by
    ext x
    change L V (p₀ x) = R (V (p₀ x))
    refine sub_eq_zero.mp (h.eq_zero_of_mem (by linarith) ?_ ?_)
    · have h2 := hmem.mp (hL.mem_graph V) _ _ (haT x)
      have h3 := T.graph.sub_mem h2 (hR (V (p₀ x))).2
      rw [Prod.mk_sub_mk] at h3
      convert h3 using 2
      have h4 : offDiag p₀ V (p₀ x) = V (p₀ x) - p₀ (V (p₀ x)) := by
        change p₀ (V (p₀ x - p₀ (p₀ x))) + (V (p₀ (p₀ x)) - p₀ (V (p₀ (p₀ x)))) = _
        rw [hpp, sub_self, map_zero, map_zero, zero_add]
      rw [ha0, h4, zero_apply, zero_add, map_smul, smul_sub]
      abel
    · have h2 : p₀ * L V * p₀ = 0 :=
        ((isOffDiag_iff hp.isIdempotentElem).mp (hL.isOffDiag V)).1
      rw [map_sub, (hR _).1, sub_zero]
      exact congrArg (fun A : E →L[ℂ] E ↦ A x) h2
  rw [mul_assoc (p₀ * V), h1]
  simp only [mul_assoc]

end SchriefferWolff

end ManyBody
