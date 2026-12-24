/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# The Hamiltonian in the Hilbert space of a state

Let `ω` be a positive functional on a C*-algebra `A`, with the Hilbert space `𝓗` of the
Gelfand–Naimark–Segal construction, spanned by the vectors `O Ω` with
`⟨O Ω, O' Ω⟩ = ω(O* O')`. Let a linear relation `δ ⊆ A × A` of pairs `(O, C)` be given, to be read
as `C = [H, O]` for a Hamiltonian `H` that need not be an operator. If `δ` is symmetric in `ω`,

  `ω(O* C') = ω(C* O')`   for `(O, C), (O', C') ∈ δ`,

and the vectors `O Ω` with `(O, C) ∈ δ` are dense, then `O Ω ↦ C Ω` is a densely defined symmetric
operator on `𝓗` (`ManyBody.gnsHamiltonian`): it is well defined, since `O Ω = 0` implies
`⟨O' Ω, C Ω⟩ = ⟨C' Ω, O Ω⟩ = 0`. If moreover

  `Δ (ω(O* O) - |ω(O)|²) ≤ Re ω(O* C)`   for `(O, C) ∈ δ`,

then it has the gap `Δ` above the vector `Ω`,
`Δ (‖x‖² - |⟨Ω, x⟩|²) ≤ Re ⟨x, H x⟩` for `x` in its domain
(`ManyBody.IsSymmetricRelation.gap_le`).
-/

open UniformSpace
open scoped ComplexOrder InnerProductSpace

noncomputable section

namespace ManyBody

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (ω : A →ₚ[ℂ] ℂ)

/-- The vector `X Ω` of an element `X` in the Hilbert space of the functional `ω`. -/
def gnsVector : A →ₗ[ℂ] ω.GNS where
  toFun X := ((ω.toPreGNS X : ω.PreGNS) : ω.GNS)
  map_add' X Y := by rw [map_add, Completion.coe_add]
  map_smul' r X := by rw [map_smul, Completion.coe_smul, RingHom.id_apply]

theorem inner_gnsVector (X Y : A) : ⟪gnsVector ω X, gnsVector ω Y⟫_ℂ = ω (star X * Y) := by
  change ⟪((ω.toPreGNS X : ω.PreGNS) : ω.GNS), ((ω.toPreGNS Y : ω.PreGNS) : ω.GNS)⟫_ℂ = _
  rw [Completion.inner_coe, ω.preGNS_inner_def, ω.ofPreGNS_toPreGNS, ω.ofPreGNS_toPreGNS]

/-- `Ω` is a unit vector for a normalized functional. -/
theorem norm_gnsVector_one (h : ω 1 = 1) : ‖gnsVector ω 1‖ = 1 := by
  have h1 := inner_self_eq_norm_sq (𝕜 := ℂ) (gnsVector ω 1)
  rw [inner_gnsVector, star_one, one_mul, h] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (h1.symm.trans Complex.one_re)

theorem denseRange_gnsVector : DenseRange (gnsVector ω) :=
  Completion.denseRange_coe.comp ω.toPreGNS.surjective.denseRange (Completion.continuous_coe _)

/-- The representation acts by multiplication. -/
theorem gnsStarAlgHom_gnsVector (X Y : A) :
    ω.gnsStarAlgHom X (gnsVector ω Y) = gnsVector ω (X * Y) :=
  (ω.gnsNonUnitalStarAlgHom_apply_coe (a := X) (b := ω.toPreGNS Y)).trans rfl

/-- **A symmetric relation**: `ω(O* C') = ω(C* O')` for the pairs `(O, C)` and `(O', C')` in `δ`,
and the vectors `O Ω` are dense. -/
structure IsSymmetricRelation (δ : Submodule ℂ (A × A)) : Prop where
  symm : ∀ p ∈ δ, ∀ q ∈ δ, ω (star p.1 * q.2) = ω (star p.2 * q.1)
  dense : Dense ((fun p : A × A ↦ gnsVector ω p.1) '' δ)

/-- The pairs `(O Ω, C Ω)` for `(O, C) ∈ δ`. -/
def gnsGraph (δ : Submodule ℂ (A × A)) : Submodule ℂ (ω.GNS × ω.GNS) :=
  δ.map ((gnsVector ω).prodMap (gnsVector ω))

/-- **The Hamiltonian in the Hilbert space of a state**, `O Ω ↦ C Ω` for `(O, C) ∈ δ`. -/
def gnsHamiltonian (δ : Submodule ℂ (A × A)) : ω.GNS →ₗ.[ℂ] ω.GNS :=
  (gnsGraph ω δ).toLinearPMap

namespace IsSymmetricRelation

variable {ω} {δ : Submodule ℂ (A × A)} (h : IsSymmetricRelation ω δ)
include h

/-- The operator is well defined. -/
theorem snd_eq_zero (x : ω.GNS × ω.GNS) (hx : x ∈ gnsGraph ω δ) (h0 : x.1 = 0) : x.2 = 0 := by
  obtain ⟨p, hp, rfl⟩ := hx
  have h1 : gnsVector ω p.1 = 0 := h0
  change gnsVector ω p.2 = 0
  have h2 : IsClosed {y : ω.GNS | ⟪gnsVector ω p.2, y⟫_ℂ = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have h3 : ∀ y, ⟪gnsVector ω p.2, y⟫_ℂ = 0 := fun y ↦ by
    refine closure_minimal ?_ h2 (h.dense y)
    rintro _ ⟨q, hq, rfl⟩
    change ⟪gnsVector ω p.2, gnsVector ω q.1⟫_ℂ = 0
    rw [inner_gnsVector, ← h.symm p hp q hq, ← inner_gnsVector, h1, inner_zero_left]
  exact inner_self_eq_zero.1 (h3 _)

theorem graph_eq : (gnsHamiltonian ω δ).graph = gnsGraph ω δ :=
  Submodule.toLinearPMap_graph_eq _ h.snd_eq_zero

/-- The domain consists of the vectors `O Ω` with `(O, C) ∈ δ`, and `H O Ω = C Ω`. -/
theorem exists_of_domain (x : (gnsHamiltonian ω δ).domain) :
    ∃ p ∈ δ, gnsVector ω p.1 = x ∧ gnsVector ω p.2 = gnsHamiltonian ω δ x := by
  have h1 := (gnsHamiltonian ω δ).mem_graph x
  rw [h.graph_eq] at h1
  obtain ⟨p, hp, hpx⟩ := h1
  exact ⟨p, hp, congrArg Prod.fst hpx, congrArg Prod.snd hpx⟩

theorem mem_domain {O C : A} (hp : (O, C) ∈ δ) : gnsVector ω O ∈ (gnsHamiltonian ω δ).domain := by
  refine LinearPMap.mem_domain_of_mem_graph (y := gnsVector ω C) ?_
  rw [h.graph_eq]
  exact ⟨_, hp, rfl⟩

/-- **The Hamiltonian acts by the commutator**, `H O Ω = [H, O] Ω`. -/
theorem apply {O C : A} (hp : (O, C) ∈ δ) :
    gnsHamiltonian ω δ ⟨gnsVector ω O, h.mem_domain hp⟩ = gnsVector ω C := by
  refine (gnsHamiltonian ω δ).mem_graph_snd_inj (LinearPMap.mem_graph _ _) ?_ rfl
  rw [h.graph_eq]
  exact ⟨_, hp, rfl⟩

/-- The Hamiltonian is densely defined. -/
theorem dense_domain : Dense ((gnsHamiltonian ω δ).domain : Set ω.GNS) :=
  h.dense.mono (by
    rintro _ ⟨p, hp, rfl⟩
    exact h.mem_domain (C := p.2) hp)

/-- **The Hamiltonian is symmetric.** -/
theorem isFormalAdjoint : (gnsHamiltonian ω δ).IsFormalAdjoint (gnsHamiltonian ω δ) := fun x y ↦ by
  obtain ⟨p, hp, hp1, hp2⟩ := h.exists_of_domain x
  obtain ⟨q, hq, hq1, hq2⟩ := h.exists_of_domain y
  rw [← hp1, ← hp2, ← hq1, ← hq2, inner_gnsVector, inner_gnsVector, h.symm p hp q hq]

/-- **The gap** `Δ` of the Hamiltonian above the vector `Ω`, on its domain. -/
theorem gap_le {Δ : ℝ}
    (hgap : ∀ p ∈ δ, Δ * ((ω (star p.1 * p.1)).re - ‖ω p.1‖ ^ 2) ≤ (ω (star p.1 * p.2)).re)
    (x : (gnsHamiltonian ω δ).domain) :
    Δ * (‖(x : ω.GNS)‖ ^ 2 - ‖⟪gnsVector ω 1, x⟫_ℂ‖ ^ 2) ≤
      (⟪(x : ω.GNS), gnsHamiltonian ω δ x⟫_ℂ).re := by
  obtain ⟨p, hp, hp1, hp2⟩ := h.exists_of_domain x
  have h1 : (ω (star p.1 * p.1)).re = ‖gnsVector ω p.1‖ ^ 2 := by
    rw [← inner_gnsVector]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [← hp1, ← hp2, inner_gnsVector, inner_gnsVector, star_one, one_mul, ← h1]
  exact hgap p hp

/-- An operator with a gap `Δ ≥ 0` above a unit vector `Ω` is positive. -/
theorem re_inner_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) (h1 : ω 1 = 1)
    (hgap : ∀ p ∈ δ, Δ * ((ω (star p.1 * p.1)).re - ‖ω p.1‖ ^ 2) ≤ (ω (star p.1 * p.2)).re)
    (x : (gnsHamiltonian ω δ).domain) :
    0 ≤ (⟪(x : ω.GNS), gnsHamiltonian ω δ x⟫_ℂ).re := by
  refine (mul_nonneg hΔ (sub_nonneg.2 ?_)).trans (h.gap_le hgap x)
  have h2 := norm_inner_le_norm (𝕜 := ℂ) (gnsVector ω 1) (x : ω.GNS)
  rw [norm_gnsVector_one ω h1, one_mul] at h2
  gcongr

end IsSymmetricRelation

/-- **The vectors annihilated by an operator with a gap** `Δ > 0` above a unit vector `Ω` are the
multiples of `Ω`. -/
theorem mem_span_of_gap {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] {Ω x y : 𝓗}
    (hΩ : ‖Ω‖ = 1) {Δ : ℝ} (hΔ : 0 < Δ) (h : Δ * (‖x‖ ^ 2 - ‖⟪Ω, x⟫_ℂ‖ ^ 2) ≤ (⟪x, y⟫_ℂ).re)
    (hy : y = 0) : x ∈ Submodule.span ℂ {Ω} := by
  rw [hy, inner_zero_right, Complex.zero_re] at h
  have h1 : ‖x‖ ^ 2 - ‖⟪Ω, x⟫_ℂ‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h hΔ
  have h2 : ‖x - ⟪Ω, x⟫_ℂ • Ω‖ ^ 2 = ‖x‖ ^ 2 - ‖⟪Ω, x⟫_ℂ‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, inner_smul_right, norm_smul, hΩ, mul_one, ← inner_conj_symm x Ω,
      Complex.mul_conj', ← Complex.ofReal_pow]
    change ‖x‖ ^ 2 - 2 * ‖⟪Ω, x⟫_ℂ‖ ^ 2 + ‖⟪Ω, x⟫_ℂ‖ ^ 2 = _
    ring
  have h3 : x - ⟪Ω, x⟫_ℂ • Ω = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff]
    exact le_antisymm (h2.trans_le h1) (sq_nonneg _)
  rw [sub_eq_zero.1 h3]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self Ω)

end ManyBody

end
