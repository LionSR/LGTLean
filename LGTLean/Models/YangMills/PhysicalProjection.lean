/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PhysicalSpace
import LGTLean.Net.InvariantProjection

/-!
# The projection onto the gauge-invariant algebraic states

In a lattice gauge theory with a compact gauge group and arbitrary matter, not necessarily with
unitary gauge transformations, every algebraic state has a nearest gauge-invariant one, which is
algebraic as well: the gauge transformations and their adjoints preserve the finite-dimensional
space of the states with the functions of the links in a cutoff. So there is an orthogonal
projection onto the gauge-invariant states that acts on the algebraic states, and it commutes with
every symmetric operator that preserves them
(`LGT.YangMills.exists_projection_physical`).
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type*} [∀ v, Fintype (κM v)]
  (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] (μ : Measure G) [IsFiniteMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {Λ : Lattice V E}
  (matter : ∀ v, Matter D (Module.End ℂ (MM v))) (hD : Continuous D)
  (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

include hU in
omit [DecidableEq E] in
/-- The embedding of the algebraic states in `L²` is injective. -/
theorem injective_stateL2 : Function.Injective (stateL2 (E := E) bM μ hD) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  refine (latticeInner_self_eq_zero bM μ hD hU).1 ?_
  rw [← inner_stateL2 bM μ hD, hx, inner_zero_left]

include hD hU in
/-- **Every algebraic state has a nearest gauge-invariant one**, which is algebraic. -/
theorem exists_nearest_physical (x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    ∃ l ∈ (system Λ matter).physical, ∀ l' ∈ (system Λ matter).physical,
      latticeInner bM μ l' (x - l) = 0 := by
  have : ∀ v, Module.Finite ℂ (MM v) := fun v ↦ Module.Finite.of_basis (bM v)
  obtain ⟨F, hF, hx⟩ := exists_mem_cutoffStates (MM := MM) x
  have := finiteDimensional_cutoffStates (E := E) (MM := MM) hF
  let J := stateL2 (E := E) bM μ hD
  let K : Submodule ℂ (L2State E κM μ) := (cutoffStates E MM F).map J
  let K₀ : Submodule ℂ (L2State E κM μ) :=
    (cutoffStates E MM F ⊓ (system Λ matter).physical).map J
  have : FiniteDimensional ℂ (cutoffStates E MM F ⊓ (system Λ matter).physical : Submodule ℂ _) :=
    Submodule.finiteDimensional_inf_left _ _
  obtain ⟨l, ⟨hlF, hl⟩, hlx⟩ := K₀.starProjection_apply_mem (J x)
  refine ⟨l, hl, fun l' hl' ↦ ?_⟩
  -- The projection of an invariant state onto the cutoff is invariant.
  obtain ⟨z, hz, hzl⟩ := K.starProjection_apply_mem (J l')
  have hz' : z ∈ (system Λ matter).physical := by
    refine (GaugeSystem.mem_physical_iff _ _).2 fun h ↦ injective_stateL2 bM μ hD hU ?_
    change J _ = J _
    rw [← gaugeStateL2_stateL2 bM μ matter, hzl]
    refine apply_starProjection_eq_of_adjoint K (gaugeStateL2 bM μ Λ matter h) ?_ ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨_, gauge_mem_cutoffStates matter hF h hy, (gaugeStateL2_stateL2 bM μ matter h y).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨y', hy', h1⟩ := exists_adjoint_gaugeStateL2 bM μ (hD := hD) matter hF h hy
      exact ⟨_, ⟨y', hy', rfl⟩, h1⟩
    · rw [gaugeStateL2_stateL2, (GaugeSystem.mem_physical_iff _ _).1 hl' h]
  have hK : J (x - l) ∈ K := ⟨_, sub_mem hx hlF, rfl⟩
  rw [← inner_stateL2 bM μ hD]
  change ⟪J l', J (x - l)⟫_ℂ = 0
  have h1 : ⟪J l' - J z, J (x - l)⟫_ℂ = 0 := by
    rw [hzl]
    exact K.starProjection_inner_eq_zero _ _ hK
  have h2 : ⟪J z, J (x - l)⟫_ℂ = 0 := by
    rw [map_sub, hlx, ← inner_conj_symm, K₀.starProjection_inner_eq_zero _ _ ⟨z, ⟨hz, hz'⟩, rfl⟩,
      map_zero]
  rw [inner_sub_left, h2, sub_zero] at h1
  exact h1

omit [∀ v, Fintype (κM v)] in
/-- **The orthogonal projection onto the gauge-invariant states** acts on the algebraic states, for
arbitrary matter. It commutes with every symmetric operator that preserves the gauge-invariant
states. The inner product is the one of `L²(G^E)`, with the matter in the orthonormal bases `bM`,
written in an orthonormal basis `b` of the representative functions. -/
theorem exists_projection_physical [∀ v, Finite (κM v)] {κ : Type*} {b : Module.Basis κ ℂ (Space D)}
    (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f') :
    ∃ P : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)),
      IsAdjoint (productBasis bM fun _ : E ↦ b) P P ∧ P * P = P ∧
      LinearMap.range P = (system Λ matter).physical ∧
      (∀ x ∈ (system Λ matter).physical, P x = x) ∧
      ∀ A : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)),
        IsAdjoint (productBasis bM fun _ : E ↦ b) A A →
        (∀ x ∈ (system Λ matter).physical, A x ∈ (system Λ matter).physical) → Commute P A := by
  have := fun v ↦ Fintype.ofFinite (κM v)
  refine exists_projection fun x ↦ ?_
  obtain ⟨l, hl, h⟩ := exists_nearest_physical bM μ matter hD hU (Λ := Λ) x
  exact ⟨l, hl, fun l' hl' ↦ by rw [← latticeInner_eq_basisInner bM μ hD hU hb, h l' hl']⟩

end YangMills

end LGT

end
