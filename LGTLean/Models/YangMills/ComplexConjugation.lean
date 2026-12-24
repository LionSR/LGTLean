/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.StrongCouplingGap

/-!
# Complex conjugation of the states of the pure theory

The complex conjugate of a wave function `ψ` of the configurations `g : E → G` of a pure lattice
gauge theory is again a finite combination of products of representative functions
(`LGT.YangMills.exists_isConjState`). Conjugation

* maps gauge-invariant states to gauge-invariant states
  (`LGT.YangMills.IsConjState.mem_physical`);
* conjugates scalar products (`LGT.YangMills.IsConjState.latticeInner`);
* commutes with the electric energy `E_e²` of a link and changes the sign of the electric field
  `E_e(X)` of a Hermitian generator;
* maps a Wilson loop to the Wilson loop of the reversed path
  (`LGT.YangMills.IsConjState.wilsonLoop`).

So the Kogut–Susskind Hamiltonian is real, while the expectation of the electric field in `conj ψ`
is minus that in `ψ`. This is used for the upper bound on the energy of a string in
`LGTLean/Models/YangMills/StringTensionUpper.lean`.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)

/-- The wave function `ψ'` is the complex conjugate of `ψ`. -/
def IsConjState (ψ ψ' : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) : Prop :=
  ∀ g : E → G, evalConfig (fun _ ↦ LinearMap.id) g ψ' =
    star (evalConfig (fun _ ↦ LinearMap.id) g ψ)

namespace IsConjState

variable {ψ ψ' φ φ' : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}

omit [DecidableEq V] [DecidableEq E] in
theorem symm (h : IsConjState ψ ψ') : IsConjState ψ' ψ := fun g ↦ by rw [h g, star_star]

omit [DecidableEq V] [DecidableEq E] in
theorem zero : IsConjState (0 : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) 0 := fun g ↦ by simp

omit [DecidableEq V] [DecidableEq E] in
theorem add (h : IsConjState ψ ψ') (h' : IsConjState φ φ') : IsConjState (ψ + φ) (ψ' + φ') :=
  fun g ↦ by rw [map_add, map_add, h, h', star_add]

omit [DecidableEq V] [DecidableEq E] in
theorem smul (h : IsConjState ψ ψ') (c : ℂ) : IsConjState (c • ψ) (star c • ψ') :=
  fun g ↦ by rw [map_smul, map_smul, h, smul_eq_mul, smul_eq_mul, star_mul']

omit [DecidableEq V] [DecidableEq E] in
theorem real_smul (h : IsConjState ψ ψ') (r : ℝ) : IsConjState ((r : ℂ) • ψ) ((r : ℂ) • ψ') := by
  simpa using h.smul (r : ℂ)

omit [DecidableEq V] [DecidableEq E] in
theorem sum {κ : Type*} {s : Finset κ} {u u' : κ → (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (h : ∀ k ∈ s, IsConjState (u k) (u' k)) : IsConjState (∑ k ∈ s, u k) (∑ k ∈ s, u' k) :=
  fun g ↦ by
    rw [map_sum, map_sum, star_sum]
    exact Finset.sum_congr rfl fun k hk ↦ h k hk g

/-- **The conjugate of a Wilson loop is the Wilson loop of the reversed path.** -/
theorem wilsonLoop (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (h : IsConjState ψ ψ') {x : V}
    (p : Λ.Path x x) : IsConjState ((system Λ (noMatter V D)).wilsonLoop p ψ)
      ((system Λ (noMatter V D)).wilsonLoop p.reverse ψ') := fun g ↦ by
  have h1 : D (p.holonomy g)⁻¹ = (D (p.holonomy g))ᴴ := by
    refine left_inv_eq_right_inv (a := D (p.holonomy g)) ?_
      (mem_unitaryGroup_iff.1 (hU (p.holonomy g)))
    rw [← map_mul, inv_mul_cancel, map_one]
  rw [evalConfig_wilsonLoop, evalConfig_wilsonLoop, h, Lattice.Path.holonomy_reverse, h1,
    trace_conjTranspose, star_mul']

end IsConjState

variable (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

/-- **Every state has a complex conjugate.** If the link operator `K'` is the complex conjugate of
`K`, the conjugate of `K_e ψ` is `K'_e ψ'`, and conjugation commutes with gauge transformations. -/
theorem exists_isConjState (ψ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    ∃ ψ', IsConjState ψ ψ' ∧
      (∀ (e : E) (K K' : Module.End ℂ (Space D)), (∀ f, K' (conj hU f) = conj hU (K f)) →
        IsConjState ((system Λ (noMatter V D)).linkEmb e K ψ)
          ((system Λ (noMatter V D)).linkEmb e K' ψ')) ∧
      ∀ h : V → G, IsConjState (((system Λ (noMatter V D)).gauge h : Module.End ℂ _) ψ)
        (((system Λ (noMatter V D)).gauge h : Module.End ℂ _) ψ') := by
  -- product states
  have hpure : ∀ (m : V → ℂ) (l : E → Space D),
      IsConjState (PiTensorProduct.tprod ℂ m ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ l)
        (PiTensorProduct.tprod ℂ (fun v ↦ star (m v)) ⊗ₜ[ℂ]
          PiTensorProduct.tprod ℂ fun e ↦ conj hU (l e)) := fun m l g ↦ by
    rw [evalConfig, tensorFunctional_tprod, tensorFunctional_tprod, star_mul', star_prod, star_prod]
    rfl
  let B := productBasis (noMatterBasis V) fun _ : E ↦ Module.Basis.ofVectorSpace ℂ (Space D)
  have hψ := B.mem_span ψ
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    rw [productBasis_apply]
    set m : V → ℂ := fun v ↦ noMatterBasis V v (p.1 v)
    set l : E → Space D := fun e ↦ Module.Basis.ofVectorSpace ℂ (Space D) (p.2 e)
    refine ⟨_, hpure m l, fun e K K' hK ↦ ?_, fun h ↦ ?_⟩
    · rw [system, GaugeSystem.tensor_linkEmb_tprod, GaugeSystem.tensor_linkEmb_tprod]
      have h1 : Function.update (fun e ↦ conj hU (l e)) e (K' (conj hU (l e))) =
          fun e' ↦ conj hU (Function.update l e (K (l e)) e') := by
        funext e'
        by_cases he : e' = e
        · subst he
          simp [hK]
        · simp [Function.update_of_ne he]
      rw [h1]
      exact hpure m _
    · rw [system, GaugeSystem.tensor_gauge_tprod, GaugeSystem.tensor_gauge_tprod]
      exact hpure m _
  | zero => exact ⟨0, .zero, fun e K K' _ ↦ by simpa using IsConjState.zero,
      fun h ↦ by simpa using IsConjState.zero⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx, hxK, hxg⟩ := hx
    obtain ⟨y', hy, hyK, hyg⟩ := hy
    refine ⟨x' + y', hx.add hy, fun e K K' hK ↦ ?_, fun h ↦ ?_⟩
    · rw [map_add, map_add]
      exact (hxK e K K' hK).add (hyK e K K' hK)
    · rw [map_add, map_add]
      exact (hxg h).add (hyg h)
  | smul c x _ hx =>
    obtain ⟨x', hx, hxK, hxg⟩ := hx
    refine ⟨star c • x', hx.smul c, fun e K K' hK ↦ ?_, fun h ↦ ?_⟩
    · rw [map_smul, map_smul]
      exact (hxK e K K' hK).smul c
    · rw [map_smul, map_smul]
      exact (hxg h).smul c

/-! ### Scalar products and gauge invariance -/

section Haar

omit [DecidableEq E] in
/-- Conjugation conjugates the scalar products of `L²(G^E)`. -/
theorem IsConjState.latticeInner [MeasurableSpace G] (μ : Measure G)
    {ψ ψ' φ φ' : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} (h : IsConjState ψ ψ')
    (h' : IsConjState φ φ') :
    YangMills.latticeInner (noMatterBasis V) μ ψ' φ' =
      star (YangMills.latticeInner (noMatterBasis V) μ ψ φ) := by
  rw [latticeInner_noMatter, latticeInner_noMatter]
  refine Eq.trans (integral_congr_ae (.of_forall fun g ↦ ?_)) integral_conj
  simp only [h g, h' g]
  exact (star_mul' _ _).symm

variable [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] (hD : Continuous D)

omit [DecidableEq V] [DecidableEq E] in
include hD hU in
/-- A state is determined by its values. -/
theorem eq_of_evalConfig_eq {ψ φ : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (h : ∀ g : E → G, evalConfig (fun _ ↦ LinearMap.id) g ψ =
      evalConfig (fun _ ↦ LinearMap.id) g φ) : ψ = φ := by
  classical
  let _ : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  rw [← sub_eq_zero, ← latticeInner_self_eq_zero (noMatterBasis V) (Measure.haarMeasure ⊤) hD hU,
    latticeInner_noMatter]
  simp [map_sub, h]

include hD hU in
/-- **The conjugate of a gauge-invariant state is gauge invariant.** -/
theorem IsConjState.mem_physical {ψ ψ' : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (h : IsConjState ψ ψ')
    (hg : ∀ h : V → G, IsConjState (((system Λ (noMatter V D)).gauge h : Module.End ℂ _) ψ)
      (((system Λ (noMatter V D)).gauge h : Module.End ℂ _) ψ'))
    (hψ : ψ ∈ (system Λ (noMatter V D)).physical) : ψ' ∈ (system Λ (noMatter V D)).physical := by
  rw [GaugeSystem.mem_physical_iff] at hψ ⊢
  exact fun k ↦ eq_of_evalConfig_eq hU hD fun g ↦ by rw [hg k g, hψ k, h g]

end Haar

end YangMills

end LGT

end
