/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GroupedSites
import Mathlib.Logic.Equiv.Fintype

/-!
# Grouped sites with a uniform number of labels

Let the sites `e ∈ E` have positions `pos e ∈ V` and finite sets `X e` of states, and let the states
of the sites at the position `v` be labelled by some of the numbers below `q`, by an injective map
`j v`. The number of states may differ from position to position; the number `q` does not. A state
`χ` of the sites becomes the state `ManyBody.embedVector j χ` on `V` with `q` states at every
position, with amplitude zero on the labels that are not used.

The choice of the labels is immaterial: two choices differ by a permutation of the labels at every
position (`ManyBody.exists_perm_embedVector`).

This file mentions no gauge theory and belongs in QICLean.
-/

noncomputable section

namespace ManyBody

variable {E V : Type*} {X : E → Type*} {pos : E → V} {q : ℕ}
  (j : ∀ v, (∀ e : {e // pos e = v}, X e) ↪ Fin q)

/-- The labels of the positions for a configuration of the sites. -/
def embedConfig : Config X ↪ (V → Fin q) where
  toFun a v := j v fun e ↦ a e
  inj' _ _ h := funext fun e ↦ congrFun ((j (pos e)).injective (congrFun h (pos e))) ⟨e, rfl⟩

theorem embedConfig_apply (a : Config X) (v : V) : embedConfig j a v = j v fun e ↦ a e := rfl

/-- **A state of the sites as one of the positions**, with amplitude zero on the labels that are not
used. -/
def embedVector (χ : EuclideanSpace ℂ (Config X)) : EuclideanSpace ℂ (V → Fin q) :=
  WithLp.toLp 2 (Function.extend (embedConfig j) (WithLp.ofLp χ) 0)

theorem embedVector_apply (χ : EuclideanSpace ℂ (Config X)) (a : Config X) :
    embedVector j χ (embedConfig j a) = χ a := (embedConfig j).injective.extend_apply _ _ _

theorem embedVector_apply_of_notMem (χ : EuclideanSpace ℂ (Config X)) {x : V → Fin q}
    (hx : x ∉ Set.range (embedConfig j)) : embedVector j χ x = 0 :=
  Function.extend_apply' _ _ _ hx

/-- A vector that agrees with `χ` on the labels that are used, and vanishes on the others. -/
theorem eq_embedVector {χ : EuclideanSpace ℂ (Config X)} {ψ : EuclideanSpace ℂ (V → Fin q)}
    (h1 : ∀ a, ψ (embedConfig j a) = χ a) (h2 : ∀ x ∉ Set.range (embedConfig j), ψ x = 0) :
    ψ = embedVector j χ := by
  ext x
  by_cases hx : x ∈ Set.range (embedConfig j)
  · obtain ⟨a, rfl⟩ := hx
    rw [h1, embedVector_apply]
  · rw [h2 x hx, embedVector_apply_of_notMem j χ hx]

/-- **The labels are immaterial.** -/
theorem exists_perm_embedVector (j' : ∀ v, (∀ e : {e // pos e = v}, X e) ↪ Fin q) :
    ∃ π : V → Equiv.Perm (Fin q), ∀ (χ : EuclideanSpace ℂ (Config X)) (x : V → Fin q),
      embedVector j' χ (fun v ↦ π v (x v)) = embedVector j χ x := by
  classical
  let r (v : V) : {x // x ∈ Set.range (j v)} ≃ {x // x ∈ Set.range (j' v)} :=
    (Equiv.ofInjective _ (j v).injective).symm.trans (Equiv.ofInjective _ (j' v).injective)
  have hr (v : V) (c) : (r v).extendSubtype (j v c) = j' v c := by
    rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨c, rfl⟩]
    change ((Equiv.ofInjective _ (j' v).injective)
      ((Equiv.ofInjective _ (j v).injective).symm ⟨j v c, _⟩)).val = _
    rw [Equiv.ofInjective_symm_apply]
    rfl
  have hconf (a : Config X) :
      (fun v ↦ (r v).extendSubtype (embedConfig j a v)) = embedConfig j' a :=
    funext fun v ↦ hr v _
  refine ⟨fun v ↦ (r v).extendSubtype, fun χ x ↦ ?_⟩
  by_cases hx : x ∈ Set.range (embedConfig j)
  · obtain ⟨a, rfl⟩ := hx
    rw [hconf, embedVector_apply, embedVector_apply]
  · rw [embedVector_apply_of_notMem j χ hx, embedVector_apply_of_notMem]
    rintro ⟨a, ha⟩
    refine hx ⟨a, funext fun v ↦ (r v).extendSubtype.injective ?_⟩
    rw [← congrFun ha v]
    exact congrFun (hconf a) v

theorem embedVector_sub (χ χ' : EuclideanSpace ℂ (Config X)) :
    embedVector j (χ - χ') = embedVector j χ - embedVector j χ' := by
  refine (eq_embedVector j (fun a ↦ ?_) fun x hx ↦ ?_).symm
  · rw [PiLp.sub_apply, embedVector_apply, embedVector_apply, PiLp.sub_apply]
  · rw [PiLp.sub_apply, embedVector_apply_of_notMem j _ hx, embedVector_apply_of_notMem j _ hx,
      sub_zero]

/-- New names of the positions. -/
def renameLabels {W : Type*} (ρ : W ≃ V) {vtx : E → W}
    (j : ∀ v, (∀ e : {e // ρ (vtx e) = v}, X e) ↪ Fin q) (w : W) :
    (∀ e : {e // vtx e = w}, X e) ↪ Fin q where
  toFun c := j (ρ w) fun e ↦ c ⟨e.val, ρ.injective e.property⟩
  inj' _ _ h := funext fun e ↦
    congrFun ((j (ρ w)).injective h) ⟨e.val, congrArg ρ e.property⟩

theorem embedVector_renameLabels {W : Type*} (ρ : W ≃ V) {vtx : E → W}
    (j : ∀ v, (∀ e : {e // ρ (vtx e) = v}, X e) ↪ Fin q) (χ : EuclideanSpace ℂ (Config X))
    (x : V → Fin q) : embedVector (renameLabels ρ j) χ (fun w ↦ x (ρ w)) = embedVector j χ x := by
  have h (a : Config X) (w : W) : embedConfig (renameLabels ρ j) a w = embedConfig j a (ρ w) := rfl
  by_cases hx : x ∈ Set.range (embedConfig j)
  · obtain ⟨a, rfl⟩ := hx
    rw [embedVector_apply]
    exact embedVector_apply (renameLabels ρ j) χ a
  · rw [embedVector_apply_of_notMem j χ hx, embedVector_apply_of_notMem]
    rintro ⟨a, ha⟩
    refine hx ⟨a, funext fun v ↦ ?_⟩
    have h1 := congrFun ha (ρ.symm v)
    rw [h, Equiv.apply_symm_apply] at h1
    exact h1

section Norm

variable [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [∀ e, Fintype (X e)]

theorem inner_embedVector (χ χ' : EuclideanSpace ℂ (Config X)) :
    inner ℂ (embedVector j χ) (embedVector j χ') = inner ℂ χ χ' := by
  classical
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine (Finset.sum_of_injOn (embedConfig j) (embedConfig j).injective.injOn
    (fun _ _ ↦ Finset.mem_coe.2 (Finset.mem_univ _)) (fun x _ hx ↦ ?_) fun a _ ↦ ?_).symm
  · rw [embedVector_apply_of_notMem j χ fun ⟨a, ha⟩ ↦
      hx ⟨a, Finset.mem_coe.2 (Finset.mem_univ _), ha⟩, inner_zero_left]
  · rw [embedVector_apply, embedVector_apply]

theorem norm_embedVector (χ : EuclideanSpace ℂ (Config X)) : ‖embedVector j χ‖ = ‖χ‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, inner_embedVector]

end Norm

end ManyBody

end
