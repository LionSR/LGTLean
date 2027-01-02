/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Rep.FiniteGroupAverage
import QICLean.Algebra.Kronecker.PiKroneckerProducts
import QICLean.ManyBody.Sites.Placement.Basic

/-!
# The gauge transformations of variables on links with matrix representations

Finitely many variables, each with a finite-dimensional space and with two ends in a set `U` of
vertices: the links of a lattice gauge theory, or the matter, with both ends at its vertex. A group
`𝒢` acts on the variable `i` from both ends, by a representation `θ i` of `𝒢 × 𝒢`; for a link in the
basis of the group elements this is `U ↦ g U h⁻¹`. The gauge group `U → 𝒢` acts on all variables by

`Θ(γ) = ⊗_i θ_i(γ(src i), γ(tgt i))`

(`LGT.linkGaugeAction`). The gauge transformations at one vertex act on the variables that end there
(`LGT.linkGaugeAction_mulSingle_mem`).

Nothing is assumed about the group: it may be finite or continuous, abelian or not. What is needed
of a compact group is that its averages are finite sums
(`LGT.GroupAverage.exists_isAveraging`).
-/

open Matrix ManyBody

noncomputable section

namespace LGT

variable {I U 𝒢 : Type*} [Fintype I] [DecidableEq I] [Group 𝒢] {X : I → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

/-- **The action of the gauge group on variables with two ends**,
`Θ(γ) = ⊗_i θ_i(γ(src i), γ(tgt i))`. -/
def linkGaugeAction (src tgt : I → U) (θ : ∀ i, 𝒢 × 𝒢 →* Matrix (X i) (X i) ℂ) :
    (U → 𝒢) →* Matrix (Config X) (Config X) ℂ :=
  piKroneckerMonoidHom.comp (MonoidHom.pi fun i ↦
    (θ i).comp ((Pi.evalMonoidHom _ (src i)).prod (Pi.evalMonoidHom _ (tgt i))))

variable (src tgt : I → U) (θ : ∀ i, 𝒢 × 𝒢 →* Matrix (X i) (X i) ℂ)

theorem linkGaugeAction_apply (γ : U → 𝒢) :
    linkGaugeAction src tgt θ γ = piKronecker fun i ↦ θ i (γ (src i), γ (tgt i)) := rfl

/-- The gauge transformations are unitary if the group acts on every variable by unitary
matrices. -/
theorem conjTranspose_linkGaugeAction_mul {θ : ∀ i, 𝒢 × 𝒢 →* Matrix (X i) (X i) ℂ}
    (hθ : ∀ i g, (θ i g)ᴴ * θ i g = 1) (γ : U → 𝒢) :
    (linkGaugeAction src tgt θ γ)ᴴ * linkGaugeAction src tgt θ γ = 1 := by
  rw [linkGaugeAction_apply, conjTranspose_piKronecker, piKronecker_mul]
  simp only [hθ]
  exact piKronecker_one

/-- **The gauge transformations at one vertex** act on the variables that end there. -/
theorem linkGaugeAction_mulSingle_mem [DecidableEq U] (u : U) (g : 𝒢) :
    linkGaugeAction src tgt θ (Pi.mulSingle u g) ∈
      supportedOperators X (Finset.univ.filter fun i ↦ src i = u ∨ tgt i = u) := by
  refine piKronecker_mem_supportedOperators fun i hi ↦ ?_
  rw [Finset.mem_filter, not_and_or, not_or] at hi
  obtain ⟨h1, h2⟩ := hi.resolve_left fun h ↦ h (Finset.mem_univ i)
  have h3 (v : U) (hv : ¬v = u) : (Pi.mulSingle u g : U → 𝒢) v = 1 := by
    rw [Pi.mulSingle_apply, ite_eq_right hv]
  exact (congrArg (θ i) (Prod.ext (h3 _ h1) (h3 _ h2))).trans (map_one (θ i))

/-- **The average over the gauge transformations at one vertex is a finite sum**, whose number of
terms depends only on the dimension `N` of the space of the variables that end there. -/
theorem exists_isAveraging_linkGaugeAction [DecidableEq U]
    {θ : ∀ i, 𝒢 × 𝒢 →* Matrix (X i) (X i) ℂ} (hθ : ∀ i g, (θ i g)ᴴ * θ i g = 1) (u : U) {N m : ℕ}
    (hN : ∏ i : {i // i ∈ Finset.univ.filter fun i ↦ src i = u ∨ tgt i = u}, Fintype.card (X i) ≤ N)
    (hm : N ^ 2 + 1 ≤ m) :
    ∃ (w : Fin m → ℂ) (g : Fin m → 𝒢), GroupAverage.IsAveraging
      ((linkGaugeAction src tgt θ).comp (MonoidHom.mulSingle (fun _ ↦ 𝒢) u)) w g := by
  set D := Finset.univ.filter fun i ↦ src i = u ∨ tgt i = u with hD
  -- the action on the variables that end at `u`
  let ρ : 𝒢 →* Matrix (RegionConfig X D) (RegionConfig X D) ℂ :=
    (linkGaugeAction (X := fun i : {i // i ∈ D} ↦ X i) (fun i ↦ src i) (fun i ↦ tgt i)
      fun i ↦ θ i).comp (MonoidHom.mulSingle (fun _ ↦ 𝒢) u)
  have hρ (g : 𝒢) : linkGaugeAction src tgt θ (Pi.mulSingle u g) = place D (ρ g) := by
    refine piKronecker_eq_place _ fun i hi ↦ ?_
    rw [hD, Finset.mem_filter, not_and_or, not_or] at hi
    obtain ⟨h1, h2⟩ := hi.resolve_left fun h ↦ h (Finset.mem_univ i)
    have h3 (v : U) (hv : ¬v = u) : (Pi.mulSingle u g : U → 𝒢) v = 1 := by
      rw [Pi.mulSingle_apply, ite_eq_right hv]
    exact (congrArg (θ i) (Prod.ext (h3 _ h1) (h3 _ h2))).trans (map_one (θ i))
  have hcard : Fintype.card (RegionConfig X D) ^ 2 + 1 ≤ m := by
    refine le_trans (Nat.succ_le_succ (Nat.pow_le_pow_left ?_ 2)) hm
    exact (Fintype.card_pi (α := fun i : {i // i ∈ D} ↦ X i)).trans_le hN
  obtain ⟨w, g, h⟩ := GroupAverage.exists_isAveraging (ρ := ρ) (fun γ ↦
    conjTranspose_linkGaugeAction_mul (X := fun i : {i // i ∈ D} ↦ X i) _ _ (fun i ↦ hθ i) _) hcard
  refine ⟨w, g, h.sum_eq_one, fun γ ↦ ?_⟩
  simp only [MonoidHom.comp_apply, MonoidHom.mulSingle_apply, hρ]
  simp only [← place_smul, ← place_sum, ← place_mul, h.mul_sum]

end LGT
