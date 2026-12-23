/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.GroupElementWilson
import LGTLean.Rep.Intertwiner
import Mathlib.Tactic.Group

/-!
# Gauge transformations in the group-element basis

In a pure gauge theory whose links are in the group-element basis, the gauge transformation `k`
sends the product basis state of a configuration `g` of group elements to the basis state of
`k · g`, with `(k · g)(e) = k(src e) g(e) k(dst e)⁻¹`. A state is gauge invariant exactly when
its wave function is constant on the orbits of this action. This holds for every group and
every lattice.

Source: Zohar and Burrello, arXiv:1409.3085v2: the gauge transformation of the link variable
`U → D(g)⁻¹ U D(h)` with `g` at the source and `h` at the target (line 362), and physical states
`Θ_{g,n} |phys⟩ = |phys⟩` (lines 367–370). In the group-element basis this is the action on
`|g_e⟩` derived from `gUh`. Haegeman et al., arXiv:1407.1025v2, line 105, has the same action
with the opposite orientation.

## Main definitions

* `LGT.GroupElement.pureSystem` — the pure gauge theory with links in the group-element basis.
* `LGT.GroupElement.gaugeAct` — the action of the gauge group on configurations of group
  elements.
* `LGT.GroupElement.higgsMatter` — Higgs matter in the group-element basis, transformed by the
  left translations.

## Main results

* `LGT.GroupElement.holonomy_gaugeAct` — a gauge transformation multiplies the holonomy of a
  path by its values at the two ends.
* `LGT.GroupElement.gauge_tensorBasis` — a gauge transformation acts on product basis states
  through `gaugeAct`.
* `LGT.GroupElement.gauge_invariant_iff` — **a state is gauge invariant exactly when its wave
  function is constant on gauge orbits**.
* `LGT.GroupElement.gauge_tensorBasis_higgsMatter` — with Higgs matter, a gauge transformation
  `k` sends the product basis state of `(m, g)` to that of `(k m, k · g)`.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace GroupElement

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} [DecidableEq V] [DecidableEq E] (D : G →* Matrix n n 𝕜) (Λ : Lattice V E)

/-- The pure gauge theory with links in the group-element basis: one state at every vertex, on
which the gauge group acts trivially. -/
abbrev pureSystem :=
  system (𝕜 := 𝕜) (XM := fun _ : V ↦ Unit) Λ fun _ ↦ Matter.trivial D _

variable {Λ}

/-- The action of a gauge transformation on a configuration of group elements on the links:
`(k · g)(e) = k(src e) g(e) k(dst e)⁻¹`. -/
def gaugeAct (k : V → G) (g : E → G) : E → G :=
  fun e ↦ k (Λ.src e) * g e * (k (Λ.dst e))⁻¹

omit [DecidableEq V] [DecidableEq E] in
theorem gaugeAct_gaugeAct (k k' : V → G) (g : E → G) :
    gaugeAct (Λ := Λ) k (gaugeAct (Λ := Λ) k' g) = gaugeAct (Λ := Λ) (k * k') g := by
  funext e
  simp [gaugeAct, mul_assoc]

omit [DecidableEq V] [DecidableEq E] in
theorem gaugeAct_one (g : E → G) : gaugeAct (Λ := Λ) 1 g = g := by
  funext e
  simp [gaugeAct]

omit [DecidableEq V] [DecidableEq E] in
/-- **Covariance of holonomies**: a gauge transformation multiplies the holonomy of a path from
`x` to `y` by its value at `x` on the left and by the inverse of its value at `y` on the right. -/
theorem holonomy_gaugeAct (k : V → G) (g : E → G) : ∀ {x y : V} (p : Λ.Path x y),
    p.holonomy (gaugeAct (Λ := Λ) k g) = k x * p.holonomy g * (k y)⁻¹
  | _, _, .nil _ => by simp [Lattice.Path.holonomy]
  | _, _, .forward e p => by
    simp only [Lattice.Path.holonomy, holonomy_gaugeAct k g p, gaugeAct]
    group
  | _, _, .backward e p => by
    simp only [Lattice.Path.holonomy, holonomy_gaugeAct k g p, gaugeAct]
    group

/-- The action of a gauge transformation, as a permutation of the configurations of matter and
links (the matter configuration is unchanged). -/
def gaugePerm (k : V → G) : (V → Unit) × (E → G) ≃ (V → Unit) × (E → G) where
  toFun p := (p.1, gaugeAct (Λ := Λ) k p.2)
  invFun p := (p.1, gaugeAct (Λ := Λ) k⁻¹ p.2)
  left_inv p := by simp [gaugeAct_gaugeAct, gaugeAct_one]
  right_inv p := by simp [gaugeAct_gaugeAct, gaugeAct_one]

variable [Fintype V] [Fintype E]

/-- **A gauge transformation acts on a product basis state through `gaugeAct`.** -/
theorem gauge_tensorBasis (k : V → G) (m : V → Unit) (g : E → G) :
    ((pureSystem (𝕜 := 𝕜) D Λ).gauge k : Module.End 𝕜 _) (tensorBasis 𝕜 m g) =
      tensorBasis 𝕜 m (gaugeAct (Λ := Λ) k g) := by
  have hM : (pureSystem (𝕜 := 𝕜) D Λ).gaugeMatter k = 1 := by
    have h1 : MonoidHom.pi (pureSystem (𝕜 := 𝕜) D Λ).matterAct k = 1 := by
      funext v
      rfl
    change MonoidHom.noncommPiCoprod (pureSystem (𝕜 := 𝕜) D Λ).matterUnitHom
      (pureSystem (𝕜 := 𝕜) D Λ).matterUnitHom_pairwise
      (MonoidHom.pi (pureSystem (𝕜 := 𝕜) D Λ).matterAct k) = 1
    rw [h1, map_one]
  have hL : (pureSystem (𝕜 := 𝕜) D Λ).gaugeLinks k =
      Finset.univ.noncommProd
        (fun e ↦ (GaugeSystem.tensor (ML := fun _ : E ↦ G →₀ 𝕜) Λ (fun _ ↦ gaugeLink D)
          (fun _ : V ↦ Matter.trivial D (Module.End 𝕜 (Unit →₀ 𝕜)))).linkEmb e
          (leftHom 𝕜 G (k (Λ.src e)) * rightHom 𝕜 G (k (Λ.dst e))))
        (fun e _ e' _ h ↦ (pureSystem (𝕜 := 𝕜) D Λ).link_commute h _ _) :=
    rfl
  rw [GaugeSystem.coe_gauge, hM, mul_one, hL]
  refine (GaugeSystem.tensor_noncommProd_linkEmb_tensorBasis (XL := fun _ : E ↦ G)
    (XM := fun _ : V ↦ Unit) Λ _ _
      (fun e ↦ leftHom 𝕜 G (k (Λ.src e)) * rightHom 𝕜 G (k (Λ.dst e)))
      (fun e h ↦ k (Λ.src e) * h * (k (Λ.dst e))⁻¹)
      (fun e h ↦ by simp [mul_assoc]) Finset.univ _ m g).trans ?_
  congr 1
  funext e
  simp [gaugeAct]

/-- The wave function of a gauge transform: its value at `k · g` is that of the state at `g`. -/
theorem repr_gauge_gaugeAct (k : V → G)
    (ψ : (⨂[𝕜] _ : V, (Unit →₀ 𝕜)) ⊗[𝕜] (⨂[𝕜] _ : E, (G →₀ 𝕜))) (p : (V → Unit) × (E → G)) :
    (tensorBasisBasis 𝕜 (fun _ : V ↦ Unit) (fun _ : E ↦ G)).repr
        (((pureSystem (𝕜 := 𝕜) D Λ).gauge k : Module.End 𝕜 _) ψ)
        (p.1, gaugeAct (Λ := Λ) k p.2) =
      (tensorBasisBasis 𝕜 (fun _ : V ↦ Unit) (fun _ : E ↦ G)).repr ψ p :=
  Module.Basis.repr_apply_eq_of_apply_eq_basis _ _ (gaugePerm k)
    (fun q ↦ by
      rw [tensorBasisBasis_apply, tensorBasisBasis_apply]
      exact gauge_tensorBasis D k _ _)
    ψ p

/-- **A state of the pure gauge theory is gauge invariant exactly when its wave function is
constant on gauge orbits.** Source: arXiv:1409.3085v2, lines 367–370. -/
theorem gauge_invariant_iff (ψ : (⨂[𝕜] _ : V, (Unit →₀ 𝕜)) ⊗[𝕜] (⨂[𝕜] _ : E, (G →₀ 𝕜))) :
    (∀ k : V → G, ((pureSystem (𝕜 := 𝕜) D Λ).gauge k : Module.End 𝕜 _) ψ = ψ) ↔
      ∀ (k : V → G) (p : (V → Unit) × (E → G)),
        (tensorBasisBasis 𝕜 (fun _ : V ↦ Unit) (fun _ : E ↦ G)).repr ψ
            (p.1, gaugeAct (Λ := Λ) k p.2) =
          (tensorBasisBasis 𝕜 (fun _ : V ↦ Unit) (fun _ : E ↦ G)).repr ψ p := by
  set b := tensorBasisBasis 𝕜 (fun _ : V ↦ Unit) (fun _ : E ↦ G)
  have hperm : ∀ (k : V → G) (x) (p : (V → Unit) × (E → G)),
      b.repr (((pureSystem (𝕜 := 𝕜) D Λ).gauge k : Module.End 𝕜 _) x) (gaugePerm k p) =
        b.repr x p := repr_gauge_gaugeAct D
  constructor
  · intro h k p
    have := hperm k ψ p
    rwa [h k] at this
  · intro h k
    refine b.repr.injective (Finsupp.ext fun q ↦ ?_)
    have hq : q = gaugePerm (Λ := Λ) k ((gaugePerm (Λ := Λ) k).symm q) :=
      ((gaugePerm (Λ := Λ) k).apply_symm_apply q).symm
    rw [hq, hperm]
    exact (h k _).symm

/-! ### Higgs matter -/

/-- **Higgs matter in the group-element basis**: a copy of `ℂ[G]` at the vertex, on which the
gauge group acts by the left translations `|h⟩ ↦ |g h⟩`, with the multiplets the column `a₀` of
the link variable and the row `a₀` of the reverse link variable of
`LGT.GroupElement.gaugeLink`: `ψ_a |h⟩ = D(h)_{a a₀} |h⟩` and `ψ†_a |h⟩ = D(h⁻¹)_{a₀ a} |h⟩`.
For `G = ℤ₂` on the basis `|1⟩, |-1⟩` the transformation by `-1` is `σ^x`, and in the sign
representation `ψ = ψ† = σ^z`. Source: arXiv:1407.1025v2, line 249 (the Higgs matter of the
`ℤ₂` example, `U_v(-1) = σ^x` on the basis `|1⟩, |-1⟩`). -/
def higgsMatter (a₀ : n) : Matter D (Module.End 𝕜 (G →₀ 𝕜)) where
  charge := (gaugeLink D).left
  ψ a := (gaugeLink D).U a a₀
  ψdag a := (gaugeLink D).Urev a₀ a
  charge_ψ g := funext fun a ↦ by
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using
      congrFun (congrFun ((gaugeLink D).left_U g) a) a₀
  charge_ψdag g := funext fun a ↦ by
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using
      congrFun (congrFun ((gaugeLink D).left_Urev g) a₀) a

variable (Λ) in
/-- **A gauge transformation acts on the product basis states of Higgs matter and group-element
links** by the left translation of the matter and by `gaugeAct` on the links. -/
theorem gauge_tensorBasis_higgsMatter (a₀ : n) (k m : V → G) (g : E → G) :
    ((system (𝕜 := 𝕜) Λ fun _ ↦ higgsMatter D a₀).gauge k : Module.End 𝕜 _)
        (tensorBasis 𝕜 m g) =
      tensorBasis 𝕜 (k * m) (gaugeAct (Λ := Λ) k g) := by
  rw [tensorBasis, basisVec, basisVec, GaugeSystem.tensor_gauge_tprod]
  congr 2 <;> funext
  · exact leftHom_single _ _ _
  · rw [GaugeLink.leftRight_apply, Units.val_mul, Module.End.mul_apply]
    change leftHom 𝕜 G _ (rightHom 𝕜 G _ _) = _
    simp [gaugeAct, mul_assoc]

end GroupElement

end LGT

end
