/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.GroupElementGauge

/-!
# Gauge orbits on a connected lattice

On a connected lattice, two configurations `g, g'` of group elements on the links are gauge
equivalent exactly when there is one group element `h` conjugating the holonomies of every loop at
a base vertex `b`: `hol_{g'}(ℓ) = h hol_g(ℓ) h⁻¹` for every closed path `ℓ` at `b`. The gauge
transformation is built along chosen paths `q_x` from `b` to every vertex, as
`k(x) = hol_{g'}(q_x)⁻¹ h hol_g(q_x)`: the loop `q_x e q_y⁻¹` for a link `e` from `x` to `y` then
forces `g'_e = k(x) g_e k(y)⁻¹`. Consequently a state of the pure gauge theory is gauge invariant
exactly when its wave function depends on the configuration only through the holonomies of the
loops at `b`, up to simultaneous conjugation; on a ring this is `LGT.Ring.gauge_invariant_iff`.

Source: Zohar and Burrello, arXiv:1409.3085v2, lines 367–370 (gauge-invariant states are
constant on gauge orbits) and 593–601 (the ring); the classification of orbits by the loops at
a base vertex is the standard gauge fixing along a spanning tree and is not stated there for a
general lattice.

## Main definitions

* `LGT.Lattice.Path.reverse` — a path followed backwards.

## Main results

* `LGT.Lattice.Path.holonomy_append`, `LGT.Lattice.Path.holonomy_reverse`.
* `LGT.GroupElement.exists_gaugeAct_eq_iff` — the classification of gauge orbits.
* `LGT.GroupElement.gauge_invariant_iff_loops` — gauge-invariant states.
-/

open scoped TensorProduct
open ManyBody

namespace LGT

namespace Lattice.Path

variable {V E : Type*} {Λ : Lattice V E} {G : Type*} [Group G]

/-- A path followed backwards. -/
def reverse : ∀ {x y : V}, Λ.Path x y → Λ.Path y x
  | _, _, .nil v => .nil v
  | _, _, .forward e p => p.reverse.append (.backward e (.nil _))
  | _, _, .backward e p => p.reverse.append (.forward e (.nil _))

theorem holonomy_append (g : E → G) : ∀ {x y z : V} (p : Λ.Path x y) (q : Λ.Path y z),
    (p.append q).holonomy g = p.holonomy g * q.holonomy g
  | _, _, _, .nil _, q => by simp [append, holonomy]
  | _, _, _, .forward e p, q => by
    simp only [append, holonomy, holonomy_append g p q, mul_assoc]
  | _, _, _, .backward e p, q => by
    simp only [append, holonomy, holonomy_append g p q, mul_assoc]

theorem holonomy_reverse (g : E → G) : ∀ {x y : V} (p : Λ.Path x y),
    p.reverse.holonomy g = (p.holonomy g)⁻¹
  | _, _, .nil _ => by simp [reverse, holonomy]
  | _, _, .forward e p => by
    simp [reverse, holonomy_append, holonomy_reverse g p, holonomy]
  | _, _, .backward e p => by
    simp [reverse, holonomy_append, holonomy_reverse g p, holonomy]

end Lattice.Path

namespace GroupElement

variable {G : Type*} [Group G] {V E : Type*} {Λ : Lattice V E}

/-- **Gauge orbits on a connected lattice.** For paths `q x` from a base vertex `b` to every
vertex, two configurations are gauge equivalent exactly when one group element conjugates the
holonomies of all loops at `b`. -/
theorem exists_gaugeAct_eq_iff (b : V) (q : ∀ x, Λ.Path b x) (g g' : E → G) :
    (∃ k : V → G, gaugeAct (Λ := Λ) k g = g') ↔
      ∃ h : G, ∀ ℓ : Λ.Path b b, ℓ.holonomy g' = h * ℓ.holonomy g * h⁻¹ := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k b, fun ℓ ↦ holonomy_gaugeAct k g ℓ⟩
  · rintro ⟨h, hh⟩
    refine ⟨fun x ↦ ((q x).holonomy g')⁻¹ * h * (q x).holonomy g, funext fun e ↦ ?_⟩
    have hl := hh ((q (Λ.src e)).append (.forward e (q (Λ.dst e)).reverse))
    simp only [Lattice.Path.holonomy_append, Lattice.Path.holonomy,
      Lattice.Path.holonomy_reverse] at hl
    simp only [gaugeAct]
    rw [show g' e = ((q (Λ.src e)).holonomy g')⁻¹ *
        ((q (Λ.src e)).holonomy g' * (g' e * ((q (Λ.dst e)).holonomy g')⁻¹)) *
        (q (Λ.dst e)).holonomy g' by group, hl]
    group

variable {𝕜 : Type*} [CommRing 𝕜] {n : Type*} [Fintype n] [DecidableEq n] [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] (D : G →* Matrix n n 𝕜)

/-- **The gauge-invariant states of a pure gauge theory on a connected lattice**: a state is
invariant under every gauge transformation exactly when its wave function takes the same value
on configurations whose holonomies around the loops at `b` are simultaneously conjugate.
Source: arXiv:1409.3085v2, lines 367–370; on a ring, lines 593–601. -/
theorem gauge_invariant_iff_loops (b : V) (q : ∀ x, Λ.Path b x)
    (ψ : (⨂[𝕜] _ : V, (Unit →₀ 𝕜)) ⊗[𝕜] (⨂[𝕜] _ : E, (G →₀ 𝕜))) :
    (∀ k : V → G, ((pureSystem (𝕜 := 𝕜) D Λ).gauge k : Module.End 𝕜 _) ψ = ψ) ↔
      ∀ (m : V → Unit) (g g' : E → G),
        (∃ h : G, ∀ ℓ : Λ.Path b b, ℓ.holonomy g' = h * ℓ.holonomy g * h⁻¹) →
          (tensorBasisBasis 𝕜 (fun _ : V ↦ Unit) (fun _ : E ↦ G)).repr ψ (m, g') =
            (tensorBasisBasis 𝕜 (fun _ : V ↦ Unit) (fun _ : E ↦ G)).repr ψ (m, g) := by
  rw [gauge_invariant_iff]
  constructor
  · intro H m g g' hc
    obtain ⟨k, rfl⟩ := (exists_gaugeAct_eq_iff b q g g').mpr hc
    exact H k (m, g)
  · intro H k p
    exact H p.1 p.2 _ ((exists_gaugeAct_eq_iff b q _ _).mp ⟨k, rfl⟩)

end GroupElement

end LGT
