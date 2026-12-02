/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.TensorSystem
import LGTLean.Gauge.WilsonLine
import LGTLean.Realization.GroupElement

/-!
# Wilson lines in the group-element basis

In a gauge system whose links are in the group-element basis, a product basis state assigns a
group element `g e` to every link. Every entry of every link variable is diagonal on these
states, and so is every Wilson line: its matrix on the state `|g⟩` is `D` of the holonomy of the
path. A Wilson loop multiplies `|g⟩` by the character of `D` at the holonomy of the loop, so the
magnetic term of the Kogut–Susskind Hamiltonian is diagonal in the group-element basis, with
the character of the plaquette holonomy as eigenvalue.

Source: Zohar and Burrello, arXiv:1409.3085v2, `HB` and `discmag`, lines 588–599:
`H_B = -1/(2g²) Σ_p Σ_C χ_j(C) Π_{C,p} + h.c.`, the projector `Π_{C,p}` selecting the states
whose plaquette holonomy lies in the conjugacy class `C`.

## Main results

* `LGT.GroupElement.wilsonLine_apply_tensorBasis` — the matrix of a Wilson line on a product
  basis state is `D` of the holonomy.
* `LGT.GroupElement.wilsonLoop_tensorBasis` — a Wilson loop multiplies a product basis state by
  the character of the holonomy.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace GroupElement

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} [DecidableEq V] [DecidableEq E] {D : G →* Matrix n n 𝕜} {XM : V → Type*}
  (Λ : Lattice V E) (matter : ∀ v, Matter D (Module.End 𝕜 (XM v →₀ 𝕜)))

/-- The gauge system with links in the group-element basis and the given matter. -/
abbrev system :
    GaugeSystem Λ D (fun _ : E ↦ Module.End 𝕜 (G →₀ 𝕜)) (fun v ↦ Module.End 𝕜 (XM v →₀ 𝕜))
      (Module.End 𝕜 ((⨂[𝕜] v, (XM v →₀ 𝕜)) ⊗[𝕜] (⨂[𝕜] _ : E, (G →₀ 𝕜)))) :=
  GaugeSystem.tensor (ML := fun _ ↦ G →₀ 𝕜) Λ (fun _ ↦ gaugeLink D) matter

theorem diagLink_tensorBasis (e : E) (f : G → 𝕜) (occ : ∀ v, XM v) (g : E → G) :
    (system Λ matter).linkEmb e (diagEnd f) (tensorBasis 𝕜 occ g) =
      f (g e) • tensorBasis 𝕜 occ g := by
  have h := GaugeSystem.tensor_linkEmb_tensorBasis (XL := fun _ : E ↦ G) Λ
    (fun _ ↦ gaugeLink D) matter e (diagEnd f) occ g (g e) (f (g e))
    (by rw [diagEnd_single, mul_one])
  rwa [Function.update_eq_self] at h

/-- **The matrix of a Wilson line on a product basis state is `D` of the holonomy of the path.**
-/
theorem wilsonLine_apply_tensorBasis : ∀ {x y : V} (p : Λ.Path x y) (m m' : n)
    (occ : ∀ v, XM v) (g : E → G),
    (system Λ matter).wilsonLine p m m' (tensorBasis 𝕜 occ g) =
      D (p.holonomy g) m m' • tensorBasis 𝕜 occ g
  | _, _, .nil _, m, m', occ, g => by
    by_cases h : m = m'
    · subst h
      simp [Lattice.Path.holonomy]
    · simp [Lattice.Path.holonomy, Matrix.one_apply_ne h]
  | _, _, .forward e p, m, m', occ, g => by
    rw [GaugeSystem.wilsonLine_forward, Matrix.mul_apply, LinearMap.sum_apply,
      Lattice.Path.holonomy, map_mul, Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Module.End.mul_apply, wilsonLine_apply_tensorBasis p, map_smul]
    change D (p.holonomy g) k m' • (system Λ matter).linkEmb e (diagEnd fun h ↦ D h m k)
      (tensorBasis 𝕜 occ g) = _
    rw [diagLink_tensorBasis, smul_smul, mul_comm]
  | _, _, .backward e p, m, m', occ, g => by
    rw [GaugeSystem.wilsonLine_backward, Matrix.mul_apply, LinearMap.sum_apply,
      Lattice.Path.holonomy, map_mul, Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Module.End.mul_apply, wilsonLine_apply_tensorBasis p, map_smul]
    change D (p.holonomy g) k m' • (system Λ matter).linkEmb e (diagEnd fun h ↦ D h⁻¹ m k)
      (tensorBasis 𝕜 occ g) = _
    rw [diagLink_tensorBasis, smul_smul, mul_comm]

/-- **A Wilson loop multiplies a product basis state by the character of the holonomy.** The
magnetic term of the Kogut–Susskind Hamiltonian is therefore diagonal in the group-element
basis. Source: arXiv:1409.3085v2, `HB` and `discmag`, lines 588–599. -/
theorem wilsonLoop_tensorBasis {x : V} (p : Λ.Path x x) (occ : ∀ v, XM v) (g : E → G) :
    (system Λ matter).wilsonLoop p (tensorBasis 𝕜 occ g) =
      (D (p.holonomy g)).trace • tensorBasis 𝕜 occ g := by
  rw [GaugeSystem.wilsonLoop, Matrix.trace, LinearMap.sum_apply, Matrix.trace, Finset.sum_smul]
  exact Finset.sum_congr rfl fun m _ ↦ wilsonLine_apply_tensorBasis Λ matter p m m occ g

end GroupElement

end LGT

end
