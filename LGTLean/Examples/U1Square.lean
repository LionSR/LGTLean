/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorus
import LGTLean.Models.FluxMatter.GaussLaw
import Mathlib.Analysis.Complex.Basic

/-!
# Example: `U(1)` lattice gauge theory with hard-core matter on the square torus

Two-dimensional compact `U(1)` lattice gauge theory: integer fluxes on the links of the `L × L`
square torus, hard-core bosons with staggered background charges on the vertices, and the
Kogut–Susskind Hamiltonian with electric energy `κ l²`, mass terms, hopping along every link in
both directions and the plaquette term at every vertex. The links are untruncated.

For `L ≥ 2` no link is a loop, and the general results specialize: the Hamiltonian is gauge
invariant; the matter can be eliminated, the Hamiltonian acting on the states selected by the
Gauss law as a Hamiltonian of the gauge field alone; and these states are exactly the range of
the elimination map.

Sources: Zohar and Cirac, arXiv:1905.00652v2, lines 82–148 (the `U(1)` theory on `ℤ^d`) and
299–400 (hard-core bosons); Zohar and Burrello, arXiv:1409.3085v2, `magab` (line 615), the
plaquette term `cos(φ₁ + φ₂ - φ₃ - φ₄)`, which is the sum of the plaquette operator here and
its reverse.

## Main results

* `LGT.U1Square.commute_gauge_hamiltonian` — gauge invariance.
* `LGT.U1Square.hamiltonian_comp_embedFlux` — elimination of the matter.
* `LGT.U1Square.mem_range_embedFlux_iff` — the physical subspace is the range of the elimination
  map.
-/

noncomputable section

namespace LGT

namespace U1Square

open AbelianFlux

variable {G : Type*} [Group G] (c : G →* ℂˣ) {L : ℕ} [NeZero L] (s : ZMod L × ZMod L → ℤ)

/-- The plaquettes of the square torus, one at every vertex. -/
def plaq (v : ZMod L × ZMod L) : Σ x : ZMod L × ZMod L, (squareTorus L).Path x x :=
  ⟨v, squarePlaquette v⟩

/-- The Hamiltonian of the `U(1)` theory with hard-core matter on the square torus: electric
energy `κ l²`, mass coefficients `m`, hopping amplitude `t` in both directions, plaquette
coupling `-β`. -/
def hamiltonian (κ β t : ℂ) (m : ZMod L × ZMod L → ℂ) :
    Module.End ℂ (FluxMatter.StateSpace ℂ ℤ (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) :=
  FluxMatter.hamiltonian (integerPairing c) 1 (integerPairing_one c) (squareTorus L) s plaq
    (fun _ ↦ -β) (fun _ l ↦ κ * (l : ℂ) ^ 2) m (fun _ ↦ t) (fun _ ↦ t)

/-- **The Hamiltonian is gauge invariant.** -/
theorem commute_gauge_hamiltonian (κ β t : ℂ) (m : ZMod L × ZMod L → ℂ)
    (g : ZMod L × ZMod L → G) :
    Commute ((FluxMatter.system (integerPairing c) 1 (integerPairing_one c) (squareTorus L)
      s).gauge g).val (hamiltonian c s κ β t m) :=
  FluxMatter.commute_gauge_hamiltonian _ _ _ _ s _ _ _ m _ _ g

omit [NeZero L] in
/-- For `L ≥ 2` no link of the square torus is a loop. -/
theorem src_ne_dst (hL : 1 < L) (e : (ZMod L × ZMod L) × Bool) :
    (squareTorus L).src e ≠ (squareTorus L).dst e := by
  have : Fact (1 < L) := ⟨hL⟩
  rcases e with ⟨⟨a, b⟩, _ | _⟩ <;> simp [Prod.ext_iff]

/-- **Elimination of the matter on the square torus**: on the states selected by the Gauss law,
the Hamiltonian acts as a Hamiltonian of the gauge field alone. Source: arXiv:1905.00652v2,
lines 299–400. -/
theorem hamiltonian_comp_embedFlux (hL : 1 < L) (κ β t : ℂ) (m : ZMod L × ZMod L → ℂ) :
    hamiltonian c s κ β t m ∘ₗ FluxMatter.embedFlux ℂ (squareTorus L) s =
      FluxMatter.embedFlux ℂ (squareTorus L) s ∘ₗ
        FluxMatter.fluxHamiltonian (src_ne_dst hL) plaq (fun _ ↦ -β) (fun _ l ↦ κ * (l : ℂ) ^ 2) m
          (fun _ ↦ t) (fun _ ↦ t) :=
  FluxMatter.hamiltonian_comp_embedFlux c (src_ne_dst hL) _ _ _ m _ _

/-- **The physical subspace is the range of the elimination map**: a state satisfies the Gauss
law at every vertex exactly when it is the image of a state of the gauge field alone. -/
theorem mem_range_embedFlux_iff (ψ : FluxMatter.StateSpace ℂ ℤ (ZMod L × ZMod L)
    ((ZMod L × ZMod L) × Bool)) :
    ψ ∈ LinearMap.range (FluxMatter.embedFlux ℂ (squareTorus L) s) ↔
      ∀ v, FluxMatter.gaussOp c (squareTorus L) s v ψ = 0 := by
  constructor
  · rintro ⟨φ, rfl⟩ v
    exact congrArg (· φ) (FluxMatter.gaussOp_comp_embedFlux c (squareTorus L) s v)
  · exact FluxMatter.mem_range_embedFlux_of_gaussLaw c (squareTorus L) s ψ

end U1Square

end LGT

end
