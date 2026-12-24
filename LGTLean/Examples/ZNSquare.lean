/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareTorus
import LGTLean.Models.FluxMatter.Defs
import Mathlib.Analysis.Complex.Basic

/-!
# Example: `ℤ_N` lattice gauge theory with hard-core matter on the square torus

The fluxes are residues modulo `N`, paired with the gauge group through a character `c` whose
`N`-th power is trivial: for `ℤ_N` itself, `c` sends the generator to a primitive `N`-th root of
unity. The link space of every link has dimension `N`. The Hamiltonian has an electric term, a
function of the flux, mass terms, hopping along every link in both directions, and the plaquette
term at every vertex.

The Hamiltonian is gauge invariant, and a plaquette operator shifts the fluxes around its
plaquette by one unit, modulo `N`.

Sources: Zohar and Burrello, arXiv:1409.3085v2, line 426 (`ℤ_N` as an Abelian group); Zohar,
Farace, Reznik and Cirac, arXiv:1607.08121v2, Section 3 (the `ℤ₃` theory, lines 861–1453).

## Main results

* `LGT.ZNSquare.commute_gauge_hamiltonian` — gauge invariance.
* `LGT.ZNSquare.plaquette_tensorBasis` — a plaquette operator shifts the fluxes around the
  plaquette.
-/

noncomputable section

namespace LGT

namespace ZNSquare

open AbelianFlux

variable {G : Type*} [Group G] (N : ℕ) (c : G →* ℂˣ) (hcN : c ^ N = 1) {L : ℕ} [NeZero L]
  (s : ZMod L × ZMod L → ℤ)

/-- The gauge system of the `ℤ_N` theory with hard-core matter on the square torus. -/
abbrev system :=
  FluxMatter.system (zmodPairing N c hcN) 1 (zmodPairing_one N c hcN) (squareTorus L) s

/-- The Hamiltonian of the `ℤ_N` theory: electric energy `f` of the flux, mass coefficients
`m`, hopping amplitude `t` in both directions, plaquette coupling `-β`. -/
def hamiltonian (f : ZMod N → ℂ) (β t : ℂ) (m : ZMod L × ZMod L → ℂ) :
    Module.End ℂ (FluxMatter.StateSpace ℂ (ZMod N) (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)) :=
  FluxMatter.hamiltonian (zmodPairing N c hcN) 1 (zmodPairing_one N c hcN) (squareTorus L) s
    (fun v ↦ ⟨v, squarePlaquette v⟩) (fun _ ↦ -β) (fun _ ↦ f) m (fun _ ↦ t) (fun _ ↦ t)

/-- **The Hamiltonian of the `ℤ_N` theory is gauge invariant.** -/
theorem commute_gauge_hamiltonian (f : ZMod N → ℂ) (β t : ℂ) (m : ZMod L × ZMod L → ℂ)
    (g : ZMod L × ZMod L → G) :
    Commute ((system N c hcN s).gauge g).val (hamiltonian N c hcN s f β t m) :=
  FluxMatter.commute_gauge_hamiltonian _ _ _ _ s _ _ _ m _ _ g

omit [NeZero L] in
/-- **A plaquette operator shifts the fluxes around its plaquette** by its flow, modulo `N`. -/
theorem plaquette_tensorBasis (v : ZMod L × ZMod L) (occ : ZMod L × ZMod L → Bool)
    (l : (ZMod L × ZMod L) × Bool → ZMod N) :
    (system N c hcN s).wilsonLoop (squarePlaquette v) (tensorBasis ℂ occ l) =
      tensorBasis ℂ occ (fun e ↦ l e + (squarePlaquette v).flow e • (1 : ZMod N)) :=
  FluxMatter.wilsonLoop_tensorBasis _ _ _ _ s _ occ l

end ZNSquare

end LGT

end
