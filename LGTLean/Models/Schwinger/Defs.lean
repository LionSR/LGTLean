/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.KogutSusskind
import LGTLean.Gauge.TensorSystem
import LGTLean.Realization.HardCoreBoson

/-!
# The lattice Schwinger model on an open chain

The lattice Schwinger model is the `U(1)` gauge theory in one space dimension with staggered
matter. On an open chain of `L + 1` sites and `L` links, in the spin formulation, a site is
empty or occupied and a link carries an integer flux. The Hamiltonian has an electric term
`κ l²` on every link, a mass term on every site, and a hopping term on every link in both
directions.

The link spaces are the finitely supported functions of the integer flux, so the model is the
untruncated one: the link variable is invertible and the flux is unbounded.

Source: Bañuls, Cichy, Cirac and Jansen, arXiv:1305.3765v2, `eq:Hspin`, lines 272–276:
`x Σ (σ⁺_n σ⁻_{n+1} + σ⁻_n σ⁺_{n+1}) + (μ/2) Σ (1 + (-1)^n σᶻ_n) + Σ (L_n + α)²`, in which the
link variables have been absorbed, together with the Gauss law `L_n - L_{n-1} = ½(σᶻ_n + (-1)^n)`
(line 277). Here the link variables are kept, as in `eq:Hferm` (lines 243–248), the gauge group
is any group with a character `c` (the circle with its defining character for `U(1)`), and the
couplings are parameters: a hopping amplitude `x`, an electric coefficient `κ` and a mass
coefficient for every site.

**Convention.** The background charge `bg n` of a site is its staggering offset; the boundary
electric field of the source, on the link to the left of the first site, is a further
background charge at the first site.

## Main definitions

* `LGT.Schwinger.chain` — the open chain.
* `LGT.Schwinger.system` — the gauge system of the model.
* `LGT.Schwinger.couplings` — its Kogut–Susskind couplings.
* `LGT.Schwinger.hamiltonian` — its Hamiltonian.

## Main results

* `LGT.Schwinger.commute_gauge_hamiltonian` — the Hamiltonian is gauge invariant.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace Schwinger

open AbelianFlux

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G]

/-- The open chain of `L + 1` sites: the link `n` goes from the site `n` to the site `n + 1`. -/
abbrev chain (L : ℕ) : Lattice (Fin (L + 1)) (Fin L) where
  src := Fin.castSucc
  dst := Fin.succ

variable (c : G →* 𝕜ˣ) {L : ℕ} (bg : Fin (L + 1) → ℤ)

/-- The state space of the model: two states for every site and an integer flux for every
link. -/
abbrev StateSpace (𝕜 : Type*) [CommRing 𝕜] (L : ℕ) : Type _ :=
  (⨂[𝕜] _ : Fin (L + 1), (Bool →₀ 𝕜)) ⊗[𝕜] (⨂[𝕜] _ : Fin L, (ℤ →₀ 𝕜))

/-- The gauge system of the lattice Schwinger model: links of integer flux and hard-core boson
matter with background charges `bg`, both for the character `c`. -/
def system : GaugeSystem (chain L) (charRep c) (fun _ : Fin L ↦ Module.End 𝕜 (ℤ →₀ 𝕜))
    (fun _ : Fin (L + 1) ↦ Module.End 𝕜 (Bool →₀ 𝕜)) (Module.End 𝕜 (StateSpace 𝕜 L)) :=
  GaugeSystem.tensor (ML := fun _ ↦ ℤ →₀ 𝕜) (MM := fun _ ↦ Bool →₀ 𝕜) (chain L)
    (fun _ ↦ integerLink c) (fun v ↦ HardCoreBoson.matter c (bg v))

/-- The Kogut–Susskind couplings of the lattice Schwinger model: the electric term `κ l²` on
every link, the mass term `m n` times the number operator on every site, and the hopping
amplitude `x` on every link in both directions. There are no plaquettes. -/
def couplings (x κ : 𝕜) (m : Fin (L + 1) → 𝕜) :
    (system c bg).KogutSusskind Empty (Fin L ⊕ Fin L) where
  electric _ := κ • fluxOperator fun l : ℤ ↦ (l : 𝕜) ^ 2
  electric_mem _ := Subalgebra.smul_mem _
    (fluxOperator_mem_invariants (integerPairing c) 1 (integerPairing_one c) _) _
  mass v := m v • HardCoreBoson.number 𝕜
  mass_mem v := Subalgebra.smul_mem _ (HardCoreBoson.number_mem_invariants c (bg v)) _
  plaquette p := p.elim
  plaquetteCoupling p := p.elim
  hop := Sum.elim
    (fun e ↦ ⟨Fin.castSucc e, Fin.succ e, .forward e (.nil (Fin.succ e))⟩)
    (fun e ↦ ⟨Fin.succ e, Fin.castSucc e, .backward e (.nil (Fin.castSucc e))⟩)
  hopCoupling _ := x

/-- The Hamiltonian of the lattice Schwinger model on the open chain. -/
def hamiltonian (x κ : 𝕜) (m : Fin (L + 1) → 𝕜) : Module.End 𝕜 (StateSpace 𝕜 L) :=
  (couplings c bg x κ m).interaction.hamiltonian

/-- **The Hamiltonian of the lattice Schwinger model is gauge invariant.** -/
theorem commute_gauge_hamiltonian (x κ : 𝕜) (m : Fin (L + 1) → 𝕜) (g : Fin (L + 1) → G) :
    Commute ((system c bg).gauge g : Module.End 𝕜 (StateSpace 𝕜 L)) (hamiltonian c bg x κ m) :=
  (couplings c bg x κ m).commute_gauge_hamiltonian g

end Schwinger

end LGT

end
