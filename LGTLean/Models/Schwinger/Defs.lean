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
empty or occupied and a link carries a flux. The Hamiltonian has an electric term on every
link, a function of its flux; a mass term on every site; and a hopping term on every link in
both directions.

The model is stated for an arbitrary additive group `Λ` of fluxes, paired with the gauge group
by characters `χ`, the link variable raising the flux by `u`. For `Λ = ℤ` and `u = 1` the link
spaces are the finitely supported functions of an integer flux, and the model is the
untruncated `U(1)` theory (`LGT.Schwinger.integerHamiltonian`): the link variable is invertible
and the flux unbounded. For the integers modulo `M` it is the `ℤ_M` theory.

Source: Bañuls, Cichy, Cirac and Jansen, arXiv:1305.3765v2, `eq:Hspin`, lines 272–276:
`x Σ (σ⁺_n σ⁻_{n+1} + σ⁻_n σ⁺_{n+1}) + (μ/2) Σ (1 + (-1)^n σᶻ_n) + Σ (L_n + α)²`, in which the
link variables have been absorbed, together with the Gauss law `L_n - L_{n-1} = ½(σᶻ_n + (-1)^n)`
(line 277). Here the link variables are kept, as in `eq:Hferm` (lines 243–248), the gauge group
is any group with a character `c` (the circle with its defining character for `U(1)`), and the
couplings are parameters: a hopping amplitude `x`, an electric energy `f` as a function of the
flux, and a mass coefficient for every site.

**Convention.** The background charge `bg n` of a site is its staggering offset; the boundary
electric field of the source, on the link to the left of the first site, is a further
background charge at the first site.

## Main definitions

* `LGT.Schwinger.chain` — the open chain.
* `LGT.Schwinger.system` — the gauge system of the model.
* `LGT.Schwinger.couplings` — its Kogut–Susskind couplings.
* `LGT.Schwinger.hamiltonian` — its Hamiltonian.
* `LGT.Schwinger.integerHamiltonian` — the Hamiltonian with integer flux and electric energy
  `κ l²`.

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

variable {Λ : Type*} [AddCommGroup Λ] (χ : Multiplicative Λ →* G →* 𝕜ˣ) (u : Λ) {c : G →* 𝕜ˣ}
  (hc : χ (Multiplicative.ofAdd u) = c) {L : ℕ} (bg : Fin (L + 1) → ℤ)

/-- The state space of the model: two states for every site and a flux in `Λ` for every link. -/
abbrev StateSpace (𝕜 : Type*) [CommRing 𝕜] (Λ : Type*) (L : ℕ) : Type _ :=
  (⨂[𝕜] _ : Fin (L + 1), (Bool →₀ 𝕜)) ⊗[𝕜] (⨂[𝕜] _ : Fin L, (Λ →₀ 𝕜))

/-- The gauge system of the lattice Schwinger model: links with flux in `Λ` and hard-core boson
matter with background charges `bg`, both for the character `c`. -/
def system : GaugeSystem (chain L) (charRep c) (fun _ : Fin L ↦ Module.End 𝕜 (Λ →₀ 𝕜))
    (fun _ : Fin (L + 1) ↦ Module.End 𝕜 (Bool →₀ 𝕜)) (Module.End 𝕜 (StateSpace 𝕜 Λ L)) :=
  GaugeSystem.tensor (ML := fun _ ↦ Λ →₀ 𝕜) (MM := fun _ ↦ Bool →₀ 𝕜) (chain L)
    (fun _ ↦ gaugeLink χ u hc) (fun v ↦ HardCoreBoson.matter c (bg v))

/-- The Kogut–Susskind couplings of the lattice Schwinger model: the electric term `f(l)` on
every link, the mass term `m n` times the number operator on every site, and the hopping
amplitude `x` on every link in both directions. There are no plaquettes. -/
def couplings (x : 𝕜) (f : Λ → 𝕜) (m : Fin (L + 1) → 𝕜) :
    (system χ u hc bg).KogutSusskind Empty (Fin L ⊕ Fin L) where
  electric _ := fluxOperator f
  electric_mem _ := fluxOperator_mem_invariants χ u hc f
  mass v := m v • HardCoreBoson.number 𝕜
  mass_mem v := Subalgebra.smul_mem _ (HardCoreBoson.number_mem_invariants c (bg v)) _
  plaquette p := p.elim
  plaquetteCoupling p := p.elim
  hop := Sum.elim
    (fun e ↦ ⟨Fin.castSucc e, Fin.succ e, .forward e (.nil (Fin.succ e))⟩)
    (fun e ↦ ⟨Fin.succ e, Fin.castSucc e, .backward e (.nil (Fin.castSucc e))⟩)
  hopCoupling _ := x

/-- The Hamiltonian of the lattice Schwinger model on the open chain. -/
def hamiltonian (x : 𝕜) (f : Λ → 𝕜) (m : Fin (L + 1) → 𝕜) :
    Module.End 𝕜 (StateSpace 𝕜 Λ L) :=
  (couplings χ u hc bg x f m).interaction.hamiltonian

/-- **The Hamiltonian of the lattice Schwinger model is gauge invariant.** -/
theorem commute_gauge_hamiltonian (x : 𝕜) (f : Λ → 𝕜) (m : Fin (L + 1) → 𝕜)
    (g : Fin (L + 1) → G) :
    Commute ((system χ u hc bg).gauge g : Module.End 𝕜 (StateSpace 𝕜 Λ L))
      (hamiltonian χ u hc bg x f m) :=
  (couplings χ u hc bg x f m).commute_gauge_hamiltonian g

/-- The Hamiltonian of the lattice Schwinger model with integer flux, the untruncated `U(1)`
theory, with electric energy `κ l²`. Source: arXiv:1305.3765v2, `eq:Hferm`, lines 243–248. -/
def integerHamiltonian (c : G →* 𝕜ˣ) (bg : Fin (L + 1) → ℤ) (x κ : 𝕜) (m : Fin (L + 1) → 𝕜) :
    Module.End 𝕜 (StateSpace 𝕜 ℤ L) :=
  hamiltonian (integerPairing c) 1 (integerPairing_one c) bg x (fun l ↦ κ * (l : 𝕜) ^ 2) m

end Schwinger

end LGT

end
