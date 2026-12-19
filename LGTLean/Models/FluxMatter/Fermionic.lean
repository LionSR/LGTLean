/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FermionicKogutSusskind
import LGTLean.Models.FluxMatter.Defs
import LGTLean.Realization.HardCoreFermion

/-!
# Abelian lattice gauge theory with staggered fermions on a lattice

The abelian gauge theory of `LGT.FluxMatter` on an arbitrary lattice, with links of flux in an
additive group `F` (`ℤ` for `U(1)`, `ZMod N` for `ℤ_N`) and one fermionic mode on every vertex:
the matter site of `LGT.FluxMatter`, a two-state site with background charge `s v`, made
fermionic by Jordan–Wigner strings of the site parities for an ordering of the vertices. The
Hamiltonian has the electric energy `f e` of the flux on every link, the mass `m v` (for
staggered fermions `m (-1)^v`), the magnetic terms `β p` of closed paths and the hopping terms
`t e ψ†_{src e} U_e ψ_{dst e}` and `t' e ψ†_{dst e} U_e† ψ_{src e}`; staggered sign factors are
absorbed into `t`, `t'`.

The global fermions satisfy the canonical anticommutation relations on the whole lattice, and
the Hamiltonian is gauge invariant.

Sources: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 450–530 and 1960–2010 (compact QED
with fermionic matter in `d + 1` dimensions); Bañuls, Cichy, Cirac and Jansen, arXiv:1305.3765v2,
`eq:Hferm`, lines 243–248 (its one-dimensional case).

## Main definitions

* `LGT.FluxMatter.fermionicHamiltonian`.

## Main results

* `LGT.FluxMatter.jwAnnihilation_jwCreation` and the other relations — the global fermions.
* `LGT.FluxMatter.fermionicHamiltonian_eq` — the Hamiltonian as a sum of its terms.
* `LGT.FluxMatter.commute_gauge_fermionicHamiltonian` — **gauge invariance**.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* 𝕜ˣ) (u : F) {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E) (s : V → ℤ)
  [LinearOrder V] [Fintype V]

/-- The string elements: the parity of every site. -/
abbrev τ : V → Module.End 𝕜 (Bool →₀ 𝕜) :=
  fun _ ↦ parity 𝕜

/-- **The global fermions satisfy the canonical anticommutation relations**, `{ψ_x, ψ†_y} = δ_{xy}`,
on the whole lattice. -/
theorem jwAnnihilation_jwCreation (x y : V) :
    (system χ u hc Λ s).jwAnnihilation (τ (𝕜 := 𝕜)) x () *
        (system χ u hc Λ s).jwCreation τ y () +
      (system χ u hc Λ s).jwCreation τ y () * (system χ u hc Λ s).jwAnnihilation τ x () =
      if x = y then 1 else 0 := by
  rw [GaugeSystem.jwAnnihilation_jwCreation _ (fun v ↦ isJWString_parity c (s v))
    (fun v ↦ isCAR c (s v))]
  simp

/-- `{ψ_x, ψ_y} = 0`. -/
theorem jwAnnihilation_anticomm (x y : V) :
    (system χ u hc Λ s).jwAnnihilation (τ (𝕜 := 𝕜)) x () *
        (system χ u hc Λ s).jwAnnihilation τ y () +
      (system χ u hc Λ s).jwAnnihilation τ y () * (system χ u hc Λ s).jwAnnihilation τ x () =
      0 :=
  GaugeSystem.jwAnnihilation_anticomm _ (fun v ↦ isJWString_parity c (s v))
    (fun v ↦ isCAR c (s v)) x y () ()

/-- `{ψ†_x, ψ†_y} = 0`. -/
theorem jwCreation_anticomm (x y : V) :
    (system χ u hc Λ s).jwCreation (τ (𝕜 := 𝕜)) x () * (system χ u hc Λ s).jwCreation τ y () +
      (system χ u hc Λ s).jwCreation τ y () * (system χ u hc Λ s).jwCreation τ x () = 0 :=
  GaugeSystem.jwCreation_anticomm _ (fun v ↦ isJWString_parity c (s v))
    (fun v ↦ isCAR c (s v)) x y () ()

variable [Fintype E] {P : Type*} [Fintype P]

/-- **The Hamiltonian of abelian lattice gauge theory with fermionic matter** on the lattice
`Λ`: electric energies `f`, masses `m`, magnetic couplings `β` of the closed paths `plaq`, and
fermionic hopping amplitudes `t` along and `t'` against every link. -/
def fermionicHamiltonian (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜) (f : E → F → 𝕜)
    (m : V → 𝕜) (t t' : E → 𝕜) : Module.End 𝕜 (StateSpace 𝕜 F V E) :=
  (couplings χ u hc Λ s plaq β f m t t').fermionicHamiltonian τ

/-- The Hamiltonian as a sum of its terms. -/
theorem fermionicHamiltonian_eq (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜)
    (f : E → F → 𝕜) (m : V → 𝕜) (t t' : E → 𝕜) :
    fermionicHamiltonian χ u hc Λ s plaq β f m t t' =
      ∑ e, (system χ u hc Λ s).linkEmb e (fluxOperator (f e)) +
        (∑ v, (system χ u hc Λ s).matterEmb v (m v • number 𝕜) +
          (∑ p, β p • (system χ u hc Λ s).wilsonLoop (plaq p).2 +
            (∑ e, t e • (system χ u hc Λ s).fermionHopping τ
                (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e)) +
              ∑ e, t' e • (system χ u hc Λ s).fermionHopping τ
                (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))))) := by
  simp only [fermionicHamiltonian, GaugeSystem.KogutSusskind.fermionicHamiltonian_eq,
    Fintype.sum_sum_type, couplings, Sum.elim_inl, Sum.elim_inr]

/-- **Gauge invariance** of abelian lattice gauge theory with fermionic matter, on every
lattice and for every ordering of the vertices. -/
theorem commute_gauge_fermionicHamiltonian (plaq : P → Σ x : V, Λ.Path x x) (β : P → 𝕜)
    (f : E → F → 𝕜) (m : V → 𝕜) (t t' : E → 𝕜) (g : V → G) :
    Commute ((system χ u hc Λ s).gauge g : Module.End 𝕜 (StateSpace 𝕜 F V E))
      (fermionicHamiltonian χ u hc Λ s plaq β f m t t') :=
  (couplings χ u hc Λ s plaq β f m t t').commute_gauge_fermionicHamiltonian τ
    (fun v ↦ parity_mem_invariants c (s v)) g

end FluxMatter

end LGT

end
