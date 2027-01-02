/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.KogutSusskind
import LGTLean.Gauge.Lattices.SquareTorus
import LGTLean.Realization.AbelianFlux
import LGTLean.Realization.GroupElementGauge
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Int.Order.Units

/-!
# Example: `ℤ₂` lattice gauge theory on the square torus

The gauge group is `ℤ₂ = {±1}`, the units of the integers, with the link variable taken in its
sign representation. The links are in the group-element basis: a basis state assigns a sign to
every link of the `L × L` square torus. The Hamiltonian has an electric term `κ (1 - X)` on every
link, with `X` the flip of the sign, and a magnetic term `-β` times the plaquette operator at
every vertex.

The plaquette operator is diagonal in the group-element basis: it multiplies a configuration by
the product of the four signs around the plaquette, which is `±1`. The Hamiltonian is gauge
invariant, and a state is gauge invariant exactly when its wave function is constant on gauge
orbits. With `κ = 0` the Hamiltonian is the magnetic part of the toric code.

Sources: Zohar and Burrello, arXiv:1409.3085v2, `mag` (lines 387–390) and `discmag` (lines
593–601), here for `G = ℤ₂`; Haegeman, Van Acoleyen, Schuch, Cirac and Verstraete,
arXiv:1407.1025v2, lines 249–265, the `ℤ₂` gauge theory with `τ^x` on the links.

## Main definitions

* `LGT.Z2.sign` — the sign representation of `ℤ₂`.
* `LGT.Z2.couplings` — the Kogut–Susskind couplings.

## Main results

* `LGT.Z2.plaquette_tensorBasis` — the plaquette operator multiplies a configuration by the
  product of its four signs.
* `LGT.Z2.plaquette_eigenvalue` — that product is `1` or `-1`.
* `LGT.Z2.commute_gauge_hamiltonian` — gauge invariance.
* `LGT.Z2.gauge_invariant_iff` — gauge-invariant states are the wave functions constant on gauge
  orbits.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace Z2

/-- The sign character of `ℤ₂ = ℤˣ` with complex values. -/
def signChar : ℤˣ →* ℂˣ :=
  Units.map (Int.castRingHom ℂ : ℤ →* ℂ)

/-- The sign representation of `ℤ₂` on a one-dimensional space. -/
abbrev sign : ℤˣ →* Matrix Unit Unit ℂ :=
  AbelianFlux.charRep signChar

/-- The sign representation of `u = ±1` is multiplication by `u`. -/
@[simp]
theorem sign_apply (u : ℤˣ) (i j : Unit) : sign u i j = ((u : ℤ) : ℂ) :=
  rfl

/-- The character of the sign representation is the sign. -/
theorem trace_sign (u : ℤˣ) : (sign u).trace = ((u : ℤ) : ℂ) := by
  simp [Matrix.trace, signChar]

variable {L : ℕ} [NeZero L]

/-- The pure `ℤ₂` gauge theory on the `L × L` square torus, links in the group-element
basis. -/
abbrev system := GroupElement.pureSystem (𝕜 := ℂ) sign (squareTorus L)

/-- The electric energy of a link as a function on `ℤ₂`: `1` at the identity and `-1` at the
flip, so that the electric operator `Σ_g c(g) Θᴸ_g` is `1 - X`. -/
def electricFunction (u : ℤˣ) : ℂ :=
  if u = 1 then 1 else -1

/-- The Kogut–Susskind couplings of the `ℤ₂` theory: the electric term `κ (1 - X)` on every
link and the plaquette term with coupling `-β` at every vertex. Source: arXiv:1409.3085v2,
`electricp` and `mag`. -/
def couplings (κ β : ℂ) : (system (L := L)).KogutSusskind (ZMod L × ZMod L) Empty where
  electric _ := κ • GroupElement.electric ℂ electricFunction
  electric_mem _ := Subalgebra.smul_mem _
    (GroupElement.electric_mem_invariants sign _ fun g k ↦ by rw [mul_inv_cancel_comm]) _
  mass _ := 0
  mass_mem _ := zero_mem _
  plaquette v := ⟨v, squarePlaquette v⟩
  plaquetteCoupling _ := -β
  hop h := h.elim
  hopCoupling h := h.elim

/-- **The Hamiltonian of the `ℤ₂` theory is gauge invariant.** -/
theorem commute_gauge_hamiltonian (κ β : ℂ) (k : ZMod L × ZMod L → ℤˣ) :
    Commute ((system (L := L)).gauge k).val (couplings κ β).interaction.hamiltonian :=
  (couplings κ β).commute_gauge_hamiltonian k

omit [NeZero L] in
/-- **The plaquette operator multiplies a configuration of signs by the product of the four
signs around the plaquette.** Source: arXiv:1409.3085v2, `discmag`, lines 593–601. -/
theorem plaquette_tensorBasis (v : ZMod L × ZMod L) (m : ZMod L × ZMod L → Unit)
    (g : (ZMod L × ZMod L) × Bool → ℤˣ) :
    (system (L := L)).wilsonLoop (squarePlaquette v) (tensorBasis ℂ m g) =
      (((g (v, false) * g ((v.1 + 1, v.2), true) * g ((v.1, v.2 + 1), false) *
          g (v, true) : ℤˣ) : ℤ) : ℂ) • tensorBasis ℂ m g := by
  rw [GroupElement.wilsonLoop_tensorBasis, holonomy_squarePlaquette]
  simp only [Matrix.trace, Finset.univ_unique, Finset.sum_singleton, Matrix.diag_apply,
    Int.units_inv_eq_self, sign_apply]

omit [NeZero L] in
/-- The eigenvalue of a plaquette operator is `1` or `-1`. -/
theorem plaquette_eigenvalue (g : (ZMod L × ZMod L) × Bool → ℤˣ) (v : ZMod L × ZMod L) :
    (((g (v, false) * g ((v.1 + 1, v.2), true) * g ((v.1, v.2 + 1), false) *
        g (v, true) : ℤˣ) : ℤ) : ℂ) = 1 ∨
      (((g (v, false) * g ((v.1 + 1, v.2), true) * g ((v.1, v.2 + 1), false) *
        g (v, true) : ℤˣ) : ℤ) : ℂ) = -1 := by
  rcases Int.units_eq_one_or (g (v, false) * g ((v.1 + 1, v.2), true) *
    g ((v.1, v.2 + 1), false) * g (v, true)) with h | h <;> simp [h]

/-- **Gauge-invariant states of the `ℤ₂` theory are the wave functions constant on gauge
orbits.** -/
theorem gauge_invariant_iff (ψ : (⨂[ℂ] _ : ZMod L × ZMod L, (Unit →₀ ℂ)) ⊗[ℂ]
    (⨂[ℂ] _ : (ZMod L × ZMod L) × Bool, (ℤˣ →₀ ℂ))) :
    (∀ k, ((system (L := L)).gauge k : Module.End ℂ _) ψ = ψ) ↔
      ∀ (k : ZMod L × ZMod L → ℤˣ) (p : (ZMod L × ZMod L → Unit) × ((ZMod L × ZMod L) × Bool → ℤˣ)),
        (tensorBasisBasis ℂ (fun _ ↦ Unit) (fun _ ↦ ℤˣ)).repr ψ
            (p.1, GroupElement.gaugeAct (Λ := squareTorus L) k p.2) =
          (tensorBasisBasis ℂ (fun _ ↦ Unit) (fun _ ↦ ℤˣ)).repr ψ p :=
  GroupElement.gauge_invariant_iff sign ψ

end Z2

end LGT

end
