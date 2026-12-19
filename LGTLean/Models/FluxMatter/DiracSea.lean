/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.DiracSea
import LGTLean.Models.FluxMatter.Defs

/-!
# The Dirac sea of abelian lattice gauge theory with staggered matter

The abelian gauge theory of `LGT.FluxMatter` on an arbitrary lattice has one two-state site,
empty or occupied, on every vertex. With a staggered mass `m σ_v N_v` for a sign `σ` on the
vertices, the vertices of negative sign hold the Dirac sea: for `m ≠ 0` the states of energy
`-m #{v | σ v = -1}` are exactly `|sea⟩ ⊗ φ`, with the vertices of negative sign occupied, those
of positive sign empty, and an arbitrary state `φ` of the links; every other energy is
`-m #{v | σ v = -1} + m k` with `k ≥ 1` the number of particles and antiparticles. This is the
instance of `LGT.GaugeSystem.tensor_staggeredMass_eq_smul_iff` for a site with one mode.

Sources: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 776–792 (the staggered mass on a
hypercubic lattice and the Dirac sea of the odd vertices); Bañuls, Cichy, Cirac and Jansen,
arXiv:1305.3765v2, `eq:Hferm`, lines 243–248 (the one-dimensional case).

## Main results

* `LGT.FluxMatter.sum_matterEmb_smul_number` — the mass term of the model with masses
  `m σ_v` is the staggered mass term.
* `LGT.FluxMatter.staggeredMass_diracSea` — the Dirac sea has the energy `-m #{v | σ v = -1}`.
* `LGT.FluxMatter.staggeredMass_eigenvalue` — the spectrum of the mass term.
* `LGT.FluxMatter.staggeredMass_eq_smul_iff` — **the ground space is `|sea⟩ ⊗ φ`**.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson DiracSea

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* 𝕜ˣ) (u : F) {c : G →* 𝕜ˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] (Λ : Lattice V E) (s : V → ℤ)
  (σ : V → ℤˣ)

theorem number_basisSingleOne (o : Bool) :
    number 𝕜 (Finsupp.basisSingleOne o) = (o.toNat : 𝕜) • Finsupp.basisSingleOne o := by
  cases o <;> simp

theorem isFilling_toNat : IsFilling Bool.toNat false true where
  num_empty := rfl
  eq_empty x := by cases x <;> simp
  le_full x := by cases x <;> simp
  eq_full x := by cases x <;> simp

/-- The masses `m σ_v` of the model make up the staggered mass term. -/
theorem sum_matterEmb_smul_number (m : 𝕜) :
    ∑ v, (system χ u hc Λ s).matterEmb v ((m * ((σ v : ℤ) : 𝕜)) • number 𝕜) =
      (system χ u hc Λ s).staggeredMass σ (fun _ ↦ number 𝕜) m := by
  simp only [GaugeSystem.staggeredMass, map_smul]

/-- **The Dirac sea has the energy `-m #{v | σ v = -1}`**: the vertices of negative sign
occupied, those of positive sign empty, any state of the links. -/
theorem staggeredMass_diracSea (m : 𝕜) (φ : ⨂[𝕜] _ : E, (F →₀ 𝕜)) :
    (system χ u hc Λ s).staggeredMass σ (fun _ ↦ number 𝕜) m
        (basisVec 𝕜 (sea σ (fun _ ↦ false) (fun _ ↦ true)) ⊗ₜ φ) =
      (-(m * (seaNumber σ fun _ ↦ 1 : 𝕜))) •
        (basisVec 𝕜 (sea σ (fun _ ↦ false) (fun _ ↦ true)) ⊗ₜ φ) := by
  have h := GaugeSystem.tensor_staggeredMass_sea Λ (fun _ ↦ gaugeLink χ u hc)
    (fun v ↦ HardCoreBoson.matter c (s v)) σ (fun _ ↦ Finsupp.basisSingleOne)
    (fun _ ↦ Bool.toNat) (fun _ ↦ number 𝕜) (fun _ ↦ number_basisSingleOne)
    (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ isFilling_toNat) m φ
  simpa [basisVec, system] using h

/-- **The spectrum of the staggered mass term**: every eigenvalue is
`-m #{v | σ v = -1} + m k` for the number `k` of particles and antiparticles of a
configuration of occupations. -/
theorem staggeredMass_eigenvalue {m μ : 𝕜} {ψ : StateSpace 𝕜 F V E} (hψ : ψ ≠ 0)
    (h : (system χ u hc Λ s).staggeredMass σ (fun _ ↦ number 𝕜) m ψ = μ • ψ) :
    ∃ occ : V → Bool, μ = -(m * (seaNumber σ fun _ ↦ 1 : 𝕜)) +
      m * (excitation σ (fun _ ↦ Bool.toNat) (fun _ ↦ true) occ : 𝕜) :=
  GaugeSystem.tensor_staggeredMass_eigenvalue Λ (fun _ ↦ gaugeLink χ u hc)
    (fun v ↦ HardCoreBoson.matter c (s v)) σ (fun _ ↦ Finsupp.basisSingleOne)
    (fun _ ↦ Bool.toNat) (fun _ ↦ number 𝕜) (fun _ ↦ number_basisSingleOne) (fun _ ↦ true)
    (fun _ ↦ isFilling_toNat.le_full) hψ h

/-- **The ground space of the staggered mass term is the Dirac sea**: for `m ≠ 0` in
characteristic zero, the states of energy `-m #{v | σ v = -1}` are exactly `|sea⟩ ⊗ φ`. With
`LGT.FluxMatter.staggeredMass_eigenvalue`, for `m > 0` this is the ground space. Source:
arXiv:1503.02312v2, lines 784–792. -/
theorem staggeredMass_eq_smul_iff [CharZero 𝕜] {m : 𝕜} (hm : m ≠ 0) (ψ : StateSpace 𝕜 F V E) :
    (system χ u hc Λ s).staggeredMass σ (fun _ ↦ number 𝕜) m ψ =
        (-(m * (seaNumber σ fun _ ↦ 1 : 𝕜))) • ψ ↔
      ∃ φ, ψ = basisVec 𝕜 (sea σ (fun _ ↦ false) (fun _ ↦ true)) ⊗ₜ φ := by
  have h := GaugeSystem.tensor_staggeredMass_eq_smul_iff Λ (fun _ ↦ gaugeLink χ u hc)
    (fun v ↦ HardCoreBoson.matter c (s v)) σ (fun _ ↦ Finsupp.basisSingleOne)
    (fun _ ↦ Bool.toNat) (fun _ ↦ number 𝕜) (fun _ ↦ number_basisSingleOne)
    (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ isFilling_toNat) hm ψ
  simpa [basisVec, system] using h

end FluxMatter

end LGT

end
